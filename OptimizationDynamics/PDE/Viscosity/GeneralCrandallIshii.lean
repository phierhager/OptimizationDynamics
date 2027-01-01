/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Matrix.Block
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.Compactness.Compact
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# General Crandall–Ishii Lemma (Theorem 3.2) for u.s.c. / l.s.c. Functions on `ℝⁿ`

This module combines `CrandallIshiiLemma.lean` (sup-convolution attainment, semiconvexity, and
exact superjet transfer) with `AlexandrovCrandallIshii.lean` (Hahn–Banach subdifferential
existence, Moreau–Yosida resolvent, Alexandrov twice-differentiability a.e., general Jensen
lemma A.3, and semiconvex Crandall–Ishii theorem 3.2) to prove the **full textbook
Crandall–Ishii–Lions (1992) Theorem 3.2 (Theorem on Sums)** — with **no `C^{1,1}` assumption,
no semiconvexity assumption, no global boundedness assumption, and no `hCI` hypothesis**:

1. **Symmetric inf-convolution lemmas (CIL Lemma A.5):**
   - `infConv_eq_neg_supConv`, `infConv_attained`, `infConv_isSemiconcave`,
     `memSubjet2_of_infConv_memSubjet2`.
2. **Shifted sup-convolution (for linear-tilt doubling variables):**
   - `shifted_supConv_attained`, `shifted_supConv_isSemiconvex`,
     `shifted_supConv_continuous`, `memSuperjet2_of_shifted_supConv`.
3. **Quadratic-coupling `k = 2` Crandall–Ishii Corollary (`crandall_ishii_general`):**
   - Given bounded u.s.c. `u`, bounded l.s.c. `v`, `α > 0`, `δ > 0`, and a global maximizer
     `(x₀, y₀)` of `u x - v y - (α / 2) * euclSq (x - y)`, setting `p₀ := α • (x₀ - y₀)` and
     `α' := α + 2 * δ * α ^ 2`, yields symmetric `X, Y : Matrix (Fin n) (Fin n) ℝ` with:
     - `memSuperjet2Closure u x₀ p₀ X`,
     - `memSubjet2Closure v y₀ p₀ Y`,
     - `(fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1) -
         fromBlocks X 0 0 (-Y)).PosSemidef`,
     - `(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`,
     - `(Y - X).PosSemidef`.
4. **Unconditional Elliptic Comparison Principle (`second_order_comparison_no_hCI_usc`):**
   - Eliminates both `hCI` and `C^{1,1}` (and semiconvexity) for bounded u.s.c. viscosity
     subsolutions and l.s.c. viscosity supersolutions of proper degenerate elliptic PDEs
     `F(x, u, Du, D²u) = 0` on compact `K ⊆ Fin n → ℝ` under CIL (3.14).
5. **Full `k`-function Theorem on Sums for Arbitrary `C²` Test Functions
   (`crandall_ishii_sums_of_superjet2`, `crandall_ishii_sums`, `crandall_ishii_c2`):**
   - For arbitrary `k : ℕ`, heterogeneous dimensions `N : Fin k → ℕ`, functions `u i`
     upper-semicontinuous on `closedBall (blockGet N i x₀) r` (NO global boundedness!), and
     any `C²` test function `φ` at `x₀` with gradient `p` and symmetric Hessian `A`, if `x₀`
     maximizes `(∑ i, u i (blockGet N i x)) - φ x` on `closedBall x₀ r`, then for every
     `ε > 0`, there exist symmetric `X i : Matrix (Fin (N i)) (Fin (N i)) ℝ` such that
     `memSuperjet2Closure (u i) (blockGet N i x₀) (blockGet N i p) (X i)` for all `i`, and
     `-(1 / ε + euclOpNorm A) • 1 ≤ blockDiagMat N X ≤ A + ε • (A * A)`.

## References

* [crandallishii1992], Theorem 3.2, Theorem 3.3, and Lemma A.5.
* [evans2010], Chapter 10.
-/

set_option linter.style.longFile 2800

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset
open scoped BigOperators NNReal

section InfConvAndShiftedSupConv

variable {n : ℕ}

private theorem euclSq_sub_comm (a b : Fin n → ℝ) : euclSq (a - b) = euclSq (b - a) := by
  unfold euclSq dotProduct
  exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring

private theorem euclNorm_sub_comm (a b : Fin n → ℝ) : euclNorm (a - b) = euclNorm (b - a) := by
  unfold euclNorm; rw [euclSq_sub_comm]

private theorem euclNorm_le_sqrt_card_mul_norm (v : Fin n → ℝ) :
    euclNorm v ≤ Real.sqrt (Fintype.card (Fin n) : ℝ) * ‖v‖ :=
  (Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq v)).trans_eq (by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)])

private theorem sSup_image_add_const' (s : Set ℝ) (hs : s.Nonempty) (hb : BddAbove s) (c : ℝ) :
    sSup ((fun t ↦ t + c) '' s) = sSup s + c := by
  apply le_antisymm
  · exact csSup_le (hs.image _) (by
      rintro _ ⟨t, ht, rfl⟩; dsimp only; linarith [le_csSup hb ht])
  · have hb' : BddAbove ((fun t ↦ t + c) '' s) := by
      obtain ⟨B, hB⟩ := hb; exact ⟨B + c, by rintro _ ⟨t, ht, rfl⟩; dsimp only; linarith [hB ht]⟩
    have : sSup s ≤ sSup ((fun t ↦ t + c) '' s) - c :=
      csSup_le hs fun t ht ↦ by linarith [le_csSup hb' ⟨t, ht, rfl⟩]
    linarith

/-- Inf-convolution equals negated sup-convolution of `-v`. -/
theorem infConv_eq_neg_supConv (ε : ℝ) (v : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    infConv ε v x = -supConv ε (fun y ↦ -v y) x := by
  rfl

/-- **Attainment of inf-convolution** for bounded lower-semicontinuous `v`. -/
theorem infConv_attained {ε M : ℝ} {v : (Fin n → ℝ) → ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hv : ∀ y, |v y| ≤ M) (hlsc : LowerSemicontinuous v)
    (x : Fin n → ℝ) :
    ∃ ystar : Fin n → ℝ,
      euclSq (x - ystar) ≤ 4 * ε * M ∧
      v ystar + 1 / (2 * ε) * euclSq (x - ystar) = infConv ε v x := by
  obtain ⟨ystar, hball, hatt⟩ := supConv_attained hε hM
    (u := fun y ↦ -v y) hlsc.neg (fun y ↦ by rw [abs_neg]; exact hv y) x
  refine ⟨ystar, hball, ?_⟩
  rw [infConv_eq_neg_supConv, ← hatt]; ring

/-- **Semiconcavity of inf-convolution:**
`y ↦ -infConv ε v y + (1 / (2 ε)) * euclSq y` is convex. -/
theorem infConv_isSemiconcave {ε M : ℝ} {v : (Fin n → ℝ) → ℝ}
    (hε : 0 < ε) (hM : ∀ y, -M ≤ v y) :
    ConvexOn ℝ univ (fun y : Fin n → ℝ ↦ -infConv ε v y + 1 / (2 * ε) * euclSq y) := by
  have heq : (fun y : Fin n → ℝ ↦ -infConv ε v y + 1 / (2 * ε) * euclSq y) =
      fun y ↦ supConv ε (fun z ↦ -v z) y + 1 / (2 * ε) * euclSq y := by
    funext y; rw [infConv_eq_neg_supConv, neg_neg]
  rw [heq]; exact supConv_isSemiconvex hε (M := M) (fun y ↦ by linarith [hM y])

/-- **Exact subjet transfer from inf-convolution to `v` (symmetric CIL Lemma A.5).** -/
theorem memSubjet2_of_infConv_memSubjet2 {ε M : ℝ} {v : (Fin n → ℝ) → ℝ}
    {x ystar p : Fin n → ℝ} {Y : Matrix (Fin n) (Fin n) ℝ}
    (hε : 0 < ε) (hM : ∀ y, -M ≤ v y)
    (hatt : v ystar + 1 / (2 * ε) * euclSq (x - ystar) = infConv ε v x)
    (hjet : memSubjet2 (infConv ε v) x p Y) :
    p = (1 / ε) • (x - ystar) ∧ memSubjet2 v ystar p Y ∧
      ((1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).PosSemidef := by
  have hatt' : -v ystar - 1 / (2 * ε) * euclSq (x - ystar) =
      supConv ε (fun z ↦ -v z) x := by rw [infConv_eq_neg_supConv] at hatt; linarith
  have hjet' : memSuperjet2 (supConv ε (fun z ↦ -v z)) x (-p) (-Y) := by
    refine ⟨hjet.1.neg, fun η hη ↦ (hjet.2 η hη).mono fun z hz ↦ ?_⟩
    have heq : ∀ t, supConv ε (fun z ↦ -v z) t = -infConv ε v t := fun t ↦ by
      rw [infConv_eq_neg_supConv, neg_neg]
    simp only [heq, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hz ⊢
    linarith
  obtain ⟨hp_eq, hsup_nv, hpsd⟩ :=
    memSuperjet2_of_supConv_memSuperjet2 hε (M := M) (fun y ↦ by linarith [hM y]) hatt' hjet'
  refine ⟨?_, ?_, ?_⟩
  · funext i; have := congrFun hp_eq i
    simp only [Pi.neg_apply, Pi.smul_apply, smul_eq_mul, Pi.sub_apply] at this ⊢; linarith
  · refine ⟨by simpa using hsup_nv.1.neg, fun η hη ↦ (hsup_nv.2 η hη).mono fun z hz ↦ ?_⟩
    simp only [neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hz ⊢; linarith
  · convert hpsd using 1; ext i j; simp [sub_eq_add_neg, add_comm]

/-- Coercive quadratic bound on any maximizer of the shifted sup-convolution objective. -/
private theorem shifted_supConv_dist_bound {ε M : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ x ξ : Fin n → ℝ} (hε : 0 < ε) (_hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M)
    (hge : u x - dotProduct p₀ (x - x₀) ≤
      u ξ - dotProduct p₀ (ξ - x₀) - 1 / (2 * ε) * euclSq (x - ξ)) :
    euclSq (x - ξ) ≤ 8 * ε * (M + euclNorm p₀ * euclNorm (x - x₀)) +
      (2 * ε * euclNorm p₀) ^ 2 := by
  set P := euclNorm p₀
  set A := M + P * euclNorm (x - x₀)
  have hdp : |dotProduct p₀ (ξ - x₀)| ≤ P * euclNorm (x - ξ) + P * euclNorm (x - x₀) := by
    have hsp : ξ - x₀ = (ξ - x) + (x - x₀) := by abel
    rw [hsp, dotProduct_add]
    have h1 : |dotProduct p₀ (ξ - x)| ≤ P * euclNorm (x - ξ) := by
      simpa [euclNorm_sub_comm] using abs_dotProduct_le_euclNorm p₀ (ξ - x)
    linarith [abs_add_le (dotProduct p₀ (ξ - x)) (dotProduct p₀ (x - x₀)),
      abs_dotProduct_le_euclNorm p₀ (x - x₀)]
  have h1 : 1 / (2 * ε) * euclNorm (x - ξ) ^ 2 - P * euclNorm (x - ξ) ≤ 2 * A := by
    rw [euclNorm_sq]
    linarith [(abs_le.mp (hu x)).1, (abs_le.mp (hu ξ)).2,
      (abs_le.mp (abs_dotProduct_le_euclNorm p₀ (x - x₀))).2, (abs_le.mp hdp).1]
  have h2 : euclNorm (x - ξ) ^ 2 - 2 * ε * P * euclNorm (x - ξ) ≤ 4 * ε * A := by
    have hm := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * ε)
    have ha : 2 * ε * (1 / (2 * ε) * euclNorm (x - ξ) ^ 2 - P * euclNorm (x - ξ)) =
        euclNorm (x - ξ) ^ 2 - 2 * ε * P * euclNorm (x - ξ) := by
      field_simp [hε.ne']
    linarith
  rw [← euclNorm_sq]
  nlinarith [sq_nonneg (euclNorm (x - ξ) - 2 * ε * P)]

/-- **Attainment and global upper bound for shifted sup-convolution**
`sup_ξ { u ξ - ⟨p₀, ξ - x₀⟩ - (1 / (2 ε)) * euclSq (x - ξ) }` of any bounded u.s.c. `u`. -/
private theorem shifted_supConv_attained {ε M : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ : Fin n → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M)
    (husc : UpperSemicontinuous u) (x : Fin n → ℝ) :
    ∃ ystar : Fin n → ℝ,
      euclSq (x - ystar) ≤ 8 * ε * (M + euclNorm p₀ * euclNorm (x - x₀)) +
        (2 * ε * euclNorm p₀) ^ 2 ∧
      (∀ z : Fin n → ℝ,
        u z - dotProduct p₀ (z - x₀) - 1 / (2 * ε) * euclSq (x - z) ≤
          u ystar - dotProduct p₀ (ystar - x₀) - 1 / (2 * ε) * euclSq (x - ystar)) ∧
      u ystar - dotProduct p₀ (ystar - x₀) - 1 / (2 * ε) * euclSq (x - ystar) =
        supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀)) x := by
  let g : (Fin n → ℝ) → ℝ := fun z ↦ u z - dotProduct p₀ (z - x₀)
  let φ : (Fin n → ℝ) → ℝ := fun z ↦ g z - 1 / (2 * ε) * euclSq (x - z)
  have hcont_pen : Continuous fun z : Fin n → ℝ ↦
      -dotProduct p₀ (z - x₀) - 1 / (2 * ε) * euclSq (x - z) := by
    unfold dotProduct euclSq; fun_prop
  have hφ_usc : UpperSemicontinuous φ := by
    have : φ = fun z ↦ u z + (-dotProduct p₀ (z - x₀) - 1 / (2 * ε) * euclSq (x - z)) := by
      funext z; dsimp [φ, g]; ring
    rw [this]; exact husc.add hcont_pen.upperSemicontinuous
  set P := euclNorm p₀
  set A := M + P * euclNorm (x - x₀)
  set L : ℝ := Real.sqrt (8 * ε * A + (2 * ε * P) ^ 2) + 1
  have hL_pos : 0 < L := by dsimp [L]; linarith [Real.sqrt_nonneg (8 * ε * A + (2 * ε * P) ^ 2)]
  obtain ⟨ystar, _, hmax_ball⟩ := (hφ_usc.upperSemicontinuousOn (Metric.closedBall x L))
    |>.exists_isMaxOn ⟨x, Metric.mem_closedBall_self hL_pos.le⟩ (isCompact_closedBall x L)
  have hmax_all : ∀ z : Fin n → ℝ, φ z ≤ φ ystar := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall x L
    · exact hmax_ball hz
    · have hlt : φ z < φ x := by
        by_contra hge; push Not at hge
        have hge' : u x - dotProduct p₀ (x - x₀) ≤
            u z - dotProduct p₀ (z - x₀) - 1 / (2 * ε) * euclSq (x - z) := by
          dsimp [φ, g] at hge; simp only [sub_self, euclSq, zero_dotProduct, mul_zero,
            sub_zero] at hge; exact hge
        have hbd := shifted_supConv_dist_bound hε hM hu hge'
        have hnorm : euclNorm (x - z) ≤ Real.sqrt (8 * ε * A + (2 * ε * P) ^ 2) :=
          Real.le_sqrt_of_sq_le (by rwa [euclNorm_sq])
        apply hz; rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]
        exact (norm_le_euclNorm _).trans (hnorm.trans (by dsimp [L]; linarith))
      exact hlt.le.trans (hmax_ball (Metric.mem_closedBall_self hL_pos.le))
  have hdist := shifted_supConv_dist_bound hε hM hu (by
    have h := hmax_all x; dsimp [φ, g] at h; simpa [euclSq] using h)
  exact ⟨ystar, hdist, hmax_all, le_antisymm
    (le_csSup ⟨φ ystar, by rintro _ ⟨z, rfl⟩; exact hmax_all z⟩ ⟨ystar, rfl⟩)
    (csSup_le (Set.range_nonempty _) (by rintro _ ⟨z, rfl⟩; exact hmax_all z))⟩

/-- Shifted sup-convolution is `(1 / ε)`-semiconvex unconditionally. -/
private theorem shifted_supConv_isSemiconvex {ε M : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ : Fin n → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M)
    (husc : UpperSemicontinuous u) :
    ConvexOn ℝ univ (fun x : Fin n → ℝ ↦
      supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀)) x + 1 / (2 * ε) * euclSq x) := by
  let g : (Fin n → ℝ) → ℝ := fun z ↦ u z - dotProduct p₀ (z - x₀)
  have hbdd : ∀ x : Fin n → ℝ,
      BddAbove (Set.range fun z ↦ g z - 1 / (2 * ε) * euclSq (x - z)) := fun x ↦ by
    obtain ⟨y, _, hmax, _⟩ := shifted_supConv_attained hε hM hu husc x
    exact ⟨g y - 1 / (2 * ε) * euclSq (x - y), by rintro _ ⟨z, rfl⟩; exact hmax z⟩
  have hbdd' : ∀ x : Fin n → ℝ,
      BddAbove (Set.range fun z ↦ g z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) :=
    fun x ↦ by
      obtain ⟨B, hB⟩ := hbdd x
      refine ⟨B + 1 / (2 * ε) * euclSq x, ?_⟩
      rintro _ ⟨z, rfl⟩
      have h1 : g z - 1 / (2 * ε) * euclSq (x - z) ≤ B := hB ⟨z, rfl⟩
      have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp] at h1
      have hsc : 1 / (2 * ε) * (euclSq x - 2 * dotProduct x z + euclSq z) =
          1 / (2 * ε) * euclSq x - 1 / ε * dotProduct x z + 1 / (2 * ε) * euclSq z := by
        field_simp [hε.ne']
      dsimp only; linarith
  have heq : ∀ x : Fin n → ℝ, supConv ε g x + 1 / (2 * ε) * euclSq x =
      sSup (Set.range fun z ↦ g z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) :=
    fun x ↦ by
      have hr : Set.range (fun z ↦ g z - 1 / (2 * ε) * euclSq (x - z)) =
          (fun t ↦ t + -(1 / (2 * ε) * euclSq x)) ''
            Set.range (fun z ↦ g z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) := by
        ext t; simp only [Set.mem_range, Set.mem_image]; constructor
        · rintro ⟨z, rfl⟩
          refine ⟨g z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z, ⟨z, rfl⟩, ?_⟩
          have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hexp]; field_simp [hε.ne']; ring
        · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
          refine ⟨z, ?_⟩
          have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hexp]; field_simp [hε.ne']; ring
      rw [supConv, hr, sSup_image_add_const' _ (Set.range_nonempty _) (hbdd' x)]; ring
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  change supConv ε g (a • x₁ + b • x₂) + 1 / (2 * ε) * euclSq (a • x₁ + b • x₂) ≤
    a * (supConv ε g x₁ + 1 / (2 * ε) * euclSq x₁) +
    b * (supConv ε g x₂ + 1 / (2 * ε) * euclSq x₂)
  rw [heq, heq, heq]
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨z, rfl⟩
  have h1 := le_csSup (hbdd' x₁) ⟨z, rfl⟩
  have h2 := le_csSup (hbdd' x₂) ⟨z, rfl⟩
  have hlin : (1 / ε) * dotProduct (a • x₁ + b • x₂) z =
      a * ((1 / ε) * dotProduct x₁ z) + b * ((1 / ε) * dotProduct x₂ z) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hcomb : a * (g z - 1 / (2 * ε) * euclSq z) + b * (g z - 1 / (2 * ε) * euclSq z) =
      g z - 1 / (2 * ε) * euclSq z := by rw [← add_mul, hab, one_mul]
  dsimp only; linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

/-- Shifted sup-convolution is continuous (directly locally Lipschitz, 6 lines!). -/
private theorem shifted_supConv_continuous {ε M : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ : Fin n → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M)
    (husc : UpperSemicontinuous u) :
    Continuous (supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀))) := by
  let g : (Fin n → ℝ) → ℝ := fun z ↦ u z - dotProduct p₀ (z - x₀)
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  set P := euclNorm p₀
  set S := Real.sqrt (Fintype.card (Fin n) : ℝ)
  set D := Real.sqrt (8 * ε * (M + P * (S * (‖x - x₀‖ + 1))) + (2 * ε * P) ^ 2)
  set K := (1 / ε) * S * (D + S)
  refine Metric.continuousAt_iff.mpr fun η hη ↦ ?_
  refine ⟨min 1 (η / (K + 1)), lt_min one_pos (by positivity), fun y hy ↦ ?_⟩
  have hdiff_le : ∀ a b : Fin n → ℝ, dist a x < 1 → dist b x < 1 →
      supConv ε g a - supConv ε g b ≤ K * ‖a - b‖ := fun a b ha hb ↦ by
    obtain ⟨ξ, hξ_sq, _, hξ_eq⟩ := shifted_supConv_attained (p₀ := p₀) (x₀ := x₀) hε hM hu husc a
    obtain ⟨w, _, hwm, hweq⟩ := shifted_supConv_attained (p₀ := p₀) (x₀ := x₀) hε hM hu husc b
    have hle_b : g ξ - 1 / (2 * ε) * euclSq (b - ξ) ≤ supConv ε g b :=
      (hwm ξ).trans_eq hweq
    have ha_x0 : euclNorm (a - x₀) ≤ S * (‖x - x₀‖ + 1) := by
      have hS_nn : 0 ≤ S := Real.sqrt_nonneg _
      have htri : ‖a - x₀‖ ≤ ‖a - x‖ + ‖x - x₀‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (a - x) (x - x₀)
      rw [dist_eq_norm] at ha
      calc euclNorm (a - x₀) ≤ S * ‖a - x₀‖ := euclNorm_le_sqrt_card_mul_norm _
        _ ≤ S * (‖x - x₀‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) hS_nn
    have hξ_n : euclNorm (a - ξ) ≤ D := Real.le_sqrt_of_sq_le (by
      rw [euclNorm_sq]
      exact hξ_sq.trans (by
        have h1 : M + P * euclNorm (a - x₀) ≤ M + P * (S * (‖x - x₀‖ + 1)) := by
          have := mul_le_mul_of_nonneg_left ha_x0 (euclNorm_nonneg p₀); linarith
        nlinarith))
    have hba_n : euclNorm (b - a) ≤ S * ‖a - b‖ := by
      rw [euclNorm_sub_comm]; exact euclNorm_le_sqrt_card_mul_norm _
    have hba_1 : euclNorm (b - a) ≤ 2 * S := by
      have : ‖a - b‖ ≤ 2 := by
        rw [dist_eq_norm] at ha hb
        calc ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (a - x) (x - b)
          _ = ‖a - x‖ + ‖b - x‖ := by rw [norm_sub_rev x b]
          _ ≤ 2 := by linarith
      exact hba_n.trans (by nlinarith [Real.sqrt_nonneg (Fintype.card (Fin n) : ℝ)])
    have hexp : euclSq (b - ξ) - euclSq (a - ξ) =
        2 * dotProduct (b - a) (a - ξ) + euclSq (b - a) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : supConv ε g a - supConv ε g b ≤
        1 / (2 * ε) * (2 * dotProduct (b - a) (a - ξ) + euclSq (b - a)) := by
      have ha_eq : g ξ - 1 / (2 * ε) * euclSq (a - ξ) = supConv ε g a := hξ_eq
      rw [← ha_eq, ← hexp]; linarith
    have h2 : 2 * dotProduct (b - a) (a - ξ) + euclSq (b - a) ≤
        2 * (euclNorm (b - a) * (D + S)) := by
      have hc := (le_abs_self _).trans (abs_dotProduct_le_euclNorm (b - a) (a - ξ))
      rw [← euclNorm_sq]
      nlinarith [euclNorm_nonneg (b - a), hξ_n, hba_1]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * ε))
    have h4 : 1 / (2 * ε) * (2 * (euclNorm (b - a) * (D + S))) =
        (1 / ε) * (D + S) * euclNorm (b - a) := by field_simp [hε.ne']
    have h5 : (1 / ε) * (D + S) * euclNorm (b - a) ≤ K * ‖a - b‖ := by
      have hds_nn : 0 ≤ (1 / ε) * (D + S) :=
        mul_nonneg (by positivity) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
      have hm := mul_le_mul_of_nonneg_left hba_n hds_nn
      dsimp [K]; linarith
    exact h1.trans (h3.trans (h4.le.trans h5))
  rw [Real.dist_eq, abs_lt]
  have hy1 : dist y x < 1 := hy.trans_le (min_le_left _ _)
  have hK_lt : K * ‖y - x‖ < η := by
    have h2 : dist y x < η / (K + 1) := hy.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    have hK_nn : 0 ≤ K := by dsimp [K]; positivity
    calc K * ‖y - x‖ ≤ (K + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (K + 1) * (η / (K + 1)) := by nlinarith
      _ = η := mul_div_cancel₀ η (by positivity)
  have h1 := hdiff_le y x hy1 (by simp)
  have h2 := hdiff_le x y (by simp) hy1
  rw [norm_sub_rev x y] at h2
  constructor <;> linarith

/-- Exact superjet transfer for shifted sup-convolution directly back to `u`. -/
private theorem memSuperjet2_of_shifted_supConv {ε M : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ x ystar p : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (hε : 0 < ε) (hM : 0 ≤ M) (hu : ∀ y, |u y| ≤ M) (husc : UpperSemicontinuous u)
    (hatt : u ystar - dotProduct p₀ (ystar - x₀) - 1 / (2 * ε) * euclSq (x - ystar) =
      supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀)) x)
    (hjet : memSuperjet2 (supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀))) x p X) :
    memSuperjet2 u ystar (p + p₀) X ∧
      (X + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  let g : (Fin n → ℝ) → ℝ := fun z ↦ u z - dotProduct p₀ (z - x₀)
  have hsub : memSubjet2 (supConv ε g) x ((1 / ε) • (ystar - x)) (-(1 / ε) • 1) := by
    refine ⟨Matrix.isSymm_one.smul (-(1 / ε)), fun η hη ↦ Filter.Eventually.of_forall fun z ↦ ?_⟩
    have hle : g ystar - 1 / (2 * ε) * euclSq (z - ystar) ≤ supConv ε g z := by
      obtain ⟨w, _, hwm, hweq⟩ := shifted_supConv_attained hε hM hu husc z
      exact (hwm ystar).trans_eq hweq
    have hexp : euclSq (z - ystar) =
        euclSq (x - ystar) + 2 * dotProduct (x - ystar) (z - x) + euclSq (z - x) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdp : dotProduct ((1 / ε) • (ystar - x)) (z - x) =
        -(1 / ε) * dotProduct (x - ystar) (z - x) := by
      rw [smul_dotProduct, smul_eq_mul,
        show ystar - x = -(x - ystar) by abel, neg_dotProduct]; ring
    have hqf : quadForm (-(1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)) (z - x) =
        -(1 / ε) * euclSq (z - x) := by
      simp only [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, euclSq]
    have hhalf : (1 / 2 : ℝ) * (-(1 / ε) * euclSq (z - x)) = -(1 / (2 * ε)) * euclSq (z - x) := by
      field_simp [hε.ne']
    have hscale : 1 / (2 * ε) * euclSq (z - ystar) =
        1 / (2 * ε) * euclSq (x - ystar) + 1 / ε * dotProduct (x - ystar) (z - x) +
        1 / (2 * ε) * euclSq (z - x) := by rw [hexp]; field_simp [hε.ne']
    have hnn : 0 ≤ η * euclSq (z - x) := mul_nonneg hη.le (euclSq_nonneg _)
    rw [hdp, hqf, hhalf, ← hatt]; linarith [hscale, hle, hnn]
  obtain ⟨_, hpsd⟩ := jet2_order_of_mem hjet hsub
  have hpsd' : (X + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    convert hpsd using 1; ext i j; simp [sub_eq_add_neg]
  have hsup_u : memSuperjet2 u ystar (p + p₀) X := by
    refine ⟨hjet.1, fun η hη ↦ ?_⟩
    have hshift : Tendsto (fun z : Fin n → ℝ ↦ z + (x - ystar)) (𝓝 ystar) (𝓝 x) := by
      have h := (tendsto_id (x := 𝓝 ystar)).add (tendsto_const_nhds (x := x - ystar))
      simpa using h
    filter_upwards [hshift.eventually (hjet.2 η hη)] with z hz
    have hd : z + (x - ystar) - x = z - ystar := by abel
    rw [hd] at hz
    have hle_z : g z - 1 / (2 * ε) * euclSq (x - ystar) ≤ supConv ε g (z + (x - ystar)) := by
      obtain ⟨w, _, hwm, hweq⟩ := shifted_supConv_attained hε hM hu husc (z + (x - ystar))
      have heq_sq : euclSq (z + (x - ystar) - z) = euclSq (x - ystar) := by
        rw [show z + (x - ystar) - z = x - ystar by abel]
      rw [← hweq]; have h := hwm z; rw [heq_sq] at h; exact h
    have hlin : dotProduct p₀ (z - x₀) - dotProduct p₀ (ystar - x₀) =
        dotProduct p₀ (z - ystar) := by
      rw [← dotProduct_sub, show (z - x₀) - (ystar - x₀) = z - ystar by abel]
    dsimp only [g] at hle_z hatt
    rw [← hatt] at hz; rw [add_dotProduct]; linarith
  exact ⟨hsup_u, hpsd'⟩

end InfConvAndShiftedSupConv

section GeneralCrandallIshiiTheorem

variable {n : ℕ}

/-- Key compactness + uniqueness helper: if `xs → x₀` and `ξs k` attains `supConv ε uS (xs k)`
with `1 / (2 * ε) - α / 2 > 0`, then `ξs → x₀` AND `u (ξs k) → u x₀`. -/
private theorem att_seq_tendsto_of_gap {ε M α : ℝ} {u : (Fin n → ℝ) → ℝ}
    {p₀ x₀ : Fin n → ℝ} (hε : 0 < ε) (hM : 0 ≤ M) (hgap : 0 < 1 / (2 * ε) - α / 2)
    (hu_bd : ∀ x, |u x| ≤ M) (hu_usc : UpperSemicontinuous u)
    (hmax_slice : ∀ ξ : Fin n → ℝ,
      u ξ - dotProduct p₀ (ξ - x₀) - (α / 2) * euclSq (ξ - x₀) ≤ u x₀)
    {xs ξs : ℕ → Fin n → ℝ} (hxs : Tendsto xs atTop (𝓝 x₀))
    (hatt_s : ∀ k, u (ξs k) - dotProduct p₀ (ξs k - x₀) - 1 / (2 * ε) * euclSq (xs k - ξs k) =
      supConv ε (fun z ↦ u z - dotProduct p₀ (z - x₀)) (xs k)) :
    Tendsto ξs atTop (𝓝 x₀) ∧ Tendsto (fun k ↦ u (ξs k)) atTop (𝓝 (u x₀)) := by
  let uS : (Fin n → ℝ) → ℝ := fun x ↦ u x - dotProduct p₀ (x - x₀)
  let uε : (Fin n → ℝ) → ℝ := supConv ε uS
  have huε_cont : Continuous uε := shifted_supConv_continuous hε hM hu_bd hu_usc
  have huε_x0 : uε x₀ = u x₀ := by
    apply le_antisymm
    · obtain ⟨ξ, _, _, hξ⟩ := shifted_supConv_attained hε hM hu_bd hu_usc x₀
      change supConv ε uS x₀ ≤ u x₀; dsimp only [uS]
      rw [← hξ, euclSq_sub_comm]
      linarith [hmax_slice ξ, mul_nonneg hgap.le (euclSq_nonneg (ξ - x₀))]
    · obtain ⟨ξ, _, hwm, hweq⟩ := shifted_supConv_attained hε hM hu_bd hu_usc x₀
      change u x₀ ≤ supConv ε uS x₀; dsimp only [uS]
      rw [← hweq]; simpa [euclSq] using hwm x₀
  have hξ_bdd : ∃ R : ℝ, ∀ k, ξs k ∈ Metric.closedBall x₀ R := by
    obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp
      (hxs.eventually (Metric.closedBall_mem_nhds x₀ one_pos))
    set P := euclNorm p₀
    set S := Real.sqrt (Fintype.card (Fin n) : ℝ)
    set R0 := Real.sqrt (8 * ε * (M + P * (S + 1)) + (2 * ε * P) ^ 2) + 2
    set R := max R0 ((Finset.range (K0 + 1)).sup' ⟨0, by simp⟩ fun k ↦ dist (ξs k) x₀) + 1
    refine ⟨R, fun k ↦ ?_⟩
    by_cases hk : K0 ≤ k
    · have hd_x : ‖xs k - x₀‖ ≤ 1 := by
        have h := hK0 k hk; rwa [dist_eq_norm] at h
      have hle_uε : uS (xs k) ≤ uε (xs k) := by
        obtain ⟨w', _, hwm', hweq'⟩ := shifted_supConv_attained hε hM hu_bd hu_usc (xs k)
        change uS (xs k) ≤ supConv ε uS (xs k); dsimp only [uS]
        rw [← hweq']; simpa [euclSq] using hwm' (xs k)
      have hbd := shifted_supConv_dist_bound hε hM hu_bd (hle_uε.trans_eq (hatt_s k).symm)
      have heu_x : euclNorm (xs k - x₀) ≤ S + 1 := by
        have := euclNorm_le_sqrt_card_mul_norm (xs k - x₀)
        nlinarith [Real.sqrt_nonneg (Fintype.card (Fin n) : ℝ)]
      have hsq_le : euclSq (xs k - ξs k) ≤ 8 * ε * (M + P * (S + 1)) + (2 * ε * P) ^ 2 :=
        hbd.trans (by
          have : M + P * euclNorm (xs k - x₀) ≤ M + P * (S + 1) := by
            have := mul_le_mul_of_nonneg_left heu_x (euclNorm_nonneg p₀); linarith
          nlinarith)
      rw [Metric.mem_closedBall]
      calc dist (ξs k) x₀ ≤ dist (ξs k) (xs k) + dist (xs k) x₀ := dist_triangle _ _ _
        _ ≤ Real.sqrt (8 * ε * (M + P * (S + 1)) + (2 * ε * P) ^ 2) + 1 := by
            gcongr
            · rw [dist_comm, dist_eq_norm]
              exact (norm_le_euclNorm _).trans (Real.le_sqrt_of_sq_le (by rwa [euclNorm_sq]))
            · exact hd_x
        _ ≤ R := by
            dsimp [R, R0]
            linarith [le_max_left R0
              ((Finset.range (K0 + 1)).sup' ⟨0, by simp⟩ fun k ↦ dist (ξs k) x₀)]
    · rw [Metric.mem_closedBall]
      have hmem : k ∈ Finset.range (K0 + 1) := Finset.mem_range.mpr (by omega)
      have hle := Finset.le_sup' (f := fun j ↦ dist (ξs j) x₀) hmem
      exact hle.trans (by
        dsimp [R]
        linarith [le_max_right R0
          ((Finset.range (K0 + 1)).sup' ⟨0, by simp⟩ fun k ↦ dist (ξs k) x₀)])
  obtain ⟨R, hR⟩ := hξ_bdd
  have hξ_lim : Tendsto ξs atTop (𝓝 x₀) := by
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot; push Not at hnot
    obtain ⟨r₀, hr₀, hbad⟩ := hnot
    choose idx hidx hfar using fun m : ℕ ↦ hbad m
    let ψ : ℕ → ℕ := Nat.rec (idx 0) fun _ prev ↦ idx (prev + 1)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun m ↦
      Nat.lt_of_succ_le (hidx (ψ m + 1))
    have hψ_far : ∀ m, r₀ ≤ dist (ξs (ψ m)) x₀ := fun m ↦ by
      cases m with | zero => exact hfar 0 | succ m => exact hfar (ψ m + 1)
    obtain ⟨ξbar, _, τ, hτ_mono, hτ_lim⟩ :=
      (isCompact_closedBall x₀ R).tendsto_subseq fun m ↦ hR (ψ m)
    have hxs_sub : Tendsto (fun j ↦ xs (ψ (τ j))) atTop (𝓝 x₀) :=
      hxs.comp (hψ_mono.comp hτ_mono).tendsto_atTop
    have huε_lim : Tendsto (fun j ↦ uε (xs (ψ (τ j)))) atTop (𝓝 (u x₀)) := by
      rw [← huε_x0]; exact huε_cont.continuousAt.tendsto.comp hxs_sub
    have hlb : u x₀ ≤ uS ξbar - 1 / (2 * ε) * euclSq (x₀ - ξbar) := by
      by_contra hlt; push Not at hlt
      set η := (u x₀ - (uS ξbar - 1 / (2 * ε) * euclSq (x₀ - ξbar))) / 3
      have hη : 0 < η := by dsimp [η]; linarith
      have hu_ev : ∀ᶠ j in atTop, u (ξs (ψ (τ j))) < u ξbar + η :=
        hτ_lim.eventually (hu_usc ξbar (u ξbar + η) (by linarith))
      have hcont_r : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
          -dotProduct p₀ (q.2 - x₀) - 1 / (2 * ε) * euclSq (q.1 - q.2)) := by
        unfold dotProduct euclSq; fun_prop
      have hr_ev : ∀ᶠ j in atTop,
          -dotProduct p₀ (ξs (ψ (τ j)) - x₀) -
            1 / (2 * ε) * euclSq (xs (ψ (τ j)) - ξs (ψ (τ j))) <
          -dotProduct p₀ (ξbar - x₀) - 1 / (2 * ε) * euclSq (x₀ - ξbar) + η :=
        (hcont_r.continuousAt.tendsto.comp (hxs_sub.prodMk_nhds hτ_lim)).eventually
          (Iio_mem_nhds (by linarith))
      have hl_ev : ∀ᶠ j in atTop, u x₀ - η < uε (xs (ψ (τ j))) :=
        huε_lim.eventually (Ioi_mem_nhds (by linarith))
      obtain ⟨j, hju, hjr, hjl⟩ := (hu_ev.and (hr_ev.and hl_ev)).exists
      have heq_j : u (ξs (ψ (τ j))) - dotProduct p₀ (ξs (ψ (τ j)) - x₀) -
          1 / (2 * ε) * euclSq (xs (ψ (τ j)) - ξs (ψ (τ j))) = uε (xs (ψ (τ j))) :=
        hatt_s (ψ (τ j))
      have hsub_eq : uS ξbar - 1 / (2 * ε) * euclSq (x₀ - ξbar) =
          u ξbar + (-dotProduct p₀ (ξbar - x₀) - 1 / (2 * ε) * euclSq (x₀ - ξbar)) := by
        dsimp [uS]; ring
      have hη_eq : 3 * η = u x₀ - (uS ξbar - 1 / (2 * ε) * euclSq (x₀ - ξbar)) := by
        dsimp [η]; ring
      linarith [hju, hjr, hjl, heq_j, hsub_eq, hη_eq]
    have hzero_sq : euclSq (ξbar - x₀) = 0 := by
      rw [euclSq_sub_comm] at hlb
      exact le_antisymm (by nlinarith [hmax_slice ξbar]) (euclSq_nonneg _)
    have hξeq : ξbar = x₀ := sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp hzero_sq)
    have hdist_lim : Tendsto (fun j ↦ dist (ξs (ψ (τ j))) x₀) atTop (𝓝 0) := by
      rw [← dist_self x₀]; exact (hξeq ▸ hτ_lim).dist tendsto_const_nhds
    linarith [ge_of_tendsto hdist_lim (Filter.Eventually.of_forall fun j ↦ hψ_far (τ j))]
  have hu_lim : Tendsto (fun k ↦ u (ξs k)) atTop (𝓝 (u x₀)) := by
    have huε_l : Tendsto (fun k ↦ uε (xs k)) atTop (𝓝 (u x₀)) := by
      rw [← huε_x0]; exact huε_cont.continuousAt.tendsto.comp hxs
    have hpen : Tendsto (fun k ↦ dotProduct p₀ (ξs k - x₀) +
        1 / (2 * ε) * euclSq (xs k - ξs k)) atTop (𝓝 0) := by
      have hc : Continuous (fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦
          dotProduct p₀ (q.2 - x₀) + 1 / (2 * ε) * euclSq (q.1 - q.2)) := by
        unfold dotProduct euclSq; fun_prop
      have ht := hc.continuousAt.tendsto.comp (hxs.prodMk_nhds hξ_lim)
      have h0 : dotProduct p₀ (x₀ - x₀) + 1 / (2 * ε) * euclSq (x₀ - x₀) = 0 := by
        simp [euclSq]
      rw [h0] at ht; exact ht
    have hsum : Tendsto (fun k ↦ uε (xs k) + (dotProduct p₀ (ξs k - x₀) +
        1 / (2 * ε) * euclSq (xs k - ξs k))) atTop (𝓝 (u x₀ + 0)) := huε_l.add hpen
    rw [add_zero] at hsum
    refine hsum.congr fun k ↦ ?_
    have h := hatt_s k
    change u (ξs k) - dotProduct p₀ (ξs k - x₀) - 1 / (2 * ε) * euclSq (xs k - ξs k) =
      uε (xs k) at h
    linarith
  exact ⟨hξ_lim, hu_lim⟩

/-- **Quadratic-coupling `k = 2` Crandall–Ishii Corollary
(specialization of Crandall–Ishii–Lions 1992, Theorem 3.2):**
for arbitrary bounded upper-semicontinuous `u` and arbitrary bounded lower-semicontinuous `v`
on `Fin n → ℝ` (with no `C^{1,1}` assumption and no semiconvexity assumption), if `(x₀, y₀)`
globally maximizes `u x - v y - (α / 2) * euclSq (x - y)` (`α > 0`), then for every `δ > 0`,
setting `p₀ := α • (x₀ - y₀)` and `α' := α + 2 * δ * α ^ 2`, there exist symmetric matrices
`X, Y : Matrix (Fin n) (Fin n) ℝ` such that:
1. `memSuperjet2Closure u x₀ p₀ X`,
2. `memSubjet2Closure v y₀ p₀ Y`,
3. `(fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1) - fromBlocks X 0 0 (-Y)).PosSemidef`,
4. `(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`,
5. `(Y - X).PosSemidef`.

This is the `k = 2` bounded quadratic-coupling specialization of [crandallishii1992], Theorem 3.2;
see `crandall_ishii_sums` below for the full `k`-function theorem for arbitrary `C²` test
functions without global boundedness. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, k = 2 bounded quadratic-coupling Crandall–Ishii lemma on R^n"
  (relation := specializes)]
theorem crandall_ishii_general {M α δ : ℝ}
    {u v : (Fin n → ℝ) → ℝ} {x₀ y₀ : Fin n → ℝ}
    (hM : 0 ≤ M) (hα : 0 < α) (hδ : 0 < δ)
    (hu_bd : ∀ x, |u x| ≤ M) (hv_bd : ∀ y, |v y| ≤ M)
    (hu_usc : UpperSemicontinuous u) (hv_lsc : LowerSemicontinuous v)
    (hmax : ∀ x y : Fin n → ℝ,
      u x - v y - (α / 2) * euclSq (x - y) ≤ u x₀ - v y₀ - (α / 2) * euclSq (x₀ - y₀)) :
    let p₀ := α • (x₀ - y₀)
    let α' := α + 2 * δ * α ^ 2
    ∃ (X Y : Matrix (Fin n) (Fin n) ℝ),
      memSuperjet2Closure u x₀ p₀ X ∧
      memSubjet2Closure v y₀ p₀ Y ∧
      (Matrix.fromBlocks (α' • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α' • 1))
          (-(α' • 1)) (α' • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (X + (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      ((1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).PosSemidef ∧
      (Y - X).PosSemidef := by
  intro p₀ α'
  set ε : ℝ := δ / (1 + 2 * δ * α)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have h1m : 0 < 1 - 2 * ε * α := by
    have : 1 - 2 * ε * α = 1 / (1 + 2 * δ * α) := by
      dsimp [ε]; field_simp [show 1 + 2 * δ * α ≠ 0 by positivity]; ring
    rw [this]; positivity
  have hα'_eq : α / (1 - 2 * ε * α) = α' := by
    dsimp [ε, α']; field_simp [show 1 + 2 * δ * α ≠ 0 by positivity]; ring
  have hα' : 0 < α' := by positivity
  have hε_inv : 1 / ε = 1 / δ + 2 * α := by dsimp [ε]; field_simp [hδ.ne']
  have hgap : 0 < 1 / (2 * ε) - α / 2 := by
    have : α / 2 < 1 / (2 * ε) := by rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith
  let uS : (Fin n → ℝ) → ℝ := fun x ↦ u x - dotProduct p₀ (x - x₀)
  let vS : (Fin n → ℝ) → ℝ := fun y ↦ v y - dotProduct p₀ (y - y₀)
  let vNeg : (Fin n → ℝ) → ℝ := fun y ↦ -v y
  let vNS : (Fin n → ℝ) → ℝ := fun y ↦ vNeg y - dotProduct (-p₀) (y - y₀)
  let uε : (Fin n → ℝ) → ℝ := supConv ε uS
  let vε : (Fin n → ℝ) → ℝ := infConv ε vS
  have hvε_eq : ∀ y, supConv ε vNS y = -vε y := fun y ↦ by
    dsimp only [vε]; rw [infConv_eq_neg_supConv, neg_neg]
    congr 1; funext z; dsimp only [vS, vNS, vNeg]; rw [neg_dotProduct]; ring
  have hnv_bd : ∀ y, |vNeg y| ≤ M := fun y ↦ by dsimp [vNeg]; rw [abs_neg]; exact hv_bd y
  have huε_conv : ConvexOn ℝ univ (fun x ↦ uε x + ((1 / ε) / 2) * euclSq x) := by
    have : (1 / ε) / 2 = 1 / (2 * ε) := by field_simp [hε.ne']
    rw [this]; exact shifted_supConv_isSemiconvex hε hM hu_bd hu_usc
  have hvε_conv : ConvexOn ℝ univ (fun y ↦ -vε y + ((1 / ε) / 2) * euclSq y) := by
    have : (fun y ↦ -vε y + ((1 / ε) / 2) * euclSq y) =
        fun y ↦ supConv ε vNS y + 1 / (2 * ε) * euclSq y := by
      funext y; rw [hvε_eq]; congr 1; field_simp [hε.ne']
    rw [this]; exact shifted_supConv_isSemiconvex hε hM hnv_bd hv_lsc.neg
  have huε_cont : Continuous uε := shifted_supConv_continuous hε hM hu_bd hu_usc
  have hvε_cont : Continuous vε := by
    have : vε = fun y ↦ -supConv ε vNS y := by funext y; rw [hvε_eq, neg_neg]
    rw [this]; exact (shifted_supConv_continuous hε hM hnv_bd hv_lsc.neg).neg
  have hmaxS : ∀ ξ η : Fin n → ℝ,
      uS ξ - vS η - (α / 2) * euclSq ((ξ - x₀) - (η - y₀)) ≤ u x₀ - v y₀ := by
    intro ξ η; have h := hmax ξ η
    have hsq : euclSq (ξ - η) =
        euclSq (x₀ - y₀) + 2 * dotProduct (x₀ - y₀) ((ξ - x₀) - (η - y₀)) +
        euclSq ((ξ - x₀) - (η - y₀)) := by
      have : ξ - η = (x₀ - y₀) + ((ξ - x₀) - (η - y₀)) := by abel
      rw [this]; simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdp : dotProduct p₀ (ξ - x₀) - dotProduct p₀ (η - y₀) =
        α * dotProduct (x₀ - y₀) ((ξ - x₀) - (η - y₀)) := by
      rw [← dotProduct_sub]; dsimp [p₀]; rw [smul_dotProduct, smul_eq_mul]
    dsimp [uS, vS]; rw [hsq] at h; linarith
  have hslice_u : ∀ ξ : Fin n → ℝ,
      u ξ - dotProduct p₀ (ξ - x₀) - (α / 2) * euclSq (ξ - x₀) ≤ u x₀ := fun ξ ↦ by
    have h := hmaxS ξ y₀; simp only [vS, sub_self, dotProduct_zero, sub_zero] at h; linarith
  have hslice_v : ∀ η : Fin n → ℝ,
      vNeg η - dotProduct (-p₀) (η - y₀) - (α / 2) * euclSq (η - y₀) ≤ vNeg y₀ := fun η ↦ by
    have h := hmaxS x₀ η
    have he : euclSq ((x₀ - x₀) - (η - y₀)) = euclSq (η - y₀) := by
      unfold euclSq dotProduct; exact Finset.sum_congr rfl fun i _ ↦ by
        simp only [Pi.sub_apply]; ring
    rw [he] at h; simp only [uS, vS, sub_self, dotProduct_zero, sub_zero] at h
    dsimp [vNeg]; simp only [neg_dotProduct]; linarith
  have hcsq : ∀ (ξ η x y : Fin n → ℝ),
      (α / 2) * euclSq ((ξ - x₀) - (η - y₀)) -
        (1 / (2 * ε)) * (euclSq (x - ξ) + euclSq (y - η)) ≤
      (α' / 2) * euclSq ((x - x₀) - (y - y₀)) := fun ξ η x y ↦ by
    set s := (ξ - x₀) - (η - y₀); set t := (ξ - x₀) + (η - y₀)
    set a := (x - x₀) - (y - y₀); set b := (x - x₀) + (y - y₀)
    have hpara : euclSq (x - ξ) + euclSq (y - η) =
        (1 / 2 : ℝ) * euclSq (s - a) + (1 / 2 : ℝ) * euclSq (t - b) := by
      simp only [euclSq, dotProduct, s, t, a, b, Pi.sub_apply, Pi.add_apply,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hsq_s : (α / 2) * euclSq s - (1 / (4 * ε)) * euclSq (s - a) =
        -((1 - 2 * ε * α) / (4 * ε)) * euclSq (s - (1 / (1 - 2 * ε * α)) • a) +
        (α / (2 * (1 - 2 * ε * α))) * euclSq a := by
      have hne1 : 1 - 2 * ε * α ≠ 0 := h1m.ne'; have hne2 : ε ≠ 0 := hε.ne'
      simp only [euclSq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      set μ := 1 - 2 * ε * α
      have hμ : μ ≠ 0 := hne1
      have hα_def : 2 * ε * α = 1 - μ := by dsimp [μ]; ring
      field_simp [hμ, hne2]
      nlinarith [hα_def]
    have hcoef : α / (2 * (1 - 2 * ε * α)) = α' / 2 := by rw [← hα'_eq]; field_simp [h1m.ne']
    have hhalf_e : (1 / (2 * ε)) * ((1 / 2 : ℝ) * euclSq (s - a) + (1 / 2 : ℝ) * euclSq (t - b)) =
        (1 / (4 * ε)) * euclSq (s - a) + (1 / (4 * ε)) * euclSq (t - b) := by
      field_simp [hε.ne']; ring
    rw [hpara, hhalf_e]
    rw [hcoef] at hsq_s
    have hnn1 : 0 ≤ (1 - 2 * ε * α) / (4 * ε) * euclSq (s - (1 / (1 - 2 * ε * α)) • a) :=
      mul_nonneg (by positivity) (euclSq_nonneg _)
    have hnn2 : 0 ≤ 1 / (4 * ε) * euclSq (t - b) := mul_nonneg (by positivity) (euclSq_nonneg _)
    linarith [hsq_s, hnn1, hnn2]
  have huε_att : ∀ x, ∃ ξ, uS ξ - 1 / (2 * ε) * euclSq (x - ξ) = uε x := fun x ↦ by
    obtain ⟨ξ, _, _, h⟩ := shifted_supConv_attained hε hM hu_bd hu_usc x; exact ⟨ξ, h⟩
  have hvε_att : ∀ y, ∃ η, vNS η - 1 / (2 * ε) * euclSq (y - η) = supConv ε vNS y := fun y ↦ by
    obtain ⟨η, _, _, h⟩ := shifted_supConv_attained hε hM hnv_bd hv_lsc.neg y; exact ⟨η, h⟩
  have huε_x0 : uε x₀ = u x₀ := by
    apply le_antisymm
    · obtain ⟨ξ, hξ⟩ := huε_att x₀; rw [← hξ, euclSq_sub_comm]
      linarith [hslice_u ξ, mul_nonneg hgap.le (euclSq_nonneg (ξ - x₀))]
    · obtain ⟨ξ, _, hwm, hweq⟩ := shifted_supConv_attained hε hM hu_bd hu_usc x₀
      change u x₀ ≤ supConv ε uS x₀; dsimp only [uS]
      rw [← hweq]; simpa [euclSq] using hwm x₀
  have hvε_y0 : vε y₀ = v y₀ := by
    have hns : supConv ε vNS y₀ = -v y₀ := by
      apply le_antisymm
      · obtain ⟨η, hη⟩ := hvε_att y₀; rw [← hη, euclSq_sub_comm]
        linarith [hslice_v η, mul_nonneg hgap.le (euclSq_nonneg (η - y₀))]
      · obtain ⟨η, _, hwm, hweq⟩ := shifted_supConv_attained hε hM hnv_bd hv_lsc.neg y₀
        change -v y₀ ≤ supConv ε vNS y₀
        have h := hwm y₀
        have h0 : euclSq (y₀ - y₀) = 0 := by simp [euclSq]
        rw [h0, mul_zero, sub_zero, sub_self, dotProduct_zero, sub_zero] at h
        rw [← hweq]; exact h
    have := hvε_eq y₀; linarith
  let vSh : (Fin n → ℝ) → ℝ := fun y ↦ vε (y + (y₀ - x₀))
  have hvSh_conv : ConvexOn ℝ univ (fun y ↦ -vSh y + ((1 / ε) / 2) * euclSq y) := by
    have heq : (fun y ↦ -vSh y + ((1 / ε) / 2) * euclSq y) =
        fun y ↦ (-vε (y + (y₀ - x₀)) + ((1 / ε) / 2) * euclSq (y + (y₀ - x₀))) +
          (-(1 / ε) * dotProduct (y₀ - x₀) y - ((1 / ε) / 2) * euclSq (y₀ - x₀)) := by
      funext y; dsimp [vSh]
      have hexp : euclSq (y + (y₀ - x₀)) =
          euclSq y + 2 * dotProduct (y₀ - x₀) y + euclSq (y₀ - x₀) := by
        simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp]; ring
    rw [heq]
    have h1 : ConvexOn ℝ univ
        (fun y ↦ -vε (y + (y₀ - x₀)) + ((1 / ε) / 2) * euclSq (y + (y₀ - x₀))) :=
      ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        have hs : a • y₁ + b • y₂ + (y₀ - x₀) = a • (y₁ + (y₀ - x₀)) + b • (y₂ + (y₀ - x₀)) := by
          funext i
          change a * y₁ i + b * y₂ i + (y₀ i - x₀ i) =
            a * (y₁ i + (y₀ i - x₀ i)) + b * (y₂ i + (y₀ i - x₀ i))
          have : (a + b) * (y₀ i - x₀ i) = y₀ i - x₀ i := by rw [hab, one_mul]
          linarith
        change -vε (a • y₁ + b • y₂ + (y₀ - x₀)) +
          (1 / ε) / 2 * euclSq (a • y₁ + b • y₂ + (y₀ - x₀)) ≤ _
        rw [hs]; exact hvε_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h2 : ConvexOn ℝ univ
        (fun y ↦ -(1 / ε) * dotProduct (y₀ - x₀) y - ((1 / ε) / 2) * euclSq (y₀ - x₀)) :=
      ⟨convex_univ, fun y₁ _ y₂ _ a b ha hb hab ↦ by
        change -(1 / ε) * dotProduct (y₀ - x₀) (a • y₁ + b • y₂) -
          (1 / ε) / 2 * euclSq (y₀ - x₀) ≤
          a * (-(1 / ε) * dotProduct (y₀ - x₀) y₁ - (1 / ε) / 2 * euclSq (y₀ - x₀)) +
          b * (-(1 / ε) * dotProduct (y₀ - x₀) y₂ - (1 / ε) / 2 * euclSq (y₀ - x₀))
        rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
        have : a * ((1 / ε) / 2 * euclSq (y₀ - x₀)) + b * ((1 / ε) / 2 * euclSq (y₀ - x₀)) =
            (1 / ε) / 2 * euclSq (y₀ - x₀) := by rw [← add_mul, hab, one_mul]
        linarith⟩
    exact h1.add h2
  have hvSh_cont : Continuous vSh := hvε_cont.comp (continuous_id.add continuous_const)
  have hmax_conv : ∀ x y : Fin n → ℝ, dist x x₀ ≤ 1 → dist y x₀ ≤ 1 →
      uε x - vSh y - (α' / 2) * euclSq (x - y) ≤
        uε x₀ - vSh x₀ - (α' / 2) * euclSq (x₀ - x₀) := by
    intro x y _ _
    obtain ⟨ξ, hξ⟩ := huε_att x
    obtain ⟨η, hη⟩ := hvε_att (y + (y₀ - x₀))
    have hv0 : vSh x₀ = v y₀ := by dsimp [vSh]; rw [show x₀ + (y₀ - x₀) = y₀ by abel, hvε_y0]
    have hdiff : x - y = (x - x₀) - ((y + (y₀ - x₀)) - y₀) := by abel
    have hv_val : -vε (y + (y₀ - x₀)) = vNS η - 1 / (2 * ε) * euclSq (y + (y₀ - x₀) - η) := by
      rw [← hvε_eq, ← hη]
    have hv_eq : vNS η = -vS η := by dsimp [vNS, vNeg, vS]; simp [neg_dotProduct]; ring
    simp only [sub_self, euclSq, zero_dotProduct, mul_zero, sub_zero]
    have h1 : uε x - vSh y =
        uS ξ - vS η - 1 / (2 * ε) * (euclSq (x - ξ) + euclSq (y + (y₀ - x₀) - η)) := by
      dsimp [vSh]; linarith [hξ, hv_val, hv_eq]
    rw [huε_x0, hv0, hdiff, h1]
    have hc := hcsq ξ η x (y + (y₀ - x₀))
    have hms := hmaxS ξ η
    dsimp only [euclSq] at hc hms ⊢
    linarith [hms, hc]
  obtain ⟨X, Y, hXuε, hYvSh, hblk, hYX⟩ :=
    crandall_ishii_semiconvex_semiconcave (c := 1 / ε) (α := α') (r := 1)
      (by positivity) hα' one_pos huε_conv hvSh_conv huε_cont hvSh_cont hmax_conv
  simp only [sub_self, smul_zero] at hXuε hYvSh
  have hXu : memSuperjet2Closure u x₀ p₀ X := by
    obtain ⟨xs, ps, Xs, hmem_j, hxs_l, _, hps_l, hXs_l⟩ := hXuε
    choose ξs hξ_att using fun k ↦ huε_att (xs k)
    obtain ⟨hξ_l, hu_l⟩ := att_seq_tendsto_of_gap hε hM hgap hu_bd hu_usc hslice_u hxs_l hξ_att
    exact ⟨ξs, fun k ↦ ps k + p₀, Xs,
      fun k ↦ (memSuperjet2_of_shifted_supConv hε hM hu_bd hu_usc (hξ_att k) (hmem_j k)).1,
      hξ_l, hu_l, by simpa using hps_l.add tendsto_const_nhds, hXs_l⟩
  have hYv : memSubjet2Closure v y₀ p₀ Y := by
    obtain ⟨ys', qs, Ys, hmem_j, hys'_l, _, hqs_l, hYs_l⟩ := hYvSh
    let ys : ℕ → Fin n → ℝ := fun k ↦ ys' k + (y₀ - x₀)
    have hys_l : Tendsto ys atTop (𝓝 y₀) := by
      have := hys'_l.add (tendsto_const_nhds (x := y₀ - x₀))
      simpa [show x₀ + (y₀ - x₀) = y₀ by abel] using this
    choose ηs hη_att using fun k ↦ hvε_att (ys k)
    obtain ⟨hη_l, hv_l⟩ := att_seq_tendsto_of_gap hε hM hgap hnv_bd hv_lsc.neg hslice_v
      hys_l hη_att
    have htr : ∀ k, memSuperjet2 vNeg (ηs k) (-qs k + -p₀) (-Ys k) ∧
        (-Ys k + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := fun k ↦ by
      have hjk : memSuperjet2 (supConv ε vNS) (ys k) (-qs k) (-Ys k) := by
        refine ⟨(hmem_j k).1.neg, fun η hη ↦ ?_⟩
        have hsh : Tendsto (fun z : Fin n → ℝ ↦ z - (y₀ - x₀)) (𝓝 (ys k)) (𝓝 (ys' k)) := by
          have := (tendsto_id (x := 𝓝 (ys k))).sub (tendsto_const_nhds (x := y₀ - x₀))
          simpa [ys] using this
        filter_upwards [hsh.eventually ((hmem_j k).2 η hη)] with z hz
        dsimp [vSh] at hz
        have h1 : z - (y₀ - x₀) + (y₀ - x₀) = z := by abel
        have h2 : z - (y₀ - x₀) - ys' k = z - ys k := by dsimp [ys]; abel
        rw [h1, h2] at hz; rw [hvε_eq z, hvε_eq (ys k)]
        simp only [ys, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hz ⊢
        linarith
      exact memSuperjet2_of_shifted_supConv hε hM hnv_bd hv_lsc.neg (hη_att k) hjk
    refine ⟨ηs, fun k ↦ -(-qs k + -p₀), fun k ↦ Ys k, fun k ↦ ?_, hη_l,
      by simpa [vNeg] using hv_l.neg,
      by simpa using (hqs_l.neg.add (tendsto_const_nhds (x := -p₀))).neg, hYs_l⟩
    refine ⟨(hmem_j k).1, fun η hη ↦ ((htr k).1.2 η hη).mono fun z hz ↦ ?_⟩
    simp only [vNeg, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hz ⊢
    linarith
  have hX_lb : (X + (1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    rw [← hε_inv]
    obtain ⟨xs, _, Xs, hmem_j, _, _, _, hXs_l⟩ := hXuε
    choose ξs hξ_att using fun k ↦ huε_att (xs k)
    have hpsd_s : ∀ k, (Xs k + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := fun k ↦
      (memSuperjet2_of_shifted_supConv hε hM hu_bd hu_usc (hξ_att k) (hmem_j k)).2
    have hX_symm : X.IsSymm :=
      (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
        hXs_l (Filter.Eventually.of_forall fun k ↦ (hmem_j k).1)
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨hX_symm.add (Matrix.isSymm_one.smul (1 / ε)), fun d ↦ ?_⟩
    have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
        star d ⬝ᵥ (M + (1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ)).mulVec d := by
      simp only [dotProduct, mulVec]; fun_prop
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp hXs_l)
      (Filter.Eventually.of_forall fun k ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd_s k)).2 d)
  have hY_ub : ((1 / δ + 2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ) - Y).PosSemidef := by
    rw [← hε_inv]
    obtain ⟨ys', qs, Ys, hmem_j, _, _, _, hYs_l⟩ := hYvSh
    choose ηs hη_att using fun k ↦ hvε_att (ys' k + (y₀ - x₀))
    have hpsd_s : ∀ k, ((1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ) - Ys k).PosSemidef := fun k ↦ by
      let yk := ys' k + (y₀ - x₀)
      have hjk : memSuperjet2 (supConv ε vNS) yk (-qs k) (-Ys k) := by
        refine ⟨(hmem_j k).1.neg, fun η hη ↦ ?_⟩
        have hsh : Tendsto (fun z : Fin n → ℝ ↦ z - (y₀ - x₀)) (𝓝 yk) (𝓝 (ys' k)) := by
          have := (tendsto_id (x := 𝓝 yk)).sub (tendsto_const_nhds (x := y₀ - x₀))
          simpa [yk] using this
        filter_upwards [hsh.eventually ((hmem_j k).2 η hη)] with z hz
        dsimp [vSh] at hz
        have h1 : z - (y₀ - x₀) + (y₀ - x₀) = z := by abel
        have h2 : z - (y₀ - x₀) - ys' k = z - yk := by dsimp [yk]; abel
        rw [h1, h2] at hz; rw [hvε_eq z, hvε_eq yk]
        simp only [yk, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hz ⊢
        linarith
      have hpsd := (memSuperjet2_of_shifted_supConv hε hM hnv_bd hv_lsc.neg (hη_att k) hjk).2
      convert hpsd using 1; ext i j; simp [sub_eq_add_neg, add_comm]
    have hY_symm : Y.IsSymm :=
      (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
        hYs_l (Filter.Eventually.of_forall fun k ↦ (hmem_j k).1)
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(Matrix.isSymm_one.smul (1 / ε)).sub hY_symm, fun d ↦ ?_⟩
    have hc : Continuous fun M : Matrix (Fin n) (Fin n) ℝ ↦
        star d ⬝ᵥ ((1 / ε) • (1 : Matrix (Fin n) (Fin n) ℝ) - M).mulVec d := by
      simp only [dotProduct, mulVec]; fun_prop
    exact ge_of_tendsto (hc.continuousAt.tendsto.comp hYs_l)
      (Filter.Eventually.of_forall fun k ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hpsd_s k)).2 d)
  exact ⟨X, Y, hXu, hYv, hblk, hX_lb, hY_ub, hYX⟩

@[deprecated (since := "2027-01-01")]
alias crandall_ishii_theorem_general := crandall_ishii_general

/-- **Unconditional Second-Order Elliptic Comparison Principle for Bounded u.s.c. / l.s.c.
Viscosity Solutions (Crandall–Ishii–Lions 1992, Theorem 3.3):**
eliminates **both** `hCI` and `C^{1,1}` (and semiconvexity!) completely using
`crandall_ishii_general` together with the zero-extension trick
`ũ x := if x ∈ K then u x else -M`, `ṽ y := if y ∈ K then v y else M`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.3, Comparison principle for bounded u.s.c./l.s.c. viscosity solutions"
  (relation := adapted)]
theorem second_order_comparison_no_hCI_usc
    {F : (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {γ M : ℝ} {ω : ℝ → ℝ}
    (hProp : IsStrictlyProperWith γ F)
    (hF_cont : Continuous fun p : (Fin n → ℝ) × ℝ × (Fin n → ℝ) × Matrix (Fin n) (Fin n) ℝ ↦
      F p.1 p.2.1 p.2.2.1 p.2.2.2)
    (hω_cont : ContinuousAt ω 0) (hω_zero : ω 0 = 0)
    (hStruct : ∀ (α : ℝ) (x y : Fin n → ℝ) (r : ℝ) (X Y : Matrix (Fin n) (Fin n) ℝ),
      0 < α →
      (Matrix.fromBlocks ((2 * α) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-((2 * α) • 1))
          (-((2 * α) • 1)) ((2 * α) • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef →
      F y r (α • (x - y)) Y - F x r (α • (x - y)) X ≤
        ω (α * euclSq (x - y) + euclNorm (x - y)))
    {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K) (hopen : IsOpen (K \ Γ))
    {u v : (Fin n → ℝ) → ℝ}
    (hM : 0 ≤ M) (hu_bd : ∀ x ∈ K, |u x| ≤ M) (hv_bd : ∀ y ∈ K, |v y| ≤ M)
    (hu_usc : UpperSemicontinuous u) (hv_lsc : LowerSemicontinuous v)
    (hbdy : ∀ x ∈ Γ, u x ≤ v x)
    (hsub : IsVisc2Subsolution F (K \ Γ) u)
    (hsup : IsVisc2Supersolution F (K \ Γ) v) :
    ∀ x ∈ K, u x ≤ v x := by
  classical
  -- Extend `u` by `-M - 1` and `v` by `M + 1` outside `K` so the global max stays inside `K`.
  set M' : ℝ := M + 1
  let uE : (Fin n → ℝ) → ℝ := fun x ↦ if x ∈ K then u x else -M'
  let vE : (Fin n → ℝ) → ℝ := fun y ↦ if y ∈ K then v y else M'
  have huE_bd : ∀ x, |uE x| ≤ M' := fun x ↦ by
    dsimp [uE]; split_ifs with hx
    · exact (hu_bd x hx).trans (by dsimp [M']; linarith)
    · rw [abs_neg, abs_of_pos (by dsimp [M']; linarith)]
  have hvE_bd : ∀ y, |vE y| ≤ M' := fun y ↦ by
    dsimp [vE]; split_ifs with hy
    · exact (hv_bd y hy).trans (by dsimp [M']; linarith)
    · rw [abs_of_pos (by dsimp [M']; linarith)]
  have huE_usc : UpperSemicontinuous uE := fun x y hlt ↦ by
    by_cases hx : x ∈ K
    · filter_upwards [hu_usc x y (by simpa [uE, hx] using hlt)] with z hz
      dsimp [uE]; split_ifs with hzk
      · exact hz
      · have h1 : -M' < u x := by
          dsimp [M']; linarith [(abs_le.mp (hu_bd x hx)).1]
        have h2 : u x < y := by simpa [uE, hx] using hlt
        linarith
    · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with z hz
      have : uE z = -M' := ite_eq_right hz
      rw [this]; simpa [uE, hx] using hlt
  have hvE_lsc : LowerSemicontinuous vE := fun x y hlt ↦ by
    by_cases hx : x ∈ K
    · filter_upwards [hv_lsc x y (by simpa [vE, hx] using hlt)] with z hz
      dsimp [vE]; split_ifs with hzk
      · exact hz
      · have h1 : v x < M' := by
          dsimp [M']; linarith [(abs_le.mp (hv_bd x hx)).2]
        have h2 : y < v x := by simpa [vE, hx] using hlt
        linarith
    · filter_upwards [hK.isClosed.isOpen_compl.mem_nhds hx] with z hz
      have : vE z = M' := ite_eq_right hz
      rw [this]; simpa [vE, hx] using hlt
  by_contra hbad; push Not at hbad
  obtain ⟨x₀, hx₀, hpos⟩ := hbad
  have hsup_uv_pos : 0 < u x₀ - v x₀ := by linarith
  -- For every `α ≥ 1`, maximize `u x - v y - (α / 2) * euclSq (x - y)` on compact `K ×ˢ K`.
  have hdoub : ∀ k : ℕ,
      let α : ℝ := (k : ℝ) + 1
      ∃ xk yk : Fin n → ℝ,
        xk ∈ K ∧ yk ∈ K ∧
        u x₀ - v x₀ ≤ u xk - v yk - (α / 2) * euclSq (xk - yk) ∧
        (∀ x y : Fin n → ℝ,
          uE x - vE y - (α / 2) * euclSq (x - y) ≤
            uE xk - vE yk - (α / 2) * euclSq (xk - yk)) := by
    intro k α
    let ψ : (Fin n → ℝ) × (Fin n → ℝ) → ℝ :=
      fun p ↦ u p.1 - v p.2 - (α / 2) * euclSq (p.1 - p.2)
    have hψ_usc : UpperSemicontinuous ψ := by
      have hpen : Continuous fun p : (Fin n → ℝ) × (Fin n → ℝ) ↦
          -(α / 2) * euclSq (p.1 - p.2) := by unfold euclSq dotProduct; fun_prop
      have : ψ = fun p ↦ (u p.1 + (-v p.2)) + -(α / 2) * euclSq (p.1 - p.2) := by
        funext p; dsimp [ψ]; ring
      rw [this]
      exact ((hu_usc.comp continuous_fst).add (hv_lsc.neg.comp continuous_snd)).add
        hpen.upperSemicontinuous
    have hneK : (K ×ˢ K).Nonempty := ⟨(x₀, x₀), ⟨hx₀, hx₀⟩⟩
    obtain ⟨pmax, ⟨hxk, hyk⟩, hmax_k⟩ := (hψ_usc.upperSemicontinuousOn (K ×ˢ K))
      |>.exists_isMaxOn hneK (hK.prod hK)
    set xk := pmax.1; set yk := pmax.2
    have hge0 : u x₀ - v x₀ ≤ u xk - v yk - (α / 2) * euclSq (xk - yk) := by
      have h : ψ (x₀, x₀) ≤ ψ (xk, yk) := hmax_k (show (x₀, x₀) ∈ K ×ˢ K from ⟨hx₀, hx₀⟩)
      have h0 : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
      dsimp only [ψ] at h; rw [h0, mul_zero, sub_zero] at h; exact h
    refine ⟨xk, yk, hxk, hyk, hge0, fun x y ↦ ?_⟩
    by_cases hxy : x ∈ K ∧ y ∈ K
    · have h := hmax_k (show (x, y) ∈ K ×ˢ K from hxy)
      simpa [uE, vE, hxk, hyk, hxy.1, hxy.2, ψ] using h
    · have hle_out : uE x - vE y ≤ 0 := by
        dsimp [uE, vE]
        by_cases hx : x ∈ K
        · have hy : y ∉ K := fun hy ↦ hxy ⟨hx, hy⟩
          rw [ite_eq_left hx, ite_eq_right hy]; dsimp [M']
          linarith [(abs_le.mp (hu_bd x hx)).2]
        · rw [ite_eq_right hx]; split_ifs with hy
          · dsimp [M']; linarith [(abs_le.mp (hv_bd y hy)).1]
          · dsimp [M']; linarith
      have hpen_nn : 0 ≤ (α / 2) * euclSq (x - y) :=
        mul_nonneg (by dsimp [α]; positivity) (euclSq_nonneg _)
      simp only [uE, vE, ite_eq_left hxk, ite_eq_left hyk]
      linarith
  choose xs ys hxK hyK hge hmaxE using hdoub
  -- Extract convergent subsequence `(xs (φ j), ys (φ j)) → (xbar, xbar) ∈ K × K`!
  obtain ⟨⟨xb, yb⟩, ⟨hxb, hyb⟩, φ, hφ_mono, hφ_lim⟩ :=
    (hK.prod hK).tendsto_subseq (x := fun k ↦ (xs k, ys k)) fun k ↦ ⟨hxK k, hyK k⟩
  have hxs_l : Tendsto (fun j ↦ xs (φ j)) atTop (𝓝 xb) := (continuous_fst.tendsto _).comp hφ_lim
  have hys_l : Tendsto (fun j ↦ ys (φ j)) atTop (𝓝 yb) := (continuous_snd.tendsto _).comp hφ_lim
  have hpen_bd : ∀ k : ℕ, ((k : ℝ) + 1) * euclSq (xs k - ys k) ≤ 4 * M := fun k ↦ by
    have h1 := hge k
    have h2 : u (xs k) - v (ys k) ≤ 2 * M := by
      linarith [(abs_le.mp (hu_bd (xs k) (hxK k))).2, (abs_le.mp (hv_bd (ys k) (hyK k))).1]
    have h3 : u x₀ - v x₀ > 0 := hsup_uv_pos
    linarith
  have hsq_lim : Tendsto (fun j ↦ euclSq (xs (φ j) - ys (φ j))) atTop (𝓝 0) :=
    squeeze_zero (fun j ↦ euclSq_nonneg _)
      (fun j ↦ (le_div_iff₀' (by positivity : (0 : ℝ) < (φ j : ℝ) + 1)).mpr (hpen_bd (φ j)))
      (show Tendsto (fun j ↦ (4 * M) / ((φ j : ℝ) + 1)) atTop (𝓝 0) from by
        have ht : Tendsto (fun j ↦ (4 * M) * (1 / ((φ j : ℝ) + 1))) atTop (𝓝 ((4 * M) * 0)) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            hφ_mono.tendsto_atTop).const_mul (4 * M)
        rw [mul_zero] at ht
        exact ht.congr fun j ↦ mul_one_div (4 * M) ((φ j : ℝ) + 1))
  have hxy_eq : xb = yb := by
    have hc : Continuous fun q : (Fin n → ℝ) × (Fin n → ℝ) ↦ euclSq (q.1 - q.2) := by
      unfold euclSq dotProduct; fun_prop
    have hlim := hc.continuousAt.tendsto.comp (hxs_l.prodMk_nhds hys_l)
    exact sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp (tendsto_nhds_unique hlim hsq_lim))
  subst hxy_eq
  -- Show `u xb - v xb > 0` (so `xb ∈ K \ Γ`!) and `((φ j : ℝ) + 1) * euclSq (xs - ys) → 0`!
  have hdiff_ge : u x₀ - v x₀ ≤ u xb - v xb := by
    by_contra hlt; push Not at hlt
    set η := ((u x₀ - v x₀) - (u xb - v xb)) / 3
    have hη : 0 < η := by dsimp [η]; linarith
    obtain ⟨j, hju, hjv⟩ := ((hxs_l.eventually (hu_usc xb (u xb + η) (by linarith))).and
      (hys_l.eventually (hv_lsc xb (v xb - η) (by linarith)))).exists
    have h1 := hge (φ j)
    have hpen_nn : 0 ≤ (((φ j : ℝ) + 1) / 2) * euclSq (xs (φ j) - ys (φ j)) :=
      mul_nonneg (by positivity) (euclSq_nonneg _)
    have hη_eq : 3 * η = (u x₀ - v x₀) - (u xb - v xb) := by dsimp [η]; ring
    linarith [hju, hjv, h1, hpen_nn, hη_eq]
  have hxb_int : xb ∈ K \ Γ := ⟨hxb, fun hmem ↦ by linarith [hbdy xb hmem]⟩
  -- Eventually `xs (φ j) ∈ K \ Γ` and `ys (φ j) ∈ K \ Γ`!
  have hev_int : ∀ᶠ j in atTop, xs (φ j) ∈ K \ Γ ∧ ys (φ j) ∈ K \ Γ :=
    (hxs_l.eventually (hopen.mem_nhds hxb_int)).and (hys_l.eventually (hopen.mem_nhds hxb_int))
  -- Also prove `lim (((φ j : ℝ) + 1) * euclSq (xs (φ j) - ys (φ j))) = 0`!
  have hpen_zero : Tendsto (fun j ↦ ((φ j : ℝ) + 1) * euclSq (xs (φ j) - ys (φ j)))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun j ↦ ((φ j : ℝ) + 1) * euclSq (xs (φ j) - ys (φ j)))
      ?_ ?_
    · exact Filter.Eventually.of_forall fun j ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (by positivity) (euclSq_nonneg _))]
    · rw [Metric.tendsto_atTop]; intro ε hε
      have hu_ev := hxs_l.eventually (hu_usc xb (u xb + ε / 8) (by linarith))
      have hv_ev := hys_l.eventually (hv_lsc xb (v xb - ε / 8) (by linarith))
      have hxb_ge : ∀ k : ℕ, u xb - v xb ≤ u (xs k) - v (ys k) -
          (((k : ℝ) + 1) / 2) * euclSq (xs k - ys k) := fun k ↦ by
        have h := hmaxE k xb xb
        have h0 : euclSq (xb - xb) = 0 := by simp [euclSq]
        dsimp only [uE, vE] at h
        rw [ite_eq_left hxb, ite_eq_left hxb, ite_eq_left (hxK k), ite_eq_left (hyK k),
          h0, mul_zero, sub_zero] at h
        exact h
      obtain ⟨J, hJ⟩ := Filter.eventually_atTop.mp (hu_ev.and hv_ev)
      refine ⟨J, fun j hj ↦ ?_⟩
      obtain ⟨hju, hjv⟩ := hJ j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (by positivity) (euclSq_nonneg _))]
      linarith [hxb_ge (φ j)]
  -- Apply `crandall_ishii_general` with `δ := 1 / (2 * α)` (`α' = 2 * α`).
  have hω_arg : Tendsto (fun j ↦ ((φ j : ℝ) + 1) * euclSq (xs (φ j) - ys (φ j)) +
      euclNorm (xs (φ j) - ys (φ j))) atTop (𝓝 0) := by
    have h2 : Tendsto (fun j ↦ euclNorm (xs (φ j) - ys (φ j))) atTop (𝓝 0) := by
      have : Tendsto (fun j ↦ Real.sqrt (euclSq (xs (φ j) - ys (φ j)))) atTop
          (𝓝 (Real.sqrt 0)) := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_lim
      simpa [euclNorm] using this
    simpa using hpen_zero.add h2
  have hω_ev : ∀ᶠ j in atTop,
      ω (((φ j : ℝ) + 1) * euclSq (xs (φ j) - ys (φ j)) +
        euclNorm (xs (φ j) - ys (φ j))) < γ * (u x₀ - v x₀) :=
    (hω_cont.tendsto.comp hω_arg).eventually (Iio_mem_nhds (by
      rw [hω_zero]; exact mul_pos hProp.1 hsup_uv_pos))
  obtain ⟨j, ⟨hxj_int, hyj_int⟩, hωj⟩ := (hev_int.and hω_ev).exists
  set α : ℝ := (φ j : ℝ) + 1
  have hα : 0 < α := by positivity
  set δ : ℝ := 1 / (2 * α)
  have hδ : 0 < δ := by positivity
  have hα'_eq : α + 2 * δ * α ^ 2 = 2 * α := by dsimp [δ]; field_simp [hα.ne']; ring
  obtain ⟨X, Y, hXuE, hYvE, hblk, _, _, _⟩ :=
    crandall_ishii_general (M := M') (α := α) (δ := δ)
      (by dsimp [M']; linarith) hα hδ huE_bd hvE_bd huE_usc hvE_lsc (hmaxE (φ j))
  have hXu : memSuperjet2Closure u (xs (φ j)) (α • (xs (φ j) - ys (φ j))) X := by
    obtain ⟨as, ps, Xs, hJ, ha, hu_l, hp, hX⟩ := hXuE
    have hK_ev : ∀ᶠ m in atTop, as m ∈ K \ Γ := ha.eventually (hopen.mem_nhds hxj_int)
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hK_ev
    refine ⟨fun m ↦ as (m + M0), fun m ↦ ps (m + M0), fun m ↦ Xs (m + M0), fun m ↦ ?_,
      ha.comp (tendsto_add_atTop_nat M0), ?_,
      hp.comp (tendsto_add_atTop_nat M0), hX.comp (tendsto_add_atTop_nat M0)⟩
    · have hm : as (m + M0) ∈ K \ Γ := hM0 _ (Nat.le_add_left _ _)
      refine ⟨(hJ _).1, fun η hη ↦ ?_⟩
      filter_upwards [(hJ _).2 η hη, hopen.mem_nhds hm] with z hz hzK
      simpa [uE, hm.1, hzK.1] using hz
    · have heq : (fun m ↦ u (as (m + M0))) = fun m ↦ uE (as (m + M0)) := funext fun m ↦ by
        simp [uE, (hM0 _ (Nat.le_add_left _ _)).1]
      rw [heq]
      have ht : Tendsto (fun m ↦ uE (as (m + M0))) atTop (𝓝 (uE (xs (φ j)))) :=
        hu_l.comp (tendsto_add_atTop_nat M0)
      simpa [uE, hxK (φ j)] using ht
  have hYv : memSubjet2Closure v (ys (φ j)) (α • (xs (φ j) - ys (φ j))) Y := by
    obtain ⟨bs, qs, Ys, hJ, hb, hv_l, hq, hY⟩ := hYvE
    have hK_ev : ∀ᶠ m in atTop, bs m ∈ K \ Γ := hb.eventually (hopen.mem_nhds hyj_int)
    obtain ⟨M0, hM0⟩ := Filter.eventually_atTop.mp hK_ev
    refine ⟨fun m ↦ bs (m + M0), fun m ↦ qs (m + M0), fun m ↦ Ys (m + M0), fun m ↦ ?_,
      hb.comp (tendsto_add_atTop_nat M0), ?_,
      hq.comp (tendsto_add_atTop_nat M0), hY.comp (tendsto_add_atTop_nat M0)⟩
    · have hm : bs (m + M0) ∈ K \ Γ := hM0 _ (Nat.le_add_left _ _)
      refine ⟨(hJ _).1, fun η hη ↦ ?_⟩
      filter_upwards [(hJ _).2 η hη, hopen.mem_nhds hm] with z hz hzK
      simpa [vE, hm.1, hzK.1] using hz
    · have heq : (fun m ↦ v (bs (m + M0))) = fun m ↦ vE (bs (m + M0)) := funext fun m ↦ by
        simp [vE, (hM0 _ (Nat.le_add_left _ _)).1]
      rw [heq]
      have ht : Tendsto (fun m ↦ vE (bs (m + M0))) atTop (𝓝 (vE (ys (φ j)))) :=
        hv_l.comp (tendsto_add_atTop_nat M0)
      simpa [vE, hyK (φ j)] using ht
  have hF1 : F (xs (φ j)) (u (xs (φ j))) (α • (xs (φ j) - ys (φ j))) X ≤ 0 := by
    obtain ⟨as, ps, Xs, hJ, ha, hu_l, hp, hX⟩ := hXu
    have hK_ev := ha.eventually (hopen.mem_nhds hxj_int)
    exact le_of_tendsto (hF_cont.continuousAt.tendsto.comp
        (ha.prodMk_nhds (hu_l.prodMk_nhds (hp.prodMk_nhds hX))))
      (hK_ev.mono fun m hm ↦ hsub (as m) hm (ps m) (Xs m) (hJ m))
  have hF2 : 0 ≤ F (ys (φ j)) (v (ys (φ j))) (α • (xs (φ j) - ys (φ j))) Y := by
    obtain ⟨bs, qs, Ys, hJ, hb, hv_l, hq, hY⟩ := hYv
    have hK_ev := hb.eventually (hopen.mem_nhds hyj_int)
    exact ge_of_tendsto (hF_cont.continuousAt.tendsto.comp
        (hb.prodMk_nhds (hv_l.prodMk_nhds (hq.prodMk_nhds hY))))
      (hK_ev.mono fun m hm ↦ hsup (bs m) hm (qs m) (Ys m) (hJ m))
  have hgap_uv : u x₀ - v x₀ ≤ u (xs (φ j)) - v (ys (φ j)) := by
    have h1 := hge (φ j)
    have hpen_nn : 0 ≤ (α / 2) * euclSq (xs (φ j) - ys (φ j)) :=
      mul_nonneg (by positivity) (euclSq_nonneg _)
    linarith
  have hprop_step := hProp.2 (xs (φ j)) (v (ys (φ j))) (u (xs (φ j)))
    (α • (xs (φ j) - ys (φ j))) X (by linarith)
  have hstruct_step := hStruct α (xs (φ j)) (ys (φ j)) (v (ys (φ j))) X Y
    hα (by rwa [hα'_eq] at hblk)
  nlinarith [hProp.1, hF1, hF2, hprop_step, hstruct_step, hωj, hgap_uv]

end GeneralCrandallIshiiTheorem

section CrandallIshiiTheoremOnSums

/-! ### Euclidean operator norm and block-diagonal coordinates -/

/-- Euclidean (`ℓ² → ℓ²`) operator norm of a real matrix `A : Matrix (Fin M) (Fin M) ℝ`. -/
noncomputable def euclOpNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : ℝ :=
  sSup { r : ℝ | ∃ v : Fin M → ℝ, euclSq v ≤ 1 ∧ r = euclNorm (A.mulVec v) }

theorem euclSq_mulVec_le_frobenius {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) :
    euclSq (A.mulVec v) ≤ (∑ i : Fin M, ∑ j : Fin M, A i j ^ 2) * euclSq v := by
  unfold euclSq dotProduct
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) v
  have h1 : (A.mulVec v i) * (A.mulVec v i) = (∑ j : Fin M, A i j * v j) ^ 2 := by
    simp only [mulVec, dotProduct, sq]
  have h2 : ∑ j : Fin M, v j ^ 2 = ∑ j : Fin M, v j * v j :=
    Finset.sum_congr rfl fun j _ ↦ sq (v j)
  rw [h1, ← h2]; exact hcs

private theorem euclOpNorm_bddAbove {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    BddAbove { r : ℝ | ∃ v : Fin M → ℝ, euclSq v ≤ 1 ∧ r = euclNorm (A.mulVec v) } := by
  refine ⟨Real.sqrt (∑ i : Fin M, ∑ j : Fin M, A i j ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  refine Real.sqrt_le_sqrt ?_
  have hf_nn : 0 ≤ ∑ i : Fin M, ∑ j : Fin M, A i j ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  exact (euclSq_mulVec_le_frobenius A v).trans (by nlinarith)

private theorem euclOpNorm_nonempty {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) :
    { r : ℝ | ∃ v : Fin M → ℝ, euclSq v ≤ 1 ∧ r = euclNorm (A.mulVec v) }.Nonempty :=
  ⟨0, 0, by simp [euclSq], by simp [euclNorm, euclSq]⟩

theorem euclOpNorm_nonneg {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) : 0 ≤ euclOpNorm A :=
  le_csSup (euclOpNorm_bddAbove A) ⟨0, by simp [euclSq], by simp [euclNorm, euclSq]⟩

theorem euclNorm_mulVec_le_euclOpNorm {M : ℕ} (A : Matrix (Fin M) (Fin M) ℝ) (v : Fin M → ℝ) :
    euclNorm (A.mulVec v) ≤ euclOpNorm A * euclNorm v := by
  by_cases hv : euclNorm v = 0
  · have hv0 : v = 0 := (euclSq_eq_zero_iff v).mp (by
      have := euclNorm_sq v; rw [hv, zero_pow (by norm_num)] at this; exact this.symm)
    subst hv0; simp [euclNorm, euclSq]
  · have hpos : 0 < euclNorm v := lt_of_le_of_ne (euclNorm_nonneg v) (Ne.symm hv)
    let w : Fin M → ℝ := (1 / euclNorm v) • v
    have hw_sq : euclSq w ≤ 1 := by
      have : euclSq w = (1 / euclNorm v) ^ 2 * euclSq v := by
        simp only [w, euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
      rw [this, ← euclNorm_sq]; field_simp [hpos.ne']; exact le_rfl
    have hmem : euclNorm (A.mulVec w) ≤ euclOpNorm A :=
      le_csSup (euclOpNorm_bddAbove A) ⟨w, hw_sq, rfl⟩
    have hsc : euclNorm (A.mulVec w) = euclNorm (A.mulVec v) / euclNorm v := by
      have hsq : euclSq (A.mulVec w) = (1 / euclNorm v) ^ 2 * euclSq (A.mulVec v) := by
        simp only [w, Matrix.mulVec_smul, euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]
        ring
      unfold euclNorm
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), one_div,
        ← div_eq_inv_mul]; rfl
    rw [hsc, div_le_iff₀ hpos] at hmem; exact hmem

theorem euclOpNorm_le_of_mulVec_le {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} {L : ℝ}
    (hL : 0 ≤ L) (hle : ∀ v : Fin M → ℝ, euclNorm (A.mulVec v) ≤ L * euclNorm v) :
    euclOpNorm A ≤ L := by
  refine csSup_le (euclOpNorm_nonempty A) ?_
  rintro r ⟨v, hv, rfl⟩
  have hvn : euclNorm v ≤ 1 := by
    rw [euclNorm]; exact (Real.sqrt_le_sqrt hv).trans_eq Real.sqrt_one
  exact (hle v).trans (by nlinarith)

theorem euclOpNorm_sub_posSemidef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hsym : A.IsSymm) :
    (euclOpNorm A • (1 : Matrix (Fin M) (Fin M) ℝ) - A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(Matrix.isSymm_one.smul _).sub hsym, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_sub, dotProduct_smul, smul_eq_mul]
  have hcs := (le_abs_self _).trans (abs_dotProduct_le_euclNorm v (A.mulVec v))
  have hbd := mul_le_mul_of_nonneg_left (euclNorm_mulVec_le_euclOpNorm A v) (euclNorm_nonneg v)
  have hsq : euclNorm v * (euclOpNorm A * euclNorm v) = euclOpNorm A * euclSq v := by
    rw [← euclNorm_sq]; ring
  change 0 ≤ euclOpNorm A * euclSq v - dotProduct v (A.mulVec v); linarith

theorem euclOpNorm_add_posSemidef {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hsym : A.IsSymm) :
    (euclOpNorm A • (1 : Matrix (Fin M) (Fin M) ℝ) + A).PosSemidef := by
  refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
    ⟨(Matrix.isSymm_one.smul _).add hsym, fun v ↦ ?_⟩
  simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    dotProduct_add, dotProduct_smul, smul_eq_mul]
  have hcs : -(euclNorm v * euclNorm (A.mulVec v)) ≤ dotProduct v (A.mulVec v) :=
    neg_le_of_abs_le (abs_dotProduct_le_euclNorm v (A.mulVec v))
  have hbd := mul_le_mul_of_nonneg_left (euclNorm_mulVec_le_euclOpNorm A v) (euclNorm_nonneg v)
  have hsq : euclNorm v * (euclOpNorm A * euclNorm v) = euclOpNorm A * euclSq v := by
    rw [← euclNorm_sq]; ring
  change 0 ≤ euclOpNorm A * euclSq v + dotProduct v (A.mulVec v); linarith

/-- Extract the `i`-th coordinate block of `z : Fin M → ℝ` along an equivalence `e`. -/
def blockGet {k M : ℕ} {N : Fin k → ℕ} (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    (i : Fin k) (z : Fin M → ℝ) : Fin (N i) → ℝ :=
  fun j ↦ z (e ⟨i, j⟩)

/-- Assemble coordinate blocks `x : ∀ i, Fin (N i) → ℝ` into `Fin M → ℝ` along `e`. -/
def blockPack {k M : ℕ} {N : Fin k → ℕ} (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    (x : ∀ i : Fin k, Fin (N i) → ℝ) : Fin M → ℝ :=
  fun a ↦ x (e.symm a).1 (e.symm a).2

/-- Block-diagonal matrix on `Fin M` assembled from blocks `X i` along `e`. -/
def blockDiagMat {k M : ℕ} {N : Fin k → ℕ} (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    (X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ) : Matrix (Fin M) (Fin M) ℝ :=
  (Matrix.blockDiagonal' X).reindex e e

private theorem blockGet_blockPack {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (x : ∀ i : Fin k, Fin (N i) → ℝ) (i : Fin k) :
    blockGet e i (blockPack e x) = x i := by
  funext j; dsimp only [blockGet, blockPack]; rw [e.symm_apply_apply]

private theorem blockPack_blockGet {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (z : Fin M → ℝ) :
    blockPack e (fun i ↦ blockGet e i z) = z := by
  funext a; dsimp only [blockGet, blockPack]; rw [Sigma.eta, e.apply_symm_apply]

private theorem blockGet_sub {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (i : Fin k) (z w : Fin M → ℝ) :
    blockGet e i (z - w) = blockGet e i z - blockGet e i w := rfl

private theorem dotProduct_block_eq_sum {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (a b : Fin M → ℝ) :
    dotProduct a b = ∑ i : Fin k, dotProduct (blockGet e i a) (blockGet e i b) := by
  simp only [dotProduct, blockGet]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]

private theorem euclSq_block_eq_sum {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (z : Fin M → ℝ) :
    euclSq z = ∑ i : Fin k, euclSq (blockGet e i z) :=
  dotProduct_block_eq_sum e z z

private theorem norm_blockGet_sub_le {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (i : Fin k) (z w : Fin M → ℝ) :
    ‖blockGet e i z - blockGet e i w‖ ≤ ‖z - w‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ norm_le_pi_norm (z - w) (e ⟨i, j⟩)

private theorem blockGet_mem_closedBall_of_mem {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) {z w : Fin M → ℝ} {r : ℝ}
    (hz : z ∈ Metric.closedBall w r) (i : Fin k) :
    blockGet e i z ∈ Metric.closedBall (blockGet e i w) r := by
  rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
  exact (norm_blockGet_sub_le e i z w).trans hz

private theorem blockGet_continuous {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (i : Fin k) :
    Continuous (blockGet e i) :=
  continuous_pi fun j ↦ continuous_apply (e ⟨i, j⟩)

private theorem blockDiagMat_isSymm {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    {X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ}
    (hX : ∀ i, (X i).IsSymm) : (blockDiagMat e X).IsSymm := by
  ext a b
  simp only [blockDiagMat, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.blockDiagonal'_apply]
  cases ha : e.symm a with | mk ia ja =>
  cases hb : e.symm b with | mk ib jb =>
  by_cases h : ib = ia
  · subst h
    simpa [Matrix.transpose_apply] using congrFun (congrFun (hX ib) ja) jb
  · simp [h, Ne.symm h]

private theorem quadForm_blockDiagMat {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    (X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ) (d : Fin M → ℝ) :
    quadForm (blockDiagMat e X) d = ∑ i : Fin k, quadForm (X i) (blockGet e i d) := by
  simp only [quadForm, dotProduct, mulVec, blockDiagMat, Matrix.reindex_apply,
    Matrix.submatrix_apply, blockGet]
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Equiv.symm_apply_apply]; congr 1
  rw [← Equiv.sum_comp e, Fintype.sum_sigma]
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun j' _ ↦ by simp [Matrix.blockDiagonal'_apply]
  · intro i' _ hi'
    exact Finset.sum_eq_zero fun j' _ ↦ by
      simp [Matrix.blockDiagonal'_apply, Ne.symm hi']
  · intro h; exact absurd (Finset.mem_univ i) h

private theorem vol_null_blockGet {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M) (i : Fin k)
    {s : Set (Fin (N i) → ℝ)} (hs : MeasureTheory.volume s = 0) :
    MeasureTheory.volume { z : Fin M → ℝ | blockGet e i z ∈ s } = 0 := by
  let p : Fin M → Prop := fun a ↦ (e.symm a).1 = i
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin M ↦ ℝ) p
  let eqL : Fin (N i) ≃ { a : Fin M // p a } :=
    { toFun := fun j ↦ ⟨e ⟨i, j⟩, by simp [p]⟩
      invFun := fun a ↦ a.2 ▸ (e.symm a.1).2
      left_inv := fun j ↦ by
        apply Fin.ext
        have hcast : ∀ (s : Σ l : Fin k, Fin (N l)) (h : s.1 = i),
            ((h ▸ s.2 : Fin (N i)) : ℕ) = (s.2 : ℕ) :=
          fun ⟨_, _⟩ h ↦ by subst h; rfl
        have h1 : (((show (e.symm (e ⟨i, j⟩)).1 = i by simp) ▸ (e.symm (e ⟨i, j⟩)).2 :
            Fin (N i)) : ℕ) = ((e.symm (e ⟨i, j⟩)).2 : ℕ) := hcast _ _
        have h2 : e.symm (e ⟨i, j⟩) = ⟨i, j⟩ := e.symm_apply_apply ⟨i, j⟩
        rw [h1, h2]
      right_inv := fun a ↦ by
        apply Subtype.ext
        have hcast : ∀ (s : Σ l : Fin k, Fin (N l)) (h : s.1 = i),
            (⟨i, h ▸ s.2⟩ : Σ l : Fin k, Fin (N l)) = s :=
          fun ⟨_, _⟩ h ↦ by subst h; rfl
        change e ⟨i, a.2 ▸ (e.symm a.1).2⟩ = a.1
        rw [hcast (e.symm a.1) a.2, e.apply_symm_apply] }
  let eL := MeasurableEquiv.piCongrLeft (fun _ : { a : Fin M // p a } ↦ ℝ) eqL
  have hmp1 := MeasureTheory.volume_preserving_piEquivPiSubtypeProd (fun _ : Fin M ↦ ℝ) p
  have hmpL := MeasureTheory.measurePreserving_piCongrLeft
    (fun _ : { a : Fin M // p a } ↦ (MeasureTheory.volume : MeasureTheory.Measure ℝ)) eqL
  have hL0 : MeasureTheory.volume (eL '' s) = 0 :=
    (hmpL.measure_preimage_emb eL.measurableEmbedding (eL '' s)).symm.trans (by
      rwa [Set.preimage_image_eq s eL.injective])
  have heq : { z : Fin M → ℝ | blockGet e i z ∈ s } = e1 ⁻¹' ((eL '' s) ×ˢ Set.univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_image]
    constructor
    · intro hz
      refine ⟨blockGet e i z, hz, ?_⟩
      funext a
      have ha : a = eqL (eqL.symm a) := (eqL.apply_symm_apply a).symm
      rw [ha, show eL = MeasurableEquiv.piCongrLeft (fun _ : { a : Fin M // p a } ↦ ℝ) eqL from rfl,
        MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      rfl
    · rintro ⟨x, hx, hxeq⟩
      have : blockGet e i z = x := by
        funext j
        have h := congrFun hxeq (eqL j)
        rw [show eL = MeasurableEquiv.piCongrLeft (fun _ : { a : Fin M // p a } ↦ ℝ) eqL from rfl,
          MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at h
        simpa [e1, eqL, blockGet, MeasurableEquiv.piEquivPiSubtypeProd] using h.symm
      rwa [this]
  rw [heq, hmp1.measure_preimage_emb e1.measurableEmbedding]
  change (MeasureTheory.volume.prod MeasureTheory.volume) ((eL '' s) ×ˢ Set.univ) = 0
  rw [MeasureTheory.Measure.prod_prod, hL0, zero_mul]

private theorem mat_entry_bd_of_quadForm {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hsym : A.IsSymm) (hdiag : ∀ w : Fin M → ℝ, |quadForm A w| ≤ B * euclSq w) :
    ∀ i j : Fin M, A i j ∈ Set.Icc (-(2 * B)) (2 * B) := by
  intro i j; rw [Set.mem_Icc, ← abs_le]
  have hi := hdiag (Pi.single i 1); have hj := hdiag (Pi.single j 1)
  have hij := hdiag (Pi.single i 1 + Pi.single j 1)
  have hsym_ij : A j i = A i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
  have heu_s : ∀ a : Fin M, euclSq (Pi.single a (1 : ℝ)) = 1 := fun a ↦ by
    simp [euclSq, dotProduct_single]
  by_cases heq : i = j
  · subst heq; rw [heu_s] at hi
    have : |A i i| ≤ B := by simpa [quadForm, mulVec_single, dotProduct_single] using hi
    linarith
  · have hq_s : ∀ a b : Fin M,
        dotProduct (Pi.single a (1 : ℝ)) (A.mulVec (Pi.single b (1 : ℝ))) = A a b := fun a b ↦ by
      simp [mulVec_single, single_dotProduct]
    have hpol : 2 * A i j = quadForm A (Pi.single i 1 + Pi.single j 1) -
        quadForm A (Pi.single i 1) - quadForm A (Pi.single j 1) := by
      simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hq_s, hsym_ij]; ring
    have heu_add : euclSq (Pi.single i (1 : ℝ) + Pi.single j 1) = 2 := by
      have hd1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = 0 := by
        simp [dotProduct_single, Ne.symm heq]
      have hd2 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) = 0 := by
        simp [dotProduct_single, heq]
      rw [euclSq, dotProduct_add, add_dotProduct, add_dotProduct, hd1, hd2,
        show dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 from heu_s i,
        show dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 from heu_s j]
      norm_num
    rw [heu_s] at hi hj; rw [heu_add] at hij
    have h1 := abs_sub (quadForm A (Pi.single i 1 + Pi.single j 1) -
      quadForm A (Pi.single i 1)) (quadForm A (Pi.single j 1))
    have h2 := abs_sub (quadForm A (Pi.single i 1 + Pi.single j 1)) (quadForm A (Pi.single i 1))
    have htri : |2 * A i j| ≤ 4 * B := by rw [hpol]; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith

/-! ### Compact-domain sup-convolution (`supConvOn`) -/

/-- Sup-convolution restricted to a set `K ⊆ Fin m → ℝ`. -/
noncomputable def supConvOn {m : ℕ} (K : Set (Fin m → ℝ)) (ε : ℝ)
    (u : (Fin m → ℝ) → ℝ) (x : Fin m → ℝ) : ℝ :=
  sSup ((fun ξ ↦ u ξ - 1 / (2 * ε) * euclSq (x - ξ)) '' K)

private theorem supConvOn_attained {m : ℕ} {K : Set (Fin m → ℝ)} {ε : ℝ} {u : (Fin m → ℝ) → ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) (hu_usc : UpperSemicontinuousOn u K)
    (x : Fin m → ℝ) :
    ∃ ξ ∈ K,
      (∀ z ∈ K, u z - 1 / (2 * ε) * euclSq (x - z) ≤ u ξ - 1 / (2 * ε) * euclSq (x - ξ)) ∧
      u ξ - 1 / (2 * ε) * euclSq (x - ξ) = supConvOn K ε u x := by
  have hpen : Continuous fun z : Fin m → ℝ ↦ -(1 / (2 * ε) * euclSq (x - z)) := by
    unfold euclSq dotProduct; fun_prop
  have hψ : UpperSemicontinuousOn (fun z ↦ u z - 1 / (2 * ε) * euclSq (x - z)) K := by
    have : (fun z ↦ u z - 1 / (2 * ε) * euclSq (x - z)) =
        fun z ↦ u z + -(1 / (2 * ε) * euclSq (x - z)) := funext fun z ↦ sub_eq_add_neg _ _
    rw [this]; exact hu_usc.add (hpen.upperSemicontinuous.upperSemicontinuousOn K)
  obtain ⟨ξ, hξK, hmax⟩ := hψ.exists_isMaxOn hK_ne hK_comp
  refine ⟨ξ, hξK, fun z hz ↦ hmax hz, ?_⟩
  refine le_antisymm ?_ ?_
  · exact le_csSup ⟨u ξ - 1 / (2 * ε) * euclSq (x - ξ), by
      rintro _ ⟨z, hz, rfl⟩; exact hmax hz⟩ ⟨ξ, hξK, rfl⟩
  · exact csSup_le (hK_ne.image _) (by rintro _ ⟨z, hz, rfl⟩; exact hmax hz)

private theorem supConvOn_isSemiconvex {m : ℕ} {K : Set (Fin m → ℝ)} {ε : ℝ}
    {u : (Fin m → ℝ) → ℝ} (hε : 0 < ε) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hu_usc : UpperSemicontinuousOn u K) :
    ConvexOn ℝ univ (fun x : Fin m → ℝ ↦ supConvOn K ε u x + 1 / (2 * ε) * euclSq x) := by
  have hbdd' : ∀ x : Fin m → ℝ,
      BddAbove ((fun z ↦ u z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) '' K) :=
    fun x ↦ by
      obtain ⟨ξ, _, hmax, _⟩ := supConvOn_attained (ε := ε) hK_comp hK_ne hu_usc x
      refine ⟨(u ξ - 1 / (2 * ε) * euclSq (x - ξ)) + 1 / (2 * ε) * euclSq x, ?_⟩
      rintro _ ⟨z, hz, rfl⟩
      have h1 := hmax z hz
      have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp] at h1
      have hsc : 1 / (2 * ε) * (euclSq x - 2 * dotProduct x z + euclSq z) =
          1 / (2 * ε) * euclSq x - 1 / ε * dotProduct x z + 1 / (2 * ε) * euclSq z := by
        field_simp [hε.ne']
      dsimp only; linarith
  have heq : ∀ x : Fin m → ℝ, supConvOn K ε u x + 1 / (2 * ε) * euclSq x =
      sSup ((fun z ↦ u z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) '' K) :=
    fun x ↦ by
      have hr : (fun z ↦ u z - 1 / (2 * ε) * euclSq (x - z)) '' K =
          (fun t ↦ t + -(1 / (2 * ε) * euclSq x)) ''
            ((fun z ↦ u z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z) '' K) := by
        ext t; simp only [Set.mem_image]; constructor
        · rintro ⟨z, hz, rfl⟩
          refine ⟨u z - 1 / (2 * ε) * euclSq z + (1 / ε) * dotProduct x z, ⟨z, hz, rfl⟩, ?_⟩
          have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hexp]; field_simp [hε.ne']; ring
        · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
          refine ⟨z, hz, ?_⟩
          have hexp : euclSq (x - z) = euclSq x - 2 * dotProduct x z + euclSq z := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [hexp]; field_simp [hε.ne']; ring
      rw [supConvOn, hr, sSup_image_add_const' _ (hK_ne.image _) (hbdd' x)]; ring
  refine ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
  change supConvOn K ε u (a • x₁ + b • x₂) + 1 / (2 * ε) * euclSq (a • x₁ + b • x₂) ≤
    a * (supConvOn K ε u x₁ + 1 / (2 * ε) * euclSq x₁) +
    b * (supConvOn K ε u x₂ + 1 / (2 * ε) * euclSq x₂)
  rw [heq, heq, heq]
  refine csSup_le (hK_ne.image _) ?_
  rintro _ ⟨z, hz, rfl⟩
  have h1 := le_csSup (hbdd' x₁) ⟨z, hz, rfl⟩
  have h2 := le_csSup (hbdd' x₂) ⟨z, hz, rfl⟩
  have hlin : (1 / ε) * dotProduct (a • x₁ + b • x₂) z =
      a * ((1 / ε) * dotProduct x₁ z) + b * ((1 / ε) * dotProduct x₂ z) := by
    rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]; ring
  have hcomb : a * (u z - 1 / (2 * ε) * euclSq z) + b * (u z - 1 / (2 * ε) * euclSq z) =
      u z - 1 / (2 * ε) * euclSq z := by rw [← add_mul, hab, one_mul]
  dsimp only; linarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb]

private theorem supConvOn_continuous {m : ℕ} {K : Set (Fin m → ℝ)} {ε : ℝ}
    {u : (Fin m → ℝ) → ℝ} (hε : 0 < ε) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hu_usc : UpperSemicontinuousOn u K) :
    Continuous (supConvOn K ε u) := by
  obtain ⟨ξ0, hR_bd⟩ := hK_comp.isBounded.subset_closedBall (0 : Fin m → ℝ)
  set R : ℝ := max ξ0 0
  have hR_mem : ∀ z ∈ K, euclNorm z ≤ Real.sqrt (Fintype.card (Fin m) : ℝ) * R := fun z hz ↦ by
    have h1 : ‖z‖ ≤ ξ0 := by simpa [Metric.mem_closedBall, dist_zero_right] using hR_bd hz
    have hn : ‖z‖ ≤ R := h1.trans (le_max_left _ _)
    exact (euclNorm_le_sqrt_card_mul_norm z).trans
      (mul_le_mul_of_nonneg_left hn (Real.sqrt_nonneg _))
  refine continuous_iff_continuousAt.mpr fun x ↦ ?_
  set S := Real.sqrt (Fintype.card (Fin m) : ℝ)
  set D := S * (‖x‖ + 1 + R)
  set L := (1 / ε) * S * (D + S)
  refine Metric.continuousAt_iff.mpr fun η hη ↦ ?_
  refine ⟨min 1 (η / (L + 1)), lt_min one_pos (by positivity), fun y hy ↦ ?_⟩
  have hdiff : ∀ a b : Fin m → ℝ, dist a x < 1 → dist b x < 1 →
      supConvOn K ε u a - supConvOn K ε u b ≤ L * ‖a - b‖ := fun a b ha hb ↦ by
    obtain ⟨ξ, hξK, _, hξ_eq⟩ := supConvOn_attained (ε := ε) hK_comp hK_ne hu_usc a
    obtain ⟨_, _, hbm, hb_eq⟩ := supConvOn_attained (ε := ε) hK_comp hK_ne hu_usc b
    have hle_b : u ξ - 1 / (2 * ε) * euclSq (b - ξ) ≤ supConvOn K ε u b :=
      (hbm ξ hξK).trans_eq hb_eq
    have ha_ξ : euclNorm (a - ξ) ≤ D := by
      have htri : euclNorm (a - ξ) ≤ euclNorm a + euclNorm ξ := by
        have hcs : euclSq (a - ξ) ≤ (euclNorm a + euclNorm ξ) ^ 2 := by
          have hexp : euclSq (a - ξ) = euclSq a - 2 * dotProduct a ξ + euclSq ξ := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hc : -(euclNorm a * euclNorm ξ) ≤ dotProduct a ξ :=
            neg_le_of_abs_le (abs_dotProduct_le_euclNorm a ξ)
          rw [hexp]; nlinarith [euclNorm_sq a, euclNorm_sq ξ]
        exact Real.sqrt_le_iff.mpr ⟨add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _), hcs⟩
      have han : ‖a‖ ≤ ‖x‖ + 1 := by
        rw [dist_eq_norm] at ha
        have h1 : ‖(a - x) + x‖ ≤ ‖a - x‖ + ‖x‖ := norm_add_le (a - x) x
        rw [sub_add_cancel] at h1; linarith
      have ha_e : euclNorm a ≤ S * (‖x‖ + 1) := (euclNorm_le_sqrt_card_mul_norm a).trans
        (mul_le_mul_of_nonneg_left han (Real.sqrt_nonneg _))
      exact htri.trans (by dsimp [D]; linarith [hR_mem ξ hξK])
    have hba_n : euclNorm (b - a) ≤ S * ‖a - b‖ := by
      rw [euclNorm_sub_comm]; exact euclNorm_le_sqrt_card_mul_norm _
    have hba_1 : euclNorm (b - a) ≤ 2 * S := by
      have : ‖a - b‖ ≤ 2 := by
        rw [dist_eq_norm] at ha hb
        calc ‖a - b‖ ≤ ‖a - x‖ + ‖x - b‖ := by
              simpa [sub_add_sub_cancel] using norm_add_le (a - x) (x - b)
          _ = ‖a - x‖ + ‖b - x‖ := by rw [norm_sub_rev x b]
          _ ≤ 2 := by linarith
      exact hba_n.trans (by nlinarith [Real.sqrt_nonneg (Fintype.card (Fin m) : ℝ)])
    have hexp : euclSq (b - ξ) - euclSq (a - ξ) =
        2 * dotProduct (b - a) (a - ξ) + euclSq (b - a) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : supConvOn K ε u a - supConvOn K ε u b ≤
        1 / (2 * ε) * (2 * dotProduct (b - a) (a - ξ) + euclSq (b - a)) := by
      rw [← hξ_eq, ← hexp]; linarith
    have h2 : 2 * dotProduct (b - a) (a - ξ) + euclSq (b - a) ≤
        2 * (euclNorm (b - a) * (D + S)) := by
      have hc := (le_abs_self _).trans (abs_dotProduct_le_euclNorm (b - a) (a - ξ))
      rw [← euclNorm_sq]; nlinarith [euclNorm_nonneg (b - a), ha_ξ, hba_1]
    have h3 := mul_le_mul_of_nonneg_left h2 (by positivity : 0 ≤ 1 / (2 * ε))
    have h4 : 1 / (2 * ε) * (2 * (euclNorm (b - a) * (D + S))) =
        (1 / ε) * (D + S) * euclNorm (b - a) := by field_simp [hε.ne']
    have h5 : (1 / ε) * (D + S) * euclNorm (b - a) ≤ L * ‖a - b‖ := by
      have hds_nn : 0 ≤ (1 / ε) * (D + S) :=
        mul_nonneg (by positivity) (add_nonneg (by dsimp [D]; positivity) (Real.sqrt_nonneg _))
      have hm := mul_le_mul_of_nonneg_left hba_n hds_nn
      dsimp [L]; linarith
    exact h1.trans (h3.trans (h4.le.trans h5))
  rw [Real.dist_eq, abs_lt]
  have hy1 : dist y x < 1 := hy.trans_le (min_le_left _ _)
  have hL_lt : L * ‖y - x‖ < η := by
    have h2 : dist y x < η / (L + 1) := hy.trans_le (min_le_right _ _)
    rw [dist_eq_norm] at h2
    have hL_nn : 0 ≤ L := by dsimp [L, D]; positivity
    calc L * ‖y - x‖ ≤ (L + 1) * ‖y - x‖ := by nlinarith [norm_nonneg (y - x)]
      _ < (L + 1) * (η / (L + 1)) := by nlinarith
      _ = η := mul_div_cancel₀ η (by positivity)
  have h1 := hdiff y x hy1 (by simp)
  have h2 := hdiff x y (by simp) hy1
  rw [norm_sub_rev x y] at h2
  constructor <;> linarith

private theorem memSuperjet2_of_supConvOn {m : ℕ} {K : Set (Fin m → ℝ)} {ε : ℝ}
    {u : (Fin m → ℝ) → ℝ} {x ξ p : Fin m → ℝ} {X : Matrix (Fin m) (Fin m) ℝ}
    (hε : 0 < ε) (hK_comp : IsCompact K) (hK_ne : K.Nonempty)
    (hu_usc : UpperSemicontinuousOn u K) (hξK : ξ ∈ K)
    (hatt : u ξ - 1 / (2 * ε) * euclSq (x - ξ) = supConvOn K ε u x)
    (hjet : memSuperjet2 (supConvOn K ε u) x p X) :
    (X + (1 / ε) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef ∧
      (K ∈ 𝓝 ξ → memSuperjet2 u ξ p X) := by
  have hsub : memSubjet2 (supConvOn K ε u) x ((1 / ε) • (ξ - x)) (-(1 / ε) • 1) := by
    refine ⟨Matrix.isSymm_one.smul (-(1 / ε)), fun η hη ↦ Filter.Eventually.of_forall fun z ↦ ?_⟩
    obtain ⟨_, _, hzm, hz_eq⟩ := supConvOn_attained (ε := ε) hK_comp hK_ne hu_usc z
    have hle : u ξ - 1 / (2 * ε) * euclSq (z - ξ) ≤ supConvOn K ε u z :=
      (hzm ξ hξK).trans_eq hz_eq
    have hexp : euclSq (z - ξ) =
        euclSq (x - ξ) + 2 * dotProduct (x - ξ) (z - x) + euclSq (z - x) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdp : dotProduct ((1 / ε) • (ξ - x)) (z - x) = -(1 / ε) * dotProduct (x - ξ) (z - x) := by
      rw [smul_dotProduct, smul_eq_mul, show ξ - x = -(x - ξ) by abel, neg_dotProduct]; ring
    have hqf : quadForm (-(1 / ε) • (1 : Matrix (Fin m) (Fin m) ℝ)) (z - x) =
        -(1 / ε) * euclSq (z - x) := by
      simp only [quadForm, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
        smul_eq_mul, euclSq]
    have hhalf : (1 / 2 : ℝ) * (-(1 / ε) * euclSq (z - x)) = -(1 / (2 * ε)) * euclSq (z - x) := by
      field_simp [hε.ne']
    have hscale : 1 / (2 * ε) * euclSq (z - ξ) =
        1 / (2 * ε) * euclSq (x - ξ) + 1 / ε * dotProduct (x - ξ) (z - x) +
        1 / (2 * ε) * euclSq (z - x) := by rw [hexp]; field_simp [hε.ne']
    have hnn : 0 ≤ η * euclSq (z - x) := mul_nonneg hη.le (euclSq_nonneg _)
    rw [hdp, hqf, hhalf, ← hatt]; linarith [hscale, hle, hnn]
  obtain ⟨_, hpsd⟩ := jet2_order_of_mem hjet hsub
  have hpsd' : (X + (1 / ε) • (1 : Matrix (Fin m) (Fin m) ℝ)).PosSemidef := by
    convert hpsd using 1; ext i j; simp [sub_eq_add_neg]
  refine ⟨hpsd', fun hK_nhds ↦ ⟨hjet.1, fun η hη ↦ ?_⟩⟩
  have hshift : Tendsto (fun z : Fin m → ℝ ↦ z + (x - ξ)) (𝓝 ξ) (𝓝 x) := by
    simpa using (tendsto_id (x := 𝓝 ξ)).add (tendsto_const_nhds (x := x - ξ))
  filter_upwards [hshift.eventually (hjet.2 η hη), hK_nhds] with z hz hzK
  have hd : z + (x - ξ) - x = z - ξ := by abel
  rw [hd] at hz
  obtain ⟨_, _, hwm, hweq⟩ := supConvOn_attained (ε := ε) hK_comp hK_ne hu_usc (z + (x - ξ))
  have hle_z : u z - 1 / (2 * ε) * euclSq (x - ξ) ≤ supConvOn K ε u (z + (x - ξ)) := by
    rw [← hweq]; have h := hwm z hzK
    rwa [show z + (x - ξ) - z = x - ξ by abel] at h
  rw [← hatt] at hz; linarith

/-! ### Quadratic matrix inequality for CIL Theorem 3.2 -/

private theorem dotProduct_symm_mulVec {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} (hA : A.IsSymm)
    (u v : Fin M → ℝ) : dotProduct u (A.mulVec v) = dotProduct v (A.mulVec u) := by
  simp only [dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : A j i = A i j := by simpa [Matrix.transpose_apply] using congrFun (congrFun hA i) j
  rw [hij]; ring

private theorem cil_quadratic_upper_bound {M : ℕ} {A : Matrix (Fin M) (Fin M) ℝ} {L ε γ : ℝ}
    (hAsymm : A.IsSymm) (hε : 0 < ε)
    (hLA : (L • (1 : Matrix (Fin M) (Fin M) ℝ) - A).PosSemidef)
    (x ξ : Fin M → ℝ) :
    let B := A + γ • (1 : Matrix (Fin M) (Fin M) ℝ)
    let lam := ε / (1 + ε * (L + 2 * γ))
    (1 / 2 : ℝ) * quadForm B ξ - 1 / (2 * lam) * euclSq (x - ξ) +
        (γ / 2) * euclSq (x - ξ) ≤
      (1 / 2 : ℝ) * quadForm (B + ε • (B * B)) x := by
  intro B lam
  have hBsym : B.IsSymm := hAsymm.add (Matrix.isSymm_one.smul γ)
  set h : Fin M → ℝ := ξ - x
  have hξ_eq : ξ = x + h := by dsimp [h]; abel
  have heu_h : euclSq (x - ξ) = euclSq h := by rw [euclSq_sub_comm]
  have hquad_exp : quadForm B ξ =
      quadForm B x + 2 * dotProduct (B.mulVec x) h + quadForm B h := by
    rw [hξ_eq]; unfold quadForm
    rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_symm_mulVec hBsym h x, dotProduct_symm_mulVec hBsym x h,
      dotProduct_comm (B.mulVec x) h]
    ring
  have hquad_sq : quadForm (B * B) x = euclSq (B.mulVec x) := by
    unfold quadForm euclSq
    rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec hBsym x (B.mulVec x)]
  have hquad_D : quadForm (B + ε • (B * B)) x = quadForm B x + ε * euclSq (B.mulVec x) := by
    unfold quadForm
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul,
      show dotProduct x ((B * B).mulVec x) = euclSq (B.mulVec x) from hquad_sq]
  have hquad_B_h : quadForm B h = quadForm A h + γ * euclSq h := by
    simp only [B, quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_add, dotProduct_smul, smul_eq_mul, euclSq]
  have hlam_inv : 1 / lam = 1 / ε + (L + 2 * γ) := by dsimp [lam]; field_simp [hε.ne']
  have hscale : 1 / (2 * lam) = (1 / 2 : ℝ) * (1 / lam) := by ring
  have hsq_nn : 0 ≤ ε * euclSq (B.mulVec x - (1 / ε) • h) :=
    mul_nonneg hε.le (euclSq_nonneg _)
  have hsq_exp : ε * euclSq (B.mulVec x - (1 / ε) • h) =
      ε * euclSq (B.mulVec x) - 2 * dotProduct (B.mulVec x) h + (1 / ε) * euclSq h := by
    have : euclSq (B.mulVec x - (1 / ε) • h) =
        euclSq (B.mulVec x) - 2 * (1 / ε) * dotProduct (B.mulVec x) h +
        (1 / ε) ^ 2 * euclSq h := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [this]; field_simp [hε.ne']
  have hLA_nn : 0 ≤ L * euclSq h - quadForm A h := by
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hLA).2 h
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      dotProduct_sub, dotProduct_smul, smul_eq_mul] at h1
    exact h1
  rw [heu_h, hquad_exp, hquad_D, hquad_B_h, hscale, hlam_inv]
  linarith [hsq_nn, hsq_exp, hLA_nn]

/-! ### Second-order Taylor expansion for `ContDiffAt ℝ 2` -/

/-- At any point where `φ : (Fin M → ℝ) → ℝ` is `C²`, its gradient `p` and symmetric Hessian
matrix `A` satisfy both `memSuperjet2 φ x₀ p A` and `memSubjet2 φ x₀ p A`. -/
private theorem taylor2_of_contDiffAt_two {M : ℕ} {φ : (Fin M → ℝ) → ℝ} {x₀ : Fin M → ℝ}
    (hφ : ContDiffAt ℝ 2 φ x₀) :
    let L₁ := fderiv ℝ φ x₀
    let L₂ := fderiv ℝ (fderiv ℝ φ) x₀
    let p : Fin M → ℝ := fun i ↦ L₁ (Pi.single i 1)
    let A : Matrix (Fin M) (Fin M) ℝ := Matrix.of fun i j ↦ L₂ (Pi.single i 1) (Pi.single j 1)
    A.IsSymm ∧ memSuperjet2 φ x₀ p A ∧ memSubjet2 φ x₀ p A := by
  intro L₁ L₂ p A
  have hsymL2 : ∀ u v : Fin M → ℝ, L₂ u v = L₂ v u := fun u v ↦
    hφ.isSymmSndFDerivAt (by norm_num : minSmoothness ℝ 2 ≤ 2) u v
  have hAsymm : A.IsSymm := by
    ext i j; simp only [A, Matrix.transpose_apply, Matrix.of_apply]; exact hsymL2 _ _
  have hL1_eq : ∀ v : Fin M → ℝ, L₁ v = dotProduct p v := fun v ↦ by
    have hv : v = ∑ i : Fin M, v i • Pi.single i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv, map_sum]
    simp only [dotProduct, p, map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  have hL2_eq : ∀ v : Fin M → ℝ, L₂ v v = quadForm A v := fun v ↦ by
    have hv : v = ∑ i : Fin M, v i • Pi.single i (1 : ℝ) := by
      funext j; simp [Finset.sum_apply, Pi.single_apply]
    calc L₂ v v
        = L₂ (∑ i : Fin M, v i • Pi.single i (1 : ℝ)) v := by
            conv_lhs => arg 1; arg 2; rw [hv]
      _ = ∑ i : Fin M, v i * L₂ (Pi.single i (1 : ℝ)) v := by
            rw [map_sum, _root_.sum_apply]
            exact Finset.sum_congr rfl fun i _ ↦ by
              rw [map_smul, _root_.smul_apply, smul_eq_mul]
      _ = ∑ i : Fin M, v i *
            ∑ j : Fin M, v j * L₂ (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; conv_lhs => rw [hv, map_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul]
      _ = quadForm A v := by
            simp only [quadForm, dotProduct, mulVec, A, Matrix.of_apply]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            congr 1; exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let R : (Fin M → ℝ) → ℝ := fun x ↦
    φ x - φ x₀ - L₁ (x - x₀) - (1 / 2 : ℝ) * L₂ (x - x₀) (x - x₀)
  have hR0 : R x₀ = 0 := by simp [R]
  have hf_diff : ∀ᶠ x in 𝓝 x₀, DifferentiableAt ℝ φ x :=
    (hφ.eventually (by norm_num)).mono fun x hx ↦ hx.differentiableAt (by norm_num)
  have hfd_L2 : HasFDerivAt (fderiv ℝ φ) L₂ x₀ :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num) |>.hasFDerivAt
  have hR_deriv : ∀ x : Fin M → ℝ, DifferentiableAt ℝ φ x →
      HasFDerivAt R (fderiv ℝ φ x - L₁ - L₂ (x - x₀)) x := fun x hx ↦ by
    have h1 : HasFDerivAt φ (fderiv ℝ φ x) x := hx.hasFDerivAt
    have hsub : HasFDerivAt (fun y : Fin M → ℝ ↦ y - x₀) (ContinuousLinearMap.id ℝ _) x :=
      (hasFDerivAt_id x).sub_const x₀
    have h2 : HasFDerivAt (fun y ↦ L₁ (y - x₀)) L₁ x := by
      have hc := L₁.hasFDerivAt.comp x hsub
      simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hc
    have h3 : HasFDerivAt (fun y ↦ (1 / 2 : ℝ) * L₂ (y - x₀) (y - x₀)) (L₂ (x - x₀)) x := by
      have hL : HasFDerivAt (fun y ↦ L₂ (y - x₀)) L₂ x := by
        have hc := L₂.hasFDerivAt.comp x hsub
        simpa [Function.comp_def, ContinuousLinearMap.comp_id] using hc
      have hclm := (hL.clm_apply hsub).const_mul (1 / 2 : ℝ)
      have hfd_eq : (1 / 2 : ℝ) • ((L₂ (x - x₀)).comp (ContinuousLinearMap.id ℝ _) +
          (L₂.flip (x - x₀))) = L₂ (x - x₀) := by
        ext v
        simp only [_root_.smul_apply, _root_.add_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.id_apply, smul_eq_mul, ContinuousLinearMap.flip_apply]
        rw [hsymL2 v (x - x₀)]; ring
      rw [← hfd_eq]; exact hclm
    exact ((h1.sub_const (φ x₀)).sub h2).sub h3
  have hbound : ∀ η > 0, ∀ᶠ x in 𝓝 x₀, |R x| ≤ η * euclSq (x - x₀) := fun η hη ↦ by
    have ho : ∀ᶠ x in 𝓝 x₀, ‖fderiv ℝ φ x - fderiv ℝ φ x₀ - L₂ (x - x₀)‖ ≤ η * ‖x - x₀‖ :=
      hfd_L2.isLittleO.bound hη
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.mp (hf_diff.and ho)
    filter_upwards [Metric.ball_mem_nhds x₀ hδ] with x hx
    have hx_lt : ‖x - x₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hx
    have hs_sub : Metric.closedBall x₀ ‖x - x₀‖ ⊆ Metric.ball x₀ δ := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy
      rw [Metric.mem_ball, dist_eq_norm]; exact hy.trans_lt hx_lt
    have hmvt := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := R) (f' := fun y ↦ fderiv ℝ φ y - L₁ - L₂ (y - x₀))
      (s := Metric.closedBall x₀ ‖x - x₀‖) (C := η * ‖x - x₀‖)
      (x := x₀) (y := x)
      (fun y hy ↦ (hR_deriv y (hball y (hs_sub hy)).1).hasFDerivWithinAt)
      (fun y hy ↦ by
        have hy_o : ‖fderiv ℝ φ y - L₁ - L₂ (y - x₀)‖ ≤ η * ‖y - x₀‖ := (hball y (hs_sub hy)).2
        have hy_n : ‖y - x₀‖ ≤ ‖x - x₀‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
        exact hy_o.trans (mul_le_mul_of_nonneg_left hy_n hη.le))
      (convex_closedBall x₀ ‖x - x₀‖)
      (Metric.mem_closedBall_self (norm_nonneg _))
      (by simp [Metric.mem_closedBall, dist_eq_norm])
    rw [hR0, sub_zero, Real.norm_eq_abs] at hmvt
    have hnsq : ‖x - x₀‖ ^ 2 ≤ euclSq (x - x₀) := by
      rw [← euclNorm_sq]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclNorm _) 2
    exact hmvt.trans (by nlinarith)
  refine ⟨hAsymm, ⟨hAsymm, fun η hη ↦ ?_⟩, ⟨hAsymm, fun η hη ↦ ?_⟩⟩
  · filter_upwards [hbound η hη] with x hx
    have hle := (abs_le.mp hx).2
    dsimp only [R] at hle; rw [hL1_eq, hL2_eq] at hle; linarith
  · filter_upwards [hbound η hη] with x hx
    have hge := (abs_le.mp hx).1
    dsimp only [R] at hge; rw [hL1_eq, hL2_eq] at hge; linarith

/-! ### Full Crandall–Ishii–Lions (1992) Theorem 3.2 (Theorem on Sums) -/

/-- **Full Crandall–Ishii–Lions Theorem 3.2 (Theorem on Sums) under a second-order upper jet
on `φ` and arbitrary upper-bound constant `L ≥ 0` with `L • 1 - A ⪰ 0`.**

This works for arbitrary `k : ℕ`, arbitrary heterogeneous block dimensions `N : Fin k → ℕ`
(along any block equivalence `e : (Σ i : Fin k, Fin (N i)) ≃ Fin M`), arbitrary functions `u i`
upper-semicontinuous on `closedBall (blockGet e i x₀) r` (NO global boundedness, NO `C^{1,1}`,
NO semiconvexity), and arbitrary `ε > 0`. -/
theorem crandall_ishii_sums_of_superjet2 {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    {u : ∀ i : Fin k, (Fin (N i) → ℝ) → ℝ}
    {φ : (Fin M → ℝ) → ℝ} {x₀ p : Fin M → ℝ} {A : Matrix (Fin M) (Fin M) ℝ}
    {L ε r : ℝ} (hr : 0 < r) (hL : 0 ≤ L) (hε : 0 < ε)
    (hLA : (L • (1 : Matrix (Fin M) (Fin M) ℝ) - A).PosSemidef)
    (hu_usc : ∀ i : Fin k, UpperSemicontinuousOn (u i) (Metric.closedBall (blockGet e i x₀) r))
    (hφ_sup : memSuperjet2 φ x₀ p A)
    (hmax : ∀ x ∈ Metric.closedBall x₀ r,
      (∑ i : Fin k, u i (blockGet e i x)) - φ x ≤
        (∑ i : Fin k, u i (blockGet e i x₀)) - φ x₀) :
    ∃ X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ,
      (∀ i : Fin k, memSuperjet2Closure (u i) (blockGet e i x₀) (blockGet e i p) (X i)) ∧
      (blockDiagMat e X + (1 / ε + L) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef ∧
      (A + ε • (A * A) - blockDiagMat e X).PosSemidef := by
  have hAsymm : A.IsSymm := hφ_sup.1
  -- Step 1: For every `t : ℕ`, run the smoothed Alexandrov–Jensen step at `γ = 1 / (t + 1)`.
  have happrox : ∀ t : ℕ,
      let γ : ℝ := 1 / ((t : ℝ) + 1)
      let B : Matrix (Fin M) (Fin M) ℝ := A + γ • 1
      let D : Matrix (Fin M) (Fin M) ℝ := B + ε • (B * B)
      ∃ (ξs : ∀ i : Fin k, Fin (N i) → ℝ)
        (qs : ∀ i : Fin k, Fin (N i) → ℝ)
        (Xs : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ),
        (∀ i, memSuperjet2 (u i) (ξs i) (qs i) (Xs i)) ∧
        (∀ i, dist (ξs i) (blockGet e i x₀) < γ) ∧
        (∀ i, |u i (ξs i) - u i (blockGet e i x₀)| < γ) ∧
        (∀ i, dist (qs i) (blockGet e i p) < γ) ∧
        (blockDiagMat e Xs + (1 / ε + L + 2 * γ) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef ∧
        (D + γ • (1 : Matrix (Fin M) (Fin M) ℝ) - blockDiagMat e Xs).PosSemidef := by
    intro t γ B D
    have hγ : 0 < γ := by positivity
    have hBsym : B.IsSymm := hAsymm.add (Matrix.isSymm_one.smul γ)
    have hDsym : D.IsSymm := hBsym.add ((show (B * B).IsSymm by
      change (B * B)ᵀ = B * B; rw [Matrix.transpose_mul, hBsym.eq]).smul ε)
    -- Choose `rγ ∈ (0, r / 2]` so `φ` satisfies the `γ`-relaxed quadratic upper bound.
    obtain ⟨ρ, hρ_pos, hρ⟩ := Metric.eventually_nhds_iff_ball.mp (hφ_sup.2 (γ / 2) (by positivity))
    set rγ : ℝ := min (r / 2) (ρ / 2)
    have hrγ : 0 < rγ := lt_min (by positivity) (by positivity)
    have hrγ_lt_r : rγ < r := (min_le_left _ _).trans_lt (by linarith)
    have hrγ_lt_ρ : rγ < ρ := (min_le_right _ _).trans_lt (by linarith)
    -- Translate & tilt `u i` to `uBar i` centered at `0`.
    let uBar : ∀ i : Fin k, (Fin (N i) → ℝ) → ℝ := fun i ξ ↦
      u i (ξ + blockGet e i x₀) - u i (blockGet e i x₀) - dotProduct (blockGet e i p) ξ
    have huBar_0 : ∀ i, uBar i 0 = 0 := fun i ↦ by simp [uBar]
    let Kset : ∀ i : Fin k, Set (Fin (N i) → ℝ) := fun i ↦ Metric.closedBall 0 rγ
    have hK_comp : ∀ i, IsCompact (Kset i) := fun _ ↦ isCompact_closedBall 0 rγ
    have hK_ne : ∀ i, (Kset i).Nonempty := fun _ ↦ ⟨0, Metric.mem_closedBall_self hrγ.le⟩
    have huBar_usc : ∀ i, UpperSemicontinuousOn (uBar i) (Kset i) := fun i ↦ by
      have hsh : Continuous (fun ξ : Fin (N i) → ℝ ↦ ξ + blockGet e i x₀) :=
        continuous_id.add continuous_const
      have hmap : Set.MapsTo (fun ξ ↦ ξ + blockGet e i x₀) (Kset i)
          (Metric.closedBall (blockGet e i x₀) r) := fun ξ hξ ↦ by
        simp only [Kset, Metric.mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_right]
          at hξ ⊢
        exact hξ.trans hrγ_lt_r.le
      have h1 : UpperSemicontinuousOn (fun ξ ↦ u i (ξ + blockGet e i x₀)) (Kset i) :=
        (hu_usc i).comp hsh.continuousOn hmap
      have h2 : Continuous (fun ξ : Fin (N i) → ℝ ↦
          -u i (blockGet e i x₀) - dotProduct (blockGet e i p) ξ) := by
        unfold dotProduct; fun_prop
      have heq : uBar i = fun ξ ↦ u i (ξ + blockGet e i x₀) +
          (-u i (blockGet e i x₀) - dotProduct (blockGet e i p) ξ) := by
        funext ξ; dsimp [uBar]; ring
      rw [heq]; exact h1.add (h2.upperSemicontinuous.upperSemicontinuousOn (Kset i))
    -- Choose clamp `-K < 0` so `v i ξ := max (uBar i ξ) (-K)` preserves `∑ v i ≤ ½ ⟨B ξ, ξ⟩`.
    have hUi : ∀ i, ∃ U : ℝ, 0 ≤ U ∧ ∀ ξ ∈ Kset i, uBar i ξ ≤ U := fun i ↦ by
      obtain ⟨ξm, _, hm⟩ := (huBar_usc i).exists_isMaxOn (hK_ne i) (hK_comp i)
      exact ⟨max (uBar i ξm) 0, le_max_right _ _, fun ξ hξ ↦ (hm hξ).trans (le_max_left _ _)⟩
    choose U hU_nn hU_bd using hUi
    have hB_cont : Continuous (fun y : Fin M → ℝ ↦ (1 / 2 : ℝ) * quadForm B y) := by
      unfold quadForm dotProduct mulVec; fun_prop
    obtain ⟨ym, _, hB_min⟩ := (isCompact_closedBall (0 : Fin M → ℝ) rγ).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hrγ.le⟩ hB_cont.continuousOn
    set Bmin : ℝ := (1 / 2 : ℝ) * quadForm B ym
    set Kclamp : ℝ := (∑ i : Fin k, U i) - min Bmin 0 + 1
    have hKclamp_pos : 0 < Kclamp := by
      have hs : 0 ≤ ∑ i : Fin k, U i := Finset.sum_nonneg fun i _ ↦ hU_nn i
      dsimp [Kclamp]; linarith [min_le_right Bmin 0]
    let v : ∀ i : Fin k, (Fin (N i) → ℝ) → ℝ := fun i ξ ↦ max (uBar i ξ) (-Kclamp)
    have hv_0 : ∀ i, v i 0 = 0 := fun i ↦ by
      dsimp [v]; rw [huBar_0, max_eq_left (by linarith)]
    have hv_usc : ∀ i, UpperSemicontinuousOn (v i) (Kset i) := fun i ↦
      (huBar_usc i).sup (continuous_const.upperSemicontinuous.upperSemicontinuousOn (Kset i))
    have hv_bd_sum : ∀ y ∈ Metric.closedBall (0 : Fin M → ℝ) rγ,
        ∑ i : Fin k, v i (blockGet e i y) ≤ (1 / 2 : ℝ) * quadForm B y := fun y hy ↦ by
      have hyK : ∀ i, blockGet e i y ∈ Kset i := fun i ↦ by
        have h := blockGet_mem_closedBall_of_mem e hy i
        rwa [show blockGet e i 0 = 0 from rfl] at h
      by_cases hall : ∀ i : Fin k, -Kclamp ≤ uBar i (blockGet e i y)
      · have hsum_eq : ∑ i : Fin k, v i (blockGet e i y) =
            ∑ i : Fin k, uBar i (blockGet e i y) :=
          Finset.sum_congr rfl fun i _ ↦ max_eq_left (hall i)
        rw [hsum_eq]
        have hy_r : y + x₀ ∈ Metric.closedBall x₀ r := by
          simp only [Metric.mem_closedBall, dist_eq_norm, sub_zero, add_sub_cancel_right] at hy ⊢
          exact hy.trans hrγ_lt_r.le
        have hy_ρ : y + x₀ ∈ Metric.ball x₀ ρ := by
          simp only [Metric.mem_closedBall, Metric.mem_ball, dist_eq_norm, sub_zero,
            add_sub_cancel_right] at hy ⊢
          exact hy.trans_lt hrγ_lt_ρ
        have hm := hmax (y + x₀) hy_r
        have hφy := hρ (y + x₀) hy_ρ
        have hd : y + x₀ - x₀ = y := by abel
        rw [hd] at hφy
        have hsum_u : ∑ i : Fin k, uBar i (blockGet e i y) =
            (∑ i : Fin k, u i (blockGet e i (y + x₀))) -
              (∑ i : Fin k, u i (blockGet e i x₀)) - dotProduct p y := by
          rw [dotProduct_block_eq_sum e p y]
          simp only [uBar, Finset.sum_sub_distrib]; rfl
        have hqB : quadForm B y = quadForm A y + γ * euclSq y := by
          simp only [B, quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_add, dotProduct_smul, smul_eq_mul, euclSq]
        rw [hsum_u, hqB]; linarith
      · push Not at hall; obtain ⟨j, hj⟩ := hall
        have hsum_le : ∑ i : Fin k, v i (blockGet e i y) ≤ -Kclamp + ∑ i : Fin k, U i := by
          have hterm : ∀ i : Fin k, v i (blockGet e i y) ≤
              if i = j then -Kclamp else U i := fun i ↦ by
            by_cases hij : i = j
            · subst hij; simp [v, max_eq_right hj.le]
            · simp only [ite_eq_right hij, v]
              exact max_le (hU_bd i _ (hyK i)) (by linarith [hU_nn i])
          calc ∑ i : Fin k, v i (blockGet e i y)
              ≤ ∑ i : Fin k, (if i = j then -Kclamp else U i) := Finset.sum_le_sum fun i _ ↦ hterm i
            _ = -Kclamp + ∑ i ∈ Finset.univ.erase j, U i := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
                simp only [ite_true]; congr 1
                exact Finset.sum_congr rfl fun i hi ↦ ite_eq_right (Finset.ne_of_mem_erase hi)
            _ ≤ -Kclamp + ∑ i : Fin k, U i := by
                have hadd : U j + ∑ i ∈ Finset.univ.erase j, U i = ∑ i : Fin k, U i :=
                  Finset.add_sum_erase Finset.univ U (Finset.mem_univ j)
                linarith [hU_nn j, hadd]
        have hBm : Bmin ≤ (1 / 2 : ℝ) * quadForm B y := hB_min hy
        dsimp [Kclamp] at hsum_le; linarith [min_le_left Bmin 0]
    -- Sup-convolve each `v i` on `Kset i` with `lam := ε / (1 + ε * (L + 2 * γ))`.
    set lam : ℝ := ε / (1 + ε * (L + 2 * γ))
    have hlam : 0 < lam := div_pos hε (by positivity)
    have hlam_inv : 1 / lam = 1 / ε + L + 2 * γ := by dsimp [lam]; field_simp [hε.ne']; ring
    let vlam : ∀ i : Fin k, (Fin (N i) → ℝ) → ℝ := fun i ↦ supConvOn (Kset i) lam (v i)
    have hvlam_cont : ∀ i, Continuous (vlam i) := fun i ↦
      supConvOn_continuous hlam (hK_comp i) (hK_ne i) (hv_usc i)
    have hvlam_conv : ∀ i,
        ConvexOn ℝ univ (fun x ↦ vlam i x + ((1 / lam) / 2) * euclSq x) := fun i ↦ by
      rw [show (1 / lam) / 2 = 1 / (2 * lam) by field_simp [hlam.ne']]
      exact supConvOn_isSemiconvex hlam (hK_comp i) (hK_ne i) (hv_usc i)
    have hvlam_att : ∀ i x, ∃ ξ ∈ Kset i,
        (∀ z ∈ Kset i, v i z - 1 / (2 * lam) * euclSq (x - z) ≤
          v i ξ - 1 / (2 * lam) * euclSq (x - ξ)) ∧
        v i ξ - 1 / (2 * lam) * euclSq (x - ξ) = vlam i x := fun i x ↦
      supConvOn_attained (hK_comp i) (hK_ne i) (hv_usc i) x
    -- Global max of `w x := ∑ vlam i x_i - ½ ⟨D x, x⟩` at `0`!
    have hvlam_0_ge : ∀ i, 0 ≤ vlam i 0 := fun i ↦ by
      obtain ⟨_, _, hm, heq⟩ := hvlam_att i 0
      rw [← heq]; simpa [hv_0 i, euclSq] using hm 0 (Metric.mem_closedBall_self hrγ.le)
    have hsum_le_D : ∀ x : Fin M → ℝ, ∑ i : Fin k, vlam i (blockGet e i x) ≤
        (1 / 2 : ℝ) * quadForm D x := fun x ↦ by
      choose ξ hξK _ hξeq using fun i ↦ hvlam_att i (blockGet e i x)
      let ξp : Fin M → ℝ := blockPack e ξ
      have hξp_mem : ξp ∈ Metric.closedBall (0 : Fin M → ℝ) rγ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg hrγ.le).mpr fun a ↦ ?_
        have h := hξK (e.symm a).1
        rw [Metric.mem_closedBall, dist_zero_right] at h
        exact (norm_le_pi_norm (ξ (e.symm a).1) (e.symm a).2).trans h
      have h1 : ∑ i : Fin k, vlam i (blockGet e i x) =
          (∑ i : Fin k, v i (blockGet e i ξp)) - 1 / (2 * lam) * euclSq (x - ξp) := by
        rw [euclSq_block_eq_sum e (x - ξp), Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          rw [← hξeq i, blockGet_sub, blockGet_blockPack]
      have h2 := hv_bd_sum ξp hξp_mem
      have h3 := cil_quadratic_upper_bound (γ := γ) hAsymm hε hLA x ξp
      have hnn : 0 ≤ (γ / 2) * euclSq (x - ξp) := mul_nonneg (by positivity) (euclSq_nonneg _)
      dsimp only [B, D, lam] at h2 h3 ⊢; linarith
    have hvlam_0_eq : ∀ i, vlam i 0 = 0 := fun i ↦ by
      have hs0 : ∑ j : Fin k, vlam j 0 ≤ 0 := by
        have h0 := hsum_le_D 0
        have heq0 : ∀ j : Fin k, blockGet e j 0 = 0 := fun _ ↦ rfl
        have hq0 : quadForm D 0 = 0 := by simp [quadForm]
        simpa [heq0, hq0] using h0
      exact le_antisymm
        (by
          have hrest : 0 ≤ ∑ j ∈ Finset.univ.erase i, vlam j 0 :=
            Finset.sum_nonneg fun j _ ↦ hvlam_0_ge j
          linarith [Finset.add_sum_erase Finset.univ (fun j ↦ vlam j 0) (Finset.mem_univ i)])
        (hvlam_0_ge i)
    let w : (Fin M → ℝ) → ℝ := fun x ↦
      (∑ i : Fin k, vlam i (blockGet e i x)) - (1 / 2 : ℝ) * quadForm D x
    have hw_cont : Continuous w :=
      (continuous_finsetSum Finset.univ fun i _ ↦
        (hvlam_cont i).comp (blockGet_continuous e i)).sub
        (continuous_const.mul (by unfold quadForm dotProduct mulVec; fun_prop))
    have hw_max : ∀ x : Fin M → ℝ, w x ≤ w 0 := fun x ↦ by
      have h0 : w 0 = 0 := by
        have heq0 : ∀ j : Fin k, blockGet e j 0 = 0 := fun _ ↦ rfl
        simp [w, heq0, hvlam_0_eq, quadForm]
      rw [h0]; exact sub_nonpos.mpr (hsum_le_D x)
    set cw : ℝ := 1 / lam + euclOpNorm D + 1
    have hcw : 0 < cw := by positivity [euclOpNorm_nonneg D]
    have hw_conv : ConvexOn ℝ univ (fun x ↦ w x + (cw / 2) * euclSq x) := by
      have heq : (fun x ↦ w x + (cw / 2) * euclSq x) = fun x ↦
          (∑ i : Fin k, (vlam i (blockGet e i x) + ((1 / lam) / 2) * euclSq (blockGet e i x))) +
          ((1 / 2 : ℝ) * quadForm ((euclOpNorm D + 1) • (1 : Matrix (Fin M) (Fin M) ℝ) - D) x) := by
        funext x; dsimp only [w, cw]
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← euclSq_block_eq_sum e x]
        have hq : quadForm ((euclOpNorm D + 1) • (1 : Matrix (Fin M) (Fin M) ℝ) - D) x =
            (euclOpNorm D + 1) * euclSq x - quadForm D x := by
          simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
            dotProduct_sub, dotProduct_smul, smul_eq_mul, euclSq]
        rw [hq]; ring
      rw [heq]
      have hsum_conv : ConvexOn ℝ univ (fun x : Fin M → ℝ ↦
          ∑ i : Fin k, (vlam i (blockGet e i x) + ((1 / lam) / 2) * euclSq (blockGet e i x))) :=
        ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
          change ∑ i, _ ≤ a * ∑ i, _ + b * ∑ i, _
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_le_sum fun i _ ↦ (hvlam_conv i).2 (mem_univ _) (mem_univ _) ha hb hab⟩
      have hq_psd : ((euclOpNorm D + 1) • (1 : Matrix (Fin M) (Fin M) ℝ) - D).PosSemidef := by
        have h1 := euclOpNorm_sub_posSemidef hDsym
        have h2 : ((1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
          Matrix.posSemidef_iff_dotProduct_mulVec.mpr
            ⟨Matrix.isSymm_one, fun v ↦ by
              simp only [star_trivial, Matrix.one_mulVec]; exact euclSq_nonneg v⟩
        convert h1.add h2 using 1; ext i j; simp [add_smul]; ring
      have hq_conv : ConvexOn ℝ univ (fun x : Fin M → ℝ ↦
          (1 / 2 : ℝ) * quadForm ((euclOpNorm D + 1) • (1 : Matrix (Fin M) (Fin M) ℝ) - D) x) :=
        ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ by
          set Q := (euclOpNorm D + 1) • (1 : Matrix (Fin M) (Fin M) ℝ) - D
          have hQs : Q.IsSymm := (Matrix.isSymm_one.smul _).sub hDsym
          have hdiff : a * quadForm Q x₁ + b * quadForm Q x₂ - quadForm Q (a • x₁ + b • x₂) =
              a * b * quadForm Q (x₁ - x₂) := by
            have hb' : b = 1 - a := by linarith
            subst hb'
            unfold quadForm
            rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_sub,
              add_dotProduct, dotProduct_add, dotProduct_add,
              smul_dotProduct, smul_dotProduct, smul_dotProduct, smul_dotProduct,
              dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul,
              sub_dotProduct, dotProduct_sub, dotProduct_sub,
              dotProduct_symm_mulVec hQs x₂ x₁]
            simp only [smul_eq_mul]; ring
          have hnn : 0 ≤ quadForm Q (x₁ - x₂) :=
            (Matrix.posSemidef_iff_dotProduct_mulVec.mp hq_psd).2 (x₁ - x₂)
          have hle : quadForm Q (a • x₁ + b • x₂) ≤ a * quadForm Q x₁ + b * quadForm Q x₂ := by
            linarith [mul_nonneg (mul_nonneg ha hb) hnn]
          change (1 / 2 : ℝ) * quadForm Q (a • x₁ + b • x₂) ≤
            a * ((1 / 2 : ℝ) * quadForm Q x₁) + b * ((1 / 2 : ℝ) * quadForm Q x₂)
          linarith⟩
      exact hsum_conv.add hq_conv
    -- Avoid the union of the `k` Alexandrov null sets for `vlam i`.
    let Ni : ∀ i : Fin k, Set (Fin (N i) → ℝ) := fun i ↦
      { x | ¬ ∃ (q : Fin (N i) → ℝ) (X : Matrix (Fin (N i)) (Fin (N i)) ℝ),
        (X + (1 / lam) • (1 : Matrix (Fin (N i)) (Fin (N i)) ℝ)).PosSemidef ∧
        memSuperjet2 (vlam i) x q X ∧ memSubjet2 (vlam i) x q X }
    have hNbad : MeasureTheory.volume
        (⋃ i : Fin k, { x : Fin M → ℝ | blockGet e i x ∈ Ni i }) = 0 :=
      MeasureTheory.measure_iUnion_null fun i ↦
        vol_null_blockGet e i (alexandrov_semiconvex_ae (hvlam_conv i) (hvlam_cont i))
    -- Apply Jensen's lemma along `m ↦ 1 / (m + 1)` to get a sequence `xm → 0`.
    have hjstep : ∀ m : ℕ,
        ∃ (xm : Fin M → ℝ) (qm : ∀ i : Fin k, Fin (N i) → ℝ)
          (Xm : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ)
          (ξm : ∀ i : Fin k, Fin (N i) → ℝ),
          dist xm 0 < 1 / ((m : ℝ) + 1) ∧
          (∀ i, ξm i ∈ Kset i) ∧
          (∀ i, v i (ξm i) - 1 / (2 * lam) * euclSq (blockGet e i xm - ξm i) =
            vlam i (blockGet e i xm)) ∧
          (∀ i, memSuperjet2 (vlam i) (blockGet e i xm) (qm i) (Xm i)) ∧
          (∀ i, (Xm i + (1 / lam) • (1 : Matrix (Fin (N i)) (Fin (N i)) ℝ)).PosSemidef) ∧
          (∀ i, ‖qm i - blockGet e i (D.mulVec xm)‖ < 1 / ((m : ℝ) + 1)) ∧
          (D + (1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin M) (Fin M) ℝ) -
            blockDiagMat e Xm).PosSemidef := by
      intro m
      set δm : ℝ := 1 / ((m : ℝ) + 1)
      have hδm : 0 < δm := by positivity
      obtain ⟨xm, pm, Hm, hxm_b, hxm_g, hpm_n, hsup_w, _, hHm_ub, _⟩ :=
        jensen_lemma_semiconvex_avoiding_null hcw hδm hδm hδm hw_conv hw_cont
          (fun y _ ↦ hw_max y) hNbad
      have hxm_all : ∀ i : Fin k,
          ∃ (q : Fin (N i) → ℝ) (X : Matrix (Fin (N i)) (Fin (N i)) ℝ),
            (X + (1 / lam) • (1 : Matrix (Fin (N i)) (Fin (N i)) ℝ)).PosSemidef ∧
            memSuperjet2 (vlam i) (blockGet e i xm) q X ∧
            memSubjet2 (vlam i) (blockGet e i xm) q X := by
        intro i; by_contra hno
        exact hxm_g (Set.mem_iUnion.mpr ⟨i, hno⟩)
      choose qm Xm hXm_lb hsup_v hsub_v using hxm_all
      choose ξm hξmK _ hξm_eq using fun i ↦ hvlam_att i (blockGet e i xm)
      -- Assemble the subjet of `w` at `xm` from `hsub_v` and the smooth quadratic `½ ⟨D x, x⟩`.
      have hsub_w : memSubjet2 w xm (blockPack e qm - D.mulVec xm) (blockDiagMat e Xm - D) := by
        refine ⟨(blockDiagMat_isSymm e fun i ↦ (hsub_v i).1).sub hDsym, fun η hη ↦ ?_⟩
        have hev : ∀ᶠ z in 𝓝 xm, ∀ i : Fin k,
            vlam i (blockGet e i xm) + dotProduct (qm i) (blockGet e i (z - xm)) +
              (1 / 2 : ℝ) * quadForm (Xm i) (blockGet e i (z - xm)) -
              η * euclSq (blockGet e i (z - xm)) ≤ vlam i (blockGet e i z) :=
          Filter.eventually_all.mpr fun i ↦
            (blockGet_continuous e i).continuousAt.tendsto.eventually ((hsub_v i).2 η hη)
        filter_upwards [hev] with z hz
        have hsum_z := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hz i
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_z
        have hbp : ∀ i, blockGet e i (blockPack e qm) = qm i := blockGet_blockPack e qm
        have hsum_dp : ∑ i : Fin k, dotProduct (qm i) (blockGet e i (z - xm)) =
            dotProduct (blockPack e qm) (z - xm) := by
          rw [dotProduct_block_eq_sum e]
          exact Finset.sum_congr rfl fun i _ ↦ by rw [hbp i]
        rw [hsum_dp, ← quadForm_blockDiagMat e Xm (z - xm),
          ← euclSq_block_eq_sum e (z - xm)] at hsum_z
        have hD_exp : quadForm D z =
            quadForm D xm + 2 * dotProduct (D.mulVec xm) (z - xm) + quadForm D (z - xm) := by
          have : z = xm + (z - xm) := by abel
          conv_lhs => rw [this]
          unfold quadForm
          rw [Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add,
            dotProduct_symm_mulVec hDsym (z - xm) xm, dotProduct_symm_mulVec hDsym xm (z - xm),
            dotProduct_comm (z - xm) (D.mulVec xm)]
          ring
        have hqsub : quadForm (blockDiagMat e Xm - D) (z - xm) =
            quadForm (blockDiagMat e Xm) (z - xm) - quadForm D (z - xm) := by
          simp only [quadForm, Matrix.sub_mulVec, dotProduct_sub]
        have hdp_sub : dotProduct (blockPack e qm - D.mulVec xm) (z - xm) =
            dotProduct (blockPack e qm) (z - xm) - dotProduct (D.mulVec xm) (z - xm) :=
          sub_dotProduct _ _ _
        simp only [w]; rw [hD_exp, hqsub, hdp_sub]
        linarith [hsum_z]
      obtain ⟨hpm_eq, hord⟩ := jet2_order_of_mem hsup_w hsub_w
      have hX_ub : (D + δm • (1 : Matrix (Fin M) (Fin M) ℝ) - blockDiagMat e Xm).PosSemidef := by
        have hcomb := hord.add hHm_ub
        convert hcomb using 1; ext i j; simp; ring
      have hqm_bd : ∀ i, ‖qm i - blockGet e i (D.mulVec xm)‖ < δm := fun i ↦ by
        have hle : ‖qm i - blockGet e i (D.mulVec xm)‖ ≤ ‖pm‖ := by
          refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j ↦ ?_
          have h := congrFun hpm_eq (e ⟨i, j⟩)
          have hbpj : blockPack e qm (e ⟨i, j⟩) = qm i j := by
            dsimp only [blockPack]; rw [e.symm_apply_apply]
          have hval : (qm i - blockGet e i (D.mulVec xm)) j = pm (e ⟨i, j⟩) := by
            change qm i j - (D.mulVec xm) (e ⟨i, j⟩) = pm (e ⟨i, j⟩)
            rw [← hbpj]; exact h.symm
          rw [hval]; exact norm_le_pi_norm pm (e ⟨i, j⟩)
        exact hle.trans_lt hpm_n
      have hdist_xm : dist xm 0 < δm := (Metric.mem_ball.mp hxm_b).trans (by linarith)
      exact ⟨xm, qm, Xm, ξm, hdist_xm, hξmK, hξm_eq, hsup_v, hXm_lb, hqm_bd, hX_ub⟩
    choose xs qs Xs ξs hdxs hξK hξeq hsup_v hX_lb hq_bd hX_ub using hjstep
    have hxs_lim : Tendsto xs atTop (𝓝 0) := Metric.tendsto_atTop.mpr fun η hη ↦ by
      obtain ⟨N0, hN0⟩ := exists_nat_gt (1 / η)
      refine ⟨N0, fun m hm ↦ (hdxs m).trans ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have : (N0 : ℝ) ≤ (m : ℝ) + 1 := by exact_mod_cast hm.trans (Nat.le_succ m)
      linarith [(div_lt_iff₀ hη).mp (hN0.trans_le this)]
    -- Prove `ξs m → 0` by compactness of `∏ Kset i` and the strict gap `(γ/2) |ξ|²`.
    have hξ_lim : ∀ i, Tendsto (fun m ↦ ξs m i) atTop (𝓝 0) := fun i ↦ by
      by_contra hnot
      rw [Metric.tendsto_atTop] at hnot; push Not at hnot
      obtain ⟨r₀, hr₀, hbad⟩ := hnot
      choose idx hidx hfar using fun j : ℕ ↦ hbad j
      let ψ : ℕ → ℕ := Nat.rec (idx 0) fun _ prev ↦ idx (prev + 1)
      have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun j ↦
        Nat.lt_of_succ_le (hidx (ψ j + 1))
      have hψ_far : ∀ j, r₀ ≤ dist (ξs (ψ j) i) 0 := fun j ↦ by
        cases j with | zero => exact hfar 0 | succ j => exact hfar (ψ j + 1)
      have hcomp_prod : IsCompact { y : Fin M → ℝ | ∀ l : Fin k, blockGet e l y ∈ Kset l } := by
        have heq : { y : Fin M → ℝ | ∀ l : Fin k, blockGet e l y ∈ Kset l } =
            Metric.closedBall (0 : Fin M → ℝ) rγ := by
          ext y; simp only [Set.mem_ofPred_eq, Kset, Metric.mem_closedBall, dist_zero_right]
          constructor
          · intro h
            refine (pi_norm_le_iff_of_nonneg hrγ.le).mpr fun a ↦ ?_
            have hl := h (e.symm a).1
            have hle : ‖blockGet e (e.symm a).1 y (e.symm a).2‖ ≤ rγ :=
              (norm_le_pi_norm _ _).trans hl
            have haeq : e ⟨(e.symm a).1, (e.symm a).2⟩ = a := by
              rw [Sigma.eta, e.apply_symm_apply]
            simpa [blockGet, haeq] using hle
          · intro h l
            have h1 := norm_blockGet_sub_le e l y 0
            rw [show blockGet e l 0 = 0 from rfl, sub_zero, sub_zero] at h1
            exact h1.trans h
        rw [heq]; exact isCompact_closedBall 0 rγ
      obtain ⟨ξbar, hξbarK, τ, hτ_mono, hτ_lim⟩ :=
        hcomp_prod.tendsto_subseq (x := fun j ↦ blockPack e (ξs (ψ j))) fun j l ↦ by
          rw [blockGet_blockPack]; exact hξK (ψ j) l
      have hξbar_l : ∀ l, Tendsto (fun j ↦ ξs (ψ (τ j)) l) atTop (𝓝 (blockGet e l ξbar)) :=
        fun l ↦ by
          have ht := (blockGet_continuous e l).continuousAt.tendsto.comp hτ_lim
          exact ht.congr fun j ↦ blockGet_blockPack e (ξs (ψ (τ j))) l
      have hxs_sub := hxs_lim.comp (hψ_mono.comp hτ_mono).tendsto_atTop
      have hv_sum_lim : Tendsto (fun j ↦ ∑ l : Fin k, vlam l (blockGet e l (xs (ψ (τ j)))))
          atTop (𝓝 0) := by
        have heq0 : ∀ l : Fin k, blockGet e l 0 = 0 := fun _ ↦ rfl
        have h0 : ∑ l : Fin k, vlam l (blockGet e l 0) = 0 := by
          simp [heq0, hvlam_0_eq]
        rw [← h0]
        exact tendsto_finsetSum Finset.univ fun l _ ↦
          ((hvlam_cont l).comp (blockGet_continuous e l)).continuousAt.tendsto.comp hxs_sub
      have hgap_le : 0 ≤ (∑ l : Fin k, v l (blockGet e l ξbar)) -
          1 / (2 * lam) * euclSq ξbar := by
        by_contra hlt; push Not at hlt
        set η := -((∑ l : Fin k, v l (blockGet e l ξbar)) - 1 / (2 * lam) * euclSq ξbar) /
          ((k : ℝ) + 2)
        have hη : 0 < η := div_pos (by linarith) (by positivity)
        have hvev : ∀ᶠ j in atTop, ∀ l : Fin k,
            v l (ξs (ψ (τ j)) l) < v l (blockGet e l ξbar) + η :=
          Filter.eventually_all.mpr fun l ↦
            (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hξbar_l l)
              (Filter.Eventually.of_forall fun j ↦ hξK (ψ (τ j)) l)).eventually
              (hv_usc l _ (hξbarK l) _ (by linarith))
        have hpen_ev : ∀ᶠ j in atTop,
            -(1 / (2 * lam) * euclSq (xs (ψ (τ j)) - blockPack e (ξs (ψ (τ j))))) <
              -(1 / (2 * lam) * euclSq ξbar) + η := by
          have hc : Continuous fun q : (Fin M → ℝ) × (Fin M → ℝ) ↦
              -(1 / (2 * lam) * euclSq (q.1 - q.2)) := by unfold euclSq dotProduct; fun_prop
          have ht := hc.continuousAt.tendsto.comp (hxs_sub.prodMk_nhds hτ_lim)
          have hlim_val : -(1 / (2 * lam) * euclSq ((0 : Fin M → ℝ) - ξbar)) =
              -(1 / (2 * lam) * euclSq ξbar) := by
            rw [euclSq_sub_comm]; simp [euclSq]
          have ht' : Tendsto
              (fun j ↦ -(1 / (2 * lam) * euclSq (xs (ψ (τ j)) - blockPack e (ξs (ψ (τ j))))))
              atTop (𝓝 (-(1 / (2 * lam) * euclSq ξbar))) := by
            rw [← hlim_val]; exact ht
          exact ht'.eventually (Iio_mem_nhds (by linarith))
        have hsum_ev : ∀ᶠ j in atTop,
            -η < ∑ l : Fin k, vlam l (blockGet e l (xs (ψ (τ j)))) :=
          hv_sum_lim.eventually (Ioi_mem_nhds (by linarith))
        obtain ⟨j, hjv, hjp, hjs⟩ := (hvev.and (hpen_ev.and hsum_ev)).exists
        have hseq : ∑ l : Fin k, vlam l (blockGet e l (xs (ψ (τ j)))) =
            (∑ l : Fin k, v l (ξs (ψ (τ j)) l)) -
              1 / (2 * lam) * euclSq (xs (ψ (τ j)) - blockPack e (ξs (ψ (τ j)))) := by
          rw [euclSq_block_eq_sum e (xs (ψ (τ j)) - blockPack e (ξs (ψ (τ j)))),
            Finset.mul_sum, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun l _ ↦ by
            rw [← hξeq (ψ (τ j)) l, blockGet_sub, blockGet_blockPack]
        have hsv := Finset.sum_le_sum fun l (_ : l ∈ Finset.univ) ↦ (hjv l).le
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at hsv
        have hη_eq : ((k : ℝ) + 2) * η =
            -((∑ l : Fin k, v l (blockGet e l ξbar)) - 1 / (2 * lam) * euclSq ξbar) :=
          mul_div_cancel₀ _ (by positivity)
        linarith
      have hξbar_mem : ξbar ∈ Metric.closedBall (0 : Fin M → ℝ) rγ := by
        rw [Metric.mem_closedBall, dist_zero_right]
        refine (pi_norm_le_iff_of_nonneg hrγ.le).mpr fun a ↦ ?_
        have hl : ‖blockGet e (e.symm a).1 ξbar‖ ≤ rγ := by
          simpa [Kset, Metric.mem_closedBall, dist_zero_right] using hξbarK (e.symm a).1
        have hle : ‖blockGet e (e.symm a).1 ξbar (e.symm a).2‖ ≤ rγ :=
          (norm_le_pi_norm _ _).trans hl
        have haeq : e ⟨(e.symm a).1, (e.symm a).2⟩ = a := by
          rw [Sigma.eta, e.apply_symm_apply]
        simpa [blockGet, haeq] using hle
      have hup1 := hv_bd_sum ξbar hξbar_mem
      have hup2 := cil_quadratic_upper_bound (γ := γ) hAsymm hε hLA 0 ξbar
      have hq0 : quadForm (B + ε • (B * B)) 0 = 0 := by simp [quadForm]
      have h0s : euclSq (0 - ξbar) = euclSq ξbar := by rw [euclSq_sub_comm]; simp [euclSq]
      dsimp only [B, lam] at hup1 hup2 hq0 ⊢
      rw [hq0, mul_zero, h0s] at hup2
      have hzero : euclSq ξbar = 0 := le_antisymm (by nlinarith) (euclSq_nonneg _)
      have hξbar0 : ξbar = 0 := (euclSq_eq_zero_iff _).mp hzero
      have hdi : Tendsto (fun j ↦ dist (ξs (ψ (τ j)) i) 0) atTop (𝓝 0) := by
        have h1 := (hξbar_l i).dist (tendsto_const_nhds (x := (0 : Fin (N i) → ℝ)))
        have h0 : blockGet e i ξbar = 0 := by rw [hξbar0]; rfl
        rw [h0, dist_self] at h1; exact h1
      linarith [ge_of_tendsto hdi (Filter.Eventually.of_forall fun j ↦ hψ_far (τ j))]
    -- Prove `v i (ξs m i) → 0` for every `i`.
    have hv_lim : ∀ i, Tendsto (fun m ↦ v i (ξs m i)) atTop (𝓝 0) := fun i ↦ by
      refine Metric.tendsto_atTop.mpr fun η hη ↦ ?_
      have hlo : ∀ᶠ m in atTop, -η < vlam i (blockGet e i (xs m)) := by
        have ht : Tendsto (fun m ↦ vlam i (blockGet e i (xs m))) atTop (𝓝 0) := by
          have h1 := ((hvlam_cont i).comp (blockGet_continuous e i)).continuousAt.tendsto.comp
            hxs_lim
          have heq0 : vlam i (blockGet e i 0) = 0 := hvlam_0_eq i
          rw [show ((vlam i ∘ blockGet e i) ∘ xs) = (fun m ↦ vlam i (blockGet e i (xs m)))
            from rfl, Function.comp_apply, heq0] at h1
          exact h1
        exact ht.eventually (Ioi_mem_nhds (by linarith))
      have hhi : ∀ᶠ m in atTop, v i (ξs m i) < η :=
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hξ_lim i)
          (Filter.Eventually.of_forall fun m ↦ hξK m i)).eventually
          (hv_usc i 0 (Metric.mem_closedBall_self hrγ.le) η
            (show v i 0 < η by rw [hv_0]; exact hη))
      obtain ⟨N0, hN0⟩ := Filter.eventually_atTop.mp (hlo.and hhi)
      refine ⟨N0, fun m hm ↦ ?_⟩
      obtain ⟨h1, h2⟩ := hN0 m hm
      have hge : vlam i (blockGet e i (xs m)) ≤ v i (ξs m i) := by
        rw [← hξeq m i]; linarith [mul_nonneg (by positivity : 0 ≤ 1 / (2 * lam))
          (euclSq_nonneg (blockGet e i (xs m) - ξs m i))]
      rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith
    -- Pick one large `m` meeting all accuracy bounds and transferring jets to `u i`.
    have hD_lim : ∀ i, Tendsto (fun m ↦ blockGet e i (D.mulVec (xs m))) atTop (𝓝 0) := fun i ↦ by
      have hc : Continuous (fun x : Fin M → ℝ ↦ blockGet e i (D.mulVec x)) :=
        (blockGet_continuous e i).comp (by
          refine continuous_pi fun a ↦ ?_; unfold mulVec dotProduct; fun_prop)
      have ht := hc.continuousAt.tendsto.comp hxs_lim
      have h0 : blockGet e i (D.mulVec 0) = 0 := by funext j; simp [blockGet, mulVec]
      rwa [h0] at ht
    have hev_all : ∀ᶠ (m : ℕ) in atTop,
        1 / ((m : ℝ) + 1) < γ ∧
        (∀ i : Fin k, ‖ξs m i‖ < min γ (rγ / 2)) ∧
        (∀ i : Fin k, |v i (ξs m i)| < min (γ / 2) Kclamp) ∧
        (∀ i : Fin k, |dotProduct (blockGet e i p) (ξs m i)| < γ / 2) ∧
        (∀ i : Fin k, ‖blockGet e i (D.mulVec (xs m))‖ < γ / 2) ∧
        1 / ((m : ℝ) + 1) < γ / 2 := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ) |>.eventually
          (Iio_mem_nhds hγ)).and ?_
      refine (Filter.eventually_all.mpr fun i ↦
          (hξ_lim i).norm.eventually (by
            have hm : 0 < min γ (rγ / 2) := lt_min hγ (by positivity)
            rw [norm_zero]
            exact show ∀ᶠ y : ℝ in 𝓝 0, y < min γ (rγ / 2) from Iio_mem_nhds hm)).and ?_
      refine (Filter.eventually_all.mpr fun i ↦
          (hv_lim i).abs.eventually (by
            have hm : 0 < min (γ / 2) Kclamp := lt_min (by positivity) hKclamp_pos
            rw [abs_zero]
            exact show ∀ᶠ y : ℝ in 𝓝 0, y < min (γ / 2) Kclamp from Iio_mem_nhds hm)).and ?_
      refine (Filter.eventually_all.mpr fun i ↦
          (((by unfold dotProduct; fun_prop :
              Continuous fun ξ ↦ |dotProduct (blockGet e i p) ξ|).continuousAt.tendsto.comp
              (hξ_lim i))).eventually (by
            have h0 : |dotProduct (blockGet e i p) 0| = 0 := by simp
            rw [h0]
            exact show ∀ᶠ y : ℝ in 𝓝 0, y < γ / 2 from Iio_mem_nhds (by positivity))).and ?_
      refine (Filter.eventually_all.mpr fun i ↦
          (hD_lim i).norm.eventually (by
            rw [norm_zero]
            exact show ∀ᶠ y : ℝ in 𝓝 0, y < γ / 2 from Iio_mem_nhds (by positivity))).and ?_
      exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
        (Iio_mem_nhds (by positivity))
    obtain ⟨m, hm_γ, hξ_sm, hv_sm, hdp_sm, hD_sm, hm_γ2⟩ := hev_all.exists
    refine ⟨fun i ↦ ξs m i + blockGet e i x₀,
      fun i ↦ qs m i + blockGet e i p, Xs m, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro i
      have hK_nhds : Kset i ∈ 𝓝 (ξs m i) :=
        Metric.closedBall_mem_nhds_of_mem (by
          rw [Metric.mem_ball, dist_zero_right]
          exact ((hξ_sm i).trans_le (min_le_right _ _)).trans (by linarith))
      have hjet_v : memSuperjet2 (v i) (ξs m i) (qs m i) (Xs m i) :=
        (memSuperjet2_of_supConvOn hlam (hK_comp i) (hK_ne i) (hv_usc i)
          (hξK m i) (hξeq m i) (hsup_v m i)).2 hK_nhds
      have hgt : -Kclamp < v i (ξs m i) := by
        linarith [(abs_lt.mp ((hv_sm i).trans_le (min_le_right _ _))).1]
      have heq_u : uBar i (ξs m i) = v i (ξs m i) := by
        dsimp [v] at hgt ⊢
        rcases le_total (uBar i (ξs m i)) (-Kclamp) with h | h
        · rw [max_eq_right h] at hgt; linarith
        · exact (max_eq_left h).symm
      refine ⟨hjet_v.1, fun η hη ↦ ?_⟩
      have hsh : Tendsto (fun z : Fin (N i) → ℝ ↦ z - blockGet e i x₀)
          (𝓝 (ξs m i + blockGet e i x₀)) (𝓝 (ξs m i)) := by
        simpa using (tendsto_id (x := 𝓝 (ξs m i + blockGet e i x₀))).sub
          (tendsto_const_nhds (x := blockGet e i x₀))
      filter_upwards [hsh.eventually (hjet_v.2 η hη)] with z hz
      have hle_z : uBar i (z - blockGet e i x₀) ≤ v i (z - blockGet e i x₀) := le_max_left _ _
      rw [← heq_u] at hz
      have hd : z - blockGet e i x₀ - ξs m i = z - (ξs m i + blockGet e i x₀) := by abel
      rw [hd] at hz
      have hu_z : uBar i (z - blockGet e i x₀) =
          u i z - u i (blockGet e i x₀) - dotProduct (blockGet e i p) (z - blockGet e i x₀) := by
        dsimp only [uBar]; rw [sub_add_cancel]
      have hu_0 : uBar i (ξs m i) =
          u i (ξs m i + blockGet e i x₀) - u i (blockGet e i x₀) -
            dotProduct (blockGet e i p) (ξs m i) := rfl
      rw [hu_z] at hle_z; rw [hu_0] at hz
      have hdp_goal : dotProduct (qs m i + blockGet e i p) (z - (ξs m i + blockGet e i x₀)) =
          dotProduct (qs m i) (z - (ξs m i + blockGet e i x₀)) +
            dotProduct (blockGet e i p) (z - blockGet e i x₀) -
            dotProduct (blockGet e i p) (ξs m i) := by
        rw [add_dotProduct, add_sub_assoc]
        congr 1
        rw [show z - (ξs m i + blockGet e i x₀) = (z - blockGet e i x₀) - ξs m i by abel,
          dotProduct_sub]
      rw [hdp_goal]; linarith [hle_z, hz]
    · intro i; rw [dist_eq_norm, add_sub_cancel_right]
      exact (hξ_sm i).trans_le (min_le_left _ _)
    · intro i
      have hgt : -Kclamp < v i (ξs m i) := by
        linarith [(abs_lt.mp ((hv_sm i).trans_le (min_le_right _ _))).1]
      have heq_u : uBar i (ξs m i) = v i (ξs m i) := by
        dsimp [v] at hgt ⊢
        rcases le_total (uBar i (ξs m i)) (-Kclamp) with h | h
        · rw [max_eq_right h] at hgt; linarith
        · exact (max_eq_left h).symm
      have hv_lt : |uBar i (ξs m i)| < γ / 2 := by
        rw [heq_u]; exact (hv_sm i).trans_le (min_le_left _ _)
      have hd : u i (ξs m i + blockGet e i x₀) - u i (blockGet e i x₀) =
          uBar i (ξs m i) + dotProduct (blockGet e i p) (ξs m i) := by dsimp [uBar]; ring
      rw [hd]; linarith [abs_add_le (uBar i (ξs m i)) (dotProduct (blockGet e i p) (ξs m i)),
        hdp_sm i]
    · intro i; rw [dist_eq_norm, add_sub_cancel_right]
      calc ‖qs m i‖ ≤ ‖qs m i - blockGet e i (D.mulVec (xs m))‖ +
              ‖blockGet e i (D.mulVec (xs m))‖ := by
            simpa [sub_add_cancel] using
              norm_add_le (qs m i - blockGet e i (D.mulVec (xs m)))
                (blockGet e i (D.mulVec (xs m)))
        _ < γ / 2 + γ / 2 := add_lt_add ((hq_bd m i).trans hm_γ2) (hD_sm i)
        _ = γ := by ring
    · rw [← hlam_inv]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
        ⟨(blockDiagMat_isSymm e fun i ↦ (hsup_v m i).1).add (Matrix.isSymm_one.smul _), fun d ↦ ?_⟩
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul]
      rw [show dotProduct d ((blockDiagMat e (Xs m)).mulVec d) =
            ∑ i : Fin k, quadForm (Xs m i) (blockGet e i d) from quadForm_blockDiagMat e _ d,
          show dotProduct d d = ∑ i : Fin k, euclSq (blockGet e i d) from
            euclSq_block_eq_sum e d, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_nonneg fun i _ ↦ ?_
      have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hX_lb m i)).2 (blockGet e i d)
      simp only [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at h1
      exact h1
    · have h1 := hX_ub m
      have h2 : ((γ - 1 / ((m : ℝ) + 1)) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef :=
        Matrix.posSemidef_iff_dotProduct_mulVec.mpr
          ⟨by ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm], fun v ↦ by
            simp only [star_trivial, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul,
              smul_eq_mul]
            exact mul_nonneg (by linarith) (euclSq_nonneg v)⟩
      convert h1.add h2 using 1; ext a b; simp [sub_smul]; ring
  -- Step 2: Single compactness extraction as `t → ∞` (`γ_t = 1 / (t + 1) → 0`).
  choose ξs qs Xs hJ hξ_d hu_d hq_d hX_lb hX_ub using happrox
  set cBd : ℝ := (1 / ε + L + 2) + (euclOpNorm A + 1 + ε * (euclOpNorm A + 1) ^ 2 + 1)
  have hcBd : 0 ≤ cBd := by positivity [euclOpNorm_nonneg A]
  have hX_ent : ∀ (t : ℕ) (i : Fin k) (a b : Fin (N i)),
      Xs t i a b ∈ Set.Icc (-(2 * cBd)) (2 * cBd) := fun t i ↦ by
    refine mat_entry_bd_of_quadForm hcBd (hJ t i).1 fun w ↦ ?_
    let d : Fin M → ℝ := blockPack e fun j ↦ if h : j = i then h ▸ w else 0
    have hd_i : blockGet e i d = w := by
      funext j; dsimp [d, blockGet, blockPack]; rw [e.symm_apply_apply]; simp
    have hd_ne : ∀ j : Fin k, j ≠ i → blockGet e j d = 0 := fun j hj ↦ by
      funext a; dsimp [d, blockGet, blockPack]; rw [e.symm_apply_apply]; simp [hj]
    have hd_sq : euclSq d = euclSq w := by
      rw [euclSq_block_eq_sum e d, Finset.sum_eq_single i]
      · rw [hd_i]
      · intro j _ hj; simp [hd_ne j hj, euclSq]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hq_d : quadForm (blockDiagMat e (Xs t)) d = quadForm (Xs t i) w := by
      rw [quadForm_blockDiagMat e (Xs t) d, Finset.sum_eq_single i]
      · rw [hd_i]
      · intro j _ hj; simp [hd_ne j hj, quadForm]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hγ_le : (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hlo := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hX_lb t)).2 d
    have hhi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hX_ub t)).2 d
    simp only [star_trivial, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul] at hlo hhi
    rw [show dotProduct d ((blockDiagMat e (Xs t)).mulVec d) = quadForm (Xs t i) w from hq_d,
        show dotProduct d d = euclSq w from hd_sq] at hlo hhi
    have hB_norm : euclNorm ((A + (1 / ((t : ℝ) + 1)) • (1 : Matrix (Fin M) (Fin M) ℝ)).mulVec d) ≤
        (euclOpNorm A + 1) * euclNorm d := by
      have htri : euclNorm (A.mulVec d + (1 / ((t : ℝ) + 1)) • d) ≤
          euclNorm (A.mulVec d) + (1 / ((t : ℝ) + 1)) * euclNorm d := by
        have hcs : euclSq (A.mulVec d + (1 / ((t : ℝ) + 1)) • d) ≤
            (euclNorm (A.mulVec d) + (1 / ((t : ℝ) + 1)) * euclNorm d) ^ 2 := by
          have hexp : euclSq (A.mulVec d + (1 / ((t : ℝ) + 1)) • d) =
              euclSq (A.mulVec d) + 2 * (1 / ((t : ℝ) + 1)) * dotProduct (A.mulVec d) d +
              (1 / ((t : ℝ) + 1)) ^ 2 * euclSq d := by
            simp only [euclSq, dotProduct, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun a _ ↦ by ring
          have hc := (le_abs_self _).trans (abs_dotProduct_le_euclNorm (A.mulVec d) d)
          rw [hexp]; nlinarith [euclNorm_sq (A.mulVec d), euclNorm_sq d,
            show (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) by positivity]
        exact Real.sqrt_le_iff.mpr ⟨by positivity [euclNorm_nonneg (A.mulVec d), euclNorm_nonneg d],
          hcs⟩
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
      have h1 := euclNorm_mulVec_le_euclOpNorm A d
      nlinarith [euclNorm_nonneg d]
    have hD_bd : dotProduct d (((A + (1 / ((t : ℝ) + 1)) • 1) +
        ε • ((A + (1 / ((t : ℝ) + 1)) • 1) * (A + (1 / ((t : ℝ) + 1)) • 1))).mulVec d) ≤
        (euclOpNorm A + 1 + ε * (euclOpNorm A + 1) ^ 2) * euclSq w := by
      set Bt : Matrix (Fin M) (Fin M) ℝ := A + (1 / ((t : ℝ) + 1)) • 1
      have hBt_s : Bt.IsSymm := hAsymm.add (Matrix.isSymm_one.smul _)
      have hq1 : dotProduct d (Bt.mulVec d) ≤ (euclOpNorm A + 1) * euclSq w := by
        have hc := (le_abs_self _).trans (abs_dotProduct_le_euclNorm d (Bt.mulVec d))
        have hm := mul_le_mul_of_nonneg_left hB_norm (euclNorm_nonneg d)
        have hsq : euclNorm d * ((euclOpNorm A + 1) * euclNorm d) =
            (euclOpNorm A + 1) * euclSq w := by rw [← hd_sq, ← euclNorm_sq]; ring
        linarith
      have hq2 : dotProduct d ((Bt * Bt).mulVec d) ≤ (euclOpNorm A + 1) ^ 2 * euclSq w := by
        rw [← Matrix.mulVec_mulVec, dotProduct_symm_mulVec hBt_s d (Bt.mulVec d)]
        have : dotProduct (Bt.mulVec d) (Bt.mulVec d) = euclNorm (Bt.mulVec d) ^ 2 :=
          (euclNorm_sq _).symm
        rw [this]
        exact (pow_le_pow_left₀ (euclNorm_nonneg _) hB_norm 2).trans_eq (by
          rw [mul_pow, euclNorm_sq, hd_sq])
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul, smul_eq_mul]
      nlinarith
    rw [abs_le]
    have hq_lb : -((1 / ε + L + 2) * euclSq w) ≤ quadForm (Xs t i) w := by
      have h1 : (1 / ε + L + 2 * (1 / ((t : ℝ) + 1))) * euclSq w ≤ (1 / ε + L + 2) * euclSq w :=
        mul_le_mul_of_nonneg_right (by linarith) (euclSq_nonneg w)
      linarith
    have hq_ub : quadForm (Xs t i) w ≤
        (euclOpNorm A + 1 + ε * (euclOpNorm A + 1) ^ 2 + 1) * euclSq w := by
      have h1 : (1 / ((t : ℝ) + 1)) * euclSq w ≤ 1 * euclSq w :=
        mul_le_mul_of_nonneg_right hγ_le (euclSq_nonneg w)
      simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at hD_bd
      rw [show d ⬝ᵥ d = euclSq w from hd_sq] at hD_bd
      dsimp only [quadForm] at hhi ⊢
      linarith [hhi, hD_bd, h1]
    have hc1 : (1 / ε + L + 2) ≤ cBd := by
      dsimp [cBd]
      linarith [euclOpNorm_nonneg A, show (0 : ℝ) ≤ ε * (euclOpNorm A + 1) ^ 2 by positivity]
    have hc2 : (euclOpNorm A + 1 + ε * (euclOpNorm A + 1) ^ 2 + 1) ≤ cBd := by
      dsimp [cBd]; linarith [show (0 : ℝ) ≤ 1 / ε + L + 2 by positivity]
    constructor
    · exact (by nlinarith [euclSq_nonneg w] : -(cBd * euclSq w) ≤ _).trans hq_lb
    · exact hq_ub.trans (by nlinarith [euclSq_nonneg w])
  let SX : Set (∀ i : Fin k, Fin (N i) → Fin (N i) → ℝ) :=
    Set.pi univ fun i ↦ Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.Icc (-(2 * cBd)) (2 * cBd)
  have hcomp : IsCompact SX :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  obtain ⟨Xm, _, τ, hτ_mono, hτ_lim⟩ :=
    hcomp.tendsto_subseq (x := fun t i a b ↦ Xs t i a b) fun t ↦
      show (fun i a b ↦ Xs t i a b) ∈ SX from fun i _ a _ b _ ↦ hX_ent t i a b
  let X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ := fun i ↦ Matrix.of (Xm i)
  have hX_lim : ∀ i, Tendsto (fun j ↦ Xs (τ j) i) atTop (𝓝 (X i)) := fun i ↦
    (continuous_apply i).continuousAt.tendsto.comp hτ_lim
  have hγ_lim : Tendsto (fun j ↦ (1 : ℝ) / ((τ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hτ_mono.tendsto_atTop
  have hX_symm : ∀ i, (X i).IsSymm := fun i ↦
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      (hX_lim i) (Filter.Eventually.of_forall fun j ↦ (hJ (τ j) i).1)
  have hdiag_lim : Tendsto (fun j ↦ blockDiagMat e (Xs (τ j))) atTop (𝓝 (blockDiagMat e X)) := by
    refine tendsto_pi_nhds.mpr fun a ↦ tendsto_pi_nhds.mpr fun b ↦ ?_
    simp only [blockDiagMat, Matrix.reindex_apply, Matrix.submatrix_apply,
      Matrix.blockDiagonal'_apply]
    cases ha : e.symm a with | mk ia ja =>
    cases hb : e.symm b with | mk ib jb =>
    by_cases h : ia = ib
    · subst h
      have h1 := ((continuous_apply jb).comp (continuous_apply ja)).continuousAt.tendsto.comp
        (hX_lim ia)
      have h2 : Tendsto (fun j ↦ Xs (τ j) ia ja jb) atTop (𝓝 (X ia ja jb)) := h1
      simpa only [dite_true, cast_eq] using h2
    · simp only [dite_eq_right h]
      exact tendsto_const_nhds
  refine ⟨X, fun i ↦ ⟨fun j ↦ ξs (τ j) i, fun j ↦ qs (τ j) i, fun j ↦ Xs (τ j) i,
    fun j ↦ hJ (τ j) i, ?_, ?_, ?_, hX_lim i⟩, ?_, ?_⟩
  · exact Metric.tendsto_atTop.mpr fun η hη ↦ by
      obtain ⟨J, hJ'⟩ := Filter.eventually_atTop.mp (hγ_lim.eventually (Iio_mem_nhds hη))
      exact ⟨J, fun j hj ↦ (hξ_d (τ j) i).trans (hJ' j hj)⟩
  · exact Metric.tendsto_atTop.mpr fun η hη ↦ by
      obtain ⟨J, hJ'⟩ := Filter.eventually_atTop.mp (hγ_lim.eventually (Iio_mem_nhds hη))
      exact ⟨J, fun j hj ↦ (by simpa [Real.dist_eq] using (hu_d (τ j) i).trans (hJ' j hj))⟩
  · exact Metric.tendsto_atTop.mpr fun η hη ↦ by
      obtain ⟨J, hJ'⟩ := Filter.eventually_atTop.mp (hγ_lim.eventually (Iio_mem_nhds hη))
      exact ⟨J, fun j hj ↦ (hq_d (τ j) i).trans (hJ' j hj)⟩
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(blockDiagMat_isSymm e hX_symm).add (Matrix.isSymm_one.smul _), fun d ↦ ?_⟩
    have hc : Continuous fun q : Matrix (Fin M) (Fin M) ℝ × ℝ ↦
        star d ⬝ᵥ (q.1 + (1 / ε + L + 2 * q.2) • (1 : Matrix (Fin M) (Fin M) ℝ)).mulVec d := by
      simp only [dotProduct, mulVec]; fun_prop
    simpa [mul_zero, add_zero] using ge_of_tendsto
      (hc.continuousAt.tendsto.comp (hdiag_lim.prodMk_nhds hγ_lim))
      (Filter.Eventually.of_forall fun j ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hX_lb (τ j))).2 d)
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(hAsymm.add ((show (A * A).IsSymm by
        change (A * A)ᵀ = A * A; rw [Matrix.transpose_mul, hAsymm.eq]).smul ε)).sub
        (blockDiagMat_isSymm e hX_symm), fun d ↦ ?_⟩
    have hc : Continuous fun q : Matrix (Fin M) (Fin M) ℝ × ℝ ↦
        star d ⬝ᵥ (((A + q.2 • 1) + ε • ((A + q.2 • 1) * (A + q.2 • 1))) +
          q.2 • (1 : Matrix (Fin M) (Fin M) ℝ) - q.1).mulVec d := by
      simp only [dotProduct, mulVec]; fun_prop
    simpa [zero_smul, add_zero] using ge_of_tendsto
      (hc.continuousAt.tendsto.comp (hdiag_lim.prodMk_nhds hγ_lim))
      (Filter.Eventually.of_forall fun j ↦
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hX_ub (τ j))).2 d)

/-- **Full Crandall–Ishii–Lions (1992) Theorem 3.2 (Theorem on Sums) for Arbitrary `C²` Test
Functions:** for any `k : ℕ`, any block dimensions `N : Fin k → ℕ` (with block equivalence
`e : (Σ i : Fin k, Fin (N i)) ≃ Fin M`), any functions `u i` upper-semicontinuous on
`Metric.closedBall (blockGet e i x₀) r` (NO global boundedness, NO semiconvexity, NO `C^{1,1}`!),
and any `φ : (Fin M → ℝ) → ℝ` with `ContDiffAt ℝ 2 φ x₀`, if `x₀` maximizes
`(∑ i, u i (blockGet e i x)) - φ x` on `Metric.closedBall x₀ r`, then for every `ε > 0`, letting
`p := fun i ↦ fderiv ℝ φ x₀ (Pi.single i 1)` and
`A := Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) x₀ (Pi.single i 1) (Pi.single j 1)` (symmetric),
there exist symmetric matrices `X i : Matrix (Fin (N i)) (Fin (N i)) ℝ` such that:
1. `∀ i, memSuperjet2Closure (u i) (blockGet e i x₀) (blockGet e i p) (X i)`,
2. `(blockDiagMat e X + (1 / ε + euclOpNorm A) • 1).PosSemidef`,
3. `(A + ε • (A * A) - blockDiagMat e X).PosSemidef`.

This differs from [crandallishii1992] Theorem 3.2 only in taking `x₀` in the interior of the
local-maximum closed ball `closedBall x₀ r` rather than at a boundary point of a general locally
compact subset `O_i`. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Full k-function Theorem on Sums for arbitrary C^2 test functions"
  (relation := adapted)]
theorem crandall_ishii_sums {k M : ℕ} {N : Fin k → ℕ}
    (e : (Σ i : Fin k, Fin (N i)) ≃ Fin M)
    {u : ∀ i : Fin k, (Fin (N i) → ℝ) → ℝ}
    {φ : (Fin M → ℝ) → ℝ} {x₀ : Fin M → ℝ} {ε r : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hu_usc : ∀ i : Fin k, UpperSemicontinuousOn (u i) (Metric.closedBall (blockGet e i x₀) r))
    (hφ : ContDiffAt ℝ 2 φ x₀)
    (hmax : ∀ x ∈ Metric.closedBall x₀ r,
      (∑ i : Fin k, u i (blockGet e i x)) - φ x ≤
        (∑ i : Fin k, u i (blockGet e i x₀)) - φ x₀) :
    let p : Fin M → ℝ := fun i ↦ fderiv ℝ φ x₀ (Pi.single i 1)
    let A : Matrix (Fin M) (Fin M) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) x₀ (Pi.single i 1) (Pi.single j 1)
    ∃ X : ∀ i : Fin k, Matrix (Fin (N i)) (Fin (N i)) ℝ,
      (∀ i : Fin k, memSuperjet2Closure (u i) (blockGet e i x₀) (blockGet e i p) (X i)) ∧
      (blockDiagMat e X + (1 / ε + euclOpNorm A) • (1 : Matrix (Fin M) (Fin M) ℝ)).PosSemidef ∧
      (A + ε • (A * A) - blockDiagMat e X).PosSemidef := by
  obtain ⟨hAsymm, hφ_sup, _⟩ := taylor2_of_contDiffAt_two hφ
  exact crandall_ishii_sums_of_superjet2 e hr (euclOpNorm_nonneg _) hε
    (euclOpNorm_sub_posSemidef hAsymm) hu_usc hφ_sup hmax

/-- Canonical equivalence `(Σ i : Fin 2, Fin (![n, m] i)) ≃ Fin (n + m)` for two-function
Crandall–Ishii with arbitrary `C²` test function `φ(x, y)`. -/
def sumTwoBlockEquiv (n m : ℕ) : (Σ i : Fin 2, Fin (![n, m] i)) ≃ Fin (n + m) where
  toFun s := match s with
    | ⟨0, j⟩ => finSumFinEquiv (Sum.inl j)
    | ⟨1, j⟩ => finSumFinEquiv (Sum.inr j)
  invFun a := match finSumFinEquiv.symm a with
    | Sum.inl j => ⟨0, j⟩
    | Sum.inr j => ⟨1, j⟩
  left_inv s := by
    rcases s with ⟨i, j⟩; fin_cases i <;> simp
  right_inv a := by
    cases h : finSumFinEquiv.symm a with
    | inl j => simpa [h] using finSumFinEquiv.apply_symm_apply a
    | inr j => simpa [h] using finSumFinEquiv.apply_symm_apply a

/-- **Two-function Crandall–Ishii Lemma for Arbitrary `C²` Test Functions `φ(x, y)`
(Crandall–Ishii–Lions 1992, Theorem 3.2, `k = 2`):**
for arbitrary `u : (Fin n → ℝ) → ℝ` u.s.c. on `closedBall x₀ r`, `v : (Fin m → ℝ) → ℝ` l.s.c.
on `closedBall y₀ r` (NO global boundedness, NO semiconvexity, NO `C^{1,1}`!), and any
`φ : (Fin (n + m) → ℝ) → ℝ` with `ContDiffAt ℝ 2 φ (finSumFinEquiv-join x₀ y₀)`, if `(x₀, y₀)`
maximizes `u x - v y - φ (x, y)` on `closedBall (x₀, y₀) r`, then for every `ε > 0`, letting
`p = (pₓ, p_y) = Dφ(x₀, y₀)` and `A = D²φ(x₀, y₀)`, there exist symmetric matrices
`X : Matrix (Fin n) (Fin n) ℝ` and `Y : Matrix (Fin m) (Fin m) ℝ` such that:
1. `memSuperjet2Closure u x₀ pₓ X`,
2. `memSubjet2Closure v y₀ (-p_y) Y`,
3. `-(1 / ε + euclOpNorm A) • 1 ≤ fromBlocks X 0 0 (-Y) ≤ A + ε • (A * A)`.

This differs from [crandallishii1992] Theorem 3.2 (`k = 2`) only in taking `(x₀, y₀)` in the
interior of the local-maximum closed ball. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Two-function Crandall–Ishii lemma for arbitrary C^2 test functions"
  (relation := adapted)]
theorem crandall_ishii_c2 {n m : ℕ}
    {u : (Fin n → ℝ) → ℝ} {v : (Fin m → ℝ) → ℝ}
    {φ : (Fin (n + m) → ℝ) → ℝ} {x₀ : Fin n → ℝ} {y₀ : Fin m → ℝ} {ε r : ℝ}
    (hr : 0 < r) (hε : 0 < ε)
    (hu_usc : UpperSemicontinuousOn u (Metric.closedBall x₀ r))
    (hv_lsc : LowerSemicontinuousOn v (Metric.closedBall y₀ r))
    (hφ : ContDiffAt ℝ 2 φ (fun a ↦ Sum.elim x₀ y₀ (finSumFinEquiv.symm a)))
    (hmax : ∀ z ∈ Metric.closedBall (fun a ↦ Sum.elim x₀ y₀ (finSumFinEquiv.symm a)) r,
      u (fun j ↦ z (finSumFinEquiv (Sum.inl j))) -
        v (fun j ↦ z (finSumFinEquiv (Sum.inr j))) - φ z ≤
      u x₀ - v y₀ - φ (fun a ↦ Sum.elim x₀ y₀ (finSumFinEquiv.symm a))) :
    let z₀ : Fin (n + m) → ℝ := fun a ↦ Sum.elim x₀ y₀ (finSumFinEquiv.symm a)
    let p : Fin (n + m) → ℝ := fun i ↦ fderiv ℝ φ z₀ (Pi.single i 1)
    let px : Fin n → ℝ := fun j ↦ p (finSumFinEquiv (Sum.inl j))
    let py : Fin m → ℝ := fun j ↦ p (finSumFinEquiv (Sum.inr j))
    let A : Matrix (Fin (n + m)) (Fin (n + m)) ℝ :=
      Matrix.of fun i j ↦ fderiv ℝ (fderiv ℝ φ) z₀ (Pi.single i 1) (Pi.single j 1)
    ∃ (X : Matrix (Fin n) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin m) ℝ),
      let DXY := (Matrix.fromBlocks X 0 0 (-Y)).reindex finSumFinEquiv finSumFinEquiv
      memSuperjet2Closure u x₀ px X ∧
      memSubjet2Closure v y₀ (-py) Y ∧
      (DXY + (1 / ε + euclOpNorm A) • (1 : Matrix (Fin (n + m)) (Fin (n + m)) ℝ)).PosSemidef ∧
      (A + ε • (A * A) - DXY).PosSemidef := by
  intro z₀ p px py A
  let e := sumTwoBlockEquiv n m
  let uv : ∀ i : Fin 2, (Fin (![n, m] i) → ℝ) → ℝ := fun i ↦ match i with
    | 0 => u
    | 1 => fun y ↦ -v y
  have hbg0 : ∀ z, blockGet e 0 z = fun j ↦ z (finSumFinEquiv (Sum.inl j)) := fun _ ↦ rfl
  have hbg1 : ∀ z, blockGet e 1 z = fun j ↦ z (finSumFinEquiv (Sum.inr j)) := fun _ ↦ rfl
  have hbg0_z0 : blockGet e 0 z₀ = x₀ := by
    funext j; change Sum.elim x₀ y₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl j))) = x₀ j
    rw [finSumFinEquiv.symm_apply_apply]; rfl
  have hbg1_z0 : blockGet e 1 z₀ = y₀ := by
    funext j; change Sum.elim x₀ y₀ (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr j))) = y₀ j
    rw [finSumFinEquiv.symm_apply_apply]; rfl
  have huv_usc : ∀ i : Fin 2,
      UpperSemicontinuousOn (uv i) (Metric.closedBall (blockGet e i z₀) r) :=
    fun i ↦ by
      fin_cases i
      · change UpperSemicontinuousOn u (Metric.closedBall (blockGet e 0 z₀) r)
        rw [hbg0_z0]; exact hu_usc
      · change UpperSemicontinuousOn (fun y ↦ -v y) (Metric.closedBall (blockGet e 1 z₀) r)
        rw [hbg1_z0]; exact hv_lsc.neg
  have hmax' : ∀ z ∈ Metric.closedBall z₀ r,
      (∑ i : Fin 2, uv i (blockGet e i z)) - φ z ≤
        (∑ i : Fin 2, uv i (blockGet e i z₀)) - φ z₀ := fun z hz ↦ by
    have h := hmax z hz
    rw [Fin.sum_univ_two, Fin.sum_univ_two]
    change u (blockGet e 0 z) + (-v (blockGet e 1 z)) - φ z ≤
      u (blockGet e 0 z₀) + (-v (blockGet e 1 z₀)) - φ z₀
    rw [hbg0, hbg1, hbg0_z0, hbg1_z0]
    linarith
  obtain ⟨Z, hZ_jet, hZ_lb, hZ_ub⟩ := crandall_ishii_sums e hr hε huv_usc hφ hmax'
  let X : Matrix (Fin n) (Fin n) ℝ := Z 0
  let Y : Matrix (Fin m) (Fin m) ℝ := -Z 1
  have hD_eq : blockDiagMat e Z =
      (Matrix.fromBlocks X 0 0 (-Y)).reindex finSumFinEquiv finSumFinEquiv := by
    ext a b
    have hD_apply : blockDiagMat e Z a b =
        Matrix.blockDiagonal' Z (e.symm a) (e.symm b) := rfl
    have hB_apply : (Matrix.fromBlocks X 0 0 (-Y)).reindex finSumFinEquiv finSumFinEquiv a b =
        Matrix.fromBlocks X 0 0 (-Y) (finSumFinEquiv.symm a) (finSumFinEquiv.symm b) := rfl
    rw [hD_apply, hB_apply]
    cases ha : finSumFinEquiv.symm a with
    | inl ja =>
      cases hb : finSumFinEquiv.symm b with
      | inl jb =>
        rw [show e.symm a = ⟨0, ja⟩ by simp [e, sumTwoBlockEquiv, ha],
            show e.symm b = ⟨0, jb⟩ by simp [e, sumTwoBlockEquiv, hb]]
        exact (Matrix.blockDiagonal'_apply_eq Z 0 ja jb).trans
          (Matrix.fromBlocks_apply₁₁ X 0 0 (-Y) ja jb).symm
      | inr jb =>
        rw [show e.symm a = ⟨0, ja⟩ by simp [e, sumTwoBlockEquiv, ha],
            show e.symm b = ⟨1, jb⟩ by simp [e, sumTwoBlockEquiv, hb]]
        exact (Matrix.blockDiagonal'_apply_ne Z (k := 0) (k' := 1) ja jb
          (by decide : (0 : Fin 2) ≠ 1)).trans
          (Matrix.fromBlocks_apply₁₂ X 0 0 (-Y) ja jb).symm
    | inr ja =>
      cases hb : finSumFinEquiv.symm b with
      | inl jb =>
        rw [show e.symm a = ⟨1, ja⟩ by simp [e, sumTwoBlockEquiv, ha],
            show e.symm b = ⟨0, jb⟩ by simp [e, sumTwoBlockEquiv, hb]]
        exact (Matrix.blockDiagonal'_apply_ne Z (k := 1) (k' := 0) ja jb
          (by decide : (1 : Fin 2) ≠ 0)).trans
          (Matrix.fromBlocks_apply₂₁ X 0 0 (-Y) ja jb).symm
      | inr jb =>
        rw [show e.symm a = ⟨1, ja⟩ by simp [e, sumTwoBlockEquiv, ha],
            show e.symm b = ⟨1, jb⟩ by simp [e, sumTwoBlockEquiv, hb]]
        have h1 : Matrix.blockDiagonal' Z ⟨1, ja⟩ ⟨1, jb⟩ = Z 1 ja jb :=
          Matrix.blockDiagonal'_apply_eq Z 1 ja jb
        have h2 : Matrix.fromBlocks X 0 0 (-Y) (Sum.inr ja) (Sum.inr jb) = Z 1 ja jb := by
          rw [Matrix.fromBlocks_apply₂₂, show -Y = Z 1 from neg_neg (Z 1)]
        rw [h1, h2]
  refine ⟨X, Y, ?_, ?_, ?_, ?_⟩
  · simpa [uv, hbg0_z0, hbg0, px, X] using hZ_jet 0
  · obtain ⟨ys, qs, Ys, hJ, hy_l, hv_l, hq_l, hY_l⟩ := hZ_jet 1
    change Tendsto ys atTop (𝓝 (blockGet e 1 z₀)) at hy_l
    rw [hbg1_z0] at hy_l
    change Tendsto (fun k ↦ -v (ys k)) atTop (𝓝 (-v (blockGet e 1 z₀))) at hv_l
    rw [hbg1_z0] at hv_l
    change Tendsto qs atTop (𝓝 (blockGet e 1 p)) at hq_l
    rw [hbg1] at hq_l
    change Tendsto Ys atTop (𝓝 (Z 1)) at hY_l
    refine ⟨ys, fun k ↦ -qs k, fun k ↦ -Ys k, fun k ↦ ?_, hy_l,
      by simpa using hv_l.neg, hq_l.neg, hY_l.neg⟩
    refine ⟨(hJ k).1.neg, fun η hη ↦ ((hJ k).2 η hη).mono fun y hy ↦ ?_⟩
    have hy' : -v y ≤ -v (ys k) + dotProduct (qs k) (y - ys k) +
        (1 / 2 : ℝ) * quadForm (Ys k) (y - ys k) + η * euclSq (y - ys k) := hy
    have hdp : (-qs k) ⬝ᵥ (y - ys k) = -(qs k ⬝ᵥ (y - ys k)) := by
      simp only [dotProduct, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
    have hqf : quadForm (-Ys k) (y - ys k) = -quadForm (Ys k) (y - ys k) := by
      simp only [quadForm, dotProduct, mulVec, Matrix.neg_apply, neg_mul,
        Finset.sum_neg_distrib, mul_neg]
    have hgoal : v (ys k) + (-qs k) ⬝ᵥ (y - ys k) +
        (1 / 2 : ℝ) * quadForm (-Ys k) (y - ys k) - η * euclSq (y - ys k) ≤ v y := by
      rw [hdp, hqf]; linarith
    exact hgoal
  · rwa [← hD_eq]
  · rwa [← hD_eq]

end CrandallIshiiTheoremOnSums

end OptimizationDynamics.PDE.Viscosity
