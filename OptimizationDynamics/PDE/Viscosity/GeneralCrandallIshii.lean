/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.AlexandrovCrandallIshii
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.Compactness.Compact

/-!
# General Crandall–Ishii Lemma (Theorem 3.2) for Bounded u.s.c. / l.s.c. Functions on `ℝⁿ`

This module combines `CrandallIshiiLemma.lean` (sup-convolution attainment, semiconvexity, and
exact superjet transfer) with `AlexandrovCrandallIshii.lean` (Hahn–Banach subdifferential
existence, Moreau–Yosida resolvent, Alexandrov twice-differentiability a.e., general Jensen
lemma A.3, and semiconvex Crandall–Ishii theorem 3.2) to prove the **full textbook
Crandall–Ishii–Lions (1992) Theorem 3.2** for **arbitrary bounded upper-semicontinuous `u` and
lower-semicontinuous `v`** on `Fin n → ℝ` — with **no `C^{1,1}` assumption, no semiconvexity
assumption, and no `hCI` hypothesis**:

1. **Symmetric inf-convolution lemmas (CIL Lemma A.5):**
   - `infConv_eq_neg_supConv`, `infConv_attained`, `infConv_isSemiconcave`,
     `memSubjet2_of_infConv_memSubjet2`.
2. **Shifted sup-convolution (for linear-tilt doubling variables):**
   - `shifted_supConv_attained`, `shifted_supConv_isSemiconvex`,
     `shifted_supConv_continuous`, `memSuperjet2_of_shifted_supConv`.
3. **General Crandall–Ishii Theorem 3.2 (`crandall_ishii_theorem_general`):**
   - Given bounded u.s.c. `u`, bounded l.s.c. `v`, `α > 0`, `δ > 0`, and a global maximizer
     `(x₀, y₀)` of `u x - v y - (α / 2) * euclSq (x - y)`, setting `p₀ := α • (x₀ - y₀)` and
     `α' := α + 2 * δ * α ^ 2`, yields symmetric `X, Y : Matrix (Fin n) (Fin n) ℝ` with:
     - **`memSuperjet2Closure u x₀ p₀ X`**,
     - **`memSubjet2Closure v y₀ p₀ Y`**,
     - **`(fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1) -
         fromBlocks X 0 0 (-Y)).PosSemidef`**,
     - **`(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`**,
     - **`(Y - X).PosSemidef`**.
4. **Unconditional Elliptic Comparison Principle (`second_order_comparison_no_hCI_usc`):**
   - Eliminates **both** `hCI` and `C^{1,1}` (and semiconvexity!) completely for bounded
     u.s.c. viscosity subsolutions and l.s.c. viscosity supersolutions of proper degenerate
     elliptic PDEs `F(x, u, Du, D²u) = 0` on compact `K ⊆ Fin n → ℝ` under CIL (3.14).

## References

* [crandallishii1992], Theorem 3.2, Theorem 3.3, and Lemma A.5.
* [evans2010], Chapter 10.
-/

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

/-- **Full Textbook Crandall–Ishii Lemma (Crandall–Ishii–Lions 1992, Theorem 3.2):**
for **arbitrary bounded upper-semicontinuous `u`** and **arbitrary bounded lower-semicontinuous
`v`** on `Fin n → ℝ` (with **no `C^{1,1}` assumption and no semiconvexity assumption!**),
if `(x₀, y₀)` globally maximizes `u x - v y - (α / 2) * euclSq (x - y)` (`α > 0`), then for
**every `δ > 0`**, setting `p₀ := α • (x₀ - y₀)` and `α' := α + 2 * δ * α ^ 2`, there exist
symmetric matrices `X, Y : Matrix (Fin n) (Fin n) ℝ` such that:
1. **`memSuperjet2Closure u x₀ p₀ X`**,
2. **`memSubjet2Closure v y₀ p₀ Y`**,
3. **`(fromBlocks (α' • 1) (-(α' • 1)) (-(α' • 1)) (α' • 1) -
     fromBlocks X 0 0 (-Y)).PosSemidef`**,
4. **`(X + (1 / δ + 2 * α) • 1).PosSemidef ∧ ((1 / δ + 2 * α) • 1 - Y).PosSemidef`**,
5. **`(Y - X).PosSemidef`**. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Full Crandall–Ishii lemma for bounded u.s.c./l.s.c. functions on R^n"
  (relation := adapted)]
theorem crandall_ishii_theorem_general {M α δ : ℝ}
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

/-- **Unconditional Second-Order Elliptic Comparison Principle for Bounded u.s.c. / l.s.c.
Viscosity Solutions (Crandall–Ishii–Lions 1992, Theorem 3.3):**
eliminates **both** `hCI` and `C^{1,1}` (and semiconvexity!) completely using
`crandall_ishii_theorem_general` together with the zero-extension trick
`ũ x := if x ∈ K then u x else -M`, `ṽ y := if y ∈ K then v y else M`. -/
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
  -- Apply `crandall_ishii_theorem_general` with `δ := 1 / (2 * α)` (`α' = 2 * α`).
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
    crandall_ishii_theorem_general (M := M') (α := α) (δ := δ)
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

end OptimizationDynamics.PDE.Viscosity
