/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.CrandallIshiiLemma
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Compactness.Compact

/-!
# Alexandrov's Theorem, General Jensen Lemma & Full Crandall–Ishii Lemma on `ℝⁿ`

This module removes the `C^{1,1}` regularity restriction from `CrandallIshiiLemma.lean`,
proving the full textbook theorems of Evans–Gariepy (Theorem 6.9) and
Crandall–Ishii–Lions (*User's Guide*, Bull. AMS 27, 1992, Theorem 3.2 & Lemma A.3) on `Fin n → ℝ`:

1. **Convex subdifferential & Moreau–Yosida resolvent `J = (I + ∂f)⁻¹`:**
   - `memSubdiff f x p`: `∀ z, f x + dotProduct p (z - x) ≤ f z`.
   - **`subdiff_nonempty_of_continuous_convex`**: existence of a subgradient at every point
     of any continuous convex `f : (Fin n → ℝ) → ℝ` (via Hahn–Banach separation on the open
     strict epigraph).
   - **`convexProx_existsUnique`**, **`convexProx_spec`**, **`convexProx_surjective`**,
     **`convexProx_firmly_nonexpansive`**, **`convexProx_lipschitz`**, **`subdiff_local_bound`**.
2. **Alexandrov's Twice-Differentiability Theorem (`alexandrov_twice_diff_ae`):**
   - **`subdiff_singleton_of_prox_det_ne_zero`**: where `J` is Fréchet-differentiable with
     invertible Jacobian `L` (`det L ≠ 0`), `∂f(J y) = {y - J y}` is a singleton!
   - **`alexandrov_at_invertible_prox`**: at every such `y`, setting `x = J y`, `p = y - x`, and
     `H = symmPart (L⁻¹ - I)`, we have **`H.PosSemidef`** AND
     **`memSuperjet2 f x p H ∧ memSubjet2 f x p H`** (proved via the exact Riemann-sum sandwich
     along rays `[x, x + h]`, zero `intervalIntegral`!).
   - **`alexandrov_twice_diff_ae`**: Lebesgue-a.e. `x ∈ Fin n → ℝ` admits a symmetric PSD
     Alexandrov second-order Taylor jet `(p, H)` of `f` (proved via Rademacher on `J`,
     `volume_image_zero_of_lipschitz` on `N₁`, and Mathlib's
     `addHaar_image_le_lintegral_abs_det_fderiv` on `N₂ = { det (fderiv ℝ J y) = 0 }`!).
   - **`alexandrov_semiconvex_ae`**: immediate corollary for any continuous `λ`-semiconvex `φ`!
3. **General Jensen's Maximum-Principle Lemma (`jensen_lemma_semiconvex`, CIL Lemma A.3):**
   - Proves the exact 5-line `2 λ`-Lipschitz estimate on the upper contact slope map over
     `Kset ∩ ball x₀ (r / 3)`, giving `volume Kset > 0` via Hausdorff measure and intersecting
     the full-measure Alexandrov set `alexandrov_semiconvex_ae`!
   - Yields `x ∈ ball x₀ r`, `p` with `‖p‖ < δ`, symmetric `H` with
     `memSuperjet2 φ x p H ∧ memSubjet2 φ x p H`, **`(-H).PosSemidef`**, and
     **`(H + λ • 1).PosSemidef`**!
4. **General Crandall–Ishii Lemma for Semiconvex/Semiconcave Pairs (CIL Theorem 3.2):**
   - **`crandall_ishii_semiconvex_semiconcave`**: eliminates `C^{1,1}` completely for arbitrary
     continuous `c`-semiconvex `u` and `c`-semiconcave `v`, yielding exact block PSD inequality
     `fromBlocks X 0 0 (-Y) ⪯ fromBlocks (α • 1) (-(α • 1)) (-(α • 1)) (α • 1)`,
     `(Y - X).PosSemidef`, and `memSuperjet2Closure u x₀ (α • (x₀ - y₀)) X` /
     `memSubjet2Closure v y₀ (α • (x₀ - y₀)) Y` (ready to apply directly to
     `supConv ε u` / `infConv ε v` via `CrandallIshiiLemma.lean`).

## References

* [crandallishii1992], Theorem 3.2, Theorem A.2 (Alexandrov), Lemma A.3 (Jensen), Lemma A.5.
* [evans2010], Chapter 10 (viscosity solutions).
-/

set_option linter.style.longFile 2000

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset MeasureTheory
open scoped BigOperators NNReal ENNReal

section ConvexSubdiffAndProx

variable {n : ℕ}

/-- Convex subdifferential membership `p ∈ ∂f(x)`. -/
def memSubdiff (f : (Fin n → ℝ) → ℝ) (x p : Fin n → ℝ) : Prop :=
  ∀ z : Fin n → ℝ, f x + dotProduct p (z - x) ≤ f z

/-- Euclidean norm squared monotonicity helper: `euclSq v ≤ card * ‖v‖²`. -/
theorem euclSq_le_card_mul_norm_sq (v : Fin n → ℝ) :
    euclSq v ≤ (Fintype.card (Fin n) : ℝ) * ‖v‖ ^ 2 := by
  unfold euclSq dotProduct
  calc ∑ i : Fin n, v i * v i
      ≤ ∑ _i : Fin n, ‖v‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          have h := norm_le_pi_norm v i
          rw [Real.norm_eq_abs] at h
          have : v i * v i = |v i| ^ 2 := by rw [sq_abs]; ring
          rw [this]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
    _ = (Fintype.card (Fin n) : ℝ) * ‖v‖ ^ 2 := by simp

/-- Euclidean norm `√(euclSq v)`. -/
noncomputable def euclNorm (v : Fin n → ℝ) : ℝ := Real.sqrt (euclSq v)

theorem euclNorm_nonneg (v : Fin n → ℝ) : 0 ≤ euclNorm v := Real.sqrt_nonneg _

theorem euclNorm_sq (v : Fin n → ℝ) : euclNorm v ^ 2 = euclSq v :=
  Real.sq_sqrt (euclSq_nonneg v)

theorem abs_dotProduct_le_euclNorm (a b : Fin n → ℝ) :
    |dotProduct a b| ≤ euclNorm a * euclNorm b := by
  have hcs : (dotProduct a b) ^ 2 ≤ euclSq a * euclSq b := by
    change (∑ i : Fin n, a i * b i) ^ 2 ≤ (∑ i : Fin n, a i * a i) * (∑ i : Fin n, b i * b i)
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a b
    have hsq1 : ∑ i : Fin n, a i ^ 2 = ∑ i : Fin n, a i * a i :=
      Finset.sum_congr rfl fun i _ ↦ pow_two (a i)
    have hsq2 : ∑ i : Fin n, b i ^ 2 = ∑ i : Fin n, b i * b i :=
      Finset.sum_congr rfl fun i _ ↦ pow_two (b i)
    rwa [hsq1, hsq2] at h
  have hsq : |dotProduct a b| ^ 2 ≤ (euclNorm a * euclNorm b) ^ 2 := by
    rw [sq_abs, mul_pow, euclNorm_sq, euclNorm_sq]; exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))

theorem norm_le_euclNorm (v : Fin n → ℝ) : ‖v‖ ≤ euclNorm v := by
  by_cases hn : n = 0
  · subst hn; simp [euclNorm, euclSq, show v = 0 from funext fun i ↦ Fin.elim0 i]
  · have : Nonempty (Fin n) := ⟨⟨0, Nat.pos_of_ne_zero hn⟩⟩
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun j : Fin n ↦ ‖v j‖₊)
    have hni : ‖v‖ = |v i| := by
      rw [Pi.norm_def, ← Finset.sup'_eq_sup Finset.univ_nonempty, hi]; simp [Real.norm_eq_abs]
    have hsq : ‖v‖ ^ 2 ≤ euclNorm v ^ 2 := by
      rw [hni, sq_abs, euclNorm_sq]
      have hs := Finset.single_le_sum (fun j _ ↦ mul_self_nonneg (v j)) (Finset.mem_univ i)
      unfold euclSq dotProduct; nlinarith
    exact le_of_sq_le_sq hsq (euclNorm_nonneg _)

/-- **Existence of subgradients for every continuous convex `f : (Fin n → ℝ) → ℝ`:**
proved via geometric Hahn–Banach separation on the open strict epigraph `{ (z, t) | f z < t }`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Appendix, Existence of subgradients of finite convex functions on R^n" (relation := adapted)]
theorem subdiff_nonempty_of_continuous_convex {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (x : Fin n → ℝ) :
    ∃ p : Fin n → ℝ, memSubdiff f x p := by
  let E : Set ((Fin n → ℝ) × ℝ) := { q | f q.1 < q.2 }
  have hE_open : IsOpen E := isOpen_lt (hcont.comp continuous_fst) continuous_snd
  have hE_conv : Convex ℝ E := fun q₁ h₁ q₂ h₂ a b ha hb hab ↦ by
    have h1 : f q₁.1 < q₁.2 := h₁
    have h2 : f q₂.1 < q₂.2 := h₂
    have hc : f (a • q₁.1 + b • q₂.1) ≤ a * f q₁.1 + b * f q₂.1 :=
      hf.2 (mem_univ q₁.1) (mem_univ q₂.1) ha hb hab
    change f (a • q₁.1 + b • q₂.1) < a * q₁.2 + b * q₂.2
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      subst hb1; simpa using h2
    · linarith [mul_lt_mul_of_pos_left h1 ha', mul_le_mul_of_nonneg_left h2.le hb]
  have hx_not : (x, f x) ∉ E := by simp [E]
  obtain ⟨L, hL⟩ := geometric_hahn_banach_point_open hE_conv hE_open hx_not
  have hpos_t : 0 < L (0, 1) := by
    have h := hL (x, f x + 1) (by simp [E])
    have heq : L (x, f x + 1) = L (x, f x) + L (0, 1) := by
      have : (x, f x + 1) = (x, f x) + (0, 1) := by apply Prod.ext <;> simp
      rw [this, map_add]
    linarith
  let p : Fin n → ℝ := fun i ↦ -L (Pi.single i 1, 0) / L (0, 1)
  refine ⟨p, fun z ↦ ?_⟩
  have hdot : dotProduct p (z - x) = -L (z - x, 0) / L (0, 1) := by
    have hv : (z - x, (0 : ℝ)) = ∑ i : Fin n, (z i - x i) • (Pi.single i (1 : ℝ), (0 : ℝ)) := by
      apply Prod.ext
      · funext i; simp [Prod.fst_sum, Pi.single_apply]
      · simp [Prod.snd_sum]
    conv_rhs => rw [hv, map_sum]
    simp only [dotProduct, p, Pi.sub_apply, map_smul, smul_eq_mul, Finset.sum_div, neg_div]
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hsep : ∀ ε > 0, f x + dotProduct p (z - x) ≤ f z + ε := fun ε hε ↦ by
    have hlt := hL (z, f z + ε) (by simp [E, hε])
    have hsplit : (z, f z + ε) =
        (x, f x) + (z - x, 0) + (f z + ε - f x) • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      apply Prod.ext <;> simp
    rw [hsplit, map_add, map_add, map_smul, smul_eq_mul] at hlt
    have h1 : -L (z - x, 0) < (f z + ε - f x) * L (0, 1) := by linarith
    have h2 : -L (z - x, 0) / L (0, 1) < f z + ε - f x := (div_lt_iff₀ hpos_t).mpr h1
    rw [hdot]; linarith
  by_contra hbad; push Not at hbad
  have := hsep ((f x + dotProduct p (z - x) - f z) / 2) (by linarith)
  linarith

/-- **Unique existence of the Moreau–Yosida resolvent `J(y) = (I + ∂f)⁻¹(y)`.** -/
theorem convexProx_existsUnique {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (y : Fin n → ℝ) :
    ∃! x : Fin n → ℝ, ∀ z : Fin n → ℝ,
      f x + (1 / 2 : ℝ) * euclSq (x - y) ≤ f z + (1 / 2 : ℝ) * euclSq (z - y) := by
  obtain ⟨p₀, hp₀⟩ := subdiff_nonempty_of_continuous_convex hf hcont 0
  let φ : (Fin n → ℝ) → ℝ := fun x ↦ f x + (1 / 2 : ℝ) * euclSq (x - y)
  have hφ_cont : Continuous φ := hcont.add (continuous_const.mul (by
    unfold euclSq dotProduct; fun_prop))
  set C : ℝ := euclNorm p₀ + euclNorm y
  set R : ℝ := 2 * C + Real.sqrt (2 * |φ y - f 0| + 1) + 1
  have hC_nn : 0 ≤ C := add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _)
  have hR_pos : 0 < R := by dsimp [R]; linarith [Real.sqrt_nonneg (2 * |φ y - f 0| + 1)]
  obtain ⟨xstar, _, hmin_ball⟩ := (isCompact_closedBall (0 : Fin n → ℝ) R).exists_isMinOn
    ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hφ_cont.continuousOn
  have hmin_all : ∀ z : Fin n → ℝ, φ xstar ≤ φ z := fun z ↦ by
    by_cases hz : z ∈ Metric.closedBall (0 : Fin n → ℝ) R
    · exact hmin_ball hz
    · have hnorm : R < euclNorm z := by
        have hd : R < dist z 0 := by simpa [Metric.mem_closedBall, not_le] using hz
        rw [dist_zero_right] at hd; exact hd.trans_le (norm_le_euclNorm z)
      have hsup : f 0 + dotProduct p₀ z ≤ f z := by simpa using hp₀ z
      have hcs : -euclNorm p₀ * euclNorm z ≤ dotProduct p₀ z := by
        linarith [(abs_le.mp (abs_dotProduct_le_euclNorm p₀ z)).1]
      have htri : (euclNorm z - euclNorm y) ^ 2 ≤ euclSq (z - y) := by
        have h1 : euclSq (z - y) = euclSq z - 2 * dotProduct z y + euclSq y := by
          simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
            ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have h2 : dotProduct z y ≤ euclNorm z * euclNorm y :=
          (le_abs_self _).trans (abs_dotProduct_le_euclNorm z y)
        rw [h1]; nlinarith [euclNorm_sq z, euclNorm_sq y]
      have hφ_lb : f 0 + (1 / 2 : ℝ) * (euclNorm z - C) ^ 2 - (1 / 2 : ℝ) * C ^ 2 ≤ φ z := by
        dsimp [φ, C]; nlinarith [euclNorm_nonneg p₀, euclNorm_nonneg y, euclNorm_nonneg z]
      have hgap : C + Real.sqrt (2 * |φ y - f 0| + 1) < euclNorm z - C := by
        dsimp [R] at hnorm; linarith
      have hsq : C ^ 2 + (2 * |φ y - f 0| + 1) < (euclNorm z - C) ^ 2 := by
        have hs : Real.sqrt (2 * |φ y - f 0| + 1) ^ 2 = 2 * |φ y - f 0| + 1 :=
          Real.sq_sqrt (by linarith [abs_nonneg (φ y - f 0)])
        nlinarith [Real.sqrt_nonneg (2 * |φ y - f 0| + 1)]
      have hφy_le : φ y ≤ f 0 + |φ y - f 0| := by linarith [le_abs_self (φ y - f 0)]
      have hgt : φ y < φ z := by linarith
      have hy_in : y ∈ Metric.closedBall (0 : Fin n → ℝ) R := by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (norm_le_euclNorm y).trans (by
          dsimp [R, C]; linarith [euclNorm_nonneg p₀, euclNorm_nonneg y,
            Real.sqrt_nonneg (2 * |φ y - f 0| + 1)])
      exact (hmin_ball hy_in).trans hgt.le
  refine ⟨xstar, hmin_all, fun x' hx' ↦ ?_⟩
  have h1 := hmin_all ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • x')
  have hfc : f ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • x') ≤
      (1 / 2 : ℝ) * f xstar + (1 / 2 : ℝ) * f x' :=
    hf.2 (mem_univ xstar) (mem_univ x') (by norm_num) (by norm_num) (by norm_num)
  have hpara : euclSq ((1 / 2 : ℝ) • xstar + (1 / 2 : ℝ) • x' - y) =
      (1 / 2 : ℝ) * euclSq (xstar - y) + (1 / 2 : ℝ) * euclSq (x' - y) -
        (1 / 4 : ℝ) * euclSq (xstar - x') := by
    simp only [euclSq, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h2 := hx' xstar
  have hle : euclSq (xstar - x') ≤ 0 := by dsimp [φ] at h1 h2; linarith [hfc, hpara]
  exact (sub_eq_zero.mp ((euclSq_eq_zero_iff _).mp
    (le_antisymm hle (euclSq_nonneg _)))).symm

/-- **Moreau–Yosida resolvent `J(y) = (I + ∂f)⁻¹(y)`** of a continuous convex `f : ℝⁿ → ℝ`. -/
noncomputable def convexProx (f : (Fin n → ℝ) → ℝ)
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) (y : Fin n → ℝ) : Fin n → ℝ :=
  (convexProx_existsUnique hf hcont y).choose

/-- **Optimality condition:** `y - convexProx f y ∈ ∂f(convexProx f y)`. -/
theorem convexProx_spec {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f)
    (y : Fin n → ℝ) :
    memSubdiff f (convexProx f hf hcont y) (y - convexProx f hf hcont y) := by
  set x := convexProx f hf hcont y
  have hmin : ∀ z, f x + (1 / 2 : ℝ) * euclSq (x - y) ≤ f z + (1 / 2 : ℝ) * euclSq (z - y) :=
    (convexProx_existsUnique hf hcont y).choose_spec.1
  intro z
  have hineq : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      dotProduct (y - x) (z - x) - (t / 2) * euclSq (z - x) ≤ f z - f x := fun t ht ↦ by
    have h1 := hmin ((1 - t) • x + t • z)
    have hfc : f ((1 - t) • x + t • z) ≤ (1 - t) * f x + t * f z :=
      hf.2 (mem_univ x) (mem_univ z) (by linarith [ht.2]) ht.1.le (by ring)
    have hexp : euclSq ((1 - t) • x + t • z - y) =
        euclSq (x - y) - 2 * t * dotProduct (y - x) (z - x) + t ^ 2 * euclSq (z - x) := by
      simp only [euclSq, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hmul : t * (dotProduct (y - x) (z - x) - (t / 2) * euclSq (z - x)) ≤ t * (f z - f x) := by
      linarith [h1, hfc, hexp]
    exact le_of_mul_le_mul_left hmul ht.1
  by_contra hbad; push Not at hbad
  set D := f x + dotProduct (y - x) (z - x) - f z
  have hD : 0 < D := by dsimp [D]; linarith
  set t := min (1 / 2 : ℝ) (D / (euclSq (z - x) + 1))
  have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hD (by linarith [euclSq_nonneg (z - x)]))
  have ht_lt : t < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have h1 := hineq t ⟨ht_pos, ht_lt⟩
  have h2 : (t / 2) * euclSq (z - x) ≤ D / 2 := by
    have hle : t ≤ D / (euclSq (z - x) + 1) := min_le_right _ _
    have hne : euclSq (z - x) + 1 ≠ 0 := by linarith [euclSq_nonneg (z - x)]
    calc (t / 2) * euclSq (z - x)
        ≤ ((D / (euclSq (z - x) + 1)) / 2) * (euclSq (z - x) + 1) :=
          mul_le_mul (by linarith) (by linarith) (euclSq_nonneg _)
            (div_nonneg (div_nonneg hD.le (by linarith [euclSq_nonneg (z - x)])) (by norm_num))
      _ = D / 2 := by field_simp [hne]
  linarith

/-- **Surjectivity of `convexProx`:** if `p ∈ ∂f(x)`, then `convexProx f (x + p) = x`. -/
theorem convexProx_surjective {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f)
    {x p : Fin n → ℝ} (hp : memSubdiff f x p) :
    convexProx f hf hcont (x + p) = x := by
  refine ((convexProx_existsUnique hf hcont (x + p)).choose_spec.2 x fun z ↦ ?_).symm
  have hexp : euclSq (z - (x + p)) = euclSq p - 2 * dotProduct p (z - x) + euclSq (z - x) := by
    simp only [euclSq, dotProduct, Pi.add_apply, Pi.sub_apply, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  have h0 : euclSq (x - (x + p)) = euclSq p := by
    simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [h0, hexp]; linarith [hp z, euclSq_nonneg (z - x)]

/-- **Firm nonexpansiveness of `convexProx`:**
`euclSq (J y₁ - J y₂) ≤ dotProduct (y₁ - y₂) (J y₁ - J y₂)`. -/
theorem convexProx_firmly_nonexpansive {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (y₁ y₂ : Fin n → ℝ) :
    euclSq (convexProx f hf hcont y₁ - convexProx f hf hcont y₂) ≤
      dotProduct (y₁ - y₂) (convexProx f hf hcont y₁ - convexProx f hf hcont y₂) := by
  have h1 := convexProx_spec hf hcont y₁ (convexProx f hf hcont y₂)
  have h2 := convexProx_spec hf hcont y₂ (convexProx f hf hcont y₁)
  set x₁ := convexProx f hf hcont y₁; set x₂ := convexProx f hf hcont y₂
  have hadd : dotProduct (y₁ - x₁) (x₂ - x₁) + dotProduct (y₂ - x₂) (x₁ - x₂) ≤ 0 := by linarith
  have hid : dotProduct (y₁ - x₁) (x₂ - x₁) + dotProduct (y₂ - x₂) (x₁ - x₂) =
      euclSq (x₁ - x₂) - dotProduct (y₁ - y₂) (x₁ - x₂) := by
    simp only [euclSq, dotProduct, Pi.sub_apply, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  linarith

/-- **Euclidean `1`-Lipschitzness of `convexProx`:**
`euclNorm (J y₁ - J y₂) ≤ euclNorm (y₁ - y₂)`. -/
theorem convexProx_eucl_nonexpansive {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ univ f)
    (hcont : Continuous f) (y₁ y₂ : Fin n → ℝ) :
    euclNorm (convexProx f hf hcont y₁ - convexProx f hf hcont y₂) ≤ euclNorm (y₁ - y₂) := by
  set d := convexProx f hf hcont y₁ - convexProx f hf hcont y₂
  have h1 := convexProx_firmly_nonexpansive hf hcont y₁ y₂
  have h2 : dotProduct (y₁ - y₂) d ≤ euclNorm (y₁ - y₂) * euclNorm d :=
    (le_abs_self _).trans (abs_dotProduct_le_euclNorm _ _)
  have hsq : euclNorm d ^ 2 ≤ euclNorm (y₁ - y₂) * euclNorm d := by
    rw [euclNorm_sq]; exact h1.trans h2
  by_cases hd : euclNorm d = 0
  · rw [hd]; exact euclNorm_nonneg _
  · have hpos : 0 < euclNorm d := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm hd)
    nlinarith

/-- **Sup-norm Lipschitzness of `convexProx` on `Fin n → ℝ` (for Mathlib Rademacher).** -/
theorem convexProx_lipschitz {f : (Fin n → ℝ) → ℝ} (hf : ConvexOn ℝ univ f) (hcont : Continuous f) :
    LipschitzWith ⟨Real.sqrt (Fintype.card (Fin n) : ℝ), Real.sqrt_nonneg _⟩
      (convexProx f hf hcont) := by
  refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  calc ‖convexProx f hf hcont y₁ - convexProx f hf hcont y₂‖
      ≤ euclNorm (convexProx f hf hcont y₁ - convexProx f hf hcont y₂) := norm_le_euclNorm _
    _ ≤ euclNorm (y₁ - y₂) := convexProx_eucl_nonexpansive hf hcont y₁ y₂
    _ ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * ‖y₁ - y₂‖ ^ 2) :=
        Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq _)
    _ = Real.sqrt (Fintype.card (Fin n) : ℝ) * ‖y₁ - y₂‖ := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Local boundedness of convex subdifferentials:** if `|f| ≤ M` on `closedBall x₀ (r + 1)`,
then every `p ∈ ∂f(x)` (`x ∈ closedBall x₀ r`) satisfies `‖p‖ ≤ 2 * M`. -/
theorem subdiff_local_bound {f : (Fin n → ℝ) → ℝ} {x₀ x p : Fin n → ℝ} {r M : ℝ}
    (hx : x ∈ Metric.closedBall x₀ r) (hM : ∀ z ∈ Metric.closedBall x₀ (r + 1), |f z| ≤ M)
    (hp : memSubdiff f x p) : ‖p‖ ≤ 2 * M := by
  have hM_nn : 0 ≤ M := (abs_nonneg _).trans (hM x (Metric.closedBall_subset_closedBall
    (by linarith) hx))
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hpos_m : x + Pi.single i 1 ∈ Metric.closedBall x₀ (r + 1) := by
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (x + Pi.single i 1) x₀
        ≤ dist (x + Pi.single i 1) x + dist x x₀ := dist_triangle _ _ _
      _ ≤ 1 + r := by
          gcongr
          rw [dist_eq_norm, show x + Pi.single i 1 - x = Pi.single i 1 by abel]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
      _ = r + 1 := by ring
  have hneg_m : x - Pi.single i 1 ∈ Metric.closedBall x₀ (r + 1) := by
    rw [Metric.mem_closedBall] at hx ⊢
    calc dist (x - Pi.single i 1) x₀
        ≤ dist (x - Pi.single i 1) x + dist x x₀ := dist_triangle _ _ _
      _ ≤ 1 + r := by
          gcongr
          rw [dist_eq_norm, show x - Pi.single i 1 - x = -Pi.single i 1 by abel, norm_neg]
          exact (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by
            simp only [Pi.single_apply]; split_ifs <;> norm_num
      _ = r + 1 := by ring
  have hx_m : x ∈ Metric.closedBall x₀ (r + 1) :=
    Metric.closedBall_subset_closedBall (by linarith) hx
  have h1 := hp (x + Pi.single i 1)
  have h2 := hp (x - Pi.single i 1)
  simp only [add_sub_cancel_left, sub_sub_cancel_left, dotProduct_neg, dotProduct_single,
    mul_one] at h1 h2
  constructor <;> linarith [(abs_le.mp (hM _ hpos_m)).2, (abs_le.mp (hM _ hneg_m)).2,
    (abs_le.mp (hM _ hx_m)).1]

end ConvexSubdiffAndProx

section AlexandrovTheorem

variable {n : ℕ}

/-- **Alexandrov Twice-Differentiability Theorem at Invertible Prox Points
(Evans–Gariepy Theorem 6.9):**
if `J = convexProx f` has Fréchet derivative `L` at `y` with `det L ≠ 0`, then setting `x = J y`,
`p = y - x`, and `H = symmPart (clmToMatrix (L⁻¹ - I))`:
1. **`H.PosSemidef`** (`0 ⪯ H`);
2. **`memSuperjet2 f x p H ∧ memSubjet2 f x p H`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem A.2, Alexandrov twice-differentiability of convex functions via Moreau–Yosida resolvent"
  (relation := adapted)]
theorem alexandrov_at_invertible_prox {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) {y : Fin n → ℝ}
    {L : (Fin n → ℝ) →L[ℝ] (Fin n → ℝ)}
    (hL : HasFDerivAt (convexProx f hf hcont) L y)
    (hdet : (clmToMatrix L).det ≠ 0) :
    let x := convexProx f hf hcont y
    let p := y - x
    let H := symmPart ((clmToMatrix L)⁻¹ - 1)
    H.PosSemidef ∧ memSuperjet2 f x p H ∧ memSubjet2 f x p H := by
  intro x p H
  set M := clmToMatrix L
  have hunit : IsUnit M.det := hdet.isUnit
  have hMinv_mul : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hunit
  have hmul_Minv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hunit
  have hL_ray : ∀ v : Fin n → ℝ,
      HasDerivAt (fun t : ℝ ↦ convexProx f hf hcont (y + t • v)) (L v) 0 := fun v ↦ by
    have hL' : HasFDerivAt (convexProx f hf hcont) L (y + (0 : ℝ) • v) := by simpa using hL
    have hr : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
    convert hL'.comp_hasDerivAt 0 hr using 1
    rfl
  have hL_firm : ∀ v : Fin n → ℝ, euclSq (L v) ≤ dotProduct v (L v) := fun v ↦ by
    have hdir : ∀ t > 0, euclSq (convexProx f hf hcont (y + t • v) - x) ≤
        t * dotProduct v (convexProx f hf hcont (y + t • v) - x) := fun t _ ↦ by
      have h := convexProx_firmly_nonexpansive hf hcont (y + t • v) y
      rw [show y + t • v - y = t • v by abel, smul_dotProduct, smul_eq_mul] at h
      exact h
    have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (convexProx f hf hcont (y + t • v) - x))
        (𝓝[>] 0) (𝓝 (L v)) := by
      simpa [sub_eq_add_neg, add_comm, smul_eq_mul] using (hL_ray v).tendsto_slope_zero_right
    have heu_cont : Continuous (euclSq : (Fin n → ℝ) → ℝ) := by unfold euclSq dotProduct; fun_prop
    have hdp_cont : Continuous (fun w : Fin n → ℝ ↦ dotProduct v w) := (dotCLM v).continuous
    refine le_of_tendsto_of_tendsto (heu_cont.continuousAt.tendsto.comp htend)
      (hdp_cont.continuousAt.tendsto.comp htend) ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    dsimp only [Function.comp_apply]
    have h1 := hdir t ht
    have h2 : euclSq (t⁻¹ • (convexProx f hf hcont (y + t • v) - x)) =
        t⁻¹ ^ 2 * euclSq (convexProx f hf hcont (y + t • v) - x) := by
      simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
    have h3 : dotProduct v (t⁻¹ • (convexProx f hf hcont (y + t • v) - x)) =
        t⁻¹ * dotProduct v (convexProx f hf hcont (y + t • v) - x) := by
      rw [dotProduct_smul, smul_eq_mul]
    rw [h2, h3]
    have h4 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ t⁻¹ ^ 2)
    have h5 : t⁻¹ ^ 2 * (t * dotProduct v (convexProx f hf hcont (y + t • v) - x)) =
        t⁻¹ * dotProduct v (convexProx f hf hcont (y + t • v) - x) := by field_simp [ht.ne']
    linarith
  have hH_psd : H.PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨symmPart_isSymm _, fun w ↦ ?_⟩
    rw [star_trivial]
    change 0 ≤ quadForm (symmPart (M⁻¹ - 1)) w
    rw [quadForm_symmPart, quadForm, Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
    set v := M⁻¹.mulVec w
    have hw_eq : L v = w := by
      rw [← clmToMatrix_mulVec L v]; change M.mulVec (M⁻¹.mulVec w) = w
      rw [Matrix.mulVec_mulVec, hmul_Minv, Matrix.one_mulVec]
    have hf' := hL_firm v; rw [hw_eq] at hf'
    have hcomm : dotProduct v w = dotProduct w v := dotProduct_comm v w
    dsimp [euclSq] at hf'; linarith
  set B : ℝ := Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) ^ 2) + 1
  have hB_pos : 0 < B := by positivity
  have hMinv_bd : ∀ w : Fin n → ℝ, euclNorm (M⁻¹.mulVec w) ≤ B * euclNorm w := fun w ↦ by
    have hsq : euclSq (M⁻¹.mulVec w) ≤ (∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) ^ 2) * euclSq w := by
      unfold euclSq dotProduct mulVec
      calc ∑ i : Fin n, (∑ j : Fin n, M⁻¹ i j * w j) * (∑ j : Fin n, M⁻¹ i j * w j)
          ≤ ∑ i : Fin n, (∑ j : Fin n, (M⁻¹ i j) ^ 2) * (∑ j : Fin n, w j * w j) :=
            Finset.sum_le_sum fun i _ ↦ by
              have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ M⁻¹ i j) w
              have h1 : ∑ j : Fin n, w j ^ 2 = ∑ j : Fin n, w j * w j :=
                Finset.sum_congr rfl fun j _ ↦ pow_two (w j)
              rw [h1] at h; simpa [pow_two] using h
        _ = (∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) ^ 2) * ∑ j : Fin n, w j * w j := by
            rw [Finset.sum_mul]
    calc euclNorm (M⁻¹.mulVec w)
        ≤ Real.sqrt ((∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) ^ 2) * euclSq w) :=
          Real.sqrt_le_sqrt hsq
      _ = Real.sqrt (∑ i : Fin n, ∑ j : Fin n, (M⁻¹ i j) ^ 2) * euclNorm w := by
          exact Real.sqrt_mul
            (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
      _ ≤ B * euclNorm w := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith) (euclNorm_nonneg _)
  obtain ⟨Mb, hMb⟩ := (isCompact_closedBall x 2).bddAbove_image hcont.abs.continuousOn
  have hsub_bd : ∀ z ∈ Metric.closedBall x 1, ∀ q : Fin n → ℝ, memSubdiff f z q →
      ‖q‖ ≤ 2 * max Mb 0 := fun z hz q hq ↦
    subdiff_local_bound hz (fun w hw ↦ (hMb ⟨w, by
      have : Metric.closedBall x (1 + 1) = Metric.closedBall x 2 := by norm_num
      rwa [← this], rfl⟩).trans (le_max_left _ _)) hq
  have hsing : ∀ q : Fin n → ℝ, memSubdiff f x q → q = p := fun q hq ↦ by
    have hconst : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        convexProx f hf hcont (y + t • (x + q - y)) = x := fun t ht ↦ by
      have hseg : memSubdiff f x ((1 - t) • p + t • q) := fun z ↦ by
        rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
        linarith [mul_le_mul_of_nonneg_left (convexProx_spec hf hcont y z)
          (by linarith [ht.2] : 0 ≤ 1 - t), mul_le_mul_of_nonneg_left (hq z) ht.1]
      have hadd : x + ((1 - t) • p + t • q) = y + t • (x + q - y) := by
        funext i
        change x i + ((1 - t) * (y i - x i) + t * q i) = y i + t * (x i + q i - y i)
        ring
      rw [← hadd]; exact convexProx_surjective hf hcont hseg
    have hLzero : L (x + q - y) = 0 := by
      have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (convexProx f hf hcont (y + t • (x + q - y)) - x))
          (𝓝[>] 0) (𝓝 (L (x + q - y))) := by
        simpa [sub_eq_add_neg, add_comm] using (hL_ray (x + q - y)).tendsto_slope_zero_right
      have hzero : Tendsto (fun t : ℝ ↦ t⁻¹ • (convexProx f hf hcont (y + t • (x + q - y)) - x))
          (𝓝[>] 0) (𝓝 0) :=
        tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT one_pos) fun t ht ↦ by
          simp [hconst t ⟨ht.1.le, ht.2.le⟩])
      exact tendsto_nhds_unique htend hzero
    have h0 : x + q - y = 0 := by
      have h1 : M.mulVec (x + q - y) = 0 := by rw [clmToMatrix_mulVec]; exact hLzero
      have h2 := congrArg M⁻¹.mulVec h1
      simpa [Matrix.mulVec_mulVec, hMinv_mul] using h2
    exact sub_eq_zero.mp (by funext i; have := congrFun h0 i; dsimp [p] at *; linarith)
  have hasymp : ∀ ε > 0, ∃ δ > 0, ∀ x' q' : Fin n → ℝ,
      euclNorm (x' - x) < δ → memSubdiff f x' q' →
      euclNorm (q' - p - (M⁻¹ - 1).mulVec (x' - x)) ≤ ε * euclNorm (x' - x) := by
    intro ε hε
    have hclose : ∀ η > 0, ∃ δ₁ > 0, ∀ x' q' : Fin n → ℝ,
        euclNorm (x' - x) < δ₁ → memSubdiff f x' q' → ‖(x' + q') - y‖ < η := by
      intro η hη
      by_contra hbad; push Not at hbad
      choose xs qs hxd hqmem hfar using fun k : ℕ ↦ hbad (1 / ((k : ℝ) + 1)) (by positivity)
      have hxs_lim : Tendsto xs atTop (𝓝 x) := Metric.tendsto_atTop.mpr fun r hr ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [dist_eq_norm]
        refine (norm_le_euclNorm _).trans_lt <| (hxd k).trans <|
          (div_lt_iff₀ (by positivity)).mpr ?_
        have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
        linarith [(div_lt_iff₀ hr).mp (hN.trans_le hk')]
      have hev_b : ∀ᶠ k in atTop, xs k ∈ Metric.closedBall x 1 :=
        hxs_lim.eventually (Metric.closedBall_mem_nhds x one_pos)
      obtain ⟨K0, hK0⟩ := Filter.eventually_atTop.mp hev_b
      let S : Set (Fin n → ℝ) := Set.pi univ fun _ ↦
        Set.Icc (-(2 * max Mb 0)) (2 * max Mb 0)
      have hmemS : ∀ k, qs (k + K0) ∈ S := fun k i _ ↦ by
        rw [Set.mem_Icc, ← abs_le]
        exact (norm_le_pi_norm _ i).trans (hsub_bd _ (hK0 _ (Nat.le_add_left _ _)) _ (hqmem _))
      obtain ⟨qbar, _, φ, hφ_mono, hφ_lim⟩ :=
        (isCompact_univ_pi fun _ : Fin n ↦ isCompact_Icc).tendsto_subseq hmemS
      have hxs_sub : Tendsto (fun j ↦ xs (φ j + K0)) atTop (𝓝 x) :=
        hxs_lim.comp ((tendsto_add_atTop_nat K0).comp hφ_mono.tendsto_atTop)
      have hqbar_sub : memSubdiff f x qbar := fun z ↦ by
        have hl : Tendsto (fun j ↦ f (xs (φ j + K0)) + dotProduct (qs (φ j + K0))
            (z - xs (φ j + K0))) atTop (𝓝 (f x + dotProduct qbar (z - x))) :=
          (hcont.continuousAt.tendsto.comp hxs_sub).add (by
            have : Continuous fun r : (Fin n → ℝ) × (Fin n → ℝ) ↦ dotProduct r.1 (z - r.2) := by
              unfold dotProduct; fun_prop
            exact this.continuousAt.tendsto.comp (hφ_lim.prodMk_nhds hxs_sub))
        exact le_of_tendsto hl (Filter.Eventually.of_forall fun j ↦ hqmem (φ j + K0) z)
      have hqbar_eq : qbar = p := hsing qbar hqbar_sub
      have hy_lim : Tendsto (fun j ↦ (xs (φ j + K0) + qs (φ j + K0)) - y) atTop (𝓝 0) := by
        have h := (hxs_sub.add (hqbar_eq ▸ hφ_lim)).sub (tendsto_const_nhds (x := y))
        simpa [p] using h
      have hnorm_lim := continuous_norm.continuousAt.tendsto.comp hy_lim
      rw [norm_zero] at hnorm_lim
      have := ge_of_tendsto hnorm_lim (Filter.Eventually.of_forall fun j ↦ hfar (φ j + K0))
      linarith
    set η₀ : ℝ := min (1 / (2 * B)) (ε / (2 * B ^ 2))
    have hη₀ : 0 < η₀ := lt_min (by positivity) (by positivity)
    set η₀' : ℝ := η₀ / (Real.sqrt (Fintype.card (Fin n) : ℝ) + 1)
    have hη₀' : 0 < η₀' := div_pos hη₀ (by positivity)
    obtain ⟨ρ, hρ, hlit⟩ := Metric.eventually_nhds_iff.mp
      ((Asymptotics.isLittleO_iff.mp hL.isLittleO) hη₀')
    obtain ⟨δ₁, hδ₁, hcl⟩ := hclose ρ hρ
    refine ⟨δ₁, hδ₁, fun x' q' hx' hq' ↦ ?_⟩
    set y' := x' + q'
    have hdy_lt : dist y' y < ρ := by rw [dist_eq_norm]; exact hcl x' q' hx' hq'
    have hJ : convexProx f hf hcont y' = x' := convexProx_surjective hf hcont hq'
    have hrem_sup : ‖x' - x - L (y' - y)‖ ≤ η₀' * ‖y' - y‖ := by
      have := hlit hdy_lt; rwa [hJ] at this
    have hrem_euc : euclNorm (x' - x - L (y' - y)) ≤ η₀ * euclNorm (y' - y) := by
      have hc_le : Real.sqrt (Fintype.card (Fin n) : ℝ) * η₀' ≤ η₀ := by
        dsimp [η₀']; rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.sqrt_nonneg (Fintype.card (Fin n) : ℝ)]
      calc euclNorm (x' - x - L (y' - y))
          ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * ‖x' - x - L (y' - y)‖ ^ 2) :=
            Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq _)
        _ = Real.sqrt (Fintype.card (Fin n) : ℝ) * ‖x' - x - L (y' - y)‖ := by
            rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt (Fintype.card (Fin n) : ℝ) * (η₀' * ‖y' - y‖) :=
            mul_le_mul_of_nonneg_left hrem_sup (Real.sqrt_nonneg _)
        _ = (Real.sqrt (Fintype.card (Fin n) : ℝ) * η₀') * ‖y' - y‖ := by ring
        _ ≤ η₀ * ‖y' - y‖ := mul_le_mul_of_nonneg_right hc_le (norm_nonneg _)
        _ ≤ η₀ * euclNorm (y' - y) := mul_le_mul_of_nonneg_left (norm_le_euclNorm _) hη₀.le
    have hinv_id : M⁻¹.mulVec (x' - x - L (y' - y)) = M⁻¹.mulVec (x' - x) - (y' - y) := by
      rw [Matrix.mulVec_sub, ← clmToMatrix_mulVec L (y' - y), Matrix.mulVec_mulVec,
        hMinv_mul, Matrix.one_mulVec]
    have hinv_bd : euclNorm (M⁻¹.mulVec (x' - x) - (y' - y)) ≤
        B * η₀ * euclNorm (y' - y) := by
      rw [← hinv_id]; exact (hMinv_bd _).trans (by
        have := mul_le_mul_of_nonneg_left hrem_euc hB_pos.le; linarith)
    have hy_bd : euclNorm (y' - y) ≤ 2 * B * euclNorm (x' - x) := by
      have htri : euclNorm (y' - y) ≤
          euclNorm (M⁻¹.mulVec (x' - x)) + euclNorm (M⁻¹.mulVec (x' - x) - (y' - y)) := by
        set u1 := M⁻¹.mulVec (x' - x)
        set u2 := M⁻¹.mulVec (x' - x) - (y' - y)
        have hsub_eq : y' - y = u1 - u2 := by dsimp [u1, u2]; abel
        have hsq : euclSq (y' - y) ≤ (euclNorm u1 + euclNorm u2) ^ 2 := by
          rw [hsub_eq]
          have he : euclSq (u1 - u2) = euclSq u1 - 2 * dotProduct u1 u2 + euclSq u2 := by
            simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
              ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          have hc := (abs_le.mp (abs_dotProduct_le_euclNorm u1 u2)).1
          rw [he]; nlinarith [euclNorm_sq u1, euclNorm_sq u2]
        exact le_of_sq_le_sq (by rwa [euclNorm_sq])
          (add_nonneg (euclNorm_nonneg _) (euclNorm_nonneg _))
      have hhalf : B * η₀ ≤ 1 / 2 := by
        have := mul_le_mul_of_nonneg_left (min_le_left _ _ : η₀ ≤ 1 / (2 * B)) hB_pos.le
        have hcan : B * (1 / (2 * B)) = 1 / 2 := by field_simp [hB_pos.ne']
        linarith
      nlinarith [hMinv_bd (x' - x), euclNorm_nonneg (y' - y)]
    have heq_err : q' - p - (M⁻¹ - 1).mulVec (x' - x) =
        -(M⁻¹.mulVec (x' - x) - (y' - y)) := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]; dsimp [y', p]; abel
    have hneg_eu : ∀ v : Fin n → ℝ, euclNorm (-v) = euclNorm v := fun v ↦ by
      unfold euclNorm euclSq dotProduct; congr 1
      exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.neg_apply]; ring
    rw [heq_err, hneg_eu]
    have hsmall : B * η₀ * (2 * B) ≤ ε := by
      have := mul_le_mul_of_nonneg_left (min_le_right _ _ : η₀ ≤ ε / (2 * B ^ 2))
        (by positivity : 0 ≤ 2 * B ^ 2)
      have hcan : (2 * B ^ 2) * (ε / (2 * B ^ 2)) = ε := by field_simp [hB_pos.ne']
      linarith
    calc euclNorm (M⁻¹.mulVec (x' - x) - (y' - y))
        ≤ B * η₀ * euclNorm (y' - y) := hinv_bd
      _ ≤ B * η₀ * (2 * B * euclNorm (x' - x)) :=
          mul_le_mul_of_nonneg_left hy_bd (by positivity)
      _ = (B * η₀ * (2 * B)) * euclNorm (x' - x) := by ring
      _ ≤ ε * euclNorm (x' - x) := mul_le_mul_of_nonneg_right hsmall (euclNorm_nonneg _)
  have hjet_bd : ∀ ε > 0, ∀ᶠ z in 𝓝 x,
      |f z - f x - dotProduct p (z - x) - (1 / 2 : ℝ) * quadForm H (z - x)| ≤
        ε * euclSq (z - x) := by
    intro ε hε
    obtain ⟨δ, hδ, has⟩ := hasymp ε hε
    rw [Metric.eventually_nhds_iff]
    refine ⟨δ / (Real.sqrt (Fintype.card (Fin n) : ℝ) + 1), by positivity, fun z hz ↦ ?_⟩
    set h := z - x
    have hh_lt : euclNorm h < δ := by
      rw [dist_eq_norm] at hz
      have h1 : euclNorm h ≤ Real.sqrt (Fintype.card (Fin n) : ℝ) * ‖h‖ := by
        calc euclNorm h ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * ‖h‖ ^ 2) :=
              Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq _)
          _ = Real.sqrt (Fintype.card (Fin n) : ℝ) * ‖h‖ := by
              rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      have h2 := (lt_div_iff₀ (by positivity : 0 < Real.sqrt (Fintype.card (Fin n) : ℝ) + 1)).mp hz
      nlinarith [norm_nonneg h]
    have hsand : ∀ N : ℕ, 0 < N →
        |f z - f x - dotProduct p h - (1 / 2 : ℝ) * quadForm H h| ≤
          ε * euclSq h + (|quadForm H h| + 2 * ε * euclSq h) / (N : ℝ) := by
      intro N hN
      have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
      choose q hq using fun k : ℕ ↦
        subdiff_nonempty_of_continuous_convex hf hcont (x + ((k : ℝ) / N) • h)
      have hstep_lb : ∀ k ∈ Finset.range N,
          dotProduct (q k) h / N ≤
            f (x + (((k + 1 : ℕ) : ℝ) / N) • h) - f (x + ((k : ℝ) / N) • h) := by
        intro k _
        have h1 := hq k (x + (((k + 1 : ℕ) : ℝ) / N) • h)
        have hdiff : (x + (((k + 1 : ℕ) : ℝ) / N) • h) - (x + ((k : ℝ) / N) • h) =
            (1 / (N : ℝ)) • h := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          push_cast; field_simp [hN_pos.ne']; ring
        rw [hdiff, dotProduct_smul, smul_eq_mul] at h1
        have : (1 / (N : ℝ)) * dotProduct (q k) h = dotProduct (q k) h / N := by ring
        linarith
      have hstep_ub : ∀ k ∈ Finset.range N,
          f (x + (((k + 1 : ℕ) : ℝ) / N) • h) - f (x + ((k : ℝ) / N) • h) ≤
            dotProduct (q (k + 1)) h / N := by
        intro k _
        have h1 := hq (k + 1) (x + ((k : ℝ) / N) • h)
        have hdiff : (x + ((k : ℝ) / N) • h) - (x + (((k + 1 : ℕ) : ℝ) / N) • h) =
            (-(1 / (N : ℝ))) • h := by
          funext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
          push_cast; field_simp [hN_pos.ne']; ring
        rw [hdiff, dotProduct_smul, smul_eq_mul] at h1
        have : -(1 / (N : ℝ)) * dotProduct (q (k + 1)) h =
            -(dotProduct (q (k + 1)) h / N) := by ring
        linarith
      have htel : ∑ k ∈ Finset.range N,
          (f (x + (((k + 1 : ℕ) : ℝ) / N) • h) - f (x + ((k : ℝ) / N) • h)) = f z - f x := by
        rw [Finset.sum_range_sub (fun k ↦ f (x + ((k : ℝ) / N) • h)) N]
        simp [div_self hN_pos.ne', h]
      have hlb := (Finset.sum_le_sum hstep_lb).trans_eq htel
      have hub := htel.symm.trans_le (Finset.sum_le_sum hstep_ub)
      have hq_bd : ∀ k ≤ N,
          |dotProduct (q k) h - dotProduct p h - ((k : ℝ) / N) * quadForm H h| ≤
            ε * ((k : ℝ) / N) * euclSq h := fun k hk ↦ by
        have ht0 : 0 ≤ (k : ℝ) / N := by positivity
        have ht1 : (k : ℝ) / N ≤ 1 := (div_le_one hN_pos).mpr (Nat.cast_le.mpr hk)
        have heu_k : euclNorm ((x + ((k : ℝ) / N) • h) - x) = ((k : ℝ) / N) * euclNorm h := by
          rw [add_sub_cancel_left]; unfold euclNorm euclSq dotProduct
          simp only [Pi.smul_apply, smul_eq_mul]
          have : ∑ i : Fin n, ((k : ℝ) / N * h i) * ((k : ℝ) / N * h i) =
              ((k : ℝ) / N) ^ 2 * ∑ i : Fin n, h i * h i := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
          rw [this, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht0]
        have hk_lt : euclNorm ((x + ((k : ℝ) / N) • h) - x) < δ := by
          rw [heu_k]; calc ((k : ℝ) / N) * euclNorm h ≤ 1 * euclNorm h :=
              mul_le_mul_of_nonneg_right ht1 (euclNorm_nonneg _)
            _ < δ := by rwa [one_mul]
        have ha := has (x + ((k : ℝ) / N) • h) (q k) hk_lt (hq k)
        have hqh : dotProduct ((M⁻¹ - 1).mulVec ((x + ((k : ℝ) / N) • h) - x)) h =
            ((k : ℝ) / N) * quadForm H h := by
          rw [add_sub_cancel_left, Matrix.mulVec_smul, smul_dotProduct, smul_eq_mul,
            dotProduct_comm _ h, ← quadForm, ← quadForm_symmPart]
        have hdp : dotProduct (q k - p - (M⁻¹ - 1).mulVec ((x + ((k : ℝ) / N) • h) - x)) h =
            dotProduct (q k) h - dotProduct p h - ((k : ℝ) / N) * quadForm H h := by
          rw [sub_dotProduct, sub_dotProduct, hqh]
        rw [← hdp]
        calc |dotProduct (q k - p - (M⁻¹ - 1).mulVec ((x + ((k : ℝ) / N) • h) - x)) h|
            ≤ euclNorm (q k - p - (M⁻¹ - 1).mulVec ((x + ((k : ℝ) / N) • h) - x)) * euclNorm h :=
              abs_dotProduct_le_euclNorm _ _
          _ ≤ (ε * euclNorm ((x + ((k : ℝ) / N) • h) - x)) * euclNorm h :=
              mul_le_mul_of_nonneg_right ha (euclNorm_nonneg _)
          _ = ε * ((k : ℝ) / N) * euclSq h := by rw [heu_k, ← euclNorm_sq]; ring
      have hsum_lo : ∑ k ∈ Finset.range N, (k : ℝ) / N = ((N : ℝ) - 1) / 2 := by
        rw [← Finset.sum_div]
        have hnat : (∑ k ∈ Finset.range N, k) * 2 = N * (N - 1) := Finset.sum_range_id_mul_two N
        have h2 : (∑ k ∈ Finset.range N, (k : ℝ)) * 2 = (N : ℝ) * ((N : ℝ) - 1) := by
          have hc : (((∑ k ∈ Finset.range N, k) * 2 : ℕ) : ℝ) = ((N * (N - 1) : ℕ) : ℝ) :=
            congrArg (Nat.cast : ℕ → ℝ) hnat
          rw [Nat.cast_mul, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ N),
            Nat.cast_one] at hc
          exact_mod_cast hc
        have : ∑ k ∈ Finset.range N, (k : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by linarith
        rw [this]; field_simp [hN_pos.ne']
      have hsum_hi : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) / N = ((N : ℝ) + 1) / 2 := by
        have h1 : ∑ _k ∈ Finset.range N, (1 : ℝ) / N = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          exact mul_one_div_cancel hN_pos.ne'
        have : ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) / N =
            (∑ k ∈ Finset.range N, (k : ℝ) / N) + 1 := by
          rw [← h1, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun k _ ↦ by push_cast; ring
        rw [this, hsum_lo]; ring
      have hQ_nn : 0 ≤ quadForm H h := by
        simpa [quadForm, star_trivial] using (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH_psd).2 h
      have hc_p : ∑ _k ∈ Finset.range N, dotProduct p h / (N : ℝ) = dotProduct p h := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; field_simp [hN_pos.ne']
      have hL_est : dotProduct p h + ((N : ℝ) - 1) / (2 * N) * quadForm H h -
          ε * (((N : ℝ) - 1) / (2 * N)) * euclSq h ≤
          ∑ k ∈ Finset.range N, dotProduct (q k) h / N := by
        have hsum_eq : ∑ k ∈ Finset.range N,
            (dotProduct p h + ((k : ℝ) / N) * quadForm H h -
              ε * ((k : ℝ) / N) * euclSq h) / N =
            dotProduct p h + ((N : ℝ) - 1) / (2 * N) * quadForm H h -
              ε * (((N : ℝ) - 1) / (2 * N)) * euclSq h := by
          simp_rw [sub_div, add_div, Finset.sum_sub_distrib, Finset.sum_add_distrib, hc_p]
          have hs1 : ∑ k ∈ Finset.range N, ((k : ℝ) / N * quadForm H h) / N =
              (∑ k ∈ Finset.range N, (k : ℝ) / N) * (quadForm H h / N) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hs2 : ∑ k ∈ Finset.range N, (ε * ((k : ℝ) / N) * euclSq h) / N =
              (∑ k ∈ Finset.range N, (k : ℝ) / N) * (ε * euclSq h / N) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hs1, hs2, hsum_lo]; field_simp [hN_pos.ne']
        rw [← hsum_eq]
        exact Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp (hq_bd k (Finset.mem_range.mp hk).le)).1]) hN_pos.le
      have hU_est : ∑ k ∈ Finset.range N, dotProduct (q (k + 1)) h / N ≤
          dotProduct p h + ((N : ℝ) + 1) / (2 * N) * quadForm H h +
            ε * (((N : ℝ) + 1) / (2 * N)) * euclSq h := by
        have hsum_eq : ∑ k ∈ Finset.range N,
            (dotProduct p h + (((k + 1 : ℕ) : ℝ) / N) * quadForm H h +
              ε * (((k + 1 : ℕ) : ℝ) / N) * euclSq h) / N =
            dotProduct p h + ((N : ℝ) + 1) / (2 * N) * quadForm H h +
              ε * (((N : ℝ) + 1) / (2 * N)) * euclSq h := by
          simp_rw [add_div, Finset.sum_add_distrib, hc_p]
          have hs1 : ∑ k ∈ Finset.range N, ((((k + 1 : ℕ) : ℝ) / N) * quadForm H h) / N =
              (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) / N) * (quadForm H h / N) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          have hs2 : ∑ k ∈ Finset.range N, (ε * (((k + 1 : ℕ) : ℝ) / N) * euclSq h) / N =
              (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) / N) * (ε * euclSq h / N) := by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring
          rw [hs1, hs2, hsum_hi]; field_simp [hN_pos.ne']
        rw [← hsum_eq]
        exact Finset.sum_le_sum fun k hk ↦ div_le_div_of_nonneg_right
          (by linarith [(abs_le.mp (hq_bd (k + 1) (Finset.mem_range.mp hk))).2]) hN_pos.le
      have hfrac_lo : ((N : ℝ) - 1) / (2 * N) = 1 / 2 - 1 / (2 * N) := by field_simp [hN_pos.ne']
      have hfrac_hi : ((N : ℝ) + 1) / (2 * N) = 1 / 2 + 1 / (2 * N) := by field_simp [hN_pos.ne']
      have hε_nn : 0 ≤ ε * euclSq h := mul_nonneg hε.le (euclSq_nonneg _)
      rw [hfrac_lo] at hL_est; rw [hfrac_hi] at hU_est
      have hlow : -(ε * euclSq h + (|quadForm H h| + 2 * ε * euclSq h) / N) ≤
          f z - f x - dotProduct p h - (1 / 2 : ℝ) * quadForm H h := by
        rw [abs_of_nonneg hQ_nn]
        have hpos_t : 0 ≤ 1 / (2 * (N : ℝ)) * (ε * euclSq h) := mul_nonneg (by positivity) hε_nn
        have hq_t : quadForm H h / (2 * N) ≤ quadForm H h / N :=
          div_le_div_of_nonneg_left hQ_nn hN_pos (by linarith)
        have he_t : 0 ≤ 2 * ε * euclSq h / N := div_nonneg (by linarith) hN_pos.le
        have hmul_c : (1 / 2 - 1 / (2 * (N : ℝ))) * quadForm H h =
            1 / 2 * quadForm H h - quadForm H h / (2 * N) := by ring
        have hmul_e : ε * (1 / 2 - 1 / (2 * (N : ℝ))) * euclSq h =
            1 / 2 * (ε * euclSq h) - 1 / (2 * N) * (ε * euclSq h) := by ring
        have hdiv_s : (quadForm H h + 2 * ε * euclSq h) / N =
            quadForm H h / N + 2 * ε * euclSq h / N := add_div _ _ _
        linarith [hL_est, hlb, hmul_c, hmul_e, hdiv_s]
      have hhigh : f z - f x - dotProduct p h - (1 / 2 : ℝ) * quadForm H h ≤
          ε * euclSq h + (|quadForm H h| + 2 * ε * euclSq h) / N := by
        rw [abs_of_nonneg hQ_nn]
        have hq_t : quadForm H h / (2 * N) ≤ quadForm H h / N :=
          div_le_div_of_nonneg_left hQ_nn hN_pos (by linarith)
        have he_t : 1 / (2 * (N : ℝ)) * (ε * euclSq h) ≤ 2 * ε * euclSq h / N := by
          have h1 : 1 / (2 * (N : ℝ)) * (ε * euclSq h) = ε * euclSq h / (2 * N) := by ring
          rw [h1]
          exact (div_le_div_of_nonneg_right (by linarith) (by positivity)).trans
            (div_le_div_of_nonneg_left (by linarith) hN_pos (by linarith))
        have hmul_c : (1 / 2 + 1 / (2 * (N : ℝ))) * quadForm H h =
            1 / 2 * quadForm H h + quadForm H h / (2 * N) := by ring
        have hmul_e : ε * (1 / 2 + 1 / (2 * (N : ℝ))) * euclSq h =
            1 / 2 * (ε * euclSq h) + 1 / (2 * N) * (ε * euclSq h) := by ring
        have hdiv_s : (quadForm H h + 2 * ε * euclSq h) / N =
            quadForm H h / N + 2 * ε * euclSq h / N := add_div _ _ _
        linarith [hU_est, hub, hmul_c, hmul_e, hdiv_s]
      exact abs_le.mpr ⟨hlow, hhigh⟩
    by_contra hbad; push Not at hbad
    set gap := |f z - f x - dotProduct p h - (1 / 2 : ℝ) * quadForm H h| - ε * euclSq h
    have hgap : 0 < gap := by dsimp [gap]; linarith
    set C := |quadForm H h| + 2 * ε * euclSq h
    have hC_nn : 0 ≤ C := add_nonneg (abs_nonneg _) (by nlinarith [euclSq_nonneg h])
    obtain ⟨N, hN⟩ := exists_nat_gt (C / gap)
    have hN_pos : 0 < N := by
      by_contra h0; push Not at h0
      have hN0 : N = 0 := Nat.le_zero.mp h0; subst hN0
      linarith [div_nonneg hC_nn hgap.le]
    have h1 := hsand N hN_pos
    have h2 : C / (N : ℝ) < gap := by
      rw [div_lt_iff₀ (Nat.cast_pos.mpr hN_pos)]
      linarith [(div_lt_iff₀ hgap).mp hN]
    linarith
  exact ⟨hH_psd,
    ⟨symmPart_isSymm _, fun ε hε ↦ (hjet_bd ε hε).mono fun z hz ↦ by linarith [(abs_le.mp hz).2]⟩,
    ⟨symmPart_isSymm _, fun ε hε ↦ (hjet_bd ε hε).mono fun z hz ↦ by linarith [(abs_le.mp hz).1]⟩⟩

/-- **Alexandrov's Twice-Differentiability Theorem (Evans–Gariepy Theorem 6.9, CIL Theorem A.2):**
every continuous convex function `f : (Fin n → ℝ) → ℝ` is twice differentiable (in the sense of
admitting a symmetric PSD second-order Taylor jet `(p, H) ∈ J^{2,+} f(x) ∩ J^{2,-} f(x)`)
at Lebesgue-almost every point `x ∈ Fin n → ℝ`!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem A.2, Alexandrov's twice-differentiability theorem on R^n" (relation := adapted)]
theorem alexandrov_twice_diff_ae {f : (Fin n → ℝ) → ℝ}
    (hf : ConvexOn ℝ univ f) (hcont : Continuous f) :
    volume { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      H.PosSemidef ∧ memSuperjet2 f x p H ∧ memSubjet2 f x p H } = 0 := by
  let J := convexProx f hf hcont
  let N₁ : Set (Fin n → ℝ) := { y | ¬ DifferentiableAt ℝ J y }
  let N₂ : Set (Fin n → ℝ) := { y | DifferentiableAt ℝ J y ∧ (clmToMatrix (fderiv ℝ J y)).det = 0 }
  have hsub : { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      H.PosSemidef ∧ memSuperjet2 f x p H ∧ memSubjet2 f x p H } ⊆ J '' N₁ ∪ J '' N₂ := by
    intro x hx
    obtain ⟨p, hp⟩ := subdiff_nonempty_of_continuous_convex hf hcont x
    have hJx : J (x + p) = x := convexProx_surjective hf hcont hp
    by_cases hd : DifferentiableAt ℝ J (x + p)
    · by_cases hdet : (clmToMatrix (fderiv ℝ J (x + p))).det = 0
      · exact Or.inr ⟨x + p, ⟨hd, hdet⟩, hJx⟩
      · have halex := alexandrov_at_invertible_prox hf hcont hd.hasFDerivAt hdet
        dsimp only at halex
        have hJx' : convexProx f hf hcont (x + p) = x := hJx
        rw [hJx'] at halex
        exact absurd ⟨x + p - x, symmPart ((clmToMatrix (fderiv ℝ J (x + p)))⁻¹ - 1), halex⟩ hx
    · exact Or.inl ⟨x + p, hd, hJx⟩
  have hN₁ : volume (J '' N₁) = 0 :=
    volume_image_zero_of_lipschitz (convexProx_lipschitz hf hcont)
      (ae_iff.mp ((convexProx_lipschitz hf hcont).ae_differentiableAt (μ := volume)))
  have hN₂ : volume (J '' N₂) = 0 :=
    addHaar_image_eq_zero_of_det_fderivWithin_eq_zero (μ := volume)
      (fun y hy ↦ hy.1.hasFDerivAt.hasFDerivWithinAt)
      (fun y hy ↦ by
        change LinearMap.det (fderiv ℝ J y).toLinearMap = 0
        rw [← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin n)),
          show LinearMap.toMatrix (Pi.basisFun ℝ (Fin n)) (Pi.basisFun ℝ (Fin n))
            (fderiv ℝ J y).toLinearMap = clmToMatrix (fderiv ℝ J y) by
            ext i j; simp [clmToMatrix]]
        exact hy.2)
  exact measure_mono_null hsub (measure_union_null hN₁ hN₂)

/-- **Alexandrov Twice-Differentiability Theorem for Semiconvex Functions:**
if `φ : (Fin n → ℝ) → ℝ` is continuous and `c`-semiconvex
(`ConvexOn ℝ univ (fun x ↦ φ x + (c / 2) * euclSq x)`), then Lebesgue-a.e. `x` admits
`p, H` with `(H + c • 1).PosSemidef ∧ memSuperjet2 φ x p H ∧ memSubjet2 φ x p H`.
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem A.2, Alexandrov twice-differentiability of semiconvex functions" (relation := adapted)]
theorem alexandrov_semiconvex_ae {c : ℝ} {φ : (Fin n → ℝ) → ℝ}
    (hconv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ φ x + (c / 2) * euclSq x))
    (hcont : Continuous φ) :
    volume { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      memSuperjet2 φ x p H ∧ memSubjet2 φ x p H } = 0 := by
  let f : (Fin n → ℝ) → ℝ := fun x ↦ φ x + (c / 2) * euclSq x
  have hf_cont : Continuous f := hcont.add (continuous_const.mul (by
    unfold euclSq dotProduct; fun_prop))
  have hsub : { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
      memSuperjet2 φ x p H ∧ memSubjet2 φ x p H } ⊆
      { x : Fin n → ℝ | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
        H.PosSemidef ∧ memSuperjet2 f x p H ∧ memSubjet2 f x p H } := by
    intro x hx ⟨p, H, hHpsd, hsup, hsub⟩
    apply hx
    refine ⟨p - c • x, H - c • (1 : Matrix (Fin n) (Fin n) ℝ), ?_, ?_, ?_⟩
    · convert hHpsd using 1; abel
    · refine ⟨hsup.1.sub (Matrix.isSymm_one.smul c), fun ε hε ↦ (hsup.2 ε hε).mono fun y hy ↦ ?_⟩
      have hexp : euclSq y = euclSq x + 2 * dotProduct x (y - x) + euclSq (y - x) := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdp : dotProduct (p - c • x) (y - x) =
          dotProduct p (y - x) - c * dotProduct x (y - x) := by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hqf : quadForm (H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) =
          quadForm H (y - x) - c * euclSq (y - x) := by
        simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, euclSq]
      dsimp [f] at hy; rw [hexp] at hy; rw [hdp, hqf]; linarith
    · refine ⟨hsub.1.sub (Matrix.isSymm_one.smul c), fun ε hε ↦ (hsub.2 ε hε).mono fun y hy ↦ ?_⟩
      have hexp : euclSq y = euclSq x + 2 * dotProduct x (y - x) + euclSq (y - x) := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdp : dotProduct (p - c • x) (y - x) =
          dotProduct p (y - x) - c * dotProduct x (y - x) := by
        rw [sub_dotProduct, smul_dotProduct, smul_eq_mul]
      have hqf : quadForm (H - c • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) =
          quadForm H (y - x) - c * euclSq (y - x) := by
        simp only [quadForm, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
          dotProduct_sub, dotProduct_smul, smul_eq_mul, euclSq]
      dsimp [f] at hy; rw [hexp] at hy; rw [hdp, hqf]; linarith
  exact measure_mono_null hsub (alexandrov_twice_diff_ae hconv hf_cont)

end AlexandrovTheorem

section GeneralJensenAndCrandallIshii

variable {n : ℕ}

/-- **General Jensen's Maximum-Principle Lemma for Arbitrary Semiconvex Functions
(Crandall–Ishii–Lions Lemma A.3, zero `C^{1,1}` assumption!):**
if `φ : (Fin n → ℝ) → ℝ` is continuous and `c`-semiconvex (`c > 0`,
`ConvexOn ℝ univ (fun x ↦ φ x + (c / 2) * euclSq x)`) and attains a local maximum at `x₀`
on `closedBall x₀ r` (`r > 0`), then for every `γ > 0` and `δ > 0` there exist
`x ∈ ball x₀ (r / 3)`, `p : Fin n → ℝ`, and symmetric `H : Matrix (Fin n) (Fin n) ℝ` such that:
1. `‖p‖ < δ`,
2. **`memSuperjet2 φ x p H ∧ memSubjet2 φ x p H`** (Alexandrov twice-differentiable at `x`!),
3. **`(γ • 1 - H).PosSemidef`** (`H ⪯ γ I`),
4. **`(H + c • 1).PosSemidef`** (`-c I ⪯ H`).
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Lemma A.3, General Jensen maximum principle lemma avoiding a null set"
  (relation := adapted)]
theorem jensen_lemma_semiconvex_avoiding_null {c r γ δ : ℝ} {φ : (Fin n → ℝ) → ℝ}
    {x₀ : Fin n → ℝ} {N : Set (Fin n → ℝ)}
    (hc : 0 < c) (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ φ x + (c / 2) * euclSq x))
    (hcont : Continuous φ)
    (hmax : ∀ y ∈ Metric.closedBall x₀ r, φ y ≤ φ x₀)
    (hN : volume N = 0) :
    ∃ (x p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      x ∈ Metric.ball x₀ (r / 3) ∧ x ∉ N ∧ ‖p‖ < δ ∧
      memSuperjet2 φ x p H ∧ memSubjet2 φ x p H ∧
      (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - H).PosSemidef ∧
      (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  have hn_pos_check : ∀ (h0 : n = 0), ∃ (x p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      x ∈ Metric.ball x₀ (r / 3) ∧ x ∉ N ∧ ‖p‖ < δ ∧
      memSuperjet2 φ x p H ∧ memSubjet2 φ x p H ∧
      (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - H).PosSemidef ∧
      (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
    intro hn; subst hn
    have hnotN : x₀ ∉ N := fun hmem ↦ by
      have hsub : Metric.ball x₀ 1 ⊆ {x₀} := fun y _ ↦ funext fun i ↦ Fin.elim0 i
      exact (Metric.measure_ball_pos volume x₀ one_pos).ne'
        (measure_mono_null (hsub.trans (Set.singleton_subset_iff.mpr hmem)) hN)
    have hsym0 : (0 : Matrix (Fin 0) (Fin 0) ℝ).IsSymm := by ext i; exact Fin.elim0 i
    refine ⟨x₀, 0, 0, Metric.mem_ball_self (by positivity), hnotN, by rw [norm_zero]; exact hδ,
      ⟨hsym0, fun _ _ ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [show y = x₀ from funext fun i ↦ Fin.elim0 i]; simp [quadForm, euclSq]⟩,
      ⟨hsym0, fun _ _ ↦ Filter.Eventually.of_forall fun y ↦ by
        rw [show y = x₀ from funext fun i ↦ Fin.elim0 i]; simp [quadForm, euclSq]⟩,
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact Fin.elim0 i,
        fun v ↦ by rw [show v = 0 from funext fun i ↦ Fin.elim0 i]; simp⟩,
      Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨by ext i; exact Fin.elim0 i,
        fun v ↦ by rw [show v = 0 from funext fun i ↦ Fin.elim0 i]; simp⟩⟩
  by_cases hn : n = 0
  · exact hn_pos_check hn
  set γ' : ℝ := min γ (δ / (2 * (r + 1)))
  have hγ' : 0 < γ' := lt_min hγ (by positivity)
  have hγ'_le : γ' ≤ γ := min_le_left _ _
  have hγ'r : γ' * r < δ / 2 := by
    have h1 : γ' ≤ δ / (2 * (r + 1)) := min_le_right _ _
    calc γ' * r ≤ δ / (2 * (r + 1)) * r := mul_le_mul_of_nonneg_right h1 hr.le
      _ < δ / (2 * (r + 1)) * (r + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
      _ = δ / 2 := by field_simp [show (r + 1 : ℝ) ≠ 0 by positivity]
  set c' : ℝ := c + γ'
  have hc' : 0 < c' := by positivity
  let ψ : (Fin n → ℝ) → ℝ := fun y ↦ φ y - (γ' / 2) * euclSq (y - x₀)
  have hψ_cont : Continuous ψ := hcont.sub (continuous_const.mul (by
    unfold euclSq dotProduct; fun_prop))
  have hψ_conv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ ψ x + (c' / 2) * euclSq x) := by
    have heq : (fun x : Fin n → ℝ ↦ ψ x + (c' / 2) * euclSq x) =
        fun x ↦ (φ x + (c / 2) * euclSq x) + (γ' * dotProduct x₀ x - (γ' / 2) * euclSq x₀) := by
      funext x; dsimp [ψ, c']
      have hexp : euclSq (x - x₀) = euclSq x - 2 * dotProduct x₀ x + euclSq x₀ := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp]; ring
    rw [heq]
    refine hconv.add ⟨convex_univ, fun x₁ _ x₂ _ a b ha hb hab ↦ ?_⟩
    change γ' * dotProduct x₀ (a • x₁ + b • x₂) - (γ' / 2) * euclSq x₀ ≤
      a * (γ' * dotProduct x₀ x₁ - (γ' / 2) * euclSq x₀) +
      b * (γ' * dotProduct x₀ x₂ - (γ' / 2) * euclSq x₀)
    rw [dotProduct_add, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    have : a * (γ' / 2 * euclSq x₀) + b * (γ' / 2 * euclSq x₀) = γ' / 2 * euclSq x₀ := by
      rw [← add_mul, hab, one_mul]
    linarith
  set drop : ℝ := (γ' / 2) * (r / 3) ^ 2
  have hdrop : 0 < drop := by positivity
  set sN : ℝ := Real.sqrt (Fintype.card (Fin n) : ℝ)
  set ε : ℝ := min (δ / 2) (min (c' * r / (6 * (sN + 1)))
    (drop / (2 * ((Fintype.card (Fin n) : ℝ) + 1) * r)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let Kset : Set (Fin n → ℝ) := { x ∈ Metric.ball x₀ (r / 3) |
    ∃ q : Fin n → ℝ, ‖q‖ < ε ∧
      ∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct q y ≤ ψ x - dotProduct q x }
  have hsurj : ∀ q ∈ Metric.ball (0 : Fin n → ℝ) ε, ∃ x ∈ Kset,
      ∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct q y ≤ ψ x - dotProduct q x := by
    intro q hq
    rw [Metric.mem_ball, dist_zero_right] at hq
    obtain ⟨xq, hxq_cl, hxq_max⟩ := (isCompact_closedBall x₀ r).exists_isMaxOn
      ⟨x₀, Metric.mem_closedBall_self hr.le⟩ (hψ_cont.sub (dotCLM q).continuous).continuousOn
    have hxq_in : xq ∈ Metric.ball x₀ (r / 3) := by
      by_contra hnot
      rw [Metric.mem_ball, not_lt] at hnot
      have hsq_ge : (r / 3) ^ 2 ≤ euclSq (xq - x₀) := by
        have h1 : (r / 3) ^ 2 ≤ ‖xq - x₀‖ ^ 2 :=
          pow_le_pow_left₀ (by positivity) (by rwa [dist_eq_norm] at hnot) 2
        have h2 : ‖xq - x₀‖ ^ 2 ≤ euclSq (xq - x₀) :=
          (pow_le_pow_left₀ (norm_nonneg _) (norm_le_euclNorm (xq - x₀)) 2).trans_eq (euclNorm_sq _)
        exact h1.trans h2
      have hψ_drop : ψ xq ≤ ψ x₀ - drop := by
        have h0 : euclSq (x₀ - x₀) = 0 := by simp [euclSq]
        dsimp [ψ, drop]; rw [h0]; nlinarith [hmax xq hxq_cl]
      have hlin_bd : |dotProduct q (xq - x₀)| < drop := by
        have hq_le : ‖q‖ < drop / (2 * ((Fintype.card (Fin n) : ℝ) + 1) * r) :=
          hq.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        have hxq_le : ‖xq - x₀‖ ≤ r := by rwa [Metric.mem_closedBall, dist_eq_norm] at hxq_cl
        have hsum : |dotProduct q (xq - x₀)| ≤
            (Fintype.card (Fin n) : ℝ) * ‖q‖ * ‖xq - x₀‖ := by
          unfold dotProduct
          calc |∑ i : Fin n, q i * (xq i - x₀ i)|
              ≤ ∑ i : Fin n, |q i * (xq i - x₀ i)| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _i : Fin n, (‖q‖ * ‖xq - x₀‖) := Finset.sum_le_sum fun i _ ↦ by
                rw [abs_mul]
                exact mul_le_mul (norm_le_pi_norm q i) (norm_le_pi_norm (xq - x₀) i)
                  (abs_nonneg _) (norm_nonneg _)
            _ = (Fintype.card (Fin n) : ℝ) * ‖q‖ * ‖xq - x₀‖ := by simp; ring
        have hc_pos : 0 < ((Fintype.card (Fin n) : ℝ) + 1) * r := by positivity
        calc |dotProduct q (xq - x₀)|
            ≤ (Fintype.card (Fin n) : ℝ) * ‖q‖ * ‖xq - x₀‖ := hsum
          _ ≤ ((Fintype.card (Fin n) : ℝ) + 1) * ‖q‖ * r :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg q)) hxq_le
                (norm_nonneg _) (by positivity)
          _ < ((Fintype.card (Fin n) : ℝ) + 1) *
              (drop / (2 * ((Fintype.card (Fin n) : ℝ) + 1) * r)) * r := by nlinarith
          _ = drop / 2 := by field_simp [hc_pos.ne']
          _ < drop := by linarith
      have hge : ψ x₀ - dotProduct q x₀ ≤ ψ xq - dotProduct q xq :=
        hxq_max (Metric.mem_closedBall_self hr.le)
      rw [dotProduct_sub] at hlin_bd; linarith [(abs_lt.mp hlin_bd).1]
    exact ⟨xq, ⟨hxq_in, q, hq, hxq_max⟩, hxq_max⟩
  classical
  let qSel : (Fin n → ℝ) → (Fin n → ℝ) := fun x ↦
    if h : ∃ q : Fin n → ℝ, ‖q‖ < ε ∧
        ∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct q y ≤ ψ x - dotProduct q x
    then h.choose else 0
  have hqSel_spec : ∀ x ∈ Kset, ‖qSel x‖ < ε ∧
      ∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct (qSel x) y ≤ ψ x - dotProduct (qSel x) x := by
    intro x hx; dsimp [qSel]; rw [dite_eq_left hx.2]; exact hx.2.choose_spec
  have hqSel_lip : LipschitzOnWith ⟨2 * c' * sN, by positivity⟩ qSel Kset := by
    refine LipschitzOnWith.of_dist_le_mul fun x₁ hx₁ x₂ hx₂ ↦ ?_
    set q₁ := qSel x₁; set q₂ := qSel x₂
    have h1 := (hqSel_spec x₁ hx₁).2
    have h2 := (hqSel_spec x₂ hx₂).2
    have hq1_lt := (hqSel_spec x₁ hx₁).1
    have hq2_lt := (hqSel_spec x₂ hx₂).1
    have heu_q : euclNorm (q₂ - q₁) ≤ 2 * c' * euclNorm (x₂ - x₁) := by
      set w := (1 / c') • (q₂ - q₁)
      have hw_norm : ‖w‖ ≤ r / 3 := by
        have h1' : euclNorm (q₂ - q₁) ≤ sN * ‖q₂ - q₁‖ := by
          calc euclNorm (q₂ - q₁)
              ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * ‖q₂ - q₁‖ ^ 2) :=
                Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq _)
            _ = sN * ‖q₂ - q₁‖ := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
        have htri : ‖q₂ - q₁‖ ≤ 2 * ε := by
          calc ‖q₂ - q₁‖ ≤ ‖q₂‖ + ‖q₁‖ := norm_sub_le _ _
            _ ≤ ε + ε := add_le_add hq2_lt.le hq1_lt.le
            _ = 2 * ε := by ring
        have hε_c : ε ≤ c' * r / (6 * (sN + 1)) := (min_le_right _ _).trans (min_le_left _ _)
        calc ‖w‖ ≤ euclNorm w := norm_le_euclNorm _
          _ = (1 / c') * euclNorm (q₂ - q₁) := by
              unfold euclNorm euclSq dotProduct; simp only [w, Pi.smul_apply, smul_eq_mul]
              have hsc : ∑ i : Fin n, (1 / c' * (q₂ - q₁) i) * (1 / c' * (q₂ - q₁) i) =
                  (1 / c') ^ 2 * ∑ i : Fin n, (q₂ - q₁) i * (q₂ - q₁) i := by
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ by ring
              rw [hsc, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
          _ ≤ (1 / c') * (sN * (2 * ε)) := by
              gcongr; exact h1'.trans (mul_le_mul_of_nonneg_left htri (Real.sqrt_nonneg _))
          _ ≤ (1 / c') * ((sN + 1) * (2 * (c' * r / (6 * (sN + 1))))) := by
              have hsn : 0 ≤ sN := Real.sqrt_nonneg _
              gcongr; linarith
          _ = r / 3 := by field_simp [hc'.ne', show sN + 1 ≠ 0 by positivity]; ring
      have hx2w_in : x₂ + w ∈ Metric.closedBall x₀ r := by
        rw [Metric.mem_closedBall]
        calc dist (x₂ + w) x₀ ≤ dist (x₂ + w) x₂ + dist x₂ x₀ := dist_triangle _ _ _
          _ ≤ r / 3 + r / 3 := by
              gcongr
              · rw [dist_eq_norm, add_sub_cancel_left]; exact hw_norm
              · exact (Metric.mem_ball.mp hx₂.1).le
          _ ≤ r := by linarith
      let g : (Fin n → ℝ) → ℝ := fun z ↦ ψ z + (c' / 2) * euclSq z
      have hgsub : memSubdiff g x₂ (q₂ + c' • x₂) := by
        obtain ⟨p₀, hp₀⟩ := subdiff_nonempty_of_continuous_convex hψ_conv
          (hψ_cont.add (continuous_const.mul (by unfold euclSq dotProduct; fun_prop))) x₂
        have hp₀_eq : p₀ = q₂ + c' • x₂ := by
          have hdir : ∀ v : Fin n → ℝ, ‖v‖ ≤ r / 3 →
              dotProduct (p₀ - (q₂ + c' • x₂)) v ≤ (c' / 2) * euclSq v := fun v hv ↦ by
            have hv_in : x₂ + v ∈ Metric.closedBall x₀ r := by
              rw [Metric.mem_closedBall]
              calc dist (x₂ + v) x₀ ≤ dist (x₂ + v) x₂ + dist x₂ x₀ := dist_triangle _ _ _
                _ ≤ r / 3 + r / 3 := by
                    gcongr
                    · rw [dist_eq_norm, add_sub_cancel_left]; exact hv
                    · exact (Metric.mem_ball.mp hx₂.1).le
                _ ≤ r := by linarith
            have hlo := hp₀ (x₂ + v); dsimp only at hlo
            have hhi := h2 (x₂ + v) hv_in
            have hexp : euclSq (x₂ + v) = euclSq x₂ + 2 * dotProduct x₂ v + euclSq v := by
              simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum,
                ← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun i _ ↦ by ring
            have hdp : dotProduct (q₂ + c' • x₂) v = dotProduct q₂ v + c' * dotProduct x₂ v := by
              rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
            rw [add_sub_cancel_left, hexp] at hlo
            rw [dotProduct_add] at hhi
            rw [sub_dotProduct, hdp]; linarith
          set d := p₀ - (q₂ + c' • x₂)
          by_contra hne
          have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
          have hd_pos : 0 < euclSq d := lt_of_le_of_ne (euclSq_nonneg _)
            (Ne.symm (by rwa [ne_eq, euclSq_eq_zero_iff]))
          set t := min (r / (3 * (‖d‖ + 1))) (1 / (c' + 1))
          have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
          have hv_n : ‖t • d‖ ≤ r / 3 := by
            rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
            calc t * ‖d‖ ≤ (r / (3 * (‖d‖ + 1))) * (‖d‖ + 1) :=
                  mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg _) (by positivity)
              _ = r / 3 := by field_simp [show ‖d‖ + 1 ≠ 0 by positivity]
          have h1' := hdir (t • d) hv_n
          rw [dotProduct_smul, smul_eq_mul,
            show euclSq (t • d) = t ^ 2 * euclSq d by
              simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring] at h1'
          have hcancel : euclSq d ≤ (c' / 2) * t * euclSq d :=
            le_of_mul_le_mul_left
              (by change t * euclSq d ≤ t * ((c' / 2) * t * euclSq d)
                  change t * euclSq d ≤ (c' / 2) * (t ^ 2 * euclSq d) at h1'; linarith)
              ht_pos
          have hct : (c' / 2) * t < 1 := by
            calc (c' / 2) * t ≤ (c' / 2) * (1 / (c' + 1)) :=
                  mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
              _ < (c' + 1) * (1 / (c' + 1)) :=
                  mul_lt_mul_of_pos_right (by linarith) (by positivity)
              _ = 1 := mul_one_div_cancel (by positivity)
          nlinarith
        exact hp₀_eq ▸ hp₀
      have hi1 := h1 (x₂ + w) hx2w_in
      have hi2 := hgsub (x₂ + w)
      have hi3 := h2 x₁ (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by linarith) hx₁.1))
      have hexp : euclSq (x₂ + w) = euclSq x₂ + 2 * dotProduct x₂ w + euclSq w := by
        simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hdp1 : dotProduct q₁ (x₂ + w) - dotProduct q₁ x₁ =
          dotProduct q₁ (x₂ - x₁) + dotProduct q₁ w := by
        rw [dotProduct_add, dotProduct_sub]; ring
      have hdp2 : dotProduct (q₂ + c' • x₂) w = dotProduct q₂ w + c' * dotProduct x₂ w := by
        rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
      have hdp3 : dotProduct q₂ x₁ - dotProduct q₂ x₂ = -dotProduct q₂ (x₂ - x₁) := by
        rw [dotProduct_sub]; ring
      dsimp [g] at hi2; rw [add_sub_cancel_left, hexp, hdp2] at hi2
      have hkey : dotProduct (q₂ - q₁) w ≤
          dotProduct (q₁ - q₂) (x₂ - x₁) + (c' / 2) * euclSq w := by
        rw [sub_dotProduct, sub_dotProduct]; linarith [hi1, hi2, hi3, hdp1, hdp3]
      have hdw : dotProduct (q₂ - q₁) w = (1 / c') * euclSq (q₂ - q₁) := by
        rw [dotProduct_smul, smul_eq_mul]; rfl
      have hwsq : (c' / 2) * euclSq w = (1 / (2 * c')) * euclSq (q₂ - q₁) := by
        have : euclSq w = (1 / c') ^ 2 * euclSq (q₂ - q₁) := by
          simp only [w, euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring
        rw [this]; field_simp [hc'.ne']
      have hhalf : (1 / (2 * c')) * euclSq (q₂ - q₁) ≤ dotProduct (q₁ - q₂) (x₂ - x₁) := by
        rw [hdw, hwsq] at hkey
        have : (1 / c' - 1 / (2 * c')) * euclSq (q₂ - q₁) = (1 / (2 * c')) * euclSq (q₂ - q₁) := by
          field_simp [hc'.ne']; ring
        linarith
      have hcs : dotProduct (q₁ - q₂) (x₂ - x₁) ≤ euclNorm (q₂ - q₁) * euclNorm (x₂ - x₁) := by
        have h := (le_abs_self _).trans (abs_dotProduct_le_euclNorm (q₁ - q₂) (x₂ - x₁))
        have hneg : euclNorm (q₁ - q₂) = euclNorm (q₂ - q₁) := by
          unfold euclNorm euclSq dotProduct; congr 1
          exact Finset.sum_congr rfl fun i _ ↦ by simp only [Pi.sub_apply]; ring
        rwa [hneg] at h
      have hsq_le : euclNorm (q₂ - q₁) ^ 2 ≤
          2 * c' * (euclNorm (q₂ - q₁) * euclNorm (x₂ - x₁)) := by
        rw [euclNorm_sq]
        have := mul_le_mul_of_nonneg_left (hhalf.trans hcs) (by positivity : 0 ≤ 2 * c')
        have hcan : (2 * c') * ((1 / (2 * c')) * euclSq (q₂ - q₁)) = euclSq (q₂ - q₁) := by
          field_simp [hc'.ne']
        linarith
      by_cases h0 : euclNorm (q₂ - q₁) = 0
      · rw [h0]; exact mul_nonneg (by positivity) (euclNorm_nonneg _)
      · have hpos : 0 < euclNorm (q₂ - q₁) := lt_of_le_of_ne (euclNorm_nonneg _) (Ne.symm h0)
        nlinarith
    rw [dist_eq_norm, dist_eq_norm]
    calc ‖q₁ - q₂‖ = ‖q₂ - q₁‖ := norm_sub_rev _ _
      _ ≤ euclNorm (q₂ - q₁) := norm_le_euclNorm _
      _ ≤ 2 * c' * euclNorm (x₂ - x₁) := heu_q
      _ ≤ 2 * c' * (sN * ‖x₂ - x₁‖) := by
          gcongr
          calc euclNorm (x₂ - x₁) ≤ Real.sqrt ((Fintype.card (Fin n) : ℝ) * ‖x₂ - x₁‖ ^ 2) :=
                Real.sqrt_le_sqrt (euclSq_le_card_mul_norm_sq _)
            _ = sN * ‖x₂ - x₁‖ := by
                rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]
      _ = (2 * c' * sN) * ‖x₁ - x₂‖ := by rw [norm_sub_rev]; ring
  have hslope_uniq : ∀ x ∈ Kset, ∀ q : Fin n → ℝ,
      (∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct q y ≤ ψ x - dotProduct q x) →
      q = qSel x := by
    intro x hx q hq
    have hq2 := (hqSel_spec x hx).2
    obtain ⟨p₀, hp₀⟩ := subdiff_nonempty_of_continuous_convex hψ_conv
      (hψ_cont.add (continuous_const.mul (by unfold euclSq dotProduct; fun_prop))) x
    have hp_eq : ∀ q' : Fin n → ℝ,
        (∀ y ∈ Metric.closedBall x₀ r, ψ y - dotProduct q' y ≤ ψ x - dotProduct q' x) →
        p₀ = q' + c' • x := fun q' hq' ↦ by
      have hd_le : ∀ u : Fin n → ℝ, ‖u‖ ≤ r / 3 →
          dotProduct (p₀ - (q' + c' • x)) u ≤ (c' / 2) * euclSq u := fun u hu ↦ by
        have hu_in : x + u ∈ Metric.closedBall x₀ r := by
          rw [Metric.mem_closedBall]
          calc dist (x + u) x₀ ≤ dist (x + u) x + dist x x₀ := dist_triangle _ _ _
            _ ≤ r / 3 + r / 3 := by
                gcongr
                · rw [dist_eq_norm, add_sub_cancel_left]; exact hu
                · exact (Metric.mem_ball.mp hx.1).le
            _ ≤ r := by linarith
        have hlo := hp₀ (x + u); dsimp only at hlo
        have hhi := hq' (x + u) hu_in
        have hexp : euclSq (x + u) = euclSq x + 2 * dotProduct x u + euclSq u := by
          simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        have hdp : dotProduct (q' + c' • x) u = dotProduct q' u + c' * dotProduct x u := by
          rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
        rw [add_sub_cancel_left, hexp] at hlo
        rw [dotProduct_add] at hhi
        rw [sub_dotProduct, hdp]; linarith
      set d := p₀ - (q' + c' • x)
      by_contra hne
      have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
      have hd_pos : 0 < euclSq d := lt_of_le_of_ne (euclSq_nonneg _)
        (Ne.symm (by rwa [ne_eq, euclSq_eq_zero_iff]))
      set t := min (r / (3 * (‖d‖ + 1))) (1 / (c' + 1))
      have ht_pos : 0 < t := lt_min (by positivity) (by positivity)
      have hu_n : ‖t • d‖ ≤ r / 3 := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc t * ‖d‖ ≤ (r / (3 * (‖d‖ + 1))) * (‖d‖ + 1) :=
              mul_le_mul (min_le_left _ _) (by linarith) (norm_nonneg _) (by positivity)
          _ = r / 3 := by field_simp [show ‖d‖ + 1 ≠ 0 by positivity]
      have h1' := hd_le (t • d) hu_n
      rw [dotProduct_smul, smul_eq_mul,
        show euclSq (t • d) = t ^ 2 * euclSq d by
          simp only [euclSq, smul_dotProduct, dotProduct_smul, smul_eq_mul]; ring] at h1'
      have hcancel : euclSq d ≤ (c' / 2) * t * euclSq d :=
        le_of_mul_le_mul_left
          (by change t * euclSq d ≤ t * ((c' / 2) * t * euclSq d)
              change t * euclSq d ≤ (c' / 2) * (t ^ 2 * euclSq d) at h1'; linarith)
          ht_pos
      have hct : (c' / 2) * t < 1 := by
        calc (c' / 2) * t ≤ (c' / 2) * (1 / (c' + 1)) :=
              mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
          _ < (c' + 1) * (1 / (c' + 1)) :=
              mul_lt_mul_of_pos_right (by linarith) (by positivity)
          _ = 1 := mul_one_div_cancel (by positivity)
      nlinarith
    funext i
    have := congrFun ((hp_eq q hq).symm.trans (hp_eq (qSel x) hq2)) i
    simp only [Pi.add_apply] at this; linarith
  have hball_sub : Metric.ball (0 : Fin n → ℝ) ε ⊆ qSel '' Kset := fun q hq ↦ by
    obtain ⟨x, hx, hxm⟩ := hsurj q hq
    exact ⟨x, hx, (hslope_uniq x hx q hxm).symm⟩
  let N_bad : Set (Fin n → ℝ) := { x | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    (H + c' • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    memSuperjet2 ψ x p H ∧ memSubjet2 ψ x p H }
  have hN_zero : volume (N_bad ∪ N) = 0 :=
    measure_union_null (alexandrov_semiconvex_ae hψ_conv hψ_cont) hN
  have hK_pos : volume Kset ≠ 0 := fun hz ↦ by
    have h := hqSel_lip.hausdorffMeasure_image_le (d := (Fintype.card (Fin n) : ℝ))
      (Nat.cast_nonneg _)
    rw [hausdorffMeasure_pi_real] at h
    have hq0 : volume (qSel '' Kset) = 0 :=
      nonpos_iff_eq_zero.mp (h.trans_eq (by rw [hz, mul_zero]))
    exact (Metric.measure_ball_pos volume (0 : Fin n → ℝ) hε).ne'
      (measure_mono_null hball_sub hq0)
  have hne_good : (Kset \ (N_bad ∪ N)).Nonempty := by
    by_contra hemp; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    exact hK_pos (measure_mono_null hemp hN_zero)
  obtain ⟨x, hxK, hxGN⟩ := hne_good
  simp only [Set.mem_union, N_bad, Set.mem_ofPred_eq, not_or, not_not] at hxGN
  obtain ⟨⟨p, H, hH_lb, hsup, hsub⟩, hxnotN⟩ := hxGN
  obtain ⟨hq_lt, hq_max⟩ := hqSel_spec x hxK
  set q := qSel x
  have hsup_lin : memSuperjet2 ψ x q 0 :=
    ⟨Matrix.isSymm_zero, fun η hη ↦ Filter.eventually_of_mem
      (Metric.isOpen_ball.mem_nhds
        (Metric.ball_subset_ball (by linarith : r / 3 ≤ r) hxK.1)) fun y hy ↦ by
        have h := hq_max y (Metric.ball_subset_closedBall hy)
        have hnn : 0 ≤ η * euclSq (y - x) := mul_nonneg hη.le (euclSq_nonneg _)
        rw [dotProduct_sub]; simp only [quadForm, Matrix.zero_mulVec, dotProduct_zero]; linarith⟩
  obtain ⟨hp_eq, hH_neg'⟩ := jet2_order_of_mem hsup_lin hsub
  have hH_neg : (-H).PosSemidef := by convert hH_neg' using 1; ext i j; simp
  refine ⟨x, p + γ' • (x - x₀), H + γ' • (1 : Matrix (Fin n) (Fin n) ℝ),
    hxK.1, hxnotN, ?_, ?_, ?_, ?_, ?_⟩
  · calc ‖p + γ' • (x - x₀)‖ ≤ ‖p‖ + ‖γ' • (x - x₀)‖ := norm_add_le _ _
      _ = ‖q‖ + γ' * ‖x - x₀‖ := by rw [← hp_eq, norm_smul, Real.norm_of_nonneg hγ'.le]
      _ < ε + γ' * r := by
          have hx_r : ‖x - x₀‖ < r := by
            have := Metric.mem_ball.mp hxK.1; rw [dist_eq_norm] at this; linarith
          nlinarith
      _ ≤ δ / 2 + δ / 2 := add_le_add (min_le_left _ _) hγ'r.le
      _ = δ := by ring
  · refine ⟨hsup.1.add (Matrix.isSymm_one.smul γ'), fun η hη ↦ (hsup.2 η hη).mono fun y hy ↦ ?_⟩
    have hexp : euclSq (y - x₀) = euclSq (x - x₀) + 2 * dotProduct (x - x₀) (y - x) +
        euclSq (y - x) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdp : dotProduct (p + γ' • (x - x₀)) (y - x) =
        dotProduct p (y - x) + γ' * dotProduct (x - x₀) (y - x) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hqf : quadForm (H + γ' • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) =
        quadForm H (y - x) + γ' * euclSq (y - x) := by
      simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, euclSq]
    dsimp [ψ] at hy; rw [hexp] at hy; rw [hdp, hqf]; linarith
  · refine ⟨hsub.1.add (Matrix.isSymm_one.smul γ'), fun η hη ↦ (hsub.2 η hη).mono fun y hy ↦ ?_⟩
    have hexp : euclSq (y - x₀) = euclSq (x - x₀) + 2 * dotProduct (x - x₀) (y - x) +
        euclSq (y - x) := by
      simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    have hdp : dotProduct (p + γ' • (x - x₀)) (y - x) =
        dotProduct p (y - x) + γ' * dotProduct (x - x₀) (y - x) := by
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul]
    have hqf : quadForm (H + γ' • (1 : Matrix (Fin n) (Fin n) ℝ)) (y - x) =
        quadForm H (y - x) + γ' * euclSq (y - x) := by
      simp only [quadForm, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul, euclSq]
    dsimp [ψ] at hy; rw [hexp] at hy; rw [hdp, hqf]; linarith
  · refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr
      ⟨(Matrix.isSymm_one.smul γ).sub (hsup.1.add (Matrix.isSymm_one.smul γ')), fun v ↦ ?_⟩
    have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hH_neg).2 v
    simp only [star_trivial, Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, Matrix.neg_mulVec, dotProduct_sub, dotProduct_add, dotProduct_smul,
      dotProduct_neg, smul_eq_mul] at h1 ⊢
    change 0 ≤ γ * euclSq v - (dotProduct v (H.mulVec v) + γ' * euclSq v)
    nlinarith [euclSq_nonneg v]
  · convert hH_lb using 1; ext i j; simp [c']; ring

/-- **General Jensen's Maximum-Principle Lemma (CIL Lemma A.3, zero `C^{1,1}` assumption!).**
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Lemma A.3, General Jensen maximum principle lemma for semiconvex functions"
  (relation := adapted)]
theorem jensen_lemma_semiconvex {c r γ δ : ℝ} {φ : (Fin n → ℝ) → ℝ} {x₀ : Fin n → ℝ}
    (hc : 0 < c) (hr : 0 < r) (hγ : 0 < γ) (hδ : 0 < δ)
    (hconv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ φ x + (c / 2) * euclSq x))
    (hcont : Continuous φ)
    (hmax : ∀ y ∈ Metric.closedBall x₀ r, φ y ≤ φ x₀) :
    ∃ (x p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
      x ∈ Metric.ball x₀ (r / 3) ∧ ‖p‖ < δ ∧
      memSuperjet2 φ x p H ∧ memSubjet2 φ x p H ∧
      (γ • (1 : Matrix (Fin n) (Fin n) ℝ) - H).PosSemidef ∧
      (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef := by
  obtain ⟨x, p, H, hx, _, hp, hsup, hsub, hH1, hH2⟩ :=
    jensen_lemma_semiconvex_avoiding_null hc hr hγ hδ hconv hcont hmax measure_empty
  exact ⟨x, p, H, hx, hp, hsup, hsub, hH1, hH2⟩

private theorem vol_null_splitFst {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume { z : Fin (n + n) → ℝ | splitFst z ∈ s } = 0 := by
  let p : Fin (n + n) → Prop := fun i ↦ i.val < n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  let eqL : Fin n ≃ { i : Fin (n + n) // p i } :=
    { toFun := fun i ↦ ⟨Fin.castAdd n i, i.isLt⟩
      invFun := fun i ↦ ⟨i.1.val, i.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let eL := MeasurableEquiv.piCongrLeft (fun _ : { i : Fin (n + n) // p i } ↦ ℝ) eqL
  have hmp1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  have hmpL :=
    measurePreserving_piCongrLeft (fun _ : { i : Fin (n + n) // p i } ↦ (volume : Measure ℝ)) eqL
  have hL0 : volume (eL '' s) = 0 :=
    (hmpL.measure_preimage_emb eL.measurableEmbedding (eL '' s)).symm.trans (by
      rwa [Set.preimage_image_eq s eL.injective])
  have heq : { z : Fin (n + n) → ℝ | splitFst z ∈ s } = e1 ⁻¹' ((eL '' s) ×ˢ univ) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, and_true,
      Set.mem_image]
    exact ⟨fun hz ↦ ⟨splitFst z, hz, eL.eq_symm_apply.mp (by funext j; rfl)⟩,
      fun ⟨x, hx, hxeq⟩ ↦ by
        have : splitFst z = x := by
          funext i; have h := congrFun hxeq (eqL i)
          change x (eqL.symm (eqL i)) = z (Fin.castAdd n i) at h
          simpa [splitFst] using h.symm
        rwa [this]⟩
  rw [heq, hmp1.measure_preimage_emb e1.measurableEmbedding]
  change (volume.prod volume) ((eL '' s) ×ˢ Set.univ) = 0
  rw [Measure.prod_prod, hL0, zero_mul]

private theorem vol_null_splitSnd {s : Set (Fin n → ℝ)} (hs : volume s = 0) :
    volume { z : Fin (n + n) → ℝ | splitSnd z ∈ s } = 0 := by
  let p : Fin (n + n) → Prop := fun i ↦ i.val < n
  let e1 := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  let eqR : Fin n ≃ { i : Fin (n + n) // ¬ p i } :=
    { toFun := fun i ↦ ⟨Fin.natAdd n i, by simp [p]⟩
      invFun := fun i ↦ ⟨i.1.val - n, by have := i.1.isLt; have := i.2; dsimp [p] at *; omega⟩
      left_inv := fun i ↦ by ext; simp
      right_inv := fun i ↦ by ext; have := i.2; dsimp [p] at *; omega }
  let eR := MeasurableEquiv.piCongrLeft (fun _ : { i : Fin (n + n) // ¬ p i } ↦ ℝ) eqR
  have hmp1 := volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (n + n) ↦ ℝ) p
  have hmpR :=
    measurePreserving_piCongrLeft (fun _ : { i : Fin (n + n) // ¬ p i } ↦ (volume : Measure ℝ)) eqR
  have hR0 : volume (eR '' s) = 0 :=
    (hmpR.measure_preimage_emb eR.measurableEmbedding (eR '' s)).symm.trans (by
      rwa [Set.preimage_image_eq s eR.injective])
  have heq : { z : Fin (n + n) → ℝ | splitSnd z ∈ s } = e1 ⁻¹' (Set.univ ×ˢ (eR '' s)) := by
    ext z
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and,
      Set.mem_image]
    exact ⟨fun hz ↦ ⟨splitSnd z, hz, eR.eq_symm_apply.mp (by funext j; rfl)⟩,
      fun ⟨x, hx, hxeq⟩ ↦ by
        have : splitSnd z = x := by
          funext i; have h := congrFun hxeq (eqR i)
          rw [show eR = MeasurableEquiv.piCongrLeft
              (fun _ : { i : Fin (n + n) // ¬ p i } ↦ ℝ) eqR from rfl] at h
          rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at h
          simpa [e1, eqR, splitSnd, MeasurableEquiv.piEquivPiSubtypeProd] using h.symm
        rwa [this]⟩
  rw [heq, hmp1.measure_preimage_emb e1.measurableEmbedding]
  change (volume.prod volume) (Set.univ ×ˢ (eR '' s)) = 0
  rw [Measure.prod_prod, hR0, mul_zero]

private theorem mat_entry_bd {M : Matrix (Fin n) (Fin n) ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hsym : M.IsSymm) (hdiag : ∀ w : Fin n → ℝ, |quadForm M w| ≤ B * euclSq w) :
    ∀ i j : Fin n, M i j ∈ Set.Icc (-(2 * B)) (2 * B) := by
  intro i j; rw [Set.mem_Icc, ← abs_le]
  have hi := hdiag (Pi.single i 1); have hj := hdiag (Pi.single j 1)
  have hij := hdiag (Pi.single i 1 + Pi.single j 1)
  have hsym_ij : M j i = M i j := by
    simpa [Matrix.transpose_apply] using congrFun (congrFun hsym i) j
  have heu_s : ∀ a : Fin n, euclSq (Pi.single a (1 : ℝ)) = 1 := fun a ↦ by
    simp [euclSq, dotProduct_single]
  by_cases heq : i = j
  · subst heq; rw [heu_s] at hi
    have : |M i i| ≤ B := by simpa [quadForm, mulVec_single, dotProduct_single] using hi
    linarith
  · have hq_s : ∀ a b : Fin n,
        dotProduct (Pi.single a (1 : ℝ)) (M.mulVec (Pi.single b (1 : ℝ))) = M a b := fun a b ↦ by
      simp [mulVec_single, single_dotProduct]
    have hpol : 2 * M i j = quadForm M (Pi.single i 1 + Pi.single j 1) -
        quadForm M (Pi.single i 1) - quadForm M (Pi.single j 1) := by
      simp only [quadForm, Matrix.mulVec_add, dotProduct_add, add_dotProduct, hq_s, hsym_ij]; ring
    have heu_add : euclSq (Pi.single i (1 : ℝ) + Pi.single j 1) = 2 := by
      have hd1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single j (1 : ℝ)) = 0 := by
        simp [dotProduct_single, Ne.symm heq]
      have hd2 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single i (1 : ℝ)) = 0 := by
        simp [dotProduct_single, heq]
      rw [euclSq, dotProduct_add, add_dotProduct, add_dotProduct, hd1, hd2]
      have h1 : dotProduct (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := heu_s i
      have h2 : dotProduct (Pi.single j (1 : ℝ)) (Pi.single j (1 : ℝ)) = 1 := heu_s j
      linarith
    rw [heu_s] at hi hj; rw [heu_add] at hij
    have h1 := abs_sub (quadForm M (Pi.single i 1 + Pi.single j 1) -
      quadForm M (Pi.single i 1)) (quadForm M (Pi.single j 1))
    have h2 := abs_sub (quadForm M (Pi.single i 1 + Pi.single j 1)) (quadForm M (Pi.single i 1))
    have htri : |2 * M i j| ≤ 4 * B := by rw [hpol]; linarith
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at htri; linarith

/-- **Full Crandall–Ishii Lemma for Arbitrary Semiconvex / Semiconcave Pairs
(Crandall–Ishii–Lions Theorem 3.2, ZERO `C^{1,1}` assumption!):**
if `u` is continuous `c`-semiconvex, `v` is continuous `c`-semiconcave (`c > 0`), and `(x₀, y₀)`
maximizes `u x - v y - (α / 2) * euclSq (x - y)` on `closedBall x₀ r ×ˢ closedBall y₀ r`
(`α, r > 0`), then unconditionally there exist symmetric matrices `X, Y` with:
1. **`memSuperjet2Closure u x₀ (α • (x₀ - y₀)) X`**,
2. **`memSubjet2Closure v y₀ (α • (x₀ - y₀)) Y`**,
3. **`(fromBlocks (α • 1) (-(α • 1)) (-(α • 1)) (α • 1) - fromBlocks X 0 0 (-Y)).PosSemidef`**,
4. **`(Y - X).PosSemidef`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Theorem 3.2, Full Crandall–Ishii lemma for semiconvex/semiconcave pairs via Alexandrov"
  (relation := adapted)]
theorem crandall_ishii_semiconvex_semiconcave {c α r : ℝ}
    {u v : (Fin n → ℝ) → ℝ} {x₀ y₀ : Fin n → ℝ}
    (hc : 0 < c) (hα : 0 < α) (hr : 0 < r)
    (hu_conv : ConvexOn ℝ univ (fun x : Fin n → ℝ ↦ u x + (c / 2) * euclSq x))
    (hv_conv : ConvexOn ℝ univ (fun y : Fin n → ℝ ↦ -v y + (c / 2) * euclSq y))
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hmax : ∀ x y, dist x x₀ ≤ r → dist y y₀ ≤ r →
      u x - v y - (α / 2) * euclSq (x - y) ≤ u x₀ - v y₀ - (α / 2) * euclSq (x₀ - y₀)) :
    ∃ (X Y : Matrix (Fin n) (Fin n) ℝ),
      memSuperjet2Closure u x₀ (α • (x₀ - y₀)) X ∧
      memSubjet2Closure v y₀ (α • (x₀ - y₀)) Y ∧
      (Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
          (-(α • 1)) (α • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef ∧
      (Y - X).PosSemidef := by
  set z₀ : Fin (n + n) → ℝ := joinPair x₀ y₀
  set cw : ℝ := c + 2 * α
  have hcw : 0 < cw := by positivity
  let w : (Fin (n + n) → ℝ) → ℝ := fun z ↦
    u (splitFst z) - v (splitSnd z) - (α / 2) * euclSq (splitFst z - splitSnd z)
  have hp1_c : Continuous (splitFst : (Fin (n + n) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply (Fin.castAdd n i)
  have hp2_c : Continuous (splitSnd : (Fin (n + n) → ℝ) → (Fin n → ℝ)) :=
    continuous_pi fun i ↦ continuous_apply (Fin.natAdd n i)
  have hw_cont : Continuous w :=
    ((hu_cont.comp hp1_c).sub (hv_cont.comp hp2_c)).sub
      (continuous_const.mul (by unfold euclSq dotProduct; fun_prop))
  have hw_conv : ConvexOn ℝ univ (fun z : Fin (n + n) → ℝ ↦ w z + (cw / 2) * euclSq z) := by
    have heq : (fun z : Fin (n + n) → ℝ ↦ w z + (cw / 2) * euclSq z) = fun z ↦
        (u (splitFst z) + (c / 2) * euclSq (splitFst z)) +
        (-v (splitSnd z) + (c / 2) * euclSq (splitSnd z)) +
        (α / 2) * euclSq (splitFst z + splitSnd z) := by
      funext z; dsimp [w, cw]
      have hz : euclSq z = euclSq (splitFst z) + euclSq (splitSnd z) := by
        unfold euclSq
        have h := dotProduct_joinPair (splitFst z) (splitSnd z) (splitFst z) (splitSnd z)
        rwa [joinPair_split z] at h
      have hpara : euclSq (splitFst z - splitSnd z) + euclSq (splitFst z + splitSnd z) =
          2 * euclSq (splitFst z) + 2 * euclSq (splitSnd z) := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Pi.add_apply, Finset.mul_sum,
          ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hz]; nlinarith [hpara]
    rw [heq]
    have h1 : ConvexOn ℝ univ (fun z : Fin (n + n) → ℝ ↦
        u (splitFst z) + (c / 2) * euclSq (splitFst z)) :=
      ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ hu_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h2 : ConvexOn ℝ univ (fun z : Fin (n + n) → ℝ ↦
        -v (splitSnd z) + (c / 2) * euclSq (splitSnd z)) :=
      ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ hv_conv.2 (mem_univ _) (mem_univ _) ha hb hab⟩
    have h3 : ConvexOn ℝ univ (fun z : Fin (n + n) → ℝ ↦
        (α / 2) * euclSq (splitFst z + splitSnd z)) :=
      ⟨convex_univ, fun z₁ _ z₂ _ a b ha hb hab ↦ by
        set s₁ := splitFst z₁ + splitSnd z₁; set s₂ := splitFst z₂ + splitSnd z₂
        have hs : splitFst (a • z₁ + b • z₂) + splitSnd (a • z₁ + b • z₂) = a • s₁ + b • s₂ := by
          funext i
          dsimp only [s₁, s₂, splitFst, splitSnd, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
          ring
        change (α / 2) * euclSq (splitFst (a • z₁ + b • z₂) + splitSnd (a • z₁ + b • z₂)) ≤
          a * ((α / 2) * euclSq s₁) + b * ((α / 2) * euclSq s₂)
        rw [hs]
        have hcv : euclSq (a • s₁ + b • s₂) ≤ a * euclSq s₁ + b * euclSq s₂ := by
          have hdiff : a * euclSq s₁ + b * euclSq s₂ - euclSq (a • s₁ + b • s₂) =
              a * b * euclSq (s₁ - s₂) := by
            have hb' : b = 1 - a := by linarith
            subst hb'
            simp only [euclSq, dotProduct, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
              Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun i _ ↦ by ring
          linarith [mul_nonneg (mul_nonneg ha hb) (euclSq_nonneg (s₁ - s₂))]
        nlinarith⟩
    exact (h1.add h2).add h3
  have hw_max : ∀ z ∈ Metric.closedBall z₀ r, w z ≤ w z₀ := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_eq_norm] at hz
    have hx : dist (splitFst z) x₀ ≤ r := by
      rw [dist_eq_norm]
      exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
        have heq : (splitFst z - x₀) i = (z - z₀) (Fin.castAdd n i) := by
          simp [splitFst, z₀, joinPair]
        rw [heq]; exact (norm_le_pi_norm (z - z₀) (Fin.castAdd n i)).trans hz
    have hy : dist (splitSnd z) y₀ ≤ r := by
      rw [dist_eq_norm]
      exact (pi_norm_le_iff_of_nonneg hr.le).mpr fun i ↦ by
        have heq : (splitSnd z - y₀) i = (z - z₀) (Fin.natAdd n i) := by
          change z (Fin.natAdd n i) - y₀ i =
            z (Fin.natAdd n i) - Fin.addCases x₀ y₀ (Fin.natAdd n i)
          rw [Fin.addCases_right]
        rw [heq]; exact (norm_le_pi_norm (z - z₀) (Fin.natAdd n i)).trans hz
    simpa [w, z₀] using hmax (splitFst z) (splitSnd z) hx hy
  let Nu : Set (Fin n → ℝ) := { x | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    memSuperjet2 u x p H ∧ memSubjet2 u x p H }
  let Nv : Set (Fin n → ℝ) := { y | ¬ ∃ (p : Fin n → ℝ) (H : Matrix (Fin n) (Fin n) ℝ),
    (H + c • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef ∧
    memSuperjet2 (fun t ↦ -v t) y p H ∧ memSubjet2 (fun t ↦ -v t) y p H }
  have hNbad : volume ({ z : Fin (n + n) → ℝ | splitFst z ∈ Nu } ∪
      { z : Fin (n + n) → ℝ | splitSnd z ∈ Nv }) = 0 :=
    measure_union_null
      (vol_null_splitFst (alexandrov_semiconvex_ae hu_conv hu_cont))
      (vol_null_splitSnd (alexandrov_semiconvex_ae hv_conv hv_cont.neg))
  set B : ℝ := max c (α + 1)
  have hB : 0 ≤ B := le_trans hc.le (le_max_left _ _)
  have hstep : ∀ k : ℕ, ∃ (xk yk qk rk' : Fin n → ℝ) (Xk Yk : Matrix (Fin n) (Fin n) ℝ),
      dist xk x₀ < min r (1 / ((k : ℝ) + 1)) ∧
      dist yk y₀ < min r (1 / ((k : ℝ) + 1)) ∧
      ‖qk - α • (xk - yk)‖ < 1 / ((k : ℝ) + 1) ∧
      ‖rk' - α • (xk - yk)‖ < 1 / ((k : ℝ) + 1) ∧
      memSuperjet2 u xk qk Xk ∧ memSubjet2 v yk rk' Yk ∧
      (∀ d, |quadForm Xk d| ≤ B * euclSq d) ∧
      (∀ d, |quadForm Yk d| ≤ B * euclSq d) ∧
      (Matrix.fromBlocks ((α + 1 / ((k : ℝ) + 1)) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
          (-(α • 1)) ((α + 1 / ((k : ℝ) + 1)) • 1) -
        Matrix.fromBlocks Xk 0 0 (-Yk)).PosSemidef := by
    intro k
    set δk : ℝ := 1 / ((k : ℝ) + 1)
    have hδk : 0 < δk := by positivity
    have hδk_le1 : δk ≤ 1 :=
      (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    set rk : ℝ := min r δk
    have hrk : 0 < rk := lt_min hr hδk
    obtain ⟨zk, pk, Hk, hzk_b, hzk_notN, hpk_n, hsup_w, _, hHk_ub, _⟩ :=
      jensen_lemma_semiconvex_avoiding_null hcw hrk hδk hδk hw_conv hw_cont
        (fun z hz ↦ hw_max z (Metric.closedBall_subset_closedBall (min_le_left _ _) hz)) hNbad
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, Nu, Nv, not_not] at hzk_notN
    obtain ⟨⟨qk, Xk, hXk_lb, hsup_u, hsub_u⟩, ⟨sk, Zk, hZk_lb, hsup_nv, hsub_nv⟩⟩ := hzk_notN
    set xk := splitFst zk; set yk := splitSnd zk
    set rk' := -sk; set Yk := -Zk
    have hsup_v : memSuperjet2 v yk rk' Yk :=
      ⟨hsub_nv.1.neg, fun η hη ↦ (hsub_nv.2 η hη).mono fun y hy ↦ by
        simp only [rk', Yk, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hy ⊢
        linarith⟩
    have hsub_v : memSubjet2 v yk rk' Yk :=
      ⟨hsup_nv.1.neg, fun η hη ↦ (hsup_nv.2 η hη).mono fun y hy ↦ by
        simp only [rk', Yk, neg_dotProduct, quadForm, Matrix.neg_mulVec, dotProduct_neg] at hy ⊢
        linarith⟩
    have hdx_lt : dist xk x₀ < rk := by
      have hz := Metric.mem_ball.mp hzk_b; rw [dist_eq_norm] at hz; rw [dist_eq_norm]
      refine (pi_norm_lt_iff hrk).mpr fun i ↦ ?_
      have heq : (xk - x₀) i = (zk - z₀) (Fin.castAdd n i) := by
        simp [xk, splitFst, z₀, joinPair]
      rw [heq]; exact lt_of_le_of_lt (norm_le_pi_norm (zk - z₀) (Fin.castAdd n i))
        (hz.trans (by linarith))
    have hdy_lt : dist yk y₀ < rk := by
      have hz := Metric.mem_ball.mp hzk_b; rw [dist_eq_norm] at hz; rw [dist_eq_norm]
      refine (pi_norm_lt_iff hrk).mpr fun i ↦ ?_
      have heq : (yk - y₀) i = (zk - z₀) (Fin.natAdd n i) := by
        change zk (Fin.natAdd n i) - y₀ i =
          zk (Fin.natAdd n i) - Fin.addCases x₀ y₀ (Fin.natAdd n i)
        rw [Fin.addCases_right]
      rw [heq]; exact lt_of_le_of_lt (norm_le_pi_norm (zk - z₀) (Fin.natAdd n i))
        (hz.trans (by linarith))
    -- Build the exact 2nd-order subjet of `w` at `zk` on `Fin (n + n)` and compare with `hsup_w`!
    let pcomb : Fin (n + n) → ℝ := joinPair (qk - α • (xk - yk)) (-rk' + α • (xk - yk))
    let blkSum : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ :=
      Matrix.fromBlocks Xk 0 0 (-Yk) -
        Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
          (-(α • 1)) (α • 1)
    let Mcomb : Matrix (Fin (n + n)) (Fin (n + n)) ℝ :=
      blkSum.reindex finSumFinEquiv finSumFinEquiv
    have hblkSum_symm : blkSum.IsSymm := by
      refine Matrix.IsSymm.sub ?_ ?_
      · ext (i | i) (j | j)
        · exact congrFun (congrFun hsup_u.1 i) j
        · simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply]
        · exact congrArg Neg.neg (congrFun (congrFun hsub_v.1 i) j)
      · ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
    have hMcomb_symm : Mcomb.IsSymm := by
      ext i j
      simp only [Mcomb, Matrix.transpose_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      simpa [Matrix.transpose_apply] using
        congrFun (congrFun hblkSum_symm (finSumFinEquiv.symm i)) (finSumFinEquiv.symm j)
    have hquad_comb : ∀ d : Fin (n + n) → ℝ,
        quadForm Mcomb d = quadForm Xk (splitFst d) - quadForm Yk (splitSnd d) -
          α * euclSq (splitFst d - splitSnd d) := fun d ↦ by
      have hre : quadForm Mcomb d =
          dotProduct (Sum.elim (splitFst d) (splitSnd d))
            (blkSum.mulVec (Sum.elim (splitFst d) (splitSnd d))) := by
        have hd_eq : ∀ s : Fin n ⊕ Fin n,
            d (finSumFinEquiv s) = Sum.elim (splitFst d) (splitSnd d) s := by
          intro s; cases s <;> simp [splitFst, splitSnd, finSumFinEquiv]
        simp only [quadForm, Mcomb, Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct,
          mulVec]
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [hd_eq]; congr 1
        rw [← Equiv.sum_comp finSumFinEquiv]
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        simp [hd_eq]
      rw [hre]
      have hbeval : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
          dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
          dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
            dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S a b ↦ by
        simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
          Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          mul_add, Finset.sum_add_distrib]; ring
      dsimp only [blkSum]
      rw [Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval]
      simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
        dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul]
      have heu_ab : euclSq (splitFst d - splitSnd d) =
          euclSq (splitFst d) - 2 * dotProduct (splitFst d) (splitSnd d) + euclSq (splitSnd d) := by
        simp only [euclSq, dotProduct, Pi.sub_apply, Finset.mul_sum,
          ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      have hc : dotProduct (splitSnd d) (splitFst d) = dotProduct (splitFst d) (splitSnd d) :=
        dotProduct_comm _ _
      simp only [quadForm, euclSq] at heu_ab ⊢; rw [hc, heu_ab]; ring
    have hsub_w_comb : memSubjet2 w zk pcomb Mcomb := by
      refine ⟨hMcomb_symm, fun η hη ↦ ?_⟩
      have hp1_c' : ContinuousAt (splitFst : (Fin (n + n) → ℝ) → (Fin n → ℝ)) zk :=
        hp1_c.continuousAt
      have hp2_c' : ContinuousAt (splitSnd : (Fin (n + n) → ℝ) → (Fin n → ℝ)) zk :=
        hp2_c.continuousAt
      filter_upwards [hp1_c'.tendsto.eventually (hsub_u.2 η hη),
        hp2_c'.tendsto.eventually (hsup_v.2 η hη)] with z hzu hzv
      have hdiff_x : splitFst z - splitFst zk = splitFst (z - zk) := rfl
      have hdiff_y : splitSnd z - splitSnd zk = splitSnd (z - zk) := rfl
      rw [hdiff_x] at hzu; rw [hdiff_y] at hzv
      have hp_eval : dotProduct pcomb (z - zk) =
          dotProduct (qk - α • (xk - yk)) (splitFst (z - zk)) +
          dotProduct (-rk' + α • (xk - yk)) (splitSnd (z - zk)) := by
        have h := dotProduct_joinPair (qk - α • (xk - yk)) (-rk' + α • (xk - yk))
          (splitFst (z - zk)) (splitSnd (z - zk))
        rwa [joinPair_split (z - zk)] at h
      have heu_split :
          euclSq (z - zk) = euclSq (splitFst (z - zk)) + euclSq (splitSnd (z - zk)) := by
        have h := dotProduct_joinPair (splitFst (z - zk)) (splitSnd (z - zk))
          (splitFst (z - zk)) (splitSnd (z - zk))
        rwa [joinPair_split (z - zk)] at h
      have heu_diff : euclSq (splitFst z - splitSnd z) =
          euclSq (xk - yk) + 2 * dotProduct (xk - yk) (splitFst (z - zk) - splitSnd (z - zk)) +
          euclSq (splitFst (z - zk) - splitSnd (z - zk)) := by
        have hsub : splitFst z - splitSnd z =
            (xk - yk) + (splitFst (z - zk) - splitSnd (z - zk)) := by
          funext i; change z (Fin.castAdd n i) - z (Fin.natAdd n i) =
            (zk (Fin.castAdd n i) - zk (Fin.natAdd n i)) +
            ((z (Fin.castAdd n i) - zk (Fin.castAdd n i)) -
              (z (Fin.natAdd n i) - zk (Fin.natAdd n i))); ring
        rw [hsub]
        simp only [euclSq, dotProduct, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hp_eval, hquad_comb (z - zk), heu_split]
      dsimp only [w]; rw [heu_diff]
      simp only [sub_dotProduct, add_dotProduct, neg_dotProduct, smul_dotProduct,
        dotProduct_sub, smul_eq_mul]
      linarith
    obtain ⟨hpk_eq, hord⟩ := jet2_order_of_mem hsup_w hsub_w_comb
    have hblk : (Matrix.fromBlocks ((α + δk) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
        (-(α • 1)) ((α + δk) • 1) - Matrix.fromBlocks Xk 0 0 (-Yk)).PosSemidef := by
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun s ↦ ?_⟩
      · refine Matrix.IsSymm.sub ?_ ?_
        · ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
        · ext (i | i) (j | j)
          · exact congrFun (congrFun hsup_u.1 i) j
          · simp [Matrix.transpose_apply]
          · simp [Matrix.transpose_apply]
          · exact congrArg Neg.neg (congrFun (congrFun hsub_v.1 i) j)
      · let d : Fin (n + n) → ℝ := fun k ↦ s (finSumFinEquiv.symm k)
        have h1 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hord).2 d
        have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hHk_ub).2 d
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
          Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] at h1 h2
        have hcomb : dotProduct d (Mcomb.mulVec d) ≤ δk * dotProduct d d := by linarith
        have hre1 : dotProduct d (Mcomb.mulVec d) = dotProduct s (blkSum.mulVec s) := by
          simp only [Mcomb, Matrix.reindex_apply, Matrix.submatrix_apply, dotProduct, mulVec]
          rw [← Equiv.sum_comp finSumFinEquiv]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [d, Equiv.symm_apply_apply]; congr 1
          rw [← Equiv.sum_comp finSumFinEquiv]
          refine Finset.sum_congr rfl fun b _ ↦ by simp
        have hre2 : dotProduct d d = dotProduct s s := by
          simp only [dotProduct]; rw [← Equiv.sum_comp finSumFinEquiv]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [d]
        rw [hre1, hre2] at hcomb
        simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub]
        have hblk_diff :
            dotProduct s ((Matrix.fromBlocks ((α + δk) • (1 : Matrix (Fin n) (Fin n) ℝ))
              (-(α • 1)) (-(α • 1)) ((α + δk) • 1)).mulVec s) -
            dotProduct s ((Matrix.fromBlocks Xk 0 0 (-Yk)).mulVec s) =
            δk * dotProduct s s - dotProduct s (blkSum.mulVec s) := by
          let a : Fin n → ℝ := fun i ↦ s (Sum.inl i)
          let b : Fin n → ℝ := fun i ↦ s (Sum.inr i)
          have hs_eq : s = Sum.elim a b := by funext i; cases i <;> rfl
          have hs_dot : dotProduct (Sum.elim a b) (Sum.elim a b) =
              dotProduct a a + dotProduct b b := by
            simp [dotProduct, Fintype.sum_sum_type]
          have hbeval : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ),
              dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
              dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
                dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S ↦ by
            simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
              Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
              Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
              mul_add, Finset.sum_add_distrib]; ring
          rw [hs_eq, hs_dot]; dsimp only [blkSum]
          rw [hbeval, hbeval, Matrix.sub_mulVec, dotProduct_sub, hbeval, hbeval]
          simp only [Matrix.smul_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec,
            dotProduct_smul, dotProduct_neg, dotProduct_zero, smul_eq_mul]
          ring
        linarith
    have hbeval_p : ∀ (P Q R S : Matrix (Fin n) (Fin n) ℝ) (a b : Fin n → ℝ),
        dotProduct (Sum.elim a b) ((Matrix.fromBlocks P Q R S).mulVec (Sum.elim a b)) =
        dotProduct a (P.mulVec a) + dotProduct a (Q.mulVec b) +
          dotProduct b (R.mulVec a) + dotProduct b (S.mulVec b) := fun P Q R S a b ↦ by
      simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, mulVec,
        Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        mul_add, Finset.sum_add_distrib]; ring
    have hXbd : ∀ d, |quadForm Xk d| ≤ B * euclSq d := fun d ↦ by
      rw [abs_le]
      have hlo := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXk_lb).2 d
      have hhi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim d 0)
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at hlo
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval_p, hbeval_p] at hhi
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec,
        dotProduct_smul, dotProduct_neg, dotProduct_zero, zero_dotProduct, smul_eq_mul,
        mul_zero, add_zero, neg_zero] at hhi
      have h1 : -c * euclSq d ≤ quadForm Xk d := by dsimp [euclSq, quadForm]; linarith
      have h2 : quadForm Xk d ≤ (α + δk) * euclSq d := by dsimp [quadForm, euclSq]; linarith
      constructor <;> nlinarith [le_max_left c (α + 1), le_max_right c (α + 1), euclSq_nonneg d]
    have hYbd : ∀ d, |quadForm Yk d| ≤ B * euclSq d := fun d ↦ by
      rw [abs_le]
      have hlo := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hZk_lb).2 d
      have hhi := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hblk).2 (Sum.elim 0 d)
      rw [star_trivial, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_add, dotProduct_smul, smul_eq_mul] at hlo
      rw [star_trivial, Matrix.sub_mulVec, dotProduct_sub, hbeval_p, hbeval_p] at hhi
      simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.zero_mulVec,
        dotProduct_smul, dotProduct_neg, dotProduct_zero, zero_dotProduct, smul_eq_mul,
        mul_zero, add_zero, zero_add, neg_zero] at hhi
      have h1 : quadForm Yk d ≤ c * euclSq d := by
        dsimp [Yk, quadForm, euclSq]; rw [Matrix.neg_mulVec, dotProduct_neg]; linarith
      have h2 : -(α + δk) * euclSq d ≤ quadForm Yk d := by dsimp [quadForm, euclSq]; linarith
      constructor <;> nlinarith [le_max_left c (α + 1), le_max_right c (α + 1), euclSq_nonneg d]
    have hp1 : ‖qk - α • (xk - yk)‖ < δk := by
      have hle : ‖qk - α • (xk - yk)‖ ≤ ‖pk‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        have h := congrFun hpk_eq (Fin.castAdd n i)
        simp only [pcomb, joinPair, Fin.addCases_left] at h
        rw [← h]; exact norm_le_pi_norm pk (Fin.castAdd n i)
      exact hle.trans_lt hpk_n
    have hp2 : ‖rk' - α • (xk - yk)‖ < δk := by
      have hle : ‖rk' - α • (xk - yk)‖ ≤ ‖pk‖ := by
        refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ ?_
        have h := congrFun hpk_eq (Fin.natAdd n i)
        have hval : pk (Fin.natAdd n i) = -(rk' i - α * (xk i - yk i)) := by
          rw [h]; dsimp only [pcomb, joinPair]; rw [Fin.addCases_right]
          change -rk' i + α * (xk i - yk i) = -(rk' i - α * (xk i - yk i)); ring
        have hni : ‖(rk' - α • (xk - yk)) i‖ = ‖pk (Fin.natAdd n i)‖ := by
          rw [hval, norm_neg]; change |rk' i - α * (xk i - yk i)| = |rk' i - α * (xk i - yk i)|
          rfl
        rw [hni]; exact norm_le_pi_norm pk (Fin.natAdd n i)
      exact hle.trans_lt hpk_n
    exact ⟨xk, yk, qk, rk', Xk, Yk, hdx_lt, hdy_lt, hp1, hp2, hsup_u, hsub_v, hXbd, hYbd, hblk⟩
  choose xs ys qs rs Xs Ys hdx hdy hq_n hr_n hXu hYv hXbd hYbd hblk using hstep
  let SX : Set (Fin n → Fin n → ℝ) :=
    Set.pi univ fun _ ↦ Set.pi univ fun _ ↦ Set.Icc (-(2 * B)) (2 * B)
  have hcomp : IsCompact (SX ×ˢ SX) :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem : ∀ k, ((fun i j ↦ Xs k i j), (fun i j ↦ Ys k i j)) ∈ SX ×ˢ SX := fun k ↦
    ⟨fun i _ j _ ↦ mat_entry_bd hB (hXu k).1 (hXbd k) i j,
     fun i _ j _ ↦ mat_entry_bd hB (hYv k).1 (hYbd k) i j⟩
  obtain ⟨⟨Xm, Ym⟩, _, φ, hφ_mono, hφ_lim⟩ := hcomp.tendsto_subseq hmem
  set X : Matrix (Fin n) (Fin n) ℝ := Matrix.of Xm
  set Y : Matrix (Fin n) (Fin n) ℝ := Matrix.of Ym
  have hX_lim : Tendsto (fun j ↦ Xs (φ j)) atTop (𝓝 X) := (continuous_fst.tendsto _).comp hφ_lim
  have hY_lim : Tendsto (fun j ↦ Ys (φ j)) atTop (𝓝 Y) := (continuous_snd.tendsto _).comp hφ_lim
  have hx_lim : Tendsto xs atTop (𝓝 x₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hdx k).trans <| (min_le_right _ _).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    linarith [(div_lt_iff₀ hε).mp (hN.trans_le hk')]
  have hy_lim : Tendsto ys atTop (𝓝 y₀) := Metric.tendsto_atTop.mpr fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
    refine ⟨N, fun k hk ↦ (hdy k).trans <| (min_le_right _ _).trans_lt ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have hk' : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast hk.trans (Nat.le_succ k)
    linarith [(div_lt_iff₀ hε).mp (hN.trans_le hk')]
  have hx_sub := hx_lim.comp hφ_mono.tendsto_atTop
  have hy_sub := hy_lim.comp hφ_mono.tendsto_atTop
  have hδ_lim : Tendsto (fun j ↦ (1 : ℝ) / ((φ j : ℝ) + 1)) atTop (𝓝 0) :=
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
  have hq_lim : Tendsto (fun j ↦ qs (φ j)) atTop (𝓝 (α • (x₀ - y₀))) := by
    have hdiff_lim : Tendsto (fun j ↦ qs (φ j) - α • (xs (φ j) - ys (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ (hq_n (φ j)).le) hδ_lim
    have hα_lim : Tendsto (fun j ↦ α • (xs (φ j) - ys (φ j))) atTop (𝓝 (α • (x₀ - y₀))) :=
      (hx_sub.sub hy_sub).const_smul α
    simpa using hdiff_lim.add hα_lim
  have hr_lim : Tendsto (fun j ↦ rs (φ j)) atTop (𝓝 (α • (x₀ - y₀))) := by
    have hdiff_lim : Tendsto (fun j ↦ rs (φ j) - α • (xs (φ j) - ys (φ j))) atTop (𝓝 0) :=
      squeeze_zero_norm (fun j ↦ (hr_n (φ j)).le) hδ_lim
    have hα_lim : Tendsto (fun j ↦ α • (xs (φ j) - ys (φ j))) atTop (𝓝 (α • (x₀ - y₀))) :=
      (hx_sub.sub hy_sub).const_smul α
    simpa using hdiff_lim.add hα_lim
  have hX_symm : X.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hX_lim (Filter.Eventually.of_forall fun j ↦ (hXu (φ j)).1)
  have hY_symm : Y.IsSymm :=
    (isClosed_eq continuous_id.matrix_transpose continuous_id).mem_of_tendsto
      hY_lim (Filter.Eventually.of_forall fun j ↦ (hYv (φ j)).1)
  have hblk_exact : (Matrix.fromBlocks (α • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
      (-(α • 1)) (α • 1) - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef := by
    refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, fun s ↦ ?_⟩
    · refine Matrix.IsSymm.sub ?_ ?_
      · ext (i | i) (j | j) <;> simp [Matrix.transpose_apply, Matrix.one_apply, eq_comm]
      · ext (i | i) (j | j)
        · exact congrFun (congrFun hX_symm i) j
        · simp [Matrix.transpose_apply]
        · simp [Matrix.transpose_apply]
        · exact congrArg Neg.neg (congrFun (congrFun hY_symm i) j)
    · have hcont_q : Continuous
          fun q : (Matrix (Fin n) (Fin n) ℝ × Matrix (Fin n) (Fin n) ℝ) × ℝ ↦
          star s ⬝ᵥ (Matrix.fromBlocks ((α + q.2) • (1 : Matrix (Fin n) (Fin n) ℝ)) (-(α • 1))
            (-(α • 1)) ((α + q.2) • 1) - Matrix.fromBlocks q.1.1 0 0 (-q.1.2)).mulVec s := by
        simp only [dotProduct, mulVec]; fun_prop
      have hlim :=
        hcont_q.continuousAt.tendsto.comp ((hX_lim.prodMk_nhds hY_lim).prodMk_nhds hδ_lim)
      simpa [add_zero] using ge_of_tendsto hlim
        (Filter.Eventually.of_forall fun j ↦
          (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hblk (φ j))).2 s)
  exact ⟨X, Y,
    ⟨xs ∘ φ, qs ∘ φ, Xs ∘ φ, fun j ↦ hXu (φ j), hx_sub,
      hu_cont.continuousAt.tendsto.comp hx_sub, hq_lim, hX_lim⟩,
    ⟨ys ∘ φ, rs ∘ φ, Ys ∘ φ, fun j ↦ hYv (φ j), hy_sub,
      hv_cont.continuousAt.tendsto.comp hy_sub, hr_lim, hY_lim⟩,
    hblk_exact, crandall_ishii_block_imp_le hX_symm hY_symm hblk_exact⟩

end GeneralJensenAndCrandallIshii

end OptimizationDynamics.PDE.Viscosity
