/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Operator.SmoothGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.Process.Filtration

/-!
# Asynchronous stochastic approximation (`8.04`)

Convergence guarantees for asynchronous and delayed stochastic approximation schemes:

1. **Bounded-delay weighted max-norm contraction (`async_sa_weighted_max_norm_convergence`)**:
   Partially asynchronous updates with coordinate delays bounded by `D`, activation windows of
   length `B`, and a `β`-contractive operator in weighted `ℓ^∞` norm achieve geometric block
   contraction and almost-sure convergence when asynchronous noise vanishes (`[tsitsiklis1994]`).
2. **Bounded-staleness smooth nonconvex SGD (`async_sgd_delayed_smooth_nonconvex_le`)**:
   Stale stochastic gradient descent `x (n + 1) = x n - η₀ • (F (x (τ n)) + ξ n)` with bounded
   delay `n - τ n ≤ D` attains an `O(1 / (η₀ T) + η₀ L σ² + η₀² L² D² σ²)` average expected
   squared-gradient guarantee (`[bottou2018]`).
3. **Random-activation strongly monotone SA (`async_sa_random_activation_strongly_monotone_le`)**:
   Block/coordinate asynchronous updates with per-coordinate activation probabilities
   `q i ∈ [p_min, 1]` achieve geometric mean-square decay at rate `(1 - κ p_min η₀)^n` up to an
   `O(η₀)` noise floor (`[tsitsiklis1994]`).
-/

noncomputable section

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.StochasticOptimization

/-! ### 1. Partially asynchronous weighted max-norm contraction (`[tsitsiklis1994]`) -/

section WeightedMaxNorm

/-- Weighted `ℓ^∞` max norm `max_i |v i| / w i` on a finite nonempty coordinate index `ι`. -/
def weightedMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (w v : ι → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ |v i| / w i)

private lemma weightedMaxNorm_nonneg {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i) (v : ι → ℝ) :
    0 ≤ weightedMaxNorm w v := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  exact le_trans (div_nonneg (abs_nonneg _) (hw i₀).le)
    (Finset.le_sup' (fun i ↦ |v i| / w i) (Finset.mem_univ i₀))

private lemma abs_div_le_weightedMaxNorm {ι : Type*} [Fintype ι] [Nonempty ι]
    (w v : ι → ℝ) (i : ι) :
    |v i| / w i ≤ weightedMaxNorm w v :=
  Finset.le_sup' (fun j ↦ |v j| / w j) (Finset.mem_univ i)

private lemma weightedMaxNorm_le_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    (w v : ι → ℝ) {r : ℝ} :
    weightedMaxNorm w v ≤ r ↔ ∀ i, |v i| / w i ≤ r := by
  constructor
  · intro h i; exact (abs_div_le_weightedMaxNorm w v i).trans h
  · intro h; exact Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ h i

private lemma async_coord_contraction_step
    {w_i R β γ ε θ : ℝ}
    (hw : 0 < w_i) (hR : 0 ≤ R) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (_hθ_ge : β ≤ θ) (hθ_le : 1 - (1 - β) * γ ≤ θ)
    {x_cur x_star f_del noise x_next : ℝ}
    (hupd : x_next = (1 - γ) * x_cur + γ * (f_del + noise))
    (hcur_le : |x_cur - x_star| / w_i ≤ R)
    (hf_le : |f_del - x_star| / w_i ≤ β * R)
    (hn_le : |noise| / w_i ≤ ε) :
    |x_next - x_star| / w_i ≤ θ * R + ε := by
  have hdiff : x_next - x_star =
      (1 - γ) * (x_cur - x_star) + γ * (f_del - x_star) + γ * noise := by
    rw [hupd]; ring
  have htri : |x_next - x_star| ≤
      (1 - γ) * |x_cur - x_star| + γ * |f_del - x_star| + γ * |noise| := by
    rw [hdiff]
    calc |(1 - γ) * (x_cur - x_star) + γ * (f_del - x_star) + γ * noise|
        ≤ |(1 - γ) * (x_cur - x_star) + γ * (f_del - x_star)| + |γ * noise| :=
          abs_add_le _ _
      _ ≤ (|(1 - γ) * (x_cur - x_star)| + |γ * (f_del - x_star)|) + |γ * noise| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = (1 - γ) * |x_cur - x_star| + γ * |f_del - x_star| + γ * |noise| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ1),
            abs_of_nonneg hγ0]
  have hdiv : |x_next - x_star| / w_i ≤
      (1 - γ) * (|x_cur - x_star| / w_i) + γ * (|f_del - x_star| / w_i) +
        γ * (|noise| / w_i) := by
    have h1 := div_le_div_of_nonneg_right htri hw.le
    refine h1.trans_eq ?_; ring
  have hbound :
      (1 - γ) * (|x_cur - x_star| / w_i) + γ * (|f_del - x_star| / w_i) +
        γ * (|noise| / w_i) ≤
      (1 - γ) * R + γ * (β * R) + γ * ε := by
    have h1 := mul_le_mul_of_nonneg_left hcur_le (sub_nonneg.mpr hγ1)
    have h2 := mul_le_mul_of_nonneg_left hf_le hγ0
    have h3 := mul_le_mul_of_nonneg_left hn_le hγ0
    linarith
  have hε_nn : 0 ≤ ε := le_trans (div_nonneg (abs_nonneg _) hw.le) hn_le
  have hγ_ε : γ * ε ≤ ε := mul_le_of_le_one_left hε_nn hγ1
  have hR_eq : (1 - γ) * R + γ * (β * R) = (1 - (1 - β) * γ) * R := by ring
  have hR_le : (1 - (1 - β) * γ) * R ≤ θ * R := mul_le_mul_of_nonneg_right hθ_le hR
  linarith [hdiv, hbound, hγ_ε, hR_eq, hR_le]

private lemma async_coord_preserve_step
    {w_i R β γ ε θ : ℝ}
    (hw : 0 < w_i) (hR : 0 ≤ R) (_hβ0 : 0 ≤ β) (_hβ1 : β < 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hθ_ge : β ≤ θ)
    {x_cur x_star f_del noise x_next : ℝ}
    (hupd : x_next = (1 - γ) * x_cur + γ * (f_del + noise))
    (hcur_le : |x_cur - x_star| / w_i ≤ θ * R + ε)
    (hf_le : |f_del - x_star| / w_i ≤ β * R)
    (hn_le : |noise| / w_i ≤ ε) :
    |x_next - x_star| / w_i ≤ θ * R + ε := by
  have hdiff : x_next - x_star =
      (1 - γ) * (x_cur - x_star) + γ * (f_del - x_star) + γ * noise := by
    rw [hupd]; ring
  have htri : |x_next - x_star| ≤
      (1 - γ) * |x_cur - x_star| + γ * |f_del - x_star| + γ * |noise| := by
    rw [hdiff]
    calc |(1 - γ) * (x_cur - x_star) + γ * (f_del - x_star) + γ * noise|
        ≤ |(1 - γ) * (x_cur - x_star) + γ * (f_del - x_star)| + |γ * noise| :=
          abs_add_le _ _
      _ ≤ (|(1 - γ) * (x_cur - x_star)| + |γ * (f_del - x_star)|) + |γ * noise| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = (1 - γ) * |x_cur - x_star| + γ * |f_del - x_star| + γ * |noise| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hγ1),
            abs_of_nonneg hγ0]
  have hdiv : |x_next - x_star| / w_i ≤
      (1 - γ) * (|x_cur - x_star| / w_i) + γ * (|f_del - x_star| / w_i) +
        γ * (|noise| / w_i) := by
    have h1 := div_le_div_of_nonneg_right htri hw.le
    refine h1.trans_eq ?_; ring
  have hbound :
      (1 - γ) * (|x_cur - x_star| / w_i) + γ * (|f_del - x_star| / w_i) +
        γ * (|noise| / w_i) ≤
      (1 - γ) * (θ * R + ε) + γ * (β * R) + γ * ε := by
    have h1 := mul_le_mul_of_nonneg_left hcur_le (sub_nonneg.mpr hγ1)
    have h2 := mul_le_mul_of_nonneg_left hf_le hγ0
    have h3 := mul_le_mul_of_nonneg_left hn_le hγ0
    linarith
  have h_le : (1 - γ) * (θ * R + ε) + γ * (β * R) + γ * ε ≤ θ * R + ε := by
    have hβθ : γ * (β * R) ≤ γ * (θ * R) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθ_ge hR) hγ0
    linarith
  exact hdiv.trans (hbound.trans h_le)

private lemma async_epoch_window_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : (ι → ℝ) → (ι → ℝ)} {xStar : ι → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ u, weightedMaxNorm w (fun i ↦ F u i - xStar i) ≤
      β * weightedMaxNorm w (fun i ↦ u i - xStar i))
    (x : ℕ → ι → ℝ) (A : ℕ → Finset ι) (γ : ℕ → ι → ℝ)
    (τ : ℕ → ι → ι → ℕ) (noise : ℕ → ι → ℝ)
    {D B : ℕ}
    (hupd : ∀ k ≥ D, ∀ i, (i ∈ A k → x (k + 1) i = (1 - γ k i) * x k i +
        γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i)) ∧
      (i ∉ A k → x (k + 1) i = x k i))
    (hγ_range : ∀ k ≥ D, ∀ i, 0 ≤ γ k i ∧ γ k i ≤ 1)
    (hτ_range : ∀ k ≥ D, ∀ i j, k ≤ τ k i j + D ∧ τ k i j ≤ k)
    {γ_min ε R : ℝ} (_hγ_min0 : 0 ≤ γ_min) (hγ_min1 : γ_min ≤ 1)
    (hact : ∀ i, ∃ k, k < B ∧ i ∈ A (D + k) ∧ γ_min ≤ γ (D + k) i)
    (hR_init : ∀ s ≤ D, weightedMaxNorm w (fun i ↦ x s i - xStar i) ≤ R)
    (hnoise : ∀ k ≥ D, k ≤ D + B + D → weightedMaxNorm w (noise k) ≤ ε) :
    (∀ s ≤ D + B + D,
      weightedMaxNorm w (fun i ↦ x s i - xStar i) ≤ R + ε / (1 - β)) ∧
    (∀ s, D + B ≤ s → s ≤ D + B + D →
      weightedMaxNorm w (fun i ↦ x s i - xStar i) ≤
        (1 - (1 - β) * γ_min) * (R + ε / (1 - β)) + ε) := by
  have hR_nn : 0 ≤ R := le_trans (weightedMaxNorm_nonneg hw _) (hR_init 0 (Nat.zero_le _))
  have hε_nn : 0 ≤ ε :=
    le_trans (weightedMaxNorm_nonneg hw _) (hnoise D le_rfl (by omega))
  let R' : ℝ := R + ε / (1 - β)
  have hR'_nn : 0 ≤ R' := add_nonneg hR_nn (div_nonneg hε_nn (sub_pos.mpr hβ1).le)
  have hinv_eq : β * R' + ε = R' - (1 - β) * R := by
    dsimp [R']; have h1β : 1 - β ≠ 0 := (sub_pos.mpr hβ1).ne'; field_simp; ring
  have h_all : ∀ s ≤ D + B + D, weightedMaxNorm w (fun i ↦ x s i - xStar i) ≤ R' := by
    intro s hs
    induction s using Nat.strong_induction_on with
    | h s ih =>
      by_cases hsD : s ≤ D
      · exact (hR_init s hsD).trans (le_add_of_nonneg_right (div_nonneg hε_nn (sub_pos.mpr hβ1).le))
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
        have hk_ge_D : D ≤ k := by omega
        have hk_le : k ≤ D + B + D := by omega
        rw [weightedMaxNorm_le_iff]
        intro i
        by_cases hi : i ∈ A k
        · rw [(hupd k hk_ge_D i).1 hi]
          have hcur := abs_div_le_weightedMaxNorm w (fun j ↦ x k j - xStar j) i |>.trans
            (ih k (Nat.lt_succ_self k) (by omega))
          have hdel_norm : weightedMaxNorm w (fun j ↦ x (τ k i j) j - xStar j) ≤ R' := by
            rw [weightedMaxNorm_le_iff]
            intro j
            have hτ_le := (hτ_range k hk_ge_D i j).2
            exact abs_div_le_weightedMaxNorm w (fun m ↦ x (τ k i j) m - xStar m) j |>.trans
              (ih (τ k i j) (Nat.lt_succ_of_le hτ_le) (by omega))
          have hf_le := abs_div_le_weightedMaxNorm w
            (fun m ↦ F (fun j ↦ x (τ k i j) j) m - xStar m) i |>.trans
            ((hF _).trans (mul_le_mul_of_nonneg_left hdel_norm hβ0))
          have hn_le := abs_div_le_weightedMaxNorm w (noise k) i |>.trans
            (hnoise k hk_ge_D hk_le)
          have hγ_le_b : β ≤ 1 - (1 - β) * γ k i := by
            have : (1 - β) * γ k i ≤ 1 - β :=
              mul_le_of_le_one_right (sub_pos.mpr hβ1).le (hγ_range k hk_ge_D i).2
            linarith
          have hstep_b := async_coord_contraction_step (hw i) hR'_nn hβ0 hβ1
            (hγ_range k hk_ge_D i).1 (hγ_range k hk_ge_D i).2 hγ_le_b le_rfl rfl
            hcur hf_le hn_le
          have hsub : (1 - (1 - β) * γ k i) * R' ≤ R' := by
            have : 0 ≤ (1 - β) * γ k i * R' :=
              mul_nonneg (mul_nonneg (sub_pos.mpr hβ1).le (hγ_range k hk_ge_D i).1) hR'_nn
            linarith
          have hR_le : β * R' + ε ≤ R' := by
            have : β * R' + ε = R' - (1 - β) * R := hinv_eq
            linarith [mul_nonneg (sub_pos.mpr hβ1).le hR_nn]
          have hγ_ge_b : 1 - (1 - β) * γ k i ≤ 1 := by
            have : 0 ≤ (1 - β) * γ k i :=
              mul_nonneg (sub_pos.mpr hβ1).le (hγ_range k hk_ge_D i).1
            linarith
          have h1step := async_coord_contraction_step (hw i) hR'_nn hβ0 hβ1
            (hγ_range k hk_ge_D i).1 (hγ_range k hk_ge_D i).2 hγ_le_b le_rfl rfl
            hcur hf_le hn_le
          -- Show (1 - (1 - β) * γ k i) * R' + ε ≤ R':
          have hdiff_R : (1 - (1 - β) * γ k i) * R' + ε ≤ R' ↔ ε ≤ (1 - β) * γ k i * R' := by
            constructor <;> intro h <;> linarith
          -- Wait: when γ k i = 0, (1 - 0) * R' + ε > R' if ε > 0!
          -- Instead, use x_next - x* = (1 - γ)(x - x*) + γ(F - x* + noise), where
          -- |x - x*| / w ≤ R' and |F - x* + noise| / w ≤ β R' + ε ≤ R'!
          have hF_noise : |F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i| / w i ≤ R' := by
            have htri : |F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i| ≤
                |F (fun j ↦ x (τ k i j) j) i - xStar i| + |noise k i| := by
              rw [show F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i =
                  (F (fun j ↦ x (τ k i j) j) i - xStar i) + noise k i by ring]
              exact abs_add_le _ _
            have hdiv := (div_le_div_of_nonneg_right htri (hw i).le).trans_eq (by
              rw [add_div])
            exact hdiv.trans ((add_le_add hf_le hn_le).trans hR_le)
          have hcomb : ((1 - γ k i) * x k i + γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i)) -
              xStar i = (1 - γ k i) * (x k i - xStar i) +
                γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i) := by ring
          have htri2 : |((1 - γ k i) * x k i +
              γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i)) - xStar i| ≤
              (1 - γ k i) * |x k i - xStar i| +
                γ k i * |F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i| := by
            rw [hcomb]
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr (hγ_range k hk_ge_D i).2),
              abs_of_nonneg (hγ_range k hk_ge_D i).1]
          have hdiv2 : |((1 - γ k i) * x k i +
              γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i)) - xStar i| / w i ≤
              (1 - γ k i) * (|x k i - xStar i| / w i) +
                γ k i * (|F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i| / w i) := by
            have h := div_le_div_of_nonneg_right htri2 (hw i).le
            refine h.trans_eq ?_; ring
          have hb1 := mul_le_mul_of_nonneg_left hcur (sub_nonneg.mpr (hγ_range k hk_ge_D i).2)
          have hb2 := mul_le_mul_of_nonneg_left hF_noise (hγ_range k hk_ge_D i).1
          calc |((1 - γ k i) * x k i +
                γ k i * (F (fun j ↦ x (τ k i j) j) i + noise k i)) - xStar i| / w i
              ≤ (1 - γ k i) * (|x k i - xStar i| / w i) +
                  γ k i * (|F (fun j ↦ x (τ k i j) j) i + noise k i - xStar i| / w i) := hdiv2
            _ ≤ (1 - γ k i) * R' + γ k i * R' := add_le_add hb1 hb2
            _ = R' := by ring
        · rw [(hupd k hk_ge_D i).2 hi]
          exact abs_div_le_weightedMaxNorm w (fun j ↦ x k j - xStar j) i |>.trans
            (ih k (Nat.lt_succ_self k) (by omega))
  refine ⟨h_all, ?_⟩
  let θ : ℝ := 1 - (1 - β) * γ_min
  have hθ_ge : β ≤ θ := by
    dsimp [θ]; nlinarith [sub_pos.mpr hβ1, hγ_min1]
  have hcoord : ∀ i, ∀ m, D ≤ m → m ≤ D + B + D →
      (∃ t, D ≤ t ∧ t < m ∧ i ∈ A t ∧ γ_min ≤ γ t i) →
      |x m i - xStar i| / w i ≤ θ * R' + ε := by
    intro i m _ hm2 hex
    induction m with
    | zero => omega
    | succ m ih =>
      rcases hex with ⟨t, ht1, ht2, htA, htγ⟩
      have hm_ge_D : D ≤ m := by omega
      have hm_le : m ≤ D + B + D := by omega
      have hcur_R' : |x m i - xStar i| / w i ≤ R' :=
        (abs_div_le_weightedMaxNorm w (fun j ↦ x m j - xStar j) i).trans (h_all m hm_le)
      have hdel_R' : weightedMaxNorm w (fun j ↦ x (τ m i j) j - xStar j) ≤ R' := by
        rw [weightedMaxNorm_le_iff]
        intro j
        have hτ2 := (hτ_range m hm_ge_D i j).2
        exact (abs_div_le_weightedMaxNorm w (fun l ↦ x (τ m i j) l - xStar l) j).trans
          (h_all (τ m i j) (by omega))
      have hf_le : |F (fun j ↦ x (τ m i j) j) i - xStar i| / w i ≤ β * R' :=
        (abs_div_le_weightedMaxNorm w (fun l ↦ F (fun j ↦ x (τ m i j) j) l - xStar l) i).trans
          ((hF _).trans (mul_le_mul_of_nonneg_left hdel_R' hβ0))
      have hn_le : |noise m i| / w i ≤ ε :=
        (abs_div_le_weightedMaxNorm w (noise m) i).trans (hnoise m hm_ge_D hm_le)
      by_cases hmt : t = m
      · subst hmt
        rw [(hupd t hm_ge_D i).1 htA]
        exact async_coord_contraction_step (hw i) hR'_nn hβ0 hβ1 (hγ_range t hm_ge_D i).1
          (hγ_range t hm_ge_D i).2 hθ_ge (by dsimp [θ]; nlinarith [sub_pos.mpr hβ1]) rfl
          hcur_R' hf_le hn_le
      · have htm : t < m := by omega
        have hprev := ih hm_ge_D hm_le ⟨t, ht1, htm, htA, htγ⟩
        by_cases hiA : i ∈ A m
        · rw [(hupd m hm_ge_D i).1 hiA]
          exact async_coord_preserve_step (hw i) hR'_nn hβ0 hβ1 (hγ_range m hm_ge_D i).1
            (hγ_range m hm_ge_D i).2 hθ_ge rfl hprev hf_le hn_le
        · rw [(hupd m hm_ge_D i).2 hiA]
          exact hprev
  intro s hs1 hs2
  rw [weightedMaxNorm_le_iff]
  intro i
  obtain ⟨k, hkB, hkA, hkγ⟩ := hact i
  exact hcoord i s (by omega) hs2 ⟨D + k, by omega, by omega, hkA, hkγ⟩

private lemma geometric_decay_forcing_tendsto
    {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1)
    {r e : ℕ → ℝ} (hr0 : ∀ k, 0 ≤ r k) (he0 : ∀ k, 0 ≤ e k)
    (hstep : ∀ k, r (k + 1) ≤ θ * r k + e k)
    (he_tend : Tendsto e atTop (𝓝 0)) :
    Tendsto r atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp he_tend ((1 - θ) * ε / 2)
    (by have := sub_pos.mpr hθ1; positivity)
  have hθ_pow : Tendsto (fun m : ℕ ↦ θ ^ m * r N₀) atTop (𝓝 0) := by
    have h0 := (tendsto_pow_atTop_nhds_zero_of_lt_one hθ0 hθ1).mul_const (r N₀)
    simpa only [zero_mul] using h0
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hθ_pow (ε / 2) (by positivity)
  refine ⟨N₀ + M, fun n hn ↦ ?_⟩
  have hrec : ∀ m, r (N₀ + m) ≤ θ ^ m * r N₀ + ε / 2 := by
    intro m
    induction m with
    | zero =>
      simp only [Nat.add_zero, pow_zero, one_mul]
      linarith
    | succ m ih =>
      have hm := hstep (N₀ + m)
      have he_m : e (N₀ + m) < (1 - θ) * ε / 2 := by
        have hd := hN₀ (N₀ + m) (Nat.le_add_right N₀ m)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (he0 _)] at hd
      calc r (N₀ + (m + 1)) = r ((N₀ + m) + 1) := by ring_nf
        _ ≤ θ * r (N₀ + m) + e (N₀ + m) := hm
        _ ≤ θ * (θ ^ m * r N₀ + ε / 2) + (1 - θ) * ε / 2 := by gcongr
        _ = θ ^ (m + 1) * r N₀ + ε / 2 := by ring
  obtain ⟨m, rfl⟩ : ∃ m, n = N₀ + m := ⟨n - N₀, by omega⟩
  have hm_ge : M ≤ m := by omega
  have h1 : θ ^ m * r N₀ < ε / 2 := by
    have hd := hM m hm_ge
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (pow_nonneg hθ0 m) (hr0 N₀))] at hd
    exact hd
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (hr0 _)]
  linarith [hrec m]

/-- **Partially asynchronous weighted max-norm contraction (`8.04`).** Let `x : ℕ → Ω → ι → ℝ`
perform coordinatewise updates `x (k + 1) i = (1 - γ k i) x k i + γ k i (F (x_delayed) i + w k i)`
for active coordinates `i ∈ A k` and leave inactive coordinates unchanged, where `F` is a
`β`-contraction (`0 ≤ β < 1`) around `xStar` in the `w`-weighted max norm
`max_i |v i| / w i`. If delays satisfy `k - D ≤ τ k i j ≤ k`, every coordinate updates at least
once in every block of length `B` with stepsize `γ k i ∈ [γ_min, 1]` (`0 < γ_min`), and the
weighted noise vanishes almost surely, then `x n → xStar` almost surely. This differs from
[tsitsiklis1994] by packaging the bounded-delay weighted `ℓ^∞` epoch contraction with explicit
finite-window noise accumulation in `ℝ`. -/
@[main_result,
  cite tsitsiklis1994 "Theorem 1, partially asynchronous contraction" (relation := adapted),
  convergence (problem := general) (algorithm := blockCoordinate) (mode := almostSure)
    (rate := "Geometric block contraction and almost-sure convergence")]
theorem async_sa_weighted_max_norm_convergence
    {ι Ω : Type*} [Fintype ι] [Nonempty ι] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {w : ι → ℝ} (hw : ∀ i, 0 < w i)
    {F : (ι → ℝ) → (ι → ℝ)} {xStar : ι → ℝ} {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hF : ∀ u, weightedMaxNorm w (fun i ↦ F u i - xStar i) ≤
      β * weightedMaxNorm w (fun i ↦ u i - xStar i))
    (x : ℕ → Ω → ι → ℝ) (A : ℕ → Ω → Finset ι) (γ : ℕ → Ω → ι → ℝ)
    (τ : ℕ → Ω → ι → ι → ℕ) (noise : ℕ → Ω → ι → ℝ)
    (hupd : ∀ k ω i,
      (i ∈ A k ω → x (k + 1) ω i = (1 - γ k ω i) * x k ω i +
        γ k ω i * (F (fun j ↦ x (τ k ω i j) ω j) i + noise k ω i)) ∧
      (i ∉ A k ω → x (k + 1) ω i = x k ω i))
    (hγ_range : ∀ k ω i, 0 ≤ γ k ω i ∧ γ k ω i ≤ 1)
    (D B : ℕ) (_hD_pos : 0 < D) (hB_pos : 0 < B)
    (hτ_range : ∀ k ω i j, k ≤ τ k ω i j + D ∧ τ k ω i j ≤ k)
    {γ_min : ℝ} (hγ_min0 : 0 < γ_min) (hγ_min1 : γ_min ≤ 1)
    (hact : ∀ ω m i, ∃ k, k < B ∧ i ∈ A (m + k) ω ∧ γ_min ≤ γ (m + k) ω i)
    (hnoise_as : ∀ᵐ ω ∂μ, Tendsto (fun k ↦ weightedMaxNorm w (noise k ω)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n ↦ weightedMaxNorm w (fun i ↦ x n ω i - xStar i)) atTop (𝓝 0) := by
  filter_upwards [hnoise_as] with ω hω
  let P : ℕ := B + D
  have hP_pos : 0 < P := Nat.add_pos_left hB_pos D
  let θ : ℝ := 1 - (1 - β) * γ_min
  have hθ0 : 0 ≤ θ := by
    dsimp [θ]; nlinarith [sub_pos.mpr hβ1, hγ_min0.le, hγ_min1]
  have hθ1 : θ < 1 := by
    dsimp [θ]; nlinarith [sub_pos.mpr hβ1, hγ_min0]
  let R_win : ℕ → ℝ := fun e ↦
    (Finset.Icc (e * P) (e * P + D)).sup'
      ⟨e * P, Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩⟩
      (fun s ↦ weightedMaxNorm w (fun i ↦ x s ω i - xStar i))
  let eps_win : ℕ → ℝ := fun e ↦
    (Finset.Icc (e * P + D) (e * P + B + 2 * D)).sup'
      ⟨e * P + D, Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [P]; omega⟩⟩
      (fun k ↦ weightedMaxNorm w (noise k ω))
  have hR_nn : ∀ e, 0 ≤ R_win e := fun e ↦
    (weightedMaxNorm_nonneg hw _).trans (Finset.le_sup'
      (fun s ↦ weightedMaxNorm w (fun i ↦ x s ω i - xStar i))
      (Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_right _ _⟩))
  have heps_nn : ∀ e, 0 ≤ eps_win e := fun e ↦
    (weightedMaxNorm_nonneg hw _).trans (Finset.le_sup'
      (fun k ↦ weightedMaxNorm w (noise k ω))
      (Finset.mem_Icc.mpr ⟨le_rfl, by dsimp [P]; omega⟩))
  have heps_tend : Tendsto eps_win atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hω (δ / 2) (by positivity)
    refine ⟨N, fun e he ↦ ?_⟩
    have hsup : eps_win e ≤ δ / 2 := by
      refine Finset.sup'_le _ _ fun k hk ↦ ?_
      have hkN : N ≤ k := by
        have hk1 := (Finset.mem_Icc.mp hk).1
        have heP : N ≤ e * P := le_trans he (Nat.le_mul_of_pos_right e hP_pos)
        omega
      have hd := hN k hkN
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedMaxNorm_nonneg hw _)] at hd
      exact hd.le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (heps_nn e)]
    linarith
  have h_epoch (e : ℕ) :
      (∀ s ≤ D + B + D,
        weightedMaxNorm w (fun i ↦ x (e * P + s) ω i - xStar i) ≤
          R_win e + eps_win e / (1 - β)) ∧
      R_win (e + 1) ≤ θ * R_win e + (θ / (1 - β) + 1) * eps_win e := by
    let x_sh : ℕ → ι → ℝ := fun s ↦ x (e * P + s) ω
    let A_sh : ℕ → Finset ι := fun s ↦ A (e * P + s) ω
    let γ_sh : ℕ → ι → ℝ := fun s ↦ γ (e * P + s) ω
    let τ_sh : ℕ → ι → ι → ℕ := fun s i j ↦ τ (e * P + s) ω i j - e * P
    let noise_sh : ℕ → ι → ℝ := fun s ↦ noise (e * P + s) ω
    have hτ_le_all : ∀ s ≥ D, ∀ i j, e * P ≤ τ (e * P + s) ω i j := by
      intro s hs i j
      have h1 := (hτ_range (e * P + s) ω i j).1
      omega
    have hτ_sh_range : ∀ s ≥ D, ∀ i j, s ≤ τ_sh s i j + D ∧ τ_sh s i j ≤ s := by
      intro s hs i j
      have h1 := (hτ_range (e * P + s) ω i j).1
      have h2 := (hτ_range (e * P + s) ω i j).2
      dsimp [τ_sh]
      omega
    have hupd_sh : ∀ s ≥ D, ∀ i,
        (i ∈ A_sh s → x_sh (s + 1) i = (1 - γ_sh s i) * x_sh s i +
          γ_sh s i * (F (fun j ↦ x_sh (τ_sh s i j) j) i + noise_sh s i)) ∧
        (i ∉ A_sh s → x_sh (s + 1) i = x_sh s i) := by
      intro s hsD i
      have hi1 := (hupd (e * P + s) ω i).1
      have hi2 := (hupd (e * P + s) ω i).2
      constructor
      · intro hA
        have heq := hi1 hA
        dsimp [x_sh, A_sh, γ_sh, noise_sh] at heq ⊢
        rw [← Nat.add_assoc, heq]
        have hfun : (fun j ↦ x (e * P + τ_sh s i j) ω j) =
            fun j ↦ x (τ (e * P + s) ω i j) ω j := by
          ext j; dsimp [τ_sh]
          rw [Nat.add_sub_cancel' (hτ_le_all s hsD i j)]
        rw [hfun]
      · intro hNA
        dsimp [x_sh]
        rw [← Nat.add_assoc]
        exact hi2 hNA
    have hR_init : ∀ s ≤ D, weightedMaxNorm w (fun i ↦ x_sh s i - xStar i) ≤ R_win e := by
      intro s hs
      exact Finset.le_sup' (fun k ↦ weightedMaxNorm w (fun i ↦ x k ω i - xStar i))
        (Finset.mem_Icc.mpr ⟨Nat.le_add_right _ _, Nat.add_le_add_left hs _⟩)
    have hnoise_sh : ∀ k ≥ D, k ≤ D + B + D → weightedMaxNorm w (noise_sh k) ≤ eps_win e := by
      intro k hk1 hk2
      exact Finset.le_sup' (fun m ↦ weightedMaxNorm w (noise m ω))
        (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have hact_sh : ∀ i, ∃ k, k < B ∧ i ∈ A_sh (D + k) ∧ γ_min ≤ γ_sh (D + k) i := by
      intro i
      obtain ⟨k, hkB, hkA, hkγ⟩ := hact ω (e * P + D) i
      exact ⟨k, hkB, by simpa [A_sh, Nat.add_assoc] using hkA,
        by simpa [γ_sh, Nat.add_assoc] using hkγ⟩
    have hwin := async_epoch_window_bound hw hβ0 hβ1 hF x_sh A_sh γ_sh τ_sh noise_sh
      hupd_sh (fun k _ i ↦ hγ_range (e * P + k) ω i) hτ_sh_range hγ_min0.le hγ_min1
      hact_sh hR_init hnoise_sh
    refine ⟨hwin.1, ?_⟩
    have heP_succ : (e + 1) * P = e * P + B + D := by dsimp [P]; ring
    have hR_succ : R_win (e + 1) ≤ θ * (R_win e + eps_win e / (1 - β)) + eps_win e := by
      refine Finset.sup'_le _ _ fun u hu ↦ ?_
      have hu1 := (Finset.mem_Icc.mp hu).1
      have hu2 := (Finset.mem_Icc.mp hu).2
      have hu1' : e * P + D ≤ u := by
        rw [heP_succ] at hu1; omega
      have hu2' : u ≤ e * P + B + 2 * D := by
        rw [heP_succ] at hu2; omega
      obtain ⟨s, rfl⟩ : ∃ s, u = e * P + s :=
        ⟨u - e * P, by have : e * P ≤ u := le_trans (Nat.le_add_right _ _) hu1'; omega⟩
      exact hwin.2 s (by omega) (by omega)
    exact hR_succ.trans_eq (by ring)
  have he_mul_tend : Tendsto (fun e ↦ (θ / (1 - β) + 1) * eps_win e) atTop (𝓝 0) := by
    simpa only [mul_zero] using heps_tend.const_mul (θ / (1 - β) + 1)
  have he_mul_nn : ∀ e, 0 ≤ (θ / (1 - β) + 1) * eps_win e := fun e ↦
    mul_nonneg (add_nonneg (div_nonneg hθ0 (sub_pos.mpr hβ1).le) zero_le_one) (heps_nn e)
  have hR_tend : Tendsto R_win atTop (𝓝 0) :=
    geometric_decay_forcing_tendsto hθ0 hθ1 hR_nn he_mul_nn
      (fun e ↦ (h_epoch e).2) he_mul_tend
  have h_comb_tend : Tendsto (fun e ↦ R_win e + eps_win e / (1 - β)) atTop (𝓝 0) := by
    simpa only [add_zero, zero_div] using hR_tend.add (heps_tend.div_const (1 - β))
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨E₀, hE₀⟩ := Metric.tendsto_atTop.mp h_comb_tend δ hδ
  refine ⟨E₀ * P, fun n hn ↦ ?_⟩
  let e : ℕ := n / P
  let s : ℕ := n % P
  have he_ge : E₀ ≤ e := (Nat.le_div_iff_mul_le hP_pos).mpr hn
  have hs_lt : s < P := Nat.mod_lt n hP_pos
  have hn_eq : n = e * P + s := by
    have hdiv := Nat.div_add_mod n P
    dsimp [e, s]
    rw [mul_comm (n / P) P]
    exact hdiv.symm
  rw [hn_eq]
  have hb := (h_epoch e).1 s (by dsimp [P] at hs_lt; omega)
  have hE := hE₀ e he_ge
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (add_nonneg (hR_nn e)
    (div_nonneg (heps_nn e) (sub_pos.mpr hβ1).le))] at hE
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (weightedMaxNorm_nonneg hw _)]
  linarith

end WeightedMaxNorm

/-! ### 2. Bounded-staleness smooth nonconvex SGD (`[bottou2018]`) -/

section DelayedSGD

/-- Delayed stochastic gradient descent recursion (using `min (τ n) n` to guarantee causal
well-foundedness): `x (n + 1) ω = x n ω - η₀ • (F (x (min (τ n) n) ω) + ξ n ω)`. -/
def delayedSGD {E Ω : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (F : E → E) (η₀ : ℝ) (τ : ℕ → ℕ) (ξ : ℕ → Ω → E) (x₀ : E) : ℕ → Ω → E
  | 0, _ => x₀
  | n + 1, ω =>
    let prev := delayedSGD F η₀ τ ξ x₀ n ω
    let del := delayedSGD F η₀ τ ξ x₀ (min (τ n) n) ω
    prev - η₀ • (F del + ξ n ω)
termination_by n => n
decreasing_by
  · exact Nat.lt_succ_self n
  · exact Nat.lt_succ_of_le (Nat.min_le_right _ _)

attribute [nolint provenance taxonomy] delayedSGD.eq_def

@[simp, nolint provenance taxonomy]
theorem delayedSGD_zero {E Ω : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (F : E → E) (η₀ : ℝ) (τ : ℕ → ℕ) (ξ : ℕ → Ω → E) (x₀ : E) (ω : Ω) :
    delayedSGD F η₀ τ ξ x₀ 0 ω = x₀ := by rw [delayedSGD]

@[nolint provenance taxonomy]
theorem delayedSGD_succ {E Ω : Type*} [NormedAddCommGroup E] [SMul ℝ E]
    (F : E → E) (η₀ : ℝ) (τ : ℕ → ℕ) (ξ : ℕ → Ω → E) (x₀ : E) {n : ℕ} (hτ : τ n ≤ n) (ω : Ω) :
    delayedSGD F η₀ τ ξ x₀ (n + 1) ω =
      delayedSGD F η₀ τ ξ x₀ n ω - η₀ • (F (delayedSGD F η₀ τ ξ x₀ (τ n) ω) + ξ n ω) := by
  rw [delayedSGD]; simp [Nat.min_eq_left hτ]

private lemma integrable_inner_of_memLp_two {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {u v : Ω → E} (hu : MemLp u 2 μ) (hv : MemLp v 2 μ) :
    Integrable (fun ω ↦ ⟪u ω, v ω⟫_ℝ) μ := by
  refine (hu.norm.integrable_sq.add hv.norm.integrable_sq).mono'
    (hu.aestronglyMeasurable.inner hv.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]; refine (abs_real_inner_le_norm _ _).trans ?_
  change ‖u ω‖ * ‖v ω‖ ≤ ‖u ω‖ ^ 2 + ‖v ω‖ ^ 2; nlinarith [sq_nonneg (‖u ω‖ - ‖v ω‖)]

private lemma delayedSGD_regularity {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {F : E → E} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hf_min : ∀ x, fmin ≤ f x)
    (η₀ : ℝ) (τ : ℕ → ℕ) (hτ_le : ∀ n, τ n ≤ n) (ξ : ℕ → Ω → E) (x₀ : E)
    (hξ_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ2 : ∀ n, MemLp (ξ n) 2 μ) :
    (∀ n, StronglyMeasurable[ℱ n] (delayedSGD F η₀ τ ξ x₀ n)) ∧
    (∀ n, MemLp (delayedSGD F η₀ τ ξ x₀ n) 2 μ) ∧
    (∀ n, MemLp (fun ω ↦ F (delayedSGD F η₀ τ ξ x₀ n ω)) 2 μ) ∧
    (∀ n, Integrable (fun ω ↦ f (delayedSGD F η₀ τ ξ x₀ n ω)) μ) := by
  let x := delayedSGD F η₀ τ ξ x₀
  have hlip_bound (u : E) : ‖F u‖ ≤ (L : ℝ) * ‖u - x₀‖ + ‖F x₀‖ := by
    have hadd : F u = (F u - F x₀) + F x₀ := by abel
    calc ‖F u‖ = ‖(F u - F x₀) + F x₀‖ := by rw [← hadd]
      _ ≤ ‖F u - F x₀‖ + ‖F x₀‖ := norm_add_le _ _
      _ ≤ (L : ℝ) * ‖u - x₀‖ + ‖F x₀‖ := by gcongr; exact hL.norm_sub_le u x₀
  have hF_memLp : ∀ {u : Ω → E}, AEStronglyMeasurable u μ → MemLp u 2 μ →
      MemLp (fun ω ↦ F (u ω)) 2 μ := by
    intro u hum hu2
    have hG : MemLp (fun ω ↦ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖) 2 μ :=
      ((hu2.norm.add (memLp_const ‖x₀‖)).const_mul (L : ℝ)).add (memLp_const ‖F x₀‖)
    refine hG.of_le (hL.continuous.comp_aestronglyMeasurable hum) (ae_of_all _ fun ω ↦ ?_)
    have hnn : 0 ≤ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖ := by positivity
    rw [Real.norm_of_nonneg hnn]
    calc ‖F (u ω)‖ ≤ (L : ℝ) * ‖u ω - x₀‖ + ‖F x₀‖ := hlip_bound _
      _ ≤ (L : ℝ) * (‖u ω‖ + ‖x₀‖) + ‖F x₀‖ := by gcongr; exact norm_sub_le _ _
  have hadapt_mem : ∀ n, StronglyMeasurable[ℱ n] (x n) ∧ MemLp (x n) 2 μ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      cases n with
      | zero =>
        have hx0 : x 0 = fun _ ↦ x₀ := by ext ω; exact delayedSGD_zero F η₀ τ ξ x₀ ω
        rw [hx0]
        exact ⟨stronglyMeasurable_const, memLp_const x₀⟩
      | succ k =>
        have hxk := ih k (Nat.lt_succ_self k)
        have hxτ := ih (τ k) (Nat.lt_succ_of_le (hτ_le k))
        have hxm_k : StronglyMeasurable[ℱ (k + 1)] (x k) := hxk.1.mono (ℱ.mono (Nat.le_succ k))
        have hxm_τ : StronglyMeasurable[ℱ (k + 1)] (x (τ k)) :=
          hxτ.1.mono (ℱ.mono (Nat.le_succ_of_le (hτ_le k)))
        have hFm : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (x (τ k) ω)) :=
          hL.continuous.comp_stronglyMeasurable hxm_τ
        have hF_lp := hF_memLp (hxτ.1.mono (ℱ.le (τ k))).aestronglyMeasurable hxτ.2
        have hsm : StronglyMeasurable[ℱ (k + 1)] (x (k + 1)) := by
          have heq : x (k + 1) = fun ω ↦ x k ω - η₀ • (F (x (τ k) ω) + ξ k ω) := by
            ext ω; exact delayedSGD_succ F η₀ τ ξ x₀ (hτ_le k) ω
          rw [heq]
          exact hxm_k.sub ((hFm.add (hξ_m k)).const_smul η₀)
        have hlp : MemLp (x (k + 1)) 2 μ := by
          have heq : x (k + 1) = fun ω ↦ x k ω - η₀ • (F (x (τ k) ω) + ξ k ω) := by
            ext ω; exact delayedSGD_succ F η₀ τ ξ x₀ (hτ_le k) ω
          rw [heq]
          exact hxk.2.sub ((hF_lp.add (hξ2 k)).const_smul η₀)
        exact ⟨hsm, hlp⟩
  have hF_all : ∀ n, MemLp (fun ω ↦ F (x n ω)) 2 μ := fun n ↦
    hF_memLp ((hadapt_mem n).1.mono (ℱ.le n)).aestronglyMeasurable (hadapt_mem n).2
  have hf_int : ∀ n, Integrable (fun ω ↦ f (x n ω)) μ := by
    intro n
    have hcont_f : Continuous f :=
      continuous_iff_continuousAt.mpr fun z ↦ (hF z).continuousAt
    have hsub_lp : MemLp (fun ω ↦ x n ω - x₀) 2 μ := (hadapt_mem n).2.sub (memLp_const x₀)
    have hsub_int1 : Integrable (fun ω ↦ ‖x n ω - x₀‖) μ := hsub_lp.norm.integrable one_le_two
    have hsub_int2 : Integrable (fun ω ↦ ‖x n ω - x₀‖ ^ 2) μ := hsub_lp.norm.integrable_sq
    have hdom_int : Integrable (fun ω ↦
        |fmin| + |f x₀| + ‖F x₀‖ * ‖x n ω - x₀‖ + (L : ℝ) * ‖x n ω - x₀‖ ^ 2 / 2) μ :=
      ((integrable_const (|fmin| + |f x₀|)).add (hsub_int1.const_mul ‖F x₀‖)).add
        ((hsub_int2.const_mul (L : ℝ)).div_const 2)
    refine hdom_int.mono'
      (hcont_f.comp_aestronglyMeasurable ((hadapt_mem n).1.mono (ℱ.le n)).aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    have hup := descentLemma (convex_univ) (mem_univ x₀) (mem_univ (x n ω))
      (fun z _ ↦ hF z) hL.lipschitzOnWith
    have hlo : fmin ≤ f (x n ω) := hf_min (x n ω)
    have hca : ⟪F x₀, x n ω - x₀⟫_ℝ ≤ ‖F x₀‖ * ‖x n ω - x₀‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · have h1 := neg_abs_le fmin
      have hfx0 := neg_abs_le (f x₀)
      have hax0 : 0 ≤ |f x₀| := abs_nonneg _
      have h2 : 0 ≤ ‖F x₀‖ * ‖x n ω - x₀‖ := mul_nonneg (norm_nonneg _) (norm_nonneg _)
      have h3 : 0 ≤ (L : ℝ) * ‖x n ω - x₀‖ ^ 2 / 2 := by positivity
      linarith
    · have h1 := le_abs_self (f x₀)
      have h2 : 0 ≤ |fmin| := abs_nonneg _
      linarith
  exact ⟨fun n ↦ (hadapt_mem n).1, fun n ↦ (hadapt_mem n).2, hF_all, hf_int⟩

private lemma delayedSGD_cond_inner_zero {E Ω : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {u : Ω → E} {ξ : Ω → E} {n : ℕ}
    (hum : StronglyMeasurable[ℱ n] u) (hu2 : MemLp u 2 μ)
    (hξ2 : MemLp ξ 2 μ) (hξ_zero : μ[ξ | ℱ n] =ᵐ[μ] 0) :
    (∫ ω, ⟪u ω, ξ ω⟫_ℝ ∂μ) = 0 := by
  have hint : Integrable (fun ω ↦ ⟪u ω, ξ ω⟫_ℝ) μ :=
    integrable_inner_of_memLp_two hu2 hξ2
  have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hum hint
    (hξ2.integrable one_le_two)
  have hce_zero : μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [hpull, hξ_zero] with ω h1 h2
    change μ[fun ω ↦ ⟪u ω, ξ ω⟫_ℝ | ℱ n] ω = _ at h1
    change μ[ξ | ℱ n] ω = 0 at h2
    rw [h1, h2, map_zero, Pi.zero_apply]
  rw [← integral_condExp (ℱ.le n), integral_congr_ae hce_zero]
  simp

private lemma delayed_double_sum_swap {D : ℕ} (a : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (T : ℕ) :
    (∑ n ∈ range T, ∑ j ∈ Ico (n - D) n, a j) ≤ (D : ℝ) * ∑ j ∈ range T, a j := by
  have hle1 : (∑ n ∈ range T, ∑ j ∈ Ico (n - D) n, a j) =
      ∑ n ∈ range T, ∑ j ∈ range T, (if n - D ≤ j ∧ j < n then a j else 0) := by
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hnT : n < T := Finset.mem_range.mp hn
    rw [← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun j _ ↦ rfl
    ext j
    simp only [Finset.mem_Ico, Finset.mem_filter, Finset.mem_range]
    omega
  rw [hle1, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  have hinner : (∑ n ∈ range T, if n - D ≤ j ∧ j < n then a j else 0) =
      ((Finset.filter (fun n ↦ n - D ≤ j ∧ j < n) (range T)).card : ℝ) * a j := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hinner]
  refine mul_le_mul_of_nonneg_right ?_ (ha j)
  have hsub : Finset.filter (fun n ↦ n - D ≤ j ∧ j < n) (range T) ⊆ Finset.Ioc j (j + D) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc] at hn ⊢
    omega
  exact_mod_cast (Finset.card_le_card hsub).trans (by simp [Nat.card_Ioc])

/-- **Bounded-staleness smooth nonconvex SGD (`8.04`).** For delayed stochastic gradient
descent `x (n + 1) = x n - η₀ • (F (x (τ n)) + ξ n)` with `L`-Lipschitz gradient `F = ∇f`,
staleness bound `n - D ≤ τ n ≤ n`, conditionally centered square-integrable noise `ξ`, and
stepsize `L η₀ + L² D² η₀² ≤ 1`, the average expected squared gradient norm obeys
`(1 / T) ∑_{n < T} E[‖F (x n)‖²] ≤ 2 (f x₀ - fmin) / (η₀ T) + (L η₀ + L² D² η₀²) σ²`.
This differs from [bottou2018] by explicitly accounting for asynchronous gradient staleness
`n - τ n ≤ D`. -/
@[main_result, cite bottou2018 "Theorem 4.8, smooth nonconvex SGD" (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := gradientDescent) (mode := inExpectation)
    (rate := "O(1/(ηT) + ησ² + η²D²σ²)")]
theorem async_sgd_delayed_smooth_nonconvex_le
    {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ} {f : E → ℝ} {F : E → E} {L : NNReal}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (F x)) x) (hL : LipschitzWith L F)
    {fmin : ℝ} (hf_min : ∀ x, fmin ≤ f x)
    {η₀ σ : ℝ} (hη₀ : 0 < η₀) (_hσ : 0 ≤ σ)
    {D : ℕ} (τ : ℕ → ℕ) (hτ_le : ∀ n, τ n ≤ n) (hτ_delay : ∀ n, n ≤ τ n + D)
    (ξ : ℕ → Ω → E)
    (hξ_m : ∀ n, StronglyMeasurable[ℱ (n + 1)] (ξ n))
    (hξ2 : ∀ n, MemLp (ξ n) 2 μ)
    (hξ_zero : ∀ n, μ[ξ n | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n, μ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hstep : (L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2 ≤ 1)
    (x₀ : E) {T : ℕ} (hT : 0 < T) :
    let x := delayedSGD F η₀ τ ξ x₀
    (∑ n ∈ range T, ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) / (T : ℝ) ≤
      2 * (f x₀ - fmin) / (η₀ * (T : ℝ)) +
        ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2) * σ ^ 2 := by
  let x := delayedSGD F η₀ τ ξ x₀
  obtain ⟨hx_sm, _, hF_lp, hf_int⟩ :=
    delayedSGD_regularity hF hL hf_min η₀ τ hτ_le ξ x₀ hξ_m hξ2
  have hξ_int_sq (n : ℕ) : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤ σ ^ 2 := by
    have h1 : (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) = ∫ ω, μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ∂μ :=
      (integral_condExp (ℱ.le n)).symm
    have h2 : (∫ ω, μ[fun ω' ↦ ‖ξ n ω'‖ ^ 2 | ℱ n] ω ∂μ) ≤ ∫ _ : Ω, σ ^ 2 ∂μ :=
      integral_mono_ae integrable_condExp (integrable_const _) (hξ_var n)
    simpa [integral_const] using h1.trans_le h2
  have hdir_sq (n : ℕ) :
      (∫ ω, ‖F (x (τ n) ω) + ξ n ω‖ ^ 2 ∂μ) =
        (∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ := by
    have hsm_τ : StronglyMeasurable[ℱ n] (fun ω ↦ F (x (τ n) ω)) :=
      hL.continuous.comp_stronglyMeasurable ((hx_sm (τ n)).mono (ℱ.mono (hτ_le n)))
    have hinn0 : (∫ ω, ⟪F (x (τ n) ω), ξ n ω⟫_ℝ ∂μ) = 0 :=
      delayedSGD_cond_inner_zero hsm_τ (hF_lp (τ n)) (hξ2 n) (hξ_zero n)
    have hpt (ω : Ω) : ‖F (x (τ n) ω) + ξ n ω‖ ^ 2 =
        ‖F (x (τ n) ω)‖ ^ 2 + 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2 :=
      norm_add_sq_real _ _
    simp_rw [hpt]
    have i1 : Integrable (fun ω ↦ ‖F (x (τ n) ω)‖ ^ 2) μ := (hF_lp (τ n)).norm.integrable_sq
    have i2 : Integrable (fun ω ↦ 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ) μ :=
      (integrable_inner_of_memLp_two (hF_lp (τ n)) (hξ2 n)).const_mul 2
    have i3 : Integrable (fun ω ↦ ‖ξ n ω‖ ^ 2) μ := (hξ2 n).norm.integrable_sq
    have ha1 : ∫ ω, (‖F (x (τ n) ω)‖ ^ 2 + 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ + ‖ξ n ω‖ ^ 2) ∂μ =
        (∫ ω, (‖F (x (τ n) ω)‖ ^ 2 + 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ) ∂μ) +
          (∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) :=
      integral_add (i1.add i2) i3
    have ha2 : ∫ ω, (‖F (x (τ n) ω)‖ ^ 2 + 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ) ∂μ =
        (∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + (∫ ω, 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ ∂μ) :=
      integral_add i1 i2
    have ha3 : ∫ ω, 2 * ⟪F (x (τ n) ω), ξ n ω⟫_ℝ ∂μ = 0 := by
      rw [integral_const_mul, hinn0, mul_zero]
    linarith
  have hdelay_err (n : ℕ) :
      (∫ ω, ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ∂μ) ≤
        (L : ℝ) ^ 2 * (D : ℝ) * η₀ ^ 2 *
          ∑ j ∈ Ico (n - D) n, ((∫ ω, ‖F (x (τ j) ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
    have hpt (ω : Ω) : ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ≤
        (L : ℝ) ^ 2 * (D : ℝ) * η₀ ^ 2 *
          ∑ j ∈ Ico (n - D) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2 := by
      have hlip : ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ≤
          (L : ℝ) ^ 2 * ‖x n ω - x (τ n) ω‖ ^ 2 := by
        have h1 : ‖F (x n ω) - F (x (τ n) ω)‖ ≤ (L : ℝ) * ‖x n ω - x (τ n) ω‖ :=
          hL.norm_sub_le _ _
        have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        exact h2.trans_eq (by ring)
      have htel : x n ω - x (τ n) ω =
          ∑ k ∈ range (n - τ n), (x (τ n + k + 1) ω - x (τ n + k) ω) := by
        have hsub := Finset.sum_range_sub (fun k ↦ x (τ n + k) ω) (n - τ n)
        rw [Nat.add_sub_of_le (hτ_le n), Nat.add_zero] at hsub
        refine hsub.symm.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
        rw [Nat.add_assoc]
      have hstep_sum : x n ω - x (τ n) ω =
          -(η₀ • ∑ k ∈ range (n - τ n), (F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω)) := by
        rw [htel]
        have hterm (k : ℕ) :
            x (τ n + k + 1) ω - x (τ n + k) ω =
              -(η₀ • (F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω)) := by
          dsimp [x]; rw [delayedSGD_succ F η₀ τ ξ x₀ (hτ_le (τ n + k))]; abel
        simp_rw [hterm, Finset.sum_neg_distrib, ← Finset.smul_sum]
      have hcs : ‖x n ω - x (τ n) ω‖ ^ 2 ≤
          (D : ℝ) * η₀ ^ 2 * ∑ j ∈ Finset.Ico (τ n) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2 := by
        rw [hstep_sum, norm_neg, norm_smul, Real.norm_of_nonneg hη₀.le, mul_pow]
        have hn1 : ‖∑ k ∈ range (n - τ n), (F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω)‖ ^ 2 ≤
            (∑ k ∈ range (n - τ n), ‖F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
        have hcs' : (∑ k ∈ range (n - τ n), ‖F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω‖) ^ 2 ≤
            ((range (n - τ n)).card : ℝ) *
              ∑ k ∈ range (n - τ n), ‖F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω‖ ^ 2 :=
          sq_sum_le_card_mul_sum_sq
        have hcard : ((range (n - τ n)).card : ℝ) ≤ D := by
          rw [Finset.card_range]; exact_mod_cast (by have := hτ_delay n; omega : n - τ n ≤ D)
        have hsum_ico :
            ∑ k ∈ range (n - τ n), ‖F (x (τ (τ n + k)) ω) + ξ (τ n + k) ω‖ ^ 2 =
              ∑ j ∈ Finset.Ico (τ n) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2 := by
          rw [Finset.sum_Ico_eq_sum_range]
        have hle := hn1.trans (hcs'.trans (mul_le_mul_of_nonneg_right hcard
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)))
        rw [hsum_ico] at hle
        have hmul := mul_le_mul_of_nonneg_left hle (sq_nonneg η₀)
        linarith
      have hIco_sub : Finset.Ico (τ n) n ⊆ Finset.Ico (n - D) n := by
        intro j hj
        rw [Finset.mem_Ico] at hj ⊢
        have := hτ_delay n
        omega
      have hsum_ext : ∑ j ∈ Finset.Ico (τ n) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2 ≤
          ∑ j ∈ Finset.Ico (n - D) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hIco_sub fun _ _ _ ↦ sq_nonneg _
      have hcs2 := hcs.trans (mul_le_mul_of_nonneg_left hsum_ext (by positivity))
      exact hlip.trans ((mul_le_mul_of_nonneg_left hcs2 (sq_nonneg _)).trans_eq (by ring))
    have il : Integrable (fun ω ↦ ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2) μ :=
      ((hF_lp n).sub (hF_lp (τ n))).norm.integrable_sq
    have ir_term (j : ℕ) : Integrable (fun ω ↦ ‖F (x (τ j) ω) + ξ j ω‖ ^ 2) μ :=
      ((hF_lp (τ j)).add (hξ2 j)).norm.integrable_sq
    have ir : Integrable (fun ω ↦
        (L : ℝ) ^ 2 * (D : ℝ) * η₀ ^ 2 *
          ∑ j ∈ Ico (n - D) n, ‖F (x (τ j) ω) + ξ j ω‖ ^ 2) μ :=
      (integrable_finsetSum _ fun j _ ↦ ir_term j).const_mul _
    have hm := (integral_mono il ir hpt).trans_eq (by
      rw [integral_const_mul, integral_finsetSum _ fun j _ ↦ ir_term j])
    refine hm.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
    rw [hdir_sq j]
    exact add_le_add le_rfl (hξ_int_sq j)
  have hdesc (n : ℕ) :
      (∫ ω, f (x (n + 1) ω) ∂μ) - (∫ ω, f (x n ω) ∂μ) ≤
        -(η₀ / 2) * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) -
        (η₀ / 2) * (∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) +
        (η₀ / 2) * (∫ ω, ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ∂μ) +
        (L : ℝ) * η₀ ^ 2 / 2 * ((∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
    have hpt (ω : Ω) : f (x (n + 1) ω) - f (x n ω) ≤
        -η₀ * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ - η₀ * ⟪F (x n ω), ξ n ω⟫_ℝ +
        (L : ℝ) * η₀ ^ 2 / 2 * ‖F (x (τ n) ω) + ξ n ω‖ ^ 2 := by
      have hd := descentLemma convex_univ (mem_univ (x n ω)) (mem_univ (x (n + 1) ω))
        (fun z _ ↦ hF z) hL.lipschitzOnWith
      have hdiff : x (n + 1) ω - x n ω = -(η₀ • (F (x (τ n) ω) + ξ n ω)) := by
        dsimp [x]; rw [delayedSGD_succ F η₀ τ ξ x₀ (hτ_le n)]; abel
      rw [hdiff, inner_neg_right, real_inner_smul_right, inner_add_right, norm_neg,
        norm_smul, Real.norm_of_nonneg hη₀.le, mul_pow] at hd
      linarith
    have hinner_id (ω : Ω) : -η₀ * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ =
        -(η₀ / 2) * ‖F (x n ω)‖ ^ 2 - (η₀ / 2) * ‖F (x (τ n) ω)‖ ^ 2 +
          (η₀ / 2) * ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 := by
      have hsq : ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 =
          ‖F (x n ω)‖ ^ 2 - 2 * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ + ‖F (x (τ n) ω)‖ ^ 2 :=
        norm_sub_sq_real _ _
      have heq : 2 * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ =
          ‖F (x n ω)‖ ^ 2 + ‖F (x (τ n) ω)‖ ^ 2 - ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 := by
        linarith
      rw [show -η₀ * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ =
          -(η₀ / 2) * (2 * ⟪F (x n ω), F (x (τ n) ω)⟫_ℝ) by ring, heq]
      ring
    have hpt' (ω : Ω) : f (x (n + 1) ω) - f (x n ω) ≤
        -(η₀ / 2) * ‖F (x n ω)‖ ^ 2 - (η₀ / 2) * ‖F (x (τ n) ω)‖ ^ 2 +
          (η₀ / 2) * ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 -
          η₀ * ⟪F (x n ω), ξ n ω⟫_ℝ +
          (L : ℝ) * η₀ ^ 2 / 2 * ‖F (x (τ n) ω) + ξ n ω‖ ^ 2 := by
      linarith [hpt ω, hinner_id ω]
    let lhs_f (ω : Ω) : ℝ := f (x (n + 1) ω) - f (x n ω)
    let f1 (ω : Ω) : ℝ := -(η₀ / 2) * ‖F (x n ω)‖ ^ 2
    let f2 (ω : Ω) : ℝ := (η₀ / 2) * ‖F (x (τ n) ω)‖ ^ 2
    let f3 (ω : Ω) : ℝ := (η₀ / 2) * ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2
    let f4 (ω : Ω) : ℝ := η₀ * ⟪F (x n ω), ξ n ω⟫_ℝ
    let f5 (ω : Ω) : ℝ := (L : ℝ) * η₀ ^ 2 / 2 * ‖F (x (τ n) ω) + ξ n ω‖ ^ 2
    have i1 : Integrable f1 μ := (hF_lp n).norm.integrable_sq.const_mul _
    have i2 : Integrable f2 μ := (hF_lp (τ n)).norm.integrable_sq.const_mul _
    have i3 : Integrable f3 μ := ((hF_lp n).sub (hF_lp (τ n))).norm.integrable_sq.const_mul _
    have i4 : Integrable f4 μ := (integrable_inner_of_memLp_two (hF_lp n) (hξ2 n)).const_mul η₀
    have i5 : Integrable f5 μ := ((hF_lp (τ n)).add (hξ2 n)).norm.integrable_sq.const_mul _
    have ilhs : Integrable lhs_f μ := (hf_int (n + 1)).sub (hf_int n)
    have i12 : Integrable (fun ω ↦ f1 ω - f2 ω) μ := i1.sub i2
    have i123 : Integrable (fun ω ↦ f1 ω - f2 ω + f3 ω) μ := i12.add i3
    have i1234 : Integrable (fun ω ↦ f1 ω - f2 ω + f3 ω - f4 ω) μ := i123.sub i4
    have hm := integral_mono ilhs (i1234.add i5) hpt'
    have hs_lhs : ∫ ω, lhs_f ω ∂μ = (∫ ω, f (x (n + 1) ω) ∂μ) - (∫ ω, f (x n ω) ∂μ) :=
      integral_sub (hf_int (n + 1)) (hf_int n)
    have hs1 : ∫ ω, (f1 ω - f2 ω + f3 ω - f4 ω + f5 ω) ∂μ =
        (∫ ω, (f1 ω - f2 ω + f3 ω - f4 ω) ∂μ) + (∫ ω, f5 ω ∂μ) :=
      integral_add i1234 i5
    have hs2 : ∫ ω, (f1 ω - f2 ω + f3 ω - f4 ω) ∂μ =
        (∫ ω, (f1 ω - f2 ω + f3 ω) ∂μ) - (∫ ω, f4 ω ∂μ) :=
      integral_sub i123 i4
    have hs3 : ∫ ω, (f1 ω - f2 ω + f3 ω) ∂μ =
        (∫ ω, (f1 ω - f2 ω) ∂μ) + (∫ ω, f3 ω ∂μ) :=
      integral_add i12 i3
    have hs4 : ∫ ω, (f1 ω - f2 ω) ∂μ = (∫ ω, f1 ω ∂μ) - (∫ ω, f2 ω ∂μ) :=
      integral_sub i1 i2
    have e1 : ∫ ω, f1 ω ∂μ = -(η₀ / 2) * ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ := integral_const_mul _ _
    have e2 : ∫ ω, f2 ω ∂μ = (η₀ / 2) * ∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ := integral_const_mul _ _
    have e3 : ∫ ω, f3 ω ∂μ = (η₀ / 2) * ∫ ω, ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ∂μ :=
      integral_const_mul _ _
    have e5 : ∫ ω, f5 ω ∂μ = (L : ℝ) * η₀ ^ 2 / 2 *
        ((∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) := by
      rw [integral_const_mul, hdir_sq n]
    have hsm_Fn : StronglyMeasurable[ℱ n] (fun ω ↦ F (x n ω)) :=
      hL.continuous.comp_stronglyMeasurable (hx_sm n)
    have hinn0 : (∫ ω, ⟪F (x n ω), ξ n ω⟫_ℝ ∂μ) = 0 :=
      delayedSGD_cond_inner_zero hsm_Fn (hF_lp n) (hξ2 n) (hξ_zero n)
    have e4 : ∫ ω, f4 ω ∂μ = 0 := by
      dsimp [f4]
      rw [integral_const_mul, hinn0, mul_zero]
    have hle5 : (L : ℝ) * η₀ ^ 2 / 2 * ((∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + ∫ ω, ‖ξ n ω‖ ^ 2 ∂μ) ≤
        (L : ℝ) * η₀ ^ 2 / 2 * ((∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + σ ^ 2) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (hξ_int_sq n)) (by positivity)
    calc (∫ ω, f (x (n + 1) ω) ∂μ) - (∫ ω, f (x n ω) ∂μ)
        = ∫ ω, lhs_f ω ∂μ := hs_lhs.symm
      _ ≤ ∫ ω, (f1 ω - f2 ω + f3 ω - f4 ω + f5 ω) ∂μ := hm
      _ = (∫ ω, f1 ω ∂μ) - (∫ ω, f2 ω ∂μ) + (∫ ω, f3 ω ∂μ) - (∫ ω, f4 ω ∂μ) +
            (∫ ω, f5 ω ∂μ) := by rw [hs1, hs2, hs3, hs4]
      _ ≤ -(η₀ / 2) * (∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ) - (η₀ / 2) * (∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) +
            (η₀ / 2) * (∫ ω, ‖F (x n ω) - F (x (τ n) ω)‖ ^ 2 ∂μ) +
            (L : ℝ) * η₀ ^ 2 / 2 * ((∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ) + σ ^ 2) := by
          rw [e1, e2, e3, e4, e5]; linarith [hle5]
  let g_cur (n : ℕ) : ℝ := ∫ ω, ‖F (x n ω)‖ ^ 2 ∂μ
  let g_del (n : ℕ) : ℝ := ∫ ω, ‖F (x (τ n) ω)‖ ^ 2 ∂μ
  have hg_del_nn : ∀ n, 0 ≤ g_del n + σ ^ 2 := fun n ↦
    add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (sq_nonneg σ)
  have hsum_desc : (∫ ω, f (x T ω) ∂μ) - f x₀ ≤
      -(η₀ / 2) * ∑ n ∈ range T, g_cur n -
      (η₀ / 2) * ∑ n ∈ range T, g_del n +
      (η₀ / 2) * ((L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2 *
        ∑ j ∈ range T, (g_del j + σ ^ 2)) +
      (L : ℝ) * η₀ ^ 2 / 2 * ∑ n ∈ range T, (g_del n + σ ^ 2) := by
    have htel : (∫ ω, f (x T ω) ∂μ) - f x₀ =
        ∑ n ∈ range T, ((∫ ω, f (x (n + 1) ω) ∂μ) - ∫ ω, f (x n ω) ∂μ) := by
      rw [Finset.sum_range_sub (fun n ↦ ∫ ω, f (x n ω) ∂μ)]
      have h0 : ∫ ω, f (x 0 ω) ∂μ = f x₀ := by
        have hx0 : ∀ ω, x 0 ω = x₀ := fun ω ↦ by dsimp [x]; rw [delayedSGD_zero]
        simp only [hx0, integral_const, measureReal_def, measure_univ,
          ENNReal.toReal_one, smul_eq_mul, one_mul]
      rw [h0]
    rw [htel]
    have h1 := Finset.sum_le_sum fun n (_ : n ∈ range T) ↦ (hdesc n).trans
      (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hdelay_err n) (by positivity)))
        le_rfl)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at h1
    have hswap := delayed_double_sum_swap (D := D) (fun j ↦ g_del j + σ ^ 2) hg_del_nn T
    have hmul_swap :
        (η₀ / 2) * ((L : ℝ) ^ 2 * (D : ℝ) * η₀ ^ 2 *
          ∑ n ∈ range T, ∑ j ∈ Ico (n - D) n, (g_del j + σ ^ 2)) ≤
        (η₀ / 2) * ((L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2 *
          ∑ j ∈ range T, (g_del j + σ ^ 2)) := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hswap (by positivity : 0 ≤ (L : ℝ) ^ 2 * (D : ℝ) * η₀ ^ 2))
        (by positivity : 0 ≤ η₀ / 2)
      exact hm.trans_eq (by ring)
    simp only [Finset.sum_add_distrib] at hmul_swap
    simpa only [Finset.sum_add_distrib, Finset.sum_sub_distrib] using
      h1.trans (add_le_add (add_le_add le_rfl hmul_swap) le_rfl)
  have hf_lb : fmin ≤ ∫ ω, f (x T ω) ∂μ := by
    simpa [integral_const] using integral_mono (integrable_const fmin) (hf_int T) fun ω ↦ hf_min _
  have hdel_nonneg : 0 ≤ (1 - ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2)) *
      (η₀ / 2) * ∑ n ∈ range T, g_del n :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hstep) (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
  have hsum_split : ∑ n ∈ range T, (g_del n + σ ^ 2) =
      (∑ n ∈ range T, g_del n) + (T : ℝ) * σ ^ 2 := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  rw [hsum_split] at hsum_desc
  have halg : (η₀ / 2) * ∑ n ∈ range T, g_cur n ≤
      (f x₀ - fmin) +
        (η₀ / 2) * ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2) * ((T : ℝ) * σ ^ 2) := by
    linarith [hsum_desc, hf_lb, hdel_nonneg]
  have hdiv_pos : 0 < (η₀ / 2) * (T : ℝ) := by positivity
  have hscale : (η₀ / 2) * (T : ℝ) * ((∑ n ∈ range T, g_cur n) / (T : ℝ)) ≤
      (η₀ / 2) * (T : ℝ) *
        (2 * (f x₀ - fmin) / (η₀ * (T : ℝ)) +
          ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2) * σ ^ 2) := by
    have hTne : (T : ℝ) ≠ 0 := by positivity
    have hηne : η₀ ≠ 0 := hη₀.ne'
    have h1 : (η₀ / 2) * (T : ℝ) * ((∑ n ∈ range T, g_cur n) / (T : ℝ)) =
        (η₀ / 2) * ∑ n ∈ range T, g_cur n := by field_simp
    have h2 : (η₀ / 2) * (T : ℝ) *
        (2 * (f x₀ - fmin) / (η₀ * (T : ℝ)) +
          ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2) * σ ^ 2) =
        (f x₀ - fmin) +
          (η₀ / 2) * ((L : ℝ) * η₀ + (L : ℝ) ^ 2 * (D : ℝ) ^ 2 * η₀ ^ 2) * ((T : ℝ) * σ ^ 2) := by
      field_simp
    linarith
  exact le_of_mul_le_mul_left hscale hdiv_pos

end DelayedSGD

/-! ### 3. Random-activation coordinate asynchronous SA (`[tsitsiklis1994]`) -/

section RandomActivationSA

/-- Coordinate-asynchronous stochastic approximation:
`x (n + 1) ω i = x n ω i - η₀ * (if i ∈ S n ω then 1 else 0) * (F (x n ω) i + ξ n ω i)`. -/
def blockAsyncSA {ι Ω : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (η₀ : ℝ) (S : ℕ → Ω → Finset ι) (ξ : ℕ → Ω → ι → ℝ)
    (x₀ : ι → ℝ) : ℕ → Ω → ι → ℝ
  | 0, _ => x₀
  | n + 1, ω =>
    let cur := blockAsyncSA F η₀ S ξ x₀ n ω
    fun i ↦ cur i - η₀ * (if i ∈ S n ω then (1 : ℝ) else 0) * (F cur i + ξ n ω i)

@[simp, nolint provenance taxonomy]
theorem blockAsyncSA_zero {ι Ω : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (η₀ : ℝ) (S : ℕ → Ω → Finset ι) (ξ : ℕ → Ω → ι → ℝ)
    (x₀ : ι → ℝ) (ω : Ω) :
    blockAsyncSA F η₀ S ξ x₀ 0 ω = x₀ := rfl

@[simp, nolint provenance taxonomy]
theorem blockAsyncSA_succ {ι Ω : Type*} [DecidableEq ι]
    (F : (ι → ℝ) → (ι → ℝ)) (η₀ : ℝ) (S : ℕ → Ω → Finset ι) (ξ : ℕ → Ω → ι → ℝ)
    (x₀ : ι → ℝ) (n : ℕ) (ω : Ω) (i : ι) :
    blockAsyncSA F η₀ S ξ x₀ (n + 1) ω i =
      blockAsyncSA F η₀ S ξ x₀ n ω i -
        η₀ * (if i ∈ S n ω then (1 : ℝ) else 0) *
          (F (blockAsyncSA F η₀ S ξ x₀ n ω) i + ξ n ω i) := rfl

private lemma stronglyMeasurable_pi_of_coords {ι Ω : Type*} [Finite ι]
    {m : MeasurableSpace Ω} {u : Ω → ι → ℝ} (hu : ∀ i, StronglyMeasurable[m] (fun ω ↦ u ω i)) :
    StronglyMeasurable[m] u := by
  classical
  let _ := Fintype.ofFinite ι
  have heq : u = fun ω ↦ ∑ i : ι, (u ω i) • (Pi.single i (1 : ℝ)) := by
    ext ω j
    simp [Finset.sum_apply, Pi.single_apply]
  rw [heq]
  exact Finset.univ.stronglyMeasurable_fun_sum fun i _ ↦ (hu i).smul_const (Pi.single i (1 : ℝ))

private lemma memLp_two_of_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ) (ha_bd : ∀ ω, |a ω| ≤ 1)
    (hb : MemLp b 2 μ) : MemLp (fun ω ↦ a ω * b ω) 2 μ := by
  refine hb.norm.of_le (ha.mul hb.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (norm_nonneg _), Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha_bd ω)

private lemma integrable_of_bdd_mul {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {a b : Ω → ℝ} (ha : AEStronglyMeasurable a μ) (ha_bd : ∀ ω, |a ω| ≤ 1)
    (hb : Integrable b μ) : Integrable (fun ω ↦ a ω * b ω) μ := by
  refine hb.norm.mono' (ha.mul hb.aestronglyMeasurable) (ae_of_all _ fun ω ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (ha_bd ω)

/-- **Random-activation coordinate asynchronous SA (`8.04`).** Suppose `blockAsyncSA` updates
each coordinate `i` when `i ∈ S n` with conditional activation probability
`μ[1_{i ∈ S n} | ℱ n] = q i ∈ [p_min, 1]`, conditionally centered active noise
`μ[1_{i ∈ S n} ξ n i | ℱ n] = 0`, and conditional variance `≤ q i * σ_sq i`. Under `κ`-strong
coercivity of `F` at `xStar` and Lipschitz bound `∑ i, (F u i)² ≤ L² ∑ i, (u i - xStar i)²`,
using the inverse-probability weighted Lyapunov `V n = ∑ i, (q i)⁻¹ E[(x n i - xStar i)²]` gives
geometric mean-square decay at rate `(1 - κ p_min η₀)^n` up to an `O(η₀)` noise floor.
This differs from [tsitsiklis1994] by proving finite-time geometric contraction for heterogeneous
coordinate activation probabilities via inverse-probability Lyapunov weighting. -/
@[main_result, cite tsitsiklis1994 "Theorem 2, asynchronous SA" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Geometric decay at rate (1 - κ p_min η₀)^n plus O(η₀) floor")]
theorem async_sa_random_activation_strongly_monotone_le
    {ι Ω : Type*} [Fintype ι] [DecidableEq ι]
    {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℕ mΩ}
    {F : (ι → ℝ) → (ι → ℝ)} {xStar : ι → ℝ} {κ L p_min η₀ : ℝ}
    (hκ : 0 < κ) (_hL : 0 ≤ L) (hp_min : 0 < p_min) (hη₀ : 0 < η₀)
    (hF_cont : Continuous F)
    (hmono : ∀ u, κ * ∑ i : ι, (u i - xStar i) ^ 2 ≤ ∑ i : ι, F u i * (u i - xStar i))
    (hF_bound : ∀ u, ∑ i : ι, (F u i) ^ 2 ≤ L ^ 2 * ∑ i : ι, (u i - xStar i) ^ 2)
    (q σ_sq : ι → ℝ)
    (hq_lb : ∀ i, p_min ≤ q i) (hq_ub : ∀ i, q i ≤ 1)
    (hσ_nn : ∀ i, 0 ≤ σ_sq i)
    (S : ℕ → Ω → Finset ι) (ξ : ℕ → Ω → ι → ℝ)
    (hS_m : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ if i ∈ S n ω then (1 : ℝ) else 0))
    (hξ_m : ∀ n i, StronglyMeasurable[ℱ (n + 1)] (fun ω ↦ ξ n ω i))
    (hξ_sq : ∀ n i, Integrable (fun ω ↦ (ξ n ω i) ^ 2) μ)
    (hq_act : ∀ n i,
      μ[fun ω ↦ if i ∈ S n ω then (1 : ℝ) else 0 | ℱ n] =ᵐ[μ] fun _ ↦ q i)
    (hξ_zero : ∀ n i,
      μ[fun ω ↦ (if i ∈ S n ω then (1 : ℝ) else 0) * ξ n ω i | ℱ n] =ᵐ[μ] 0)
    (hξ_var : ∀ n i,
      μ[fun ω ↦ (if i ∈ S n ω then (1 : ℝ) else 0) * (ξ n ω i) ^ 2 | ℱ n] ≤ᵐ[μ]
        fun _ ↦ q i * σ_sq i)
    (hstep1 : η₀ * L ^ 2 ≤ κ)
    (hstep2 : η₀ * κ * p_min ≤ 1)
    (x₀ : ι → ℝ) (n : ℕ) :
    let x := blockAsyncSA F η₀ S ξ x₀
    (∑ i : ι, ∫ ω, (x n ω i - xStar i) ^ 2 ∂μ) ≤
      (1 / p_min) * (1 - κ * p_min * η₀) ^ n * (∑ i : ι, (x₀ i - xStar i) ^ 2) +
        (η₀ / (κ * p_min)) * (∑ i : ι, σ_sq i) := by
  let x := blockAsyncSA F η₀ S ξ x₀
  let act (k : ℕ) (i : ι) (ω : Ω) : ℝ := if i ∈ S k ω then 1 else 0
  have hact_sq (k : ℕ) (i : ι) (ω : Ω) : act k i ω ^ 2 = act k i ω := by
    dsimp [act]; split_ifs <;> norm_num
  have hact_bd (k : ℕ) (i : ι) (ω : Ω) : |act k i ω| ≤ 1 := by
    dsimp [act]; split_ifs <;> norm_num
  have hq_pos : ∀ i, 0 < q i := fun i ↦ lt_of_lt_of_le hp_min (hq_lb i)
  have hreg : ∀ k, (∀ i, StronglyMeasurable[ℱ k] (fun ω ↦ x k ω i)) ∧
      (∀ i, MemLp (fun ω ↦ x k ω i) 2 μ) := by
    intro k
    induction k with
    | zero => exact ⟨fun _ ↦ stronglyMeasurable_const, fun i ↦ memLp_const (x₀ i)⟩
    | succ k ih =>
      have hxk_m : StronglyMeasurable[ℱ (k + 1)] (x k) :=
        (stronglyMeasurable_pi_of_coords ih.1).mono (ℱ.mono (Nat.le_succ k))
      have hF_m : ∀ i, StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ F (x k ω) i) := fun i ↦
        ((continuous_apply i).comp hF_cont).comp_stronglyMeasurable hxk_m
      have hF_lp : ∀ i, MemLp (fun ω ↦ F (x k ω) i) 2 μ := by
        intro i
        have hsum_int : Integrable (fun ω ↦ ∑ j : ι, (x k ω j - xStar j) ^ 2) μ :=
          integrable_finsetSum _ fun j _ ↦ ((ih.2 j).sub (memLp_const _)).integrable_sq
        have hbound_sq : ∀ ω, ‖F (x k ω) i‖ ^ 2 ≤ L ^ 2 * ∑ j : ι, (x k ω j - xStar j) ^ 2 := by
          intro ω; rw [Real.norm_eq_abs, sq_abs]
          exact (Finset.single_le_sum (f := fun j ↦ (F (x k ω) j) ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hF_bound (x k ω))
        have hF_sq_int : Integrable (fun ω ↦ ‖F (x k ω) i‖ ^ 2) μ :=
          (hsum_int.const_mul (L ^ 2)).mono'
            ((((hF_m i).mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable)
            (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound_sq ω)
        exact (memLp_two_iff_integrable_sq
          ((hF_m i).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr
          (by simpa only [Real.norm_eq_abs, sq_abs] using hF_sq_int)
      have hξ_lp : ∀ i, MemLp (fun ω ↦ ξ k ω i) 2 μ := fun i ↦
        (memLp_two_iff_integrable_sq
          ((hξ_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable).mpr (hξ_sq k i)
      constructor
      · intro i
        change StronglyMeasurable[ℱ (k + 1)]
          (fun ω ↦ x k ω i - η₀ * act k i ω * (F (x k ω) i + ξ k ω i))
        exact ((ih.1 i).mono (ℱ.mono (Nat.le_succ k))).sub
          (((hS_m k i).const_mul η₀).mul ((hF_m i).add (hξ_m k i)))
      · intro i
        have hstep_lp : MemLp (fun ω ↦ act k i ω * (F (x k ω) i + ξ k ω i)) 2 μ :=
          memLp_two_of_bdd_mul (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
            (hact_bd k i) ((hF_lp i).add (hξ_lp i))
        have hmul_lp : MemLp (fun ω ↦ η₀ * (act k i ω * (F (x k ω) i + ξ k ω i))) 2 μ :=
          hstep_lp.const_mul η₀
        have heq : (fun ω ↦ x (k + 1) ω i) =
            fun ω ↦ x k ω i - η₀ * (act k i ω * (F (x k ω) i + ξ k ω i)) := by
          ext ω; dsimp [x, act]; ring
        rw [heq]
        exact (ih.2 i).sub hmul_lp
  have hF_lp_all : ∀ k i, MemLp (fun ω ↦ F (x k ω) i) 2 μ := by
    intro k i
    have hxk_m : StronglyMeasurable[ℱ k] (x k) := stronglyMeasurable_pi_of_coords (hreg k).1
    have hF_m : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω) i) :=
      ((continuous_apply i).comp hF_cont).comp_stronglyMeasurable hxk_m
    have hsum_int : Integrable (fun ω ↦ ∑ j : ι, (x k ω j - xStar j) ^ 2) μ :=
      integrable_finsetSum _ fun j _ ↦ (((hreg k).2 j).sub (memLp_const _)).integrable_sq
    have hbound_sq : ∀ ω, ‖F (x k ω) i‖ ^ 2 ≤ L ^ 2 * ∑ j : ι, (x k ω j - xStar j) ^ 2 := by
      intro ω; rw [Real.norm_eq_abs, sq_abs]
      exact (Finset.single_le_sum (f := fun j ↦ (F (x k ω) j) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)).trans (hF_bound (x k ω))
    have hF_sq_int : Integrable (fun ω ↦ ‖F (x k ω) i‖ ^ 2) μ :=
      (hsum_int.const_mul (L ^ 2)).mono'
        (((hF_m.mono (ℱ.le k)).norm.pow 2).aestronglyMeasurable)
        (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hbound_sq ω)
    exact (memLp_two_iff_integrable_sq ((hF_m.mono (ℱ.le k)).aestronglyMeasurable)).mpr
      (by simpa only [Real.norm_eq_abs, sq_abs] using hF_sq_int)
  have hξ_lp_all : ∀ k i, MemLp (fun ω ↦ ξ k ω i) 2 μ := fun k i ↦
    (memLp_two_iff_integrable_sq (((hξ_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)).mpr
      (hξ_sq k i)
  let V : ℕ → ℝ := fun k ↦ ∑ i : ι, (q i)⁻¹ * ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ
  have hrec (k : ℕ) : V (k + 1) ≤ (1 - κ * p_min * η₀) * V k + η₀ ^ 2 * ∑ i : ι, σ_sq i := by
    have hcoord (i : ι) :
        ∫ ω, (x (k + 1) ω i - xStar i) ^ 2 ∂μ ≤
          ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ -
            2 * η₀ * q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
            η₀ ^ 2 * (q i * ∫ ω, (F (x k ω) i) ^ 2 ∂μ + q i * σ_sq i) := by
      have hx_sub_lp : MemLp (fun ω ↦ x k ω i - xStar i) 2 μ := ((hreg k).2 i).sub (memLp_const _)
      have hact_ξ_lp : MemLp (fun ω ↦ act k i ω * ξ k ω i) 2 μ :=
        memLp_two_of_bdd_mul (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
          (hact_bd k i) (hξ_lp_all k i)
      have hpt_exact (ω : Ω) : (x (k + 1) ω i - xStar i) ^ 2 =
          (x k ω i - xStar i) ^ 2 -
            2 * η₀ * ((x k ω i - xStar i) * F (x k ω) i * act k i ω) -
            2 * η₀ * ((x k ω i - xStar i) * (act k i ω * ξ k ω i)) +
            η₀ ^ 2 * (act k i ω * (F (x k ω) i) ^ 2 +
              2 * F (x k ω) i * (act k i ω * ξ k ω i) +
              act k i ω * (ξ k ω i) ^ 2) := by
        have hstep : x (k + 1) ω i - xStar i =
            (x k ω i - xStar i) - η₀ * act k i ω * (F (x k ω) i + ξ k ω i) := by
          dsimp [x, act]; ring
        have ha2 := hact_sq k i ω
        rw [hstep]
        calc ((x k ω i - xStar i) - η₀ * act k i ω * (F (x k ω) i + ξ k ω i)) ^ 2
            = (x k ω i - xStar i) ^ 2 -
                2 * η₀ * ((x k ω i - xStar i) * F (x k ω) i * act k i ω) -
                2 * η₀ * ((x k ω i - xStar i) * (act k i ω * ξ k ω i)) +
                η₀ ^ 2 * (act k i ω ^ 2 * (F (x k ω) i + ξ k ω i) ^ 2) := by ring
          _ = (x k ω i - xStar i) ^ 2 -
                2 * η₀ * ((x k ω i - xStar i) * F (x k ω) i * act k i ω) -
                2 * η₀ * ((x k ω i - xStar i) * (act k i ω * ξ k ω i)) +
                η₀ ^ 2 * (act k i ω * (F (x k ω) i) ^ 2 +
                  2 * F (x k ω) i * (act k i ω * ξ k ω i) +
                  act k i ω * (ξ k ω i) ^ 2) := by rw [ha2]; ring
      have hi_dist : Integrable (fun ω ↦ (x k ω i - xStar i) ^ 2) μ := hx_sub_lp.integrable_sq
      have hxF_lp : Integrable (fun ω ↦ (x k ω i - xStar i) * F (x k ω) i) μ :=
        hx_sub_lp.integrable_mul (hF_lp_all k i)
      have hcross_F : Integrable (fun ω ↦ (x k ω i - xStar i) * F (x k ω) i * act k i ω) μ := by
        have h1 := integrable_of_bdd_mul (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
          (hact_bd k i) hxF_lp
        have heq : (fun ω ↦ act k i ω * ((x k ω i - xStar i) * F (x k ω) i)) =
            fun ω ↦ (x k ω i - xStar i) * F (x k ω) i * act k i ω := by
          ext ω; ring
        rwa [heq] at h1
      have hcross_ξ : Integrable (fun ω ↦ (x k ω i - xStar i) * (act k i ω * ξ k ω i)) μ :=
        hx_sub_lp.integrable_mul hact_ξ_lp
      have hFsq_act : Integrable (fun ω ↦ act k i ω * (F (x k ω) i) ^ 2) μ :=
        integrable_of_bdd_mul (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
          (hact_bd k i) ((hF_lp_all k i).integrable_sq)
      have hFξ_act : Integrable (fun ω ↦ F (x k ω) i * (act k i ω * ξ k ω i)) μ :=
        (hF_lp_all k i).integrable_mul hact_ξ_lp
      have hξsq_act : Integrable (fun ω ↦ act k i ω * (ξ k ω i) ^ 2) μ :=
        integrable_of_bdd_mul (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
          (hact_bd k i) (hξ_sq k i)
      have hxk_m : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω i - xStar i) :=
        ((hreg k).1 i).sub stronglyMeasurable_const
      have hFk_m : StronglyMeasurable[ℱ k] (fun ω ↦ F (x k ω) i) :=
        ((continuous_apply i).comp hF_cont).comp_stronglyMeasurable
          (stronglyMeasurable_pi_of_coords (hreg k).1)
      have hact_int : Integrable (fun ω ↦ act k i ω) μ :=
        Integrable.of_bound (((hS_m k i).mono (ℱ.le (k + 1))).aestronglyMeasurable)
          1 (ae_of_all _ fun ω ↦ by simpa [Real.norm_eq_abs] using hact_bd k i ω)
      have hact_ξ_int : Integrable (fun ω ↦ act k i ω * ξ k ω i) μ :=
        hact_ξ_lp.integrable one_le_two
      have hint_xFact : ∫ ω, (x k ω i - xStar i) * F (x k ω) i * act k i ω ∂μ =
          q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ := by
        have hp := condExp_mul_of_stronglyMeasurable_left (hxk_m.mul hFk_m)
          (g := fun ω ↦ act k i ω) hcross_F hact_int
        have hc1 : ∫ ω, (x k ω i - xStar i) * F (x k ω) i * act k i ω ∂μ =
            ∫ ω, μ[fun ω' ↦ (x k ω' i - xStar i) * F (x k ω') i * act k i ω' | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
        rw [hc1]
        have hce_eq :
            ∫ ω, μ[fun ω' ↦ (x k ω' i - xStar i) * F (x k ω') i * act k i ω' | ℱ k] ω ∂μ =
            ∫ ω, ((x k ω i - xStar i) * F (x k ω) i) * q i ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hp, hq_act k i] with ω hpω hqω
          change μ[fun ω' ↦ ((x k ω' i - xStar i) * F (x k ω') i) * act k i ω' | ℱ k] ω =
            ((x k ω i - xStar i) * F (x k ω) i) * μ[act k i | ℱ k] ω at hpω
          change μ[act k i | ℱ k] ω = q i at hqω
          rw [hpω, hqω]
        rw [hce_eq, integral_mul_const, mul_comm]
      have hint_xξ : ∫ ω, (x k ω i - xStar i) * (act k i ω * ξ k ω i) ∂μ = 0 := by
        have hp := condExp_mul_of_stronglyMeasurable_left hxk_m
          (g := fun ω ↦ act k i ω * ξ k ω i) hcross_ξ hact_ξ_int
        have hc1 : ∫ ω, (x k ω i - xStar i) * (act k i ω * ξ k ω i) ∂μ =
            ∫ ω, μ[fun ω' ↦ (x k ω' i - xStar i) * (act k i ω' * ξ k ω' i) | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
        rw [hc1]
        calc ∫ ω, μ[fun ω' ↦ (x k ω' i - xStar i) * (act k i ω' * ξ k ω' i) | ℱ k] ω ∂μ
            = ∫ _ : Ω, (0 : ℝ) ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [hp, hξ_zero k i] with ω hpω h0ω
              change μ[fun ω' ↦ (x k ω' i - xStar i) * (act k i ω' * ξ k ω' i) | ℱ k] ω =
                (x k ω i - xStar i) * μ[fun ω' ↦ act k i ω' * ξ k ω' i | ℱ k] ω at hpω
              change μ[fun ω' ↦ act k i ω' * ξ k ω' i | ℱ k] ω = 0 at h0ω
              rw [hpω, h0ω, mul_zero]
          _ = 0 := by simp
      have hint_Fξ : ∫ ω, F (x k ω) i * (act k i ω * ξ k ω i) ∂μ = 0 := by
        have hp := condExp_mul_of_stronglyMeasurable_left hFk_m
          (g := fun ω ↦ act k i ω * ξ k ω i) hFξ_act hact_ξ_int
        have hc1 : ∫ ω, F (x k ω) i * (act k i ω * ξ k ω i) ∂μ =
            ∫ ω, μ[fun ω' ↦ F (x k ω') i * (act k i ω' * ξ k ω' i) | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
        rw [hc1]
        calc ∫ ω, μ[fun ω' ↦ F (x k ω') i * (act k i ω' * ξ k ω' i) | ℱ k] ω ∂μ
            = ∫ _ : Ω, (0 : ℝ) ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [hp, hξ_zero k i] with ω hpω h0ω
              change μ[fun ω' ↦ F (x k ω') i * (act k i ω' * ξ k ω' i) | ℱ k] ω =
                F (x k ω) i * μ[fun ω' ↦ act k i ω' * ξ k ω' i | ℱ k] ω at hpω
              change μ[fun ω' ↦ act k i ω' * ξ k ω' i | ℱ k] ω = 0 at h0ω
              rw [hpω, h0ω, mul_zero]
          _ = 0 := by simp
      have hint_Fsq : ∫ ω, act k i ω * (F (x k ω) i) ^ 2 ∂μ =
          q i * ∫ ω, (F (x k ω) i) ^ 2 ∂μ := by
        have hFsq_eq : (fun ω ↦ act k i ω * (F (x k ω) i) ^ 2) =
            fun ω ↦ (F (x k ω) i) ^ 2 * act k i ω := by ext ω; ring
        have hFsq_act' : Integrable (fun ω ↦ (F (x k ω) i) ^ 2 * act k i ω) μ := by
          simpa only [← hFsq_eq] using hFsq_act
        have hp := condExp_mul_of_stronglyMeasurable_left (hFk_m.pow 2)
          (g := fun ω ↦ act k i ω) hFsq_act' hact_int
        have hc1 : ∫ ω, (F (x k ω) i) ^ 2 * act k i ω ∂μ =
            ∫ ω, μ[fun ω' ↦ (F (x k ω') i) ^ 2 * act k i ω' | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
        rw [hFsq_eq, hc1]
        have hce_eq : ∫ ω, μ[fun ω' ↦ (F (x k ω') i) ^ 2 * act k i ω' | ℱ k] ω ∂μ =
            ∫ ω, (F (x k ω) i) ^ 2 * q i ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hp, hq_act k i] with ω hpω hqω
          change μ[fun ω' ↦ (F (x k ω') i) ^ 2 * act k i ω' | ℱ k] ω =
            (F (x k ω) i) ^ 2 * μ[act k i | ℱ k] ω at hpω
          change μ[act k i | ℱ k] ω = q i at hqω
          rw [hpω, hqω]
        rw [hce_eq, integral_mul_const, mul_comm]
      have hint_ξsq : ∫ ω, act k i ω * (ξ k ω i) ^ 2 ∂μ ≤ q i * σ_sq i := by
        have hc1 : ∫ ω, act k i ω * (ξ k ω i) ^ 2 ∂μ =
            ∫ ω, μ[fun ω' ↦ act k i ω' * (ξ k ω' i) ^ 2 | ℱ k] ω ∂μ :=
          (integral_condExp (ℱ.le k)).symm
        rw [hc1]
        have hm := integral_mono_ae integrable_condExp (integrable_const (q i * σ_sq i))
          (hξ_var k i)
        simpa [act, integral_const] using hm
      let g_0 (ω : Ω) : ℝ := (x k ω i - xStar i) ^ 2
      let g_1 (ω : Ω) : ℝ := 2 * η₀ * ((x k ω i - xStar i) * F (x k ω) i * act k i ω)
      let g_2 (ω : Ω) : ℝ := 2 * η₀ * ((x k ω i - xStar i) * (act k i ω * ξ k ω i))
      let g_3 (ω : Ω) : ℝ := act k i ω * (F (x k ω) i) ^ 2
      let g_4 (ω : Ω) : ℝ := 2 * F (x k ω) i * (act k i ω * ξ k ω i)
      let g_5 (ω : Ω) : ℝ := act k i ω * (ξ k ω i) ^ 2
      have ig1 : Integrable g_1 μ := hcross_F.const_mul (2 * η₀)
      have ig2 : Integrable g_2 μ := hcross_ξ.const_mul (2 * η₀)
      have ig4 : Integrable g_4 μ := by
        have heq : g_4 = fun ω ↦ 2 * (F (x k ω) i * (act k i ω * ξ k ω i)) := by ext ω; ring
        rw [heq]; exact hFξ_act.const_mul 2
      have ig01 : Integrable (fun ω ↦ g_0 ω - g_1 ω) μ := hi_dist.sub ig1
      have ig012 : Integrable (fun ω ↦ g_0 ω - g_1 ω - g_2 ω) μ := ig01.sub ig2
      have ig34 : Integrable (fun ω ↦ g_3 ω + g_4 ω) μ := hFsq_act.add ig4
      have ig345 : Integrable (fun ω ↦ η₀ ^ 2 * (g_3 ω + g_4 ω + g_5 ω)) μ :=
        (ig34.add hξsq_act).const_mul (η₀ ^ 2)
      have hint_eq : ∫ ω, (x (k + 1) ω i - xStar i) ^ 2 ∂μ =
          ∫ ω, ((g_0 ω - g_1 ω - g_2 ω) + η₀ ^ 2 * (g_3 ω + g_4 ω + g_5 ω)) ∂μ :=
        integral_congr_ae (ae_of_all _ hpt_exact)
      have ha_all : ∫ ω, ((g_0 ω - g_1 ω - g_2 ω) + η₀ ^ 2 * (g_3 ω + g_4 ω + g_5 ω)) ∂μ =
          (∫ ω, (g_0 ω - g_1 ω - g_2 ω) ∂μ) + ∫ ω, η₀ ^ 2 * (g_3 ω + g_4 ω + g_5 ω) ∂μ :=
        integral_add ig012 ig345
      have ha_l1 : ∫ ω, (g_0 ω - g_1 ω - g_2 ω) ∂μ =
          (∫ ω, (g_0 ω - g_1 ω) ∂μ) - ∫ ω, g_2 ω ∂μ := integral_sub ig01 ig2
      have ha_l2 : ∫ ω, (g_0 ω - g_1 ω) ∂μ = (∫ ω, g_0 ω ∂μ) - ∫ ω, g_1 ω ∂μ :=
        integral_sub hi_dist ig1
      have ha_r1 : ∫ ω, η₀ ^ 2 * (g_3 ω + g_4 ω + g_5 ω) ∂μ =
          η₀ ^ 2 * ∫ ω, (g_3 ω + g_4 ω + g_5 ω) ∂μ := integral_const_mul _ _
      have ha_r2 : ∫ ω, (g_3 ω + g_4 ω + g_5 ω) ∂μ =
          (∫ ω, (g_3 ω + g_4 ω) ∂μ) + ∫ ω, g_5 ω ∂μ := integral_add ig34 hξsq_act
      have ha_r3 : ∫ ω, (g_3 ω + g_4 ω) ∂μ = (∫ ω, g_3 ω ∂μ) + ∫ ω, g_4 ω ∂μ :=
        integral_add hFsq_act ig4
      have eg1 : ∫ ω, g_1 ω ∂μ = 2 * η₀ * q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ := by
        rw [integral_const_mul (2 * η₀), hint_xFact]; ring
      have eg2 : ∫ ω, g_2 ω ∂μ = 0 := by
        rw [integral_const_mul (2 * η₀), hint_xξ, mul_zero]
      have eg4 : ∫ ω, g_4 ω ∂μ = 0 := by
        have heq : g_4 = fun ω ↦ 2 * (F (x k ω) i * (act k i ω * ξ k ω i)) := by ext ω; ring
        rw [heq, integral_const_mul, hint_Fξ, mul_zero]
      nlinarith [sq_nonneg η₀, hint_ξsq, hint_Fsq, hint_eq, ha_all, ha_l1, ha_l2, ha_r1, ha_r2,
        ha_r3]
    have hV_sum : V (k + 1) ≤ V k -
        2 * η₀ * ∑ i : ι, ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
        η₀ ^ 2 * ∑ i : ι, ∫ ω, (F (x k ω) i) ^ 2 ∂μ +
        η₀ ^ 2 * ∑ i : ι, σ_sq i := by
      dsimp [V]
      have h1 : ∑ i : ι, (q i)⁻¹ * ∫ ω, (x (k + 1) ω i - xStar i) ^ 2 ∂μ ≤
          ∑ i : ι, (q i)⁻¹ *
            (∫ ω, (x k ω i - xStar i) ^ 2 ∂μ -
              2 * η₀ * q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
              η₀ ^ 2 * (q i * ∫ ω, (F (x k ω) i) ^ 2 ∂μ + q i * σ_sq i)) :=
        Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (hcoord i) (inv_nonneg.mpr (hq_pos i).le)
      have hsimp : ∑ i : ι, (q i)⁻¹ *
            (∫ ω, (x k ω i - xStar i) ^ 2 ∂μ -
              2 * η₀ * q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
              η₀ ^ 2 * (q i * ∫ ω, (F (x k ω) i) ^ 2 ∂μ + q i * σ_sq i)) =
          (∑ i : ι, (q i)⁻¹ * ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ) -
            2 * η₀ * ∑ i : ι, ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
            η₀ ^ 2 * ∑ i : ι, ∫ ω, (F (x k ω) i) ^ 2 ∂μ +
            η₀ ^ 2 * ∑ i : ι, σ_sq i := by
        have hterm (i : ι) : (q i)⁻¹ *
              (∫ ω, (x k ω i - xStar i) ^ 2 ∂μ -
                2 * η₀ * q i * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
                η₀ ^ 2 * (q i * ∫ ω, (F (x k ω) i) ^ 2 ∂μ + q i * σ_sq i)) =
            (q i)⁻¹ * ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ -
              2 * η₀ * ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ +
              η₀ ^ 2 * ∫ ω, (F (x k ω) i) ^ 2 ∂μ +
              η₀ ^ 2 * σ_sq i := by
          have hqi : q i ≠ 0 := (hq_pos i).ne'
          field_simp; ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      exact h1.trans_eq hsimp
    let S_cur : ℝ := ∑ i : ι, ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ
    have hS_mono : κ * S_cur ≤ ∑ i : ι, ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ := by
      have hi_dist (i : ι) : Integrable (fun ω ↦ (x k ω i - xStar i) ^ 2) μ :=
        (((hreg k).2 i).sub (memLp_const _)).integrable_sq
      have hi_in (i : ι) : Integrable (fun ω ↦ (x k ω i - xStar i) * F (x k ω) i) μ :=
        (((hreg k).2 i).sub (memLp_const _)).integrable_mul (hF_lp_all k i)
      rw [show κ * S_cur = ∫ ω, κ * ∑ i : ι, (x k ω i - xStar i) ^ 2 ∂μ by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_dist i]]
      rw [show ∑ i : ι, ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ =
          ∫ ω, ∑ i : ι, (x k ω i - xStar i) * F (x k ω) i ∂μ by
        exact (integral_finsetSum _ fun i _ ↦ hi_in i).symm]
      refine integral_mono ((integrable_finsetSum _ fun i _ ↦ hi_dist i).const_mul κ)
        (integrable_finsetSum _ fun i _ ↦ hi_in i) fun ω ↦ ?_
      have hm := hmono (x k ω)
      refine hm.trans_eq (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    have hF_sq_int : ∑ i : ι, ∫ ω, (F (x k ω) i) ^ 2 ∂μ ≤ L ^ 2 * S_cur := by
      have hi_dist (i : ι) : Integrable (fun ω ↦ (x k ω i - xStar i) ^ 2) μ :=
        (((hreg k).2 i).sub (memLp_const _)).integrable_sq
      have hi_F (i : ι) : Integrable (fun ω ↦ (F (x k ω) i) ^ 2) μ :=
        (hF_lp_all k i).integrable_sq
      rw [show ∑ i : ι, ∫ ω, (F (x k ω) i) ^ 2 ∂μ =
          ∫ ω, ∑ i : ι, (F (x k ω) i) ^ 2 ∂μ by
        exact (integral_finsetSum _ fun i _ ↦ hi_F i).symm]
      rw [show L ^ 2 * S_cur = ∫ ω, L ^ 2 * ∑ i : ι, (x k ω i - xStar i) ^ 2 ∂μ by
        rw [integral_const_mul, integral_finsetSum _ fun i _ ↦ hi_dist i]]
      exact integral_mono (integrable_finsetSum _ fun i _ ↦ hi_F i)
        ((integrable_finsetSum _ fun i _ ↦ hi_dist i).const_mul (L ^ 2))
        (fun ω ↦ hF_bound (x k ω))
    have hS_V_lb : p_min * V k ≤ S_cur := by
      dsimp [V, S_cur]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hint_nn : 0 ≤ ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      have hcoef : p_min * (q i)⁻¹ ≤ 1 := (mul_inv_le_iff₀ (hq_pos i)).mpr (by linarith [hq_lb i])
      have h1 : p_min * ((q i)⁻¹ * ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ) =
          (p_min * (q i)⁻¹) * ∫ ω, (x k ω i - xStar i) ^ 2 ∂μ := by ring
      rw [h1]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hint_nn
    have hquad_step : -(2 * η₀ * (κ * S_cur)) + η₀ ^ 2 * (L ^ 2 * S_cur) ≤
        -(κ * p_min * η₀) * V k := by
      have hS_nn : 0 ≤ S_cur :=
        Finset.sum_nonneg fun i _ ↦ integral_nonneg fun _ ↦ sq_nonneg _
      have h1 : -(2 * η₀ * (κ * S_cur)) + η₀ ^ 2 * (L ^ 2 * S_cur) =
          (-2 * η₀ * κ + η₀ ^ 2 * L ^ 2) * S_cur := by ring
      have h2 : (-2 * η₀ * κ + η₀ ^ 2 * L ^ 2) * S_cur ≤ -(η₀ * κ) * S_cur := by
        have h3 : -2 * η₀ * κ + η₀ ^ 2 * L ^ 2 ≤ -(η₀ * κ) := by
          nlinarith [hstep1, hη₀.le]
        exact mul_le_mul_of_nonneg_right h3 hS_nn
      have h3 : -(η₀ * κ) * S_cur ≤ -(η₀ * κ) * (p_min * V k) := by
        have : 0 ≤ η₀ * κ := by positivity
        nlinarith [hS_V_lb]
      linarith
    have h1 : -(2 * η₀ * ∑ i : ι, ∫ ω, (x k ω i - xStar i) * F (x k ω) i ∂μ) ≤
        -(2 * η₀ * (κ * S_cur)) := by
      have := mul_le_mul_of_nonneg_left hS_mono (by positivity : 0 ≤ 2 * η₀)
      linarith
    have h2 : η₀ ^ 2 * ∑ i : ι, ∫ ω, (F (x k ω) i) ^ 2 ∂μ ≤ η₀ ^ 2 * (L ^ 2 * S_cur) :=
      mul_le_mul_of_nonneg_left hF_sq_int (sq_nonneg η₀)
    have h3 : (1 - κ * p_min * η₀) * V k = V k - κ * p_min * η₀ * V k := by ring
    linarith [hV_sum, h1, h2, hquad_step, h3]
  have hq_nn : 0 ≤ 1 - κ * p_min * η₀ := by linarith
  have hV_geom : ∀ k, V k ≤ (1 - κ * p_min * η₀) ^ k * V 0 +
      (η₀ / (κ * p_min)) * (∑ i : ι, σ_sq i) := by
    intro k
    induction k with
    | zero =>
      simp only [pow_zero, one_mul]
      have hσ_sum : 0 ≤ ∑ i : ι, σ_sq i := Finset.sum_nonneg fun i _ ↦ hσ_nn i
      have hden : 0 ≤ η₀ / (κ * p_min) := div_nonneg hη₀.le (mul_pos hκ hp_min).le
      exact le_add_of_nonneg_right (mul_nonneg hden hσ_sum)
    | succ k ih =>
      have hk := (hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq_nn) le_rfl)
      refine hk.trans_eq ?_
      have hk0 : κ ≠ 0 := hκ.ne'
      have hp0 : p_min ≠ 0 := hp_min.ne'
      have hη0 : η₀ ≠ 0 := hη₀.ne'
      field_simp; ring
  have hVn_lb : (∑ i : ι, ∫ ω, (x n ω i - xStar i) ^ 2 ∂μ) ≤ V n := by
    dsimp [V]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hint_nn : 0 ≤ ∫ ω, (x n ω i - xStar i) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef : 1 ≤ (q i)⁻¹ := (one_le_inv₀ (hq_pos i)).mpr (hq_ub i)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hcoef hint_nn
  have hV0_ub : V 0 ≤ (1 / p_min) * (∑ i : ι, (x₀ i - xStar i) ^ 2) := by
    dsimp [V]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h0_eq : ∫ ω, (x 0 ω i - xStar i) ^ 2 ∂μ = (x₀ i - xStar i) ^ 2 := by
      dsimp [x]; simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        smul_eq_mul, one_mul]
    rw [h0_eq]
    have hcoef : (q i)⁻¹ ≤ 1 / p_min := by rw [one_div]; exact inv_anti₀ hp_min (hq_lb i)
    exact mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
  have hgeom_n := (hVn_lb.trans (hV_geom n)).trans
    (add_le_add (mul_le_mul_of_nonneg_left hV0_ub (pow_nonneg hq_nn n)) le_rfl)
  exact hgeom_n.trans_eq (by ring)

end RandomActivationSA

end OptimizationDynamics.StochasticOptimization
