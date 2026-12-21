/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CorrelatedEquilibrium
public import OptimizationDynamics.LowerBound.CommunicationComplexity
import OptimizationDynamics.Meta.Provenance

/-!
# Sample Complexity of Equilibrium Computation (`9.18`)

This module formalizes upper and information-theoretic lower bounds for computing approximate
coarse correlated (`ε`-CCE), correlated (`ε`-CE), and mixed Nash (`ε`-Nash) equilibria in finite
normal-form games (reusing `Game.CorrelatedEquilibrium`, `Game.MixedExtension`, and
`LowerBound.CommunicationComplexity`):

1. **No-regret sample-complexity upper bounds (`[cesabianchi2006]`):**
   - `equilibrium_empirical_cce_upper_bound`: `O(max_i log |A_i| / ε²)` rounds suffice for the
     empirical distribution of play to be an `ε`-CCE whenever each player runs an external-regret
     learner with rate `C * √(log |A_i| / T)`.
   - `equilibrium_empirical_ce_upper_bound`: `O(max_i (|A_i| * log |A_i|) / ε²)` rounds suffice for
     the empirical distribution of play to be an `ε`-CE under swap-regret rate
     `C * √(|A_i| * log |A_i| / T)`.
   - `equilibrium_zerosum_nash_from_cce`: in any two-player zero-sum game, the marginal product of
     an `ε`-CCE is a `(2 * ε)`-Nash equilibrium of `mixedExtension ℓ`, giving
     `O(log(|A_1| * |A_2|) / ε²)` sample complexity for approximate Nash equilibria.
2. **Information-theoretic Le Cam lower bounds (`[bubeck2012]`):**
   - `equilibrium_nash_le_cam_lower_bound`: any learner outputting an `ε`-Nash equilibrium with
     probability `≥ 3 / 4` on both zero-sum Bernoulli games separated by gap `4 * ε` requires
     `T ≥ 1 / (512 * ε²)` samples (`Ω(1 / ε²)`).
   - `equilibrium_cce_le_cam_lower_bound`: the same `Ω(1 / ε²)` lower bound holds for computing
     an `ε`-CCE (and hence an `ε`-CE) under Bernoulli bandit sampling.
-/

@[expose] public section

open Finset OptimizationDynamics.GeneralMDP
open scoped BigOperators

namespace OptimizationDynamics.LowerBound

section UpperBounds

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

/-- **Empirical `ε`-CCE sample-complexity upper bound (`9.18`, [cesabianchi2006]).**
If a sequence of pure action profiles `a : ℕ → ∀ j, A j` achieves average external regret
`≤ C * √(log |A i| / T)` for every player `i`, then for any `ε > 0` and sample horizon
`T ≥ C² * log |A i| / ε²` (for all `i`), the empirical distribution `empiricalDistribution a T`
is an `ε`-coarse correlated equilibrium. This differs from [cesabianchi2006] by connecting
`IsApproxCoarseCorrelatedEquilibrium` directly to the explicit `O(log |A| / ε²)` horizon. -/
@[main_result, cite cesabianchi2006 "No-regret convergence to approximate CCE"
  (relation := adapted)]
theorem equilibrium_empirical_cce_upper_bound
    (ℓ : ι → (∀ j, A j) → ℝ) {C ε : ℝ} {T : ℕ}
    (_hC : 0 ≤ C) (hε : 0 < ε) (hT : 0 < T)
    (a : ℕ → ∀ j, A j)
    (hreg : ∀ i (b : A i),
      (∑ t ∈ range T, (ℓ i (a t) - ℓ i (Game.deviate (a t) i b))) ≤
        C * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (A i))))
    (hhorizon : ∀ i, C ^ 2 * Real.log (Fintype.card (A i)) / ε ^ 2 ≤ (T : ℝ)) :
    Game.IsApproxCoarseCorrelatedEquilibrium ℓ ε (Game.empiricalDistribution a T) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  refine (Game.isApproxCoarseCorrelatedEquilibrium_empiricalDistribution_iff a hT).mpr
    fun i b ↦ ?_
  have h1 := hreg i b
  have hbd : C * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (A i))) ≤ ε * (T : ℝ) := by
    have hh := hhorizon i
    have hmul : C ^ 2 * Real.log (Fintype.card (A i)) ≤ ε ^ 2 * (T : ℝ) := by
      have := mul_le_mul_of_nonneg_right hh (sq_nonneg ε)
      field_simp [hε.ne'] at this; linarith
    have hsq : (C * Real.sqrt ((T : ℝ) * Real.log (Fintype.card (A i)))) ^ 2 ≤
        (ε * (T : ℝ)) ^ 2 := by
      have hlog_nn : 0 ≤ Real.log (Fintype.card (A i)) := by
        have hpos : 0 < Fintype.card (A i) := Fintype.card_pos_iff.mpr ⟨b⟩
        exact Real.log_nonneg (by exact_mod_cast hpos)
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hT_pos.le hlog_nn), mul_pow]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hε.le hT_pos.le)
  exact h1.trans hbd

/-- **Empirical `ε`-CE sample-complexity upper bound (`9.18`, [cesabianchi2006]).**
If a sequence of pure action profiles `a : ℕ → ∀ j, A j` achieves cumulative swap regret
`≤ C * √(T * |A i| * log |A i|)` for every player `i`, then for any `ε > 0` and sample horizon
`T ≥ C² * |A i| * log |A i| / ε²` (for all `i`), the empirical distribution
`empiricalDistribution a T` is an `ε`-correlated equilibrium. This differs from [cesabianchi2006]
by phrasing the swap-regret bound directly as an `O(|A| log |A| / ε²)` sample complexity. -/
@[main_result, cite cesabianchi2006 "Swap-regret convergence to approximate CE"
  (relation := adapted)]
theorem equilibrium_empirical_ce_upper_bound
    (ℓ : ι → (∀ j, A j) → ℝ) {C ε : ℝ} {T : ℕ}
    (_hC : 0 ≤ C) (hε : 0 < ε) (hT : 0 < T)
    (a : ℕ → ∀ j, A j)
    (hswap : ∀ i (φ : A i → A i),
      (∑ t ∈ range T, (ℓ i (a t) - ℓ i (Game.deviate (a t) i (φ (a t i))))) ≤
        C * Real.sqrt ((T : ℝ) * (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i))))
    (hhorizon : ∀ i,
      C ^ 2 * (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) / ε ^ 2 ≤ (T : ℝ)) :
    Game.IsApproxCorrelatedEquilibrium ℓ ε (Game.empiricalDistribution a T) := by
  have hT_pos : (0 : ℝ) < T := by positivity
  refine ⟨Game.averageDistribution_mem (fun t ↦ Game.single_mem_simplex (a t)) hT, fun i φ ↦ ?_⟩
  have hsum_eq : ∀ g : (∀ j, A j) → ℝ,
      ∑ p, Game.empiricalDistribution a T p * g p =
        (T : ℝ)⁻¹ * ∑ t ∈ range T, g (a t) := fun g ↦ by
    simp only [Game.empiricalDistribution, Game.averageDistribution, mul_sum, sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun t _ ↦ ?_
    simp [Pi.single_apply, mul_ite, ite_mul]
  rw [hsum_eq, hsum_eq]
  have hbd : C * Real.sqrt ((T : ℝ) * (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i))) ≤
      ε * (T : ℝ) := by
    have hcard_nn : 0 ≤ (Fintype.card (A i) : ℝ) := Nat.cast_nonneg _
    have hlog_nn : 0 ≤ Real.log (Fintype.card (A i)) := by
      by_cases hemp : IsEmpty (A i)
      · simp [Fintype.card_eq_zero]
      · have hpos : 0 < Fintype.card (A i) := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hemp)
        exact Real.log_nonneg (by exact_mod_cast hpos)
    have hh := hhorizon i
    have hmul : C ^ 2 * (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)) ≤
        ε ^ 2 * (T : ℝ) := by
      have := mul_le_mul_of_nonneg_right hh (sq_nonneg ε)
      field_simp [hε.ne'] at this; linarith
    have hsq :
        (C * Real.sqrt ((T : ℝ) * (Fintype.card (A i) : ℝ) * Real.log (Fintype.card (A i)))) ^ 2 ≤
          (ε * (T : ℝ)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity), mul_pow]
      nlinarith
    exact le_of_sq_le_sq hsq (mul_nonneg hε.le hT_pos.le)
  have hstep := (hswap i φ).trans hbd
  have hsub : (∑ t ∈ range T, ℓ i (a t)) -
      (∑ t ∈ range T, ℓ i (Game.deviate (a t) i (φ (a t i)))) ≤ ε * (T : ℝ) := by
    rwa [← sum_sub_distrib]
  have hmul := mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hT_pos.le)
  rw [mul_sub, mul_comm ε (T : ℝ), ← mul_assoc, inv_mul_cancel₀ hT_pos.ne', one_mul] at hmul
  linarith

/-- **Two-player zero-sum approximate Nash from `ε`-CCE (`9.18`, [cesabianchi2006]).**
In any finite two-player zero-sum game with loss matrix `M : A₁ → A₂ → ℝ` (`ℓ 0 a = M a₀ a₁`,
`ℓ 1 a = -M a₀ a₁`), the pair of marginals `(μ₁, μ₂)` of any `ε`-CCE `μ` is a `(2 * ε)`-Nash
equilibrium of the zero-sum game (i.e., `max_{b₂} μ₁ᵀ M e_{b₂} - min_{b₁} e_{b₁}ᵀ M μ₂ ≤ 2 * ε`).
This differs from [cesabianchi2006] by giving the explicit finite-game marginalization proof
directly from `IsApproxCoarseCorrelatedEquilibrium`. -/
@[main_result, cite cesabianchi2006 "Zero-sum approximate Nash equilibrium from CCE marginals"
  (relation := adapted)]
theorem equilibrium_zerosum_nash_from_cce.{u} {A₁ A₂ : Type u}
    [Fintype A₁] [Fintype A₂]
    (M : A₁ → A₂ → ℝ) {ε : ℝ}
    {μ : (∀ j : Fin 2, Fin.cases A₁ (fun _ ↦ A₂) j) → ℝ}
    [∀ j : Fin 2, Fintype (Fin.cases A₁ (fun _ ↦ A₂) j)]
    (hcce : Game.IsApproxCoarseCorrelatedEquilibrium
      (fun i a ↦ if i = 0 then M (a 0) (a 1) else -M (a 0) (a 1)) ε μ) :
    let m₁ (x : A₁) : ℝ := ∑ y : A₂, μ (Fin.cases x (fun _ ↦ y))
    let m₂ (y : A₂) : ℝ := ∑ x : A₁, μ (Fin.cases x (fun _ ↦ y))
    m₁ ∈ simplex A₁ ∧ m₂ ∈ simplex A₂ ∧
      ∀ (b₁ : A₁) (b₂ : A₂),
        (∑ x : A₁, m₁ x * M x b₂) - (∑ y : A₂, m₂ y * M b₁ y) ≤ 2 * ε := by
  classical
  intro m₁ m₂
  let e : (∀ j : Fin 2, Fin.cases A₁ (fun _ ↦ A₂) j) ≃ A₁ × A₂ :=
    { toFun := fun a ↦ (a 0, a 1)
      invFun := fun p ↦ Fin.cases p.1 (fun _ ↦ p.2)
      left_inv := fun a ↦ by
        funext j; fin_cases j <;> rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have hsum_e : ∀ g : (∀ j : Fin 2, Fin.cases A₁ (fun _ ↦ A₂) j) → ℝ,
      ∑ a, g a = ∑ x : A₁, ∑ y : A₂, g (e.symm (x, y)) := fun g ↦ by
    have h1 := (Fintype.sum_equiv e.symm (fun p ↦ g (e.symm p)) g (fun _ ↦ rfl)).symm
    rwa [Fintype.sum_prod_type] at h1
  have hm₁_mem : m₁ ∈ simplex A₁ := by
    rw [mem_simplex]
    refine ⟨fun x ↦ sum_nonneg fun y _ ↦ Game.nonneg_of_mem_simplex hcce.1 _, ?_⟩
    have := Game.sum_eq_one_of_mem_simplex hcce.1
    rw [hsum_e] at this
    exact this
  have hm₂_mem : m₂ ∈ simplex A₂ := by
    rw [mem_simplex]
    refine ⟨fun y ↦ sum_nonneg fun x _ ↦ Game.nonneg_of_mem_simplex hcce.1 _, ?_⟩
    have := Game.sum_eq_one_of_mem_simplex hcce.1
    rw [hsum_e, sum_comm] at this
    exact this
  refine ⟨hm₁_mem, hm₂_mem, fun b₁ b₂ ↦ ?_⟩
  have h0 := hcce.2 0 b₁
  have h1 := hcce.2 1 b₂
  simp only [↓reduceIte, Fin.one_eq_zero_iff] at h0 h1
  rw [hsum_e, hsum_e] at h0 h1
  have hdev0 : ∀ x y, Game.deviate (e.symm (x, y)) 0 b₁ = e.symm (b₁, y) := fun x y ↦ by
    funext j; fin_cases j <;> rfl
  have hdev1 : ∀ x y, Game.deviate (e.symm (x, y)) 1 b₂ = e.symm (x, b₂) := fun x y ↦ by
    funext j; fin_cases j <;> rfl
  have h0' : (∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * M x y) ≤
      (∑ y : A₂, m₂ y * M b₁ y) + ε := by
    have hrhs : ∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * M b₁ y =
        ∑ y : A₂, m₂ y * M b₁ y := by
      rw [sum_comm]
      refine sum_congr rfl fun y _ ↦ ?_
      rw [← sum_mul]; rfl
    have hc0 : ∀ x y, e.symm (x, y) 0 = x := fun _ _ ↦ rfl
    have hc1 : ∀ x y, e.symm (x, y) 1 = y := fun _ _ ↦ rfl
    simp_rw [hdev0] at h0
    simpa only [hc0, hc1, hrhs] using h0
  have h1' : -(∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * M x y) ≤
      -(∑ x : A₁, m₁ x * M x b₂) + ε := by
    have hlhs : ∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * (-M x y) =
        -(∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * M x y) := by
      simp_rw [mul_neg, sum_neg_distrib]
    have hrhs : ∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * (-M x b₂) =
        -(∑ x : A₁, m₁ x * M x b₂) := by
      simp_rw [mul_neg, sum_neg_distrib, ← sum_mul]; rfl
    have hc0 : ∀ x y, e.symm (x, y) 0 = x := fun _ _ ↦ rfl
    have hc1 : ∀ x y, e.symm (x, y) 1 = y := fun _ _ ↦ rfl
    have h21 : ¬ ((2 : ℕ) = 1) := by decide
    have h1s := h1
    simp_rw [hdev1] at h1s
    have h1e : (∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * (-M x y)) ≤
        (∑ x : A₁, ∑ y : A₂, μ (e.symm (x, y)) * (-M x b₂)) + ε := by
      simpa only [hc0, hc1, h21, ↓reduceIte] using h1s
    rw [hlhs, hrhs] at h1e
    exact h1e
  linarith

end UpperBounds

section LowerBounds

/-- Two-action zero-sum game matrix parameterized by advantage `δ`: row 0 loses `δ` to row 1 in
every column (`M_δ 0 _ = 1/2 - δ`, `M_δ 1 _ = 1/2 + δ`). For `δ > 0`, every `ε`-Nash equilibrium
(with `δ > ε`) must play row `0` with probability strictly greater than `1/2`. -/
noncomputable def dominantRowMatrix (δ : ℝ) : Bool → Bool → ℝ
  | true, _ => 1 / 2 - δ
  | false, _ => 1 / 2 + δ

/-- Every `ε`-best-response mixed strategy for the row player in `dominantRowMatrix δ`
(with `δ > 2 * ε`) puts probability `> 1/2` on `true`. -/
lemma dominantRow_eps_best_response_gt_half {δ ε : ℝ} (hε : 0 ≤ ε) (hδε : 2 * ε < δ)
    {p : Bool → ℝ} (hp : p ∈ simplex Bool)
    (hbr : ∑ x : Bool, p x * dominantRowMatrix δ x true ≤
      dominantRowMatrix δ true true + ε) :
    1 / 2 < p true := by
  have hsum : p true + p false = 1 := by
    simpa [Fintype.sum_bool] using Game.sum_eq_one_of_mem_simplex hp
  have hf : p false = 1 - p true := by linarith
  simp only [Fintype.sum_bool, dominantRowMatrix, hf] at hbr
  nlinarith

/-- **Le Cam `Ω(1 / ε²)` sample-complexity lower bound for `ε`-Nash equilibria (`9.18`,
[bubeck2012]).**
Consider the two `2 × 2` zero-sum Bernoulli bandit games with mean payoff gaps `+4 ε` vs `-4 ε`
(`ε ∈ (0, 1 / 16]`). For any sample budget `T < 1 / (512 * ε²)` and ANY estimator
`alg : (Fin T → Bool) → (Bool → ℝ)` outputting a mixed strategy for player 1 from `T` i.i.d.
Bernoulli payoff samples, the worst-case failure probability of outputting an `ε`-Nash equilibrium
exceeds `1 / 4` (i.e., `max(P₊(not ε-Nash), P₋(not ε-Nash)) > 1 / 4`). This differs from
[bubeck2012] by proving the explicit finite-sample constant `1 / (512 * ε²)` via Pinsker and
`klDiv_prodLaw`. -/
@[main_result, cite bubeck2012 "Le Cam sample-complexity lower bound for approximate Nash"
  (relation := adapted)]
theorem equilibrium_nash_le_cam_lower_bound {ε : ℝ} {T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hT : (T : ℝ) < 1 / (512 * ε ^ 2))
    (alg : (Fin T → Bool) → (Bool → ℝ))
    (halg : ∀ s, alg s ∈ simplex Bool) :
    let δ : ℝ := 4 * ε
    let p := prodLaw (n := T) (bernoulliSym δ)
    let q := prodLaw (n := T) (bernoulliSym (-δ))
    let goodP (s : Fin T → Bool) : Bool :=
      decide (∑ x : Bool, alg s x * dominantRowMatrix δ x true ≤
        dominantRowMatrix δ true true + ε)
    let goodQ (s : Fin T → Bool) : Bool :=
      decide (∑ x : Bool, alg s x * dominantRowMatrix (-δ) x true ≤
        dominantRowMatrix (-δ) false true + ε)
    1 / 4 < max (∑ s with goodP s = false, p s) (∑ s with goodQ s = false, q s) := by
  intro δ p q goodP goodQ
  have hδ_pos : 0 < δ := by positivity
  have hδ_le : |δ| ≤ 1 / 4 := by rw [abs_of_pos hδ_pos]; linarith
  have hδ_lt : |δ| < 1 / 2 := lt_of_le_of_lt hδ_le (by norm_num)
  have hp_pos : ∀ s, 0 < p s := prodLaw_pos (bernoulliSym_pos hδ_lt)
  have hq_pos : ∀ s, 0 < q s := prodLaw_pos (bernoulliSym_pos (by rwa [abs_neg]))
  have hp_sum : ∑ s, p s = 1 := prodLaw_sum_eq_one (bernoulliSym_sum_eq_one δ)
  have hq_sum : ∑ s, q s = 1 := prodLaw_sum_eq_one (bernoulliSym_sum_eq_one (-δ))
  have hkl : klDiv p q < 1 / 2 := by
    rw [klDiv_prodLaw (bernoulliSym_pos hδ_lt) (bernoulliSym_sum_eq_one δ)
      (bernoulliSym_pos (by rwa [abs_neg]))]
    have h1 := (kl_div_bernoulli_sym_bound hδ_le).2
    have hsq : 16 * δ ^ 2 = 256 * ε ^ 2 := by simp only [δ]; ring
    calc (T : ℝ) * klDiv (bernoulliSym δ) (bernoulliSym (-δ))
        ≤ (T : ℝ) * (256 * ε ^ 2) := by
          rw [← hsq]; exact mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg T)
      _ < (1 / (512 * ε ^ 2)) * (256 * ε ^ 2) :=
          mul_lt_mul_of_pos_right hT (by positivity)
      _ = 1 / 2 := by field_simp [hε0.ne']; norm_num
  have htv : tvDist p q < 1 / 2 := by
    have hpin := tvDist_sq_le_half_klDiv hp_pos hp_sum hq_pos hq_sum
    have : tvDist p q ^ 2 < (1 / 2 : ℝ) ^ 2 := by linarith
    nlinarith [tvDist_nonneg p q]
  let test (s : Fin T → Bool) : Bool := decide (1 / 2 < alg s true)
  have hlc := le_cam_two_point_tv hp_sum hq_sum test
  have hp_sub : (∑ s with test s = false, p s) ≤ ∑ s with goodP s = false, p s := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ (hp_pos s).le
    intro s hs
    simp only [mem_filter, mem_univ, true_and, test, goodP, decide_eq_false_iff_not] at hs ⊢
    intro hbr
    exact hs (dominantRow_eps_best_response_gt_half hε0.le (by linarith : 2 * ε < δ) (halg s) hbr)
  have hq_sub : (∑ s with test s = true, q s) ≤ ∑ s with goodQ s = false, q s := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ (hq_pos s).le
    intro s hs
    simp only [mem_filter, mem_univ, true_and, test, goodQ, decide_eq_true_eq,
      decide_eq_false_iff_not] at hs ⊢
    intro hbr
    have hsum : alg s true + alg s false = 1 := by
      simpa [Fintype.sum_bool] using Game.sum_eq_one_of_mem_simplex (halg s)
    simp only [Fintype.sum_bool, dominantRowMatrix] at hbr
    nlinarith
  have hsum_gt : 1 / 2 < (∑ s with goodP s = false, p s) + (∑ s with goodQ s = false, q s) := by
    linarith
  linarith [le_max_left (∑ s with goodP s = false, p s) (∑ s with goodQ s = false, q s),
    le_max_right (∑ s with goodP s = false, p s) (∑ s with goodQ s = false, q s)]

/-- **Le Cam `Ω(1 / ε²)` sample-complexity lower bound for `ε`-CCE (`9.18`, [bubeck2012]).**
Any learner outputting a joint distribution `μ : (Fin 2 → Bool) → ℝ` from `T < 1 / (512 * ε²)`
i.i.d. Bernoulli payoff samples cannot achieve `ε`-CCE with probability `≥ 3 / 4` simultaneously on
both zero-sum games separated by gap `4 * ε` (and hence the same `Ω(1 / ε²)` lower bound holds for
`ε`-CE as well). This differs from [bubeck2012] by reducing directly to
`equilibrium_nash_le_cam_lower_bound` via row marginalization. -/
@[main_result, cite bubeck2012 "Le Cam sample-complexity lower bound for approximate CCE"
  (relation := adapted)]
theorem equilibrium_cce_le_cam_lower_bound {ε : ℝ} {T : ℕ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 16) (hT : (T : ℝ) < 1 / (512 * ε ^ 2))
    (alg : (Fin T → Bool) → (∀ _ : Fin 2, Bool) → ℝ)
    (halg : ∀ s, alg s ∈ simplex (∀ _ : Fin 2, Bool)) :
    let δ : ℝ := 4 * ε
    let p := prodLaw (n := T) (bernoulliSym δ)
    let q := prodLaw (n := T) (bernoulliSym (-δ))
    let cceP (s : Fin T → Bool) : Prop :=
      Game.IsApproxCoarseCorrelatedEquilibrium
        (fun i a ↦ if i = 0 then dominantRowMatrix δ (a 0) (a 1)
          else -dominantRowMatrix δ (a 0) (a 1)) ε (alg s)
    let cceQ (s : Fin T → Bool) : Prop :=
      Game.IsApproxCoarseCorrelatedEquilibrium
        (fun i a ↦ if i = 0 then dominantRowMatrix (-δ) (a 0) (a 1)
          else -dominantRowMatrix (-δ) (a 0) (a 1)) ε (alg s)
    haveI : ∀ s, Decidable (cceP s) := Classical.decPred _
    haveI : ∀ s, Decidable (cceQ s) := Classical.decPred _
    1 / 4 < max (∑ s with ¬ cceP s, p s) (∑ s with ¬ cceQ s, q s) := by
  classical
  intro δ p q cceP cceQ
  let marg (s : Fin T → Bool) (x : Bool) : ℝ :=
    ∑ y : Bool, alg s (Fin.cases x (fun _ ↦ y))
  have hmarg_mem : ∀ s, marg s ∈ simplex Bool := fun s ↦ by
    rw [mem_simplex]
    refine ⟨fun x ↦ sum_nonneg fun y _ ↦ Game.nonneg_of_mem_simplex (halg s) _, ?_⟩
    let e : (∀ _ : Fin 2, Bool) ≃ Bool × Bool :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun r ↦ Fin.cases r.1 (fun _ ↦ r.2)
        left_inv := fun a ↦ by funext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum := (Fintype.sum_equiv e.symm (fun r ↦ alg s (e.symm r)) (alg s)
      (fun _ ↦ rfl)).trans (Game.sum_eq_one_of_mem_simplex (halg s))
    rwa [Fintype.sum_prod_type] at hsum
  have hbase := equilibrium_nash_le_cam_lower_bound hε0 hε1 hT marg hmarg_mem
  have hsubP : (∑ s with decide (∑ x : Bool, marg s x * dominantRowMatrix δ x true ≤
      dominantRowMatrix δ true true + ε) = false, p s) ≤ ∑ s with ¬ cceP s, p s := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ (prodLaw_pos
      (bernoulliSym_pos (by rw [abs_of_pos (by positivity : 0 < δ)]; linarith)) s).le
    intro s hs
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not] at hs ⊢
    intro hc
    have h0 := hc.2 0 true
    simp only [↓reduceIte] at h0
    let e : (∀ _ : Fin 2, Bool) ≃ Bool × Bool :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun r ↦ Fin.cases r.1 (fun _ ↦ r.2)
        left_inv := fun a ↦ by funext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum_e : ∀ g : (∀ _ : Fin 2, Bool) → ℝ,
        ∑ a, g a = ∑ x : Bool, ∑ y : Bool, g (e.symm (x, y)) := fun g ↦ by
      have h1 := (Fintype.sum_equiv e.symm (fun r ↦ g (e.symm r)) g (fun _ ↦ rfl)).symm
      rwa [Fintype.sum_prod_type] at h1
    rw [hsum_e, hsum_e] at h0
    have hlhs : ∑ x : Bool, ∑ y : Bool,
        alg s (e.symm (x, y)) * dominantRowMatrix δ x y =
        ∑ x : Bool, marg s x * dominantRowMatrix δ x true := by
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [marg, sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      cases x <;> cases y <;> rfl
    have hrhs : ∑ x : Bool, ∑ y : Bool,
        alg s (e.symm (x, y)) * dominantRowMatrix δ true y =
        dominantRowMatrix δ true true := by
      have hconst : ∀ y : Bool, dominantRowMatrix δ true y = dominantRowMatrix δ true true :=
        fun y ↦ by cases y <;> rfl
      simp_rw [hconst, ← sum_mul]
      rw [← hsum_e, Game.sum_eq_one_of_mem_simplex (halg s), one_mul]
    have hdev0 : ∀ x y, Game.deviate (e.symm (x, y)) 0 true = e.symm (true, y) := fun x y ↦ by
      funext j; fin_cases j <;> rfl
    have h0' : (∑ x : Bool, marg s x * dominantRowMatrix δ x true) ≤
        dominantRowMatrix δ true true + ε := by
      have hc0 : ∀ x y : Bool, Fin.cases x (fun _ ↦ y) (0 : Fin 2) = x := fun _ _ ↦ rfl
      have hc1 : ∀ x y : Bool, Fin.cases x (fun _ ↦ y) (1 : Fin 2) = y := fun _ _ ↦ rfl
      rw [← hlhs, ← hrhs]
      simp_rw [hdev0] at h0
      simpa only [e, Equiv.coe_fn_symm_mk, hc0, hc1] using h0
    exact hs h0'
  have hsubQ : (∑ s with decide (∑ x : Bool, marg s x * dominantRowMatrix (-δ) x true ≤
      dominantRowMatrix (-δ) false true + ε) = false, q s) ≤ ∑ s with ¬ cceQ s, q s := by
    refine sum_le_sum_of_subset_of_nonneg ?_ fun s _ _ ↦ (prodLaw_pos
      (bernoulliSym_pos (by rw [abs_neg, abs_of_pos (by positivity : 0 < δ)]; linarith)) s).le
    intro s hs
    simp only [mem_filter, mem_univ, true_and, decide_eq_false_iff_not] at hs ⊢
    intro hc
    have h0 := hc.2 0 false
    simp only [↓reduceIte] at h0
    let e : (∀ _ : Fin 2, Bool) ≃ Bool × Bool :=
      { toFun := fun a ↦ (a 0, a 1)
        invFun := fun r ↦ Fin.cases r.1 (fun _ ↦ r.2)
        left_inv := fun a ↦ by funext j; fin_cases j <;> rfl
        right_inv := fun ⟨_, _⟩ ↦ rfl }
    have hsum_e : ∀ g : (∀ _ : Fin 2, Bool) → ℝ,
        ∑ a, g a = ∑ x : Bool, ∑ y : Bool, g (e.symm (x, y)) := fun g ↦ by
      have h1 := (Fintype.sum_equiv e.symm (fun r ↦ g (e.symm r)) g (fun _ ↦ rfl)).symm
      rwa [Fintype.sum_prod_type] at h1
    rw [hsum_e, hsum_e] at h0
    have hlhs : ∑ x : Bool, ∑ y : Bool,
        alg s (e.symm (x, y)) * dominantRowMatrix (-δ) x y =
        ∑ x : Bool, marg s x * dominantRowMatrix (-δ) x true := by
      refine sum_congr rfl fun x _ ↦ ?_
      simp only [marg, sum_mul]
      refine sum_congr rfl fun y _ ↦ ?_
      cases x <;> cases y <;> rfl
    have hrhs : ∑ x : Bool, ∑ y : Bool,
        alg s (e.symm (x, y)) * dominantRowMatrix (-δ) false y =
        dominantRowMatrix (-δ) false true := by
      have hconst : ∀ y : Bool, dominantRowMatrix (-δ) false y =
          dominantRowMatrix (-δ) false true := fun y ↦ by cases y <;> rfl
      simp_rw [hconst, ← sum_mul]
      rw [← hsum_e, Game.sum_eq_one_of_mem_simplex (halg s), one_mul]
    have hdev0 : ∀ x y, Game.deviate (e.symm (x, y)) 0 false = e.symm (false, y) := fun x y ↦ by
      funext j; fin_cases j <;> rfl
    have h0' : (∑ x : Bool, marg s x * dominantRowMatrix (-δ) x true) ≤
        dominantRowMatrix (-δ) false true + ε := by
      have hc0 : ∀ x y : Bool, Fin.cases x (fun _ ↦ y) (0 : Fin 2) = x := fun _ _ ↦ rfl
      have hc1 : ∀ x y : Bool, Fin.cases x (fun _ ↦ y) (1 : Fin 2) = y := fun _ _ ↦ rfl
      rw [← hlhs, ← hrhs]
      simp_rw [hdev0] at h0
      simpa only [e, Equiv.coe_fn_symm_mk, hc0, hc1] using h0
    exact hs h0'
  exact lt_of_lt_of_le hbase (max_le_max hsubP hsubQ)

end LowerBounds

end OptimizationDynamics.LowerBound
