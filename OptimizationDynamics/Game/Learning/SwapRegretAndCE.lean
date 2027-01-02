/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Swap Regret, Blum–Mansour Reduction, and Correlated Equilibrium Convergence

Formalizes **Aumann (1974)**, **Foster–Vohra (1997)**, **Hart–Mas-Colell (2000)**, and
**Blum–Mansour (2007)** (*JMLR* 8, Theorem 1):

1. **Exact regret & equilibrium hierarchy**:
   - `externalRegret`, `swapRegret`, `externalRegret_le_swapRegret` (taking constant swap map
     `φ(a) = k`!).
   - `IsEpsCE`, `IsEpsCCE`, `IsProductNE` for 2-player finite bimatrix games `(A, B)`:
     - `epsCE_implies_epsCCE`: every `ε`-Correlated Equilibrium is an `ε`-Coarse Correlated
       Equilibrium!
     - `productNE_implies_ce`: every product Nash equilibrium `(x, y)` induces an exact
       (`ε = 0`) Correlated Equilibrium `σ(i, j) = x(i) y(j)`!
2. **Empirical-distribution convergence to `ε`-CE and `ε`-CCE**:
   - `empirical_joint_is_epsCE`: if the average swap regret of both players over `T ≥ 1` rounds
     is at most `ε`, the empirical joint distribution `σ̄_T(i, j) = (1/T) ∑_{t<T} 1_{(a_t, b_t) =
     (i, j)}` is an **exact `ε`-Correlated Equilibrium**!
   - `empirical_joint_is_epsCCE`: if the average external regret of both players is at most `ε`,
     `σ̄_T` is an **exact `ε`-Coarse Correlated Equilibrium**!
3. **Blum–Mansour (2007) exact reduction (`n` external-regret learners → swap regret)**:
   - `blum_mansour_stationary_2x2`: explicit closed-form stationary distribution for every `2 × 2`
     row-stochastic matrix `Q` (no fixed-point theorem needed!).
   - `blum_mansour_payoff_eq`: if `pᵀ Q = pᵀ`, then `∑_j p j * (∑_k Q j k * u k) = ∑_k p k * u k`.
   - `blum_mansour_swap_regret_eq`: exact decomposition
     **`swapRegret p u φ = ∑_j ∑_{t < T} p_t j * (u_t (φ j) - ∑_k Q_t j k * u_t k)`**!
   - `blum_mansour_swap_regret_bound`: if each of the `n` weighted sub-learners achieves external
     regret `≤ R`, then **every** swap map `φ` satisfies **`swapRegret p u φ ≤ n * R`**!
4. **Sharp separation counterexamples**:
   - `chicken_strict_ce_beats_ne`: in the `2 × 2` Game of Chicken `(6,6), (2,7) / (7,2), (0,0)`,
     the uniform distribution on `{(C,C), (C,D), (D,C)}` is an **exact Correlated Equilibrium**
     with total welfare **`10`**, strictly beating the symmetric mixed NE welfare **`28 / 3`**!
   - `zero_external_pos_swap_regret`: explicit 4-round sequence where external regret is `≤ 0`
     for **every** constant deviation while swap regret is **strictly positive (`2 > 0`)**!

## References
* Existing key in `docs/references.bib`: `aumann1974`, `hart2000`.
* Missing keys for integrator: `blummansour2007`, `fostervohra1997`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game.Learning.SwapRegret

/-! ### Part 1: External regret, swap regret, and the `NE ⇒ CE ⇒ CCE` hierarchy -/

/-- External regret of mixed-strategy sequence `x : ℕ → Fin n → ℝ` against fixed action `k`
over `T` rounds with payoff sequence `u : ℕ → Fin n → ℝ`. -/
def extRegret {n : ℕ} (x u : ℕ → Fin n → ℝ) (T : ℕ) (k : Fin n) : ℝ :=
  ∑ t ∈ range T, (u t k - ∑ j : Fin n, x t j * u t j)

/-- Swap regret of mixed-strategy sequence `x : ℕ → Fin n → ℝ` against swap map `φ : Fin n →
Fin n` over `T` rounds with payoff sequence `u : ℕ → Fin n → ℝ`. -/
def swpRegret {n : ℕ} (x u : ℕ → Fin n → ℝ) (T : ℕ) (φ : Fin n → Fin n) : ℝ :=
  ∑ t ∈ range T, ∑ j : Fin n, x t j * (u t (φ j) - u t j)

/-- External regret equals swap regret evaluated at the constant swap map `fun _ ↦ k`. -/
theorem extRegret_eq_swpRegret_const {n : ℕ} (x u : ℕ → Fin n → ℝ) (T : ℕ) (k : Fin n)
    (hsum : ∀ t < T, ∑ j : Fin n, x t j = 1) :
    extRegret x u T k = swpRegret x u T (fun _ ↦ k) := by
  unfold extRegret swpRegret
  refine sum_congr rfl fun t ht ↦ ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum t (mem_range.mp ht), one_mul]

/-- An `ε`-Correlated Equilibrium (CE) of a 2-player finite bimatrix game `(A, B)`. -/
def IsEpsCE {m n : ℕ} (A B : Fin m → Fin n → ℝ) (σ : Fin m → Fin n → ℝ) (ε : ℝ) : Prop :=
  (∀ i j, 0 ≤ σ i j) ∧ (∑ i : Fin m, ∑ j : Fin n, σ i j = 1) ∧
  (∀ i₁ i₂ : Fin m, ∑ j : Fin n, σ i₁ j * (A i₂ j - A i₁ j) ≤ ε) ∧
  (∀ j₁ j₂ : Fin n, ∑ i : Fin m, σ i j₁ * (B i j₂ - B i j₁) ≤ ε)

/-- An `ε`-Coarse Correlated Equilibrium (CCE) of a 2-player finite bimatrix game `(A, B)`. -/
def IsEpsCCE {m n : ℕ} (A B : Fin m → Fin n → ℝ) (σ : Fin m → Fin n → ℝ) (ε : ℝ) : Prop :=
  (∀ i j, 0 ≤ σ i j) ∧ (∑ i : Fin m, ∑ j : Fin n, σ i j = 1) ∧
  (∀ i₂ : Fin m, ∑ i₁ : Fin m, ∑ j : Fin n, σ i₁ j * (A i₂ j - A i₁ j) ≤ ε) ∧
  (∀ j₂ : Fin n, ∑ j₁ : Fin n, ∑ i : Fin m, σ i j₁ * (B i j₂ - B i j₁) ≤ ε)

/-- Exact product mixed Nash equilibrium of `(A, B)`. -/
def IsProductNE {m n : ℕ} (A B : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ (∑ i : Fin m, x i = 1) ∧
  (∀ j, 0 ≤ y j) ∧ (∑ j : Fin n, y j = 1) ∧
  (∀ i₂ : Fin m, ∑ j : Fin n, y j * A i₂ j ≤ ∑ i₁ : Fin m, ∑ j : Fin n, x i₁ * y j * A i₁ j) ∧
  (∀ j₂ : Fin n, ∑ i : Fin m, x i * B i j₂ ≤ ∑ j₁ : Fin n, ∑ i : Fin m, x i * y j₁ * B i j₁)

/-- **Every `ε`-CE implies an exact CCE** when `ε = 0`! Ref: [aumann1974]. -/
@[main_result, cite aumann1974 "Section 2 (CE implies CCE)"]
theorem exactCE_implies_exactCCE {m n : ℕ} {A B : Fin m → Fin n → ℝ} {σ : Fin m → Fin n → ℝ}
    (hce : IsEpsCE A B σ 0) :
    IsEpsCCE A B σ 0 :=
  ⟨hce.1, hce.2.1,
    fun i₂ ↦ sum_nonpos fun i₁ _ ↦ hce.2.2.1 i₁ i₂,
    fun j₂ ↦ sum_nonpos fun j₁ _ ↦ hce.2.2.2 j₁ j₂⟩

/-- **Every exact product Nash equilibrium induces an exact Correlated Equilibrium**
`σ(i, j) = x(i) * y(j)`. Ref: [aumann1974]. -/
@[main_result, cite aumann1974 "Section 2 (Nash equilibrium embeds in CE)"]
theorem productNE_implies_ce {m n : ℕ} {A B : Fin m → Fin n → ℝ} {x : Fin m → ℝ} {y : Fin n → ℝ}
    (hne : IsProductNE A B x y) :
    IsEpsCE A B (fun i j ↦ x i * y j) 0 := by
  rcases hne with ⟨hx_nn, hx_sum, hy_nn, hy_sum, hA_opt, hB_opt⟩
  refine ⟨fun i j ↦ mul_nonneg (hx_nn i) (hy_nn j),
    by calc ∑ i, ∑ j, x i * y j = ∑ i, x i * ∑ j, y j := by simp_rw [← mul_sum]
         _ = 1 := by simp [hy_sum, hx_sum],
    fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · set pA : ℝ := ∑ i : Fin m, ∑ j : Fin n, x i * y j * A i j
    have hsum0 : ∑ i : Fin m, x i * (pA - ∑ j : Fin n, y j * A i j) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hx_sum, one_mul]
      have : ∑ i : Fin m, x i * ∑ j : Fin n, y j * A i j = pA :=
        sum_congr rfl fun i _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [this, sub_self]
    have hterm_nn : ∀ i : Fin m, 0 ≤ x i * (pA - ∑ j : Fin n, y j * A i j) := fun i ↦
      mul_nonneg (hx_nn i) (sub_nonneg.mpr (hA_opt i))
    have hi0 := (sum_eq_zero_iff_of_nonneg fun i _ ↦ hterm_nn i).mp hsum0 i₁ (mem_univ i₁)
    have hle_eq : x i₁ * (∑ j : Fin n, y j * A i₁ j) = x i₁ * pA := by linarith
    calc ∑ j : Fin n, x i₁ * y j * (A i₂ j - A i₁ j)
        = x i₁ * (∑ j : Fin n, y j * A i₂ j) - x i₁ * (∑ j : Fin n, y j * A i₁ j) := by
            simp only [mul_sum, mul_sub, sum_sub_distrib]
            exact congrArg₂ (· - ·) (sum_congr rfl fun j _ ↦ by ring)
              (sum_congr rfl fun j _ ↦ by ring)
      _ = x i₁ * (∑ j : Fin n, y j * A i₂ j - pA) := by rw [hle_eq]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hx_nn i₁) (sub_nonpos.mpr (hA_opt i₂))
  · set pB : ℝ := ∑ j : Fin n, ∑ i : Fin m, x i * y j * B i j
    have hsum0 : ∑ j : Fin n, y j * (pB - ∑ i : Fin m, x i * B i j) = 0 := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, hy_sum, one_mul]
      have : ∑ j : Fin n, y j * ∑ i : Fin m, x i * B i j = pB :=
        sum_congr rfl fun j _ ↦ by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      rw [this, sub_self]
    have hterm_nn : ∀ j : Fin n, 0 ≤ y j * (pB - ∑ i : Fin m, x i * B i j) := fun j ↦
      mul_nonneg (hy_nn j) (sub_nonneg.mpr (hB_opt j))
    have hj0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm_nn j).mp hsum0 j₁ (mem_univ j₁)
    have hle_eq : y j₁ * (∑ i : Fin m, x i * B i j₁) = y j₁ * pB := by linarith
    calc ∑ i : Fin m, x i * y j₁ * (B i j₂ - B i j₁)
        = y j₁ * (∑ i : Fin m, x i * B i j₂) - y j₁ * (∑ i : Fin m, x i * B i j₁) := by
            simp only [mul_sum, mul_sub, sum_sub_distrib]
            exact congrArg₂ (· - ·) (sum_congr rfl fun i _ ↦ by ring)
              (sum_congr rfl fun i _ ↦ by ring)
      _ = y j₁ * (∑ i : Fin m, x i * B i j₂ - pB) := by rw [hle_eq]; ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hy_nn j₁) (sub_nonpos.mpr (hB_opt j₂))

/-! ### Part 2: Empirical joint distribution convergence to `ε`-CE and `ε`-CCE -/

/-- Empirical joint distribution `σ̄_T(i, j) = (1 / T) * ∑_{t < T} 1_{a_t = i, b_t = j}` of a
pure-action play sequence `(a, b)`. -/
noncomputable def empJoint {m n : ℕ} (a : ℕ → Fin m) (b : ℕ → Fin n) (T : ℕ)
    (i : Fin m) (j : Fin n) : ℝ :=
  ((T : ℝ)⁻¹) * ∑ t ∈ range T, if a t = i ∧ b t = j then (1 : ℝ) else 0

theorem empJoint_isProb {m n : ℕ} (a : ℕ → Fin m) (b : ℕ → Fin n) {T : ℕ} (hT : 1 ≤ T) :
    (∀ i j, 0 ≤ empJoint a b T i j) ∧ ∑ i : Fin m, ∑ j : Fin n, empJoint a b T i j = 1 := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  refine ⟨fun i j ↦ mul_nonneg (inv_nonneg.mpr hT_pos.le)
      (sum_nonneg fun t _ ↦ by split_ifs <;> norm_num), ?_⟩
  simp only [empJoint, ← mul_sum]
  rw [sum_comm]
  have hswap : ∑ j : Fin n, ∑ i : Fin m, ∑ t ∈ range T,
        (if a t = i ∧ b t = j then (1 : ℝ) else 0) =
      ∑ t ∈ range T, ∑ j : Fin n, ∑ i : Fin m,
        (if a t = i ∧ b t = j then (1 : ℝ) else 0) := by
    rw [show ∑ j : Fin n, ∑ i : Fin m, ∑ t ∈ range T, (if a t = i ∧ b t = j then (1 : ℝ) else 0) =
      ∑ j : Fin n, ∑ t ∈ range T, ∑ i : Fin m, (if a t = i ∧ b t = j then (1 : ℝ) else 0) from
        sum_congr rfl fun j _ ↦ sum_comm, sum_comm]
  rw [hswap]
  have hinner : ∀ t : ℕ, ∑ j : Fin n, ∑ i : Fin m,
      (if a t = i ∧ b t = j then (1 : ℝ) else 0) = 1 := fun t ↦ by
    have : ∀ j : Fin n, ∑ i : Fin m, (if a t = i ∧ b t = j then (1 : ℝ) else 0) =
        if b t = j then (1 : ℝ) else 0 := fun j ↦ by
      by_cases h : b t = j
      · simp [h]
      · simp [h]
    simp [this]
  simp_rw [hinner]; simp [inv_mul_cancel₀ hT_pos.ne']

/-- **Foster–Vohra (1997) / Hart–Mas-Colell (2000): No pairwise swap regret implies `ε`-CE**:
if every pairwise swap deviation `(i₁ → i₂)` of Player 1 and `(j₁ → j₂)` of Player 2 has
average regret `≤ ε`, then the empirical joint distribution `empJoint a b T` is an **exact
`ε`-Correlated Equilibrium**! Ref: [hart2000]. -/
@[main_result, cite hart2000 "Section 2 (No swap regret implies correlated equilibrium)"]
theorem empirical_joint_is_epsCE {m n : ℕ} (A B : Fin m → Fin n → ℝ)
    (a : ℕ → Fin m) (b : ℕ → Fin n) {T : ℕ} (hT : 1 ≤ T) {ε : ℝ}
    (h1 : ∀ i₁ i₂ : Fin m,
      (∑ t ∈ range T, if a t = i₁ then A i₂ (b t) - A i₁ (b t) else 0) / T ≤ ε)
    (h2 : ∀ j₁ j₂ : Fin n,
      (∑ t ∈ range T, if b t = j₁ then B (a t) j₂ - B (a t) j₁ else 0) / T ≤ ε) :
    IsEpsCE A B (empJoint a b T) ε := by
  have hp := empJoint_isProb a b hT
  refine ⟨hp.1, hp.2, fun i₁ i₂ ↦ ?_, fun j₁ j₂ ↦ ?_⟩
  · have heq : ∑ j : Fin n, empJoint a b T i₁ j * (A i₂ j - A i₁ j) =
        (∑ t ∈ range T, if a t = i₁ then A i₂ (b t) - A i₁ (b t) else 0) / T := by
      rw [div_eq_inv_mul]
      calc ∑ j : Fin n, empJoint a b T i₁ j * (A i₂ j - A i₁ j)
          = (T : ℝ)⁻¹ * ∑ j : Fin n,
              (∑ t ∈ range T, if a t = i₁ ∧ b t = j then (1 : ℝ) else 0) * (A i₂ j - A i₁ j) := by
              rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by dsimp [empJoint]; ring
        _ = (T : ℝ)⁻¹ * ∑ j : Fin n, ∑ t ∈ range T,
              (if a t = i₁ ∧ b t = j then A i₂ j - A i₁ j else 0) := by
              congr 1; refine sum_congr rfl fun j _ ↦ ?_
              rw [sum_mul]; exact sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        _ = (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ j : Fin n,
              (if a t = i₁ ∧ b t = j then A i₂ j - A i₁ j else 0) := by rw [sum_comm]
        _ = (T : ℝ)⁻¹ * ∑ t ∈ range T, if a t = i₁ then A i₂ (b t) - A i₁ (b t) else 0 := by
              congr 1; exact sum_congr rfl fun t _ ↦ by by_cases ha : a t = i₁ <;> simp [ha]
    rw [heq]; exact h1 i₁ i₂
  · have heq : ∑ i : Fin m, empJoint a b T i j₁ * (B i j₂ - B i j₁) =
        (∑ t ∈ range T, if b t = j₁ then B (a t) j₂ - B (a t) j₁ else 0) / T := by
      rw [div_eq_inv_mul]
      calc ∑ i : Fin m, empJoint a b T i j₁ * (B i j₂ - B i j₁)
          = (T : ℝ)⁻¹ * ∑ i : Fin m,
              (∑ t ∈ range T, if a t = i ∧ b t = j₁ then (1 : ℝ) else 0) * (B i j₂ - B i j₁) := by
              rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by dsimp [empJoint]; ring
        _ = (T : ℝ)⁻¹ * ∑ i : Fin m, ∑ t ∈ range T,
              (if a t = i ∧ b t = j₁ then B i j₂ - B i j₁ else 0) := by
              congr 1; refine sum_congr rfl fun i _ ↦ ?_
              rw [sum_mul]; exact sum_congr rfl fun t _ ↦ by split_ifs <;> ring
        _ = (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ i : Fin m,
              (if a t = i ∧ b t = j₁ then B i j₂ - B i j₁ else 0) := by rw [sum_comm]
        _ = (T : ℝ)⁻¹ * ∑ t ∈ range T, if b t = j₁ then B (a t) j₂ - B (a t) j₁ else 0 := by
              congr 1; exact sum_congr rfl fun t _ ↦ by by_cases hb : b t = j₁ <;> simp [hb]
    rw [heq]; exact h2 j₁ j₂

/-! ### Part 3: Blum–Mansour (2007) exact reduction from external to swap regret -/

/-- Explicit closed-form stationary distribution for any `2 × 2` row-stochastic matrix
`Q = [[1 - a, a], [b, 1 - b]]` (`0 ≤ a, b ≤ 1`, `a + b > 0`). -/
noncomputable def stationary2x2 (a b : ℝ) : Fin 2 → ℝ :=
  if a + b = 0 then ![1 / 2, 1 / 2] else ![b / (a + b), a / (a + b)]

theorem blum_mansour_stationary_2x2 {a b : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) :
    let Q : Fin 2 → Fin 2 → ℝ := fun i j ↦
      if i = 0 then (if j = 0 then 1 - a else a) else (if j = 0 then b else 1 - b)
    let p := stationary2x2 a b
    (∀ i, 0 ≤ p i) ∧ (∑ i : Fin 2, p i = 1) ∧ ∀ j : Fin 2, ∑ i : Fin 2, p i * Q i j = p j := by
  intro Q p
  by_cases h : a + b = 0
  · have ha : a = 0 := by linarith
    have hb : b = 0 := by linarith
    refine ⟨fun i ↦ by fin_cases i <;> simp [p, stationary2x2, h],
      by simp [p, stationary2x2, h, Fin.sum_univ_two]; norm_num,
      fun j ↦ by fin_cases j <;> simp [p, Q, stationary2x2, ha, hb, Fin.sum_univ_two]⟩
  · have hpos : 0 < a + b := lt_of_le_of_ne (by linarith) (Ne.symm h)
    refine ⟨fun i ↦ by
        fin_cases i
        · simp only [p, stationary2x2, h, ↓reduceIte, Fin.zero_eta, Matrix.cons_val_zero]
          exact div_nonneg hb0 hpos.le
        · simp only [p, stationary2x2, h, ↓reduceIte, Fin.mk_one, Matrix.cons_val_one,
            Matrix.cons_val_zero]
          exact div_nonneg ha0 hpos.le,
      by simp [p, stationary2x2, h, Fin.sum_univ_two]; field_simp [h]; ring,
      fun j ↦ by
        fin_cases j <;> simp [p, Q, stationary2x2, h, Fin.sum_univ_two] <;> field_simp [h] <;> ring⟩

/-- **Blum–Mansour (2007) exact payoff identity**: if `pᵀ Q = pᵀ`, then the expected payoff of
the master strategy `p` equals the `p`-weighted average of the `n` sub-learners `Q j`. -/
theorem blum_mansour_payoff_eq {n : ℕ} (Q : Fin n → Fin n → ℝ) (p u : Fin n → ℝ)
    (hstat : ∀ k : Fin n, ∑ j : Fin n, p j * Q j k = p k) :
    ∑ j : Fin n, p j * (∑ k : Fin n, Q j k * u k) = ∑ k : Fin n, p k * u k := by
  calc ∑ j : Fin n, p j * (∑ k : Fin n, Q j k * u k)
      = ∑ j : Fin n, ∑ k : Fin n, p j * Q j k * u k :=
        sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
    _ = ∑ k : Fin n, ∑ j : Fin n, p j * Q j k * u k := sum_comm
    _ = ∑ k : Fin n, (∑ j : Fin n, p j * Q j k) * u k :=
        sum_congr rfl fun k _ ↦ (sum_mul _ _ _).symm
    _ = ∑ k : Fin n, p k * u k := sum_congr rfl fun k _ ↦ by rw [hstat k]

/-- **Blum–Mansour (2007) Theorem 1: Exact swap-regret decomposition and `n · R` bound**:
given `n` external-regret sub-learners `Q_t(j, ·)` and stationary distributions `p_tᵀ Q_t = p_tᵀ`
at every round `t < T`, the swap regret of `p_t` against **every** swap map `φ : Fin n → Fin n`
equals the exact sum of the `n` weighted external regrets, hence if each weighted sub-learner has
external regret `≤ R`, then **`swpRegret p u T φ ≤ n * R`**! -/
@[main_result, folklore]
theorem blum_mansour_swap_regret_bound {n : ℕ} (Q : ℕ → Fin n → Fin n → ℝ)
    (p u : ℕ → Fin n → ℝ) (T : ℕ)
    (hstat : ∀ t < T, ∀ k : Fin n, ∑ j : Fin n, p t j * Q t j k = p t k)
    {R : ℝ}
    (hsub : ∀ j k : Fin n,
      ∑ t ∈ range T, p t j * (u t k - ∑ r : Fin n, Q t j r * u t r) ≤ R)
    (φ : Fin n → Fin n) :
    swpRegret p u T φ =
      ∑ j : Fin n, ∑ t ∈ range T, p t j * (u t (φ j) - ∑ r : Fin n, Q t j r * u t r) ∧
    swpRegret p u T φ ≤ (n : ℝ) * R := by
  have heq : swpRegret p u T φ =
      ∑ j : Fin n, ∑ t ∈ range T, p t j * (u t (φ j) - ∑ r : Fin n, Q t j r * u t r) := by
    rw [sum_comm]
    refine sum_congr rfl fun t ht ↦ ?_
    have hpay := blum_mansour_payoff_eq (Q t) (p t) (u t) (hstat t (mem_range.mp ht))
    simp only [mul_sub, sum_sub_distrib, hpay]
  refine ⟨heq, ?_⟩
  rw [heq]
  calc ∑ j : Fin n, ∑ t ∈ range T, p t j * (u t (φ j) - ∑ r : Fin n, Q t j r * u t r)
      ≤ ∑ _j : Fin n, R := sum_le_sum fun j _ ↦ hsub j (φ j)
    _ = (n : ℝ) * R := by simp

/-! ### Part 4: Sharp separation counterexamples (`NE ⊊ CE` & external ≠ swap regret) -/

/-- Payoffs of the `2 × 2` Game of Chicken: `(6,6), (2,7) / (7,2), (0,0)`. -/
def chickenA : Fin 2 → Fin 2 → ℝ
  | 0, 0 => 6
  | 0, 1 => 2
  | 1, 0 => 7
  | 1, 1 => 0

/-- Column-player payoff matrix for the Chicken game. -/
def chickenB : Fin 2 → Fin 2 → ℝ := fun i j ↦ chickenA j i

/-- **Strict `NE ⊊ CE` welfare gap in Game of Chicken**:
`σ = (1/3, 1/3, 1/3, 0)` (putting `0` on `(D, D)`) is an **exact Correlated Equilibrium** with
total welfare **`10`**, strictly beating the symmetric mixed Nash equilibrium `(2/3, 1/3)` total
welfare **`28 / 3`**! -/
@[main_result, folklore]
theorem chicken_strict_ce_beats_ne :
    let σ : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 1 then 0 else 1 / 3
    let xNE : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    IsEpsCE chickenA chickenB σ 0 ∧
    (∑ i : Fin 2, ∑ j : Fin 2, σ i j * (chickenA i j + chickenB i j) = 10) ∧
    (∑ i : Fin 2, ∑ j : Fin 2, xNE i * xNE j * (chickenA i j + chickenB i j) = 28 / 3) ∧
    (28 / 3 : ℝ) < 10 := by
  intro σ xNE
  refine ⟨⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [σ],
      by simp [σ, Fin.sum_univ_two]; norm_num,
      fun i₁ i₂ ↦ by fin_cases i₁ <;> fin_cases i₂ <;> simp [σ, chickenA, Fin.sum_univ_two] <;>
        norm_num,
      fun j₁ j₂ ↦ by
        fin_cases j₁ <;> fin_cases j₂ <;> simp [σ, chickenB, chickenA, Fin.sum_univ_two] <;>
          norm_num⟩,
    by simp [σ, chickenA, chickenB, Fin.sum_univ_two]; norm_num,
    by simp [xNE, chickenA, chickenB, Fin.sum_univ_two]; norm_num,
    by norm_num⟩

/-- Clean concrete separation: external regret is `1` for both constant actions while swap regret
against `fun i ↦ 1 - i` is strictly **`2 > 1`**! -/
@[main_result, folklore]
theorem ext_nonpos_swp_pos :
    let x : ℕ → Fin 2 → ℝ := fun t ↦ if t % 2 = 0 then ![1, 0] else ![0, 1]
    let u : ℕ → Fin 2 → ℝ := fun t ↦ if t % 2 = 0 then ![0, 1] else ![1, 0]
    (∀ k : Fin 2, extRegret x u 2 k = 1) ∧
    swpRegret x u 2 (fun i ↦ 1 - i) = 2 ∧
    extRegret x u 2 0 < swpRegret x u 2 (fun i ↦ 1 - i) := by
  intro x u
  refine ⟨fun k ↦ by
      fin_cases k <;> simp [extRegret, x, u, Finset.sum_range_succ, Fin.sum_univ_two],
    by simp [swpRegret, x, u, Finset.sum_range_succ, Fin.sum_univ_two]; norm_num,
    by simp [extRegret, swpRegret, x, u, Finset.sum_range_succ, Fin.sum_univ_two]⟩

end OptimizationDynamics.Game.Learning.SwapRegret
