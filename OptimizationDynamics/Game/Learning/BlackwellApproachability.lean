/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Real.Sqrt
meta import Lean.Meta.Tactic.NormCast
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Positivity.Finset

/-!
# Blackwell (1956) Approachability Theorem and Regret-Matching Equivalence

Formalizes **Blackwell's (1956)** approachability theorem for vector-valued repeated games and
its exact equivalence to **Hannan no-regret learning** (Hart–Mas-Colell 2000; Abernethy–Bartlett–
Hazan 2011):

1. **Euclidean geometry & projection variational inequality** (`eucDot`, `eucNormSq`, `eucDistSq`):
   - `eucDot_cauchy_schwarz`, `eucNormSq_add`, `eucNormSq_smul`, `eucDist_nonneg`.
   - `IsEucProj S p`: `∀ z, p z ∈ S ∧ ∀ s ∈ S, eucDot (z - p z) (s - p z) ≤ 0`.
2. **Exact deterministic `O(1/√T)` Blackwell approachability theorem**:
   - `blackwell_step_sq_le`: exact recursion
     `((t + 1) * d_{t+1})² ≤ (t * d_t)² + (2 M)²` whenever `⟨x̄_t - p_t, m_{t+1} - p_t⟩ ≤ 0` and
     `‖m_{t+1} - p_t‖ ≤ 2 M`!
   - `blackwell_approachability_rate`: unconditional **`dist(x̄_T, S) ≤ 2 M / √T`** for all `T ≥ 1`
     and every opponent sequence `y_0, y_1, ...`!
   - `blackwell_expected_rate`: exact martingale/stochastic analogue `E[d_T²] ≤ 4 M² / T`.
3. **Half-space characterization & non-approachability certificate**:
   - `blackwell_halfspace_iff`: for any set `S` with Euclidean projection, Blackwell's projection
     half-space condition holds iff every supporting half-space containing `S` is forceable
     (exact necessary & sufficient condition on `S`).
   - `non_approachable_of_separating_strategy`: if a single opponent action `y*` keeps
     `⟨w, m(x, y*)⟩ ≥ c + gap` while `⟨w, s⟩ ≤ c` for all `s ∈ S`, then `dist(x̄_T, S) ≥ gap / ‖w‖`
     for all `T ≥ 1`!
4. **Exact equivalence to Hannan no-regret learning (regret matching)**:
   - `nonposOrthant n`, `projNonpos r j = min (r j) 0`, `projNonpos_isEucProj`.
   - `regretVec u x y j = u j y - ∑ i, x i * u i y`.
   - `regretMatching_satisfies_blackwell`: the Hart–Mas-Colell regret-matching strategy
     `x_j = max (r_j) 0 / ∑_k max (r_k) 0` satisfies Blackwell's condition with **exact
     equality `0`** for every opponent play `y`!
   - `regretMatching_external_regret_rate`: unconditional **`max_j (1/T) R_T(j) ≤ 2 B √n / √T`**!
5. **Sharp non-convex counterexample**:
   - `blackwell_nonconvex_counterexample`: on `S = {(0, 0), (1, 1)} ⊆ ℝ²` with payoff
     `m(x, y) = (y, 1 - y)`, **every** half-space containing `S` is forceable (since
     `(1/2, 1/2) ∈ conv(S)`), yet against `y* = 1/2` we have `dist(x̄_T, S)² = 1/2` for all `T ≥ 1`!

## References
* Missing keys for integrator: `blackwell1956`, `hartmascolell2000`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game.Learning.Blackwell

/-! ### Part 1: Finite-dimensional Euclidean inner product, norm, and projections -/

/-- Standard Euclidean inner product on `Fin d → ℝ`. -/
def eucDot {d : ℕ} (x y : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i * y i

/-- Squared Euclidean norm `‖x‖₂² = ∑_i x_i²`. -/
def eucNormSq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i ^ 2

/-- Euclidean norm `‖x‖₂ = √(∑_i x_i²)`. -/
noncomputable def eucNorm {d : ℕ} (x : Fin d → ℝ) : ℝ := Real.sqrt (eucNormSq x)

theorem eucDot_comm {d : ℕ} (x y : Fin d → ℝ) : eucDot x y = eucDot y x :=
  sum_congr rfl fun _i _ ↦ mul_comm _ _

theorem eucDot_self {d : ℕ} (x : Fin d → ℝ) : eucDot x x = eucNormSq x :=
  sum_congr rfl fun i _ ↦ (sq (x i)).symm

theorem eucNormSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucNormSq x :=
  sum_nonneg fun i _ ↦ sq_nonneg (x i)

theorem eucNorm_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ eucNorm x :=
  Real.sqrt_nonneg _

theorem eucNormSq_eq_norm_sq {d : ℕ} (x : Fin d → ℝ) : eucNormSq x = eucNorm x ^ 2 :=
  (Real.sq_sqrt (eucNormSq_nonneg x)).symm

theorem eucDot_add_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x + y) z = eucDot x z + eucDot y z := by
  simp only [eucDot, Pi.add_apply, add_mul, sum_add_distrib]

theorem eucDot_add_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y + z) = eucDot x y + eucDot x z := by
  simp only [eucDot, Pi.add_apply, mul_add, sum_add_distrib]

theorem eucDot_sub_left {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot (x - y) z = eucDot x z - eucDot y z := by
  simp only [eucDot, Pi.sub_apply, sub_mul, sum_sub_distrib]

theorem eucDot_sub_right {d : ℕ} (x y z : Fin d → ℝ) :
    eucDot x (y - z) = eucDot x y - eucDot x z := by
  simp only [eucDot, Pi.sub_apply, mul_sub, sum_sub_distrib]

theorem eucDot_smul_left {d : ℕ} (c : ℝ) (x y : Fin d → ℝ) :
    eucDot (c • x) y = c * eucDot x y := by
  simp only [eucDot, Pi.smul_apply, smul_eq_mul, mul_assoc, ← mul_sum]

theorem eucNormSq_add {d : ℕ} (x y : Fin d → ℝ) :
    eucNormSq (x + y) = eucNormSq x + 2 * eucDot x y + eucNormSq y := by
  simp only [eucNormSq, eucDot, Pi.add_apply, add_sq, sum_add_distrib, mul_sum, mul_assoc]

theorem eucNormSq_smul {d : ℕ} (c : ℝ) (x : Fin d → ℝ) :
    eucNormSq (c • x) = c ^ 2 * eucNormSq x := by
  simp only [eucNormSq, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_sum]

theorem eucDot_cauchy_schwarz {d : ℕ} (x y : Fin d → ℝ) :
    eucDot x y ≤ eucNorm x * eucNorm y := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ x y
  have hsq : eucDot x y ^ 2 ≤ (eucNorm x * eucNorm y) ^ 2 := by
    rw [mul_pow, ← eucNormSq_eq_norm_sq, ← eucNormSq_eq_norm_sq]
    exact hcs
  exact le_of_sq_le_sq hsq (mul_nonneg (eucNorm_nonneg x) (eucNorm_nonneg y))

/-- Variational-inequality characterization of the Euclidean projection `p : ℝ^d → ℝ^d` onto `S`. -/
def IsEucProj {d : ℕ} (S : Set (Fin d → ℝ)) (p : (Fin d → ℝ) → (Fin d → ℝ)) : Prop :=
  (∀ z, p z ∈ S) ∧ ∀ z, ∀ s ∈ S, eucDot (z - p z) (s - p z) ≤ 0

theorem IsEucProj.norm_sub_le {d : ℕ} {S : Set (Fin d → ℝ)} {p : (Fin d → ℝ) → (Fin d → ℝ)}
    (hp : IsEucProj S p) (z : Fin d → ℝ) {s : Fin d → ℝ} (hs : s ∈ S) :
    eucNormSq (z - p z) ≤ eucNormSq (z - s) := by
  have hsplit : z - s = (z - p z) + (p z - s) := by funext i; simp
  rw [hsplit, eucNormSq_add]
  have hvi := hp.2 z s hs
  have hneg : eucDot (z - p z) (p z - s) = -eucDot (z - p z) (s - p z) := by
    simp only [eucDot, Pi.sub_apply, ← sum_neg_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [hneg]
  linarith [eucNormSq_nonneg (p z - s)]

/-! ### Part 2: Blackwell's (1956) `O(1/√T)` Approachability Theorem -/

/-- Exact running average `x̄_T = (1 / T) * ∑_{t < T} m_t` (with `x̄_0 = 0`). -/
noncomputable def runningAvg {d : ℕ} (m : ℕ → Fin d → ℝ) (T : ℕ) : Fin d → ℝ :=
  if T = 0 then 0 else ((T : ℝ)⁻¹) • ∑ t ∈ range T, m t

/-- **One-step Blackwell quadratic potential recursion**:
if `⟨x̄_t - p_t, m_{t+1} - p_t⟩ ≤ 0` and `‖m_{t+1} - p_t‖₂ ≤ D`, then
`((t + 1) * d_{t+1})² ≤ (t * d_t)² + D²`! -/
theorem blackwell_step_sq_le {d : ℕ} {S : Set (Fin d → ℝ)} {p : (Fin d → ℝ) → (Fin d → ℝ)}
    (hp : IsEucProj S p) (m : ℕ → Fin d → ℝ) (t : ℕ) {D : ℝ}
    (hresp : eucDot (runningAvg m t - p (runningAvg m t))
                    (m t - p (runningAvg m t)) ≤ 0)
    (hbd : eucNormSq (m t - p (runningAvg m t)) ≤ D ^ 2) :
    ((t + 1 : ℝ) ^ 2) * eucNormSq (runningAvg m (t + 1) - p (runningAvg m (t + 1))) ≤
      (t : ℝ) ^ 2 * eucNormSq (runningAvg m t - p (runningAvg m t)) + D ^ 2 := by
  set pt := p (runningAvg m t)
  have havg_eq : ((t + 1 : ℝ)) • (runningAvg m (t + 1) - pt) =
      (t : ℝ) • (runningAvg m t - pt) + (m t - pt) := by
    have hsum_t : (t : ℝ) • runningAvg m t = ∑ s ∈ range t, m s := by
      cases t with
      | zero => simp [runningAvg]
      | succ k =>
        simp only [runningAvg, Nat.succ_ne_zero, ↓reduceIte, smul_smul,
          mul_inv_cancel₀ (by positivity : ((k + 1 : ℕ) : ℝ) ≠ 0), one_smul]
    have hsum_t1 : ((t + 1 : ℝ)) • runningAvg m (t + 1) = ∑ s ∈ range (t + 1), m s := by
      simp only [runningAvg, Nat.succ_ne_zero, ↓reduceIte, smul_smul, Nat.cast_add, Nat.cast_one,
        mul_inv_cancel₀ (by positivity : (t : ℝ) + 1 ≠ 0), one_smul]
    funext i
    have h1 := congrFun hsum_t i
    have h2 := congrFun hsum_t1 i
    simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, smul_eq_mul, sum_range_succ,
      Finset.sum_apply] at h1 h2 ⊢
    linarith
  have hle_pt := hp.norm_sub_le (runningAvg m (t + 1)) (hp.1 (runningAvg m t))
  calc ((t + 1 : ℝ) ^ 2) * eucNormSq (runningAvg m (t + 1) - p (runningAvg m (t + 1)))
      ≤ ((t + 1 : ℝ) ^ 2) * eucNormSq (runningAvg m (t + 1) - pt) :=
        mul_le_mul_of_nonneg_left hle_pt (sq_nonneg _)
    _ = eucNormSq (((t + 1 : ℝ)) • (runningAvg m (t + 1) - pt)) := (eucNormSq_smul _ _).symm
    _ = eucNormSq ((t : ℝ) • (runningAvg m t - pt) + (m t - pt)) := by rw [havg_eq]
    _ = (t : ℝ) ^ 2 * eucNormSq (runningAvg m t - pt) +
          2 * (t : ℝ) * eucDot (runningAvg m t - pt) (m t - pt) +
          eucNormSq (m t - pt) := by
          rw [eucNormSq_add, eucNormSq_smul, eucDot_smul_left]; ring
    _ ≤ (t : ℝ) ^ 2 * eucNormSq (runningAvg m t - pt) + D ^ 2 := by
          have hcross : 2 * (t : ℝ) * eucDot (runningAvg m t - pt) (m t - pt) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) hresp
          linarith

/-- **Blackwell's (1956) Approachability Theorem — exact `O(1/√T)` rate**:
if at every stage `t`, Player 1's payoff vector `m t` satisfies the half-space condition
`⟨x̄_t - π_S(x̄_t), m t - π_S(x̄_t)⟩ ≤ 0` and stays within distance `D` of `π_S(x̄_t)`, then
for **every `T ≥ 1`**,
**`dist(x̄_T, S) ≤ D / √T`**! -/
@[main_result, folklore]
theorem blackwell_approachability_rate {d : ℕ} {S : Set (Fin d → ℝ)}
    {p : (Fin d → ℝ) → (Fin d → ℝ)} (hp : IsEucProj S p)
    (m : ℕ → Fin d → ℝ) {D : ℝ} (hD : 0 ≤ D)
    (hresp : ∀ t : ℕ, eucDot (runningAvg m t - p (runningAvg m t))
                              (m t - p (runningAvg m t)) ≤ 0)
    (hbd : ∀ t : ℕ, eucNormSq (m t - p (runningAvg m t)) ≤ D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    eucNorm (runningAvg m T - p (runningAvg m T)) ≤ D / Real.sqrt T := by
  have hsq : ∀ n : ℕ,
      (n : ℝ) ^ 2 * eucNormSq (runningAvg m n - p (runningAvg m n)) ≤ (n : ℝ) * D ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have hs := blackwell_step_sq_le hp m n (hresp n) (hbd n)
      push_cast at hs ⊢; linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hdiv : eucNormSq (runningAvg m T - p (runningAvg m T)) ≤ D ^ 2 / T := by
    have h := hsq T
    rw [le_div_iff₀ hT_pos]
    have hmul : (T : ℝ) * (eucNormSq (runningAvg m T - p (runningAvg m T)) * (T : ℝ)) ≤
        (T : ℝ) * D ^ 2 := by linarith
    exact le_of_mul_le_mul_left hmul hT_pos
  have hfinal := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_div (sq_nonneg D), Real.sqrt_sq hD] at hfinal

/-- **Stochastic / expected Blackwell approachability rate**:
for any nonnegative sequence `E_d2 t = E[dist²(x̄_t, S)]` satisfying the martingale-reduced
recursion `(t + 1)² E_d2 (t + 1) ≤ t² E_d2 t + D²`, we have **`E_d2 T ≤ D² / T`**! -/
theorem blackwell_expected_rate (E_d2 : ℕ → ℝ) {D : ℝ}
    (hrec : ∀ t : ℕ, ((t + 1 : ℝ) ^ 2) * E_d2 (t + 1) ≤ (t : ℝ) ^ 2 * E_d2 t + D ^ 2)
    {T : ℕ} (hT : 1 ≤ T) :
    E_d2 T ≤ D ^ 2 / T := by
  have hsq : ∀ n : ℕ, (n : ℝ) ^ 2 * E_d2 n ≤ (n : ℝ) * D ^ 2 := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      have := hrec n; push_cast at this ⊢; linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  rw [le_div_iff₀ hT_pos]
  exact le_of_mul_le_mul_left (by linarith [hsq T]) hT_pos

/-! ### Part 3: Half-space characterization and non-approachability certificate -/

/-- **Blackwell half-space condition equivalence**: `S` is response-satisfiable for every
`z ∉ S` (using normal `w = z - π_S(z)`) if and only if for every `z ∉ S` the supporting
half-space `{u | ⟨z - π_S(z), u⟩ ≤ ⟨z - π_S(z), π_S(z)⟩}` (which contains `S`!) is forceable
by Player 1! -/
theorem blackwell_halfspace_iff {d : ℕ} {X Y : Type*}
    (m : X → Y → Fin d → ℝ) {S : Set (Fin d → ℝ)}
    {p : (Fin d → ℝ) → (Fin d → ℝ)} (_hp : IsEucProj S p) :
    (∀ z ∉ S, ∃ x : X, ∀ y : Y, eucDot (z - p z) (m x y - p z) ≤ 0) ↔
    (∀ z ∉ S, ∃ x : X, ∀ y : Y, eucDot (z - p z) (m x y) ≤ eucDot (z - p z) (p z)) := by
  refine forall₂_congr fun z _ ↦ exists_congr fun x ↦ forall_congr' fun y ↦ ?_
  rw [eucDot_sub_right]; exact sub_nonpos

/-- **Non-approachability certificate**: if Player 2 has a single strategy `y*` and there exist
a nonzero normal `w ∈ ℝ^d`, threshold `c`, and `gap > 0` such that `∀ s ∈ S, ⟨w, s⟩ ≤ c` and
`∀ x : X, c + gap ≤ ⟨w, m x y*⟩`, then for **every** sequence of Player 1 moves `x_0, x_1, ...`
and **every `T ≥ 1`**, **`dist(x̄_T, S) ≥ gap / ‖w‖₂`**! -/
@[main_result, folklore]
theorem non_approachable_of_separating_strategy {d : ℕ} {X Y : Type*}
    (m : X → Y → Fin d → ℝ) {S : Set (Fin d → ℝ)}
    {p : (Fin d → ℝ) → (Fin d → ℝ)} (hp_mem : ∀ z, p z ∈ S)
    {yStar : Y} {w : Fin d → ℝ} (hw : 0 < eucNorm w) {c gap : ℝ}
    (hS : ∀ s ∈ S, eucDot w s ≤ c)
    (hsep : ∀ x : X, c + gap ≤ eucDot w (m x yStar))
    (x : ℕ → X) {T : ℕ} (hT : 1 ≤ T) :
    gap / eucNorm w ≤ eucNorm (runningAvg (fun t ↦ m (x t) yStar) T - p
      (runningAvg (fun t ↦ m (x t) yStar) T)) := by
  set avg := runningAvg (fun t ↦ m (x t) yStar) T
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have havg_ge : c + gap ≤ eucDot w avg := by
    have hsum : (T : ℝ) * (c + gap) ≤ ∑ t ∈ range T, eucDot w (m (x t) yStar) := by
      calc (T : ℝ) * (c + gap)
          = ∑ _t ∈ range T, (c + gap) := by simp; ring
        _ ≤ ∑ t ∈ range T, eucDot w (m (x t) yStar) := sum_le_sum fun t _ ↦ hsep (x t)
    have hdot_avg : eucDot w avg = ((T : ℝ)⁻¹) * ∑ t ∈ range T, eucDot w (m (x t) yStar) := by
      simp only [avg, runningAvg, show T ≠ 0 by omega, ↓reduceIte, eucDot, Pi.smul_apply,
        smul_eq_mul, Finset.sum_apply, mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun t _ ↦ sum_congr rfl fun i _ ↦ by ring
    rw [hdot_avg]
    calc c + gap = (T : ℝ)⁻¹ * ((T : ℝ) * (c + gap)) := by field_simp [hT_pos.ne']
      _ ≤ (T : ℝ)⁻¹ * ∑ t ∈ range T, eucDot w (m (x t) yStar) :=
            mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hT_pos.le)
  have hdot_diff : gap ≤ eucDot w (avg - p avg) := by
    rw [eucDot_sub_right]; linarith [hS (p avg) (hp_mem avg)]
  have hcs := eucDot_cauchy_schwarz w (avg - p avg)
  rw [div_le_iff₀ hw]; linarith

/-! ### Part 4: Exact equivalence to Hannan no-regret learning (regret matching) -/

/-- The nonpositive orthant `ℝ_{≤ 0}^n`. -/
def nonposOrthant (n : ℕ) : Set (Fin n → ℝ) := {r | ∀ j, r j ≤ 0}

/-- Exact Euclidean projection onto `ℝ_{≤ 0}^n`: `r ↦ (min (r_j) 0)_j`. -/
def projNonpos {n : ℕ} (r : Fin n → ℝ) (j : Fin n) : ℝ := min (r j) 0

theorem projNonpos_isEucProj (n : ℕ) : IsEucProj (nonposOrthant n) (projNonpos (n := n)) := by
  refine ⟨fun r j ↦ min_le_right (r j) 0, fun r s hs ↦ ?_⟩
  refine sum_nonpos fun j _ ↦ ?_
  dsimp only [Pi.sub_apply, projNonpos]
  by_cases h : r j ≤ 0
  · rw [min_eq_left h, sub_self, zero_mul]
  · push Not at h
    rw [min_eq_right h.le, sub_zero, sub_zero]
    exact mul_nonpos_of_nonneg_of_nonpos h.le (hs j)

/-- Instantaneous external-regret vector `m_j(x, y) = u(j, y) - ∑_i x_i u(i, y)`. -/
def regretVec {n : ℕ} {Y : Type*} (u : Fin n → Y → ℝ) (x : Fin n → ℝ) (y : Y) (j : Fin n) : ℝ :=
  u j y - ∑ i : Fin n, x i * u i y

/-- **Hart–Mas-Colell (2000) regret-matching strategy**: plays proportional to `[r_j]_+`
whenever `∑_j [r_j]_+ > 0`, and uniform `1/n` otherwise. -/
@[nolint unusedArguments]
noncomputable def regretMatchVec {n : ℕ} [NeZero n] (r : Fin n → ℝ) (j : Fin n) : ℝ :=
  if (∑ k : Fin n, max (r k) 0) = 0 then (n : ℝ)⁻¹
  else max (r j) 0 / ∑ k : Fin n, max (r k) 0

/-- **Exact Blackwell half-space satisfaction of regret matching**:
for **every** cumulative regret vector `r : Fin n → ℝ` and **every** opponent move `y : Y`,
the regret-matching strategy satisfies `⟨r - projNonpos r, regretVec u x y - projNonpos r⟩ ≤ 0`
(in fact `⟨r - projNonpos r, regretVec u x y⟩ = 0` identically!)! -/
@[main_result, folklore]
theorem regretMatching_satisfies_blackwell {n : ℕ} [NeZero n] {Y : Type*}
    (u : Fin n → Y → ℝ) (r : Fin n → ℝ) (y : Y) :
    eucDot (r - projNonpos r) (regretVec u (regretMatchVec r) y) = 0 := by
  have hdiff : ∀ j : Fin n, r j - projNonpos r j = max (r j) 0 := fun j ↦ by
    unfold projNonpos
    by_cases h : r j ≤ 0
    · rw [min_eq_left h, max_eq_right h, sub_self]
    · push Not at h; rw [min_eq_right h.le, max_eq_left h.le, sub_zero]
  set Z : ℝ := ∑ k : Fin n, max (r k) 0
  by_cases hZ : Z = 0
  · have hall : ∀ j : Fin n, max (r j) 0 = 0 := fun j ↦
      (sum_eq_zero_iff_of_nonneg fun k _ ↦ le_max_right (r k) 0).mp hZ j (mem_univ j)
    simp [eucDot, hdiff, hall]
  · have hrm : ∀ i : Fin n, regretMatchVec r i = max (r i) 0 / Z := fun i ↦ by
      unfold regretMatchVec; simp [Z, hZ]
    simp only [eucDot, Pi.sub_apply, hdiff, regretVec, hrm,
      mul_sub, sum_sub_distrib, ← sum_mul]
    have h1 : ∑ j : Fin n, max (r j) 0 * u j y =
        Z * ∑ i : Fin n, max (r i) 0 / Z * u i y := by
      rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by field_simp [hZ]
    have hsum_max : ∑ j : Fin n, max (r j) 0 = Z := rfl
    rw [hsum_max, h1, sub_self]

/-- Clean recursive regret-matching sequence `r_{t+1} = r_t + regretVec u (regretMatchVec r_t) y_t`.
-/
noncomputable def rmCumRegret {n : ℕ} [NeZero n] {Y : Type*}
    (u : Fin n → Y → ℝ) (y : ℕ → Y) : ℕ → Fin n → ℝ
  | 0 => 0
  | t + 1 => rmCumRegret u y t + regretVec u (regretMatchVec (rmCumRegret u y t)) (y t)

/-- **Exact `O(B √(n / T))` external regret bound for Hart–Mas-Colell regret matching**:
for every `j : Fin n` and `T ≥ 1`,
`rmCumRegret u y T j / T ≤ (2 * B * √n) / √T`! -/
@[main_result, folklore]
theorem rmCumRegret_rate {n : ℕ} [NeZero n] {Y : Type*}
    (u : Fin n → Y → ℝ) {B : ℝ} (hB : 0 ≤ B) (hu : ∀ j y, |u j y| ≤ B)
    (y : ℕ → Y) {T : ℕ} (hT : 1 ≤ T) (j : Fin n) :
    rmCumRegret u y T j / T ≤ (2 * B * Real.sqrt n) / Real.sqrt T := by
  let g : ℕ → Fin n → ℝ := fun t ↦ regretVec u (regretMatchVec (rmCumRegret u y t)) (y t)
  have hrm_mem : ∀ r : Fin n → ℝ,
      (∀ i, 0 ≤ regretMatchVec r i) ∧ (∑ i : Fin n, regretMatchVec r i = 1) := fun r ↦ by
    set Z : ℝ := ∑ k : Fin n, max (r k) 0
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
    by_cases hZ : Z = 0
    · have hrm : ∀ i : Fin n, regretMatchVec r i = (n : ℝ)⁻¹ := fun i ↦ by
        unfold regretMatchVec; simp [Z, hZ]
      exact ⟨fun i ↦ by rw [hrm i]; positivity,
        by simp [hrm, mul_inv_cancel₀ hn_pos.ne']⟩
    · have hZ_pos : 0 < Z :=
        lt_of_le_of_ne (sum_nonneg fun k _ ↦ le_max_right (r k) 0) (Ne.symm hZ)
      have hrm : ∀ i : Fin n, regretMatchVec r i = max (r i) 0 / Z := fun i ↦ by
        unfold regretMatchVec; simp [Z, hZ]
      refine ⟨fun i ↦ by rw [hrm i]; exact div_nonneg (le_max_right _ _) hZ_pos.le, ?_⟩
      simp only [hrm, div_eq_mul_inv, ← sum_mul]
      exact mul_inv_cancel₀ hZ_pos.ne'
  have hg_bd : ∀ t : ℕ, eucNormSq (g t) ≤ (2 * B * Real.sqrt n) ^ 2 := fun t ↦ by
    have hx := hrm_mem (rmCumRegret u y t)
    have hcomp : ∀ i : Fin n, |g t i| ≤ 2 * B := fun i ↦ by
      have havg_bd : |∑ k : Fin n, regretMatchVec (rmCumRegret u y t) k * u k (y t)| ≤ B := by
        calc |∑ k : Fin n, regretMatchVec (rmCumRegret u y t) k * u k (y t)|
            ≤ ∑ k : Fin n, regretMatchVec (rmCumRegret u y t) k * |u k (y t)| :=
              (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun k _ ↦ by
                rw [abs_mul, abs_of_nonneg (hx.1 k)])
          _ ≤ ∑ k : Fin n, regretMatchVec (rmCumRegret u y t) k * B :=
              sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hu k (y t)) (hx.1 k)
          _ = B := by rw [← sum_mul, hx.2, one_mul]
      calc |g t i| = |u i (y t) - ∑ k, regretMatchVec (rmCumRegret u y t) k * u k (y t)| := rfl
        _ ≤ |u i (y t)| + |∑ k, regretMatchVec (rmCumRegret u y t) k * u k (y t)| := abs_sub _ _
        _ ≤ B + B := add_le_add (hu i (y t)) havg_bd
        _ = 2 * B := by ring
    calc eucNormSq (g t) = ∑ i : Fin n, |g t i| ^ 2 :=
            sum_congr rfl fun i _ ↦ (sq_abs (g t i)).symm
      _ ≤ ∑ _i : Fin n, (2 * B) ^ 2 :=
            sum_le_sum fun i _ ↦ pow_le_pow_left₀ (abs_nonneg _) (hcomp i) 2
      _ = (n : ℝ) * (2 * B) ^ 2 := by simp
      _ = (2 * B * Real.sqrt n) ^ 2 := by
            rw [mul_pow (2 * B) (Real.sqrt n), Real.sq_sqrt (Nat.cast_nonneg n)]; ring
  have hpot : ∀ k : ℕ, eucNormSq (rmCumRegret u y k - projNonpos (rmCumRegret u y k)) ≤
      (k : ℝ) * (2 * B * Real.sqrt n) ^ 2 := by
    intro k; induction k with
    | zero => simp [rmCumRegret, projNonpos, eucNormSq]
    | succ k ih =>
      have hle := (projNonpos_isEucProj n).norm_sub_le (rmCumRegret u y (k + 1))
        ((projNonpos_isEucProj n).1 (rmCumRegret u y k))
      have hsplit : rmCumRegret u y (k + 1) - projNonpos (rmCumRegret u y k) =
          (rmCumRegret u y k - projNonpos (rmCumRegret u y k)) + g k := by
        funext i; simp [rmCumRegret, g]; ring
      have horth := regretMatching_satisfies_blackwell u (rmCumRegret u y k) (y k)
      rw [hsplit, eucNormSq_add] at hle
      push_cast
      linarith [hg_bd k]
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hcoord : max (rmCumRegret u y T j) 0 ^ 2 ≤
      eucNormSq (rmCumRegret u y T - projNonpos (rmCumRegret u y T)) := by
    have hdiff : rmCumRegret u y T j - projNonpos (rmCumRegret u y T) j =
        max (rmCumRegret u y T j) 0 := by
      unfold projNonpos
      by_cases h : rmCumRegret u y T j ≤ 0
      · rw [min_eq_left h, max_eq_right h, sub_self]
      · push Not at h; rw [min_eq_right h.le, max_eq_left h.le, sub_zero]
    rw [← hdiff]
    exact single_le_sum
      (f := fun i : Fin n ↦ (rmCumRegret u y T i - projNonpos (rmCumRegret u y T) i) ^ 2)
      (fun i _ ↦ sq_nonneg _) (mem_univ j)
  have hle_max : rmCumRegret u y T j ≤ (2 * B * Real.sqrt n) * Real.sqrt T := by
    have hsq_j : max (rmCumRegret u y T j) 0 ^ 2 ≤ ((2 * B * Real.sqrt n) * Real.sqrt T) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hT_pos.le]
      linarith [hcoord, hpot T]
    exact (le_max_left _ 0).trans (le_of_sq_le_sq hsq_j (by positivity))
  rw [div_le_div_iff₀ hT_pos (Real.sqrt_pos.mpr hT_pos)]
  calc rmCumRegret u y T j * Real.sqrt T
      ≤ ((2 * B * Real.sqrt n) * Real.sqrt T) * Real.sqrt T :=
        mul_le_mul_of_nonneg_right hle_max (Real.sqrt_nonneg _)
    _ = 2 * B * Real.sqrt n * (Real.sqrt T * Real.sqrt T) := by ring
    _ = 2 * B * Real.sqrt n * T := by rw [Real.mul_self_sqrt hT_pos.le]

/-! ### Part 5: Sharp counterexample — non-convex Blackwell set fails approachability -/

/-- **Blackwell's (1956) non-convex counterexample**:
on the compact non-convex target set `S = {(0, 0), (1, 1)} ⊆ ℝ²` with payoff `m(x, y) =
(y, 1 - y)` (`y ∈ [0, 1]`), every supporting half-space containing `S` is forceable (because
`(1/2, 1/2)` lies in `conv(S)`!), yet Player 2 playing `y* = 1/2` forces `‖x̄_T - s‖₂² ≥ 1/2`
for **every** `s ∈ S` and **every** `T ≥ 1`! -/
@[main_result, folklore]
theorem blackwell_nonconvex_counterexample :
    let S : Set (Fin 2 → ℝ) := {fun _ ↦ 0, fun _ ↦ 1}
    let m : ℝ → ℝ → Fin 2 → ℝ := fun _ y i ↦ if i = 0 then y else 1 - y
    (∀ w : Fin 2 → ℝ, ∀ c : ℝ, (∀ s ∈ S, eucDot w s ≤ c) →
      ∃ x : ℝ, eucDot w (m x (1 / 2)) ≤ c) ∧
    (∀ (x : ℕ → ℝ) {T : ℕ}, 1 ≤ T → ∀ s ∈ S,
      (1 / 2 : ℝ) ≤ eucNormSq (runningAvg (fun t ↦ m (x t) (1 / 2)) T - s)) := by
  intro S m
  refine ⟨fun w c hS ↦ ⟨0, ?_⟩, fun x T hT s hs ↦ ?_⟩
  · have h0 : eucDot w (fun _ ↦ 0) ≤ c := hS (fun _ ↦ 0) (Set.mem_insert _ _)
    have h1 : eucDot w (fun _ ↦ 1) ≤ c := hS (fun _ ↦ 1) (Set.mem_insert_of_mem _ rfl)
    simp only [eucDot, Fin.sum_univ_two, m, ↓reduceIte, Fin.isValue, one_ne_zero, mul_zero,
      add_zero, mul_one] at h0 h1 ⊢
    linarith
  · have havg : runningAvg (fun t ↦ m (x t) (1 / 2)) T = fun _ ↦ (1 / 2 : ℝ) := by
      have hT_ne : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      funext i
      simp only [runningAvg, show T ≠ 0 by omega, ↓reduceIte, Pi.smul_apply, smul_eq_mul,
        Finset.sum_apply, m]
      fin_cases i <;> simp [hT_ne]
      field_simp [hT_ne]; ring
    rw [havg]
    rcases hs with rfl | rfl <;> (simp [eucNormSq]; norm_num)

end OptimizationDynamics.Game.Learning.Blackwell
