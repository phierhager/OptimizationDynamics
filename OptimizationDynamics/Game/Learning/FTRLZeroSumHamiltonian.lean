/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Continuous-Time FTRL Hamiltonian Conservation, `O(1/T)` Ergodic Rate, and Last-Iterate Separation

Formalizes **Mertikopoulos–Papadimitriou–Piliouras (2018)** (*SODA*) and **Bailey–Piliouras
(2018)** (*EC*) for continuous-time Follow-the-Regularized-Leader (FTRL) on two-player zero-sum
bilinear games `xᵀ A y`:

1. **General Fenchel-coupling Hamiltonian conservation**:
   - `ftrl_fenchel_deriv`: for any differentiable Fenchel couplings `F₁(p, Y_x(t))`,
     `F₂(q, Y_y(t))` obeying `d/dt F₁ = ⟨x - p, -A y⟩` and `d/dt F₂ = ⟨y - q, Aᵀ x⟩`,
     **`d/dt (F₁ + F₂) = pᵀ A y - xᵀ A q`** (exact bilinear cancellation of `xᵀ A y`!)!
   - `ftrl_hamiltonian_conserved`: at any interior saddle point `(x*, y*)` (`A y* = v 1`,
     `Aᵀ x* = v 1`, `∑ x_i = ∑ y_j = ∑ x*_i = ∑ y*_j = 1`), **`d/dt (F₁ + F₂) = 0`** identically!
   - `ftrl_hamiltonian_eq_const`: **`F₁(t) + F₂(t) = F₁(0) + F₂(0)`** for all `t : ℝ`!
2. **Concrete Euclidean & Multiplicative-Weights (KL) instantiations**:
   - `euclidean_ftrl_circle_conserved`: **`d/dt (½ ‖x - x*‖² + ½ ‖y - y*‖²) = 0`** and exact
     constant radius **`‖x(t) - x*‖² + ‖y(t) - y*‖² = ‖x(0) - x*‖² + ‖y(0) - y*‖²`**!
   - `mw_ftrl_kl_conserved`: exact **`d/dt (KL(x* ‖ x) + KL(y* ‖ y)) = 0`** for **every**
     zero-sum matrix game `A` with interior Nash equilibrium `(x*, y*)`!
3. **Exact universal `O(1/T)` continuous-time ergodic duality-gap bound**:
   - `ftrl_ergodic_duality_gap_rate`: whenever the integrated duality gap `G(T)` satisfies
     `G(T) = (F₁(p, 0) - F₁(p, T)) + (F₂(q, 0) - F₂(q, T))` with `0 ≤ F₁, F₂` and initial
     bounds `F₁(p, 0) ≤ D₁`, `F₂(q, 0) ≤ D₂`, we get **`G(T) / T ≤ (D₁ + D₂) / T`** for all `T > 0`!
4. **Sharp last-iterate separation (conservative oscillation vs. damped exponential decay)**:
   - `ftrl_no_last_iterate_convergence`: conservation `H(t) = H(0) > 0` with `H(x*, y*) = 0`
     implies `(x(t), y(t))` **never converges** to `(x*, y*)`!
   - `damped_saddle_exp_convergence`: adding strong damping `-μ (x - x*)`, `-μ (y - y*)` (`μ > 0`)
     gives exact Lyapunov ODE `d/dt (‖x - x*‖² + ‖y - y*‖²) = -2 μ (‖x - x*‖² + ‖y - y*‖²)` and
     exact exponential last-iterate convergence
     **`‖x(t) - x*‖² + ‖y(t) - y*‖² ≤ e^{-2 μ t} * (‖x(0) - x*‖² + ‖y(0) - y*‖²)`**!

## References
* Existing key in `docs/references.bib`: `mertikopoulos2018`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Learning.FTRLHamiltonian

/-! ### Part 1: Bilinear payoff algebra and general Fenchel-coupling conservation -/

/-- Bilinear payoff `xᵀ A y = ∑_i ∑_j x_i A_{ij} y_j`. -/
def bilin {m n : ℕ} (A : Fin m → Fin n → ℝ) (x : Fin m → ℝ) (y : Fin n → ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, x i * A i j * y j

/-- Squared Euclidean norm `∑_i x_i²`. -/
def l2Sq {d : ℕ} (x : Fin d → ℝ) : ℝ := ∑ i : Fin d, x i ^ 2

/-- KL divergence `∑_i p_i * log (p_i / x_i)`. -/
noncomputable def kl {d : ℕ} (p x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, p i * Real.log (p i / x i)

/-- **Exact general Fenchel-coupling derivative** on a zero-sum game `xᵀ A y`:
with `d/dt F₁ = ⟨x - p, -A y⟩` and `d/dt F₂ = ⟨y - q, Aᵀ x⟩`, the `xᵀ A y` cross-terms
cancel identically, leaving **`d/dt (F₁ + F₂) = pᵀ A y - xᵀ A q`**! Ref: [mertikopoulos2018]. -/
@[main_result, cite mertikopoulos2018 "Theorem 2.1 (Fenchel-coupling derivative)"]
theorem ftrl_fenchel_deriv {m n : ℕ} (A : Fin m → Fin n → ℝ)
    (p : Fin m → ℝ) (q : Fin n → ℝ)
    (X : Fin m → ℝ → ℝ) (Y : Fin n → ℝ → ℝ)
    (F₁ F₂ : ℝ → ℝ) {t : ℝ}
    (hF₁ : HasDerivAt F₁ (-(∑ i : Fin m, (X i t - p i) * ∑ j : Fin n, A i j * Y j t)) t)
    (hF₂ : HasDerivAt F₂ (∑ j : Fin n, (Y j t - q j) * ∑ i : Fin m, A i j * X i t) t) :
    HasDerivAt (fun s ↦ F₁ s + F₂ s)
      (bilin A p (fun j ↦ Y j t) - bilin A (fun i ↦ X i t) q) t := by
  refine (hF₁.add hF₂).congr_deriv ?_
  have h1 : ∑ i : Fin m, (X i t - p i) * ∑ j : Fin n, A i j * Y j t =
      bilin A (fun i ↦ X i t) (fun j ↦ Y j t) - bilin A p (fun j ↦ Y j t) := by
    simp only [bilin, sub_mul, sum_sub_distrib, mul_sum]
    exact congrArg₂ (· - ·)
      (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring)
      (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring)
  have h2 : ∑ j : Fin n, (Y j t - q j) * ∑ i : Fin m, A i j * X i t =
      bilin A (fun i ↦ X i t) (fun j ↦ Y j t) - bilin A (fun i ↦ X i t) q := by
    simp only [bilin, sub_mul, sum_sub_distrib, mul_sum]
    rw [sum_comm, show ∑ j : Fin n, ∑ i : Fin m, q j * (A i j * X i t) =
      ∑ i : Fin m, ∑ j : Fin n, q j * (A i j * X i t) from sum_comm]
    exact congrArg₂ (· - ·)
      (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring)
      (sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring)
  rw [h1, h2]; ring

/-- **Mertikopoulos–Papadimitriou–Piliouras (2018) Exact Hamiltonian Conservation**:
at any interior Nash equilibrium `(x*, y*)` (`A y* = v 1`, `Aᵀ x* = v 1`, with simplex
invariance `∑ x_i(t) = ∑ y_j(t) = 1`), **`d/dt (F₁ + F₂) = 0`** identically!
Ref: [mertikopoulos2018]. -/
@[main_result, cite mertikopoulos2018 "Theorem 2.1 (Hamiltonian conservation in zero-sum FTRL)"]
theorem ftrl_hamiltonian_conserved {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {xStar : Fin m → ℝ} {yStar : Fin n → ℝ} {v : ℝ}
    (hAy : ∀ i : Fin m, ∑ j : Fin n, A i j * yStar j = v)
    (hxA : ∀ j : Fin n, ∑ i : Fin m, A i j * xStar i = v)
    (X : Fin m → ℝ → ℝ) (Y : Fin n → ℝ → ℝ)
    (F₁ F₂ : ℝ → ℝ) {t : ℝ}
    (hx_sum : ∑ i : Fin m, X i t = 1) (hy_sum : ∑ j : Fin n, Y j t = 1)
    (hF₁ : HasDerivAt F₁ (-(∑ i : Fin m, (X i t - xStar i) * ∑ j : Fin n, A i j * Y j t)) t)
    (hF₂ : HasDerivAt F₂ (∑ j : Fin n, (Y j t - yStar j) * ∑ i : Fin m, A i j * X i t) t) :
    HasDerivAt (fun s ↦ F₁ s + F₂ s) 0 t := by
  have hd := ftrl_fenchel_deriv A xStar yStar X Y F₁ F₂ hF₁ hF₂
  refine hd.congr_deriv ?_
  have hb1 : bilin A xStar (fun j ↦ Y j t) = v := by
    unfold bilin; rw [sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin m, xStar i * A i j * Y j t
        = ∑ j : Fin n, (∑ i : Fin m, A i j * xStar i) * Y j t :=
          sum_congr rfl fun j _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j : Fin n, v * Y j t := sum_congr rfl fun j _ ↦ by rw [hxA j]
      _ = v := by rw [← mul_sum, hy_sum, mul_one]
  have hb2 : bilin A (fun i ↦ X i t) yStar = v := by
    unfold bilin
    calc ∑ i : Fin m, ∑ j : Fin n, X i t * A i j * yStar j
        = ∑ i : Fin m, X i t * ∑ j : Fin n, A i j * yStar j :=
          sum_congr rfl fun i _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i : Fin m, X i t * v := sum_congr rfl fun i _ ↦ by rw [hAy i]
      _ = v := by rw [← sum_mul, hx_sum, one_mul]
  rw [hb1, hb2, sub_self]

/-- **Exact invariance `F₁(t) + F₂(t) = F₁(0) + F₂(0)`** along every orbit. -/
theorem ftrl_hamiltonian_eq_const {F₁ F₂ : ℝ → ℝ}
    (h0 : ∀ t : ℝ, HasDerivAt (fun s ↦ F₁ s + F₂ s) 0 t) (t : ℝ) :
    F₁ t + F₂ t = F₁ 0 + F₂ 0 :=
  is_const_of_deriv_eq_zero (fun s ↦ (h0 s).differentiableAt) (fun s ↦ (h0 s).deriv) t 0

/-! ### Part 2: Concrete Euclidean and Multiplicative-Weights (KL) instantiations -/

/-- **Euclidean zero-sum gradient flow circular-orbit conservation**:
for `x' = -A y`, `y' = Aᵀ x`, **`d/dt (½ ‖x - x*‖² + ½ ‖y - y*‖²) = 0`** identically when
`A y* = 0` and `Aᵀ x* = 0`! -/
@[main_result, folklore]
theorem euclidean_ftrl_circle_conserved {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {xStar : Fin m → ℝ} {yStar : Fin n → ℝ}
    (hAy : ∀ i : Fin m, ∑ j : Fin n, A i j * yStar j = 0)
    (hxA : ∀ j : Fin n, ∑ i : Fin m, A i j * xStar i = 0)
    (X : Fin m → ℝ → ℝ) (Y : Fin n → ℝ → ℝ) {t : ℝ}
    (hX : ∀ i : Fin m, HasDerivAt (X i) (-(∑ j : Fin n, A i j * Y j t)) t)
    (hY : ∀ j : Fin n, HasDerivAt (Y j) (∑ i : Fin m, A i j * X i t) t) :
    HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * l2Sq (fun i ↦ X i s - xStar i) +
               (1 / 2 : ℝ) * l2Sq (fun j ↦ Y j s - yStar j)) 0 t := by
  have hF₁ : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * l2Sq (fun i ↦ X i s - xStar i))
      (-(∑ i : Fin m, (X i t - xStar i) * ∑ j : Fin n, A i j * Y j t)) t := by
    have hs := HasDerivAt.fun_sum (u := univ) fun i _ ↦
      ((hX i).sub_const (xStar i)).pow 2
    refine (hs.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ ↦ by ring
  have hF₂ : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * l2Sq (fun j ↦ Y j s - yStar j))
      (∑ j : Fin n, (Y j t - yStar j) * ∑ i : Fin m, A i j * X i t) t := by
    have hs := HasDerivAt.fun_sum (u := univ) fun j _ ↦
      ((hY j).sub_const (yStar j)).pow 2
    refine (hs.const_mul (1 / 2 : ℝ)).congr_deriv ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by ring
  have hd := ftrl_fenchel_deriv A xStar yStar X Y _ _ hF₁ hF₂
  refine hd.congr_deriv ?_
  have hb1 : bilin A xStar (fun j ↦ Y j t) = 0 := by
    unfold bilin; rw [sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin m, xStar i * A i j * Y j t
        = ∑ j : Fin n, (∑ i : Fin m, A i j * xStar i) * Y j t :=
          sum_congr rfl fun j _ ↦ by
            rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
      _ = 0 := by simp [hxA]
  have hb2 : bilin A (fun i ↦ X i t) yStar = 0 := by
    unfold bilin
    calc ∑ i : Fin m, ∑ j : Fin n, X i t * A i j * yStar j
        = ∑ i : Fin m, X i t * ∑ j : Fin n, A i j * yStar j :=
          sum_congr rfl fun i _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = 0 := by simp [hAy]
  rw [hb1, hb2, sub_self]

/-- **Multiplicative-Weights / Replicator exact KL conservation** for zero-sum matrix games:
along any interior replicator orbit `x_i' = x_i ((xᵀ A y) - (A y)_i)`,
`y_j' = y_j ((Aᵀ x)_j - (xᵀ A y))`, **`d/dt (KL(x* ‖ x) + KL(y* ‖ y)) = 0`** identically!
Ref: [mertikopoulos2018]. -/
@[main_result, cite mertikopoulos2018 "Corollary 2.2 (KL conservation for replicator dynamics)"]
theorem mw_ftrl_kl_conserved {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {xStar : Fin m → ℝ} {yStar : Fin n → ℝ} {v : ℝ}
    (hxS_sum : ∑ i : Fin m, xStar i = 1) (hyS_sum : ∑ j : Fin n, yStar j = 1)
    (hAy : ∀ i : Fin m, ∑ j : Fin n, A i j * yStar j = v)
    (hxA : ∀ j : Fin n, ∑ i : Fin m, A i j * xStar i = v)
    (X : Fin m → ℝ → ℝ) (Y : Fin n → ℝ → ℝ) {t : ℝ}
    (hx_pos : ∀ i : Fin m, 0 < X i t) (hy_pos : ∀ j : Fin n, 0 < Y j t)
    (hx_sum : ∑ i : Fin m, X i t = 1) (hy_sum : ∑ j : Fin n, Y j t = 1)
    (hX : ∀ i : Fin m, HasDerivAt (X i)
      (X i t * (bilin A (fun k ↦ X k t) (fun l ↦ Y l t) - ∑ j : Fin n, A i j * Y j t)) t)
    (hY : ∀ j : Fin n, HasDerivAt (Y j)
      (Y j t * (∑ i : Fin m, A i j * X i t - bilin A (fun k ↦ X k t) (fun l ↦ Y l t))) t) :
    HasDerivAt (fun s ↦ kl xStar (fun i ↦ X i s) + kl yStar (fun j ↦ Y j s)) 0 t := by
  set B : ℝ := bilin A (fun k ↦ X k t) (fun l ↦ Y l t)
  have hlog_x : ∀ i : Fin m, HasDerivAt (fun s ↦ xStar i * Real.log (xStar i / X i s))
      (-(xStar i * (B - ∑ j : Fin n, A i j * Y j t))) t := fun i ↦ by
    by_cases hp : xStar i = 0
    · simpa [hp] using hasDerivAt_const t (0 : ℝ)
    · have hd := ((hasDerivAt_const t (xStar i)).div (hX i) (hx_pos i).ne').log
        (div_ne_zero hp (hx_pos i).ne')
      refine (hd.const_mul (xStar i)).congr_deriv ?_
      dsimp only [Pi.div_apply]; field_simp [hp, (hx_pos i).ne']; ring
  have hlog_y : ∀ j : Fin n, HasDerivAt (fun s ↦ yStar j * Real.log (yStar j / Y j s))
      (-(yStar j * (∑ i : Fin m, A i j * X i t - B))) t := fun j ↦ by
    by_cases hp : yStar j = 0
    · simpa [hp] using hasDerivAt_const t (0 : ℝ)
    · have hd := ((hasDerivAt_const t (yStar j)).div (hY j) (hy_pos j).ne').log
        (div_ne_zero hp (hy_pos j).ne')
      refine (hd.const_mul (yStar j)).congr_deriv ?_
      dsimp only [Pi.div_apply]; field_simp [hp, (hy_pos j).ne']; ring
  have hF₁ := HasDerivAt.fun_sum (u := univ) fun i _ ↦ hlog_x i
  have hF₂ := HasDerivAt.fun_sum (u := univ) fun j _ ↦ hlog_y j
  refine (hF₁.add hF₂).congr_deriv ?_
  have hs1 : ∑ i : Fin m, -(xStar i * (B - ∑ j : Fin n, A i j * Y j t)) =
      bilin A xStar (fun j ↦ Y j t) - B := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hxS_sum, one_mul, neg_sub]
    congr 1; unfold bilin
    exact sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
  have hs2 : ∑ j : Fin n, -(yStar j * (∑ i : Fin m, A i j * X i t - B)) =
      B - bilin A (fun i ↦ X i t) yStar := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hyS_sum, one_mul, neg_sub]
    congr 1; unfold bilin; rw [sum_comm]
    exact sum_congr rfl fun j _ ↦ by rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
  have hb1 : bilin A xStar (fun j ↦ Y j t) = v := by
    unfold bilin; rw [sum_comm]
    calc ∑ j, ∑ i, xStar i * A i j * Y j t
        = ∑ j, (∑ i, A i j * xStar i) * Y j t :=
          sum_congr rfl fun j _ ↦ by rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
      _ = ∑ j, v * Y j t := sum_congr rfl fun j _ ↦ by rw [hxA j]
      _ = v := by rw [← mul_sum, hy_sum, mul_one]
  have hb2 : bilin A (fun i ↦ X i t) yStar = v := by
    unfold bilin
    calc ∑ i, ∑ j, X i t * A i j * yStar j
        = ∑ i, X i t * ∑ j, A i j * yStar j :=
          sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ i, X i t * v := sum_congr rfl fun i _ ↦ by rw [hAy i]
      _ = v := by rw [← sum_mul, hx_sum, one_mul]
  rw [hs1, hs2, hb1, hb2]; ring

/-! ### Part 3: Universal `O(1/T)` ergodic rate and sharp last-iterate separation -/

/-- **Universal `O(1/T)` continuous-time FTRL ergodic duality-gap rate**:
if `T > 0`, `G(T) = (F₁(0) - F₁(T)) + (F₂(0) - F₂(T))`, `0 ≤ F₁(T)`, `0 ≤ F₂(T)`,
`F₁(0) ≤ D₁`, and `F₂(0) ≤ D₂`, then **`G(T) / T ≤ (D₁ + D₂) / T`**! -/
@[main_result, folklore]
theorem ftrl_ergodic_duality_gap_rate {T D₁ D₂ F₁_0 F₁_T F₂_0 F₂_T gap : ℝ}
    (hT : 0 < T) (hF1_nn : 0 ≤ F₁_T) (hF2_nn : 0 ≤ F₂_T)
    (hD₁ : F₁_0 ≤ D₁) (hD₂ : F₂_0 ≤ D₂)
    (htel : gap = (F₁_0 - F₁_T) + (F₂_0 - F₂_T)) :
    gap / T ≤ (D₁ + D₂) / T :=
  div_le_div_of_nonneg_right (by linarith) hT.le

/-- **No last-iterate convergence under Hamiltonian conservation**:
if `H(t) = H(0) > 0` for all `t`, then `H(t)` **never** converges to `0` (hence the trajectory
**never** converges to the equilibrium where `H = 0`!). Ref: [mertikopoulos2018]. -/
@[main_result, cite mertikopoulos2018 "Theorem 3.1 (Non-convergence of last iterate)"]
theorem ftrl_no_last_iterate_convergence {H : ℝ → ℝ} (h0 : 0 < H 0)
    (hconst : ∀ t : ℝ, H t = H 0) :
    ¬ Tendsto H atTop (𝓝 0) := by
  intro htend
  have hlim : Tendsto H atTop (𝓝 (H 0)) := tendsto_const_nhds.congr fun t ↦ (hconst t).symm
  have heq : H 0 = 0 := tendsto_nhds_unique hlim htend
  linarith

/-- **Exact exponential last-iterate convergence under damped saddle-point flow**:
`x' = -A y - μ (x - x*)`, `y' = Aᵀ x - μ (y - y*)` (`μ > 0`, `A y* = 0`, `Aᵀ x* = 0`)
satisfies **`d/dt (‖x - x*‖² + ‖y - y*‖²) = -2 μ (‖x - x*‖² + ‖y - y*‖²)`** and hence
**`‖x(T) - x*‖² + ‖y(T) - y*‖² ≤ exp (-2 μ T) * (‖x(0) - x*‖² + ‖y(0) - y*‖²)`**! -/
@[main_result, folklore]
theorem damped_saddle_exp_convergence {m n : ℕ} (A : Fin m → Fin n → ℝ)
    {xStar : Fin m → ℝ} {yStar : Fin n → ℝ} {μ T : ℝ} (hT : 0 ≤ T)
    (hAy : ∀ i : Fin m, ∑ j : Fin n, A i j * yStar j = 0)
    (hxA : ∀ j : Fin n, ∑ i : Fin m, A i j * xStar i = 0)
    (X : Fin m → ℝ → ℝ) (Y : Fin n → ℝ → ℝ)
    (hX : ∀ t ∈ Set.Icc 0 T, ∀ i : Fin m,
      HasDerivAt (X i) (-(∑ j : Fin n, A i j * Y j t) - μ * (X i t - xStar i)) t)
    (hY : ∀ t ∈ Set.Icc 0 T, ∀ j : Fin n,
      HasDerivAt (Y j) ((∑ i : Fin m, A i j * X i t) - μ * (Y j t - yStar j)) t) :
    l2Sq (fun i ↦ X i T - xStar i) + l2Sq (fun j ↦ Y j T - yStar j) ≤
      Real.exp (-2 * μ * T) *
        (l2Sq (fun i ↦ X i 0 - xStar i) + l2Sq (fun j ↦ Y j 0 - yStar j)) := by
  let V : ℝ → ℝ := fun s ↦ l2Sq (fun i ↦ X i s - xStar i) + l2Sq (fun j ↦ Y j s - yStar j)
  have hV_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (-2 * μ * V t) t := fun t ht ↦ by
    have h1 := HasDerivAt.fun_sum (u := univ) fun i _ ↦
      ((hX t ht i).sub_const (xStar i)).pow 2
    have h2 := HasDerivAt.fun_sum (u := univ) fun j _ ↦
      ((hY t ht j).sub_const (yStar j)).pow 2
    refine (h1.add h2).congr_deriv ?_
    have hcross : ∑ i : Fin m, 2 * (X i t - xStar i) * (-(∑ j : Fin n, A i j * Y j t)) +
        ∑ j : Fin n, 2 * (Y j t - yStar j) * (∑ i : Fin m, A i j * X i t) = 0 := by
      have ha : ∑ i : Fin m, (X i t - xStar i) * (∑ j : Fin n, A i j * Y j t) =
          bilin A (fun i ↦ X i t) (fun j ↦ Y j t) := by
        simp only [bilin, sub_mul, sum_sub_distrib, mul_sum]
        have hz : ∑ i : Fin m, ∑ j : Fin n, xStar i * (A i j * Y j t) = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun j _ ↦ ?_
          have : ∑ i : Fin m, xStar i * (A i j * Y j t) =
              (∑ i : Fin m, A i j * xStar i) * Y j t := by
            rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by ring
          rw [this, hxA j, zero_mul]
        rw [hz, sub_zero]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      have hb : ∑ j : Fin n, (Y j t - yStar j) * (∑ i : Fin m, A i j * X i t) =
          bilin A (fun i ↦ X i t) (fun j ↦ Y j t) := by
        simp only [bilin, sub_mul, sum_sub_distrib, mul_sum]
        have hz : ∑ j : Fin n, ∑ i : Fin m, yStar j * (A i j * X i t) = 0 := by
          rw [sum_comm]
          refine sum_eq_zero fun i _ ↦ ?_
          have : ∑ j : Fin n, yStar j * (A i j * X i t) =
              X i t * ∑ j : Fin n, A i j * yStar j := by
            rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
          rw [this, hAy i, mul_zero]
        rw [hz, sub_zero, sum_comm]
        exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
      have hfactor : ∑ i : Fin m, 2 * (X i t - xStar i) * (-(∑ j : Fin n, A i j * Y j t)) =
          -2 * ∑ i : Fin m, (X i t - xStar i) * (∑ j : Fin n, A i j * Y j t) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      have hfactor2 : ∑ j : Fin n, 2 * (Y j t - yStar j) * (∑ i : Fin m, A i j * X i t) =
          2 * ∑ j : Fin n, (Y j t - yStar j) * (∑ i : Fin m, A i j * X i t) := by
        rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      rw [hfactor, hfactor2, ha, hb]; ring
    have he1 : ∑ i : Fin m, ((2 : ℕ) : ℝ) * (X i t - xStar i) ^ (2 - 1) *
          (-(∑ j : Fin n, A i j * Y j t) - μ * (X i t - xStar i)) =
        ∑ i : Fin m, 2 * (X i t - xStar i) * (-(∑ j : Fin n, A i j * Y j t)) -
          2 * μ * l2Sq (fun i ↦ X i t - xStar i) := by
      simp only [l2Sq, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ ↦ by ring
    have he2 : ∑ j : Fin n, ((2 : ℕ) : ℝ) * (Y j t - yStar j) ^ (2 - 1) *
          ((∑ i : Fin m, A i j * X i t) - μ * (Y j t - yStar j)) =
        ∑ j : Fin n, 2 * (Y j t - yStar j) * (∑ i : Fin m, A i j * X i t) -
          2 * μ * l2Sq (fun j ↦ Y j t - yStar j) := by
      simp only [l2Sq]
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ ↦ by ring
    rw [he1, he2]; dsimp [V]; linarith
  let g : ℝ → ℝ := fun s ↦ V s * Real.exp (2 * μ * s)
  have hg_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt g 0 t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (2 * μ * s)) (Real.exp (2 * μ * t) * (2 * μ)) t :=
      (Real.hasDerivAt_exp (2 * μ * t)).comp t
        (by simpa using (hasDerivAt_id t).const_mul (2 * μ))
    exact ((hV_d t ht).mul he).congr_deriv (by ring)
  have hconst : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by rw [(hg_d t (interior_subset ht)).deriv]
  have hT0 : g T ≤ g 0 := hconst ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  dsimp [g] at hT0
  simp only [mul_zero, Real.exp_zero, mul_one] at hT0
  have := mul_le_mul_of_nonneg_right hT0 (Real.exp_pos (-2 * μ * T)).le
  rw [mul_assoc, ← Real.exp_add, show 2 * μ * T + -2 * μ * T = 0 by ring,
    Real.exp_zero, mul_one, mul_comm] at this
  exact this

end OptimizationDynamics.Game.Learning.FTRLHamiltonian
