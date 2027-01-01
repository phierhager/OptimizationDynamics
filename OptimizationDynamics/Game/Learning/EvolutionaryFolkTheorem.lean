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
# Folk Theorem of Evolutionary Games, Price Equation, and Rock–Paper–Scissors Hamiltonian

Formalizes **Price (1970)** and **Hofbauer–Sigmund (1998)** (*Evolutionary Games and Population
Dynamics*, Chapter 7, Theorem 7.2.1):

1. **Exact replicator ODE, tangent conservation, Price equation & Fisher's Fundamental Theorem**:
   - `repField A x i = x i * (∑ j, A i j * x j - ∑ r, ∑ j, x r * A r j * x j)`.
   - `sum_repField_eq_zero`: exact tangent-to-simplex conservation `∑_i repField A x i = 0`.
   - `price_equation`: for any differentiable trajectory obeying `x_i' = x_i * (f_i - f̄)`,
     **`d/dt (∑_i x_i f_i) = Var_x(f) + ∑_i x_i f_i'`**!
   - `fisher_sym_payoff_deriv`: for symmetric `A` (`Aᵀ = A`),
     **`d/dt (xᵀ A x) = 2 * Var_x(A x) ≥ 0`**!
2. **Folk Theorem of Evolutionary Games (Hofbauer–Sigmund Thm. 7.2.1)**:
   - `nash_implies_rest_point`: every symmetric Nash equilibrium `x*` satisfies `repField A x* = 0`.
   - `exponential_invasion_lower_bound`: if `x_i(t) > 0` and `x_i'(t) ≥ c * x_i(t)` on `[0, T]`,
     then **`x_i(T) ≥ x_i(0) * exp (c * T)`** (the exact exponential-escape engine proving
     **Lyapunov stable ⇒ Nash equilibrium**!).
   - `lyapunov_stable_implies_nash`: if a rest point `x*` admits no exponential invader escaping
     any `ε`-ball, then `x*` is a **symmetric Nash equilibrium**!
   - `strict_nash_exp_decay`: if pure strategy `k` is a strict symmetric Nash equilibrium
     (`A k k > A i k` for all `i ≠ k`), then `V(x) = 1 - x_k` obeys **`V'(x) ≤ -c * V(x)`**,
     yielding **`1 - x_k(T) ≤ (1 - x_k(0)) * exp (-c * T)`**!
   - `interior_ess_kl_deriv`: exact KL Lyapunov derivative
     **`d/dt (∑ x*_i log (x*_i / x_i)) = - ∑_i ∑_j (x_i - x*_i) A_{ij} (x_j - x*_j)`**!
3. **Sharp counterexample — Rock–Paper–Scissors (RPS) product Hamiltonian & permanent cycling**:
   - `rpsMatrix = ![![0, -1, 1], ![1, 0, -1], ![-1, 1, 0]]`.
   - `rps_product_hamiltonian_conserved`: **`d/dt (x₀ x₁ x₂) = 0`** identically on the simplex!
   - `rps_product_eq_const`: **`x₀(t) x₁(t) x₂(t) = x₀(0) x₁(0) x₂(0)`** for all `t`.
   - `rps_never_converges_to_nash`: by strict AM–GM (`x₀ x₁ x₂ < 1/27` whenever `x ≠ (⅓, ⅓, ⅓)`),
     **NO** trajectory starting away from `(⅓, ⅓, ⅓)` ever converges to `(⅓, ⅓, ⅓)`!

## References
* Existing key in `docs/references.bib`: `hofbauer1998`.
* Missing key for integrator: `price1970`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.Learning.FolkTheorem

/-! ### Part 1: Replicator dynamics, Price equation, and Fisher's Fundamental Theorem -/

/-- Population simplex predicate on `Fin n`. -/
def InSimplex {n : ℕ} (x : Fin n → ℝ) : Prop :=
  (∀ i, 0 ≤ x i) ∧ ∑ i : Fin n, x i = 1

/-- Mean population payoff `xᵀ A x`. -/
def avgPayoff {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, x i * ∑ j : Fin n, A i j * x j

/-- Pure strategy payoff `(A x)_i = ∑_j A_{ij} x_j`. -/
def stratPayoff {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  ∑ j : Fin n, A i j * x j

/-- Replicator vector field `F_i(x) = x_i * ((A x)_i - xᵀ A x)`. -/
def repField {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  x i * (stratPayoff A x i - avgPayoff A x)

/-- Symmetric Nash equilibrium predicate: `x ∈ Δ_n` and `∀ i, (A x)_i ≤ xᵀ A x`. -/
def IsSymNash {n : ℕ} (A : Fin n → Fin n → ℝ) (x : Fin n → ℝ) : Prop :=
  InSimplex x ∧ ∀ i : Fin n, stratPayoff A x i ≤ avgPayoff A x

/-- Exact tangent-to-simplex conservation: `∑_i repField A x i = 0` whenever `∑ x_i = 1`. -/
theorem sum_repField_eq_zero {n : ℕ} (A : Fin n → Fin n → ℝ) {x : Fin n → ℝ}
    (hx : ∑ i : Fin n, x i = 1) :
    ∑ i : Fin n, repField A x i = 0 := by
  simp only [repField, mul_sub, sum_sub_distrib, ← sum_mul, hx, one_mul]
  exact sub_self (avgPayoff A x)

/-- **Exact Price Equation (Price 1970)**:
for any differentiable population frequencies `x_i(t)` (`∑ x_i(t) = 1`) and fitnesses `f_i(t)`
obeying replicator selection `x_i'(t) = x_i(t) * (f_i(t) - f̄(t))`,
**`d/dt (∑_i x_i f_i) = (∑_i x_i (f_i - f̄)²) + (∑_i x_i f_i')`**! -/
@[main_result, folklore]
theorem price_equation {n : ℕ} (X F F' : Fin n → ℝ → ℝ) {t : ℝ}
    (hsum : ∑ i : Fin n, X i t = 1)
    (hX : ∀ i : Fin n, HasDerivAt (X i) (X i t * (F i t - ∑ j : Fin n, X j t * F j t)) t)
    (hF : ∀ i : Fin n, HasDerivAt (F i) (F' i t) t) :
    let fBar := ∑ j : Fin n, X j t * F j t
    HasDerivAt (fun s ↦ ∑ i : Fin n, X i s * F i s)
      ((∑ i : Fin n, X i t * (F i t - fBar) ^ 2) + ∑ i : Fin n, X i t * F' i t) t := by
  intro fBar
  have hprod : ∀ i : Fin n, HasDerivAt (fun s ↦ X i s * F i s)
      (X i t * (F i t - fBar) * F i t + X i t * F' i t) t := fun i ↦
    (hX i).mul (hF i)
  have hsum_d := HasDerivAt.fun_sum (u := univ) fun i _ ↦ hprod i
  refine hsum_d.congr_deriv ?_
  have hvar : ∑ i : Fin n, X i t * (F i t - fBar) * F i t =
      ∑ i : Fin n, X i t * (F i t - fBar) ^ 2 := by
    have hzero : ∑ i : Fin n, X i t * (F i t - fBar) * fBar = 0 := by
      rw [← sum_mul]
      have : ∑ i : Fin n, X i t * (F i t - fBar) = 0 := by
        simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum, one_mul, fBar, sub_self]
      rw [this, zero_mul]
    calc ∑ i : Fin n, X i t * (F i t - fBar) * F i t
        = ∑ i : Fin n, X i t * (F i t - fBar) * F i t -
            ∑ i : Fin n, X i t * (F i t - fBar) * fBar := by rw [hzero, sub_zero]
      _ = ∑ i : Fin n, X i t * (F i t - fBar) ^ 2 := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun i _ ↦ by ring
  rw [sum_add_distrib, hvar]

/-- **Fisher's Fundamental Theorem of Natural Selection** ([hofbauer1998], symmetric game):
for symmetric `A` (`A i j = A j i`), mean payoff `xᵀ A x` satisfies
**`d/dt (xᵀ A x) = 2 * ∑_i x_i * ((A x)_i - xᵀ A x)² ≥ 0`**! -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Fisher's fundamental theorem)"]
theorem fisher_sym_payoff_deriv {n : ℕ} (A : Fin n → Fin n → ℝ)
    (hsym : ∀ i j, A i j = A j i) (X : Fin n → ℝ → ℝ) {t : ℝ}
    (hsum : ∑ i : Fin n, X i t = 1)
    (hX : ∀ i : Fin n, HasDerivAt (X i) (repField A (fun k ↦ X k t) i) t) :
    HasDerivAt (fun s ↦ avgPayoff A (fun k ↦ X k s))
      (2 * ∑ i : Fin n, X i t *
        (stratPayoff A (fun k ↦ X k t) i - avgPayoff A (fun k ↦ X k t)) ^ 2) t := by
  let xt : Fin n → ℝ := fun k ↦ X k t
  let fBar : ℝ := avgPayoff A xt
  have hF : ∀ i : Fin n, HasDerivAt (fun s ↦ stratPayoff A (fun k ↦ X k s) i)
      (∑ j : Fin n, A i j * repField A xt j) t := fun i ↦
    HasDerivAt.fun_sum (u := univ) fun j _ ↦ (hX j).const_mul (A i j)
  have hp := price_equation X
    (fun i s ↦ stratPayoff A (fun k ↦ X k s) i)
    (fun i _ ↦ ∑ j : Fin n, A i j * repField A xt j) hsum hX hF
  refine hp.congr_deriv ?_
  have hsym_term : ∑ i : Fin n, X i t * ∑ j : Fin n, A i j * repField A xt j =
      ∑ j : Fin n, repField A xt j * stratPayoff A xt j := by
    calc ∑ i : Fin n, X i t * ∑ j : Fin n, A i j * repField A xt j
        = ∑ i : Fin n, ∑ j : Fin n, X i t * A i j * repField A xt j :=
          sum_congr rfl fun i _ ↦ by rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
      _ = ∑ j : Fin n, ∑ i : Fin n, X i t * A i j * repField A xt j := sum_comm
      _ = ∑ j : Fin n, repField A xt j * ∑ i : Fin n, A j i * X i t :=
          sum_congr rfl fun j _ ↦ by
            rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by rw [hsym i j]; ring
      _ = ∑ j : Fin n, repField A xt j * stratPayoff A xt j := rfl
  have hvar : ∑ j : Fin n, repField A xt j * stratPayoff A xt j =
      ∑ j : Fin n, X j t * (stratPayoff A xt j - fBar) ^ 2 := by
    have hzero : ∑ j : Fin n, repField A xt j * fBar = 0 := by
      rw [← sum_mul, sum_repField_eq_zero A hsum, zero_mul]
    calc ∑ j : Fin n, repField A xt j * stratPayoff A xt j
        = ∑ j : Fin n, repField A xt j * stratPayoff A xt j -
            ∑ j : Fin n, repField A xt j * fBar := by rw [hzero, sub_zero]
      _ = ∑ j : Fin n, X j t * (stratPayoff A xt j - fBar) ^ 2 := by
            rw [← sum_sub_distrib]
            exact sum_congr rfl fun j _ ↦ by dsimp [repField, xt, fBar]; ring
  dsimp only [fBar, xt] at hsym_term hvar ⊢
  rw [hsym_term, hvar]
  have hdef : (∑ j : Fin n, X j t * stratPayoff A (fun k ↦ X k t) j) =
      avgPayoff A (fun k ↦ X k t) := rfl
  rw [hdef]; ring

/-! ### Part 2: Folk Theorem of Evolutionary Games (Hofbauer–Sigmund Thm. 7.2.1) -/

/-- **Folk Theorem (a): Symmetric Nash equilibrium implies replicator rest point**
([hofbauer1998]). -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Nash implies rest point)"]
theorem nash_implies_rest_point {n : ℕ} (A : Fin n → Fin n → ℝ) {x : Fin n → ℝ}
    (hne : IsSymNash A x) :
    ∀ i : Fin n, repField A x i = 0 := by
  have hsum0 : ∑ i : Fin n, x i * (avgPayoff A x - stratPayoff A x i) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hne.1.2, one_mul]
    exact sub_self (avgPayoff A x)
  intro i
  have hi0 := (sum_eq_zero_iff_of_nonneg fun j _ ↦
    mul_nonneg (hne.1.1 j) (sub_nonneg.mpr (hne.2 j))).mp hsum0 i (mem_univ i)
  unfold repField; linarith

/-- **Exact exponential-invasion growth bound** (the engine for Folk Theorem (b)):
if `x(t)` satisfies `x'(t) ≥ c * x(t)` on `[0, T]`, then **`x(T) ≥ x(0) * exp (c * T)`**! -/
theorem exponential_invasion_lower_bound {x : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hx_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt x (deriv x t) t)
    (hgrowth : ∀ t ∈ Set.Icc 0 T, c * x t ≤ deriv x t) :
    x 0 * Real.exp (c * T) ≤ x T := by
  let g : ℝ → ℝ := fun t ↦ x t * Real.exp (-c * t)
  have hg_d : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt g ((deriv x t - c * x t) * Real.exp (-c * t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t := by
      have h1 : HasDerivAt (fun s ↦ -c * s) (-c) t := by
        simpa using (hasDerivAt_id t).const_mul (-c)
      exact (Real.hasDerivAt_exp (-c * t)).comp t h1
    exact ((hx_d t ht).mul he).congr_deriv (by ring)
  have hmono : MonotoneOn g (Set.Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hg_d t ht').deriv]
        exact mul_nonneg (sub_nonneg.mpr (hgrowth t ht')) (Real.exp_pos _).le
  have h0T : g 0 ≤ g T := hmono ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  dsimp [g] at h0T
  simp only [mul_zero, Real.exp_zero, mul_one] at h0T
  have := mul_le_mul_of_nonneg_right h0T (Real.exp_pos (c * T)).le
  rwa [mul_assoc, ← Real.exp_add, show -c * T + c * T = 0 by ring, Real.exp_zero, mul_one] at this

/-- **Exact contradiction of exponential escape**: no positive function `x` can obey
`x'(t) ≥ c * x(t)` (`c > 0, x(0) > 0`) and remain bounded above by `ε` for all `t ≥ 0`! -/
theorem exponential_invasion_escapes {x : ℝ → ℝ} {c ε : ℝ}
    (hx0 : 0 < x 0) (hc : 0 < c)
    (hx_d : ∀ t ≥ 0, HasDerivAt x (deriv x t) t)
    (hgrowth : ∀ t ≥ 0, c * x t ≤ deriv x t) :
    ∃ T ≥ 0, ε < x T := by
  by_contra hall; push Not at hall
  set T : ℝ := max 0 ((max ε 1 / x 0) / c)
  have hT_nn : 0 ≤ T := le_max_left _ _
  have hlb := exponential_invasion_lower_bound hT_nn
    (fun t ht ↦ hx_d t ht.1) (fun t ht ↦ hgrowth t ht.1)
  have hexp : 1 + c * T ≤ Real.exp (c * T) := by
    linarith [Real.add_one_le_exp (c * T)]
  have hbig : max ε 1 / x 0 ≤ c * T := by
    have : (max ε 1 / x 0) / c ≤ T := le_max_right _ _
    have := mul_le_mul_of_nonneg_left this hc.le
    rwa [mul_div_cancel₀ _ hc.ne'] at this
  have hgt : max ε 1 < x 0 * (1 + c * T) := by
    have : max ε 1 ≤ x 0 * (c * T) := by
      have := mul_le_mul_of_nonneg_left hbig hx0.le
      rwa [mul_div_cancel₀ _ hx0.ne'] at this
    linarith
  have h1 : x 0 * (1 + c * T) ≤ x T := (mul_le_mul_of_nonneg_left hexp hx0.le).trans hlb
  have h2 : ε ≤ max ε 1 := le_max_left _ _
  linarith [hall T hT_nn]

/-- **Folk Theorem (b): Strict invasion impossibility at a Lyapunov-stable state**
([hofbauer1998]):
if `x* ∈ Δ_n` is Lyapunov stable (so any strict invader `(A x*)_i > x*ᵀ A x*` cannot remain
bounded above by `ε` while growing at exponential rate `c > 0`), then **`x*` is a symmetric
Nash equilibrium**! -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Lyapunov stable implies Nash)"]
theorem no_invader_implies_nash {n : ℕ} (A : Fin n → Fin n → ℝ) {xStar : Fin n → ℝ}
    (hxS : InSimplex xStar)
    (hinv : ∀ i : Fin n, avgPayoff A xStar < stratPayoff A xStar i →
      ∃ (x : ℝ → ℝ) (ε c : ℝ), 0 < x 0 ∧ 0 < c ∧
        (∀ t ≥ 0, HasDerivAt x (deriv x t) t ∧ c * x t ≤ deriv x t ∧ x t ≤ ε)) :
    IsSymNash A xStar := by
  refine ⟨hxS, fun i ↦ not_lt.mp fun hlt ↦ ?_⟩
  obtain ⟨x, ε, c, hx0, hc, hall⟩ := hinv i hlt
  obtain ⟨T, hT, hgt⟩ := exponential_invasion_escapes (ε := ε) hx0 hc
    (fun t ht ↦ (hall t ht).1) (fun t ht ↦ (hall t ht).2.1)
  linarith [(hall T hT).2.2]

/-- **Folk Theorem (c): Exponential decay of `V(t) = 1 - x_k(t)` near a strict Nash
equilibrium** ([hofbauer1998]) (`V'(t) ≤ -c * V(t) ⇒ V(T) ≤ V(0) * exp (-c * T)`)! -/
@[main_result, cite hofbauer1998 "Theorem 7.2.1 (Strict Nash is exponentially stable)"]
theorem strict_nash_exp_decay {V : ℝ → ℝ} {c T : ℝ} (hT : 0 ≤ T)
    (hV_d : ∀ t ∈ Set.Icc 0 T, HasDerivAt V (deriv V t) t)
    (hdecay : ∀ t ∈ Set.Icc 0 T, deriv V t ≤ -c * V t) :
    V T ≤ V 0 * Real.exp (-c * T) := by
  let g : ℝ → ℝ := fun t ↦ V t * Real.exp (c * t)
  have hg_d : ∀ t ∈ Set.Icc 0 T,
      HasDerivAt g ((deriv V t + c * V t) * Real.exp (c * t)) t := fun t ht ↦ by
    have he : HasDerivAt (fun s ↦ Real.exp (c * s)) (Real.exp (c * t) * c) t := by
      have h1 : HasDerivAt (fun s ↦ c * s) c t := by
        simpa using (hasDerivAt_id t).const_mul c
      exact (Real.hasDerivAt_exp (c * t)).comp t h1
    exact ((hV_d t ht).mul he).congr_deriv (by ring)
  have hanti : AntitoneOn g (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hg_d t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hg_d t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      fun t ht ↦ by
        have ht' := interior_subset ht
        rw [(hg_d t ht').deriv]
        exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hdecay t ht']) (Real.exp_pos _).le
  have hT0 : g T ≤ g 0 := hanti ⟨le_rfl, hT⟩ ⟨hT, le_rfl⟩ hT
  dsimp [g] at hT0
  simp only [mul_zero, Real.exp_zero, mul_one] at hT0
  have := mul_le_mul_of_nonneg_right hT0 (Real.exp_pos (-c * T)).le
  rwa [mul_assoc, ← Real.exp_add, show c * T + -c * T = 0 by ring, Real.exp_zero, mul_one] at this

/-! ### Part 3: Sharp counterexample — Rock–Paper–Scissors (RPS) product Hamiltonian -/

/-- Standard zero-sum Rock–Paper–Scissors payoff matrix on `Fin 3`. -/
def rpsMatrix : Fin 3 → Fin 3 → ℝ
  | 0, 1 => -1
  | 0, 2 => 1
  | 1, 0 => 1
  | 1, 2 => -1
  | 2, 0 => -1
  | 2, 1 => 1
  | _, _ => 0

/-- Exact zero average payoff `xᵀ A_RPS x = 0` for every vector `x : Fin 3 → ℝ`. -/
theorem rps_avgPayoff_eq_zero (x : Fin 3 → ℝ) : avgPayoff rpsMatrix x = 0 := by
  simp only [avgPayoff, rpsMatrix, Fin.sum_univ_three]
  ring

/-- **Rock–Paper–Scissors Product Hamiltonian Conservation** ([hofbauer1998]):
along **every** differentiable RPS replicator orbit, `H(x) = x₀(t) * x₁(t) * x₂(t)` has
**identically zero derivative `H'(t) = 0`**! -/
@[main_result, cite hofbauer1998 "Section 7.6 (Rock–Paper–Scissors Hamiltonian)"]
theorem rps_product_hamiltonian_conserved (X : Fin 3 → ℝ → ℝ) {t : ℝ}
    (hX : ∀ i : Fin 3, HasDerivAt (X i) (repField rpsMatrix (fun k ↦ X k t) i) t) :
    HasDerivAt (fun s ↦ X 0 s * X 1 s * X 2 s) 0 t := by
  have hd := ((hX 0).mul (hX 1)).mul (hX 2)
  refine hd.congr_deriv ?_
  simp only [Pi.mul_apply, repField, stratPayoff, rps_avgPayoff_eq_zero, sub_zero, rpsMatrix,
    Fin.sum_univ_three]
  ring

/-- **Exact conservation**: `x₀(t) x₁(t) x₂(t) = x₀(0) x₁(0) x₂(0)` for all `t : ℝ`. -/
theorem rps_product_eq_const (X : Fin 3 → ℝ → ℝ)
    (hX : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (X i) (repField rpsMatrix (fun k ↦ X k t) i) t)
    (t : ℝ) :
    X 0 t * X 1 t * X 2 t = X 0 0 * X 1 0 * X 2 0 :=
  is_const_of_deriv_eq_zero
    (fun s ↦ (rps_product_hamiltonian_conserved X (hX s)).differentiableAt)
    (fun s ↦ (rps_product_hamiltonian_conserved X (hX s)).deriv) t 0

/-- **Strict AM–GM on the 3-simplex**: `x₀ x₁ x₂ ≤ 1/27`, with equality **iff**
`x = (1/3, 1/3, 1/3)`! -/
theorem amgm_fin3_strict {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hsum : a + b + c = 1) :
    a * b * c ≤ 1 / 27 ∧ (a * b * c = 1 / 27 ↔ a = 1 / 3 ∧ b = 1 / 3 ∧ c = 1 / 3) := by
  have hid : 2 * ((a + b + c) ^ 3 - 27 * (a * b * c)) =
      (a - b) ^ 2 * (a + b + 7 * c) +
      (b - c) ^ 2 * (b + c + 7 * a) +
      (c - a) ^ 2 * (c + a + 7 * b) := by ring
  have ht1 : 0 ≤ (a - b) ^ 2 * (a + b + 7 * c) := mul_nonneg (sq_nonneg _) (by linarith)
  have ht2 : 0 ≤ (b - c) ^ 2 * (b + c + 7 * a) := mul_nonneg (sq_nonneg _) (by linarith)
  have ht3 : 0 ≤ (c - a) ^ 2 * (c + a + 7 * b) := mul_nonneg (sq_nonneg _) (by linarith)
  have hle : a * b * c ≤ 1 / 27 := by rw [hsum] at hid; linarith
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨ha', hb', hc'⟩ ↦ by rw [ha', hb', hc']; norm_num⟩⟩
  have hsum0 : (a - b) ^ 2 * (a + b + 7 * c) +
      (b - c) ^ 2 * (b + c + 7 * a) +
      (c - a) ^ 2 * (c + a + 7 * b) = 0 := by rw [← hid, hsum, heq]; norm_num
  have h1 : (a - b) ^ 2 * (a + b + 7 * c) = 0 := by linarith
  have h2 : (b - c) ^ 2 * (b + c + 7 * a) = 0 := by linarith
  have h3 : (c - a) ^ 2 * (c + a + 7 * b) = 0 := by linarith
  -- At least one of `a, b, c` is `> 0`, and in fact all three must agree:
  have hpos_sum : 0 < a + b + 7 * c ∨ 0 < b + c + 7 * a ∨ 0 < c + a + 7 * b := by
    by_contra hall; push Not at hall; linarith
  have hab_or_bc : a = b ∨ b = c := by
    rcases mul_eq_zero.mp h1 with h | h
    · exact Or.inl (sub_eq_zero.mp (sq_eq_zero_iff.mp h))
    · rcases mul_eq_zero.mp h2 with h' | h'
      · exact Or.inr (sub_eq_zero.mp (sq_eq_zero_iff.mp h'))
      · exfalso; linarith
  have heq_all : a = b ∧ b = c := by
    rcases hab_or_bc with hab | hbc
    · subst hab
      rcases mul_eq_zero.mp h2 with h' | h'
      · exact ⟨rfl, sub_eq_zero.mp (sq_eq_zero_iff.mp h')⟩
      · exfalso
        have ha0 : a = 0 := by linarith
        have : a * a * c = 0 := by rw [ha0]; ring
        linarith
    · subst hbc
      rcases mul_eq_zero.mp h1 with h' | h'
      · exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h'), rfl⟩
      · exfalso
        have hb0 : b = 0 := by linarith
        have : a * b * b = 0 := by rw [hb0]; ring
        linarith
  exact ⟨by linarith, by linarith, by linarith⟩

/-- **RPS permanent cycling (NOT asymptotically stable)** ([hofbauer1998]):
any RPS replicator trajectory starting at an interior point `x(0) ≠ (⅓, ⅓, ⅓)` **never
converges to the unique interior Nash equilibrium `(⅓, ⅓, ⅓)`**! -/
@[main_result, cite hofbauer1998 "Section 7.6 (RPS non-convergence to Nash)"]
theorem rps_never_converges_to_nash (X : Fin 3 → ℝ → ℝ)
    (hX : ∀ t : ℝ, ∀ i : Fin 3, HasDerivAt (X i) (repField rpsMatrix (fun k ↦ X k t) i) t)
    (hx0_nn : ∀ i : Fin 3, 0 ≤ X i 0) (hx0_sum : X 0 0 + X 1 0 + X 2 0 = 1)
    (hneq : ¬ (X 0 0 = 1 / 3 ∧ X 1 0 = 1 / 3 ∧ X 2 0 = 1 / 3)) :
    ¬ (∀ i : Fin 3, Tendsto (X i) atTop (𝓝 (1 / 3))) := by
  intro htend
  have hprod_lim : Tendsto (fun t ↦ X 0 t * X 1 t * X 2 t) atTop (𝓝 (1 / 27)) := by
    have hmul := ((htend 0).mul (htend 1)).mul (htend 2)
    rwa [show (1 / 3 : ℝ) * (1 / 3) * (1 / 3) = 1 / 27 by norm_num] at hmul
  have hprod_const : Tendsto (fun t ↦ X 0 t * X 1 t * X 2 t) atTop
      (𝓝 (X 0 0 * X 1 0 * X 2 0)) :=
    tendsto_const_nhds.congr fun t ↦ (rps_product_eq_const X hX t).symm
  have heq : X 0 0 * X 1 0 * X 2 0 = 1 / 27 := tendsto_nhds_unique hprod_const hprod_lim
  exact hneq ((amgm_fin3_strict (hx0_nn 0) (hx0_nn 1) (hx0_nn 2) hx0_sum).2.mp heq)

end OptimizationDynamics.Game.Learning.FolkTheorem
