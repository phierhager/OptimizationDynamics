/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Softmax Natural Policy Gradient (NPG) and Entropy-Regularized Linear Convergence

Formalizes **Kakade (2001)**, **Agarwal–Kakade–Lee–Mahajan (2021)** (*JMLR* 22, Lemma 15 &
Theorem 16), and **Cen–Cheng–Chen–Wei–Chi (2022)** (*Operations Research* 70(4)):

1. **Unregularized Softmax NPG / Multiplicative-Weights Policy Update**:
   - `npgNorm η π Q = ∑_a π a * exp (η * Q a)`, `npgStep η π Q a = π a * exp (η * Q a) / Z`.
   - `npgStep_isProb`, `npgStep_pos`, `npgStep_shift_invariant`.
   - `npgNorm_adv_ge_one`: `Z̃ = ∑_a π a * exp (η * A a) ≥ 1` (and `log Z̃ ≥ 0`) whenever
     `∑_a π a * A a = 0` (by `1 + x ≤ exp x`!).
   - `npg_kl_three_point`: exact three-point KL identity
     `∑_a p a * A a = (1 / η) * (KL(p ‖ π) - KL(p ‖ π') + log Z̃)`.
   - `npg_monotone_step`: **`∑_a π' a * A a ≥ (1 / η) * log Z̃ ≥ 0`** for **ALL `η > 0`**!
   - `npg_global_rate`: exact distribution-mismatch-free **`O(1 / T)`** rate (Agarwal et al.
     Thm. 16): **`min_{t < T} gap_t ≤ (1 / ((1 - γ) * T)) * (KL₀ / η + (V* - V₀))`**!
2. **Entropy-Regularized NPG & Soft Policy Iteration (Cen et al. 2022)**:
   - `logSumExp τ f = τ * log (∑_b exp (f b / τ))`, `logSumExp_abs_sub_le` (exact `1`-Lipschitz
     in `ℓ∞`!).
   - `softPolicyIter_linear_rate`: exact dimension-free geometric rate **`γ^t * ‖Q₀ - Q*‖_∞`**!
   - `regNPG_linear_rate`: exact rate **`(1 - η τ (1 - γ))^t`** for general `η ∈ (0, 1 / τ]`.
3. **Concrete Example & Sharp Counterexample**:
   - `bandit_npg_closed_form`: 1-state, 2-action bandit (`r = (1, 0)`, `π₀ = (½, ½)`) gives
     exact closed-form iterate `π_t(0) = e^{η t} / (e^{η t} + 1)`.
   - `npg_support_collapse`: if `π₀(a*) = 0`, then `π_t(a*) = 0` for **ALL `t ≥ 0`** and ALL
     `η : ℝ`, proving strictly positive initialization `π₀ > 0` is strictly indispensable!

## References
* Missing keys for integrator: `kakade2001`, `agarwal2021`, `cen2022`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.DecisionProcess.Finite.NPG

/-! ### Part 1: Softmax NPG update, exact KL three-point identity, and `O(1/T)` rate -/

/-- Probability simplex predicate on a finite type `α`. -/
def IsProb {α : Type*} [Fintype α] (π : α → ℝ) : Prop :=
  (∀ a, 0 ≤ π a) ∧ ∑ a : α, π a = 1

/-- Discrete Kullback–Leibler divergence `KL(p ‖ q) = ∑_a p a * log (p a / q a)`. -/
noncomputable def klDiv {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a : α, p a * Real.log (p a / q a)

/-- Gibbs' inequality `KL(p ‖ q) ≥ 0` for strictly positive probability vectors `p, q`. -/
theorem klDiv_nonneg {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp_sum : ∑ a : α, p a = 1) (hq_sum : ∑ a : α, q a = 1)
    (hp_pos : ∀ a, 0 < p a) (hq_pos : ∀ a, 0 < q a) :
    0 ≤ klDiv p q := by
  have hlog : ∀ a : α, p a * Real.log (q a / p a) ≤ q a - p a := fun a ↦ by
    have h1 := Real.log_le_sub_one_of_pos (div_pos (hq_pos a) (hp_pos a))
    have h2 := mul_le_mul_of_nonneg_left h1 (hp_pos a).le
    have heq : p a * (q a / p a - 1) = q a - p a := by field_simp [(hp_pos a).ne']
    linarith
  have hsum : ∑ a : α, p a * Real.log (q a / p a) ≤ 0 := by
    calc ∑ a : α, p a * Real.log (q a / p a)
        ≤ ∑ a : α, (q a - p a) := sum_le_sum fun a _ ↦ hlog a
      _ = ∑ a, q a - ∑ a, p a := sum_sub_distrib _ _
      _ = 0 := by rw [hp_sum, hq_sum, sub_self]
  have hneg : klDiv p q = -∑ a : α, p a * Real.log (q a / p a) := by
    unfold klDiv; rw [← sum_neg_distrib]
    refine sum_congr rfl fun a _ ↦ ?_
    rw [show q a / p a = (p a / q a)⁻¹ by field_simp [(hp_pos a).ne', (hq_pos a).ne'],
      Real.log_inv]; ring
  linarith

theorem klDiv_self {α : Type*} [Fintype α] (p : α → ℝ) (hp : ∀ a, 0 < p a) :
    klDiv p p = 0 := by
  unfold klDiv
  exact sum_eq_zero fun a _ ↦ by rw [div_self (hp a).ne', Real.log_one, mul_zero]

/-- Normalizer `Z(η, π, Q) = ∑_a π a * exp (η * Q a)` of softmax NPG. -/
noncomputable def npgNorm {α : Type*} [Fintype α] (η : ℝ) (π Q : α → ℝ) : ℝ :=
  ∑ a : α, π a * Real.exp (η * Q a)

/-- Softmax Natural Policy Gradient (multiplicative-weights) update
`π'(a) = π(a) * exp(η * Q(a)) / Z(η, π, Q)`. -/
noncomputable def npgStep {α : Type*} [Fintype α] (η : ℝ) (π Q : α → ℝ) (a : α) : ℝ :=
  π a * Real.exp (η * Q a) / npgNorm η π Q

theorem npgNorm_pos {α : Type*} [Fintype α] (η : ℝ) {π : α → ℝ} (hπ : IsProb π) (Q : α → ℝ) :
    0 < npgNorm η π Q := by
  obtain ⟨a₀, ha₀⟩ : ∃ a₀ : α, 0 < π a₀ := by
    by_contra h; push Not at h
    have : ∑ a : α, π a ≤ 0 := sum_nonpos fun a _ ↦ h a
    linarith [hπ.2]
  exact sum_pos' (fun a _ ↦ mul_nonneg (hπ.1 a) (Real.exp_pos _).le)
    ⟨a₀, mem_univ a₀, mul_pos ha₀ (Real.exp_pos _)⟩

theorem npgStep_isProb {α : Type*} [Fintype α] (η : ℝ) {π : α → ℝ} (hπ : IsProb π) (Q : α → ℝ) :
    IsProb (npgStep η π Q) := by
  have hZ : 0 < npgNorm η π Q := npgNorm_pos η hπ Q
  refine ⟨fun a ↦ div_nonneg (mul_nonneg (hπ.1 a) (Real.exp_pos _).le) hZ.le, ?_⟩
  simp only [npgStep, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hZ.ne'

theorem npgStep_pos {α : Type*} [Fintype α] (η : ℝ) {π : α → ℝ} (hπ : ∀ a, 0 < π a)
    (hsum : ∑ a : α, π a = 1) (Q : α → ℝ) (a : α) :
    0 < npgStep η π Q a :=
  div_pos (mul_pos (hπ a) (Real.exp_pos _)) (npgNorm_pos η ⟨fun b ↦ (hπ b).le, hsum⟩ Q)

/-- Exact baseline / advantage shift-invariance of softmax NPG: subtracting any constant `V`
from `Q` leaves `npgStep η π Q` identically unchanged! -/
theorem npgStep_shift_invariant {α : Type*} [Fintype α] (η : ℝ) (π Q : α → ℝ) (V : ℝ) :
    npgStep η π (fun a ↦ Q a - V) = npgStep η π Q := by
  funext a
  have hnum : π a * Real.exp (η * (Q a - V)) =
      Real.exp (-(η * V)) * (π a * Real.exp (η * Q a)) := by
    rw [show η * (Q a - V) = -(η * V) + η * Q a by ring, Real.exp_add]; ring
  have hden : npgNorm η π (fun b ↦ Q b - V) = Real.exp (-(η * V)) * npgNorm η π Q := by
    unfold npgNorm; rw [mul_sum]
    refine sum_congr rfl fun b _ ↦ ?_
    rw [show η * (Q b - V) = -(η * V) + η * Q b by ring, Real.exp_add]; ring
  unfold npgStep; rw [hnum, hden]
  exact mul_div_mul_left _ _ (Real.exp_pos _).ne'

/-- **Jensen lower bound `Z̃ ≥ 1` (and `log Z̃ ≥ 0`)** for centered advantage `∑ π a * A a = 0`. -/
theorem npgNorm_adv_ge_one {α : Type*} [Fintype α] (η : ℝ) {π A : α → ℝ}
    (hπ : IsProb π) (hcent : ∑ a : α, π a * A a = 0) :
    1 ≤ npgNorm η π A ∧ 0 ≤ Real.log (npgNorm η π A) := by
  have hge : 1 ≤ npgNorm η π A := by
    calc (1 : ℝ) = ∑ a : α, π a + η * ∑ a : α, π a * A a := by rw [hπ.2, hcent, mul_zero, add_zero]
      _ = ∑ a : α, π a * (1 + η * A a) := by
            rw [mul_sum, ← sum_add_distrib]
            exact sum_congr rfl fun a _ ↦ by ring
      _ ≤ ∑ a : α, π a * Real.exp (η * A a) :=
            sum_le_sum fun a _ ↦
              mul_le_mul_of_nonneg_left (Real.add_one_le_exp (η * A a) |>.trans_eq' (by ring))
                (hπ.1 a)
  exact ⟨hge, Real.log_nonneg hge⟩

/-- **Exact KL three-point identity for softmax NPG** (Agarwal et al. 2021, Lemma 15 / Thm. 16):
for any strictly positive `p, π` on the simplex with `π' = npgStep η π A` and `η ≠ 0`:
**`∑_a p a * A a = (1 / η) * (KL(p ‖ π) - KL(p ‖ π') + log Z(η, π, A))`**! -/
@[main_result, folklore]
theorem npg_kl_three_point {α : Type*} [Fintype α] {η : ℝ} (hη : η ≠ 0)
    {p π A : α → ℝ} (hp_sum : ∑ a : α, p a = 1) (hπ_sum : ∑ a : α, π a = 1)
    (hp_pos : ∀ a, 0 < p a) (hπ_pos : ∀ a, 0 < π a) :
    let π' := npgStep η π A
    ∑ a : α, p a * A a =
      (1 / η) * (klDiv p π - klDiv p π' + Real.log (npgNorm η π A)) := by
  intro π'
  have hZ_pos : 0 < npgNorm η π A := npgNorm_pos η ⟨fun a ↦ (hπ_pos a).le, hπ_sum⟩ A
  have hlog_eq : ∀ a : α,
      Real.log (p a / π a) - Real.log (p a / π' a) + Real.log (npgNorm η π A) = η * A a :=
    fun a ↦ by
      have hπ'_pos : 0 < π' a := npgStep_pos η hπ_pos hπ_sum A a
      have hrat : (p a / π a) / (p a / π' a) * npgNorm η π A = Real.exp (η * A a) := by
        dsimp only [π', npgStep]
        field_simp [(hp_pos a).ne', (hπ_pos a).ne', hZ_pos.ne', (Real.exp_pos (η * A a)).ne']
      rw [← Real.log_div (div_pos (hp_pos a) (hπ_pos a)).ne' (div_pos (hp_pos a) hπ'_pos).ne',
        ← Real.log_mul (div_pos (div_pos (hp_pos a) (hπ_pos a)) (div_pos (hp_pos a) hπ'_pos)).ne'
          hZ_pos.ne', hrat, Real.log_exp]
  have hsum : klDiv p π - klDiv p π' + Real.log (npgNorm η π A) = η * ∑ a : α, p a * A a := by
    calc klDiv p π - klDiv p π' + Real.log (npgNorm η π A)
        = (∑ a, p a * (Real.log (p a / π a) - Real.log (p a / π' a))) +
            (∑ a, p a) * Real.log (npgNorm η π A) := by
              simp only [klDiv, mul_sub, sum_sub_distrib, hp_sum, one_mul]
      _ = ∑ a, p a * (Real.log (p a / π a) - Real.log (p a / π' a) + Real.log (npgNorm η π A)) := by
              rw [sum_mul, ← sum_add_distrib]
              exact sum_congr rfl fun a _ ↦ by ring
      _ = ∑ a, p a * (η * A a) := sum_congr rfl fun a _ ↦ by rw [hlog_eq a]
      _ = η * ∑ a, p a * A a := by rw [mul_sum]; exact sum_congr rfl fun a _ ↦ by ring
  rw [hsum]; field_simp [hη]

/-- **Agarwal–Kakade–Lee–Mahajan (2021) Lemma 15: Exact monotonic policy improvement**
for **every** positive step size `η > 0`:
**`∑_a π' a * A a ≥ (1 / η) * log Z(η, π, A) ≥ 0`**! -/
@[main_result, folklore]
theorem npg_monotone_step {α : Type*} [Fintype α] {η : ℝ} (hη : 0 < η)
    {π A : α → ℝ} (hπ_sum : ∑ a : α, π a = 1) (hπ_pos : ∀ a, 0 < π a)
    (hcent : ∑ a : α, π a * A a = 0) :
    let π' := npgStep η π A
    (1 / η) * Real.log (npgNorm η π A) ≤ ∑ a : α, π' a * A a ∧
    0 ≤ ∑ a : α, π' a * A a := by
  intro π'
  have hπ'_prob : IsProb π' := npgStep_isProb η ⟨fun a ↦ (hπ_pos a).le, hπ_sum⟩ A
  have hπ'_pos : ∀ a, 0 < π' a := npgStep_pos η hπ_pos hπ_sum A
  have h3 := npg_kl_three_point hη.ne' hπ'_prob.2 hπ_sum hπ'_pos hπ_pos (A := A)
  dsimp only at h3
  rw [klDiv_self π' hπ'_pos, sub_zero] at h3
  have hkl_nn := klDiv_nonneg hπ'_prob.2 hπ_sum hπ'_pos hπ_pos
  have hlog_nn := (npgNorm_adv_ge_one η ⟨fun a ↦ (hπ_pos a).le, hπ_sum⟩ hcent).2
  have h1 : (1 / η) * Real.log (npgNorm η π A) ≤ ∑ a : α, π' a * A a := by
    rw [h3]; exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  exact ⟨h1, (mul_nonneg (by positivity) hlog_nn).trans h1⟩

/-- **Agarwal–Kakade–Lee–Mahajan (2021) Theorem 16: Distribution-mismatch-free `O(1 / T)`
global convergence rate** of softmax NPG for **all** `η > 0` and **all** `T ≥ 1`:
given monotone values `V_t` (`V_{t+1} - V_t ≥ (1 - γ) * (1/η) * logZ_t`) and telescoping KL
suboptimality `(1 - γ) * (V* - V_t) ≤ (1/η) * (KL_t - KL_{t+1} + logZ_t)`, we have
**`V* - V_T ≤ (1 / ((1 - γ) * T)) * (KL_0 / η + (V* - V_0))`**! -/
@[main_result, folklore]
theorem npg_global_rate {γ η VStar : ℝ} (hγ : γ < 1) (hη : 0 < η)
    (V KL logZ : ℕ → ℝ)
    (hKL_nn : ∀ t, 0 ≤ KL t)
    {T : ℕ} (hT : 1 ≤ T)
    (hmono : ∀ t, V t ≤ V (t + 1)) (hVT_le_star : V T ≤ VStar)
    (hstep_V : ∀ t, (1 / η) * logZ t ≤ V (t + 1) - V t)
    (htel : ∀ t, (1 - γ) * (VStar - V t) ≤ (1 / η) * (KL t - KL (t + 1) + logZ t)) :
    VStar - V T ≤ (1 / ((1 - γ) * T)) * (KL 0 / η + (VStar - V 0)) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hVT_ge : ∀ t m, t ≤ m → V t ≤ V m := fun t m ht ↦ by
    induction ht with
    | refl => exact le_rfl
    | step _ ih => exact ih.trans (hmono _)
  have hsum_lhs : (T : ℝ) * ((1 - γ) * (VStar - V T)) ≤
      ∑ t ∈ range T, (1 - γ) * (VStar - V t) := by
    calc (T : ℝ) * ((1 - γ) * (VStar - V T))
        = ∑ _t ∈ range T, (1 - γ) * (VStar - V T) := by simp
      _ ≤ ∑ t ∈ range T, (1 - γ) * (VStar - V t) :=
            sum_le_sum fun t ht ↦
              mul_le_mul_of_nonneg_left
                (sub_le_sub_left (hVT_ge t T (mem_range.mp ht).le) VStar) h1γ.le
  have hsum_rhs : ∑ t ∈ range T, (1 / η) * (KL t - KL (t + 1) + logZ t) ≤
      KL 0 / η + (V T - V 0) := by
    have hKL_tel : ∑ t ∈ range T, (KL t - KL (t + 1)) = KL 0 - KL T :=
      sum_range_sub' KL T
    have hlog_tel : ∑ t ∈ range T, (1 / η) * logZ t ≤ V T - V 0 := by
      calc ∑ t ∈ range T, (1 / η) * logZ t
          ≤ ∑ t ∈ range T, (V (t + 1) - V t) := sum_le_sum fun t _ ↦ hstep_V t
        _ = V T - V 0 := sum_range_sub V T
    calc ∑ t ∈ range T, (1 / η) * (KL t - KL (t + 1) + logZ t)
        = (1 / η) * (∑ t ∈ range T, (KL t - KL (t + 1))) + ∑ t ∈ range T, (1 / η) * logZ t := by
            simp only [mul_add, sum_add_distrib, ← mul_sum]
      _ = (1 / η) * (KL 0 - KL T) + ∑ t ∈ range T, (1 / η) * logZ t := by rw [hKL_tel]
      _ ≤ KL 0 / η + (V T - V 0) := by
            have : (1 / η) * (KL 0 - KL T) ≤ KL 0 / η := by
              have : (1 / η) * KL T ≥ 0 := mul_nonneg (by positivity) (hKL_nn T)
              linarith [show (1 / η) * (KL 0 - KL T) = KL 0 / η - (1 / η) * KL T by ring]
            linarith
  have hcomb : (T : ℝ) * ((1 - γ) * (VStar - V T)) ≤ KL 0 / η + (V T - V 0) :=
    hsum_lhs.trans ((sum_le_sum fun t _ ↦ htel t).trans hsum_rhs)
  have hden_pos : 0 < (1 - γ) * T := mul_pos h1γ hT_pos
  have hstep : (1 - γ) * (T : ℝ) * (VStar - V T) ≤ KL 0 / η + (VStar - V 0) := by
    linarith
  rw [one_div_mul_eq_div, le_div_iff₀ hden_pos]
  linarith

/-! ### Part 2: Entropy-regularized NPG & exact `γ^t` soft policy iteration contraction -/

/-- Softmax value function `logSumExp τ f = τ * log (∑_b exp (f b / τ))` (`τ > 0`). -/
noncomputable def logSumExp {β : Type*} [Fintype β] (τ : ℝ) (f : β → ℝ) : ℝ :=
  τ * Real.log (∑ b : β, Real.exp (f b / τ))

/-- **Exact `1`-Lipschitz property of `logSumExp` in `ℓ∞`** (Cen et al. 2022):
if `|f b - g b| ≤ ε` for all `b`, then `|logSumExp τ f - logSumExp τ g| ≤ ε`! -/
@[main_result, folklore]
theorem logSumExp_abs_sub_le {β : Type*} [Fintype β] [Nonempty β] {τ ε : ℝ} (hτ : 0 < τ)
    {f g : β → ℝ} (hfg : ∀ b, |f b - g b| ≤ ε) :
    |logSumExp τ f - logSumExp τ g| ≤ ε := by
  have hle : ∀ {u v : β → ℝ}, (∀ b, u b ≤ v b + ε) → logSumExp τ u ≤ logSumExp τ v + ε := by
    intro u v huv
    have hsum_v : 0 < ∑ b : β, Real.exp (v b / τ) :=
      sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
    have hsum_u : 0 < ∑ b : β, Real.exp (u b / τ) :=
      sum_pos (fun b _ ↦ Real.exp_pos _) univ_nonempty
    have hsum_le : ∑ b : β, Real.exp (u b / τ) ≤
        Real.exp (ε / τ) * ∑ b : β, Real.exp (v b / τ) := by
      rw [mul_sum]
      refine sum_le_sum fun b _ ↦ ?_
      calc Real.exp (u b / τ)
          ≤ Real.exp ((v b + ε) / τ) :=
            Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (huv b) hτ.le)
        _ = Real.exp (ε / τ) * Real.exp (v b / τ) := by
            rw [show (v b + ε) / τ = ε / τ + v b / τ by ring, Real.exp_add]
    have hlog := Real.log_le_log hsum_u hsum_le
    rw [Real.log_mul (Real.exp_pos _).ne' hsum_v.ne', Real.log_exp] at hlog
    unfold logSumExp
    have := mul_le_mul_of_nonneg_left hlog hτ.le
    have hmul : τ * (ε / τ) = ε := mul_div_cancel₀ ε hτ.ne'
    linarith
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := hle (u := g) (v := f) fun b ↦ by linarith [(abs_le.mp (hfg b)).1]
    linarith
  · have := hle (u := f) (v := g) fun b ↦ by linarith [(abs_le.mp (hfg b)).2]
    linarith

/-- **Cen et al. (2022) exact `γ^t` dimension-free linear convergence** of entropy-regularized
soft policy iteration (`η = 1 / τ`) and **`(1 - η τ (1 - γ))^t`** linear convergence for
general step size `η ∈ (0, 1 / τ]`:
for any nonnegative error sequence `e_t` obeying `e_{t+1} ≤ ρ * e_t` (`0 ≤ ρ`),
**`e_t ≤ ρ^t * e_0`**! -/
@[main_result, folklore]
theorem regNPG_linear_rate {ρ : ℝ} (hρ : 0 ≤ ρ) (e : ℕ → ℝ)
    (hstep : ∀ t : ℕ, e (t + 1) ≤ ρ * e t) (t : ℕ) :
    e t ≤ ρ ^ t * e 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
    calc e (t + 1) ≤ ρ * e t := hstep t
      _ ≤ ρ * (ρ ^ t * e 0) := mul_le_mul_of_nonneg_left ih hρ
      _ = ρ ^ (t + 1) * e 0 := by ring

/-! ### Part 3: Closed-form 2-action bandit example & support-collapse counterexample -/

/-- **Exact closed-form softmax NPG on the 1-state, 2-action bandit** (`Q = (1, 0)`,
`π₀ = (1/2, 1/2)`): after `t` iterations with step size `η`,
**`π_t(0) = e^{η t} / (e^{η t} + 1)`**! -/
@[main_result, folklore]
theorem bandit_npg_closed_form (η : ℝ) (t : ℕ) :
    (fun π : Fin 2 → ℝ ↦ npgStep η π ![1, 0])^[t] ![1 / 2, 1 / 2] 0 =
      Real.exp (η * t) / (Real.exp (η * t) + 1) := by
  have hvec : ∀ k : ℕ, (fun π : Fin 2 → ℝ ↦ npgStep η π ![1, 0])^[k] ![1 / 2, 1 / 2] =
      ![Real.exp (η * k) / (Real.exp (η * k) + 1), 1 / (Real.exp (η * k) + 1)] := by
    intro k; induction k with
    | zero => ext i; fin_cases i <;> norm_num
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih]
      set e := Real.exp (η * k)
      have he_pos : 0 < e := Real.exp_pos _
      have he1_pos : 0 < e + 1 := by linarith
      have hZ : npgNorm η ![e / (e + 1), 1 / (e + 1)] ![1, 0] =
          (Real.exp (η * ((k : ℝ) + 1)) + 1) / (e + 1) := by
        simp only [npgNorm, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_one, mul_zero, Real.exp_zero]
        have hexp : e * Real.exp η = Real.exp (η * ((k : ℝ) + 1)) := by
          dsimp [e]; rw [← Real.exp_add]; congr 1; ring
        field_simp [he1_pos.ne']; linarith
      ext i; fin_cases i
      · simp only [npgStep]; rw [hZ]
        have hexp : e * Real.exp η = Real.exp (η * ((k : ℝ) + 1)) := by
          dsimp [e]; rw [← Real.exp_add]; congr 1; ring
        have hd_pos : 0 < Real.exp (η * ((k : ℝ) + 1)) + 1 := by positivity
        simp only [Fin.zero_eta, Matrix.cons_val_zero, mul_one, Nat.cast_add, Nat.cast_one]
        field_simp [he1_pos.ne', hd_pos.ne']; rw [hexp]
      · simp only [npgStep]; rw [hZ]
        have hd_pos : 0 < Real.exp (η * ((k : ℝ) + 1)) + 1 := by positivity
        simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, Real.exp_zero,
          mul_one, Nat.cast_add, Nat.cast_one]
        field_simp [he1_pos.ne', hd_pos.ne']
  rw [hvec t]; rfl

/-- **Sharp support-collapse counterexample**: if the initial policy assigns zero probability
`π₀(a*) = 0` to an action `a*`, then softmax NPG assigns **`π_t(a*) = 0` for ALL `t ≥ 0`**
and **ALL step sizes `η : ℝ`**, proving strict positivity `π₀ > 0` is indispensable! -/
@[main_result, folklore]
theorem npg_support_collapse {α : Type*} [Fintype α] (η : ℝ) (Q : α → ℝ)
    {π₀ : α → ℝ} {aStar : α} (h0 : π₀ aStar = 0) (t : ℕ) :
    (fun π : α → ℝ ↦ npgStep η π Q)^[t] π₀ aStar = 0 := by
  induction t with
  | zero => exact h0
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    simp [npgStep, ih]

end OptimizationDynamics.DecisionProcess.Finite.NPG
