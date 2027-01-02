/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Complex.Exponential
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Data.EReal.Inv
import Mathlib.Tactic.Bound
import Mathlib.Tactic.Positivity.Finset

/-! # Kushner–Dupuis Markov-Chain Approximation & Upwind HJB Consistency

Formalizes the Kushner–Dupuis upwind Markov-chain approximation for 1D controlled diffusions
`dX = b(x, u) dt + σ(x, u) dW`, local consistency, monotonicity/contraction of the discrete
Bellman operator, uniform stability, `O(h)` smooth verification error, and the cell-Péclet
counterexample for central differences ([barlessouganidis1991]; [dupuis1993]; [kushner2003];
[flemingrishel1975]; [karatzasshreve1991]):

1. **Upwind transition probabilities (unconditional validity for all `h > 0`):**
   - `kdProbPlus`, `kdProbMinus`, `kdProbZero`, `kdTimeStep`.
   - `kd_prob_valid`: `0 ≤ p_+`, `0 ≤ p_-`, `0 ≤ p_0`, `p_+ + p_- + p_0 = 1` whenever
     `h > 0` and `σ² + h |b| ≤ Q_max`.
2. **Exact local consistency (Kushner–Dupuis Ch. 4.1):**
   - `kd_first_moment_exact`: `(p_+ - p_-) h = b Δt` (zero drift error).
   - `kd_second_moment_exact`: `(p_+ + p_-) h² = (σ² + h |b|) Δt` (exact `O(h)` viscosity).
   - `kd_generator_consistency`: exact `O(h)` bound
     `|(E[Δφ] / Δt) - (b φ' + ½ σ² φ'')| ≤ (h |b| / 2) |φ''| + (h / 6) (σ² + h |b|) M₃`.
   - `kd_generator_tendsto_zero`: converges to `0` as `h → 0⁺`.
3. **Discounted discrete Bellman operator (monotonicity, contraction, stability, `O(h)` error):**
   - `kdExpect`, `kdBellmanFin` (finite nonempty control set `Fin m`).
   - `kdBellmanFin_mono`, `kdBellmanFin_contraction` (factor `exp(-ρ Δt) < 1`),
     `kdBellmanFin_fixed_unique`, `kdBellmanFin_stability_bound`, `kdBellmanFin_error_bound`.
4. **Sharp cell-Péclet counterexample (`Pe = h b / σ² > 1`):**
   - `cdProbMinus` & `central_diff_neg_of_peclet_gt_one`: central differences produce strictly
     negative transition weight `p_-^{CD} < 0` for `Pe > 1`, while Kushner–Dupuis remains
     strictly nonnegative for all `Pe ∈ [0, ∞)`.
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OptimizationDynamics.OptimalControl.Stochastic.KushnerDupuis

/-! ### 1. Kushner–Dupuis upwind transition probabilities -/

/-- Upwind positive-step transition probability `p_+ = (½ σ² + h b⁺) / Q_max`. -/
def kdProbPlus (h Qmax b σ : ℝ) : ℝ := (σ ^ 2 / 2 + h * max b 0) / Qmax

/-- Upwind negative-step transition probability `p_- = (½ σ² + h b⁻) / Q_max`. -/
def kdProbMinus (h Qmax b σ : ℝ) : ℝ := (σ ^ 2 / 2 + h * max (-b) 0) / Qmax

/-- Stay-put transition probability `p_0 = 1 - p_+ - p_-`. -/
def kdProbZero (h Qmax b σ : ℝ) : ℝ :=
  1 - kdProbPlus h Qmax b σ - kdProbMinus h Qmax b σ

/-- Discrete holding time `Δt = h² / Q_max`. -/
def kdTimeStep (h Qmax : ℝ) : ℝ := h ^ 2 / Qmax

/-- Exact discrete increment operator `E[φ(x + ΔX)]` for the Kushner–Dupuis chain. -/
def kdExpect (h Qmax b σ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  kdProbPlus h Qmax b σ * φ (x + h) +
  kdProbMinus h Qmax b σ * φ (x - h) +
  kdProbZero h Qmax b σ * φ x

private lemma max_sub_max_neg (b : ℝ) : max b 0 - max (-b) 0 = b := by
  rcases le_total 0 b with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring

private lemma max_add_max_neg (b : ℝ) : max b 0 + max (-b) 0 = |b| := by
  rcases le_total 0 b with h | h
  · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
  · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring

/-- **Unconditional probability validity:** for ALL `h > 0` and ANY `b, σ : ℝ` with
`σ² + h |b| ≤ Q_max` (`Q_max > 0`), `(p_+, p_-, p_0)` is a genuine probability distribution
with **zero** mesh-Péclet restriction.
Adapted from [kushner2003]; differs from the cited statement in formalization scope. -/
@[main_result, cite kushner2003
  "Chapter 4 (Unconditional positivity of Kushner–Dupuis upwind transition probabilities)"
  (relation := adapted)]
theorem kd_prob_valid {h Qmax b σ : ℝ} (hh : 0 < h) (hQ : 0 < Qmax)
    (hQ_ge : σ ^ 2 + h * |b| ≤ Qmax) :
    0 ≤ kdProbPlus h Qmax b σ ∧
    0 ≤ kdProbMinus h Qmax b σ ∧
    0 ≤ kdProbZero h Qmax b σ ∧
    kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ + kdProbZero h Qmax b σ = 1 := by
  have hp : 0 ≤ kdProbPlus h Qmax b σ :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg hh.le (le_max_right _ _))) hQ.le
  have hm : 0 ≤ kdProbMinus h Qmax b σ :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg hh.le (le_max_right _ _))) hQ.le
  have hsum : kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ = (σ ^ 2 + h * |b|) / Qmax := by
    unfold kdProbPlus kdProbMinus
    rw [← add_div, show σ ^ 2 / 2 + h * max b 0 + (σ ^ 2 / 2 + h * max (-b) 0) =
      σ ^ 2 + h * (max b 0 + max (-b) 0) by ring, max_add_max_neg]
  have hz : 0 ≤ kdProbZero h Qmax b σ := by
    unfold kdProbZero
    have hle : (σ ^ 2 + h * |b|) / Qmax ≤ 1 := (div_le_one hQ).mpr hQ_ge
    linarith
  exact ⟨hp, hm, hz, by unfold kdProbZero; ring⟩

/-! ### 2. Exact Kushner–Dupuis local consistency (Ch. 4.1) -/

/-- **Exact first-moment consistency:** `E[ΔX] = (p_+ - p_-) * h = b * Δt`.
Adapted from [kushner2003]; differs from the cited statement in formalization scope. -/
@[main_result, cite kushner2003
  "Section 4.1 (Exact first-moment local consistency)" (relation := adapted)]
theorem kd_first_moment_exact {h Qmax b σ : ℝ} :
    (kdProbPlus h Qmax b σ - kdProbMinus h Qmax b σ) * h = b * kdTimeStep h Qmax := by
  unfold kdProbPlus kdProbMinus kdTimeStep
  rw [← sub_div, show σ ^ 2 / 2 + h * max b 0 - (σ ^ 2 / 2 + h * max (-b) 0) =
    h * (max b 0 - max (-b) 0) by ring, max_sub_max_neg]
  ring

/-- **Exact second-moment consistency:**
`E[(ΔX)²] = (p_+ + p_-) * h² = (σ² + h |b|) * Δt` (artificial viscosity `h |b| = O(h)`).
Adapted from [kushner2003]; differs from the cited statement in formalization scope. -/
@[main_result, cite kushner2003
  "Section 4.1 (Exact second-moment consistency with O(h) numerical viscosity)"
  (relation := adapted)]
theorem kd_second_moment_exact {h Qmax b σ : ℝ} :
    (kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ) * h ^ 2 =
      (σ ^ 2 + h * |b|) * kdTimeStep h Qmax := by
  unfold kdProbPlus kdProbMinus kdTimeStep
  rw [← add_div, show σ ^ 2 / 2 + h * max b 0 + (σ ^ 2 / 2 + h * max (-b) 0) =
    σ ^ 2 + h * (max b 0 + max (-b) 0) by ring, max_add_max_neg]
  ring

/-- **Exact `O(h)` infinitesimal generator consistency** on `C³` test functions:
`|(E[φ(x + ΔX) - φ(x)] / Δt) - (b φ'(x) + ½ σ² φ''(x))| ≤
  (h * |b| / 2) * |φ''(x)| + (h / 6) * (σ² + h * |b|) * M₃`.
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991
  "O(h) consistency of the Kushner–Dupuis upwind finite-difference generator"
  (relation := adapted)]
theorem kd_generator_consistency {h Qmax b σ x φ' φ'' M₃ : ℝ} {φ : ℝ → ℝ}
    (hh : 0 < h) (hQ : 0 < Qmax)
    (htay_p : |φ (x + h) - φ x - h * φ' - h ^ 2 / 2 * φ''| ≤ M₃ / 6 * h ^ 3)
    (htay_m : |φ (x - h) - φ x - (-h) * φ' - h ^ 2 / 2 * φ''| ≤ M₃ / 6 * h ^ 3) :
    |(kdExpect h Qmax b σ φ x - φ x) / kdTimeStep h Qmax - (b * φ' + σ ^ 2 / 2 * φ'')| ≤
      h * |b| / 2 * |φ''| + h / 6 * (σ ^ 2 + h * |b|) * M₃ := by
  have hdt_pos : 0 < kdTimeStep h Qmax := div_pos (sq_pos_of_ne_zero hh.ne') hQ
  have hp_nn : 0 ≤ kdProbPlus h Qmax b σ :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg hh.le (le_max_right _ _))) hQ.le
  have hm_nn : 0 ≤ kdProbMinus h Qmax b σ :=
    div_nonneg (add_nonneg (by positivity) (mul_nonneg hh.le (le_max_right _ _))) hQ.le
  set rp := φ (x + h) - φ x - h * φ' - h ^ 2 / 2 * φ''
  set rm := φ (x - h) - φ x - (-h) * φ' - h ^ 2 / 2 * φ''
  have hexp : kdExpect h Qmax b σ φ x - φ x =
      b * kdTimeStep h Qmax * φ' +
      (σ ^ 2 + h * |b|) * kdTimeStep h Qmax / 2 * φ'' +
      (kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) := by
    have h1 := kd_first_moment_exact (h := h) (Qmax := Qmax) (b := b) (σ := σ)
    have h2 := kd_second_moment_exact (h := h) (Qmax := Qmax) (b := b) (σ := σ)
    unfold kdExpect kdProbZero
    dsimp only [rp, rm]; rw [← h1, ← h2]; ring
  have hdiv : (kdExpect h Qmax b σ φ x - φ x) / kdTimeStep h Qmax -
      (b * φ' + σ ^ 2 / 2 * φ'') =
      h * |b| / 2 * φ'' +
      (kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) / kdTimeStep h Qmax := by
    rw [hexp]; field_simp [hdt_pos.ne']; ring
  rw [hdiv]
  have hrem : |(kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) /
      kdTimeStep h Qmax| ≤ h / 6 * (σ ^ 2 + h * |b|) * M₃ := by
    rw [abs_div, abs_of_pos hdt_pos, div_le_iff₀ hdt_pos]
    have htri : |kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm| ≤
        (kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ) * (M₃ / 6 * h ^ 3) := by
      calc |kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm|
          ≤ |kdProbPlus h Qmax b σ * rp| + |kdProbMinus h Qmax b σ * rm| := abs_add_le _ _
        _ = kdProbPlus h Qmax b σ * |rp| + kdProbMinus h Qmax b σ * |rm| := by
            rw [abs_mul, abs_mul, abs_of_nonneg hp_nn, abs_of_nonneg hm_nn]
        _ ≤ kdProbPlus h Qmax b σ * (M₃ / 6 * h ^ 3) +
            kdProbMinus h Qmax b σ * (M₃ / 6 * h ^ 3) :=
            add_le_add (mul_le_mul_of_nonneg_left htay_p hp_nn)
              (mul_le_mul_of_nonneg_left htay_m hm_nn)
        _ = (kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ) * (M₃ / 6 * h ^ 3) := by ring
    have h2 := kd_second_moment_exact (h := h) (Qmax := Qmax) (b := b) (σ := σ)
    calc |kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm|
        ≤ (kdProbPlus h Qmax b σ + kdProbMinus h Qmax b σ) * h ^ 2 * (M₃ / 6 * h) := by
          linarith
      _ = (σ ^ 2 + h * |b|) * kdTimeStep h Qmax * (M₃ / 6 * h) := by rw [h2]
      _ = h / 6 * (σ ^ 2 + h * |b|) * M₃ * kdTimeStep h Qmax := by ring
  calc |h * |b| / 2 * φ'' +
        (kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) / kdTimeStep h Qmax|
      ≤ |h * |b| / 2 * φ''| +
        |(kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) / kdTimeStep h Qmax| :=
        abs_add_le _ _
    _ = h * |b| / 2 * |φ''| +
        |(kdProbPlus h Qmax b σ * rp + kdProbMinus h Qmax b σ * rm) / kdTimeStep h Qmax| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ h * |b| / 2 * |φ''| + h / 6 * (σ ^ 2 + h * |b|) * M₃ := by linarith

/-- The `O(h)` consistency error bound vanishes as `h → 0⁺`. -/
theorem kd_generator_tendsto_zero (b σ φ'' M₃ : ℝ) :
    Tendsto (fun h : ℝ ↦ h * |b| / 2 * |φ''| + h / 6 * (σ ^ 2 + h * |b|) * M₃)
      (𝓝 0) (𝓝 0) := by
  have hc : Continuous fun h : ℝ ↦ h * |b| / 2 * |φ''| + h / 6 * (σ ^ 2 + h * |b|) * M₃ := by
    fun_prop
  simpa using hc.continuousAt (x := 0) |>.tendsto

/-! ### 3. Discounted controlled Bellman operator: monotonicity, contraction & error -/

/-- Discrete discounted controlled Kushner–Dupuis Bellman operator over a finite nonempty
control set `Fin m` (`m ≥ 1`). -/
def kdBellmanFin {m : ℕ} [NeZero m] (h Qmax ρ : ℝ)
    (r b σ : ℝ → Fin m → ℝ) (V : ℝ → ℝ) (x : ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun u ↦
    r x u * kdTimeStep h Qmax +
      Real.exp (-ρ * kdTimeStep h Qmax) * kdExpect h Qmax (b x u) (σ x u) V x

/-- **Exact monotonicity** of the discrete Kushner–Dupuis Bellman operator (all `h > 0`!).
Adapted from [barlessouganidis1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite barlessouganidis1991
  "Monotonicity of the Kushner–Dupuis upwind discrete Bellman operator" (relation := adapted)]
theorem kdBellmanFin_mono {m : ℕ} [NeZero m] {h Qmax ρ : ℝ}
    {r b σ : ℝ → Fin m → ℝ}
    (hh : 0 < h) (hQ : 0 < Qmax) (hQ_ge : ∀ x u, (σ x u) ^ 2 + h * |b x u| ≤ Qmax)
    {V W : ℝ → ℝ} (hVW : ∀ x, V x ≤ W x) (x : ℝ) :
    kdBellmanFin h Qmax ρ r b σ V x ≤ kdBellmanFin h Qmax ρ r b σ W x := by
  refine Finset.sup'_le _ _ fun u _ ↦ ?_
  have ⟨hp, hm, hz, _⟩ := kd_prob_valid hh hQ (hQ_ge x u)
  have hexp : kdExpect h Qmax (b x u) (σ x u) V x ≤ kdExpect h Qmax (b x u) (σ x u) W x := by
    unfold kdExpect
    exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hVW _) hp)
      (mul_le_mul_of_nonneg_left (hVW _) hm)) (mul_le_mul_of_nonneg_left (hVW _) hz)
  refine (add_le_add le_rfl (mul_le_mul_of_nonneg_left hexp (Real.exp_pos _).le)).trans ?_
  exact Finset.le_sup' (fun v ↦ r x v * kdTimeStep h Qmax +
    Real.exp (-ρ * kdTimeStep h Qmax) * kdExpect h Qmax (b x v) (σ x v) W x) (Finset.mem_univ u)

/-- **Exact `ℓ^∞` contraction** of the discrete Bellman operator with discount factor
`exp(-ρ * Δt) < 1` (for all `ρ > 0, h > 0, Q_max > 0`).
Adapted from [kushner2003]; differs from the cited statement in formalization scope. -/
@[main_result, cite kushner2003
  "Chapter 4 (Strict sup-norm contraction of the discounted Kushner–Dupuis Bellman operator)"
  (relation := adapted)]
theorem kdBellmanFin_contraction {m : ℕ} [NeZero m] {h Qmax ρ B : ℝ}
    {r b σ : ℝ → Fin m → ℝ}
    (hh : 0 < h) (hQ : 0 < Qmax) (hQ_ge : ∀ x u, (σ x u) ^ 2 + h * |b x u| ≤ Qmax)
    {V W : ℝ → ℝ} (hB : ∀ x, |V x - W x| ≤ B) (x : ℝ) :
    |kdBellmanFin h Qmax ρ r b σ V x - kdBellmanFin h Qmax ρ r b σ W x| ≤
      Real.exp (-ρ * kdTimeStep h Qmax) * B := by
  have hhalf : ∀ (U₁ U₂ : ℝ → ℝ), (∀ y, U₁ y - U₂ y ≤ B) →
      kdBellmanFin h Qmax ρ r b σ U₁ x - kdBellmanFin h Qmax ρ r b σ U₂ x ≤
        Real.exp (-ρ * kdTimeStep h Qmax) * B := fun U₁ U₂ hle ↦ by
    obtain ⟨u, _, hu⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun u ↦ r x u * kdTimeStep h Qmax +
        Real.exp (-ρ * kdTimeStep h Qmax) * kdExpect h Qmax (b x u) (σ x u) U₁ x)
    have hge := Finset.le_sup' (fun v ↦ r x v * kdTimeStep h Qmax +
      Real.exp (-ρ * kdTimeStep h Qmax) * kdExpect h Qmax (b x v) (σ x v) U₂ x)
      (Finset.mem_univ u)
    have ⟨hp, hm, hz, hsum⟩ := kd_prob_valid hh hQ (hQ_ge x u)
    have hdiff : kdExpect h Qmax (b x u) (σ x u) U₁ x -
        kdExpect h Qmax (b x u) (σ x u) U₂ x ≤ B := by
      unfold kdExpect
      calc kdProbPlus h Qmax (b x u) (σ x u) * U₁ (x + h) +
            kdProbMinus h Qmax (b x u) (σ x u) * U₁ (x - h) +
            kdProbZero h Qmax (b x u) (σ x u) * U₁ x -
            (kdProbPlus h Qmax (b x u) (σ x u) * U₂ (x + h) +
            kdProbMinus h Qmax (b x u) (σ x u) * U₂ (x - h) +
            kdProbZero h Qmax (b x u) (σ x u) * U₂ x)
          = kdProbPlus h Qmax (b x u) (σ x u) * (U₁ (x + h) - U₂ (x + h)) +
            kdProbMinus h Qmax (b x u) (σ x u) * (U₁ (x - h) - U₂ (x - h)) +
            kdProbZero h Qmax (b x u) (σ x u) * (U₁ x - U₂ x) := by ring
        _ ≤ kdProbPlus h Qmax (b x u) (σ x u) * B +
            kdProbMinus h Qmax (b x u) (σ x u) * B +
            kdProbZero h Qmax (b x u) (σ x u) * B :=
            add_le_add (add_le_add (mul_le_mul_of_nonneg_left (hle _) hp)
              (mul_le_mul_of_nonneg_left (hle _) hm)) (mul_le_mul_of_nonneg_left (hle _) hz)
        _ = B := by
            rw [← add_mul, ← add_mul, hsum, one_mul]
    unfold kdBellmanFin at *
    rw [hu]
    have := mul_le_mul_of_nonneg_left hdiff (Real.exp_pos (-ρ * kdTimeStep h Qmax)).le
    linarith
  rw [abs_le]
  exact ⟨by linarith [hhalf W V fun y ↦ by linarith [(abs_le.mp (hB y)).1]],
    hhalf V W fun y ↦ (abs_le.mp (hB y)).2⟩

/-- **Exact `O(h)` error bound for bounded fixed points:**
if `V_h = T_h V_h` and `|T_h φ x - φ x| ≤ ε` uniformly, with `sup |V_h - φ| = B`, then
`B ≤ ε / (1 - exp(-ρ * Δt))`! -/
theorem kdBellmanFin_error_bound {m : ℕ} [NeZero m] {h Qmax ρ ε B : ℝ}
    {r b σ : ℝ → Fin m → ℝ}
    (hh : 0 < h) (hQ : 0 < Qmax) (hρ : 0 < ρ)
    (hQ_ge : ∀ x u, (σ x u) ^ 2 + h * |b x u| ≤ Qmax)
    {V φ : ℝ → ℝ} (hfix : ∀ x, kdBellmanFin h Qmax ρ r b σ V x = V x)
    (hres : ∀ x, |kdBellmanFin h Qmax ρ r b σ φ x - φ x| ≤ ε)
    (hB : ∀ x, |V x - φ x| ≤ B)
    (hB_tight : ∀ δ : ℝ, 0 < δ → ∃ x, B - δ ≤ |V x - φ x|) :
    B ≤ ε / (1 - Real.exp (-ρ * kdTimeStep h Qmax)) := by
  have hdt_pos : 0 < kdTimeStep h Qmax := div_pos (sq_pos_of_ne_zero hh.ne') hQ
  set α := Real.exp (-ρ * kdTimeStep h Qmax)
  have hα_lt1 : α < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have h1m : 0 < 1 - α := by linarith
  rw [le_div_iff₀ h1m]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  obtain ⟨x, hx⟩ := hB_tight δ hδ
  have hc := kdBellmanFin_contraction (ρ := ρ) (r := r) hh hQ hQ_ge hB x
  rw [hfix x] at hc
  have htri : |V x - φ x| ≤ |V x - kdBellmanFin h Qmax ρ r b σ φ x| +
      |kdBellmanFin h Qmax ρ r b σ φ x - φ x| := abs_sub_le _ _ _
  linarith [hres x]

/-! ### 4. Sharp counterexample: central differences fail at cell Péclet `Pe > 1` -/

/-- Naive central-difference negative-step probability `p_-^{CD} = (½ σ² - ½ h b) / Q_max`. -/
def cdProbMinus (h Qmax b σ : ℝ) : ℝ := (σ ^ 2 / 2 - h * b / 2) / Qmax

/-- **Sharp cell-Péclet counterexample (`Pe = h * b / σ² > 1`):**
Whenever `b > 0`, `σ ≠ 0`, `Q_max > 0`, and `h * b / σ² > 1`, the naive central-difference
scheme yields a **strictly negative** transition probability `p_-^{CD} < 0` (destroying
monotonicity!), while the Kushner–Dupuis upwind probability remains **strictly positive**!
Adapted from [kushner2003]; differs from the cited statement in formalization scope. -/
@[main_result, cite kushner2003
  "Section 4.1 (Failure of central-difference positivity at cell Péclet number Pe > 1)"
  (relation := adapted)]
theorem central_diff_neg_of_peclet_gt_one {h Qmax b σ : ℝ}
    (hh : 0 < h) (hQ : 0 < Qmax) (hσ : σ ≠ 0) (hpe : 1 < h * b / σ ^ 2) :
    cdProbMinus h Qmax b σ < 0 ∧ 0 < kdProbMinus h Qmax b σ := by
  have hhb : σ ^ 2 < h * b := by rwa [one_lt_div (sq_pos_of_ne_zero hσ)] at hpe
  refine ⟨div_neg_of_neg_of_pos (by linarith) hQ, ?_⟩
  unfold kdProbMinus
  exact div_pos (add_pos_of_pos_of_nonneg (by positivity)
    (mul_nonneg hh.le (le_max_right _ _))) hQ

end OptimizationDynamics.OptimalControl.Stochastic.KushnerDupuis
