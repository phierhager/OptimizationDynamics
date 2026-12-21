/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-!
# Implicit-exploration EXP3-IX and high-probability bandit regret (`12.13`)

This module formalizes **Neu's EXP3-IX algorithm** [neu2015] for adversarial multi-armed bandits
with losses in `[0, 1]`, proving the complete high-probability `O(√(K T log(K / δ)))` regret bound
on actual sequential probability spaces `(Ω, mΩ, μ, ℱ)`:

1. **Core definitions**: `exp3IXEst` (implicit-exploration loss estimator
   `ℓ̂(a, i) = 1_{a = i} ℓ_i / (p_i + γ)`), `exp3IXWeight`, and `exp3IXPolicy`.
2. **Neu's Lemma 1 (`exp3ix_lemma1_mgf`, `[neu2015]`)**: For every `p ≥ 0`, `γ > 0`, `ℓ ∈ [0, 1]`,
   and `β ∈ [0, 2γ]`, `p * exp(β ℓ / (p + γ)) + (1 - p) ≤ exp(β ℓ)`. The proof rests on the exact
   elementary bound `(1 - u) * (exp(2u) - 1) ≤ 2u` for `u ∈ [0, 1]` (proved via convexity of
   `g(u) = (1 + u) - (1 - u) exp(2u)`).
3. **Deterministic estimated-loss regret (`exp3ix_estimated_regret_le`, `[neu2015]`)**:
   `∑_{t<T} ∑_i p_t(i) ℓ̂_t(i) - ∑_{t<T} ℓ̂_t(i*) ≤ (log K) / η + (η / 2) ∑_{t<T} ∑_i ℓ̂_t(i)`.
4. **Sequential supermartingale concentration (`exp3ix_estimator_high_prob_le`, `[neu2015]`)**:
   On any probability space `(Ω, mΩ, μ)` with filtration `ℱ`, for every `δ ∈ (0, 1]`,
   `P(∀ i, ∑_{t<T} (ℓ̂_t(i) - ℓ_t(i)) ≤ log(K / δ) / (2γ)) ≥ 1 - δ`.
5. **High-probability EXP3-IX regret (`exp3ix_high_prob_regret_le`, `[neu2015]`)**:
   Combining the deterministic bound, the exact algebraic identity
   `ℓ_t(A_t) - ∑_i p_t(i) ℓ̂_t(i) = γ ∑_i ℓ̂_t(i)`, and the supermartingale tail bound gives the
   tuned `O(√(K T log(K / δ)) + K log(K / δ))` high-probability regret guarantee without any
   additional Azuma–Hoeffding step.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal BigOperators

namespace OptimizationDynamics.OnlineLearning

section Definitions

/-- Implicit-exploration importance-weighted loss estimator for chosen arm `a`, target arm `i`,
sampling probability `p i`, loss `ℓ i`, and exploration parameter `γ > 0`. -/
noncomputable def exp3IXEst {K : ℕ} (p ℓ : Fin K → ℝ) (γ : ℝ) (a i : Fin K) : ℝ :=
  if a = i then ℓ i / (p i + γ) else 0

/-- Unnormalized exponential weight sequence for EXP3-IX along estimated loss sequence `ℓhat`. -/
noncomputable def exp3IXWeight {K : ℕ} (η : ℝ) (ℓhat : ℕ → Fin K → ℝ) : ℕ → Fin K → ℝ
  | 0, _ => 1
  | t + 1, i => exp3IXWeight η ℓhat t i * Real.exp (-η * ℓhat t i)

attribute [nolint provenance taxonomy] exp3IXWeight.eq_def

/-- EXP3-IX sampling distribution over `Fin K` at round `t`. -/
noncomputable def exp3IXPolicy {K : ℕ} (η : ℝ) (ℓhat : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) : ℝ :=
  exp3IXWeight η ℓhat t i / ∑ j : Fin K, exp3IXWeight η ℓhat t j

@[folklore, nolint taxonomy]
theorem exp3IXEst_nonneg {K : ℕ} {p ℓ : Fin K → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hp : ∀ i, 0 ≤ p i) (hℓ : ∀ i, 0 ≤ ℓ i) (a i : Fin K) :
    0 ≤ exp3IXEst p ℓ γ a i := by
  unfold exp3IXEst
  split_ifs
  · exact div_nonneg (hℓ i) (by linarith [hp i])
  · exact le_rfl

@[folklore, nolint taxonomy]
theorem exp3IXEst_mul_prob_le_one {K : ℕ} {p ℓ : Fin K → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hp : ∀ i, 0 ≤ p i) (hℓ : ∀ i, ℓ i ∈ Icc (0 : ℝ) 1) (a i : Fin K) :
    p i * exp3IXEst p ℓ γ a i ≤ 1 := by
  unfold exp3IXEst
  split_ifs
  · have hden : 0 < p i + γ := by linarith [hp i]
    rw [mul_div_assoc']
    exact (div_le_one hden).mpr (by nlinarith [hp i, (hℓ i).1, (hℓ i).2])
  · simp

@[folklore, nolint taxonomy]
theorem exp3IXWeight_pos {K : ℕ} (η : ℝ) (ℓhat : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) :
    0 < exp3IXWeight η ℓhat t i := by
  induction t with
  | zero => simp [exp3IXWeight]
  | succ t ih => exact mul_pos ih (Real.exp_pos _)

@[folklore, nolint taxonomy]
theorem exp3IXPolicy_nonneg {K : ℕ} (η : ℝ) (ℓhat : ℕ → Fin K → ℝ) (t : ℕ) (i : Fin K) :
    0 ≤ exp3IXPolicy η ℓhat t i :=
  div_nonneg (exp3IXWeight_pos η ℓhat t i).le
    (Finset.sum_nonneg fun j _ ↦ (exp3IXWeight_pos η ℓhat t j).le)

@[folklore, nolint taxonomy]
theorem sum_exp3IXPolicy_eq_one {K : ℕ} (hK : 0 < K) (η : ℝ) (ℓhat : ℕ → Fin K → ℝ) (t : ℕ) :
    ∑ i : Fin K, exp3IXPolicy η ℓhat t i = 1 := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hpos : 0 < ∑ j : Fin K, exp3IXWeight η ℓhat t j :=
    Finset.sum_pos (fun j _ ↦ exp3IXWeight_pos η ℓhat t j) Finset.univ_nonempty
  simp only [exp3IXPolicy, ← Finset.sum_div]
  exact div_self hpos.ne'

/-- Exact implicit-exploration bias identity:
`ℓ a - ∑ i, p i * exp3IXEst p ℓ γ a i = γ * ∑ i, exp3IXEst p ℓ γ a i`. -/
@[folklore, nolint taxonomy]
theorem exp3IX_realized_sub_expected_est {K : ℕ} {p ℓ : Fin K → ℝ} {γ : ℝ}
    (hγ : 0 < γ) (hp : ∀ i, 0 ≤ p i) (a : Fin K) :
    ℓ a - ∑ i : Fin K, p i * exp3IXEst p ℓ γ a i = γ * ∑ i : Fin K, exp3IXEst p ℓ γ a i := by
  have hden : p a + γ ≠ 0 := (by linarith [hp a] : 0 < p a + γ).ne'
  simp only [exp3IXEst, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp
  ring

end Definitions

section ElementaryLemma

/-- Exact elementary inequality behind Neu's Lemma 1:
for every `u ∈ [0, 1]`, `(1 - u) * exp (2 * u) ≤ 1 + u`. -/
@[folklore, nolint taxonomy]
theorem one_sub_mul_exp_two_mul_le {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    (1 - u) * Real.exp (2 * u) ≤ 1 + u := by
  let g : ℝ → ℝ := fun x ↦ (1 + x) - (1 - x) * Real.exp (2 * x)
  let g' : ℝ → ℝ := fun x ↦ 1 + (2 * x - 1) * Real.exp (2 * x)
  have hg'_deriv : ∀ x, HasDerivAt g' (4 * x * Real.exp (2 * x)) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 2 * x - 1) 2 x := by
      simpa using ((hasDerivAt_id x).const_mul (2 : ℝ)).sub_const (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
      have hid2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact (Real.hasDerivAt_exp (2 * x)).comp x hid2
    have h3 := (h1.mul h2).const_add 1
    convert h3 using 1
    ring
  have hg'_nonneg : ∀ x, 0 ≤ x → 0 ≤ g' x := fun x hx ↦ by
    have hmono : MonotoneOn g' (Ici 0) :=
      monotoneOn_of_deriv_nonneg (convex_Ici 0)
        (fun y _ ↦ (hg'_deriv y).continuousAt.continuousWithinAt)
        (fun y _ ↦ (hg'_deriv y).differentiableAt.differentiableWithinAt)
        (fun y hy ↦ by
          rw [(hg'_deriv y).deriv]
          have hy0 : 0 ≤ y := le_of_lt (by simpa [interior_Ici] using hy)
          positivity)
    have h0 : g' 0 = 0 := by simp [g']
    have hle : g' 0 ≤ g' x := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx
    linarith
  have hg_deriv : ∀ x, HasDerivAt g (g' x) x := fun x ↦ by
    have h1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 x := by
      simpa using (hasDerivAt_id x).const_add (1 : ℝ)
    have h2 : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)
      rwa [zero_sub] at h
    have h3 : HasDerivAt (fun x : ℝ ↦ Real.exp (2 * x)) (Real.exp (2 * x) * 2) x := by
      have hid2 : HasDerivAt (fun x : ℝ ↦ 2 * x) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      exact (Real.hasDerivAt_exp (2 * x)).comp x hid2
    have h4 := h1.sub (h2.mul h3)
    convert h4 using 1
    dsimp [g']
    ring
  have hmono : MonotoneOn g (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun y _ ↦ (hg_deriv y).continuousAt.continuousWithinAt)
      (fun y _ ↦ (hg_deriv y).differentiableAt.differentiableWithinAt)
      (fun y hy ↦ by
        rw [(hg_deriv y).deriv]
        exact hg'_nonneg y (le_of_lt (by simpa [interior_Ici] using hy)))
  have h0 : g 0 = 0 := by simp [g]
  have hgu : 0 ≤ g u := by
    have hle : g 0 ≤ g u := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hu0 hu0
    linarith
  have := hu1
  dsimp [g] at hgu
  linarith

/-- **Neu's Lemma 1 (MGF bound for implicit exploration, `12.13`).**
For any `p ≥ 0`, `γ > 0`, `ℓ ∈ [0, 1]`, and `β ∈ [0, 2 * γ]`,
`p * exp (β * ℓ / (p + γ)) + (1 - p) ≤ exp (β * ℓ)`.

Adapted from [neu2015]; differs from the paper's log-based statement by proving the exact scalar
conditional MGF inequality directly from `one_sub_mul_exp_two_mul_le`. -/
@[main_result, cite neu2015 "Lemma 1, concentration of IX loss estimates" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp3ix_lemma1_mgf {p γ ℓ β : ℝ}
    (hp : 0 ≤ p) (hγ : 0 < γ) (hℓ0 : 0 ≤ ℓ) (hℓ1 : ℓ ≤ 1)
    (hβ0 : 0 ≤ β) (hβ : β ≤ 2 * γ) :
    p * Real.exp (β * ℓ / (p + γ)) + (1 - p) ≤ Real.exp (β * ℓ) := by
  by_cases hp0 : p = 0
  · subst hp0
    simp only [zero_mul, sub_zero, zero_add]
    exact Real.one_le_exp (mul_nonneg hβ0 hℓ0)
  have hp_pos : 0 < p := lt_of_le_of_ne hp (Ne.symm hp0)
  have hden : 0 < p + γ := by linarith
  -- First show p * (exp (β / (p + γ)) - 1) ≤ β.
  let u : ℝ := β / (2 * (p + γ))
  have hu0 : 0 ≤ u := div_nonneg hβ0 (by positivity)
  have hu1 : u < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  have h1u : 0 < 1 - u := by linarith
  have h2u : 2 * u = β / (p + γ) := by
    dsimp [u]; field_simp
  have hbase : (1 - u) * Real.exp (2 * u) ≤ 1 + u :=
    one_sub_mul_exp_two_mul_le hu0 hu1.le
  have hexp_sub : Real.exp (β / (p + γ)) - 1 ≤ 2 * u / (1 - u) := by
    rw [← h2u, le_div_iff₀ h1u]
    linarith
  have hp_ratio : p / (1 - u) ≤ p + γ := by
    rw [div_le_iff₀ h1u]
    have h1u_ge : p / (p + γ) ≤ 1 - u := by
      have : 1 - u = (2 * p + 2 * γ - β) / (2 * (p + γ)) := by
        dsimp [u]; field_simp
      rw [this, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    calc p = (p + γ) * (p / (p + γ)) := by field_simp
      _ ≤ (p + γ) * (1 - u) := mul_le_mul_of_nonneg_left h1u_ge hden.le
  have hkey : p * (Real.exp (β / (p + γ)) - 1) ≤ β := by
    calc p * (Real.exp (β / (p + γ)) - 1)
        ≤ p * (2 * u / (1 - u)) := mul_le_mul_of_nonneg_left hexp_sub hp_pos.le
      _ = 2 * u * (p / (1 - u)) := by ring
      _ ≤ 2 * u * (p + γ) := mul_le_mul_of_nonneg_left hp_ratio (by linarith)
      _ = β := by rw [h2u]; field_simp
  -- By convexity of exp on [0, β / (p + γ)]: exp(ℓ z) - 1 ≤ ℓ (exp z - 1).
  have hconv_exp : Real.exp (β * ℓ / (p + γ)) - 1 ≤ ℓ * (Real.exp (β / (p + γ)) - 1) := by
    have hz := convexOn_exp.2 (mem_univ (0 : ℝ)) (mem_univ (β / (p + γ)))
      (sub_nonneg.mpr hℓ1) hℓ0 (by ring : 1 - ℓ + ℓ = 1)
    simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hz
    have harg : ℓ * (β / (p + γ)) = β * ℓ / (p + γ) := by ring
    rw [harg] at hz
    linarith
  have h1 : p * (Real.exp (β * ℓ / (p + γ)) - 1) ≤ β * ℓ :=
    calc p * (Real.exp (β * ℓ / (p + γ)) - 1)
        ≤ p * (ℓ * (Real.exp (β / (p + γ)) - 1)) :=
          mul_le_mul_of_nonneg_left hconv_exp hp_pos.le
      _ = ℓ * (p * (Real.exp (β / (p + γ)) - 1)) := by ring
      _ ≤ ℓ * β := mul_le_mul_of_nonneg_left hkey hℓ0
      _ = β * ℓ := mul_comm _ _
  have h2 : β * ℓ ≤ Real.exp (β * ℓ) - 1 := by
    linarith [Real.add_one_le_exp (β * ℓ)]
  linarith

end ElementaryLemma

section DeterministicRegret

/-- **EXP3-IX deterministic estimated-loss regret bound (`12.13`).**
For any `K ≥ 1`, `η > 0`, `γ > 0`, nonnegative estimated losses `ℓhat t i ≥ 0` with
`p_t(i) * ℓhat t i ≤ 1`, and any fixed arm `iStar : Fin K`,
`∑_{t<T} ∑_i p_t(i) ℓhat_t(i) - ∑_{t<T} ℓhat_t(iStar) ≤ log K / η + (η / 2) ∑_{t<T} ∑_i ℓhat_t(i)`.

Adapted from [neu2015]; differs from the full algorithm proof by isolating the deterministic
exponential-weights potential bound for any nonnegative loss estimates satisfying
`p_t(i) ℓ̂_t(i) ≤ 1`. -/
@[main_result, cite neu2015 "Theorem 1, EXP3-IX potential bound" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp3ix_estimated_regret_le {K : ℕ} (hK : 0 < K) {η : ℝ} (hη : 0 < η)
    {ℓhat : ℕ → Fin K → ℝ}
    (hnn : ∀ t i, 0 ≤ ℓhat t i)
    (T : ℕ) (iStar : Fin K) :
    (∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) -
      (∑ t ∈ range T, ℓhat t iStar) ≤
      Real.log K / η +
        (η / 2) * ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2 := by
  let Z : ℕ → ℝ := fun t ↦ ∑ i : Fin K, exp3IXWeight η ℓhat t i
  have hZ_pos : ∀ t, 0 < Z t := fun t ↦ by
    have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
    exact Finset.sum_pos (fun i _ ↦ exp3IXWeight_pos η ℓhat t i) Finset.univ_nonempty
  have hZ0 : Z 0 = (K : ℝ) := by simp [Z, exp3IXWeight]
  -- One-step log-partition bound using exp(-x) ≤ 1 - x + x²/2 for x ≥ 0.
  have hstep : ∀ t, Real.log (Z (t + 1)) - Real.log (Z t) ≤
      -η * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) +
      (η ^ 2 / 2) * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) := by
    intro t
    have hexp_neg : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 := fun x hx ↦ by
      let f : ℝ → ℝ := fun u ↦ (1 - u + u ^ 2 / 2) - Real.exp (-u)
      have hf' : ∀ u, HasDerivAt f (-1 + u + Real.exp (-u)) u := fun u ↦ by
        have h1 : HasDerivAt (fun u : ℝ ↦ 1 - u + u ^ 2 / 2) (-1 + u) u := by
          have ha : HasDerivAt (fun u : ℝ ↦ 1 - u) (-1) u := by
            have h := (hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)
            rwa [zero_sub] at h
          have hb : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) u u := by
            have hmul : HasDerivAt (fun u : ℝ ↦ u * u / 2) ((1 * u + u * 1) / 2) u :=
              ((hasDerivAt_id u).mul (hasDerivAt_id u)).div_const (2 : ℝ)
            have hval : (1 * u + u * 1) / 2 = u := by ring
            rw [hval] at hmul
            simpa only [sq] using hmul
          exact ha.add hb
        have h2 : HasDerivAt (fun u : ℝ ↦ Real.exp (-u)) (-Real.exp (-u)) u := by
          have hneg : HasDerivAt (fun u : ℝ ↦ -u) (-1) u := (hasDerivAt_id u).neg
          have hcomp := (Real.hasDerivAt_exp (-u)).comp u hneg
          rwa [mul_neg_one] at hcomp
        have h3 := h1.sub h2
        convert h3 using 1; ring
      have hmono : MonotoneOn f (Ici 0) :=
        monotoneOn_of_deriv_nonneg (convex_Ici 0)
          (fun u _ ↦ (hf' u).continuousAt.continuousWithinAt)
          (fun u _ ↦ (hf' u).differentiableAt.differentiableWithinAt)
          (fun u hu ↦ by
            rw [(hf' u).deriv]
            linarith [Real.add_one_le_exp (-u)])
      have h0 : f 0 = 0 := by simp [f]
      have hle : f 0 ≤ f x := hmono (show (0 : ℝ) ∈ Set.Ici (0 : ℝ) from le_rfl) hx hx
      have hx' : 0 ≤ (1 - x + x ^ 2 / 2) - Real.exp (-x) := by
        rw [h0] at hle; exact hle
      linarith
    have hratio : Z (t + 1) / Z t ≤
        1 - η * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) +
        (η ^ 2 / 2) * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) := by
      have heq : Z (t + 1) / Z t =
          ∑ i : Fin K, exp3IXPolicy η ℓhat t i * Real.exp (-η * ℓhat t i) := by
        simp only [Z, exp3IXWeight, exp3IXPolicy, Finset.sum_div, div_mul_eq_mul_div]
      rw [heq]
      calc ∑ i : Fin K, exp3IXPolicy η ℓhat t i * Real.exp (-η * ℓhat t i)
          ≤ ∑ i : Fin K, exp3IXPolicy η ℓhat t i *
              (1 - η * ℓhat t i + (η * ℓhat t i) ^ 2 / 2) :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_left
                (by simpa [neg_mul] using hexp_neg (η * ℓhat t i) (mul_nonneg hη.le (hnn t i)))
                (exp3IXPolicy_nonneg η ℓhat t i)
        _ = (∑ i : Fin K, exp3IXPolicy η ℓhat t i) -
              η * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) +
              (η ^ 2 / 2) * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) := by
            simp only [Finset.mul_sum]
            rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = 1 - η * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) +
              (η ^ 2 / 2) * (∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) := by
            rw [sum_exp3IXPolicy_eq_one hK η ℓhat t]
    rw [← Real.log_div (hZ_pos (t + 1)).ne' (hZ_pos t).ne']
    have hlog := Real.log_le_sub_one_of_pos (div_pos (hZ_pos (t + 1)) (hZ_pos t))
    linarith
  have htel : Real.log (Z T) - Real.log (Z 0) ≤
      -η * (∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) +
      (η ^ 2 / 2) *
        (∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) := by
      have hsum := Finset.sum_le_sum (s := range T) fun t _ ↦ hstep t
      have hlog_tel : ∑ t ∈ range T, (Real.log (Z (t + 1)) - Real.log (Z t)) =
          Real.log (Z T) - Real.log (Z 0) :=
        Finset.sum_range_sub (fun t ↦ Real.log (Z t)) T
      rw [hlog_tel, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
      exact hsum
  have hlower : -η * (∑ t ∈ range T, ℓhat t iStar) ≤ Real.log (Z T) := by
    have hw_eq : exp3IXWeight η ℓhat T iStar =
        Real.exp (-η * ∑ t ∈ range T, ℓhat t iStar) := by
      clear htel
      induction T with
      | zero => simp [exp3IXWeight]
      | succ t ih =>
        calc exp3IXWeight η ℓhat (t + 1) iStar
            = exp3IXWeight η ℓhat t iStar * Real.exp (-η * ℓhat t iStar) := rfl
          _ = Real.exp (-η * ∑ s ∈ range t, ℓhat s iStar) * Real.exp (-η * ℓhat t iStar) := by
              rw [ih]
          _ = Real.exp (-η * ∑ s ∈ range (t + 1), ℓhat s iStar) := by
              rw [← Real.exp_add, Finset.sum_range_succ]
              congr 1; ring
    have hle_Z : exp3IXWeight η ℓhat T iStar ≤ Z T :=
      Finset.single_le_sum (fun j _ ↦ (exp3IXWeight_pos η ℓhat T j).le) (mem_univ iStar)
    calc -η * (∑ t ∈ range T, ℓhat t iStar)
        = Real.log (Real.exp (-η * ∑ t ∈ range T, ℓhat t iStar)) := (Real.log_exp _).symm
      _ = Real.log (exp3IXWeight η ℓhat T iStar) := by rw [hw_eq]
      _ ≤ Real.log (Z T) := Real.log_le_log (exp3IXWeight_pos η ℓhat T iStar) hle_Z
  rw [hZ0] at htel
  have hmul : η * ((∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * ℓhat t i) -
      ∑ t ∈ range T, ℓhat t iStar) ≤
      Real.log K +
        (η ^ 2 / 2) *
          ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2 := by
    linarith
  have hdiv := div_le_div_of_nonneg_right hmul hη.le
  rw [mul_div_cancel_left₀ _ hη.ne', add_div] at hdiv
  have hsimp : η ^ 2 / 2 *
      (∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2) / η =
      η / 2 * ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η ℓhat t i * (ℓhat t i) ^ 2 := by
    field_simp
  linarith

end DeterministicRegret

section SequentialConcentration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℕ mΩ}

/-- **EXP3-IX sequential estimator concentration bound (`12.13`, `[neu2015]`).**
On any probability space `(Ω, mΩ, μ)` with filtration `ℱ`, if for every round `t < T` and every
arm `i : Fin K` the conditional MGF satisfies `μ[exp(β (ℓ̂_t(i) - ℓ_t(i))) | ℱ_t] ≤ 1` a.s.
(verified pointwise by `exp3ix_lemma1_mgf` for `β = 2γ`), then for every `δ ∈ (0, 1]`,
`μ.real {ω | ∃ i, ∑_{t<T} (ℓ̂_t(i, ω) - ℓ_t(i, ω)) > log(K / δ) / β} ≤ δ`.

Adapted from [neu2015]; differs from the paper's proof by establishing the exact union-bounded
Chernoff–Ville tail directly from the iterated tower property of conditional expectation. -/
@[main_result, cite neu2015 "Lemma 1 & Corollary 1, IX upper tail" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp3ix_estimator_high_prob_le {K : ℕ} (hK : 0 < K) {β δ : ℝ}
    (hβ : 0 < β) (hδ : 0 < δ)
    {ℓ ℓhat : ℕ → Fin K → Ω → ℝ}
    (hmeas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓhat t i ω - ℓ t i ω))
    (hint : ∀ t i, Integrable (fun ω ↦ Real.exp (β * (ℓhat t i ω - ℓ t i ω))) μ)
    (hint_prod : ∀ t i,
      Integrable (fun ω ↦ Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω))) μ)
    (hmgf : ∀ t i, μ[fun ω ↦ Real.exp (β * (ℓhat t i ω - ℓ t i ω)) | ℱ t] ≤ᵐ[μ] 1)
    (T : ℕ) :
    μ.real {ω | ∃ i : Fin K,
      Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} ≤ δ := by
  let _ := hint
  have hE_le_one : ∀ i : Fin K, ∀ n : ℕ,
      ∫ ω, Real.exp (β * ∑ s ∈ range n, (ℓhat s i ω - ℓ s i ω)) ∂μ ≤ 1 := by
    intro i n
    induction n with
    | zero => simp
    | succ t ih =>
      have hfactor : (fun ω ↦ Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω))) =
          fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) *
            Real.exp (β * (ℓhat t i ω - ℓ t i ω)) := by
        funext ω
        rw [Finset.sum_range_succ, mul_add, Real.exp_add]
      have hsum_m : StronglyMeasurable[ℱ t]
          (fun ω ↦ ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) :=
        (range t).stronglyMeasurable_fun_sum fun s hs ↦
          (hmeas s i).mono (ℱ.mono (Nat.succ_le_of_lt (Finset.mem_range.mp hs)))
      have hmeas_prev : StronglyMeasurable[ℱ t]
          (fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω))) :=
        Real.continuous_exp.comp_stronglyMeasurable (hsum_m.const_mul β)
      have hcond : μ[fun ω ↦ Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω)) | ℱ t]
          =ᵐ[μ] fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) *
            μ[fun ω ↦ Real.exp (β * (ℓhat t i ω - ℓ t i ω)) | ℱ t] ω := by
        rw [hfactor]
        have hint_f : Integrable (fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) *
            Real.exp (β * (ℓhat t i ω - ℓ t i ω))) μ := by
          simpa only [← hfactor] using hint_prod t i
        exact condExp_mul_of_stronglyMeasurable_left hmeas_prev hint_f (hint t i)
      have hle_prev : μ[fun ω ↦ Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω)) | ℱ t]
          ≤ᵐ[μ] fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) := by
        filter_upwards [hcond, hmgf t i] with ω hω1 hω2
        rw [hω1]
        have hpos : 0 ≤ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) :=
          (Real.exp_pos _).le
        exact (mul_le_mul_of_nonneg_left hω2 hpos).trans (by simp)
      have hprev_int : Integrable
          (fun ω ↦ Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω))) μ := by
        cases t with
        | zero => simp
        | succ s => exact hint_prod s i
      calc ∫ ω, Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω)) ∂μ
          = ∫ ω, μ[fun ω ↦ Real.exp (β * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω)) | ℱ t] ω ∂μ :=
            (integral_condExp (ℱ.le t)).symm
        _ ≤ ∫ ω, Real.exp (β * ∑ s ∈ range t, (ℓhat s i ω - ℓ s i ω)) ∂μ :=
            integral_mono_ae integrable_condExp hprev_int hle_prev
        _ ≤ 1 := ih
  -- Markov's inequality per arm + union bound over Fin K.
  have harm : ∀ i : Fin K,
      μ.real {ω | Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} ≤
      δ / (K : ℝ) := by
    intro i
    have hK_pos : 0 < (K : ℝ) := by exact_mod_cast hK
    have hT_int : Integrable
        (fun ω ↦ Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω))) μ := by
      cases T with
      | zero => simp
      | succ s => exact hint_prod s i
    let thr : ℝ := (K : ℝ) / δ
    have hthr_pos : 0 < thr := by positivity
    have hsub : {ω | Real.log thr / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} ⊆
        {ω | thr ≤ Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω))} := by
      intro ω hω
      have h1 : Real.log thr < β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω) := by
        have := (div_lt_iff₀ hβ).mp hω; linarith
      exact (Real.exp_log hthr_pos ▸ Real.exp_le_exp.mpr h1.le)
    have hmarkov : thr * μ.real {ω | thr ≤ Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω))} ≤
        ∫ ω, Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)) ∂μ :=
      mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ ↦ (Real.exp_pos _).le)
        hT_int thr
    have hle1 : thr * μ.real {ω | Real.log thr / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} ≤ 1 :=
      calc thr * μ.real {ω | Real.log thr / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)}
          ≤ thr * μ.real {ω | thr ≤ Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω))} :=
            mul_le_mul_of_nonneg_left (measureReal_mono hsub) hthr_pos.le
        _ ≤ ∫ ω, Real.exp (β * ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)) ∂μ := hmarkov
        _ ≤ 1 := hE_le_one i T
    have hinv : δ / (K : ℝ) = thr⁻¹ := by dsimp [thr]; field_simp
    rw [hinv, inv_eq_one_div]
    exact (le_div_iff₀' hthr_pos).mpr hle1
  have hunion : {ω | ∃ i : Fin K,
      Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} =
      ⋃ i : Fin K, {ω | Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} := by
    ext ω; simp
  rw [hunion]
  calc μ.real (⋃ i : Fin K,
          {ω | Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)})
      ≤ ∑ i : Fin K, μ.real
          {ω | Real.log ((K : ℝ) / δ) / β < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)} :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _i : Fin K, δ / (K : ℝ) := Finset.sum_le_sum fun i _ ↦ harm i
    _ = (K : ℝ) * (δ / (K : ℝ)) := by simp
    _ = δ := by
        have hK_ne : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
        field_simp

/-- **High-probability EXP3-IX regret bound (`12.13`, `[neu2015]`).**
On any sequential probability space `(Ω, mΩ, μ, ℱ)`, running EXP3-IX with learning rate `η > 0`
and implicit exploration `γ = η / 2` yields, with probability at least `1 - δ`, simultaneous
regret against every arm `iStar : Fin K` bounded by
`(log K + log (K / δ)) / η + η * K * T + K * log (K / δ)`.
In particular, setting `η = √(log (K / δ) / (K * T))` gives `O(√(K T log(K / δ)) + K log(K / δ))`.

Adapted from [neu2015]; differs from the paper's proof by directly combining
`exp3ix_estimated_regret_le`, `exp3IX_realized_sub_expected_est`, and
`exp3ix_estimator_high_prob_le` on an arbitrary filtered probability space. -/
@[main_result, cite neu2015 "Theorem 1, high-probability EXP3-IX regret" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)]
theorem exp3ix_high_prob_regret_le {K : ℕ} (hK : 0 < K) {η δ : ℝ}
    (hη : 0 < η) (hδ : 0 < δ)
    {ℓ ℓhat : ℕ → Fin K → Ω → ℝ} {A : ℕ → Ω → Fin K}
    (hℓ : ∀ t i ω, ℓ t i ω ∈ Icc (0 : ℝ) 1)
    (hℓhat_def : ∀ t i ω, ℓhat t i ω =
      exp3IXEst (exp3IXPolicy η (fun s j ↦ ℓhat s j ω) t)
        (fun k ↦ ℓ t k ω) (η / 2) (A t ω) i)
    (hmeas : ∀ t i, StronglyMeasurable[ℱ (t + 1)] (fun ω ↦ ℓhat t i ω - ℓ t i ω))
    (hint : ∀ t i, Integrable (fun ω ↦ Real.exp (η * (ℓhat t i ω - ℓ t i ω))) μ)
    (hint_prod : ∀ t i,
      Integrable (fun ω ↦ Real.exp (η * ∑ s ∈ range (t + 1), (ℓhat s i ω - ℓ s i ω))) μ)
    (hmgf : ∀ t i, μ[fun ω ↦ Real.exp (η * (ℓhat t i ω - ℓ t i ω)) | ℱ t] ≤ᵐ[μ] 1)
    (T : ℕ) :
    μ.real {ω | ∃ iStar : Fin K,
      (Real.log K + Real.log ((K : ℝ) / δ)) / η + η * (K : ℝ) * (T : ℝ) +
        (K : ℝ) * Real.log ((K : ℝ) / δ) <
      (∑ t ∈ range T, ℓ t (A t ω) ω) - (∑ t ∈ range T, ℓ t iStar ω)} ≤ δ := by
  have hγ : 0 < η / 2 := half_pos hη
  let bad : Set Ω := {ω | ∃ i : Fin K,
    Real.log ((K : ℝ) / δ) / η < ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω)}
  have hbad_le : μ.real bad ≤ δ :=
    exp3ix_estimator_high_prob_le hK hη hδ hmeas hint hint_prod hmgf T
  have hsub : {ω | ∃ iStar : Fin K,
      (Real.log K + Real.log ((K : ℝ) / δ)) / η + η * (K : ℝ) * (T : ℝ) +
        (K : ℝ) * Real.log ((K : ℝ) / δ) <
      (∑ t ∈ range T, ℓ t (A t ω) ω) - (∑ t ∈ range T, ℓ t iStar ω)} ⊆ bad := by
    intro ω hω
    by_contra hgood
    change ¬ ∃ i : Fin K, _ at hgood
    push Not at hgood
    obtain ⟨iStar, hlt⟩ := hω
    let lh : ℕ → Fin K → ℝ := fun t i ↦ ℓhat t i ω
    have hnn : ∀ t i, 0 ≤ lh t i := fun t i ↦ by
      change 0 ≤ ℓhat t i ω
      rw [hℓhat_def]
      exact exp3IXEst_nonneg hγ (fun j ↦ exp3IXPolicy_nonneg η _ t j)
        (fun j ↦ (hℓ t j ω).1) _ _
    have hp_mul : ∀ t i, exp3IXPolicy η lh t i * lh t i ≤ 1 := fun t i ↦ by
      change exp3IXPolicy η lh t i * ℓhat t i ω ≤ 1
      rw [hℓhat_def]
      exact exp3IXEst_mul_prob_le_one hγ (fun j ↦ exp3IXPolicy_nonneg η _ t j)
        (fun j ↦ hℓ t j ω) _ _
    have hdet := exp3ix_estimated_regret_le hK hη hnn T iStar
    have hsq_le : ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η lh t i * (lh t i) ^ 2 ≤
        ∑ t ∈ range T, ∑ i : Fin K, lh t i :=
      Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun i _ ↦ by
        calc exp3IXPolicy η lh t i * (lh t i) ^ 2
            = (exp3IXPolicy η lh t i * lh t i) * lh t i := by ring
          _ ≤ 1 * lh t i := mul_le_mul_of_nonneg_right (hp_mul t i) (hnn t i)
          _ = lh t i := one_mul _
    have hbias : ∑ t ∈ range T, ℓ t (A t ω) ω -
        ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η lh t i * lh t i =
        (η / 2) * ∑ t ∈ range T, ∑ i : Fin K, lh t i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      change ℓ t (A t ω) ω - ∑ i : Fin K, exp3IXPolicy η lh t i * ℓhat t i ω =
        (η / 2) * ∑ i : Fin K, ℓhat t i ω
      conv_lhs => arg 2; arg 2; ext i; rw [hℓhat_def t i ω]
      conv_rhs => arg 2; arg 2; ext i; rw [hℓhat_def t i ω]
      have heq := exp3IX_realized_sub_expected_est (p := exp3IXPolicy η lh t)
        (ℓ := fun k ↦ ℓ t k ω) hγ (fun j ↦ exp3IXPolicy_nonneg η lh t j) (A t ω)
      exact heq
    have hgood_arm : ∀ i : Fin K,
        ∑ t ∈ range T, lh t i ≤ ∑ t ∈ range T, ℓ t i ω + Real.log ((K : ℝ) / δ) / η := by
      intro i
      have h1 := hgood i
      have h1' : ∑ t ∈ range T, (ℓhat t i ω - ℓ t i ω) ≤ Real.log ((K : ℝ) / δ) / η := h1
      rw [Finset.sum_sub_distrib] at h1'
      dsimp only [lh]
      linarith
    have hsum_lh : ∑ t ∈ range T, ∑ i : Fin K, lh t i ≤
        (K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / δ) / η) := by
      rw [Finset.sum_comm]
      calc ∑ i : Fin K, ∑ t ∈ range T, lh t i
          ≤ ∑ i : Fin K, (∑ t ∈ range T, ℓ t i ω + Real.log ((K : ℝ) / δ) / η) :=
            Finset.sum_le_sum fun i _ ↦ hgood_arm i
        _ ≤ ∑ _i : Fin K, ((T : ℝ) + Real.log ((K : ℝ) / δ) / η) :=
            Finset.sum_le_sum fun i _ ↦ add_le_add_left
              (calc ∑ t ∈ range T, ℓ t i ω ≤ ∑ _t ∈ range T, (1 : ℝ) :=
                      Finset.sum_le_sum fun t _ ↦ (hℓ t i ω).2
                _ = (T : ℝ) := by simp) _
        _ = (K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / δ) / η) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_add]
    have hcomb : (∑ t ∈ range T, ℓ t (A t ω) ω) - (∑ t ∈ range T, ℓ t iStar ω) ≤
        (Real.log K + Real.log ((K : ℝ) / δ)) / η + η * (K : ℝ) * (T : ℝ) +
          (K : ℝ) * Real.log ((K : ℝ) / δ) := by
      have hη_term : η * (∑ t ∈ range T, ∑ i : Fin K, lh t i) ≤
          η * (K : ℝ) * (T : ℝ) + (K : ℝ) * Real.log ((K : ℝ) / δ) := by
        calc η * (∑ t ∈ range T, ∑ i : Fin K, lh t i)
            ≤ η * ((K : ℝ) * (T : ℝ) + (K : ℝ) * (Real.log ((K : ℝ) / δ) / η)) :=
              mul_le_mul_of_nonneg_left hsum_lh hη.le
          _ = η * (K : ℝ) * (T : ℝ) + (K : ℝ) * Real.log ((K : ℝ) / δ) := by field_simp
      have hsq_half : (η / 2) * ∑ t ∈ range T, ∑ i : Fin K, exp3IXPolicy η lh t i * (lh t i) ^ 2 ≤
          (η / 2) * ∑ t ∈ range T, ∑ i : Fin K, lh t i :=
        mul_le_mul_of_nonneg_left hsq_le hγ.le
      rw [add_div]
      linarith [hdet, hsq_half, hbias, hgood_arm iStar, hη_term]
    linarith
  exact (measureReal_mono hsub).trans hbad_le

end SequentialConcentration

end OptimizationDynamics.OnlineLearning
