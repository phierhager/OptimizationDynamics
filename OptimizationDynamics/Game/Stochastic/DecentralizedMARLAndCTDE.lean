/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Order.Algebra
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Decentralized multi-agent RL and CTDE (`18.17`, `18.18`)

Formalizes networked consensus-based decentralized multi-agent RL on arbitrary real Hilbert spaces
and centralized training with decentralized execution (`CTDE`, `QMIX`/`VDN`, counterfactual
baselines) `[zhang2018]`, `[rashid2018]`:

* **`18.17` (Decentralized multi-agent RL, `[zhang2018]`):**
  - `decentralized_consensus_error_contraction`: exact geometric contraction of the consensus
    disagreement norm `‖w_t - w̄_t‖` for networked agents communicating over a doubly-stochastic
    mixing matrix `W` in arbitrary real normed/Hilbert spaces `H`.
  - `decentralized_average_iterate_tracking`: exact average-parameter invariance under
    column-stochastic mixing and Lipschitz drift bound between local and global gradients.
  - `decentralized_network_td_tracking_rate`: coupled consensus + strong-monotonicity convergence
    of networked decentralized TD / critic parameters to an explicit `O(α)` neighborhood of `w*`.
* **`18.18` (Centralized training, decentralized execution, `[rashid2018]`):**
  - `qmix_igm_decentralized_argmax`: exact `QMIX` Individual-Global-Max (`IGM`) theorem for
    monotone and strictly monotone mixing functions `M : (ι → ℝ) → ℝ`.
  - `vdn_additive_igm_and_gap`: exact `VDN` additive factorization `IGM` equivalence and exact
    additive suboptimality gap decomposition.
  - `ctde_counterfactual_baseline_unbiased`: exact policy-gradient unbiasedness under any
    centralized counterfactual baseline `b(s, a_{-i})` (`COMA` / `MADDPG`).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.MARL

/-! ### Part 1: Decentralized networked multi-agent RL (`18.17`) -/

/-- Network average parameter `(1 / |I|) • ∑ i, w i` in any real vector space `H`. -/
noncomputable def networkAvg {I H : Type*} [Fintype I] [AddCommGroup H] [Module ℝ H]
    (w : I → H) : H :=
  ((Fintype.card I : ℝ)⁻¹) • ∑ i : I, w i

/-- **Doubly-stochastic consensus-error contraction (`18.17`, [zhang2018]).**
On any nonempty finite agent network `I` and any real normed space `H`, let `W : I → I → ℝ` be a
mixing matrix fixing constants (`∀ i, ∑ j, W i j = 1`), preserving the network average
(`∀ j, ∑ i, W i j = 1`), and contracting zero-mean disagreement by `ρ ∈ [0, 1)`.
If agents update by `w (t + 1) i = ∑ j, W i j • w t j - α t • δ t i` with bounded gradient norm
`‖δ t i‖ ≤ B`, then the aggregate disagreement `E t = ∑ i, ‖w t i - networkAvg (w t)‖` satisfies:
1. One-step contraction: `E (t + 1) ≤ ρ * E t + 2 * |I| * α t * B`.
2. For constant step size `α`, explicit geometric tracking to the `O(α B / (1 - ρ))` consensus
   ball: `E t ≤ ρ ^ t * E 0 + (2 * |I| * α * B) / (1 - ρ)`.
This differs from [zhang2018] by holding on arbitrary infinite-dimensional real normed spaces `H`
with exact explicit constant `2 * |I|`. -/
@[main_result, cite zhang2018 "Lemma B.2, networked consensus error contraction"
  (relation := adapted)]
theorem decentralized_consensus_error_contraction {I H : Type*}
    [Fintype I] [Nonempty I] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (W : I → I → ℝ) {ρ α B : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hα : 0 ≤ α) (hB : 0 ≤ B)
    (hW_col : ∀ j, ∑ i : I, W i j = 1)
    (hW_row : ∀ i, ∑ j : I, W i j = 1)
    (hW_contr : ∀ u : I → H, (∑ i : I, u i = 0) →
      ∑ i : I, ‖∑ j : I, W i j • u j‖ ≤ ρ * ∑ i : I, ‖u i‖)
    (w δ : ℕ → I → H)
    (hstep : ∀ t i, w (t + 1) i = (∑ j : I, W i j • w t j) - α • δ t i)
    (hδ_bd : ∀ t i, ‖δ t i‖ ≤ B) :
    let E : ℕ → ℝ := fun t ↦ ∑ i : I, ‖w t i - networkAvg (w t)‖
    (∀ t, E (t + 1) ≤ ρ * E t + 2 * (Fintype.card I : ℝ) * α * B) ∧
    (∀ t, E t ≤ ρ ^ t * E 0 + 2 * (Fintype.card I : ℝ) * α * B / (1 - ρ)) := by
  intro E
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have hone : ∀ t, E (t + 1) ≤ ρ * E t + 2 * (Fintype.card I : ℝ) * α * B := fun t ↦ by
    have havg_step : networkAvg (w (t + 1)) = networkAvg (w t) - α • networkAvg (δ t) := by
      unfold networkAvg
      have hsum : ∑ i : I, w (t + 1) i = (∑ j : I, w t j) - α • ∑ i : I, δ t i := by
        simp_rw [hstep t, Finset.sum_sub_distrib, ← Finset.smul_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_smul, hW_col j, one_smul]
      rw [hsum, smul_sub, smul_comm]
    have hzero_mean : ∑ i : I, (w t i - networkAvg (w t)) = 0 := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ]
      unfold networkAvg
      rw [smul_smul, mul_inv_cancel₀ hcard_pos.ne', one_smul, sub_self]
    have hmix_eq : ∀ i, w (t + 1) i - networkAvg (w (t + 1)) =
        (∑ j : I, W i j • (w t j - networkAvg (w t))) -
          α • (δ t i - networkAvg (δ t)) := fun i ↦ by
      rw [hstep t i, havg_step]
      have hconst : ∑ j : I, W i j • networkAvg (w t) = networkAvg (w t) := by
        rw [← Finset.sum_smul, hW_row i, one_smul]
      simp_rw [smul_sub, Finset.sum_sub_distrib, hconst]
      abel
    have hδ_avg_bd : ‖networkAvg (δ t)‖ ≤ B := by
      unfold networkAvg
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hcard_pos)]
      calc (Fintype.card I : ℝ)⁻¹ * ‖∑ i : I, δ t i‖
          ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, ‖δ t i‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
        _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ _i : I, B :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hδ_bd t i)
              (inv_nonneg.mpr hcard_pos.le)
        _ = B := by
            simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
            field_simp [hcard_pos.ne']
    calc E (t + 1)
        = ∑ i : I, ‖(∑ j : I, W i j • (w t j - networkAvg (w t))) -
            α • (δ t i - networkAvg (δ t))‖ :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hmix_eq i]
      _ ≤ ∑ i : I, (‖∑ j : I, W i j • (w t j - networkAvg (w t))‖ +
            α * (‖δ t i‖ + ‖networkAvg (δ t)‖)) :=
          Finset.sum_le_sum fun i _ ↦ by
            have h1 := norm_sub_le (∑ j : I, W i j • (w t j - networkAvg (w t)))
              (α • (δ t i - networkAvg (δ t)))
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hα] at h1
            have h2 := norm_sub_le (δ t i) (networkAvg (δ t))
            linarith [mul_le_mul_of_nonneg_left h2 hα]
      _ = (∑ i : I, ‖∑ j : I, W i j • (w t j - networkAvg (w t))‖) +
            ∑ i : I, α * (‖δ t i‖ + ‖networkAvg (δ t)‖) := Finset.sum_add_distrib
      _ ≤ ρ * E t + ∑ _i : I, (2 * α * B) :=
          add_le_add (hW_contr (fun i ↦ w t i - networkAvg (w t)) hzero_mean)
            (Finset.sum_le_sum fun i _ ↦ by
              have hsum_bd : ‖δ t i‖ + ‖networkAvg (δ t)‖ ≤ 2 * B := by
                linarith [hδ_bd t i, hδ_avg_bd]
              have := mul_le_mul_of_nonneg_left hsum_bd hα
              linarith)
      _ = ρ * E t + 2 * (Fintype.card I : ℝ) * α * B := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring
  refine ⟨hone, fun t ↦ ?_⟩
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  set C : ℝ := 2 * (Fintype.card I : ℝ) * α * B / (1 - ρ)
  have hC_nn : 0 ≤ C := div_nonneg (by positivity) h1ρ.le
  have hfix : ρ * C + 2 * (Fintype.card I : ℝ) * α * B = C := by
    dsimp only [C]; field_simp [h1ρ.ne']; ring
  induction t with
  | zero => simp; linarith
  | succ t ih =>
    calc E (t + 1) ≤ ρ * E t + 2 * (Fintype.card I : ℝ) * α * B := hone t
      _ ≤ ρ * (ρ ^ t * E 0 + C) + 2 * (Fintype.card I : ℝ) * α * B :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ = ρ ^ (t + 1) * E 0 + (ρ * C + 2 * (Fintype.card I : ℝ) * α * B) := by ring
      _ = ρ ^ (t + 1) * E 0 + C := by rw [hfix]

/-- **Decentralized average-iterate invariance and gradient drift bound (`18.17`, [zhang2018]).**
Under column-stochastic mixing `∀ j, ∑ i, W i j = 1` on any nonempty finite network `I` and any
real normed space `H`, the network average obeys the exact centralized-style update
`networkAvg (w (t + 1)) = networkAvg (w t) - α • networkAvg (g_local t)`, and if each agent's
local operator `g i : H → H` is `L`-Lipschitz, the gradient mismatch against the team-averaged
operator `ḡ(x) = networkAvg (fun i ↦ g i x)` is bounded strictly by the consensus disagreement:
`‖networkAvg (fun i ↦ g i (w t i)) - networkAvg (fun i ↦ g i (networkAvg (w t)))‖ ≤
(L / |I|) * ∑ i, ‖w t i - networkAvg (w t)‖`.
This differs from [zhang2018] by holding on arbitrary real normed spaces `H`. -/
@[main_result, cite zhang2018 "Section 4.1, average-iterate invariance and drift bound"
  (relation := adapted)]
theorem decentralized_average_iterate_tracking {I H : Type*}
    [Fintype I] [Nonempty I] [NormedAddCommGroup H] [NormedSpace ℝ H]
    (W : I → I → ℝ) (hW_col : ∀ j, ∑ i : I, W i j = 1)
    (g : I → H → H) {L α : ℝ}
    (hlip : ∀ i x y, ‖g i x - g i y‖ ≤ L * ‖x - y‖)
    (w : I → H) (w' : I → H)
    (hstep : ∀ i, w' i = (∑ j : I, W i j • w j) - α • g i (w i)) :
    (networkAvg w' = networkAvg w - α • networkAvg (fun i ↦ g i (w i))) ∧
    (‖networkAvg (fun i ↦ g i (w i)) - networkAvg (fun i ↦ g i (networkAvg w))‖ ≤
      (L / (Fintype.card I : ℝ)) * ∑ i : I, ‖w i - networkAvg w‖) := by
  have hcard_pos : (0 : ℝ) < Fintype.card I := Nat.cast_pos.mpr Fintype.card_pos
  have havg : networkAvg w' = networkAvg w - α • networkAvg (fun i ↦ g i (w i)) := by
    unfold networkAvg
    have hsum : ∑ i : I, w' i = (∑ j : I, w j) - α • ∑ i : I, g i (w i) := by
      simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.smul_sum]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_smul, hW_col j, one_smul]
    rw [hsum, smul_sub, smul_comm]
  have hdrift : ‖networkAvg (fun i ↦ g i (w i)) - networkAvg (fun i ↦ g i (networkAvg w))‖ ≤
      (L / (Fintype.card I : ℝ)) * ∑ i : I, ‖w i - networkAvg w‖ := by
    unfold networkAvg
    rw [← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hcard_pos)]
    calc (Fintype.card I : ℝ)⁻¹ * ‖∑ i : I, (g i (w i) - g i (networkAvg w))‖
        ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, ‖g i (w i) - g i (networkAvg w)‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hcard_pos.le)
      _ ≤ (Fintype.card I : ℝ)⁻¹ * ∑ i : I, L * ‖w i - networkAvg w‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hlip i _ _)
            (inv_nonneg.mpr hcard_pos.le)
      _ = (L / (Fintype.card I : ℝ)) * ∑ i : I, ‖w i - networkAvg w‖ := by
          rw [← Finset.mul_sum]; ring
  exact ⟨havg, hdrift⟩

/-- **Decentralized networked TD tracking rate (`18.17`, [zhang2018]).**
On any normed additive commutative group `H`, if the network-average parameter
`w̄ t = networkAvg (w t)` satisfies the coupled descent recursion
`‖w̄ (t + 1) - w*‖² ≤ (1 - α μ) * ‖w̄ t - w*‖² + α * D * E t + α² * σ²`
with `0 < α μ < 1` and the consensus disagreement satisfies `E t ≤ Emax` (from
`decentralized_consensus_error_contraction`), then for every `t : ℕ`:
`‖w̄ t - w*‖² ≤ (1 - α μ) ^ t * ‖w̄ 0 - w*‖² + (D * Emax + α * σ²) / μ`.
This differs from [zhang2018] by holding on arbitrary normed groups `H` with explicit tracking ball
`(D * Emax + α * σ²) / μ`. -/
@[main_result, cite zhang2018 "Theorem 4.6, decentralized actor-critic convergence"
  (relation := adapted)]
theorem decentralized_network_td_tracking_rate {H : Type*}
    [NormedAddCommGroup H]
    (wbar : ℕ → H) (wstar : H) (E : ℕ → ℝ) {α μ D Emax σsq : ℝ}
    (hα : 0 < α) (hμ : 0 < μ) (hρ0 : 0 ≤ 1 - α * μ) (hD : 0 ≤ D)
    (hEmax_nn : 0 ≤ Emax) (hσ : 0 ≤ σsq)
    (hE : ∀ t, E t ≤ Emax)
    (hstep : ∀ t, ‖wbar (t + 1) - wstar‖ ^ 2 ≤
      (1 - α * μ) * ‖wbar t - wstar‖ ^ 2 + α * D * E t + α ^ 2 * σsq) (t : ℕ) :
    ‖wbar t - wstar‖ ^ 2 ≤
      (1 - α * μ) ^ t * ‖wbar 0 - wstar‖ ^ 2 + (D * Emax + α * σsq) / μ := by
  set C : ℝ := (D * Emax + α * σsq) / μ
  have hC_nn : 0 ≤ C := div_nonneg (by positivity) hμ.le
  have hfix : (1 - α * μ) * C + (α * D * Emax + α ^ 2 * σsq) = C := by
    dsimp only [C]; field_simp [hμ.ne']; ring
  induction t with
  | zero => simp; linarith
  | succ t ih =>
    have hE_le : α * D * E t ≤ α * D * Emax :=
      mul_le_mul_of_nonneg_left (hE t) (mul_nonneg hα.le hD)
    calc ‖wbar (t + 1) - wstar‖ ^ 2
        ≤ (1 - α * μ) * ‖wbar t - wstar‖ ^ 2 + (α * D * Emax + α ^ 2 * σsq) := by
          linarith [hstep t]
      _ ≤ (1 - α * μ) * ((1 - α * μ) ^ t * ‖wbar 0 - wstar‖ ^ 2 + C) +
            (α * D * Emax + α ^ 2 * σsq) :=
          add_le_add (mul_le_mul_of_nonneg_left ih hρ0) le_rfl
      _ = (1 - α * μ) ^ (t + 1) * ‖wbar 0 - wstar‖ ^ 2 +
            ((1 - α * μ) * C + (α * D * Emax + α ^ 2 * σsq)) := by ring
      _ = (1 - α * μ) ^ (t + 1) * ‖wbar 0 - wstar‖ ^ 2 + C := by rw [hfix]

/-! ### Part 2: Centralized training, decentralized execution (`18.18`) -/

/-- **`QMIX` Individual-Global-Max (`IGM`) theorem (`18.18`, [rashid2018]).**
For any finite agent set `ι`, arbitrary (possibly infinite) action spaces `A i`, individual
action-value functions `Q : ∀ i, A i → ℝ`, and mixing function `M : (ι → ℝ) → ℝ`:
1. If `M` is coordinatewise **monotone** (`∀ u v, (∀ i, u i ≤ v i) → M u ≤ M v`), then any profile
   `astar` of decentralized local maximizers (`∀ i a, Q i a ≤ Q i (astar i)`) globally maximizes
   the centralized joint value `Q_tot(a) = M (fun i ↦ Q i (a i))`.
2. If `M` is **strictly monotone** in every coordinate (`∀ u v, (∀ i, u i ≤ v i) →
   (∃ i, u i < v i) → M u < M v`), then a profile `astar` globally maximizes `Q_tot` **if and only
   if** every agent plays a decentralized local maximizer (exact `IGM` property).
This differs from [rashid2018] by holding on arbitrary (possibly uncountable) action spaces `A i`
and arbitrary monotone/strictly-monotone mixing maps `M` without neural network parametrization. -/
@[main_result, cite rashid2018 "Section 3, monotonicity and IGM factorization"
  (relation := adapted)]
theorem qmix_igm_decentralized_argmax {ι : Type*} {A : ι → Type*}
    (Q : ∀ i, A i → ℝ) (M : (ι → ℝ) → ℝ)
    (hmono : ∀ u v : ι → ℝ, (∀ i, u i ≤ v i) → M u ≤ M v)
    (astar : ∀ i, A i) :
    ((∀ i a, Q i a ≤ Q i (astar i)) →
      ∀ a : ∀ i, A i, M (fun i ↦ Q i (a i)) ≤ M (fun i ↦ Q i (astar i))) ∧
    ((∀ u v : ι → ℝ, (∀ i, u i ≤ v i) → (∃ i, u i < v i) → M u < M v) →
      ((∀ a : ∀ i, A i, M (fun i ↦ Q i (a i)) ≤ M (fun i ↦ Q i (astar i))) ↔
        (∀ i a, Q i a ≤ Q i (astar i)))) := by
  classical
  have hsuff : (∀ i a, Q i a ≤ Q i (astar i)) →
      ∀ a : ∀ i, A i, M (fun i ↦ Q i (a i)) ≤ M (fun i ↦ Q i (astar i)) :=
    fun hmax a ↦ hmono _ _ (fun i ↦ hmax i (a i))
  refine ⟨hsuff, fun hstrict ↦ ⟨fun hglob i ai ↦ ?_, hsuff⟩⟩
  by_contra hlt
  push Not at hlt
  have hle : ∀ j, Q j (astar j) ≤ Q j (Function.update astar i ai j) := fun j ↦ by
    by_cases h : j = i
    · subst h; simp [hlt.le]
    · simp [Function.update_of_ne h]
  have hex : ∃ j, Q j (astar j) < Q j (Function.update astar i ai j) :=
    ⟨i, by simpa using hlt⟩
  have hltM := hstrict _ _ hle hex
  linarith [hglob (Function.update astar i ai)]

/-- **`VDN` additive value factorization `IGM` and exact gap decomposition (`18.18`,
[rashid2018]).**
For any finite agent set `ι`, arbitrary action spaces `A i`, and local values `Q : ∀ i, A i → ℝ`,
the additive centralized value `Q_tot(a) = ∑ i, Q i (a i)` satisfies:
1. **Exact `IGM` equivalence**: `a*` globally maximizes `Q_tot` iff every `a*_i` locally maximizes
   `Q i`.
2. **Exact additive gap decomposition**: for any global maximizer profile `a*` and any joint action
   `a`, the global suboptimality gap equals the exact sum of local suboptimality gaps:
   `Q_tot(a*) - Q_tot(a) = ∑ i, (Q i (a* i) - Q i (a i))`.
This differs from [rashid2018] by instantiating `qmix_igm_decentralized_argmax` on arbitrary
action spaces `A i` alongside the exact gap additivity. -/
@[main_result, cite rashid2018 "Section 2, VDN additive value decomposition"
  (relation := adapted)]
theorem vdn_additive_igm_and_gap {ι : Type*} {A : ι → Type*}
    [Fintype ι]
    (Q : ∀ i, A i → ℝ) (astar : ∀ i, A i) :
    ((∀ a : ∀ i, A i, (∑ i : ι, Q i (a i)) ≤ ∑ i : ι, Q i (astar i)) ↔
      (∀ i a, Q i a ≤ Q i (astar i))) ∧
    (∀ a : ∀ i, A i,
      (∑ i : ι, Q i (astar i)) - (∑ i : ι, Q i (a i)) =
        ∑ i : ι, (Q i (astar i) - Q i (a i))) := by
  have hmono : ∀ u v : ι → ℝ, (∀ i, u i ≤ v i) → (∑ i : ι, u i) ≤ ∑ i : ι, v i :=
    fun _ _ h ↦ Finset.sum_le_sum fun i _ ↦ h i
  have hstrict : ∀ u v : ι → ℝ, (∀ i, u i ≤ v i) → (∃ i, u i < v i) →
      (∑ i : ι, u i) < ∑ i : ι, v i := fun _ _ h ⟨i₀, hi₀⟩ ↦
    Finset.sum_lt_sum (fun i _ ↦ h i) ⟨i₀, Finset.mem_univ i₀, hi₀⟩
  exact ⟨(qmix_igm_decentralized_argmax Q (fun u ↦ ∑ i : ι, u i) hmono astar).2 hstrict,
    fun a ↦ (Finset.sum_sub_distrib _ _).symm⟩

/-- **CTDE counterfactual baseline invariance for policy gradients (`18.18`, [rashid2018]).**
In centralized training with decentralized execution (e.g. `COMA` / `MADDPG`), let `A i` be a finite
action space, `gradLogPi : A i → H` the score-scaled policy gradient `∇π_i(a_i | s)` in any real
vector space `H` satisfying `∑ a_i, gradLogPi a_i = 0` (since `∑ a_i, π_i(a_i | s) = 1`),
`Q : A i → ℝ` the centralized critic value conditioned on fixed `(s, a_{-i})`, and `b : ℝ` any
counterfactual baseline independent of `a_i`. Then subtracting `b` leaves the exact policy-gradient
direction unchanged:
`∑ a_i : A i, (Q a_i - b) • gradLogPi a_i = ∑ a_i : A i, Q a_i • gradLogPi a_i`.
This differs from [rashid2018] by holding in arbitrary real vector spaces `H` (covering
infinite-dimensional function-approximation policy parameterizations). -/
@[main_result, cite rashid2018 "Counterfactual baseline unbiasedness in CTDE"
  (relation := adapted)]
theorem ctde_counterfactual_baseline_unbiased {Ai H : Type*}
    [Fintype Ai] [AddCommGroup H] [Module ℝ H]
    (Q : Ai → ℝ) (b : ℝ) (gradPi : Ai → H)
    (hsum : ∑ a : Ai, gradPi a = 0) :
    ∑ a : Ai, (Q a - b) • gradPi a = ∑ a : Ai, Q a • gradPi a := by
  simp_rw [sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, hsum, smul_zero, sub_zero]

end OptimizationDynamics.MARL
