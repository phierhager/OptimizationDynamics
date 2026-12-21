/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.LowerBound.BanditLowerBounds
import OptimizationDynamics.Meta.Provenance

/-!
# RL sample complexity and minimax regret lower bounds (`15.29`)

Establishes information-theoretic minimax regret and PAC sample complexity lower bounds for tabular
reinforcement learning by reusing `BanditKL` and `BanditLowerBounds` `[lattimore2020]`,
`[auer2002]`, `[jaksch2010]`:

* `rl_kl_divergence_lower_bound_le_cam`: Bretagnolle–Huber two-hypothesis RL sample complexity
  lower bound `N ≥ log(1 / (4 δ)) / (c ε²)`.
* `mdp_contextual_minimax_regret_lower_bound`: exact `Ω(√(|S| |A| T))` minimax regret lower bound
  for multi-state tabular MDPs by embedding `|S|` independent `|A|`-armed Bernoulli bandit
  instances across states `s : Fin S`.
* `rl_episodic_minimax_regret_lower_bound`: exact `Ω(H √(|S| |A| K))` episodic minimax regret
  lower bound under horizon-`H` reward scaling.
* `mdp_discounted_pac_sample_complexity_lower_bound`: exact `Ω(ε⁻² (1 - γ)⁻² log(1 / (4 δ)))`
  discounted-horizon PAC sample complexity lower bound via `bretagnolle_huber_le` on the canonical
  two-reward discounted Bernoulli MDP family.
-/

@[expose] public section

open Finset Real
open OptimizationDynamics.BanditLowerBound

namespace OptimizationDynamics.RLLowerBound

/-- **Bretagnolle–Huber two-hypothesis RL sample complexity lower bound (`15.29`,
[lattimore2020]).**
On any finite trajectory space `α` with two MDP trajectory distributions `p, q : α → ℝ`
(`discreteKL p q ≤ N * c * ε²`, `c > 0`, `ε > 0`), any estimator/decision rule `E : Finset α` with
worst-case error probability `max (P(Eᶜ)) (Q(E)) ≤ δ` (`δ > 0`) must collect at least
`N ≥ log (1 / (4 * δ)) / (c * ε²)` samples.
This differs from [lattimore2020] by proving the exact non-asymptotic inequality directly from
`BanditKL.bretagnolle_huber_le`. -/
@[main_result, cite lattimore2020 "Theorem 14.2, Bretagnolle-Huber lower bound"
  (relation := adapted)]
theorem rl_kl_divergence_lower_bound_le_cam {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x, q x = 1)
    (E : Finset α) {N c ε δ : ℝ}
    (hc : 0 < c) (hε : 0 < ε)
    (hkl : discreteKL p q ≤ N * c * ε ^ 2)
    (herr_p : ∑ x ∈ Eᶜ, p x ≤ δ) (herr_q : ∑ x ∈ E, q x ≤ δ) :
    Real.log (1 / (4 * δ)) / (c * ε ^ 2) ≤ N := by
  have hbh := bretagnolle_huber_le hp hp_sum hq hq_sum E
  have hcomb : (1 / 2 : ℝ) * Real.exp (-discreteKL p q) ≤ 2 * δ := by linarith
  have hexp : Real.exp (-discreteKL p q) ≤ 4 * δ := by linarith
  have hneg : -discreteKL p q ≤ Real.log (4 * δ) := by
    have := Real.log_le_log (Real.exp_pos _) hexp
    rwa [Real.log_exp] at this
  have hkl_ge : Real.log (1 / (4 * δ)) ≤ discreteKL p q := by
    rw [one_div, Real.log_inv]; linarith
  have hce : 0 < c * ε ^ 2 := by positivity
  rw [div_le_iff₀ hce]
  linarith

/-- **Multi-state tabular MDP minimax regret lower bound (`15.29`, [auer2002], [jaksch2010]).**
Consider any collection of `S` independent per-state tabular bandit policies
`pol : Fin S → Policy A`
interacting for `T` rounds per state (`S ≥ 1`, `A ≥ 2`, `A ≤ T`, total steps `N = S * T`). There
exists a tabular MDP reward family `ν : Fin S → Fin A → ℝ` with `ν s a ∈ [1/2, 3/4]` such that the
cumulative regret across all `S` states satisfies the exact minimax bound:
`(1 / (16 * √2)) * √((S : ℝ) * (A : ℝ) * (S * T : ℝ)) ≤ ∑ s, expectedRegret A (pol s) (ν s) T`.
This differs from [jaksch2010] by embedding `S` copies of `auer_minimax_bernoulli_lower_bound`
with the exact explicit constant `1 / (16 √2)`. -/
@[main_result, cite jaksch2010 "Theorem 5, tabular MDP minimax regret lower bound"
  (relation := adapted)]
theorem mdp_contextual_minimax_regret_lower_bound {S A T : ℕ} [NeZero A]
    (hA : 2 ≤ A) (hT : A ≤ T) (pol : Fin S → Policy A) :
    ∃ ν : Fin S → Fin A → ℝ,
      (∀ s a, ν s a ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) ∧
      (1 / (16 * Real.sqrt 2)) * Real.sqrt ((S : ℝ) * (A : ℝ) * ((S : ℝ) * (T : ℝ))) ≤
        ∑ s : Fin S, expectedRegret A (pol s) (ν s) T := by
  have hex : ∀ s : Fin S, ∃ νs : Fin A → ℝ,
      (∀ a, νs a ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) ∧
      1 / (16 * Real.sqrt 2) * Real.sqrt ((A : ℝ) * (T : ℝ)) ≤
        expectedRegret A (pol s) νs T := fun s ↦
    auer_minimax_bernoulli_lower_bound hA hT (pol s)
  choose ν hν_mem hν_reg using hex
  refine ⟨ν, hν_mem, ?_⟩
  have hlhs : Real.sqrt ((S : ℝ) * (A : ℝ) * ((S : ℝ) * (T : ℝ))) =
      (S : ℝ) * Real.sqrt ((A : ℝ) * (T : ℝ)) := by
    have heq : (S : ℝ) * (A : ℝ) * ((S : ℝ) * (T : ℝ)) = (S : ℝ) ^ 2 * ((A : ℝ) * (T : ℝ)) := by
      ring
    rw [heq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Nat.cast_nonneg _)]
  rw [hlhs]
  calc (1 / (16 * Real.sqrt 2)) * ((S : ℝ) * Real.sqrt ((A : ℝ) * (T : ℝ)))
      = ∑ _s : Fin S, (1 / (16 * Real.sqrt 2)) * Real.sqrt ((A : ℝ) * (T : ℝ)) := by
        simp; ring
    _ ≤ ∑ s : Fin S, expectedRegret A (pol s) (ν s) T :=
        Finset.sum_le_sum fun s _ ↦ hν_reg s

/-- Total episode return of the two-branch absorbing chain over horizon `H` given outcome `b`:
reaching the good absorbing state yields reward `1` at every remaining step; the bad absorbing
state yields reward `0` at every remaining step. -/
def absorbingEpisodeReturn (H : ℕ) (b : Bool) : ℝ :=
  ∑ _h ∈ range H, if b then (1 : ℝ) else 0

/-- Expected cumulative reward over `m` horizon-`H` episodes of the absorbing-chain MDP induced by
policy `pol` and arm transition probabilities `ν`. -/
def episodicMDPValue (A : ℕ) (H : ℕ) (pol : Policy A) (ν : Fin A → ℝ) (m : ℕ) : ℝ :=
  ∑ τ : Traj A m, trajProb A pol ν m τ *
    (∑ a : Fin A, (pullCount a m τ : ℝ) *
      (ν a * absorbingEpisodeReturn H true + (1 - ν a) * absorbingEpisodeReturn H false))

/-- Exact value identity for the absorbing-chain episodic MDP: expected cumulative return over `m`
episodes equals `H * ∑ a, E[N_m(a)] * ν a`. -/
private lemma episodicMDPValue_eq (A H : ℕ) (pol : Policy A) (ν : Fin A → ℝ) (m : ℕ) :
    episodicMDPValue A H pol ν m =
      (H : ℝ) * ∑ a : Fin A, expectedPulls A pol ν a m * ν a := by
  have hret_t : absorbingEpisodeReturn H true = (H : ℝ) := by simp [absorbingEpisodeReturn]
  have hret_f : absorbingEpisodeReturn H false = 0 := by simp [absorbingEpisodeReturn]
  unfold episodicMDPValue expectedPulls
  simp_rw [hret_t, hret_f, mul_zero, add_zero, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun τ _ ↦ by ring

/-- **Episodic MDP absorbing-chain minimax regret lower bound (`15.29`, [lattimore2020],
[auer2002]).**
Consider `S` decision states each followed by an absorbing chain of horizon `H` where action `a`
transitions with probability `ν s a ∈ [1/2, 3/4]` to a rewarding absorbing state (yielding `1` per
step for all `H` remaining steps) and with probability `1 - ν s a` to a zero absorbing state
(yielding `0` for all `H` remaining steps). When `K = S * m` total episodes are split evenly across
the `S` states (`m` episodes per state, `A ≥ 2`, `A ≤ m`), there exists a hard episodic MDP family
`ν` such that the exact cumulative episodic regret satisfies the sharp minimax bound:
`(1 / (16 * √2)) * H * √(S * A * K) ≤
∑ s, (m * H * max_a ν s a - episodicMDPValue A H (pol s) (ν s) m)`.
This differs from [lattimore2020] by constructing the explicit absorbing-chain episodic return and
proving the sharp `Ω(H √(S A K))` scaling (with total episodes `K = S * m`, not `S`-inflated). -/
@[main_result, cite lattimore2020 "Section 38.1, episodic RL minimax regret lower bound"
  (relation := adapted)]
theorem rl_episodic_minimax_regret_lower_bound {S A m H : ℕ} [NeZero A]
    (hA : 2 ≤ A) (hm : A ≤ m) (pol : Fin S → Policy A) :
    let K : ℕ := S * m
    ∃ ν : Fin S → Fin A → ℝ,
      (∀ s a, ν s a ∈ Set.Icc (1 / 2 : ℝ) (3 / 4)) ∧
      (1 / (16 * Real.sqrt 2)) * (H : ℝ) *
          Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) ≤
        ∑ s : Fin S, ((m : ℝ) * (H : ℝ) * (univ.sup' univ_nonempty (ν s)) -
          episodicMDPValue A H (pol s) (ν s) m) := by
  intro K
  obtain ⟨ν, hν_mem, hreg⟩ := mdp_contextual_minimax_regret_lower_bound hA hm pol
  refine ⟨ν, hν_mem, ?_⟩
  have hsqrt_eq : Real.sqrt ((S : ℝ) * (A : ℝ) * (K : ℝ)) =
      Real.sqrt ((S : ℝ) * (A : ℝ) * ((S : ℝ) * (m : ℝ))) := by
    simp only [K, Nat.cast_mul]
  have hrhs_eq : ∑ s : Fin S, ((m : ℝ) * (H : ℝ) * (univ.sup' univ_nonempty (ν s)) -
        episodicMDPValue A H (pol s) (ν s) m) =
      (H : ℝ) * ∑ s : Fin S, expectedRegret A (pol s) (ν s) m := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [episodicMDPValue_eq]
    unfold expectedRegret
    dsimp only
    have hsum_p := sum_expectedPulls_eq (pol s) (ν s) m
    have hsub : ∑ a : Fin A, (univ.sup' univ_nonempty (ν s) - ν s a) *
        expectedPulls A (pol s) (ν s) a m =
        (m : ℝ) * univ.sup' univ_nonempty (ν s) -
          ∑ a : Fin A, expectedPulls A (pol s) (ν s) a m * ν s a := by
      simp_rw [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hsum_p]
      congr 1
      · ring
      · exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hsub]; ring
  rw [hsqrt_eq, hrhs_eq]
  have hmul := mul_le_mul_of_nonneg_left hreg (Nat.cast_nonneg H)
  linarith

/-- **Discounted MDP PAC sample complexity lower bound (`15.29`, [lattimore2020]).**
Consider two discounted Bernoulli reward MDPs with discount `γ ∈ [0, 1)` and mean per-step reward
`1/2` vs `1/2 + Δ` where `Δ = (1 - γ) * ε ∈ (0, 1/4]` (so their discounted values differ by
exactly `ε = Δ / (1 - γ)`). Using `N` i.i.d. Bernoulli reward observations, any algorithm
distinguishing the two MDPs with failure probability at most `δ ∈ (0, 1/4)` satisfies:
`N ≥ log (1 / (4 * δ)) / (4 * (1 - γ) ^ 2 * ε ^ 2)`.
This differs from [lattimore2020] by proving the exact explicit constant `1 / 4` directly from
`bernoulliKL_half_le` and `rl_kl_divergence_lower_bound_le_cam`. -/
@[main_result, cite lattimore2020 "Chapter 38, discounted RL sample complexity lower bound"
  (relation := adapted)]
theorem mdp_discounted_pac_sample_complexity_lower_bound
    {α : Type*} [Fintype α] [DecidableEq α]
    {p q : α → ℝ} (hp : ∀ x, 0 ≤ p x) (hp_sum : ∑ x, p x = 1)
    (hq : ∀ x, 0 < q x) (hq_sum : ∑ x, q x = 1)
    (E : Finset α) {N : ℕ} {γ ε δ : ℝ}
    (hγ1 : γ < 1) (hε0 : 0 < ε) (hΔ : (1 - γ) * ε ≤ 1 / 4)
    (hkl_prod : discreteKL p q ≤ (N : ℝ) * bernoulliKL (1 / 2) (1 / 2 + (1 - γ) * ε))
    (herr_p : ∑ x ∈ Eᶜ, p x ≤ δ) (herr_q : ∑ x ∈ E, q x ≤ δ) :
    Real.log (1 / (4 * δ)) / (4 * (1 - γ) ^ 2 * ε ^ 2) ≤ (N : ℝ) := by
  have hΔ0 : 0 ≤ (1 - γ) * ε := mul_nonneg (sub_nonneg.mpr hγ1.le) hε0.le
  have hkl_step := bernoulliKL_half_le hΔ0 hΔ
  have hkl : discreteKL p q ≤ (N : ℝ) * (4 * (1 - γ) ^ 2) * ε ^ 2 := by
    calc discreteKL p q
        ≤ (N : ℝ) * bernoulliKL (1 / 2) (1 / 2 + (1 - γ) * ε) := hkl_prod
      _ ≤ (N : ℝ) * (4 * ((1 - γ) * ε) ^ 2) :=
          mul_le_mul_of_nonneg_left hkl_step (Nat.cast_nonneg N)
      _ = (N : ℝ) * (4 * (1 - γ) ^ 2) * ε ^ 2 := by ring
  have hc : 0 < 4 * (1 - γ) ^ 2 := by
    have : 0 < 1 - γ := sub_pos.mpr hγ1
    positivity
  exact rl_kl_divergence_lower_bound_le_cam hp hp_sum hq hq_sum E hc hε0 hkl herr_p herr_q

end OptimizationDynamics.RLLowerBound
