/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import OptimizationDynamics.Foundations.Probability.Moments.HoeffdingRange
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Optimism-based exploration and `PAC-MDP` guarantees (`15.26`, `15.27`)

Formalizes bonus-based optimistic value iteration, the discounted Simulation Lemma, the
Strehl–Li–Littman known-state-action dichotomy, and the pigeonhole `PAC-MDP` sample complexity
bound `[azar2017]`, `[jaksch2010]`, `[strehl2009]`:

* `optimistic_vi_upper_bound`: exact backward-induction optimism `V*_h ≤ V̄_h` and `Q*_h ≤ Q̄_h`
  whenever empirical Bellman error is dominated by the exploration bonus `b_h(s, a)`.
* `optimistic_vi_regret_decomposition`: exact episodic telescoping regret bound in terms of
  exploration bonuses and martingale differences.
* `optimistic_vi_hoeffding_bonus`: exact confidence bonus `H √(log(2/δ) / (2 n))` derived from
  `hoeffding_twoSided` on arbitrary probability spaces `(Ω, μ)`.
* `pac_mdp_simulation_lemma`: exact discounted Simulation Lemma
  `|V^π_1(s) - V^π_2(s)| ≤ (ε_r + γ V_max ε_P) / (1 - γ)`.
* `pac_mdp_escape_or_accurate`: exact Strehl–Li–Littman known-vs-escape suboptimality bound.
* `pac_mdp_sample_complexity_bound`: exact pigeonhole `PAC-MDP` bound on the number of
  `ε`-suboptimal steps.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics.RL

/-! ### Part 1: Optimism-based exploration (`15.26`) -/

/-- **Optimistic value iteration upper-bound principle (`15.26`, [azar2017]).**
On any state-action spaces `(S, A)` and finite horizon `H`, suppose `P, Phat` are monotone
transition expectation operators with `Phat h (fun _ ↦ (H - h : ℝ)) s a ≤ H - h`,
`r h s a ∈ [0, 1]`,
and the exploration bonus `b h s a ≥ 0` upper-bounds the Bellman error of `V*`:
`|(Phat h (Vstar (h + 1)) s a) - (P h (Vstar (h + 1)) s a)| ≤ b h s a`.
Then the clipped optimistic backup `Qbar h s a = min (H - h) (r h s a + Phat h (Vbar (h+1)) s a +
b h s a)` with `Vbar h s = max_a Qbar h s a` (`Vbar H = 0`) satisfies exact optimism:
`∀ h ≤ H, ∀ s, Vstar h s ≤ Vbar h s`.
This differs from [azar2017] by proving backward-induction optimism for arbitrary state-action
spaces `(S, A)` and arbitrary monotone transition operators `P, Phat`. -/
@[main_result, cite azar2017 "Lemma 1, optimism of UCB-VI value estimates"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := lastIterate)
    (rate := "exact pointwise optimism V*_h ≤ V̄_h")]
theorem optimistic_vi_upper_bound {S A : Type*} {H : ℕ}
    (r b : ℕ → S → A → ℝ)
    (P Phat : ℕ → (S → ℝ) → S → A → ℝ)
    (Vstar Vbar : ℕ → S → ℝ) (Qbar : ℕ → S → A → ℝ)
    (hPhat_mono : ∀ h < H, ∀ u v : S → ℝ, (∀ s, u s ≤ v s) → ∀ s a, Phat h u s a ≤ Phat h v s a)
    (hVstar_H : ∀ s, Vstar H s = 0) (hVbar_H : ∀ s, Vbar H s = 0)
    (hVstar_cap : ∀ h < H, ∀ s, Vstar h s ≤ (H - h : ℝ))
    (hVstar_opt : ∀ h < H, ∀ s,
      ∃ a, Vstar h s ≤ r h s a + P h (Vstar (h + 1)) s a)
    (hQbar_def : ∀ h < H, ∀ s a,
      Qbar h s a = min (H - h : ℝ) (r h s a + Phat h (Vbar (h + 1)) s a + b h s a))
    (hVbar_max : ∀ h < H, ∀ s a, Qbar h s a ≤ Vbar h s)
    (hconf : ∀ h < H, ∀ s a,
      P h (Vstar (h + 1)) s a - Phat h (Vstar (h + 1)) s a ≤ b h s a) :
    ∀ h ≤ H, ∀ s, Vstar h s ≤ Vbar h s := by
  intro h hh
  have hback : ∀ d ≤ H, ∀ s, Vstar (H - d) s ≤ Vbar (H - d) s := fun d ↦ by
    induction d with
    | zero =>
      intro _ s; simp only [Nat.sub_zero, hVstar_H s, hVbar_H s]; exact le_rfl
    | succ d ih =>
      intro hd s
      have hlt : H - (d + 1) < H := by omega
      have hsucc : H - (d + 1) + 1 = H - d := by omega
      obtain ⟨a, ha⟩ := hVstar_opt (H - (d + 1)) hlt s
      have hmono := hPhat_mono (H - (d + 1)) hlt (Vstar (H - d)) (Vbar (H - d))
        (ih (by omega)) s a
      have hc := hconf (H - (d + 1)) hlt s a
      have hq : Vstar (H - (d + 1)) s ≤ Qbar (H - (d + 1)) s a := by
        rw [hQbar_def (H - (d + 1)) hlt s a]
        refine le_min (hVstar_cap (H - (d + 1)) hlt s) ?_
        rw [hsucc] at ha hc ⊢
        linarith
      exact hq.trans (hVbar_max (H - (d + 1)) hlt s a)
  have heq : H - (H - h) = h := by omega
  simpa only [heq] using hback (H - h) (Nat.sub_le H h)

/-- **Optimistic value iteration episodic regret decomposition (`15.26`, [azar2017]).**
For any sequence of `K` episodes of horizon `H`, if optimism holds (`Vstar s_{k,0} ≤ Vbar k 0
s_{k,0}`), terminal gaps vanish (`Vbar k H = Vpi k H = 0`), and at every step `(k, h)` the
optimistic backup obeys
`Vbar k h s_{k,h} - Vpi k h s_{k,h} ≤ 2 * b k h + (Vbar k (h+1) s_{k,h+1} - Vpi k (h+1) s_{k,h+1})
+ ξ k h`,
then the cumulative episodic regret telescopes exactly into the bonus sum plus martingale noise:
`∑_{k < K} (Vstar (s_{k,0}) - Vpi k 0 (s_{k,0})) ≤ ∑_{k < K} ∑_{h < H} (2 * b k h + ξ k h)`.
This differs from [azar2017] by proving the exact algebraic telescoping inequality for arbitrary
episode sequences and martingale difference terms. -/
@[main_result, cite azar2017 "Section 4, optimistic regret telescoping decomposition"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := regret)
    (rate := "∑ (2 b_{k,h} + ξ_{k,h}) telescoping regret")]
theorem optimistic_vi_regret_decomposition {S : Type*} {K H : ℕ}
    (Vstar : S → ℝ) (Vbar Vpi : ℕ → ℕ → S → ℝ) (s : ℕ → ℕ → S)
    (b ξ : ℕ → ℕ → ℝ)
    (hopt : ∀ k < K, Vstar (s k 0) ≤ Vbar k 0 (s k 0))
    (hterm : ∀ k < K, Vbar k H (s k H) - Vpi k H (s k H) ≤ 0)
    (hstep : ∀ k < K, ∀ h < H,
      Vbar k h (s k h) - Vpi k h (s k h) ≤
        2 * b k h + (Vbar k (h + 1) (s k (h + 1)) - Vpi k (h + 1) (s k (h + 1))) + ξ k h) :
    ∑ k ∈ range K, (Vstar (s k 0) - Vpi k 0 (s k 0)) ≤
      ∑ k ∈ range K, ∑ h ∈ range H, (2 * b k h + ξ k h) := by
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hkK : k < K := Finset.mem_range.mp hk
  have htel : Vbar k 0 (s k 0) - Vpi k 0 (s k 0) ≤
      ∑ h ∈ range H, (2 * b k h + ξ k h) := by
    have haux : ∀ d ≤ H,
        Vbar k (H - d) (s k (H - d)) - Vpi k (H - d) (s k (H - d)) ≤
          ∑ h ∈ Finset.Ico (H - d) H, (2 * b k h + ξ k h) := fun d ↦ by
      induction d with
      | zero =>
        intro _; simp only [Nat.sub_zero, Finset.Ico_self, Finset.sum_empty]; exact hterm k hkK
      | succ d ih =>
        intro hd
        have hlt : H - (d + 1) < H := by omega
        have hsucc : H - (d + 1) + 1 = H - d := by omega
        have hs := hstep k hkK (H - (d + 1)) hlt
        rw [hsucc] at hs
        have hsplit : ∑ h ∈ Finset.Ico (H - (d + 1)) H, (2 * b k h + ξ k h) =
            (2 * b k (H - (d + 1)) + ξ k (H - (d + 1))) +
              ∑ h ∈ Finset.Ico (H - d) H, (2 * b k h + ξ k h) := by
          rw [Finset.sum_eq_sum_Ico_succ_bot hlt, hsucc]
        rw [hsplit]
        linarith [ih (by omega)]
    simpa only [Nat.sub_self, Nat.Ico_zero_eq_range] using haux H le_rfl
  linarith [hopt k hkK]

/-- **Hoeffding exploration confidence bonus (`15.26`, [azar2017], [hoeffding1963]).**
For `n ≥ 1` independent next-state value observations `X : Fin n → Ω → ℝ` lying in `[0, H]` almost
surely (`H > 0`) with common expectation `μ₀`, setting the confidence bonus
`b = H * √(log (2 / δ) / (2 * n))` (`δ ∈ (0, 1]`) ensures:
`μ.real {ω | b ≤ |n⁻¹ ∑ i, X i ω - μ₀|} ≤ δ`.
This differs from [azar2017] by proving the exact finite-sample bonus validity via
`hoeffding_twoSided` on arbitrary probability spaces `(Ω, μ)`. -/
@[main_result, cite azar2017 "Section 3, Hoeffding exploration bonus"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := highProbability)
    (rate := "H √(log(2/δ) / (2 n)) confidence width")]
theorem optimistic_vi_hoeffding_bonus {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {n : ℕ} (hn : 0 < n)
    {X : Fin n → Ω → ℝ} (hind : iIndepFun X μ)
    (hX_meas : ∀ i, AEMeasurable (X i) μ)
    {H μ₀ δ : ℝ} (hH : 0 < H) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hbd : ∀ i, ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc 0 H)
    (hmean : ∀ i, ∫ ω, X i ω ∂μ = μ₀) :
    let b : ℝ := H * Real.sqrt (Real.log (2 / δ) / (2 * (n : ℝ)))
    μ.real {ω | b ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - μ₀|} ≤ δ := by
  intro b
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog_nn : 0 ≤ Real.log (2 / δ) :=
    Real.log_nonneg (by rw [le_div_iff₀ hδ0]; linarith)
  have hb_nn : 0 ≤ b := mul_nonneg hH.le (Real.sqrt_nonneg _)
  have hhoeff := hoeffding_twoSided hind (s := Finset.univ) (fun i _ ↦ hX_meas i)
    (a := fun _ ↦ 0) (b := fun _ ↦ H) (fun i _ ↦ hbd i) (mul_nonneg hn_pos.le hb_nn)
  have hset : {ω | b ≤ |(n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - μ₀|} =
      {ω | (n : ℝ) * b ≤ |∑ i : Fin n, (X i ω - ∫ x, X i x ∂μ)|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, hmean, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have heq : (n : ℝ) * ((n : ℝ)⁻¹ * (∑ i : Fin n, X i ω) - μ₀) =
        (∑ i : Fin n, X i ω) - (n : ℝ) * μ₀ := by field_simp [hn_pos.ne']
    rw [← heq, abs_mul, abs_of_pos hn_pos]
    exact ⟨fun hle ↦ mul_le_mul_of_nonneg_left hle hn_pos.le,
      fun hle ↦ le_of_mul_le_mul_left hle hn_pos⟩
  rw [hset]
  refine hhoeff.trans_eq ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_zero]
  have hb2 : b ^ 2 = H ^ 2 * (Real.log (2 / δ) / (2 * (n : ℝ))) := by
    dsimp only [b]; rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
  have hexp : -2 * ((n : ℝ) * b) ^ 2 / ((n : ℝ) * H ^ 2) = -Real.log (2 / δ) := by
    rw [mul_pow, hb2]
    field_simp [hn_pos.ne', hH.ne']
  rw [hexp, Real.exp_neg, Real.exp_log (by positivity)]
  field_simp [hδ0.ne']

/-! ### Part 2: `PAC-MDP` guarantees (`15.27`) -/

/-- **Discounted MDP Simulation Lemma (`15.27`, [strehl2009]).**
For any finite state space `S`, discount `γ ∈ [0, 1)`, value cap `Vmax ≥ 0`, and any two policy
value functions `V₁, V₂ : S → ℝ` satisfying the Bellman equations of two MDPs `(r₁, P₁)` and
`(r₂, P₂)` with `∀ s, |r₁ s - r₂ s| ≤ εr`, `∀ s, ∑ s', |P₁ s s' - P₂ s s'| ≤ εP`,
`∀ s s', 0 ≤ P₁ s s'`, `∀ s, ∑ s', P₁ s s' = 1`, and `∀ s, |V₂ s| ≤ Vmax`, we have the exact
sup-norm simulation bound:
`∀ s, |V₁ s - V₂ s| ≤ (εr + γ * Vmax * εP) / (1 - γ)`.
This differs from [strehl2009] by proving the exact sharp `(εr + γ Vmax εP) / (1 - γ)` bound for
arbitrary finite state spaces `S`. -/
@[main_result, cite strehl2009 "Lemma 1, discounted MDP simulation lemma"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := policyEvaluation) (mode := lastIterate)
    (rate := "(ε_r + γ V_max ε_P) / (1 - γ)")]
theorem pac_mdp_simulation_lemma {S : Type*} [Fintype S] [Nonempty S]
    (r₁ r₂ : S → ℝ) (P₁ P₂ : S → S → ℝ) (V₁ V₂ : S → ℝ)
    {γ εr εP Vmax : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hP1_nn : ∀ s s', 0 ≤ P₁ s s') (hP1_row : ∀ s, ∑ s', P₁ s s' = 1)
    (hV1 : ∀ s, V₁ s = r₁ s + γ * ∑ s', P₁ s s' * V₁ s')
    (hV2 : ∀ s, V₂ s = r₂ s + γ * ∑ s', P₂ s s' * V₂ s')
    (hr : ∀ s, |r₁ s - r₂ s| ≤ εr)
    (hP : ∀ s, ∑ s', |P₁ s s' - P₂ s s'| ≤ εP)
    (hV2_bd : ∀ s, |V₂ s| ≤ Vmax) :
    ∀ s, |V₁ s - V₂ s| ≤ (εr + γ * Vmax * εP) / (1 - γ) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ1
  obtain ⟨s₀, _, hs₀⟩ := Finset.exists_max_image Finset.univ (fun s ↦ |V₁ s - V₂ s|)
    Finset.univ_nonempty
  set M : ℝ := |V₁ s₀ - V₂ s₀|
  have hdiff : V₁ s₀ - V₂ s₀ = (r₁ s₀ - r₂ s₀) +
      γ * (∑ s', P₁ s₀ s' * (V₁ s' - V₂ s')) +
      γ * (∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s') := by
    rw [hV1 s₀, hV2 s₀]
    have h1 : ∑ s', P₁ s₀ s' * (V₁ s' - V₂ s') =
        (∑ s', P₁ s₀ s' * V₁ s') - ∑ s', P₁ s₀ s' * V₂ s' := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
    have h2 : ∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s' =
        (∑ s', P₁ s₀ s' * V₂ s') - ∑ s', P₂ s₀ s' * V₂ s' := by
      simp_rw [sub_mul, Finset.sum_sub_distrib]
    rw [h1, h2]; ring
  have ht1 : |∑ s', P₁ s₀ s' * (V₁ s' - V₂ s')| ≤ M := by
    calc |∑ s', P₁ s₀ s' * (V₁ s' - V₂ s')|
        ≤ ∑ s', |P₁ s₀ s' * (V₁ s' - V₂ s')| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', P₁ s₀ s' * |V₁ s' - V₂ s'| :=
          Finset.sum_congr rfl fun s' _ ↦ by rw [abs_mul, abs_of_nonneg (hP1_nn s₀ s')]
      _ ≤ ∑ s', P₁ s₀ s' * M :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hs₀ s' (Finset.mem_univ s'))
            (hP1_nn s₀ s')
      _ = M := by rw [← Finset.sum_mul, hP1_row s₀, one_mul]
  have ht2 : |∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s'| ≤ Vmax * εP := by
    calc |∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s'|
        ≤ ∑ s', |(P₁ s₀ s' - P₂ s₀ s') * V₂ s'| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', |P₁ s₀ s' - P₂ s₀ s'| * |V₂ s'| :=
          Finset.sum_congr rfl fun s' _ ↦ abs_mul _ _
      _ ≤ ∑ s', |P₁ s₀ s' - P₂ s₀ s'| * Vmax :=
          Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV2_bd s') (abs_nonneg _)
      _ = Vmax * ∑ s', |P₁ s₀ s' - P₂ s₀ s'| := by rw [← Finset.sum_mul, mul_comm]
      _ ≤ Vmax * εP :=
          mul_le_mul_of_nonneg_left (hP s₀) ((abs_nonneg _).trans (hV2_bd s₀))
  have hM_ineq : M ≤ εr + γ * M + γ * (Vmax * εP) := by
    calc M = |(r₁ s₀ - r₂ s₀) + γ * (∑ s', P₁ s₀ s' * (V₁ s' - V₂ s')) +
              γ * (∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s')| := by rw [← hdiff]
      _ ≤ |(r₁ s₀ - r₂ s₀) + γ * (∑ s', P₁ s₀ s' * (V₁ s' - V₂ s'))| +
            |γ * (∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s')| := abs_add_le _ _
      _ ≤ |r₁ s₀ - r₂ s₀| + |γ * (∑ s', P₁ s₀ s' * (V₁ s' - V₂ s'))| +
            |γ * (∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s')| :=
          add_le_add (abs_add_le _ _) le_rfl
      _ = |r₁ s₀ - r₂ s₀| + γ * |∑ s', P₁ s₀ s' * (V₁ s' - V₂ s')| +
            γ * |∑ s', (P₁ s₀ s' - P₂ s₀ s') * V₂ s'| := by
          simp only [abs_mul, abs_of_nonneg hγ0]
      _ ≤ εr + γ * M + γ * (Vmax * εP) := by
          linarith [hr s₀, mul_le_mul_of_nonneg_left ht1 hγ0, mul_le_mul_of_nonneg_left ht2 hγ0]
  have hM_le : M ≤ (εr + γ * Vmax * εP) / (1 - γ) := by
    rw [le_div_iff₀ h1γ]; linarith
  exact fun s ↦ (hs₀ s (Finset.mem_univ s)).trans hM_le

/-- **Known-state-action dichotomy for `PAC-MDP` (`15.27`, [strehl2009]).**
On any finite state space `S`, let `Vstar` be the optimal value of the true MDP, `Vhat` an
optimistic empirical value (`Vstar ≤ Vhat`), `VK` the value of policy `π` in the known-set
auxiliary MDP `(rK, PK)` agreeing with `(rhat, Phat)` within `(εr, εP)` on all states, and `Vpi`
the value of `π` in the true MDP differing from `(rK, PK)` only on the escape set `Kᶜ` where the
discounted escape probability is `pEsc`. Composing `pac_mdp_simulation_lemma` with the escape
bound yields:
1. `Vstar s - Vpi s ≤ (εr + γ * Vmax * εP) / (1 - γ) + Vmax * pEsc`.
2. Whenever `ε < Vstar s - Vpi s` and `(εr + γ * Vmax * εP) / (1 - γ) ≤ ε / 2`, the policy must
   escape the known set with probability at least `ε / (2 * Vmax) ≤ pEsc`.
This differs from [strehl2009] by deriving the dichotomy directly from `pac_mdp_simulation_lemma`
on arbitrary finite state spaces `S`. -/
@[main_result, cite strehl2009 "Theorem 1, known-set escape dichotomy (R-max / PAC-MDP)"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := inExpectation)
    (rate := "p_esc ≥ ε / (2 V_max) whenever suboptimal")]
theorem pac_mdp_escape_or_accurate {S : Type*} [Fintype S] [Nonempty S]
    (rhat rK : S → ℝ) (Phat PK : S → S → ℝ) (Vstar Vhat VK Vpi : S → ℝ)
    {γ εr εP ε Vmax pEsc : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hVmax : 0 < Vmax)
    (hPhat_nn : ∀ s s', 0 ≤ Phat s s') (hPhat_row : ∀ s, ∑ s', Phat s s' = 1)
    (hVhat_eq : ∀ s, Vhat s = rhat s + γ * ∑ s', Phat s s' * Vhat s')
    (hVK_eq : ∀ s, VK s = rK s + γ * ∑ s', PK s s' * VK s')
    (hr : ∀ s, |rhat s - rK s| ≤ εr)
    (hP : ∀ s, ∑ s', |Phat s s' - PK s s'| ≤ εP)
    (hVK_bd : ∀ s, |VK s| ≤ Vmax)
    (hopt : ∀ s, Vstar s ≤ Vhat s)
    {s : S} (hesc : VK s - Vpi s ≤ Vmax * pEsc) :
    (Vstar s - Vpi s ≤ (εr + γ * Vmax * εP) / (1 - γ) + Vmax * pEsc) ∧
    (ε < Vstar s - Vpi s → (εr + γ * Vmax * εP) / (1 - γ) ≤ ε / 2 →
      ε / (2 * Vmax) ≤ pEsc) := by
  have hsim := pac_mdp_simulation_lemma rhat rK Phat PK Vhat VK hγ0 hγ1 hPhat_nn hPhat_row
    hVhat_eq hVK_eq hr hP hVK_bd s
  have hhat_le : Vhat s - VK s ≤ (εr + γ * Vmax * εP) / (1 - γ) := (abs_le.mp hsim).2
  have h1 : Vstar s - Vpi s ≤ (εr + γ * Vmax * εP) / (1 - γ) + Vmax * pEsc := by
    linarith [hopt s]
  refine ⟨h1, fun hsub hεK ↦ ?_⟩
  rw [div_le_iff₀ (by positivity)]
  linarith

open scoped Classical in
/-- **Pigeonhole `PAC-MDP` sample complexity bound (`15.27`, [strehl2009]).**
On any finite state-action product `S × A` and any probability space `(Ω, μ)`, suppose each
unknown state-action pair `(s, a)` can be visited at most `m` times almost surely
(`∑ t < T, 1_{visit t ω = sa ∧ sa ∈ unknown t ω} ≤ m` `μ`-a.e.), and whenever the policy is
`ε`-suboptimal at time `t` its probability of visiting an unknown pair is at least `pMin > 0`
(`μ.real (bad t) ≤ μ.real (esc t) / pMin` with `esc t ⊆ {ω | visit t ω ∈ unknown t ω}`).
Then the total expected number of `ε`-suboptimal steps over **any** horizon `T : ℕ` satisfies the
horizon-independent bound:
`∑ t < T, μ.real (bad t) ≤ (|S| * |A| * m) / pMin`.
This differs from [strehl2009] by proving both the escape-partition expectation identity and the
a.e.-visit-cap pigeonhole bound directly from first principles on arbitrary probability spaces. -/
@[main_result, cite strehl2009 "Theorem 2, PAC-MDP sample complexity bound"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := valueIteration) (mode := inExpectation)
    (rate := "|S| |A| m / p_min total suboptimal steps")]
theorem pac_mdp_sample_complexity_bound {Ω S A : Type*}
    [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] [Fintype S] [Fintype A]
    (T m : ℕ) {pMin : ℝ} (hpMin : 0 < pMin)
    (bad : ℕ → Set Ω) (esc : ℕ → Set Ω)
    (visit : ℕ → Ω → S × A) (unknown : ℕ → Ω → Set (S × A))
    (hbad_le : ∀ t < T, μ.real (bad t) ≤ μ.real (esc t) / pMin)
    (hesc_sub : ∀ t < T, esc t ⊆ {ω | visit t ω ∈ unknown t ω})
    (hcell_meas : ∀ t < T, ∀ sa : S × A,
      MeasurableSet {ω | visit t ω = sa ∧ sa ∈ unknown t ω})
    (hcap : ∀ sa : S × A, ∀ᵐ ω ∂μ,
      (∑ t ∈ range T, if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ≤ (m : ℝ)) :
    ∑ t ∈ range T, μ.real (bad t) ≤ ((Fintype.card S * Fintype.card A * m : ℕ) : ℝ) / pMin := by
  have hind_int : ∀ t < T, ∀ sa : S × A,
      Integrable (fun ω ↦ if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) μ :=
    fun t ht sa ↦ by
      have heq : (fun ω ↦ if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) =
          Set.indicator {ω | visit t ω = sa ∧ sa ∈ unknown t ω} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [heq]
      exact (integrable_const (1 : ℝ)).indicator (hcell_meas t ht sa)
  have hsum_esc : ∑ t ∈ range T, μ.real (esc t) ≤
      ∑ sa : S × A, ∫ ω, (∑ t ∈ range T,
        if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ := by
    have hstep : ∀ t ∈ range T, μ.real (esc t) ≤
        ∑ sa : S × A, ∫ ω, (if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ := by
      intro t ht
      have htT : t < T := Finset.mem_range.mp ht
      have hsub_union : esc t ⊆ ⋃ sa ∈ (Finset.univ : Finset (S × A)),
          {ω | visit t ω = sa ∧ sa ∈ unknown t ω} := fun ω hω ↦
        Set.mem_iUnion₂.mpr ⟨visit t ω, Finset.mem_univ _, rfl, hesc_sub t htT hω⟩
      have h1 : μ.real (esc t) ≤
          ∑ sa : S × A, μ.real {ω | visit t ω = sa ∧ sa ∈ unknown t ω} :=
        (measureReal_mono hsub_union (measure_ne_top μ _)).trans
          (measureReal_biUnion_finset_le _ _)
      refine h1.trans_eq (Finset.sum_congr rfl fun sa _ ↦ ?_)
      have heq : (fun ω ↦ if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) =
          Set.indicator {ω | visit t ω = sa ∧ sa ∈ unknown t ω} (fun _ ↦ (1 : ℝ)) := by
        ext ω; simp [Set.indicator]
      rw [heq]
      exact (integral_indicator_one (hcell_meas t htT sa)).symm
    calc ∑ t ∈ range T, μ.real (esc t)
        ≤ ∑ t ∈ range T, ∑ sa : S × A,
            ∫ ω, (if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ :=
          Finset.sum_le_sum hstep
      _ = ∑ sa : S × A, ∑ t ∈ range T,
            ∫ ω, (if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ := Finset.sum_comm
      _ = ∑ sa : S × A, ∫ ω, (∑ t ∈ range T,
            if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ :=
          Finset.sum_congr rfl fun sa _ ↦
            (integral_finsetSum (range T) fun t ht ↦ hind_int t (Finset.mem_range.mp ht) sa).symm
  have hpigeon : ∀ sa : S × A,
      ∫ ω, (∑ t ∈ range T,
        if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ ≤ (m : ℝ) := fun sa ↦ by
    have hint_sum : Integrable (fun ω ↦ ∑ t ∈ range T,
        if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) μ :=
      integrable_finsetSum (range T) fun t ht ↦ hind_int t (Finset.mem_range.mp ht) sa
    calc ∫ ω, (∑ t ∈ range T,
            if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ
        ≤ ∫ _ω, (m : ℝ) ∂μ := integral_mono_ae hint_sum (integrable_const (m : ℝ)) (hcap sa)
      _ = (m : ℝ) := by simp
  calc ∑ t ∈ range T, μ.real (bad t)
      ≤ ∑ t ∈ range T, μ.real (esc t) / pMin :=
        Finset.sum_le_sum fun t ht ↦ hbad_le t (Finset.mem_range.mp ht)
    _ = (∑ t ∈ range T, μ.real (esc t)) / pMin := (Finset.sum_div _ _ _).symm
    _ ≤ (∑ sa : S × A, ∫ ω, (∑ t ∈ range T,
          if visit t ω = sa ∧ sa ∈ unknown t ω then (1 : ℝ) else 0) ∂μ) / pMin :=
        div_le_div_of_nonneg_right hsum_esc hpMin.le
    _ ≤ (∑ _sa : S × A, (m : ℝ)) / pMin :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun sa _ ↦ hpigeon sa) hpMin.le
    _ = ((Fintype.card S * Fintype.card A * m : ℕ) : ℝ) / pMin := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, nsmul_eq_mul]
        push_cast; ring

end OptimizationDynamics.RL
