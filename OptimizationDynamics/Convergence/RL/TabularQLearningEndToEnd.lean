/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.RL.QLearningSARSA
public import OptimizationDynamics.Convergence.RL.FiniteTimeQLearning
public import OptimizationDynamics.Probability.StateActionProcess
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# End-to-End Sample-Based Tabular Q-Learning (`15.09`, `15.12`)

Closes two concrete hypothesis gaps in `QLearningSARSA.lean` and `FiniteTimeQLearning.lean`:

1. **Sample-based asynchronous Q-learning (`q_learning_sample_async_almost_sure_convergence`):**
   Eliminates the pre-centered martingale-difference noise `ξ`, `hmean`, and `hvar` hypotheses
   from `q_learning_asynchronous_almost_sure_convergence`. Starting directly from the literal
   tabular sample update
   `Q_{n+1}(s, a) = (1 - α_n(s, a)) Q_n(s, a) + α_n(s, a) (r(s, a) + γ max Q_n(S'_n(s, a), ·))`
   with bounded rewards `|r(s, a)| ≤ R_max`, `ℱ`-adapted step sizes `α_n(s, a) ∈ [0, 1]`, and
   conditional transition probabilities `μ[1_{S'_n(s,a) = s'} | ℱ_n] = P(s, a, s')`, we:
   - prove unconditional uniform boundedness `|Q_n(s, a)| ≤ max M₀ (R_max / (1 - γ))` by induction;
   - derive `MemLp (ξ n p) 2 μ`, `μ[ξ n p | ℱ n] =ᵐ[μ] 0`, and
     `μ[ξ n p ^ 2 | ℱ n] ≤ᵐ[μ] (2 γ M_Q)^2`;
   - conclude `Q_n → Q*` almost surely via `q_learning_asynchronous_almost_sure_convergence`.
   We also prove `condExp_nextState_indicator_stateActionTrajectoryMeasure`, discharging the
   conditional transition probability hypothesis directly from Ionescu–Tulcea trajectories
   (`ControlledMarkovProcess.stateActionTrajectoryMeasure`).

2. **Recursion-free synchronous finite-time bounds (`q_learning_sync_end_to_end_const_step_rate`,
   `q_learning_sync_end_to_end_diminishing_rate`):**
   Eliminates the unproved `hrec` Lyapunov-recursion hypothesis from
   `q_learning_sync_constant_step_bound` and `q_learning_sync_diminishing_step_rate` by chaining
   `q_learning_pnorm_expectation_recursion` across `t : ℕ` under an explicit step-size condition.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Preorder Topology
open OptimizationDynamics.RL.QLearningSARSA

namespace OptimizationDynamics.RL.TabularQLearningEndToEnd

section Helpers

private lemma abs_maxQ_le {S A : Type*} [Fintype A] [Nonempty A]
    (Q : S → A → ℝ) (s' : S) {M : ℝ} (hM : ∀ a', |Q s' a'| ≤ M) :
    |maxQ Q s'| ≤ M := by
  refine abs_le.mpr ⟨?_, ?_⟩
  · obtain ⟨a₀⟩ := ‹Nonempty A›
    have h1 : -M ≤ Q s' a₀ := (abs_le.mp (hM a₀)).1
    exact h1.trans (Finset.le_sup' (fun b ↦ Q s' b) (mem_univ a₀))
  · exact Finset.sup'_le _ _ fun a' _ ↦ (abs_le.mp (hM a')).2

private lemma stronglyMeasurable_maxQ {S A Ω : Type*} [Fintype A] [Nonempty A]
    {m : MeasurableSpace Ω} (Q : Ω → S × A → ℝ) (s' : S)
    (hQm : ∀ a' : A, StronglyMeasurable[m] fun ω ↦ Q ω (s', a')) :
    StronglyMeasurable[m] fun ω ↦ maxQ (Function.curry (Q ω)) s' := by
  classical
  have haux : ∀ (t : Finset A) (ht : t.Nonempty),
      StronglyMeasurable[m] fun ω ↦ t.sup' ht (fun a' ↦ Q ω (s', a')) := by
    intro t
    induction t using Finset.induction_on with
    | empty => intro ht; exact absurd ht Finset.not_nonempty_empty
    | @insert a s ha ih =>
      intro ht
      by_cases hs : s.Nonempty
      · have heq : (fun ω ↦ (insert a s).sup' ht (fun a' ↦ Q ω (s', a'))) =
            fun ω ↦ max (Q ω (s', a)) (s.sup' hs (fun a' ↦ Q ω (s', a'))) := by
          ext ω; exact Finset.sup'_insert hs _
        rw [heq]
        exact (hQm a).sup (ih hs)
      · have hse : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp hs
        subst hse
        have heq : (fun ω ↦ (insert a (∅ : Finset A)).sup' ht (fun a' ↦ Q ω (s', a'))) =
            fun ω ↦ Q ω (s', a) := by
          ext ω; exact Finset.sup'_singleton _
        rw [heq]
        exact hQm a
  exact haux Finset.univ Finset.univ_nonempty

@[nolint unusedArguments]
private lemma condExp_sum_ae_eq {Ω ι : Type*} {m m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsFiniteMeasure μ] (s : Finset ι) (f : ι → Ω → ℝ)
    (hint : ∀ i ∈ s, Integrable (f i) μ) :
    μ[fun ω ↦ ∑ i ∈ s, f i ω | m] =ᵐ[μ] fun ω ↦ ∑ i ∈ s, (μ[f i | m]) ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ae_of_all _ fun ω ↦ ?_
    simp only [Finset.sum_empty]
    change μ[(0 : Ω → ℝ) | m] ω = 0
    rw [condExp_zero]
    rfl
  | @insert a t ha ih =>
    have hfa : Integrable (f a) μ := hint a (Finset.mem_insert_self a t)
    have hft : Integrable (fun ω ↦ ∑ i ∈ t, f i ω) μ :=
      integrable_finsetSum t fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    have hadd := condExp_add hfa hft m
    have iht := ih fun i hi ↦ hint i (Finset.mem_insert_of_mem hi)
    filter_upwards [hadd, iht] with ω hω hih
    simp only [Finset.sum_insert ha]
    change μ[f a + fun ω' ↦ ∑ i ∈ t, f i ω' | m] ω = _
    rw [hω, Pi.add_apply, hih]

end Helpers

/-! ### Part 1: Unconditional boundedness and martingale-difference noise for tabular Q-learning -/

/-- **Unconditional uniform boundedness of tabular Q-learning (`15.09`, `[watkins1992]`).**
If rewards satisfy `|r(s, a)| ≤ Rmax`, step sizes satisfy `0 ≤ α_n(s, a) ≤ 1`, and the initial
table satisfies `|Q_0(s, a)| ≤ M0`, then every iterate of the sample-based tabular
Q-learning update remains uniformly bounded by `max M0 (Rmax / (1 - γ))`.

This requires no Borkar–Meyn stability assumption: the convex combination preserves the invariant
interval `[-M_Q, M_Q]`. Adapted; differs from [watkins1992] in formalization scope. -/
@[main_result, cite watkins1992 "Section 3, uniform boundedness of tabular Q-learning iterates"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := lastIterate),
  nolint unusedArguments]
theorem tabular_q_learning_uniform_bound {S A : Type*} [Fintype S] [Fintype A]
    [Nonempty S] [Nonempty A] (M : FiniteDiscountedMDP S A) {Rmax M0 : ℝ}
    (hR : ∀ s a, |M.reward s a| ≤ Rmax) (_hM0 : 0 ≤ M0)
    {α Q : ℕ → S × A → ℝ} {sNext : ℕ → S × A → S}
    (hα0 : ∀ n p, 0 ≤ α n p) (hα1 : ∀ n p, α n p ≤ 1)
    (hQ0 : ∀ p, |Q 0 p| ≤ M0)
    (hupd : ∀ n p, Q (n + 1) p = (1 - α n p) * Q n p +
      α n p * (M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p))) :
    ∀ n p, |Q n p| ≤ max M0 (Rmax / (1 - M.discount)) := by
  set MQ : ℝ := max M0 (Rmax / (1 - M.discount))
  have h1γ : 0 < 1 - M.discount := sub_pos.mpr M.discount_lt_one
  have hkey : Rmax + M.discount * MQ ≤ MQ := by
    have hdiv : Rmax / (1 - M.discount) ≤ MQ := le_max_right _ _
    have hmul := (div_le_iff₀ h1γ).mp hdiv
    linarith
  intro n
  induction n with
  | zero => intro p; exact (hQ0 p).trans (le_max_left _ _)
  | succ n ih =>
    intro p
    rw [hupd n p]
    have h1 : 0 ≤ 1 - α n p := sub_nonneg.mpr (hα1 n p)
    have h2 : 0 ≤ α n p := hα0 n p
    have hmax : |maxQ (Function.curry (Q n)) (sNext n p)| ≤ MQ :=
      abs_maxQ_le (Function.curry (Q n)) (sNext n p) fun a' ↦ ih (sNext n p, a')
    have htarget : |M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p)| ≤
        MQ := by
      calc |M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p)|
          ≤ |M.reward p.1 p.2| + |M.discount * maxQ (Function.curry (Q n)) (sNext n p)| :=
            abs_add_le _ _
        _ = |M.reward p.1 p.2| + M.discount * |maxQ (Function.curry (Q n)) (sNext n p)| := by
            rw [abs_mul, abs_of_nonneg M.discount_nonneg]
        _ ≤ Rmax + M.discount * MQ :=
            add_le_add (hR p.1 p.2) (mul_le_mul_of_nonneg_left hmax M.discount_nonneg)
        _ ≤ MQ := hkey
    calc |(1 - α n p) * Q n p +
            α n p * (M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p))|
        ≤ |(1 - α n p) * Q n p| +
            |α n p * (M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p))| :=
          abs_add_le _ _
      _ = (1 - α n p) * |Q n p| +
            α n p * |M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n)) (sNext n p)| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ (1 - α n p) * MQ + α n p * MQ :=
          add_le_add (mul_le_mul_of_nonneg_left (ih p) h1)
            (mul_le_mul_of_nonneg_left htarget h2)
      _ = MQ := by ring

/-- Exact one-step Bellman optimality sampling noise
`ξ_n(s, a) = γ (max_{a'} Q_n(S'_n(s, a), a') - ∑_{s'} P(s, a, s') max_{a'} Q_n(s', a'))`. -/
noncomputable def qLearningSampleNoise {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : FiniteDiscountedMDP S A) (Q : ℕ → Ω → S × A → ℝ) (sNext : ℕ → Ω → S × A → S)
    (n : ℕ) (ω : Ω) (p : S × A) : ℝ :=
  M.discount * (maxQ (Function.curry (Q n ω)) (sNext n ω p) -
    ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s')

/-- The sample-based Q-learning update equals the Bellman optimality update plus
`qLearningSampleNoise`. -/
@[folklore, nolint taxonomy]
theorem qLearning_sample_eq_bellman_add_noise {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (M : FiniteDiscountedMDP S A) (Q : ℕ → Ω → S × A → ℝ) (sNext : ℕ → Ω → S × A → S)
    (n : ℕ) (ω : Ω) (p : S × A) :
    M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n ω)) (sNext n ω p) =
      bellmanQOpt M (Q n ω) p + qLearningSampleNoise M Q sNext n ω p := by
  dsimp only [bellmanQOpt, qLearningSampleNoise]
  ring

/-- **Derivation of martingale-difference bounds for sample-based tabular Q-learning (`15.09`).**
Given uniformly bounded `ℱ`-adapted iterates `|Q_n(s, a)| ≤ M_Q`, `ℱ (n + 1)`-measurable next
states `S'_n(s, a)`, and conditional transition probabilities
`μ[1_{S'_n(s, a) = s'} | ℱ_n] = P(s, a, s')` a.s., the sampling noise
`ξ = qLearningSampleNoise M Q sNext` automatically satisfies:
1. `StronglyMeasurable[ℱ (n + 1)] (ξ n · p)`,
2. `MemLp (ξ n · p) 2 μ`,
3. `μ[ξ n · p | ℱ n] =ᵐ[μ] 0`,
4. `μ[(ξ n · p)² | ℱ n] ≤ᵐ[μ] (2 γ M_Q)²`.

This removes the unverified `ξ`, `hmean`, and `hvar` assumptions from
`q_learning_asynchronous_almost_sure_convergence`.
Adapted from [tsitsiklis1994]; differs from the cited statement in formalization scope. -/
@[main_result, cite tsitsiklis1994 "Section 3, martingale-difference noise of Q-learning"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := almostSure),
  nolint unusedArguments]
theorem tabular_q_learning_martingale_diff_bounds {S A Ω : Type*}
    [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    (M : FiniteDiscountedMDP S A) {MQ : ℝ} (hMQ : 0 ≤ MQ)
    {Q : ℕ → Ω → S × A → ℝ} {sNext : ℕ → Ω → S × A → S}
    (hQm : ∀ p, StronglyAdapted ℱ fun n ω ↦ Q n ω p)
    (hQ_bd : ∀ n ω p, |Q n ω p| ≤ MQ)
    (hsNext_m : ∀ n p, Measurable[ℱ (n + 1)] fun ω ↦ sNext n ω p)
    (hprob : ∀ n p s',
      μ[fun ω ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) | ℱ n] =ᵐ[μ]
        fun _ ↦ M.trans p.1 p.2 s') :
    let ξ := qLearningSampleNoise M Q sNext
    (∀ n p, StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω p) ∧
    (∀ n p, MemLp (fun ω ↦ ξ n ω p) 2 μ) ∧
    (∀ n p, μ[fun ω ↦ ξ n ω p | ℱ n] =ᵐ[μ] 0) ∧
    (∀ n p, μ[fun ω ↦ ξ n ω p ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (2 * M.discount * MQ) ^ 2) := by
  classical
  intro ξ
  have hind_sm (n : ℕ) (p : S × A) (s' : S) :
      StronglyMeasurable[ℱ (n + 1)] fun ω ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) := by
    have hset : MeasurableSet[ℱ (n + 1)] {ω | sNext n ω p ∈ ({s'} : Set S)} :=
      (hsNext_m n p) (measurableSet_singleton s')
    change StronglyMeasurable[ℱ (n + 1)]
      (Set.indicator {ω | sNext n ω p ∈ ({s'} : Set S)} (fun _ ↦ (1 : ℝ)))
    exact stronglyMeasurable_const.indicator hset
  have hmax_sm (n : ℕ) (s' : S) :
      StronglyMeasurable[ℱ n] fun ω ↦ maxQ (Function.curry (Q n ω)) s' :=
    stronglyMeasurable_maxQ (Q n) s' fun a' ↦ hQm (s', a') n
  have hmax_bd (n : ℕ) (ω : Ω) (s' : S) : |maxQ (Function.curry (Q n ω)) s'| ≤ MQ :=
    abs_maxQ_le (Function.curry (Q n ω)) s' fun a' ↦ hQ_bd n ω (s', a')
  have hsample_eq (n : ℕ) (ω : Ω) (p : S × A) :
      maxQ (Function.curry (Q n ω)) (sNext n ω p) =
        ∑ s' : S, maxQ (Function.curry (Q n ω)) s' *
          Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) := by
    rw [Finset.sum_eq_single (sNext n ω p)]
    · simp
    · intro s' _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (mem_univ _) h
  have hξ_sm (n : ℕ) (p : S × A) : StronglyMeasurable[ℱ (n + 1)] fun ω ↦ ξ n ω p := by
    have hs_sm : StronglyMeasurable[ℱ (n + 1)] fun ω ↦
        maxQ (Function.curry (Q n ω)) (sNext n ω p) := by
      have heq : (fun ω ↦ maxQ (Function.curry (Q n ω)) (sNext n ω p)) =
          fun ω ↦ ∑ s' : S, maxQ (Function.curry (Q n ω)) s' *
            Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) := funext fun ω ↦ hsample_eq n ω p
      rw [heq]
      exact Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
        ((hmax_sm n s').mono (ℱ.mono (Nat.le_succ n))).mul (hind_sm n p s')
    have hmean_sm : StronglyMeasurable[ℱ n] fun ω ↦
        ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s' :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
        stronglyMeasurable_const.mul (hmax_sm n s')
    exact stronglyMeasurable_const.mul
      (hs_sm.sub (hmean_sm.mono (ℱ.mono (Nat.le_succ n))))
  have hξ_bd (n : ℕ) (ω : Ω) (p : S × A) : |ξ n ω p| ≤ 2 * M.discount * MQ := by
    dsimp only [ξ, qLearningSampleNoise]
    rw [abs_mul, abs_of_nonneg M.discount_nonneg]
    have hsum_bd : |∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s'| ≤ MQ := by
      calc |∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s'|
          ≤ ∑ s' : S, |M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ s' : S, M.trans p.1 p.2 s' * |maxQ (Function.curry (Q n ω)) s'| :=
            Finset.sum_congr rfl fun s' _ ↦ by
              rw [abs_mul, abs_of_nonneg (M.trans_nonneg p.1 p.2 s')]
        _ ≤ ∑ s' : S, M.trans p.1 p.2 s' * MQ :=
            Finset.sum_le_sum fun s' _ ↦
              mul_le_mul_of_nonneg_left (hmax_bd n ω s') (M.trans_nonneg p.1 p.2 s')
        _ = MQ := by rw [← Finset.sum_mul, M.trans_sum p.1 p.2, one_mul]
    have hsub := (abs_sub _ _).trans (add_le_add (hmax_bd n ω (sNext n ω p)) hsum_bd)
    nlinarith [M.discount_nonneg]
  have hξ_lp (n : ℕ) (p : S × A) : MemLp (fun ω ↦ ξ n ω p) 2 μ :=
    MemLp.of_bound ((hξ_sm n p).mono (ℱ.le (n + 1))).aestronglyMeasurable (2 * M.discount * MQ)
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hξ_bd n ω p)
  have hξ_zero (n : ℕ) (p : S × A) : μ[fun ω ↦ ξ n ω p | ℱ n] =ᵐ[μ] 0 := by
    have hind_int (s' : S) :
        Integrable (fun ω ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p)) μ :=
      Integrable.of_bound ((hind_sm n p s').mono (ℱ.le (n + 1))).aestronglyMeasurable 1
        (ae_of_all _ fun ω ↦ by simp [Set.indicator_apply]; split_ifs <;> norm_num)
    have hterm_int (s' : S) :
        Integrable (fun ω ↦ maxQ (Function.curry (Q n ω)) s' *
          Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p)) μ :=
      Integrable.of_bound
        ((((hmax_sm n s').mono (ℱ.le n)).mul
          ((hind_sm n p s').mono (ℱ.le (n + 1)))).aestronglyMeasurable) MQ
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, Set.indicator_apply]
          split_ifs <;> simp [hmax_bd n ω s', hMQ])
    have hs_int : Integrable (fun ω ↦ maxQ (Function.curry (Q n ω)) (sNext n ω p)) μ := by
      have heq : (fun ω ↦ maxQ (Function.curry (Q n ω)) (sNext n ω p)) =
          fun ω ↦ ∑ s' : S, maxQ (Function.curry (Q n ω)) s' *
            Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) := funext fun ω ↦ hsample_eq n ω p
      rw [heq]
      exact integrable_finsetSum Finset.univ fun s' _ ↦ hterm_int s'
    have hmean_sm : StronglyMeasurable[ℱ n] fun ω ↦
        ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s' :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun s' _ ↦
        stronglyMeasurable_const.mul (hmax_sm n s')
    have hmean_int : Integrable (fun ω ↦
        ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s') μ :=
      integrable_finsetSum Finset.univ fun s' _ ↦
        (Integrable.of_bound ((hmax_sm n s').mono (ℱ.le n)).aestronglyMeasurable MQ
          (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hmax_bd n ω s')).const_mul _
    have hce_sum : μ[fun ω ↦ maxQ (Function.curry (Q n ω)) (sNext n ω p) | ℱ n] =ᵐ[μ]
        fun ω ↦ ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s' := by
      have heq : (fun ω ↦ maxQ (Function.curry (Q n ω)) (sNext n ω p)) =
          fun ω ↦ ∑ s' : S, maxQ (Function.curry (Q n ω)) s' *
            Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) := funext fun ω ↦ hsample_eq n ω p
      rw [heq]
      have h1 := condExp_sum_ae_eq (μ := μ) (m := ℱ n) Finset.univ
        (fun s' ω ↦ maxQ (Function.curry (Q n ω)) s' *
          Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p))
        fun s' _ ↦ hterm_int s'
      have hterm_ae (s' : S) :
          μ[fun ω ↦ maxQ (Function.curry (Q n ω)) s' *
            Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) | ℱ n] =ᵐ[μ]
          fun ω ↦ M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s' := by
        have hpull := condExp_mul_of_stronglyMeasurable_left (hmax_sm n s') (hterm_int s')
          (hind_int s')
        filter_upwards [hpull, hprob n p s'] with ω hp hpr
        change μ[(fun ω' ↦ maxQ (Function.curry (Q n ω')) s') *
          (fun ω' ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω' p)) | ℱ n] ω = _
        rw [hp, Pi.mul_apply, hpr]
        ring
      have hall := ae_all_iff.mpr hterm_ae
      filter_upwards [h1, hall] with ω hω ha
      rw [hω]
      exact Finset.sum_congr rfl fun s' _ ↦ ha s'
    have hsm := condExp_smul M.discount (fun ω ↦
      maxQ (Function.curry (Q n ω)) (sNext n ω p) -
        ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s') (ℱ n) (μ := μ)
    have hsub := condExp_sub hs_int hmean_int (ℱ n)
    have hself : μ[fun ω ↦ ∑ s' : S, M.trans p.1 p.2 s' *
        maxQ (Function.curry (Q n ω)) s' | ℱ n] =
        fun ω ↦ ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω)) s' :=
      condExp_of_stronglyMeasurable (ℱ.le n) hmean_sm hmean_int
    filter_upwards [hsm, hsub, hce_sum] with ω hs' hsb hc
    change μ[M.discount • fun ω' ↦
      maxQ (Function.curry (Q n ω')) (sNext n ω' p) -
        ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω')) s' | ℱ n] ω = 0
    rw [hs', Pi.smul_apply, smul_eq_mul]
    change M.discount * (μ[(fun ω' ↦ maxQ (Function.curry (Q n ω')) (sNext n ω' p)) -
      fun ω' ↦ ∑ s' : S, M.trans p.1 p.2 s' * maxQ (Function.curry (Q n ω')) s' | ℱ n] ω) = 0
    rw [hsb, Pi.sub_apply, hself, hc, sub_self, mul_zero]
  have hξ_var (n : ℕ) (p : S × A) :
      μ[fun ω ↦ ξ n ω p ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ (2 * M.discount * MQ) ^ 2 := by
    have hξ2_int : Integrable (fun ω ↦ ξ n ω p ^ 2) μ := by
      simpa only [Real.norm_eq_abs, sq_abs] using (hξ_lp n p).norm.integrable_sq
    have hpt : (fun ω ↦ ξ n ω p ^ 2) ≤ᵐ[μ] fun _ ↦ (2 * M.discount * MQ) ^ 2 :=
      ae_of_all _ fun ω ↦ by
        have h := hξ_bd n ω p
        have : |ξ n ω p| ^ 2 ≤ (2 * M.discount * MQ) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) h 2
        simpa only [sq_abs] using this
    have hc := condExp_const (μ := μ) (ℱ.le n) ((2 * M.discount * MQ) ^ 2)
    filter_upwards [condExp_mono (m := ℱ n) hξ2_int (integrable_const _) hpt] with ω hω
    simpa only [hc] using hω
  exact ⟨hξ_sm, hξ_lp, hξ_zero, hξ_var⟩

/-- **Conditional next-state indicator probability on Ionescu–Tulcea trajectories.**
Bridges `ControlledMarkovProcess.condDistrib_nextState_stateActionTrajectoryMeasure` directly to
the conditional indicator hypothesis consumed by `tabular_q_learning_martingale_diff_bounds`. -/
@[folklore, nolint taxonomy]
theorem condExp_nextState_indicator_stateActionTrajectoryMeasure
    {S A : Type*} [Nonempty S] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S] [StandardBorelSpace S]
    [MeasurableSpace A] [StandardBorelSpace A]
    (P : ControlledMarkovProcess S A)
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) (s' : S) :
    let ν := P.stateActionTrajectoryMeasure π μ
    ν[fun ω : ℕ → S × A ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1 | Filtration.piLE n]
      =ᵐ[ν] fun ω ↦ (P.transition (ω n)).real {s'} := by
  classical
  intro ν
  have hg_sm : StronglyMeasurable (Set.indicator {s'} (fun _ : S ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator (measurableSet_singleton s')
  have hg_int : Integrable
      (fun ω : ℕ → S × A ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (ω (n + 1)).1) ν :=
    Integrable.of_bound
      ((hg_sm.comp_measurable
        (measurable_fst.comp (measurable_pi_apply (n + 1)))).aestronglyMeasurable)
      1 (ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, Set.indicator_apply]; split_ifs <;> norm_num)
  have hce := condExp_ae_eq_integral_condDistrib (μ := ν)
    (measurable_frestrictLe n) (measurable_fst.comp (measurable_pi_apply (n + 1))).aemeasurable
    hg_sm hg_int
  have hcomp := ae_of_ae_map (measurable_frestrictLe n).aemeasurable
    (P.condDistrib_nextState_stateActionTrajectoryMeasure π μ n)
  rw [Filtration.piLE_eq_comap_frestrictLe]
  filter_upwards [hce, hcomp] with ω hω hκ
  have hκ' : condDistrib (fun x : ℕ → S × A ↦ (x (n + 1)).1) (frestrictLe n) ν (frestrictLe n ω) =
      P.stateActionStateTransition n (frestrictLe n ω) := hκ
  have hω' : ν[fun x : ℕ → S × A ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (x (n + 1)).1 |
        MeasurableSpace.comap (frestrictLe n) MeasurableSpace.pi] ω =
      ∫ y : S, Set.indicator {s'} (fun _ ↦ (1 : ℝ)) y ∂
        condDistrib (fun x : ℕ → S × A ↦ (x (n + 1)).1) (frestrictLe n) ν (frestrictLe n ω) := hω
  rw [hω', hκ', P.stateActionStateTransition_apply]
  change ∫ y : S, Set.indicator {s'} (1 : S → ℝ) y ∂P.transition (ω n) =
    (P.transition (ω n)).real {s'}
  exact integral_indicator_one (measurableSet_singleton s')

/-- **End-to-end sample-based asynchronous Q-learning almost-sure convergence (`15.09`,
`[watkins1992]`, `[tsitsiklis1994]`).**
On any finite discounted MDP `(S, A)` with optimal Q-function `Q*` and bounded rewards
`|r(s, a)| ≤ Rmax`, consider the literal sample-based asynchronous Q-learning iteration
`Q_{n+1}(s, a) = (1 - α_n(s, a)) Q_n(s, a) + α_n(s, a) (r(s, a) + γ max Q_n(S'_n(s, a), ·))`
with random `ℱ`-adapted step sizes `α_n(s, a) ∈ [0, 1]` satisfying `∑_n α_n(s, a) = ∞` and
`∑_n α_n(s, a)² < ∞` a.s., bounded initialization `|Q_0(s, a)| ≤ M0`, and sampled next states
`S'_n(s, a)` with conditional law `M.trans s a`. Then `Q_n(s, a) → Q*(s, a)` almost surely for all
`(s, a)` — with **no pre-centered noise `ξ`, `hmean`, or `hvar` assumptions**.
Adapted; differs from [tsitsiklis1994] in formalization scope. -/
@[main_result, cite tsitsiklis1994 "Theorem 4, end-to-end sample-based asynchronous Q-learning"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := almostSure)]
theorem q_learning_sample_async_almost_sure_convergence
    {S A Ω : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ] {ℱ : Filtration ℕ m0}
    (M : FiniteDiscountedMDP S A) {QStar : S × A → ℝ} (hfix : bellmanQOpt M QStar = QStar)
    {Rmax M0 : ℝ} (hR : ∀ s a, |M.reward s a| ≤ Rmax) (hM0 : 0 ≤ M0)
    {α Q : ℕ → Ω → S × A → ℝ} {sNext : ℕ → Ω → S × A → S}
    (hαm : ∀ p, StronglyAdapted ℱ fun n ω ↦ α n ω p)
    (hQm : ∀ p, StronglyAdapted ℱ fun n ω ↦ Q n ω p)
    (hα0 : ∀ n ω p, 0 ≤ α n ω p) (hα1 : ∀ n ω p, α n ω p ≤ 1)
    (hQ0 : ∀ ω p, |Q 0 ω p| ≤ M0)
    (hsNext_m : ∀ n p, Measurable[ℱ (n + 1)] fun ω ↦ sNext n ω p)
    (hprob : ∀ n p s',
      μ[fun ω ↦ Set.indicator {s'} (fun _ ↦ (1 : ℝ)) (sNext n ω p) | ℱ n] =ᵐ[μ]
        fun _ ↦ M.trans p.1 p.2 s')
    (hupd : ∀ n ω p, Q (n + 1) ω p = (1 - α n ω p) * Q n ω p +
      α n ω p * (M.reward p.1 p.2 + M.discount * maxQ (Function.curry (Q n ω)) (sNext n ω p)))
    (hα_div : ∀ᵐ ω ∂μ, ∀ p : S × A, ¬ Summable fun n ↦ α n ω p)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ p : S × A, Summable fun n ↦ α n ω p ^ 2) :
    ∀ᵐ ω ∂μ, ∀ p : S × A, Tendsto (fun n ↦ Q n ω p) atTop (𝓝 (QStar p)) := by
  set MQ : ℝ := max M0 (Rmax / (1 - M.discount))
  have hMQ_nn : 0 ≤ MQ := hM0.trans (le_max_left _ _)
  have hQ_bd : ∀ n ω p, |Q n ω p| ≤ MQ := fun n ω p ↦
    tabular_q_learning_uniform_bound M hR hM0 (α := fun k q ↦ α k ω q) (Q := fun k q ↦ Q k ω q)
      (sNext := fun k q ↦ sNext k ω q)
      (fun k q ↦ hα0 k ω q) (fun k q ↦ hα1 k ω q) (hQ0 ω) (fun k q ↦ hupd k ω q) n p
  have hQ0_lp : ∀ p, MemLp (fun ω ↦ Q 0 ω p) 2 μ := fun p ↦
    MemLp.of_bound ((hQm p 0).mono (ℱ.le 0)).aestronglyMeasurable M0
      (ae_of_all _ fun ω ↦ by simpa only [Real.norm_eq_abs] using hQ0 ω p)
  obtain ⟨hξ_sm, hξ_lp, hξ_zero, hξ_var⟩ :=
    tabular_q_learning_martingale_diff_bounds M hMQ_nn hQm hQ_bd hsNext_m hprob
  exact q_learning_asynchronous_almost_sure_convergence M hfix hαm hQm hα0 hα1 hQ0_lp
    hξ_lp hξ_sm
    (fun n ω p ↦ by
      rw [hupd n ω p, qLearning_sample_eq_bellman_add_noise M Q sNext n ω p])
    hξ_zero hξ_var hα_div hα_sq

/-! ### Part 2: Recursion-free finite-time synchronous Q-learning bounds (`15.12`) -/

/-- **End-to-end constant-step finite-time bound for synchronous Q-learning (`15.12`,
`[chen2020]`).**
Chains `q_learning_pnorm_expectation_recursion` directly across `t : ℕ` under the explicit step-size
bound `2 * α * (p - 1) * (1 + γ d^(1/p))² ≤ 1 - γ d^(1/p)`, eliminating the `hrec` hypothesis from
`q_learning_sync_constant_step_bound`. Adapted; differs from [chen2020] in formalization scope. -/
@[main_result, cite chen2020 "Theorem 3.1 (End-to-end constant-step finite-time SA bound)"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((1 - α (1 - γ d^(1/p)))^T + α (p - 1) σ² / (1 - γ d^(1/p)))")]
theorem q_learning_sync_end_to_end_const_step_rate {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p α σSq : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ) (hα : 0 < α) (hσ : 0 ≤ σSq)
    (hγd_lt : γ * (Fintype.card ι : ℝ) ^ (1 / p) < 1)
    (hstep_stab : 2 * α * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤
      1 - γ * (Fintype.card ι : ℝ) ^ (1 / p))
    (hαρ : α * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)) ≤ 1)
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (Q ξ : ℕ → Ω → ι → ℝ)
    (hupd : ∀ t ω, Q (t + 1) ω = Q t ω + α • (H (Q t ω) - Q t ω + ξ t ω))
    (hint_Q : ∀ t, Integrable (fun ω ↦ pNorm p (Q t ω - xstar) ^ 2) μ)
    (hint_inf : ∀ t, Integrable (fun ω ↦ supNorm (Q t ω - xstar) ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q t ω - xstar) i * ξ t ω i) μ)
    (hint_drift : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q t ω - xstar) i * (H (Q t ω) i - Q t ω i)) μ)
    (hint_xi : ∀ t, Integrable (fun ω ↦ pNorm p (ξ t ω) ^ 2) μ)
    (horth : ∀ t, ∫ ω, ∑ i : ι, pNormGrad p (Q t ω - xstar) i * ξ t ω i ∂μ = 0)
    (hvar : ∀ t, ∫ ω, pNorm p (ξ t ω) ^ 2 ∂μ ≤ σSq) (T : ℕ) :
    let ρ := 1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)
    ∫ ω, supNorm (Q T ω - xstar) ^ 2 ∂μ ≤
      (1 - α * ρ) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) *
        (∫ ω, supNorm (Q 0 ω - xstar) ^ 2 ∂μ) +
      α * (2 * (p - 1) * σSq) / ρ := by
  intro ρ
  have hp_pos : 0 < p := by linarith
  have hρ : 0 < ρ := sub_pos.mpr hγd_lt
  have hB : 0 ≤ 2 * (p - 1) * σSq := by nlinarith
  have hcmp_lo : ∀ t, (∫ ω, supNorm (Q t ω - xstar) ^ 2 ∂μ) ≤
      ∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ := fun t ↦
    integral_mono (hint_inf t) (hint_Q t) fun ω ↦
      pow_le_pow_left₀ (supNorm_nonneg _) (supNorm_le_pNorm hp_pos _) 2
  have hcmp_hi : (∫ ω, pNorm p (Q 0 ω - xstar) ^ 2 ∂μ) ≤
      (Fintype.card ι : ℝ) ^ (2 / p) * ∫ ω, supNorm (Q 0 ω - xstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_Q 0) ((hint_inf 0).const_mul _) fun ω ↦ ?_
    have h1 := pow_le_pow_left₀ (pNorm_nonneg (ι := ι) p (Q 0 ω - xstar))
      (pNorm_le_card_rpow_mul_supNorm hp_pos _) 2
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ (1 / p)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa only [show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring] using h1
  have hrec : ∀ t, (∫ ω, pNorm p (Q (t + 1) ω - xstar) ^ 2 ∂μ) ≤
      (1 - α * ρ) * (∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ) + α ^ 2 * (2 * (p - 1) * σSq) := by
    intro t
    have hQ'_int : Integrable
        (fun ω ↦ pNorm p (Q t ω + α • (H (Q t ω) - Q t ω + ξ t ω) - xstar) ^ 2) μ :=
      (hint_Q (t + 1)).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [hupd t ω])
    have h1 := q_learning_pnorm_expectation_recursion μ hp hγ_nn hα.le hfix hcon (Q t) (ξ t)
      (hint_Q t) hQ'_int (hint_cross t) (hint_drift t) (hint_xi t) (horth t) (hvar t)
    simp_rw [← hupd t] at h1
    have hQnn : 0 ≤ ∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef : 1 - 2 * α * ρ + 2 * α ^ 2 * (p - 1) *
        (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤ 1 - α * ρ := by
      nlinarith [hα, hstep_stab]
    have hm := mul_le_mul_of_nonneg_right hcoef hQnn
    dsimp only [ρ] at hm ⊢
    linarith
  exact q_learning_sync_constant_step_bound (ι := ι) hα hρ hB hαρ hcmp_lo hcmp_hi hrec T

/-- **End-to-end diminishing-step `O(1/T)` rate for synchronous Q-learning (`15.12`,
`[chen2020]`).**
Chains `q_learning_pnorm_expectation_recursion` directly across `t : ℕ` for `α_t = h / (t + t₀)`,
eliminating the `hrec` hypothesis from `q_learning_sync_diminishing_step_rate`.
Adapted; differs from [chen2020] in formalization scope. -/
@[main_result, cite chen2020 "Theorem 3.2 (End-to-end diminishing-step finite-time SA rate)"
  (relation := adapted),
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(h² (p - 1) σ² / (T + t₀))")]
theorem q_learning_sync_end_to_end_diminishing_rate {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p h σSq : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ) (hh : 0 < h) (hσ : 0 ≤ σSq)
    (_hγd_lt : γ * (Fintype.card ι : ℝ) ^ (1 / p) < 1)
    (hhρ : 2 ≤ h * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)))
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hstep_le : h * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)) ≤ (t₀ : ℝ))
    (hstep_stab0 : 2 * (h / (t₀ : ℝ)) * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤
      1 - γ * (Fintype.card ι : ℝ) ^ (1 / p))
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (Q ξ : ℕ → Ω → ι → ℝ)
    (hupd : ∀ t ω, Q (t + 1) ω =
      Q t ω + (h / ((t : ℝ) + (t₀ : ℝ))) • (H (Q t ω) - Q t ω + ξ t ω))
    (hint_Q : ∀ t, Integrable (fun ω ↦ pNorm p (Q t ω - xstar) ^ 2) μ)
    (hint_inf : ∀ t, Integrable (fun ω ↦ supNorm (Q t ω - xstar) ^ 2) μ)
    (hint_cross : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q t ω - xstar) i * ξ t ω i) μ)
    (hint_drift : ∀ t, Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q t ω - xstar) i * (H (Q t ω) i - Q t ω i)) μ)
    (hint_xi : ∀ t, Integrable (fun ω ↦ pNorm p (ξ t ω) ^ 2) μ)
    (horth : ∀ t, ∫ ω, ∑ i : ι, pNormGrad p (Q t ω - xstar) i * ξ t ω i ∂μ = 0)
    (hvar : ∀ t, ∫ ω, pNorm p (ξ t ω) ^ 2 ∂μ ≤ σSq) (T : ℕ) :
    ∫ ω, supNorm (Q T ω - xstar) ^ 2 ∂μ ≤
      ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card ι : ℝ) ^ (2 / p) *
        (∫ ω, supNorm (Q 0 ω - xstar) ^ 2 ∂μ) +
      h ^ 2 * (2 * (p - 1) * σSq) / (T + t₀ : ℝ) := by
  have hp_pos : 0 < p := by linarith
  have hB : 0 ≤ 2 * (p - 1) * σSq := by nlinarith
  have he0 : 0 ≤ ∫ ω, pNorm p (Q 0 ω - xstar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
  have hcmp_lo : ∀ t, (∫ ω, supNorm (Q t ω - xstar) ^ 2 ∂μ) ≤
      ∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ := fun t ↦
    integral_mono (hint_inf t) (hint_Q t) fun ω ↦
      pow_le_pow_left₀ (supNorm_nonneg _) (supNorm_le_pNorm hp_pos _) 2
  have hcmp_hi : (∫ ω, pNorm p (Q 0 ω - xstar) ^ 2 ∂μ) ≤
      (Fintype.card ι : ℝ) ^ (2 / p) * ∫ ω, supNorm (Q 0 ω - xstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono (hint_Q 0) ((hint_inf 0).const_mul _) fun ω ↦ ?_
    have h1 := pow_le_pow_left₀ (pNorm_nonneg (ι := ι) p (Q 0 ω - xstar))
      (pNorm_le_card_rpow_mul_supNorm hp_pos _) 2
    rw [mul_pow, ← Real.rpow_natCast ((Fintype.card ι : ℝ) ^ (1 / p)) 2,
      ← Real.rpow_mul (Nat.cast_nonneg _)] at h1
    simpa only [show 1 / p * ((2 : ℕ) : ℝ) = 2 / p by push_cast; ring] using h1
  have hrec : ∀ t : ℕ,
      let α := h / ((t : ℝ) + (t₀ : ℝ))
      (∫ ω, pNorm p (Q (t + 1) ω - xstar) ^ 2 ∂μ) ≤
        (1 - α * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p))) *
          (∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ) +
        α ^ 2 * (2 * (p - 1) * σSq) := by
    intro t α
    have ht0_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
    have hα_pos : 0 < α := div_pos hh (by positivity)
    have hα_le : α ≤ h / (t₀ : ℝ) :=
      div_le_div_of_nonneg_left hh.le ht0_pos (by linarith [Nat.cast_nonneg (α := ℝ) t])
    have hstab : 2 * α * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤
        1 - γ * (Fintype.card ι : ℝ) ^ (1 / p) := by
      have hc_nn : 0 ≤ 2 * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 :=
        mul_nonneg (mul_nonneg (by norm_num) (by linarith)) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_right hα_le hc_nn
      linarith
    have hQ'_int : Integrable
        (fun ω ↦ pNorm p (Q t ω + α • (H (Q t ω) - Q t ω + ξ t ω) - xstar) ^ 2) μ :=
      (hint_Q (t + 1)).congr (ae_of_all _ fun ω ↦ by dsimp only; rw [hupd t ω])
    have h1 := q_learning_pnorm_expectation_recursion μ hp hγ_nn hα_pos.le hfix hcon (Q t) (ξ t)
      (hint_Q t) hQ'_int (hint_cross t) (hint_drift t) (hint_xi t) (horth t) (hvar t)
    have heq_lhs : (fun ω ↦ pNorm p (Q t ω + α • (H (Q t ω) - Q t ω + ξ t ω) - xstar) ^ 2) =
        fun ω ↦ pNorm p (Q (t + 1) ω - xstar) ^ 2 :=
      funext fun ω ↦ by rw [← hupd t ω]
    rw [heq_lhs] at h1
    have hQnn : 0 ≤ ∫ ω, pNorm p (Q t ω - xstar) ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
    have hcoef : 1 - 2 * α * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)) +
        2 * α ^ 2 * (p - 1) * (1 + γ * (Fintype.card ι : ℝ) ^ (1 / p)) ^ 2 ≤
        1 - α * (1 - γ * (Fintype.card ι : ℝ) ^ (1 / p)) := by
      nlinarith
    have hm := mul_le_mul_of_nonneg_right hcoef hQnn
    linarith
  exact q_learning_sync_diminishing_step_rate (ι := ι) hB hhρ ht₀ hstep_le he0
    hcmp_lo hcmp_hi hrec T

end OptimizationDynamics.RL.TabularQLearningEndToEnd
