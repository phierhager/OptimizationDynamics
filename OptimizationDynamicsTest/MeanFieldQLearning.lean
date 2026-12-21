/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.MeanField.FiniteQLearning
import Mathlib.Tactic.NormNum

/-!
# Regression tests for entropy-regularized mean-field Q-learning (`20.15`)

Tests a concrete 2-state `Bool` discounted mean-field congestion game with discount `γ = 1/4`,
regularization temperature `τ = 4`, and coupling Lipschitz constant `Lc = 1`:
1. Regularized MFE fixed point & uniqueness via `mfSoftContractionModulus 4 1 = 17/36 < 1`.
2. Gibbs variational optimality and explicit `ε`-full-history Nash equilibrium guarantee.
3. Deterministic mean-field soft Q-iteration geometric convergence (`(17/36)ⁿ`).
4. Stochastic mean-field Q-learning almost-sure convergence and `O(1 / (n + 1))` expected squared
   error rate under genuine non-zero centered Rademacher noise on a fair-coin space `Bool`.
-/

noncomputable section

open Finset MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics OptimizationDynamics.FiniteMeanFieldGame
open scoped ENNReal

namespace OptimizationDynamicsTest.MeanFieldQLearning

private def game : FiniteMeanFieldGame Bool (fun _ ↦ Bool) where
  base := {
    transition _ a := Pi.single a 1
    transition_mem _ a := single_mem_simplex a
    cost _ _ := 0
    discount := 1 / 4
    discount_lt_one := by norm_num }
  coupling m s := if s then 3 / 2 else m false

private def initial (s : Bool) : ℝ := if s then 0 else 1

private lemma initial_mem : initial ∈ OptimizationDynamics.simplex Bool := by
  norm_num [initial, OptimizationDynamics.simplex, Bool.forall_bool]

private lemma coupling_lip (m₁ m₂ : Bool → ℝ) :
    ‖game.coupling m₁ - game.coupling m₂‖ ≤ 1 * ‖m₁ - m₂‖ := by
  rw [one_mul, pi_norm_le_iff_of_nonneg (norm_nonneg _)]
  intro s
  cases s
  · simpa [game] using norm_le_pi_norm (m₁ - m₂) false
  · simp [game]

private lemma modulus_eq : game.mfSoftContractionModulus 4 1 = 17 / 36 := by
  unfold mfSoftContractionModulus
  change (1 / 4 : ℝ) + 2 * (1 / 4 : ℝ) * 1 / (4 * (1 - (1 / 4 : ℝ)) ^ 2) = 17 / 36
  norm_num

private lemma modulus_lt_one : game.mfSoftContractionModulus 4 1 < 1 := by
  rw [modulus_eq]
  norm_num

private lemma l2_modulus_lt_one :
    Real.sqrt (Fintype.card (Σ _ : Bool, Bool) : ℝ) *
      game.mfSoftContractionModulus 4 1 < 1 := by
  have hcard0 : Fintype.card (Σ s : Bool, Bool) = 4 := by decide
  have hcard : (Fintype.card (Σ s : Bool, Bool) : ℝ) = 4 := by simp [hcard0]
  rw [hcard, modulus_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  norm_num

private lemma regMFE_fixed_and_nash :
    game.mfSoftBellman initial 4
        (game.regMFEQ initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one) =
      game.regMFEQ initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one ∧
    (∀ σ : StationaryPolicy Bool (fun _ ↦ Bool),
      (entropyMDP
        (game.frozenMDP (game.regMFEPopulation initial_mem (by norm_num) (by norm_num)
          coupling_lip modulus_lt_one))
        4
        (game.regMFEPolicy initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one)
      ).policyValue
        (game.regMFEPolicy initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one) ≤
      (entropyMDP
        (game.frozenMDP (game.regMFEPopulation initial_mem (by norm_num) (by norm_num)
          coupling_lip modulus_lt_one))
        4 σ).policyValue σ) ∧
    (∀ σ : FullHistoryPolicy (fun _ : Bool ↦ Bool),
      (game.frozenMDP (game.regMFEPopulation initial_mem (by norm_num) (by norm_num)
        coupling_lip modulus_lt_one)).historyReturn
        (fun _ _ ↦ game.regMFEPolicy initial_mem (by norm_num) (by norm_num)
          coupling_lip modulus_lt_one) initial ≤
      (game.frozenMDP (game.regMFEPopulation initial_mem (by norm_num) (by norm_num)
        coupling_lip modulus_lt_one)).historyReturn σ initial +
        4 * maxLogActionCard Bool (fun _ ↦ Bool) / (1 - game.base.discount)) := by
  refine ⟨game.regMFE_Q_fixed initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one,
    ?_⟩
  exact game.regMFE_regularized_optimal_and_epsilon_nash initial_mem (by norm_num) (by norm_num)
    coupling_lip modulus_lt_one

private lemma deterministic_q_iteration (Q₀ : Bool → Bool → ℝ) (n : ℕ) :
    ‖game.mfQIteration initial 4 Q₀ n -
        game.regMFEQ initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one‖ ≤
      (17 / 36 : ℝ) ^ n *
        ‖Q₀ - game.regMFEQ initial_mem (by norm_num) (by norm_num)
          coupling_lip modulus_lt_one‖ := by
  have h := game.mfQIteration_error_le initial_mem (by norm_num) (by norm_num)
    coupling_lip modulus_lt_one Q₀ n
  simpa only [modulus_eq] using h

private def fairCoin : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • Measure.dirac true + (1 / 2 : ℝ≥0∞) • Measure.dirac false

private instance : IsProbabilityMeasure fairCoin := by
  refine ⟨?_⟩
  simp only [fairCoin, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_of_mem (Set.mem_univ _),
    Pi.one_apply, smul_eq_mul, mul_one, one_div]
  exact ENNReal.inv_two_add_inv_two

private def coinFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq n := if n = 0 then ⊥ else ⊤
  mono' i j hij := by
    by_cases hi : i = 0
    · simp [hi]
    · have hj : j ≠ 0 := by omega
      simp [hi, hj]
  le' n := by
    by_cases hn : n = 0
    · simp [hn]
    · simp only [hn, ↓reduceIte]
      intro s _
      exact .of_discrete

private def coinNoise : ℕ → Bool → (Bool → Bool → ℝ)
  | 0, ω => fun _ _ ↦ if ω then 1 else -1
  | _ + 1, _ => 0

private lemma coinNoise_mean (n : ℕ) : fairCoin[coinNoise n | coinFiltration n] =ᵐ[fairCoin] 0 := by
  cases n with
  | zero =>
    have hbot : coinFiltration 0 = ⊥ := rfl
    rw [hbot, condExp_bot (μ := fairCoin)]
    have hint : ∫ b, coinNoise 0 b ∂fairCoin = 0 := by
      have hsum : ∫ b, coinNoise 0 b ∂fairCoin =
          (fairCoin.real {true}) • coinNoise 0 true +
            (fairCoin.real {false}) • coinNoise 0 false := by
        rw [integral_fintype (Integrable.of_finite)]
        simp only [Measure.real, Fintype.sum_bool]
      have htrue : fairCoin {true} = 1 / 2 := by
        simp [fairCoin]
      have hfalse : fairCoin {false} = 1 / 2 := by
        simp [fairCoin]
      ext s a
      have hpt : (∫ b, coinNoise 0 b ∂fairCoin) s a =
          (fairCoin.real {true}) * coinNoise 0 true s a +
            (fairCoin.real {false}) * coinNoise 0 false s a := by
        rw [hsum]
        rfl
      rw [hpt, Measure.real, Measure.real, htrue, hfalse]
      norm_num [coinNoise]
    rw [hint]
    rfl
  | succ k =>
    have hzero : coinNoise (k + 1) = 0 := rfl
    rw [hzero, condExp_zero]

private lemma coinNoise_var (n : ℕ) :
    fairCoin[fun ω ↦ ‖coinNoise n ω‖ ^ 2 | coinFiltration n] ≤ᵐ[fairCoin] fun _ ↦ (1 : ℝ) := by
  have hle : (fun ω ↦ ‖coinNoise n ω‖ ^ 2) ≤ fun _ ↦ (1 : ℝ) := by
    intro ω
    cases n with
    | zero =>
      have hnorm : ‖coinNoise 0 ω‖ ≤ 1 := by
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro s
        rw [pi_norm_le_iff_of_nonneg (by norm_num)]
        intro a
        cases ω <;> norm_num [coinNoise]
      nlinarith [norm_nonneg (coinNoise 0 ω)]
    | succ k =>
      simp [coinNoise]
  have hmono := condExp_mono
    (Integrable.of_finite : Integrable (fun ω ↦ ‖coinNoise n ω‖ ^ 2) fairCoin)
    (integrable_const (1 : ℝ)) (ae_of_all _ hle) (m := coinFiltration n)
  have hconst := condExp_const (μ := fairCoin) (coinFiltration.le n) (1 : ℝ)
  filter_upwards [hmono] with ω h1
  exact h1.trans (congrFun hconst ω).le

private lemma stochastic_almost_sure_eval (Q₀ : Bool → Bool → ℝ) :
    let QStar := game.regMFEQ initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one
    let α : ℕ → ℝ := fun n ↦ ((n : ℝ) + 2)⁻¹
    ∀ᵐ ω ∂fairCoin,
      Tendsto (fun n ↦ game.stochasticMFQ initial 4 α coinNoise (fun _ ↦ Q₀) n ω)
        atTop (𝓝 QStar) := by
  intro QStar α
  have hα0 : ∀ n, 0 ≤ α n := fun n ↦ by positivity
  have hα1 : ∀ n, α n ≤ 1 := fun n ↦ by
    dsimp [α]
    exact inv_le_one_of_one_le₀ (by linarith)
  have hαs : ¬ Summable α := by
    have hshift : ¬ Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 2)) := by
      have hh : ¬ Summable (fun n : ℕ ↦ 1 / (n : ℝ)) := Real.not_summable_one_div_natCast
      intro hs
      exact hh ((summable_nat_add_iff 2).mp (hs.congr fun n ↦ by push_cast; ring))
    exact fun hs ↦ hshift (hs.congr fun n ↦ by simp [α, one_div])
  have hα2 : Summable (fun n ↦ α n ^ 2) := by
    have hp : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.mpr (by norm_num)
    refine ((summable_nat_add_iff 2).mpr hp).congr fun n ↦ ?_
    simp only [α, one_div, inv_pow]
    push_cast
    ring
  have hmeas (k : ℕ) : StronglyMeasurable[coinFiltration (k + 1)] (coinNoise k) := by
    have htop : coinFiltration (k + 1) = ⊤ := by simp [coinFiltration]
    rw [htop]
    exact (measurable_from_top (f := coinNoise k)).stronglyMeasurable
  have h := game.stochasticMFQ_almost_sure_convergence initial_mem (by norm_num) (by norm_num)
    coupling_lip modulus_lt_one hα0 hα1 hαs hα2
    hmeas (fun n ↦ MemLp.of_discrete) coinNoise_mean (by norm_num) coinNoise_var (fun _ ↦ Q₀)
  filter_upwards [h] with ω hω
  exact hω.1

private lemma stochastic_mean_square_eval :
    let QStar := game.regMFEQ initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one
    let κ : ℝ := 1 - Real.sqrt (Fintype.card (Σ _ : Bool, Bool) : ℝ) *
      game.mfSoftContractionModulus 4 1
    let η := robbinsMonroStrongStep κ
    let Qseq := game.stochasticMFQ initial 4 η coinNoise (fun _ ↦ 0)
    let M : ℝ := (Finset.range 17).sup' ⟨0, Finset.mem_range.mpr (by norm_num)⟩
      fun k ↦ max ‖Qseq k true - QStar‖ ‖Qseq k false - QStar‖
    let B : ℝ := 4 * ((1 + 17 / 36) * M + 1) ^ 2
    let C : ℝ := max (‖toQEuclFun (-QStar)‖ ^ 2) (B / κ ^ 2)
    ∀ n : ℕ,
      (∫ ω, ‖Qseq n ω - QStar‖ ^ 2 ∂fairCoin) ≤ C / ((n : ℝ) + 1) := by
  intro QStar κ η Qseq M B C n
  have hκ_pos : 0 < κ := sub_pos.mpr l2_modulus_lt_one
  have hκ_val : κ = 1 / 18 := by
    have hcard0 : Fintype.card (Σ s : Bool, Bool) = 4 := by decide
    have hcard : (Fintype.card (Σ s : Bool, Bool) : ℝ) = 4 := by simp [hcard0]
    dsimp [κ]
    rw [hcard, modulus_eq, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hC : ‖toQEuclFun (0 - QStar)‖ ^ 2 ≤ C := by
    simpa only [zero_sub] using le_max_left _ _
  have hB : B ≤ κ ^ 2 * C := by
    have hB_le : B / κ ^ 2 ≤ C := le_max_right _ _
    have hκ2 : 0 < κ ^ 2 := sq_pos_of_pos hκ_pos
    rwa [div_le_iff₀ hκ2, mul_comm] at hB_le
  have hM_nonneg : 0 ≤ M := by
    have h0 : max ‖Qseq 0 true - QStar‖ ‖Qseq 0 false - QStar‖ ≤ M :=
      Finset.le_sup' (fun k ↦ max ‖Qseq k true - QStar‖ ‖Qseq k false - QStar‖)
        (Finset.mem_range.mpr (by norm_num : 0 < 17))
    exact le_trans (le_max_of_le_left (norm_nonneg _)) h0
  have hQ_bound (k : ℕ) (ω : Bool) : ‖Qseq k ω - QStar‖ ≤ M := by
    induction k with
    | zero =>
      have h0 := Finset.le_sup' (fun k ↦ max ‖Qseq k true - QStar‖ ‖Qseq k false - QStar‖)
        (Finset.mem_range.mpr (by norm_num : 0 < 17))
      cases ω
      · exact (le_max_right _ _).trans h0
      · exact (le_max_left _ _).trans h0
    | succ k ih =>
      by_cases hk : k + 1 < 17
      · have hk' := Finset.le_sup' (fun j ↦ max ‖Qseq j true - QStar‖ ‖Qseq j false - QStar‖)
          (Finset.mem_range.mpr hk)
        cases ω
        · exact (le_max_right _ _).trans hk'
        · exact (le_max_left _ _).trans hk'
      · have hk16 : 16 ≤ k := by omega
        have hη0 : 0 ≤ η k := by
          dsimp [η, robbinsMonroStrongStep]
          positivity
        have hη1 : η k ≤ 1 := by
          dsimp [η, robbinsMonroStrongStep]
          rw [hκ_val, inv_le_one₀ (by positivity)]
          have : (16 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk16
          linarith
        have hξ_zero : coinNoise (k + 1 - 1) ω = 0 := by
          obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
          rfl
        have hfix : game.mfSoftBellman initial 4 QStar = QStar :=
          game.regMFE_Q_fixed initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one
        have hrew : Qseq (k + 1) ω - QStar =
            (1 - η k) • (Qseq k ω - QStar) +
              η k • (game.mfSoftBellman initial 4 (Qseq k ω) -
                game.mfSoftBellman initial 4 QStar) := by
          ext s a
          have hξk : coinNoise k ω s a = 0 := by
            have hz : coinNoise k ω = 0 := by simpa using hξ_zero
            rw [hz]
            rfl
          change (1 - η k) * Qseq k ω s a +
              η k * (game.mfSoftBellman initial 4 (Qseq k ω) s a + coinNoise k ω s a) -
              QStar s a =
            (1 - η k) * (Qseq k ω s a - QStar s a) +
              η k * (game.mfSoftBellman initial 4 (Qseq k ω) s a -
                game.mfSoftBellman initial 4 QStar s a)
          have hfx : game.mfSoftBellman initial 4 QStar s a = QStar s a :=
            congrFun (congrFun hfix s) a
          rw [hξk, hfx]
          ring
        have hT : ‖game.mfSoftBellman initial 4 (Qseq k ω) -
            game.mfSoftBellman initial 4 QStar‖ ≤ (17 / 36 : ℝ) * ‖Qseq k ω - QStar‖ := by
          simpa only [modulus_eq] using game.norm_mfSoftBellman_sub_le (τ := 4) (Lc := 1)
            initial_mem (by norm_num) (by norm_num) coupling_lip (Qseq k ω) QStar
        have h1η : 0 ≤ 1 - η k := sub_nonneg.mpr hη1
        calc
          ‖Qseq (k + 1) ω - QStar‖ ≤
              ‖(1 - η k) • (Qseq k ω - QStar)‖ +
                ‖η k • (game.mfSoftBellman initial 4 (Qseq k ω) -
                  game.mfSoftBellman initial 4 QStar)‖ := by
            rw [hrew]; exact norm_add_le _ _
          _ = (1 - η k) * ‖Qseq k ω - QStar‖ +
                η k * ‖game.mfSoftBellman initial 4 (Qseq k ω) -
                  game.mfSoftBellman initial 4 QStar‖ := by
            rw [norm_smul, Real.norm_of_nonneg h1η, norm_smul, Real.norm_of_nonneg hη0]
          _ ≤ (1 - η k) * ‖Qseq k ω - QStar‖ + η k * ((17 / 36 : ℝ) * ‖Qseq k ω - QStar‖) := by
            gcongr
          _ ≤ (1 - η k) * M + η k * ((17 / 36 : ℝ) * M) := by
            have h1 : (1 - η k) * ‖Qseq k ω - QStar‖ ≤ (1 - η k) * M :=
              mul_le_mul_of_nonneg_left ih h1η
            have h2 : η k * ((17 / 36 : ℝ) * ‖Qseq k ω - QStar‖) ≤ η k * ((17 / 36 : ℝ) * M) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ih (by norm_num)) hη0
            linarith
          _ = M - (19 / 36 : ℝ) * η k * M := by ring
          _ ≤ M := by
            have hsub : 0 ≤ (19 / 36 : ℝ) * η k * M := by positivity
            linarith
  have hB_bound (k : ℕ) : (∫ ω, ‖toQEuclFun
      (Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω)‖ ^ 2 ∂fairCoin) ≤ B := by
    have hpt (ω : Bool) :
        ‖toQEuclFun (Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω)‖ ^ 2 ≤
          B := by
      have hcard0 : Fintype.card (Σ s : Bool, Bool) = 4 := by decide
      have hcard : (Fintype.card (Σ s : Bool, Bool) : ℝ) = 4 := by simp [hcard0]
      have hsq := norm_toQEuclFun_sq_le
        (Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω)
      rw [hcard] at hsq
      have hfix : game.mfSoftBellman initial 4 QStar = QStar :=
        game.regMFE_Q_fixed initial_mem (by norm_num) (by norm_num) coupling_lip modulus_lt_one
      have hdiff_rew : Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω =
          (Qseq k ω - QStar) -
            (game.mfSoftBellman initial 4 (Qseq k ω) - game.mfSoftBellman initial 4 QStar) -
            coinNoise k ω := by
        ext s a
        have hfx : game.mfSoftBellman initial 4 QStar s a = QStar s a :=
          congrFun (congrFun hfix s) a
        change Qseq k ω s a - game.mfSoftBellman initial 4 (Qseq k ω) s a - coinNoise k ω s a =
          (Qseq k ω s a - QStar s a) -
            (game.mfSoftBellman initial 4 (Qseq k ω) s a - game.mfSoftBellman initial 4 QStar s a) -
            coinNoise k ω s a
        rw [hfx]
        ring
      have hT : ‖game.mfSoftBellman initial 4 (Qseq k ω) -
          game.mfSoftBellman initial 4 QStar‖ ≤ (17 / 36 : ℝ) * ‖Qseq k ω - QStar‖ := by
        simpa only [modulus_eq] using game.norm_mfSoftBellman_sub_le (τ := 4) (Lc := 1)
          initial_mem (by norm_num) (by norm_num) coupling_lip (Qseq k ω) QStar
      have hξ_le : ‖coinNoise k ω‖ ≤ 1 := by
        cases k with
        | zero =>
          rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro s
          rw [pi_norm_le_iff_of_nonneg (by norm_num)]
          intro a
          cases ω <;> norm_num [coinNoise]
        | succ _ => simp [coinNoise]
      have hlin : ‖Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω‖ ≤
          (1 + 17 / 36 : ℝ) * M + 1 := by
        calc
          ‖Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω‖ =
              ‖(Qseq k ω - QStar) -
                (game.mfSoftBellman initial 4 (Qseq k ω) - game.mfSoftBellman initial 4 QStar) -
                coinNoise k ω‖ := by rw [hdiff_rew]
          _ ≤ ‖(Qseq k ω - QStar) -
                (game.mfSoftBellman initial 4 (Qseq k ω) -
                  game.mfSoftBellman initial 4 QStar)‖ + ‖coinNoise k ω‖ := norm_sub_le _ _
          _ ≤ (‖Qseq k ω - QStar‖ +
                ‖game.mfSoftBellman initial 4 (Qseq k ω) -
                  game.mfSoftBellman initial 4 QStar‖) + ‖coinNoise k ω‖ := by
            gcongr; exact norm_sub_le _ _
          _ ≤ (M + (17 / 36 : ℝ) * M) + 1 := by
            have h1 := hQ_bound k ω
            have h2 := hT.trans (mul_le_mul_of_nonneg_left h1 (by norm_num))
            linarith
          _ = (1 + 17 / 36 : ℝ) * M + 1 := by ring
      have hpow : ‖Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω‖ ^ 2 ≤
          ((1 + 17 / 36 : ℝ) * M + 1) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hlin 2
      have h4 : 4 * ‖Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω‖ ^ 2 ≤
          B := by
        dsimp [B]
        nlinarith
      exact hsq.trans h4
    calc
      (∫ ω, ‖toQEuclFun
          (Qseq k ω - game.mfSoftBellman initial 4 (Qseq k ω) - coinNoise k ω)‖ ^ 2 ∂fairCoin) ≤
          ∫ _ : Bool, B ∂fairCoin :=
        integral_mono (Integrable.of_finite) (integrable_const B) hpt
      _ = B := by
        rw [integral_const, smul_eq_mul, Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  have hmeas (k : ℕ) : StronglyMeasurable[coinFiltration (k + 1)] (coinNoise k) := by
    have htop : coinFiltration (k + 1) = ⊤ := by simp [coinFiltration]
    rw [htop]
    exact (measurable_from_top (f := coinNoise k)).stronglyMeasurable
  exact game.stochasticMFQ_mean_square_rate initial_mem (by norm_num) (by norm_num)
    coupling_lip l2_modulus_lt_one modulus_lt_one hC hB
    hmeas (fun _ ↦ Integrable.of_finite) coinNoise_mean (fun _ ↦ MemLp.of_discrete)
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) hB_bound n

end OptimizationDynamicsTest.MeanFieldQLearning
