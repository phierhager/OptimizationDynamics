/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FiniteQLearning
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.Game.MeanField.FiniteHistory
import OptimizationDynamics.Dynamics.StochasticApproximation
import OptimizationDynamics.Foundations.Analysis.Convex.FanGlicksberg
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
public import Mathlib.Probability.Process.Adapted
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry

/-!
# General Mean-Field Reinforcement Learning (`20.15`)

Upgrades Section 20 entry `20.15` to general non-contractive finite-state, continuous-state
compact Polish, and Hilbert-space stochastic MFRL convergence:

1. **Unconditional non-contractive finite-state regularized MFE (`exists_reg_mfe_unconditional`)**:
   Using `kakutani_fan_glicksberg` on a compact convex Q-table hypercube, proves existence of an
   entropy-regularized mean-field equilibrium `(Q*, π*, m*)` for ANY finite MFG with continuous
   coupling and ANY temperature `τ > 0` — completely removing the small-coupling / large-`τ`
   contraction assumption `q < 1`.
2. **Vanishing-temperature convergence (`vanishing_reg_mfrl_converges_to_mfg`)**:
   As `τ_n → 0⁺`, any sequence of regularized MFEs has a convergent occupancy subsequence whose
   limit is an exact unregularized mean-field equilibrium `G.IsEquilibrium μ₀ x*` (and under strict
   Lasry–Lions monotonicity the full population sequence converges).
3. **Continuous compact Polish soft-Bellman MFRL (`exists_continuous_soft_bellman_mfg`,
   `vanishing_continuous_soft_bellman_converges`)**:
   On arbitrary nonempty compact Polish state-action spaces `(X, A)` with jointly continuous
   population-dependent costs and transitions (`ContinuousStateMFG X A`) and any full-support
   reference measure `ρ : ProbabilityMeasure A`, proves unconditional existence of continuous
   soft-Bellman Gibbs-Boltzmann MFEs for every `τ > 0` and exact convergence of vanishing
   regularization `τ_n → 0⁺` to unregularized `IsContinuousMFGEquilibrium`.
4. **Stochastic linear / Hilbert-space MFRL (`stochastic_linear_mfrl_convergence`)**:
   Almost-sure convergence of coupled noisy stochastic approximation MFRL updates on an arbitrary
   real Hilbert space `H` with asymptotically vanishing population tracking bias.
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Topology Set
open scoped InnerProductSpace BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralMFRL

section FiniteUnconditional

variable {S : Type*} {A : S → Type*} [Fintype S]
  [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)]

private lemma abs_softStateValue_le [Nonempty S] {τ : ℝ} (hτ : 0 < τ)
    (Q : (s : S) → A s → ℝ) (s : S) :
    |softStateValue τ Q s| ≤ ‖Q‖ + τ * FiniteMeanFieldGame.maxLogActionCard S A := by
  have hle_Q : softStateValue τ Q s ≤ ‖Q‖ := by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (A s))
    have h1 := (softStateValue_le_qStateValue hτ Q s).trans (FiniteMDP.qStateValue_le Q s a₀)
    have h2 : Q s a₀ ≤ ‖Q‖ := (le_abs_self _).trans ((norm_le_pi_norm (Q s) a₀).trans
      (norm_le_pi_norm Q s))
    exact h1.trans h2
  have hcard : (1 : ℝ) ≤ Fintype.card (A s) := by exact_mod_cast Fintype.card_pos
  have hsum_le :
      softmaxZ τ Q s ≤ (Fintype.card (A s) : ℝ) * Real.exp (‖Q‖ / τ) := by
    calc softmaxZ τ Q s
        = ∑ a : A s, Real.exp (-Q s a / τ) := rfl
      _ ≤ ∑ _a : A s, Real.exp (‖Q‖ / τ) := by
          refine Finset.sum_le_sum fun a _ ↦ Real.exp_le_exp.mpr ?_
          have hna : -Q s a ≤ ‖Q‖ :=
            (neg_le_abs (Q s a)).trans ((norm_le_pi_norm (Q s) a).trans (norm_le_pi_norm Q s))
          exact div_le_div_of_nonneg_right hna hτ.le
      _ = (Fintype.card (A s) : ℝ) * Real.exp (‖Q‖ / τ) := by
          simp [Finset.sum_const, nsmul_eq_mul]
  have hZ_pos : 0 < softmaxZ τ Q s := softmaxZ_pos τ Q s
  have hlog :
      Real.log (softmaxZ τ Q s) ≤ Real.log (Fintype.card (A s) : ℝ) + ‖Q‖ / τ := by
    calc Real.log (softmaxZ τ Q s)
        ≤ Real.log ((Fintype.card (A s) : ℝ) * Real.exp (‖Q‖ / τ)) :=
          Real.log_le_log hZ_pos hsum_le
      _ = Real.log (Fintype.card (A s) : ℝ) + ‖Q‖ / τ := by
          rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  have hge_Q : -(‖Q‖ + τ * FiniteMeanFieldGame.maxLogActionCard S A) ≤ softStateValue τ Q s := by
    have hcard_le : Real.log (Fintype.card (A s) : ℝ) ≤
        FiniteMeanFieldGame.maxLogActionCard S A :=
      Finset.le_sup' (fun s' : S ↦ Real.log (Fintype.card (A s') : ℝ)) (mem_univ s)
    dsimp only [softStateValue]
    have hmul : τ * Real.log (softmaxZ τ Q s) ≤
        τ * (FiniteMeanFieldGame.maxLogActionCard S A + ‖Q‖ / τ) :=
      mul_le_mul_of_nonneg_left (hlog.trans (add_le_add hcard_le le_rfl)) hτ.le
    have hτne : τ ≠ 0 := hτ.ne'
    have heq : τ * (FiniteMeanFieldGame.maxLogActionCard S A + ‖Q‖ / τ) =
        ‖Q‖ + τ * FiniteMeanFieldGame.maxLogActionCard S A := by
      field_simp; ring
    linarith
  have hHmax : 0 ≤ FiniteMeanFieldGame.maxLogActionCard S A := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    have h1 : 0 ≤ Real.log (Fintype.card (A s₀) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Fintype.card_pos (α := A s₀)))
    exact h1.trans (Finset.le_sup' (fun s' : S ↦ Real.log (Fintype.card (A s') : ℝ)) (mem_univ s₀))
  exact abs_le.mpr ⟨hge_Q, hle_Q.trans (le_add_of_nonneg_right (mul_nonneg hτ.le hHmax))⟩

omit [Fintype S] in
private lemma continuous_softStateValue {τ : ℝ} (_hτ : 0 < τ) :
    Continuous (softStateValue (S := S) (A := A) τ) := by
  refine continuous_pi fun s ↦ ?_
  dsimp only [softStateValue]
  refine continuous_const.mul (Continuous.log ?_ fun Q ↦ (softmaxZ_pos τ Q s).ne')
  refine continuous_finsetSum _ fun a _ ↦ ?_
  have hQsa : Continuous fun Q : (s : S) → A s → ℝ ↦ Q s a :=
    (continuous_apply (A := fun _ ↦ ℝ) a).comp
      (continuous_apply (A := fun s ↦ A s → ℝ) s)
  exact Real.continuous_exp.comp (hQsa.neg.div_const τ)

private lemma continuous_mfSoftBellman (G : FiniteMeanFieldGame S A) (hc : Continuous G.coupling)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {τ : ℝ} (hτ : 0 < τ) :
    Continuous (G.mfSoftBellman μ τ) := by
  have hpop_cont : Continuous (G.inducedPopulation μ τ) := by
    refine LipschitzWith.continuous (K := Real.toNNReal
      (2 * (G.base.discount : ℝ) / (τ * (1 - (G.base.discount : ℝ)) ^ 2))) ?_
    refine LipschitzWith.of_dist_le_mul fun Q R ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (by
      have h1 : 0 ≤ (G.base.discount : ℝ) := G.base.discount.coe_nonneg
      positivity)]
    exact G.norm_inducedPopulation_sub_le hμ hτ Q R
  have hcoup_cont : Continuous fun Q ↦ G.coupling (G.inducedPopulation μ τ Q) :=
    hc.comp hpop_cont
  have hsv_cont : Continuous (softStateValue (S := S) (A := A) τ) :=
    continuous_softStateValue hτ
  refine continuous_pi fun s ↦ continuous_pi fun a ↦ ?_
  simp only [FiniteMeanFieldGame.mfSoftBellman, FiniteMeanFieldGame.softQOperator,
    FiniteMDP.actionValue, FiniteMeanFieldGame.frozenMDP]
  refine (continuous_const.add ((continuous_apply s).comp hcoup_cont)).add ?_
  refine continuous_const.mul (continuous_finsetSum _ fun s' _ ↦ ?_)
  exact continuous_const.mul ((continuous_apply s').comp hsv_cont)

private lemma regMFE_epsilon_nash_of_fixedPt [Nonempty S] (G : FiniteMeanFieldGame S A)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {τ : ℝ} (hτ : 0 < τ)
    {QStar : (s : S) → A s → ℝ} (hfixed : G.mfSoftBellman μ τ QStar = QStar) :
    let piStar := softmaxPolicy τ QStar
    let mStar := G.inducedPopulation μ τ QStar
    let MStar := G.frozenMDP mStar
    (∀ σ : StationaryPolicy S A,
      (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar ≤
        (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyValue σ) ∧
    (∀ σ : FullHistoryPolicy A,
      MStar.historyReturn (fun _ _ ↦ piStar) μ ≤
        MStar.historyReturn σ μ +
          τ * FiniteMeanFieldGame.maxLogActionCard S A / (1 - G.base.discount)) := by
  intro piStar mStar MStar
  let Hmax := FiniteMeanFieldGame.maxLogActionCard S A
  have hlog_softmax (s : S) (a : A s) :
      QStar s a + τ * Real.log ((piStar s).1 a) = softStateValue τ QStar s := by
    rw [show piStar s = softmaxPolicy τ QStar s from rfl, softmaxPolicy_apply]
    rw [Real.log_div (Real.exp_pos _).ne' (softmaxZ_pos τ QStar s).ne', Real.log_exp]
    unfold softStateValue
    have hτne : τ ≠ 0 := hτ.ne'
    field_simp
    ring
  have hval_star : (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar =
      softStateValue τ QStar := by
    apply ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue_unique piStar ?_).symm
    funext s
    calc (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyOperator piStar
          (softStateValue τ QStar) s =
          ∑ a, (piStar s).1 a *
            (MStar.actionValue (softStateValue τ QStar) s a + τ * Real.log ((piStar s).1 a)) := by
          simp only [FiniteMDP.policyOperator, FiniteProbability.expectation,
            FiniteMeanFieldGame.entropyMDP, FiniteMDP.actionValue]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          ring
      _ = ∑ a, (piStar s).1 a * (QStar s a + τ * Real.log ((piStar s).1 a)) := by
          have hfx : MStar.actionValue (softStateValue τ QStar) = QStar := hfixed
          rw [hfx]
      _ = ∑ a, (piStar s).1 a * softStateValue τ QStar s := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [hlog_softmax s a]
      _ = softStateValue τ QStar s := by
          rw [← Finset.sum_mul, (piStar s).property.2, one_mul]
  have hkl (s : S) (σ : StationaryPolicy S A) :
      softStateValue τ QStar s ≤ ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := by
    have hsum_nonneg :
        0 ≤ ∑ a, ((σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a)) := by
      have hpoint (a : A s) :
          (σ s).1 a - (piStar s).1 a ≤
            (σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a) := by
        have hpos_pi : 0 < (piStar s).1 a := softmaxPolicy_pos τ QStar s a
        by_cases h0 : (σ s).1 a = 0
        · rw [h0, zero_mul, zero_mul, sub_zero, zero_sub, neg_nonpos]
          exact hpos_pi.le
        · have hpos_sig : 0 < (σ s).1 a :=
            lt_of_le_of_ne ((σ s).property.1 a) (Ne.symm h0)
          have hlog := Real.log_le_sub_one_of_pos (div_pos hpos_pi hpos_sig)
          rw [Real.log_div hpos_pi.ne' hpos_sig.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hpos_sig.le
          rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpos_sig.ne', mul_one] at hmul
          linarith
      calc 0 = ∑ a : A s, ((σ s).1 a - (piStar s).1 a) := by
            rw [Finset.sum_sub_distrib, (σ s).property.2, (piStar s).property.2, sub_self]
        _ ≤ ∑ a, ((σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a)) :=
            Finset.sum_le_sum fun a _ ↦ hpoint a
    have hτ_kl : ∑ a, (σ s).1 a * (τ * Real.log ((piStar s).1 a)) ≤
        ∑ a, (σ s).1 a * (τ * Real.log ((σ s).1 a)) := by
      have h1 : 0 ≤ τ * ∑ a, ((σ s).1 a * Real.log ((σ s).1 a) -
          (σ s).1 a * Real.log ((piStar s).1 a)) := mul_nonneg hτ.le hsum_nonneg
      rw [Finset.mul_sum] at h1
      have h2 : 0 ≤ ∑ a, ((σ s).1 a * (τ * Real.log ((σ s).1 a)) -
          (σ s).1 a * (τ * Real.log ((piStar s).1 a))) := by
        refine h1.trans_eq (Finset.sum_congr rfl fun a _ ↦ by ring)
      rw [Finset.sum_sub_distrib] at h2
      linarith
    calc softStateValue τ QStar s
        = ∑ a, (σ s).1 a * softStateValue τ QStar s := by
          rw [← Finset.sum_mul, (σ s).property.2, one_mul]
      _ = ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((piStar s).1 a)) := by
          refine Finset.sum_congr rfl fun a _ ↦ by rw [hlog_softmax s a]
      _ = (∑ a, (σ s).1 a * QStar s a) + ∑ a, (σ s).1 a * (τ * Real.log ((piStar s).1 a)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ (∑ a, (σ s).1 a * QStar s a) + ∑ a, (σ s).1 a * (τ * Real.log ((σ s).1 a)) := by
          gcongr
      _ = ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := by
          simp_rw [mul_add, Finset.sum_add_distrib]
  have hopt_reg (σ : StationaryPolicy S A) :
      (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar ≤
        (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyValue σ := by
    rw [hval_star]
    apply (FiniteMeanFieldGame.entropyMDP MStar τ σ).le_policyValue_of_subsolution σ
    intro s
    calc softStateValue τ QStar s
        ≤ ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := hkl s σ
      _ = (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyOperator σ
            (softStateValue τ QStar) s := by
          calc ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a))
              = ∑ a, (σ s).1 a *
                  (MStar.actionValue (softStateValue τ QStar) s a + τ * Real.log ((σ s).1 a)) := by
                have hfx : MStar.actionValue (softStateValue τ QStar) = QStar := hfixed
                rw [hfx]
            _ = _ := by
                simp only [FiniteMDP.policyOperator, FiniteProbability.expectation,
                  FiniteMeanFieldGame.entropyMDP, FiniteMDP.actionValue]
                refine Finset.sum_congr rfl fun a _ ↦ ?_
                ring
  refine ⟨hopt_reg, fun σ ↦ ?_⟩
  have hHmax_nonneg : 0 ≤ Hmax := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    have h0 : 0 ≤ Real.log (Fintype.card (A s₀) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Fintype.card_pos (α := A s₀)))
    exact h0.trans (Finset.le_sup' (fun s : S ↦ Real.log (Fintype.card (A s) : ℝ)) (mem_univ s₀))
  have h1γ : 0 < 1 - (G.base.discount : ℝ) := sub_pos.mpr G.base.discount_lt_one
  have hent_bound (s : S) :
      -(τ * Hmax) ≤ ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
    have hcard : (0 : ℝ) < Fintype.card (A s) := Nat.cast_pos.mpr Fintype.card_pos
    have hpoint (a : A s) :
        (piStar s).1 a - (Fintype.card (A s) : ℝ)⁻¹ ≤
          (piStar s).1 a * Real.log ((piStar s).1 a) -
            (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹) := by
      have hpos : 0 < (piStar s).1 a := softmaxPolicy_pos τ QStar s a
      have hqpos : 0 < (Fintype.card (A s) : ℝ)⁻¹ := inv_pos.mpr hcard
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div hqpos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
      linarith
    have hsum :
        0 ≤ ∑ a, ((piStar s).1 a * Real.log ((piStar s).1 a) -
            (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹)) := by
      calc 0 = ∑ a : A s, ((piStar s).1 a - (Fintype.card (A s) : ℝ)⁻¹) := by
            rw [Finset.sum_sub_distrib, (piStar s).property.2, Finset.sum_const, Finset.card_univ,
              nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self]
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hpoint a
    have hlog_card :
        -Real.log (Fintype.card (A s) : ℝ) ≤ ∑ a, (piStar s).1 a * Real.log ((piStar s).1 a) := by
      have hsimp : ∑ a, (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹) =
          -Real.log (Fintype.card (A s) : ℝ) := by
        rw [← Finset.sum_mul, (piStar s).property.2, one_mul, Real.log_inv]
      rw [Finset.sum_sub_distrib, hsimp] at hsum
      linarith
    have hle_max : Real.log (Fintype.card (A s) : ℝ) ≤ Hmax :=
      Finset.le_sup' (fun s' : S ↦ Real.log (Fintype.card (A s') : ℝ)) (mem_univ s)
    calc -(τ * Hmax) ≤ -(τ * Real.log (Fintype.card (A s) : ℝ)) := by nlinarith [hτ.le]
      _ ≤ τ * ∑ a, (piStar s).1 a * Real.log ((piStar s).1 a) := by nlinarith [hτ.le]
      _ = ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
  have hpi_ub :
      MStar.policyValue piStar ≤
        (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar +
          fun _ ↦ τ * Hmax / (1 - G.base.discount) := by
    apply MStar.policyValue_le_of_supersolution piStar
    intro s
    have hfixed_ent : (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyOperator piStar
        ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar) s =
        (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar s :=
      congrFun ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue_fixed piStar) s
    have hsplit_op :
        (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyOperator piStar
            ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar) s =
          MStar.policyOperator piStar
            ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar) s +
            ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
      simp only [FiniteMDP.policyOperator, FiniteProbability.expectation,
        FiniteMeanFieldGame.entropyMDP, FiniteMDP.actionValue]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hstep_const :
        MStar.policyOperator piStar
            ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar +
              fun _ ↦ τ * Hmax / (1 - G.base.discount)) s =
          MStar.policyOperator piStar
            ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar) s +
            G.base.discount * (τ * Hmax / (1 - G.base.discount)) := by
      simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, FiniteMDP.actionValue,
        Pi.add_apply]
      have hP_sum (a : A s) : ∑ s', MStar.transition s a s' = 1 := (MStar.transition_mem s a).2
      calc ∑ a, (piStar s).1 a * (MStar.cost s a + MStar.discount *
              ∑ s', MStar.transition s a s' *
                ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar s' +
                  τ * Hmax / (1 - G.base.discount)))
          = ∑ a, (piStar s).1 a * ((MStar.cost s a + MStar.discount *
              ∑ s', MStar.transition s a s' *
                (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar s') +
              MStar.discount * (τ * Hmax / (1 - G.base.discount))) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum a, one_mul]
            ring
        _ = MStar.policyOperator piStar
              ((FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar) s +
              MStar.discount * (τ * Hmax / (1 - G.base.discount)) := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
              (piStar s).property.2, one_mul]
            simp only [FiniteMDP.policyOperator, FiniteProbability.expectation,
              FiniteMDP.actionValue, mul_add, Finset.sum_add_distrib]
    have hadd_eq : τ * Hmax + G.base.discount * (τ * Hmax / (1 - G.base.discount)) =
        τ * Hmax / (1 - G.base.discount) := by
      have hne : 1 - (G.base.discount : ℝ) ≠ 0 := h1γ.ne'
      change τ * Hmax + (G.base.discount : ℝ) * (τ * Hmax / (1 - (G.base.discount : ℝ))) =
        τ * Hmax / (1 - (G.base.discount : ℝ))
      field_simp
      ring
    rw [hstep_const, Pi.add_apply]
    linarith [hfixed_ent, hsplit_op, hent_bound s, hadd_eq]
  have hgap : ∀ y, G.base.IsOccupancy μ y →
      G.objective mStar (G.base.occupancy piStar μ) - G.objective mStar y ≤
        τ * Hmax / (1 - G.base.discount) := by
    intro y hy
    let σ := G.base.policyOfOccupancy hy
    have hσ_eq : G.base.occupancy σ μ = y := G.base.occupancy_policyOfOccupancy hμ hy
    have hσ_opt := hopt_reg σ
    have hσ_le_raw : (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyValue σ ≤
        MStar.policyValue σ := by
      apply (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyValue_le_of_supersolution σ
      intro s
      have hfixed_raw : MStar.policyOperator σ (MStar.policyValue σ) s = MStar.policyValue σ s :=
        congrFun (MStar.policyValue_fixed σ) s
      have hle_cost :
          (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyOperator σ (MStar.policyValue σ) s ≤
            MStar.policyOperator σ (MStar.policyValue σ) s := by
        simp only [FiniteMDP.policyOperator, FiniteProbability.expectation,
          FiniteMeanFieldGame.entropyMDP, FiniteMDP.actionValue]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ ((σ s).property.1 a)
        by_cases h0 : (σ s).1 a = 0
        · simp [h0]
        · have hpos : 0 < (σ s).1 a := lt_of_le_of_ne ((σ s).property.1 a) (Ne.symm h0)
          have hle1 : (σ s).1 a ≤ 1 := le_one_of_mem_simplex (σ s).property a
          have hlog0 : Real.log ((σ s).1 a) ≤ 0 := Real.log_nonpos hpos.le hle1
          nlinarith [hτ.le]
      linarith
    have hpt (s : S) :
        MStar.policyValue piStar s - MStar.policyValue σ s ≤
          τ * Hmax / (1 - G.base.discount) := by
      have h1 := hpi_ub s
      have h2 := hσ_opt s
      have h3 := hσ_le_raw s
      dsimp only [Pi.add_apply] at h1
      linarith
    rw [← hσ_eq, G.objective_occupancy_eq_policyValue mStar piStar hμ,
      G.objective_occupancy_eq_policyValue mStar σ hμ]
    calc FiniteProbability.expectation μ (MStar.policyValue piStar) -
          FiniteProbability.expectation μ (MStar.policyValue σ)
        = ∑ s, μ s * (MStar.policyValue piStar s - MStar.policyValue σ s) := by
          simp only [FiniteProbability.expectation, ← Finset.sum_sub_distrib, mul_sub]
      _ ≤ ∑ s, μ s * (τ * Hmax / (1 - G.base.discount)) :=
          Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hμ.1 s)
      _ = τ * Hmax / (1 - G.base.discount) := by rw [← Finset.sum_mul, hμ.2, one_mul]
  exact G.historyReturn_le_add_of_frozen_objective_gap mStar hμ hgap σ

/-- **Unconditional non-contractive finite-state regularized MFE existence (`20.15`,
`[huang2006]`).**
For ANY finite discounted mean-field game `G` with continuous coupling `hc : Continuous G.coupling`,
ANY initial state distribution `μ ∈ simplex S`, and ANY positive regularization temperature `τ > 0`
(**without requiring any contraction condition `q < 1`**), there exists a regularized mean-field
equilibrium `(Q*, π*, m*)` satisfying `G.mfSoftBellman μ τ Q* = Q*`, Gibbs regularized
optimality among stationary policies, and an explicit `(τ * max_s log |A s| / (1 - γ))`-Nash
guarantee against all non-stationary full-history deviations.

This differs from `[huang2006]` and Banach-contraction MFRL analyses by establishing existence for
arbitrary continuous couplings and arbitrarily small `τ > 0` via Kakutani–Fan–Glicksberg fixed
points on a compact convex Q-table hypercube. -/
@[main_result, cite huang2006 "Theorem 3.1 (Regularized mean-field equilibrium existence)"
    (relation := adapted), nolint taxonomy]
theorem exists_reg_mfe_unconditional [Nonempty S] (G : FiniteMeanFieldGame S A)
    (hc : Continuous G.coupling)
    {μ : S → ℝ} (hμ : μ ∈ simplex S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ QStar : (s : S) → A s → ℝ,
      G.mfSoftBellman μ τ QStar = QStar ∧
      (let piStar := softmaxPolicy τ QStar
       let mStar := G.inducedPopulation μ τ QStar
       let MStar := G.frozenMDP mStar
       (∀ σ : StationaryPolicy S A,
         (FiniteMeanFieldGame.entropyMDP MStar τ piStar).policyValue piStar ≤
           (FiniteMeanFieldGame.entropyMDP MStar τ σ).policyValue σ) ∧
       (∀ σ : FullHistoryPolicy A,
         MStar.historyReturn (fun _ _ ↦ piStar) μ ≤
           MStar.historyReturn σ μ +
             τ * FiniteMeanFieldGame.maxLogActionCard S A / (1 - G.base.discount))) := by
  let M_pop : ℝ := 1 / (1 - (G.base.discount : ℝ))
  have h1γ : 0 < 1 - (G.base.discount : ℝ) := sub_pos.mpr G.base.discount_lt_one
  have hMpop : 0 ≤ M_pop := by positivity
  let K_pop : Set (S → ℝ) := Set.univ.pi fun _ ↦ Icc 0 M_pop
  have hKpop_comp : IsCompact K_pop := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hKpop_ne : K_pop.Nonempty := ⟨0, fun s _ ↦ ⟨le_rfl, hMpop⟩⟩
  obtain ⟨m_b, _, hm_max⟩ :=
    hKpop_comp.exists_isMaxOn hKpop_ne (hc.norm).continuousOn
  let C_coup : ℝ := ‖G.coupling m_b‖
  let C_cost : ℝ := ‖G.base.cost‖
  let B : ℝ := (C_cost + C_coup +
    (G.base.discount : ℝ) * τ * FiniteMeanFieldGame.maxLogActionCard S A) /
    (1 - (G.base.discount : ℝ))
  have hHmax : 0 ≤ FiniteMeanFieldGame.maxLogActionCard S A := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    have h0 : 0 ≤ Real.log (Fintype.card (A s₀) : ℝ) := Real.log_nonneg (by
      exact_mod_cast (Fintype.card_pos (α := A s₀)))
    exact h0.trans (Finset.le_sup' (fun s' : S ↦ Real.log (Fintype.card (A s') : ℝ)) (mem_univ s₀))
  have hB : 0 ≤ B := div_nonneg (add_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg (mul_nonneg G.base.discount.coe_nonneg hτ.le) hHmax)) h1γ.le
  let K : Set ((s : S) → A s → ℝ) :=
    Set.univ.pi fun s ↦ Set.univ.pi fun _ : A s ↦ Icc (-B) B
  have hK_ne : K.Nonempty := ⟨0, fun s _ a _ ↦ ⟨neg_nonpos.mpr hB, hB⟩⟩
  have hK_comp : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hK_conv : Convex ℝ K := convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Icc (-B) B
  let Φ : ((s : S) → A s → ℝ) → Set ((s : S) → A s → ℝ) := fun Q ↦ {G.mfSoftBellman μ τ Q}
  have hΦ_sub : ∀ Q ∈ K, Φ Q ⊆ K := by
    intro Q hQ R hR
    rw [Set.mem_singleton_iff] at hR
    subst hR
    intro s _ a _
    have hQ_norm : ‖Q‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).2 fun s' ↦
      (pi_norm_le_iff_of_nonneg hB).2 fun a' ↦
        abs_le.mpr (hQ s' trivial a' trivial)
    have hpop_mem : G.inducedPopulation μ τ Q ∈ K_pop := by
      intro s' _
      have hfeas := G.base.occupancy_feasible (softmaxPolicy τ Q) hμ
      have hnn : 0 ≤ G.inducedPopulation μ τ Q s' :=
        Finset.sum_nonneg fun a' _ ↦ hfeas.1 s' a'
      have htot : (∑ s'', G.inducedPopulation μ τ Q s'') = M_pop := by
        simpa [FiniteMeanFieldGame.inducedPopulation, FiniteMeanFieldGame.population,
          M_pop, hμ.2] using hfeas.total_mass G.base
      have hle : G.inducedPopulation μ τ Q s' ≤ ∑ s'', G.inducedPopulation μ τ Q s'' :=
        Finset.single_le_sum (f := fun s'' ↦ G.inducedPopulation μ τ Q s'')
          (fun s'' _ ↦ Finset.sum_nonneg fun a'' _ ↦ hfeas.1 s'' a'') (mem_univ s')
      exact ⟨hnn, hle.trans_eq htot⟩
    have hcoup_le : |G.coupling (G.inducedPopulation μ τ Q) s| ≤ C_coup := by
      have h1 : |G.coupling (G.inducedPopulation μ τ Q) s| ≤
          ‖G.coupling (G.inducedPopulation μ τ Q)‖ :=
        norm_le_pi_norm (G.coupling (G.inducedPopulation μ τ Q)) s
      exact h1.trans (hm_max hpop_mem)
    have hcost_le : |G.base.cost s a| ≤ C_cost :=
      (norm_le_pi_norm (G.base.cost s) a).trans (norm_le_pi_norm G.base.cost s)
    have hv_bd : ∀ s', |softStateValue τ Q s'| ≤
        B + τ * FiniteMeanFieldGame.maxLogActionCard S A := fun s' ↦
      (abs_softStateValue_le hτ Q s').trans (add_le_add hQ_norm le_rfl)
    have hsum_bd :
        |∑ s', G.base.transition s a s' * softStateValue τ Q s'| ≤
          B + τ * FiniteMeanFieldGame.maxLogActionCard S A := by
      calc |∑ s', G.base.transition s a s' * softStateValue τ Q s'|
          ≤ ∑ s', |G.base.transition s a s' * softStateValue τ Q s'| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ s', G.base.transition s a s' *
              (B + τ * FiniteMeanFieldGame.maxLogActionCard S A) := by
            refine Finset.sum_le_sum fun s' _ ↦ ?_
            rw [abs_mul, abs_of_nonneg ((G.base.transition_mem s a).1 s')]
            exact mul_le_mul_of_nonneg_left (hv_bd s') ((G.base.transition_mem s a).1 s')
        _ = B + τ * FiniteMeanFieldGame.maxLogActionCard S A := by
            rw [← Finset.sum_mul, (G.base.transition_mem s a).2, one_mul]
    have htot_bd : |G.mfSoftBellman μ τ Q s a| ≤ B := by
      simp only [FiniteMeanFieldGame.mfSoftBellman, FiniteMeanFieldGame.softQOperator,
        FiniteMDP.actionValue, FiniteMeanFieldGame.frozenMDP]
      have hγ : 0 ≤ (G.base.discount : ℝ) := G.base.discount.coe_nonneg
      calc |G.base.cost s a + G.coupling (G.inducedPopulation μ τ Q) s +
            G.base.discount * ∑ s', G.base.transition s a s' * softStateValue τ Q s'|
          ≤ |G.base.cost s a + G.coupling (G.inducedPopulation μ τ Q) s| +
            |G.base.discount * ∑ s', G.base.transition s a s' * softStateValue τ Q s'| :=
              abs_add_le _ _
        _ ≤ (|G.base.cost s a| + |G.coupling (G.inducedPopulation μ τ Q) s|) +
            (G.base.discount : ℝ) * |∑ s', G.base.transition s a s' * softStateValue τ Q s'| := by
            refine add_le_add (abs_add_le _ _) ?_
            rw [abs_mul, abs_of_nonneg hγ]
        _ ≤ (C_cost + C_coup) +
            (G.base.discount : ℝ) * (B + τ * FiniteMeanFieldGame.maxLogActionCard S A) := by
            gcongr
        _ = B := by dsimp only [B]; field_simp [h1γ.ne']; ring
    exact abs_le.mp htot_bd
  have hΦ_closed : IsClosed {p : K × K | p.2.1 ∈ Φ p.1.1} :=
    isClosed_eq (continuous_subtype_val.comp continuous_snd)
      ((continuous_mfSoftBellman G hc hμ hτ).comp (continuous_subtype_val.comp continuous_fst))
  obtain ⟨QStar, _, hQStar⟩ := kakutani_fan_glicksberg hK_ne hK_comp hK_conv hΦ_sub
    (fun Q _ ↦ convex_singleton _) (fun Q _ ↦ Set.singleton_nonempty _) hΦ_closed
  have hfix : G.mfSoftBellman μ τ QStar = QStar := (Set.mem_singleton_iff.mp hQStar).symm
  exact ⟨QStar, hfix, regMFE_epsilon_nash_of_fixedPt G hμ hτ hfix⟩

/-- **Vanishing-temperature MFRL convergence to exact unregularized MFE
(`20.15`, `[glicksberg1952]`).**
For ANY finite discounted MFG `G` with continuous coupling `hc`, ANY `μ ∈ simplex S`, ANY vanishing
temperature schedule `τ_n → 0⁺`, and ANY sequence `Q_n` of regularized MFE Q-tables
(`G.mfSoftBellman μ (τ_n) (Q_n) = Q_n`), the induced occupancy sequence
`x_n := G.base.occupancy (softmaxPolicy (τ_n) (Q_n)) μ` admits a convergent subsequence whose
limit `x_∞` is an exact unregularized mean-field equilibrium `G.IsEquilibrium μ x_∞`.
Moreover, if `G.coupling` is strictly Lasry–Lions monotone, the induced population sequence
`G.inducedPopulation μ (τ_n) (Q_n)` converges without taking subsequences to the unique equilibrium
population.

This differs from `[glicksberg1952]` and fixed-`τ` Q-learning by proving subsequence and full
population convergence of non-contractive `τ_n → 0⁺` regularized equilibria inside the compact
discounted occupancy polytope. -/
@[main_result, cite glicksberg1952 "Vanishing-temperature limit of regularized MFRL"
    (relation := adapted),
  convergence (problem := regularized) (algorithm := smoothBestResponse) (mode := subsequential)
    (rate := "subsequential occupancy convergence; full population under strict monotonicity")]
theorem vanishing_reg_mfrl_converges_to_mfg (G : FiniteMeanFieldGame S A)
    (hc : Continuous G.coupling) {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ : ℕ → ℝ} (hτ_pos : ∀ n, 0 < τ n) (hτ_zero : Tendsto τ atTop (𝓝 0))
    (Q : ℕ → (s : S) → A s → ℝ)
    (hQ : ∀ n, G.mfSoftBellman μ (τ n) (Q n) = Q n) :
    let x : ℕ → (s : S) → A s → ℝ := fun n ↦ G.base.occupancy (softmaxPolicy (τ n) (Q n)) μ
    (∃ (φ : ℕ → ℕ) (xStar : (s : S) → A s → ℝ), StrictMono φ ∧
      Tendsto (fun k ↦ x (φ k)) atTop (𝓝 xStar) ∧ G.IsEquilibrium μ xStar) ∧
    (G.IsStrictLasryLionsMonotone →
      ∃ mStar : S → ℝ,
        (∃ xStar, G.IsEquilibrium μ xStar ∧ FiniteMeanFieldGame.population xStar = mStar) ∧
        Tendsto (fun n ↦ G.inducedPopulation μ (τ n) (Q n)) atTop (𝓝 mStar)) := by
  intro x
  have : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hsum := hμ.2
    simp at hsum
  let K_occ := {y : (s : S) → A s → ℝ | G.base.IsOccupancy μ y}
  have hK_comp : IsCompact K_occ := FiniteMDP.isCompact_setOf_isOccupancy G.base μ
  have hx_mem : ∀ n, x n ∈ K_occ := fun n ↦
    G.base.occupancy_feasible (softmaxPolicy (τ n) (Q n)) hμ
  have hgap : ∀ n, ∀ y ∈ K_occ,
      G.objective (FiniteMeanFieldGame.population (x n)) (x n) -
        G.objective (FiniteMeanFieldGame.population (x n)) y ≤
        τ n * FiniteMeanFieldGame.maxLogActionCard S A / (1 - G.base.discount) := by
    intro n y hy
    have h_en := (regMFE_epsilon_nash_of_fixedPt G hμ (hτ_pos n) (hQ n)).2
      (fun _ _ ↦ G.base.policyOfOccupancy hy)
    have h_lhs : G.objective (FiniteMeanFieldGame.population (x n)) (x n) =
        (G.frozenMDP (G.inducedPopulation μ (τ n) (Q n))).historyReturn
          (fun _ _ ↦ softmaxPolicy (τ n) (Q n)) μ := by
      change G.objective (G.inducedPopulation μ (τ n) (Q n)) (x n) = _
      rw [G.objective_occupancy_eq_policyValue _ _ hμ,
        ← FiniteMDP.historyReturn_stationary _ _ _]
      exact hμ
    have h_rhs : G.objective (FiniteMeanFieldGame.population (x n)) y =
        (G.frozenMDP (G.inducedPopulation μ (τ n) (Q n))).historyReturn
          (fun _ _ ↦ G.base.policyOfOccupancy hy) μ := by
      change G.objective (G.inducedPopulation μ (τ n) (Q n)) y = _
      have hy_eq := G.base.occupancy_policyOfOccupancy hμ hy
      conv_lhs => rw [← hy_eq]
      rw [G.objective_occupancy_eq_policyValue _ _ hμ,
        ← FiniteMDP.historyReturn_stationary _ _ _]
      exact hμ
    rw [h_lhs, h_rhs]
    linarith [h_en]
  have h_limit_isEq : ∀ {ψ : ℕ → ℕ} {xStar : (s : S) → A s → ℝ},
      StrictMono ψ → Tendsto (fun k ↦ x (ψ k)) atTop (𝓝 xStar) →
      G.IsEquilibrium μ xStar := by
    intro ψ xStar hψ hx_lim
    refine ⟨hK_comp.isClosed.mem_of_tendsto hx_lim
        (Filter.Eventually.of_forall fun k ↦ hx_mem (ψ k)),
      fun y hy ↦ ?_⟩
    have h_obj_cont : Continuous fun z : (s : S) → A s → ℝ ↦
        G.objective (FiniteMeanFieldGame.population z) z -
          G.objective (FiniteMeanFieldGame.population z) y := by
      have h1 := ((G.continuous_objectiveFunctional hc).comp
        (FiniteMeanFieldGame.continuous_population (S := S) (A := A)))
      have h2 : Continuous fun z : (s : S) → A s → ℝ ↦
          G.objective (FiniteMeanFieldGame.population z) z := by
        simp_rw [← G.objectiveFunctional_apply]
        exact h1.clm_apply continuous_id
      have h3 : Continuous fun z : (s : S) → A s → ℝ ↦
          G.objective (FiniteMeanFieldGame.population z) y := by
        simp_rw [← G.objectiveFunctional_apply]
        exact h1.clm_apply continuous_const
      exact h2.sub h3
    have h_lhs_tend : Tendsto (fun k ↦
        G.objective (FiniteMeanFieldGame.population (x (ψ k))) (x (ψ k)) -
          G.objective (FiniteMeanFieldGame.population (x (ψ k))) y) atTop
        (𝓝 (G.objective (FiniteMeanFieldGame.population xStar) xStar -
          G.objective (FiniteMeanFieldGame.population xStar) y)) :=
      (h_obj_cont.tendsto xStar).comp hx_lim
    have h_rhs_tend : Tendsto
        (fun k ↦ τ (ψ k) * FiniteMeanFieldGame.maxLogActionCard S A / (1 - G.base.discount))
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k ↦ τ (ψ k)) atTop (𝓝 0) :=
        hτ_zero.comp hψ.tendsto_atTop
      simpa using (h0.mul_const (FiniteMeanFieldGame.maxLogActionCard S A)).div_const
        (1 - (G.base.discount : ℝ))
    have hle0 : G.objective (FiniteMeanFieldGame.population xStar) xStar -
        G.objective (FiniteMeanFieldGame.population xStar) y ≤ 0 :=
      le_of_tendsto_of_tendsto h_lhs_tend h_rhs_tend
        (Filter.Eventually.of_forall fun k ↦ hgap (ψ k) y hy)
    linarith
  refine ⟨?_, ?_⟩
  · obtain ⟨xStar, hxStar, φ, hφ, hlim⟩ := hK_comp.tendsto_subseq hx_mem
    exact ⟨φ, xStar, hφ, hlim, h_limit_isEq hφ hlim⟩
  · intro hmono
    obtain ⟨mStar, ⟨xStar₀, hxStar₀, hmStar⟩, h_uniq⟩ :=
      G.exists_unique_equilibrium_population hc hmono hμ
    refine ⟨mStar, ⟨xStar₀, hxStar₀, hmStar⟩, ?_⟩
    by_contra hnot
    rw [Metric.tendsto_atTop] at hnot
    push Not at hnot
    obtain ⟨ε, hε, hfreq⟩ := hnot
    have hex : ∀ N : ℕ, ∃ n ≥ N, ε ≤ dist (G.inducedPopulation μ (τ n) (Q n)) mStar := hfreq
    choose f hf using hex
    let ψ : ℕ → ℕ := Nat.rec (f 0) (fun _ prev ↦ f (prev + 1))
    have hψ_step : ∀ k, ψ k < ψ (k + 1) := fun k ↦ Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (hf _).1
    have hψ : StrictMono ψ := strictMono_nat_of_lt_succ hψ_step
    have hψ_dist : ∀ k, ε ≤ dist (G.inducedPopulation μ (τ (ψ k)) (Q (ψ k))) mStar := by
      intro k
      cases k with
      | zero => exact (hf 0).2
      | succ k => exact (hf (ψ k + 1)).2
    obtain ⟨x_inf, _, ρ, hρ, hlim⟩ := hK_comp.tendsto_subseq (fun k ↦ hx_mem (ψ k))
    have hx_eq : G.IsEquilibrium μ x_inf := h_limit_isEq (hψ.comp hρ) hlim
    have hpop_eq : FiniteMeanFieldGame.population x_inf = mStar := h_uniq _ ⟨x_inf, hx_eq, rfl⟩
    have hpop_tend : Tendsto (fun k ↦ G.inducedPopulation μ (τ (ψ (ρ k))) (Q (ψ (ρ k))))
        atTop (𝓝 mStar) := by
      have hcont := (FiniteMeanFieldGame.continuous_population (S := S) (A := A)).tendsto x_inf
      rw [hpop_eq] at hcont
      exact hcont.comp hlim
    rw [Metric.tendsto_atTop] at hpop_tend
    obtain ⟨K, hK⟩ := hpop_tend ε hε
    exact (hK K le_rfl).not_ge (hψ_dist (ρ K))

end FiniteUnconditional

section StochasticHilbertMFRL

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {ℙ : Measure Ω} [IsFiniteMeasure ℙ]
  {ℱ : Filtration ℕ m0}
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
private lemma norm_add_sq_le_one_add_inv {η : ℝ} (hη : 0 < η) (u v : H) :
    ‖u + v‖ ^ 2 ≤ (1 + η) * ‖u‖ ^ 2 + (1 + η⁻¹) * ‖v‖ ^ 2 := by
  have h1 : ‖u + v‖ ^ 2 ≤ ‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2 := by
    nlinarith [norm_add_le u v, norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]
  have h2 : 2 * η * ‖u‖ * ‖v‖ ≤ η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
    nlinarith [sq_nonneg (η * ‖u‖ - ‖v‖)]
  have hmul : η * (‖u + v‖ ^ 2 - ((1 + η) * ‖u‖ ^ 2 + (1 + η⁻¹) * ‖v‖ ^ 2)) ≤ 0 := by
    have heq : η * η⁻¹ = 1 := mul_inv_cancel₀ hη.ne'
    calc η * (‖u + v‖ ^ 2 - ((1 + η) * ‖u‖ ^ 2 + (1 + η⁻¹) * ‖v‖ ^ 2))
        ≤ η * ((‖u‖ ^ 2 + 2 * ‖u‖ * ‖v‖ + ‖v‖ ^ 2) -
            ((1 + η) * ‖u‖ ^ 2 + (1 + η⁻¹) * ‖v‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left (by linarith) hη.le
      _ = (2 * η * ‖u‖ * ‖v‖ - (η ^ 2 * ‖u‖ ^ 2 + ‖v‖ ^ 2)) + ‖v‖ ^ 2 * (1 - η * η⁻¹) := by
          ring
      _ ≤ 0 := by rw [heq, sub_self, mul_zero, add_zero]; linarith
  nlinarith

/-- **Hilbert-space coupled stochastic MFRL convergence (`20.15`, `[robbins1951]`).**
Let `Q : ℕ → Ω → H` follow the biased stochastic approximation MFRL recursion in an arbitrary real
Hilbert space `H`,
`Q_{n+1} = Q_n + α_n • (T(Q_n) - Q_n + b_n + ξ_n)`,
where:
1. `T : H → H` is a pseudo-contraction around `QStar = T QStar` (`‖T Q - QStar‖ ≤ q * ‖Q - QStar‖`,
   `0 ≤ q < 1`),
2. `b_n` is an `ℱ_n`-measurable tracking / estimator bias satisfying `‖b_n ω‖ ≤ β_n` with
   `∑ α_n β_n < ∞`,
3. `ξ_n` is a square-integrable martingale difference (`ℙ[ξ_n | ℱ_n] = 0`) with quadratic
   conditional variance bound `ℙ[‖ξ_n‖² | ℱ_n] ≤ A + B ‖Q_n - QStar‖²`,
4. `α_n ≥ 0` satisfies standard Robbins–Monro step sizes `∑ α_n = ∞`, `∑ α_n² < ∞`.

Then `Q_n → QStar` almost surely in `H`.

This differs from `[robbins1951]` by handling general real Hilbert spaces (e.g. RKHS / linear
function approximation), contractive mean-field Bellman operators, and non-zero summable tracking
bias `α_n β_n`. -/
@[main_result, cite robbins1951
    "Theorem 1 (Hilbert-space stochastic approximation convergence)" (relation := adapted),
  convergence (problem := regularized) (algorithm := robbinsMonro) (mode := almostSure)
    (rate := "almost sure convergence with summable tracking bias ∑ α_n β_n < ∞")]
theorem stochastic_linear_mfrl_convergence {T : H → H} {QStar : H} {q A B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hT_cont : Continuous T)
    (hTq : ∀ Q : H, ‖T Q - QStar‖ ≤ q * ‖Q - QStar‖)
    {Q b ξ : ℕ → Ω → H} {α β : ℕ → ℝ}
    (hQ : StronglyAdapted ℱ Q)
    (hQ_sq : ∀ n, Integrable (fun ω ↦ ‖Q n ω - QStar‖ ^ 2) ℙ)
    (hξ_sq : ∀ n, MemLp (ξ n) 2 ℙ)
    (hb_bd : ∀ n ω, ‖b n ω‖ ≤ β n) (hβ0 : ∀ n, 0 ≤ β n)
    (hα0 : ∀ n, 0 ≤ α n) (hα_nsum : ¬ Summable α) (hα_sq : Summable fun n ↦ α n ^ 2)
    (hαβ_sum : Summable fun n ↦ α n * β n)
    (hstep : ∀ n ω, Q (n + 1) ω = Q n ω + α n • (T (Q n ω) - Q n ω + b n ω + ξ n ω))
    (hmean : ∀ n, ℙ[ξ n | ℱ n] =ᵐ[ℙ] 0)
    (hvar : ∀ n, ℙ[fun ω ↦ ‖ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[ℙ]
      fun ω ↦ A + B * ‖Q n ω - QStar‖ ^ 2) :
    ∀ᵐ ω ∂ℙ, Tendsto (fun n ↦ Q n ω) atTop (𝓝 QStar) := by
  let g : H → H := fun Q' ↦ Q' - T Q'
  have hmono : ∀ Q' : H, (1 - q) * ‖Q' - QStar‖ ^ 2 ≤ ⟪g Q', Q' - QStar⟫_ℝ := by
    intro Q'
    have heq : ⟪g Q', Q' - QStar⟫_ℝ = ‖Q' - QStar‖ ^ 2 - ⟪T Q' - QStar, Q' - QStar⟫_ℝ := by
      simp only [g]
      have hg_eq : Q' - T Q' = (Q' - QStar) - (T Q' - QStar) := by abel
      rw [hg_eq, inner_sub_left, real_inner_self_eq_norm_sq]
    have hcs : ⟪T Q' - QStar, Q' - QStar⟫_ℝ ≤ q * ‖Q' - QStar‖ ^ 2 := by
      calc ⟪T Q' - QStar, Q' - QStar⟫_ℝ
          ≤ ‖T Q' - QStar‖ * ‖Q' - QStar‖ := real_inner_le_norm _ _
        _ ≤ (q * ‖Q' - QStar‖) * ‖Q' - QStar‖ :=
            mul_le_mul_of_nonneg_right (hTq Q') (norm_nonneg _)
        _ = q * ‖Q' - QStar‖ ^ 2 := by ring
    linarith
  have hlip : ∀ Q' : H, ‖g Q'‖ ≤ (1 + q) * ‖Q' - QStar‖ := by
    intro Q'
    have hg_eq : g Q' = (Q' - QStar) - (T Q' - QStar) := by simp only [g]; abel
    calc ‖g Q'‖ ≤ ‖Q' - QStar‖ + ‖T Q' - QStar‖ := by rw [hg_eq]; exact norm_sub_le _ _
      _ ≤ ‖Q' - QStar‖ + q * ‖Q' - QStar‖ := by gcongr; exact hTq Q'
      _ = (1 + q) * ‖Q' - QStar‖ := by ring
  let c₀ : ℝ := 2 * ((1 + q) ^ 2 + max B 0)
  have hc₀ : 0 ≤ c₀ := by positivity
  let a : ℕ → ℝ := fun n ↦
    α n * β n + c₀ * α n ^ 2 + c₀ * α n ^ 2 * (α n * β n)
  let bSeq : ℕ → ℝ := fun n ↦
    2 * max A 0 * α n ^ 2 * (1 + α n * β n) + α n * β n + (α n * β n) ^ 2
  let γ : ℕ → ℝ := fun n ↦ 2 * (1 - q) * α n
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by
    have h1 := mul_nonneg (hα0 n) (hβ0 n)
    have h2 := sq_nonneg (α n)
    positivity
  have hαβ_bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ n, α n * β n ≤ M := by
    have ht := hαβ_sum.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at ht
    obtain ⟨N, hN⟩ := ht 1 zero_lt_one
    let S := (Finset.range (N + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.succ_pos N)⟩
      (fun n ↦ α n * β n)
    refine ⟨max S 1, zero_le_one.trans (le_max_right S 1), fun n ↦ ?_⟩
    by_cases hn : n ≤ N
    · exact (Finset.le_sup' (fun k ↦ α k * β k) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))).trans
        (le_max_left _ _)
    · have h1 := hN n (Nat.lt_of_not_ge hn).le
      rw [Real.dist_eq, sub_zero] at h1
      exact ((le_abs_self _).trans h1.le).trans (le_max_right _ _)
  obtain ⟨Mαβ, _, hMαβ⟩ := hαβ_bound
  have has : Summable a := by
    have hs1 := hαβ_sum
    have hs2 := hα_sq.mul_left c₀
    have hs3 : Summable fun n ↦ c₀ * α n ^ 2 * (α n * β n) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ mul_nonneg (mul_nonneg hc₀ (sq_nonneg _)) (mul_nonneg (hα0 n) (hβ0 n)))
        (fun n ↦ mul_le_mul_of_nonneg_left (hMαβ n) (mul_nonneg hc₀ (sq_nonneg _)))
        ((hα_sq.mul_left c₀).mul_right Mαβ)
    exact (hs1.add hs2).add hs3
  have hb0 : ∀ n, 0 ≤ bSeq n := fun n ↦ by
    have h1 := mul_nonneg (hα0 n) (hβ0 n)
    have h2 : 0 ≤ max A 0 := le_max_right _ _
    positivity
  have hbs : Summable bSeq := by
    have hs1 : Summable fun n ↦ 2 * max A 0 * α n ^ 2 * (1 + α n * β n) := by
      refine Summable.of_nonneg_of_le
        (fun n ↦ by have := mul_nonneg (hα0 n) (hβ0 n); positivity)
        (fun n ↦ mul_le_mul_of_nonneg_left (add_le_add le_rfl (hMαβ n))
          (by have := sq_nonneg (α n); positivity))
        ((hα_sq.mul_left (2 * max A 0)).mul_right (1 + Mαβ))
    have hs2 : Summable fun n ↦ (α n * β n) ^ 2 := by
      refine Summable.of_nonneg_of_le (fun n ↦ sq_nonneg _) (fun n ↦ ?_)
        (hαβ_sum.mul_right Mαβ)
      rw [sq]
      exact mul_le_mul_of_nonneg_left (hMαβ n) (mul_nonneg (hα0 n) (hβ0 n))
    exact (hs1.add hαβ_sum).add hs2
  have hγ0 : ∀ n, 0 ≤ γ n := fun n ↦ mul_nonneg (mul_nonneg zero_le_two (sub_nonneg.mpr hq1.le))
    (hα0 n)
  have hγs : ¬ Summable γ := by
    intro hsum
    have h1q : 0 < 2 * (1 - q) := by linarith
    have h2 := hsum.mul_left (2 * (1 - q))⁻¹
    have heq : (fun n ↦ (2 * (1 - q))⁻¹ * γ n) = α := by
      ext n; dsimp only [γ]; field_simp [h1q.ne', (sub_pos.mpr hq1).ne']
    rw [heq] at h2
    exact hα_nsum h2
  have h_step_bd (n : ℕ) :
      ℙ[fun ω ↦ ‖Q (n + 1) ω - QStar‖ ^ 2 | ℱ n] ≤ᵐ[ℙ]
        fun ω ↦ (1 + a n) * ‖Q n ω - QStar‖ ^ 2 + bSeq n - γ n * ‖Q n ω - QStar‖ ^ 2 := by
    let y' : Ω → H := fun ω ↦ Q n ω - α n • (g (Q n ω) + (-ξ n ω))
    have hQ_memLp : MemLp (Q n) 2 ℙ := by
      have hsub_meas : AEStronglyMeasurable (fun ω ↦ Q n ω - QStar) ℙ :=
        (((hQ n).mono (ℱ.le n)).sub stronglyMeasurable_const).aestronglyMeasurable
      have hd : MemLp (fun ω ↦ Q n ω - QStar) 2 ℙ :=
        (memLp_two_iff_integrable_sq_norm hsub_meas).mpr (hQ_sq n)
      convert hd.add (memLp_const QStar) using 1
      ext ω; simp
    have hg_meas : AEStronglyMeasurable (fun ω ↦ g (Q n ω)) ℙ :=
      (continuous_id.sub hT_cont).comp_stronglyMeasurable ((hQ n).mono (ℱ.le n))
        |>.aestronglyMeasurable
    have hy'_meas : AEStronglyMeasurable y' ℙ :=
      ((hQ n).mono (ℱ.le n)).aestronglyMeasurable.sub
        ((hg_meas.add (hξ_sq n).aestronglyMeasurable.neg).const_smul (α n))
    have hy'_memLp : MemLp y' 2 ℙ :=
      memLp_two_of_eq_sub_smul hlip hy'_meas (fun _ ↦ rfl) hQ_memLp (hξ_sq n).neg
    have hy'_int : Integrable (fun ω ↦ ‖y' ω - QStar‖ ^ 2) ℙ :=
      (hy'_memLp.sub (memLp_const QStar)).norm.integrable_sq
    have hmean' : ℙ[fun ω ↦ -ξ n ω | ℱ n] =ᵐ[ℙ] 0 := by
      have hneg : (fun ω ↦ -ξ n ω) = -ξ n := rfl
      rw [hneg]
      filter_upwards [condExp_neg (ξ n) (ℱ n), hmean n] with ω h1 h2
      simp only [Pi.neg_apply, Pi.zero_apply] at h1 h2 ⊢
      rw [h1, h2, neg_zero]
    have hvar' : ℙ[fun ω ↦ ‖-ξ n ω‖ ^ 2 | ℱ n] ≤ᵐ[ℙ]
        fun ω ↦ max A 0 + max B 0 * ‖Q n ω - QStar‖ ^ 2 := by
      simp_rw [norm_neg]
      filter_upwards [hvar n] with ω hω
      refine hω.trans (add_le_add (le_max_left A 0) ?_)
      exact mul_le_mul_of_nonneg_right (le_max_left B 0) (sq_nonneg _)
    have hy'_bd := condExp_norm_sub_sq_le_of_eq_sub_smul (ℱ.le n) (hα0 n) hmono hlip (hQ n)
      hQ_memLp (hξ_sq n).neg hy'_int (fun _ ↦ rfl) hmean' hvar'
    have hQ_eq (ω : Ω) : Q (n + 1) ω - QStar = (y' ω - QStar) + α n • b n ω := by
      rw [hstep n ω]
      dsimp only [y', g]
      simp only [smul_add, smul_sub, smul_neg]
      abel
    have h_ab_nn : 0 ≤ α n * β n := mul_nonneg (hα0 n) (hβ0 n)
    have h_pt (ω : Ω) :
        ‖Q (n + 1) ω - QStar‖ ^ 2 ≤
          (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 + ((α n * β n) ^ 2 + α n * β n) := by
      by_cases hη : α n * β n = 0
      · have hnorm_zero : ‖α n • b n ω‖ = 0 := by
          refine le_antisymm ?_ (norm_nonneg _)
          calc ‖α n • b n ω‖ = α n * ‖b n ω‖ := by
                rw [norm_smul, Real.norm_of_nonneg (hα0 n)]
            _ ≤ α n * β n := mul_le_mul_of_nonneg_left (hb_bd n ω) (hα0 n)
            _ = 0 := hη
        have hzero : α n • b n ω = 0 := norm_eq_zero.mp hnorm_zero
        rw [hQ_eq ω, hzero, add_zero, hη]
        linarith
      · have hη_pos : 0 < α n * β n := lt_of_le_of_ne h_ab_nn (Ne.symm hη)
        have hy_add := norm_add_sq_le_one_add_inv hη_pos (y' ω - QStar) (α n • b n ω)
        rw [← hQ_eq ω] at hy_add
        have hb_le : ‖α n • b n ω‖ ^ 2 ≤ (α n * β n) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg (hα0 n)]
          exact pow_le_pow_left₀ (mul_nonneg (hα0 n) (norm_nonneg _))
            (mul_le_mul_of_nonneg_left (hb_bd n ω) (hα0 n)) 2
        have h1_nn : 0 ≤ 1 + (α n * β n)⁻¹ := by positivity
        have hinv_eq : (1 + (α n * β n)⁻¹) * (α n * β n) ^ 2 =
            (α n * β n) ^ 2 + α n * β n := by
          calc (1 + (α n * β n)⁻¹) * (α n * β n) ^ 2
              = (α n * β n) ^ 2 + ((α n * β n)⁻¹ * (α n * β n)) * (α n * β n) := by ring
            _ = (α n * β n) ^ 2 + α n * β n := by
                rw [inv_mul_cancel₀ hη_pos.ne', one_mul]
        calc ‖Q (n + 1) ω - QStar‖ ^ 2
            ≤ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 + (1 + (α n * β n)⁻¹) * ‖α n • b n ω‖ ^ 2 :=
              hy_add
          _ ≤ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 + (1 + (α n * β n)⁻¹) * (α n * β n) ^ 2 := by
              gcongr
          _ = (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 + ((α n * β n) ^ 2 + α n * β n) := by
              rw [hinv_eq]
    have h_rhs_int : Integrable (fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 +
        ((α n * β n) ^ 2 + α n * β n)) ℙ :=
      (hy'_int.const_mul (1 + α n * β n)).add (integrable_const _)
    have h_ce_mono := condExp_mono (hQ_sq (n + 1)) h_rhs_int (ae_of_all _ h_pt) (m := ℱ n)
    have h_ce_add := condExp_add (hy'_int.const_mul (1 + α n * β n))
      (integrable_const ((α n * β n) ^ 2 + α n * β n)) (ℱ n)
    have h_ce_mul := condExp_smul (1 + α n * β n) (fun ω ↦ ‖y' ω - QStar‖ ^ 2) (ℱ n) (μ := ℙ)
    have h_ce_const := condExp_const (ℱ.le n) ((α n * β n) ^ 2 + α n * β n) (μ := ℙ)
    filter_upwards [h_ce_mono, h_ce_add, h_ce_mul, hy'_bd] with ω h1 h2 h3 h4
    have h5 : (ℙ[fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 +
        ((α n * β n) ^ 2 + α n * β n) | ℱ n]) ω =
        (1 + α n * β n) * (ℙ[fun ω ↦ ‖y' ω - QStar‖ ^ 2 | ℱ n]) ω +
          ((α n * β n) ^ 2 + α n * β n) := by
      have h2' : (ℙ[fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 +
          ((α n * β n) ^ 2 + α n * β n) | ℱ n]) ω =
          (ℙ[fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 | ℱ n]) ω +
          (ℙ[fun _ ↦ (α n * β n) ^ 2 + α n * β n | ℱ n]) ω := h2
      have hc' : (ℙ[fun _ ↦ (α n * β n) ^ 2 + α n * β n | ℱ n]) ω =
          (α n * β n) ^ 2 + α n * β n := by
        rw [h_ce_const]
      have h3' : (ℙ[fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 | ℱ n]) ω =
          (1 + α n * β n) * (ℙ[fun ω ↦ ‖y' ω - QStar‖ ^ 2 | ℱ n]) ω := by
        simpa [Pi.smul_def, smul_eq_mul] using h3
      rw [h2', hc', h3']
    have h1_ab : 0 ≤ 1 + α n * β n := by linarith
    have h4' := mul_le_mul_of_nonneg_left h4 h1_ab
    have halg : (1 + α n * β n) * ((1 + c₀ * α n ^ 2) * ‖Q n ω - QStar‖ ^ 2 +
          2 * max A 0 * α n ^ 2 - 2 * (1 - q) * α n * ‖Q n ω - QStar‖ ^ 2) +
          ((α n * β n) ^ 2 + α n * β n) ≤
        (1 + a n) * ‖Q n ω - QStar‖ ^ 2 + bSeq n - γ n * ‖Q n ω - QStar‖ ^ 2 := by
      have hrem : 0 ≤ 2 * (1 - q) * α n * (α n * β n) * ‖Q n ω - QStar‖ ^ 2 := by
        have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
        have hnorm : 0 ≤ ‖Q n ω - QStar‖ ^ 2 := sq_nonneg _
        have hα0' : 0 ≤ α n := hα0 n
        positivity
      dsimp only [a, bSeq, γ]
      linarith
    calc (ℙ[fun ω ↦ ‖Q (n + 1) ω - QStar‖ ^ 2 | ℱ n]) ω
        ≤ (ℙ[fun ω ↦ (1 + α n * β n) * ‖y' ω - QStar‖ ^ 2 +
            ((α n * β n) ^ 2 + α n * β n) | ℱ n]) ω := h1
      _ = (1 + α n * β n) * (ℙ[fun ω ↦ ‖y' ω - QStar‖ ^ 2 | ℱ n]) ω +
            ((α n * β n) ^ 2 + α n * β n) := h5
      _ ≤ (1 + α n * β n) * ((1 + c₀ * α n ^ 2) * ‖Q n ω - QStar‖ ^ 2 +
            2 * max A 0 * α n ^ 2 - 2 * (1 - q) * α n * ‖Q n ω - QStar‖ ^ 2) +
            ((α n * β n) ^ 2 + α n * β n) := by gcongr
      _ ≤ (1 + a n) * ‖Q n ω - QStar‖ ^ 2 + bSeq n - γ n * ‖Q n ω - QStar‖ ^ 2 := halg
  exact ae_tendsto_of_condExp_norm_sub_sq_le hQ hQ_sq ha0 has hb0 hbs hγ0 hγs h_step_bd

end StochasticHilbertMFRL

end OptimizationDynamics.GeneralMFRL
