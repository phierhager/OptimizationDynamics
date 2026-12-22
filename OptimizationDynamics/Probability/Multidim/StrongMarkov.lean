/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Foundations.Probability.Process.Filtration
import OptimizationDynamics.Foundations.Probability.Process.StoppingCondexp
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.Multidim.BrownianSystem
import Mathlib.Order.CompletePartialOrder

/-! # Strong Markov Property: `L¹` Discrete Chains and Multidimensional Brownian Motion (`4.06`)

This module upgrades `4.06` from bounded discrete Markov chains to:
1. **Discrete-time `L¹` strong Markov property** (`markov_chain_strong_markov_integrable`) on
   arbitrary nonempty standard Borel spaces for any a.s.-finite stopping time and any integrable
   observable `g` (removing the boundedness assumption via truncation and dominated convergence).
2. **Continuous-time `m`-dimensional Brownian strong Markov property**
   (`multiWiener_strong_markov_shift`): on `MultiWienerPath m` with `multiWienerMeasure m` and
   `multiWienerFiltration m`, for any a.s.-finite stopping time
   `τ : MultiWienerPath m → WithTop ℝ≥0`, the shifted path
   `Bt ω j t := ω j ((τ ω).untopD 0 + t) - ω j ((τ ω).untopD 0)` is independent of the stopped
   σ-algebra `hτ.measurableSpace` and has exact law `multiWienerMeasure m`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Metric Set Function
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

namespace OptimizationDynamics.Probability.Multidim

section DiscreteL1StrongMarkov

variable {S : Type*} [MeasurableSpace S]
variable (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]

private lemma measurable_random_eval_local {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {X : ℕ → Ω → S} (hX : ∀ n, Measurable (X n)) {τ : Ω → WithTop ℕ}
    (hτ : Measurable τ) (k : ℕ) : Measurable (fun ω ↦ X ((τ ω).untopA + k) ω) := by
  have heval : Measurable (fun q : ℕ × Ω ↦ X (q.1 + k) q.2) :=
    measurable_from_prod_countable_right (fun n ↦ hX (n + k))
  have hindex : Measurable (fun ω ↦ (τ ω).untopA) :=
    (Measurable.of_discrete (f := fun t : WithTop ℕ ↦ t.untopA)).comp hτ
  exact heval.comp (hindex.prodMk measurable_id)

private lemma markovTrajectoryMeasure_ae_integrable_kernel [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) (hgnn : ∀ x, 0 ≤ g x) {n : ℕ}
    (hint : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) (markovTrajectoryMeasure K μ)) :
    (∀ᵐ ω ∂(markovTrajectoryMeasure K μ), Integrable g (K (ω n))) ∧
      Integrable (fun ω : ℕ → S ↦ markovOperator K g (ω n)) (markovTrajectoryMeasure K μ) := by
  let P := markovTrajectoryMeasure K μ
  let gn : ℕ → S → ℝ := fun r x ↦ min (g x) (r : ℝ)
  have hgn_sm : ∀ r, StronglyMeasurable (gn r) := fun r ↦ hg.inf stronglyMeasurable_const
  have hgn_nn : ∀ r x, 0 ≤ gn r x := fun r x ↦ le_min (hgnn x) (Nat.cast_nonneg r)
  have hgn_bd : ∀ r x, ‖gn r x‖ ≤ (r : ℝ) := fun r x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn r x)]
    exact min_le_right _ _
  have hgn_det : ∀ r, P[fun ω ↦ gn r (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[P] fun ω ↦ markovOperator K (gn r) (ω n) := fun r ↦
    markovTrajectoryMeasure_condExp_succ K μ (hgn_sm r) (hgn_bd r) n
  have h_mct_int : ∀ r, ∫ ω, markovOperator K (gn r) (ω n) ∂P =
      ∫ ω, gn r (ω (n + 1)) ∂P := fun r ↦ by
    rw [← integral_condExp (Filtration.piLE.le n) (μ := P) (f := fun ω ↦ gn r (ω (n + 1)))]
    exact integral_congr_ae (hgn_det r).symm
  have h_eq_r : ∀ r, ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n)) ∂P =
      ∫⁻ ω, ENNReal.ofReal (gn r (ω (n + 1))) ∂P := fun r ↦ by
    have h_op_sm : StronglyMeasurable (fun ω : ℕ → S ↦ markovOperator K (gn r) (ω n)) :=
      (hgn_sm r).integral_kernel.comp_measurable (measurable_pi_apply n)
    have h_op_bd : ∀ ω : ℕ → S, ‖markovOperator K (gn r) (ω n)‖ ≤ (r : ℝ) := fun ω ↦ by
      have h1 := norm_integral_le_of_norm_le_const (μ := K (ω n)) (C := (r : ℝ))
        (ae_of_all _ (hgn_bd r))
      simpa [markovOperator, measureReal_def, measure_univ] using h1
    have h1 := ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound (μ := P) h_op_sm.aestronglyMeasurable r (ae_of_all _ h_op_bd))
      (ae_of_all _ fun ω : ℕ → S ↦ integral_nonneg fun y ↦ hgn_nn r y)
    have h2 : ENNReal.ofReal (∫ ω : ℕ → S, gn r (ω (n + 1)) ∂P) =
        ∫⁻ ω : ℕ → S, ENNReal.ofReal (gn r (ω (n + 1))) ∂P :=
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (μ := P)
          ((hgn_sm r).comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable r
          (ae_of_all _ fun ω : ℕ → S ↦ hgn_bd r (ω (n + 1))))
        (ae_of_all _ fun ω : ℕ → S ↦ hgn_nn r (ω (n + 1)))
    have h_in : ∀ ω : ℕ → S, ENNReal.ofReal (markovOperator K (gn r) (ω n)) =
        ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n) := fun ω ↦
      ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound (μ := K (ω n)) (hgn_sm r).aestronglyMeasurable r
          (ae_of_all _ (hgn_bd r)))
        (ae_of_all _ fun y ↦ hgn_nn r y)
    simp_rw [← h_in]
    rw [← h1, h_mct_int r, h2]
  have h_mct := lintegral_iSup (μ := P)
    (f := fun r (ω : ℕ → S) ↦ ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n))
    (fun r ↦ ((ENNReal.measurable_ofReal.comp (hgn_sm r).measurable).lintegral_kernel).comp
      (measurable_pi_apply n))
    (fun r₁ r₂ h12 ω ↦ lintegral_mono fun y ↦
      ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h12)))
  have h_sup_lt : ∫⁻ ω, (⨆ r, ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n)) ∂P < ⊤ := by
    rw [h_mct]
    calc ⨆ r, ∫⁻ ω, (∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n)) ∂P
        = ⨆ r, ∫⁻ ω, ENNReal.ofReal (gn r (ω (n + 1))) ∂P := iSup_congr h_eq_r
      _ ≤ ∫⁻ ω : ℕ → S, ENNReal.ofReal (g (ω (n + 1))) ∂P :=
          iSup_le fun r ↦ lintegral_mono fun ω : ℕ → S ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _)
      _ < ⊤ := by
          rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω : ℕ → S ↦ hgnn _)]
          exact ENNReal.ofReal_lt_top
  have h_swap : ∀ ω : ℕ → S, (∫⁻ y, ENNReal.ofReal (g y) ∂K (ω n)) =
      ⨆ r, ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n) := fun ω ↦ by
    rw [← lintegral_iSup (μ := K (ω n)) (f := fun r y ↦ ENNReal.ofReal (gn r y))
      (fun r ↦ ENNReal.measurable_ofReal.comp (hgn_sm r).measurable)
      (fun r₁ r₂ h12 y ↦ ENNReal.ofReal_le_ofReal (min_le_min le_rfl (Nat.cast_le.mpr h12)))]
    refine lintegral_congr fun y ↦ ?_
    refine le_antisymm ?_ (iSup_le fun r ↦ ENNReal.ofReal_le_ofReal (min_le_left _ _))
    have hr := le_iSup (fun r : ℕ ↦ ENNReal.ofReal (gn r y)) (Nat.ceil (g y))
    have hmin : gn (Nat.ceil (g y)) y = g y := min_eq_left (Nat.le_ceil (g y))
    rwa [hmin] at hr
  have h_ae_lt : ∀ᵐ ω ∂P, (⨆ r, ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n)) < ⊤ :=
    ae_lt_top (Measurable.iSup fun r ↦
      ((ENNReal.measurable_ofReal.comp (hgn_sm r).measurable).lintegral_kernel).comp
        (measurable_pi_apply n)) h_sup_lt.ne
  have h_ae_int : ∀ᵐ ω ∂P, Integrable g (K (ω n)) := by
    filter_upwards [h_ae_lt] with ω hω
    refine ⟨hg.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    have h_en : (∫⁻ y, ‖g y‖ₑ ∂K (ω n)) = ∫⁻ y, ENNReal.ofReal (g y) ∂K (ω n) :=
      lintegral_congr fun y ↦ by
        rw [enorm_eq_nnnorm, Real.nnnorm_of_nonneg (hgnn y), ENNReal.ofReal_eq_coe_nnreal (hgnn y)]
    rwa [h_en, h_swap ω]
  refine ⟨h_ae_int, ?_⟩
  refine ⟨(hg.integral_kernel.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have h_en_eq : (∫⁻ ω, ‖markovOperator K g (ω n)‖ₑ ∂P) =
      ∫⁻ ω, (⨆ r, ∫⁻ y, ENNReal.ofReal (gn r y) ∂K (ω n)) ∂P := by
    refine lintegral_congr_ae (h_ae_int.mono fun ω hω ↦ ?_)
    dsimp only
    have hnn : 0 ≤ markovOperator K g (ω n) := integral_nonneg fun y ↦ hgnn y
    rw [enorm_eq_nnnorm, Real.nnnorm_of_nonneg hnn, ← ENNReal.ofReal_eq_coe_nnreal hnn]
    rw [show markovOperator K g (ω n) = ∫ y, g y ∂K (ω n) from rfl,
      ofReal_integral_eq_lintegral_ofReal hω (ae_of_all _ hgnn), h_swap ω]
  rwa [h_en_eq]

private lemma markovTrajectoryMeasure_condExp_succ_nonneg [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) (hgnn : ∀ x, 0 ≤ g x) {n : ℕ}
    (hint : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) (markovTrajectoryMeasure K μ)) :
    (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ markovOperator K g (ω n) := by
  let P := markovTrajectoryMeasure K μ
  let gn : ℕ → S → ℝ := fun r x ↦ min (g x) (r : ℝ)
  have hgn_sm : ∀ r, StronglyMeasurable (gn r) := fun r ↦ hg.inf stronglyMeasurable_const
  have hgn_nn : ∀ r x, 0 ≤ gn r x := fun r x ↦ le_min (hgnn x) (Nat.cast_nonneg r)
  have hgn_bd : ∀ r x, ‖gn r x‖ ≤ (r : ℝ) := fun r x ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn r x)]
    exact min_le_right _ _
  have hgn_det : ∀ r, P[fun ω ↦ gn r (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[P] fun ω ↦ markovOperator K (gn r) (ω n) := fun r ↦
    markovTrajectoryMeasure_condExp_succ K μ (hgn_sm r) (hgn_bd r) n
  have hgn_tend : ∀ x, Tendsto (fun r ↦ gn r x) atTop (𝓝 (g x)) := fun x ↦ by
    refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil (g x)) fun r hr ↦ ?_
    exact min_eq_left ((Nat.le_ceil (g x)).trans (Nat.cast_le.mpr hr))
  obtain ⟨h_ae_int, h_Kg_int⟩ := markovTrajectoryMeasure_ae_integrable_kernel K μ hg hgnn hint
  have h_Kg_sm : StronglyMeasurable[Filtration.piLE n] (fun ω : ℕ → S ↦ markovOperator K g (ω n)) :=
    (hg.integral_kernel).comp_measurable
      (Filtration.measurable_eval_piLE (X := fun _ : ℕ ↦ S) le_rfl)
  refine (ae_eq_condExp_of_forall_setIntegral_eq (Filtration.piLE.le n) hint
    (fun s _ _ ↦ h_Kg_int.integrableOn) (fun s hs _ ↦ ?_) h_Kg_sm.aestronglyMeasurable).symm
  have h_lhs : Tendsto (fun r ↦ ∫ ω in s, markovOperator K (gn r) (ω n) ∂P)
      atTop (𝓝 (∫ ω in s, markovOperator K g (ω n) ∂P)) := by
    refine tendsto_integral_of_dominated_convergence (fun ω ↦ markovOperator K g (ω n))
      (fun r ↦ ((hgn_sm r).integral_kernel.comp_measurable
        (measurable_pi_apply n)).aestronglyMeasurable)
      h_Kg_int.integrableOn
      (fun r ↦ ae_restrict_of_ae (h_ae_int.mono fun ω hω ↦ by
        dsimp only [markovOperator]
        rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun y ↦ hgn_nn r y)]
        exact integral_mono
          (Integrable.of_bound (hgn_sm r).aestronglyMeasurable r (ae_of_all _ (hgn_bd r)))
          hω fun y ↦ min_le_left _ _))
      (ae_restrict_of_ae (h_ae_int.mono fun ω hω ↦
        tendsto_integral_of_dominated_convergence g
          (fun r ↦ (hgn_sm r).aestronglyMeasurable) hω
          (fun r ↦ ae_of_all _ fun y ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn r y)]
            exact min_le_left _ _)
          (ae_of_all _ hgn_tend)))
  have h_rhs : Tendsto (fun r ↦ ∫ ω in s, gn r (ω (n + 1)) ∂P)
      atTop (𝓝 (∫ ω in s, g (ω (n + 1)) ∂P)) :=
    tendsto_integral_of_dominated_convergence (fun ω ↦ g (ω (n + 1)))
      (fun r ↦ ((hgn_sm r).comp_measurable (measurable_pi_apply (n + 1))).aestronglyMeasurable)
      hint.integrableOn
      (fun r ↦ ae_of_all _ fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn_nn r _)]
        exact min_le_left _ _)
      (ae_of_all _ fun ω ↦ hgn_tend (ω (n + 1)))
  have h_eq_r : ∀ r, ∫ ω in s, markovOperator K (gn r) (ω n) ∂P =
      ∫ ω in s, gn r (ω (n + 1)) ∂P := fun r ↦ by
    have hm_r : Measurable (fun ω : ℕ → S ↦ ω (n + 1)) := measurable_pi_apply (n + 1)
    have h1 := setIntegral_condExp (Filtration.piLE.le n)
      (Integrable.of_bound (μ := P)
        ((hgn_sm r).comp_measurable hm_r).aestronglyMeasurable
        r (ae_of_all _ fun ω : ℕ → S ↦ hgn_bd r (ω (n + 1)))) hs
    exact (setIntegral_congr_ae (Filtration.piLE.le n s hs)
      ((hgn_det r).symm.mono fun _ h _ ↦ h)).trans h1
  exact tendsto_nhds_unique h_lhs (h_rhs.congr fun r ↦ (h_eq_r r).symm)

private lemma markovTrajectoryMeasure_ae_kernel_of_ae_succ [StandardBorelSpace S] [Nonempty S]
    {h₁ h₂ : S → ℝ} (h₁m : StronglyMeasurable h₁) (h₂m : StronglyMeasurable h₂) {n : ℕ}
    (hae : (fun ω : ℕ → S ↦ h₁ (ω (n + 1))) =ᵐ[markovTrajectoryMeasure K μ]
      fun ω ↦ h₂ (ω (n + 1))) :
    ∀ᵐ ω ∂(markovTrajectoryMeasure K μ), h₁ =ᵐ[K (ω n)] h₂ := by
  let P := markovTrajectoryMeasure K μ
  let E : Set S := {y | h₁ y ≠ h₂ y}
  have hE : MeasurableSet E := (measurableSet_eq_fun h₁m.measurable h₂m.measurable).compl
  have h_ind_sm : StronglyMeasurable (E.indicator (fun _ : S ↦ (1 : ℝ))) :=
    stronglyMeasurable_const.indicator hE
  have h_ind_bd : ∀ y, ‖E.indicator (fun _ : S ↦ (1 : ℝ)) y‖ ≤ 1 := fun y ↦ by
    by_cases hy : y ∈ E <;> simp [hy]
  have h_det := markovTrajectoryMeasure_condExp_succ K μ h_ind_sm h_ind_bd n
  have h_int_zero : ∫ ω, markovOperator K (E.indicator (fun _ ↦ (1 : ℝ))) (ω n) ∂P = 0 := by
    rw [← integral_congr_ae h_det, integral_condExp (Filtration.piLE.le n)]
    refine integral_eq_zero_of_ae (hae.mono fun ω hω ↦ ?_)
    have hnot : ω (n + 1) ∉ E := fun hmem ↦ hmem hω
    simp [Set.indicator_of_notMem hnot]
  have h_nn : ∀ ω : ℕ → S, 0 ≤ markovOperator K (E.indicator (fun _ ↦ (1 : ℝ))) (ω n) := fun ω ↦
    integral_nonneg fun y ↦ by by_cases hy : y ∈ E <;> simp [hy]
  have h_op_int : Integrable (fun ω ↦ markovOperator K (E.indicator (fun _ ↦ (1 : ℝ))) (ω n)) P :=
    Integrable.of_bound
      (h_ind_sm.integral_kernel.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable 1
      (ae_of_all _ fun ω ↦ by
        have := norm_integral_le_of_norm_le_const (μ := K (ω n)) (C := 1) (ae_of_all _ h_ind_bd)
        simpa [markovOperator, measureReal_def, measure_univ] using this)
  have h_ae_zero := (integral_eq_zero_iff_of_nonneg h_nn h_op_int).mp h_int_zero
  filter_upwards [h_ae_zero] with ω hω
  have hω0 : markovOperator K (E.indicator (fun _ ↦ (1 : ℝ))) (ω n) = 0 := hω
  have h_m_eq : (K (ω n) E).toReal = 0 := by
    have : markovOperator K (E.indicator (fun _ ↦ (1 : ℝ))) (ω n) = (K (ω n) E).toReal := by
      simp [markovOperator, integral_indicator hE, measureReal_def]
    linarith
  have h_m_zero : K (ω n) E = 0 :=
    (ENNReal.toReal_eq_zero_iff _).mp h_m_eq |>.resolve_right (measure_ne_top _ _)
  exact ae_iff.mpr h_m_zero

private lemma markovTrajectoryMeasure_condExp_succ_integrable [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) {n : ℕ}
    (hint : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) (markovTrajectoryMeasure K μ)) :
    (∀ᵐ ω ∂(markovTrajectoryMeasure K μ), Integrable g (K (ω n))) ∧
      Integrable (fun ω : ℕ → S ↦ markovOperator K g (ω n)) (markovTrajectoryMeasure K μ) ∧
      (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + 1)) | Filtration.piLE n]
        =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ markovOperator K g (ω n) := by
  let P := markovTrajectoryMeasure K μ
  let gp : S → ℝ := fun x ↦ max (g x) 0
  let gm : S → ℝ := fun x ↦ max (-g x) 0
  have hgp_sm : StronglyMeasurable gp := hg.sup stronglyMeasurable_const
  have hgm_sm : StronglyMeasurable gm := hg.neg.sup stronglyMeasurable_const
  have hgp_nn : ∀ x, 0 ≤ gp x := fun x ↦ le_max_right _ _
  have hgm_nn : ∀ x, 0 ≤ gm x := fun x ↦ le_max_right _ _
  have hgp_int : Integrable (fun ω ↦ gp (ω (n + 1))) P := hint.pos_part
  have hgm_int : Integrable (fun ω ↦ gm (ω (n + 1))) P := hint.neg_part
  obtain ⟨hp_ae, hp_op_int⟩ :=
    markovTrajectoryMeasure_ae_integrable_kernel K μ hgp_sm hgp_nn hgp_int
  obtain ⟨hm_ae, hm_op_int⟩ :=
    markovTrajectoryMeasure_ae_integrable_kernel K μ hgm_sm hgm_nn hgm_int
  have hsplit : ∀ x, g x = gp x - gm x := fun x ↦ by
    dsimp only [gp, gm]
    rcases le_total 0 (g x) with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  have h_ae_int : ∀ᵐ ω ∂P, Integrable g (K (ω n)) := by
    filter_upwards [hp_ae, hm_ae] with ω hp hm
    exact (hp.sub hm).congr (ae_of_all _ fun y ↦ (hsplit y).symm)
  have h_op_eq : (fun ω ↦ markovOperator K g (ω n)) =ᵐ[P]
      fun ω ↦ markovOperator K gp (ω n) - markovOperator K gm (ω n) := by
    filter_upwards [hp_ae, hm_ae] with ω hp hm
    dsimp only [markovOperator]
    rw [show g = fun y ↦ gp y - gm y from funext hsplit, integral_sub hp hm]
  have h_op_int : Integrable (fun ω ↦ markovOperator K g (ω n)) P :=
    (hp_op_int.sub hm_op_int).congr h_op_eq.symm
  have hce_p := markovTrajectoryMeasure_condExp_succ_nonneg K μ hgp_sm hgp_nn hgp_int
  have hce_m := markovTrajectoryMeasure_condExp_succ_nonneg K μ hgm_sm hgm_nn hgm_int
  have hce : P[fun ω ↦ g (ω (n + 1)) | Filtration.piLE n] =ᵐ[P]
      fun ω ↦ markovOperator K g (ω n) := by
    have hsub : (fun ω : ℕ → S ↦ g (ω (n + 1))) =
        (fun ω ↦ gp (ω (n + 1))) - (fun ω ↦ gm (ω (n + 1))) := funext fun ω ↦ hsplit (ω (n + 1))
    rw [hsub]
    filter_upwards [condExp_sub hgp_int hgm_int (Filtration.piLE n), hce_p, hce_m, h_op_eq]
      with ω h1 hp hm heq
    rw [h1, Pi.sub_apply, hp, hm, ← heq]
  exact ⟨h_ae_int, h_op_int, hce⟩

private lemma markovTrajectoryMeasure_condExp_add_integrable [StandardBorelSpace S] [Nonempty S]
    {g : S → ℝ} (hg : StronglyMeasurable g) (k : ℕ)
    (hint : ∀ n, Integrable (fun ω : ℕ → S ↦ g (ω n)) (markovTrajectoryMeasure K μ)) :
    ∀ n, Integrable (fun ω : ℕ → S ↦ ((markovOperator K)^[k] g) (ω n))
        (markovTrajectoryMeasure K μ) ∧
      (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + k)) | Filtration.piLE n]
        =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ ((markovOperator K)^[k] g) (ω n) := by
  induction k generalizing g with
  | zero =>
    intro n
    refine ⟨hint n, ?_⟩
    have hc := condExp_of_stronglyMeasurable (μ := markovTrajectoryMeasure K μ)
      (Filtration.piLE.le n)
      (hg.comp_measurable (Filtration.measurable_eval_piLE (X := fun _ : ℕ ↦ S) (le_refl n)))
      (hint n)
    have hc' : (markovTrajectoryMeasure K μ)[fun ω : ℕ → S ↦ g (ω n) | Filtration.piLE n] =
        fun ω : ℕ → S ↦ g (ω n) := hc
    simpa only [Nat.add_zero, iterate_zero_apply] using hc'.eventuallyEq
  | succ k ih =>
    have hKg_sm : StronglyMeasurable (markovOperator K g) := hg.integral_kernel
    have hKg_int : ∀ m, Integrable (fun ω : ℕ → S ↦ markovOperator K g (ω m))
        (markovTrajectoryMeasure K μ) := fun m ↦
      (markovTrajectoryMeasure_condExp_succ_integrable K μ hg (hint (m + 1))).2.1
    intro n
    obtain ⟨h_op_int, h_ih⟩ := ih hKg_sm hKg_int n
    have h_step := (markovTrajectoryMeasure_condExp_succ_integrable K μ hg (hint (n + k + 1))).2.2
    have htower := condExp_condExp_of_le (μ := markovTrajectoryMeasure K μ)
      (f := fun ω : ℕ → S ↦ g (ω ((n + k) + 1)))
      (Filtration.piLE.mono (Nat.le_add_right n k)) (Filtration.piLE.le (n + k))
    have hchain := htower.symm.trans
      ((condExp_congr_ae (m := Filtration.piLE n) h_step).trans h_ih)
    refine ⟨by simpa only [iterate_succ_apply] using h_op_int, ?_⟩
    simpa only [Nat.add_assoc, iterate_succ_apply] using hchain

/-- **Discrete-time `L¹` strong Markov property (`4.06`):**
On any nonempty standard Borel state space `S`, for any Markov kernel `K`, any initial probability
law `μ`, any almost surely finite stopping time `τ : (ℕ → S) → WithTop ℕ`, and any strongly
measurable observable `g : S → ℝ` whose trajectory marginals `ω ↦ g (ω n)` and stopped future
value `ω ↦ g (ω ((τ ω).untopA + k))` are integrable under `markovTrajectoryMeasure K μ`,
`𝔼[g (X_{τ+k}) | ℱ_τ] =ᵐ ((markovOperator K)^[k] g) (X_τ)`.

Adapted from [kallenberg2021]: differs from `markov_chain_strong_markov` by removing the uniform
boundedness assumption on `g` via truncation and monotone/dominated convergence on the kernel. -/
@[main_result, cite kallenberg2021 "Strong Markov property for integrable observables"
  (relation := adapted)]
theorem markov_chain_strong_markov_integrable [StandardBorelSpace S] [Nonempty S]
    {τ : (ℕ → S) → WithTop ℕ} (hτ : IsStoppingTime (Filtration.piLE (X := fun _ : ℕ ↦ S)) τ)
    (hfinite : ∀ᵐ ω ∂markovTrajectoryMeasure K μ, τ ω ≠ ⊤)
    {g : S → ℝ} (hg : StronglyMeasurable g) (k : ℕ)
    (hint : ∀ n, Integrable (fun ω : ℕ → S ↦ g (ω n)) (markovTrajectoryMeasure K μ))
    (hstop : Integrable (stoppedValue (fun n ω ↦ g (ω (n + k))) τ)
      (markovTrajectoryMeasure K μ)) :
    (markovTrajectoryMeasure K μ)[stoppedValue (fun n ω ↦ g (ω (n + k))) τ |
        hτ.measurableSpace] =ᵐ[markovTrajectoryMeasure K μ]
      fun ω ↦ ((markovOperator K)^[k] g) (ω (τ ω).untopA) :=
  hτ.condExp_stoppedValue (μ := markovTrajectoryMeasure K μ)
    (Y := fun n ω ↦ g (ω (n + k)))
    (G := fun n ω ↦ ((markovOperator K)^[k] g) (ω n)) hfinite
    (fun n ↦ hint (n + k)) hstop
    (fun n ↦ (markovTrajectoryMeasure_condExp_add_integrable K μ hg k hint n).2)

end DiscreteL1StrongMarkov

section ContinuousBrownianStrongMarkov

/-- Deterministic path shift `θ_d(x)(t) := x (d + t) - x d` on continuous real paths. -/
def wienerDetShift (d : ℝ≥0) (x : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun t ↦ x (d + t) - x d, by fun_prop⟩

/-- Deterministic path shift on `m`-dimensional continuous Wiener paths. -/
def multiWienerDetShift {m : ℕ} (d : ℝ≥0) (ω : MultiWienerPath m) : MultiWienerPath m :=
  fun j ↦ wienerDetShift d (ω j)

/-- Stopping-time path shift `Bt(ω)_j(t) := ω_j(τ(ω) + t) - ω_j(τ(ω))` on `MultiWienerPath m`. -/
def multiWienerShift {m : ℕ} (τ : MultiWienerPath m → WithTop ℝ≥0)
    (ω : MultiWienerPath m) : MultiWienerPath m :=
  fun j ↦ wienerDetShift ((τ ω).untopD 0) (ω j)

private lemma measurable_wienerDetShift (d : ℝ≥0) : Measurable (wienerDetShift d) := by
  rw [measurable_iff_comap_le, ContinuousMap.measurableSpace_eq_iSup_comap_eval,
    MeasurableSpace.comap_iSup]
  refine iSup_le fun t ↦ ?_
  rw [MeasurableSpace.comap_comp, ← ContinuousMap.measurableSpace_eq_iSup_comap_eval]
  rintro _ ⟨s, hs, rfl⟩
  exact ((ContinuousMap.measurable_eval (d + t)).sub (ContinuousMap.measurable_eval d)) hs

private lemma measurable_multiWiener_eval_uncurry {m : ℕ} (j : Fin m) :
    Measurable (fun q : MultiWienerPath m × ℝ≥0 ↦ q.1 j q.2) := by
  have hswap : Measurable (fun q : ℝ≥0 × MultiWienerPath m ↦ q.2 j q.1) :=
    measurable_uncurry_of_continuous_of_measurable
      (u := fun (s : ℝ≥0) (ω : MultiWienerPath m) ↦ ω j s)
      (fun ω ↦ (ω j).continuous)
      (fun s ↦ (ContinuousMap.measurable_eval s).comp (measurable_pi_apply j))
  exact hswap.comp measurable_swap

lemma measurable_multiWienerDetShift {m : ℕ} (d : ℝ≥0) :
    Measurable (multiWienerDetShift (m := m) d) :=
  Measurable.of_eval fun j ↦ (measurable_wienerDetShift d).comp (measurable_pi_apply j)

lemma measurable_multiWienerShift {m : ℕ} {τ : MultiWienerPath m → WithTop ℝ≥0}
    (hτ : Measurable τ) : Measurable (multiWienerShift τ) := by
  have hτu : Measurable (fun ω : MultiWienerPath m ↦ (τ ω).untopD 0) := by
    have huntop : Measurable (fun t : WithTop ℝ≥0 ↦ t.untopD 0) := by
      refine measurable_of_Iic fun r ↦ ?_
      have hpre : (fun t : WithTop ℝ≥0 ↦ t.untopD 0) ⁻¹' Set.Iic r =
          Set.Iic (r : WithTop ℝ≥0) ∪ {⊤} := by
        ext t
        cases t with
        | top =>
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff, or_true,
            iff_true]
          exact bot_le
        | coe s =>
          simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
            WithTop.coe_ne_top, or_false]
          change s ≤ r ↔ (s : WithTop ℝ≥0) ≤ (r : WithTop ℝ≥0)
          exact WithTop.coe_le_coe.symm
      rw [hpre]
      exact measurableSet_Iic.union (measurableSet_singleton ⊤)
    exact huntop.comp hτ
  have hcoord : ∀ j t, Measurable (fun ω : MultiWienerPath m ↦
      ω j ((τ ω).untopD 0 + t) - ω j ((τ ω).untopD 0)) := fun j t ↦
    ((measurable_multiWiener_eval_uncurry j).comp
      (measurable_id.prodMk (hτu.add measurable_const))).sub
      ((measurable_multiWiener_eval_uncurry j).comp (measurable_id.prodMk hτu))
  refine Measurable.of_eval fun j ↦ ?_
  have hle : MeasurableSpace.comap (fun ω : MultiWienerPath m ↦ multiWienerShift τ ω j)
      (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) ≤
      (inferInstance : MeasurableSpace (MultiWienerPath m)) := by
    have hcod := ContinuousMap.measurableSpace_eq_iSup_comap_eval (X := ℝ≥0) (Y := ℝ)
    calc MeasurableSpace.comap (fun ω : MultiWienerPath m ↦ multiWienerShift τ ω j)
            (inferInstance : MeasurableSpace C(ℝ≥0, ℝ))
        = MeasurableSpace.comap (fun ω : MultiWienerPath m ↦ multiWienerShift τ ω j)
            (⨆ t : ℝ≥0, MeasurableSpace.comap (fun f : C(ℝ≥0, ℝ) ↦ f t) inferInstance) := by
          rw [hcod]
      _ = ⨆ t : ℝ≥0, MeasurableSpace.comap
            (fun ω : MultiWienerPath m ↦ multiWienerShift τ ω j t) inferInstance := by
          rw [MeasurableSpace.comap_iSup]; congr 1; ext t; rw [MeasurableSpace.comap_comp]
      _ ≤ (inferInstance : MeasurableSpace (MultiWienerPath m)) :=
          iSup_le fun t ↦ (hcoord j t).comap_le
  exact measurable_iff_comap_le.mpr hle

private lemma wiener_restrict_map_increments (d : ℝ≥0) {C : Set C(ℝ≥0, ℝ)}
    (hC : MeasurableSet[wienerFiltration d] C) :
    ∀ (p : ℕ) (s : Fin (p + 1) → ℝ≥0), Monotone s →
      (wienerMeasure.restrict C).map (fun x (r : Fin p) ↦ x (d + s r.succ) - x (d + s r.castSucc)) =
        wienerMeasure C •
          Measure.pi (fun r : Fin p ↦ gaussianReal 0 (s r.succ - s r.castSucc)) := by
  have hB := isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
    ContinuousMap.measurable_eval
  intro p
  induction p with
  | zero =>
    intro s _
    have h_uniq : Unique (Fin 0 → ℝ) := inferInstance
    ext E hE
    by_cases hne : E.Nonempty
    · have hE_eq : E = Set.univ := Set.eq_univ_of_forall fun y ↦ by
        obtain ⟨z, hz⟩ := hne; rwa [Subsingleton.elim y z]
      subst hE_eq
      rw [Measure.map_apply (Measurable.of_eval fun r ↦ Fin.elim0 r) MeasurableSet.univ,
        Set.preimage_univ, Measure.restrict_apply_univ, Measure.smul_apply, smul_eq_mul,
        measure_univ, mul_one]
    · have hE_eq : E = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
      subst hE_eq; simp
  | succ p ih =>
    intro s hs
    let s' : Fin (p + 1) → ℝ≥0 := fun i ↦ s i.castSucc
    have hs' : Monotone s' := fun i j hij ↦ hs (Fin.castSucc_le_castSucc_iff.mpr hij)
    let F : C(ℝ≥0, ℝ) → (Fin p → ℝ) := fun x r ↦ x (d + s' r.succ) - x (d + s' r.castSucc)
    let u : ℝ≥0 := d + s (Fin.castSucc (Fin.last p))
    let v : ℝ≥0 := d + s (Fin.last (p + 1))
    have huv : u ≤ v := add_le_add le_rfl (hs (Fin.le_last _))
    have hvu : v - u = s (Fin.last (p + 1)) - s (Fin.castSucc (Fin.last p)) := by
      dsimp only [u, v]
      rw [add_tsub_add_eq_tsub_left]
    let inc : C(ℝ≥0, ℝ) → ℝ := fun x ↦ x v - x u
    have hF_meas_u : Measurable[wienerFiltration u] F := by
      let : MeasurableSpace C(ℝ≥0, ℝ) := wienerFiltration u
      refine Measurable.of_eval fun r ↦ ?_
      have h1 : d + s' r.succ ≤ u :=
        add_le_add le_rfl (hs (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r.succ)))
      have h2 : d + s' r.castSucc ≤ u :=
        add_le_add le_rfl (hs (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last r.castSucc)))
      have hm1 : Measurable[wienerFiltration u] (fun x : C(ℝ≥0, ℝ) ↦ x (d + s' r.succ)) :=
        ((hB.stronglyAdapted (d + s' r.succ)).mono (wienerFiltration.mono h1)).measurable
      have hm2 : Measurable[wienerFiltration u] (fun x : C(ℝ≥0, ℝ) ↦ x (d + s' r.castSucc)) :=
        ((hB.stronglyAdapted (d + s' r.castSucc)).mono (wienerFiltration.mono h2)).measurable
      exact hm1.sub hm2
    have hF_meas : Measurable F := hF_meas_u.mono (wienerFiltration.le u) le_rfl
    have hinc_meas : Measurable inc :=
      (ContinuousMap.measurable_eval v).sub (ContinuousMap.measurable_eval u)
    have hC_u : MeasurableSet[wienerFiltration u] C :=
      wienerFiltration.mono (le_add_of_nonneg_right bot_le) C hC
    have hC0 : MeasurableSet C := wienerFiltration.le u C hC_u
    have h_law_inc : wienerMeasure.map inc = gaussianReal 0 (v - u) :=
      (MathFin.hasLaw_increment hB.toIsPreBrownianReal huv).map_eq
    have h_prod_eq : (wienerMeasure.restrict C).map (fun x ↦ (F x, inc x)) =
        ((wienerMeasure.restrict C).map F).prod (gaussianReal 0 (v - u)) := by
      have : IsFiniteMeasure ((wienerMeasure.restrict C).map (fun x ↦ (F x, inc x))) :=
        Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ((wienerMeasure.restrict C).map F) :=
        Measure.isFiniteMeasure_map _ _
      refine (Measure.prod_eq fun U V hU hV ↦ ?_).symm
      rw [Measure.map_apply (hF_meas.prodMk hinc_meas) (hU.prod hV),
        Measure.restrict_apply ((hF_meas.prodMk hinc_meas) (hU.prod hV)),
        Measure.map_apply hF_meas hU, Measure.restrict_apply (hF_meas hU), ← h_law_inc,
        Measure.map_apply hinc_meas hV]
      have h_ind := hB.indep u v huv
      rw [Indep_iff] at h_ind
      have h_left : MeasurableSet[MeasurableSpace.comap inc inferInstance] (inc ⁻¹' V) :=
        ⟨V, hV, rfl⟩
      have h_right : MeasurableSet[wienerFiltration u] (F ⁻¹' U ∩ C) :=
        (hF_meas_u hU).inter hC_u
      have h_eq : wienerMeasure (inc ⁻¹' V ∩ (F ⁻¹' U ∩ C)) =
          wienerMeasure (inc ⁻¹' V) * wienerMeasure (F ⁻¹' U ∩ C) :=
        h_ind (inc ⁻¹' V) (F ⁻¹' U ∩ C) h_left h_right
      have h_set_eq : (fun x ↦ (F x, inc x)) ⁻¹' (U ×ˢ V) ∩ C =
          inc ⁻¹' V ∩ (F ⁻¹' U ∩ C) := by
        ext x; simp [and_left_comm, and_comm]
      rw [h_set_eq, h_eq, mul_comm]
    let snocFun : (Fin p → ℝ) × ℝ → (Fin (p + 1) → ℝ) := fun q ↦ Fin.snoc q.1 q.2
    have hsnoc_meas : Measurable snocFun := by
      refine Measurable.of_eval fun r ↦ ?_
      refine Fin.lastCases ?_ ?_ r
      · have : (fun q : (Fin p → ℝ) × ℝ ↦ snocFun q (Fin.last p)) = Prod.snd := by
          ext q; simp [snocFun]
        rw [this]; exact measurable_snd
      · intro i
        have : (fun q : (Fin p → ℝ) × ℝ ↦ snocFun q i.castSucc) = fun q ↦ q.1 i := by
          ext q; simp [snocFun]
        rw [this]; exact (measurable_pi_apply i).comp measurable_fst
    have h_comp_eq : (fun x (r : Fin (p + 1)) ↦ x (d + s r.succ) - x (d + s r.castSucc)) =
        snocFun ∘ fun x ↦ (F x, inc x) := by
      ext x r
      refine Fin.lastCases ?_ ?_ r
      · simp [snocFun, inc, u, v]
      · intro i
        dsimp only [Function.comp_apply, snocFun, F, s']
        rw [Fin.snoc_castSucc, Fin.castSucc_succ]
    rw [h_comp_eq, ← Measure.map_map hsnoc_meas (hF_meas.prodMk hinc_meas), h_prod_eq,
      ih s' hs', hvu]
    have h_smul_prod : (wienerMeasure C • Measure.pi (fun r : Fin p ↦
        gaussianReal 0 (s' r.succ - s' r.castSucc))).prod
        (gaussianReal 0 (s (Fin.last (p + 1)) - s (Fin.castSucc (Fin.last p)))) =
        wienerMeasure C • ((Measure.pi (fun r : Fin p ↦
          gaussianReal 0 (s' r.succ - s' r.castSucc))).prod
          (gaussianReal 0 (s (Fin.last (p + 1)) - s (Fin.castSucc (Fin.last p))))) := by
      let μ₁ := Measure.pi (fun r : Fin p ↦ gaussianReal 0 (s' r.succ - s' r.castSucc))
      let μ₂ := gaussianReal 0 (s (Fin.last (p + 1)) - s (Fin.castSucc (Fin.last p)))
      have : IsFiniteMeasure (wienerMeasure C • μ₁) :=
        ⟨by simp [Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
      have : IsFiniteMeasure ((wienerMeasure C • μ₁).prod μ₂) := inferInstance
      have : IsFiniteMeasure (wienerMeasure C • (μ₁.prod μ₂)) :=
        ⟨by simp [Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
      exact (Measure.prod_eq fun U V hU hV ↦ by
        rw [Measure.smul_apply, smul_eq_mul, Measure.prod_prod, Measure.smul_apply, smul_eq_mul,
          mul_assoc])
    rw [h_smul_prod]
    rw [Measure.map_smul]
    · congr 1
      refine (Measure.pi_eq fun A hA ↦ ?_).symm
      have hpre : snocFun ⁻¹' Set.univ.pi A =
          (Set.univ.pi (fun i : Fin p ↦ A i.castSucc)) ×ˢ A (Fin.last p) := by
        ext ⟨f, a⟩
        simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const, Set.mem_prod, snocFun]
        constructor
        · intro h
          exact ⟨fun i ↦ by simpa using h i.castSucc, by simpa using h (Fin.last p)⟩
        · rintro ⟨h1, h2⟩ r
          exact Fin.lastCases (by simpa using h2) (fun i ↦ by simpa using h1 i) r
      rw [Measure.map_apply hsnoc_meas (MeasurableSet.univ_pi hA), hpre,
        Measure.prod_prod, Measure.pi_pi, Fin.prod_univ_castSucc]
      rfl
    · exact hsnoc_meas.aemeasurable

private lemma wiener_det_shift_restrict_map (d : ℝ≥0) {C : Set C(ℝ≥0, ℝ)}
    (hC : MeasurableSet[wienerFiltration d] C) :
    (wienerMeasure.restrict C).map (wienerDetShift d) = wienerMeasure C • wienerMeasure := by
  let ν₁ := (wienerMeasure.restrict C).map (wienerDetShift d)
  let ν₂ := wienerMeasure C • wienerMeasure
  have : IsFiniteMeasure ν₁ := Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure ν₂ :=
    ⟨by simp [ν₂, Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
  -- Compare finite-dimensional pushforwards on all finite tuples `t : Fin k → ℝ≥0`.
  have h_fin : ∀ {k : ℕ} (t : Fin k → ℝ≥0),
      ν₁.map (fun x (i : Fin k) ↦ x (t i)) = ν₂.map (fun x (i : Fin k) ↦ x (t i)) := by
    intro k t
    let S : Finset ℝ≥0 := insert 0 (Finset.univ.image t)
    have hS_ne : S.Nonempty := ⟨0, Finset.mem_insert_self _ _⟩
    have hS_card : 1 ≤ S.card := Finset.card_pos.mpr hS_ne
    let p : ℕ := S.card - 1
    have hp_eq : p + 1 = S.card := Nat.sub_add_cancel hS_card
    let s : Fin (p + 1) → ℝ≥0 := fun r ↦ S.orderEmbOfFin hp_eq.symm r
    have hs_mono : Monotone s := (S.orderEmbOfFin hp_eq.symm).monotone
    have hs_zero : s 0 = 0 := by
      have h0_mem : (0 : ℝ≥0) ∈ S := Finset.mem_insert_self _ _
      have hrange := Finset.range_orderEmbOfFin S hp_eq.symm
      have h0_range : (0 : ℝ≥0) ∈ Set.range (S.orderEmbOfFin hp_eq.symm) := by rwa [hrange]
      obtain ⟨r, hr⟩ := h0_range
      exact le_antisymm ((hs_mono (Fin.zero_le r)).trans hr.le) bot_le
    have ht_idx : ∀ i : Fin k, ∃ j : Fin (p + 1), s j = t i := fun i ↦ by
      have hmem : t i ∈ S :=
        Finset.mem_insert_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ i))
      have hrange := Finset.range_orderEmbOfFin S hp_eq.symm
      have : t i ∈ Set.range (S.orderEmbOfFin hp_eq.symm) := by rwa [hrange]
      exact this
    choose idx hidx using ht_idx
    let L : (Fin p → ℝ) → (Fin k → ℝ) := fun w i ↦
      ∑ r : Fin p, if r.castSucc < idx i then w r else 0
    have hL_meas : Measurable L := Measurable.of_eval fun i ↦
      Finset.measurable_sum Finset.univ fun r _ ↦ by
        split_ifs <;> [exact measurable_pi_apply r; exact measurable_const]
    have htelescope : ∀ (x : C(ℝ≥0, ℝ)) (c : ℝ≥0) (j : Fin (p + 1)),
        (∑ r : Fin p, if r.castSucc < j then x (c + s r.succ) - x (c + s r.castSucc) else 0) =
          x (c + s j) - x (c + s 0) := by
      intro x c j
      induction j using Fin.induction with
      | zero => simp
      | succ j ih =>
        have h_eq : ∀ r : Fin p,
            (if r.castSucc < j.succ then x (c + s r.succ) - x (c + s r.castSucc) else 0) =
            (if r.castSucc < j.castSucc then x (c + s r.succ) - x (c + s r.castSucc) else 0) +
            (if r = j then x (c + s r.succ) - x (c + s r.castSucc) else 0) := by
          intro r
          by_cases hlt : r.castSucc < j.castSucc
          · have hlt' : r.castSucc < j.succ := hlt.trans (Fin.castSucc_lt_succ)
            have hne : r ≠ j := fun h ↦ by subst h; exact lt_irrefl _ hlt
            simp [hlt, hlt', hne]
          · by_cases heq : r = j
            · subst heq; simp
            · have hgt : j.castSucc < r.castSucc :=
                lt_of_le_of_ne (le_of_not_gt hlt) (fun h ↦ heq (Fin.castSucc_inj.mp h.symm))
              have hnot : ¬ r.castSucc < j.succ := by
                intro h
                have hle : r.val ≤ j.val := Nat.lt_succ_iff.mp (Fin.lt_def.mp h)
                exact not_lt_of_ge hle (Fin.lt_def.mp hgt)
              simp [hlt, hnot, heq]
        simp_rw [h_eq, Finset.sum_add_distrib, ih, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
        ring
    have hev_meas : Measurable (fun x : C(ℝ≥0, ℝ) ↦ fun i : Fin k ↦ x (t i)) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
    have h_inc_d : (fun x : C(ℝ≥0, ℝ) ↦ fun i : Fin k ↦ wienerDetShift d x (t i)) =
        L ∘ (fun x (r : Fin p) ↦ x (d + s r.succ) - x (d + s r.castSucc)) := by
      ext x i
      dsimp only [Function.comp_apply, L, wienerDetShift]
      rw [htelescope x d (idx i), hs_zero, add_zero, hidx i]
      rfl
    have h_inc_0_ae : (fun x : C(ℝ≥0, ℝ) ↦ fun i : Fin k ↦ x (t i)) =ᵐ[wienerMeasure]
        L ∘ (fun x (r : Fin p) ↦ x (0 + s r.succ) - x (0 + s r.castSucc)) := by
      have h0 : ∀ᵐ x ∂wienerMeasure, x 0 = 0 := by
        have hl := isBrownianReal_wienerMeasure.hasLaw_eval 0
        have h0_eq : wienerMeasure {x : C(ℝ≥0, ℝ) | x 0 ≠ 0} = 0 := by
          change wienerMeasure ((fun x : C(ℝ≥0, ℝ) ↦ x 0) ⁻¹' {0}ᶜ) = 0
          rw [← Measure.map_apply (ContinuousMap.measurable_eval 0)
            (measurableSet_singleton 0).compl, hl.map_eq, gaussianReal_zero_var,
            Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
          simp
        exact ae_iff.mpr h0_eq
      filter_upwards [h0] with x hx
      ext i
      dsimp only [Function.comp_apply, L]
      rw [htelescope x 0 (idx i), hs_zero, zero_add, zero_add, hidx i, hx, sub_zero]
    have h_univ : MeasurableSet[wienerFiltration 0] (Set.univ : Set C(ℝ≥0, ℝ)) :=
      MeasurableSet.univ
    have h1 : ν₁.map (fun x (i : Fin k) ↦ x (t i)) =
        (wienerMeasure C • Measure.pi (fun r : Fin p ↦
          gaussianReal 0 (s r.succ - s r.castSucc))).map L := by
      let inc_d : C(ℝ≥0, ℝ) → (Fin p → ℝ) := fun x r ↦ x (d + s r.succ) - x (d + s r.castSucc)
      have hinc_d_m : Measurable inc_d :=
        Measurable.of_eval fun r ↦
          (ContinuousMap.measurable_eval (d + s r.succ)).sub
            (ContinuousMap.measurable_eval (d + s r.castSucc))
      dsimp only [ν₁]
      rw [Measure.map_map hev_meas (measurable_wienerDetShift d),
        show ((fun x i ↦ x (t i)) ∘ wienerDetShift d) = L ∘ inc_d from h_inc_d,
        ← Measure.map_map hL_meas hinc_d_m,
        wiener_restrict_map_increments d hC p s hs_mono]
    have h2 : wienerMeasure.map (fun x (i : Fin k) ↦ x (t i)) =
        (Measure.pi (fun r : Fin p ↦ gaussianReal 0 (s r.succ - s r.castSucc))).map L := by
      let inc_0 : C(ℝ≥0, ℝ) → (Fin p → ℝ) := fun x r ↦ x (0 + s r.succ) - x (0 + s r.castSucc)
      have hinc_0_m : Measurable inc_0 :=
        Measurable.of_eval fun r ↦
          (ContinuousMap.measurable_eval (0 + s r.succ)).sub
            (ContinuousMap.measurable_eval (0 + s r.castSucc))
      rw [Measure.map_congr h_inc_0_ae,
        show L ∘ (fun x (r : Fin p) ↦ x (0 + s r.succ) - x (0 + s r.castSucc)) = L ∘ inc_0 from rfl,
        ← Measure.map_map hL_meas hinc_0_m]
      have h_u := wiener_restrict_map_increments 0 h_univ p s hs_mono
      rw [Measure.restrict_univ, measure_univ, one_smul] at h_u
      exact congrArg (Measure.map L) h_u
    rw [h1]
    dsimp only [ν₂]
    rw [Measure.map_smul, Measure.map_smul, ← h2]
    · exact hev_meas.aemeasurable
    · exact hL_meas.aemeasurable
  -- Deduce `ν₁ = ν₂` from finite-dimensional pushforwards via `ext_of_generateFrom_of_iUnion`
  -- on the π-system of finite-dimensional measurable rectangles.
  let cyl : Set (Set C(ℝ≥0, ℝ)) :=
    {E | ∃ (I : Finset ℝ≥0) (A : Set (I → ℝ)),
      MeasurableSet A ∧ E = (fun x : C(ℝ≥0, ℝ) ↦ fun t : I ↦ x t) ⁻¹' A}
  have hpi : IsPiSystem cyl := by
    rintro E₁ ⟨I₁, A₁, hA₁, rfl⟩ E₂ ⟨I₂, A₂, hA₂, rfl⟩ _
    let J := I₁ ∪ I₂
    let p₁ : (J → ℝ) → (I₁ → ℝ) := fun f t ↦ f ⟨t.1, Finset.mem_union_left I₂ t.2⟩
    let p₂ : (J → ℝ) → (I₂ → ℝ) := fun f t ↦ f ⟨t.1, Finset.mem_union_right I₁ t.2⟩
    refine ⟨J, p₁ ⁻¹' A₁ ∩ p₂ ⁻¹' A₂,
      ((Measurable.of_eval fun t ↦ measurable_pi_apply _ ) hA₁).inter
        ((Measurable.of_eval fun t ↦ measurable_pi_apply _ ) hA₂), ?_⟩
    ext x; simp [p₁, p₂]
  have hgen : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.generateFrom cyl := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ ?_
      rintro E ⟨B, hB, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ⟨{t},
        (fun f : ({t} : Finset ℝ≥0) → ℝ ↦ f ⟨t, Finset.mem_singleton_self t⟩) ⁻¹' B,
        (measurable_pi_apply _) hB, rfl⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro E ⟨I, A, hA, rfl⟩
      let m0 : MeasurableSpace C(ℝ≥0, ℝ) :=
        ⨆ t : ℝ≥0, MeasurableSpace.comap (fun x : C(ℝ≥0, ℝ) ↦ x t) inferInstance
      have h_ev : Measurable[m0] (fun x : C(ℝ≥0, ℝ) ↦ fun t : I ↦ x t) := by
        let : MeasurableSpace C(ℝ≥0, ℝ) := m0
        refine Measurable.of_eval fun t ↦ fun S hS ↦ ?_
        exact le_iSup (fun s : ℝ≥0 ↦
          MeasurableSpace.comap (fun x : C(ℝ≥0, ℝ) ↦ x s) inferInstance) t.1 _ ⟨S, hS, rfl⟩
      exact h_ev hA
  refine ext_of_generate_finite cyl hgen hpi (fun E hE ↦ ?_) ?_
  · obtain ⟨I, A, hA, rfl⟩ := hE
    let e := I.equivFin
    let t : Fin I.card → ℝ≥0 := fun i ↦ (e.symm i).1
    let A' : Set (Fin I.card → ℝ) := (fun f : Fin I.card → ℝ ↦ fun r : I ↦ f (e r)) ⁻¹' A
    have hA' : MeasurableSet A' := (Measurable.of_eval fun r ↦ measurable_pi_apply (e r)) hA
    have hpre : ((fun x : C(ℝ≥0, ℝ) ↦ fun r : I ↦ x r) ⁻¹' A) =
        (fun x : C(ℝ≥0, ℝ) ↦ fun i : Fin I.card ↦ x (t i)) ⁻¹' A' := by
      ext x; simp [A', t]
    rw [hpre]
    have hm_t : Measurable (fun x : C(ℝ≥0, ℝ) ↦ fun i : Fin I.card ↦ x (t i)) :=
      Measurable.of_eval fun i ↦ ContinuousMap.measurable_eval (t i)
    rw [← Measure.map_apply hm_t hA', ← Measure.map_apply hm_t hA', h_fin t]
  · simp [Measure.map_apply (measurable_wienerDetShift d) MeasurableSet.univ, measure_univ]

private def multiCylSets (m : ℕ) (u : ℝ≥0) : Set (Set (MultiWienerPath m)) :=
  {S | ∃ A : Fin m → Set C(ℝ≥0, ℝ),
    (∀ k, MeasurableSet[wienerFiltration u] (A k)) ∧ S = Set.univ.pi A}

private lemma isPiSystem_multiCylSets (m : ℕ) (u : ℝ≥0) : IsPiSystem (multiCylSets m u) := by
  rintro S₁ ⟨A₁, hA₁, rfl⟩ S₂ ⟨A₂, hA₂, rfl⟩ _
  refine ⟨fun k ↦ A₁ k ∩ A₂ k, fun k ↦ (hA₁ k).inter (hA₂ k), ?_⟩
  ext ω
  simp [Set.mem_pi, forall_and]

private lemma generateFrom_multiCylSets_eq (m : ℕ) (u : ℝ≥0) :
    MeasurableSpace.generateFrom (multiCylSets m u) = multiWienerFiltration m u := by
  change MeasurableSpace.generateFrom (multiCylSets m u) =
    ⨆ j : Fin m, (wienerFiltration u).comap (fun ω : MultiWienerPath m ↦ ω j)
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨A, hA, rfl⟩
    rw [Set.univ_pi_eq_iInter]
    refine MeasurableSet.iInter fun k ↦ ?_
    exact le_iSup (fun j ↦ (wienerFiltration u).comap (fun ω : MultiWienerPath m ↦ ω j)) k
      _ ⟨A k, hA k, rfl⟩
  · refine iSup_le fun j ↦ ?_
    rintro S ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) j B,
      fun k ↦ ?_, ?_⟩
    · by_cases hk : k = j
      · subst hk; simp [hB]
      · simp [hk, MeasurableSet.univ]
    · ext ω
      simp [Set.mem_pi, Function.update_apply]

lemma multiWiener_det_shift_restrict_map {m : ℕ} (d : ℝ≥0)
    {C : Set (MultiWienerPath m)} (hC : MeasurableSet[multiWienerFiltration m d] C) :
    ((multiWienerMeasure m).restrict C).map (multiWienerDetShift d) =
      multiWienerMeasure m C • multiWienerMeasure m := by
  have : IsFiniteMeasure (((multiWienerMeasure m).restrict C).map (multiWienerDetShift d)) :=
    Measure.isFiniteMeasure_map _ _
  have : IsFiniteMeasure (multiWienerMeasure m C • multiWienerMeasure m) :=
    ⟨by simp [Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
  -- Show the identity on cylinder rectangles `Set.univ.pi B`, then induct on `C`.
  let μ := multiWienerMeasure m
  let θ := multiWienerDetShift (m := m) d
  have h_rect : ∀ (B : Fin m → Set C(ℝ≥0, ℝ)), (∀ j, MeasurableSet (B j)) →
      μ (C ∩ θ ⁻¹' Set.univ.pi B) = μ C * μ (Set.univ.pi B) := by
    intro B hB
    let E := θ ⁻¹' Set.univ.pi B
    have hE0 : MeasurableSet E :=
      (measurable_multiWienerDetShift d) (MeasurableSet.univ_pi hB)
    refine MeasurableSpace.induction_on_inter
      (C := fun U _ ↦ μ (U ∩ E) = μ U * μ (Set.univ.pi B))
      (h_eq := (generateFrom_multiCylSets_eq m d).symm) (h_inter := isPiSystem_multiCylSets m d)
      (empty := by simp) (basic := ?_) (compl := ?_) (iUnion := ?_) C hC
    · rintro U ⟨A, hA, rfl⟩
      have h_inter : Set.univ.pi A ∩ E =
          Set.univ.pi (fun j ↦ A j ∩ wienerDetShift d ⁻¹' B j) := by
        ext ω; simp [E, θ, multiWienerDetShift, Set.mem_pi, forall_and]
      have h_fact : ∀ j, wienerMeasure (A j ∩ wienerDetShift d ⁻¹' B j) =
          wienerMeasure (A j) * wienerMeasure (B j) := fun j ↦ by
        have h1 := wiener_det_shift_restrict_map d (hA j)
        have h2 := congrArg (fun ν : Measure C(ℝ≥0, ℝ) ↦ ν (B j)) h1
        rw [Measure.map_apply (measurable_wienerDetShift d) (hB j),
          Measure.restrict_apply ((measurable_wienerDetShift d) (hB j)),
          Measure.smul_apply, smul_eq_mul, Set.inter_comm] at h2
        exact h2
      rw [h_inter, show μ = Measure.pi (fun _ : Fin m ↦ wienerMeasure) from rfl,
        Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      simp_rw [h_fact, Finset.prod_mul_distrib]
    · intro U hU hU_eq
      have hU0 : MeasurableSet U := (multiWienerFiltration m).le d U hU
      have h_s1 : μ (Uᶜ ∩ E) + μ (U ∩ E) = μ E := by
        rw [← measure_union (disjoint_compl_left.mono Set.inter_subset_left Set.inter_subset_left)
            (hU0.inter hE0), ← Set.union_inter_distrib_right, Set.compl_union_self, Set.univ_inter]
      have hE_eq : μ E = μ (Set.univ.pi B) := by
        have h_u_mem : (Set.univ : Set (MultiWienerPath m)) ∈ multiCylSets m d :=
          ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩
        have h_univ : μ (Set.univ ∩ E) = μ Set.univ * μ (Set.univ.pi B) := by
          obtain ⟨A, hA, hA_eq⟩ := h_u_mem
          have h_inter : Set.univ.pi A ∩ E =
              Set.univ.pi (fun j ↦ A j ∩ wienerDetShift d ⁻¹' B j) := by
            ext ω; simp [E, θ, multiWienerDetShift, Set.mem_pi, forall_and]
          rw [hA_eq, h_inter, show μ = Measure.pi (fun _ : Fin m ↦ wienerMeasure) from rfl,
            Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
          have h_fact : ∀ j, wienerMeasure (A j ∩ wienerDetShift d ⁻¹' B j) =
              wienerMeasure (A j) * wienerMeasure (B j) := fun j ↦ by
            have h1 := wiener_det_shift_restrict_map d (hA j)
            have h2 := congrArg (fun ν : Measure C(ℝ≥0, ℝ) ↦ ν (B j)) h1
            rw [Measure.map_apply (measurable_wienerDetShift d) (hB j),
              Measure.restrict_apply ((measurable_wienerDetShift d) (hB j)),
              Measure.smul_apply, smul_eq_mul, Set.inter_comm] at h2
            exact h2
          simp_rw [h_fact, Finset.prod_mul_distrib]
        simpa [measure_univ] using h_univ
      have h_s2 : μ Uᶜ + μ U = 1 := by
        rw [measure_compl hU0 (measure_ne_top _ _), measure_univ,
          tsub_add_cancel_of_le prob_le_one]
      rw [hU_eq, hE_eq] at h_s1
      have h_sub : μ (Uᶜ ∩ E) = μ (Set.univ.pi B) - μ U * μ (Set.univ.pi B) :=
        ENNReal.eq_sub_of_add_eq (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)) h_s1
      have h_rhs : μ Uᶜ * μ (Set.univ.pi B) = μ (Set.univ.pi B) - μ U * μ (Set.univ.pi B) := by
        rw [measure_compl hU0 (measure_ne_top _ _), measure_univ,
          ENNReal.sub_mul (fun _ _ ↦ measure_ne_top _ _), one_mul]
      rw [h_sub, h_rhs]
    · intro f hf_disj hfm hf_eq
      have hf0 : ∀ n, MeasurableSet (f n) := fun n ↦ (multiWienerFiltration m).le d _ (hfm n)
      have h_iU : (⋃ n, f n) ∩ E = ⋃ n, (f n ∩ E) := Set.iUnion_inter _ _
      rw [h_iU, measure_iUnion (hf_disj.mono fun i j h ↦
          h.mono Set.inter_subset_left Set.inter_subset_left) (fun n ↦ (hf0 n).inter hE0),
        measure_iUnion hf_disj hf0]
      simp_rw [hf_eq]
      exact ENNReal.tsum_mul_right
  by_cases hC0 : μ C = 0
  · ext E hE
    rw [Measure.map_apply (measurable_multiWienerDetShift d) hE,
      Measure.restrict_apply ((measurable_multiWienerDetShift d) hE),
      Measure.smul_apply, smul_eq_mul, hC0, zero_mul]
    exact measure_mono_null Set.inter_subset_right hC0
  · have h_eq : (μ C)⁻¹ • ((μ.restrict C).map θ) = Measure.pi (fun _ : Fin m ↦ wienerMeasure) := by
      refine (Measure.pi_eq fun B hB ↦ ?_).symm
      rw [Measure.smul_apply, smul_eq_mul,
        Measure.map_apply (measurable_multiWienerDetShift d) (MeasurableSet.univ_pi hB),
        Measure.restrict_apply ((measurable_multiWienerDetShift d) (MeasurableSet.univ_pi hB)),
        Set.inter_comm, h_rect B hB, ← mul_assoc,
        ENNReal.inv_mul_cancel hC0 (measure_ne_top _ _), one_mul]
      rw [show μ = Measure.pi (fun _ : Fin m ↦ wienerMeasure) from rfl, Measure.pi_pi]
    have h_mul := congrArg (fun ν : Measure (MultiWienerPath m) ↦ μ C • ν) h_eq
    rw [smul_smul, ENNReal.mul_inv_cancel hC0 (measure_ne_top _ _), one_smul] at h_mul
    exact h_mul

/-- Upper dyadic approximation `τ_n⁺(s) := (⌊2^n s⌋ + 1) / 2^n` (with value `0` at `⊤`). -/
def dyadicUpperNN (n : ℕ) (t : WithTop ℝ≥0) : ℝ≥0 :=
  match t with
  | none => 0
  | some s => ((Nat.floor ((2 : ℝ≥0) ^ n * s) + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n

lemma measurable_dyadicUpperNN (n : ℕ) : Measurable (dyadicUpperNN n) := by
  refine measurable_of_Iic fun r ↦ ?_
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  let k : ℕ := Nat.floor ((2 : ℝ≥0) ^ n * r)
  have hpre : dyadicUpperNN n ⁻¹' Set.Iic r =
      {⊤} ∪ if k = 0 then ∅ else Set.Iio (((k : ℝ≥0) / (2 : ℝ≥0) ^ n) : WithTop ℝ≥0) := by
    ext x
    cases x with
    | top => simp [dyadicUpperNN]
    | coe s =>
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_union, Set.mem_singleton_iff,
        WithTop.coe_ne_top, false_or]
      have h_lhs : dyadicUpperNN n (s : WithTop ℝ≥0) ≤ r ↔
          Nat.floor ((2 : ℝ≥0) ^ n * s) + 1 ≤ k := by
        dsimp only [dyadicUpperNN, k]
        rw [div_le_iff₀ h2pos, mul_comm r, ← Nat.le_floor_iff (by positivity)]
      rw [h_lhs]
      by_cases hk : k = 0
      · simp only [hk, ite_true, Set.mem_empty_iff_false, iff_false]
        omega
      · simp only [hk, ite_false, Set.mem_Iio, WithTop.coe_lt_coe]
        rw [lt_div_iff₀ h2pos, mul_comm s]
        constructor
        · intro h
          have h1 : Nat.floor ((2 : ℝ≥0) ^ n * s) < k := Nat.lt_of_succ_le h
          exact (Nat.floor_lt (by positivity)).mp h1
        · intro h
          exact Nat.succ_le_of_lt ((Nat.floor_lt (by positivity)).mpr h)
  rw [hpre]
  refine (measurableSet_singleton ⊤).union ?_
  by_cases hk : k = 0
  · simp [hk]
  · simp only [hk, ite_false]; exact measurableSet_Iio

lemma dyadicUpperNN_spec (n : ℕ) (s : ℝ≥0) :
    s < dyadicUpperNN n (s : WithTop ℝ≥0) ∧
      dyadicUpperNN n (s : WithTop ℝ≥0) ≤ s + 1 / (2 : ℝ≥0) ^ n := by
  have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
  have hfl1 : (2 : ℝ≥0) ^ n * s < ((Nat.floor ((2 : ℝ≥0) ^ n * s) + 1 : ℕ) : ℝ≥0) := by
    push_cast
    exact Nat.lt_floor_add_one _
  have hfl2 : ((Nat.floor ((2 : ℝ≥0) ^ n * s) : ℕ) : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s :=
    Nat.floor_le (by positivity)
  constructor
  · dsimp only [dyadicUpperNN]
    exact (lt_div_iff₀ h2pos).mpr (by simpa [mul_comm] using hfl1)
  · dsimp only [dyadicUpperNN]
    rw [div_le_iff₀ h2pos, add_mul, one_div_mul_cancel h2pos.ne']
    push_cast
    simpa [mul_comm] using add_le_add_right hfl2 1

/-- **Continuous-time `m`-dimensional Brownian strong Markov property (`4.06`):**
On the canonical `m`-dimensional continuous Wiener space `(MultiWienerPath m,
multiWienerFiltration m, multiWienerMeasure m)`, for any almost surely finite stopping time
`τ : MultiWienerPath m → WithTop ℝ≥0`, the shifted path
`multiWienerShift τ ω j t = ω j ((τ ω).untopD 0 + t) - ω j ((τ ω).untopD 0)` is independent of the
stopped σ-algebra `hτ.measurableSpace` and has exact law `multiWienerMeasure m`.

Adapted from [karatzasshreve1991]: differs from the source theorem by working directly with dyadic
upper approximations `τ_n ↓ τ` on the native natural filtration `multiWienerFiltration m`, avoiding
any right-continuity augmentation hypothesis. -/
@[main_result, cite karatzasshreve1991 "Brownian strong Markov property" (relation := adapted)]
theorem multiWiener_strong_markov_shift {m : ℕ}
    {τ : MultiWienerPath m → WithTop ℝ≥0}
    (hτ : IsStoppingTime (multiWienerFiltration m) τ)
    (hfinite : ∀ᵐ ω ∂(multiWienerMeasure m), τ ω ≠ ⊤) :
    Indep (MeasurableSpace.comap (multiWienerShift τ) inferInstance)
        hτ.measurableSpace (multiWienerMeasure m) ∧
      (multiWienerMeasure m).map (multiWienerShift τ) = multiWienerMeasure m := by
  let μ := multiWienerMeasure m
  let ℱ := multiWienerFiltration m
  let Bt := multiWienerShift τ
  have hτ_meas : Measurable τ := hτ.measurable.mono hτ.measurableSpace_le le_rfl
  have hBt_meas : Measurable Bt := measurable_multiWienerShift hτ_meas
  -- For any `A ∈ ℱ_τ`, prove `((μ.restrict A).map Bt) = μ A • μ`.
  have h_key : ∀ {A : Set (MultiWienerPath m)}, MeasurableSet[hτ.measurableSpace] A →
      (μ.restrict A).map Bt = μ A • μ := by
    intro A hA
    have hA0 : MeasurableSet A := hτ.measurableSpace_le A hA
    -- Step 1: Compare integrals of bounded continuous functions on finite-dimensional projections.
    have h_fin_bc : ∀ {k : ℕ} (t : Fin k → ℝ≥0) (g : (Fin m → Fin k → ℝ) →ᵇ ℝ),
        ∫ ω in A, g (fun j i ↦ Bt ω j (t i)) ∂μ =
          (μ A).toReal * ∫ ω, g (fun j i ↦ ω j (t i)) ∂μ := by
      intro k t g
      let ev : MultiWienerPath m → (Fin m → Fin k → ℝ) := fun ω j i ↦ ω j (t i)
      have hev_meas : Measurable ev :=
        Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
          (ContinuousMap.measurable_eval (t i)).comp (measurable_pi_apply j)
      let c_g : ℝ := ∫ ω, g (ev ω) ∂μ
      have h_eq_n : ∀ n : ℕ,
          ∫ ω in A, g (fun j i ↦
            ω j (dyadicUpperNN n (τ ω) + t i) - ω j (dyadicUpperNN n (τ ω))) ∂μ =
            (μ A).toReal * c_g := by
        intro n
        let d : ℕ → ℝ≥0 := fun r ↦ ((r + 1 : ℕ) : ℝ≥0) / (2 : ℝ≥0) ^ n
        let d0 : ℕ → ℝ≥0 := fun r ↦ (r : ℝ≥0) / (2 : ℝ≥0) ^ n
        let S : ℕ → Set (MultiWienerPath m) := fun r ↦
          A ∩ {ω | (d0 r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d r : WithTop ℝ≥0)}
        have hS_meas_d : ∀ r, MeasurableSet[ℱ (d r)] (S r) := fun r ↦ by
          have hd_le : d0 r ≤ d r := by
            dsimp only [d0, d]; gcongr; exact Nat.le_succ r
          have h1 : MeasurableSet[ℱ (d r)] (A ∩ {ω | τ ω ≤ (d r : WithTop ℝ≥0)}) := hA.2 (d r)
          have hlt_eq : ∀ q : ℝ≥0, MeasurableSet[ℱ q] {ω | τ ω < (q : WithTop ℝ≥0)} := fun q ↦ by
            by_cases hq0 : q = 0
            · subst hq0
              have : {ω | τ ω < ((0 : ℝ≥0) : WithTop ℝ≥0)} = ∅ := by
                ext ω; cases τ ω <;> simp
              rw [this]; exact @MeasurableSet.empty _ (ℱ 0)
            · have hq_pos : 0 < q := pos_iff_ne_zero.mpr hq0
              have h_un : {ω | τ ω < (q : WithTop ℝ≥0)} =
                  ⋃ j : ℕ, {ω | τ ω ≤ (((q - 1 / ((j + 1 : ℕ) : ℝ≥0) : ℝ≥0) : WithTop ℝ≥0))} := by
                ext ω
                cases hτω : τ ω with
                | top =>
                  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                  rw [hτω]
                  simp only [not_top_lt, top_le_iff, WithTop.coe_ne_top, exists_false]
                | coe s =>
                  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
                  rw [hτω]
                  simp only [WithTop.coe_lt_coe, WithTop.coe_le_coe]
                  constructor
                  · intro hsq
                    obtain ⟨j, hj⟩ := exists_nat_gt (1 / ((q : ℝ) - (s : ℝ)))
                    refine ⟨j, ?_⟩
                    have hpos : (0 : ℝ) < (q : ℝ) - (s : ℝ) :=
                      sub_pos.mpr (NNReal.coe_lt_coe.mpr hsq)
                    have hinv : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) < (q : ℝ) - (s : ℝ) := by
                      have hjp : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) := by positivity
                      have hj1 : 1 / ((q : ℝ) - (s : ℝ)) < ((j + 1 : ℕ) : ℝ) :=
                        hj.trans (by push_cast; linarith)
                      rw [div_lt_iff₀ hjp]
                      have := (div_lt_iff₀ hpos).mp hj1
                      linarith
                    rw [← NNReal.coe_le_coe]
                    have hq_ge : (1 : ℝ) / ((j + 1 : ℕ) : ℝ) ≤ (q : ℝ) := by
                      linarith [s.coe_nonneg]
                    rw [NNReal.coe_sub (by
                      rw [← NNReal.coe_le_coe]; push_cast at hq_ge ⊢; exact hq_ge)]
                    push_cast at hinv ⊢; linarith
                  · rintro ⟨j, hle⟩
                    have hpos : (0 : ℝ≥0) < 1 / ((j + 1 : ℕ) : ℝ≥0) := by positivity
                    exact lt_of_le_of_lt hle (tsub_lt_self hq_pos hpos)
              rw [h_un]
              refine MeasurableSet.iUnion fun j ↦ ℱ.mono tsub_le_self _ (hτ _)
          have h2 : MeasurableSet[ℱ (d r)] {ω | τ ω < (d r : WithTop ℝ≥0)} := hlt_eq (d r)
          have h3 : MeasurableSet[ℱ (d r)] {ω | (d0 r : WithTop ℝ≥0) ≤ τ ω} := by
            have : {ω | (d0 r : WithTop ℝ≥0) ≤ τ ω} = {ω | τ ω < (d0 r : WithTop ℝ≥0)}ᶜ := by
              ext ω; simp only [Set.mem_ofPred_eq, Set.mem_compl_iff]; exact not_lt.symm
            rw [this]
            exact (ℱ.mono hd_le _ (hlt_eq (d0 r))).compl
          have h_eq_S : S r = (A ∩ {ω | τ ω ≤ (d r : WithTop ℝ≥0)}) ∩
              {ω | (d0 r : WithTop ℝ≥0) ≤ τ ω} ∩ {ω | τ ω < (d r : WithTop ℝ≥0)} := by
            ext ω; simp only [S, Set.mem_inter_iff, Set.mem_ofPred_eq]
            constructor
            · rintro ⟨⟨ha, hge⟩, hlt⟩; exact ⟨⟨⟨ha, hlt.le⟩, hge⟩, hlt⟩
            · rintro ⟨⟨⟨ha, _⟩, hge⟩, hlt⟩; exact ⟨⟨ha, hge⟩, hlt⟩
          rw [h_eq_S]
          exact (h1.inter h3).inter h2
        have hS_meas : ∀ r, MeasurableSet (S r) := fun r ↦ ℱ.le (d r) _ (hS_meas_d r)
        have hS_disj : Pairwise (Disjoint on S) := by
          intro r₁ r₂ hne
          change Disjoint (S r₁) (S r₂)
          rw [Set.disjoint_left]
          intro ω h1 h2
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h_le : d r₁ ≤ d0 r₂ := by
              dsimp only [d, d0]; gcongr; exact hlt
            exact not_lt_of_ge ((WithTop.coe_le_coe.mpr h_le).trans h2.1.2) h1.2
          · have h_le : d r₂ ≤ d0 r₁ := by
              dsimp only [d, d0]; gcongr; exact hgt
            exact not_lt_of_ge ((WithTop.coe_le_coe.mpr h_le).trans h1.1.2) h2.2
        have hS_eq : ∀ ω, ω ∈ ⋃ r, S r ↔ ω ∈ A ∧ τ ω ≠ ⊤ := by
          intro ω
          cases hτω : τ ω with
          | top =>
            simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_ofPred_eq, hτω,
              not_top_lt, and_false, exists_false, ne_eq, not_true_eq_false]
          | coe s =>
            simp only [Set.mem_iUnion, S, Set.mem_inter_iff, Set.mem_ofPred_eq, hτω,
              WithTop.coe_le_coe, WithTop.coe_lt_coe, ne_eq, WithTop.coe_ne_top, not_false_eq_true,
              and_true]
            constructor
            · rintro ⟨r, ⟨ha, _⟩, _⟩; exact ha
            · intro ha
              refine ⟨Nat.floor ((2 : ℝ≥0) ^ n * s), ⟨ha, ?_⟩, ?_⟩
              · dsimp only [d0]
                rw [div_le_iff₀ (by positivity : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n)]
                simpa [mul_comm] using Nat.floor_le (by positivity : 0 ≤ (2 : ℝ≥0) ^ n * s)
              · exact (dyadicUpperNN_spec n s).1
        have h_ae_eq : (A : Set (MultiWienerPath m)) =ᵐ[μ] ⋃ r, S r := by
          filter_upwards [hfinite] with ω hω
          exact propext ⟨fun ha ↦ (hS_eq ω).mpr ⟨ha, hω⟩, fun hu ↦ ((hS_eq ω).mp hu).1⟩
        have h_dyad_eq : ∀ r ω, ω ∈ S r → dyadicUpperNN n (τ ω) = d r := by
          intro r ω hω
          cases hτω : τ ω with
          | top =>
            have h2 : τ ω < (d r : WithTop ℝ≥0) := hω.2
            rw [hτω] at h2
            exact absurd h2 not_top_lt
          | coe s =>
            have hge : d0 r ≤ s := WithTop.coe_le_coe.mp (by simpa [hτω] using hω.1.2)
            have hlt : s < d r := WithTop.coe_lt_coe.mp (by simpa [hτω] using hω.2)
            have h2pos : (0 : ℝ≥0) < (2 : ℝ≥0) ^ n := by positivity
            have hfl_ge : (r : ℝ≥0) ≤ (2 : ℝ≥0) ^ n * s := by
              have := (div_le_iff₀ h2pos).mp hge; simpa [mul_comm] using this
            have hfl_lt : (2 : ℝ≥0) ^ n * s < ((r + 1 : ℕ) : ℝ≥0) := by
              have := (lt_div_iff₀ h2pos).mp hlt; simpa [mul_comm] using this
            have hfl : Nat.floor ((2 : ℝ≥0) ^ n * s) = r :=
              (Nat.floor_eq_iff (by positivity)).mpr ⟨hfl_ge, by push_cast at hfl_lt; exact hfl_lt⟩
            simp [dyadicUpperNN, hfl, d]
        let F_n : MultiWienerPath m → ℝ := fun ω ↦
          g (fun j i ↦ ω j (dyadicUpperNN n (τ ω) + t i) - ω j (dyadicUpperNN n (τ ω)))
        have hFn_meas : Measurable F_n := by
          refine g.continuous.measurable.comp
            (Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦ ?_)
          have hdy_m : Measurable (fun ω : MultiWienerPath m ↦ dyadicUpperNN n (τ ω)) :=
            (measurable_dyadicUpperNN n).comp hτ_meas
          have heval_cont := measurable_multiWiener_eval_uncurry j
          exact (heval_cont.comp (measurable_id.prodMk (hdy_m.add measurable_const))).sub
            (heval_cont.comp (measurable_id.prodMk hdy_m))
        have hFn_int : Integrable F_n μ :=
          Integrable.of_bound hFn_meas.aestronglyMeasurable ‖g‖
            (ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
        have h_piece : ∀ r : ℕ, ∫ ω in S r, F_n ω ∂μ = (μ (S r)).toReal * c_g := fun r ↦ by
          have h_congr : ∫ ω in S r, F_n ω ∂μ =
              ∫ ω in S r, g (ev (multiWienerDetShift (d r) ω)) ∂μ :=
            setIntegral_congr_fun (hS_meas r) fun ω hω ↦ by
              simp [F_n, h_dyad_eq r ω hω, ev, multiWienerDetShift, wienerDetShift]
          rw [h_congr]
          have h_map := integral_map (μ := μ.restrict (S r))
            (φ := multiWienerDetShift (d r))
            (measurable_multiWienerDetShift (d r)).aemeasurable
            (f := fun ω ↦ g (ev ω))
            (g.continuous.measurable.comp hev_meas).aestronglyMeasurable
          rw [← h_map, multiWiener_det_shift_restrict_map (d r) (hS_meas_d r),
            integral_smul_measure, smul_eq_mul]
        calc ∫ ω in A, F_n ω ∂μ
            = ∫ ω in ⋃ r, S r, F_n ω ∂μ := setIntegral_congr_set h_ae_eq
          _ = ∑' r, ∫ ω in S r, F_n ω ∂μ :=
              integral_iUnion hS_meas hS_disj hFn_int.integrableOn
          _ = ∑' r, (μ (S r)).toReal * c_g := by simp_rw [h_piece]
          _ = (∑' r, (μ (S r)).toReal) * c_g := tsum_mul_right
          _ = (μ (⋃ r, S r)).toReal * c_g := by
              rw [measure_iUnion hS_disj hS_meas,
                ENNReal.tsum_toReal_eq (fun r ↦ measure_ne_top _ _)]
          _ = (μ A).toReal * c_g := by rw [measure_congr h_ae_eq]
      have h_tend : Tendsto (fun n ↦ ∫ ω in A,
          g (fun j i ↦ ω j (dyadicUpperNN n (τ ω) + t i) - ω j (dyadicUpperNN n (τ ω))) ∂μ)
          atTop (𝓝 (∫ ω in A, g (fun j i ↦ Bt ω j (t i)) ∂μ)) := by
        refine tendsto_integral_of_dominated_convergence (fun _ ↦ ‖g‖)
          (fun n ↦ (g.continuous.measurable.comp (Measurable.of_eval fun j ↦
            Measurable.of_eval fun i ↦ by
              have hdy_m : Measurable (fun ω : MultiWienerPath m ↦ dyadicUpperNN n (τ ω)) :=
                (measurable_dyadicUpperNN n).comp hτ_meas
              have heval_cont := measurable_multiWiener_eval_uncurry j
              exact (heval_cont.comp (measurable_id.prodMk (hdy_m.add measurable_const))).sub
                (heval_cont.comp (measurable_id.prodMk hdy_m)))).aestronglyMeasurable)
          (integrable_const ‖g‖)
          (fun n ↦ ae_of_all _ fun ω ↦ g.norm_coe_le_norm _)
          (ae_restrict_of_ae (hfinite.mono fun ω hω ↦ by
            cases hτω : τ ω with
            | top => exact absurd hτω hω
            | coe s =>
              have hτ_tend : Tendsto (fun n ↦ dyadicUpperNN n (s : WithTop ℝ≥0)) atTop (𝓝 s) := by
                refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
                  (show Tendsto (fun n : ℕ ↦ s + 1 / (2 : ℝ≥0) ^ n) atTop (𝓝 s) by
                    have h0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 0) :=
                      tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num)
                    have h1 : Tendsto (fun n : ℕ ↦ s + (1 / 2 : ℝ≥0) ^ n) atTop (𝓝 (s + 0)) :=
                      tendsto_const_nhds.add h0
                    simpa [one_div_pow] using h1)
                  (fun n ↦ (dyadicUpperNN_spec n s).1.le)
                  (fun n ↦ (dyadicUpperNN_spec n s).2)
              refine g.continuous.tendsto _ |>.comp (tendsto_pi_nhds.mpr fun j ↦
                tendsto_pi_nhds.mpr fun i ↦ ?_)
              have hc1 := ((ω j).continuous.tendsto (s + t i)).comp
                (hτ_tend.add tendsto_const_nhds)
              have hc2 := ((ω j).continuous.tendsto s).comp hτ_tend
              dsimp only [Bt, multiWienerShift, wienerDetShift]
              rw [hτω]
              exact hc1.sub hc2))
      exact tendsto_nhds_unique h_tend (tendsto_const_nhds.congr fun n ↦ (h_eq_n n).symm)
    -- Step 2: Finite-dimensional pushforwards agree via `FiniteMeasure.ext_of_forall_integral_eq`.
    have h_fin_eq : ∀ {k : ℕ} (t : Fin k → ℝ≥0),
        ((μ.restrict A).map Bt).map (fun ω j i ↦ ω j (t i)) =
          (μ A • μ).map (fun ω j i ↦ ω j (t i)) := by
      intro k t
      let ev : MultiWienerPath m → (Fin m → Fin k → ℝ) := fun ω j i ↦ ω j (t i)
      have hev_meas : Measurable ev :=
        Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
          (ContinuousMap.measurable_eval (t i)).comp (measurable_pi_apply j)
      have : IsFiniteMeasure (μ A • μ) :=
        ⟨by simp [Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
      have : IsFiniteMeasure (((μ.restrict A).map Bt).map ev) := Measure.isFiniteMeasure_map _ _
      have : IsFiniteMeasure ((μ A • μ).map ev) := Measure.isFiniteMeasure_map _ _
      let FM₁ : FiniteMeasure (Fin m → Fin k → ℝ) := ⟨((μ.restrict A).map Bt).map ev, inferInstance⟩
      let FM₂ : FiniteMeasure (Fin m → Fin k → ℝ) := ⟨(μ A • μ).map ev, inferInstance⟩
      have hFM : FM₁ = FM₂ := FiniteMeasure.ext_of_forall_integral_eq fun g ↦ by
        change ∫ x, g x ∂(((μ.restrict A).map Bt).map ev) = ∫ x, g x ∂((μ A • μ).map ev)
        rw [integral_map hev_meas.aemeasurable g.continuous.aestronglyMeasurable,
          integral_map hBt_meas.aemeasurable (f := fun ω ↦ g (ev ω))
            (g.continuous.measurable.comp hev_meas).aestronglyMeasurable,
          integral_map hev_meas.aemeasurable g.continuous.aestronglyMeasurable,
          integral_smul_measure, smul_eq_mul]
        exact h_fin_bc t g
      exact congrArg FiniteMeasure.toMeasure hFM
    -- Step 3: Lift from finite-dimensional marginals to `MultiWienerPath m`.
    have : IsFiniteMeasure ((μ.restrict A).map Bt) := Measure.isFiniteMeasure_map _ _
    have : IsFiniteMeasure (μ A • μ) :=
      ⟨by simp [Measure.smul_apply, smul_eq_mul, measure_lt_top]⟩
    let cyl : Set (Set (MultiWienerPath m)) :=
      {E | ∃ (I : Finset ℝ≥0) (U : Set (Fin m → I → ℝ)),
        MeasurableSet U ∧ E = (fun ω : MultiWienerPath m ↦ fun j (r : I) ↦ ω j r) ⁻¹' U}
    have hpi : IsPiSystem cyl := by
      rintro E₁ ⟨I₁, U₁, hU₁, rfl⟩ E₂ ⟨I₂, U₂, hU₂, rfl⟩ _
      let J := I₁ ∪ I₂
      let p₁ : (Fin m → J → ℝ) → (Fin m → I₁ → ℝ) :=
        fun f j r ↦ f j ⟨r.1, Finset.mem_union_left I₂ r.2⟩
      let p₂ : (Fin m → J → ℝ) → (Fin m → I₂ → ℝ) :=
        fun f j r ↦ f j ⟨r.1, Finset.mem_union_right I₁ r.2⟩
      refine ⟨J, p₁ ⁻¹' U₁ ∩ p₂ ⁻¹' U₂,
        ((Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦
          (measurable_pi_apply _).comp (measurable_pi_apply j)) hU₁).inter
        ((Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦
          (measurable_pi_apply _).comp (measurable_pi_apply j)) hU₂), ?_⟩
      ext ω; simp [p₁, p₂]
    have hgen : (inferInstance : MeasurableSpace (MultiWienerPath m)) =
        MeasurableSpace.generateFrom cyl := by
      refine le_antisymm ?_ ?_
      · refine iSup_le fun j ↦ ?_
        rintro E ⟨B, hB, rfl⟩
        change MeasurableSet[MeasurableSpace.generateFrom cyl]
          ((fun ω : MultiWienerPath m ↦ ω j) ⁻¹' B)
        have h_eq : (fun ω : MultiWienerPath m ↦ ω j) ∈ {f : MultiWienerPath m → C(ℝ≥0, ℝ) |
            Measurable[MeasurableSpace.generateFrom cyl] f} := by
          rw [Set.mem_ofPred_eq, measurable_iff_comap_le,
            ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
          refine iSup_le fun t ↦ ?_
          rw [MeasurableSpace.comap_comp]
          rintro _ ⟨S, hS, rfl⟩
          refine MeasurableSpace.measurableSet_generateFrom ⟨{t},
            (fun f : Fin m → ({t} : Finset ℝ≥0) → ℝ ↦ f j ⟨t, Finset.mem_singleton_self t⟩) ⁻¹' S,
            ((measurable_pi_apply _).comp (measurable_pi_apply j)) hS, rfl⟩
        exact h_eq hB
      · refine MeasurableSpace.generateFrom_le ?_
        rintro E ⟨I, U, hU, rfl⟩
        have h_ev : Measurable (fun ω : MultiWienerPath m ↦ fun j (r : I) ↦ ω j r) :=
          Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦
            (ContinuousMap.measurable_eval r.1).comp (measurable_pi_apply j)
        exact h_ev hU
    refine ext_of_generate_finite cyl hgen hpi (fun E hE ↦ ?_) ?_
    · obtain ⟨I, U, hU, rfl⟩ := hE
      let e := I.equivFin
      let t : Fin I.card → ℝ≥0 := fun i ↦ (e.symm i).1
      let U' : Set (Fin m → Fin I.card → ℝ) :=
        (fun f : Fin m → Fin I.card → ℝ ↦ fun j (r : I) ↦ f j (e r)) ⁻¹' U
      have hU' : MeasurableSet U' :=
        (Measurable.of_eval fun j ↦ Measurable.of_eval fun r ↦
          (measurable_pi_apply (e r)).comp (measurable_pi_apply j)) hU
      have hpre : ((fun ω : MultiWienerPath m ↦ fun j (r : I) ↦ ω j r) ⁻¹' U) =
          (fun ω : MultiWienerPath m ↦ fun j (i : Fin I.card) ↦ ω j (t i)) ⁻¹' U' := by
        ext ω; simp [U', t]
      rw [hpre]
      have hm_t : Measurable (fun ω : MultiWienerPath m ↦ fun j (i : Fin I.card) ↦ ω j (t i)) :=
        Measurable.of_eval fun j ↦ Measurable.of_eval fun i ↦
          (ContinuousMap.measurable_eval (t i)).comp (measurable_pi_apply j)
      rw [← Measure.map_apply hm_t hU', ← Measure.map_apply hm_t hU', h_fin_eq t]
    · simp [Measure.map_apply hBt_meas MeasurableSet.univ, measure_univ]
  constructor
  · rw [Indep_iff]
    rintro E A hE hA
    obtain ⟨U, hU, rfl⟩ := hE
    have h1 := congrArg (fun ν : Measure (MultiWienerPath m) ↦ ν U) (h_key hA)
    rw [Measure.map_apply hBt_meas hU, Measure.restrict_apply (hBt_meas hU),
      Measure.smul_apply, smul_eq_mul] at h1
    have h_law : μ.map Bt = μ := by
      have h_u := h_key MeasurableSet.univ
      simpa [Measure.restrict_univ, measure_univ] using h_u
    have hU_eq : μ (Bt ⁻¹' U) = μ U := by
      rw [← Measure.map_apply hBt_meas hU, h_law]
    rw [h1, hU_eq, mul_comm]
  · have h_u := h_key MeasurableSet.univ
    simpa [Measure.restrict_univ, measure_univ] using h_u

end ContinuousBrownianStrongMarkov

end OptimizationDynamics.Probability.Multidim
