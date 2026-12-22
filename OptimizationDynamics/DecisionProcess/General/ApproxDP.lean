/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.ActionValue
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.Sufficiency
import OptimizationDynamics.DecisionProcess.General.OccupancyFlow

/-!
# Approximate dynamic programming and Bellman residual error bounds (`14.29`, `14.30`)

For any general discounted MDP `M` on an arbitrary measurable state space `S` and Polish Borel
action space `A`, this module establishes quantitative approximation and residual error bounds:

1. **Bellman residual error bounds (`14.30`)**:
   * Supremum-norm state-value, action-value, and policy-evaluation residual bounds:
     `‖v - v*‖ ≤ ‖T v - v‖ / (1 - γ)`, `‖Q - Q*‖ ≤ ‖T_Q Q - Q‖ / (1 - γ)`, and
     `‖v - v^κ‖ ≤ ‖T_κ v - v‖ / (1 - γ)` (`[puterman1994]`).
   * Weighted `L¹` policy-value residual bound under discounted occupation concentrability
     `ν_S^κ(ρ) ≤ C μ`: `∫ |v - v^κ| dρ ≤ (C / (1 - γ)) ∫ |T_κ v - v| dμ`.

2. **Approximate dynamic programming (`14.29`)**:
   * **Projected Bellman equation in `L²(μ)` (`[tsitsiklis1997]`)**: On any closed subspace
     `F ⊆ Lp ℝ 2 μ`, for any Markov kernel `K` satisfying `(K ∘ₘ μ) ≤ C μ` with
     `γ √C < 1` (in particular, `C = 1` for `μ`-invariant `K`), `Π_F ∘ T_κ` is a
     `(γ √C)`-contraction on `Lp ℝ 2 μ`, and its unique fixed point `v_TD ∈ F` satisfies
     the sharp Pythagorean bound
     `‖v_TD - v^κ‖_{L²(μ)} ≤ (1 / √(1 - γ² C)) * ‖Π_F v^κ - v^κ‖_{L²(μ)}`.
   * **Approximate value iteration (AVI)** (`[puterman1994]`): geometric error bound
     `‖v_k - v*‖ ≤ γ^k ‖v_0 - v*‖ + ∑_{j<k} γ^{k-1-j} ε_j` and measurable greedy
     policy suboptimality `V^{f_k}(μ) ≤ ∫ v* dμ + 2 ‖v_k - v*‖ / (1 - γ)`.
   * **Approximate policy iteration (API)** (`[puterman1994]`):
     `‖v^{κ_k} - v*‖ ≤ γ^k ‖v^{κ_0} - v*‖ + (2 γ ε_eval + ε_imp) / (1 - γ)²`.
   * **Fitted value iteration (FVI) `L¹(ρ)` error propagation** (`[munos2008]`):
     under uniform `L¹` approximation error `ε` and one-step transition concentrability `C`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.GeneralMDP

private lemma measurable_integral_kernel {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (K : Kernel α β) [IsMarkovKernel K] (f : BoundedMeasurable β) :
    Measurable (fun x : α ↦ ∫ y, f y ∂K x) :=
  ((f.measurable.stronglyMeasurable.comp_measurable
    (measurable_snd (α := α × α))).integral_kernel_prod_right'
    (κ := K.comap Prod.fst measurable_fst)).measurable.comp
      ((measurable_id (α := α)).prodMk (measurable_id (α := α)))

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Part 1: Supremum-norm and weighted `L¹` Bellman residual error bounds (`14.30`) -/

/-- **State-value Bellman residual error bound (`14.30`)** on `BoundedMeasurable S`:
`‖v - v*‖ ≤ ‖T v - v‖ / (1 - γ)` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.3.1" (relation := generalizes)]
theorem bellman_residual_state_error_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    ‖v - M.optimalValueBM hcost_cont hker‖ ≤
      ‖M.bellmanOperatorBM hcost_cont hker v - v‖ / (1 - (M.discount : ℝ)) := by
  have h := (M.bellmanOperatorBM_contracting hcost_cont hker).aposteriori_dist_iterate_fixedPoint_le
    v 0
  rw [dist_eq_norm, dist_eq_norm] at h
  simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, optimalValueBM,
    norm_sub_rev v] using h

/-- **Action-value Bellman residual error bound (`14.30`)** on `BoundedCaratheodory S A`:
`‖Q - Q*‖ ≤ ‖T_Q Q - Q‖ / (1 - γ)` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, discounted action-value optimality"
  (relation := generalizes)]
theorem q_bellman_residual_error_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (Q : BoundedCaratheodory S A) :
    ‖Q - M.optimalQBM hcost_cont hker‖ ≤
      ‖M.qOperatorBM hcost_cont hker Q - Q‖ / (1 - (M.discount : ℝ)) := by
  have h := (M.qOperatorBM_contracting hcost_cont hker).aposteriori_dist_iterate_fixedPoint_le Q 0
  rw [dist_eq_norm, dist_eq_norm] at h
  simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, optimalQBM,
    norm_sub_rev Q] using h

/-- **Policy-evaluation Bellman residual error bound (`14.30`)** on `BoundedMeasurable S`:
`‖v - v^κ‖ ≤ ‖T_κ v - v‖ / (1 - γ)` for any stationary Markov kernel `κ`
[puterman1994]. -/
theorem policy_residual_error_le (κ : Kernel S A) [IsMarkovKernel κ]
    (v : BoundedMeasurable S) :
    ‖v - M.policyValueBM κ‖ ≤
      ‖M.policyOperatorBM κ v - v‖ / (1 - (M.discount : ℝ)) := by
  have h := (M.policyOperatorBM_contracting κ).aposteriori_dist_iterate_fixedPoint_le v 0
  rw [dist_eq_norm, dist_eq_norm] at h
  simpa only [Function.iterate_zero_apply, Nat.zero_add, Function.iterate_one, policyValueBM,
    norm_sub_rev v] using h

/-- **Weighted `L¹` policy-value residual error bound under concentrability (`14.30`)**
[munos2008]. If the normalized discounted state occupation measure `ν_S^κ(ρ)` is dominated by
`C • μ`, then `∫ |v - v^κ| dρ ≤ (C / (1 - γ)) * ∫ |T_κ v - v| dμ`. This differs from
[munos2008] by specializing to fixed-policy linear evaluation residuals in `L¹`. -/
@[main_result, cite munos2008 "Theorem 2" (relation := adapted)]
theorem policy_value_l1_error_of_concentrability
    (κ : Kernel S A) [IsMarkovKernel κ]
    (ρ μ : Measure S) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : M.stateOccupationMeasure (stationaryPolicy κ) ρ ≤ ENNReal.ofReal C • μ)
    (v : BoundedMeasurable S) :
    ∫ s, |v s - M.policyValueBM κ s| ∂ρ ≤
      (C / (1 - (M.discount : ℝ))) * ∫ s, |M.policyOperatorBM κ v s - v s| ∂μ := by
  set vκ := M.policyValueBM κ
  set r : BoundedMeasurable S := M.policyOperatorBM κ v - v
  set d : BoundedMeasurable S := v - vκ
  have hr_abs_int (ν : Measure S) [IsProbabilityMeasure ν] :
      Integrable (fun s ↦ |r s|) ν := (r.integrable ν).norm
  have hd_abs_int (ν : Measure S) [IsProbabilityMeasure ν] :
      Integrable (fun s ↦ |d s|) ν := (d.integrable ν).norm
  have hstep_pt (s : S) :
      |d s| ≤ |r s| + (M.discount : ℝ) * ∫ s', |d s'| ∂M.policyTransition κ s := by
    have hfix : M.policyOperatorBM κ vκ s = vκ s :=
      congrArg (fun g : BoundedMeasurable S ↦ g s) (M.policyValueBM_fixed κ)
    have hdiff_eq : d s = -r s +
        (M.discount : ℝ) * (∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s) := by
      have hsub : M.policyOperatorBM κ v s - M.policyOperatorBM κ vκ s =
          (M.discount : ℝ) * ∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s := by
        rw [policyOperatorBM_apply, policyOperatorBM_apply,
          ← integral_sub (M.integrable_actionValue_kernel κ v s)
            (M.integrable_actionValue_kernel κ vκ s)]
        have heq (a : A) :
            M.actionValue v s a - M.actionValue vκ s a =
              (M.discount : ℝ) * ∫ s', d s' ∂M.transition (s, a) := by
          dsimp only [actionValue]
          have hsub_d : (fun s' ↦ d s') = fun s' ↦ v s' - vκ s' := rfl
          rw [hsub_d, integral_sub (v.integrable _) (vκ.integrable _)]
          ring
        simp_rw [heq, integral_const_mul]
      change v s - vκ s = -(M.policyOperatorBM κ v s - v s) + _
      rw [← hfix]
      linarith
    have hK_eq : ∫ s', |d s'| ∂M.policyTransition κ s =
        ∫ a, (∫ s', |d s'| ∂M.transition (s, a)) ∂κ s := by
      let Ks : Kernel A S := M.transition.comap (Prod.mk s) measurable_prodMk_left
      have hK_def : M.policyTransition κ s = Ks ∘ₘ (κ s) := by
        ext B hB
        rw [M.policyTransition_apply κ s hB, Measure.bind_apply hB Ks.aemeasurable]
        rfl
      rw [hK_def]
      exact integral_bind_kernel Ks (κ s) (by
        rw [← hK_def]; exact hd_abs_int (M.policyTransition κ s))
    have hbd_int :
        |∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s| ≤
          ∫ a, (∫ s', |d s'| ∂M.transition (s, a)) ∂κ s := by
      have hm_d : Measurable (fun a : A ↦ ∫ s', d s' ∂M.transition (s, a)) :=
        ((d.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
      have hm_ad : Measurable (fun a : A ↦ ∫ s', |d s'| ∂M.transition (s, a)) :=
        ((d.stronglyMeasurable.norm.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right'
          (κ := M.transition)).measurable.comp (measurable_const.prodMk measurable_id)
      have hi_d : Integrable (fun a : A ↦ ∫ s', d s' ∂M.transition (s, a)) (κ s) :=
        Integrable.of_bound hm_d.aestronglyMeasurable ‖d‖
          (Eventually.of_forall fun a ↦ by
            simpa only [Real.norm_eq_abs] using d.abs_integral_le_norm _)
      have hi_ad : Integrable (fun a : A ↦ ∫ s', |d s'| ∂M.transition (s, a)) (κ s) :=
        Integrable.of_bound hm_ad.aestronglyMeasurable ‖d‖
          (Eventually.of_forall fun a ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
            calc
              ∫ s', |d s'| ∂M.transition (s, a) ≤ ∫ _s', ‖d‖ ∂M.transition (s, a) :=
                integral_mono (hd_abs_int _) (integrable_const _)
                  (fun s' ↦ d.abs_apply_le_norm s')
              _ = ‖d‖ := by simp)
      calc
        |∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s|
            = ‖∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s‖ :=
              (Real.norm_eq_abs _).symm
        _ ≤ ∫ a, ‖∫ s', d s' ∂M.transition (s, a)‖ ∂κ s :=
          norm_integral_le_integral_norm _
        _ ≤ ∫ a, (∫ s', |d s'| ∂M.transition (s, a)) ∂κ s :=
          integral_mono hi_d.norm hi_ad fun a ↦ by
            rw [Real.norm_eq_abs]
            exact abs_integral_le_integral_abs
    rw [hdiff_eq]
    calc
      |-r s + (M.discount : ℝ) * ∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s|
          ≤ |-r s| +
              |(M.discount : ℝ) * ∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s| :=
        abs_add_le _ _
      _ = |r s| + (M.discount : ℝ) * |∫ a, (∫ s', d s' ∂M.transition (s, a)) ∂κ s| := by
        rw [abs_neg, abs_mul, abs_of_nonneg M.discount_nonneg]
      _ ≤ |r s| + (M.discount : ℝ) * ∫ a, (∫ s', |d s'| ∂M.transition (s, a)) ∂κ s :=
        add_le_add_right (mul_le_mul_of_nonneg_left hbd_int M.discount_nonneg) _
      _ = |r s| + (M.discount : ℝ) * ∫ s', |d s'| ∂M.policyTransition κ s := by rw [hK_eq]
  -- Integrate against the normalized discounted state occupation measure `ν_S`
  set νS := M.stateOccupationMeasure (stationaryPolicy κ) ρ
  have hbal : νS = (1 - (M.discount : ℝ≥0∞)) • ρ +
      (M.discount : ℝ≥0∞) • (M.policyTransition κ ∘ₘ νS) := by
    have hb := M.stateOccupationMeasure_balance (stationaryPolicy κ) ρ
    have hbind : M.transition ∘ₘ M.occupationMeasure (stationaryPolicy κ) ρ =
        M.policyTransition κ ∘ₘ νS := by
      rw [M.occupationMeasure_stationary_disintegrate κ ρ]
      ext B hB
      rw [Measure.bind_apply hB M.transition.aemeasurable,
        Measure.bind_apply hB (M.policyTransition κ).aemeasurable,
        Measure.lintegral_compProd (M.transition.measurable_coe hB)]
      refine lintegral_congr fun s ↦ (M.policyTransition_apply κ s hB).symm
    rw [hbind] at hb
    exact hb
  have hK_int : Integrable (fun s ↦ ∫ s', |d s'| ∂M.policyTransition κ s) νS := by
    let dAbs : BoundedMeasurable S :=
      { toFun := fun s ↦ |d s|
        measurable_toFun := continuous_abs.measurable.comp d.measurable
        exists_bound := ⟨‖d‖, fun s ↦ by rw [abs_abs]; exact d.abs_apply_le_norm s⟩ }
    have hm : Measurable (fun s ↦ ∫ s', |d s'| ∂M.policyTransition κ s) :=
      measurable_integral_kernel (M.policyTransition κ) dAbs
    refine Integrable.of_bound hm.aestronglyMeasurable ‖d‖ (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
    calc
      ∫ s', |d s'| ∂M.policyTransition κ s ≤ ∫ _s', ‖d‖ ∂M.policyTransition κ s :=
        integral_mono (hd_abs_int _) (integrable_const _) (fun s' ↦ d.abs_apply_le_norm s')
      _ = ‖d‖ := by simp
  have hcoef : (1 - (M.discount : ℝ≥0∞)).toReal = 1 - (M.discount : ℝ) := by
    rw [ENNReal.toReal_sub_of_le (by exact_mod_cast M.discount_lt_one.le) ENNReal.one_ne_top]
    simp
  have hbal_int : ∫ s, |d s| ∂νS =
      (1 - (M.discount : ℝ)) * ∫ s, |d s| ∂ρ +
        (M.discount : ℝ) * ∫ s, (∫ s', |d s'| ∂M.policyTransition κ s) ∂νS := by
    conv_lhs => rw [hbal]
    rw [integral_add_measure ((hd_abs_int ρ).smul_measure M.one_sub_discount_ennreal_ne_top)
        ((hd_abs_int (M.policyTransition κ ∘ₘ νS)).smul_measure ENNReal.coe_ne_top),
      integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul, hcoef,
      ENNReal.coe_toReal, integral_bind_kernel (M.policyTransition κ) νS (hd_abs_int _)]
  have hint_le : ∫ s, |d s| ∂νS ≤
      ∫ s, |r s| ∂νS +
        (M.discount : ℝ) * ∫ s, (∫ s', |d s'| ∂M.policyTransition κ s) ∂νS := by
    have h := integral_mono (hd_abs_int νS) ((hr_abs_int νS).add (hK_int.const_mul _)) hstep_pt
    dsimp only [Pi.add_apply] at h
    rw [integral_add (hr_abs_int νS) (hK_int.const_mul _), integral_const_mul] at h
    exact h
  have hrho_le_nu : (1 - (M.discount : ℝ)) * ∫ s, |d s| ∂ρ ≤ ∫ s, |r s| ∂νS := by
    linarith
  have hnu_le_mu : ∫ s, |r s| ∂νS ≤ C * ∫ s, |r s| ∂μ := by
    have hle := integral_mono_measure hdom (Eventually.of_forall fun s ↦ abs_nonneg (r s))
      ((hr_abs_int μ).smul_measure ENNReal.ofReal_ne_top)
    rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at hle
    exact hle
  have hpos := M.one_sub_discount_pos
  calc
    ∫ s, |d s| ∂ρ =
        (1 - (M.discount : ℝ))⁻¹ * ((1 - (M.discount : ℝ)) * ∫ s, |d s| ∂ρ) := by
      rw [← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul]
    _ ≤ (1 - (M.discount : ℝ))⁻¹ * (C * ∫ s, |r s| ∂μ) :=
      mul_le_mul_of_nonneg_left (hrho_le_nu.trans hnu_le_mu) (inv_nonneg.mpr hpos.le)
    _ = (C / (1 - (M.discount : ℝ))) * ∫ s, |r s| ∂μ := by ring

/-! ### Part 2: Hilbert-space `L²(μ)` projected Bellman operator (`[tsitsiklis1997]`) -/

/-- **Abstract Hilbert-space Tsitsiklis–Van Roy sharp error bound (`14.29`).** If `T` is a
`β`-contraction on a real Hilbert space `H` with fixed point `vstar`, and `F : Submodule ℝ H` is
a closed subspace with orthogonal projection `Π_F = F.starProjection`, then `Π_F ∘ T` is a
`β`-contraction whose fixed point `vTD ∈ F` satisfies
`‖vTD - vstar‖ ≤ (1 / √(1 - β²)) * ‖Π_F vstar - vstar‖` [tsitsiklis1997]. -/
theorem projected_contraction_pythagorean_bound {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H]
    (F : Submodule ℝ H) [F.HasOrthogonalProjection]
    {T : H → H} {β : ℝ≥0} (hT : ContractingWith β T) :
    ∃ vTD ∈ F,
      F.starProjection (T vTD) = vTD ∧
      ‖vTD - hT.fixedPoint T‖ ≤
        (1 / Real.sqrt (1 - (β : ℝ) ^ 2)) *
          ‖F.starProjection (hT.fixedPoint T) - hT.fixedPoint T‖ := by
  have hProj_lip : LipschitzWith 1 F.starProjection := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simpa only [NNReal.coe_one, one_mul, dist_eq_norm, map_sub] using
      Submodule.norm_starProjection_apply_le F (x - y)
  have hPT : ContractingWith β (fun x ↦ F.starProjection (T x)) :=
    ⟨hT.1, by simpa only [one_mul, Function.comp_def] using hProj_lip.comp hT.2⟩
  set vstar := hT.fixedPoint T
  set vTD := hPT.fixedPoint (fun x ↦ F.starProjection (T x))
  have hvTD_fix : F.starProjection (T vTD) = vTD := hPT.fixedPoint_isFixedPt
  have hvTD_mem : vTD ∈ F := by
    rw [← hvTD_fix]; exact F.starProjection_apply_mem _
  have horth : ⟪vTD - F.starProjection vstar, F.starProjection vstar - vstar⟫ = 0 := by
    have hmem : vTD - F.starProjection vstar ∈ F :=
      F.sub_mem hvTD_mem (F.starProjection_apply_mem _)
    have hperp : vstar - F.starProjection vstar ∈ Fᗮ :=
      F.sub_starProjection_mem_orthogonal vstar
    have h0 : ⟪vTD - F.starProjection vstar, vstar - F.starProjection vstar⟫ = 0 :=
      (Submodule.mem_orthogonal F _).mp hperp _ hmem
    have hneg : F.starProjection vstar - vstar = -(vstar - F.starProjection vstar) := by abel
    rw [hneg, inner_neg_right, h0, neg_zero]
  have hpyth : ‖vTD - vstar‖ ^ 2 =
      ‖vTD - F.starProjection vstar‖ ^ 2 + ‖F.starProjection vstar - vstar‖ ^ 2 := by
    have hsplit : vTD - vstar =
        (vTD - F.starProjection vstar) + (F.starProjection vstar - vstar) := by abel
    rw [hsplit, norm_add_sq_real, horth]
    ring
  have hproj_le : ‖vTD - F.starProjection vstar‖ ≤ (β : ℝ) * ‖vTD - vstar‖ := by
    calc
      ‖vTD - F.starProjection vstar‖
          = ‖F.starProjection (T vTD) - F.starProjection (T vstar)‖ := by
            rw [hvTD_fix, hT.fixedPoint_isFixedPt]
      _ = ‖F.starProjection (T vTD - T vstar)‖ := by rw [← map_sub]
      _ ≤ ‖T vTD - T vstar‖ := Submodule.norm_starProjection_apply_le F _
      _ ≤ (β : ℝ) * ‖vTD - vstar‖ := by
        have h := hT.dist_le_mul vTD vstar
        rwa [dist_eq_norm, dist_eq_norm] at h
  have hsq_le :
      ‖vTD - F.starProjection vstar‖ ^ 2 ≤ (β : ℝ) ^ 2 * ‖vTD - vstar‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hproj_le
    nlinarith
  have hpos : 0 < 1 - (β : ℝ) ^ 2 := by
    have hlt : (β : ℝ) < 1 := hT.1
    nlinarith [β.coe_nonneg]
  have hbound_sq : ‖vTD - vstar‖ ^ 2 ≤
      ((1 / Real.sqrt (1 - (β : ℝ) ^ 2)) * ‖F.starProjection vstar - vstar‖) ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hpos.le, one_div]
    rw [inv_mul_eq_div, le_div_iff₀ hpos]
    linarith
  refine ⟨vTD, hvTD_mem, hvTD_fix, ?_⟩
  have hrhs_nn :
      0 ≤ (1 / Real.sqrt (1 - (β : ℝ) ^ 2)) * ‖F.starProjection vstar - vstar‖ := by
    positivity
  exact le_of_sq_le_sq hbound_sq hrhs_nn

/-- Cauchy–Schwarz inequality for probability measures:
`(∫ f ∂ν)² ≤ ∫ (f x)² ∂ν` for any `f ∈ L²(ν)`. -/
theorem sq_integral_le_integral_sq_of_prob {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {f : α → ℝ} (hf : MemLp f 2 ν) :
    (∫ x, f x ∂ν) ^ 2 ≤ ∫ x, f x ^ 2 ∂ν := by
  have hint : Integrable f ν := hf.integrable one_le_two
  have hint2 : Integrable (fun x ↦ f x ^ 2) ν := hf.integrable_sq
  set m := ∫ x, f x ∂ν
  have hnn : 0 ≤ ∫ x, (f x - m) ^ 2 ∂ν := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : ∫ x, (f x - m) ^ 2 ∂ν = ∫ x, f x ^ 2 ∂ν - m ^ 2 := by
    have h1 : (fun x ↦ (f x - m) ^ 2) = fun x ↦ (f x ^ 2 - (2 * m) * f x) + m ^ 2 := by
      funext x; ring
    have hsub_int : Integrable (fun x ↦ f x ^ 2 - (2 * m) * f x) ν :=
      hint2.sub (hint.const_mul (2 * m))
    rw [h1, integral_add hsub_int (integrable_const (m ^ 2)),
      integral_sub hint2 (hint.const_mul (2 * m)), integral_const_mul, integral_const]
    simp only [probReal_univ, one_smul]
    change ∫ x, f x ^ 2 ∂ν - 2 * m * m + m ^ 2 = ∫ x, f x ^ 2 ∂ν - m ^ 2
    ring
  linarith

/-- **Markov kernel operator norm on `L²(μ)`** under domination `(K ∘ₘ μ) ≤ C • μ`:
for every `f : Lp ℝ 2 μ`, `x ↦ ∫ y, f y ∂K x` lies in `L²(μ)` with norm
`≤ √C * ‖f‖`. -/
noncomputable def kernelL2CLM (K : Kernel S S) [IsMarkovKernel K]
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hdom : (K ∘ₘ μ) ≤ ENNReal.ofReal C • μ) : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ := by
  have hae_sq_fn (f : Lp ℝ 2 μ) : ∀ᵐ s ∂μ, Integrable (fun s' ↦ (f s') ^ 2) (K s) := by
    have hsf : StronglyMeasurable (fun s : S ↦ f s) := Lp.stronglyMeasurable f
    have hsq_int : Integrable (fun s' ↦ (f s') ^ 2) (K ∘ₘ μ) :=
      ((Lp.memLp f).integrable_sq.smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
    have hm_sq : Measurable (fun s' : S ↦ ‖(f s') ^ 2‖ₑ) :=
      (hsf.measurable.pow_const 2).enorm
    have hbound : ∫⁻ s, (∫⁻ s', ‖(f s') ^ 2‖ₑ ∂K s) ∂μ < ∞ := by
      rw [← Measure.lintegral_bind K.aemeasurable hm_sq.aemeasurable]
      exact hsq_int.hasFiniteIntegral
    have hm_int : Measurable (fun s : S ↦ ∫⁻ s', ‖(f s') ^ 2‖ₑ ∂K s) :=
      (hm_sq.comp measurable_snd).lintegral_kernel_prod_right'
        (κ := K.comap Prod.fst measurable_fst) |>.comp (measurable_id.prodMk measurable_id)
    have hae_fin : ∀ᵐ s ∂μ, ∫⁻ s', ‖(f s') ^ 2‖ₑ ∂K s < ∞ :=
      ae_lt_top hm_int hbound.ne
    filter_upwards [hae_fin] with s hs
    exact ⟨(hsf.pow 2).aestronglyMeasurable, hs⟩
  have hlint_bound (f : Lp ℝ 2 μ) :
      ∫⁻ s, ‖∫ s', f s' ∂K s‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal C * ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ := by
    have hsf : StronglyMeasurable (fun s : S ↦ f s) := Lp.stronglyMeasurable f
    have hae_sq := hae_sq_fn f
    calc
      ∫⁻ s, ‖∫ s', f s' ∂K s‖ₑ ^ (2 : ℝ) ∂μ
          ≤ ∫⁻ s, ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂K s ∂μ := by
            refine lintegral_mono_ae ?_
            filter_upwards [hae_sq] with s hs
            have hsq := sq_integral_le_integral_sq_of_prob (K s)
              ((memLp_two_iff_integrable_sq hsf.aestronglyMeasurable).mpr hs)
            have hcast : ‖∫ s', f s' ∂K s‖ₑ ^ (2 : ℝ) =
                ENNReal.ofReal ((∫ s', f s' ∂K s) ^ 2) := by
              rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
            have hrhs : ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂K s =
                ENNReal.ofReal (∫ s', (f s') ^ 2 ∂K s) := by
              rw [ofReal_integral_eq_lintegral_ofReal hs
                (Eventually.of_forall fun _ ↦ sq_nonneg _)]
              refine lintegral_congr fun s' ↦ ?_
              rw [Real.enorm_eq_ofReal_abs, ENNReal.rpow_two,
                ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
            rw [hcast, hrhs]
            exact ENNReal.ofReal_le_ofReal hsq
      _ = ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂(K ∘ₘ μ) := by
        rw [Measure.lintegral_bind K.aemeasurable
          (hsf.measurable.enorm.pow_const (2 : ℝ)).aemeasurable]
      _ ≤ ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂(ENNReal.ofReal C • μ) :=
        lintegral_mono' hdom le_rfl
      _ = ENNReal.ofReal C * ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ := by
        rw [lintegral_smul_measure, smul_eq_mul]
  have hmem (f : Lp ℝ 2 μ) : MemLp (fun s : S ↦ ∫ s', f s' ∂K s) 2 μ := by
    have hsf : StronglyMeasurable (fun s : S ↦ f s) := Lp.stronglyMeasurable f
    have hm : AEStronglyMeasurable (fun s : S ↦ ∫ s', f s' ∂K s) μ :=
      ((hsf.comp_measurable (measurable_snd (α := S × S))).integral_kernel_prod_right'
        (κ := K.comap Prod.fst measurable_fst)).comp_measurable
        (measurable_id.prodMk measurable_id) |>.aestronglyMeasurable
    have hlint_le := hlint_bound f
    have hf_lt : ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ < ∞ := by
      have h2 := (Lp.memLp f).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)] at h2
      have h2r : (∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) < ∞ := by
        simpa only [ENNReal.toReal_ofNat] using h2
      exact lt_top_iff_ne_top.mpr fun htop ↦ by
        rw [htop, ENNReal.top_rpow_of_pos (by norm_num)] at h2r
        exact lt_irrefl _ h2r
    rw [MemLp]
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num) hm]
    have hto2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [hto2]
    calc
      (∫⁻ s, ‖∫ s', f s' ∂K s‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
          ≤ (ENNReal.ofReal C * ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) :=
        ENNReal.rpow_le_rpow hlint_le (by norm_num)
      _ < ∞ := ENNReal.rpow_lt_top_of_nonneg (by norm_num)
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf_lt.ne)
  let raw (f : Lp ℝ 2 μ) : Lp ℝ 2 μ := (hmem f).toLp (fun s : S ↦ ∫ s', f s' ∂K s)
  have hnorm_le (f : Lp ℝ 2 μ) : ‖raw f‖ ≤ Real.sqrt C * ‖f‖ := by
    have hlint_le : ∫⁻ s, ‖raw f s‖ₑ ^ (2 : ℝ) ∂μ ≤
        ENNReal.ofReal C * ∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ := by
      have hae_eq : (fun s ↦ ‖raw f s‖ₑ ^ (2 : ℝ)) =ᵐ[μ]
          fun s ↦ ‖∫ s', f s' ∂K s‖ₑ ^ (2 : ℝ) := by
        filter_upwards [(hmem f).coeFn_toLp] with s hs
        rw [hs]
      rw [lintegral_congr_ae hae_eq]
      exact hlint_bound f
    rw [Lp.norm_def, Lp.norm_def,
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable (raw f)),
      eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f)]
    have hto2 : (2 : ℝ≥0∞).toReal = (2 : ℝ) := by norm_num
    rw [hto2]
    have hpow := ENNReal.rpow_le_rpow hlint_le (by norm_num : (0 : ℝ) ≤ 1 / 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hpow
    have hfin_f : (∫⁻ s', ‖f s'‖ₑ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) ≠ ∞ := by
      have h2 := (Lp.memLp f).eLpNorm_lt_top
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)
        (Lp.aestronglyMeasurable f), hto2] at h2
      exact h2.ne
    have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ENNReal.ofReal_ne_top) hfin_f) hpow
    have hCsq : (ENNReal.ofReal C ^ (1 / (2 : ℝ))).toReal = Real.sqrt C := by
      rw [← ENNReal.toReal_rpow, ENNReal.toReal_ofReal hC, ← Real.sqrt_eq_rpow]
    rw [ENNReal.toReal_mul, hCsq] at hreal
    simpa only [one_div] using hreal
  have hae_int (f : Lp ℝ 2 μ) : ∀ᵐ s ∂μ, Integrable (fun s' ↦ f s') (K s) := by
    have hsf : StronglyMeasurable (fun s : S ↦ f s) := Lp.stronglyMeasurable f
    have hint : Integrable (fun s' ↦ f s') (K ∘ₘ μ) :=
      (((Lp.memLp f).integrable one_le_two).smul_measure ENNReal.ofReal_ne_top).mono_measure hdom
    have hm_enorm : Measurable (fun s' : S ↦ ‖f s'‖ₑ) := hsf.measurable.enorm
    have hbound : ∫⁻ s, (∫⁻ s', ‖f s'‖ₑ ∂K s) ∂μ < ∞ := by
      rw [← Measure.lintegral_bind K.aemeasurable hm_enorm.aemeasurable]
      exact hint.hasFiniteIntegral
    have hm_int : Measurable (fun s : S ↦ ∫⁻ s', ‖f s'‖ₑ ∂K s) :=
      (hm_enorm.comp measurable_snd).lintegral_kernel_prod_right'
        (κ := K.comap Prod.fst measurable_fst) |>.comp (measurable_id.prodMk measurable_id)
    have hae_fin : ∀ᵐ s ∂μ, ∫⁻ s', ‖f s'‖ₑ ∂K s < ∞ :=
      ae_lt_top hm_int hbound.ne
    filter_upwards [hae_fin] with s hs
    exact ⟨hsf.aestronglyMeasurable, hs⟩
  have hadd_raw (f g : Lp ℝ 2 μ) : raw (f + g) = raw f + raw g := by
    refine Lp.ext ?_
    have hfg_ae : ∀ᵐ s' ∂(K ∘ₘ μ), (f + g) s' = f s' + g s' :=
      (Measure.ae_smul_measure (Lp.coeFn_add f g) _).filter_mono
        (Measure.absolutelyContinuous_of_le hdom).ae_le
    have hfg_k : ∀ᵐ s ∂μ, ∀ᵐ s' ∂K s, (f + g) s' = f s' + g s' := by
      have hbad : (K ∘ₘ μ) {s' : S | (f + g) s' ≠ f s' + g s'} = 0 := ae_iff.mp hfg_ae
      have hm : MeasurableSet {s' : S | (f + g) s' ≠ f s' + g s'} :=
        (measurableSet_eq_fun (Lp.stronglyMeasurable (f + g)).measurable
          ((Lp.stronglyMeasurable f).measurable.add
            (Lp.stronglyMeasurable g).measurable)).compl
      rw [Measure.bind_apply hm K.aemeasurable] at hbad
      have hae0 := (lintegral_eq_zero_iff (K.measurable_coe hm)).mp hbad
      filter_upwards [hae0] with s hs
      exact ae_iff.mpr hs
    filter_upwards [(hmem (f + g)).coeFn_toLp, Lp.coeFn_add (raw f) (raw g),
      (hmem f).coeFn_toLp, (hmem g).coeFn_toLp, hae_int f, hae_int g, hfg_k]
      with s h1 h2 h3 h4 hif hig hfg
    rw [h1, h2, Pi.add_apply, h3, h4, integral_congr_ae hfg, integral_add hif hig]
  have hsmul_raw (c : ℝ) (f : Lp ℝ 2 μ) : raw (c • f) = c • raw f := by
    refine Lp.ext ?_
    have hcf_ae : ∀ᵐ s' ∂(K ∘ₘ μ), (c • f) s' = c * f s' :=
      (Measure.ae_smul_measure (Lp.coeFn_smul c f) _).filter_mono
        (Measure.absolutelyContinuous_of_le hdom).ae_le
    have hcf_k : ∀ᵐ s ∂μ, ∀ᵐ s' ∂K s, (c • f) s' = c * f s' := by
      have hbad : (K ∘ₘ μ) {s' : S | (c • f) s' ≠ c * f s'} = 0 := ae_iff.mp hcf_ae
      have hm : MeasurableSet {s' : S | (c • f) s' ≠ c * f s'} :=
        (measurableSet_eq_fun (Lp.stronglyMeasurable (c • f)).measurable
          (measurable_const.mul (Lp.stronglyMeasurable f).measurable)).compl
      rw [Measure.bind_apply hm K.aemeasurable] at hbad
      have hae0 := (lintegral_eq_zero_iff (K.measurable_coe hm)).mp hbad
      filter_upwards [hae0] with s hs
      exact ae_iff.mpr hs
    filter_upwards [(hmem (c • f)).coeFn_toLp, Lp.coeFn_smul c (raw f),
      (hmem f).coeFn_toLp, hcf_k] with s h1 h2 h3 hcf
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3, integral_congr_ae hcf, integral_const_mul]
  exact LinearMap.mkContinuous
    { toFun := raw, map_add' := hadd_raw, map_smul' := hsmul_raw }
    (Real.sqrt C) hnorm_le

/-- `L²(μ)` Bellman policy-evaluation operator `T_κ f = r_κ + γ P_κ f` on `Lp ℝ 2 μ`. -/
noncomputable def policyOperatorL2 (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hdom : (M.policyTransition κ ∘ₘ μ) ≤ ENNReal.ofReal C • μ)
    (f : Lp ℝ 2 μ) : Lp ℝ 2 μ :=
  let rBM : BoundedMeasurable S :=
    { toFun := fun s ↦ ∫ a, M.cost s a ∂κ s
      measurable_toFun := (M.measurable_cost.stronglyMeasurable.integral_kernel_prod_right'
        (κ := κ)).measurable
      exists_bound := ⟨M.costBound, fun s ↦ by
        have hm : Measurable (fun a ↦ M.cost s a) :=
          M.measurable_cost.comp (measurable_const.prodMk measurable_id)
        have hi : Integrable (fun a ↦ M.cost s a) (κ s) :=
          Integrable.of_bound hm.aestronglyMeasurable M.costBound
            (Eventually.of_forall fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)
        calc |∫ a, M.cost s a ∂κ s|
            = ‖∫ a, M.cost s a ∂κ s‖ := (Real.norm_eq_abs _).symm
          _ ≤ ∫ a, ‖M.cost s a‖ ∂κ s := norm_integral_le_integral_norm _
          _ ≤ ∫ _a, M.costBound ∂κ s :=
            integral_mono hi.norm (integrable_const _) (fun a ↦ by
              simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound s a)
          _ = M.costBound := by simp⟩ }
  let rL2 : Lp ℝ 2 μ :=
    ((memLp_top_of_bound rBM.stronglyMeasurable.aestronglyMeasurable ‖rBM‖
      (Eventually.of_forall fun s ↦ by
        simpa only [Real.norm_eq_abs] using rBM.abs_apply_le_norm s)).mono_exponent
      (le_top : (2 : ℝ≥0∞) ≤ ⊤)).toLp rBM
  rL2 + (M.discount : ℝ) • kernelL2CLM (M.policyTransition κ) μ hC hdom f

/-- **`L²(μ)` Bellman policy-evaluation contraction (`14.29`).** Under domination
`(P_κ ∘ₘ μ) ≤ C • μ` with `γ √C < 1` (in particular, any `μ`-invariant stationary
distribution with `C = 1`), `M.policyOperatorL2 κ μ hC hdom` is a `(γ √C)`-contraction on
`Lp ℝ 2 μ` [tsitsiklis1997]. -/
@[main_result, cite tsitsiklis1997 "Lemma 1 and Lemma 6" (relation := generalizes)]
theorem policyOperatorL2_contracting (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ] {C : ℝ} (hC : 0 ≤ C)
    (hdom : (M.policyTransition κ ∘ₘ μ) ≤ ENNReal.ofReal C • μ)
    (hβ : M.discount * Real.sqrt C < 1) :
    ContractingWith ⟨M.discount * Real.sqrt C,
        mul_nonneg M.discount_nonneg (Real.sqrt_nonneg C)⟩
      (M.policyOperatorL2 κ μ hC hdom) := by
  refine ⟨by exact_mod_cast hβ, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  dsimp only [policyOperatorL2]
  have hsub : (M.discount : ℝ) • kernelL2CLM (M.policyTransition κ) μ hC hdom f -
      (M.discount : ℝ) • kernelL2CLM (M.policyTransition κ) μ hC hdom g =
      (M.discount : ℝ) • kernelL2CLM (M.policyTransition κ) μ hC hdom (f - g) := by
    rw [← smul_sub, ← map_sub]
  rw [add_sub_add_left_eq_sub, hsub, norm_smul, Real.norm_of_nonneg M.discount_nonneg]
  have hop : ‖kernelL2CLM (M.policyTransition κ) μ hC hdom‖ ≤ Real.sqrt C := by
    dsimp only [kernelL2CLM]
    exact LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg C) _
  calc
    (M.discount : ℝ) * ‖kernelL2CLM (M.policyTransition κ) μ hC hdom (f - g)‖
        ≤ (M.discount : ℝ) * (Real.sqrt C * ‖f - g‖) :=
      mul_le_mul_of_nonneg_left
        ((ContinuousLinearMap.le_opNorm
          (kernelL2CLM (M.policyTransition κ) μ hC hdom) (f - g)).trans
          (mul_le_mul_of_nonneg_right hop (norm_nonneg _)))
        M.discount_nonneg
    _ = ((⟨M.discount * Real.sqrt C,
          mul_nonneg M.discount_nonneg (Real.sqrt_nonneg C)⟩ : ℝ≥0) : ℝ) * ‖f - g‖ := by
      change (M.discount : ℝ) * (Real.sqrt C * ‖f - g‖) =
        ((M.discount : ℝ) * Real.sqrt C) * ‖f - g‖
      ring

/-- **Tsitsiklis–Van Roy sharp `L²(μ)` projected Bellman error bound (`14.29`).** On an
arbitrary measurable state space `S` and any closed subspace `F ⊆ Lp ℝ 2 μ` with orthogonal
projection `Π_F = F.starProjection`, if `P_κ` satisfies `(P_κ ∘ₘ μ) ≤ C • μ` with
`γ √C < 1` (in particular, `C = 1` for `μ`-invariant `P_κ`), then there exists `v_TD ∈ F`
solving the projected Bellman equation with
`‖v_TD - v*‖_{L²(μ)} ≤ (1 / √(1 - γ² C)) * ‖Π_F v* - v*‖_{L²(μ)}`
[tsitsiklis1997]. -/
@[main_result, cite tsitsiklis1997 "Lemma 6" (relation := generalizes)]
theorem tsitsiklis_van_roy_l2_error_le
    (κ : Kernel S A) [IsMarkovKernel κ]
    (μ : Measure S) [IsProbabilityMeasure μ]
    (F : Submodule ℝ (Lp ℝ 2 μ)) [F.HasOrthogonalProjection]
    {C : ℝ} (hC : 0 ≤ C)
    (hdom : (M.policyTransition κ ∘ₘ μ) ≤ ENNReal.ofReal C • μ)
    (hβ : M.discount * Real.sqrt C < 1) :
    ∃ vTD ∈ F,
      F.starProjection (M.policyOperatorL2 κ μ hC hdom vTD) = vTD ∧
      ‖vTD - (M.policyOperatorL2_contracting κ μ hC hdom hβ).fixedPoint
          (M.policyOperatorL2 κ μ hC hdom)‖ ≤
        (1 / Real.sqrt (1 - (M.discount : ℝ) ^ 2 * C)) *
          ‖F.starProjection ((M.policyOperatorL2_contracting κ μ hC hdom hβ).fixedPoint
              (M.policyOperatorL2 κ μ hC hdom)) -
            (M.policyOperatorL2_contracting κ μ hC hdom hβ).fixedPoint
              (M.policyOperatorL2 κ μ hC hdom)‖ := by
  have hT := M.policyOperatorL2_contracting κ μ hC hdom hβ
  obtain ⟨vTD, hvTD_mem, hvTD_fix, hbd⟩ := projected_contraction_pythagorean_bound F hT
  refine ⟨vTD, hvTD_mem, hvTD_fix, ?_⟩
  have hsq : ((⟨M.discount * Real.sqrt C,
      mul_nonneg M.discount_nonneg (Real.sqrt_nonneg C)⟩ : ℝ≥0) : ℝ) ^ 2 =
      (M.discount : ℝ) ^ 2 * C := by
    change ((M.discount : ℝ) * Real.sqrt C) ^ 2 = (M.discount : ℝ) ^ 2 * C
    rw [mul_pow, Real.sq_sqrt hC]
  exact hbd.trans_eq (congrArg (fun r : ℝ ↦ (1 / Real.sqrt (1 - r)) * _) hsq)

/-! ### Part 3: Approximate value iteration, policy iteration, and FVI (`14.29`) -/

/-- **Approximate value iteration (AVI) error propagation (`14.29`)** on `BoundedMeasurable S`:
if `‖v_{k+1} - T v_k‖ ≤ ε k` for all `k`, then
`‖v_k - v*‖ ≤ γ^k ‖v_0 - v*‖ + ∑_{j < k} γ^{k - 1 - j} ε_j` [puterman1994]. -/
@[main_result, cite puterman1994 "Chapter 6, approximate dynamic programming"
  (relation := generalizes)]
theorem approx_value_iteration_error_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction)
    (v : ℕ → BoundedMeasurable S) (ε : ℕ → ℝ)
    (hstep : ∀ k, ‖v (k + 1) - M.bellmanOperatorBM hcost_cont hker (v k)‖ ≤ ε k)
    (k : ℕ) :
    ‖v k - M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k * ‖v 0 - M.optimalValueBM hcost_cont hker‖ +
        ∑ j ∈ Finset.range k, (M.discount : ℝ) ^ (k - 1 - j) * ε j := by
  set T := M.bellmanOperatorBM hcost_cont hker
  set vstar := M.optimalValueBM hcost_cont hker
  induction k with
  | zero => simp
  | succ k ih =>
    have htri : ‖v (k + 1) - vstar‖ ≤ ‖v (k + 1) - T (v k)‖ + ‖T (v k) - vstar‖ := by
      have h : v (k + 1) - vstar = (v (k + 1) - T (v k)) + (T (v k) - vstar) := by abel
      rw [h]; exact norm_add_le _ _
    have hcon : ‖T (v k) - vstar‖ ≤ (M.discount : ℝ) * ‖v k - vstar‖ := by
      have h := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul (v k) vstar
      rw [dist_eq_norm, dist_eq_norm, M.optimalValueBM_fixed hcost_cont hker] at h
      exact h
    have hsum :
        (M.discount : ℝ) *
            ∑ j ∈ Finset.range k, (M.discount : ℝ) ^ (k - 1 - j) * ε j + ε k =
          ∑ j ∈ Finset.range (k + 1), (M.discount : ℝ) ^ (k - j) * ε j := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hexp : k - j = (k - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']; ring
    have h1 := hstep k
    have h2 := mul_le_mul_of_nonneg_left ih M.discount_nonneg
    have hpow : (M.discount : ℝ) * (M.discount : ℝ) ^ k = (M.discount : ℝ) ^ (k + 1) := by
      ring
    rw [mul_add, ← mul_assoc, hpow] at h2
    simp only [Nat.add_sub_cancel]
    linarith [htri, hcon, h1, h2, hsum]

/-- **Uniform-error approximate value iteration and greedy policy suboptimality (`14.29`)**:
given any approximate value `v : BoundedMeasurable S` with error `‖v - v*‖`, measurable Berge
selection extracts a deterministic admissible policy `f : S → A` with
`V^f(μ) ≤ ∫ v* dμ + 2 ‖v - v*‖ / (1 - γ)` [puterman1994]. -/
theorem approx_value_greedy_suboptimality_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : BoundedMeasurable S) :
    ∃ (f : S → A) (hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue v s (f s) = M.bellmanOperatorBM hcost_cont hker v s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        M.discountedReturn (deterministicPolicy f hf) μ ≤
          ∫ s, M.optimalValueBM hcost_cont hker s ∂μ +
            2 * ‖v - M.optimalValueBM hcost_cont hker‖ / (1 - (M.discount : ℝ))) := by
  set vstar := M.optimalValueBM hcost_cont hker
  set T := M.bellmanOperatorBM hcost_cont hker
  set ε := ‖v - vstar‖
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left v)
    (M.continuous_actionValue_right hcost_cont hker v)
  have hmem (s : S) : f s ∈ M.admissible s := (hmin s).1
  have hgreedy (s : S) : M.actionValue v s (f s) = T v s := (hmin s).2
  have hsub (μ : Measure S) [IsProbabilityMeasure μ] :
      M.discountedReturn (deterministicPolicy f hf) μ ≤
        ∫ s, vstar s ∂μ + 2 * ε / (1 - (M.discount : ℝ)) := by
    let c := 2 * ε / (1 - (M.discount : ℝ))
    let w : BoundedMeasurable S := vstar + BoundedMeasurable.const S c
    have hpt (s : S) : M.actionValue vstar s (f s) ≤ vstar s + 2 * ε := by
      have hTv_le : T v s ≤ vstar s + (M.discount : ℝ) * ε := by
        have hfix : T vstar s = vstar s :=
          congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
        have hbd : |T v s - T vstar s| ≤ (M.discount : ℝ) * ε :=
          ((T v - T vstar).abs_apply_le_norm s).trans (by
            simpa only [dist_eq_norm] using
              (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul v vstar)
        rw [hfix] at hbd
        linarith [(abs_sub_le_iff.mp hbd).1]
      have hQv_diff : |M.actionValue vstar s (f s) - M.actionValue v s (f s)| ≤
          (M.discount : ℝ) * ε := by
        simpa only [norm_sub_rev] using M.abs_actionValue_sub_le vstar v s (f s)
      have hγ_le : 2 * (M.discount : ℝ) * ε ≤ 2 * ε := by
        have hlt : (M.discount : ℝ) ≤ 1 := M.discount_lt_one_real.le
        nlinarith [norm_nonneg (v - vstar)]
      linarith [(abs_sub_le_iff.mp hQv_diff).1, hgreedy s, hTv_le, hγ_le]
    have hbell (s : S) :
        M.cost s (f s) + M.discount * ∫ s', w s' ∂M.transition (s, f s) ≤ w s := by
      have hw_int : ∫ s', w s' ∂M.transition (s, f s) =
          ∫ s', vstar s' ∂M.transition (s, f s) + c := by
        change ∫ s', (vstar s' + c) ∂M.transition (s, f s) = _
        rw [integral_add (vstar.integrable _) (integrable_const _), integral_const]
        simp
      have halg : 2 * ε + (M.discount : ℝ) * c = c := by
        dsimp only [c]
        have hne := M.one_sub_discount_pos.ne'
        field_simp [hne]; ring
      change _ ≤ vstar s + c
      rw [hw_int]
      have hp : M.cost s (f s) + (M.discount : ℝ) * ∫ s', vstar s' ∂M.transition (s, f s) ≤
          vstar s + 2 * ε := hpt s
      linarith [hp, halg]
    have hret_le := M.discountedReturn_deterministicPolicy_le_of_bellman_ge μ w hf hbell
    have hw_eq : ∫ s, w s ∂μ = ∫ s, vstar s ∂μ + c := by
      change ∫ s, (vstar s + c) ∂μ = _
      rw [integral_add (vstar.integrable μ) (integrable_const _), integral_const]
      simp
    linarith [hret_le, hw_eq]
  exact ⟨f, hf, hmem, hgreedy, hsub⟩

/-- **Approximate policy iteration (API) error propagation (`14.29`)** on `BoundedMeasurable S`
[puterman1994]: given admissible stationary randomized policies `p_k` and approximate evaluations
`v_k` satisfying `‖v_k - v^{p_k}‖ ≤ ε_eval` and `‖T_{p_{k+1}} v_k - T v_k‖ ≤ ε_imp`,
`‖v^{p_k} - v*‖ ≤ γ^k ‖v^{p_0} - v*‖ + (2 γ ε_eval + ε_imp) / (1 - γ)²`. -/
@[main_result, cite puterman1994 "Chapter 6, approximate dynamic programming"
  (relation := generalizes)]
theorem approx_policy_iteration_error_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (p : ℕ → M.AdmissiblePolicyKernel) (v : ℕ → BoundedMeasurable S)
    {ε_eval ε_imp : ℝ} (he : 0 ≤ ε_eval) (hi : 0 ≤ ε_imp)
    (heval : ∀ k, ‖v k - M.policyValueBM (p k).kernel‖ ≤ ε_eval)
    (himp : ∀ k,
      ‖M.policyOperatorBM (p (k + 1)).kernel (v k) -
        M.bellmanOperatorBM hcost_cont hker (v k)‖ ≤ ε_imp)
    (k : ℕ) :
    ‖M.policyValueBM (p k).kernel - M.optimalValueBM hcost_cont hker‖ ≤
      (M.discount : ℝ) ^ k *
        ‖M.policyValueBM (p 0).kernel - M.optimalValueBM hcost_cont hker‖ +
        (2 * (M.discount : ℝ) * ε_eval + ε_imp) / (1 - (M.discount : ℝ)) ^ 2 := by
  set vstar := M.optimalValueBM hcost_cont hker
  set T := M.bellmanOperatorBM hcost_cont hker
  set δ := 2 * (M.discount : ℝ) * ε_eval + ε_imp
  have hδ : 0 ≤ δ := by positivity
  have hc_pos := M.one_sub_discount_pos
  set c := δ / (1 - (M.discount : ℝ))
  have hc_nn : 0 ≤ c := div_nonneg hδ hc_pos.le
  have hT_shift (q : Kernel S A) [IsMarkovKernel q] (u : BoundedMeasurable S) (r : ℝ) (s : S) :
      M.policyOperatorBM q (u + BoundedMeasurable.const S r) s =
        M.policyOperatorBM q u s + (M.discount : ℝ) * r := by
    rw [policyOperatorBM_apply, policyOperatorBM_apply]
    have heq (a : A) :
        M.actionValue (⇑(u + BoundedMeasurable.const S r)) s a =
          M.actionValue (⇑u) s a + (M.discount : ℝ) * r := by
      dsimp only [actionValue]
      have hsub : (fun s' ↦ (u + BoundedMeasurable.const S r) s') =
          fun s' ↦ u s' + r := rfl
      rw [hsub, integral_add (u.integrable _) (integrable_const _), integral_const]
      simp; ring
    rw [integral_congr_ae (Eventually.of_forall heq),
      integral_add (M.integrable_actionValue_kernel q u s) (integrable_const _), integral_const]
    simp
  have h1step (j : ℕ) :
      ‖M.policyValueBM (p (j + 1)).kernel - vstar‖ ≤
        (M.discount : ℝ) * ‖M.policyValueBM (p j).kernel - vstar‖ + c := by
    have hP_le_T (t : S) :
        M.policyOperatorBM (p (j + 1)).kernel (M.policyValueBM (p j).kernel) t -
          T (M.policyValueBM (p j).kernel) t ≤ δ := by
      have hstep_t : M.policyOperatorBM (p (j + 1)).kernel (v j) t - T (v j) t ≤ ε_imp := by
        have h3 := (M.policyOperatorBM (p (j + 1)).kernel (v j) - T (v j)).abs_apply_le_norm t
        rw [BoundedMeasurable.sub_apply] at h3
        exact (abs_sub_le_iff.mp (h3.trans (himp j))).1
      have hTv_diff : T (v j) t - T (M.policyValueBM (p j).kernel) t ≤
          (M.discount : ℝ) * ε_eval := by
        have h1 := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul
          (v j) (M.policyValueBM (p j).kernel)
        rw [dist_eq_norm, dist_eq_norm] at h1
        have h2 := h1.trans (mul_le_mul_of_nonneg_left (heval j) M.discount_nonneg)
        have h3 := (T (v j) - T (M.policyValueBM (p j).kernel)).abs_apply_le_norm t
        rw [BoundedMeasurable.sub_apply] at h3
        exact (abs_sub_le_iff.mp (h3.trans h2)).1
      have hP_diff : M.policyOperatorBM (p (j + 1)).kernel (M.policyValueBM (p j).kernel) t -
          M.policyOperatorBM (p (j + 1)).kernel (v j) t ≤ (M.discount : ℝ) * ε_eval := by
        have h1 := (M.policyOperatorBM_contracting (p (j + 1)).kernel).dist_le_mul
          (M.policyValueBM (p j).kernel) (v j)
        rw [dist_eq_norm, dist_eq_norm] at h1
        have hrev : ‖M.policyValueBM (p j).kernel - v j‖ ≤ ε_eval := by
          rw [norm_sub_rev]; exact heval j
        have h2 := h1.trans (mul_le_mul_of_nonneg_left hrev M.discount_nonneg)
        have h3 := (M.policyOperatorBM (p (j + 1)).kernel (M.policyValueBM (p j).kernel) -
          M.policyOperatorBM (p (j + 1)).kernel (v j)).abs_apply_le_norm t
        rw [BoundedMeasurable.sub_apply] at h3
        exact (abs_sub_le_iff.mp (h3.trans h2)).1
      dsimp only [δ]; linarith
    have hT_le_P (t : S) :
        T (M.policyValueBM (p j).kernel) t ≤ M.policyValueBM (p j).kernel t := by
      have hfix : M.policyValueBM (p j).kernel t =
          ∫ a, M.actionValue (M.policyValueBM (p j).kernel) t a ∂(p j).kernel t :=
        (congrArg (fun g : BoundedMeasurable S ↦ g t)
          (M.policyValueBM_fixed (p j).kernel)).symm
      have hae : ∀ᵐ a ∂(p j).kernel t, a ∈ M.admissible t := by
        rw [ae_iff]
        have hcomp : {a : A | a ∉ M.admissible t} = (M.admissible t)ᶜ := rfl
        rw [hcomp, measure_compl (M.isCompact_admissible t).isClosed.measurableSet
          (measure_ne_top _ _), measure_univ, (p j).admissible t, tsub_self]
      rw [hfix]
      calc
        T (M.policyValueBM (p j).kernel) t
            = ∫ _a, T (M.policyValueBM (p j).kernel) t ∂(p j).kernel t := by simp
        _ ≤ ∫ a, M.actionValue (M.policyValueBM (p j).kernel) t a ∂(p j).kernel t :=
          integral_mono_ae (integrable_const _)
            (M.integrable_actionValue_kernel (p j).kernel _ t) (by
              filter_upwards [hae] with a ha
              exact csInf_le ((M.isCompact_admissible t).image_of_continuousOn
                (M.continuous_actionValue_right hcost_cont hker
                  (M.policyValueBM (p j).kernel) t).continuousOn).bddBelow ⟨a, ha, rfl⟩)
    have hconst_alg : δ + (M.discount : ℝ) * c = c := by
      dsimp only [c]; field_simp [hc_pos.ne']; ring
    have hconst_le : M.policyOperatorBM (p (j + 1)).kernel
        (M.policyValueBM (p j).kernel + BoundedMeasurable.const S c) ≤
        M.policyValueBM (p j).kernel + BoundedMeasurable.const S c := fun t ↦ by
      rw [hT_shift (p (j + 1)).kernel (M.policyValueBM (p j).kernel) c t]
      change _ ≤ M.policyValueBM (p j).kernel t + c
      linarith [hP_le_T t, hT_le_P t, hconst_alg]
    have hle_next : M.policyValueBM (p (j + 1)).kernel ≤
        M.policyValueBM (p j).kernel + BoundedMeasurable.const S c :=
      M.policyValueBM_le_of_policyOperatorBM_le (p (j + 1)).kernel hconst_le
    refine (BoundedMeasurable.norm_le_iff (by positivity)).mpr fun s ↦ ?_
    have hge := M.optimalValueBM_le_policyValueBM hcost_cont hker (p (j + 1)) s
    rw [BoundedMeasurable.sub_apply, abs_of_nonneg (sub_nonneg.mpr hge)]
    have hP_mono := M.policyOperatorBM_mono (p (j + 1)).kernel hle_next s
    have hfix_next : M.policyValueBM (p (j + 1)).kernel s =
        M.policyOperatorBM (p (j + 1)).kernel (M.policyValueBM (p (j + 1)).kernel) s :=
      (congrArg (fun g : BoundedMeasurable S ↦ g s)
        (M.policyValueBM_fixed (p (j + 1)).kernel)).symm
    have hfix_star : T vstar s = vstar s :=
      congrArg (fun g : BoundedMeasurable S ↦ g s) (M.optimalValueBM_fixed hcost_cont hker)
    have hTv_star : T (M.policyValueBM (p j).kernel) s - vstar s ≤
        (M.discount : ℝ) * ‖M.policyValueBM (p j).kernel - vstar‖ := by
      have h1 := (M.bellmanOperatorBM_contracting hcost_cont hker).dist_le_mul
        (M.policyValueBM (p j).kernel) vstar
      rw [dist_eq_norm, dist_eq_norm] at h1
      have h3 := (T (M.policyValueBM (p j).kernel) - T vstar).abs_apply_le_norm s
      rw [BoundedMeasurable.sub_apply, hfix_star] at h3
      exact (abs_sub_le_iff.mp (h3.trans h1)).1
    have hshift := hT_shift (p (j + 1)).kernel (M.policyValueBM (p j).kernel) c s
    linarith [hfix_next, hP_mono, hshift, hP_le_T s, hTv_star, hconst_alg]
  have hind : ∀ n, ‖M.policyValueBM (p n).kernel - vstar‖ ≤
      (M.discount : ℝ) ^ n * ‖M.policyValueBM (p 0).kernel - vstar‖ +
        (1 - (M.discount : ℝ) ^ n) * (c / (1 - (M.discount : ℝ))) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 := h1step n
      have h2 := mul_le_mul_of_nonneg_left ih M.discount_nonneg
      have halg :
          (M.discount : ℝ) * ((1 - (M.discount : ℝ) ^ n) * (c / (1 - (M.discount : ℝ)))) + c =
            (1 - (M.discount : ℝ) ^ (n + 1)) * (c / (1 - (M.discount : ℝ))) := by
        field_simp [hc_pos.ne']; ring
      have hpow : (M.discount : ℝ) * (M.discount : ℝ) ^ n = (M.discount : ℝ) ^ (n + 1) := by
        ring
      rw [mul_add, ← mul_assoc, hpow] at h2
      linarith
  have hle1 : 1 - (M.discount : ℝ) ^ k ≤ 1 := by
    have := pow_nonneg M.discount_nonneg k; linarith
  have hfrac_eq : c / (1 - (M.discount : ℝ)) = δ / (1 - (M.discount : ℝ)) ^ 2 := by
    dsimp only [c]; field_simp [hc_pos.ne']
  have hfrac_nn : 0 ≤ c / (1 - (M.discount : ℝ)) := div_nonneg hc_nn hc_pos.le
  rw [← hfrac_eq]
  exact (hind k).trans (add_le_add_right (mul_le_of_le_one_left hfrac_nn hle1) _)

/-- **Fitted value iteration (FVI) `L¹(ρ)` error propagation (`14.29`)** [munos2008].
For any sequence `v : ℕ → BoundedMeasurable S` with uniform `L¹(μ)` Bellman fitting error
`∫ |v (k+1) - T (v k)| dμ ≤ ε`, if every `n`-step marginal produced by greedy transition
kernels starting from `ρ` is dominated by `C • μ`, then
`∫ |v K - v*| dρ ≤ γ^K ‖v 0 - v*‖ + (C / (1 - γ)) * ε`. This differs from [munos2008] by
working directly with `L¹` errors and explicit one-step Bellman residuals. -/
@[main_result, cite munos2008 "Theorem 2" (relation := adapted)]
theorem fitted_value_iteration_l1_error_le [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v : ℕ → BoundedMeasurable S)
    (ρ μ : Measure S) [IsProbabilityMeasure ρ] [IsProbabilityMeasure μ]
    {C ε : ℝ} (hC : 0 ≤ C)
    (hfit : ∀ k, ∫ s, |v (k + 1) s - M.bellmanOperatorBM hcost_cont hker (v k) s| ∂μ ≤ ε)
    (hconc : ∀ (κ : Kernel S A) [IsMarkovKernel κ],
      ∀ (σ : Measure S) [IsProbabilityMeasure σ],
        σ ≤ ENNReal.ofReal C • μ →
        (M.policyTransition κ ∘ₘ σ) ≤ ENNReal.ofReal C • μ)
    (hρ : ρ ≤ ENNReal.ofReal C • μ)
    (K : ℕ) :
    ∫ s, |v K s - M.optimalValueBM hcost_cont hker s| ∂ρ ≤
      (M.discount : ℝ) ^ K * ‖v 0 - M.optimalValueBM hcost_cont hker‖ +
        (C * (1 - (M.discount : ℝ) ^ K) / (1 - (M.discount : ℝ))) * ε := by
  set T := M.bellmanOperatorBM hcost_cont hker
  set vstar := M.optimalValueBM hcost_cont hker
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  -- One-step `L¹` contraction under a measurable selector kernel
  have h1step (k : ℕ) (σ : Measure S) [IsProbabilityMeasure σ]
      (hσ : σ ≤ ENNReal.ofReal C • μ) :
      ∃ (κ : Kernel S A) (_ : IsMarkovKernel κ),
        ∫ s, |v (k + 1) s - vstar s| ∂σ ≤
          C * ε + (M.discount : ℝ) *
            ∫ s', |v k s' - vstar s'| ∂(M.policyTransition κ ∘ₘ σ) := by
    obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
      M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
      (M.actionValue_measurable_left (v k))
      (M.continuous_actionValue_right hcost_cont hker (v k))
    obtain ⟨g, hg, hgmin⟩ := ParametricOptimization.exists_measurable_minimizer
      M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
      (M.actionValue_measurable_left vstar)
      (M.continuous_actionValue_right hcost_cont hker vstar)
    let κ1 : Kernel S A := Kernel.deterministic f hf
    let κ2 : Kernel S A := Kernel.deterministic g hg
    let val (a : S → A) (s : S) : ℝ := ∫ s', |v k s' - vstar s'| ∂M.transition (s, a s)
    have hval_m (a : S → A) (ha : Measurable a) : Measurable (val a) :=
      (((v k - vstar).stronglyMeasurable.norm.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_id.prodMk ha)
    let hSset : MeasurableSet {s : S | val g s ≤ val f s} :=
      measurableSet_le (hval_m g hg) (hval_m f hf)
    let κ : Kernel S A := Kernel.piecewise hSset κ1 κ2
    have hκ_mk : IsMarkovKernel κ := by
      refine ⟨fun s ↦ ?_⟩
      dsimp only [κ]
      rw [Kernel.piecewise_apply]
      split_ifs <;> infer_instance
    have hpt (s : S) :
        |T (v k) s - vstar s| ≤
          (M.discount : ℝ) * ∫ s', |v k s' - vstar s'| ∂M.policyTransition κ s := by
      have hTv_le (u : BoundedMeasurable S) {a : A} (ha : a ∈ M.admissible s) :
          T u s ≤ M.actionValue u s a := by
        have hc := M.continuous_actionValue_right hcost_cont hker u s
        exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc.continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      have hfix : T vstar s = vstar s :=
        congrArg (fun u : BoundedMeasurable S ↦ u s) (M.optimalValueBM_fixed hcost_cont hker)
      have h1 : T (v k) s - vstar s ≤ (M.discount : ℝ) * val g s := by
        have hle := hTv_le (v k) (hgmin s).1
        have heq := (hgmin s).2
        have hdiff : M.actionValue (v k) s (g s) - M.actionValue vstar s (g s) =
            (M.discount : ℝ) * ∫ s', (v k s' - vstar s') ∂M.transition (s, g s) := by
          dsimp only [actionValue]
          rw [integral_sub ((v k).integrable _) (vstar.integrable _)]; ring
        have habs : ∫ s', (v k s' - vstar s') ∂M.transition (s, g s) ≤ val g s :=
          integral_mono (((v k).integrable _).sub (vstar.integrable _))
            (((v k).integrable _).sub (vstar.integrable _)).norm (fun _ ↦ le_abs_self _)
        have hval : M.actionValue vstar s (g s) = vstar s := heq.trans hfix
        have hdiff_le : M.actionValue (v k) s (g s) - vstar s ≤ (M.discount : ℝ) * val g s := by
          rw [← hval, hdiff]
          exact mul_le_mul_of_nonneg_left habs M.discount_nonneg
        exact (sub_le_sub_right hle _).trans hdiff_le
      have h2 : vstar s - T (v k) s ≤ (M.discount : ℝ) * val f s := by
        have hle : vstar s ≤ M.actionValue vstar s (f s) := by
          rw [← hfix]; exact hTv_le vstar (hmin s).1
        have hdiff : M.actionValue vstar s (f s) - M.actionValue (v k) s (f s) =
            (M.discount : ℝ) * ∫ s', (vstar s' - v k s') ∂M.transition (s, f s) := by
          dsimp only [actionValue]
          rw [integral_sub (vstar.integrable _) ((v k).integrable _)]; ring
        have habs : ∫ s', (vstar s' - v k s') ∂M.transition (s, f s) ≤ val f s :=
          integral_mono ((vstar.integrable _).sub ((v k).integrable _))
            (((v k).integrable _).sub (vstar.integrable _)).norm
            (fun s' ↦ by rw [abs_sub_comm]; exact le_abs_self _)
        have hdiff_le : vstar s - M.actionValue (v k) s (f s) ≤ (M.discount : ℝ) * val f s := by
          calc
            vstar s - M.actionValue (v k) s (f s)
                ≤ M.actionValue vstar s (f s) - M.actionValue (v k) s (f s) :=
              sub_le_sub_right hle _
            _ = (M.discount : ℝ) * ∫ s', (vstar s' - v k s') ∂M.transition (s, f s) := hdiff
            _ ≤ (M.discount : ℝ) * val f s :=
              mul_le_mul_of_nonneg_left habs M.discount_nonneg
        have hmin_eq : M.actionValue (v k) s (f s) = T (v k) s := (hmin s).2
        rwa [hmin_eq] at hdiff_le
      have hκ_max : max (val f s) (val g s) =
          ∫ s', |v k s' - vstar s'| ∂M.policyTransition κ s := by
        have hK_eq : M.policyTransition κ s =
            if val g s ≤ val f s then M.transition (s, f s) else M.transition (s, g s) := by
          ext B hB
          rw [M.policyTransition_apply κ s hB]
          dsimp only [κ]
          rw [Kernel.piecewise_apply]
          have hmB : Measurable (fun a : A ↦ M.transition (s, a) B) :=
            (M.transition.measurable_coe hB).comp (measurable_const.prodMk measurable_id)
          by_cases hgf : val g s ≤ val f s
          · simp only [Set.mem_ofPred_eq, hgf, ↓reduceIte, κ1, Kernel.deterministic_apply]
            exact lintegral_dirac' (f s) hmB
          · simp only [Set.mem_ofPred_eq, hgf, ↓reduceIte, κ2, Kernel.deterministic_apply]
            exact lintegral_dirac' (g s) hmB
        rw [hK_eq]
        split_ifs with hgf
        · exact max_eq_left hgf
        · exact max_eq_right (le_of_not_ge hgf)
      rw [← hκ_max]
      exact abs_sub_le_iff.mpr
        ⟨h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) M.discount_nonneg),
          h2.trans (mul_le_mul_of_nonneg_left (le_max_left _ _) M.discount_nonneg)⟩
    refine ⟨κ, hκ_mk, ?_⟩
    have htri : ∫ s, |v (k + 1) s - vstar s| ∂σ ≤
        ∫ s, |v (k + 1) s - T (v k) s| ∂σ + ∫ s, |T (v k) s - vstar s| ∂σ := by
      have hi1 : Integrable (fun s ↦ |v (k + 1) s - T (v k) s|) σ :=
        ((v (k + 1) - T (v k)).integrable σ).norm
      have hi2 : Integrable (fun s ↦ |T (v k) s - vstar s|) σ :=
        ((T (v k) - vstar).integrable σ).norm
      have h := integral_mono ((v (k + 1) - vstar).integrable σ).norm (hi1.add hi2)
        (fun s ↦ by
          change |v (k + 1) s - vstar s| ≤
            |v (k + 1) s - T (v k) s| + |T (v k) s - vstar s|
          have heq : v (k + 1) s - vstar s =
              (v (k + 1) s - T (v k) s) + (T (v k) s - vstar s) := by ring
          rw [heq]; exact abs_add_le _ _)
      have hadd_eq : ∫ s, ((fun s ↦ |v (k + 1) s - T (v k) s|) +
          (fun s ↦ |T (v k) s - vstar s|)) s ∂σ =
          ∫ s, |v (k + 1) s - T (v k) s| ∂σ + ∫ s, |T (v k) s - vstar s| ∂σ :=
        integral_add hi1 hi2
      exact h.trans_eq hadd_eq
    have hfit_σ : ∫ s, |v (k + 1) s - T (v k) s| ∂σ ≤ C * ε := by
      have hle := integral_mono_measure hσ (Eventually.of_forall fun _ ↦ abs_nonneg _)
        (((v (k + 1) - T (v k)).integrable μ).norm.smul_measure ENNReal.ofReal_ne_top)
      rw [integral_smul_measure, ENNReal.toReal_ofReal hC, smul_eq_mul] at hle
      exact hle.trans (mul_le_mul_of_nonneg_left (hfit k) hC)
    have hK_le : ∫ s, |T (v k) s - vstar s| ∂σ ≤
        (M.discount : ℝ) * ∫ s', |v k s' - vstar s'| ∂(M.policyTransition κ ∘ₘ σ) := by
      let dAbs : BoundedMeasurable S :=
        { toFun := fun s ↦ |v k s - vstar s|
          measurable_toFun := continuous_abs.measurable.comp (v k - vstar).measurable
          exists_bound := ⟨‖v k - vstar‖, fun s ↦ by
            rw [abs_abs]; exact (v k - vstar).abs_apply_le_norm s⟩ }
      have hm_dAbs :
          Measurable (fun s ↦ ∫ s', |v k s' - vstar s'| ∂M.policyTransition κ s) :=
        measurable_integral_kernel (M.policyTransition κ) dAbs
      have hi_dAbs :
          Integrable (fun s ↦ ∫ s', |v k s' - vstar s'| ∂M.policyTransition κ s) σ :=
        Integrable.of_bound hm_dAbs.aestronglyMeasurable ‖v k - vstar‖
          (Eventually.of_forall fun s ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)]
            calc
              ∫ s', |v k s' - vstar s'| ∂M.policyTransition κ s
                  ≤ ∫ _s', ‖v k - vstar‖ ∂M.policyTransition κ s :=
                integral_mono ((v k - vstar).integrable _).norm (integrable_const _)
                  (fun s' ↦ (v k - vstar).abs_apply_le_norm s')
              _ = ‖v k - vstar‖ := by simp)
      have h := integral_mono ((T (v k) - vstar).integrable σ).norm (hi_dAbs.const_mul _) hpt
      have hbind := integral_bind_kernel (M.policyTransition κ) σ (dAbs.integrable _)
      exact h.trans_eq (by
        rw [integral_const_mul]
        exact congrArg ((M.discount : ℝ) * ·) hbind.symm)
    linarith [htri, hfit_σ, hK_le]
  -- Induct over `K` using any `σ` with `σ ≤ C • μ`
  have hgen : ∀ (n : ℕ) (σ : Measure S) [IsProbabilityMeasure σ],
      σ ≤ ENNReal.ofReal C • μ →
      ∫ s, |v n s - vstar s| ∂σ ≤
        (M.discount : ℝ) ^ n * ‖v 0 - vstar‖ +
          (C * (1 - (M.discount : ℝ) ^ n) / (1 - (M.discount : ℝ))) * ε := by
    intro n
    induction n with
    | zero =>
      intro σ _ _
      simp only [pow_zero, one_mul, sub_self, mul_zero, zero_div, zero_mul, add_zero]
      exact (integral_mono ((v 0 - vstar).integrable σ).norm (integrable_const _)
        (fun s ↦ (v 0 - vstar).abs_apply_le_norm s)).trans_eq (by simp)
    | succ n ih =>
      intro σ _ hσ
      obtain ⟨κ, _, hst⟩ := h1step n σ hσ
      have hprob_next : IsProbabilityMeasure (M.policyTransition κ ∘ₘ σ) :=
        ⟨by
          rw [Measure.bind_apply MeasurableSet.univ (M.policyTransition κ).aemeasurable]
          simp⟩
      have hnext := ih (M.policyTransition κ ∘ₘ σ) (hconc κ σ hσ)
      have h2 := mul_le_mul_of_nonneg_left hnext M.discount_nonneg
      have halg : C * ε + (M.discount : ℝ) *
            ((C * (1 - (M.discount : ℝ) ^ n) / (1 - (M.discount : ℝ))) * ε) =
          (C * (1 - (M.discount : ℝ) ^ (n + 1)) / (1 - (M.discount : ℝ))) * ε := by
        have hne := M.one_sub_discount_pos.ne'
        field_simp [hne]; ring
      have hpow : (M.discount : ℝ) * (M.discount : ℝ) ^ n = (M.discount : ℝ) ^ (n + 1) := by
        ring
      rw [mul_add, ← mul_assoc, hpow] at h2
      linarith
  exact hgen K ρ hρ

end OptimizationDynamics.GeneralMDP
