/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.ZeroSumGeneralValue
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Residual certificates, dynamic exploitability, and minimax theory (`17.22`, `17.25`)

Extends `OptimizationDynamics.Game.Stochastic.ZeroSumGeneral` and `ZeroSumGeneralValue` to:

* **Approximate Bellman residual certificates & dynamic exploitability (`17.25`):**
  For any continuation function `v : BoundedMeasurable S` on an arbitrary measurable state space
  `S` and compact metric Borel action spaces `A, B`, measurable Berge selection extracts greedy
  Markov kernels `minimizingKernelAt v : Kernel S A` and `maximizingKernelAt v : Kernel S B`.
  Their discounted payoffs against every full-history behavioral opponent lie within
  `shapleyResidual v / (1 - γ)` of `∫ v dμ₀`. Defining `minExploitability`, `maxExploitability`,
  and `dynamicExploitability` yields `dynamic_exploitability_eq_zero_iff`,
  `dynamic_exploitability_le_residual`, and `history_saddle_gap_le_residual` (`[shapley1953]`,
  `[maitra1996]`).
* **Stochastic game minimax theory (`17.22`):**
  Full-history saddle equivalence (`history_saddle_iff_value_bounds`), equality of stationary
  Markov and full-history behavioral minimax values (`stationary_minimax_equals_history_minimax`),
  and exact **finite-horizon undiscounted (`γ = 1`) minimax value existence** with attained
  Borel-measurable nonstationary Markov saddle kernels
  (`finite_horizon_undiscounted_minimax_exists`, `[shapley1953]`, `[maitra1996]`).
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Preorder
open scoped BoundedContinuousFunction ENNReal NNReal

namespace OptimizationDynamics.GeneralZeroSumGame

section KernelExtractionHelpers

private lemma polishSpace_prob {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] : PolishSpace (ProbabilityMeasure X) := by
  have : CompactSpace (ProbabilityMeasure X) := inferInstance
  have : TopologicalSpace.MetrizableSpace (ProbabilityMeasure X) := inferInstance
  let : MetricSpace (ProbabilityMeasure X) := TopologicalSpace.metrizableSpaceMetric _
  have : CompleteSpace (ProbabilityMeasure X) := complete_of_compact
  have : SecondCountableTopology (ProbabilityMeasure X) := inferInstance
  exact ⟨⟩

private lemma prob_giry_le_borel {X : Type*} [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] [MeasurableSpace X] [BorelSpace X] :
    (inferInstance : MeasurableSpace (ProbabilityMeasure X)) ≤ borel (ProbabilityMeasure X) := by
  let mB : MeasurableSpace (ProbabilityMeasure X) := borel (ProbabilityMeasure X)
  let : BorelSpace (ProbabilityMeasure X) := ⟨rfl⟩
  have h_eval : ∀ E : Set X, MeasurableSet E →
      Measurable[mB] (fun η : ProbabilityMeasure X ↦ (η : Measure X) E) := fun E hE ↦ by
    refine MeasurableSpace.induction_on_inter
      (C := fun E _ ↦ Measurable[mB] (fun η : ProbabilityMeasure X ↦ (η : Measure X) E))
      BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_ E hE
    · simp only [measure_empty]; exact measurable_const
    · intro U hU
      refine measurable_of_Ioi fun c ↦ ?_
      have hcl : IsClosed {η : ProbabilityMeasure X | (η : Measure X) U ≤ c} :=
        IsSeqClosed.isClosed fun u η hu hlim ↦
          (ProbabilityMeasure.le_liminf_measure_open_of_tendsto hlim hU).trans
            (liminf_le_of_frequently_le' (Eventually.of_forall hu).frequently)
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) U) ⁻¹' Set.Ioi c =
          {η : ProbabilityMeasure X | (η : Measure X) U ≤ c}ᶜ := by
        ext η; simp [not_le]
      rw [heq]; exact (isOpen_compl_iff.mpr hcl).measurableSet
    · intro t ht iht
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) tᶜ) =
          fun η : ProbabilityMeasure X ↦ 1 - (η : Measure X) t := by
        ext η; rw [measure_compl ht (measure_ne_top _ _), measure_univ]
      rw [heq]; exact measurable_const.sub iht
    · intro f hd hf ihf
      have heq : (fun η : ProbabilityMeasure X ↦ (η : Measure X) (⋃ n, f n)) =
          fun η : ProbabilityMeasure X ↦ ∑' n, (η : Measure X) (f n) := by
        ext η; exact measure_iUnion hd hf
      rw [heq]; exact Measurable.tsum ihf
  change MeasurableSpace.comap (fun η : ProbabilityMeasure X ↦ (η : Measure X))
      Measure.instMeasurableSpace ≤ mB
  exact MeasurableSpace.comap_le_iff_le_map.mpr (iSup₂_le fun E hE ↦ by
    rw [← MeasurableSpace.comap_le_iff_le_map, MeasurableSpace.comap_comp]
    exact (h_eval E hE).comap_le)

private noncomputable def kernelOfProb {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : S → ProbabilityMeasure X)
    (hf : Measurable[inferInstance, borel (ProbabilityMeasure X)] f) : Kernel S X :=
  ⟨fun s ↦ (f s : Measure X), by
    have hle := prob_giry_le_borel (X := X)
    have hto : Measurable[borel (ProbabilityMeasure X), Measure.instMeasurableSpace]
        (fun η : ProbabilityMeasure X ↦ (η : Measure X)) :=
      (measurable_iff_comap_le.mpr le_rfl).mono hle le_rfl
    exact hto.comp hf⟩

private instance isMarkovKernel_kernelOfProb {S X : Type*} [MeasurableSpace S]
    [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (f : S → ProbabilityMeasure X)
    (hf : Measurable[inferInstance, borel (ProbabilityMeasure X)] f) :
    IsMarkovKernel (kernelOfProb f hf) :=
  ⟨fun s ↦ (f s).prop⟩

private noncomputable def probDirac' {X : Type*} [MeasurableSpace X] (x : X) :
    ProbabilityMeasure X :=
  ⟨Measure.dirac x, Measure.dirac.isProbabilityMeasure⟩

end KernelExtractionHelpers

variable {S A B : Type*} [MeasurableSpace S]
  [MetricSpace A] [CompactSpace A] [MeasurableSpace A] [BorelSpace A] [Nonempty A]
  [MetricSpace B] [CompactSpace B] [MeasurableSpace B] [BorelSpace B] [Nonempty B]
  (G : GeneralZeroSumGame S A B)

/-- Supremum-norm Shapley Bellman residual at a continuation function `v : BoundedMeasurable S`. -/
noncomputable def shapleyResidual (v : BoundedMeasurable S) : ℝ := ‖G.shapleyOperator v - v‖

/-- Residual nonnegativity. -/
theorem shapleyResidual_nonneg (v : BoundedMeasurable S) : 0 ≤ G.shapleyResidual v :=
  norm_nonneg _

/-- Contraction upper-bounds the Shapley residual by `(1 + γ) ‖v - G.value‖`. -/
theorem shapley_residual_le_value_error (v : BoundedMeasurable S) :
    G.shapleyResidual v ≤ (1 + G.jointModel.discount) * ‖v - G.value‖ := by
  have hcon : ‖G.shapleyOperator v - G.value‖ ≤ G.jointModel.discount * ‖v - G.value‖ := by
    have h := G.shapleyOperator_contracting.toLipschitzWith.dist_le_mul v G.value
    simpa only [G.value_fixed, dist_eq_norm] using h
  calc G.shapleyResidual v
      = ‖(G.shapleyOperator v - G.value) + (G.value - v)‖ := by
        simp only [shapleyResidual, sub_add_sub_cancel]
    _ ≤ ‖G.shapleyOperator v - G.value‖ + ‖G.value - v‖ := norm_add_le _ _
    _ ≤ G.jointModel.discount * ‖v - G.value‖ + ‖v - G.value‖ := by
        rw [norm_sub_rev G.value v]; linarith
    _ = (1 + G.jointModel.discount) * ‖v - G.value‖ := by ring

/-- A posteriori value-error bound from the Shapley residual:
`‖v - G.value‖ ≤ G.shapleyResidual v / (1 - γ)`. -/
theorem value_error_le_shapley_residual (v : BoundedMeasurable S) :
    ‖v - G.value‖ ≤ G.shapleyResidual v / (1 - G.jointModel.discount) := by
  have hγ : 0 < 1 - (G.jointModel.discount : ℝ) := sub_pos.mpr G.jointModel.discount_lt_one
  have hcon : ‖G.shapleyOperator v - G.value‖ ≤ G.jointModel.discount * ‖v - G.value‖ := by
    have h := G.shapleyOperator_contracting.toLipschitzWith.dist_le_mul v G.value
    simpa only [G.value_fixed, dist_eq_norm] using h
  have htri : ‖v - G.value‖ ≤ G.shapleyResidual v + G.jointModel.discount * ‖v - G.value‖ := by
    calc ‖v - G.value‖
        = ‖(v - G.shapleyOperator v) + (G.shapleyOperator v - G.value)‖ := by
          simp only [sub_add_sub_cancel]
      _ ≤ ‖v - G.shapleyOperator v‖ + ‖G.shapleyOperator v - G.value‖ := norm_add_le _ _
      _ = G.shapleyResidual v + ‖G.shapleyOperator v - G.value‖ := by
          rw [norm_sub_rev v (G.shapleyOperator v), shapleyResidual]
      _ ≤ G.shapleyResidual v + G.jointModel.discount * ‖v - G.value‖ := by linarith
  rw [le_div_iff₀ hγ]
  linarith

/-- Existence of a Borel-measurable greedy minimizing Markov kernel at any `v`. -/
theorem exists_minimizing_kernel (v : BoundedMeasurable S) :
    ∃ (κA : Kernel S A) (_ : IsMarkovKernel κA),
      ∀ (s : S) (ν : ProbabilityMeasure B),
        ∫ a, (∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)) ∂κA s ≤
          G.shapleyOperator v s := by
  have : Nonempty (ProbabilityMeasure A) := ⟨probDirac' (Classical.arbitrary A)⟩
  have : PolishSpace (ProbabilityMeasure A) := polishSpace_prob
  let : MeasurableSpace (ProbabilityMeasure A) := borel (ProbabilityMeasure A)
  have : BorelSpace (ProbabilityMeasure A) := ⟨rfl⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure A)
  obtain ⟨fA, hfA_m, hfA_mem⟩ := ParametricOptimization.exists_measurable_minimizer
    (M := fun _ : S ↦ (Set.univ : Set (ProbabilityMeasure A)))
    (F := fun s μ ↦ G.upperValue v s μ)
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (Correspondence.isEffrosMeasurable_const Set.univ)
    (G.measurable_upperValue v) (G.continuous_upperValue v)
  refine ⟨kernelOfProb fA hfA_m, inferInstance, fun s ν ↦ ?_⟩
  have hopt : G.upperValue v s (fA s) = G.shapleyOperator v s := (hfA_mem s).2
  change G.mixedPayoff v s (fA s) ν ≤ G.shapleyOperator v s
  exact (G.mixedPayoff_le_upperValue v s (fA s) ν).trans_eq hopt

/-- Existence of a Borel-measurable greedy maximizing Markov kernel at any `v`. -/
theorem exists_maximizing_kernel (v : BoundedMeasurable S) :
    ∃ (κB : Kernel S B) (_ : IsMarkovKernel κB),
      ∀ (s : S) (μ : ProbabilityMeasure A),
        G.shapleyOperator v s ≤
          ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂κB s := by
  have : Nonempty (ProbabilityMeasure B) := ⟨probDirac' (Classical.arbitrary B)⟩
  have : PolishSpace (ProbabilityMeasure B) := polishSpace_prob
  let : MeasurableSpace (ProbabilityMeasure B) := borel (ProbabilityMeasure B)
  have : BorelSpace (ProbabilityMeasure B) := ⟨rfl⟩
  let := TopologicalSpace.upgradeIsCompletelyMetrizable (ProbabilityMeasure B)
  obtain ⟨fB, hfB_m, hfB_mem⟩ := ParametricOptimization.exists_measurable_maximizer
    (M := fun _ : S ↦ (Set.univ : Set (ProbabilityMeasure B)))
    (F := fun s ν ↦ G.lowerValue v s ν)
    (fun _ ↦ isCompact_univ) (fun _ ↦ Set.univ_nonempty)
    (Correspondence.isEffrosMeasurable_const Set.univ)
    (G.measurable_lowerValue v) (G.continuous_lowerValue v)
  refine ⟨kernelOfProb fB hfB_m, inferInstance, fun s μ ↦ ?_⟩
  have hopt : G.lowerValue v s (fB s) = G.shapleyOperator v s := by
    rw [G.shapleyOperator_eq_sup_inf v s]
    exact (ParametricOptimization.mem_maximizers (fun _ : S ↦ Set.univ)
      (Function.uncurry fun s ν ↦ G.lowerValue v s ν)).mp (hfB_mem s) |>.2
  change G.shapleyOperator v s ≤
    ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂(fB s : Measure B)
  rw [← G.mixedPayoff_eq_swap v s μ (fB s)]
  exact hopt.symm.trans_le (G.lowerValue_le_mixedPayoff v s μ (fB s))

/-- Measurable greedy minimizing Markov kernel extracted at an arbitrary continuation function `v`.
-/
noncomputable def minimizingKernelAt (v : BoundedMeasurable S) : Kernel S A :=
  (G.exists_minimizing_kernel v).choose

instance isMarkovKernel_minimizingKernelAt (v : BoundedMeasurable S) :
    IsMarkovKernel (G.minimizingKernelAt v) :=
  (G.exists_minimizing_kernel v).choose_spec.choose

/-- Measurable greedy maximizing Markov kernel extracted at an arbitrary continuation function `v`.
-/
noncomputable def maximizingKernelAt (v : BoundedMeasurable S) : Kernel S B :=
  (G.exists_maximizing_kernel v).choose

instance isMarkovKernel_maximizingKernelAt (v : BoundedMeasurable S) :
    IsMarkovKernel (G.maximizingKernelAt v) :=
  (G.exists_maximizing_kernel v).choose_spec.choose

/-- One-stage guarantee of `minimizingKernelAt v` against every opposing mixed action `ν`. -/
theorem mixedPayoff_minimizing_kernel_at_le (v : BoundedMeasurable S) (s : S)
    (ν : ProbabilityMeasure B) :
    ∫ a, (∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B))
        ∂G.minimizingKernelAt v s ≤ G.shapleyOperator v s :=
  (G.exists_minimizing_kernel v).choose_spec.choose_spec s ν

/-- One-stage guarantee of `maximizingKernelAt v` against every opposing mixed action `μ`. -/
theorem le_mixedPayoff_maximizing_kernel_at (v : BoundedMeasurable S) (s : S)
    (μ : ProbabilityMeasure A) :
    G.shapleyOperator v s ≤
      ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A))
        ∂G.maximizingKernelAt v s :=
  (G.exists_maximizing_kernel v).choose_spec.choose_spec s μ

section VerificationHelpers

variable {μ₀ : Measure S}

private lemma stage_sum_eq [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (v : BoundedMeasurable S) (n : ℕ) :
    G.jointModel.stageCost π μ₀ n +
      G.jointModel.discount *
        ∫ ω, v (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀ =
      ∫ p : S × (A × B), G.jointModel.actionValue v p.1 p.2
        ∂G.jointModel.jointMarginal π μ₀ n := by
  let M := G.jointModel
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hq_int : Integrable (fun ω : ℕ → S × (A × B) ↦ ∫ s', v s' ∂M.transition (ω n))
      (M.stateActionTrajectoryMeasure π μ₀) :=
    Integrable.of_bound (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
      (Eventually.of_forall fun ω ↦ by
        simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
  rw [M.integral_nextState_trajectoryMeasure π μ₀ v n, ← integral_const_mul]
  dsimp only [GeneralMDP.stageCost]
  rw [← integral_add (M.integrable_stageCost π μ₀ n) (hq_int.const_mul _)]
  unfold GeneralMDP.jointMarginal
  exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ ω n)
    (f := Function.uncurry fun s ab ↦ M.actionValue v s ab)
    (measurable_pi_apply n).aemeasurable hq_meas.aestronglyMeasurable).symm

private lemma succ_laws [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)] (m : ℕ) :
    let M := G.jointModel
    let ρ := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m)
    let kS := M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
      (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
    let μ_hs := ρ ⊗ₘ kS
    M.stateMarginal π μ₀ (m + 1) = μ_hs.map Prod.snd ∧
    M.jointMarginal π μ₀ (m + 1) =
      (μ_hs ⊗ₘ π.continuation m).map (fun x ↦ (x.1.2, x.2)) := by
  let M := G.jointModel
  let ρ := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m)
  let kS := M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
      (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
    (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
  let μ_hs := ρ ⊗ₘ kS
  constructor
  · rw [M.stateMarginal_succ]; ext E hE
    have hcomp : M.jointMarginal π μ₀ m = ρ.map (fun h ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩) := by
      unfold GeneralMDP.jointMarginal; dsimp only [ρ]
      exact (Measure.map_map (μ := M.stateActionTrajectoryMeasure π μ₀)
        (g := fun h : Finset.Iic m → S × (A × B) ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
        (f := frestrictLe m)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
        (measurable_frestrictLe m)).symm
    rw [hcomp, Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply measurable_snd hE,
      Measure.compProd_apply (measurable_snd hE),
      lintegral_map (M.transition.measurable_coe hE)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))]
    rfl
  · rw [M.jointMarginal_succ]; ext E hE
    have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
    rw [Measure.bind_apply hE (Kernel.aemeasurable _), Measure.map_apply hf hE,
      Measure.compProd_apply (hf hE),
      Measure.lintegral_compProd (Kernel.measurable_kernel_prodMk_left (hf hE))]
    refine lintegral_congr fun h ↦ ?_
    rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
      ControlledMarkovProcess.stateActionStateTransition_apply]
    rfl

private lemma rem_tendsto_zero [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (v : BoundedMeasurable S) :
    Tendsto (fun N : ℕ ↦ (G.jointModel.discount : ℝ) ^ N *
      ∫ ω, v (ω N).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀) atTop (𝓝 0) := by
  let M := G.jointModel
  refine squeeze_zero_norm (fun N ↦ ?_)
    (by simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
        M.discount_lt_one_real).mul_const ‖v‖)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
  have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀| ≤ ‖v‖ := by
    calc |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀|
        = |∫ s, v s ∂M.stateMarginal π μ₀ N| := by
          unfold GeneralMDP.stateMarginal
          rw [integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω N).1)
            (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
            v.stronglyMeasurable.aestronglyMeasurable]
      _ ≤ ‖v‖ := v.abs_integral_le_norm _
  exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)

private lemma stage_min_le_of_bound [IsProbabilityMeasure μ₀]
    (κA : Kernel S A) [IsMarkovKernel κA] (τ : HistoryStrategy S A B B)
    (v : BoundedMeasurable S) (ε : ℝ)
    (hmin : ∀ s (ν : ProbabilityMeasure B),
      ∫ a, (∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)) ∂κA s ≤ v s + ε)
    (n : ℕ) :
    let π := jointHistoryPolicy (stationaryHistoryStrategy κA) τ
    let M := G.jointModel
    M.stageCost π μ₀ n +
      M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ + ε := by
  intro π M
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hQ_int : Integrable (Function.uncurry fun s ab ↦ M.actionValue v s ab)
      (M.jointMarginal π μ₀ n) :=
    Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
  have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
      ∫ s, v s ∂M.stateMarginal π μ₀ n := by
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
      (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  rw [G.stage_sum_eq (μ₀ := μ₀) π v n, hmap_v]
  cases n with
  | zero =>
    rw [M.jointMarginal_zero, M.stateMarginal_zero, ControlledMarkovProcess.initialStateActionLaw]
    have hQ0 : Integrable (fun p : S × (A × B) ↦ M.actionValue v p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
      rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
    rw [Measure.integral_compProd hQ0]
    calc ∫ s, (∫ ab, M.actionValue v s ab ∂π.initial s) ∂μ₀
        ≤ ∫ s, (v s + ε) ∂μ₀ :=
          integral_mono hQ0.integral_compProd
            ((v.integrable μ₀).add (integrable_const ε)) fun s ↦ by
            rw [show π.initial s = (κA s).prod (τ.initial s) from Kernel.prod_apply _ _ _]
            dsimp only [Prod.fst, Prod.snd]
            rw [integral_prod (fun ab : A × B ↦ M.actionValue v s ab)
              ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
            exact hmin s ⟨τ.initial s, inferInstance⟩
      _ = ∫ s, v s ∂μ₀ + ε := by rw [integral_add (v.integrable μ₀) (integrable_const ε)]; simp
  | succ m =>
    obtain ⟨hs_eq, hj_eq⟩ := G.succ_laws (μ₀ := μ₀) π m
    let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
      M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
    have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
    have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m) × S) × (A × B) ↦
          M.actionValue v x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) :=
      (integrable_map_measure hq_meas.aestronglyMeasurable hf.aemeasurable).mp (by rwa [← hj_eq])
    have hv_hs : Integrable (fun hs : ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m × S ↦ v hs.2) μ_hs :=
      Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun hs ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
    rw [hj_eq, hs_eq,
      integral_map (f := fun p : S × (A × B) ↦ G.jointModel.actionValue v p.1 p.2)
        hf.aemeasurable hq_meas.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
      Measure.integral_compProd hQ_cp]
    calc ∫ hs, (∫ ab, M.actionValue v hs.2 ab ∂π.continuation m hs) ∂μ_hs
        ≤ ∫ hs, (v hs.2 + ε) ∂μ_hs :=
          integral_mono hQ_cp.integral_compProd (hv_hs.add (integrable_const ε)) fun ⟨h, s⟩ ↦ by
            rw [show π.continuation m (h, s) = (κA s).prod (τ.continuation m (h, s)) from
              Kernel.prod_apply _ _ _]
            dsimp only [Prod.fst, Prod.snd]
            rw [integral_prod (fun ab : A × B ↦ M.actionValue v s ab)
              ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
            exact hmin s ⟨τ.continuation m (h, s), inferInstance⟩
      _ = ∫ hs, v hs.2 ∂μ_hs + ε := by rw [integral_add hv_hs (integrable_const ε)]; simp

private lemma stage_max_ge_of_bound [IsProbabilityMeasure μ₀]
    (σ : HistoryStrategy S A B A) (κB : Kernel S B) [IsMarkovKernel κB]
    (v : BoundedMeasurable S) (ε : ℝ)
    (hmax : ∀ s (μ : ProbabilityMeasure A),
      v s - ε ≤ ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂κB s)
    (n : ℕ) :
    let π := jointHistoryPolicy σ (stationaryHistoryStrategy κB)
    let M := G.jointModel
    ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ - ε ≤
      M.stageCost π μ₀ n +
        M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
  intro π M
  have hm_int : Measurable (fun p : S × (A × B) ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
        (κ := M.transition)).measurable
  have hq_meas : Measurable (Function.uncurry fun s ab ↦ M.actionValue v s ab) :=
    M.measurable_cost.add (hm_int.const_mul _)
  have hQ_int : Integrable (Function.uncurry fun s ab ↦ M.actionValue v s ab)
      (M.jointMarginal π μ₀ n) :=
    Integrable.of_bound hq_meas.aestronglyMeasurable (M.costBound + M.discount * ‖v‖)
      (Eventually.of_forall fun p ↦ by
        simpa only [Real.norm_eq_abs, Function.uncurry] using M.abs_actionValue_le v p.1 p.2)
  have hmap_v : ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
      ∫ s, v s ∂M.stateMarginal π μ₀ n := by
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
      (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  rw [G.stage_sum_eq (μ₀ := μ₀) π v n, hmap_v]
  cases n with
  | zero =>
    rw [M.jointMarginal_zero, M.stateMarginal_zero, ControlledMarkovProcess.initialStateActionLaw]
    have hQ0 : Integrable (fun p : S × (A × B) ↦ M.actionValue v p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
      rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
    rw [Measure.integral_compProd hQ0]
    calc ∫ s, v s ∂μ₀ - ε
        = ∫ s, (v s - ε) ∂μ₀ := by rw [integral_sub (v.integrable μ₀) (integrable_const ε)]; simp
      _ ≤ ∫ s, (∫ ab, M.actionValue v s ab ∂π.initial s) ∂μ₀ :=
          integral_mono ((v.integrable μ₀).sub (integrable_const ε))
            hQ0.integral_compProd fun s ↦ by
            rw [show π.initial s = (σ.initial s).prod (κB s) from Kernel.prod_apply _ _ _]
            dsimp only [Prod.fst, Prod.snd]
            rw [integral_prod_symm (fun ab : A × B ↦ M.actionValue v s ab)
              ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
            exact hmax s ⟨σ.initial s, inferInstance⟩
  | succ m =>
    obtain ⟨hs_eq, hj_eq⟩ := G.succ_laws (μ₀ := μ₀) π m
    let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
      M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
        (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
    have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
        (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
    have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m) × S) × (A × B) ↦
          M.actionValue v x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) :=
      (integrable_map_measure hq_meas.aestronglyMeasurable hf.aemeasurable).mp (by rwa [← hj_eq])
    have hv_hs : Integrable (fun hs : ControlledMarkovProcess.StateActionHistory
          (S := S) (A := A × B) m × S ↦ v hs.2) μ_hs :=
      Integrable.of_bound (v.measurable.comp measurable_snd).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun hs ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
    rw [hj_eq, hs_eq,
      integral_map (f := fun p : S × (A × B) ↦ G.jointModel.actionValue v p.1 p.2)
        hf.aemeasurable hq_meas.aestronglyMeasurable,
      integral_map measurable_snd.aemeasurable v.stronglyMeasurable.aestronglyMeasurable,
      Measure.integral_compProd hQ_cp]
    calc ∫ hs, v hs.2 ∂μ_hs - ε
        = ∫ hs, (v hs.2 - ε) ∂μ_hs := by rw [integral_sub hv_hs (integrable_const ε)]; simp
      _ ≤ ∫ hs, (∫ ab, M.actionValue v hs.2 ab ∂π.continuation m hs) ∂μ_hs :=
          integral_mono (hv_hs.sub (integrable_const ε)) hQ_cp.integral_compProd fun ⟨h, s⟩ ↦ by
            rw [show π.continuation m (h, s) = (σ.continuation m (h, s)).prod (κB s) from
              Kernel.prod_apply _ _ _]
            dsimp only [Prod.fst, Prod.snd]
            rw [integral_prod_symm (fun ab : A × B ↦ M.actionValue v s ab)
              ((G.stagePayoffCont v s).continuous.integrable_of_hasCompactSupport
                (HasCompactSupport.of_compactSpace _))]
            exact hmax s ⟨σ.continuation m (h, s), inferInstance⟩

/-- Approximate discounted upper verification for a stationary minimizing Markov kernel against any
full-history behavioral opponent. -/
theorem history_value_stationary_min_le_add [IsProbabilityMeasure μ₀]
    (κA : Kernel S A) [IsMarkovKernel κA] (τ : HistoryStrategy S A B B)
    (v : BoundedMeasurable S) (ε : ℝ)
    (hmin : ∀ s (ν : ProbabilityMeasure B),
      ∫ a, (∫ b, G.jointModel.actionValue v s (a, b) ∂(ν : Measure B)) ∂κA s ≤ v s + ε) :
    G.historyValue (stationaryHistoryStrategy κA) τ μ₀ ≤
      ∫ s, v s ∂μ₀ + ε / (1 - G.jointModel.discount) := by
  let π := jointHistoryPolicy (stationaryHistoryStrategy κA) τ
  let M := G.jointModel
  have hγ : 0 < 1 - (M.discount : ℝ) := sub_pos.mpr M.discount_lt_one_real
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n ≤
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ +
          ε * ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left
        (G.stage_min_le_of_bound (μ₀ := μ₀) κA τ v ε hmin N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  have hgeom : Tendsto (fun N : ℕ ↦ ε * ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n)
      atTop (𝓝 (ε / (1 - M.discount))) := by
    have hs := (hasSum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).tendsto_sum_nat
    simpa only [div_eq_mul_inv] using hs.const_mul ε
  refine le_of_tendsto_of_tendsto
    (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
    (by simpa only [sub_zero] using
      (tendsto_const_nhds.sub (G.rem_tendsto_zero (μ₀ := μ₀) π v)).add hgeom)
    (Eventually.of_forall fun N ↦ by rw [← h0]; exact htele N)

/-- Approximate discounted lower verification for a stationary maximizing Markov kernel against any
full-history behavioral opponent. -/
theorem sub_le_history_value_stationary_max [IsProbabilityMeasure μ₀]
    (σ : HistoryStrategy S A B A) (κB : Kernel S B) [IsMarkovKernel κB]
    (v : BoundedMeasurable S) (ε : ℝ)
    (hmax : ∀ s (μ : ProbabilityMeasure A),
      v s - ε ≤ ∫ b, (∫ a, G.jointModel.actionValue v s (a, b) ∂(μ : Measure A)) ∂κB s) :
    ∫ s, v s ∂μ₀ - ε / (1 - G.jointModel.discount) ≤
      G.historyValue σ (stationaryHistoryStrategy κB) μ₀ := by
  let π := jointHistoryPolicy σ (stationaryHistoryStrategy κB)
  let M := G.jointModel
  have htele (N : ℕ) :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ -
          ε * ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n ≤
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ₀ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left
        (G.stage_max_ge_of_bound (μ₀ := μ₀) σ κB v ε hmax N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, Finset.sum_range_succ, pow_succ]; linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ = ∫ s, v s ∂μ₀ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ₀]
    unfold GeneralMDP.stateMarginal
    exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
      (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
      v.stronglyMeasurable.aestronglyMeasurable).symm
  have hgeom : Tendsto (fun N : ℕ ↦ ε * ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n)
      atTop (𝓝 (ε / (1 - M.discount))) := by
    have hs := (hasSum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).tendsto_sum_nat
    simpa only [div_eq_mul_inv] using hs.const_mul ε
  refine le_of_tendsto_of_tendsto
    (by simpa only [sub_zero] using
      (tendsto_const_nhds.sub (G.rem_tendsto_zero (μ₀ := μ₀) π v)).sub hgeom)
    (M.summable_discounted_stageCost π μ₀).hasSum.tendsto_sum_nat
    (Eventually.of_forall fun N ↦ by rw [← h0]; exact htele N)

end VerificationHelpers

/-! ### Residual certificates and dynamic exploitability (`17.25`) -/

/-- Upper return certificate for `minimizingKernelAt v` against all full-history behavioral
opponents, with reference expectation `∫ v dμ₀`. -/
theorem history_value_minimizing_kernel_at_le (v : BoundedMeasurable S)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.historyValue (stationaryHistoryStrategy (G.minimizingKernelAt v)) τ μ₀ ≤
      ∫ s, v s ∂μ₀ + G.shapleyResidual v / (1 - G.jointModel.discount) := by
  refine G.history_value_stationary_min_le_add (G.minimizingKernelAt v) τ v
    (G.shapleyResidual v) fun s ν ↦ ?_
  have hstage := G.mixedPayoff_minimizing_kernel_at_le v s ν
  have hres : |G.shapleyOperator v s - v s| ≤ G.shapleyResidual v :=
    (BoundedMeasurable.norm_le_iff (norm_nonneg (G.shapleyOperator v - v))).mp le_rfl s
  linarith [(abs_sub_le_iff.mp hres).1]

/-- Lower return certificate for `maximizingKernelAt v` against all full-history behavioral
opponents, with reference expectation `∫ v dμ₀`. -/
theorem le_history_value_maximizing_kernel_at (v : BoundedMeasurable S)
    (σ : HistoryStrategy S A B A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    ∫ s, v s ∂μ₀ - G.shapleyResidual v / (1 - G.jointModel.discount) ≤
      G.historyValue σ (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ := by
  refine G.sub_le_history_value_stationary_max σ (G.maximizingKernelAt v) v
    (G.shapleyResidual v) fun s μ ↦ ?_
  have hstage := G.le_mixedPayoff_maximizing_kernel_at v s μ
  have hres : |G.shapleyOperator v s - v s| ≤ G.shapleyResidual v :=
    (BoundedMeasurable.norm_le_iff (norm_nonneg (G.shapleyOperator v - v))).mp le_rfl s
  linarith [(abs_sub_le_iff.mp hres).2]

/-- **Full-history saddle-gap bound from the Shapley residual (`17.25`, [shapley1953],
[maitra1996]).** Stationary Markov kernels extracted at any `v : BoundedMeasurable S` achieve a
uniform full-history saddle gap at most `2 * shapleyResidual v / (1 - γ)` against all full-history
behavioral opponents and every initial probability measure `μ₀`. This differs from [shapley1953] by
holding on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, approximate optimal strategies in stochastic games"
  (relation := adapted)]
theorem history_saddle_gap_le_residual (v : BoundedMeasurable S)
    (σ : HistoryStrategy S A B A) (τ : HistoryStrategy S A B B)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.historyValue (stationaryHistoryStrategy (G.minimizingKernelAt v)) τ μ₀ -
      G.historyValue σ (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ ≤
        2 * G.shapleyResidual v / (1 - G.jointModel.discount) := by
  have hu := G.history_value_minimizing_kernel_at_le v τ μ₀
  have hl := G.le_history_value_maximizing_kernel_at v σ μ₀
  linarith [show 2 * G.shapleyResidual v / (1 - (G.jointModel.discount : ℝ)) =
      G.shapleyResidual v / (1 - G.jointModel.discount) +
        G.shapleyResidual v / (1 - G.jointModel.discount) by ring]

/-- The extracted stationary pair's actual expected discounted payoff lies within
`shapleyResidual v / (1 - γ)` of `∫ v dμ₀`. -/
theorem abs_history_value_extracted_sub_integral_le_residual (v : BoundedMeasurable S)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    |G.historyValue (stationaryHistoryStrategy (G.minimizingKernelAt v))
        (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ - ∫ s, v s ∂μ₀| ≤
      G.shapleyResidual v / (1 - G.jointModel.discount) := by
  have hu := G.history_value_minimizing_kernel_at_le v
    (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀
  have hl := G.le_history_value_maximizing_kernel_at v
    (stationaryHistoryStrategy (G.minimizingKernelAt v)) μ₀
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Worst-case deviation regret (exploitability) of the minimizing player's full-history strategy
`σ` at initial distribution `μ₀`. -/
noncomputable def minExploitability (σ : HistoryStrategy S A B A) (μ₀ : Measure S) : ℝ :=
  (⨆ τ : HistoryStrategy S A B B, G.historyValue σ τ μ₀) - ∫ s, G.value s ∂μ₀

/-- Worst-case deviation regret (exploitability) of the maximizing player's full-history strategy
`τ` at initial distribution `μ₀`. -/
noncomputable def maxExploitability (τ : HistoryStrategy S A B B) (μ₀ : Measure S) : ℝ :=
  ∫ s, G.value s ∂μ₀ - ⨅ σ : HistoryStrategy S A B A, G.historyValue σ τ μ₀

/-- Total dynamic exploitability (Nash gap in full-history behavioral strategy space) of `(σ, τ)`
at initial distribution `μ₀`. -/
noncomputable def dynamicExploitability (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) : ℝ :=
  G.minExploitability σ μ₀ + G.maxExploitability τ μ₀

private lemma bddAbove_historyValue (σ : HistoryStrategy S A B A)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    BddAbove (range fun τ : HistoryStrategy S A B B ↦ G.historyValue σ τ μ₀) := by
  refine ⟨G.jointModel.costBound / (1 - G.jointModel.discount), ?_⟩
  rintro _ ⟨τ, rfl⟩
  exact (abs_le.mp (G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ τ) μ₀)).2

private lemma bddBelow_historyValue (τ : HistoryStrategy S A B B)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    BddBelow (range fun σ : HistoryStrategy S A B A ↦ G.historyValue σ τ μ₀) := by
  refine ⟨-(G.jointModel.costBound / (1 - G.jointModel.discount)), ?_⟩
  rintro _ ⟨σ, rfl⟩
  exact (abs_le.mp (G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ τ) μ₀)).1

theorem minExploitability_nonneg (σ : HistoryStrategy S A B A)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] : 0 ≤ G.minExploitability σ μ₀ := by
  have : Nonempty (HistoryStrategy S A B A) := ⟨σ⟩
  have : Nonempty (HistoryStrategy S A B B) :=
    ⟨stationaryHistoryStrategy (G.maximizingKernelAt G.value)⟩
  have hval := (G.zeroSum_stochastic_game_value_exists μ₀).1
  have hle : ∫ s, G.value s ∂μ₀ ≤ ⨆ τ, G.historyValue σ τ μ₀ := by
    rw [← hval]
    refine ciInf_le ⟨-(G.jointModel.costBound / (1 - G.jointModel.discount)), ?_⟩ σ
    rintro _ ⟨σ', rfl⟩
    let τ₀ : HistoryStrategy S A B B := stationaryHistoryStrategy (G.maximizingKernelAt G.value)
    have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ' τ₀) μ₀
    exact (abs_le.mp h1).1.trans (le_ciSup (G.bddAbove_historyValue σ' μ₀) τ₀)
  exact sub_nonneg.mpr hle

theorem maxExploitability_nonneg (τ : HistoryStrategy S A B B)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] : 0 ≤ G.maxExploitability τ μ₀ := by
  have : Nonempty (HistoryStrategy S A B B) := ⟨τ⟩
  have : Nonempty (HistoryStrategy S A B A) :=
    ⟨stationaryHistoryStrategy (G.minimizingKernelAt G.value)⟩
  have hval := (G.zeroSum_stochastic_game_value_exists μ₀).2
  have hle : ⨅ σ, G.historyValue σ τ μ₀ ≤ ∫ s, G.value s ∂μ₀ := by
    rw [← hval]
    refine le_ciSup (f := fun τ' : HistoryStrategy S A B B ↦ ⨅ σ, G.historyValue σ τ' μ₀)
      ⟨G.jointModel.costBound / (1 - G.jointModel.discount), ?_⟩ τ
    rintro _ ⟨τ', rfl⟩
    let σ₀ : HistoryStrategy S A B A := stationaryHistoryStrategy (G.minimizingKernelAt G.value)
    have h1 := G.jointModel.abs_discountedReturn_le (jointHistoryPolicy σ₀ τ') μ₀
    exact (ciInf_le (G.bddBelow_historyValue τ' μ₀) σ₀).trans (abs_le.mp h1).2
  exact sub_nonneg.mpr hle

theorem dynamicExploitability_nonneg (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    0 ≤ G.dynamicExploitability σ τ μ₀ :=
  add_nonneg (G.minExploitability_nonneg σ μ₀) (G.maxExploitability_nonneg τ μ₀)

/-- **Zero dynamic exploitability characterizes full-history Nash equilibria (`17.25`,
[shapley1953], [maitra1996]).** A full-history behavioral profile `(σ, τ)` has zero dynamic
exploitability at `μ₀` if and only if it is a saddle point of `G.historyValue · · μ₀`. This
differs from [shapley1953] by working with full-history behavioral exploitability functionals on
arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, zero-sum stochastic game equilibrium characterization"
  (relation := adapted)]
theorem dynamic_exploitability_eq_zero_iff (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.dynamicExploitability σ τ μ₀ = 0 ↔
      IsSaddlePointOn Set.univ Set.univ (fun s t ↦ G.historyValue s t μ₀) σ τ := by
  have : Nonempty (HistoryStrategy S A B A) := ⟨σ⟩
  have : Nonempty (HistoryStrategy S A B B) := ⟨τ⟩
  have h1 := G.minExploitability_nonneg σ μ₀
  have h2 := G.maxExploitability_nonneg τ μ₀
  constructor
  · intro hz
    have hm0 : G.minExploitability σ μ₀ = 0 := by
      simp only [dynamicExploitability] at hz; linarith
    have hx0 : G.maxExploitability τ μ₀ = 0 := by
      simp only [dynamicExploitability] at hz; linarith
    intro σ' _ τ' _
    have hup : G.historyValue σ τ' μ₀ ≤ ∫ s, G.value s ∂μ₀ := by
      have : ⨆ t, G.historyValue σ t μ₀ = ∫ s, G.value s ∂μ₀ := by
        simp only [minExploitability] at hm0; linarith
      rw [← this]; exact le_ciSup (G.bddAbove_historyValue σ μ₀) τ'
    have hlo : ∫ s, G.value s ∂μ₀ ≤ G.historyValue σ' τ μ₀ := by
      have : ⨅ s, G.historyValue s τ μ₀ = ∫ s, G.value s ∂μ₀ := by
        simp only [maxExploitability] at hx0; linarith
      rw [← this]; exact ciInf_le (G.bddBelow_historyValue τ μ₀) σ'
    exact hup.trans hlo
  · intro hsad
    have hup_le : (⨆ t, G.historyValue σ t μ₀) ≤ G.historyValue σ τ μ₀ :=
      ciSup_le fun t ↦ hsad σ (Set.mem_univ _) t (Set.mem_univ _)
    have hlo_ge : G.historyValue σ τ μ₀ ≤ ⨅ s, G.historyValue s τ μ₀ :=
      le_ciInf fun s ↦ hsad s (Set.mem_univ _) τ (Set.mem_univ _)
    have hsup_ge : ∫ s, G.value s ∂μ₀ ≤ ⨆ t, G.historyValue σ t μ₀ := sub_nonneg.mp h1
    have hinf_le : ⨅ s, G.historyValue s τ μ₀ ≤ ∫ s, G.value s ∂μ₀ := sub_nonneg.mp h2
    simp only [dynamicExploitability, minExploitability, maxExploitability]
    linarith

/-- **Dynamic exploitability bound from the Shapley residual (`17.25`, [shapley1953],
[maitra1996]).** The stationary Markov kernels extracted at any `v : BoundedMeasurable S` have
dynamic exploitability at most `2 * shapleyResidual v / (1 - γ)` at every initial probability
measure `μ₀`. This differs from [shapley1953] by bounding the full-history exploitability
functional on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, residual exploitability bounds for stochastic games"
  (relation := adapted)]
theorem dynamic_exploitability_le_residual (v : BoundedMeasurable S)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    G.dynamicExploitability
      (stationaryHistoryStrategy (G.minimizingKernelAt v))
      (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ ≤
        2 * G.shapleyResidual v / (1 - G.jointModel.discount) := by
  have : Nonempty (HistoryStrategy S A B A) :=
    ⟨stationaryHistoryStrategy (G.minimizingKernelAt v)⟩
  have : Nonempty (HistoryStrategy S A B B) :=
    ⟨stationaryHistoryStrategy (G.maximizingKernelAt v)⟩
  have hup : (⨆ τ, G.historyValue (stationaryHistoryStrategy (G.minimizingKernelAt v)) τ μ₀) ≤
      ∫ s, v s ∂μ₀ + G.shapleyResidual v / (1 - G.jointModel.discount) :=
    ciSup_le fun τ ↦ G.history_value_minimizing_kernel_at_le v τ μ₀
  have hlo : ∫ s, v s ∂μ₀ - G.shapleyResidual v / (1 - G.jointModel.discount) ≤
      ⨅ σ, G.historyValue σ (stationaryHistoryStrategy (G.maximizingKernelAt v)) μ₀ :=
    le_ciInf fun σ ↦ G.le_history_value_maximizing_kernel_at v σ μ₀
  simp only [dynamicExploitability, minExploitability, maxExploitability]
  linarith [show 2 * G.shapleyResidual v / (1 - (G.jointModel.discount : ℝ)) =
      G.shapleyResidual v / (1 - G.jointModel.discount) +
        G.shapleyResidual v / (1 - G.jointModel.discount) by ring]

/-! ### Stochastic game minimax theory (`17.22`) -/

/-- **Full-history saddle equivalence and payoff uniqueness (`17.22`, [shapley1953],
[maitra1996]).** Every full-history saddle point attains the unique equilibrium payoff
`∫ s, G.value s ∂μ₀`, and is characterized by matching the minimax value against all opposing
full-history behavioral strategies. This differs from [shapley1953] by holding on arbitrary
measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Theorem 4.3.2, uniqueness of stochastic game equilibrium payoff"
  (relation := adapted)]
theorem history_saddle_iff_value_bounds (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    IsSaddlePointOn Set.univ Set.univ (fun s t ↦ G.historyValue s t μ₀) σ τ ↔
      (∀ τ' : HistoryStrategy S A B B, G.historyValue σ τ' μ₀ ≤ ∫ s, G.value s ∂μ₀) ∧
      (∀ σ' : HistoryStrategy S A B A, ∫ s, G.value s ∂μ₀ ≤ G.historyValue σ' τ μ₀) := by
  have : Nonempty (HistoryStrategy S A B A) := ⟨σ⟩
  have : Nonempty (HistoryStrategy S A B B) := ⟨τ⟩
  constructor
  · intro hsad
    have hz := (G.dynamic_exploitability_eq_zero_iff σ τ μ₀).mpr hsad
    have h1 := G.minExploitability_nonneg σ μ₀
    have h2 := G.maxExploitability_nonneg τ μ₀
    have hm0 : (⨆ t, G.historyValue σ t μ₀) = ∫ s, G.value s ∂μ₀ := by
      simp only [dynamicExploitability, minExploitability, maxExploitability] at hz h1 h2
      linarith
    have hx0 : (⨅ s, G.historyValue s τ μ₀) = ∫ s, G.value s ∂μ₀ := by
      simp only [dynamicExploitability, minExploitability, maxExploitability] at hz h1 h2
      linarith
    exact ⟨fun τ' ↦ (le_ciSup (G.bddAbove_historyValue σ μ₀) τ').trans_eq hm0,
      fun σ' ↦ hx0.symm.trans_le (ciInf_le (G.bddBelow_historyValue τ μ₀) σ')⟩
  · rintro ⟨hle, hge⟩ σ' _ τ' _
    exact (hle τ').trans (hge σ')

/-- View a subtype-bundled Markov kernel as a stationary full-history strategy. -/
noncomputable def markovSubtypeStrategy {C : Type*} [MeasurableSpace C]
    (k : {κ : Kernel S C // IsMarkovKernel κ}) : HistoryStrategy S A B C :=
  letI : IsMarkovKernel k.1 := k.2
  stationaryHistoryStrategy k.1

/-- **Stationary Markov minimax equals full-history behavioral minimax (`17.22`, [shapley1953],
[maitra1996]).** Restricting either player to Borel-measurable stationary Markov kernels preserves
the exact minimax and maximin game value `∫ s, G.value s ∂μ₀`. This differs from [shapley1953] by
holding on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Theorem 4.3.2, stationary Markov minimax optimality"
  (relation := adapted)]
theorem stationary_minimax_equals_history_minimax (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (⨅ κA : {κ : Kernel S A // IsMarkovKernel κ},
      ⨆ τ : HistoryStrategy S A B B, G.historyValue (markovSubtypeStrategy κA) τ μ₀) =
      ∫ s, G.value s ∂μ₀ ∧
    (⨆ κB : {κ : Kernel S B // IsMarkovKernel κ},
      ⨅ σ : HistoryStrategy S A B A, G.historyValue σ (markovSubtypeStrategy κB) μ₀) =
      ∫ s, G.value s ∂μ₀ := by
  obtain ⟨κA₀, κB₀, hκA₀, hκB₀, h⟩ := G.exists_measurable_stationary_saddle_against_history
  obtain ⟨_, hle, hge⟩ := h μ₀
  let sA₀ : {κ : Kernel S A // IsMarkovKernel κ} := ⟨κA₀, hκA₀⟩
  let sB₀ : {κ : Kernel S B // IsMarkovKernel κ} := ⟨κB₀, hκB₀⟩
  have : Nonempty {κ : Kernel S A // IsMarkovKernel κ} := ⟨sA₀⟩
  have : Nonempty {κ : Kernel S B // IsMarkovKernel κ} := ⟨sB₀⟩
  have : Nonempty (HistoryStrategy S A B A) := ⟨markovSubtypeStrategy sA₀⟩
  have : Nonempty (HistoryStrategy S A B B) := ⟨markovSubtypeStrategy sB₀⟩
  have hval := G.zeroSum_stochastic_game_value_exists μ₀
  have hbd_up : BddAbove (range fun τ : HistoryStrategy S A B B ↦
      ⨅ σ : HistoryStrategy S A B A, G.historyValue σ τ μ₀) :=
    ⟨G.jointModel.costBound / (1 - G.jointModel.discount), by
      rintro _ ⟨τ, rfl⟩
      have h1 := G.jointModel.abs_discountedReturn_le
        (jointHistoryPolicy (markovSubtypeStrategy sA₀) τ) μ₀
      exact (ciInf_le (G.bddBelow_historyValue τ μ₀) (markovSubtypeStrategy sA₀)).trans
        (abs_le.mp h1).2⟩
  have hbd_lo : BddBelow (range fun σ : HistoryStrategy S A B A ↦
      ⨆ τ : HistoryStrategy S A B B, G.historyValue σ τ μ₀) :=
    ⟨-(G.jointModel.costBound / (1 - G.jointModel.discount)), by
      rintro _ ⟨σ, rfl⟩
      have h1 := G.jointModel.abs_discountedReturn_le
        (jointHistoryPolicy σ (markovSubtypeStrategy sB₀)) μ₀
      exact (abs_le.mp h1).1.trans
        (le_ciSup (G.bddAbove_historyValue σ μ₀) (markovSubtypeStrategy sB₀))⟩
  have hge_valA : ∀ k : {κ : Kernel S A // IsMarkovKernel κ},
      ∫ s, G.value s ∂μ₀ ≤ ⨆ τ, G.historyValue (markovSubtypeStrategy k) τ μ₀ := fun k ↦ by
    rw [← hval.1]; exact ciInf_le hbd_lo (markovSubtypeStrategy k)
  have hle_valB : ∀ k : {κ : Kernel S B // IsMarkovKernel κ},
      (⨅ σ, G.historyValue σ (markovSubtypeStrategy k) μ₀) ≤ ∫ s, G.value s ∂μ₀ := fun k ↦ by
    rw [← hval.2]; exact le_ciSup hbd_up (markovSubtypeStrategy k)
  have hb_loA : BddBelow (range fun k : {κ : Kernel S A // IsMarkovKernel κ} ↦
      ⨆ τ, G.historyValue (markovSubtypeStrategy k) τ μ₀) :=
    ⟨∫ s, G.value s ∂μ₀, by rintro _ ⟨k, rfl⟩; exact hge_valA k⟩
  have hb_hiB : BddAbove (range fun k : {κ : Kernel S B // IsMarkovKernel κ} ↦
      ⨅ σ, G.historyValue σ (markovSubtypeStrategy k) μ₀) :=
    ⟨∫ s, G.value s ∂μ₀, by rintro _ ⟨k, rfl⟩; exact hle_valB k⟩
  exact ⟨le_antisymm ((ciInf_le hb_loA sA₀).trans (ciSup_le hle)) (le_ciInf hge_valA),
    le_antisymm (ciSup_le hle_valB) ((le_ciInf hge).trans (le_ciSup hb_hiB sB₀))⟩

/-! ### Finite-horizon undiscounted (`γ = 1`) minimax value existence (`17.22`) -/

/-- Auxiliary game with the same transition kernel and stage cost as `G`, and discount `1/2`,
used to evaluate the undiscounted one-stage operator `c(s, a, b) + ∫ w dP(s, a, b)` via
`G.withHalfDiscount.shapleyOperator ((2 : ℝ) • w)` without duplicating Sion/Berge proofs. -/
noncomputable def withHalfDiscount : GeneralZeroSumGame S A B :=
  ofCompact
    ⟨G.jointModel.transition, G.jointModel.isMarkov_transition⟩
    G.jointModel.cost G.jointModel.measurable_cost G.jointModel.bounded_cost
    G.continuous_cost_right G.setwiseContinuous_transition (1 / 2 : ℝ≥0) (by norm_num)

/-- Undiscounted (`γ = 1`) one-stage Shapley operator on `BoundedMeasurable S`. -/
noncomputable def undiscountedOperator (w : BoundedMeasurable S) : BoundedMeasurable S :=
  G.withHalfDiscount.shapleyOperator ((2 : ℝ) • w)

/-- Backward-induction undiscounted `N`-stage value function `v_N = T_1^[N] 0`. -/
noncomputable def finiteHorizonValue (N : ℕ) : BoundedMeasurable S :=
  G.undiscountedOperator^[N] 0

/-- Exact undiscounted (`γ = 1`) `N`-stage total expected cost under full-history strategies. -/
noncomputable def finiteHorizonValueOf (N : ℕ) (σ : HistoryStrategy S A B A)
    (τ : HistoryStrategy S A B B) (μ₀ : Measure S) : ℝ :=
  ∑ n ∈ Finset.range N, G.jointModel.stageCost (jointHistoryPolicy σ τ) μ₀ n

private lemma withHalfDiscount_actionValue_two_smul (w : BoundedMeasurable S) (s : S)
    (ab : A × B) :
    G.withHalfDiscount.jointModel.actionValue ((2 : ℝ) • w) s ab =
      G.jointModel.cost s ab + ∫ s', w s' ∂G.jointModel.transition (s, ab) := by
  simp only [GeneralMDP.actionValue, withHalfDiscount, ofCompact, GeneralMDP.ofCompactAction,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  change G.jointModel.cost s ab +
    (1 / 2 : ℝ) * ∫ s', 2 * w s' ∂G.jointModel.transition (s, ab) = _
  rw [integral_const_mul]; ring

private lemma finiteHorizon_stage_sum_eq {μ₀ : Measure S} [IsProbabilityMeasure μ₀]
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A × B))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (w : BoundedMeasurable S) (n : ℕ) :
    G.jointModel.stageCost π μ₀ n +
      ∫ ω, w (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀ =
      ∫ p : S × (A × B), G.withHalfDiscount.jointModel.actionValue ((2 : ℝ) • w) p.1 p.2
        ∂G.jointModel.jointMarginal π μ₀ n := by
  have h := G.withHalfDiscount.stage_sum_eq (μ₀ := μ₀) π ((2 : ℝ) • w) n
  have hdisc : (G.withHalfDiscount.jointModel.discount : ℝ) *
      ∫ ω, ((2 : ℝ) • w) (ω (n + 1)).1
        ∂G.withHalfDiscount.jointModel.stateActionTrajectoryMeasure π μ₀ =
      ∫ ω, w (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀ := by
    change (1 / 2 : ℝ) * ∫ ω, 2 * w (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀ =
      ∫ ω, w (ω (n + 1)).1 ∂G.jointModel.stateActionTrajectoryMeasure π μ₀
    rw [integral_const_mul]; ring
  rw [hdisc] at h
  exact h

/-- Build a nonstationary Markov full-history strategy from a sequence of Markov kernels. -/
noncomputable def markovSeqStrategy {C : Type*} [MeasurableSpace C]
    (κ : ℕ → Kernel S C) [∀ n, IsMarkovKernel (κ n)] : HistoryStrategy S A B C where
  initial := κ 0
  continuation n := (κ (n + 1)).comap Prod.snd measurable_snd

/-- **Finite-horizon undiscounted (`γ = 1`) zero-sum stochastic game minimax theorem (`17.22`,
[shapley1953], [maitra1996]).** On an arbitrary measurable state space `S` and compact metric
Borel action spaces `A, B`, for every horizon `N : ℕ` and initial probability measure `μ₀`, the
undiscounted total-cost minimax and maximin values over all full-history behavioral strategies
coincide and equal `∫ s, G.finiteHorizonValue N s ∂μ₀`, attained by Borel-measurable nonstationary
Markov kernels. This differs from [shapley1953] by treating the undiscounted (`γ = 1`)
finite-horizon case on arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite maitra1996 "Chapter 4, finite-horizon undiscounted stochastic game value"
  (relation := adapted)]
theorem finite_horizon_undiscounted_minimax_exists (N : ℕ)
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (⨅ σ : HistoryStrategy S A B A,
      ⨆ τ : HistoryStrategy S A B B, G.finiteHorizonValueOf N σ τ μ₀) =
        ∫ s, G.finiteHorizonValue N s ∂μ₀ ∧
    (⨆ τ : HistoryStrategy S A B B,
      ⨅ σ : HistoryStrategy S A B A, G.finiteHorizonValueOf N σ τ μ₀) =
        ∫ s, G.finiteHorizonValue N s ∂μ₀ := by
  let H := G.withHalfDiscount
  let κA : ℕ → Kernel S A := fun n ↦
    H.minimizingKernelAt ((2 : ℝ) • G.finiteHorizonValue (N - 1 - n))
  let κB : ℕ → Kernel S B := fun n ↦
    H.maximizingKernelAt ((2 : ℝ) • G.finiteHorizonValue (N - 1 - n))
  have : ∀ n, IsMarkovKernel (κA n) := fun n ↦ by dsimp only [κA]; infer_instance
  have : ∀ n, IsMarkovKernel (κB n) := fun n ↦ by dsimp only [κB]; infer_instance
  let σ₀ : HistoryStrategy S A B A := markovSeqStrategy κA
  let τ₀ : HistoryStrategy S A B B := markovSeqStrategy κB
  have : Nonempty (HistoryStrategy S A B A) := ⟨σ₀⟩
  have : Nonempty (HistoryStrategy S A B B) := ⟨τ₀⟩
  have hle_all : ∀ τ : HistoryStrategy S A B B,
      G.finiteHorizonValueOf N σ₀ τ μ₀ ≤ ∫ s, G.finiteHorizonValue N s ∂μ₀ := fun τ ↦ by
    let π := jointHistoryPolicy σ₀ τ
    let M := G.jointModel
    have hstep (n : ℕ) (hn : n < N) :
        M.stageCost π μ₀ n +
          ∫ ω, G.finiteHorizonValue (N - 1 - n) (ω (n + 1)).1
            ∂M.stateActionTrajectoryMeasure π μ₀ ≤
          ∫ ω, G.finiteHorizonValue (N - n) (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
      let w := G.finiteHorizonValue (N - 1 - n)
      let u := G.finiteHorizonValue (N - n)
      have hu_eq : u = H.shapleyOperator ((2 : ℝ) • w) := by
        have hidx : N - n = (N - 1 - n) + 1 := by omega
        change G.undiscountedOperator^[N - n] 0 =
          G.undiscountedOperator (G.undiscountedOperator^[N - 1 - n] 0)
        rw [hidx, Function.iterate_succ_apply']
      have hm_int : Measurable (fun p : S × (A × B) ↦
          ∫ s', ((2 : ℝ) • w) s' ∂H.jointModel.transition p) :=
        ((((2 : ℝ) • w).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
            (κ := H.jointModel.transition)).measurable
      have hq_meas : Measurable (Function.uncurry fun s ab ↦
          H.jointModel.actionValue ((2 : ℝ) • w) s ab) :=
        H.jointModel.measurable_cost.add (hm_int.const_mul _)
      have hQ_int : Integrable (Function.uncurry fun s ab ↦
          H.jointModel.actionValue ((2 : ℝ) • w) s ab) (M.jointMarginal π μ₀ n) :=
        Integrable.of_bound hq_meas.aestronglyMeasurable
          (H.jointModel.costBound + H.jointModel.discount * ‖(2 : ℝ) • w‖)
          (Eventually.of_forall fun p ↦ by
            have h := H.jointModel.abs_actionValue_le ((2 : ℝ) • w) p.1 p.2
            rw [Real.norm_eq_abs]; dsimp only [Function.uncurry]
            have heq : ((2 : ℝ) • (⇑w : S → ℝ)) = ⇑((2 : ℝ) • w) := rfl
            rw [heq]; exact h)
      have hmap_u : ∫ ω, u (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
          ∫ s, u s ∂M.stateMarginal π μ₀ n := by
        unfold GeneralMDP.stateMarginal
        exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
          (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
          u.stronglyMeasurable.aestronglyMeasurable).symm
      rw [G.finiteHorizon_stage_sum_eq (μ₀ := μ₀) π w n, hmap_u]
      cases n with
      | zero =>
        rw [M.jointMarginal_zero, M.stateMarginal_zero,
          ControlledMarkovProcess.initialStateActionLaw]
        have hQ0 : Integrable (fun p : S × (A × B) ↦
            H.jointModel.actionValue ((2 : ℝ) • w) p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
          rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
        rw [Measure.integral_compProd hQ0]
        refine integral_mono hQ0.integral_compProd (u.integrable μ₀) fun s ↦ ?_
        have hker : π.initial s = (κA 0 s).prod (τ.initial s) := by
          dsimp only [π, jointHistoryPolicy, σ₀, markovSeqStrategy]
          exact Kernel.prod_apply _ _ _
        rw [hker]
        dsimp only [Prod.fst, Prod.snd]
        rw [integral_prod (fun ab : A × B ↦ H.jointModel.actionValue ((2 : ℝ) • w) s ab)
          ((H.stagePayoffCont ((2 : ℝ) • w) s).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)), hu_eq]
        exact H.mixedPayoff_minimizing_kernel_at_le ((2 : ℝ) • w) s ⟨τ.initial s, inferInstance⟩
      | succ m =>
        obtain ⟨hs_eq, hj_eq⟩ := G.succ_laws (μ₀ := μ₀) π m
        let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
          M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
            (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
        have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
        have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
              (S := S) (A := A × B) m) × S) × (A × B) ↦
              H.jointModel.actionValue ((2 : ℝ) • w) x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) :=
          (integrable_map_measure hq_meas.aestronglyMeasurable hf.aemeasurable).mp
            (by rwa [← hj_eq])
        have hu_hs : Integrable (fun hs : ControlledMarkovProcess.StateActionHistory
              (S := S) (A := A × B) m × S ↦ u hs.2) μ_hs :=
          Integrable.of_bound (u.measurable.comp measurable_snd).aestronglyMeasurable ‖u‖
            (Eventually.of_forall fun hs ↦ by
              simpa only [Real.norm_eq_abs] using u.abs_apply_le_norm _)
        rw [hj_eq, hs_eq,
          integral_map (f := fun p : S × (A × B) ↦ H.jointModel.actionValue ((2 : ℝ) • w) p.1 p.2)
            hf.aemeasurable hq_meas.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable u.stronglyMeasurable.aestronglyMeasurable,
          Measure.integral_compProd hQ_cp]
        refine integral_mono hQ_cp.integral_compProd hu_hs fun ⟨h, s⟩ ↦ ?_
        have hker : π.continuation m (h, s) = (κA (m + 1) s).prod (τ.continuation m (h, s)) := by
          dsimp only [π, jointHistoryPolicy, σ₀, markovSeqStrategy]
          rw [Kernel.prod_apply]; rfl
        rw [hker]
        dsimp only [Prod.fst, Prod.snd]
        rw [integral_prod (fun ab : A × B ↦ H.jointModel.actionValue ((2 : ℝ) • w) s ab)
          ((H.stagePayoffCont ((2 : ℝ) • w) s).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)), hu_eq]
        exact H.mixedPayoff_minimizing_kernel_at_le ((2 : ℝ) • w) s
          ⟨τ.continuation m (h, s), inferInstance⟩
    have htele (k : ℕ) (hk : k ≤ N) :
        ∑ n ∈ Finset.range k, M.stageCost π μ₀ n +
          ∫ ω, G.finiteHorizonValue (N - k) (ω k).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
          ∫ ω, G.finiteHorizonValue N (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' := hstep k (Nat.lt_of_succ_le hk)
        have hsub : N - (k + 1) = N - 1 - k := by omega
        rw [Finset.sum_range_succ, hsub]
        linarith [ih (Nat.le_of_succ_le hk)]
    have hfinal := htele N le_rfl
    rw [Nat.sub_self] at hfinal
    have hzero : ∫ ω, G.finiteHorizonValue 0 (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ = 0 := by
      simp [finiteHorizonValue]
    have h0 : ∫ ω, G.finiteHorizonValue N (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, G.finiteHorizonValue N s ∂μ₀ := by
      conv_rhs => rw [← M.stateMarginal_zero π μ₀]
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        (G.finiteHorizonValue N).stronglyMeasurable.aestronglyMeasurable).symm
    rw [hzero, add_zero, h0] at hfinal
    exact hfinal
  have hge_all : ∀ σ : HistoryStrategy S A B A,
      ∫ s, G.finiteHorizonValue N s ∂μ₀ ≤ G.finiteHorizonValueOf N σ τ₀ μ₀ := fun σ ↦ by
    let π := jointHistoryPolicy σ τ₀
    let M := G.jointModel
    have hstep (n : ℕ) (hn : n < N) :
        ∫ ω, G.finiteHorizonValue (N - n) (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
          M.stageCost π μ₀ n +
            ∫ ω, G.finiteHorizonValue (N - 1 - n) (ω (n + 1)).1
              ∂M.stateActionTrajectoryMeasure π μ₀ := by
      let w := G.finiteHorizonValue (N - 1 - n)
      let u := G.finiteHorizonValue (N - n)
      have hu_eq : u = H.shapleyOperator ((2 : ℝ) • w) := by
        have hidx : N - n = (N - 1 - n) + 1 := by omega
        change G.undiscountedOperator^[N - n] 0 =
          G.undiscountedOperator (G.undiscountedOperator^[N - 1 - n] 0)
        rw [hidx, Function.iterate_succ_apply']
      have hm_int : Measurable (fun p : S × (A × B) ↦
          ∫ s', ((2 : ℝ) • w) s' ∂H.jointModel.transition p) :=
        ((((2 : ℝ) • w).stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × (A × B)))).integral_kernel_prod_right'
            (κ := H.jointModel.transition)).measurable
      have hq_meas : Measurable (Function.uncurry fun s ab ↦
          H.jointModel.actionValue ((2 : ℝ) • w) s ab) :=
        H.jointModel.measurable_cost.add (hm_int.const_mul _)
      have hQ_int : Integrable (Function.uncurry fun s ab ↦
          H.jointModel.actionValue ((2 : ℝ) • w) s ab) (M.jointMarginal π μ₀ n) :=
        Integrable.of_bound hq_meas.aestronglyMeasurable
          (H.jointModel.costBound + H.jointModel.discount * ‖(2 : ℝ) • w‖)
          (Eventually.of_forall fun p ↦ by
            have h := H.jointModel.abs_actionValue_le ((2 : ℝ) • w) p.1 p.2
            rw [Real.norm_eq_abs]; dsimp only [Function.uncurry]
            have heq : ((2 : ℝ) • (⇑w : S → ℝ)) = ⇑((2 : ℝ) • w) := rfl
            rw [heq]; exact h)
      have hmap_u : ∫ ω, u (ω n).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
          ∫ s, u s ∂M.stateMarginal π μ₀ n := by
        unfold GeneralMDP.stateMarginal
        exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω n).1)
          (measurable_fst.comp (measurable_pi_apply n)).aemeasurable
          u.stronglyMeasurable.aestronglyMeasurable).symm
      rw [G.finiteHorizon_stage_sum_eq (μ₀ := μ₀) π w n, hmap_u]
      cases n with
      | zero =>
        rw [M.jointMarginal_zero, M.stateMarginal_zero,
          ControlledMarkovProcess.initialStateActionLaw]
        have hQ0 : Integrable (fun p : S × (A × B) ↦
            H.jointModel.actionValue ((2 : ℝ) • w) p.1 p.2) (μ₀ ⊗ₘ π.initial) := by
          rwa [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw] at hQ_int
        rw [Measure.integral_compProd hQ0]
        refine integral_mono (u.integrable μ₀) hQ0.integral_compProd fun s ↦ ?_
        have hker : π.initial s = (σ.initial s).prod (κB 0 s) := by
          dsimp only [π, jointHistoryPolicy, τ₀, markovSeqStrategy]
          exact Kernel.prod_apply _ _ _
        rw [hker]
        dsimp only [Prod.fst, Prod.snd]
        rw [integral_prod_symm (fun ab : A × B ↦ H.jointModel.actionValue ((2 : ℝ) • w) s ab)
          ((H.stagePayoffCont ((2 : ℝ) • w) s).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)), hu_eq]
        exact H.le_mixedPayoff_maximizing_kernel_at ((2 : ℝ) • w) s ⟨σ.initial s, inferInstance⟩
      | succ m =>
        obtain ⟨hs_eq, hj_eq⟩ := G.succ_laws (μ₀ := μ₀) π m
        let μ_hs := (M.stateActionTrajectoryMeasure π μ₀).map (frestrictLe m) ⊗ₘ
          M.transition.comap (fun h : ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m ↦ h ⟨m, Finset.mem_Iic.mpr le_rfl⟩)
            (measurable_pi_apply (⟨m, Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic m))
        have hf : Measurable (fun x : (ControlledMarkovProcess.StateActionHistory
            (S := S) (A := A × B) m × S) × (A × B) ↦ (x.1.2, x.2)) := by fun_prop
        have hQ_cp : Integrable (fun x : ((ControlledMarkovProcess.StateActionHistory
              (S := S) (A := A × B) m) × S) × (A × B) ↦
              H.jointModel.actionValue ((2 : ℝ) • w) x.1.2 x.2) (μ_hs ⊗ₘ π.continuation m) :=
          (integrable_map_measure hq_meas.aestronglyMeasurable hf.aemeasurable).mp
            (by rwa [← hj_eq])
        have hu_hs : Integrable (fun hs : ControlledMarkovProcess.StateActionHistory
              (S := S) (A := A × B) m × S ↦ u hs.2) μ_hs :=
          Integrable.of_bound (u.measurable.comp measurable_snd).aestronglyMeasurable ‖u‖
            (Eventually.of_forall fun hs ↦ by
              simpa only [Real.norm_eq_abs] using u.abs_apply_le_norm _)
        rw [hj_eq, hs_eq,
          integral_map (f := fun p : S × (A × B) ↦ H.jointModel.actionValue ((2 : ℝ) • w) p.1 p.2)
            hf.aemeasurable hq_meas.aestronglyMeasurable,
          integral_map measurable_snd.aemeasurable u.stronglyMeasurable.aestronglyMeasurable,
          Measure.integral_compProd hQ_cp]
        refine integral_mono hu_hs hQ_cp.integral_compProd fun ⟨h, s⟩ ↦ ?_
        have hker : π.continuation m (h, s) = (σ.continuation m (h, s)).prod (κB (m + 1) s) := by
          dsimp only [π, jointHistoryPolicy, τ₀, markovSeqStrategy]
          rw [Kernel.prod_apply]; rfl
        rw [hker]
        dsimp only [Prod.fst, Prod.snd]
        rw [integral_prod_symm (fun ab : A × B ↦ H.jointModel.actionValue ((2 : ℝ) • w) s ab)
          ((H.stagePayoffCont ((2 : ℝ) • w) s).continuous.integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)), hu_eq]
        exact H.le_mixedPayoff_maximizing_kernel_at ((2 : ℝ) • w) s
          ⟨σ.continuation m (h, s), inferInstance⟩
    have htele (k : ℕ) (hk : k ≤ N) :
        ∫ ω, G.finiteHorizonValue N (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ ≤
          ∑ n ∈ Finset.range k, M.stageCost π μ₀ n +
            ∫ ω, G.finiteHorizonValue (N - k) (ω k).1 ∂M.stateActionTrajectoryMeasure π μ₀ := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' := hstep k (Nat.lt_of_succ_le hk)
        have hsub : N - (k + 1) = N - 1 - k := by omega
        rw [Finset.sum_range_succ, hsub]
        linarith [ih (Nat.le_of_succ_le hk)]
    have hfinal := htele N le_rfl
    rw [Nat.sub_self] at hfinal
    have hzero : ∫ ω, G.finiteHorizonValue 0 (ω N).1 ∂M.stateActionTrajectoryMeasure π μ₀ = 0 := by
      simp [finiteHorizonValue]
    have h0 : ∫ ω, G.finiteHorizonValue N (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ₀ =
        ∫ s, G.finiteHorizonValue N s ∂μ₀ := by
      conv_rhs => rw [← M.stateMarginal_zero π μ₀]
      unfold GeneralMDP.stateMarginal
      exact (integral_map (φ := fun ω : ℕ → S × (A × B) ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        (G.finiteHorizonValue N).stronglyMeasurable.aestronglyMeasurable).symm
    rw [hzero, add_zero, h0] at hfinal
    exact hfinal
  have hbd : ∀ σ τ, |G.finiteHorizonValueOf N σ τ μ₀| ≤ (N : ℝ) * G.jointModel.costBound := by
    intro σ τ
    calc |∑ n ∈ Finset.range N, G.jointModel.stageCost (jointHistoryPolicy σ τ) μ₀ n|
        ≤ ∑ n ∈ Finset.range N, |G.jointModel.stageCost (jointHistoryPolicy σ τ) μ₀ n| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _ ∈ Finset.range N, G.jointModel.costBound :=
          Finset.sum_le_sum fun n _ ↦ G.jointModel.abs_stageCost_le _ _ _
      _ = (N : ℝ) * G.jointModel.costBound := by simp
  have hbdd_hi : ∀ σ, BddAbove (range fun τ ↦ G.finiteHorizonValueOf N σ τ μ₀) := fun σ ↦
    ⟨(N : ℝ) * G.jointModel.costBound, by rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (hbd σ τ)).2⟩
  have hbdd_lo : ∀ τ, BddBelow (range fun σ ↦ G.finiteHorizonValueOf N σ τ μ₀) := fun τ ↦
    ⟨-((N : ℝ) * G.jointModel.costBound), by rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (hbd σ τ)).1⟩
  have hweak :
      (⨆ τ, ⨅ σ, G.finiteHorizonValueOf N σ τ μ₀) ≤
      (⨅ σ, ⨆ τ, G.finiteHorizonValueOf N σ τ μ₀) :=
    ciSup_le fun τ ↦ le_ciInf fun σ ↦
      (ciInf_le (hbdd_lo τ) σ).trans (le_ciSup (hbdd_hi σ) τ)
  have hup_le : (⨅ σ, ⨆ τ, G.finiteHorizonValueOf N σ τ μ₀) ≤ ∫ s, G.finiteHorizonValue N s ∂μ₀ :=
    (ciInf_le ⟨-((N : ℝ) * G.jointModel.costBound), by
      rintro _ ⟨σ, rfl⟩
      exact (abs_le.mp (hbd σ τ₀)).1.trans (le_ciSup (hbdd_hi σ) τ₀)⟩ σ₀).trans (ciSup_le hle_all)
  have hlo_ge : ∫ s, G.finiteHorizonValue N s ∂μ₀ ≤ (⨆ τ, ⨅ σ, G.finiteHorizonValueOf N σ τ μ₀) :=
    (le_ciInf hge_all).trans (le_ciSup ⟨(N : ℝ) * G.jointModel.costBound, by
      rintro _ ⟨τ, rfl⟩
      exact (ciInf_le (hbdd_lo τ) σ₀).trans (abs_le.mp (hbd σ₀ τ)).2⟩ τ₀)
  exact ⟨le_antisymm hup_le (hlo_ge.trans hweak), le_antisymm (hweak.trans hup_le) hlo_ge⟩

end OptimizationDynamics.GeneralZeroSumGame
