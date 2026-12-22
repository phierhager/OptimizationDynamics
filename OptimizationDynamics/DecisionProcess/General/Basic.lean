/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.StateActionProcess
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
public import OptimizationDynamics.DecisionProcess.General.BoundedMeasurable
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Graph
import OptimizationDynamics.Meta.Provenance

/-!
# General measurable-state discounted Markov decision processes

This module defines the general discounted MDP interface `GeneralMDP` on a measurable state space
`S` and a topological measurable action space `A`, with state-dependent nonempty compact
Effros-measurable admissible action sets `admissible s`, bounded jointly measurable stage cost
`cost`, controlled Markov kernel `transition`, and strict discount `discount ∈ [0, 1)`.

For every admissible full-history randomized policy `π : StateActionPolicy` and every initial
probability measure `μ : Measure S`, the Ionescu–Tulcea trajectory law
`M.stateActionTrajectoryMeasure π μ` defines the summable expected discounted return
`M.discountedReturn π μ`. We prove:

* absolute summability and equality with the pathwise expected discounted return
  (`discountedReturn_eq_integral_tsum`);
* the exact marginal recursion `stateMarginal (n + 1) = M.transition ∘ₘ jointMarginal n`;
* almost-everywhere admissibility along the full-history trajectory;
* Bellman verification inequalities bounding `M.discountedReturn π μ` from below or above for
  arbitrary bounded measurable candidate value functions and arbitrary full-history randomized
  policies.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset Preorder
open scoped ENNReal NNReal

namespace OptimizationDynamics

variable (S A : Type*) [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]

/-- A general discounted Markov decision process in cost form with state-dependent nonempty
compact Effros-measurable admissible action correspondence, bounded jointly measurable stage cost,
and strict discount `discount ∈ [0, 1)`. -/
structure GeneralMDP extends ControlledMarkovProcess S A where
  /-- State-dependent admissible action set `Γ(s)`. -/
  admissible : S → Set A
  /-- Every state has at least one admissible action. -/
  nonempty_admissible : ∀ s, (admissible s).Nonempty
  /-- Every admissible action fiber is compact. -/
  isCompact_admissible : ∀ s, IsCompact (admissible s)
  /-- The admissible action correspondence is Effros measurable. -/
  isEffrosMeasurable_admissible : Correspondence.IsEffrosMeasurable admissible
  /-- One-step cost function `c(s, a)`. -/
  cost : S → A → ℝ
  /-- Joint measurability of the cost in `(s, a)`. -/
  measurable_cost : Measurable (Function.uncurry cost)
  /-- Uniform boundedness of the cost function. -/
  bounded_cost : ∃ C : ℝ, ∀ s a, |cost s a| ≤ C
  /-- Discount factor `γ`. -/
  discount : NNReal
  /-- Strict discounting `γ < 1`. -/
  discount_lt_one : discount < 1

namespace GeneralMDP

variable {S A} (M : GeneralMDP S A)

/-- Construct a `GeneralMDP` with a fixed compact nonempty action space (`admissible s = univ`). -/
def ofCompactAction [CompactSpace A] [Nonempty A]
    (P : ControlledMarkovProcess S A) (cost : S → A → ℝ)
    (hm : Measurable (Function.uncurry cost)) (hb : ∃ C : ℝ, ∀ s a, |cost s a| ≤ C)
    (discount : NNReal) (hγ : discount < 1) : GeneralMDP S A where
  toControlledMarkovProcess := P
  admissible _ := Set.univ
  nonempty_admissible _ := Set.univ_nonempty
  isCompact_admissible _ := isCompact_univ
  isEffrosMeasurable_admissible := Correspondence.isEffrosMeasurable_const Set.univ
  cost := cost
  measurable_cost := hm
  bounded_cost := hb
  discount := discount
  discount_lt_one := hγ

/-- Nonnegative uniform cost bound extracted from `M.bounded_cost`. -/
noncomputable def costBound : ℝ := max M.bounded_cost.choose 0

theorem costBound_nonneg : 0 ≤ M.costBound := le_max_right _ _

theorem abs_cost_le_costBound (s : S) (a : A) : |M.cost s a| ≤ M.costBound :=
  (M.bounded_cost.choose_spec s a).trans (le_max_left _ _)

theorem discount_nonneg : 0 ≤ (M.discount : ℝ) := M.discount.coe_nonneg

theorem discount_lt_one_real : (M.discount : ℝ) < 1 := M.discount_lt_one

theorem one_sub_discount_pos : 0 < 1 - (M.discount : ℝ) := sub_pos.mpr M.discount_lt_one_real

/-- A stationary randomized policy kernel is admissible if it concentrates unit mass on
`M.admissible s` for every state `s`. -/
def IsAdmissibleStationary (κ : Kernel S A) : Prop :=
  ∀ s, κ s (M.admissible s) = 1

/-- A full-history randomized policy is admissible if every initial and continuation action kernel
concentrates unit mass on the current state's admissible set `M.admissible s`. -/
def IsAdmissiblePolicy (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A)) :
    Prop :=
  (∀ s, π.initial s (M.admissible s) = 1) ∧
    ∀ n h s, π.continuation n (h, s) (M.admissible s) = 1

/-- Embed a stationary randomized kernel into the full-history policy API. -/
noncomputable def stationaryPolicy (κ : Kernel S A) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := A) where
  initial := κ
  continuation _ := κ.comap Prod.snd measurable_snd

instance (κ : Kernel S A) [IsMarkovKernel κ] : IsMarkovKernel (stationaryPolicy κ).initial := by
  change IsMarkovKernel κ
  infer_instance

instance (κ : Kernel S A) [IsMarkovKernel κ] (n : ℕ) :
    IsMarkovKernel ((stationaryPolicy κ).continuation n) := by
  change IsMarkovKernel (κ.comap Prod.snd measurable_snd)
  infer_instance

theorem isAdmissiblePolicy_stationaryPolicy_iff (κ : Kernel S A) :
    M.IsAdmissiblePolicy (stationaryPolicy κ) ↔ M.IsAdmissibleStationary κ := by
  constructor
  · exact And.left
  · intro h
    refine ⟨h, fun n h' s ↦ ?_⟩
    simpa [stationaryPolicy, Kernel.comap_apply] using h s

/-- Embed a measurable deterministic stationary policy `f : S → A` into the full-history API. -/
noncomputable def deterministicPolicy (f : S → A) (hf : Measurable f) :
    ControlledMarkovProcess.StateActionPolicy (S := S) (A := A) :=
  stationaryPolicy (Kernel.deterministic f hf)

instance (f : S → A) (hf : Measurable f) :
    IsMarkovKernel (deterministicPolicy f hf).initial := by
  unfold deterministicPolicy
  infer_instance

instance (f : S → A) (hf : Measurable f) (n : ℕ) :
    IsMarkovKernel ((deterministicPolicy f hf).continuation n) := by
  unfold deterministicPolicy
  infer_instance

theorem isAdmissiblePolicy_deterministicPolicy [T2Space A] [OpensMeasurableSpace A]
    {f : S → A} (hf : Measurable f) (hmem : ∀ s, f s ∈ M.admissible s) :
    M.IsAdmissiblePolicy (deterministicPolicy f hf) := by
  rw [deterministicPolicy, M.isAdmissiblePolicy_stationaryPolicy_iff]
  intro s
  rw [Kernel.deterministic_apply,
    Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet]
  exact Set.indicator_of_mem (hmem s) 1

section Trajectory

variable (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
  [∀ n, IsMarkovKernel (π.continuation n)] (μ : Measure S)

/-- The time-`n` state-action marginal law under the Ionescu–Tulcea trajectory measure. -/
noncomputable def jointMarginal (n : ℕ) : Measure (S × A) :=
  (M.stateActionTrajectoryMeasure π μ).map (fun ω ↦ ω n)

/-- The time-`n` state marginal law under the Ionescu–Tulcea trajectory measure. -/
noncomputable def stateMarginal (n : ℕ) : Measure S :=
  (M.stateActionTrajectoryMeasure π μ).map (fun ω ↦ (ω n).1)

/-- Expected stage-`n` cost under the Ionescu–Tulcea trajectory measure. -/
noncomputable def stageCost (n : ℕ) : ℝ :=
  ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ

/-- Infinite-horizon expected discounted cost defined from the full-history Ionescu–Tulcea
trajectory measure. -/
noncomputable def discountedReturn : ℝ :=
  ∑' n : ℕ, (M.discount : ℝ) ^ n * M.stageCost π μ n

/-- Discounted return starting from a deterministic initial state `s`. -/
noncomputable def discountedReturnAt (s : S) : ℝ :=
  M.discountedReturn π (Measure.dirac s)

instance [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (M.jointMarginal π μ n) :=
  ⟨by rw [jointMarginal, Measure.map_apply (measurable_pi_apply n) MeasurableSet.univ]; simp⟩

instance [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (M.stateMarginal π μ n) :=
  ⟨by
    rw [stateMarginal,
      Measure.map_apply (f := fun ω : ℕ → S × A ↦ (ω n).1)
        (measurable_fst.comp (measurable_pi_apply n)) MeasurableSet.univ]
    simp⟩

theorem jointMarginal_zero :
    M.jointMarginal π μ 0 = ControlledMarkovProcess.initialStateActionLaw π μ :=
  M.stateActionTrajectoryMeasure_map_zero π μ

theorem stateMarginal_zero [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] :
    M.stateMarginal π μ 0 = μ := by
  ext B hB
  rw [stateMarginal, Measure.map_apply (f := fun ω : ℕ → S × A ↦ (ω 0).1)
    (measurable_fst.comp (measurable_pi_apply 0)) hB]
  have hcomp : (fun ω : ℕ → S × A ↦ (ω 0).1) ⁻¹' B =
      (fun ω ↦ ω 0) ⁻¹' (B ×ˢ Set.univ) := by
    ext ω; simp
  rw [hcomp, ← Measure.map_apply (f := fun ω : ℕ → S × A ↦ ω 0)
      (measurable_pi_apply 0) (hB.prod MeasurableSet.univ),
    M.stateActionTrajectoryMeasure_map_zero π μ,
    ControlledMarkovProcess.initialStateActionLaw_apply_prod_univ π μ hB]

theorem jointMarginal_succ [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    M.jointMarginal π μ (n + 1) =
      (M.stateActionTransition π n) ∘ₘ
        ((M.stateActionTrajectoryMeasure π μ).map (frestrictLe n)) := by
  have hpair := Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ ↦ S × A)
    (μ₀ := ControlledMarkovProcess.initialStateActionLaw π μ)
    (κ := M.stateActionTransition π) (a := n)
  have hfst :
      ((M.stateActionTrajectoryMeasure π μ).map (fun x ↦ (frestrictLe n x, x (n + 1)))).map
        Prod.snd = M.jointMarginal π μ (n + 1) := by
    rw [Measure.map_map (g := Prod.snd)
      (f := fun x : ℕ → S × A ↦ (frestrictLe n x, x (n + 1)))
      measurable_snd ((measurable_frestrictLe n).prodMk (measurable_pi_apply (n + 1)))]
    rfl
  rw [← hfst]
  have hpair' : (M.stateActionTrajectoryMeasure π μ).map (frestrictLe n) ⊗ₘ
        M.stateActionTransition π n =
      (M.stateActionTrajectoryMeasure π μ).map (fun x ↦ (frestrictLe n x, x (n + 1))) := hpair
  rw [← hpair', Measure.compProd_eq_comp_prod, Measure.map_comp _ _ measurable_snd]
  congr 1
  ext h B hB
  rw [Kernel.map_apply _ measurable_snd, Measure.map_apply measurable_snd hB,
    show Prod.snd ⁻¹' B = Set.univ ×ˢ B by ext p; simp,
    Kernel.prod_apply' _ _ _ (MeasurableSet.univ.prod hB)]
  simp [Kernel.id_apply]

theorem stateMarginal_succ [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    M.stateMarginal π μ (n + 1) = M.transition ∘ₘ M.jointMarginal π μ n := by
  ext B hB
  have hfst : M.stateMarginal π μ (n + 1) B =
      (M.jointMarginal π μ (n + 1)) (Prod.fst ⁻¹' B) := by
    rw [stateMarginal, jointMarginal,
      Measure.map_apply (f := fun ω : ℕ → S × A ↦ (ω (n + 1)).1)
        (measurable_fst.comp (measurable_pi_apply (n + 1))) hB,
      Measure.map_apply (f := fun ω : ℕ → S × A ↦ ω (n + 1))
        (measurable_pi_apply (n + 1)) (measurable_fst hB)]
    rfl
  rw [hfst, M.jointMarginal_succ π μ n,
    Measure.bind_apply (measurable_fst hB) (M.stateActionTransition π n).aemeasurable,
    Measure.bind_apply hB M.transition.aemeasurable]
  have hpre : ∀ h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n,
      M.stateActionTransition π n h (Prod.fst ⁻¹' B) =
        M.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) B :=
    fun h ↦ M.stateActionTransition_preimage_fst π n h hB
  simp_rw [hpre]
  rw [lintegral_map
      (f := fun h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n ↦
        M.transition (h ⟨n, mem_Iic.mpr le_rfl⟩) B)
      (g := frestrictLe (π := fun _ : ℕ ↦ S × A) n)
      ((M.transition.measurable_coe hB).comp (measurable_pi_apply _))
      (measurable_frestrictLe n),
    jointMarginal,
    lintegral_map (f := fun p : S × A ↦ M.transition p B) (g := fun ω : ℕ → S × A ↦ ω n)
      (M.transition.measurable_coe hB) (measurable_pi_apply n)]
  rfl

theorem stateMarginal_eq_fst (n : ℕ) :
    M.stateMarginal π μ n = (M.jointMarginal π μ n).fst := by
  rw [Measure.fst, jointMarginal,
    Measure.map_map (g := Prod.fst) (f := fun ω : ℕ → S × A ↦ ω n)
      measurable_fst (measurable_pi_apply n)]
  rfl

theorem jointMarginal_stationary_eq_compProd (κ : Kernel S A) [IsMarkovKernel κ]
    [IsProbabilityMeasure μ] (n : ℕ) :
    M.jointMarginal (stationaryPolicy κ) μ n =
      M.stateMarginal (stationaryPolicy κ) μ n ⊗ₘ κ := by
  cases n with
  | zero =>
    rw [M.jointMarginal_zero, M.stateMarginal_zero,
      ControlledMarkovProcess.initialStateActionLaw]
    rfl
  | succ n =>
    rw [M.jointMarginal_succ, M.stateMarginal_succ]
    ext E hE
    rw [Measure.bind_apply hE (M.stateActionTransition (stationaryPolicy κ) n).aemeasurable,
      Measure.compProd_apply hE]
    have hRHS :
        ∫⁻ s, κ s (Prod.mk s ⁻¹' E)
            ∂(M.transition ∘ₘ M.jointMarginal (stationaryPolicy κ) μ n) =
          ∫⁻ p, ∫⁻ s, κ s (Prod.mk s ⁻¹' E) ∂M.transition p
            ∂M.jointMarginal (stationaryPolicy κ) μ n :=
      Measure.lintegral_bind M.transition.aemeasurable
        (Kernel.measurable_kernel_prodMk_left hE).aemeasurable
    have hmeas_g : Measurable (fun p : S × A ↦ ∫⁻ s, κ s (Prod.mk s ⁻¹' E) ∂M.transition p) :=
      ((Kernel.measurable_kernel_prodMk_left hE).comp measurable_snd).lintegral_kernel_prod_right'
        (κ := M.transition)
    have hL :
        ∫⁻ h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n,
            M.stateActionTransition (stationaryPolicy κ) n h E
              ∂(M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ).map (frestrictLe n) =
          ∫⁻ ω, M.stateActionTransition (stationaryPolicy κ) n (frestrictLe n ω) E
            ∂M.stateActionTrajectoryMeasure (stationaryPolicy κ) μ :=
      lintegral_map
        ((M.stateActionTransition (stationaryPolicy κ) n).measurable_coe hE)
        (measurable_frestrictLe n)
    rw [hRHS, jointMarginal,
      lintegral_map (f := fun p : S × A ↦ ∫⁻ s, κ s (Prod.mk s ⁻¹' E) ∂M.transition p)
        (g := fun ω : ℕ → S × A ↦ ω n) hmeas_g (measurable_pi_apply n),
      hL]
    refine lintegral_congr fun ω ↦ ?_
    rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hE,
      M.stateActionStateTransition_apply]
    rfl

theorem stateMarginal_stationary_succ (κ : Kernel S A) [IsMarkovKernel κ]
    [IsProbabilityMeasure μ] (n : ℕ) :
    M.stateMarginal (stationaryPolicy κ) μ (n + 1) =
      M.policyTransition κ ∘ₘ M.stateMarginal (stationaryPolicy κ) μ n := by
  rw [M.stateMarginal_succ, M.jointMarginal_stationary_eq_compProd]
  ext B hB
  rw [Measure.bind_apply hB M.transition.aemeasurable,
    Measure.bind_apply hB (M.policyTransition κ).aemeasurable,
    Measure.lintegral_compProd (M.transition.measurable_coe hB)]
  refine lintegral_congr fun s ↦ ?_
  exact (M.policyTransition_apply κ s hB).symm

theorem integrable_stageCost [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2)
      (M.stateActionTrajectoryMeasure π μ) :=
  Integrable.of_bound
    (M.measurable_cost.comp (measurable_pi_apply n)).aestronglyMeasurable M.costBound
    (Eventually.of_forall fun ω ↦ by
      simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)

theorem abs_stageCost_le [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (n : ℕ) :
    |M.stageCost π μ n| ≤ M.costBound := by
  calc
    |M.stageCost π μ n| =
        ‖∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ‖ :=
      (Real.norm_eq_abs _).symm
    _ ≤ ∫ ω, ‖M.cost (ω n).1 (ω n).2‖ ∂M.stateActionTrajectoryMeasure π μ :=
      norm_integral_le_integral_norm _
    _ ≤ ∫ _ω, M.costBound ∂M.stateActionTrajectoryMeasure π μ :=
      integral_mono (M.integrable_stageCost π μ n).norm (integrable_const _) fun ω ↦ by
        simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2
    _ = M.costBound := by simp

theorem stageCost_eq_integral_jointMarginal (n : ℕ) :
    M.stageCost π μ n = ∫ p, M.cost p.1 p.2 ∂M.jointMarginal π μ n := by
  rw [stageCost, jointMarginal,
    integral_map (measurable_pi_apply n).aemeasurable M.measurable_cost.aestronglyMeasurable]

theorem summable_discounted_stageCost [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] :
    Summable (fun n : ℕ ↦ (M.discount : ℝ) ^ n * M.stageCost π μ n) := by
  refine Summable.of_norm_bounded
    ((summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right M.costBound)
    fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg n)]
  exact mul_le_mul_of_nonneg_left (M.abs_stageCost_le π μ n) (pow_nonneg M.discount_nonneg n)

theorem abs_discountedReturn_le [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] :
    |M.discountedReturn π μ| ≤ M.costBound / (1 - (M.discount : ℝ)) := by
  have hgeom := (summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right
    M.costBound
  calc
    |M.discountedReturn π μ| ≤
        ∑' n : ℕ, ‖(M.discount : ℝ) ^ n * M.stageCost π μ n‖ :=
      norm_tsum_le_tsum_norm (M.summable_discounted_stageCost π μ).norm
    _ ≤ ∑' n : ℕ, (M.discount : ℝ) ^ n * M.costBound := by
      refine Summable.tsum_le_tsum (fun n ↦ ?_) (M.summable_discounted_stageCost π μ).norm hgeom
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg n)]
      exact mul_le_mul_of_nonneg_left (M.abs_stageCost_le π μ n) (pow_nonneg M.discount_nonneg n)
    _ = M.costBound / (1 - (M.discount : ℝ)) := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real]
      ring

/-- **Pathwise discounted return identity.** The series of discounted expected stage costs equals
the expectation of the pathwise discounted cost series under the Ionescu–Tulcea trajectory law. -/
@[main_result, folklore]
theorem discountedReturn_eq_integral_tsum [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] :
    M.discountedReturn π μ =
      ∫ ω, (∑' n : ℕ, (M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2)
        ∂M.stateActionTrajectoryMeasure π μ := by
  have hint (n : ℕ) :
      Integrable (fun ω : ℕ → S × A ↦ (M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2)
        (M.stateActionTrajectoryMeasure π μ) :=
    (M.integrable_stageCost π μ n).const_mul _
  have hsum :
      Summable (fun n : ℕ ↦
        ∫ ω, ‖(M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2‖
          ∂M.stateActionTrajectoryMeasure π μ) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)
      (fun n ↦ ?_)
      ((summable_geometric_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_right
        M.costBound)
    calc
      ∫ ω, ‖(M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2‖
          ∂M.stateActionTrajectoryMeasure π μ
          ≤ ∫ _ω, (M.discount : ℝ) ^ n * M.costBound
              ∂M.stateActionTrajectoryMeasure π μ :=
        integral_mono (hint n).norm (integrable_const _) fun ω ↦ by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg n)]
          exact mul_le_mul_of_nonneg_left (M.abs_cost_le_costBound (ω n).1 (ω n).2)
            (pow_nonneg M.discount_nonneg n)
      _ = (M.discount : ℝ) ^ n * M.costBound := by simp
  rw [discountedReturn, integral_tsum (fun n ↦ (hint n).aestronglyMeasurable)
    (by
      have hne : ∑' n : ℕ, ∫⁻ ω, ‖(M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2‖ₑ
            ∂M.stateActionTrajectoryMeasure π μ ≠ ∞ := by
        have heq (n : ℕ) :
            ∫⁻ ω, ‖(M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2‖ₑ
              ∂M.stateActionTrajectoryMeasure π μ =
              ENNReal.ofReal (∫ ω, ‖(M.discount : ℝ) ^ n * M.cost (ω n).1 (ω n).2‖
                ∂M.stateActionTrajectoryMeasure π μ) :=
          (ofReal_integral_norm_eq_lintegral_enorm (hint n)).symm
        simp_rw [heq]
        rw [← ENNReal.ofReal_tsum_of_nonneg
          (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) hsum]
        exact ENNReal.ofReal_ne_top
      exact hne)]
  refine tsum_congr fun n ↦ ?_
  rw [integral_const_mul]
  rfl

/-- Integrate a Bochner-integrable function against `κ ∘ₘ μ`. -/
theorem integral_bind_kernel {α β E : Type*} [MeasurableSpace α] [MeasurableSpace β]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (κ : Kernel α β) (μ : Measure α)
    {f : β → E} (hf : Integrable f (κ ∘ₘ μ)) :
    ∫ y, f y ∂(κ ∘ₘ μ) = ∫ x, ∫ y, f y ∂κ x ∂μ := by
  have heq : κ ∘ₘ μ = (κ ∘ₖ Kernel.const Unit μ) () := by
    rw [Kernel.comp_apply, Kernel.const_apply]
  rw [heq] at hf ⊢
  exact Kernel.integral_comp hf

/-- One-step tower identity for bounded measurable state functions along the Ionescu–Tulcea
trajectory measure. -/
theorem integral_nextState_trajectoryMeasure [IsMarkovKernel π.initial] [IsProbabilityMeasure μ]
    (v : BoundedMeasurable S) (n : ℕ) :
    ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ =
      ∫ ω, (∫ s', v s' ∂M.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  calc
    ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ
        = ∫ s', v s' ∂M.stateMarginal π μ (n + 1) := by
      rw [stateMarginal,
        integral_map (φ := fun ω : ℕ → S × A ↦ (ω (n + 1)).1)
          (measurable_fst.comp (measurable_pi_apply (n + 1))).aemeasurable
          v.stronglyMeasurable.aestronglyMeasurable]
    _ = ∫ s', v s' ∂(M.transition ∘ₘ M.jointMarginal π μ n) := by
      rw [M.stateMarginal_succ]
    _ = ∫ p, (∫ s', v s' ∂M.transition p) ∂M.jointMarginal π μ n :=
      integral_bind_kernel M.transition (M.jointMarginal π μ n) (v.integrable _)
    _ = ∫ ω, (∫ s', v s' ∂M.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ := by
      rw [jointMarginal,
        integral_map (measurable_pi_apply n).aemeasurable hm_int.aestronglyMeasurable]

/-- Along the Ionescu–Tulcea trajectory of any admissible full-history policy, the sampled action
at every stage lies in the current state's admissible set almost everywhere. -/
theorem ae_admissible_trajectoryMeasure [BorelSpace A] [PolishSpace A]
    [IsMarkovKernel π.initial] [IsProbabilityMeasure μ]
    (hπ : M.IsAdmissiblePolicy π) (n : ℕ) :
    ∀ᵐ ω ∂M.stateActionTrajectoryMeasure π μ, (ω n).2 ∈ M.admissible (ω n).1 := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hG : MeasurableSet {p : S × A | p.2 ∈ M.admissible p.1} :=
    M.isEffrosMeasurable_admissible.measurableSet_graph M.nonempty_admissible
      (fun s ↦ (M.isCompact_admissible s).isClosed)
  have hmem : (M.jointMarginal π μ n) {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
    cases n with
    | zero =>
      rw [M.jointMarginal_zero, ControlledMarkovProcess.initialStateActionLaw,
        Measure.compProd_apply hG.compl]
      have hzero (s : S) :
          π.initial s (Prod.mk s ⁻¹' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ) = 0 := by
        have hEq :
            Prod.mk s ⁻¹' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = (M.admissible s)ᶜ := rfl
        rw [hEq,
          measure_compl (M.isCompact_admissible s).isClosed.measurableSet (measure_ne_top _ _),
          measure_univ, hπ.1 s, tsub_self]
      simp_rw [hzero]
      simp
    | succ n =>
      rw [M.jointMarginal_succ,
        Measure.bind_apply hG.compl (M.stateActionTransition π n).aemeasurable]
      have hzero (h : ControlledMarkovProcess.StateActionHistory (S := S) (A := A) n) :
          M.stateActionTransition π n h {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = 0 := by
        rw [ControlledMarkovProcess.stateActionTransition, Kernel.compProd_apply hG.compl]
        have hinner (s : S) :
            π.continuation n (h, s)
              (Prod.mk s ⁻¹' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ) = 0 := by
          have hEq :
              Prod.mk s ⁻¹' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ = (M.admissible s)ᶜ := rfl
          rw [hEq,
            measure_compl (M.isCompact_admissible s).isClosed.measurableSet (measure_ne_top _ _),
            measure_univ, hπ.2 n h s, tsub_self]
        simp_rw [hinner]
        simp
      simp_rw [hzero]
      simp
  rw [ae_iff]
  change (M.stateActionTrajectoryMeasure π μ)
    ((fun ω : ℕ → S × A ↦ ω n) ⁻¹' {p : S × A | p.2 ∈ M.admissible p.1}ᶜ) = 0
  rw [← Measure.map_apply (measurable_pi_apply n) hG.compl]
  exact hmem

/-- **General Bellman lower verification inequality.** If a bounded measurable function `v`
satisfies `v s ≤ c(s, a) + γ ∫ v(s') P(ds' | s, a)` for every state `s` and admissible action
`a ∈ Γ(s)`, then `∫ v dμ ≤ V^π(μ)` for every admissible full-history randomized policy `π`
and every initial probability measure `μ` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem integral_le_discountedReturn_of_bellman_le [BorelSpace A] [PolishSpace A]
    [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π)
    (v : BoundedMeasurable S)
    (hv : ∀ s a, a ∈ M.admissible s →
      v s ≤ M.cost s a + M.discount * ∫ s', v s' ∂M.transition (s, a)) :
    ∫ s, v s ∂μ ≤ M.discountedReturn π μ := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hstep (n : ℕ) :
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ ≤
        M.stageCost π μ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ := by
    have hv_int : Integrable (fun ω : ℕ → S × A ↦ v (ω n).1)
        (M.stateActionTrajectoryMeasure π μ) :=
      Integrable.of_bound
        (v.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
        ‖v‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
    have hq_int : Integrable (fun ω : ℕ → S × A ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ) :=
      Integrable.of_bound
        (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    have hmono :
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ ≤
          ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', v s' ∂M.transition (ω n))
            ∂M.stateActionTrajectoryMeasure π μ := by
      refine integral_mono_ae hv_int ((M.integrable_stageCost π μ n).add (hq_int.const_mul _)) ?_
      filter_upwards [M.ae_admissible_trajectoryMeasure π μ hπ n] with ω hω
      exact hv (ω n).1 (ω n).2 hω
    rw [integral_add (M.integrable_stageCost π μ n) (hq_int.const_mul _),
      integral_const_mul, ← M.integral_nextState_trajectoryMeasure π μ v n] at hmono
    exact hmono
  have htele (N : ℕ) :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ -
        (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ ≤
        ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ]
      rw [pow_succ]
      linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ = ∫ s, v s ∂μ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ]
    rw [stateMarginal,
      integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦
        (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ| ≤ ‖v‖ := by
      calc
        |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ|
            = |∫ s, v s ∂M.stateMarginal π μ N| := by
              rw [stateMarginal,
                integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                  (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                  v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hLHS : Tendsto
      (fun N : ℕ ↦ ∫ s, v s ∂μ -
        (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ)
      atTop (𝓝 (∫ s, v s ∂μ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend
  have hRHS : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ n)
      atTop (𝓝 (M.discountedReturn π μ)) :=
    (M.summable_discounted_stageCost π μ).hasSum.tendsto_sum_nat
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun N ↦ ?_)
  rw [← h0]
  exact htele N

/-- **General Bellman upper verification inequality.** If a bounded measurable function `v`
satisfies `c(s, a) + γ ∫ v(s') P(ds' | s, a) ≤ v s` for every state `s` and admissible action
`a ∈ Γ(s)`, then `V^π(μ) ≤ ∫ v dμ` for every admissible full-history randomized policy `π`
and every initial probability measure `μ` [puterman1994]. -/
@[main_result, cite puterman1994 "Theorem 6.2.10" (relation := generalizes)]
theorem discountedReturn_le_integral_of_bellman_ge [BorelSpace A] [PolishSpace A]
    [IsMarkovKernel π.initial] [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π)
    (v : BoundedMeasurable S)
    (hv : ∀ s a, a ∈ M.admissible s →
      M.cost s a + M.discount * ∫ s', v s' ∂M.transition (s, a) ≤ v s) :
    M.discountedReturn π μ ≤ ∫ s, v s ∂μ := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hstep (n : ℕ) :
      M.stageCost π μ n +
          M.discount * ∫ ω, v (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ ≤
        ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ := by
    have hv_int : Integrable (fun ω : ℕ → S × A ↦ v (ω n).1)
        (M.stateActionTrajectoryMeasure π μ) :=
      Integrable.of_bound
        (v.measurable.comp (measurable_fst.comp (measurable_pi_apply n))).aestronglyMeasurable
        ‖v‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_apply_le_norm _)
    have hq_int : Integrable (fun ω : ℕ → S × A ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure π μ) :=
      Integrable.of_bound
        (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    have hmono :
        ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', v s' ∂M.transition (ω n))
            ∂M.stateActionTrajectoryMeasure π μ ≤
          ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure π μ := by
      refine integral_mono_ae ((M.integrable_stageCost π μ n).add (hq_int.const_mul _)) hv_int ?_
      filter_upwards [M.ae_admissible_trajectoryMeasure π μ hπ n] with ω hω
      exact hv (ω n).1 (ω n).2 hω
    rw [integral_add (M.integrable_stageCost π μ n) (hq_int.const_mul _),
      integral_const_mul, ← M.integral_nextState_trajectoryMeasure π μ v n] at hmono
    exact hmono
  have htele (N : ℕ) :
      ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ n ≤
        ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ -
          (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := mul_le_mul_of_nonneg_left (hstep N) (pow_nonneg M.discount_nonneg N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ = ∫ s, v s ∂μ := by
    conv_rhs => rw [← M.stateMarginal_zero π μ]
    rw [stateMarginal,
      integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦
        (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd : |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ| ≤ ‖v‖ := by
      calc
        |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ|
            = |∫ s, v s ∂M.stateMarginal π μ N| := by
              rw [stateMarginal,
                integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                  (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                  v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hLHS : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N, (M.discount : ℝ) ^ n * M.stageCost π μ n)
      atTop (𝓝 (M.discountedReturn π μ)) :=
    (M.summable_discounted_stageCost π μ).hasSum.tendsto_sum_nat
  have hRHS : Tendsto
      (fun N : ℕ ↦ ∫ s, v s ∂μ -
        (M.discount : ℝ) ^ N * ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure π μ)
      atTop (𝓝 (∫ s, v s ∂μ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend
  refine le_of_tendsto_of_tendsto hLHS hRHS (Eventually.of_forall fun N ↦ ?_)
  rw [← h0]
  exact htele N

/-- Exact return identity for a measurable deterministic stationary policy solving the Bellman
equation pointwise. -/
theorem discountedReturn_deterministicPolicy_eq_of_bellman_eq
    [BorelSpace A] [PolishSpace A]
    [IsProbabilityMeasure μ] (v : BoundedMeasurable S)
    {f : S → A} (hf : Measurable f) (_hmem : ∀ s, f s ∈ M.admissible s)
    (heq : ∀ s, v s = M.cost s (f s) + M.discount * ∫ s', v s' ∂M.transition (s, f s)) :
    M.discountedReturn (deterministicPolicy f hf) μ = ∫ s, v s ∂μ := by
  have hm_int : Measurable (fun p : S × A ↦ ∫ s', v s' ∂M.transition p) :=
    ((v.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
  have hstep (n : ℕ) :
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ =
        M.stageCost (deterministicPolicy f hf) μ n +
          M.discount * ∫ ω, v (ω (n + 1)).1
            ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
    have hdet : ∀ᵐ ω ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ,
        (ω n).2 = f (ω n).1 := by
      have hG : MeasurableSet {p : S × A | p.2 = f p.1} :=
        measurableSet_eq_fun measurable_snd (hf.comp measurable_fst)
      rw [ae_iff]
      change (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
        ((fun ω : ℕ → S × A ↦ ω n) ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0
      rw [← Measure.map_apply (measurable_pi_apply n) hG.compl]
      change (M.jointMarginal (stationaryPolicy (Kernel.deterministic f hf)) μ n)
        {p : S × A | p.2 = f p.1}ᶜ = 0
      rw [M.jointMarginal_stationary_eq_compProd, Measure.compProd_apply hG.compl]
      have hz (s : S) :
          Kernel.deterministic f hf s (Prod.mk s ⁻¹' {p : S × A | p.2 = f p.1}ᶜ) = 0 := by
        rw [Kernel.deterministic_apply,
          Measure.dirac_apply' _ (measurable_prodMk_left hG.compl)]
        simp
      simp_rw [hz]
      simp
    have hq_int : Integrable (fun ω : ℕ → S × A ↦ ∫ s', v s' ∂M.transition (ω n))
        (M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) :=
      Integrable.of_bound
        (hm_int.comp (measurable_pi_apply n)).aestronglyMeasurable ‖v‖
        (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using v.abs_integral_le_norm (M.transition (ω n)))
    calc
      ∫ ω, v (ω n).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ
          = ∫ ω, (M.cost (ω n).1 (ω n).2 + M.discount * ∫ s', v s' ∂M.transition (ω n))
              ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
            refine integral_congr_ae ?_
            filter_upwards [hdet] with ω hω
            have : ω n = ((ω n).1, f (ω n).1) := Prod.ext rfl hω
            rw [this]
            exact heq (ω n).1
      _ = M.stageCost (deterministicPolicy f hf) μ n +
            M.discount * ∫ ω, v (ω (n + 1)).1
              ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ := by
            rw [integral_add (M.integrable_stageCost _ μ n) (hq_int.const_mul _),
              integral_const_mul, ← M.integral_nextState_trajectoryMeasure _ μ v n]
            rfl
  have htele (N : ℕ) :
      ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ -
        (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ =
        ∑ n ∈ Finset.range N,
          (M.discount : ℝ) ^ n * M.stageCost (deterministicPolicy f hf) μ n := by
    induction N with
    | zero => simp
    | succ N ih =>
      have hn := congrArg (fun x ↦ (M.discount : ℝ) ^ N * x) (hstep N)
      rw [Finset.sum_range_succ, pow_succ]
      linarith
  have h0 : ∫ ω, v (ω 0).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ =
      ∫ s, v s ∂μ := by
    conv_rhs => rw [← M.stateMarginal_zero (deterministicPolicy f hf) μ]
    rw [stateMarginal,
      integral_map (φ := fun ω : ℕ → S × A ↦ (ω 0).1)
        (measurable_fst.comp (measurable_pi_apply 0)).aemeasurable
        v.stronglyMeasurable.aestronglyMeasurable]
  have hrem_tend : Tendsto
      (fun N : ℕ ↦ (M.discount : ℝ) ^ N *
        ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun N ↦ ?_)
      (by simpa only [zero_mul] using
        (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg
          M.discount_lt_one_real).mul_const ‖v‖)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg M.discount_nonneg N)]
    have hbd :
        |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ| ≤ ‖v‖ := by
      calc
        |∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ|
            = |∫ s, v s ∂M.stateMarginal (deterministicPolicy f hf) μ N| := by
              rw [stateMarginal,
                integral_map (φ := fun ω : ℕ → S × A ↦ (ω N).1)
                  (measurable_fst.comp (measurable_pi_apply N)).aemeasurable
                  v.stronglyMeasurable.aestronglyMeasurable]
        _ ≤ ‖v‖ := v.abs_integral_le_norm _
    exact mul_le_mul_of_nonneg_left hbd (pow_nonneg M.discount_nonneg N)
  have hLHS : Tendsto
      (fun N : ℕ ↦ ∫ s, v s ∂μ -
        (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ)
      atTop (𝓝 (∫ s, v s ∂μ)) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub hrem_tend
  have hRHS : Tendsto
      (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (M.discount : ℝ) ^ n * M.stageCost (deterministicPolicy f hf) μ n)
      atTop (𝓝 (M.discountedReturn (deterministicPolicy f hf) μ)) :=
    (M.summable_discounted_stageCost (deterministicPolicy f hf) μ).hasSum.tendsto_sum_nat
  have hev : (fun N : ℕ ↦ ∑ n ∈ Finset.range N,
        (M.discount : ℝ) ^ n * M.stageCost (deterministicPolicy f hf) μ n) =
      (fun N : ℕ ↦ ∫ s, v s ∂μ -
        (M.discount : ℝ) ^ N *
          ∫ ω, v (ω N).1 ∂M.stateActionTrajectoryMeasure (deterministicPolicy f hf) μ) := by
    funext N
    rw [← h0]
    exact (htele N).symm
  rw [hev] at hRHS
  exact tendsto_nhds_unique hRHS hLHS

end Trajectory

end GeneralMDP

end OptimizationDynamics
