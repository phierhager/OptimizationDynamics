/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
import OptimizationDynamics.DecisionProcess.General.LinearProgramming

/-!
# Modified policy iteration for general discounted MDPs (`14.23`)

Formalizes Puterman–Shin modified policy iteration (MPI) on general measurable state spaces `S`
and Polish Borel action spaces `A` (`GeneralMDP S A`), unifying value iteration (`m = 1`) and
Howard policy iteration (`m → ∞`) under bounded Carathéodory cost and setwise continuity of the
transition kernel in the action ([puterman1994]).

Main results:
- `mpi_monotone_and_sandwiched`: for any step schedule `ms : ℕ → ℕ` with `∀ k, 1 ≤ ms k` and any
  superharmonic initialization `T v₀ ≤ v₀`, the iterates satisfy
  `v* ≤ v_{k+1} ≤ T v_k ≤ v_k` pointwise and remain superharmonic (`T v_k ≤ v_k`).
- `mpi_geometric_convergence`: exact geometric rate `‖v_k - v*‖ ≤ γ^k * ‖v₀ - v*‖` in supremum
  norm and in expected return for every initial probability measure `μ`, with an automatic
  superharmonic initialization `M.mpiDefaultInit` (and explicit shift from any `v₀`).
- `mpi_value_iteration_sandwich_error_le`: explicit a posteriori error bound relating `v_k`,
  `T v_k`, and `v*`: `‖v_{k+1} - v*‖ ≤ γ * ‖v_k - v*‖` and
  `0 ≤ v_{k+1}(s) - v*(s) ≤ (γ/(1-γ)) ‖v_k - T v_k‖`.
- `mpi_recovers_vi_and_pi`: exact equality with value iteration `T^[k] v₀` when `∀ k, ms k = 1`,
  and uniform convergence of a single `mpiStep` to the exact Howard improvement value `v^{f}` as
  `m → ∞`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal

namespace OptimizationDynamics.GeneralMDP

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-! ### Helper: `policyOperatorBM` lower-bounded by `bellmanOperatorBM` -/

section Helpers

variable [BorelSpace A] [PolishSpace A]

/-- For every admissible stationary randomized kernel `p`, `T v ≤ T_p v` pointwise. -/
theorem bellmanOperatorBM_le_policyOperatorBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (p : M.AdmissiblePolicyKernel)
    (v : BoundedMeasurable S) :
    M.bellmanOperatorBM hcost_cont hker v ≤ M.policyOperatorBM p.kernel v := by
  intro s
  have hae : ∀ᵐ a ∂p.kernel s, a ∈ M.admissible s := by
    rw [ae_iff]
    have hcomp : {a : A | a ∉ M.admissible s} = (M.admissible s)ᶜ := rfl
    rw [hcomp, measure_compl (M.isCompact_admissible s).isClosed.measurableSet
      (measure_ne_top _ _), measure_univ, p.admissible s, tsub_self]
  have hpt : ∀ᵐ a ∂p.kernel s,
      M.bellmanOperatorBM hcost_cont hker v s ≤ M.actionValue v s a := by
    filter_upwards [hae] with a ha
    exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
      (M.continuous_actionValue_right hcost_cont hker v s).continuousOn).bddBelow ⟨a, ha, rfl⟩
  calc
    M.bellmanOperatorBM hcost_cont hker v s
        = ∫ _a, M.bellmanOperatorBM hcost_cont hker v s ∂p.kernel s := by simp
    _ ≤ ∫ a, M.actionValue v s a ∂p.kernel s :=
      integral_mono_ae (integrable_const _) (M.integrable_actionValue_kernel p.kernel v s) hpt

/-- Measurable greedy policy selection attaining `M.bellmanOperatorBM v` pointwise. -/
theorem exists_measurable_greedy_policy (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    ∃ (f : S → A) (_hf : Measurable f),
      (∀ s, f s ∈ M.admissible s) ∧
      (∀ s, M.actionValue v s (f s) = M.bellmanOperatorBM hcost_cont hker v s) := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.actionValue_measurable_left v)
    (M.continuous_actionValue_right hcost_cont hker v)
  exact ⟨f, hf, fun s ↦ (hmin s).1, fun s ↦ (hmin s).2⟩

/-- Measurable deterministic admissible greedy policy kernel for a value function `v`. -/
noncomputable def greedyPolicyBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    M.AdmissiblePolicyKernel :=
  let h := M.exists_measurable_greedy_policy hcost_cont hker v
  let f := h.choose
  let hf := h.choose_spec.choose
  let hmem := h.choose_spec.choose_spec.1
  { kernel := Kernel.deterministic f hf
    isMarkov := inferInstance
    admissible := fun s ↦ by
      rw [Kernel.deterministic_apply,
        Measure.dirac_apply' _ (M.isCompact_admissible s).isClosed.measurableSet]
      exact Set.indicator_of_mem (hmem s) 1 }

/-- The greedy policy achieves the Bellman optimality operator applied to `v`. -/
theorem policyOperatorBM_greedyPolicyBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v : BoundedMeasurable S) :
    M.policyOperatorBM (M.greedyPolicyBM hcost_cont hker v).kernel v =
      M.bellmanOperatorBM hcost_cont hker v := by
  ext s
  have hspec := (M.exists_measurable_greedy_policy hcost_cont hker v).choose_spec.choose_spec.2
  dsimp only [greedyPolicyBM]
  rw [M.policyOperatorBM_deterministic]
  exact hspec s

/-- Pointwise upper comparison: if `T v ≤ v`, then `v* ≤ v`. -/
theorem optimalValueBM_le_of_bellman_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {v : BoundedMeasurable S}
    (hv : M.bellmanOperatorBM hcost_cont hker v ≤ v) :
    M.optimalValueBM hcost_cont hker ≤ v := by
  have hiter (k : ℕ) : (M.bellmanOperatorBM hcost_cont hker)^[k] v ≤ v := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact (M.bellmanOperatorBM_mono hcost_cont hker ih).trans hv
  intro s
  have htend : Tendsto (fun k ↦ ((M.bellmanOperatorBM hcost_cont hker)^[k] v) s) atTop
      (𝓝 (M.optimalValueBM hcost_cont hker s)) := by
    have h := (M.bellmanOperatorBM_contracting hcost_cont hker).tendsto_iterate_fixedPoint v
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    exact lt_of_le_of_lt
      (((M.bellmanOperatorBM hcost_cont hker)^[k] v -
        M.optimalValueBM hcost_cont hker).abs_apply_le_norm s)
      (by simpa only [dist_eq_norm, optimalValueBM] using hN k hk)
  exact le_of_tendsto htend (Eventually.of_forall fun k ↦ hiter k s)

/-! ### Modified policy iteration definitions -/

/-- One step of modified policy iteration with `m` partial policy-evaluation sweeps:
choose a measurable greedy policy `p` for `v` and return `T_p^[m] v`. -/
noncomputable def mpiStep (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (m : ℕ) (v : BoundedMeasurable S) :
    BoundedMeasurable S :=
  (M.policyOperatorBM (M.greedyPolicyBM hcost_cont hker v).kernel)^[m] v

/-- Modified policy iteration sequence with an arbitrary evaluation-sweep schedule `ms : ℕ → ℕ`. -/
noncomputable def mpiSeq (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (ms : ℕ → ℕ)
    (v₀ : BoundedMeasurable S) : ℕ → BoundedMeasurable S
  | 0 => v₀
  | k + 1 => M.mpiStep hcost_cont hker (ms k) (mpiSeq hcost_cont hker ms v₀ k)

private theorem dist_iterate_le_pow_of_contracting {X : Type*} [MetricSpace X]
    {K : NNReal} {T : X → X} (hT : ContractingWith K T) (x y : X) (k : ℕ) :
    dist (T^[k] x) (T^[k] y) ≤ (K : ℝ) ^ k * dist x y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', pow_succ', mul_assoc]
    exact (hT.2.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left ih K.coe_nonneg)

/-- Constant canonical superharmonic initialization `v₀(s) = costBound / (1 - γ)`. -/
noncomputable def mpiDefaultInit : BoundedMeasurable S :=
  BoundedMeasurable.const S (M.costBound / (1 - (M.discount : ℝ)))

/-- `mpiDefaultInit` satisfies `T v₀ ≤ v₀` pointwise on every `GeneralMDP`. -/
theorem bellmanOperatorBM_mpiDefaultInit_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) :
    M.bellmanOperatorBM hcost_cont hker M.mpiDefaultInit ≤ M.mpiDefaultInit := by
  intro s
  obtain ⟨a, ha⟩ := M.nonempty_admissible s
  have hc := M.continuous_actionValue_right hcost_cont hker M.mpiDefaultInit s
  have hle : M.bellmanOperatorBM hcost_cont hker M.mpiDefaultInit s ≤
      M.actionValue M.mpiDefaultInit s a :=
    csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc.continuousOn).bddBelow
      ⟨a, ha, rfl⟩
  refine hle.trans ?_
  have hbd : M.cost s a ≤ M.costBound := (abs_le.mp (M.abs_cost_le_costBound s a)).2
  have hval : ∫ s', M.mpiDefaultInit s' ∂M.transition (s, a) =
      M.costBound / (1 - (M.discount : ℝ)) := by
    simp [mpiDefaultInit]
  dsimp only [actionValue, mpiDefaultInit] at hval ⊢
  rw [hval, BoundedMeasurable.const_apply]
  have hpos := M.one_sub_discount_pos
  have heq : M.costBound + (M.discount : ℝ) * (M.costBound / (1 - (M.discount : ℝ))) =
      M.costBound / (1 - (M.discount : ℝ)) := by
    field_simp [hpos.ne']; ring
  linarith

/-- Shifting any bounded measurable `v₀` up by `‖T v₀ - v₀‖ / (1 - γ)` yields a superharmonic
initialization `T v₀⁺ ≤ v₀⁺`. -/
theorem bellmanOperatorBM_add_shift_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) :
    let c := ‖M.bellmanOperatorBM hcost_cont hker v₀ - v₀‖ / (1 - (M.discount : ℝ))
    M.bellmanOperatorBM hcost_cont hker (v₀ + BoundedMeasurable.const S c) ≤
      v₀ + BoundedMeasurable.const S c := by
  intro c s
  have hc_nn : 0 ≤ c := div_nonneg (norm_nonneg _) M.one_sub_discount_pos.le
  have hshift_eq : M.bellmanOperatorBM hcost_cont hker (v₀ + BoundedMeasurable.const S c) s =
      M.bellmanOperatorBM hcost_cont hker v₀ s + (M.discount : ℝ) * c := by
    have hact (a : A) : M.actionValue (v₀ + BoundedMeasurable.const S c) s a =
        M.actionValue v₀ s a + (M.discount : ℝ) * c := by
      dsimp only [actionValue]
      have hfn : ∫ s', ((v₀ : S → ℝ) + (BoundedMeasurable.const S c : S → ℝ)) s'
          ∂M.transition (s, a) = ∫ s', (v₀ s' + c) ∂M.transition (s, a) := rfl
      rw [hfn, integral_add (v₀.integrable _) (integrable_const c)]
      simp [mul_add, add_assoc]
    have hcv := M.continuous_actionValue_right hcost_cont hker v₀ s
    have hc' := M.continuous_actionValue_right hcost_cont hker
      (v₀ + BoundedMeasurable.const S c) s
    obtain ⟨a₀, ha₀, hmin₀⟩ := (M.isCompact_admissible s).exists_isMinOn
      (M.nonempty_admissible s) hcv.continuousOn
    have hle1 : M.bellmanOperatorBM hcost_cont hker (v₀ + BoundedMeasurable.const S c) s ≤
        M.bellmanOperatorBM hcost_cont hker v₀ s + (M.discount : ℝ) * c := by
      have h0 : M.bellmanOperatorBM hcost_cont hker v₀ s = M.actionValue v₀ s a₀ :=
        (show IsLeast ((fun a ↦ M.actionValue v₀ s a) '' M.admissible s)
            (M.actionValue v₀ s a₀) from
          ⟨⟨a₀, ha₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin₀ hb⟩).csInf_eq
      rw [h0, ← hact a₀]
      exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc'.continuousOn).bddBelow
        ⟨a₀, ha₀, rfl⟩
    have hle2 : M.bellmanOperatorBM hcost_cont hker v₀ s + (M.discount : ℝ) * c ≤
        M.bellmanOperatorBM hcost_cont hker (v₀ + BoundedMeasurable.const S c) s := by
      refine le_csInf ((M.nonempty_admissible s).image _) ?_
      rintro _ ⟨a, ha, rfl⟩
      have ha_eq : M.actionValue (v₀ + BoundedMeasurable.const S c) s a =
          M.actionValue v₀ s a + (M.discount : ℝ) * c := hact a
      change M.bellmanOperatorBM hcost_cont hker v₀ s + (M.discount : ℝ) * c ≤
        M.actionValue (v₀ + BoundedMeasurable.const S c) s a
      rw [ha_eq]
      have h1 : M.bellmanOperatorBM hcost_cont hker v₀ s ≤ M.actionValue v₀ s a :=
        csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv.continuousOn).bddBelow
          ⟨a, ha, rfl⟩
      linarith
    linarith
  have hd : M.bellmanOperatorBM hcost_cont hker v₀ s - v₀ s ≤
      ‖M.bellmanOperatorBM hcost_cont hker v₀ - v₀‖ :=
    (le_abs_self _).trans ((M.bellmanOperatorBM hcost_cont hker v₀ - v₀).abs_apply_le_norm s)
  have heq : ‖M.bellmanOperatorBM hcost_cont hker v₀ - v₀‖ + (M.discount : ℝ) * c = c := by
    dsimp only [c]; field_simp [M.one_sub_discount_pos.ne']; ring
  change M.bellmanOperatorBM hcost_cont hker (v₀ + BoundedMeasurable.const S c) s ≤ v₀ s + c
  linarith [hshift_eq, hd, heq]

/-! ### Core modified policy iteration theorems (`14.23`) -/

/-- One-step monotonicity and superharmonic preservation of `mpiStep`. -/
theorem mpiStep_sandwiched (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {m : ℕ} (hm : 1 ≤ m) {v : BoundedMeasurable S}
    (hv : M.bellmanOperatorBM hcost_cont hker v ≤ v) :
    let w := M.mpiStep hcost_cont hker m v
    M.optimalValueBM hcost_cont hker ≤ w ∧
      w ≤ M.bellmanOperatorBM hcost_cont hker v ∧
      w ≤ v ∧
      M.bellmanOperatorBM hcost_cont hker w ≤ w := by
  intro w
  set p := M.greedyPolicyBM hcost_cont hker v
  set Tp := M.policyOperatorBM p.kernel
  have hTp_eq : Tp v = M.bellmanOperatorBM hcost_cont hker v :=
    M.policyOperatorBM_greedyPolicyBM hcost_cont hker v
  have hTp_le : Tp v ≤ v := hTp_eq.le.trans hv
  have hanti (j : ℕ) : Tp^[j + 1] v ≤ Tp^[j] v := by
    induction j with
    | zero => simpa using hTp_le
    | succ j ih =>
      have h1 : Tp^[j + 1 + 1] v = Tp (Tp^[j + 1] v) := Function.iterate_succ_apply' Tp (j + 1) v
      have h2 : Tp^[j + 1] v = Tp (Tp^[j] v) := Function.iterate_succ_apply' Tp j v
      rw [h1]
      exact (M.policyOperatorBM_mono p.kernel ih).trans_eq h2.symm
  have hw_le_Tv : w ≤ M.bellmanOperatorBM hcost_cont hker v := by
    have haux (r : ℕ) : Tp^[r + 1] v ≤ Tp v := by
      induction r with
      | zero => exact le_rfl
      | succ r ih => exact (hanti (r + 1)).trans ih
    obtain ⟨r, hr⟩ : ∃ r, m = r + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
    have hw_eq : w = Tp^[r + 1] v := by dsimp only [w, mpiStep]; rw [hr]
    rw [hw_eq, ← hTp_eq]
    exact haux r
  have hw_le_v : w ≤ v := hw_le_Tv.trans hv
  have hTw_le_w : M.bellmanOperatorBM hcost_cont hker w ≤ w := by
    have h1 := M.bellmanOperatorBM_le_policyOperatorBM hcost_cont hker p w
    have h2 : Tp w = Tp^[m + 1] v := (Function.iterate_succ_apply' Tp m v).symm
    exact h1.trans (h2.le.trans (hanti m))
  have hvstar_le_w : M.optimalValueBM hcost_cont hker ≤ w :=
    M.optimalValueBM_le_of_bellman_le hcost_cont hker hTw_le_w
  exact ⟨hvstar_le_w, hw_le_Tv, hw_le_v, hTw_le_w⟩

/-- **Monotonicity and Bellman sandwiching of modified policy iteration (`14.23`,
`[puterman1994]`).**
On an arbitrary measurable state space `S` and Polish Borel action space `A`, for any sweep
schedule `ms : ℕ → ℕ` with `∀ k, 1 ≤ ms k` and any superharmonic initialization `T v₀ ≤ v₀`,
every iterate satisfies `v* ≤ v_{k+1} ≤ T v_k ≤ v_k` pointwise and `T v_k ≤ v_k`.

This differs from `[puterman1994]` by working on arbitrary measurable state spaces with varying
sweep counts `ms k ≥ 1` via measurable Berge greedy selection. -/
@[main_result,
  cite puterman1994 "Theorem 6.5.6 (Modified policy iteration convergence)" (relation := adapted)]
theorem mpi_monotone_and_sandwiched (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {ms : ℕ → ℕ} (hms : ∀ k, 1 ≤ ms k)
    {v₀ : BoundedMeasurable S} (hv₀ : M.bellmanOperatorBM hcost_cont hker v₀ ≤ v₀) (k : ℕ) :
    let v := M.mpiSeq hcost_cont hker ms v₀
    M.optimalValueBM hcost_cont hker ≤ v (k + 1) ∧
      v (k + 1) ≤ M.bellmanOperatorBM hcost_cont hker (v k) ∧
      v (k + 1) ≤ v k ∧
      M.bellmanOperatorBM hcost_cont hker (v k) ≤ v k := by
  have hsuper (n : ℕ) :
      M.bellmanOperatorBM hcost_cont hker (M.mpiSeq hcost_cont hker ms v₀ n) ≤
        M.mpiSeq hcost_cont hker ms v₀ n := by
    induction n with
    | zero => exact hv₀
    | succ n ih => exact (M.mpiStep_sandwiched hcost_cont hker (hms n) ih).2.2.2
  have hstep := M.mpiStep_sandwiched hcost_cont hker (hms k) (hsuper k)
  exact ⟨hstep.1, hstep.2.1, hstep.2.2.1, hsuper k⟩

/-- **Geometric convergence of modified policy iteration (`14.23`, `[puterman1994]`).**
Under superharmonic initialization `T v₀ ≤ v₀` and any sweep schedule `∀ k, 1 ≤ ms k`,
the iterates `v_k = mpiSeq ms v₀ k` satisfy `‖v_k - v*‖ ≤ γ^k * ‖v₀ - v*‖`, hence converge
in supremum norm and in expected return for every initial probability measure `μ`.

This differs from `[puterman1994]` by working on arbitrary measurable state spaces and Polish
Borel action spaces with arbitrary varying sweep counts `ms k ≥ 1`. -/
@[main_result,
  cite puterman1994 "Theorem 6.5.6 (Modified policy iteration geometric rate)"
    (relation := adapted)]
theorem mpi_geometric_convergence (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {ms : ℕ → ℕ} (hms : ∀ k, 1 ≤ ms k)
    {v₀ : BoundedMeasurable S} (hv₀ : M.bellmanOperatorBM hcost_cont hker v₀ ≤ v₀) :
    let v := M.mpiSeq hcost_cont hker ms v₀
    let vstar := M.optimalValueBM hcost_cont hker
    (∀ k : ℕ, ‖v k - vstar‖ ≤ (M.discount : ℝ) ^ k * ‖v₀ - vstar‖) ∧
      Tendsto v atTop (𝓝 vstar) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        Tendsto (fun k ↦ ∫ s, v k s ∂μ) atTop (𝓝 (∫ s, vstar s ∂μ))) := by
  intro v vstar
  set T := M.bellmanOperatorBM hcost_cont hker
  have hsand (k : ℕ) : vstar ≤ v k ∧ v k ≤ T^[k] v₀ := by
    induction k with
    | zero => exact ⟨M.optimalValueBM_le_of_bellman_le hcost_cont hker hv₀, le_rfl⟩
    | succ k ih =>
      have hst := M.mpi_monotone_and_sandwiched hcost_cont hker hms hv₀ k
      refine ⟨hst.1, ?_⟩
      rw [Function.iterate_succ_apply']
      exact hst.2.1.trans (M.bellmanOperatorBM_mono hcost_cont hker ih.2)
  have hrate (k : ℕ) : ‖v k - vstar‖ ≤ (M.discount : ℝ) ^ k * ‖v₀ - vstar‖ := by
    have hT_err : ‖T^[k] v₀ - vstar‖ ≤ (M.discount : ℝ) ^ k * ‖v₀ - vstar‖ := by
      have h := dist_iterate_le_pow_of_contracting
        (M.bellmanOperatorBM_contracting hcost_cont hker) v₀ vstar k
      have hfix : M.bellmanOperatorBM hcost_cont hker vstar = vstar :=
        M.optimalValueBM_fixed hcost_cont hker
      have hiter_fix : ∀ n : ℕ, (M.bellmanOperatorBM hcost_cont hker)^[n] vstar = vstar := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          exact M.optimalValueBM_fixed hcost_cont hker
      rw [hiter_fix k, dist_eq_norm, dist_eq_norm] at h
      exact h
    refine (BoundedMeasurable.norm_le_iff
      (mul_nonneg (pow_nonneg M.discount_nonneg k) (norm_nonneg _))).mpr fun s ↦ ?_
    have h1 : 0 ≤ v k s - vstar s := by linarith [(hsand k).1 s]
    have h2 : v k s - vstar s ≤ (T^[k] v₀) s - vstar s := by linarith [(hsand k).2 s]
    have h3 : (T^[k] v₀) s - vstar s ≤ ‖T^[k] v₀ - vstar‖ :=
      (le_abs_self _).trans ((T^[k] v₀ - vstar).abs_apply_le_norm s)
    change |v k s - vstar s| ≤ _
    rw [abs_of_nonneg h1]
    exact h2.trans (h3.trans hT_err)
  have htend : Tendsto v atTop (𝓝 vstar) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hrate ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_const
        ‖v₀ - vstar‖
  refine ⟨hrate, htend, fun μ _ ↦ ?_⟩
  rw [Metric.tendsto_atTop] at htend ⊢
  intro ε hε
  obtain ⟨N, hN⟩ := htend ε hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [Real.dist_eq, ← integral_sub ((v k).integrable μ) (vstar.integrable μ)]
  have hle : |∫ s, (v k - vstar) s ∂μ| ≤ ‖v k - vstar‖ := (v k - vstar).abs_integral_le_norm μ
  have hlt : ‖v k - vstar‖ < ε := by simpa only [dist_eq_norm] using hN k hk
  exact lt_of_le_of_lt hle hlt

/-- **One-step error contraction and residual bound for modified policy iteration (`14.23`,
`[puterman1994]`).**
When `T v ≤ v` and `1 ≤ m`, `w = mpiStep m v` satisfies `‖w - v*‖ ≤ γ * ‖v - v*‖` and the
a posteriori residual bound `0 ≤ w s - v* s ≤ (γ / (1 - γ)) * ‖v - T v‖`.

This differs from `[puterman1994]` by working on arbitrary measurable state spaces with exact
Banach-space supremum bounds. -/
@[main_result,
  cite puterman1994 "Proposition 6.5.5 (MPI one-step contraction and residual bound)"
    (relation := adapted)]
theorem mpi_one_step_error_and_residual_le (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) {m : ℕ} (hm : 1 ≤ m)
    {v : BoundedMeasurable S} (hv : M.bellmanOperatorBM hcost_cont hker v ≤ v) :
    let w := M.mpiStep hcost_cont hker m v
    let vstar := M.optimalValueBM hcost_cont hker
    ‖w - vstar‖ ≤ (M.discount : ℝ) * ‖v - vstar‖ ∧
      ∀ s, 0 ≤ w s - vstar s ∧
        w s - vstar s ≤ ((M.discount : ℝ) / (1 - (M.discount : ℝ))) *
          ‖v - M.bellmanOperatorBM hcost_cont hker v‖ := by
  intro w vstar
  set T := M.bellmanOperatorBM hcost_cont hker
  have hst := M.mpiStep_sandwiched hcost_cont hker hm hv
  have hfix : T vstar = vstar := M.optimalValueBM_fixed hcost_cont hker
  have hT_lip : ‖T v - vstar‖ ≤ (M.discount : ℝ) * ‖v - vstar‖ := by
    have h := (M.bellmanOperatorBM_contracting hcost_cont hker).2.dist_le_mul v vstar
    have hfx : M.bellmanOperatorBM hcost_cont hker vstar = vstar := hfix
    rw [hfx, dist_eq_norm, dist_eq_norm] at h
    exact h
  have herr : ‖w - vstar‖ ≤ (M.discount : ℝ) * ‖v - vstar‖ := by
    rw [BoundedMeasurable.norm_le_iff (mul_nonneg M.discount_nonneg (norm_nonneg _))]
    intro s
    have h1 : 0 ≤ w s - vstar s := sub_nonneg.mpr (hst.1 s)
    have h2 : w s - vstar s ≤ T v s - vstar s := sub_le_sub_right (hst.2.1 s) _
    have h3 : T v s - vstar s ≤ ‖T v - vstar‖ :=
      (le_abs_self _).trans ((T v - vstar).abs_apply_le_norm s)
    change |w s - vstar s| ≤ _
    rw [abs_of_nonneg h1]
    exact h2.trans (h3.trans hT_lip)
  refine ⟨herr, fun s ↦ ⟨sub_nonneg.mpr (hst.1 s), ?_⟩⟩
  have hres : ‖v - vstar‖ ≤ ‖v - T v‖ / (1 - (M.discount : ℝ)) := by
    have htri : ‖v - vstar‖ ≤ ‖v - T v‖ + ‖T v - vstar‖ := by
      simpa [sub_add_sub_cancel] using norm_add_le (v - T v) (T v - vstar)
    have hpos := M.one_sub_discount_pos
    rw [le_div_iff₀ hpos]
    linarith [htri, hT_lip]
  have hpt : w s - vstar s ≤ ‖w - vstar‖ := (le_abs_self _).trans ((w - vstar).abs_apply_le_norm s)
  calc
    w s - vstar s ≤ ‖w - vstar‖ := hpt
    _ ≤ (M.discount : ℝ) * ‖v - vstar‖ := herr
    _ ≤ (M.discount : ℝ) * (‖v - T v‖ / (1 - (M.discount : ℝ))) :=
      mul_le_mul_of_nonneg_left hres M.discount_nonneg
    _ = ((M.discount : ℝ) / (1 - (M.discount : ℝ))) * ‖v - T v‖ := by ring

/-- **MPI interpolates exact value iteration (`m = 1`) and Howard policy iteration (`m → ∞`)
(`14.23`, `[puterman1994]`).**
When every sweep count is `1`, `mpiSeq` equals exact value iteration `T^[k] v₀`. Moreover, for
any `v : BoundedMeasurable S`, as the sweep count `m → ∞`, `mpiStep m v` converges in supremum
norm to the exact policy value `M.policyValueBM (M.greedyPolicyBM v).kernel` with error at most
`γ^m * ‖v - v^f‖`.

This differs from `[puterman1994]` by proving both endpoints directly on arbitrary measurable
state spaces and Polish Borel action spaces. -/
@[main_result,
  cite puterman1994 "Section 6.5 (MPI bridges VI and PI)" (relation := adapted)]
theorem mpi_recovers_vi_and_pi (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (v₀ : BoundedMeasurable S) :
    (∀ k : ℕ, M.mpiSeq hcost_cont hker (fun _ ↦ 1) v₀ k =
      (M.bellmanOperatorBM hcost_cont hker)^[k] v₀) ∧
    (let p := M.greedyPolicyBM hcost_cont hker v₀
     (∀ m : ℕ, ‖M.mpiStep hcost_cont hker m v₀ - M.policyValueBM p.kernel‖ ≤
       (M.discount : ℝ) ^ m * ‖v₀ - M.policyValueBM p.kernel‖) ∧
     Tendsto (fun m ↦ M.mpiStep hcost_cont hker m v₀) atTop
       (𝓝 (M.policyValueBM p.kernel))) := by
  constructor
  · intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      simp only [mpiSeq, mpiStep, ih, Function.iterate_succ_apply']
      exact M.policyOperatorBM_greedyPolicyBM hcost_cont hker _
  · intro p
    have hbd (m : ℕ) :
        ‖M.mpiStep hcost_cont hker m v₀ - M.policyValueBM p.kernel‖ ≤
          (M.discount : ℝ) ^ m * ‖v₀ - M.policyValueBM p.kernel‖ := by
      have h := dist_iterate_le_pow_of_contracting (M.policyOperatorBM_contracting p.kernel)
        v₀ (M.policyValueBM p.kernel) m
      have hfix : M.policyOperatorBM p.kernel (M.policyValueBM p.kernel) =
          M.policyValueBM p.kernel := M.policyValueBM_fixed p.kernel
      have hiter_fix : ∀ n : ℕ, (M.policyOperatorBM p.kernel)^[n] (M.policyValueBM p.kernel) =
          M.policyValueBM p.kernel := by
        intro n
        induction n with
        | zero => rfl
        | succ n ih =>
          rw [Function.iterate_succ_apply', ih]
          exact M.policyValueBM_fixed p.kernel
      simpa only [mpiStep, dist_eq_norm, hiter_fix m] using h
    refine ⟨hbd, tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
    refine squeeze_zero (fun _ ↦ norm_nonneg _) hbd ?_
    simpa only [zero_mul] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one M.discount_nonneg M.discount_lt_one_real).mul_const
        ‖v₀ - M.policyValueBM p.kernel‖

end Helpers

end OptimizationDynamics.GeneralMDP
