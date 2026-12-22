/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.Bellman
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Meta.Provenance

/-!
# Average-reward optimality equations and Relative Value Iteration (`14.37`)

This module formalizes the Average Cost Optimality Equation (ACOE), verification, gain/bias
uniqueness, and geometric Relative Value Iteration (RVI) convergence on **arbitrary measurable
state spaces `S`** and **Polish Borel action spaces `A`**, building directly on `GeneralMDP S A`
and `BoundedMeasurable S`:

* **Span seminorm** `spanNorm (f : BoundedMeasurable S) = sSup (Set.range f) - sInf (Set.range f)`
  with exact translation invariance and `|f s - f t| ≤ spanNorm f`.
* **Canonical ACOE verification (`acoe_verification_and_optimality`)**: without any ergodicity
  or minorization assumption, if `(g, h)` satisfies the ACOE
  `g + h(s) = min_{a ∈ Γ(s)} (c(s, a) + ∫ h(s') dP(s' | s, a))` for a bounded measurable `h`,
  then for every admissible full-history randomized policy `π`, every initial probability measure
  `μ`, and every horizon `N ≥ 1`, `g - 2 ‖h‖ / N ≤ averageCost π μ N`, and any measurable
  deterministic policy `f` attaining the pointwise minimum satisfies
  `|averageCost f μ N - g| ≤ 2 ‖h‖ / N` (hence `averageCost f μ N → g`).
* **Gain uniqueness (`acoe_gain_uniqueness`)**: any two bounded solutions `(g₁, h₁)` and
  `(g₂, h₂)` of the ACOE share the exact same scalar gain `g₁ = g₂`.
* **Uniform Doeblin minorization (`HasDoeblinMinorization M α ν`)**:
  - **Span contraction (`undiscounted_bellman_span_contracting`)**:
    `spanNorm (T₁ v - T₁ w) ≤ (1 - α) * spanNorm (v - w)`.
  - **Bias uniqueness (`acoe_bias_uniqueness_under_minorization`)**: under minorization, any two
    bounded ACOE solutions satisfy `g₁ = g₂` and `h₁ - h₂` is constant.
  - **Existence and geometric RVI convergence (`acoe_exists_and_rvi_converges`)**: for any anchor
    `s₀ : S`, the Relative Value Iteration operator `R v (s) = T₁ v s - T₁ v s₀` is a
    `(1 - α)`-contraction in `spanNorm` (and a strict Banach contraction on the anchored subspace
    `{h | h s₀ = 0}`), yielding an exact ACOE solution `(g*, h*)`, a measurable deterministic
    gain-optimal stationary policy `f*`, and geometric `O((1 - α)^n)` convergence of both the
    bias iterates and the span-bracket gain bounds!

## References

* [puterman1994], Chapter 8, for average-reward optimality equations and Relative Value Iteration.
* [hernandezlerma1996], Chapter 5, for general measurable-space ACOE under Doeblin minorization.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMDP

/-! ### Span seminorm on `BoundedMeasurable S` -/

section SpanNorm

variable {S : Type*} [MeasurableSpace S]

/-- Span seminorm `sp(f) = sup_s f(s) - inf_s f(s)` on `BoundedMeasurable S`. -/
noncomputable def spanNorm (f : BoundedMeasurable S) : ℝ :=
  sSup (Set.range f) - sInf (Set.range f)

theorem bddAbove_range_BM (f : BoundedMeasurable S) : BddAbove (Set.range f) :=
  ⟨‖f‖, by rintro _ ⟨s, rfl⟩; exact (abs_le.mp (f.abs_apply_le_norm s)).2⟩

theorem bddBelow_range_BM (f : BoundedMeasurable S) : BddBelow (Set.range f) :=
  ⟨-‖f‖, by rintro _ ⟨s, rfl⟩; exact (abs_le.mp (f.abs_apply_le_norm s)).1⟩

theorem sub_le_spanNorm (f : BoundedMeasurable S) (s t : S) :
    f s - f t ≤ spanNorm f :=
  sub_le_sub (le_csSup (bddAbove_range_BM f) ⟨s, rfl⟩)
    (csInf_le (bddBelow_range_BM f) ⟨t, rfl⟩)

theorem spanNorm_le_iff [Nonempty S] (f : BoundedMeasurable S) {C : ℝ} :
    spanNorm f ≤ C ↔ ∀ s t, f s - f t ≤ C := by
  constructor
  · exact fun h s t ↦ (sub_le_spanNorm f s t).trans h
  · intro h
    have hne : (Set.range f).Nonempty := Set.range_nonempty f
    have h1 : ∀ t, sSup (Set.range f) - f t ≤ C := fun t ↦ by
      have : sSup (Set.range f) ≤ C + f t := csSup_le hne (by
        rintro _ ⟨s, rfl⟩; linarith [h s t])
      linarith
    have : sSup (Set.range f) - C ≤ sInf (Set.range f) := le_csInf hne (by
      rintro _ ⟨t, rfl⟩; linarith [h1 t])
    unfold spanNorm
    linarith

theorem spanNorm_nonneg [Nonempty S] (f : BoundedMeasurable S) : 0 ≤ spanNorm f := by
  obtain ⟨s⟩ := ‹Nonempty S›
  simpa only [sub_self] using sub_le_spanNorm f s s

theorem spanNorm_le_two_mul_norm [Nonempty S] (f : BoundedMeasurable S) :
    spanNorm f ≤ 2 * ‖f‖ :=
  (spanNorm_le_iff f).mpr fun s t ↦ by
    linarith [(abs_le.mp (f.abs_apply_le_norm s)).2, (abs_le.mp (f.abs_apply_le_norm t)).1]

theorem norm_le_spanNorm_of_anchor [Nonempty S] (f : BoundedMeasurable S) {s₀ : S}
    (hs₀ : f s₀ = 0) :
    ‖f‖ ≤ spanNorm f :=
  (BoundedMeasurable.norm_le_iff (spanNorm_nonneg f)).mpr fun s ↦ by
    rw [abs_le]
    constructor
    · have := sub_le_spanNorm f s₀ s; linarith
    · have := sub_le_spanNorm f s s₀; linarith

theorem spanNorm_add_const [Nonempty S] (f : BoundedMeasurable S) (c : ℝ) :
    spanNorm (f + BoundedMeasurable.const S c) = spanNorm f :=
  le_antisymm
    ((spanNorm_le_iff _).mpr fun s t ↦ by
      simp only [BoundedMeasurable.add_apply, BoundedMeasurable.const_apply]
      linarith [sub_le_spanNorm f s t])
    ((spanNorm_le_iff _).mpr fun s t ↦ by
      have := sub_le_spanNorm (f + BoundedMeasurable.const S c) s t
      simp only [BoundedMeasurable.add_apply, BoundedMeasurable.const_apply] at this
      linarith)

theorem spanNorm_eq_zero_iff [Nonempty S] (f : BoundedMeasurable S) :
    spanNorm f = 0 ↔ ∀ s t, f s = f t := by
  constructor
  · intro h s t
    have h1 := sub_le_spanNorm f s t
    have h2 := sub_le_spanNorm f t s
    linarith
  · intro h
    refine le_antisymm ?_ (spanNorm_nonneg f)
    exact (spanNorm_le_iff f).mpr fun s t ↦ by rw [h s t, sub_self]

end SpanNorm

/-! ### Finite-horizon average cost and ACOE verification (`14.37`) -/

section AverageReward

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- Finite-horizon expected average cost `(1 / N) * ∑_{n < N} E_π[c(S_n, A_n)]` under an
arbitrary full-history randomized policy `π` and initial state probability measure `μ`. -/
noncomputable def averageCost
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) (N : ℕ) : ℝ :=
  (N : ℝ)⁻¹ * ∑ n ∈ range N,
    ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ

/-- Undiscounted one-step action value `Q₁(h)(s, a) = c(s, a) + ∫ h(s') dP(s' | s, a)`. -/
noncomputable def undiscountedActionValue (h : BoundedMeasurable S) (s : S) (a : A) : ℝ :=
  M.cost s a + ∫ s', h s' ∂M.transition (s, a)

/-- Undiscounted pointwise Bellman optimality operator
`T₁(h)(s) = inf_{a ∈ Γ(s)} (c(s, a) + ∫ h(s') dP(s' | s, a))`. -/
noncomputable def undiscountedBellmanFun (h : BoundedMeasurable S) (s : S) : ℝ :=
  ParametricOptimization.minimumValue M.admissible (Function.uncurry (M.undiscountedActionValue
    h)) s

/-- A pair `(g, h)` satisfies the Average Cost Optimality Equation (ACOE) pointwise on `S`. -/
def IsACOESolution (g : ℝ) (h : BoundedMeasurable S) : Prop :=
  ∀ s, g + h s = M.undiscountedBellmanFun h s

/-- Uniform Doeblin minorization condition `α ν(B) ≤ P(B | s, a)` for all `(s, a)` and measurable
sets `B`, with `0 < α < 1` and probability measure `ν`. -/
def HasDoeblinMinorization (α : ℝ) (ν : Measure S) : Prop :=
  0 < α ∧ α < 1 ∧ IsProbabilityMeasure ν ∧
    ∀ s a (B : Set S), MeasurableSet B → ENNReal.ofReal α * ν B ≤ M.transition (s, a) B

/-- Exact Doeblin residual probability measure `(1 - α)⁻¹ (P(s, a) - α ν)` and its integral
identity. -/
private theorem doeblin_integral_diff_le_spanNorm
    {α : ℝ} {ν : Measure S} (hD : M.HasDoeblinMinorization α ν)
    (f : BoundedMeasurable S) (s₁ s₂ : S) (a₁ a₂ : A) :
    ∫ s', f s' ∂M.transition (s₁, a₁) - ∫ s', f s' ∂M.transition (s₂, a₂) ≤
      (1 - α) * spanNorm f := by
  obtain ⟨hα0, hα1, hν_prob, hmin⟩ := hD
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  let c : ℝ := sInf (Set.range f)
  let g : BoundedMeasurable S := f - BoundedMeasurable.const S c
  have hg_nn : ∀ s, 0 ≤ g s := fun s ↦ by
    change 0 ≤ f s - sInf (Set.range f)
    linarith [csInf_le (bddBelow_range_BM f) ⟨s, rfl⟩]
  have hg_le : ∀ s, g s ≤ spanNorm f := fun s ↦ by
    change f s - sInf (Set.range f) ≤ sSup (Set.range f) - sInf (Set.range f)
    linarith [le_csSup (bddAbove_range_BM f) ⟨s, rfl⟩]
  have hdiff_eq : ∫ s', f s' ∂M.transition (s₁, a₁) - ∫ s', f s' ∂M.transition (s₂, a₂) =
      ∫ s', g s' ∂M.transition (s₁, a₁) - ∫ s', g s' ∂M.transition (s₂, a₂) := by
    have hshift (s : S) (a : A) :
        ∫ s', g s' ∂M.transition (s, a) = ∫ s', f s' ∂M.transition (s, a) - c := by
      change ∫ s', (f s' - c) ∂M.transition (s, a) = _
      rw [integral_sub (f.integrable _) (integrable_const c)]
      simp
    rw [hshift s₁ a₁, hshift s₂ a₂]
    ring
  rw [hdiff_eq]
  have hsplit (s : S) (a : A) :
      ∫ s', g s' ∂M.transition (s, a) =
        α * ∫ s', g s' ∂ν + ∫ s', g s' ∂(M.transition (s, a) - ENNReal.ofReal α • ν) := by
    have hle : ENNReal.ofReal α • ν ≤ M.transition (s, a) :=
      Measure.le_iff.mpr fun B hB ↦ by
        simpa only [Measure.smul_apply, smul_eq_mul] using hmin s a B hB
    have hfin_α : IsFiniteMeasure (ENNReal.ofReal α • ν) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have hmeas_eq : ENNReal.ofReal α • ν + (M.transition (s, a) - ENNReal.ofReal α • ν) =
        M.transition (s, a) := by
      ext B hB
      rw [Measure.add_apply, Measure.sub_apply hB hle,
        add_tsub_cancel_of_le (hle B)]
    have hfin_rem : IsFiniteMeasure (M.transition (s, a) - ENNReal.ofReal α • ν) :=
      isFiniteMeasure_of_le (M.transition (s, a)) Measure.sub_le
    conv_lhs => rw [← hmeas_eq]
    rw [integral_add_measure ((g.integrable ν).smul_measure ENNReal.ofReal_ne_top)
        (g.integrable _), integral_smul_measure, ENNReal.toReal_ofReal hα0.le, smul_eq_mul]
  rw [hsplit s₁ a₁, hsplit s₂ a₂]
  have hrem_nn (s : S) (a : A) :
      0 ≤ ∫ s', g s' ∂(M.transition (s, a) - ENNReal.ofReal α • ν) :=
    integral_nonneg hg_nn
  have hrem_le (s : S) (a : A) :
      ∫ s', g s' ∂(M.transition (s, a) - ENNReal.ofReal α • ν) ≤ (1 - α) * spanNorm f := by
    have hle : ENNReal.ofReal α • ν ≤ M.transition (s, a) :=
      Measure.le_iff.mpr fun B hB ↦ by
        simpa only [Measure.smul_apply, smul_eq_mul] using hmin s a B hB
    have hfin_α : IsFiniteMeasure (ENNReal.ofReal α • ν) :=
      ⟨by simp [ENNReal.ofReal_lt_top]⟩
    have hfin_rem : IsFiniteMeasure (M.transition (s, a) - ENNReal.ofReal α • ν) :=
      isFiniteMeasure_of_le (M.transition (s, a)) Measure.sub_le
    have hmass : (M.transition (s, a) - ENNReal.ofReal α • ν).real Set.univ = 1 - α := by
      have h1 : (ENNReal.ofReal α • ν) Set.univ = ENNReal.ofReal α := by
        simp [Measure.smul_apply]
      rw [Measure.real_def, Measure.sub_apply MeasurableSet.univ hle, h1, measure_univ,
        ENNReal.toReal_sub_of_le (by
          rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hα1.le) (by simp),
        ENNReal.toReal_one, ENNReal.toReal_ofReal hα0.le]
    calc ∫ s', g s' ∂(M.transition (s, a) - ENNReal.ofReal α • ν)
        ≤ ∫ _s', spanNorm f ∂(M.transition (s, a) - ENNReal.ofReal α • ν) :=
          integral_mono (g.integrable _) (integrable_const _) hg_le
      _ = (M.transition (s, a) - ENNReal.ofReal α • ν).real Set.univ * spanNorm f := by
          simp [smul_eq_mul]
      _ = (1 - α) * spanNorm f := by rw [hmass]
  linarith [hrem_le s₁ a₁, hrem_nn s₂ a₂]

/-- **One-step stage expectation identity along a full-history trajectory.** -/
private theorem stage_integral_next_state
    (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
    [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
    (μ : Measure S) [IsProbabilityMeasure μ] (h : BoundedMeasurable S) (n : ℕ) :
    ∫ ω, h (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ =
      ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂M.stateActionTrajectoryMeasure π μ := by
  let Q := M.stateActionTrajectoryMeasure π μ
  have hmarg : M.stateMarginal π μ (n + 1) = M.transition ∘ₘ M.jointMarginal π μ n :=
    M.stateMarginal_succ π μ n
  have h1 : ∫ ω, h (ω (n + 1)).1 ∂Q = ∫ s', h s' ∂M.stateMarginal π μ (n + 1) := by
    have hm : Measurable (fun ω : ℕ → S × A ↦ (ω (n + 1)).1) :=
      measurable_fst.comp (measurable_pi_apply (n + 1))
    rw [GeneralMDP.stateMarginal, integral_map hm.aemeasurable
      h.stronglyMeasurable.aestronglyMeasurable]
  have h2 : ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂Q =
      ∫ p, (∫ s', h s' ∂M.transition p) ∂M.jointMarginal π μ n := by
    have hm : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
      ((h.stronglyMeasurable.comp_measurable
        (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
    rw [GeneralMDP.jointMarginal, integral_map
      (measurable_pi_apply n).aemeasurable hm.stronglyMeasurable.aestronglyMeasurable]
  rw [h1, h2, hmarg]
  exact integral_bind_kernel M.transition (M.jointMarginal π μ n)
    (h.integrable (M.transition ∘ₘ M.jointMarginal π μ n))

/-- **Canonical ACOE verification and optimality (`14.37`).** On any measurable state space `S`
and action space `A` (with NO ergodicity or compactness assumption needed for verification):
1. If `g + h(s) ≤ c(s, a) + ∫ h dP(s, a)` for all `s` and `a ∈ M.admissible s`, then for every
   admissible full-history randomized policy `π`, every initial probability law `μ`, and every
   horizon `N ≥ 1`, `g - 2 ‖h‖ / N ≤ M.averageCost π μ N`.
2. If a measurable deterministic admissible policy `f` achieves equality
   `g + h(s) = c(s, f s) + ∫ h dP(s, f s)`, then `|M.averageCost (deterministicPolicy f hf) μ N
   - g| ≤ 2 ‖h‖ / N` (hence `Tendsto (M.averageCost (deterministicPolicy f hf) μ) atTop (𝓝 g)`),
   so `f` is gain-optimal over all admissible full-history randomized policies.

Adapted from [puterman1994], Theorem 8.4.1 and [hernandezlerma1996], Theorem 5.2.4: differs from
the sources by proving explicit finite-horizon `2 ‖h‖ / N` bounds directly on Mathlib's
Ionescu–Tulcea trajectory measure. -/
@[main_result, cite puterman1994 "Theorem 8.4.1, average-reward verification" (relation := adapted)]
theorem acoe_verification_and_optimality [BorelSpace A] [PolishSpace A]
    (g : ℝ) (h : BoundedMeasurable S)
    (hle : ∀ s a, a ∈ M.admissible s → g + h s ≤ M.undiscountedActionValue h s a) :
    (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
        [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
        (μ : Measure S) [IsProbabilityMeasure μ] {N : ℕ}, 0 < N →
        M.IsAdmissiblePolicy π →
        g - 2 * ‖h‖ / (N : ℝ) ≤ M.averageCost π μ N) ∧
    (∀ {f : S → A} (hf : Measurable f), (∀ s, f s ∈ M.admissible s) →
        (∀ s, g + h s = M.undiscountedActionValue h s (f s)) →
        ∀ (μ : Measure S) [IsProbabilityMeasure μ],
          (∀ {N : ℕ}, 0 < N →
            |M.averageCost (deterministicPolicy f hf) μ N - g| ≤ 2 * ‖h‖ / (N : ℝ)) ∧
          Tendsto (M.averageCost (deterministicPolicy f hf) μ) atTop (𝓝 g)) := by
  have hstep_le (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
      (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) (n : ℕ) :
      g + ∫ ω, h (ω n).1 ∂M.stateActionTrajectoryMeasure π μ ≤
        ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ +
          ∫ ω, h (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ := by
    let Q := M.stateActionTrajectoryMeasure π μ
    have hc_int : Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2) Q :=
      Integrable.of_bound
        (M.measurable_cost.comp (measurable_pi_apply n)).stronglyMeasurable.aestronglyMeasurable
        M.costBound (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
    have hh_int : Integrable (fun ω : ℕ → S × A ↦ h (ω n).1) Q :=
      Integrable.of_bound
        (h.measurable.comp (measurable_fst.comp
          (measurable_pi_apply n))).stronglyMeasurable.aestronglyMeasurable
        ‖h‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1)
    have hP_int : Integrable (fun ω : ℕ → S × A ↦ ∫ s', h s' ∂M.transition (ω n)) Q := by
      have hm : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
        ((h.stronglyMeasurable.comp_measurable
          (measurable_snd (α := S × A))).integral_kernel_prod_right' (κ := M.transition)).measurable
      exact Integrable.of_bound
        (hm.comp (measurable_pi_apply n)).stronglyMeasurable.aestronglyMeasurable
        ‖h‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using h.abs_integral_le_norm (M.transition (ω n)))
    have hae : ∀ᵐ ω ∂Q, g + h (ω n).1 ≤
        M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n) := by
      filter_upwards [M.ae_admissible_trajectoryMeasure π μ hπ n] with ω hω
      exact hle (ω n).1 (ω n).2 hω
    calc g + ∫ ω, h (ω n).1 ∂Q
        = ∫ ω, (g + h (ω n).1) ∂Q := by
          rw [integral_add (integrable_const g) hh_int]; simp
      _ ≤ ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂Q :=
          integral_mono_ae ((integrable_const g).add hh_int) (hc_int.add hP_int) hae
      _ = ∫ ω, M.cost (ω n).1 (ω n).2 ∂Q + ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂Q :=
          integral_add hc_int hP_int
      _ = ∫ ω, M.cost (ω n).1 (ω n).2 ∂Q + ∫ ω, h (ω (n + 1)).1 ∂Q := by
          rw [M.stage_integral_next_state π μ h n]
  have htele_le (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
      (μ : Measure S) [IsProbabilityMeasure μ] (hπ : M.IsAdmissiblePolicy π) (N : ℕ) :
      (N : ℝ) * g + ∫ ω, h (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ ≤
        (∑ n ∈ range N, ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ) +
          ∫ ω, h (ω N).1 ∂M.stateActionTrajectoryMeasure π μ := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [sum_range_succ]; push_cast
      linarith [ih, hstep_le π μ hπ N]
  have hh_bd (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
      [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
      (μ : Measure S) [IsProbabilityMeasure μ] (n : ℕ) :
      |∫ ω, h (ω n).1 ∂M.stateActionTrajectoryMeasure π μ| ≤ ‖h‖ := by
    have hh_int : Integrable (fun ω : ℕ → S × A ↦ h (ω n).1)
        (M.stateActionTrajectoryMeasure π μ) :=
      Integrable.of_bound
        (h.measurable.comp (measurable_fst.comp
          (measurable_pi_apply n))).stronglyMeasurable.aestronglyMeasurable
        ‖h‖ (Eventually.of_forall fun ω ↦ by
          simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1)
    calc |∫ ω, h (ω n).1 ∂M.stateActionTrajectoryMeasure π μ|
        = ‖∫ ω, h (ω n).1 ∂M.stateActionTrajectoryMeasure π μ‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∫ ω, ‖h (ω n).1‖ ∂M.stateActionTrajectoryMeasure π μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ω, ‖h‖ ∂M.stateActionTrajectoryMeasure π μ :=
          integral_mono hh_int.norm (integrable_const _) fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1
      _ = ‖h‖ := by simp
  constructor
  · intro π _ _ μ _ N hN hπ
    have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have ht := htele_le π μ hπ N
    have h0 := (abs_le.mp (hh_bd π μ 0)).1
    have hN_hi := (abs_le.mp (hh_bd π μ N)).2
    have hsum : (N : ℝ) * g - 2 * ‖h‖ ≤
        ∑ n ∈ range N, ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hNR.le)
    rw [averageCost]
    have hlhs : (N : ℝ)⁻¹ * ((N : ℝ) * g - 2 * ‖h‖) = g - 2 * ‖h‖ / (N : ℝ) := by
      field_simp [hNR.ne']
    linarith
  · intro f hf hmem heq μ _
    let π := deterministicPolicy f hf
    have hπ : M.IsAdmissiblePolicy π := M.isAdmissiblePolicy_deterministicPolicy hf hmem
    have hstep_eq (n : ℕ) :
        g + ∫ ω, h (ω n).1 ∂M.stateActionTrajectoryMeasure π μ =
          ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ +
            ∫ ω, h (ω (n + 1)).1 ∂M.stateActionTrajectoryMeasure π μ := by
      let Q := M.stateActionTrajectoryMeasure π μ
      have hc_int : Integrable (fun ω : ℕ → S × A ↦ M.cost (ω n).1 (ω n).2) Q :=
        Integrable.of_bound
          (M.measurable_cost.comp (measurable_pi_apply n)).stronglyMeasurable.aestronglyMeasurable
          M.costBound (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using M.abs_cost_le_costBound (ω n).1 (ω n).2)
      have hh_int : Integrable (fun ω : ℕ → S × A ↦ h (ω n).1) Q :=
        Integrable.of_bound
          (h.measurable.comp (measurable_fst.comp
            (measurable_pi_apply n))).stronglyMeasurable.aestronglyMeasurable
          ‖h‖ (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_apply_le_norm (ω n).1)
      have hP_int : Integrable (fun ω : ℕ → S × A ↦ ∫ s', h s' ∂M.transition (ω n)) Q := by
        have hm : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
          ((h.stronglyMeasurable.comp_measurable
            (measurable_snd (α := S × A))).integral_kernel_prod_right'
              (κ := M.transition)).measurable
        exact Integrable.of_bound
          (hm.comp (measurable_pi_apply n)).stronglyMeasurable.aestronglyMeasurable
          ‖h‖ (Eventually.of_forall fun ω ↦ by
            simpa only [Real.norm_eq_abs] using h.abs_integral_le_norm (M.transition (ω n)))
      have hjoint : M.jointMarginal π μ n =
          (M.stateMarginal π μ n).compProd (Kernel.deterministic f hf) :=
        M.jointMarginal_stationary_eq_compProd (μ := μ) (Kernel.deterministic f hf) n
      have hQ_int : Integrable (fun p : S × A ↦
          M.cost p.1 p.2 + ∫ s', h s' ∂M.transition p) (M.jointMarginal π μ n) := by
        have hmP : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
          ((h.stronglyMeasurable.comp_measurable
            (measurable_snd (α := S × A))).integral_kernel_prod_right'
              (κ := M.transition)).measurable
        exact Integrable.of_bound
          (M.measurable_cost.add hmP).stronglyMeasurable.aestronglyMeasurable
          (M.costBound + ‖h‖) (Eventually.of_forall fun p ↦ by
            have habs : |M.cost p.1 p.2 + ∫ s', h s' ∂M.transition p| ≤ M.costBound + ‖h‖ :=
              (abs_add_le _ _).trans (add_le_add (M.abs_cost_le_costBound p.1 p.2)
                (h.abs_integral_le_norm (M.transition p)))
            simpa only [Real.norm_eq_abs] using habs)
      have hP_rhs : ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂Q =
          ∫ ω, (g + h (ω n).1) ∂Q := by
        have hl : ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂Q =
            ∫ p : S × A, (M.cost p.1 p.2 + ∫ s', h s' ∂M.transition p)
              ∂M.jointMarginal π μ n := by
          have hmP : Measurable (fun p : S × A ↦ ∫ s', h s' ∂M.transition p) :=
            ((h.stronglyMeasurable.comp_measurable
              (measurable_snd (α := S × A))).integral_kernel_prod_right'
                (κ := M.transition)).measurable
          rw [GeneralMDP.jointMarginal, integral_map (measurable_pi_apply n).aemeasurable
            (M.measurable_cost.add hmP).stronglyMeasurable.aestronglyMeasurable]
        have hr : ∫ ω, (g + h (ω n).1) ∂Q = ∫ s : S, (g + h s) ∂M.stateMarginal π μ n := by
          have hm : Measurable (fun ω : ℕ → S × A ↦ (ω n).1) :=
            measurable_fst.comp (measurable_pi_apply n)
          have hmg : Measurable (fun s : S ↦ g + h s) := measurable_const.add h.measurable
          exact (integral_map (μ := Q) (φ := fun ω : ℕ → S × A ↦ (ω n).1)
            (f := fun s : S ↦ g + h s) hm.aemeasurable
            hmg.stronglyMeasurable.aestronglyMeasurable).symm
        rw [hl, hr, hjoint]
        have hcomp_int : Integrable (fun p : S × A ↦
            M.cost p.1 p.2 + ∫ s', h s' ∂M.transition p)
            ((M.stateMarginal π μ n).compProd (Kernel.deterministic f hf)) := by
          rwa [← hjoint]
        rw [Measure.integral_compProd hcomp_int]
        refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
        dsimp only
        rw [Kernel.deterministic_apply, integral_dirac]
        exact (heq s).symm
      calc g + ∫ ω, h (ω n).1 ∂Q
          = ∫ ω, (g + h (ω n).1) ∂Q := by
            rw [integral_add (integrable_const g) hh_int]; simp
        _ = ∫ ω, (M.cost (ω n).1 (ω n).2 + ∫ s', h s' ∂M.transition (ω n)) ∂Q := hP_rhs.symm
        _ = ∫ ω, M.cost (ω n).1 (ω n).2 ∂Q + ∫ ω, (∫ s', h s' ∂M.transition (ω n)) ∂Q :=
            integral_add hc_int hP_int
        _ = ∫ ω, M.cost (ω n).1 (ω n).2 ∂Q + ∫ ω, h (ω (n + 1)).1 ∂Q := by
            rw [M.stage_integral_next_state π μ h n]
    have htele_eq (N : ℕ) :
        (N : ℝ) * g + ∫ ω, h (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ =
          (∑ n ∈ range N, ∫ ω, M.cost (ω n).1 (ω n).2 ∂M.stateActionTrajectoryMeasure π μ) +
            ∫ ω, h (ω N).1 ∂M.stateActionTrajectoryMeasure π μ := by
      induction N with
      | zero => simp
      | succ N ih =>
        rw [sum_range_succ]; push_cast
        linarith [ih, hstep_eq N]
    have hbd_N : ∀ {N : ℕ}, 0 < N → |M.averageCost π μ N - g| ≤ 2 * ‖h‖ / (N : ℝ) :=
      fun {N} hN ↦ by
        have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
        have ht := htele_eq N
        have hdiff : M.averageCost π μ N - g =
            (∫ ω, h (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ -
              ∫ ω, h (ω N).1 ∂M.stateActionTrajectoryMeasure π μ) / (N : ℝ) := by
          rw [averageCost]
          field_simp [hNR.ne']
          linarith
        rw [hdiff, abs_div, abs_of_pos hNR]
        refine div_le_div_of_nonneg_right ?_ hNR.le
        calc |∫ ω, h (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ -
              ∫ ω, h (ω N).1 ∂M.stateActionTrajectoryMeasure π μ|
            ≤ |∫ ω, h (ω 0).1 ∂M.stateActionTrajectoryMeasure π μ| +
              |∫ ω, h (ω N).1 ∂M.stateActionTrajectoryMeasure π μ| := abs_sub _ _
          _ ≤ ‖h‖ + ‖h‖ := add_le_add (hh_bd π μ 0) (hh_bd π μ N)
          _ = 2 * ‖h‖ := by ring
    refine ⟨hbd_N, ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * ‖h‖ / ε)
    refine ⟨max N₀ 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos (le_trans (le_max_right _ _) hn)
    have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hlt : 2 * ‖h‖ / (n : ℝ) < ε := by
      have h1 : 2 * ‖h‖ / ε < (n : ℝ) := lt_of_lt_of_le hN₀
        (by exact_mod_cast le_trans (le_max_left _ _) hn)
      rw [div_lt_iff₀ hnR]
      rw [div_lt_iff₀ hε] at h1
      linarith
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hbd_N hn_pos) hlt

/-! ### Undiscounted Bellman operator, span contraction, and RVI (`14.37`) -/

section CaratheodoryACOE

variable [BorelSpace A] [PolishSpace A]

omit [BorelSpace A] [PolishSpace A] in
theorem undiscountedActionValue_measurable_left (h : BoundedMeasurable S) (a : A) :
    Measurable (fun s ↦ M.undiscountedActionValue h s a) := by
  have hcost : Measurable (fun s ↦ M.cost s a) :=
    M.measurable_cost.comp (measurable_id.prodMk measurable_const)
  have hint : Measurable (fun s ↦ ∫ s', h s' ∂M.transition (s, a)) :=
    ((h.stronglyMeasurable.comp_measurable
      (measurable_snd (α := S × A))).integral_kernel_prod_right'
        (κ := M.transition)).measurable.comp (measurable_id.prodMk measurable_const)
  exact hcost.add hint

omit [BorelSpace A] [PolishSpace A] in
theorem continuous_undiscountedActionValue_right (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (h : BoundedMeasurable S) (s : S) :
    Continuous (M.undiscountedActionValue h s) :=
  (hcost_cont s).add (hker h s)

omit [BorelSpace A] [PolishSpace A] in
theorem abs_undiscountedActionValue_le (h : BoundedMeasurable S) (s : S) (a : A) :
    |M.undiscountedActionValue h s a| ≤ M.costBound + ‖h‖ :=
  calc |M.undiscountedActionValue h s a|
      ≤ |M.cost s a| + |∫ s', h s' ∂M.transition (s, a)| := abs_add_le _ _
    _ ≤ M.costBound + ‖h‖ := add_le_add (M.abs_cost_le_costBound s a)
        (h.abs_integral_le_norm (M.transition (s, a)))

/-- Undiscounted Bellman optimality operator `T₁` on `BoundedMeasurable S`. -/
noncomputable def undiscountedBellmanBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (h : BoundedMeasurable S) : BoundedMeasurable S where
  toFun := M.undiscountedBellmanFun h
  measurable_toFun := by
    let := TopologicalSpace.upgradeIsCompletelyMetrizable A
    exact ParametricOptimization.measurable_minimumValue M.isCompact_admissible
      M.nonempty_admissible M.isEffrosMeasurable_admissible
      (M.undiscountedActionValue_measurable_left h)
      (M.continuous_undiscountedActionValue_right hcost_cont hker h)
  exists_bound := by
    refine ⟨M.costBound + ‖h‖, fun s ↦ ?_⟩
    have hc : ContinuousOn (M.undiscountedActionValue h s) (M.admissible s) :=
      (M.continuous_undiscountedActionValue_right hcost_cont hker h s).continuousOn
    rw [abs_le]
    refine ⟨le_csInf ((M.nonempty_admissible s).image _) ?_, ?_⟩
    · rintro _ ⟨b, _, rfl⟩
      exact (abs_le.mp (M.abs_undiscountedActionValue_le h s b)).1
    · obtain ⟨b, hb⟩ := M.nonempty_admissible s
      exact (csInf_le ((M.isCompact_admissible s).image_of_continuousOn hc).bddBelow
        ⟨b, hb, rfl⟩).trans (abs_le.mp (M.abs_undiscountedActionValue_le h s b)).2

@[simp] theorem undiscountedBellmanBM_apply (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (h : BoundedMeasurable S) (s : S) :
    M.undiscountedBellmanBM hcost_cont hker h s = M.undiscountedBellmanFun h s := rfl

theorem undiscountedBellmanBM_add_const (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (h : BoundedMeasurable S) (c : ℝ) :
    M.undiscountedBellmanBM hcost_cont hker (h + BoundedMeasurable.const S c) =
      M.undiscountedBellmanBM hcost_cont hker h + BoundedMeasurable.const S c := by
  ext s
  have hQ (a : A) :
      M.undiscountedActionValue (h + BoundedMeasurable.const S c) s a =
        M.undiscountedActionValue h s a + c := by
    simp only [undiscountedActionValue, BoundedMeasurable.add_apply, BoundedMeasurable.const_apply]
    rw [integral_add (h.integrable _) (integrable_const c)]
    simp; ring
  have hc : ContinuousOn (M.undiscountedActionValue h s) (M.admissible s) :=
    (M.continuous_undiscountedActionValue_right hcost_cont hker h s).continuousOn
  obtain ⟨a₀, ha₀, hmin⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hc
  have hm : M.undiscountedBellmanFun h s = M.undiscountedActionValue h s a₀ :=
    (show IsLeast ((M.undiscountedActionValue h s) '' M.admissible s)
        (M.undiscountedActionValue h s a₀) from
      ⟨⟨a₀, ha₀, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmin hb⟩).csInf_eq
  have hm' : M.undiscountedBellmanFun (h + BoundedMeasurable.const S c) s =
      M.undiscountedActionValue h s a₀ + c :=
    (show IsLeast ((M.undiscountedActionValue (h + BoundedMeasurable.const S c) s) ''
        M.admissible s) (M.undiscountedActionValue h s a₀ + c) from
      ⟨⟨a₀, ha₀, hQ a₀⟩, by
        rintro _ ⟨b, hb, rfl⟩; rw [hQ b]; exact add_le_add_left (hmin hb) c⟩).csInf_eq
  simp only [undiscountedBellmanBM_apply, BoundedMeasurable.add_apply,
    BoundedMeasurable.const_apply, hm, hm']

/-- **Span contraction of the undiscounted Bellman operator under Doeblin minorization (`14.37`).**
On arbitrary measurable state spaces `S` and Polish Borel action spaces `A`, if `M` satisfies
uniform Doeblin minorization `α ν ≤ P(· | s, a)` with `0 < α < 1`, then
`spanNorm (T₁ v - T₁ w) ≤ (1 - α) * spanNorm (v - w)`.

Adapted from [hernandezlerma1996], Theorem 5.4.3 and [puterman1994], Theorem 8.5.2: differs from
the sources by proving the exact `(1 - α)` span contraction directly on `BoundedMeasurable S`. -/
@[main_result, cite hernandezlerma1996 "Theorem 5.4.3, span contraction" (relation := adapted)]
theorem undiscounted_bellman_span_contracting [Nonempty S]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {α : ℝ} {ν : Measure S} (hD : M.HasDoeblinMinorization α ν)
    (v w : BoundedMeasurable S) :
    spanNorm (M.undiscountedBellmanBM hcost_cont hker v -
        M.undiscountedBellmanBM hcost_cont hker w) ≤
      (1 - α) * spanNorm (v - w) := by
  refine (spanNorm_le_iff _).mpr fun s t ↦ ?_
  have hcv : ContinuousOn (M.undiscountedActionValue v s) (M.admissible s) :=
    (M.continuous_undiscountedActionValue_right hcost_cont hker v s).continuousOn
  have hcw : ContinuousOn (M.undiscountedActionValue w s) (M.admissible s) :=
    (M.continuous_undiscountedActionValue_right hcost_cont hker w s).continuousOn
  have hcvt : ContinuousOn (M.undiscountedActionValue v t) (M.admissible t) :=
    (M.continuous_undiscountedActionValue_right hcost_cont hker v t).continuousOn
  have hcwt : ContinuousOn (M.undiscountedActionValue w t) (M.admissible t) :=
    (M.continuous_undiscountedActionValue_right hcost_cont hker w t).continuousOn
  obtain ⟨as, has, hmins⟩ := (M.isCompact_admissible s).exists_isMinOn (M.nonempty_admissible s) hcw
  obtain ⟨at_, hat_, hmint⟩ := (M.isCompact_admissible t).exists_isMinOn
    (M.nonempty_admissible t) hcvt
  have hms : M.undiscountedBellmanFun w s = M.undiscountedActionValue w s as :=
    (show IsLeast ((M.undiscountedActionValue w s) '' M.admissible s)
        (M.undiscountedActionValue w s as) from
      ⟨⟨as, has, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmins hb⟩).csInf_eq
  have hmt : M.undiscountedBellmanFun v t = M.undiscountedActionValue v t at_ :=
    (show IsLeast ((M.undiscountedActionValue v t) '' M.admissible t)
        (M.undiscountedActionValue v t at_) from
      ⟨⟨at_, hat_, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hmint hb⟩).csInf_eq
  have h1 : M.undiscountedBellmanFun v s - M.undiscountedBellmanFun w s ≤
      ∫ s', (v - w) s' ∂M.transition (s, as) := by
    have hle := csInf_le ((M.isCompact_admissible s).image_of_continuousOn hcv).bddBelow
      ⟨as, has, rfl⟩
    have hsub : M.undiscountedActionValue v s as - M.undiscountedActionValue w s as =
        ∫ s', (v - w) s' ∂M.transition (s, as) := by
      simp only [undiscountedActionValue]
      rw [show (fun s' ↦ (v - w) s') = fun s' ↦ v s' - w s' from rfl,
        integral_sub (v.integrable _) (w.integrable _)]
      ring
    change M.undiscountedBellmanFun v s ≤ M.undiscountedActionValue v s as at hle
    linarith [hms]
  have h2 : M.undiscountedBellmanFun w t - M.undiscountedBellmanFun v t ≤
      -(∫ s', (v - w) s' ∂M.transition (t, at_)) := by
    have hle := csInf_le ((M.isCompact_admissible t).image_of_continuousOn hcwt).bddBelow
      ⟨at_, hat_, rfl⟩
    have hsub : M.undiscountedActionValue w t at_ - M.undiscountedActionValue v t at_ =
        -(∫ s', (v - w) s' ∂M.transition (t, at_)) := by
      simp only [undiscountedActionValue]
      rw [show (fun s' ↦ (v - w) s') = fun s' ↦ v s' - w s' from rfl,
        integral_sub (v.integrable _) (w.integrable _)]
      ring
    change M.undiscountedBellmanFun w t ≤ M.undiscountedActionValue w t at_ at hle
    linarith [hmt]
  have hdoeb := M.doeblin_integral_diff_le_spanNorm hD (v - w) s t as at_
  simp only [BoundedMeasurable.sub_apply, undiscountedBellmanBM_apply]
  linarith

/-- **Gain uniqueness for bounded ACOE solutions (`14.37`).** Any two bounded measurable solutions
`(g₁, h₁)` and `(g₂, h₂)` of the ACOE satisfy `g₁ = g₂`.

Adapted from [puterman1994], Theorem 8.4.1: differs from the source by proving uniqueness directly
from `acoe_verification_and_optimality` and measurable Berge selection on arbitrary measurable
state spaces `S`. -/
@[main_result, cite puterman1994 "Theorem 8.4.1, gain uniqueness" (relation := adapted)]
theorem acoe_gain_uniqueness [Nonempty S]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {g₁ g₂ : ℝ} {h₁ h₂ : BoundedMeasurable S}
    (hs₁ : M.IsACOESolution g₁ h₁) (hs₂ : M.IsACOESolution g₂ h₂) :
    g₁ = g₂ := by
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  have hle_gain (g₁ g₂ : ℝ) (h₁ h₂ : BoundedMeasurable S)
      (hs₁ : M.IsACOESolution g₁ h₁) (hs₂ : M.IsACOESolution g₂ h₂) : g₁ ≤ g₂ := by
    have hle₁ : ∀ s a, a ∈ M.admissible s → g₁ + h₁ s ≤ M.undiscountedActionValue h₁ s a :=
      fun s a ha ↦ by
        rw [hs₁ s]
        exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
          (M.continuous_undiscountedActionValue_right hcost_cont hker h₁ s).continuousOn).bddBelow
          ⟨a, ha, rfl⟩
    obtain ⟨f, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
      M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
      (M.undiscountedActionValue_measurable_left h₂)
      (M.continuous_undiscountedActionValue_right hcost_cont hker h₂)
    obtain ⟨s₀⟩ := ‹Nonempty S›
    let μ : Measure S := Measure.dirac s₀
    have : IsProbabilityMeasure μ := Measure.dirac.isProbabilityMeasure
    have hv1 {N : ℕ} (hN : 0 < N) := (M.acoe_verification_and_optimality g₁ h₁ hle₁).1
      (deterministicPolicy f hf) μ (N := N) hN
      (M.isAdmissiblePolicy_deterministicPolicy hf fun s ↦ (hmin s).1)
    have heq₂ : ∀ s, g₂ + h₂ s = M.undiscountedActionValue h₂ s (f s) :=
      fun s ↦ (hs₂ s).trans (hmin s).2.symm
    have hv2 := ((M.acoe_verification_and_optimality g₂ h₂ fun s a ha ↦ by
        rw [hs₂ s]
        exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
          (M.continuous_undiscountedActionValue_right hcost_cont hker h₂ s).continuousOn).bddBelow
          ⟨a, ha, rfl⟩).2 hf (fun s ↦ (hmin s).1) heq₂ μ).2
    have hlim : Tendsto (fun N : ℕ ↦ g₁ - 2 * ‖h₁‖ / (N : ℝ)) atTop (𝓝 g₁) := by
      have h0 : Tendsto (fun N : ℕ ↦ 2 * ‖h₁‖ / (N : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa only [sub_zero] using tendsto_const_nhds.sub h0
    exact le_of_tendsto_of_tendsto hlim hv2
      (eventually_atTop.mpr ⟨1, fun N hN ↦ hv1 hN⟩)
  exact le_antisymm (hle_gain g₁ g₂ h₁ h₂ hs₁ hs₂) (hle_gain g₂ g₁ h₂ h₁ hs₂ hs₁)

/-- **Bias uniqueness up to an additive constant under Doeblin minorization (`14.37`).** If `M`
satisfies uniform Doeblin minorization, any two bounded measurable ACOE solutions `(g₁, h₁)` and
`(g₂, h₂)` satisfy `g₁ = g₂` and `h₁ s - h₂ s = h₁ t - h₂ t` for all `s, t ∈ S`.

Adapted from [hernandezlerma1996], Theorem 5.4.3: differs from the source by deducing uniqueness
immediately from the `(1 - α)` span contraction of `T₁`. -/
@[main_result, cite hernandezlerma1996 "Theorem 5.4.3, bias uniqueness" (relation := adapted)]
theorem acoe_bias_uniqueness_under_minorization [Nonempty S]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {α : ℝ} {ν : Measure S} (hD : M.HasDoeblinMinorization α ν)
    {g₁ g₂ : ℝ} {h₁ h₂ : BoundedMeasurable S}
    (hs₁ : M.IsACOESolution g₁ h₁) (hs₂ : M.IsACOESolution g₂ h₂) :
    g₁ = g₂ ∧ ∀ s t, h₁ s - h₂ s = h₁ t - h₂ t := by
  have hg : g₁ = g₂ := M.acoe_gain_uniqueness hcost_cont hker hs₁ hs₂
  subst hg
  have hdiff : M.undiscountedBellmanBM hcost_cont hker h₁ -
      M.undiscountedBellmanBM hcost_cont hker h₂ = h₁ - h₂ := by
    ext s
    simp only [BoundedMeasurable.sub_apply, undiscountedBellmanBM_apply, ← hs₁ s, ← hs₂ s]
    ring
  have hcon := M.undiscounted_bellman_span_contracting hcost_cont hker hD h₁ h₂
  rw [hdiff] at hcon
  have hsp : spanNorm (h₁ - h₂) = 0 :=
    le_antisymm (by nlinarith [hD.1, spanNorm_nonneg (h₁ - h₂)]) (spanNorm_nonneg _)
  exact ⟨rfl, fun s t ↦ by
    simpa only [BoundedMeasurable.sub_apply] using (spanNorm_eq_zero_iff (h₁ - h₂)).mp hsp s t⟩

/-- Anchored Relative Value Iteration (RVI) operator `R(h)(s) = T₁(h)(s) - T₁(h)(s₀)`. -/
noncomputable def rviOperatorBM (hcost_cont : ∀ s, Continuous (M.cost s))
    (hker : M.SetwiseContinuousInAction) (s₀ : S) (h : BoundedMeasurable S) :
    BoundedMeasurable S :=
  M.undiscountedBellmanBM hcost_cont hker h -
    BoundedMeasurable.const S (M.undiscountedBellmanBM hcost_cont hker h s₀)

/-- **ACOE existence, optimal policy, and geometric RVI convergence (`14.37`).**
On arbitrary measurable state spaces `S` and Polish Borel action spaces `A`, under uniform Doeblin
minorization `α ν ≤ P(· | s, a)` (`0 < α < 1`) and any anchor state `s₀ : S`:
1. There exists a unique bounded measurable ACOE solution `(g*, h*)` with `h* s₀ = 0`.
2. There exists a measurable deterministic stationary policy `f*` attaining `g*` for every initial
   probability law `μ` and dominating every admissible full-history randomized policy.
3. RVI iterates `h_n = R^[n] 0` converge geometrically in supremum norm (and span seminorm) to `h*`
   at rate `(1 - α)^n`, and the gain estimate `T₁(h_n)(s₀)` converges geometrically to `g*`.

Adapted from [hernandezlerma1996], Theorem 5.4.3 and [puterman1994], Theorem 8.5.7: differs from
the sources by proving geometric Cauchy convergence directly in `BoundedMeasurable S` via the
`(1 - α)` span contraction without finite-state or Arzelà–Ascoli assumptions. -/
@[main_result, cite hernandezlerma1996 "Theorem 5.4.3, ACOE existence and RVI"
  (relation := adapted)]
theorem acoe_exists_and_rvi_converges [Nonempty S]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    {α : ℝ} {ν : Measure S} (hD : M.HasDoeblinMinorization α ν) (s₀ : S) :
    let T₁ := M.undiscountedBellmanBM hcost_cont hker
    let R := M.rviOperatorBM hcost_cont hker s₀
    ∃ (gstar : ℝ) (hstar : BoundedMeasurable S) (fstar : S → A) (hf : Measurable fstar),
      hstar s₀ = 0 ∧
      M.IsACOESolution gstar hstar ∧
      (∀ s, fstar s ∈ M.admissible s) ∧
      (∀ (μ : Measure S) [IsProbabilityMeasure μ],
        Tendsto (M.averageCost (deterministicPolicy fstar hf) μ) atTop (𝓝 gstar)) ∧
      (∀ (π : ControlledMarkovProcess.StateActionPolicy (S := S) (A := A))
          [IsMarkovKernel π.initial] [∀ n, IsMarkovKernel (π.continuation n)]
          (μ : Measure S) [IsProbabilityMeasure μ] {N : ℕ}, 0 < N →
          M.IsAdmissiblePolicy π →
          gstar - 2 * ‖hstar‖ / (N : ℝ) ≤ M.averageCost π μ N) ∧
      (∀ n : ℕ, spanNorm (R^[n] 0 - hstar) ≤ (1 - α) ^ n * spanNorm hstar) ∧
      (∀ n : ℕ, |T₁ (R^[n] 0) s₀ - gstar| ≤ (1 - α) ^ n * spanNorm hstar) := by
  intro T₁ R
  have h1α_nn : 0 ≤ 1 - α := sub_nonneg.mpr hD.2.1.le
  have h1α_lt : 1 - α < 1 := by linarith [hD.1]
  -- Construct the anchored fixed point directly via geometric Cauchy convergence of `R^[n] 0`
  -- in the Banach space `BoundedMeasurable S` (zero metric instance diamond).
  have hdist_symm (h₁ h₂ : BoundedMeasurable S) : spanNorm (h₁ - h₂) = spanNorm (h₂ - h₁) :=
    le_antisymm
      ((spanNorm_le_iff _).mpr fun s t ↦ by
        have := sub_le_spanNorm (h₂ - h₁) t s
        simp only [BoundedMeasurable.sub_apply] at this ⊢; linarith)
      ((spanNorm_le_iff _).mpr fun s t ↦ by
        have := sub_le_spanNorm (h₁ - h₂) t s
        simp only [BoundedMeasurable.sub_apply] at this ⊢; linarith)
  have hdist_tri (h₁ h₂ h₃ : BoundedMeasurable S) :
      spanNorm (h₁ - h₃) ≤ spanNorm (h₁ - h₂) + spanNorm (h₂ - h₃) :=
    (spanNorm_le_iff _).mpr fun s t ↦ by
      have ha := sub_le_spanNorm (h₁ - h₂) s t
      have hb := sub_le_spanNorm (h₂ - h₃) s t
      simp only [BoundedMeasurable.sub_apply] at ha hb ⊢; linarith
  let hseq : ℕ → BoundedMeasurable S := fun n ↦ R^[n] 0
  have hseq0 (n : ℕ) : hseq n s₀ = 0 := by
    cases n with
    | zero => rfl
    | succ n => simp [hseq, R, rviOperatorBM, Function.iterate_succ_apply']
  have hspan_R (u v : BoundedMeasurable S) :
      spanNorm (R u - R v) ≤ (1 - α) * spanNorm (u - v) := by
    have hsub : R u - R v =
        (T₁ u - T₁ v) + BoundedMeasurable.const S (T₁ v s₀ - T₁ u s₀) := by
      ext s; simp only [R, rviOperatorBM, BoundedMeasurable.sub_apply, BoundedMeasurable.add_apply,
        BoundedMeasurable.const_apply]; ring
    rw [hsub, spanNorm_add_const]
    exact M.undiscounted_bellman_span_contracting hcost_cont hker hD u v
  have hstep_span (n : ℕ) : spanNorm (hseq (n + 1) - hseq n) ≤ (1 - α) ^ n * spanNorm (hseq 1) := by
    induction n with
    | zero => simp [hseq]
    | succ n ih =>
      calc spanNorm (hseq (n + 2) - hseq (n + 1))
          = spanNorm (R (hseq (n + 1)) - R (hseq n)) := by
            simp only [hseq, Function.iterate_succ_apply']
        _ ≤ (1 - α) * spanNorm (hseq (n + 1) - hseq n) := hspan_R _ _
        _ ≤ (1 - α) * ((1 - α) ^ n * spanNorm (hseq 1)) :=
            mul_le_mul_of_nonneg_left ih h1α_nn
        _ = (1 - α) ^ (n + 1) * spanNorm (hseq 1) := by ring
  have hstep_norm (n : ℕ) : ‖hseq (n + 1) - hseq n‖ ≤ (1 - α) ^ n * spanNorm (hseq 1) :=
    (norm_le_spanNorm_of_anchor (hseq (n + 1) - hseq n) (s₀ := s₀)
      (by simp only [BoundedMeasurable.sub_apply, hseq0, sub_self])).trans (hstep_span n)
  have hcauchy : CauchySeq hseq :=
    cauchySeq_of_le_geometric (1 - α) (spanNorm (hseq 1)) h1α_lt fun n ↦ by
      rw [dist_comm, dist_eq_norm, mul_comm]; exact hstep_norm n
  obtain ⟨hstar, hlim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hstar0 : hstar s₀ = 0 := by
    have hpt : Tendsto (fun n ↦ hseq n s₀) atTop (𝓝 (hstar s₀)) := by
      rw [Metric.tendsto_atTop] at hlim ⊢
      intro ε hε; obtain ⟨N, hN⟩ := hlim ε hε
      exact ⟨N, fun n hn ↦ by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt ((hseq n - hstar).abs_apply_le_norm s₀)
          (by simpa only [dist_eq_norm] using hN n hn)⟩
    have hc : Tendsto (fun n ↦ hseq n s₀) atTop (𝓝 0) := by
      simp only [hseq0]; exact tendsto_const_nhds
    exact tendsto_nhds_unique hpt hc
  have hfix : R hstar = hstar := by
    have hsp0 : spanNorm (R hstar - hstar) = 0 := by
      have hbd (n : ℕ) : spanNorm (R hstar - hstar) ≤
          (1 - α) * spanNorm (hstar - hseq n) + spanNorm (hseq (n + 1) - hstar) :=
        (hdist_tri (R hstar) (hseq (n + 1)) hstar).trans
          (add_le_add_left (by
            simpa only [hseq, Function.iterate_succ_apply'] using hspan_R hstar (hseq n)) _)
      have ht_rhs : Tendsto (fun n ↦
          (1 - α) * (2 * ‖hstar - hseq n‖) + 2 * ‖hseq (n + 1) - hstar‖) atTop (𝓝 0) := by
        have h1 : Tendsto (fun n ↦ ‖hseq n - hstar‖) atTop (𝓝 0) :=
          tendsto_iff_norm_sub_tendsto_zero.mp hlim
        have h2 : Tendsto (fun n ↦ ‖hstar - hseq n‖) atTop (𝓝 0) := by
          simpa only [norm_sub_rev] using h1
        have h3 : Tendsto (fun n ↦ ‖hseq (n + 1) - hstar‖) atTop (𝓝 0) :=
          h1.comp (tendsto_add_atTop_nat 1)
        simpa using ((h2.const_mul 2).const_mul (1 - α)).add (h3.const_mul 2)
      refine le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds ht_rhs
        (Eventually.of_forall fun n ↦ (hbd n).trans (add_le_add
          (mul_le_mul_of_nonneg_left (spanNorm_le_two_mul_norm _) h1α_nn)
          (spanNorm_le_two_mul_norm _)))) (spanNorm_nonneg _)
    ext s
    have h0 := (spanNorm_eq_zero_iff (R hstar - hstar)).mp hsp0 s s₀
    simp only [BoundedMeasurable.sub_apply, R, rviOperatorBM, BoundedMeasurable.const_apply,
      sub_self, hstar0] at h0
    change (T₁ hstar) s - (T₁ hstar) s₀ = hstar s
    linarith
  let gstar : ℝ := T₁ hstar s₀
  have hacoe : M.IsACOESolution gstar hstar := fun s ↦ by
    have := congrArg (fun f : BoundedMeasurable S ↦ f s) hfix
    simp only [R, rviOperatorBM, BoundedMeasurable.sub_apply, BoundedMeasurable.const_apply] at this
    change T₁ hstar s₀ + hstar s = T₁ hstar s
    linarith
  let := TopologicalSpace.upgradeIsCompletelyMetrizable A
  obtain ⟨fstar, hf, hmin⟩ := ParametricOptimization.exists_measurable_minimizer
    M.isCompact_admissible M.nonempty_admissible M.isEffrosMeasurable_admissible
    (M.undiscountedActionValue_measurable_left hstar)
    (M.continuous_undiscountedActionValue_right hcost_cont hker hstar)
  have hle_acoe : ∀ s a, a ∈ M.admissible s →
      gstar + hstar s ≤ M.undiscountedActionValue hstar s a :=
    fun s a ha ↦ by
      rw [hacoe s]
      exact csInf_le ((M.isCompact_admissible s).image_of_continuousOn
        (M.continuous_undiscountedActionValue_right hcost_cont hker hstar s).continuousOn).bddBelow
        ⟨a, ha, rfl⟩
  have hvar := M.acoe_verification_and_optimality gstar hstar hle_acoe
  have hdist_iter (n : ℕ) : spanNorm (R^[n] 0 - hstar) ≤ (1 - α) ^ n * spanNorm hstar := by
    induction n with
    | zero =>
      simp only [Function.iterate_zero, id_eq, pow_zero, one_mul]
      simpa only [sub_zero] using (hdist_symm 0 hstar).le
    | succ n ih =>
      calc spanNorm (R^[n + 1] 0 - hstar)
          = spanNorm (R (R^[n] 0) - R hstar) := by rw [Function.iterate_succ_apply', hfix]
        _ ≤ (1 - α) * spanNorm (R^[n] 0 - hstar) := hspan_R _ _
        _ ≤ (1 - α) * ((1 - α) ^ n * spanNorm hstar) := mul_le_mul_of_nonneg_left ih h1α_nn
        _ = (1 - α) ^ (n + 1) * spanNorm hstar := by ring
  have hgain_iter (n : ℕ) : |T₁ (R^[n] 0) s₀ - gstar| ≤ (1 - α) ^ n * spanNorm hstar := by
    set d : BoundedMeasurable S := R^[n] 0 - hstar
    have hd0 : d s₀ = 0 := by
      change (R^[n] 0) s₀ - hstar s₀ = 0
      rw [hseq0 n, hstar0, sub_self]
    have hdn : ‖d‖ ≤ spanNorm d := norm_le_spanNorm_of_anchor d hd0
    have hT_bd : |T₁ (R^[n] 0) s₀ - T₁ hstar s₀| ≤ ‖d‖ := by
      have hcv : ContinuousOn (M.undiscountedActionValue (R^[n] 0) s₀) (M.admissible s₀) :=
        (M.continuous_undiscountedActionValue_right hcost_cont hker (R^[n] 0) s₀).continuousOn
      have hcw : ContinuousOn (M.undiscountedActionValue hstar s₀) (M.admissible s₀) :=
        (M.continuous_undiscountedActionValue_right hcost_cont hker hstar s₀).continuousOn
      obtain ⟨av, hav, hvalv⟩ := (M.isCompact_admissible s₀).exists_isMinOn
        (M.nonempty_admissible s₀) hcv
      obtain ⟨aw, haw, hvalw⟩ := (M.isCompact_admissible s₀).exists_isMinOn
        (M.nonempty_admissible s₀) hcw
      have hmv : M.undiscountedBellmanFun (R^[n] 0) s₀ =
          M.undiscountedActionValue (R^[n] 0) s₀ av :=
        (show IsLeast ((M.undiscountedActionValue (R^[n] 0) s₀) '' M.admissible s₀)
            (M.undiscountedActionValue (R^[n] 0) s₀ av) from
          ⟨⟨av, hav, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalv hb⟩).csInf_eq
      have hmw : M.undiscountedBellmanFun hstar s₀ =
          M.undiscountedActionValue hstar s₀ aw :=
        (show IsLeast ((M.undiscountedActionValue hstar s₀) '' M.admissible s₀)
            (M.undiscountedActionValue hstar s₀ aw) from
          ⟨⟨aw, haw, rfl⟩, by rintro _ ⟨b, hb, rfl⟩; exact hvalw hb⟩).csInf_eq
      have hlev (a : A) (ha : a ∈ M.admissible s₀) :
          M.undiscountedBellmanFun (R^[n] 0) s₀ ≤ M.undiscountedActionValue (R^[n] 0) s₀ a :=
        csInf_le ((M.isCompact_admissible s₀).image_of_continuousOn hcv).bddBelow ⟨a, ha, rfl⟩
      have hlew (a : A) (ha : a ∈ M.admissible s₀) :
          M.undiscountedBellmanFun hstar s₀ ≤ M.undiscountedActionValue hstar s₀ a :=
        csInf_le ((M.isCompact_admissible s₀).image_of_continuousOn hcw).bddBelow ⟨a, ha, rfl⟩
      have hq_bd (a : A) :
          |M.undiscountedActionValue (R^[n] 0) s₀ a - M.undiscountedActionValue hstar s₀ a| ≤
            ‖d‖ := by
        have hsub : M.undiscountedActionValue (R^[n] 0) s₀ a -
            M.undiscountedActionValue hstar s₀ a = ∫ s', d s' ∂M.transition (s₀, a) := by
          simp only [undiscountedActionValue, d]
          rw [show (fun s' ↦ (R^[n] 0 - hstar) s') = fun s' ↦ (R^[n] 0) s' - hstar s' from rfl,
            integral_sub ((R^[n] 0).integrable _) (hstar.integrable _)]
          ring
        rw [hsub]
        exact d.abs_integral_le_norm (M.transition (s₀, a))
      simp only [T₁, undiscountedBellmanBM_apply]
      rw [abs_sub_le_iff]
      exact ⟨by linarith [hlev aw haw, hmw, (abs_sub_le_iff.mp (hq_bd aw)).1],
        by linarith [hlew av hav, hmv, (abs_sub_le_iff.mp (hq_bd av)).2]⟩
    exact hT_bd.trans (hdn.trans (hdist_iter n))
  refine ⟨gstar, hstar, fstar, hf, hstar0, hacoe, fun s ↦ (hmin s).1,
    fun μ _ ↦ (hvar.2 hf (fun s ↦ (hmin s).1) (fun s ↦ (hacoe s).trans (hmin s).2.symm) μ).2,
    fun π _ _ μ _ N hN hπ ↦ hvar.1 π μ hN hπ, hdist_iter, hgain_iter⟩

end CaratheodoryACOE

end AverageReward

end OptimizationDynamics.GeneralMDP
