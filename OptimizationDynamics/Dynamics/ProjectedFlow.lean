/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
public import OptimizationDynamics.Dynamics.MonotoneFlow.ImplicitEuler
import OptimizationDynamics.Dynamics.MonotoneFlow.Integral
public import OptimizationDynamics.Operator.MaximalSum -- shake: keep

/-! # Constructed projected dynamics for continuous monotone fields

The existing maximal-monotone semigroup constructs the constrained trajectory.
Feasible derivatives, normal polarity and orthogonality identify its velocity as
the metric projection of the negative original field onto the native tangent cone.
No global field Lipschitz bound or supplied trajectory is needed.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology InnerProductSpace
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Along a feasible differentiable curve, a normal decomposition of an unconstrained
velocity identifies its metric projection onto the native positive tangent cone. -/
theorem metricProjection_tangent_of_normal_decomposition [CompleteSpace H]
    {C : Set H} (hC : Convex ℝ C) {γ : ℝ → H}
    (hfeasible : ∀ s ≥ (0 : ℝ), γ s ∈ C) {t : ℝ} (ht : 0 < t) {d u n : H}
    (hd : HasDerivAt γ d t) (hn : n ∈ SetValuedOperator.normalCone C (γ t))
    (hu : u = d + n) : metricProjection (posTangentConeAt C (γ t)) u = d := by
  have hx := hfeasible t ht.le
  have hdT : d ∈ posTangentConeAt C (γ t) := by
    apply mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi (ξ := fun r ↦ γ (t + r))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hfeasible (t + r) (by linarith [show (0 : ℝ) < r from hr])
    · exact hd.tendsto_slope_zero_right
  have hmax : IsLocalMax (fun s : ℝ ↦ ⟪n, γ s - γ t⟫_ℝ) t := by
    filter_upwards [Ioi_mem_nhds ht] with s hs
    simpa only [sub_self, inner_zero_right] using
      innerSL_mem_normalCone_iff.mp hn.2 (hfeasible s hs.le)
  have horth : ⟪n, d⟫_ℝ = 0 := hmax.hasDerivAt_eq_zero (by
    simpa only [inner_zero_left, add_zero] using
      (hasDerivAt_const t n).inner ℝ (hd.sub_const (γ t)))
  have hconv : Convex ℝ (posTangentConeAt C (γ t)) := by
    rw [← distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]
    exact convex_distClarkeTangentCone C (γ t)
  have hpolar : innerSL ℝ n ∈ dualClarkeNormalCone C (γ t) :=
    (mem_dualClarkeNormalCone_iff_of_convex hC hx).mpr fun _ hy ↦ hn.2 hy
  have hP := isMetricProjection_metricProjection
    ⟨0, zero_mem_posTangentConeAt_of_mem hx⟩
    (isClosed_posTangentConeAt C (γ t)).isComplete hconv
  apply hP.eq_of_inner_le_zero hdT
  intro w hw
  rw [hu, add_sub_cancel_left, inner_sub_right, horth, sub_zero]
  apply hpolar.2 w
  rwa [distClarkeTangentCone_eq_posTangentConeAt_of_convex hC hx]

private lemma normal_add_field_domain (C : Set H) (F : H → H) :
    ((SetValuedOperator.normalCone C).add (SetValuedOperator.ofFunction F)).domain = C := by
  ext x
  constructor
  · rintro ⟨_, n, hn, _, _, _⟩
    exact hn.1
  · intro hx
    exact ⟨F x, 0, ⟨hx, by simp⟩, F x, rfl, zero_add _⟩

/-- A forward projected solution is feasible, natively locally absolutely continuous,
and has the actual projected-field derivative almost everywhere in positive time. -/
@[expose, folklore]
def IsProjectedSolution (C : Set H) (F : H → H) (γ : ℝ → H) : Prop :=
  (∀ t ≥ (0 : ℝ), γ t ∈ C) ∧
    (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
        HasDerivAt γ (metricProjection (posTangentConeAt C (γ t)) (-F (γ t))) t

/-- The solution predicate retains native feasibility, curve regularity and the explicit
metric-projection equation, rather than a supplied normal-inclusion certificate. -/
theorem isProjectedSolution_iff (C : Set H) (F : H → H) (γ : ℝ → H) :
    IsProjectedSolution C F γ ↔
      (∀ t ≥ (0 : ℝ), γ t ∈ C) ∧
        (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
          ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)),
            HasDerivAt γ (metricProjection (posTangentConeAt C (γ t)) (-F (γ t))) t := Iff.rfl

private lemma projected_mild_spec [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C)
    (hstrong :
      let hA :=
        (SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
          hmono hcont
      ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), ∃ d : H,
        HasDerivAt (fun s ↦ hA.mildEvolution s p) d t ∧
          -d ∈ ((SetValuedOperator.normalCone C).add (SetValuedOperator.ofFunction F))
            (hA.mildEvolution t p)) :
    let hA := (SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
      hmono hcont
    let γ := fun t ↦ hA.mildEvolution t p
    γ 0 = p ∧ IsProjectedSolution C F γ ∧ LipschitzOnWith ‖F p‖₊ γ (Ici 0) := by
  intro hA γ
  have hdom := normal_add_field_domain C F
  have hpdom : p ∈ ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction F)).domain := by rwa [hdom]
  have hpcl := subset_closure hpdom
  have hmem (t : ℝ) (ht : 0 ≤ t) : γ t ∈ C := by
    have hh := hA.mildEvolution_mem_closure_domain hpcl ht
    rwa [hdom, hclosed.closure_eq] at hh
  have hw : F p ∈ ((SetValuedOperator.normalCone C).add (SetValuedOperator.ofFunction F)) p :=
    ⟨0, ⟨hp, by simp⟩, F p, rfl, zero_add _⟩
  refine ⟨hA.mildEvolution_zero hpcl, ⟨hmem, ?_, ?_⟩, hA.lipschitzOnWith_mildEvolution hw⟩
  · intro T hT
    exact hA.absolutelyContinuousOnInterval_mildEvolution hpdom le_rfl hT
  · filter_upwards [hstrong,
      ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ⟨d, hd, hn⟩ ht
    obtain ⟨n, hn, v, hv, heq⟩ := hn
    change v = F (γ t) at hv
    subst v
    have hn' := eq_sub_of_add_eq heq
    have hfield : -F (γ t) = d + n := by rw [hn']; abel
    exact hd.congr_deriv
      (metricProjection_tangent_of_normal_decomposition hconv hmem ht hd hn hfield).symm

/-- **Constructed projected differential-equation solutions from original monotone data.**
A nonempty closed convex constraint and a continuous monotone field construct a global
forward feasible path with native absolute continuity and the actual tangent-projection
velocity a.e. This specializes the normal-cone evolution of [brezis1973]; no global
field Lipschitz bound, supplied path or maximality certificate is assumed. -/
@[main_result, cite brezis1973 "Maximal-monotone evolution with normal cones"
  (relation := specializes)]
theorem exists_projected_dynamical_solution [CompleteSpace H] [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) : ∃ γ : ℝ → H,
      γ 0 = p ∧ IsProjectedSolution C F γ ∧ LipschitzOnWith ‖F p‖₊ γ (Ici 0) := by
  let hA := (SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
    hmono hcont
  refine ⟨fun t ↦ hA.mildEvolution t p, projected_mild_spec hne hclosed hconv hmono hcont hp ?_⟩
  apply hA.mildEvolution_isStrongSolution_ae
  rwa [normal_add_field_domain C F]

/-- An actual projected evolution obtained from the already constructed maximal-monotone
semigroup of the original normal-cone-plus-field graph, as in [brezis1973]. -/
@[expose, cite brezis1973 "Maximal-monotone evolution with normal cones"
  (relation := specializes)]
noncomputable def projectedEvolution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    (t : ℝ) (p : H) : H :=
  ((SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
    hmono hcont).mildEvolution t p

/-- The actual projected evolution has its original initial value, native projected
solution property and a global forward time-Lipschitz bound from the initial field value. -/
theorem projectedEvolution_spec [CompleteSpace H] [FiniteDimensional ℝ H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) :
    let γ := fun t ↦ projectedEvolution hne hclosed hconv hmono hcont t p
    γ 0 = p ∧ IsProjectedSolution C F γ ∧ LipschitzOnWith ‖F p‖₊ γ (Ici 0) := by
  apply projected_mild_spec hne hclosed hconv hmono hcont hp
  apply SetValuedOperator.IsMaximallyMonotone.mildEvolution_isStrongSolution_ae
  rwa [normal_add_field_domain C F]

/-- Actual projected evolutions contract the distance between feasible initial states
on arbitrary real Hilbert spaces, without finite dimension or a field Lipschitz constant.
This specializes the contraction theorem of [brezis1973]. -/
@[main_result, cite brezis1973 "Contraction of maximal-monotone evolution"
  (relation := specializes)]
theorem projectedEvolution_contraction [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p q : H} (hp : p ∈ C) (hq : q ∈ C) (t : ℝ) :
    dist (projectedEvolution hne hclosed hconv hmono hcont t p)
      (projectedEvolution hne hclosed hconv hmono hcont t q) ≤ dist p q := by
  have hp' : p ∈ closure ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction F)).domain := by
    rw [normal_add_field_domain C F, hclosed.closure_eq]
    exact hp
  have hq' : q ∈ closure ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction F)).domain := by
    rw [normal_add_field_domain C F, hclosed.closure_eq]
    exact hq
  exact ((SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
    hmono hcont).dist_mildEvolution_le hp' hq' t

/-- The constructed constrained evolution starts at the original feasible state. -/
theorem projectedEvolution_initial [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) : projectedEvolution hne hclosed hconv hmono hcont 0 p = p := by
  apply SetValuedOperator.IsMaximallyMonotone.mildEvolution_zero
  rw [normal_add_field_domain C F, hclosed.closure_eq]
  exact hp

/-- Feasibility holds at every nonnegative time on arbitrary real Hilbert spaces. -/
theorem projectedEvolution_mem [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) {t : ℝ} (ht : 0 ≤ t) :
    projectedEvolution hne hclosed hconv hmono hcont t p ∈ C := by
  have hp' : p ∈ closure ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction F)).domain := by
    rw [normal_add_field_domain C F, hclosed.closure_eq]
    exact hp
  have hh := ((SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
    hmono hcont).mildEvolution_mem_closure_domain hp' ht
  rwa [normal_add_field_domain C F, hclosed.closure_eq] at hh

/-- Restart of the actual constrained evolution at any two nonnegative elapsed times. -/
theorem projectedEvolution_add [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    projectedEvolution hne hclosed hconv hmono hcont (a + b) p =
      projectedEvolution hne hclosed hconv hmono hcont a
        (projectedEvolution hne hclosed hconv hmono hcont b p) := by
  apply SetValuedOperator.IsMaximallyMonotone.mildEvolution_add
  · rw [normal_add_field_domain C F, hclosed.closure_eq]
    exact hp
  · exact ha
  · exact hb

/-- A variational-inequality equilibrium is stationary under the actual constructed
constrained evolution, without finite dimension or a field Lipschitz constant, as in
[brezis1973]. -/
@[cite brezis1973 "Stationary maximal-monotone trajectories" (relation := specializes)]
theorem projectedEvolution_fixed_of_vi [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : IsVISolution (fun x ↦ innerSL ℝ (F x)) C p) {t : ℝ} (ht : 0 ≤ t) :
    projectedEvolution hne hclosed hconv hmono hcont t p = p := by
  obtain ⟨hpC, hpN⟩ := isVISolution_innerSL_iff_neg_mem_normalCone.mp hp
  rcases ht.eq_or_lt with rfl | ht
  · exact projectedEvolution_initial hne hclosed hconv hmono hcont hpC
  let hA := (SetValuedOperator.isMaximallyMonotone_normalCone hne hclosed hconv).add_of_continuous
    hmono hcont
  have hpdom : p ∈ closure ((SetValuedOperator.normalCone C).add
      (SetValuedOperator.ofFunction F)).domain := by
    rw [normal_add_field_domain C F, hclosed.closure_eq]
    exact hpC
  have hzero : 0 ∈ ((SetValuedOperator.normalCone C).add (SetValuedOperator.ofFunction F)) p :=
    ⟨-F p, ⟨hpC, hpN⟩, F p, rfl, neg_add_cancel _⟩
  have hseq (n : ℕ) : (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] p = p := by
    have hstep : 0 < t / ((n : ℝ) + 1) := div_pos ht (by positivity)
    exact Function.iterate_fixed
      (((hA.isResolvent_eulerStep hstep).apply_eq_self_iff hA.isMonotone hstep).mpr hzero) _
  have hlim := hA.nonlinearExponentialFormula hpdom t
  simp_rw [hseq] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-- The actual projected evolution satisfies its native projected equation a.e. on any
real Hilbert space, with the original initial value, feasibility, local absolute continuity
and time-Lipschitz bound. This is the strong normal-cone evolution of [brezis1973]. -/
@[cite brezis1973 "Strong normal-cone evolution on Hilbert spaces" (relation := specializes)]
theorem projectedEvolution_hilbert_spec [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) :
    let γ := fun t ↦ projectedEvolution hne hclosed hconv hmono hcont t p
    γ 0 = p ∧ IsProjectedSolution C F γ ∧ LipschitzOnWith ‖F p‖₊ γ (Ici 0) := by
  apply projected_mild_spec hne hclosed hconv hmono hcont hp
  apply SetValuedOperator.IsMaximallyMonotone.mildEvolution_hilbert_strong_equation
  rwa [normal_add_field_domain C F]

/-- **Constructed projected differential-equation solutions on arbitrary real Hilbert spaces.**
The original continuous monotone field and closed convex constraint data give an actual
feasible path, native absolute continuity, the tangent-cone metric-projection derivative
a.e., and its time-Lipschitz bound, specializing [brezis1973]. No finite dimension,
field Lipschitz bound, growth bound or supplied trajectory is required. -/
@[main_result, cite brezis1973 "Strong normal-cone evolution on Hilbert spaces"
  (relation := specializes)]
theorem exists_hilbert_projected_dynamical_solution [CompleteSpace H]
    {C : Set H} (hne : C.Nonempty) (hclosed : IsClosed C) (hconv : Convex ℝ C)
    {F : H → H} (hmono : (SetValuedOperator.ofFunction F).IsMonotone) (hcont : Continuous F)
    {p : H} (hp : p ∈ C) : ∃ γ : ℝ → H,
      γ 0 = p ∧ IsProjectedSolution C F γ ∧ LipschitzOnWith ‖F p‖₊ γ (Ici 0) :=
  ⟨fun t ↦ projectedEvolution hne hclosed hconv hmono hcont t p,
    projectedEvolution_hilbert_spec hne hclosed hconv hmono hcont hp⟩

end OptimizationDynamics
