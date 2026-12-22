/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.LinearGrowth
import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Continuation
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance

/-! # Constructed nonautonomous inclusions from original space-time data

A closed space-time graph, nonempty convex fibers and a linear state-growth bound
uniform on each compact time interval construct finite and global forward paths.
The time coordinate is augmented, clamped only inside the field, and proved equal
to the original time along the constructed trajectory.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped Topology

namespace ODE

private lemma clock_eq_time {clock : ℝ → ℝ} {K : NNReal} {a b : ℝ} (hab : a ≤ b)
    (hLip : LipschitzWith K clock) (hinit : clock a = a)
    (hder : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt clock 1 t) :
    EqOn clock id (Icc a b) := by
  have hAC : AbsolutelyContinuousOnInterval (fun t ↦ clock t - t) a b :=
    (hLip.sub LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval
  have hzero : ∀ᵐ t, t ∈ uIcc a b → HasDerivAt (fun r ↦ clock r - r) 0 t := by
    rw [uIcc_of_le hab]
    apply (ae_restrict_iff' measurableSet_Icc).mp
    filter_upwards [hder] with t ht
    exact (ht.fun_sub (hasDerivAt_id t)).congr_deriv (sub_self 1)
  obtain ⟨c, hc⟩ := hAC.const_of_ae_hasDerivAt_zero hzero
  have hca := hc a left_mem_uIcc
  rw [hinit, sub_self] at hca
  intro t ht
  have hct := hc t (by simpa only [uIcc_of_le hab] using ht)
  change clock t = t
  exact sub_eq_zero.mp (hct.trans hca.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **Finite-interval nonautonomous inclusion existence from original space-time data.**
A closed graph, nonempty convex values and a uniform linear state-growth bound on the
requested interval construct an actual locally Lipschitz native AC solution. The clock
is proved to equal the original time; no path, trapping region or solution family is supplied. -/
@[main_result, folklore]
theorem exists_nonautonomous_differential_inclusion_solution
    {F : ℝ → E → Set E} (hne : ∀ t x, (F t x).Nonempty)
    (hconv : ∀ t x, Convex ℝ (F t x))
    (hgraph : IsClosed {q : (ℝ × E) × E | q.2 ∈ F q.1.1 q.1.2})
    {a b : ℝ} (hab : a < b) {C : NNReal}
    (hbound : ∀ t ∈ Icc a b, ∀ x v, v ∈ F t x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖)) (x₀ : E) :
    ∃ γ : ℝ → E, γ a = x₀ ∧ (∃ K : NNReal, LipschitzWith K γ) ∧
      AbsolutelyContinuousOnInterval γ a b ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  let clamp := fun r : ℝ ↦ max a (min b r)
  have hclamp (r : ℝ) : clamp r ∈ Icc a b :=
    ⟨le_max_left _ _, max_le hab.le (min_le_left _ _)⟩
  have hfix {r : ℝ} (hr : r ∈ Icc a b) : clamp r = r := by
    simp only [clamp, min_eq_right hr.2, max_eq_right hr.1]
  let G := fun p : ℝ × E ↦ {v : ℝ × E | v.1 = 1 ∧ v.2 ∈ F (clamp p.1) p.2}
  have hneG (p : ℝ × E) : (G p).Nonempty := by
    obtain ⟨v, hv⟩ := hne (clamp p.1) p.2
    exact ⟨(1, v), rfl, hv⟩
  have hconvG (p : ℝ × E) : Convex ℝ (G p) := by
    intro u hu v hv α β hα hβ hsum
    refine ⟨?_, hconv (clamp p.1) p.2 hu.2 hv.2 hα hβ hsum⟩
    change α * u.1 + β * v.1 = 1
    simpa only [hu.1, hv.1, mul_one] using hsum
  have hgraphG : IsClosed {q : (ℝ × E) × (ℝ × E) | q.2 ∈ G q.1} := by
    have hΦ : Continuous (fun q : (ℝ × E) × (ℝ × E) ↦
        ((clamp q.1.1, q.1.2), q.2.2)) := by
      dsimp only [clamp]
      fun_prop
    exact (isClosed_eq (continuous_fst.comp continuous_snd) continuous_const).inter
      (hgraph.preimage hΦ)
  have hboundG (p v : ℝ × E) (hv : v ∈ G p) :
      ‖v‖ ≤ ((C + 1 : NNReal) : ℝ) * (1 + ‖p‖) := by
    rw [Prod.norm_def, hv.1, norm_one]
    change max 1 ‖v.2‖ ≤ ((C : ℝ) + 1) * (1 + ‖p‖)
    apply max_le
    · nlinarith [C.coe_nonneg, norm_nonneg p]
    · have hsnd : ‖p.2‖ ≤ ‖p‖ := by rw [Prod.norm_def]; exact le_max_right _ _
      calc ‖v.2‖ ≤ (C : ℝ) * (1 + ‖p.2‖) := hbound _ (hclamp p.1) _ _ hv.2
        _ ≤ (C : ℝ) * (1 + ‖p‖) :=
          mul_le_mul_of_nonneg_left (add_le_add_right hsnd 1) C.coe_nonneg
        _ ≤ ((C : ℝ) + 1) * (1 + ‖p‖) := by nlinarith [norm_nonneg p]
  have hG := isMarchaudMap_of_isClosed_graph hneG hconvG hgraphG hboundG
  obtain ⟨Γ, hΓa, ⟨K, hLip⟩, _, _, hΓder⟩ :=
    exists_linear_growth_differential_inclusion_solution hG.upperHemicontinuous hneG hG.isClosed
      hconvG hboundG hab (a, x₀)
  have hclockLip := (LipschitzWith.prod_fst : LipschitzWith 1 (Prod.fst : ℝ × E → ℝ)).comp hLip
  have hstateLip := (LipschitzWith.prod_snd : LipschitzWith 1 (Prod.snd : ℝ × E → E)).comp hLip
  have hclockDer : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt (fun r ↦ (Γ r).1) 1 t := by
    filter_upwards [hΓder] with t ⟨v, hd, hv⟩
    have hp := (ContinuousLinearMap.fst ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd
    change HasDerivAt (fun r ↦ (Γ r).1) v.1 t at hp
    rwa [hv.1] at hp
  have hclock := clock_eq_time hab.le hclockLip (congrArg Prod.fst hΓa) hclockDer
  refine ⟨fun t ↦ (Γ t).2, congrArg Prod.snd hΓa, ⟨_, hstateLip⟩,
    hstateLip.lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩
  filter_upwards [hΓder, ae_restrict_mem (μ := volume) measurableSet_Icc] with t ⟨v, hd, hv⟩ ht
  refine ⟨v.2, ?_, ?_⟩
  · exact
      (ContinuousLinearMap.snd ℝ ℝ E).hasFDerivAt.comp_hasDerivAt t hd
  · have hm := hv.2
    change v.2 ∈ F (clamp (Γ t).1) (Γ t).2 at hm
    have hc : (Γ t).1 = t := hclock ht
    rw [hc, hfix ht] at hm
    exact hm

/-- **Global forward nonautonomous inclusion existence with locally uniform linear growth.**
Original closed space-time graphs and nonempty convex values construct an actual global
forward solution when every compact time interval has a uniform linear state-growth
coefficient. No coefficient uniform on the whole time line is required. -/
@[main_result, folklore]
theorem exists_global_nonautonomous_differential_inclusion_solution
    {F : ℝ → E → Set E} (hne : ∀ t x, (F t x).Nonempty)
    (hconv : ∀ t x, Convex ℝ (F t x))
    (hgraph : IsClosed {q : (ℝ × E) × E | q.2 ∈ F q.1.1 q.1.2})
    (hgrowth : ∀ a b : ℝ, ∃ C : NNReal,
      ∀ t ∈ Icc a b, ∀ x v, v ∈ F t x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (s : ℝ) (x₀ : E) :
    ∃ γ : ℝ → E, γ s = x₀ ∧
      (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) := by
  apply global_differential_inclusion_existence_of_unit_existence F s x₀
  intro k y
  obtain ⟨C, hC⟩ := hgrowth (s + k) (s + (k + 1 : ℕ))
  obtain ⟨γ, hγ, hLip, _, hder⟩ := exists_nonautonomous_differential_inclusion_solution
    hne hconv hgraph (by push_cast; linarith) hC y
  exact ⟨γ, hγ, hLip, hder⟩

/-- An actual nonautonomous trajectory selected after public proved global existence. -/
@[expose, folklore]
noncomputable def nonautonomousDifferentialInclusionSolution
    {F : ℝ → E → Set E} (hne : ∀ t x, (F t x).Nonempty)
    (hconv : ∀ t x, Convex ℝ (F t x))
    (hgraph : IsClosed {q : (ℝ × E) × E | q.2 ∈ F q.1.1 q.1.2})
    (hgrowth : ∀ a b : ℝ, ∃ C : NNReal,
      ∀ t ∈ Icc a b, ∀ x v, v ∈ F t x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (s : ℝ) (x₀ : E) : ℝ → E :=
  (exists_global_nonautonomous_differential_inclusion_solution hne hconv hgraph hgrowth s x₀).choose

/-- The actual selected nonautonomous path has its prescribed initial value, native local
absolute continuity, finite-horizon Lipschitz bounds and the original space-time inclusion. -/
theorem nonautonomousDifferentialInclusionSolution_spec
    {F : ℝ → E → Set E} (hne : ∀ t x, (F t x).Nonempty)
    (hconv : ∀ t x, Convex ℝ (F t x))
    (hgraph : IsClosed {q : (ℝ × E) × E | q.2 ∈ F q.1.1 q.1.2})
    (hgrowth : ∀ a b : ℝ, ∃ C : NNReal,
      ∀ t ∈ Icc a b, ∀ x v, v ∈ F t x → ‖v‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (s : ℝ) (x₀ : E) :
    let γ := nonautonomousDifferentialInclusionSolution hne hconv hgraph hgrowth s x₀
    γ s = x₀ ∧ (∀ T ≥ s, AbsolutelyContinuousOnInterval γ s T) ∧
      (∀ T ≥ s, ∃ K : NNReal, LipschitzOnWith K γ (Icc s T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici s), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t) :=
  (exists_global_nonautonomous_differential_inclusion_solution
    hne hconv hgraph hgrowth s x₀).choose_spec

end ODE
