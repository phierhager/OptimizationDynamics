/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/GlobalLipschitzODE.lean and
PaperLib/Analysis/ODE/GlobalLipschitzFlow.lean, formal-papers commit
6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026aa], [paperlib2026ab]).
Changes: one shared existence construction, standard integral curves and bundled
flows, nonautonomous skew products and forward-invariant semiflow restrictions.
-/

module

public import Mathlib.Dynamics.Flow
import Mathlib.Analysis.ODE.Transform
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.ODE.Evolution -- shake: keep

/-! # Constructed global flows, semiflows and nonautonomous skew products -/

@[expose] public section

open Set Filter Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a : E → E} {K : NNReal}

/-- The autonomous specialization of actual evolution has the group law. This
differs from [paperlib2026ab] by using the single shared time-dependent existence
construction and standard integral-curve time translation. -/
@[cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzEvolution_autonomous_add (ha : LipschitzWith K a)
    (s t : ℝ) (x : E) :
    globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x (s + t) =
      globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0
        (globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x t) s := by
  have hshift := (globalLipschitzEvolution_isIntegralCurve (fun _ ↦ ha)
    (fun _ ↦ continuous_const) 0 x).comp_add t
  have hh := globalLipschitzEvolution_eq (fun _ ↦ ha) (fun _ ↦ continuous_const)
    (t₀ := 0)
    (x₀ := globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x t)
    (by simp only [Function.comp_apply, zero_add]) hshift
  exact congrFun hh s

/-- A globally Lipschitz vector field constructs an actual continuous global
flow on a real Banach space. This differs from [paperlib2026ab] by packaging the
shared evolution in the existing `Flow` type, with no second existence engine. -/
@[cite paperlib2026ab (relation := adapted)]
noncomputable def globalLipschitzFlow (ha : LipschitzWith K a) : Flow ℝ E where
  toFun t x := globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x t
  cont' := globalLipschitzEvolution_continuous (fun _ ↦ ha) (fun _ ↦ continuous_const) 0
  map_add' s t x := globalLipschitzEvolution_autonomous_add ha s t x
  map_zero' x := globalLipschitzEvolution_initial (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x

/-- Every orbit of the actual bundled flow solves the original vector field
globally. This differs from [paperlib2026ab] by certifying the constructed standard
flow directly with the existing integral-curve predicate. -/
@[main_result, cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzFlow_isIntegralCurve (ha : LipschitzWith K a) (x : E) :
    IsIntegralCurve (fun t ↦ globalLipschitzFlow ha t x) (fun _ ↦ a) :=
  globalLipschitzEvolution_isIntegralCurve (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x

/-- The standard bundled global flow retains the spatial Grönwall estimate. -/
theorem globalLipschitzFlow_dist_le (ha : LipschitzWith K a) (t : ℝ) (x y : E) :
    dist (globalLipschitzFlow ha t x) (globalLipschitzFlow ha t y) ≤
      dist x y * Real.exp ((K : ℝ) * |t|) := by
  change dist (globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 x t)
    (globalLipschitzEvolution (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 y t) ≤ _
  simpa only [sub_zero] using globalLipschitzEvolution_dist_le
    (fun _ ↦ ha) (fun _ ↦ continuous_const) 0 t x y

/-- The actual global flow fixes every stationary point at every real time. -/
theorem globalLipschitzFlow_fixed_of_zero (ha : LipschitzWith K a) {x : E}
    (hx : a x = 0) (t : ℝ) : globalLipschitzFlow ha t x = x := by
  have hh := globalLipschitzEvolution_eq (fun _ ↦ ha) (fun _ ↦ continuous_const)
    (t₀ := 0) (x₀ := x) rfl (isIntegralCurve_const (fun _ ↦ hx))
  exact (congrFun hh t).symm

/-- Restricting the actual global flow to nonnegative times gives the standard
continuous semiflow type. This differs from [paperlib2026ab] by using `Flow NNReal E`
rather than a parallel semiflow structure. -/
@[cite paperlib2026ab (relation := adapted)]
noncomputable def globalLipschitzSemiflow (ha : LipschitzWith K a) : Flow NNReal E where
  toFun t x := globalLipschitzFlow ha (t : ℝ) x
  cont' := (globalLipschitzFlow ha).cont'.comp
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_add' s t x := by
    change globalLipschitzFlow ha ((s + t : NNReal) : ℝ) x = _
    rw [NNReal.coe_add, Flow.map_add]
  map_zero' x := (globalLipschitzFlow ha).map_zero_apply x

/-- A forward-invariant subset carries an actual semiflow even when it is not
backward invariant. This differs from [paperlib2026ab] by using standard flow
restriction and the existing forward-invariance predicate. -/
@[cite paperlib2026ab (relation := adapted)]
noncomputable def globalLipschitzSemiflowOn (ha : LipschitzWith K a) {C : Set E}
    (hC : IsForwardInvariant (globalLipschitzFlow ha) C) : Flow NNReal C :=
  (globalLipschitzSemiflow ha).restrict (fun t _ hx ↦ hC t.2 hx)

/-- The restricted semiflow evaluates to the actual ambient flow on feasible states. -/
theorem globalLipschitzSemiflowOn_apply (ha : LipschitzWith K a) {C : Set E}
    (hC : IsForwardInvariant (globalLipschitzFlow ha) C) (t : NNReal) (x : C) :
    (globalLipschitzSemiflowOn ha hC t x : E) = globalLipschitzFlow ha (t : ℝ) x := rfl

/-- Constant fields give the actual translation flow. This differs from
[paperlib2026ab] by identifying the shared constructed standard flow by uniqueness. -/
@[cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzFlow_const (c : E) (ha : LipschitzWith K (fun _ : E ↦ c))
    (t : ℝ) (x : E) : globalLipschitzFlow ha t x = x + t • c := by
  have hγ : IsIntegralCurve (fun u : ℝ ↦ x + u • c) (fun _ _ ↦ c) := by
    intro u
    simpa only [one_smul] using ((hasDerivAt_id' u).smul_const c).const_add x
  have hh := globalLipschitzEvolution_eq (fun _ ↦ ha) (fun _ ↦ continuous_const)
    (t₀ := 0) (x₀ := x) (by simp) hγ
  exact (congrFun hh t).symm

/-- Linear scalar fields give the actual exponential flow, including unbounded
field values. This differs from [paperlib2026ab] by reusing the shared constructed
evolution and standard integral curves for the exact witness. -/
@[cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzFlow_smul_id (r : ℝ) (ha : LipschitzWith K (fun y : E ↦ r • y))
    (t : ℝ) (x : E) : globalLipschitzFlow ha t x = Real.exp (r * t) • x := by
  have hγ : IsIntegralCurve (fun u : ℝ ↦ Real.exp (r * u) • x) (fun _ y ↦ r • y) := by
    intro u
    have hexp : HasDerivAt (fun v : ℝ ↦ Real.exp (r * v))
        (Real.exp (r * u) * r) u := by
      simpa only [mul_one] using ((hasDerivAt_id' u).const_mul r).exp
    convert hexp.smul_const x using 1
    change r • (Real.exp (r * u) • x) = (Real.exp (r * u) * r) • x
    rw [smul_smul, mul_comm]
  have hh := globalLipschitzEvolution_eq (fun _ ↦ ha) (fun _ ↦ continuous_const)
    (t₀ := 0) (x₀ := x) (by simp) hγ
  exact (congrFun hh t).symm

variable {f : ℝ → E → E}

/-- A nonautonomous field constructs an actual autonomous skew-product flow on
time and state. This differs from [paperlib2026aa] by packaging the constructed
cocycle and its joint continuity in the existing `Flow` type. No time Lipschitz
bound or bounded forcing assumption is needed. -/
@[cite paperlib2026aa (relation := adapted)]
noncomputable def globalLipschitzSkewFlow (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) : Flow ℝ (ℝ × E) where
  toFun t p := (p.1 + t, globalLipschitzEvolution hLip hcont p.1 p.2 (p.1 + t))
  cont' := by
    have hargs : Continuous (fun q : ℝ × (ℝ × E) ↦
        (q.2.1, q.2.1 + q.1, q.2.2)) := by fun_prop
    have hc : Continuous (fun q : ℝ × (ℝ × E) ↦
        globalLipschitzEvolution hLip hcont q.2.1 q.2.2 (q.2.1 + q.1)) :=
      (globalLipschitzEvolution_continuous_all hLip hcont).comp hargs
    exact (by fun_prop : Continuous (fun q : ℝ × (ℝ × E) ↦ q.2.1 + q.1)).prodMk hc
  map_add' s t p := by
    apply Prod.ext
    · change p.1 + (s + t) = (p.1 + t) + s
      ring
    · change globalLipschitzEvolution hLip hcont p.1 p.2 (p.1 + (s + t)) =
        globalLipschitzEvolution hLip hcont (p.1 + t)
          (globalLipschitzEvolution hLip hcont p.1 p.2 (p.1 + t)) ((p.1 + t) + s)
      rw [globalLipschitzEvolution_cocycle]
      congr 1
      ring
  map_zero' p := by
    apply Prod.ext
    · exact add_zero p.1
    · simpa only [add_zero] using globalLipschitzEvolution_initial hLip hcont p.1 p.2

/-- Every actual skew-product orbit solves the autonomous time-augmented field.
This differs from [paperlib2026aa] by deriving an actual integral curve for the
standard constructed flow, without supplying a cocycle or solution family. -/
@[main_result, cite paperlib2026aa (relation := adapted)]
theorem globalLipschitzSkewFlow_isIntegralCurve (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (p : ℝ × E) :
    IsIntegralCurve (fun t ↦ globalLipschitzSkewFlow hLip hcont t p)
      (fun _ q ↦ (1, f q.1 q.2)) := by
  intro t
  have htime : HasDerivAt (fun u : ℝ ↦ p.1 + u) 1 t :=
    (hasDerivAt_id' t).const_add p.1
  have hstate : HasDerivAt (fun u ↦ globalLipschitzEvolution hLip hcont p.1 p.2 (p.1 + u))
      (f (p.1 + t) (globalLipschitzEvolution hLip hcont p.1 p.2 (p.1 + t))) t := by
    simpa only [Function.comp_def, one_smul] using
      (globalLipschitzEvolution_isIntegralCurve hLip hcont p.1 p.2 (p.1 + t)).scomp t htime
  exact htime.prodMk hstate

end ODE
