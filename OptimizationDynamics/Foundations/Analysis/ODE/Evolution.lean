/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/GlobalLipschitzFlow.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026ab]).
Changes: time-dependent fields, arbitrary initial times, the shared constructed
evolution and integral-curve interfaces, and standard homeomorphisms.
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.GlobalLipschitz
import Mathlib.Analysis.ODE.Gronwall
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Complex.Exponential

/-! # Quantitative and joint continuity of actual global ODE evolution -/

@[expose] public section

open Filter Metric Set Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {f : ℝ → E → E} {K : NNReal}

private theorem integralCurve_dist_le_exp_of_le (hLip : ∀ t, LipschitzWith K (f t))
    {α β : ℝ → E} (hα : IsIntegralCurve α f) (hβ : IsIntegralCurve β f)
    {s t : ℝ} (hst : s ≤ t) :
    dist (α t) (β t) ≤ dist (α s) (β s) * Real.exp ((K : ℝ) * (t - s)) := by
  exact dist_le_of_trajectories_ODE hLip hα.continuous.continuousOn
    (fun u _ ↦ (hα u).hasDerivWithinAt) hβ.continuous.continuousOn
    (fun u _ ↦ (hβ u).hasDerivWithinAt) le_rfl t ⟨hst, le_rfl⟩

/-- Two global integral curves satisfy the two-sided Grönwall bound from any
initial time. This differs from [paperlib2026ab] by allowing a time-dependent
field and sharing the standard integral-curve interface in both time directions. -/
@[cite paperlib2026ab (relation := adapted)]
theorem IsIntegralCurve.dist_le_exp (hLip : ∀ t, LipschitzWith K (f t))
    {α β : ℝ → E} (hα : IsIntegralCurve α f) (hβ : IsIntegralCurve β f) (s t : ℝ) :
    dist (α t) (β t) ≤ dist (α s) (β s) * Real.exp ((K : ℝ) * |t - s|) := by
  rcases le_total s t with hst | hts
  · simpa only [abs_of_nonneg (sub_nonneg.mpr hst)] using
      integralCurve_dist_le_exp_of_le hLip hα hβ hst
  · have hαneg : IsIntegralCurve (fun u ↦ α (-u)) (fun u x ↦ -f (-u) x) := by
      intro u
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hα (-u)).scomp u (hasDerivAt_neg u)
    have hβneg : IsIntegralCurve (fun u ↦ β (-u)) (fun u x ↦ -f (-u) x) := by
      intro u
      simpa only [Function.comp_def, neg_smul, one_smul] using
        (hβ (-u)).scomp u (hasDerivAt_neg u)
    have hh := integralCurve_dist_le_exp_of_le (fun u ↦ (hLip (-u)).neg)
      hαneg hβneg (neg_le_neg hts)
    simpa only [neg_neg, neg_sub_neg, abs_of_nonpos (sub_nonpos.mpr hts), neg_sub] using hh

namespace ODE

variable [CompleteSpace E]

/-- Actual evolution has an exponential spatial bound at every pair of initial
and final times. This differs from [paperlib2026ab] by deriving the estimate for
the constructed time-dependent evolution, without an assumed flow or trajectory. -/
@[main_result, cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzEvolution_dist_le (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (s t : ℝ) (x y : E) :
    dist (globalLipschitzEvolution hLip hcont s x t)
      (globalLipschitzEvolution hLip hcont s y t) ≤
        dist x y * Real.exp ((K : ℝ) * |t - s|) := by
  simpa only [globalLipschitzEvolution_initial] using
    IsIntegralCurve.dist_le_exp hLip
      (globalLipschitzEvolution_isIntegralCurve hLip hcont s x)
      (globalLipschitzEvolution_isIntegralCurve hLip hcont s y) s t

/-- Each actual evolution map is globally Lipschitz in the initial state. -/
theorem globalLipschitzEvolution_lipschitz (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (s t : ℝ) :
    LipschitzWith ⟨Real.exp ((K : ℝ) * |t - s|), Real.exp_nonneg _⟩
      (fun x ↦ globalLipschitzEvolution hLip hcont s x t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (globalLipschitzEvolution hLip hcont s x t)
      (globalLipschitzEvolution hLip hcont s y t) ≤
        Real.exp ((K : ℝ) * |t - s|) * dist x y
    rw [mul_comm]
    exact globalLipschitzEvolution_dist_le hLip hcont s t x y

/-- The actual evolution is jointly continuous in final time and initial state.
This differs from [paperlib2026ab] by allowing time dependence and constructing
the evolution through the shared existence theorem, with no input flow witness. -/
@[cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzEvolution_continuous (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (s : ℝ) :
    Continuous (fun p : ℝ × E ↦ globalLipschitzEvolution hLip hcont s p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (p : ℝ × E) :
      dist (globalLipschitzEvolution hLip hcont s p.2 p.1)
        (globalLipschitzEvolution hLip hcont s x t) ≤
      dist p.2 x * Real.exp ((K : ℝ) * |p.1 - s|) +
        dist (globalLipschitzEvolution hLip hcont s x p.1)
          (globalLipschitzEvolution hLip hcont s x t) :=
    (dist_triangle _ (globalLipschitzEvolution hLip hcont s x p.1) _).trans
      (add_le_add_left (globalLipschitzEvolution_dist_le hLip hcont s p.1 p.2 x) _)
  have hlim₁ : Tendsto (fun p : ℝ × E ↦
      dist p.2 x * Real.exp ((K : ℝ) * |p.1 - s|)) (𝓝 (t, x)) (𝓝 0) := by
    have hc : Continuous (fun p : ℝ × E ↦
        dist p.2 x * Real.exp ((K : ℝ) * |p.1 - s|)) := by fun_prop
    simpa using (hc.continuousAt (x := (t, x))).tendsto
  have hlim₂ : Tendsto (fun p : ℝ × E ↦
      dist (globalLipschitzEvolution hLip hcont s x p.1)
        (globalLipschitzEvolution hLip hcont s x t)) (𝓝 (t, x)) (𝓝 0) := by
    have hc := (globalLipschitzEvolution_isIntegralCurve hLip hcont s x).continuous
    exact tendsto_iff_dist_tendsto_zero.mp
      (hc.continuousAt.comp continuous_fst.continuousAt)
  refine squeeze_zero (fun _ ↦ dist_nonneg) hle ?_
  simpa using hlim₁.add hlim₂

/-- The reverse evolution to time zero is jointly continuous in initial time and
initial state. Spatial stability and the proved inverse law supply the estimate. -/
theorem globalLipschitzEvolution_reverse_continuous (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) :
    Continuous (fun p : ℝ × E ↦ globalLipschitzEvolution hLip hcont p.1 p.2 0) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  let z := globalLipschitzEvolution hLip hcont s x 0
  have hz : globalLipschitzEvolution hLip hcont 0 z s = x :=
    globalLipschitzEvolution_inverse hLip hcont s 0 x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (p : ℝ × E) :
      dist (globalLipschitzEvolution hLip hcont p.1 p.2 0) z ≤
        dist p.2 (globalLipschitzEvolution hLip hcont 0 z p.1) *
          Real.exp ((K : ℝ) * |0 - p.1|) := by
    have hh := globalLipschitzEvolution_dist_le hLip hcont p.1 0 p.2
      (globalLipschitzEvolution hLip hcont 0 z p.1)
    simpa only [globalLipschitzEvolution_inverse] using hh
  have hcurve := (globalLipschitzEvolution_isIntegralCurve hLip hcont 0 z).continuous
  have hc : Continuous (fun p : ℝ × E ↦
      dist p.2 (globalLipschitzEvolution hLip hcont 0 z p.1) *
        Real.exp ((K : ℝ) * |0 - p.1|)) := by fun_prop
  have hlim : Tendsto (fun p : ℝ × E ↦
      dist p.2 (globalLipschitzEvolution hLip hcont 0 z p.1) *
        Real.exp ((K : ℝ) * |0 - p.1|)) (𝓝 (s, x)) (𝓝 0) := by
    simpa only [hz, dist_self, zero_mul] using (hc.continuousAt (x := (s, x))).tendsto
  exact squeeze_zero (fun _ ↦ dist_nonneg) hle hlim

/-- Actual evolution is jointly continuous in the initial time, final time and
initial state. This differs from [paperlib2026ab] by deriving all three parameter
dependencies for the constructed nonautonomous evolution from its cocycle,
inverse law and spatial estimate, without time Lipschitz or boundedness assumptions. -/
@[main_result, cite paperlib2026ab (relation := adapted)]
theorem globalLipschitzEvolution_continuous_all (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) :
    Continuous (fun p : ℝ × ℝ × E ↦ globalLipschitzEvolution hLip hcont p.1 p.2.2 p.2.1) := by
  have hrev : Continuous (fun p : ℝ × ℝ × E ↦
      globalLipschitzEvolution hLip hcont p.1 p.2.2 0) :=
    (globalLipschitzEvolution_reverse_continuous hLip hcont).comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hh := (globalLipschitzEvolution_continuous hLip hcont 0).comp
    ((continuous_fst.comp continuous_snd).prodMk hrev)
  exact hh.congr (fun p ↦ globalLipschitzEvolution_cocycle hLip hcont p.1 0 p.2.1 p.2.2)

/-- Evolution between any two times is an actual homeomorphism with the reverse
evolution as inverse. This differs from [paperlib2026ab] by using the standard
homeomorphism type and the constructed nonautonomous cocycle. -/
@[cite paperlib2026ab (relation := adapted)]
noncomputable def globalLipschitzEvolutionHomeomorph (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (s t : ℝ) : E ≃ₜ E where
  toFun x := globalLipschitzEvolution hLip hcont s x t
  invFun x := globalLipschitzEvolution hLip hcont t x s
  left_inv := globalLipschitzEvolution_inverse hLip hcont s t
  right_inv := globalLipschitzEvolution_inverse hLip hcont t s
  continuous_toFun := (globalLipschitzEvolution_lipschitz hLip hcont s t).continuous
  continuous_invFun := (globalLipschitzEvolution_lipschitz hLip hcont t s).continuous

end ODE
