/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed

/-! # Global evolution from locally integrable Carathéodory data

Finite-interval solutions are reused. Restriction and uniqueness at an arbitrary
initial time make the interval constructions agree, without an input solution family.
-/

public section

open Filter MeasureTheory Set
open scoped Topology

namespace ODE

variable {E : Type*} [NormedAddCommGroup E]
  {f : ℝ → E → E} {k : ℝ → ℝ} {a b c d s : ℝ}

/-- Restriction of the original field conditions to a closed subinterval. -/
@[folklore]
theorem IsCaratheodoryLipschitzOn.mono_Icc (hf : IsCaratheodoryLipschitzOn f a b k)
    (hcd : c ≤ d) (hsub : Icc c d ⊆ Icc a b) : IsCaratheodoryLipschitzOn f c d k :=
  ⟨hcd, hf.integrableOn_bound.mono_set hsub,
    ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_nonneg,
    fun x ↦ (hf.aestronglyMeasurable x).mono_measure (Measure.restrict_mono hsub le_rfl),
    hf.integrableOn_zero.mono_set hsub,
    ae_mono (Measure.restrict_mono hsub le_rfl) hf.ae_lipschitz⟩

/-- Original field data with a locally integrable global spatial Lipschitz coefficient.
This differs from [paperlib2026ac] by requiring the coefficient and the origin values to
be locally integrable on the whole time line, rather than on one prescribed interval. -/
@[expose, cite paperlib2026ac "IsCaratheodoryLipschitzOn" (relation := adapted)]
def IsLocallyCaratheodoryLipschitz (f : ℝ → E → E) (k : ℝ → ℝ) : Prop :=
  LocallyIntegrable k volume ∧ (∀ᵐ t : ℝ, 0 ≤ k t) ∧
    (∀ x, AEStronglyMeasurable (fun t ↦ f t x) volume) ∧
    LocallyIntegrable (fun t ↦ f t 0) volume ∧
    (∀ᵐ t : ℝ, ∀ x y, ‖f t x - f t y‖ ≤ k t * ‖x - y‖)

/-- The original local data supply the existing finite-interval existence engine. -/
theorem IsLocallyCaratheodoryLipschitz.on_Icc
    (hf : IsLocallyCaratheodoryLipschitz f k) (hab : a ≤ b) :
    IsCaratheodoryLipschitzOn f a b k :=
  ⟨hab, hf.1.integrableOn_isCompact isCompact_Icc, ae_restrict_of_ae hf.2.1,
    fun x ↦ (hf.2.2.1 x).mono_measure Measure.restrict_le_self,
    hf.2.2.2.1.integrableOn_isCompact isCompact_Icc, ae_restrict_of_ae hf.2.2.2.2⟩

variable [NormedSpace ℝ E] [CompleteSpace E]

/-- Two solutions with a common value at any time in the interval agree on the interval.
This differs from the endpoint uniqueness in [paperlib2026ac] by using backward uniqueness
to recover a common left endpoint before applying forward uniqueness. -/
@[cite paperlib2026ac "ForwardPerturbation and BackwardPerturbation" (relation := adapted)]
theorem IsCaratheodoryLipschitzOn.eqOn_of_ae_hasDerivAt_of_eq
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) {x y : ℝ → E}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hy : AbsolutelyContinuousOnInterval y a b)
    (hdx : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t)
    (hdy : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (f t (y t)) t)
    (hxy : x s = y s) : EqOn x y (Icc a b) := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have husub : uIcc a s ⊆ uIcc a b := by
    simpa only [uIcc_of_le hs.1, uIcc_of_le hf.le] using hsub
  let hl := hf.mono_Icc hs.1 hsub
  have hxa := hl.eqOn_backwardSol_of_ae_hasDerivAt (hx.mono husub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) hdx) hxy
  have hya := hl.eqOn_backwardSol_of_ae_hasDerivAt (hy.mono husub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) hdy) rfl
  have ha : x a = y a := (hxa (left_mem_Icc.mpr hs.1)).trans
    (hya (left_mem_Icc.mpr hs.1)).symm
  have hxf := hf.eqOn_forwardSol_of_ae_hasDerivAt hx hdx ha
  have hyf := hf.eqOn_forwardSol_of_ae_hasDerivAt hy hdy rfl
  exact fun t ht ↦ (hxf ht).trans (hyf ht).symm

/-- **Carathéodory existence at an arbitrary initial time.** The original field data on
the interval construct a solution with any prescribed value at any time in that interval.
This differs from [paperlib2026ac] by combining its constructed endpoint solutions and
their inverse law, with no supplied solution or initial endpoint state. -/
@[main_result, cite paperlib2026ac "ForwardSol and BackwardCaratheodory" (relation := adapted)]
theorem IsCaratheodoryLipschitzOn.exists_solution_at
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) (x₀ : E) :
    ∃ x : ℝ → E, AbsolutelyContinuousOnInterval x a b ∧ x s = x₀ ∧
      ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t := by
  have hsub : Icc a s ⊆ Icc a b := Icc_subset_Icc_right hs.2
  have husub : uIcc a s ⊆ uIcc a b := by
    simpa only [uIcc_of_le hs.1, uIcc_of_le hf.le] using hsub
  let hl := hf.mono_Icc hs.1 hsub
  let xₐ := hl.backwardSol x₀ a
  let x := hf.forwardSol xₐ
  have hxeq := hl.eqOn_forwardSol_of_ae_hasDerivAt
    ((hf.absolutelyContinuousOnInterval_forwardSol xₐ).mono husub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) (hf.ae_hasDerivAt_forwardSol xₐ))
    (hf.forwardSol_initial xₐ)
  refine ⟨x, hf.absolutelyContinuousOnInterval_forwardSol xₐ, ?_,
    hf.ae_hasDerivAt_forwardSol xₐ⟩
  exact (hxeq (right_mem_Icc.mpr hs.1)).trans (hl.forwardSol_backwardSol x₀)

/-- An actual interval solution selected from public proved existence at the initial time.
This differs from [paperlib2026ac] by allowing any initial time in the interval. -/
@[expose, cite paperlib2026ac "ForwardSol and BackwardCaratheodory" (relation := adapted)]
noncomputable def IsCaratheodoryLipschitzOn.solutionAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) (x₀ : E) : ℝ → E :=
  (hf.exists_solution_at hs x₀).choose

/-- The selected interval solution is absolutely continuous. -/
theorem IsCaratheodoryLipschitzOn.absolutelyContinuousOnInterval_solutionAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) (x₀ : E) :
    AbsolutelyContinuousOnInterval (hf.solutionAt hs x₀) a b :=
  (hf.exists_solution_at hs x₀).choose_spec.1

/-- The selected interval solution has the prescribed initial value. -/
@[simp]
theorem IsCaratheodoryLipschitzOn.solutionAt_initial
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) (x₀ : E) :
    hf.solutionAt hs x₀ s = x₀ :=
  (hf.exists_solution_at hs x₀).choose_spec.2.1

/-- The selected interval solution solves the original differential equation almost everywhere. -/
theorem IsCaratheodoryLipschitzOn.ae_hasDerivAt_solutionAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) (x₀ : E) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.solutionAt hs x₀) (f t (hf.solutionAt hs x₀ t)) t :=
  (hf.exists_solution_at hs x₀).choose_spec.2.2

/-- Any solution with the same initial value agrees with the selected solution on its interval. -/
theorem IsCaratheodoryLipschitzOn.eqOn_solutionAt
    (hf : IsCaratheodoryLipschitzOn f a b k) (hs : s ∈ Icc a b) {x : ℝ → E} {x₀ : E}
    (hx : AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) (hx₀ : x s = x₀) :
    EqOn x (hf.solutionAt hs x₀) (Icc a b) :=
  hf.eqOn_of_ae_hasDerivAt_of_eq hs hx (hf.absolutelyContinuousOnInterval_solutionAt hs x₀)
    hd (hf.ae_hasDerivAt_solutionAt hs x₀) (hx₀.trans (hf.solutionAt_initial hs x₀).symm)

private noncomputable def entireCandidate (hf : IsLocallyCaratheodoryLipschitz f k)
    (s : ℝ) (x₀ : E) (t : ℝ) : E :=
  (hf.on_Icc (min_le_max : min s t ≤ max s t)).solutionAt
    ⟨min_le_left _ _, le_max_left _ _⟩ x₀ t

private theorem entireCandidate_eqOn_solutionAt (hf : IsLocallyCaratheodoryLipschitz f k)
    (hs : s ∈ Icc a b) (x₀ : E) :
    EqOn (entireCandidate hf s x₀)
      ((hf.on_Icc (hs.1.trans hs.2)).solutionAt hs x₀) (Icc a b) := by
  intro t ht
  let hbig := hf.on_Icc (hs.1.trans hs.2)
  let hsmall := hf.on_Icc (min_le_max : min s t ≤ max s t)
  have hsub : Icc (min s t) (max s t) ⊆ Icc a b :=
    Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2)
  have husub : uIcc (min s t) (max s t) ⊆ uIcc a b := by
    simpa only [uIcc_of_le min_le_max, uIcc_of_le hbig.le] using hsub
  have heq := hsmall.eqOn_solutionAt ⟨min_le_left _ _, le_max_left _ _⟩
    ((hbig.absolutelyContinuousOnInterval_solutionAt hs x₀).mono husub)
    (ae_mono (Measure.restrict_mono hsub le_rfl) (hbig.ae_hasDerivAt_solutionAt hs x₀))
    (hbig.solutionAt_initial hs x₀)
  exact (heq ⟨min_le_right _ _, le_max_right _ _⟩).symm

/-- **Global Carathéodory well-posedness.** Locally integrable field data on a real Banach
space construct exactly one locally absolutely continuous solution on the whole time line.
This differs from [paperlib2026ac] by proving agreement of its finite-interval solutions
and constructing the global curve, rather than assuming a solution or a continuation family. -/
@[main_result, cite paperlib2026ac "ForwardSol and BackwardPerturbation" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.existsUnique_global_solution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) :
    ∃! x : ℝ → E, x s = x₀ ∧ (∀ a b, AbsolutelyContinuousOnInterval x a b) ∧
      ∀ a b, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t := by
  refine ⟨entireCandidate hf s x₀, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · exact (hf.on_Icc (min_le_max : min s s ≤ max s s)).solutionAt_initial
        ⟨min_le_left _ _, le_max_left _ _⟩ x₀
    · intro a b
      let A := min (min a b) s
      let B := max (max a b) s
      have hs : s ∈ Icc A B := ⟨min_le_right _ _, le_max_right _ _⟩
      have hsub : uIcc a b ⊆ Icc A B := Icc_subset_Icc (min_le_left _ _) (le_max_left _ _)
      have husub : uIcc a b ⊆ uIcc A B := by
        simpa only [uIcc_of_le (hs.1.trans hs.2)] using hsub
      exact (((hf.on_Icc (hs.1.trans hs.2)).absolutelyContinuousOnInterval_solutionAt hs x₀).mono
        husub).congr fun t ht ↦ (entireCandidate_eqOn_solutionAt hf hs x₀ (hsub ht)).symm
    · intro a b
      let A := min a s - 1
      let B := max b s + 1
      have hAs : A < s := by dsimp [A]; linarith [min_le_right a s]
      have hsB : s < B := by dsimp [B]; linarith [le_max_right b s]
      have hs : s ∈ Icc A B := ⟨hAs.le, hsB.le⟩
      have hsub : Icc a b ⊆ Icc A B :=
        Icc_subset_Icc (by dsimp [A]; linarith [min_le_left a s])
          (by dsimp [B]; linarith [le_max_left b s])
      have heq := entireCandidate_eqOn_solutionAt hf hs x₀
      filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl)
        ((hf.on_Icc (hs.1.trans hs.2)).ae_hasDerivAt_solutionAt hs x₀),
        ae_restrict_mem measurableSet_Icc] with t hd ht
      rw [heq (hsub ht)]
      apply hd.congr_of_eventuallyEq
      have hAt : A < t := by dsimp [A]; linarith [min_le_left a s, ht.1]
      have htB : t < B := by dsimp [B]; linarith [le_max_left b s, ht.2]
      filter_upwards [Ioo_mem_nhds hAt htB] with u hu using heq (Ioo_subset_Icc_self hu)
  · rintro x ⟨hx₀, hx, hd⟩
    ext t
    exact (hf.on_Icc (min_le_max : min s t ≤ max s t)).eqOn_solutionAt
      ⟨min_le_left _ _, le_max_left _ _⟩ (hx _ _) (hd _ _) hx₀
      ⟨min_le_right _ _, le_max_right _ _⟩

/-- Actual global evolution selected from public proved unique existence.
This differs from [paperlib2026ac] by constructing a whole-line evolution at arbitrary
initial times from locally integrable field data; no global trajectory is an input. -/
@[expose, cite paperlib2026ac "ForwardSol" (relation := adapted)]
noncomputable def IsLocallyCaratheodoryLipschitz.evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) : ℝ → E :=
  (hf.existsUnique_global_solution s x₀).exists.choose

/-- The actual global evolution starts at the prescribed state. -/
@[simp]
theorem IsLocallyCaratheodoryLipschitz.evolution_initial
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) :
    hf.evolution s x₀ s = x₀ :=
  (hf.existsUnique_global_solution s x₀).exists.choose_spec.1

/-- The actual global evolution is absolutely continuous on every compact time interval. -/
theorem IsLocallyCaratheodoryLipschitz.absolutelyContinuousOnInterval_evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) (a b : ℝ) :
    AbsolutelyContinuousOnInterval (hf.evolution s x₀) a b :=
  (hf.existsUnique_global_solution s x₀).exists.choose_spec.2.1 a b

/-- The actual global evolution solves the original equation almost everywhere on every interval. -/
theorem IsLocallyCaratheodoryLipschitz.ae_hasDerivAt_evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) (a b : ℝ) :
    ∀ᵐ t ∂volume.restrict (Icc a b),
      HasDerivAt (hf.evolution s x₀) (f t (hf.evolution s x₀ t)) t :=
  (hf.existsUnique_global_solution s x₀).exists.choose_spec.2.2 a b

/-- The actual trajectory solves the original differential equation almost everywhere on
the whole real line, not just on each separately specified compact interval. -/
theorem IsLocallyCaratheodoryLipschitz.ae_hasDerivAt_evolution_global
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) :
    ∀ᵐ t : ℝ, HasDerivAt (hf.evolution s x₀) (f t (hf.evolution s x₀ t)) t := by
  have h (n : ℕ) : ∀ᵐ t : ℝ, t ∈ Icc (-(n : ℝ)) (n : ℝ) →
      HasDerivAt (hf.evolution s x₀) (f t (hf.evolution s x₀ t)) t :=
    (ae_restrict_iff' measurableSet_Icc).mp (hf.ae_hasDerivAt_evolution s x₀ _ _)
  filter_upwards [ae_all_iff.mpr h] with t ht
  obtain ⟨n, hn⟩ := exists_nat_gt |t|
  exact ht n ⟨by linarith [neg_abs_le t], by linarith [le_abs_self t]⟩

/-- Any global locally absolutely continuous solution with the original differential equation
and initial value is the constructed evolution. -/
theorem IsLocallyCaratheodoryLipschitz.eq_evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) {x : ℝ → E} {s : ℝ} {x₀ : E}
    (hx₀ : x s = x₀) (hx : ∀ a b, AbsolutelyContinuousOnInterval x a b)
    (hd : ∀ a b, ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t)) t) :
    x = hf.evolution s x₀ :=
  (hf.existsUnique_global_solution s x₀).unique ⟨hx₀, hx, hd⟩
    (hf.existsUnique_global_solution s x₀).exists.choose_spec

/-- Every actual global trajectory is continuous on the whole time line. -/
theorem IsLocallyCaratheodoryLipschitz.continuous_evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) (x₀ : E) :
    Continuous (hf.evolution s x₀) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hc := (hf.absolutelyContinuousOnInterval_evolution s x₀ (t - 1) (t + 1)).continuousOn
  rw [uIcc_of_le (by linarith : t - 1 ≤ t + 1)] at hc
  exact hc.continuousAt (Icc_mem_nhds (by linarith) (by linarith))

/-- The global trajectory agrees with the constructed solution on every interval containing
its initial time. Values outside that interval are not part of this uniqueness assertion. -/
theorem IsLocallyCaratheodoryLipschitz.evolution_eqOn_solutionAt
    (hf : IsLocallyCaratheodoryLipschitz f k) (hs : s ∈ Icc a b) (x₀ : E) :
    EqOn (hf.evolution s x₀) ((hf.on_Icc (hs.1.trans hs.2)).solutionAt hs x₀) (Icc a b) :=
  (hf.on_Icc (hs.1.trans hs.2)).eqOn_solutionAt hs
    (hf.absolutelyContinuousOnInterval_evolution s x₀ a b)
    (hf.ae_hasDerivAt_evolution s x₀ a b) (hf.evolution_initial s x₀)

/-- Restarting the actual trajectory at any intermediate time gives the same global path.
This differs from [paperlib2026ac] by proving an all-time nonlinear evolution cocycle
from the constructed global solutions and their proved uniqueness. -/
@[main_result, cite paperlib2026ac "ForwardPerturbation and BackwardPerturbation"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_cocycle
    (hf : IsLocallyCaratheodoryLipschitz f k) (s r t : ℝ) (x₀ : E) :
    hf.evolution r (hf.evolution s x₀ r) t = hf.evolution s x₀ t := by
  have heq := hf.eq_evolution (s := r) (x := hf.evolution s x₀) rfl
    (hf.absolutelyContinuousOnInterval_evolution s x₀) (hf.ae_hasDerivAt_evolution s x₀)
  exact (congrFun heq t).symm

/-- Evolving back to the initial time recovers the initial state. -/
@[simp]
theorem IsLocallyCaratheodoryLipschitz.evolution_inverse
    (hf : IsLocallyCaratheodoryLipschitz f k) (s t : ℝ) (x₀ : E) :
    hf.evolution t (hf.evolution s x₀ t) s = x₀ := by
  rw [hf.evolution_cocycle, hf.evolution_initial]

/-- The actual global trajectory satisfies its integral equation between any two times.
This differs from [paperlib2026ac] by deriving the identity for a whole-line construction
and arbitrary orientation of its initial and final times. -/
@[main_result, cite paperlib2026ac "ACIntegral" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_eq_add_intervalIntegral
    (hf : IsLocallyCaratheodoryLipschitz f k) (s t : ℝ) (x₀ : E) :
    hf.evolution s x₀ t = x₀ + ∫ r in s..t, f r (hf.evolution s x₀ r) := by
  let a := min s t
  let b := max s t
  have hab : a ≤ b := min_le_max
  have hs : s ∈ Icc a b := ⟨min_le_left _ _, le_max_left _ _⟩
  have ht : t ∈ Icc a b := ⟨min_le_right _ _, le_max_right _ _⟩
  have hg := (hf.on_Icc hab).integrableOn_comp (hf.continuous_evolution s x₀).continuousOn
  have heq := (absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
    hab hg).mp ⟨hf.absolutelyContinuousOnInterval_evolution s x₀ a b,
      hf.ae_hasDerivAt_evolution s x₀ a b⟩
  have hiv := (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hiv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ left_mem_Icc.mpr hab)
      (uIcc_of_le hab ▸ hs)))
    (hiv.mono_set (uIcc_subset_uIcc (uIcc_of_le hab ▸ hs) (uIcc_of_le hab ▸ ht)))
  have heqs := heq s hs
  rw [hf.evolution_initial] at heqs
  rw [heq t ht, ← hsplit, ← add_assoc, ← heqs]

/-- Actual global trajectories have the two-sided spatial Grönwall bound with the integrated
time-dependent coefficient. This differs from [paperlib2026ac] by applying the endpoint
estimates to constructed whole-line trajectories in either time direction. -/
@[main_result, cite paperlib2026ac "ForwardPerturbation and BackwardPerturbation"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_norm_sub_le
    (hf : IsLocallyCaratheodoryLipschitz f k) (s t : ℝ) (x y : E) :
    ‖hf.evolution s x t - hf.evolution s y t‖ ≤
      ‖x - y‖ * Real.exp (∫ r in min s t..max s t, k r) := by
  rcases le_total s t with hst | hts
  · let hi := hf.on_Icc hst
    have hx := hi.eqOn_forwardSol_of_ae_hasDerivAt
      (hf.absolutelyContinuousOnInterval_evolution s x s t)
      (hf.ae_hasDerivAt_evolution s x s t) (hf.evolution_initial s x)
    have hy := hi.eqOn_forwardSol_of_ae_hasDerivAt
      (hf.absolutelyContinuousOnInterval_evolution s y s t)
      (hf.ae_hasDerivAt_evolution s y s t) (hf.evolution_initial s y)
    rw [hx (right_mem_Icc.mpr hst), hy (right_mem_Icc.mpr hst),
      min_eq_left hst, max_eq_right hst]
    exact hi.forwardSol_norm_sub_le x y (right_mem_Icc.mpr hst)
  · let hi := hf.on_Icc hts
    have hx := hi.eqOn_backwardSol_of_ae_hasDerivAt
      (hf.absolutelyContinuousOnInterval_evolution s x t s)
      (hf.ae_hasDerivAt_evolution s x t s) (hf.evolution_initial s x)
    have hy := hi.eqOn_backwardSol_of_ae_hasDerivAt
      (hf.absolutelyContinuousOnInterval_evolution s y t s)
      (hf.ae_hasDerivAt_evolution s y t s) (hf.evolution_initial s y)
    rw [hx (left_mem_Icc.mpr hts), hy (left_mem_Icc.mpr hts),
      min_eq_right hts, max_eq_left hts]
    exact hi.backwardSol_norm_sub_le x y (left_mem_Icc.mpr hts)

/-- The actual evolution map between any two times is globally Lipschitz in the state. -/
theorem IsLocallyCaratheodoryLipschitz.lipschitzWith_evolution
    (hf : IsLocallyCaratheodoryLipschitz f k) (s t : ℝ) :
    LipschitzWith ⟨Real.exp (∫ r in min s t..max s t, k r), Real.exp_nonneg _⟩
      (fun x ↦ hf.evolution s x t) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    change dist (hf.evolution s x t) (hf.evolution s y t) ≤
      Real.exp (∫ r in min s t..max s t, k r) * dist x y
    simpa only [dist_eq_norm, mul_comm] using hf.evolution_norm_sub_le s t x y

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem locallyCaratheodory_intervalIntegrable (hf : IsLocallyCaratheodoryLipschitz f k)
    (a b : ℝ) : IntervalIntegrable k volume a b :=
  (hf.1.integrableOn_isCompact isCompact_uIcc).intervalIntegrable

omit [NormedSpace ℝ E] [CompleteSpace E] in
private theorem locallyCaratheodory_continuous_integral
    (hf : IsLocallyCaratheodoryLipschitz f k) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ r in min p.1 p.2..max p.1 p.2, k r) := by
  have hc := intervalIntegral.continuous_primitive (locallyCaratheodory_intervalIntegrable hf) 0
  have heq (p : ℝ × ℝ) :
      (∫ r in min p.1 p.2..max p.1 p.2, k r) =
        (∫ r in 0..max p.1 p.2, k r) - ∫ r in 0..min p.1 p.2, k r := by
    exact eq_sub_of_add_eq' (intervalIntegral.integral_add_adjacent_intervals
      (locallyCaratheodory_intervalIntegrable hf 0 (min p.1 p.2))
      (locallyCaratheodory_intervalIntegrable hf (min p.1 p.2) (max p.1 p.2)))
  simp_rw [heq]
  exact (hc.comp (continuous_fst.max continuous_snd)).sub
    (hc.comp (continuous_fst.min continuous_snd))

/-- The constructed evolution is jointly continuous in final time and initial state.
This differs from [paperlib2026ac] by deriving joint continuity of actual global paths
from local integrability and the integrated spatial bound, with no time continuity assumption. -/
@[cite paperlib2026ac "ForwardPerturbation" (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.continuous_evolution_time_state
    (hf : IsLocallyCaratheodoryLipschitz f k) (s : ℝ) :
    Continuous (fun p : ℝ × E ↦ hf.evolution s p.2 p.1) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, x⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (p : ℝ × E) :
      dist (hf.evolution s p.2 p.1) (hf.evolution s x t) ≤
        dist p.2 x * Real.exp (∫ r in min s p.1..max s p.1, k r) +
          dist (hf.evolution s x p.1) (hf.evolution s x t) :=
    (dist_triangle _ (hf.evolution s x p.1) _).trans (add_le_add_left
      (by simpa only [dist_eq_norm] using hf.evolution_norm_sub_le s p.1 p.2 x) _)
  have hI : Continuous (fun p : ℝ × E ↦ ∫ r in min s p.1..max s p.1, k r) :=
    (locallyCaratheodory_continuous_integral hf).comp (continuous_const.prodMk continuous_fst)
  have hc : Continuous (fun p : ℝ × E ↦
      dist p.2 x * Real.exp (∫ r in min s p.1..max s p.1, k r)) := by fun_prop
  have hlim₁ : Tendsto (fun p : ℝ × E ↦
      dist p.2 x * Real.exp (∫ r in min s p.1..max s p.1, k r)) (𝓝 (t, x)) (𝓝 0) := by
    simpa only [dist_self, zero_mul] using (hc.continuousAt (x := (t, x))).tendsto
  have hlim₂ : Tendsto (fun p : ℝ × E ↦ dist (hf.evolution s x p.1)
      (hf.evolution s x t)) (𝓝 (t, x)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp
      ((hf.continuous_evolution s x).continuousAt.comp continuous_fst.continuousAt)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hle (by simpa only [add_zero] using hlim₁.add hlim₂)

/-- Reverse evolution to time zero is jointly continuous in its initial time and state. -/
theorem IsLocallyCaratheodoryLipschitz.continuous_evolution_reverse
    (hf : IsLocallyCaratheodoryLipschitz f k) :
    Continuous (fun p : ℝ × E ↦ hf.evolution p.1 p.2 0) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s, x⟩
  let z := hf.evolution s x 0
  have hz : hf.evolution 0 z s = x := hf.evolution_inverse s 0 x
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (p : ℝ × E) :
      dist (hf.evolution p.1 p.2 0) z ≤
        dist p.2 (hf.evolution 0 z p.1) *
          Real.exp (∫ r in min p.1 0..max p.1 0, k r) := by
    have hh := hf.evolution_norm_sub_le p.1 0 p.2 (hf.evolution 0 z p.1)
    simpa only [hf.evolution_inverse, dist_eq_norm] using hh
  have hcurve := hf.continuous_evolution 0 z
  have hI : Continuous (fun p : ℝ × E ↦ ∫ r in min p.1 0..max p.1 0, k r) :=
    (locallyCaratheodory_continuous_integral hf).comp (continuous_fst.prodMk continuous_const)
  have hc : Continuous (fun p : ℝ × E ↦
      dist p.2 (hf.evolution 0 z p.1) *
        Real.exp (∫ r in min p.1 0..max p.1 0, k r)) := by fun_prop
  have hlim : Tendsto (fun p : ℝ × E ↦
      dist p.2 (hf.evolution 0 z p.1) *
        Real.exp (∫ r in min p.1 0..max p.1 0, k r)) (𝓝 (s, x)) (𝓝 0) := by
    simpa only [hz, dist_self, zero_mul] using (hc.continuousAt (x := (s, x))).tendsto
  exact squeeze_zero (fun _ ↦ dist_nonneg) hle hlim

/-- **Joint continuity of actual Carathéodory evolution in all parameters.** The initial
time, final time and state vary jointly, despite merely measurable time dependence of the
field. This differs from [paperlib2026ac] by constructing a global nonlinear cocycle and
deriving all three parameter dependencies from uniqueness and the integrated spatial bound. -/
@[main_result, cite paperlib2026ac "ForwardPerturbation and BackwardPerturbation"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.continuous_evolution_all
    (hf : IsLocallyCaratheodoryLipschitz f k) :
    Continuous (fun p : ℝ × ℝ × E ↦ hf.evolution p.1 p.2.2 p.2.1) := by
  have hrev : Continuous (fun p : ℝ × ℝ × E ↦ hf.evolution p.1 p.2.2 0) :=
    hf.continuous_evolution_reverse.comp
      (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have hh := (hf.continuous_evolution_time_state 0).comp
    ((continuous_fst.comp continuous_snd).prodMk hrev)
  exact hh.congr fun p ↦ hf.evolution_cocycle p.1 0 p.2.1 p.2.2

/-- The constructed evolution between any two times is a standard homeomorphism, with
reverse evolution as inverse. This differs from [paperlib2026ac] by exposing an actual
whole-line state-space homeomorphism derived from original locally integrable field data. -/
@[expose, cite paperlib2026ac "ForwardPerturbation and BackwardPerturbation" (relation := adapted)]
noncomputable def IsLocallyCaratheodoryLipschitz.evolutionHomeomorph
    (hf : IsLocallyCaratheodoryLipschitz f k) (s t : ℝ) : E ≃ₜ E where
  toFun x := hf.evolution s x t
  invFun x := hf.evolution t x s
  left_inv := hf.evolution_inverse s t
  right_inv := hf.evolution_inverse t s
  continuous_toFun := (hf.lipschitzWith_evolution s t).continuous
  continuous_invFun := (hf.lipschitzWith_evolution t s).continuous

omit [NormedSpace ℝ E] [CompleteSpace E] in
/-- Locally integrable forcing, with no time or value bound, supplies original global field
data. This differs from [paperlib2026ac] by using whole-line local integrability. -/
@[cite paperlib2026ac "IsCaratheodoryLipschitzOn" (relation := adapted)]
theorem isLocallyCaratheodoryLipschitz_forcing {g : ℝ → E} (hg : LocallyIntegrable g volume) :
    IsLocallyCaratheodoryLipschitz (fun t _ ↦ g t) (fun _ ↦ 0) := by
  refine ⟨locallyIntegrable_zero, .of_forall fun _ ↦ le_refl _,
    fun _ ↦ hg.aestronglyMeasurable, hg, .of_forall fun _ _ _ ↦ ?_⟩
  simp

omit [CompleteSpace E] in
/-- Locally integrable operator coefficients and forcing supply the original global field
data. This differs from [paperlib2026ac] by allowing arbitrary compact time intervals with
no globally integrable or uniformly bounded coefficient. -/
@[cite paperlib2026ac "isCaratheodoryLipschitzOn_linear" (relation := adapted)]
theorem isLocallyCaratheodoryLipschitz_affine {A : ℝ → E →L[ℝ] E} {g : ℝ → E}
    (hA : LocallyIntegrable A volume) (hg : LocallyIntegrable g volume) :
    IsLocallyCaratheodoryLipschitz (fun t x ↦ A t x + g t) (fun t ↦ ‖A t‖) := by
  refine ⟨fun t ↦ (hA t).norm, .of_forall fun t ↦ norm_nonneg _,
    fun x ↦ ?_, ?_, .of_forall fun t x y ↦ ?_⟩
  · exact (((ContinuousLinearMap.apply ℝ E x).continuous.comp_aestronglyMeasurable
      hA.aestronglyMeasurable).add hg.aestronglyMeasurable)
  · simpa only [map_zero, zero_add] using hg
  · simpa only [add_sub_add_right_eq_sub, ← map_sub] using (A t).le_opNorm (x - y)

end ODE
