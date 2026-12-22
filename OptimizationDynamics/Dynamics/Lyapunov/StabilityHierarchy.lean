/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Dynamics.Lyapunov.SemiflowLaSalle
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Foundations.Analysis.ODE.Nagumo
import OptimizationDynamics.Meta.Provenance

/-!
# Lyapunov stability hierarchy, direct criteria, and Banach converse theorem (`3.13`)

Formalizes comparison functions, the full Lyapunov stability hierarchy, direct nonsmooth Dini
Lyapunov criteria, and a Banach-space converse Lyapunov theorem (`[khalil2002]`):
1. Comparison functions `ClassK`, `ClassKInf`, inverse `ClassKInf.inv`, and `ClassKL`.
2. Stability hierarchy (`IsLyapunovStable`, `IsAttractorOn`, `IsUniformlyAttractorOn`,
   `IsAsymptoticallyStable`, `IsGloballyAsymptoticallyStable`, `IsExponentiallyStable`) and
   complete implication theorem (`stability_hierarchy`).
3. Direct nonsmooth Dini Lyapunov criteria (`lyapunov_direct_stability`) for Lyapunov stability,
   uniform/global asymptotic stability (without ambient compactness), and exponential stability.
4. Banach-space converse Lyapunov theorem (`converse_lyapunov_exponential`) for exponentially
   stable globally Lipschitz ODEs via finite-horizon squared-norm integrals.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal

namespace OptimizationDynamics

section ComparisonFunctions

/-- Class `K` comparison function `α : ℝ → ℝ`: continuous on `[0, ∞)`, `α 0 = 0`, and
strictly increasing on `[0, ∞)`. -/
structure ClassK (α : ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn α (Ici 0)
  zero : α 0 = 0
  strictMonoOn : StrictMonoOn α (Ici 0)

lemma ClassK.nonneg {α : ℝ → ℝ} (hα : ClassK α) {r : ℝ} (hr : 0 ≤ r) : 0 ≤ α r := by
  rcases eq_or_lt_of_le hr with rfl | hpos
  · exact hα.zero.symm.le
  · exact hα.zero ▸ (hα.strictMonoOn le_rfl hr hpos).le

lemma ClassK.pos {α : ℝ → ℝ} (hα : ClassK α) {r : ℝ} (hr : 0 < r) : 0 < α r :=
  hα.zero ▸ hα.strictMonoOn le_rfl hr.le hr

lemma ClassK.lt_iff {α : ℝ → ℝ} (hα : ClassK α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α x < α y ↔ x < y :=
  hα.strictMonoOn.lt_iff_lt hx hy

lemma ClassK.le_iff {α : ℝ → ℝ} (hα : ClassK α) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    α x ≤ α y ↔ x ≤ y :=
  hα.strictMonoOn.le_iff_le hx hy

lemma ClassK.comp {α β : ℝ → ℝ} (hα : ClassK α) (hβ : ClassK β) :
    ClassK (fun r ↦ α (β r)) where
  continuousOn := hα.continuousOn.comp hβ.continuousOn fun _ hr ↦ hβ.nonneg hr
  zero := by simp [hβ.zero, hα.zero]
  strictMonoOn := hα.strictMonoOn.comp hβ.strictMonoOn fun _ hr ↦ hβ.nonneg hr

/-- Class `K_∞` comparison function `α : ℝ → ℝ`: `ClassK α` and radially unbounded
(`α r → ∞` as `r → ∞`). -/
structure ClassKInf (α : ℝ → ℝ) : Prop extends ClassK α where
  tendsto_atTop : Tendsto α atTop atTop

lemma ClassKInf.comp {α β : ℝ → ℝ} (hα : ClassKInf α) (hβ : ClassKInf β) :
    ClassKInf (fun r ↦ α (β r)) where
  toClassK := hα.toClassK.comp hβ.toClassK
  tendsto_atTop := hα.tendsto_atTop.comp hβ.tendsto_atTop

/-- Canonical right/left inverse of a `ClassKInf` function on `[0, ∞)`, extended by `0` on
`(-∞, 0)`. -/
noncomputable def ClassKInf.inv (α : ℝ → ℝ) (y : ℝ) : ℝ :=
  if 0 ≤ y then sInf {r : ℝ | 0 ≤ r ∧ y ≤ α r} else 0

lemma ClassKInf.inv_of_nonneg {α : ℝ → ℝ} {y : ℝ} (hy : 0 ≤ y) :
    ClassKInf.inv α y = sInf {r : ℝ | 0 ≤ r ∧ y ≤ α r} := by
  simp [ClassKInf.inv, hy]

private lemma classKInf_set_nonempty {α : ℝ → ℝ} (hα : ClassKInf α) (y : ℝ) :
    {r : ℝ | 0 ≤ r ∧ y ≤ α r}.Nonempty := by
  obtain ⟨R, hR⟩ := eventually_atTop.mp (hα.tendsto_atTop (Ici_mem_atTop y))
  exact ⟨max R 0, le_max_right _ _, hR _ (le_max_left _ _)⟩

lemma ClassKInf.apply_inv {α : ℝ → ℝ} (hα : ClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    α (ClassKInf.inv α y) = y := by
  rw [ClassKInf.inv_of_nonneg hy]
  set S : Set ℝ := {r : ℝ | 0 ≤ r ∧ y ≤ α r}
  have hS_ne : S.Nonempty := classKInf_set_nonempty hα y
  have hS_bdd : BddBelow S := ⟨0, fun _ hr ↦ hr.1⟩
  have hS_cl : IsClosed S :=
    hα.continuousOn.preimage_isClosed_of_isClosed isClosed_Ici isClosed_Ici
  have hr_mem : sInf S ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have h_le : α (sInf S) ≤ y := by
    by_contra hlt
    push Not at hlt
    rcases eq_or_lt_of_le hr_mem.1 with h0 | hr_pos
    · rw [← h0, hα.zero] at hlt; linarith
    · have hc : ContinuousWithinAt α (Ici 0) (sInf S) := hα.continuousOn _ hr_mem.1
      obtain ⟨δ, hδ, hball⟩ := Metric.continuousWithinAt_iff.mp hc (α (sInf S) - y) (by linarith)
      let r' := max 0 (sInf S - min (δ / 2) (sInf S / 2))
      have hr'_lt : r' < sInf S := by
        have h1 : 0 < min (δ / 2) (sInf S / 2) := lt_min (by positivity) (by positivity)
        exact max_lt hr_pos (by linarith)
      have hr'_in : r' ∈ Ici (0 : ℝ) := le_max_left _ _
      have hr'_dist : dist r' (sInf S) < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hr'_lt), neg_sub]
        have : sInf S - min (δ / 2) (sInf S / 2) ≤ r' := le_max_right _ _
        linarith [min_le_left (δ / 2) (sInf S / 2)]
      have h_diff := hball hr'_in hr'_dist
      rw [Real.dist_eq, abs_lt] at h_diff
      have hr'_mem : r' ∈ S := ⟨hr'_in, by linarith [h_diff.1]⟩
      exact not_lt.mpr (csInf_le hS_bdd hr'_mem) hr'_lt
  exact le_antisymm h_le hr_mem.2

lemma ClassKInf.inv_nonneg {α : ℝ → ℝ} (hα : ClassKInf α) {y : ℝ} (hy : 0 ≤ y) :
    0 ≤ ClassKInf.inv α y := by
  rw [ClassKInf.inv_of_nonneg hy]
  exact le_csInf (classKInf_set_nonempty hα y) fun _ hr ↦ hr.1

lemma ClassKInf.inv_apply {α : ℝ → ℝ} (hα : ClassKInf α) {r : ℝ} (hr : 0 ≤ r) :
    ClassKInf.inv α (α r) = r := by
  have hy := hα.nonneg hr
  have h1 := hα.apply_inv hy
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (hα.strictMonoOn (hα.inv_nonneg hy) hr hlt).ne h1
  · exact (hα.strictMonoOn hr (hα.inv_nonneg hy) hgt).ne h1.symm

lemma ClassKInf.inv_classKInf {α : ℝ → ℝ} (hα : ClassKInf α) :
    ClassKInf (ClassKInf.inv α) := by
  have h_sm : StrictMonoOn (ClassKInf.inv α) (Ici 0) := by
    intro x hx y hy hxy
    by_contra hle
    push Not at hle
    have := (hα.le_iff (hα.inv_nonneg hy) (hα.inv_nonneg hx)).mpr hle
    rw [hα.apply_inv hy, hα.apply_inv hx] at this
    linarith
  refine ⟨⟨?_, by simpa [hα.zero] using hα.inv_apply le_rfl, h_sm⟩, ?_⟩
  · rw [Metric.continuousOn_iff]
    intro y hy ε hε
    let r := ClassKInf.inv α y
    have hr0 : 0 ≤ r := hα.inv_nonneg hy
    let u := α (max (r - ε / 2) 0)
    let v := α (r + ε / 2)
    have hrv : y < v :=
      (hα.apply_inv hy) ▸ hα.strictMonoOn hr0 (mem_Ici.mpr (by linarith))
        (by linarith : r < r + ε / 2)
    rcases eq_or_lt_of_le hr0 with hr_eq | hr_pos
    · refine ⟨v - y, sub_pos.mpr hrv, fun z hz hzy ↦ ?_⟩
      have hz_lt : z < v := by
        rw [Real.dist_eq, abs_lt] at hzy; linarith
      have h_inv_lt : ClassKInf.inv α z < r + ε / 2 := by
        rw [← hα.inv_apply (show 0 ≤ r + ε / 2 by linarith)]
        exact h_sm hz (hα.nonneg (by linarith)) hz_lt
      rw [Real.dist_eq, abs_lt]
      have h0z : 0 ≤ ClassKInf.inv α z := hα.inv_nonneg hz
      refine ⟨by linarith, by linarith⟩
    · have hur : u < y := by
        have hlt : max (r - ε / 2) 0 < r := max_lt (by linarith) hr_pos
        exact (hα.apply_inv hy) ▸ hα.strictMonoOn (le_max_right _ _) hr0 hlt
      let δ := min (y - u) (v - y)
      refine ⟨δ, lt_min (sub_pos.mpr hur) (sub_pos.mpr hrv), fun z hz hzy ↦ ?_⟩
      rw [Real.dist_eq, abs_lt] at hzy
      have hzu : u < z := by linarith [min_le_left (y - u) (v - y)]
      have hzv : z < v := by linarith [min_le_right (y - u) (v - y)]
      have h_gt : max (r - ε / 2) 0 < ClassKInf.inv α z := by
        rw [← hα.inv_apply (le_max_right _ _)]
        exact h_sm (hα.nonneg (le_max_right _ _)) hz hzu
      have h_lt : ClassKInf.inv α z < r + ε / 2 := by
        rw [← hα.inv_apply (show 0 ≤ r + ε / 2 by linarith)]
        exact h_sm hz (hα.nonneg (by linarith)) hzv
      rw [Real.dist_eq, abs_lt]
      have h_sub_gt : r - ε / 2 < ClassKInf.inv α z := (le_max_left _ _).trans_lt h_gt
      exact ⟨by linarith, by linarith⟩
  · rw [tendsto_atTop_atTop]
    intro M
    refine ⟨α (max M 0), fun y hy ↦ ?_⟩
    have hy0 : 0 ≤ y := (hα.nonneg (le_max_right _ _)).trans hy
    have h1 := (StrictMonoOn.le_iff_le h_sm (hα.nonneg (le_max_right _ _)) hy0).mpr hy
    rw [hα.inv_apply (le_max_right _ _)] at h1
    exact (le_max_left M 0).trans h1

/-- Class `KL` comparison function `β : ℝ → ℝ → ℝ`: `ClassK (fun r ↦ β r t)` for every
`t ≥ 0`, and for every `r ≥ 0`, `t ↦ β r t` is antitone on `[0, ∞)` and tends to `0`. -/
structure ClassKL (β : ℝ → ℝ → ℝ) : Prop where
  classK : ∀ t ≥ 0, ClassK (fun r ↦ β r t)
  antitone : ∀ r ≥ 0, AntitoneOn (fun t ↦ β r t) (Ici 0)
  tendsto_zero : ∀ r ≥ 0, Tendsto (fun t ↦ β r t) atTop (𝓝 0)

lemma ClassKL.nonneg {β : ℝ → ℝ → ℝ} (hβ : ClassKL β) {r t : ℝ} (hr : 0 ≤ r) (ht : 0 ≤ t) :
    0 ≤ β r t :=
  (hβ.classK t ht).nonneg hr

lemma expDecayKL {C α : ℝ} (hC : 0 < C) (hα : 0 < α) :
    ClassKL (fun r t ↦ C * r * Real.exp (-α * t)) where
  classK t _ :=
    { continuousOn := by fun_prop
      zero := by simp
      strictMonoOn := fun x _ y _ hxy ↦
        mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hxy hC) (Real.exp_pos _) }
  antitone r hr t₁ ht₁ t₂ ht₂ h₁₂ :=
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith [hα]))
      (mul_nonneg hC.le hr)
  tendsto_zero r hr := by
    have h_exp : Tendsto (fun t : ℝ ↦ Real.exp (-α * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hα))
    simpa using (tendsto_const_nhds.mul h_exp :
      Tendsto (fun t : ℝ ↦ (C * r) * Real.exp (-α * t)) atTop (𝓝 ((C * r) * 0)))

end ComparisonFunctions

section StabilityHierarchy

variable {X : Type*} [MetricSpace X]

/-- Lyapunov stability of `xStar` under the semiflow `ϕ : Flow NNReal X`. -/
def IsLyapunovStable (ϕ : Flow NNReal X) (xStar : X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x : X, dist x xStar < δ → ∀ t : NNReal, dist (ϕ t x) xStar < ε

/-- Pointwise attraction of `D` to `xStar` under `ϕ : Flow NNReal X`. -/
def IsAttractorOn (ϕ : Flow NNReal X) (xStar : X) (D : Set X) : Prop :=
  ∀ x ∈ D, Tendsto (fun t : NNReal ↦ ϕ t x) atTop (𝓝 xStar)

/-- Uniform attraction of `D` to `xStar` under `ϕ : Flow NNReal X`. -/
def IsUniformlyAttractorOn (ϕ : Flow NNReal X) (xStar : X) (D : Set X) : Prop :=
  ∀ ε > 0, ∃ T : NNReal, ∀ x ∈ D, ∀ t ≥ T, dist (ϕ t x) xStar < ε

/-- Local asymptotic stability of `xStar`: Lyapunov stable and attractive on some open ball. -/
def IsAsymptoticallyStable (ϕ : Flow NNReal X) (xStar : X) : Prop :=
  IsLyapunovStable ϕ xStar ∧ ∃ r > 0, IsAttractorOn ϕ xStar (ball xStar r)

/-- Global asymptotic stability of `xStar`: Lyapunov stable and globally attractive on `univ`. -/
def IsGloballyAsymptoticallyStable (ϕ : Flow NNReal X) (xStar : X) : Prop :=
  IsLyapunovStable ϕ xStar ∧ IsAttractorOn ϕ xStar univ

/-- Exponential stability of `xStar` on `D` with decay rate `α > 0` and overshoot `C > 0`. -/
def IsExponentiallyStable (ϕ : Flow NNReal X) (xStar : X) (D : Set X) : Prop :=
  ∃ C > 0, ∃ α > 0, ∀ x ∈ D, ∀ t : NNReal,
    dist (ϕ t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar

/-- **Lyapunov stability hierarchy** ([khalil2002]).
Establishes the canonical implications among exponential stability, uniform attraction,
pointwise attraction, local asymptotic stability, and global asymptotic stability. -/
@[main_result, cite khalil2002
  "Chapter 4, Section 4.1, Lyapunov stability hierarchy"]
theorem stability_hierarchy (ϕ : Flow NNReal X) (xStar : X) :
    (∀ D : Set X, IsUniformlyAttractorOn ϕ xStar D → IsAttractorOn ϕ xStar D) ∧
    (IsGloballyAsymptoticallyStable ϕ xStar → IsAsymptoticallyStable ϕ xStar) ∧
    (∀ r > 0, IsExponentiallyStable ϕ xStar (ball xStar r) →
      IsLyapunovStable ϕ xStar ∧ IsUniformlyAttractorOn ϕ xStar (ball xStar r) ∧
      IsAsymptoticallyStable ϕ xStar) ∧
    (IsExponentiallyStable ϕ xStar univ → IsGloballyAsymptoticallyStable ϕ xStar) := by
  refine ⟨fun D hU x hx ↦ ?_, fun ⟨hs, ha⟩ ↦ ⟨hs, 1, zero_lt_one, fun x _ ↦ ha x (mem_univ x)⟩,
    fun r hr hE ↦ ?_, fun hE ↦ ?_⟩
  · rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨T, hT⟩ := hU ε hε
    exact ⟨T, fun t ht ↦ hT x hx t ht⟩
  · obtain ⟨C, hC, α, hα, hbd⟩ := hE
    have hlyap : IsLyapunovStable ϕ xStar := by
      intro ε hε
      refine ⟨min r (ε / (C + 1)), lt_min hr (by positivity), fun x hx t ↦ ?_⟩
      have hx_ball : x ∈ ball xStar r := mem_ball.mpr ((mem_ball.mp hx).trans_le (min_le_left _ _))
      have hexp1 : Real.exp (-α * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) t.coe_nonneg)
      calc dist (ϕ t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar := hbd x hx_ball t
        _ ≤ C * 1 * dist x xStar := by gcongr
        _ < C * (ε / (C + 1)) := by
            rw [mul_one]
            exact mul_lt_mul_of_pos_left ((mem_ball.mp hx).trans_le (min_le_right _ _)) hC
        _ ≤ ε := by
            rw [mul_div_assoc', div_le_iff₀ (by positivity)]
            nlinarith [hε]
    have hunif : IsUniformlyAttractorOn ϕ xStar (ball xStar r) := by
      intro ε hε
      let T_real := max 0 (Real.log ((C * r + 1) / ε) / α)
      refine ⟨T_real.toNNReal + 1, fun x hx t ht ↦ ?_⟩
      have ht_ge : T_real + 1 ≤ (t : ℝ) := by
        have h1 : (T_real.toNNReal + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
        have h0 : 0 ≤ T_real := le_max_left _ _
        linarith [Real.coe_toNNReal T_real h0]
      have hlog : Real.log ((C * r + 1) / ε) / α < (t : ℝ) :=
        (le_max_right 0 _).trans_lt (by linarith)
      have hexp_lt : Real.exp (-α * t) < ε / (C * r + 1) := by
        have h1 : Real.log ((C * r + 1) / ε) < α * t :=
          mul_comm (t : ℝ) α ▸ (div_lt_iff₀ hα).mp hlog
        have h2 : Real.exp (-α * t) < Real.exp (-Real.log ((C * r + 1) / ε)) :=
          Real.exp_lt_exp.mpr (by linarith)
        rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
      calc dist (ϕ t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar := hbd x hx t
        _ ≤ C * Real.exp (-α * t) * r := by gcongr; exact (mem_ball.mp hx).le
        _ ≤ (C * r + 1) * Real.exp (-α * t) := by
            have : C * Real.exp (-α * t) * r = (C * r) * Real.exp (-α * t) := by ring
            rw [this]
            exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
        _ < (C * r + 1) * (ε / (C * r + 1)) := mul_lt_mul_of_pos_left hexp_lt (by positivity)
        _ = ε := by field_simp
    exact ⟨hlyap, hunif, hlyap, r, hr, fun x hx ↦ by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨T, hT⟩ := hunif ε hε
      exact ⟨T, fun t ht ↦ hT x hx t ht⟩⟩
  · obtain ⟨C, hC, α, hα, hbd⟩ := hE
    have hlyap : IsLyapunovStable ϕ xStar := by
      intro ε hε
      refine ⟨ε / (C + 1), by positivity, fun x hx t ↦ ?_⟩
      have hexp1 : Real.exp (-α * (t : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) t.coe_nonneg)
      calc dist (ϕ t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar := hbd x (mem_univ x) t
        _ ≤ C * 1 * dist x xStar := by gcongr
        _ < C * (ε / (C + 1)) := by rw [mul_one]; exact mul_lt_mul_of_pos_left hx hC
        _ ≤ ε := by rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith [hε]
    refine ⟨hlyap, fun x _ ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let T_real := max 0 (Real.log ((C * dist x xStar + 1) / ε) / α)
    refine ⟨T_real.toNNReal + 1, fun t ht ↦ ?_⟩
    have h1 : (T_real.toNNReal + 1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
    have hlog : Real.log ((C * dist x xStar + 1) / ε) / α < (t : ℝ) :=
      (le_max_right 0 _).trans_lt (by linarith [Real.coe_toNNReal T_real (le_max_left 0 _)])
    have hexp_lt : Real.exp (-α * t) < ε / (C * dist x xStar + 1) := by
      have h2 := Real.exp_lt_exp.mpr (show -α * t < -Real.log ((C * dist x xStar + 1) / ε) by
        linarith [(div_lt_iff₀ hα).mp hlog])
      rwa [Real.exp_neg, Real.exp_log (by positivity), inv_div] at h2
    calc dist (ϕ t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar := hbd x (mem_univ x) t
      _ ≤ (C * dist x xStar + 1) * Real.exp (-α * t) := by
          have : C * Real.exp (-α * t) * dist x xStar = (C * dist x xStar) * Real.exp (-α * t) := by
            ring
          rw [this]
          exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ < (C * dist x xStar + 1) * (ε / (C * dist x xStar + 1)) :=
          mul_lt_mul_of_pos_left hexp_lt (by positivity)
      _ = ε := by field_simp

private lemma dini_decrease_on_interval {ϕ : Flow NNReal X} {V W : X → ℝ} {D : Set X}
    (hV_cont : ContinuousOn V D) (hW_nn : ∀ y ∈ D, 0 ≤ W y)
    (hdiss : DiniOrbitalDissipation ϕ V W D) {x : X} {t : NNReal}
    (htD : ∀ s ≤ t, ϕ s x ∈ D) :
    V (ϕ t x) ≤ V x := by
  let g : ℝ → ℝ := fun u ↦ V (ϕ u.toNNReal x)
  have hg_cont : ContinuousOn g (Icc 0 (t : ℝ)) := by
    have h1 : Continuous fun u : ℝ ↦ ϕ u.toNNReal x :=
      ϕ.cont'.comp (continuous_real_toNNReal.prodMk continuous_const)
    refine hV_cont.comp h1.continuousOn fun u hu ↦ htD u.toNNReal ?_
    change (u.toNNReal : ℝ) ≤ (t : ℝ)
    exact max_le hu.2 t.coe_nonneg
  have hg_dini : ∀ u ∈ Ico 0 (t : ℝ), ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g (u + h) ≤ g u + ε * h := by
    intro u hu ε hε δ hδ
    have hu_le : u.toNNReal ≤ t := by
      change (u.toNNReal : ℝ) ≤ (t : ℝ)
      exact max_le hu.2.le t.coe_nonneg
    let y : X := ϕ u.toNNReal x
    have hyD : y ∈ D := htD u.toNNReal hu_le
    obtain ⟨h, hh, hstep⟩ := hdiss y hyD ε hε δ hδ
    refine ⟨h, hh, ?_⟩
    have h_eq : g (u + h) = V (ϕ h.toNNReal y) := by
      dsimp only [g, y]
      rw [Real.toNNReal_add hu.1 hh.1.le, add_comm u.toNNReal h.toNNReal, ϕ.map_add]
    rw [h_eq]
    have hW0 := hW_nn y hyD
    nlinarith [hh.1, hstep]
  have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  have hg0 : g 0 = V x := by simp [g, ϕ.map_zero]
  have hgt : g (t : ℝ) = V (ϕ t x) := by simp [g]
  rwa [hg0, hgt] at hle

private lemma dini_exp_decay_on_interval {ϕ : Flow NNReal X} {V : X → ℝ} {D : Set X} {μ : ℝ}
    (hμ : 0 < μ) (hV_cont : ContinuousOn V D) (hV_nn : ∀ y ∈ D, 0 ≤ V y)
    (hdiss : DiniOrbitalDissipation ϕ V (fun y ↦ μ * V y) D) {x : X} {t : NNReal}
    (htD : ∀ s ≤ t, ϕ s x ∈ D) :
    V (ϕ t x) ≤ Real.exp (-μ * t) * V x := by
  let g : ℝ → ℝ := fun u ↦ Real.exp (μ * u) * V (ϕ u.toNNReal x)
  have hg_cont : ContinuousOn g (Icc 0 (t : ℝ)) := by
    have h1 : Continuous fun u : ℝ ↦ ϕ u.toNNReal x :=
      ϕ.cont'.comp (continuous_real_toNNReal.prodMk continuous_const)
    have h2 : ContinuousOn (fun u : ℝ ↦ V (ϕ u.toNNReal x)) (Icc 0 (t : ℝ)) :=
      hV_cont.comp h1.continuousOn fun u hu ↦ htD u.toNNReal (max_le hu.2 t.coe_nonneg)
    exact (by fun_prop : Continuous fun u : ℝ ↦ Real.exp (μ * u)).continuousOn.mul h2
  have hg_dini : ∀ u ∈ Ico 0 (t : ℝ), ∀ ε > 0, ∀ δ > 0,
      ∃ h ∈ Ioo 0 δ, g (u + h) ≤ g u + ε * h := by
    intro u hu ε hε δ hδ
    let y : X := ϕ u.toNNReal x
    have hyD : y ∈ D := htD u.toNNReal (max_le hu.2.le t.coe_nonneg)
    have h_exp_u : 0 < Real.exp (μ * u) := Real.exp_pos _
    let ε₁ := (ε / Real.exp (μ * u)) / 2
    let δ₁ := min δ (Real.log 2 / μ)
    obtain ⟨h, hh, hstep⟩ := hdiss y hyD ε₁ (by positivity) δ₁ (lt_min hδ (by positivity))
    refine ⟨h, ⟨hh.1, hh.2.trans_le (min_le_left _ _)⟩, ?_⟩
    have h_uh_le : μ * h ≤ Real.log 2 := by
      have h1 : h ≤ Real.log 2 / μ := hh.2.le.trans (min_le_right _ _)
      exact (le_div_iff₀' hμ).mp h1
    have h_exp_h2 : Real.exp (μ * h) ≤ 2 := by
      calc Real.exp (μ * h) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.mpr h_uh_le
        _ = 2 := Real.exp_log zero_lt_two
    have h_exp_ineq : Real.exp (μ * h) - 1 - μ * h * Real.exp (μ * h) ≤ 0 := by
      have h_lin : 1 - μ * h ≤ Real.exp (-μ * h) := by
        linarith [Real.add_one_le_exp (-μ * h)]
      have h_mul := mul_le_mul_of_nonneg_right h_lin (Real.exp_pos (μ * h)).le
      have h_canc : Real.exp (-μ * h) * Real.exp (μ * h) = 1 := by
        rw [← Real.exp_add]; simp
      rw [h_canc] at h_mul
      linarith
    have h_V_eq : V (ϕ (u + h).toNNReal x) = V (ϕ h.toNNReal y) := by
      dsimp only [y]
      rw [Real.toNNReal_add hu.1 hh.1.le, add_comm u.toNNReal h.toNNReal, ϕ.map_add]
    have hVy : 0 ≤ V y := hV_nn y hyD
    have h_step2 : Real.exp (μ * h) * V (ϕ h.toNNReal y) - V y ≤ ε₁ * 2 * h := by
      have h1 : Real.exp (μ * h) * (V (ϕ h.toNNReal y) - V y)
          ≤ Real.exp (μ * h) * ((- (μ * V y) + ε₁) * h) :=
        mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
      have h2 : ε₁ * Real.exp (μ * h) * h ≤ ε₁ * 2 * h :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h_exp_h2 (by positivity)) hh.1.le
      have h3 : (Real.exp (μ * h) - 1 - μ * h * Real.exp (μ * h)) * V y ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg h_exp_ineq hVy
      linarith
    have h_diff_g : g (u + h) - g u =
        Real.exp (μ * u) * (Real.exp (μ * h) * V (ϕ h.toNNReal y) - V y) := by
      dsimp only [g]
      rw [h_V_eq, mul_add μ u h, Real.exp_add]
      ring
    have h_eps : Real.exp (μ * u) * (ε₁ * 2 * h) = ε * h := by
      dsimp only [ε₁]
      field_simp [h_exp_u.ne']
    have h_prod := mul_le_mul_of_nonneg_left h_step2 h_exp_u.le
    rw [← h_diff_g, h_eps] at h_prod
    linarith
  have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini (t : ℝ) ⟨t.coe_nonneg, le_rfl⟩
  have hg0 : g 0 = V x := by simp [g, ϕ.map_zero]
  have hgt : g (t : ℝ) = Real.exp (μ * t) * V (ϕ t x) := by simp [g]
  rw [hg0, hgt] at hle
  calc V (ϕ t x) = Real.exp (-μ * t) * (Real.exp (μ * t) * V (ϕ t x)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-μ * t) * V x := mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

private lemma orbit_trapped_in_ball_of_dini {ϕ : Flow NNReal X} {V : X → ℝ}
    {α₁ : ℝ → ℝ} {xStar : X} {r : ℝ} (hr : 0 < r) (hα₁ : ClassK α₁)
    (hV_cont : ContinuousOn V (ball xStar r)) (hV0 : V xStar = 0)
    (hV_lo : ∀ y ∈ ball xStar r, α₁ (dist y xStar) ≤ V y)
    (hdiss : DiniOrbitalDissipation ϕ V (fun _ ↦ 0) (ball xStar r)) :
    ∀ ε ∈ Ioo 0 r, ∃ δ ∈ Ioo 0 ε, ∀ x ∈ ball xStar δ, ∀ t : NNReal, ϕ t x ∈ ball xStar ε := by
  intro ε hε
  have hc : 0 < α₁ ε := hα₁.pos hε.1
  obtain ⟨δ₀, hδ₀, hVδ⟩ := Metric.continuousWithinAt_iff.mp
    (hV_cont xStar (mem_ball_self hr)) (α₁ ε) hc
  refine ⟨min δ₀ (ε / 2), ⟨lt_min hδ₀ (by linarith [hε.1]),
    (min_le_right _ _).trans_lt (half_lt_self hε.1)⟩, fun x hx t ↦ ?_⟩
  by_contra hnot
  rw [mem_ball, not_lt] at hnot
  let S : Set NNReal := {s : NNReal | ε ≤ dist (ϕ s x) xStar}
  have hS_ne : S.Nonempty := ⟨t, hnot⟩
  have hS_bdd : BddBelow S := ⟨0, fun _ _ ↦ OrderBot.bot_le _⟩
  let t₁ : NNReal := sInf S
  have ht₁_cont : Continuous fun s : NNReal ↦ dist (ϕ s x) xStar :=
    (continuous_id.dist continuous_const).comp
      (ϕ.cont'.comp (continuous_id.prodMk continuous_const))
  have hS_cl : IsClosed S := isClosed_Ici.preimage ht₁_cont
  have ht₁_mem : t₁ ∈ S := hS_cl.csInf_mem hS_ne hS_bdd
  have ht₁_pos : 0 < t₁ := by
    by_contra h0
    have ht0 : t₁ = 0 := le_antisymm (not_lt.mp h0) (OrderBot.bot_le _)
    rw [ht0] at ht₁_mem
    have hlt0 : dist (ϕ 0 x) xStar < ε := by
      rw [ϕ.map_zero]
      exact (mem_ball.mp hx).trans_le ((min_le_right _ _).trans (by linarith [hε.1]))
    exact not_lt.mpr ht₁_mem hlt0
  have ht₁_dist : dist (ϕ t₁ x) xStar = ε := by
    refine le_antisymm ?_ ht₁_mem
    by_contra hgt
    push Not at hgt
    obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp
      (ht₁_cont.continuousAt (x := t₁)) (dist (ϕ t₁ x) xStar - ε) (by linarith)
    let step : NNReal := min (η / 2).toNNReal (t₁ / 2)
    have h_step_pos : 0 < step := lt_min (Real.toNNReal_pos.mpr (by positivity)) (by positivity)
    have h_step_lt : step < t₁ := (min_le_right _ _).trans_lt (half_lt_self ht₁_pos)
    let s : NNReal := t₁ - step
    have hs_lt : s < t₁ := tsub_lt_self ht₁_pos h_step_pos
    have hs_not : s ∉ S := fun hsS ↦ not_lt.mpr (csInf_le hS_bdd hsS) hs_lt
    have hs_lt_eps : dist (ϕ s x) xStar < ε := not_le.mp hs_not
    have hs_dist : dist s t₁ < η := by
      change |(s : ℝ) - (t₁ : ℝ)| < η
      have h1 : (s : ℝ) = (t₁ : ℝ) - (step : ℝ) := NNReal.coe_sub h_step_lt.le
      rw [h1, show (t₁ : ℝ) - (step : ℝ) - (t₁ : ℝ) = -(step : ℝ) by ring, abs_neg,
        abs_of_nonneg step.coe_nonneg]
      calc (step : ℝ) ≤ ((η / 2).toNNReal : ℝ) := min_le_left _ _
        _ = η / 2 := Real.coe_toNNReal _ (by positivity)
        _ < η := by linarith
    have h_diff := hη_ball hs_dist
    rw [Real.dist_eq, abs_lt] at h_diff
    linarith [h_diff.1]
  have ht_in : ∀ s ≤ t₁, ϕ s x ∈ ball xStar r := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hlt
    · exact mem_ball.mpr (ht₁_dist ▸ hε.2)
    · have hs_not : s ∉ S := fun hsS ↦ not_lt.mpr (csInf_le hS_bdd hsS) hlt
      exact mem_ball.mpr ((not_le.mp hs_not).trans hε.2)
  have h_dec := dini_decrease_on_interval hV_cont (fun _ _ ↦ le_rfl) hdiss ht_in
  have hVx_lt : V x < α₁ ε := by
    have h1 := hVδ (mem_ball.mpr (((mem_ball.mp hx).trans_le (min_le_right _ _)).trans
      (by linarith [hε.1, hε.2]))) ((mem_ball.mp hx).trans_le (min_le_left _ _))
    rw [hV0, Real.dist_eq, sub_zero, abs_lt] at h1
    exact h1.2
  have hVt₁_ge : α₁ ε ≤ V (ϕ t₁ x) := by
    rw [← ht₁_dist]
    exact hV_lo _ (mem_ball.mpr (ht₁_dist ▸ hε.2))
  linarith

/-- **Direct Lyapunov criteria for stability, asymptotic stability, and exponential stability**
([khalil2002]).
For a semiflow `ϕ : Flow NNReal X` on a metric space `X` and `V : X → ℝ` with `V xStar = 0`:
1. Positive definiteness (`ClassK α₁`, `α₁ (dist y xStar) ≤ V y`) and local Dini nonincrease
   on `ball xStar r` imply `IsLyapunovStable ϕ xStar`.
2. Adding upper bound `V y ≤ α₂ (dist y xStar)` (`ClassK α₂`) and strict Dini dissipation
   `DiniOrbitalDissipation ϕ V (fun y ↦ α₃ (dist y xStar)) (ball xStar r)` (`ClassK α₃`)
   implies `IsAsymptoticallyStable ϕ xStar` (without ambient compactness), or
   `IsGloballyAsymptoticallyStable ϕ xStar` when `D = univ` with `ClassKInf α₁`.
3. Polynomial bounds `c₁ (dist y xStar)^p ≤ V y ≤ c₂ (dist y xStar)^p` and dissipation
   `DiniOrbitalDissipation ϕ V (fun y ↦ c₃ (dist y xStar)^p) (ball xStar r)` imply
   `IsExponentiallyStable ϕ xStar (ball xStar r')` on a smaller trapped ball `r' > 0`
   (or globally on `univ` when `D = univ`). -/
@[main_result, cite khalil2002
  "Chapter 4, Theorems 4.1, 4.2 & 4.10, Direct Lyapunov stability criteria"]
theorem lyapunov_direct_stability (ϕ : Flow NNReal X) (V : X → ℝ) (xStar : X) :
    (∀ {r : ℝ} {α₁ : ℝ → ℝ}, 0 < r → ClassK α₁ → ContinuousOn V (ball xStar r) → V xStar = 0 →
      (∀ y ∈ ball xStar r, α₁ (dist y xStar) ≤ V y) →
      DiniOrbitalDissipation ϕ V (fun _ ↦ 0) (ball xStar r) →
      IsLyapunovStable ϕ xStar) ∧
    (∀ {r : ℝ} {α₁ α₂ α₃ : ℝ → ℝ}, 0 < r → ClassK α₁ → ClassK α₂ → ClassK α₃ →
      ContinuousOn V (ball xStar r) → V xStar = 0 →
      (∀ y ∈ ball xStar r, α₁ (dist y xStar) ≤ V y ∧ V y ≤ α₂ (dist y xStar)) →
      DiniOrbitalDissipation ϕ V (fun y ↦ α₃ (dist y xStar)) (ball xStar r) →
      IsAsymptoticallyStable ϕ xStar) ∧
    (∀ {α₁ α₂ α₃ : ℝ → ℝ}, ClassKInf α₁ → ClassK α₂ → ClassK α₃ →
      Continuous V → V xStar = 0 →
      (∀ y : X, α₁ (dist y xStar) ≤ V y ∧ V y ≤ α₂ (dist y xStar)) →
      DiniOrbitalDissipation ϕ V (fun y ↦ α₃ (dist y xStar)) univ →
      IsGloballyAsymptoticallyStable ϕ xStar) ∧
    (∀ {c₁ c₂ c₃ p : ℝ}, 0 < c₁ → 0 < c₂ → 0 < c₃ → 0 < p →
      Continuous V → (∀ y : X, c₁ * dist y xStar ^ p ≤ V y ∧ V y ≤ c₂ * dist y xStar ^ p) →
      DiniOrbitalDissipation ϕ V (fun y ↦ c₃ * dist y xStar ^ p) univ →
      IsExponentiallyStable ϕ xStar univ) := by
  refine ⟨fun {r} {α₁} hr hα₁ hVc hV0 hVlo hdiss ε hε ↦ ?_,
    fun {r} {α₁} {α₂} {α₃} hr hα₁ hα₂ hα₃ hVc hV0 hVbd hdiss ↦ ?_,
    fun {α₁} {α₂} {α₃} hα₁ hα₂ hα₃ hVc hV0 hVbd hdiss ↦ ?_,
    fun {c₁} {c₂} {c₃} {p} hc₁ hc₂ hc₃ hp hVc hVbd hdiss ↦ ?_⟩
  · obtain ⟨δ, hδ, htrap⟩ := orbit_trapped_in_ball_of_dini hr hα₁ hVc hV0 hVlo hdiss
      (min ε (r / 2)) ⟨lt_min hε (by positivity), (min_le_right _ _).trans_lt (half_lt_self hr)⟩
    exact ⟨δ, hδ.1, fun x hx t ↦ (htrap x hx t).trans_le (min_le_left _ _)⟩
  · have hdiss0 : DiniOrbitalDissipation ϕ V (fun _ ↦ 0) (ball xStar r) := by
      intro y hy ε hε δ hδ
      obtain ⟨h, hh, hstep⟩ := hdiss y hy ε hε δ hδ
      have hα3 : 0 ≤ α₃ (dist y xStar) := hα₃.nonneg dist_nonneg
      exact ⟨h, hh, hstep.trans (by nlinarith [hh.1])⟩
    have hlyap : IsLyapunovStable ϕ xStar := by
      intro ε hε
      obtain ⟨δ, hδ, htrap⟩ := orbit_trapped_in_ball_of_dini hr hα₁ hVc hV0
        (fun y hy ↦ (hVbd y hy).1) hdiss0 (min ε (r / 2))
        ⟨lt_min hε (by positivity), (min_le_right _ _).trans_lt (half_lt_self hr)⟩
      exact ⟨δ, hδ.1, fun x hx t ↦ (htrap x hx t).trans_le (min_le_left _ _)⟩
    obtain ⟨r₁, hr₁, htrap⟩ := orbit_trapped_in_ball_of_dini hr hα₁ hVc hV0
      (fun y hy ↦ (hVbd y hy).1) hdiss0 (r / 2) ⟨by positivity, half_lt_self hr⟩
    refine ⟨hlyap, r₁, hr₁.1, fun x hx ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    let c := α₁ (min ε (r / 2))
    have hc : 0 < c := hα₁.pos (lt_min hε (by positivity))
    obtain ⟨δ₂, hδ₂, hα₂_lt⟩ := Metric.continuousWithinAt_iff.mp (hα₂.continuousOn 0 le_rfl) c hc
    let η := min (δ₂ / 2) (r / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    have hm_pos : 0 < α₃ η := hα₃.pos hη
    let m := α₃ η
    let T_real := (V x + 1) / m
    have hVx0 : 0 ≤ V x := (hα₁.nonneg dist_nonneg).trans (hVbd x (mem_ball.mpr (by
      exact (mem_ball.mp hx).trans (hr₁.2.trans (half_lt_self hr))))).1
    have hT_nn : 0 ≤ T_real := div_nonneg (by linarith) hm_pos.le
    have hex_small : ∃ t₀ : NNReal, V (ϕ t₀ x) < c := by
      by_contra hnot
      push Not at hnot
      have htD : ∀ s : NNReal, s ≤ T_real.toNNReal → ϕ s x ∈ ball xStar r := fun s _ ↦
        (htrap x hx s).trans (half_lt_self hr)
      have h_dini_c : ∀ s ≤ T_real.toNNReal, m ≤ α₃ (dist (ϕ s x) xStar) := fun s hs ↦ by
        have hV_ge : c ≤ V (ϕ s x) := hnot s
        have hα2_ge : c ≤ α₂ (dist (ϕ s x) xStar) := hV_ge.trans (hVbd _ (htD s hs)).2
        have hdist_gt : η ≤ dist (ϕ s x) xStar := by
          by_contra hlt
          push Not at hlt
          have h_dist_η : dist (dist (ϕ s x) xStar) 0 < δ₂ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
            exact hlt.trans_le ((min_le_left _ _).trans (by linarith))
          have hα2_small := hα₂_lt dist_nonneg h_dist_η
          rw [hα₂.zero, Real.dist_eq, sub_zero, abs_of_nonneg (hα₂.nonneg dist_nonneg)] at hα2_small
          linarith
        exact (hα₃.le_iff hη.le dist_nonneg).mpr hdist_gt
      have hdiss_m : DiniOrbitalDissipation ϕ V (fun _ ↦ m) {y | y ∈ ball xStar r ∧
          m ≤ α₃ (dist y xStar)} := by
        intro y hy ε' hε' δ' hδ'
        obtain ⟨h, hh, hstep⟩ := hdiss y hy.1 ε' hε' δ' hδ'
        exact ⟨h, hh, hstep.trans (by nlinarith [hh.1, hy.2])⟩
      let g : ℝ → ℝ := fun u ↦ V (ϕ u.toNNReal x) + m * u
      have hg_cont : ContinuousOn g (Icc 0 (T_real.toNNReal : ℝ)) := by
        have h1 : Continuous fun u : ℝ ↦ ϕ u.toNNReal x :=
          ϕ.cont'.comp (continuous_real_toNNReal.prodMk continuous_const)
        refine (hVc.comp h1.continuousOn fun u hu ↦ htD _ ?_).add (by fun_prop)
        exact NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2)
      have hg_dini : ∀ u ∈ Ico 0 (T_real.toNNReal : ℝ), ∀ ε' > 0, ∀ δ' > 0,
          ∃ h ∈ Ioo 0 δ', g (u + h) ≤ g u + ε' * h := by
        intro u hu ε' hε' δ' hδ'
        let y := ϕ u.toNNReal x
        have hy_le : u.toNNReal ≤ T_real.toNNReal :=
          NNReal.coe_le_coe.mp (by rw [Real.coe_toNNReal _ hu.1]; exact hu.2.le)
        obtain ⟨h, hh, hstep⟩ := hdiss y (htD _ hy_le) ε' hε' δ' hδ'
        refine ⟨h, hh, ?_⟩
        have h_eq : g (u + h) = V (ϕ h.toNNReal y) + m * (u + h) := by
          dsimp only [g, y]
          rw [Real.toNNReal_add hu.1 hh.1.le, add_comm u.toNNReal h.toNNReal, ϕ.map_add]
        rw [h_eq]
        have hm_le := h_dini_c u.toNNReal hy_le
        nlinarith [hh.1, hstep]
      have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini (T_real.toNNReal : ℝ)
        ⟨by positivity, le_rfl⟩
      have hg0 : g 0 = V x := by simp [g, ϕ.map_zero]
      have hgT : g (T_real.toNNReal : ℝ) = V (ϕ T_real.toNNReal x) + m * T_real := by
        simp [g, Real.coe_toNNReal T_real hT_nn]
      rw [hg0, hgT] at hle
      have hVT0 : 0 ≤ V (ϕ T_real.toNNReal x) :=
        (hα₁.nonneg dist_nonneg).trans (hVbd _ (htD _ le_rfl)).1
      have hmT : m * T_real = V x + 1 := by
        dsimp only [T_real]
        exact mul_div_cancel₀ _ hm_pos.ne'
      linarith
    obtain ⟨t₀, ht₀⟩ := hex_small
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have ht_ball : ∀ s ≤ t, ϕ s x ∈ ball xStar r := fun s _ ↦
      (htrap x hx s).trans (half_lt_self hr)
    have hV_dec : V (ϕ t x) ≤ V (ϕ t₀ x) := by
      have h_sub : V (ϕ (t - t₀) (ϕ t₀ x)) ≤ V (ϕ t₀ x) :=
        dini_decrease_on_interval hVc (fun y _ ↦ hα₃.nonneg dist_nonneg) hdiss
          fun s hs ↦ by
            rw [← ϕ.map_add]
            exact ht_ball _ ((add_le_add_left hs t₀).trans_eq (tsub_add_cancel_of_le ht))
      rwa [← ϕ.map_add, tsub_add_cancel_of_le ht] at h_sub
    have h_a1 : α₁ (dist (ϕ t x) xStar) < α₁ (min ε (r / 2)) :=
      (hVbd _ (ht_ball t le_rfl)).1.trans_lt (hV_dec.trans_lt ht₀)
    exact ((hα₁.lt_iff dist_nonneg (lt_min hε (by positivity)).le).mp h_a1).trans_le
      (min_le_left _ _)
  · have h_trapped : ∀ x : X, ∃ R > 0, ∀ t : NNReal, ϕ t x ∈ ball xStar R := by
      intro x
      obtain ⟨R, hR⟩ := eventually_atTop.mp (hα₁.tendsto_atTop (Ioi_mem_atTop (V x)))
      refine ⟨max R 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), fun t ↦ ?_⟩
      have hV_dec : V (ϕ t x) ≤ V x :=
        dini_decrease_on_interval hVc.continuousOn (fun _ _ ↦ hα₃.nonneg dist_nonneg) hdiss
          fun _ _ ↦ mem_univ _
      have h_le : α₁ (dist (ϕ t x) xStar) ≤ V x := (hVbd (ϕ t x)).1.trans hV_dec
      by_contra hnot
      rw [mem_ball, not_lt] at hnot
      have h_gt : V x < α₁ (dist (ϕ t x) xStar) := hR _ ((le_max_left R 1).trans hnot)
      linarith
    have hlyap : IsLyapunovStable ϕ xStar := by
      intro ε hε
      obtain ⟨δ, hδ, htrap⟩ := orbit_trapped_in_ball_of_dini zero_lt_one hα₁.toClassK
        hVc.continuousOn hV0 (fun y _ ↦ (hVbd y).1)
        (fun y _ ε' hε' δ' hδ' ↦ by
          obtain ⟨h, hh, hs⟩ := hdiss y (mem_univ y) ε' hε' δ' hδ'
          exact ⟨h, hh, hs.trans (by
            nlinarith [hh.1, hα₃.nonneg (dist_nonneg (x := y) (y := xStar))])⟩)
        (min ε (1 / 2)) ⟨lt_min hε (by positivity), (min_le_right _ _).trans_lt (by norm_num)⟩
      exact ⟨δ, hδ.1, fun x hx t ↦ (htrap x hx t).trans_le (min_le_left _ _)⟩
    refine ⟨hlyap, fun x _ ↦ ?_⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨R, hR, h_in_R⟩ := h_trapped x
    let c := α₁ (min ε (R / 2))
    have hc : 0 < c := hα₁.pos (lt_min hε (by positivity))
    obtain ⟨δ₂, hδ₂, hα₂_lt⟩ := Metric.continuousWithinAt_iff.mp (hα₂.continuousOn 0 le_rfl) c hc
    let η := min (δ₂ / 2) (R / 2)
    have hη : 0 < η := lt_min (by positivity) (by positivity)
    let m := α₃ η
    have hm_pos : 0 < m := hα₃.pos hη
    let T_real := (V x + 1) / m
    have hVx0 : 0 ≤ V x := (hα₁.nonneg dist_nonneg).trans (hVbd x).1
    have hT_nn : 0 ≤ T_real := div_nonneg (by linarith) hm_pos.le
    have hex_small : ∃ t₀ : NNReal, V (ϕ t₀ x) < c := by
      by_contra hnot
      push Not at hnot
      have h_dini_c : ∀ s : NNReal, m ≤ α₃ (dist (ϕ s x) xStar) := fun s ↦ by
        have hα2_ge : c ≤ α₂ (dist (ϕ s x) xStar) := (hnot s).trans (hVbd _).2
        have hdist_gt : η ≤ dist (ϕ s x) xStar := by
          by_contra hlt
          push Not at hlt
          have h_dist_η : dist (dist (ϕ s x) xStar) 0 < δ₂ := by
            rw [Real.dist_eq, sub_zero, abs_of_nonneg dist_nonneg]
            exact hlt.trans_le ((min_le_left _ _).trans (by linarith))
          have hα2_small := hα₂_lt dist_nonneg h_dist_η
          rw [hα₂.zero, Real.dist_eq, sub_zero, abs_of_nonneg (hα₂.nonneg dist_nonneg)] at hα2_small
          linarith
        exact (hα₃.le_iff hη.le dist_nonneg).mpr hdist_gt
      let g : ℝ → ℝ := fun u ↦ V (ϕ u.toNNReal x) + m * u
      have hg_cont : ContinuousOn g (Icc 0 (T_real.toNNReal : ℝ)) := by
        have h1 : Continuous fun u : ℝ ↦ ϕ u.toNNReal x :=
          ϕ.cont'.comp (continuous_real_toNNReal.prodMk continuous_const)
        exact (hVc.comp h1).continuousOn.add (by fun_prop)
      have hg_dini : ∀ u ∈ Ico 0 (T_real.toNNReal : ℝ), ∀ ε' > 0, ∀ δ' > 0,
          ∃ h ∈ Ioo 0 δ', g (u + h) ≤ g u + ε' * h := by
        intro u hu ε' hε' δ' hδ'
        let y := ϕ u.toNNReal x
        obtain ⟨h, hh, hstep⟩ := hdiss y (mem_univ y) ε' hε' δ' hδ'
        refine ⟨h, hh, ?_⟩
        have h_eq : g (u + h) = V (ϕ h.toNNReal y) + m * (u + h) := by
          dsimp only [g, y]
          rw [Real.toNNReal_add hu.1 hh.1.le, add_comm u.toNNReal h.toNNReal, ϕ.map_add]
        rw [h_eq]
        have hm_le := h_dini_c u.toNNReal
        nlinarith [hh.1, hstep]
      have hle := ODE.le_of_lower_dini_nonpos hg_cont hg_dini (T_real.toNNReal : ℝ)
        ⟨by positivity, le_rfl⟩
      have hg0 : g 0 = V x := by simp [g, ϕ.map_zero]
      have hgT : g (T_real.toNNReal : ℝ) = V (ϕ T_real.toNNReal x) + m * T_real := by
        simp [g, Real.coe_toNNReal T_real hT_nn]
      rw [hg0, hgT] at hle
      have hVT0 : 0 ≤ V (ϕ T_real.toNNReal x) := (hα₁.nonneg dist_nonneg).trans (hVbd _).1
      have hmT : m * T_real = V x + 1 := by
        dsimp only [T_real]
        exact mul_div_cancel₀ _ hm_pos.ne'
      linarith
    obtain ⟨t₀, ht₀⟩ := hex_small
    refine ⟨t₀, fun t ht ↦ ?_⟩
    have hV_dec : V (ϕ t x) ≤ V (ϕ t₀ x) := by
      have h_sub : V (ϕ (t - t₀) (ϕ t₀ x)) ≤ V (ϕ t₀ x) :=
        dini_decrease_on_interval hVc.continuousOn (fun _ _ ↦ hα₃.nonneg dist_nonneg) hdiss
          fun _ _ ↦ mem_univ _
      rwa [← ϕ.map_add, tsub_add_cancel_of_le ht] at h_sub
    have h_a1 : α₁ (dist (ϕ t x) xStar) < α₁ (min ε (R / 2)) :=
      (hVbd _).1.trans_lt (hV_dec.trans_lt ht₀)
    exact ((hα₁.lt_iff dist_nonneg (lt_min hε (by positivity)).le).mp h_a1).trans_le
      (min_le_left _ _)
  · let μ := c₃ / c₂
    have hμ : 0 < μ := div_pos hc₃ hc₂
    have h_dini_V : DiniOrbitalDissipation ϕ V (fun y ↦ μ * V y) univ := by
      intro y _ ε hε δ hδ
      obtain ⟨h, hh, hstep⟩ := hdiss y (mem_univ y) ε hε δ hδ
      refine ⟨h, hh, hstep.trans ?_⟩
      have hμV : μ * V y ≤ c₃ * dist y xStar ^ p := by
        have h1 : μ * V y ≤ μ * (c₂ * dist y xStar ^ p) :=
          mul_le_mul_of_nonneg_left (hVbd y).2 hμ.le
        have h2 : μ * (c₂ * dist y xStar ^ p) = c₃ * dist y xStar ^ p := by
          dsimp only [μ]; field_simp [hc₂.ne']
        exact h1.trans_eq h2
      nlinarith [hh.1]
    have h_V_nn : ∀ y ∈ (univ : Set X), 0 ≤ V y := fun y _ ↦
      (mul_nonneg hc₁.le (Real.rpow_nonneg dist_nonneg p)).trans (hVbd y).1
    let C := (c₂ / c₁) ^ (1 / p)
    let α := μ / p
    refine ⟨C, Real.rpow_pos_of_pos (div_pos hc₂ hc₁) _, α, div_pos hμ hp, fun x _ t ↦ ?_⟩
    have h_dec := dini_exp_decay_on_interval hμ hVc.continuousOn h_V_nn h_dini_V
      (fun _ _ ↦ mem_univ _) (x := x) (t := t)
    have h_pow : dist (ϕ t x) xStar ^ p ≤ (c₂ / c₁) * Real.exp (-μ * t) * dist x xStar ^ p := by
      have h1 : c₁ * dist (ϕ t x) xStar ^ p ≤ Real.exp (-μ * t) * (c₂ * dist x xStar ^ p) :=
        (hVbd (ϕ t x)).1.trans (h_dec.trans (mul_le_mul_of_nonneg_left (hVbd x).2
          (Real.exp_pos _).le))
      calc dist (ϕ t x) xStar ^ p
          ≤ (Real.exp (-μ * t) * (c₂ * dist x xStar ^ p)) / c₁ := (le_div_iff₀' hc₁).mpr h1
        _ = (c₂ / c₁) * Real.exp (-μ * t) * dist x xStar ^ p := by ring
    have h_rpow : (dist (ϕ t x) xStar ^ p) ^ (1 / p) ≤
        ((c₂ / c₁) * Real.exp (-μ * t) * dist x xStar ^ p) ^ (1 / p) :=
      Real.rpow_le_rpow (Real.rpow_nonneg dist_nonneg p) h_pow (div_nonneg zero_le_one hp.le)
    rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one] at h_rpow
    have h_rhs : ((c₂ / c₁) * Real.exp (-μ * t) * dist x xStar ^ p) ^ (1 / p) =
        C * Real.exp (-α * t) * dist x xStar := by
      rw [Real.mul_rpow (mul_nonneg (div_pos hc₂ hc₁).le (Real.exp_pos _).le)
        (Real.rpow_nonneg dist_nonneg p)]
      rw [Real.mul_rpow (div_pos hc₂ hc₁).le (Real.exp_pos _).le]
      rw [← Real.rpow_mul dist_nonneg, mul_one_div_cancel hp.ne', Real.rpow_one]
      rw [← Real.exp_mul, show (-μ * (t : ℝ)) * (1 / p) = -α * (t : ℝ) by
        dsimp only [α]; ring]
    exact h_rpow.trans_eq h_rhs

end StabilityHierarchy

section ConverseLyapunov

/-- **Banach-space converse Lyapunov theorem for exponentially stable Lipschitz ODEs**
([khalil2002]).
Let `E` be a real Banach space, `f : E → E` globally Lipschitz (`LipschitzWith L f`) with
equilibrium `f xStar = 0`, and suppose the induced semiflow `ODE.globalLipschitzSemiflow hf`
is exponentially stable on `ball xStar r₀` (`r₀ > 0`) with parameters `C > 0` and `α > 0`.
Then the finite-horizon squared-norm Lyapunov functional
`V x := ∫ t in (0 : ℝ)..T, ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2`
(with `T := Real.log (2 * (C ^ 2 + 1)) / (2 * α)`) satisfies:
1. Quadratic equivalence `c₁ * ‖x - xStar‖ ^ 2 ≤ V x ≤ c₂ * ‖x - xStar‖ ^ 2` on `ball xStar r₀`.
2. Lipschitz continuity of `V` on `ball xStar r₀`.
3. Exact orbital derivative along every trajectory and exponential Dini decay
   `DiniOrbitalDissipation (ODE.globalLipschitzSemiflow hf) V (fun y ↦ μ * V y) (ball xStar r₀)`
   with `μ := 1 / (2 * c₂) > 0`. -/
@[main_result, cite khalil2002
  "Chapter 4, Theorem 4.14, Converse Lyapunov theorem for exponentially stable ODEs"]
theorem converse_lyapunov_exponential {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {f : E → E} {L : NNReal} (hf : LipschitzWith L f)
    {xStar : E} (hf0 : f xStar = 0) {r₀ C α : ℝ} (hr₀ : 0 < r₀) (hC : 0 < C) (hα : 0 < α)
    (hexp : ∀ x ∈ ball xStar r₀, ∀ t : NNReal,
      dist ((ODE.globalLipschitzSemiflow hf) t x) xStar ≤ C * Real.exp (-α * t) * dist x xStar) :
    let T : ℝ := Real.log (2 * (C ^ 2 + 1)) / (2 * α)
    let V : E → ℝ := fun x ↦ ∫ t in (0 : ℝ)..T, ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2
    ∃ c₁ > 0, ∃ c₂ > 0, ∃ K_lip : ℝ≥0,
      (∀ x ∈ ball xStar r₀, c₁ * ‖x - xStar‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x - xStar‖ ^ 2) ∧
      LipschitzOnWith K_lip V (ball xStar r₀) ∧
      (∀ x : E, HasDerivAt (fun s : ℝ ↦ V (ODE.globalLipschitzFlow hf s x))
        (‖ODE.globalLipschitzFlow hf T x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) 0) ∧
      DiniOrbitalDissipation (ODE.globalLipschitzSemiflow hf) V
        (fun y ↦ (1 / (2 * c₂)) * V y) (ball xStar r₀) := by
  intro T V
  have hlog_pos : 0 < Real.log (2 * (C ^ 2 + 1)) := Real.log_pos (by nlinarith [sq_nonneg C])
  have hT_pos : 0 < T := div_pos hlog_pos (by positivity)
  let c₁ : ℝ := T * Real.exp (-2 * (L : ℝ) * T)
  let c₂ : ℝ := T * C ^ 2
  have hc₁ : 0 < c₁ := mul_pos hT_pos (Real.exp_pos _)
  have hc₂ : 0 < c₂ := mul_pos hT_pos (sq_pos_of_pos hC)
  let K_lip_real : ℝ := 2 * T * C * r₀ * Real.exp ((L : ℝ) * T)
  have hK_nn : 0 ≤ K_lip_real := by positivity
  let K_lip : ℝ≥0 := ⟨K_lip_real, hK_nn⟩
  have h_fixed : ∀ t : ℝ, ODE.globalLipschitzFlow hf t xStar = xStar :=
    ODE.globalLipschitzFlow_fixed_of_zero hf hf0
  have h_cont_flow : ∀ x : E, Continuous (fun t : ℝ ↦ ODE.globalLipschitzFlow hf t x) := fun x ↦
    (ODE.globalLipschitzFlow hf).cont'.comp (continuous_id.prodMk continuous_const)
  have h_cont_sq : ∀ x : E, Continuous (fun t : ℝ ↦ ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2) :=
    fun x ↦ ((h_cont_flow x).sub continuous_const).norm.pow 2
  have h_quad : ∀ x ∈ ball xStar r₀,
      c₁ * ‖x - xStar‖ ^ 2 ≤ V x ∧ V x ≤ c₂ * ‖x - xStar‖ ^ 2 := by
    intro x hx
    have h_int_V : IntervalIntegrable
        (fun t : ℝ ↦ ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2) volume 0 T :=
      (h_cont_sq x).intervalIntegrable 0 T
    have h_lo_pt : ∀ t ∈ Icc (0 : ℝ) T,
        Real.exp (-2 * (L : ℝ) * T) * ‖x - xStar‖ ^ 2 ≤
          ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2 := by
      intro t ht
      have h_back : dist x xStar ≤
          dist (ODE.globalLipschitzFlow hf t x) xStar * Real.exp ((L : ℝ) * t) := by
        have h1 := ODE.globalLipschitzFlow_dist_le hf (-t) (ODE.globalLipschitzFlow hf t x) xStar
        have h2 : ODE.globalLipschitzFlow hf (-t) (ODE.globalLipschitzFlow hf t x) = x := by
          rw [← (ODE.globalLipschitzFlow hf).map_add, neg_add_cancel,
            (ODE.globalLipschitzFlow hf).map_zero' x]
        rw [h2, h_fixed (-t), abs_neg, abs_of_nonneg ht.1] at h1
        exact h1
      have h_norm_ge : Real.exp (-(L : ℝ) * T) * ‖x - xStar‖ ≤
          ‖ODE.globalLipschitzFlow hf t x - xStar‖ := by
        have h1 : Real.exp (-(L : ℝ) * t) * dist x xStar ≤
            dist (ODE.globalLipschitzFlow hf t x) xStar := by
          calc Real.exp (-(L : ℝ) * t) * dist x xStar
              ≤ Real.exp (-(L : ℝ) * t) *
                  (dist (ODE.globalLipschitzFlow hf t x) xStar * Real.exp ((L : ℝ) * t)) :=
                mul_le_mul_of_nonneg_left h_back (Real.exp_pos _).le
            _ = dist (ODE.globalLipschitzFlow hf t x) xStar := by
                rw [mul_left_comm, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero, mul_one]
        have h2 : Real.exp (-(L : ℝ) * T) ≤ Real.exp (-(L : ℝ) * t) :=
          Real.exp_le_exp.mpr (by nlinarith [ht.2, L.coe_nonneg])
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans h1
      have hsq := pow_le_pow_left₀ (mul_nonneg (Real.exp_pos _).le (norm_nonneg _)) h_norm_ge 2
      rw [mul_pow, ← Real.exp_nat_mul,
        show (2 : ℕ) * (-(L : ℝ) * T) = -2 * (L : ℝ) * T by ring] at hsq
      exact hsq
    have h_hi_pt : ∀ t ∈ Icc (0 : ℝ) T,
        ‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2 ≤ C ^ 2 * ‖x - xStar‖ ^ 2 := by
      intro t ht
      have ht_nn : (⟨t, ht.1⟩ : NNReal) = t.toNNReal := Subtype.ext (Real.coe_toNNReal t ht.1).symm
      have h_le : ‖ODE.globalLipschitzFlow hf t x - xStar‖ ≤ C * ‖x - xStar‖ := by
        have h1 := hexp x hx ⟨t, ht.1⟩
        have hexp1 : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht.1)
        change dist (ODE.globalLipschitzFlow hf t x) xStar ≤
          C * Real.exp (-α * t) * dist x xStar at h1
        rw [dist_eq_norm, dist_eq_norm] at h1
        exact h1.trans (mul_le_mul_of_nonneg_right
          ((mul_le_mul_of_nonneg_left hexp1 hC.le).trans_eq (mul_one C)) (norm_nonneg _))
      have hsq := pow_le_pow_left₀ (norm_nonneg _) h_le 2
      simpa [mul_pow] using hsq
    constructor
    · have hmono := intervalIntegral.integral_mono_on hT_pos.le
        intervalIntegrable_const h_int_V h_lo_pt
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      calc c₁ * ‖x - xStar‖ ^ 2 = T * (Real.exp (-2 * (L : ℝ) * T) * ‖x - xStar‖ ^ 2) := by
            dsimp only [c₁]; ring
        _ ≤ V x := hmono
    · have hmono := intervalIntegral.integral_mono_on hT_pos.le
        h_int_V intervalIntegrable_const h_hi_pt
      simp only [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      calc V x ≤ T * (C ^ 2 * ‖x - xStar‖ ^ 2) := hmono
        _ = c₂ * ‖x - xStar‖ ^ 2 := by dsimp only [c₂]; ring
  have h_lip : LipschitzOnWith K_lip V (ball xStar r₀) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_
    rw [Real.dist_eq, dist_eq_norm]
    dsimp only [K_lip]
    change |V x - V y| ≤ K_lip_real * ‖x - y‖
    have h_diff : V x - V y = ∫ t in (0 : ℝ)..T,
        (‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2 -
          ‖ODE.globalLipschitzFlow hf t y - xStar‖ ^ 2) :=
      (intervalIntegral.integral_sub ((h_cont_sq x).intervalIntegrable 0 T)
        ((h_cont_sq y).intervalIntegrable 0 T)).symm
    have h_pt : ∀ t ∈ Icc (0 : ℝ) T,
        ‖‖ODE.globalLipschitzFlow hf t x - xStar‖ ^ 2 -
          ‖ODE.globalLipschitzFlow hf t y - xStar‖ ^ 2‖ ≤
          2 * C * r₀ * Real.exp ((L : ℝ) * T) * ‖x - y‖ := by
      intro t ht
      have hx_bd : ‖ODE.globalLipschitzFlow hf t x - xStar‖ ≤ C * r₀ := by
        have h1 := hexp x hx ⟨t, ht.1⟩
        have hexp1 : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht.1)
        change dist (ODE.globalLipschitzFlow hf t x) xStar ≤
          C * Real.exp (-α * t) * dist x xStar at h1
        rw [dist_eq_norm] at h1
        exact h1.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hexp1 hC.le).trans_eq (mul_one C))
          (mem_ball.mp hx).le dist_nonneg hC.le)
      have hy_bd : ‖ODE.globalLipschitzFlow hf t y - xStar‖ ≤ C * r₀ := by
        have h1 := hexp y hy ⟨t, ht.1⟩
        have hexp1 : Real.exp (-α * t) ≤ 1 :=
          Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) ht.1)
        change dist (ODE.globalLipschitzFlow hf t y) xStar ≤
          C * Real.exp (-α * t) * dist y xStar at h1
        rw [dist_eq_norm] at h1
        exact h1.trans (mul_le_mul ((mul_le_mul_of_nonneg_left hexp1 hC.le).trans_eq (mul_one C))
          (mem_ball.mp hy).le dist_nonneg hC.le)
      have h_flow_diff : ‖ODE.globalLipschitzFlow hf t x - ODE.globalLipschitzFlow hf t y‖ ≤
          ‖x - y‖ * Real.exp ((L : ℝ) * T) := by
        have h1 := ODE.globalLipschitzFlow_dist_le hf t x y
        rw [dist_eq_norm, dist_eq_norm, abs_of_nonneg ht.1] at h1
        exact h1.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by gcongr; exact ht.2))
          (norm_nonneg _))
      have h_norm_diff : |‖ODE.globalLipschitzFlow hf t x - xStar‖ -
          ‖ODE.globalLipschitzFlow hf t y - xStar‖| ≤
          ‖x - y‖ * Real.exp ((L : ℝ) * T) := by
        calc |‖ODE.globalLipschitzFlow hf t x - xStar‖ -
              ‖ODE.globalLipschitzFlow hf t y - xStar‖|
            ≤ ‖(ODE.globalLipschitzFlow hf t x - xStar) -
                (ODE.globalLipschitzFlow hf t y - xStar)‖ := abs_norm_sub_norm_le _ _
          _ = ‖ODE.globalLipschitzFlow hf t x - ODE.globalLipschitzFlow hf t y‖ := by
              congr 1; abel
          _ ≤ ‖x - y‖ * Real.exp ((L : ℝ) * T) := h_flow_diff
      rw [Real.norm_eq_abs, sq_sub_sq, abs_mul]
      calc |‖ODE.globalLipschitzFlow hf t x - xStar‖ +
              ‖ODE.globalLipschitzFlow hf t y - xStar‖| *
            |‖ODE.globalLipschitzFlow hf t x - xStar‖ -
              ‖ODE.globalLipschitzFlow hf t y - xStar‖|
          ≤ (2 * C * r₀) * (‖x - y‖ * Real.exp ((L : ℝ) * T)) := by
            refine mul_le_mul ?_ h_norm_diff (abs_nonneg _) (by positivity)
            rw [abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
            linarith
        _ = 2 * C * r₀ * Real.exp ((L : ℝ) * T) * ‖x - y‖ := by ring
    rw [h_diff, ← Real.norm_eq_abs]
    have h_norm_int := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := T)
      (C := 2 * C * r₀ * Real.exp ((L : ℝ) * T) * ‖x - y‖)
      (fun t ht ↦ h_pt t (Ioc_subset_Icc_self (by rwa [uIoc_of_le hT_pos.le] at ht)))
    simpa [sub_zero, abs_of_pos hT_pos, K_lip_real, mul_assoc, mul_left_comm, mul_comm] using
      h_norm_int
  have h_deriv : ∀ x : E, HasDerivAt (fun s : ℝ ↦ V (ODE.globalLipschitzFlow hf s x))
      (‖ODE.globalLipschitzFlow hf T x - xStar‖ ^ 2 - ‖x - xStar‖ ^ 2) 0 := by
    intro x
    let g : ℝ → ℝ := fun u ↦ ‖ODE.globalLipschitzFlow hf u x - xStar‖ ^ 2
    have h_shift : ∀ s : ℝ, V (ODE.globalLipschitzFlow hf s x) =
        (∫ u in (0 : ℝ)..(s + T), g u) - (∫ u in (0 : ℝ)..s, g u) := by
      intro s
      have h1 : V (ODE.globalLipschitzFlow hf s x) = ∫ t in (0 : ℝ)..T, g (t + s) := by
        dsimp only [V, g]
        refine intervalIntegral.integral_congr fun t _ ↦ ?_
        rw [← (ODE.globalLipschitzFlow hf).map_add]
      rw [h1, intervalIntegral.integral_comp_add_right g s, zero_add, add_comm T s]
      exact (intervalIntegral.integral_interval_sub_left
        ((h_cont_sq x).intervalIntegrable 0 (s + T))
        ((h_cont_sq x).intervalIntegrable 0 s)).symm
    have hd1 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..(s + T), g u) (g T) 0 := by
      have h_ftc : HasDerivAt (fun v : ℝ ↦ ∫ u in (0 : ℝ)..v, g u) (g (0 + T)) (0 + T) :=
        intervalIntegral.integral_hasDerivAt_right ((h_cont_sq x).intervalIntegrable 0 (0 + T))
          ((h_cont_sq x).stronglyMeasurableAtFilter volume (𝓝 (0 + T))) (h_cont_sq x).continuousAt
      have h_lin : HasDerivAt (fun s : ℝ ↦ s + T) 1 0 := (hasDerivAt_id 0).add_const T
      simpa [Function.comp_def, zero_add, smul_eq_mul, one_mul] using h_ftc.scomp 0 h_lin
    have hd2 : HasDerivAt (fun s : ℝ ↦ ∫ u in (0 : ℝ)..s, g u) (g 0) 0 :=
      intervalIntegral.integral_hasDerivAt_right ((h_cont_sq x).intervalIntegrable 0 0)
        ((h_cont_sq x).stronglyMeasurableAtFilter volume (𝓝 0)) (h_cont_sq x).continuousAt
    have h_sub := (hd1.sub hd2).congr_of_eventuallyEq (Eventually.of_forall h_shift)
    simpa [g, (ODE.globalLipschitzFlow hf).map_zero' x] using h_sub
  have hdiss : DiniOrbitalDissipation (ODE.globalLipschitzSemiflow hf) V
      (fun y ↦ (1 / (2 * c₂)) * V y) (ball xStar r₀) := by
    intro y hy ε hε δ hδ
    have h_exp_2T : C ^ 2 * Real.exp (-2 * α * T) ≤ 1 / 2 := by
      have h1 : Real.exp (-2 * α * T) = 1 / (2 * (C ^ 2 + 1)) := by
        have hT_eq : -2 * α * T = -Real.log (2 * (C ^ 2 + 1)) := by
          dsimp only [T]; field_simp [hα.ne']
        rw [hT_eq, Real.exp_neg, Real.exp_log (by positivity), one_div]
      rw [h1, mul_one_div, div_le_iff₀ (by positivity)]
      linarith
    have h_dV_le : ‖ODE.globalLipschitzFlow hf T y - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 ≤
        -(1 / (2 * c₂)) * V y := by
      have h_T_norm : ‖ODE.globalLipschitzFlow hf T y - xStar‖ ^ 2 ≤
          C ^ 2 * Real.exp (-2 * α * T) * ‖y - xStar‖ ^ 2 := by
        have h1 := hexp y hy ⟨T, hT_pos.le⟩
        change dist (ODE.globalLipschitzFlow hf T y) xStar ≤
          C * Real.exp (-α * T) * dist y xStar at h1
        rw [dist_eq_norm, dist_eq_norm] at h1
        have hsq := pow_le_pow_left₀ (norm_nonneg _) h1 2
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul,
          show (2 : ℕ) * (-α * T) = -2 * α * T by ring] at hsq
        exact hsq
      have h_half : ‖ODE.globalLipschitzFlow hf T y - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 ≤
          -(1 / 2) * ‖y - xStar‖ ^ 2 := by
        have h2 : C ^ 2 * Real.exp (-2 * α * T) * ‖y - xStar‖ ^ 2 ≤ (1 / 2) * ‖y - xStar‖ ^ 2 :=
          mul_le_mul_of_nonneg_right h_exp_2T (sq_nonneg _)
        linarith
      have h_V_le := (h_quad y hy).2
      have h_Vy_div : (1 / c₂) * V y ≤ ‖y - xStar‖ ^ 2 := by
        rw [one_div, inv_mul_eq_div, div_le_iff₀ hc₂]
        linarith
      have h_neg : -(1 / 2) * ‖y - xStar‖ ^ 2 ≤ -(1 / 2) * ((1 / c₂) * V y) := by
        linarith [h_Vy_div]
      linarith [show -(1 / 2) * ((1 / c₂) * V y) = -(1 / (2 * c₂)) * V y by ring]
    have hlim : Tendsto (slope (fun s : ℝ ↦ V (ODE.globalLipschitzFlow hf s y)) 0)
        (𝓝[≠] (0 : ℝ)) (𝓝 (‖ODE.globalLipschitzFlow hf T y - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2)) :=
      hasDerivAt_iff_tendsto_slope.mp (h_deriv y)
    obtain ⟨η, hη, hη_ball⟩ := Metric.mem_nhdsWithin_iff.mp
      (hlim (Metric.ball_mem_nhds _ hε))
    let h := min (δ / 2) (η / 2)
    have hh0 : 0 < h := lt_min (by positivity) (by positivity)
    refine ⟨h, ⟨hh0, (min_le_left _ _).trans_lt (by linarith)⟩, ?_⟩
    have hh_in : h ∈ Metric.ball (0 : ℝ) η ∩ ({(0 : ℝ)}ᶜ : Set ℝ) :=
      ⟨Metric.mem_ball.mpr (by
        rw [Real.dist_eq, sub_zero, abs_of_pos hh0]
        exact (min_le_right _ _).trans_lt (by linarith)), hh0.ne'⟩
    have hball := Real.dist_eq _ _ ▸ Metric.mem_ball.mp (hη_ball hh_in)
    rw [slope_def_field, sub_zero, (ODE.globalLipschitzFlow hf).map_zero' y] at hball
    have h_quot : (V (ODE.globalLipschitzFlow hf h y) - V y) / h <
        ‖ODE.globalLipschitzFlow hf T y - xStar‖ ^ 2 - ‖y - xStar‖ ^ 2 + ε := by
      linarith [(abs_lt.mp hball).2]
    have h_flow : (ODE.globalLipschitzSemiflow hf) h.toNNReal y =
        ODE.globalLipschitzFlow hf h y := by
      change ODE.globalLipschitzFlow hf (h.toNNReal : ℝ) y = ODE.globalLipschitzFlow hf h y
      rw [Real.coe_toNNReal h hh0.le]
    rw [h_flow]
    have h1 := (div_lt_iff₀ hh0).mp h_quot
    nlinarith [hh0, h_dV_le]
  exact ⟨c₁, hc₁, c₂, hc₂, K_lip, h_quad, h_lip, h_deriv, hdiss⟩

end ConverseLyapunov

end OptimizationDynamics
