/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Analysis/ODE/GlobalLipschitzODE.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026aa]).
Changes: standard integral-curve predicates, shared interval gluing and a proved
existence-based evolution constructor, without a fallback or a supplied solution.
-/

module

public import Mathlib.Analysis.ODE.Basic
import Mathlib.Analysis.ODE.ExistUnique
import OptimizationDynamics.Foundations.Analysis.ODE.Piecewise
import OptimizationDynamics.Meta.Provenance

/-! # Actual global evolution for uniformly Lipschitz time-dependent ODEs

Local Picard–Lindelöf solutions are extended by a uniform positive time step and
glued on growing symmetric intervals. Uniqueness on overlaps constructs one whole
integral curve. Completeness is required, with no finite dimension or global bound
on the vector-field values. Time dependence needs only sectionwise continuity.
-/

@[expose] public section

noncomputable section

open Filter Metric Set Topology
open scoped NNReal

universe u

namespace ODE

section Construction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Uniform Picard–Lindelöf step radius $\delta(K) = (2(K + 1))^{-1} > 0$. -/
private def tdStepRadius (K : ℝ≥0) : ℝ :=
  1 / (2 * ((K : ℝ) + 1))

private lemma tdStepRadius_pos (K : ℝ≥0) : 0 < tdStepRadius K := by
  unfold tdStepRadius
  positivity

private lemma mul_tdStepRadius_le_half (K : ℝ≥0) : (K : ℝ) * tdStepRadius K ≤ 1 / 2 := by
  unfold tdStepRadius
  have hpos : (0 : ℝ) < 2 * ((K : ℝ) + 1) := by positivity
  rw [mul_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
  nlinarith [K.coe_nonneg]


section Complete

variable [CompleteSpace E]

/-- One-step local Picard–Lindelöf solution on `[t₁ - δ(K), t₁ + δ(K)]` passing through `x₁`
at time `t₁`. -/
private lemma exists_local_step_sol {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₁ : ℝ) (x₁ : E) :
    ∃ β : ℝ → E, β t₁ = x₁ ∧
      ∀ t ∈ Set.Icc (t₁ - tdStepRadius K) (t₁ + tdStepRadius K),
        HasDerivWithinAt β (f t (β t))
          (Set.Icc (t₁ - tdStepRadius K) (t₁ + tdStepRadius K)) t := by
  let δ : ℝ := tdStepRadius K
  have hδ : 0 < δ := tdStepRadius_pos K
  have hKδ : (K : ℝ) * δ ≤ 1 / 2 := mul_tdStepRadius_le_half K
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hf_cont x₁).continuousOn
  let M : ℝ≥0 := ⟨max C 0, le_max_right C 0⟩
  let a : ℝ≥0 := ⟨2 * (M : ℝ) * δ, by positivity⟩
  let L : ℝ≥0 := M + K * a
  have ht₁_mem : t₁ ∈ Set.Icc (t₁ - δ) (t₁ + δ) := ⟨by linarith, by linarith⟩
  have hPL : IsPicardLindelof f (⟨t₁, ht₁_mem⟩ : Set.Icc (t₁ - δ) (t₁ + δ)) x₁ a 0 L K := by
    refine
      { lipschitzOnWith := fun t _ ↦ (hf_lip t).lipschitzOnWith
        continuousOn := fun x _ ↦ (hf_cont x).continuousOn
        norm_le := fun t ht z hz ↦ ?_
        mul_max_le := ?_ }
    · rw [Metric.mem_closedBall] at hz
      have hf₁ : ‖f t x₁‖ ≤ (M : ℝ) := (hC t ht).trans (le_max_left C 0)
      have hlip : ‖f t z - f t x₁‖ ≤ (K : ℝ) * (a : ℝ) := by
        rw [← dist_eq_norm]
        exact ((hf_lip t).dist_le_mul z x₁).trans (mul_le_mul_of_nonneg_left hz K.coe_nonneg)
      have htri : ‖f t z‖ ≤ ‖f t x₁‖ + ‖f t z - f t x₁‖ := by
        simpa using norm_add_le (f t x₁) (f t z - f t x₁)
      change ‖f t z‖ ≤ (M : ℝ) + (K : ℝ) * (a : ℝ)
      linarith
    · have hmax : max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) = δ := by simp
      have h1 : ((M : ℝ) + (K : ℝ) * (a : ℝ)) * δ =
          (1 / 2) * (a : ℝ) + ((K : ℝ) * δ) * (a : ℝ) := by
        change ((M : ℝ) + (K : ℝ) * (2 * (M : ℝ) * δ)) * δ =
          (1 / 2) * (2 * (M : ℝ) * δ) + ((K : ℝ) * δ) * (2 * (M : ℝ) * δ)
        ring
      have h2 : ((K : ℝ) * δ) * (a : ℝ) ≤ (1 / 2) * (a : ℝ) :=
        mul_le_mul_of_nonneg_right hKδ a.coe_nonneg
      change ((M : ℝ) + (K : ℝ) * (a : ℝ)) * max (t₁ + δ - t₁) (t₁ - (t₁ - δ)) ≤ (a : ℝ) - 0
      rw [hmax, h1]
      linarith
  exact hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt₀

/-- Iterated symmetric-interval solutions on `[t₀ - (n + 1) * δ(K), t₀ + (n + 1) * δ(K)]`
for every `n : ℕ`. -/
private lemma exists_symmetric_step_sol {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) (n : ℕ) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧
      ∀ t ∈ Set.Icc (t₀ - ((n + 1 : ℕ) : ℝ) * tdStepRadius K)
          (t₀ + ((n + 1 : ℕ) : ℝ) * tdStepRadius K),
        HasDerivWithinAt α (f t (α t))
          (Set.Icc (t₀ - ((n + 1 : ℕ) : ℝ) * tdStepRadius K)
            (t₀ + ((n + 1 : ℕ) : ℝ) * tdStepRadius K)) t := by
  induction n with
  | zero =>
    simpa only [Nat.zero_add, Nat.cast_one, one_mul] using
      exists_local_step_sol hf_lip hf_cont t₀ x₀
  | succ n ih =>
    let δ : ℝ := tdStepRadius K
    have hδ : 0 < δ := tdStepRadius_pos K
    let p : ℝ := t₀ - ((n + 1 : ℕ) : ℝ) * δ
    let q : ℝ := t₀ + ((n + 1 : ℕ) : ℝ) * δ
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * δ := by positivity
    have hp_lt_t₀ : p < t₀ := by dsimp [p]; linarith
    have ht₀q : t₀ ≤ q := by dsimp [q]; linarith
    have hpq_lt : p < q := by dsimp [p, q]; linarith
    obtain ⟨α, hα₀, hαd⟩ := ih
    obtain ⟨βL, hβL_eq, hβL_d⟩ := exists_local_step_sol hf_lip hf_cont p (α p)
    obtain ⟨βR, hβR_eq, hβR_d⟩ := exists_local_step_sol hf_lip hf_cont q (α q)
    have hsubL : Set.Icc (p - δ) p ⊆ Set.Icc (p - δ) (p + δ) :=
      Set.Icc_subset_Icc_right (by linarith)
    have hsubR : Set.Icc q (q + δ) ⊆ Set.Icc (q - δ) (q + δ) :=
      Set.Icc_subset_Icc_left (by linarith)
    have hβL_d' : ∀ t ∈ Set.Icc (p - δ) p,
        HasDerivWithinAt βL (f t (βL t)) (Set.Icc (p - δ) p) t :=
      fun t ht ↦ (hβL_d t (hsubL ht)).mono hsubL
    have hβR_d' : ∀ t ∈ Set.Icc q (q + δ),
        HasDerivWithinAt βR (f t (βR t)) (Set.Icc q (q + δ)) t :=
      fun t ht ↦ (hβR_d t (hsubR ht)).mono hsubR
    let γ₁ : ℝ → E := fun s ↦ if s ≤ p then βL s else α s
    have hγ₁_d : ∀ t ∈ Set.Icc (p - δ) q,
        HasDerivWithinAt γ₁ (f t (γ₁ t)) (Set.Icc (p - δ) q) t :=
      IsIntegralCurveOn.piecewise_Icc (by linarith) hpq_lt.le hβL_eq hβL_d' hαd
    have hγ₁_q : γ₁ q = βR q := by
      simp only [γ₁, not_le.mpr hpq_lt, ↓reduceIte, hβR_eq]
    have hγ₁_t₀ : γ₁ t₀ = x₀ := by
      simp only [γ₁, not_le.mpr hp_lt_t₀, ↓reduceIte, hα₀]
    let γ₂ : ℝ → E := fun s ↦ if s ≤ q then γ₁ s else βR s
    have hγ₂_d : ∀ t ∈ Set.Icc (p - δ) (q + δ),
        HasDerivWithinAt γ₂ (f t (γ₂ t)) (Set.Icc (p - δ) (q + δ)) t :=
      IsIntegralCurveOn.piecewise_Icc (by linarith) (by linarith) hγ₁_q hγ₁_d hβR_d'
    have hleft : p - δ = t₀ - ((n + 1 + 1 : ℕ) : ℝ) * δ := by
      dsimp [p]
      push_cast
      ring
    have hright : q + δ = t₀ + ((n + 1 + 1 : ℕ) : ℝ) * δ := by
      dsimp [q]
      push_cast
      ring
    refine ⟨γ₂, ?_, ?_⟩
    · simp only [γ₂, ht₀q, ↓reduceIte, hγ₁_t₀]
    · rw [← hleft, ← hright]
      exact hγ₂_d

end Complete

end Construction

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sectionwise time continuity and a uniform global spatial Lipschitz bound construct
an entire integral curve through every initial condition in a real Banach space.
This differs from [paperlib2026aa] by sharing interval gluing and using the existing
`IsIntegralCurve` predicate instead of duplicating a solution interface. -/
@[cite paperlib2026aa (relation := adapted)]
theorem exists_integralCurve_of_lipschitzWith [CompleteSpace E] {f : ℝ → E → E} {K : ℝ≥0}
    (hf_lip : ∀ t : ℝ, LipschitzWith K (f t))
    (hf_cont : ∀ x : E, Continuous (fun t ↦ f t x))
    (t₀ : ℝ) (x₀ : E) :
    ∃ α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurve α f := by
  let δ : ℝ := tdStepRadius K
  have hδ : 0 < δ := tdStepRadius_pos K
  let rad : ℕ → ℝ := fun n ↦ ((n + 1 : ℕ) : ℝ) * δ
  have hrad_pos : ∀ n : ℕ, 0 < rad n := fun n ↦ by dsimp [rad]; positivity
  let sol : ℕ → ℝ → E := fun n ↦
    (exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose
  have hsol_t₀ : ∀ n : ℕ, sol n t₀ = x₀ := fun n ↦
    (exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose_spec.1
  have hsol_deriv : ∀ (n : ℕ) {t : ℝ}, t ∈ Set.Ioo (t₀ - rad n) (t₀ + rad n) →
      HasDerivAt (sol n) (f t (sol n t)) t := fun n t ht ↦
    ((exists_symmetric_step_sol hf_lip hf_cont t₀ x₀ n).choose_spec.2 t
      (Set.Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  have hsol_agree : ∀ (n₁ n₂ : ℕ) {t : ℝ},
      t ∈ Set.Ioo (t₀ - rad n₁) (t₀ + rad n₁) →
      t ∈ Set.Ioo (t₀ - rad n₂) (t₀ + rad n₂) →
      sol n₁ t = sol n₂ t := by
    have hle : ∀ (m n : ℕ) {t : ℝ}, m ≤ n →
        t ∈ Set.Ioo (t₀ - rad m) (t₀ + rad m) → sol m t = sol n t := by
      intro m n t hmn ht
      have hrad_le : rad m ≤ rad n := by
        dsimp [rad]
        gcongr
      have hsub : Set.Ioo (t₀ - rad m) (t₀ + rad m) ⊆ Set.Ioo (t₀ - rad n) (t₀ + rad n) :=
        Set.Ioo_subset_Ioo (by linarith) (by linarith)
      have ht₀_mem : t₀ ∈ Set.Ioo (t₀ - rad m) (t₀ + rad m) :=
        ⟨by linarith [hrad_pos m], by linarith [hrad_pos m]⟩
      exact ODE_solution_unique_of_mem_Ioo (v := f) (s := fun _ ↦ Set.univ)
        (fun s _ ↦ (hf_lip s).lipschitzOnWith) ht₀_mem
        (fun s hs ↦ ⟨hsol_deriv m hs, trivial⟩)
        (fun s hs ↦ ⟨hsol_deriv n (hsub hs), trivial⟩)
        (by rw [hsol_t₀ m, hsol_t₀ n]) ht
    intro n₁ n₂ t ht₁ ht₂
    rcases le_total n₁ n₂ with h | h
    · exact hle n₁ n₂ h ht₁
    · exact (hle n₂ n₁ h ht₂).symm
  let idx : ℝ → ℕ := fun t ↦ Nat.ceil (|t - t₀| / δ)
  have hmem_idx : ∀ t : ℝ, t ∈ Set.Ioo (t₀ - rad (idx t)) (t₀ + rad (idx t)) := by
    intro t
    have hlt : |t - t₀| < rad (idx t) := by
      dsimp [rad, idx]
      have h1 : |t - t₀| / δ ≤ (Nat.ceil (|t - t₀| / δ) : ℝ) := Nat.le_ceil _
      have h2 : |t - t₀| ≤ (Nat.ceil (|t - t₀| / δ) : ℝ) * δ := (div_le_iff₀ hδ).mp h1
      push_cast
      linarith
    rw [abs_lt] at hlt
    exact ⟨by linarith [hlt.1], by linarith [hlt.2]⟩
  let α : ℝ → E := fun t ↦ sol (idx t) t
  refine ⟨α, hsol_t₀ (idx t₀), fun t ↦ ?_⟩
  let n : ℕ := idx t
  have ht_mem : t ∈ Set.Ioo (t₀ - rad n) (t₀ + rad n) := hmem_idx t
  have hev : α =ᶠ[𝓝 t] sol n := by
    filter_upwards [Ioo_mem_nhds ht_mem.1 ht_mem.2] with s hs
    exact hsol_agree (idx s) n (hmem_idx s) hs
  have hval : α t = sol n t := rfl
  have hd : HasDerivAt (sol n) (f t (α t)) t := by
    rw [hval]
    exact hsol_deriv n ht_mem
  exact hd.congr_of_eventuallyEq hev


/-- A continuous-in-time uniformly globally Lipschitz field on a real Banach space
constructs a unique whole integral curve through every initial time and point.
This differs from [paperlib2026aa] by using the standard integral-curve predicate
and the existing upstream global uniqueness theorem. -/
@[main_result, cite paperlib2026aa (relation := adapted)]
theorem exists_unique_integralCurve_of_lipschitzWith [CompleteSpace E]
    {f : ℝ → E → E} {K : NNReal} (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ : ℝ) (x₀ : E) :
    ∃! α : ℝ → E, α t₀ = x₀ ∧ IsIntegralCurve α f := by
  obtain ⟨α, hα₀, hα⟩ := exists_integralCurve_of_lipschitzWith hLip hcont t₀ x₀
  refine ⟨α, ⟨hα₀, hα⟩, ?_⟩
  rintro β ⟨hβ₀, hβ⟩
  exact ODE_solution_unique_univ (v := f) (s := fun _ ↦ Set.univ)
    (fun t ↦ (hLip t).lipschitzOnWith) (fun t ↦ ⟨hβ t, trivial⟩)
    (fun t ↦ ⟨hα t, trivial⟩) (hβ₀.trans hα₀.symm)

section Complete

variable [CompleteSpace E] {f : ℝ → E → E} {K : NNReal}

/-- The actual evolution trajectory selected from proved global existence. This
differs from [paperlib2026aa] by requiring the original Lipschitz/continuity data
and selecting a solution whose existence is already proved, with no failure branch. -/
@[cite paperlib2026aa (relation := adapted)]
def globalLipschitzEvolution (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ : ℝ) (x₀ : E) : ℝ → E :=
  Classical.choose (exists_integralCurve_of_lipschitzWith hLip hcont t₀ x₀)

/-- The constructed evolution starts at its prescribed point and time. -/
@[simp]
theorem globalLipschitzEvolution_initial (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ : ℝ) (x₀ : E) :
    globalLipschitzEvolution hLip hcont t₀ x₀ t₀ = x₀ :=
  (Classical.choose_spec (exists_integralCurve_of_lipschitzWith hLip hcont t₀ x₀)).1

/-- The actual constructed evolution satisfies the differential equation everywhere. -/
theorem globalLipschitzEvolution_isIntegralCurve (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ : ℝ) (x₀ : E) :
    IsIntegralCurve (globalLipschitzEvolution hLip hcont t₀ x₀) f :=
  (Classical.choose_spec (exists_integralCurve_of_lipschitzWith hLip hcont t₀ x₀)).2

/-- Any other global solution with the same initial condition is the actual evolution. -/
theorem globalLipschitzEvolution_eq (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) {α : ℝ → E} {t₀ : ℝ} {x₀ : E}
    (hα₀ : α t₀ = x₀) (hα : IsIntegralCurve α f) :
    α = globalLipschitzEvolution hLip hcont t₀ x₀ :=
  ODE_solution_unique_univ (v := f) (s := fun _ ↦ Set.univ)
    (fun t ↦ (hLip t).lipschitzOnWith) (fun t ↦ ⟨hα t, trivial⟩)
    (fun t ↦ ⟨globalLipschitzEvolution_isIntegralCurve hLip hcont t₀ x₀ t, trivial⟩)
    (hα₀.trans (globalLipschitzEvolution_initial hLip hcont t₀ x₀).symm)

/-- Restarting an actual evolution at any intermediate time gives the same global
trajectory. This differs from [paperlib2026aa] by deriving the propagator law for
a constructed standard integral curve, with no supplied solution or evolution predicate. -/
@[main_result, cite paperlib2026aa (relation := adapted)]
theorem globalLipschitzEvolution_cocycle (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ t₁ t₂ : ℝ) (x₀ : E) :
    globalLipschitzEvolution hLip hcont t₁ (globalLipschitzEvolution hLip hcont t₀ x₀ t₁) t₂ =
      globalLipschitzEvolution hLip hcont t₀ x₀ t₂ := by
  have hh := globalLipschitzEvolution_eq hLip hcont (t₀ := t₁)
    (x₀ := globalLipschitzEvolution hLip hcont t₀ x₀ t₁) rfl
    (globalLipschitzEvolution_isIntegralCurve hLip hcont t₀ x₀)
  exact (congrFun hh t₂).symm

/-- Evolving to any time and then back recovers the initial state. -/
theorem globalLipschitzEvolution_inverse (hLip : ∀ t, LipschitzWith K (f t))
    (hcont : ∀ x, Continuous (fun t ↦ f t x)) (t₀ t₁ : ℝ) (x₀ : E) :
    globalLipschitzEvolution hLip hcont t₁ (globalLipschitzEvolution hLip hcont t₀ x₀ t₁) t₀ =
      x₀ := by
  rw [globalLipschitzEvolution_cocycle, globalLipschitzEvolution_initial]

end Complete

end ODE
