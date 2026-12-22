/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.FilippovCesariAdvanced
import OptimizationDynamics.OptimalControl.RelaxedAdvanced
import OptimizationDynamics.OptimalControl.RelaxedNoncompact
import OptimizationDynamics.OptimalControl.TonelliCesariUnbounded
import OptimizationDynamics.OptimalControl.VariationsAdvanced

/-! # Concrete Witnesses and Axiom Audit for `13.12`–`13.14`

Tests concrete non-vacuous instantiations of the new `@[main_result]` theorems in:
- `13.12`: `FilippovCesariAdvanced`, `TonelliCesariUnbounded`
- `13.13`: `RelaxedAdvanced`, `RelaxedNoncompact`
- `13.14`: `VariationsAdvanced`
and prints axioms for every new `@[main_result]` declaration.
-/

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.OptimalControl

section Witnesses

/-- Concrete `13.12` unbounded Filippov selection on `U = ℝ` (noncompact σ-compact Polish). -/
example : ∃ u : ℝ → ℝ, Measurable u ∧ ∀ t : ℝ, (u t) ^ 2 = t ^ 2 ∧ |u t| ≤ |t| + 1 := by
  refine exists_unbounded_filippov_measurable_selection
    (U := ℝ) (E := ℝ)
    (f := fun _ u ↦ u ^ 2) (L := fun _ u ↦ |u|) (v := fun t ↦ t ^ 2) (r := fun t ↦ |t| + 1)
    (fun _ ↦ measurable_const) (fun _ ↦ continuous_pow 2)
    (fun _ ↦ measurable_const) (fun _ ↦ continuous_abs)
    (continuous_pow 2).measurable (continuous_abs.measurable.add measurable_const)
    fun t ↦ ⟨t, rfl, by linarith⟩

/-- Concrete `13.12` constrained Filippov–Cesari optimal control on compact `U = [-1, 1]`. -/
example :
    ∃ (x_opt : ℝ → ℝ) (u_opt : ℝ → Set.Icc (-1 : ℝ) 1),
      IsConstrainedBolzaAdmissible (fun _ _ (u : Set.Icc (-1 : ℝ) 1) ↦ (u : ℝ)) 0 1 0
        (Icc (-2) 2) (Icc (-1) 1) univ x_opt u_opt := by
  have : Nonempty (Set.Icc (-1 : ℝ) 1) := ⟨⟨0, by norm_num⟩⟩
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      Convex ℝ {q : ℝ × ℝ | ∃ u : Set.Icc (-1 : ℝ) 1, q.1 = (u : ℝ) ∧ (u : ℝ) ^ 2 ≤ q.2} := by
    rintro _ _ _ ⟨v₁, r₁⟩ ⟨u₁, h1, h1r⟩ ⟨v₂, r₂⟩ ⟨u₂, h2, h2r⟩ α β hα hβ hαβ
    have hu_mem : α * (u₁ : ℝ) + β * (u₂ : ℝ) ∈ Icc (-1 : ℝ) 1 := by
      constructor <;> nlinarith [u₁.2.1, u₁.2.2, u₂.2.1, u₂.2.2]
    refine ⟨⟨α * (u₁ : ℝ) + β * (u₂ : ℝ), hu_mem⟩, ?_, ?_⟩
    · change α * v₁ + β * v₂ = α * (u₁ : ℝ) + β * (u₂ : ℝ)
      dsimp only at h1 h2; rw [h1, h2]
    · simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
      have hsq : (α * (u₁ : ℝ) + β * (u₂ : ℝ)) ^ 2 ≤
          α * (u₁ : ℝ) ^ 2 + β * (u₂ : ℝ) ^ 2 := by
        have hdiff : α * (u₁ : ℝ) ^ 2 + β * (u₂ : ℝ) ^ 2 -
            (α * (u₁ : ℝ) + β * (u₂ : ℝ)) ^ 2 = α * β * ((u₁ : ℝ) - (u₂ : ℝ)) ^ 2 := by
          rw [show β = 1 - α by linarith]; ring
        nlinarith [mul_nonneg hα hβ, sq_nonneg ((u₁ : ℝ) - (u₂ : ℝ))]
      nlinarith
  have hfeas : IsConstrainedBolzaAdmissible (fun _ _ (u : Set.Icc (-1 : ℝ) 1) ↦ (u : ℝ)) 0 1 0
      (Icc (-2) 2) (Icc (-1) 1) univ (fun _ ↦ (0 : ℝ)) (fun _ ↦ ⟨0, by norm_num⟩) := by
    refine ⟨measurable_const, fun _ _ ↦ mem_univ _, rfl,
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦ by norm_num, by norm_num, ?_⟩
    exact Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ)
  obtain ⟨x_opt, u_opt, hopt, _⟩ :=
    exists_constrained_filippov_cesari_optimal_control
      (E := ℝ) (U := Set.Icc (-1 : ℝ) 1)
      (fun _ _ u ↦ (u : ℝ)) (fun _ _ u ↦ (u : ℝ) ^ 2) (fun z ↦ z)
      (by norm_num : (0 : ℝ) < 1) 0 isClosed_Icc isClosed_Icc (C := 1) (by norm_num)
      (continuous_subtype_val.comp continuous_snd)
      ((continuous_subtype_val.comp continuous_snd).pow 2)
      continuous_id.lowerSemicontinuous
      (fun _ _ _ u ↦ by
        simp only [Real.norm_eq_abs, one_mul]
        have := abs_le.mpr u.2; linarith [abs_nonneg (‹ℝ›)])
      (fun _ _ _ u ↦ by
        simp only [one_mul]
        have : |(u : ℝ) ^ 2| ≤ 1 := by
          rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [u.2.1, u.2.2]
        linarith [norm_nonneg (‹ℝ›)])
      hQ ⟨_, _, hfeas⟩
  exact ⟨x_opt, u_opt, hopt⟩

/-- Concrete `13.12` unbounded Tonelli–Cesari optimal control on `U_set = univ ⊆ ℝ`. -/
example :
    ∃ (x_opt : ℝ → ℝ) (u_opt : ℝ → ℝ),
      IsConstrainedBolzaAdmissible (fun _ _ u ↦ u) 0 1 0
        (Icc (-2) 2) (Icc (-1) 1) univ x_opt u_opt := by
  have hQ : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x : ℝ,
      Convex ℝ {q : ℝ × ℝ | ∃ u ∈ (univ : Set ℝ), q.1 = u ∧ u ^ 2 ≤ q.2} := by
    rintro _ _ _ ⟨v₁, r₁⟩ ⟨u₁, _, h1, h1r⟩ ⟨v₂, r₂⟩ ⟨u₂, _, h2, h2r⟩ α β hα hβ hαβ
    refine ⟨α * u₁ + β * u₂, mem_univ _, by
      change α * v₁ + β * v₂ = α * u₁ + β * u₂; dsimp only at h1 h2; rw [h1, h2], ?_⟩
    simp only [Prod.smul_snd, Prod.snd_add, smul_eq_mul]
    have hdiff : α * u₁ ^ 2 + β * u₂ ^ 2 - (α * u₁ + β * u₂) ^ 2 = α * β * (u₁ - u₂) ^ 2 := by
      rw [show β = 1 - α by linarith]; ring
    nlinarith [mul_nonneg hα hβ, sq_nonneg (u₁ - u₂)]
  have hfeas : IsConstrainedBolzaAdmissible (fun _ _ (u : ℝ) ↦ u) 0 1 0
      (Icc (-2) 2) (Icc (-1) 1) univ (fun _ ↦ (0 : ℝ)) (fun _ ↦ (0 : ℝ)) :=
    ⟨measurable_const, fun _ _ ↦ mem_univ _, rfl,
      (LipschitzWith.const (0 : ℝ)).lipschitzOnWith.absolutelyContinuousOnInterval,
      fun _ _ ↦ by norm_num, by norm_num,
      Eventually.of_forall fun t ↦ hasDerivAt_const t (0 : ℝ)⟩
  obtain ⟨x_opt, u_opt, hopt, _⟩ :=
    exists_unbounded_filippov_cesari_optimal_control
      (E := ℝ) (V := ℝ) (fun _ _ u ↦ u) (fun _ _ u ↦ u ^ 2) (fun z ↦ z)
      (by norm_num : (0 : ℝ) < 1) 0 isClosed_Icc isClosed_Icc isClosed_univ
      (C_f := 1) (c₀ := 0) (cΦ := 1) (by norm_num) (by norm_num)
      (θ := fun r ↦ r ^ 2)
      continuous_snd (continuous_snd.pow 2) continuous_id.lowerSemicontinuous
      (fun z hz ↦ by linarith [hz.1])
      (fun _ _ x u ↦ by simp only [one_mul]; linarith [norm_nonneg x])
      (fun _ _ _ u ↦ by simp [Real.norm_eq_abs])
      (fun r _ ↦ by simp; linarith [sq_nonneg r])
      (tendsto_id.congr' (by
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with r hr
        dsimp; field_simp))
      hQ ⟨_, _, hfeas, integrableOn_const (hs := measure_Icc_lt_top.ne)⟩
  exact ⟨x_opt, u_opt, hopt⟩

/-- Concrete `13.13` constrained relaxed optimal control on nonconvex `U = {-1, 1} ⊆ ℝ`. -/
example :
    ∃ (x_opt : ℝ → ℝ) (ν_opt : ℝ → ProbabilityMeasure ({-1, 1} : Set ℝ)),
      IsConstrainedRelaxedAdmissible (fun _ _ (u : ({-1, 1} : Set ℝ)) ↦ (u : ℝ)) 0 1 0
        (Icc (-2) 2) (Icc (-1) 1) x_opt ν_opt := by
  let U2 : Set ℝ := {-1, 1}
  have : CompactSpace U2 := isCompact_iff_compactSpace.mp (by
    change IsCompact ({(-1 : ℝ), 1} : Set ℝ)
    exact (Set.finite_singleton (1 : ℝ) |>.insert (-1)).isCompact)
  have : Nonempty U2 := ⟨⟨1, by simp [U2]⟩⟩
  let f : ℝ → ℝ → U2 → ℝ := fun _ _ u ↦ (u : ℝ)
  let L : ℝ → ℝ → U2 → ℝ := fun _ x _ ↦ |x|
  have hfeas : IsConstrainedRelaxedAdmissible f 0 1 0 (Icc (-2) 2) (Icc (-1) 1)
      (fun t ↦ t) (fun _ ↦ ⟨Measure.dirac ⟨1, by simp [U2]⟩, inferInstance⟩) := by
    refine ⟨⟨fun _ ↦ measurable_const, rfl,
      (LipschitzWith.id).lipschitzOnWith.absolutelyContinuousOnInterval, ?_⟩,
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩, by norm_num⟩
    exact Eventually.of_forall fun t ↦ by
      have h : HasDerivAt (fun s : ℝ ↦ s) 1 t := hasDerivAt_id' t
      have h_eq : relaxedDrift f (fun _ ↦ ⟨Measure.dirac ⟨1, by simp [U2]⟩, inferInstance⟩)
          t t = 1 := by
        simp [relaxedDrift, f, integral_dirac]
      rwa [h_eq]
  obtain ⟨x_opt, ν_opt, hopt, _⟩ :=
    exists_constrained_relaxed_optimal_control (E := ℝ) (U := U2) f L (fun _ ↦ 0)
      (by norm_num : (0 : ℝ) < 1) 0 isClosed_Icc isClosed_Icc (C := 1) (by norm_num)
      (continuous_subtype_val.comp continuous_snd)
      ((continuous_snd.comp continuous_fst).abs)
      continuous_const.lowerSemicontinuous
      (fun _ _ x u ↦ by
        rcases u.2 with h | h
        · simp [f, h]
        · have hu1 : (u : ℝ) = 1 := h
          simp [f, hu1])
      (fun _ _ x _ ↦ by
        simp only [L, one_mul, abs_abs, Real.norm_eq_abs]; linarith [abs_nonneg x])
      ⟨_, _, hfeas⟩
  exact ⟨x_opt, ν_opt, hopt⟩

/-- Concrete `13.14` switching-time sensitivity for `x' = 1` on `[0, τ₀]` and `x' = 2` on `[τ₀, 2]`:
exact jump sensitivity `δx t = -1` for `t ∈ (1, 2]`. -/
example :
    ∀ t ∈ Ioc (1 : ℝ) 2,
      HasDerivAt (fun τ ↦ if t ≤ τ then t else 2 * t - τ) (-1) 1 := by
  let x : ℝ → ℝ → ℝ := fun τ s ↦ if s ≤ τ then s else 2 * s - τ
  have h := hasDerivAt_switching_time_state (E := ℝ) (a := 0) (b := 2) (τ₀ := 1) (r := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num)
    (f₀ := fun _ _ ↦ (1 : ℝ)) (f₁ := fun _ _ ↦ (2 : ℝ)) (x := x)
    continuousOn_const continuousOn_const (L₀ := 0) (L₁ := 0) (by norm_num) (by norm_num)
    (fun _ _ _ _ ↦ by simp) (fun _ _ _ _ ↦ by simp)
    (fun τ _ ↦ by
      have heq : x τ = fun s ↦ s + max 0 (s - τ) := by
        ext s; dsimp [x]; by_cases hst : s ≤ τ
        · simp [hst]
        · simp [hst, max_eq_right (sub_nonneg.mpr (le_of_not_ge hst))]; ring
      rw [heq]; exact (continuous_id.add
        (continuous_const.max (continuous_id.sub continuous_const))).continuousOn)
    (fun τ _ s hs ↦ by simp [x, hs.2])
    (fun τ _ s hs ↦ by
      dsimp [x]; by_cases hst : s = τ
      · subst hst; simp
      · have hgt : ¬ s ≤ τ := not_le.mpr (lt_of_le_of_ne hs.1 (Ne.symm hst))
        simp [hgt]; ring)
    (fun τ _ s hs ↦ by
      dsimp [x]
      rw [ite_eq_left (hs.2.trans (min_le_left _ _)),
        ite_eq_left (hs.2.trans (min_le_right _ _))])
    (A₁ := fun _ ↦ (0 : ℝ →L[ℝ] ℝ)) continuousOn_const
    (fun η hη ↦ ⟨1, zero_lt_one, fun _ _ _ _ ↦ by
      simp only [sub_self, zero_apply, norm_zero, Real.norm_eq_abs]; positivity⟩)
    (δx := fun _ ↦ (-1 : ℝ)) continuousOn_const
    (fun t _ ↦ by norm_num)
  exact h.2

end Witnesses

#print axioms OptimizationDynamics.OptimalControl.exists_unbounded_filippov_measurable_selection
#print axioms OptimizationDynamics.OptimalControl.exists_constrained_filippov_cesari_optimal_control
#print axioms OptimizationDynamics.OptimalControl.exists_unbounded_filippov_cesari_optimal_control
#print axioms OptimizationDynamics.OptimalControl.exists_constrained_relaxed_optimal_control
#print axioms OptimizationDynamics.OptimalControl.exists_ordinary_approx_in_open_constraints
#print axioms OptimizationDynamics.OptimalControl.inf_ordinary_eq_min_relaxed_constrained
#print axioms OptimizationDynamics.OptimalControl.exists_noncompact_ordinary_approx_of_relaxed
#print axioms OptimizationDynamics.OptimalControl.second_order_needle_variation
#print axioms OptimizationDynamics.OptimalControl.hasDerivAt_switching_time_state
#print axioms OptimizationDynamics.OptimalControl.hasDerivAt_switching_time_bolza
