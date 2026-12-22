/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.MarchaudCalculus
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.MeasurableNonautonomous
public import OptimizationDynamics.Foundations.Analysis.ODE.Filippov.NonautonomousMaximal

/-!
# Tests for measurable nonautonomous inclusions, Marchaud calculus, and Filippov theory
(`3.06`–`3.08`)

Exercises concrete instances of:
1. `3.07`: discontinuous time-switching inclusion `F t x = if t < 1 then [-1, 1] else [0, 2]`.
2. `3.08`: Marchaud closure calculus (`add`, `smul`, `of_continuousLinearMap`, `const`),
   infinite-dimensional Hilbert weak Marchaud existence, and funnel compactness.
3. `3.06`: nonautonomous discontinuous Filippov sliding ODE
   `f t x = (if t < 1 then 1 else 2) * (if x < 0 then 1 else -1)` and open-domain maximal
   forward continuation.
4. `#print axioms` checks on every new `@[main_result]` declaration.
-/

@[expose] public section

open Filter MeasureTheory Metric Set Topology
open scoped NNReal Pointwise

section InclusionTest

/-- Time-switching correspondence on `ℝ`: `[-1, 1]` for `t < 1`, `[0, 2]` for `t ≥ 1`. -/
def switchingF (t _x : ℝ) : Set ℝ :=
  if t < 1 then Icc (-1) 1 else Icc 0 2

/-- Concrete solution existence for the discontinuous time-switching inclusion (`3.07`). -/
example : ∃ γ : ℝ → ℝ, γ 0 = 0 ∧
    AbsolutelyContinuousOnInterval γ 0 2 ∧
    ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 2), ∃ v, HasDerivAt γ v t ∧ v ∈ switchingF t (γ t) := by
  refine ODE.exists_measurable_nonautonomous_inclusion_solution (a := 0) (b := 2)
    (by norm_num) (k := fun _ ↦ 2) continuousOn_const.integrableOn_Icc
    (Eventually.of_forall fun _ ↦ by norm_num)
    (fun t _ ↦ by dsimp only [switchingF]; split_ifs <;> exact ⟨0, by norm_num, by norm_num⟩)
    (fun t _ ↦ by dsimp only [switchingF]; split_ifs <;> exact convex_Icc _ _)
    (fun t _ ↦ by dsimp only [switchingF]; split_ifs <;> exact isCompact_Icc)
    (Eventually.of_forall fun t ↦ upperHemicontinuous_iff.mpr fun _ _ hU ↦
      Eventually.of_forall fun _ ↦ by simpa [switchingF] using hU)
    (fun _ U _ ↦ by
      have h_eq : {t : ℝ | (switchingF t 0 ∩ U).Nonempty} =
          (Iio 1 ∩ {t | (Icc (-1 : ℝ) 1 ∩ U).Nonempty}) ∪
          (Ici 1 ∩ {t | (Icc (0 : ℝ) 2 ∩ U).Nonempty}) := by
        ext t; by_cases ht : t < 1
        · simp [switchingF, ht]
        · simp [switchingF, ht, le_of_not_gt ht]
      change MeasurableSet {t : ℝ | (switchingF t 0 ∩ U).Nonempty}
      rw [h_eq]
      exact (measurableSet_Iio.inter (by
        by_cases h : (Icc (-1 : ℝ) 1 ∩ U).Nonempty <;> simp [h])).union
        (measurableSet_Ici.inter (by
          by_cases h : (Icc (0 : ℝ) 2 ∩ U).Nonempty <;> simp [h])))
    (Eventually.of_forall fun t x v hv ↦ by
      have hvn : ‖v‖ ≤ 2 := by
        dsimp only [switchingF] at hv
        split_ifs at hv <;> (rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [hv.1, hv.2])
      nlinarith [norm_nonneg x])
    0

end InclusionTest

section MarchaudTest

/-- Closure calculus + funnel compactness on `ℝ` for `x ↦ {-x} + [-1, 1]` (`3.08`). -/
example :
    let F : ℝ → Set ℝ :=
      (fun x ↦ ({(-ContinuousLinearMap.id ℝ ℝ) x} : Set ℝ)) +
        (fun _ ↦ (2 : ℝ) • Icc (-1 / 2 : ℝ) (1 / 2))
    let S : Set C(Icc (0 : ℝ) 1, ℝ) :=
      {γ | γ ⟨0, by norm_num⟩ ∈ Icc (-1 : ℝ) 1 ∧
        ∃ g : ℝ → ℝ, (∀ t : Icc (0 : ℝ) 1, g t.1 = γ t) ∧
          ODE.IsInclusionSolutionOn 0 1 F g}
    S.Nonempty ∧ IsCompact S := by
  intro F S
  have h1 := ODE.IsMarchaudMap.of_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
  have h2 := (ODE.IsMarchaudMap.const (C := Icc (-1 / 2 : ℝ) (1 / 2))
    ⟨0, by norm_num, by norm_num⟩ (convex_Icc _ _) isCompact_Icc).smul 2
  have hF : ODE.IsMarchaudMap F := h1.add h2
  exact ODE.marchaud_solution_funnel_isCompact (by norm_num) hF isCompact_Icc
    ⟨0, by norm_num, by norm_num⟩

/-- Weak Marchaud global forward existence on `ℝ` (`3.08`). -/
example : ∃ γ : ℝ → ℝ, γ 0 = 1 ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
    (∀ t ≥ 0, ∃ C : NNReal, ‖γ t‖ + 1 ≤ 2 * Real.exp ((C : ℝ) * (t - 0))) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ ({-γ t} : Set ℝ) := by
  have hM := ODE.IsWeakMarchaudMap.of_continuousLinearMap (-ContinuousLinearMap.id ℝ ℝ)
  obtain ⟨γ, h0, hAC, hEnv, hDer⟩ := hM.exists_global_solution 0 1
  refine ⟨γ, h0, hAC, fun t ht ↦ ⟨hM.linearGrowth.choose, ?_⟩, hDer⟩
  have h := hEnv t ht; norm_num at h ⊢; exact h

end MarchaudTest

section FilippovTest

/-- Nonautonomous discontinuous sliding field on `ℝ`:
`f t x = (if t < 1 then 1 else 2) * (if x < 0 then 1 else -1)`. -/
noncomputable def slidingF (t x : ℝ) : ℝ :=
  (if t < 1 then (1 : ℝ) else 2) * (if x < 0 then 1 else -1)

/-- Concrete global nonautonomous Filippov existence (`3.06`). -/
example : ∃ γ : ℝ → ℝ, γ 0 = 0 ∧
    (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
    ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      ∃ v, HasDerivAt γ v t ∧ v ∈ ODE.nonautonomousFilippovSet volume slidingF t (γ t) := by
  have hmeas_t : Measurable (fun p : ℝ × ℝ ↦ if p.1 < 1 then (1 : ℝ) else 2) :=
    Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_const measurable_const
  have hmeas_x : Measurable (fun p : ℝ × ℝ ↦ if p.2 < 0 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_Iio.preimage measurable_snd) measurable_const measurable_const
  have hf_meas : Measurable (Function.uncurry slidingF) := hmeas_t.mul hmeas_x
  exact ODE.exists_nonautonomous_filippov_solution (μ := volume) hf_meas
    (k := fun _ ↦ 2) (fun _ ↦ by norm_num) (fun _ _ ↦ continuousOn_const.integrableOn_Icc)
    (fun t ↦ Eventually.of_forall fun x ↦ by
      have h1 : |if t < 1 then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
      have h2 : |if x < 0 then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> norm_num
      rw [slidingF, Real.norm_eq_abs, abs_mul]
      calc |if t < 1 then (1 : ℝ) else 2| * |if x < 0 then (1 : ℝ) else -1|
          ≤ 2 * 1 := mul_le_mul h1 h2 (abs_nonneg _) (by norm_num)
        _ ≤ 2 * (1 + ‖x‖) := by linarith [norm_nonneg x])
    0

/-- Concrete open-domain maximal forward Filippov continuation on `Ioo (-1) 1` (`3.06`). -/
example : ∃ (T : WithTop ℝ) (γ : ℝ → ℝ), (0 : WithTop ℝ) < T ∧ γ 0 = 0 ∧
    (∀ t : ℝ, 0 ≤ t → (t : WithTop ℝ) < T → γ t ∈ Ioo (-1 : ℝ) 1) ∧
    (∀ b : ℝ, 0 ≤ b → (b : WithTop ℝ) < T → AbsolutelyContinuousOnInterval γ 0 b) ∧
    (∀ᵐ t ∂volume.restrict {t : ℝ | 0 ≤ t ∧ (t : WithTop ℝ) < T},
      ∃ v, HasDerivAt γ v t ∧ v ∈ ODE.nonautonomousFilippovSet volume slidingF t (γ t)) ∧
    (∀ T_fin : ℝ, T = (T_fin : WithTop ℝ) → ∀ K ⊆ Ioo (-1 : ℝ) 1, IsCompact K →
      ∃ t ∈ Ico 0 T_fin, γ t ∉ K) := by
  have hmeas_t : Measurable (fun p : ℝ × ℝ ↦ if p.1 < 1 then (1 : ℝ) else 2) :=
    Measurable.ite (measurableSet_Iio.preimage measurable_fst) measurable_const measurable_const
  have hmeas_x : Measurable (fun p : ℝ × ℝ ↦ if p.2 < 0 then (1 : ℝ) else -1) :=
    Measurable.ite (measurableSet_Iio.preimage measurable_snd) measurable_const measurable_const
  have hf_meas : Measurable (Function.uncurry slidingF) := hmeas_t.mul hmeas_x
  exact ODE.filippov_maximal_forward_extension (μ := volume) isOpen_Ioo hf_meas
    (fun x hx ↦ by
      let r := min (x - (-1)) (1 - x) / 2
      have hr : 0 < r := half_pos (lt_min (by linarith [hx.1]) (by linarith [hx.2]))
      refine ⟨r, hr, fun y hy ↦ ?_, fun _ ↦ 2, fun _ ↦ by norm_num,
        fun _ _ _ ↦ continuousOn_const.integrableOn_Icc, fun t ↦ Eventually.of_forall fun y _ ↦ ?_⟩
      · rw [mem_closedBall, Real.dist_eq, abs_le] at hy
        dsimp only [r] at hy
        exact ⟨by linarith [hx.1, hy.1, min_le_left (x - (-1)) (1 - x)],
          by linarith [hx.2, hy.2, min_le_right (x - (-1)) (1 - x)]⟩
      · have h1 : |if t < 1 then (1 : ℝ) else 2| ≤ 2 := by split_ifs <;> norm_num
        have h2 : |if y < 0 then (1 : ℝ) else -1| ≤ 1 := by split_ifs <;> norm_num
        rw [slidingF, Real.norm_eq_abs, abs_mul]
        nlinarith [abs_nonneg (if t < 1 then (1 : ℝ) else 2),
          abs_nonneg (if y < 0 then (1 : ℝ) else -1)])
    (by norm_num : (0 : ℝ) ∈ Ioo (-1 : ℝ) 1)

end FilippovTest

#print axioms ODE.exists_hilbert_measurable_inclusion_solution
#print axioms ODE.exists_global_hilbert_measurable_inclusion_solution
#print axioms ODE.exists_measurable_nonautonomous_inclusion_solution
#print axioms ODE.IsWeakMarchaudMap.exists_global_solution
#print axioms ODE.marchaud_parameter_stability
#print axioms ODE.marchaud_solution_funnel_isCompact
#print axioms ODE.nonempty_filippovSet_of_reflexive
#print axioms ODE.measurable_supportFun_nonautonomousFilippovSet
#print axioms ODE.isEffrosMeasurable_nonautonomousFilippovSet
#print axioms ODE.exists_nonautonomous_filippov_solution
#print axioms ODE.filippov_maximal_forward_extension
#print axioms ODE.exists_hilbert_filippov_solution
