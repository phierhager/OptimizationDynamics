/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.OptimalControl.Nonanticipative
import Mathlib.Tactic.NormNum

/-!
# Nonanticipative Strategies and Causal Play Regression Tests (`13.08`)

Concrete non-vacuity and non-tautology witnesses for:
- `nonanticipative_state_causality`
- `feedback_induces_nonanticipative`
- `discrete_causal_play_existsUnique`
- `discreteGame_lower_le_upper`
-/

noncomputable section

open Set MeasureTheory Filter Topology
open OptimizationDynamics.OptimalControl

namespace OptimizationDynamicsTest.NonanticipativeControl

/-- Concrete controlled plant `x' = u + w` on `[0, 1]` with `u(t), w(t) ∈ [-1, 1]`. -/
private def disturbancePlant : ControlledCaratheodorySystem ℝ (ℝ × ℝ) :=
  ControlledCaratheodorySystem.ofCaratheodory
    (fun _ _ p ↦ p.1 + p.2) 0 1 (fun _ ↦ 0) (fun _ ↦ 2)
    (fun _ ↦ Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) zero_le_one
    integrableOn_zero (Eventually.of_forall fun _ ↦ le_rfl)
    (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (fun _ _ ↦ aestronglyMeasurable_const)
    (fun _ ↦ Eventually.of_forall fun _ ↦ continuous_fst.add continuous_snd)
    (ae_restrict_of_forall_mem measurableSet_Icc fun _ _ p hp ↦ by
      rw [mem_prod] at hp
      rw [Real.norm_eq_abs]
      have hu : |p.1| ≤ 1 := abs_le.mpr hp.1
      have hw : |p.2| ≤ 1 := abs_le.mpr hp.2
      calc |p.1 + p.2|
          ≤ |p.1| + |p.2| := abs_add_le _ _
        _ ≤ 2 := by linarith)
    (Eventually.of_forall fun _ _ _ _ _ ↦ by simp)

private theorem adm_w₁ :
    IsOpenLoopAdmissible (fun _ ↦ Icc (-1 : ℝ) 1) 0 1
      (fun t ↦ if t ≤ 1 / 2 then 0 else (1 : ℝ)) :=
  ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,
    ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
      dsimp; split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩

private theorem adm_w₂ :
    IsOpenLoopAdmissible (fun _ ↦ Icc (-1 : ℝ) 1) 0 1
      (fun t ↦ if t ≤ 1 / 2 then 0 else (-1 : ℝ)) :=
  ⟨Measurable.ite measurableSet_Iic measurable_const measurable_const,
    ae_restrict_of_forall_mem measurableSet_Icc fun s _ ↦ by
      dsimp; split_ifs <;> exact ⟨by norm_num, by norm_num⟩⟩

/-- Canceling strategy `α(w)(t) = -w(t)` is nonanticipative and yields causal state equality. -/
example :
    let α : (ℝ → ℝ) → (ℝ → ℝ) := fun w t ↦ -w t
    IsNonanticipative (fun _ ↦ Icc (-1 : ℝ) 1) (fun _ ↦ Icc (-1 : ℝ) 1) 0 1 α ∧
      let w₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else 1
      let w₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else -1
      ∃ (hpair₁ : IsOpenLoopAdmissible disturbancePlant.admissible 0 1 (fun s ↦ (α w₁ s, w₁ s)))
        (hpair₂ : IsOpenLoopAdmissible disturbancePlant.admissible 0 1 (fun s ↦ (α w₂ s, w₂ s))),
        EqOn (disturbancePlant.state (1 : ℝ) hpair₁) (disturbancePlant.state (1 : ℝ) hpair₂)
          (Icc 0 (1 / 2)) := by
  intro α
  have hα : IsNonanticipative (fun _ ↦ Icc (-1 : ℝ) 1) (fun _ ↦ Icc (-1 : ℝ) 1) 0 1 α := by
    refine ⟨fun {w} hw ↦ ⟨hw.1.neg, ?_⟩, fun {w₁ w₂} _ _ t _ heq ↦ ?_⟩
    · filter_upwards [hw.2] with s hs
      exact ⟨by linarith [hs.2], by linarith [hs.1]⟩
    · filter_upwards [heq] with s hs
      simp [α, hs]
  let w₁ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else 1
  let w₂ : ℝ → ℝ := fun t ↦ if t ≤ 1 / 2 then 0 else -1
  have heq_half : w₁ =ᵐ[volume.restrict (Icc 0 (1 / 2))] w₂ :=
    ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦ by
      simp only [w₁, w₂, hs.2, ↓reduceIte]
  exact ⟨hα, _, _, nonanticipative_state_causality disturbancePlant (fun _ ↦ rfl) hα (1 : ℝ)
    adm_w₁ adm_w₂ (1 / 2) ⟨by change (0 : ℝ) ≤ 1 / 2; norm_num,
      by change (1 / 2 : ℝ) ≤ 1; norm_num⟩ heq_half⟩

/-- Closed-loop state feedback `π(t, x) = 0` on `x' = -x + u + w` induces a nonanticipative
strategy. -/
example :
    ∃ α : (ℝ → ℝ) → (ℝ → ℝ),
      IsNonanticipative (fun _ ↦ (univ : Set ℝ)) (fun _ ↦ Icc (-1 : ℝ) 1) 0 1 α := by
  let f : ℝ → ℝ → ℝ → ℝ → ℝ := fun _ x u w ↦ -x + u + w
  let π : ℝ → ℝ → ℝ := fun _ _ ↦ 0
  have hcar : ∀ {w : ℝ → ℝ}, IsOpenLoopAdmissible (fun _ ↦ Icc (-1 : ℝ) 1) 0 1 w →
      ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (π t x) (w t)) 0 1 (fun _ ↦ 1) := by
    intro w hw
    have hfun : (fun t x ↦ f t x (π t x) (w t)) = fun t x ↦ -x + w t := by
      ext t x; dsimp [f, π]; ring
    rw [hfun]
    refine ⟨zero_le_one, integrableOn_const (hs := measure_Icc_lt_top.ne),
      Eventually.of_forall fun _ ↦ zero_le_one, fun x ↦ ?_, ?_, ?_⟩
    · exact continuous_const.aestronglyMeasurable.add hw.1.aestronglyMeasurable
    · refine (integrableOn_const (C := (1 : ℝ)) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_const.aestronglyMeasurable.add hw.1.aestronglyMeasurable) ?_
      filter_upwards [hw.2] with t ht
      change ‖-(0 : ℝ) + w t‖ ≤ 1
      rw [neg_zero, zero_add, Real.norm_eq_abs, abs_le]
      exact ht
    · refine Eventually.of_forall fun t x y ↦ ?_
      change ‖(-x + w t) - (-y + w t)‖ ≤ 1 * ‖x - y‖
      rw [one_mul, show (-x + w t) - (-y + w t) = -(x - y) by ring, norm_neg]
  refine ⟨feedbackStrategy f 0 1 (fun _ ↦ Icc (-1 : ℝ) 1) (fun _ ↦ 1) π (0 : ℝ) hcar,
    feedback_induces_nonanticipative f 0 1 zero_le_one (fun _ ↦ univ) (fun _ ↦ Icc (-1 : ℝ) 1)
      (fun _ ↦ 1) π (0 : ℝ) hcar ?_⟩
  intro _ _
  exact ⟨measurable_const, Eventually.of_forall fun _ ↦ mem_univ _⟩

/-- Discrete causal play between `α(w)(t) = -w(t)` and delayed strictly causal
`β(u)(t) = if t = 0 then 1 else u (t - 1)`. -/
example :
    let α : (ℕ → ℝ) → (ℕ → ℝ) := fun w t ↦ -w t
    let β : (ℕ → ℝ) → (ℕ → ℝ) := fun u t ↦ if t = 0 then 1 else u (t - 1)
    ∃! p : (ℕ → ℝ) × (ℕ → ℝ), p.1 = α p.2 ∧ p.2 = β p.1 := by
  intro α β
  refine discrete_causal_play_existsUnique (U := ℝ) (W := ℝ) ?_ ?_
  · intro w₁ w₂ t hle; simp [α, hle t le_rfl]
  · intro u₁ u₂ t hlt
    dsimp [β]
    split_ifs with ht
    · rfl
    · exact hlt (t - 1) (Nat.sub_lt (Nat.pos_of_ne_zero ht) Nat.one_pos)

/-- Discrete Elliott–Kalton minimax inequality witness on bounded binary plays `ℕ → Bool`. -/
example :
    let J : (ℕ → Bool) → (ℕ → Bool) → ℝ := fun u w ↦ if u 0 then 1 else if w 0 then 0 else 2
    (⨆ β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β},
      ⨅ α : {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ≤
    (⨅ α : {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ∧
    (⨅ α : {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α},
      ⨆ β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) ≤
    (⨅ u : ℕ → Bool, ⨆ w : ℕ → Bool, J u w) := by
  intro J
  have h_bdd_w : ∀ u : ℕ → Bool, BddAbove (range fun w : ℕ → Bool ↦ J u w) := fun _ ↦
    ⟨2, by rintro _ ⟨w, rfl⟩; dsimp [J]; split_ifs <;> norm_num⟩
  have h_bdd_β : ∀ α : {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α},
      BddAbove (range fun β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β} ↦
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) := fun _ ↦
    ⟨2, by rintro _ ⟨β, rfl⟩; dsimp [J]; split_ifs <;> norm_num⟩
  have h_bdd_α_low : ∀ β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β},
      BddBelow (range fun α : {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α} ↦
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) := fun _ ↦
    ⟨0, by rintro _ ⟨α, rfl⟩; dsimp [J]; split_ifs <;> norm_num⟩
  have h_bdd_α : BddBelow (range fun α :
      {α : (ℕ → Bool) → (ℕ → Bool) // DiscreteNonanticipative α} ↦
      ⨆ β : {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β},
        J (discreteCausalPlay α.2 β.2).1 (discreteCausalPlay α.2 β.2).2) :=
    ⟨0, by
      rintro _ ⟨α, rfl⟩
      have _ : Nonempty {β : (ℕ → Bool) → (ℕ → Bool) // DiscreteStrictlyCausal β} :=
        ⟨⟨fun _ _ ↦ false, discreteStrictlyCausal_const _⟩⟩
      exact le_ciSup_of_le (h_bdd_β α) (Classical.arbitrary _) (by
        dsimp [J]; split_ifs <;> norm_num)⟩
  exact discreteGame_lower_le_upper J h_bdd_w h_bdd_β h_bdd_α_low h_bdd_α

#print axioms nonanticipative_state_causality
#print axioms feedback_induces_nonanticipative
#print axioms discrete_causal_play_existsUnique
#print axioms discreteGame_lower_le_upper

end OptimizationDynamicsTest.NonanticipativeControl
