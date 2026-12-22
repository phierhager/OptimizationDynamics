/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Game.NonconvexBestResponseInclusion
import OptimizationDynamics.Convergence.Game.FastSwapRegret
import OptimizationDynamics.Convergence.Game.CFRPlus
import OptimizationDynamics.Convergence.Game.MCCFR

/-!
# Regression tests for Section 11 Checked extensions (`11.01`, `11.07`, `11.09`)

Exercises concrete non-vacuous instantiations of every `@[main_result]` theorem in
`NonconvexBestResponseInclusion`, `FastSwapRegret`, `CFRPlus`, and `MCCFR`, and prints axioms
for all 13 main results.
-/

open Finset Filter MeasureTheory Metric Set
open scoped Topology

namespace OptimizationDynamicsTest.BRSwapCFRChecked

open OptimizationDynamics OptimizationDynamics.Game

section NonconvexBRTests

/-- Discontinuous signum selector mapping into the nonconvex two-point compact set `{-1, 1}`. -/
noncomputable def signSelector (x : Unit → ℝ) : Unit → ℝ :=
  fun _ ↦ if x () ≤ 0 then 1 else -1

example : ODE.IsMarchaudMap (krasovskiiReg signSelector) :=
  krasovskii_reg_is_marchaud (M := 1) fun x ↦ by
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ ?_
    dsimp [signSelector]
    split_ifs <;> norm_num

example :
    let K : Unit → Set ℝ := fun _ ↦ ({-1, 1} : Set ℝ)
    let C : Set (Unit → ℝ) := Set.univ.pi fun i ↦ closure (convexHull ℝ (K i))
    ∃ γ : ℝ → Unit → ℝ,
      γ 0 = 0 ∧
      (∀ T ≥ 0, AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ t ≥ 0, γ t ∈ C) ∧
      ∀ᵐ t ∂volume.restrict (Ici 0),
        ∃ v, HasDerivAt γ v t ∧ v ∈ (fun w ↦ w - γ t) '' krasovskiiReg signSelector (γ t) := by
  let K : Unit → Set ℝ := fun _ ↦ ({-1, 1} : Set ℝ)
  have hK : ∀ i, IsCompact (K i) := fun _ ↦ (Set.toFinite ({-1, 1} : Set ℝ)).isCompact
  have hbr : ∀ x i, signSelector x i ∈ K i := fun x _ ↦ by
    dsimp [signSelector, K]; split_ifs <;> simp
  have hx0 : (0 : Unit → ℝ) ∈ Set.univ.pi fun i ↦ closure (convexHull ℝ (K i)) := fun _ _ ↦ by
    apply subset_closure
    have h1 : (-1 : ℝ) ∈ convexHull ℝ (K ()) := subset_convexHull ℝ _ (by simp [K])
    have h2 : (1 : ℝ) ∈ convexHull ℝ (K ()) := subset_convexHull ℝ _ (by simp [K])
    have hmid := (convex_convexHull ℝ (K ())) h1 h2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simpa [smul_eq_mul] using hmid
  exact exists_krasovskii_best_response_inclusion hK signSelector hbr hx0

abbrev TwoPoint : Type := {x : ℝ // x ∈ ({-1, 1} : Set ℝ)}

noncomputable instance : CompactSpace TwoPoint :=
  isCompact_iff_compactSpace.mp (Set.toFinite ({-1, 1} : Set ℝ)).isCompact

instance : Nonempty TwoPoint := ⟨⟨1, by simp⟩⟩

example (μ : Fin 2 → ProbabilityMeasure TwoPoint) (i : Fin 2) :
    (mixedMetricBR (A := fun _ ↦ TwoPoint)
      (fun p a ↦ if p = 0 then (a 0).1 * (a 1).1 else -(a 0).1 * (a 1).1)
      μ i).Nonempty := by
  have hcont : ∀ p : Fin 2, Continuous (fun a : Fin 2 → TwoPoint ↦
      if p = 0 then (a 0).1 * (a 1).1 else -(a 0).1 * (a 1).1) := fun p ↦ by
    by_cases hp : p = 0
    · simp only [hp, ↓reduceIte]
      exact (continuous_subtype_val.comp (continuous_apply 0)).mul
        (continuous_subtype_val.comp (continuous_apply 1))
    · simp only [hp, ↓reduceIte]
      exact ((continuous_subtype_val.comp (continuous_apply 0)).neg).mul
        (continuous_subtype_val.comp (continuous_apply 1))
  exact (mixed_nonconvex_br_closed_graph_and_nash _ hcont).1 μ i

example :
    ((0 : Unit → ℝ) ∈ (Set.univ.pi fun _ ↦ Icc (-1 : ℝ) 1) →
      ((0 : Unit → ℝ) ∈ (fun _ : Unit → ℝ ↦ ({0} : Set (Unit → ℝ))) 0 ↔
        (0 : Unit → ℝ) ∈ (fun w ↦ w - 0) '' ({0} : Set (Unit → ℝ)))) := by
  intro hx
  exact (banach_br_forward_invariance_and_nash
    (K := fun _ : Unit ↦ Icc (-1 : ℝ) 1)
    (fun _ ↦ isClosed_Icc)
    (fun _ ↦ convex_Icc _ _)
    (fun _ ↦ {0})
    (fun _ w hw _ _ ↦ by simp only [mem_singleton_iff] at hw; subst hw; norm_num)
    hx).1

end NonconvexBRTests

section FastSwapRegretTests

/-- Constant two-action loss sequence in `[-1, 1]` (range `D = 2`). -/
def mpLoss (_t : ℕ) (a : Fin 2) : ℝ := if a = 0 then 1 else -1

example (φ : Fin 2 → Fin 2) :
    let η : ℝ := Real.sqrt (8 * (Fintype.card (Fin 2) : ℝ) *
      Real.log (Fintype.card (Fin 2) : ℝ) / 4) / 2
    swapRegret mpLoss (blumMansourHedgeStrategy mpLoss η) 4 φ ≤
      2 * Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (4 : ℝ) *
        Real.log (Fintype.card (Fin 2) : ℝ) / 2) :=
  blum_mansour_hedge_swap_regret_le mpLoss (D := 2) (by norm_num)
    (by decide) (fun _ a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [mpLoss])
    (T := 4) (by decide) φ

example (φ : Fin 2 → Fin 2) :
    swapRegret mpLoss (epochBlumMansourHedge mpLoss 2 (fun _ ↦ 2)) (2 * 2) φ ≤
      (∑ _b ∈ range 2, (2 : ℝ)) *
        Real.sqrt ((Fintype.card (Fin 2) : ℝ) * (2 : ℝ) *
          Real.log (Fintype.card (Fin 2) : ℝ) / 2) :=
  multi_epoch_blum_mansour_hedge_swap_regret_le mpLoss (M := 2) (m := 2) (by decide)
    (by decide) (fun _ ↦ 2) (fun _ _ ↦ by norm_num)
    (fun _ _ _ _ a c ↦ by fin_cases a <;> fin_cases c <;> norm_num [mpLoss]) φ

example (φ : Fin 2 → Fin 2) :
    let x : ℕ → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    let Q : ℕ → Fin 2 → Fin 2 → ℝ := fun _ _ _ ↦ 1 / 2
    swapRegret mpLoss x 2 φ ≤
      (∑ i : Fin 2, ∑ t ∈ range 2,
        ((∑ j, Q t i j * (x t i * mpLoss t j)) - x t i * mpLoss t (φ i))) +
      (2 / 2) * ∑ _t ∈ range 2, (0 : ℝ) :=
  approx_fixed_point_swap_regret_le mpLoss (D := 2) (by norm_num)
    (fun _ a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [mpLoss])
    (fun _ _ ↦ 1 / 2)
    (fun _ ↦ mem_simplex.mpr ⟨fun _ ↦ by norm_num, by simp⟩)
    (fun _ _ _ ↦ 1 / 2)
    (fun _ _ ↦ mem_simplex.mpr ⟨fun _ ↦ by norm_num, by simp⟩)
    (fun _ ↦ 0)
    (fun _ ↦ by simp)
    2 φ

end FastSwapRegretTests

section CFRAndMCCFRTests

/-- Two-player zero-sum sequential matching pennies game tree with perfect recall. -/
noncomputable def seqMP : GameTree (Fin 2) (fun _ ↦ Unit) (fun _ _ ↦ Bool) :=
  .decision 0 () fun a₀ ↦
    .decision 1 () fun a₁ ↦
      .terminal fun i ↦
        if i = 0 then (if a₀ = a₁ then -1 else 1) else (if a₀ = a₁ then 1 else -1)

private lemma seqMP_chanceValid : seqMP.ChanceValid := by intro _ _; exact trivial

private lemma seqMP_leaf_hist {ℓ : GameTree.Leaf (Fin 2) (fun _ ↦ Unit) (fun _ _ ↦ Bool)}
    (hℓ : ℓ ∈ GameTree.leaves seqMP) (i : Fin 2) : ∃ a, ℓ.hist i = [⟨(), a⟩] := by
  dsimp only [seqMP, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  fin_cases i
  · exact ⟨a₀, by simp⟩
  · exact ⟨a₁, by simp⟩

private lemma seqMP_perfectRecall : seqMP.IsPerfectRecall := by
  refine ⟨?_, fun _ _ ↦ [], ?_⟩
  · intro ℓ hℓ i; obtain ⟨a, ha⟩ := seqMP_leaf_hist hℓ i; simp [ha]
  · intro ℓ hℓ i u p₁ p₂ a heq
    obtain ⟨a₀, ha₀⟩ := seqMP_leaf_hist hℓ i; rw [ha₀] at heq
    cases p₁ with
    | nil => rfl
    | cons _ tl => simp at heq

private lemma seqMP_zeroSum : ∀ ℓ ∈ seqMP.leaves, ℓ.loss 0 + ℓ.loss 1 = 0 := by
  intro ℓ hℓ
  dsimp only [seqMP, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  by_cases h : a₀ = a₁ <;> simp [h]

private lemma seqMP_bound : ∀ ℓ ∈ seqMP.leaves, ∀ i : Fin 2, |ℓ.loss i| ≤ 1 := by
  intro ℓ hℓ i
  dsimp only [seqMP, GameTree.leaves, GameTree.leavesAux] at hℓ
  simp only [List.mem_flatMap, List.mem_singleton] at hℓ
  obtain ⟨a₀, _, a₁, _, rfl⟩ := hℓ
  fin_cases i <;> by_cases h : a₀ = a₁ <;> norm_num [h]

example :
    let bAvg := GameTree.cfrPlusLinearAvgBehavioral seqMP_perfectRecall.2.choose seqMP 4
    (∀ i u, bAvg i u ∈ simplex Bool) ∧
      ∀ (i : Fin 2) (q : Unit → Bool → ℝ), (∀ u, q u ∈ simplex Bool) →
        GameTree.evalBehavioral seqMP bAvg i -
          GameTree.evalBehavioral seqMP (Function.update bAvg i q) i ≤
        (∑ _k : Fin 2, ∑ _u : Unit, (4 * (1 : ℝ)) * Real.sqrt (Fintype.card Bool : ℝ)) /
          Real.sqrt 4 :=
  GameTree.cfr_plus_linear_avg_nash_gap_rate seqMP seqMP_perfectRecall seqMP_chanceValid
    seqMP_zeroSum (M := 1) zero_le_one seqMP_bound (T := 4) (by decide)

example (q : Unit → Bool → ℝ) (hq : ∀ u, q u ∈ simplex Bool) :
    ∑ r ∈ range 4,
      (GameTree.evalBehavioral seqMP (GameTree.cfrPlusStrategy seqMP r) 0 -
        GameTree.evalBehavioral seqMP
          (Function.update (GameTree.cfrPlusStrategy seqMP r) 0 q) 0) ≤
    ∑ _u : Unit, (2 * (1 : ℝ)) * Real.sqrt ((Fintype.card Bool : ℝ) * 4) :=
  GameTree.cfr_plus_regret_matching_rate 0 seqMP seqMP_perfectRecall seqMP_chanceValid
    (M := 1) zero_le_one (fun ℓ hℓ ↦ seqMP_bound ℓ hℓ 0) q hq 4

section MCCFRCoinTest

local instance : MeasurableSpace Bool := ⊤

/-- Non-vacuous fair-coin witness for `mccfr_unbiased_cf_estimator`. -/
noncomputable def coinMeas : Measure Bool :=
  (2⁻¹ : ENNReal) • Measure.dirac true + (2⁻¹ : ENNReal) • Measure.dirac false

local instance : IsProbabilityMeasure coinMeas := by
  refine ⟨?_⟩
  simp only [coinMeas, Measure.coe_add, Measure.coe_smul, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, measure_univ, mul_one]
  exact ENNReal.inv_two_add_inv_two

example :
    let g : Bool → Bool → ℝ := fun _ s ↦ if s then 1 else -1
    let q : Bool → Bool → ℝ := fun _ _ ↦ 1 / 2
    let vHat : Bool → ℝ := fun ω ↦ g ω ω / q ω ω
    (coinMeas[vHat | ⊥] =ᵐ[coinMeas] fun ω ↦ ∑ s : Bool, g ω s) ∧
    (coinMeas[fun ω ↦ (vHat ω - ∑ s : Bool, g ω s) ^ 2 | ⊥] ≤ᵐ[coinMeas]
      fun ω ↦ ∑ s : Bool, (g ω s) ^ 2 / q ω s) := by
  have hhalf (s : Bool) : coinMeas {s} = 2⁻¹ := by
    cases s <;>
      simp [coinMeas, Measure.coe_add, Measure.coe_smul, Measure.dirac_apply' _ (show
        MeasurableSet ({_} : Set Bool) from trivial)]
  have h := GameTree.mccfr_unbiased_cf_estimator (Ω := Bool) (S := Bool)
    (m := ⊥) (mΩ := inferInstance) bot_le coinMeas
    (fun _ s ↦ if s then 1 else -1) (fun _ _ ↦ 1 / 2) id
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ stronglyMeasurable_const)
    (fun _ _ ↦ by norm_num) (fun _ ↦ trivial)
    (fun s ↦ by
      have hset : {ω : Bool | id ω = s} = {s} := by ext ω; simp
      have hval : coinMeas.real {ω : Bool | id ω = s} = 1 / 2 := by
        rw [hset, Measure.real, hhalf s]; norm_num
      have hint : ∫ ω, Set.indicator {ω : Bool | id ω = s} (fun _ ↦ (1 : ℝ)) ω ∂coinMeas =
          1 / 2 := by
        rw [integral_indicator (by trivial : MeasurableSet _), setIntegral_const,
          smul_eq_mul, mul_one, hval]
      rw [condExp_bot]
      exact Filter.EventuallyEq.of_eq (by funext _; exact hint))
    (fun _ ↦ Integrable.of_finite) (fun _ ↦ Integrable.of_finite) Integrable.of_finite
  exact h

end MCCFRCoinTest

end CFRAndMCCFRTests

#print axioms OptimizationDynamics.Game.krasovskii_reg_is_marchaud
#print axioms OptimizationDynamics.Game.exists_krasovskii_best_response_inclusion
#print axioms OptimizationDynamics.Game.mixed_nonconvex_br_closed_graph_and_nash
#print axioms OptimizationDynamics.Game.banach_br_forward_invariance_and_nash
#print axioms OptimizationDynamics.Game.blum_mansour_hedge_swap_regret_le
#print axioms OptimizationDynamics.Game.blum_mansour_hedge_approx_correlated_equilibrium
#print axioms OptimizationDynamics.Game.blum_mansour_blackbox_swap_regret_le
#print axioms OptimizationDynamics.Game.approx_fixed_point_swap_regret_le
#print axioms OptimizationDynamics.Game.multi_epoch_blum_mansour_hedge_swap_regret_le
#print axioms OptimizationDynamics.Game.GameTree.cfr_plus_regret_matching_rate
#print axioms OptimizationDynamics.Game.GameTree.cfr_plus_linear_avg_nash_gap_rate
#print axioms OptimizationDynamics.Game.GameTree.mccfr_unbiased_cf_estimator
#print axioms OptimizationDynamics.Game.GameTree.mccfr_zero_sum_nash_gap_high_prob

end OptimizationDynamicsTest.BRSwapCFRChecked
