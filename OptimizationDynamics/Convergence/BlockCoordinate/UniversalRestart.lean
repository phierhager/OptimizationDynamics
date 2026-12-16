/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/RestartedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026y]).
Changes: constructed universal periods and counts, shared actual rational acceleration,
derived epoch products, and a raw exact count of coordinate evaluations.
-/

module

public import OptimizationDynamics.Dynamics.CoordinateRestartSchedule
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
public import OptimizationDynamics.Dynamics.GradientDescent
public import OptimizationDynamics.Dynamics.RestartedAcceleratedBlockGradient
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.BlockCoordinate.Restarted

/-! # Counted long epochs and actual universal accelerated coordinate restarts -/

@[expose] public section

open Set MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace OptimizationDynamics

private lemma epoch_factor_le_half {M C : ℝ} (hM : 0 < M) (hC : 0 ≤ C) {k : ℕ}
    (hk : Nat.ceil (Real.sqrt (8 * M ^ 2 * C)) + 1 ≤ k) :
    4 * M ^ 2 / (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * C ≤ 1 / 2 := by
  have hn : Nat.ceil (Real.sqrt (8 * M ^ 2 * C)) ≤ k - 1 := by omega
  have hnr : (Nat.ceil (Real.sqrt (8 * M ^ 2 * C)) : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by
    exact_mod_cast hn
  have hroot := (Nat.le_ceil (Real.sqrt (8 * M ^ 2 * C))).trans hnr
  have hden : 0 < ((k - 1 : ℕ) : ℝ) + 2 * M := by positivity
  have hs : 8 * M ^ 2 * C ≤ (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 := by
    calc
      _ = Real.sqrt (8 * M ^ 2 * C) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ ≤ _ := pow_le_pow_left₀ (Real.sqrt_nonneg _)
        (hroot.trans (le_add_of_nonneg_right (by positivity : (0 : ℝ) ≤ 2 * M))) 2
  have heq : 4 * M ^ 2 / (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * C =
      (4 * M ^ 2 * C) / (((k - 1 : ℕ) : ℝ) + 2 * M) ^ 2 := by ring
  rw [heq]
  exact (div_le_iff₀ (sq_pos_of_pos hden)).mpr (by nlinarith only [hs])

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [∀ i, CompleteSpace (E i)] [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- Every epoch above the constructed length threshold contributes a factor one half,
with all other epochs protected by actual objective acceptance. This differs from
[paperlib2026y] by deriving the count envelope from the shared actual schedule product
and a constructed rational-schedule threshold, without assumed epoch contractions. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Expected factor 1/2 per counted epoch above a constructed length threshold")]
theorem restartedAcceleratedBlockGradient_expected_objective_le_of_long_epochs
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    (K : ℕ → ℕ) (x₀ : PiLp 2 E) (R : ℕ) :
    let M : ℝ := Fintype.card ι
    let t := Nat.ceil (Real.sqrt (8 * M ^ 2 * (1 - M⁻¹ + B / μ))) + 1
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    (∫ ω, (f (restartedAcceleratedBlockGradient f L g K x₀ ω R) - fmin) ∂ν) ≤
      (1 / 2 : ℝ) ^ ((Finset.range R).filter (fun r ↦ t ≤ K r)).card * (f x₀ - fmin) := by
  classical
  intro M t ν
  let q (r : ℕ) : ℝ := if K r = 0 then 1 else
    min 1 (4 * M ^ 2 / (((K r - 1 : ℕ) : ℝ) + 2 * M) ^ 2 * (1 - M⁻¹ + B / μ))
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hM₁ : 1 ≤ M := by
    have hh : 1 ≤ Fintype.card ι := Fintype.card_pos
    change (1 : ℝ) ≤ (Fintype.card ι : ℝ)
    exact_mod_cast hh
  have hC : 0 ≤ 1 - M⁻¹ + B / μ := by
    linarith only [inv_le_one_of_one_le₀ hM₁, (div_pos hB hμ).le]
  have hq (r : ℕ) : 0 ≤ q r := by
    dsimp only [q]
    split_ifs
    · exact zero_le_one
    · exact le_min zero_le_one (mul_nonneg (by positivity) hC)
  have hle (r : ℕ) : q r ≤ if t ≤ K r then (1 / 2 : ℝ) else 1 := by
    by_cases hr : t ≤ K r
    · rw [ite_eq_left hr]
      have hk : K r ≠ 0 := by dsimp [t] at hr; omega
      dsimp only [q]
      rw [ite_eq_right hk]
      exact (min_le_right _ _).trans (epoch_factor_le_half hM hC hr)
    · rw [ite_eq_right hr]
      dsimp only [q]
      split_ifs
      · exact le_rfl
      · exact min_le_left _ _
  have hp := Finset.prod_le_prod₀ (s := Finset.range R) (fun r _ ↦ hq r) (fun r _ ↦ hle r)
  have heq : (∏ r ∈ Finset.range R, if t ≤ K r then (1 / 2 : ℝ) else 1) =
      (1 / 2 : ℝ) ^ ((Finset.range R).filter (fun r ↦ t ≤ K r)).card := by
    rw [Finset.prod_ite]
    simp
  rw [heq] at hp
  have hh := (restartedAcceleratedBlockGradient_expected_objective_le
    hF hL hLip hf hB hbound hμ hPL hlower K x₀ R).2
  exact hh.trans (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (hlower x₀)))

/-- The actual universal ruler schedule needs no PL modulus as algorithmic input.
Its expected objective decay and exact coordinate-evaluation count are derived.
This differs from [paperlib2026y] by constructing the schedule and proving its counts,
rather than assuming bucket multiplicities for an unspecified input schedule. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Universal actual restart decay after 2^p epochs with exact coordinate work")]
theorem restartedAcceleratedBlockGradient_expected_objective_le_of_universal_schedule
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    {K₀ i p : ℕ} (hK₀ : 0 < K₀) (hip : i ≤ p)
    (hthreshold : Nat.ceil (Real.sqrt (8 * (Fintype.card ι : ℝ) ^ 2 *
      (1 - (Fintype.card ι : ℝ)⁻¹ + B / μ))) + 1 ≤ 2 ^ i * K₀) (x₀ : PiLp 2 E) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    (∑ r ∈ Finset.range (2 ^ p), coordinateRestartPeriod K₀ r) =
        (p + 2) * 2 ^ p * K₀ / 2 ∧
      (∫ ω, (f (restartedAcceleratedBlockGradient f L g
        (coordinateRestartPeriod K₀) x₀ ω (2 ^ p)) - fmin) ∂ν) ≤
          (1 / 2 : ℝ) ^ (2 ^ (p - i)) * (f x₀ - fmin) := by
  intro ν
  refine ⟨coordinateRestartPeriod_work hK₀ p, ?_⟩
  let t := Nat.ceil (Real.sqrt (8 * (Fintype.card ι : ℝ) ^ 2 *
    (1 - (Fintype.card ι : ℝ)⁻¹ + B / μ))) + 1
  have hsub : (Finset.range (2 ^ p)).filter
      (fun r ↦ 2 ^ i * K₀ ≤ coordinateRestartPeriod K₀ r) ⊆
        (Finset.range (2 ^ p)).filter (fun r ↦ t ≤ coordinateRestartPeriod K₀ r) := by
    intro r hr
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hr).1,
      hthreshold.trans (Finset.mem_filter.mp hr).2⟩
  have hc := (coordinateRestartPeriod_long_count K₀ hip).trans (Finset.card_le_card hsub)
  have hp := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) ≤ 1) hc
  have hh := restartedAcceleratedBlockGradient_expected_objective_le_of_long_epochs
    hF hL hLip hf hB hbound hμ hPL hlower (coordinateRestartPeriod K₀) x₀ (2 ^ p)
  exact hh.trans (mul_le_mul_of_nonneg_right hp (sub_nonneg.mpr (hlower x₀)))

/-- Every positive initial period has an eventual universal expected rate, although
the actual schedule uses neither `μ` nor a supplied successful epoch length. This differs from
[paperlib2026y] by constructing a sufficient phase and all epoch counts for the actual schedule. -/
@[main_result, cite paperlib2026y (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Constructed eventual phase for PL-independent universal coordinate restart periods")]
theorem restartedAcceleratedBlockGradient_universal_rate_exists
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ} {B μ fmin : ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (hB : 0 < B) (hbound : ∀ i, L i ≤ B)
    (hμ : 0 < μ) (hPL : IsPolyakLojasiewicz μ f g fmin) (hlower : ∀ x, fmin ≤ f x)
    {K₀ : ℕ} (hK₀ : 0 < K₀) (x₀ : PiLp 2 E) :
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    ∃ i : ℕ, ∀ p : ℕ, i ≤ p →
      (∫ ω, (f (restartedAcceleratedBlockGradient f L g
        (coordinateRestartPeriod K₀) x₀ ω (2 ^ p)) - fmin) ∂ν) ≤
          (1 / 2 : ℝ) ^ (2 ^ (p - i)) * (f x₀ - fmin) := by
  intro ν
  let t := Nat.ceil (Real.sqrt (8 * (Fintype.card ι : ℝ) ^ 2 *
    (1 - (Fintype.card ι : ℝ)⁻¹ + B / μ))) + 1
  have hex : ∃ i : ℕ, t ≤ 2 ^ i * K₀ :=
    ⟨t, Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_right _ hK₀)⟩
  refine ⟨Nat.find hex, fun p hp ↦ ?_⟩
  exact (restartedAcceleratedBlockGradient_expected_objective_le_of_universal_schedule
    hF hL hLip hf hB hbound hμ hPL hlower hK₀ hp (Nat.find_spec hex) x₀).2

end OptimizationDynamics
