/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.MaterialDesign.Transmission
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Provenance

/-!
# Actual two-cell binary and density material optima

An original two-cell material density determines the actual Poisson coefficient
by declared linear interpolation between two distinct positive phases. Native
physical integration identifies its volume constraint. The original compliance
gap constructs an equal-density global optimum and proves density uniqueness
against all original admissible design-state pairs. At budget one the binary
model has exactly two optimal reflected placements. The exact strict density
advantage is computed from their actual physical Poisson compliance.

This is a finite-cell box extension of binary designs with linear interpolation
(SIMP exponent one) and a positive lower phase. It does not assert homogenized
or continuum relaxed existence, a void limit, arbitrary topology optimization,
Sobolev solution theory, material sensitivity or an optimization algorithm.
-/

@[expose] public section

noncomputable section
open Set Filter Topology MeasureTheory
namespace OptimizationDynamics.MaterialDesign

/-- The original physical compliance has an exact sum of a conductivity-imbalance gap and an
unused-budget gap, with no stationarity or optimizer certificate. -/
@[main_result, folklore]
theorem compliance_gap {l a b S : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hS : 0 < S) :
    compliance l a b - 4 * l ^ 3 / (3 * S) =
      l ^ 3 * (a - b) ^ 2 / (12 * a * b * (a + b)) +
      4 * l ^ 3 * (S - (a + b)) / (3 * (a + b) * S) := by
  rw [compliance_formula hl ha hb]
  field_simp [ha.ne', hb.ne', hS.ne', ne_of_gt (add_pos ha hb)]
  ring

/-- The exact physical compliance gap gives a global lower bound against every
positive-conductivity pair satisfying the stated total-conductivity budget. -/
@[folklore]
theorem compliance_minimal {l a b S : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hS : 0 < S) (hab : a + b ≤ S) :
    4 * l ^ 3 / (3 * S) ≤ compliance l a b := by
  have he := compliance_gap hl ha hb hS
  have h1 : 0 ≤ l ^ 3 * (a - b) ^ 2 / (12 * a * b * (a + b)) := by positivity
  have h2 : 0 ≤ 4 * l ^ 3 * (S - (a + b)) / (3 * (a + b) * S) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (by positivity)
  linarith

/-- The original physical compliance reaches the global bound exactly for equal conductivities
and a saturated total-conductivity budget. -/
@[folklore]
theorem compliance_eq_iff {l a b S : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b)
    (hS : 0 < S) (hab : a + b ≤ S) :
    compliance l a b = 4 * l ^ 3 / (3 * S) ↔ a = b ∧ a + b = S := by
  have he := compliance_gap hl ha hb hS
  have h1 : 0 ≤ l ^ 3 * (a - b) ^ 2 / (12 * a * b * (a + b)) := by positivity
  have h2 : 0 ≤ 4 * l ^ 3 * (S - (a + b)) / (3 * (a + b) * S) :=
    div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hab)) (by positivity)
  constructor
  · intro hh
    have hzero : l ^ 3 * (a - b) ^ 2 / (12 * a * b * (a + b)) = 0 ∧
        4 * l ^ 3 * (S - (a + b)) / (3 * (a + b) * S) = 0 :=
      (add_eq_zero_iff_of_nonneg h1 h2).mp (by linarith)
    have hab0 : a = b := by
      by_contra hne
      have hpos : 0 < l ^ 3 * (a - b) ^ 2 / (12 * a * b * (a + b)) :=
        div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))) (by positivity)
      linarith [hzero.1]
    refine ⟨hab0, ?_⟩
    by_contra hne
    have hpos : 0 < 4 * l ^ 3 * (S - (a + b)) / (3 * (a + b) * S) :=
      div_pos (mul_pos (by positivity) (sub_pos.mpr (lt_of_le_of_ne hab hne))) (by positivity)
    linarith [hzero.2]
  · rintro ⟨rfl, rfl⟩
    simp only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_div, add_zero] at he
    exact sub_eq_zero.mp he

/-- The declared linear positive-phase conductivity interpolation for a material density. This
is the exponent-one density model, not a homogenized effective coefficient. -/
def phase (α β θ : ℝ) : ℝ := α + (β - α) * θ

/-- The original two-cell box-constrained material densities with their original total-volume
budget. -/
def DensityFeasible (r s t : ℝ) : Prop :=
  0 ≤ s ∧ s ≤ 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧ s + t ≤ r

/-- The original two-cell binary material choices with their original total-volume budget. -/
def BinaryFeasible (r s t : ℝ) : Prop :=
  (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) ∧ s + t ≤ r

/-- The total-conductivity upper bound derived from the original density budget and phase
interpolation. -/
def materialBudget (α β r : ℝ) : ℝ := 2 * α + (β - α) * r

/-- The original positive lower phase and nonnegative material density derive strictly positive
physical conductivity. -/
@[folklore]
theorem phase_pos {α β θ : ℝ} (hα : 0 < α) (hβ : α < β) (hθ : 0 ≤ θ) :
    0 < phase α β θ := by
  dsimp [phase]
  nlinarith [mul_nonneg (sub_pos.mpr hβ).le hθ]

/-- Every original admissible density satisfies the derived total-conductivity budget. -/
@[folklore]
theorem density_budget {α β r s t : ℝ} (hβ : α < β) (hθ : DensityFeasible r s t) :
    phase α β s + phase α β t ≤ materialBudget α β r := by
  dsimp [phase, materialBudget]
  nlinarith [mul_nonneg (sub_pos.mpr hβ).le (sub_nonneg.mpr hθ.2.2.2.2)]

/-- The constructed equal-density design satisfies all original box and volume constraints,
including endpoint budgets. -/
@[folklore]
theorem density_optimum_feasible {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 2) :
    DensityFeasible r (r / 2) (r / 2) := by
  have hr0 := hr.1
  dsimp [DensityFeasible]
  constructor
  · positivity
  constructor
  · linarith [hr.2]
  constructor
  · positivity
  constructor <;> linarith [hr.2]

/-- The actual constructed equal-density transmission state attains the computed original
physical compliance. -/
@[folklore]
theorem density_optimum_cost {l α β r : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β)
    (hr : r ∈ Icc (0 : ℝ) 2) :
    compliance l (phase α β (r / 2)) (phase α β (r / 2)) =
      4 * l ^ 3 / (3 * materialBudget α β r) := by
  have hr0 := hr.1
  have hp := phase_pos hα hβ (by positivity : 0 ≤ r / 2)
  apply (compliance_eq_iff hl hp hp (by
    dsimp [materialBudget]
    nlinarith [mul_nonneg (sub_pos.mpr hβ).le hr.1])
    (by dsimp [phase, materialBudget]; linarith)).mpr
  constructor
  · rfl
  · dsimp [phase, materialBudget]
    ring

/-- The constructed equal-density design has no larger original physical compliance than every
original admissible density and transmission-state pair. -/
@[main_result, folklore]
theorem original_density_cost_minimal {l α β r s t : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hβ : α < β) (hr : r ∈ Icc (0 : ℝ) 2) (hθ : DensityFeasible r s t)
    {u v : ℝ → ℝ} (huv : TransmissionState l (phase α β s) (phase α β t) u v) :
    compliance l (phase α β (r / 2)) (phase α β (r / 2)) ≤ cost l u v := by
  rw [cost_of_transmission hl (phase_pos hα hβ hθ.1) (phase_pos hα hβ hθ.2.2.1) huv,
    density_optimum_cost hl hα hβ hr]
  apply compliance_minimal hl (phase_pos hα hβ hθ.1) (phase_pos hα hβ hθ.2.2.1)
  · dsimp [materialBudget]
    nlinarith [mul_nonneg (sub_pos.mpr hβ).le hr.1]
  · exact density_budget hβ hθ

/-- The actual physical minimum among all original feasible density-state pairs determines both
cell densities uniquely. Only physical-domain state uniqueness is intended. -/
@[main_result, folklore]
theorem original_density_cost_eq_iff {l α β r s t : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hβ : α < β) (hr : r ∈ Icc (0 : ℝ) 2) (hθ : DensityFeasible r s t)
    {u v : ℝ → ℝ} (huv : TransmissionState l (phase α β s) (phase α β t) u v) :
    cost l u v = compliance l (phase α β (r / 2)) (phase α β (r / 2)) ↔
      s = r / 2 ∧ t = r / 2 := by
  rw [cost_of_transmission hl (phase_pos hα hβ hθ.1) (phase_pos hα hβ hθ.2.2.1) huv,
    density_optimum_cost hl hα hβ hr]
  have hS : 0 < materialBudget α β r := by
    dsimp [materialBudget]
    nlinarith [mul_nonneg (sub_pos.mpr hβ).le hr.1]
  rw [compliance_eq_iff hl (phase_pos hα hβ hθ.1) (phase_pos hα hβ hθ.2.2.1)
    hS (density_budget hβ hθ)]
  constructor
  · rintro ⟨heq, hsum⟩
    have hst : s = t := by
      apply mul_left_cancel₀ (sub_pos.mpr hβ).ne'
      dsimp [phase] at heq
      linarith
    dsimp [phase, materialBudget] at hsum
    have hsr : (β - α) * (s + t) = (β - α) * r := by nlinarith [hsum]
    have hbudget := mul_left_cancel₀ (sub_pos.mpr hβ).ne' hsr
    constructor <;> linarith
  · rintro ⟨rfl, rfl⟩
    constructor
    · rfl
    · dsimp [phase, materialBudget]
      ring

/-- An actual admissible material density and original physical PDE state are constructed and
attain the global original compliance minimum against every declared feasible design-state
pair. -/
@[main_result, folklore]
theorem exists_optimal_density {l α β r : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hβ : α < β) (hr : r ∈ Icc (0 : ℝ) 2) :
    ∃ s t : ℝ, ∃ u v : ℝ → ℝ,
      DensityFeasible r s t ∧ TransmissionState l (phase α β s) (phase α β t) u v ∧
      cost l u v = 4 * l ^ 3 / (3 * materialBudget α β r) ∧
      ∀ s' t' : ℝ, ∀ u' v' : ℝ → ℝ, DensityFeasible r s' t' →
        TransmissionState l (phase α β s') (phase α β t') u' v' → cost l u v ≤ cost l u' v' := by
  let a := phase α β (r / 2)
  have hp : 0 < a := phase_pos hα hβ (div_nonneg hr.1 (by norm_num))
  refine ⟨r / 2, r / 2, cellState l a (interfaceValue l a a),
    cellState l a (interfaceValue l a a), density_optimum_feasible hr,
    constructed_transmission hl hp hp, density_optimum_cost hl hα hβ hr, ?_⟩
  intro s t u v hθ huv
  exact original_density_cost_minimal hl hα hβ hr hθ huv

/-- Reflection exchanges the two original material cells without changing the computed physical
compliance. -/
@[folklore]
theorem compliance_symm {l a b : ℝ} (hl : 0 < l) (ha : 0 < a) (hb : 0 < b) :
    compliance l a b = compliance l b a := by
  rw [compliance_formula hl ha hb, compliance_formula hl hb ha]
  congr 1 <;> ring

/-- Replacing one low-conductivity cell by the high phase gives the exact improvement in
original physical compliance. -/
@[folklore]
theorem binary_improvement {l α β : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β) :
    compliance l α α - compliance l α β =
      l ^ 3 * (β - α) * (7 * β + α) / (12 * α * β * (α + β)) := by
  have hp : 0 < β := hα.trans hβ
  rw [compliance_formula hl hα hα, compliance_formula hl hα hp]
  field_simp [hα.ne', hp.ne', ne_of_gt (add_pos hα hp)]
  ring

/-- A single high-phase cell strictly improves original physical compliance compared with the
all-low design. -/
@[folklore]
theorem binary_cost_lt_low {l α β : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β) :
    compliance l α β < compliance l α α := by
  have hp : 0 < β := hα.trans hβ
  have he := binary_improvement hl hα hβ
  have hpos : 0 < l ^ 3 * (β - α) * (7 * β + α) / (12 * α * β * (α + β)) :=
    div_pos (mul_pos (mul_pos (by positivity) (sub_pos.mpr hβ)) (by positivity)) (by positivity)
  linarith

/-- The exact original physical cost difference between a binary one-high-cell design and the
equal-density design at the same total conductivity. -/
@[main_result, folklore]
theorem binary_density_gap {l α β : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β) :
    compliance l α β - compliance l ((α + β) / 2) ((α + β) / 2) =
      l ^ 3 * (α - β) ^ 2 / (12 * α * β * (α + β)) := by
  have hp : 0 < β := hα.trans hβ
  have hmid : 0 < (α + β) / 2 := by positivity
  rw [compliance_formula hl hα hp, compliance_formula hl hmid hmid]
  field_simp [hα.ne', hp.ne', ne_of_gt (add_pos hα hp)]
  ring

/-- For distinct positive phases, the equal-density design has strictly smaller original
physical compliance than either one-high-cell binary design. -/
@[main_result, folklore]
theorem density_cost_lt_binary {l α β : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β) :
    compliance l ((α + β) / 2) ((α + β) / 2) < compliance l α β := by
  have hp : 0 < β := hα.trans hβ
  have he := binary_density_gap hl hα hβ
  have hpos : 0 < l ^ 3 * (α - β) ^ 2 / (12 * α * β * (α + β)) :=
    div_pos (mul_pos (by positivity) (sq_pos_of_ne_zero (sub_ne_zero.mpr hβ.ne))) (by positivity)
  linarith

/-- The constructed one-high-cell binary design globally minimizes original physical compliance
against every original binary feasible design-state pair at budget one. -/
@[folklore]
theorem original_binary_cost_minimal {l α β s t : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hβ : α < β) (hθ : BinaryFeasible 1 s t)
    {u v : ℝ → ℝ} (huv : TransmissionState l (phase α β s) (phase α β t) u v) :
    compliance l α β ≤ cost l u v := by
  have hp : 0 < β := hα.trans hβ
  rcases hθ with ⟨hs, ht, hbudget⟩
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp only [phase, mul_zero, add_zero] at huv
    rw [cost_of_transmission hl hα hα huv]
    exact (binary_cost_lt_low hl hα hβ).le
  · simp only [phase, mul_zero, add_zero, mul_one, add_sub_cancel] at huv
    rw [cost_of_transmission hl hα hp huv]
  · simp only [phase, mul_zero, add_zero, mul_one, add_sub_cancel] at huv
    rw [cost_of_transmission hl hp hα huv, compliance_symm hl hp hα]
  · norm_num at hbudget

/-- Exactly the two reflected one-high-cell binary placements attain the original physical
minimum at budget one. No binary uniqueness is claimed. -/
@[main_result, folklore]
theorem original_binary_cost_eq_iff {l α β s t : ℝ} (hl : 0 < l) (hα : 0 < α)
    (hβ : α < β) (hθ : BinaryFeasible 1 s t)
    {u v : ℝ → ℝ} (huv : TransmissionState l (phase α β s) (phase α β t) u v) :
    cost l u v = compliance l α β ↔ (s = 1 ∧ t = 0) ∨ (s = 0 ∧ t = 1) := by
  have hp : 0 < β := hα.trans hβ
  rcases hθ with ⟨hs, ht, hbudget⟩
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · simp only [phase, mul_zero, add_zero] at huv
    rw [cost_of_transmission hl hα hα huv]
    have hh := ne_of_gt (binary_cost_lt_low hl hα hβ)
    simp [hh]
  · simp only [phase, mul_zero, add_zero, mul_one, add_sub_cancel] at huv
    rw [cost_of_transmission hl hα hp huv]
    norm_num
  · simp only [phase, mul_zero, add_zero, mul_one, add_sub_cancel] at huv
    rw [cost_of_transmission hl hp hα huv, compliance_symm hl hp hα]
    norm_num
  · norm_num at hbudget

/-- The original density constraints are exactly the two cell box constraints and the actual
physical Lebesgue volume bound. -/
@[folklore]
theorem density_feasible_iff_volume {l r s t : ℝ} (hl : 0 < l) :
    DensityFeasible r s t ↔ s ∈ Icc (0 : ℝ) 1 ∧ t ∈ Icc (0 : ℝ) 1 ∧
      (∫ x in 0..(2 * l), conductivity l s t x) ≤ l * r := by
  rw [conductivity_integral hl]
  constructor
  · rintro ⟨hs0, hs1, ht0, ht1, hbudget⟩
    exact ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, mul_le_mul_of_nonneg_left hbudget hl.le⟩
  · rintro ⟨⟨hs0, hs1⟩, ⟨ht0, ht1⟩, hbudget⟩
    exact ⟨hs0, hs1, ht0, ht1, (mul_le_mul_iff_right₀ hl).mp hbudget⟩

/-- The physical coefficient is the declared phase interpolation applied pointwise to the actual
physical density. -/
@[folklore]
theorem conductivity_phase (l α β s t x : ℝ) :
    conductivity l (phase α β s) (phase α β t) x = phase α β (conductivity l s t x) := by
  by_cases hx : x ≤ l <;> simp [conductivity, hx]

/-- An actual admissible binary material layout and original physical PDE state attain the
global binary compliance minimum against all original feasible design-state pairs. -/
@[main_result, folklore]
theorem exists_optimal_binary {l α β : ℝ} (hl : 0 < l) (hα : 0 < α) (hβ : α < β) :
    ∃ s t : ℝ, ∃ u v : ℝ → ℝ,
      BinaryFeasible 1 s t ∧ TransmissionState l (phase α β s) (phase α β t) u v ∧
      cost l u v = compliance l α β ∧
      ∀ s' t' : ℝ, ∀ u' v' : ℝ → ℝ, BinaryFeasible 1 s' t' →
        TransmissionState l (phase α β s') (phase α β t') u' v' → cost l u v ≤ cost l u' v' := by
  have hp : 0 < β := hα.trans hβ
  refine ⟨0, 1, cellState l α (interfaceValue l α β), cellState l β (interfaceValue l α β),
    by norm_num [BinaryFeasible], ?_, rfl, ?_⟩
  · simp only [phase, mul_zero, add_zero, mul_one, add_sub_cancel]
    exact constructed_transmission hl hα hp
  · intro s t u v hθ huv
    exact original_binary_cost_minimal hl hα hβ hθ huv


end OptimizationDynamics.MaterialDesign
