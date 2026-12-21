/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity.Finset
public import OptimizationDynamics.Operator.SetValued
import OptimizationDynamics.Meta.Provenance

/-!
# Variable-Metric Operator Splitting with Summable Drift (`7.16`)

Develops variable-metric resolvents, quasi-Fejér convergence, variable-metric proximal point
algorithms, and variable-metric forward-backward splitting on arbitrary real Hilbert spaces `H`
with self-adjoint uniformly strongly positive bounded linear metrics `M k : H →L[ℝ] H` satisfying
Combettes–Vũ summable metric drift `⟪M (k + 1) x, x⟫_ℝ ≤ (1 + η k) * ⟪M k x, x⟫_ℝ`
(`[combettes2004]`, `[rockafellar1976]`).

## Main definitions
* `metricInner M x y := ⟪M x, y⟫_ℝ`, `metricNormSq M x := ⟪M x, x⟫_ℝ`.
* `IsSPDMetric M αlo αhi`: self-adjointness and uniform Loewner bounds
  `αlo * ‖x‖² ≤ ⟪M x, x⟫_ℝ ≤ αhi * ‖x‖²` with `0 < αlo`.
* `HasSummableMetricDrift M η`: `∀ k, 0 ≤ η k`, `Summable η`, and
  `∀ k x, metricNormSq (M (k + 1)) x ≤ (1 + η k) * metricNormSq (M k) x`.
* `metricResolvent M A γ x`: `{y | γ⁻¹ • M (x - y) ∈ A y}`, i.e. `(M + γ A)⁻¹ ∘ M`.

## Main results
* `variable_metric_resolvent_firmly_nonexpansive`: `M`-firm nonexpansiveness, single-valuedness,
  and fixed-point equivalence `x ∈ metricResolvent M A γ x ↔ x ∈ A.zeros`.
* `variable_metric_quasi_fejer_convergence`: convergence of `metricNormSq (M k) (x k - z)`,
  boundedness, and summable squared step differences `Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2)`.
* `variable_metric_ppa_convergence`: variable-metric proximal point algorithm with summable drift.
* `variable_metric_forward_backward_rate`: variable-metric forward-backward splitting for monotone
  `A` and `β`-cocoercive `B`, proving quasi-Fejér convergence and summable step & operator diffs.
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace

namespace OptimizationDynamics.VariableMetric

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The variable-metric bilinear pairing `⟪M x, y⟫_ℝ`. -/
def metricInner (M : H →L[ℝ] H) (x y : H) : ℝ := ⟪M x, y⟫_ℝ

/-- The variable-metric squared norm `⟪M x, x⟫_ℝ`. -/
def metricNormSq (M : H →L[ℝ] H) (x : H) : ℝ := ⟪M x, x⟫_ℝ

/-- A bounded linear operator `M : H →L[ℝ] H` is uniformly symmetric positive definite with
Loewner bounds `0 < αlo` and `αlo * ‖x‖² ≤ ⟪M x, x⟫_ℝ ≤ αhi * ‖x‖²` for all `x : H`. -/
structure IsSPDMetric (M : H →L[ℝ] H) (αlo αhi : ℝ) : Prop where
  /-- Symmetry: `⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ`. -/
  symm : ∀ x y : H, ⟪M x, y⟫_ℝ = ⟪x, M y⟫_ℝ
  /-- Lower Loewner constant is strictly positive. -/
  αlo_pos : 0 < αlo
  /-- Lower Loewner bound. -/
  lower : ∀ x : H, αlo * ‖x‖ ^ 2 ≤ metricNormSq M x
  /-- Upper Loewner bound. -/
  upper : ∀ x : H, metricNormSq M x ≤ αhi * ‖x‖ ^ 2

theorem IsSPDMetric.metricInner_comm {M : H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : IsSPDMetric M αlo αhi) (x y : H) :
    metricInner M x y = metricInner M y x := by
  dsimp only [metricInner]
  rw [hM.symm x y, real_inner_comm x (M y)]

theorem IsSPDMetric.metricNormSq_nonneg {M : H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : IsSPDMetric M αlo αhi) (x : H) :
    0 ≤ metricNormSq M x :=
  (mul_nonneg hM.αlo_pos.le (sq_nonneg ‖x‖)).trans (hM.lower x)

theorem IsSPDMetric.metricNormSq_eq_zero_iff {M : H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : IsSPDMetric M αlo αhi) (x : H) :
    metricNormSq M x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have hz : ‖x‖ ^ 2 = 0 :=
      le_antisymm (nonpos_of_mul_nonpos_right (hM.lower x |>.trans_eq h) hM.αlo_pos) (sq_nonneg _)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · rintro rfl; simp [metricNormSq]

theorem IsSPDMetric.metricNormSq_sub_eq {M : H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : IsSPDMetric M αlo αhi) (x y : H) :
    metricNormSq M (x - y) =
      metricNormSq M x - 2 * metricInner M x y + metricNormSq M y := by
  simp only [metricNormSq, metricInner, map_sub, inner_sub_left, inner_sub_right]
  have hc : ⟪M y, x⟫_ℝ = ⟪M x, y⟫_ℝ := hM.metricInner_comm y x
  linarith

theorem IsSPDMetric.opNorm_mul_le {M : H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : IsSPDMetric M αlo αhi) (hhi : 0 ≤ αhi) (x : H) :
    ‖M x‖ ≤ αhi * ‖x‖ := by
  by_cases h0 : M x = 0
  · rw [h0, norm_zero]; exact mul_nonneg hhi (norm_nonneg x)
  · -- Cauchy–Schwarz in the positive semidefinite M-inner product:
    -- ⟪M x, y⟫² ≤ ⟪M x, x⟫ * ⟪M y, y⟫ ≤ αhi² * ‖x‖² * ‖y‖²
    have hcs : ∀ y : H, ⟪M x, y⟫_ℝ ≤ αhi * ‖x‖ * ‖y‖ := fun y ↦ by
      have hquad : ∀ t : ℝ, 0 ≤ metricNormSq M (x - t • y) := fun t ↦ hM.metricNormSq_nonneg _
      have hexp : ∀ t : ℝ, metricNormSq M (x - t • y) =
          metricNormSq M x - 2 * t * ⟪M x, y⟫_ℝ + t ^ 2 * metricNormSq M y := fun t ↦ by
        rw [hM.metricNormSq_sub_eq, metricInner, metricNormSq, metricNormSq, map_smul,
          inner_smul_right, real_inner_smul_left, inner_smul_right]
        simp only [metricNormSq]; ring
      have hdisc : ⟪M x, y⟫_ℝ ^ 2 ≤ metricNormSq M x * metricNormSq M y := by
        by_cases hy : metricNormSq M y = 0
        · have hy0 : y = 0 := (hM.metricNormSq_eq_zero_iff y).mp hy
          simp [hy0, metricNormSq]
        · have hyp : 0 < metricNormSq M y := lt_of_le_of_ne (hM.metricNormSq_nonneg y) (Ne.symm hy)
          have h := hquad (⟪M x, y⟫_ℝ / metricNormSq M y)
          rw [hexp] at h
          have : metricNormSq M x - 2 * (⟪M x, y⟫_ℝ / metricNormSq M y) * ⟪M x, y⟫_ℝ +
              (⟪M x, y⟫_ℝ / metricNormSq M y) ^ 2 * metricNormSq M y =
              (metricNormSq M x * metricNormSq M y - ⟪M x, y⟫_ℝ ^ 2) / metricNormSq M y := by
            field_simp [hyp.ne']; ring
          rw [this] at h
          linarith [(div_nonneg_iff.mp h).resolve_right (fun hc ↦ by linarith)]
      have hprod : metricNormSq M x * metricNormSq M y ≤ (αhi * ‖x‖ * ‖y‖) ^ 2 := by
        have hx := hM.upper x
        have hy := hM.upper y
        nlinarith [hM.metricNormSq_nonneg x, hM.metricNormSq_nonneg y, sq_nonneg ‖x‖, sq_nonneg ‖y‖]
      nlinarith [hdisc, hprod, mul_nonneg (mul_nonneg hhi (norm_nonneg x)) (norm_nonneg y),
        sq_nonneg (⟪M x, y⟫_ℝ - αhi * ‖x‖ * ‖y‖)]
    have hself := hcs (M x)
    rw [real_inner_self_eq_norm_sq] at hself
    have hnp : 0 < ‖M x‖ := norm_pos_iff.mpr h0
    nlinarith

/-- Combettes–Vũ summable metric drift condition:
`∀ k, 0 ≤ η k`, `Summable η`, and `⟪M (k + 1) x, x⟫_ℝ ≤ (1 + η k) * ⟪M k x, x⟫_ℝ`. -/
structure HasSummableMetricDrift (M : ℕ → H →L[ℝ] H) (η : ℕ → ℝ) : Prop where
  /-- Nonnegativity of drift parameters. -/
  nonneg : ∀ k, 0 ≤ η k
  /-- Summability of drift parameters. -/
  summable : Summable η
  /-- One-step Loewner growth bound. -/
  step : ∀ k (x : H), metricNormSq (M (k + 1)) x ≤ (1 + η k) * metricNormSq (M k) x

/-- The **variable-metric resolvent** `(M + γ A)⁻¹ ∘ M`, defined by
`y ∈ metricResolvent M A γ x ↔ γ⁻¹ • M (x - y) ∈ A y`. -/
def metricResolvent (M : H →L[ℝ] H) (A : SetValuedOperator H) (γ : ℝ) (x : H) : Set H :=
  {y | γ⁻¹ • M (x - y) ∈ A y}

/-- **Variable-metric firm nonexpansiveness and fixed-point characterization (`7.16`,
`[combettes2004]`).** For any monotone set-valued operator `A`, any uniformly SPD metric `M`,
and any `γ > 0`:
1. every pair `u ∈ metricResolvent M A γ x`, `v ∈ metricResolvent M A γ y` satisfies
   `metricNormSq M (u - v) ≤ metricInner M (u - v) (x - y)`;
2. `metricResolvent M A γ x` is at most single-valued everywhere;
3. `x ∈ metricResolvent M A γ x ↔ x ∈ A.zeros`.

This formalization differs from `[combettes2004]` by stating `M`-firm nonexpansiveness directly
for general set-valued monotone operators on arbitrary real Hilbert spaces. -/
@[main_result, cite combettes2004 "Variable-metric resolvents and nonexpansiveness"
  (relation := adapted)]
theorem variable_metric_resolvent_firmly_nonexpansive {M : H →L[ℝ] H} {αlo αhi γ : ℝ}
    (hM : IsSPDMetric M αlo αhi) {A : SetValuedOperator H} (hA : A.IsMonotone) (hγ : 0 < γ) :
    (∀ x y u v, u ∈ metricResolvent M A γ x → v ∈ metricResolvent M A γ y →
      metricNormSq M (u - v) ≤ metricInner M (u - v) (x - y)) ∧
    (∀ x, (metricResolvent M A γ x).Subsingleton) ∧
    (∀ x, x ∈ metricResolvent M A γ x ↔ x ∈ A.zeros) := by
  have hfirm : ∀ x y u v, u ∈ metricResolvent M A γ x → v ∈ metricResolvent M A γ y →
      metricNormSq M (u - v) ≤ metricInner M (u - v) (x - y) := by
    intro x y u v hu hv
    have hm := hA hu hv
    have hsub : γ⁻¹ • M (x - u) - γ⁻¹ • M (y - v) =
        γ⁻¹ • M ((x - y) - (u - v)) := by
      simp only [smul_sub, map_sub]; abel
    rw [hsub, real_inner_smul_left] at hm
    have hpos : 0 ≤ ⟪M ((x - y) - (u - v)), u - v⟫_ℝ :=
      nonneg_of_mul_nonneg_right hm (inv_pos.mpr hγ)
    rw [map_sub, inner_sub_left] at hpos
    have hc1 : ⟪M (x - y), u - v⟫_ℝ = metricInner M (u - v) (x - y) :=
      hM.metricInner_comm (x - y) (u - v)
    change 0 ≤ ⟪M (x - y), u - v⟫_ℝ - metricNormSq M (u - v) at hpos
    linarith
  refine ⟨hfirm, ?_, ?_⟩
  · intro x u hu v hv
    have h := hfirm x x u v hu hv
    simp only [sub_self, metricInner, inner_zero_right] at h
    exact sub_eq_zero.mp ((hM.metricNormSq_eq_zero_iff (u - v)).mp
      (le_antisymm h (hM.metricNormSq_nonneg _)))
  · intro x
    simp only [metricResolvent, mem_ofPred_eq, sub_self, map_zero, smul_zero,
      SetValuedOperator.zeros]

/-- **Variable-metric quasi-Fejér sequence convergence (`7.16`, `[combettes2004]`).**
Let `M : ℕ → H →L[ℝ] H` be uniformly SPD metrics (`αlo ‖v‖² ≤ ⟪M k v, v⟫ ≤ αhi ‖v‖²`), let
`η, ε : ℕ → ℝ` be nonnegative summable sequences, and let `c > 0`. If `x : ℕ → H` satisfies the
variable-metric quasi-Fejér recursion
`metricNormSq (M (k + 1)) (x (k + 1) - z) ≤ (1 + η k) * metricNormSq (M k) (x k - z) -`
`c * metricNormSq (M k) (x (k + 1) - x k) + ε k`,
then:
1. the scalar sequence `k ↦ metricNormSq (M k) (x k - z)` is bounded and converges to a finite
   nonnegative limit;
2. `x` is norm-bounded in `H`;
3. `Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2)` and `Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0)`.

This formalization differs from `[combettes2004]` by proving the quantitative convergence and
summable-step conclusions directly from the variable-metric quasi-Fejér recursion via the
partial-product integrating factor. -/
@[main_result, cite combettes2004 "Quasi-Fejér monotone sequences"
  (relation := adapted)]
theorem variable_metric_quasi_fejer_convergence {M : ℕ → H →L[ℝ] H} {αlo αhi c : ℝ}
    (hM : ∀ k, IsSPDMetric (M k) αlo αhi) (hc : 0 < c)
    {η ε : ℕ → ℝ} (hη_nn : ∀ k, 0 ≤ η k) (hη : Summable η)
    (hε_nn : ∀ k, 0 ≤ ε k) (hε : Summable ε)
    {x : ℕ → H} {z : H}
    (hrec : ∀ k, metricNormSq (M (k + 1)) (x (k + 1) - z) ≤
      (1 + η k) * metricNormSq (M k) (x k - z) -
        c * metricNormSq (M k) (x (k + 1) - x k) + ε k) :
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦ metricNormSq (M k) (x k - z)) atTop (𝓝 L)) ∧
    (∃ B : ℝ, ∀ k, ‖x k - z‖ ≤ B) ∧
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  let a : ℕ → ℝ := fun k ↦ metricNormSq (M k) (x k - z)
  let s : ℕ → ℝ := fun k ↦ metricNormSq (M k) (x (k + 1) - x k)
  have ha_nn : ∀ k, 0 ≤ a k := fun k ↦ (hM k).metricNormSq_nonneg _
  have hs_nn : ∀ k, 0 ≤ s k := fun k ↦ (hM k).metricNormSq_nonneg _
  -- Use exponential integrating factor w k = exp(- ∑_{j < k} η j) since 1 + η k ≤ exp (η k)!
  let Sη : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, η j
  let w : ℕ → ℝ := fun k ↦ Real.exp (-Sη k)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ Real.exp_pos _
  have hw_le_one : ∀ k, w k ≤ 1 := fun k ↦ by
    have hnn : 0 ≤ Sη k := Finset.sum_nonneg fun j _ ↦ hη_nn j
    exact Real.exp_le_one_iff.mpr (by linarith)
  have hη_bound : ∀ k, w (k + 1) * (1 + η k) ≤ w k := fun k ↦ by
    have h1 : 1 + η k ≤ Real.exp (η k) := by linarith [Real.add_one_le_exp (η k)]
    have hstep : w (k + 1) * Real.exp (η k) = w k := by
      dsimp only [w, Sη]
      rw [Finset.sum_range_succ, ← Real.exp_add]
      congr 1; ring
    calc w (k + 1) * (1 + η k)
        ≤ w (k + 1) * Real.exp (η k) := mul_le_mul_of_nonneg_left h1 (hw_pos (k + 1)).le
      _ = w k := hstep
  let Sε : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, ε j
  have hw_bound_below : ∃ m : ℝ, 0 < m ∧ ∀ k, m ≤ w k := by
    refine ⟨Real.exp (-∑' j, η j), Real.exp_pos _, fun k ↦ Real.exp_le_exp.mpr ?_⟩
    have hle : Sη k ≤ ∑' j, η j := hη.sum_le_tsum (Finset.range k) fun j _ ↦ hη_nn j
    linarith
  obtain ⟨m, hm_pos, hm_le⟩ := hw_bound_below
  let b : ℕ → ℝ := fun k ↦ w k * a k + (∑' j, ε j - Sε k)
  have hb_anti : Antitone b := by
    refine antitone_nat_of_succ_le fun k ↦ ?_
    have hr := mul_le_mul_of_nonneg_left (hrec k) (hw_pos (k + 1)).le
    have hwb := mul_le_mul_of_nonneg_right (hη_bound k) (ha_nn k)
    have hwe : w (k + 1) * ε k ≤ ε k := by
      nlinarith [hw_le_one (k + 1), hε_nn k]
    have hcs : 0 ≤ w (k + 1) * (c * s k) := by
      positivity [hw_pos (k + 1), hc, hs_nn k]
    dsimp only [b, Sε]
    rw [Finset.sum_range_succ]
    linarith
  have hb_nn : ∀ k, 0 ≤ b k := fun k ↦ by
    have h1 : 0 ≤ w k * a k := mul_nonneg (hw_pos k).le (ha_nn k)
    have h2 : Sε k ≤ ∑' j, ε j := hε.sum_le_tsum (Finset.range k) fun j _ ↦ hε_nn j
    linarith
  have hb_bdd : BddBelow (Set.range b) := ⟨0, by rintro _ ⟨k, rfl⟩; exact hb_nn k⟩
  obtain ⟨Lb, hLb⟩ : ∃ Lb, Tendsto b atTop (𝓝 Lb) :=
    ⟨⨅ k, b k, tendsto_atTop_ciInf hb_anti hb_bdd⟩
  have hSε_tend : Tendsto Sε atTop (𝓝 (∑' j, ε j)) := hε.hasSum.tendsto_sum_nat
  have hSη_tend : Tendsto Sη atTop (𝓝 (∑' j, η j)) := hη.hasSum.tendsto_sum_nat
  have hw_tend : Tendsto w atTop (𝓝 (Real.exp (-∑' j, η j))) :=
    (Real.continuous_exp.tendsto _).comp hSη_tend.neg
  have hwa_tend : Tendsto (fun k ↦ w k * a k) atTop (𝓝 Lb) := by
    have : (fun k ↦ w k * a k) = fun k ↦ b k - (∑' j, ε j - Sε k) := funext fun k ↦ by
      dsimp only [b]; ring
    rw [this]
    have ht := hLb.sub ((tendsto_const_nhds (x := ∑' j, ε j)).sub hSε_tend)
    simpa only [sub_self, sub_zero] using ht
  have ha_tend : Tendsto a atTop (𝓝 (Lb / Real.exp (-∑' j, η j))) := by
    have hdiv := hwa_tend.div hw_tend (Real.exp_pos _).ne'
    exact hdiv.congr fun k ↦ mul_div_cancel_left₀ (a k) (hw_pos k).ne'
  have hL_nn : 0 ≤ Lb / Real.exp (-∑' j, η j) :=
    div_nonneg (ge_of_tendsto' hLb hb_nn) (Real.exp_pos _).le
  have hsum_s : Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
    have hαlo : 0 < αlo := (hM 0).αlo_pos
    have hcm : 0 < m * c * αlo := by positivity
    refine summable_of_sum_range_le (c := b 0 / (m * c * αlo)) (fun k ↦ sq_nonneg _) fun N ↦ ?_
    have hstep : ∀ k, m * c * αlo * ‖x (k + 1) - x k‖ ^ 2 ≤ b k - b (k + 1) := fun k ↦ by
      have hr := mul_le_mul_of_nonneg_left (hrec k) (hw_pos (k + 1)).le
      have hwb := mul_le_mul_of_nonneg_right (hη_bound k) (ha_nn k)
      have hwe : w (k + 1) * ε k ≤ ε k := by nlinarith [hw_le_one (k + 1), hε_nn k]
      have hs_lb : αlo * ‖x (k + 1) - x k‖ ^ 2 ≤ s k := (hM k).lower (x (k + 1) - x k)
      have hm_lb : m * c * αlo * ‖x (k + 1) - x k‖ ^ 2 ≤ w (k + 1) * (c * s k) := by
        have h1 : c * (αlo * ‖x (k + 1) - x k‖ ^ 2) ≤ c * s k :=
          mul_le_mul_of_nonneg_left hs_lb hc.le
        have h2 : m * (c * s k) ≤ w (k + 1) * (c * s k) :=
          mul_le_mul_of_nonneg_right (hm_le (k + 1)) (mul_nonneg hc.le (hs_nn k))
        nlinarith
      dsimp only [b, Sε]
      rw [Finset.sum_range_succ]
      linarith
    have htele : ∑ k ∈ Finset.range N, (b k - b (k + 1)) = b 0 - b N := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le : ∑ k ∈ Finset.range N, m * c * αlo * ‖x (k + 1) - x k‖ ^ 2 ≤ b 0 - b N :=
      (Finset.sum_le_sum fun k _ ↦ hstep k).trans_eq htele
    rw [← Finset.mul_sum] at hsum_le
    exact (le_div_iff₀' hcm).mpr (by linarith [hb_nn N])
  have htend_step : Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsum_s.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  have hbdd : ∃ B : ℝ, ∀ k, ‖x k - z‖ ≤ B := by
    have hαlo : 0 < αlo := (hM 0).αlo_pos
    refine ⟨Real.sqrt (b 0 / (m * αlo)), fun k ↦ ?_⟩
    have h1 : m * a k ≤ w k * a k := mul_le_mul_of_nonneg_right (hm_le k) (ha_nn k)
    have h2 : Sε k ≤ ∑' j, ε j := hε.sum_le_tsum (Finset.range k) fun j _ ↦ hε_nn j
    have h3 : w k * a k ≤ b k := by dsimp only [b]; linarith
    have h4 : b k ≤ b 0 := hb_anti (Nat.zero_le k)
    have h5 : αlo * ‖x k - z‖ ^ 2 ≤ a k := (hM k).lower (x k - z)
    have h6 : ‖x k - z‖ ^ 2 ≤ b 0 / (m * αlo) :=
      (le_div_iff₀' (mul_pos hm_pos hαlo)).mpr (by nlinarith)
    exact (Real.le_sqrt (norm_nonneg _) (by
      exact (sq_nonneg ‖x k - z‖).trans h6)).mpr h6
  exact ⟨⟨_, hL_nn, ha_tend⟩, hbdd, hsum_s, htend_step⟩

/-- **Variable-metric proximal point algorithm convergence (`7.16`, `[rockafellar1976]`,
`[combettes2004]`).** For a monotone set-valued operator `A` with zero `z ∈ A.zeros`, uniformly
SPD metrics `M k` with summable drift `HasSummableMetricDrift M η`, positive step sizes `γ k`,
and iterates `x (k + 1) ∈ metricResolvent (M k) A (γ k) (x k)`:
1. one-step variable-metric quasi-Fejér descent holds with `c = 1` and `ε = 0`;
2. `metricNormSq (M k) (x k - z)` converges to a finite nonnegative limit;
3. `Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2)` and `‖x (k + 1) - x k‖ → 0`.

This formalization differs from `[rockafellar1976]` by allowing iteration-varying uniformly SPD
metrics with Combettes–Vũ summable drift on arbitrary real Hilbert spaces. -/
@[main_result, cite rockafellar1976 "Proximal point algorithm"
  (relation := adapted)]
theorem variable_metric_ppa_convergence {M : ℕ → H →L[ℝ] H} {αlo αhi : ℝ}
    (hM : ∀ k, IsSPDMetric (M k) αlo αhi) {η : ℕ → ℝ} (hdrift : HasSummableMetricDrift M η)
    {A : SetValuedOperator H} (hA : A.IsMonotone) {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k)
    {x : ℕ → H} (hx : ∀ k, x (k + 1) ∈ metricResolvent (M k) A (γ k) (x k))
    {z : H} (hz : z ∈ A.zeros) :
    (∀ k, metricNormSq (M (k + 1)) (x (k + 1) - z) ≤
      (1 + η k) * metricNormSq (M k) (x k - z) -
        metricNormSq (M k) (x (k + 1) - x k)) ∧
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦ metricNormSq (M k) (x k - z)) atTop (𝓝 L)) ∧
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) := by
  have hrec : ∀ k, metricNormSq (M (k + 1)) (x (k + 1) - z) ≤
      (1 + η k) * metricNormSq (M k) (x k - z) -
        1 * metricNormSq (M k) (x (k + 1) - x k) + 0 := by
    intro k
    have hzres : z ∈ metricResolvent (M k) A (γ k) z := by
      simp only [metricResolvent, mem_ofPred_eq, sub_self, map_zero, smul_zero]
      exact hz
    have hfirm := (variable_metric_resolvent_firmly_nonexpansive (hM k) hA (hγ k)).1
      (x k) z (x (k + 1)) z (hx k) hzres
    have hsq := (hM k).metricNormSq_sub_eq (x k - z) (x (k + 1) - z)
    have hdiff : (x k - z) - (x (k + 1) - z) = -(x (k + 1) - x k) := by abel
    have hneg_sq : metricNormSq (M k) (-(x (k + 1) - x k)) =
        metricNormSq (M k) (x (k + 1) - x k) := by
      simp only [metricNormSq, map_neg, inner_neg_left, inner_neg_right, neg_neg]
    rw [hdiff, hneg_sq] at hsq
    have hcomm : metricInner (M k) (x k - z) (x (k + 1) - z) =
        metricInner (M k) (x (k + 1) - z) (x k - z) := (hM k).metricInner_comm _ _
    have hfejer_k : metricNormSq (M k) (x (k + 1) - z) ≤
        metricNormSq (M k) (x k - z) - metricNormSq (M k) (x (k + 1) - x k) := by
      linarith [hfirm, hsq, hcomm]
    have hdr := hdrift.step k (x (k + 1) - z)
    have hsub_nn : 0 ≤ η k * metricNormSq (M k) (x (k + 1) - x k) :=
      mul_nonneg (hdrift.nonneg k) ((hM k).metricNormSq_nonneg _)
    calc metricNormSq (M (k + 1)) (x (k + 1) - z)
        ≤ (1 + η k) * metricNormSq (M k) (x (k + 1) - z) := hdr
      _ ≤ (1 + η k) * (metricNormSq (M k) (x k - z) - metricNormSq (M k) (x (k + 1) - x k)) :=
          mul_le_mul_of_nonneg_left hfejer_k (by linarith [hdrift.nonneg k])
      _ = (1 + η k) * metricNormSq (M k) (x k - z) - metricNormSq (M k) (x (k + 1) - x k) -
          η k * metricNormSq (M k) (x (k + 1) - x k) := by ring
      _ ≤ (1 + η k) * metricNormSq (M k) (x k - z) - 1 * metricNormSq (M k) (x (k + 1) - x k) +
          0 := by linarith [hsub_nn]
  have hqf := variable_metric_quasi_fejer_convergence hM one_pos
    hdrift.nonneg hdrift.summable (fun _ ↦ le_rfl) summable_zero hrec
  exact ⟨fun k ↦ by simpa only [one_mul, add_zero] using hrec k, hqf.1, hqf.2.2.1, hqf.2.2.2⟩

/-- **Variable-metric forward-backward splitting convergence (`7.16`, `[combettes2004]`).**
Let `A : SetValuedOperator H` be monotone, let `B : H → H` be `β`-cocoercive
(`β * ‖B x - B y‖² ≤ ⟪B x - B y, x - y⟫_ℝ`, `0 < β`), let `M k` be uniformly SPD metrics
(`αlo ≤ M k ≤ αhi`) with summable drift `HasSummableMetricDrift M η`, and let `z` be a zero of
`A + B` (`-B z ∈ A z`). For any step sizes `0 < γlo ≤ γ k ≤ (2 - δ) * αlo * β` (with `0 < δ < 2`)
and variable-metric forward-backward iterates satisfying
`(γ k)⁻¹ • M k (x k - x (k + 1)) - B (x k) ∈ A (x (k + 1))`:
1. `metricNormSq (M k) (x k - z)` converges to a finite nonnegative limit;
2. `Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2)` and `‖x (k + 1) - x k‖ → 0`;
3. `Summable (fun k ↦ ‖B (x k) - B z‖ ^ 2)` and `‖B (x k) - B z‖ → 0`.

This formalization differs from `[combettes2004]` by avoiding explicit metric inversion through
the primal inclusion form `(γ k)⁻¹ • M k (x k - x (k + 1)) - B (x k) ∈ A (x (k + 1))`. -/
@[main_result, cite combettes2004 "Forward-backward splitting with variable metrics"
  (relation := adapted)]
theorem variable_metric_forward_backward_rate {M : ℕ → H →L[ℝ] H} {αlo αhi β δ γlo : ℝ}
    (hM : ∀ k, IsSPDMetric (M k) αlo αhi) {η : ℕ → ℝ} (hdrift : HasSummableMetricDrift M η)
    {A : SetValuedOperator H} (hA : A.IsMonotone) {B : H → H} (hβ : 0 < β)
    (hB : ∀ x y : H, β * ‖B x - B y‖ ^ 2 ≤ ⟪B x - B y, x - y⟫_ℝ)
    (hδ0 : 0 < δ) (hδ2 : δ < 2) (hγlo : 0 < γlo)
    {γ : ℕ → ℝ} (hγ_ge : ∀ k, γlo ≤ γ k) (hγ_le : ∀ k, γ k ≤ (2 - δ) * αlo * β)
    {x : ℕ → H} (hx : ∀ k, (γ k)⁻¹ • M k (x k - x (k + 1)) - B (x k) ∈ A (x (k + 1)))
    {z : H} (hz : -B z ∈ A z) :
    (∃ L : ℝ, 0 ≤ L ∧ Tendsto (fun k ↦ metricNormSq (M k) (x k - z)) atTop (𝓝 L)) ∧
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖x (k + 1) - x k‖) atTop (𝓝 0) ∧
    Summable (fun k ↦ ‖B (x k) - B z‖ ^ 2) ∧
    Tendsto (fun k ↦ ‖B (x k) - B z‖) atTop (𝓝 0) := by
  have hαlo : 0 < αlo := (hM 0).αlo_pos
  have hγ_pos : ∀ k, 0 < γ k := fun k ↦ lt_of_lt_of_le hγlo (hγ_ge k)
  have hstep_full : ∀ k,
      metricNormSq (M k) (x (k + 1) - z) +
        (δ / 4) * metricNormSq (M k) (x (k + 1) - x k) +
        (δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2 ≤
      metricNormSq (M k) (x k - z) := by
    intro k
    have hm := hA (hx k) hz
    have hvec : (γ k)⁻¹ • M k (x k - x (k + 1)) - B (x k) - (-B z) =
        (γ k)⁻¹ • M k (x k - x (k + 1)) - (B (x k) - B z) := by abel
    rw [hvec, inner_sub_left, real_inner_smul_left] at hm
    have hmul := mul_le_mul_of_nonneg_left hm (hγ_pos k).le
    rw [mul_zero, mul_sub, ← mul_assoc, mul_inv_cancel₀ (hγ_pos k).ne', one_mul] at hmul
    have h3pt : 2 * ⟪M k (x k - x (k + 1)), x (k + 1) - z⟫_ℝ =
        metricNormSq (M k) (x k - z) - metricNormSq (M k) (x (k + 1) - z) -
          metricNormSq (M k) (x (k + 1) - x k) := by
      have hsq := (hM k).metricNormSq_sub_eq (x k - z) (x (k + 1) - z)
      have hdiff : (x k - z) - (x (k + 1) - z) = x k - x (k + 1) := by abel
      have hsym : metricNormSq (M k) (x k - x (k + 1)) =
          metricNormSq (M k) (x (k + 1) - x k) := by
        rw [show x k - x (k + 1) = -(x (k + 1) - x k) by abel]
        simp only [metricNormSq, map_neg, inner_neg_left, inner_neg_right, neg_neg]
      rw [hdiff, hsym] at hsq
      have hlin : ⟪M k (x k - x (k + 1)), x (k + 1) - z⟫_ℝ =
          metricInner (M k) (x k - z) (x (k + 1) - z) -
            metricNormSq (M k) (x (k + 1) - z) := by
        rw [show x k - x (k + 1) = (x k - z) - (x (k + 1) - z) by abel,
          map_sub, inner_sub_left]; rfl
      linarith [hsq, hlin]
    have hsplit : ⟪B (x k) - B z, x (k + 1) - z⟫_ℝ =
        ⟪B (x k) - B z, x k - z⟫_ℝ + ⟪B (x k) - B z, x (k + 1) - x k⟫_ℝ := by
      rw [show x (k + 1) - z = (x k - z) + (x (k + 1) - x k) by abel, inner_add_right]
    have hco := hB (x k) z
    have hcs : -⟪B (x k) - B z, x (k + 1) - x k⟫_ℝ ≤
        ‖B (x k) - B z‖ * ‖x (k + 1) - x k‖ := by
      have := (abs_le.mp (abs_real_inner_le_norm (B (x k) - B z) (x (k + 1) - x k))).1
      linarith
    set θ : ℝ := 2 - δ / 2
    have hθ : 0 < θ := by dsimp only [θ]; linarith
    have hyoung : 2 * ‖B (x k) - B z‖ * ‖x (k + 1) - x k‖ ≤
        θ * β * ‖B (x k) - B z‖ ^ 2 + (θ * β)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
      have hpos : 0 < θ * β := mul_pos hθ hβ
      have hsq : 0 ≤ (θ * β * ‖B (x k) - B z‖ - ‖x (k + 1) - x k‖) ^ 2 := sq_nonneg _
      have hsimp : θ * β * ‖B (x k) - B z‖ ^ 2 + (θ * β)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 =
          ((θ * β) ^ 2 * ‖B (x k) - B z‖ ^ 2 + ‖x (k + 1) - x k‖ ^ 2) / (θ * β) := by
        field_simp [hpos.ne']
      rw [hsimp]
      exact (le_div_iff₀ hpos).mpr (by nlinarith [hsq])
    have hyoung_γ := mul_le_mul_of_nonneg_left hyoung (hγ_pos k).le
    have hlow : αlo * ‖x (k + 1) - x k‖ ^ 2 ≤ metricNormSq (M k) (x (k + 1) - x k) :=
      (hM k).lower _
    have hcoeff : γ k * (θ * β)⁻¹ ≤ (1 - δ / 4) * αlo := by
      have hpos : 0 < θ * β := mul_pos hθ hβ
      have h1 : γ k ≤ (2 - δ) * αlo * β := hγ_le k
      have h2 : (2 - δ) / θ ≤ 1 - δ / 4 := by
        rw [div_le_iff₀ hθ]
        dsimp only [θ]
        nlinarith [hδ0, hδ2]
      calc γ k * (θ * β)⁻¹
          = γ k / (θ * β) := by ring
        _ ≤ ((2 - δ) * αlo * β) / (θ * β) := div_le_div_of_nonneg_right h1 hpos.le
        _ = ((2 - δ) / θ) * αlo := by field_simp [hβ.ne', hθ.ne']
        _ ≤ (1 - δ / 4) * αlo := mul_le_mul_of_nonneg_right h2 hαlo.le
    have hstep_d : γ k * ((θ * β)⁻¹ * ‖x (k + 1) - x k‖ ^ 2) ≤
        (1 - δ / 4) * metricNormSq (M k) (x (k + 1) - x k) := by
      calc γ k * ((θ * β)⁻¹ * ‖x (k + 1) - x k‖ ^ 2)
          = (γ k * (θ * β)⁻¹) * ‖x (k + 1) - x k‖ ^ 2 := by ring
        _ ≤ ((1 - δ / 4) * αlo) * ‖x (k + 1) - x k‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hcoeff (sq_nonneg _)
        _ = (1 - δ / 4) * (αlo * ‖x (k + 1) - x k‖ ^ 2) := by ring
        _ ≤ (1 - δ / 4) * metricNormSq (M k) (x (k + 1) - x k) :=
            mul_le_mul_of_nonneg_left hlow (by linarith)
    have hstep_b : (δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2 ≤
        (δ / 2) * γ k * β * ‖B (x k) - B z‖ ^ 2 := by
      have hg := hγ_ge k
      have hnn : 0 ≤ (δ / 2) * β * ‖B (x k) - B z‖ ^ 2 := by positivity
      nlinarith
    have h2b : 2 * γ k * β * ‖B (x k) - B z‖ ^ 2 -
        γ k * (θ * β * ‖B (x k) - B z‖ ^ 2) =
        (δ / 2) * γ k * β * ‖B (x k) - B z‖ ^ 2 := by
      dsimp only [θ]; ring
    nlinarith [hmul, h3pt, hsplit, hco, hcs, hyoung_γ, hstep_d, hstep_b, h2b, hγ_pos k]
  have hrec : ∀ k, metricNormSq (M (k + 1)) (x (k + 1) - z) ≤
      (1 + η k) * metricNormSq (M k) (x k - z) -
        (δ / 4) * metricNormSq (M k) (x (k + 1) - x k) + 0 := by
    intro k
    have hdr := hdrift.step k (x (k + 1) - z)
    have hs := hstep_full k
    have hbn : 0 ≤ (δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2 := by positivity
    have h1 : metricNormSq (M k) (x (k + 1) - z) ≤
        metricNormSq (M k) (x k - z) - (δ / 4) * metricNormSq (M k) (x (k + 1) - x k) := by
      linarith
    have hnn : 0 ≤ η k * ((δ / 4) * metricNormSq (M k) (x (k + 1) - x k)) :=
      mul_nonneg (hdrift.nonneg k) (mul_nonneg (by linarith) ((hM k).metricNormSq_nonneg _))
    calc metricNormSq (M (k + 1)) (x (k + 1) - z)
        ≤ (1 + η k) * metricNormSq (M k) (x (k + 1) - z) := hdr
      _ ≤ (1 + η k) * (metricNormSq (M k) (x k - z) -
          (δ / 4) * metricNormSq (M k) (x (k + 1) - x k)) :=
          mul_le_mul_of_nonneg_left h1 (by linarith [hdrift.nonneg k])
      _ ≤ (1 + η k) * metricNormSq (M k) (x k - z) -
          (δ / 4) * metricNormSq (M k) (x (k + 1) - x k) + 0 := by linarith
  have hqf := variable_metric_quasi_fejer_convergence hM (by linarith : 0 < δ / 4)
    hdrift.nonneg hdrift.summable (fun _ ↦ le_rfl) summable_zero hrec
  -- Summability of ‖B (x k) - B z‖² via exponential integrating factor w k = exp(-∑_{j<k} η j)
  let Sη : ℕ → ℝ := fun k ↦ ∑ j ∈ Finset.range k, η j
  let w : ℕ → ℝ := fun k ↦ Real.exp (-Sη k)
  let m : ℝ := Real.exp (-∑' j, η j)
  have hw_pos : ∀ k, 0 < w k := fun k ↦ Real.exp_pos _
  have hm_pos : 0 < m := Real.exp_pos _
  have hm_le : ∀ k, m ≤ w k := fun k ↦ Real.exp_le_exp.mpr <| by
    have := hdrift.summable.sum_le_tsum (Finset.range k) fun j _ ↦ hdrift.nonneg j
    linarith
  have hη_bound : ∀ k, w (k + 1) * (1 + η k) ≤ w k := fun k ↦ by
    have h1 : 1 + η k ≤ Real.exp (η k) := by linarith [Real.add_one_le_exp (η k)]
    have hstep : w (k + 1) * Real.exp (η k) = w k := by
      dsimp only [w, Sη]; rw [Finset.sum_range_succ, ← Real.exp_add]; congr 1; ring
    calc w (k + 1) * (1 + η k) ≤ w (k + 1) * Real.exp (η k) :=
          mul_le_mul_of_nonneg_left h1 (hw_pos (k + 1)).le
      _ = w k := hstep
  have hcb : 0 < m * ((δ / 2) * γlo * β) := by positivity
  have hsum_B : Summable (fun k ↦ ‖B (x k) - B z‖ ^ 2) := by
    refine summable_of_sum_range_le
      (c := (w 0 * metricNormSq (M 0) (x 0 - z)) / (m * ((δ / 2) * γlo * β)))
      (fun k ↦ sq_nonneg _) fun N ↦ ?_
    have hstep_w : ∀ k, m * ((δ / 2) * γlo * β) * ‖B (x k) - B z‖ ^ 2 ≤
        w k * metricNormSq (M k) (x k - z) -
          w (k + 1) * metricNormSq (M (k + 1)) (x (k + 1) - z) := fun k ↦ by
      have h1 := hdrift.step k (x (k + 1) - z)
      have h2 := hstep_full k
      have hdn : 0 ≤ (δ / 4) * metricNormSq (M k) (x (k + 1) - x k) :=
        mul_nonneg (by linarith) ((hM k).metricNormSq_nonneg _)
      have h3 : metricNormSq (M (k + 1)) (x (k + 1) - z) +
          (δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2 ≤
          (1 + η k) * metricNormSq (M k) (x k - z) := by
        have h2' : metricNormSq (M k) (x (k + 1) - z) +
            (δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2 ≤ metricNormSq (M k) (x k - z) := by linarith
        have hbn : 0 ≤ η k * ((δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2) :=
          mul_nonneg (hdrift.nonneg k) (by positivity)
        have hmul_k := mul_le_mul_of_nonneg_left h2' (by linarith [hdrift.nonneg k] : 0 ≤ 1 + η k)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (hw_pos (k + 1)).le
      have h5 := mul_le_mul_of_nonneg_right (hη_bound k) ((hM k).metricNormSq_nonneg (x k - z))
      have h6 : m * ((δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2) ≤
          w (k + 1) * ((δ / 2) * γlo * β * ‖B (x k) - B z‖ ^ 2) :=
        mul_le_mul_of_nonneg_right (hm_le (k + 1)) (by positivity)
      linarith
    have htele : ∑ k ∈ Finset.range N,
        (w k * metricNormSq (M k) (x k - z) -
          w (k + 1) * metricNormSq (M (k + 1)) (x (k + 1) - z)) =
        w 0 * metricNormSq (M 0) (x 0 - z) - w N * metricNormSq (M N) (x N - z) := by
      induction N with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    have hsum_le := (Finset.sum_le_sum fun k _ ↦ hstep_w k).trans_eq htele
    rw [← Finset.mul_sum] at hsum_le
    exact (le_div_iff₀' hcb).mpr
      (by linarith [mul_nonneg (hw_pos N).le ((hM N).metricNormSq_nonneg (x N - z))])
  have htend_B : Tendsto (fun k ↦ ‖B (x k) - B z‖) atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsum_B.tendsto_atTop_zero
    simpa only [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using this
  exact ⟨hqf.1, hqf.2.2.1, hqf.2.2.2, hsum_B, htend_B⟩

end OptimizationDynamics.VariableMetric
