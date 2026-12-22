/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Game.Transport.Compact
import OptimizationDynamics.Foundations.Probability.Wasserstein.Compact
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
import OptimizationDynamics.Game.Transport.Duality
import OptimizationDynamics.Game.Transport.KantorovichDuality

/-!
# General Polish Kantorovich Strong Duality (`23.04`)

Building on the quantization and finite-coupling lifting tools in `KantorovichDuality.lean` and
the finite Kantorovich theorem in `Duality.lean`, this module establishes general measure-space
Kantorovich strong duality:

* `exists_optimal_bounded_lipschitz_potentials`: strong duality with attained bounded Lipschitz
  potentials `(u*, v*)` for any nonnegative bounded Lipschitz cost on arbitrary second-countable
  Borel metric spaces (without completeness or moment assumptions).
* `kantorovich_strong_duality_lsc`: full Polish Kantorovich strong duality over bounded continuous
  dual pairs `(u, v) ∈ C_b(X) × C_b(Y)` for arbitrary nonnegative lower-semicontinuous costs
  `c : X × Y → ℝ≥0∞` (`[villani2009]`, Theorem 5.10).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics

section BoundedLipschitzKantorovich

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lipschitzWith_finset_inf'_cost {I : Type*} (s : Finset I) (hs : s.Nonempty)
    {c : X × Y → ℝ} {L : ℝ≥0}
    (hc : ∀ x x' y y', |c (x, y) - c (x', y')| ≤ (L : ℝ) * (dist x x' + dist y y'))
    (pts : I → Y) (v : I → ℝ) :
    LipschitzWith L (fun x : X ↦ s.inf' hs (fun j ↦ c (x, pts j) - v j)) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [Real.dist_eq, abs_sub_le_iff]
  have h1 (a b : X) : s.inf' hs (fun j ↦ c (a, pts j) - v j) -
      s.inf' hs (fun j ↦ c (b, pts j) - v j) ≤ (L : ℝ) * dist a b := by
    obtain ⟨j, hj, hmin⟩ := s.exists_mem_eq_inf' hs (fun j ↦ c (b, pts j) - v j)
    rw [hmin]
    have hle := s.inf'_le (fun k ↦ c (a, pts k) - v k) hj
    have hlip := hc a b (pts j) (pts j)
    rw [dist_self, add_zero] at hlip
    linarith [(le_abs_self _).trans hlip]
  exact ⟨h1 x y, by simpa [dist_comm y x] using h1 y x⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem abs_sub_le_boundedMin {c : X × Y → ℝ} {L M : ℝ}
    (hM : 0 ≤ M)
    (hc_bound : ∀ z, 0 ≤ c z ∧ c z ≤ M)
    (hc_lip : ∀ x x' y y', |c (x, y) - c (x', y')| ≤ L * (dist x x' + dist y y'))
    (x x' : X) (y y' : Y) :
    |c (x, y) - c (x', y')| ≤ max L M * (min (dist x x') 1 + min (dist y y') 1) := by
  by_cases h1 : dist x x' ≤ 1 ∧ dist y y' ≤ 1
  · rw [min_eq_left h1.1, min_eq_left h1.2]
    exact (hc_lip x x' y y').trans (mul_le_mul_of_nonneg_right (le_max_left L M)
      (add_nonneg dist_nonneg dist_nonneg))
  · have hsum1 : 1 ≤ min (dist x x') 1 + min (dist y y') 1 := by
      rcases not_and_or.mp h1 with hx | hy
      · have hx' : 1 ≤ dist x x' := le_of_not_ge hx
        linarith [le_min hx' le_rfl, le_min (dist_nonneg (x := y) (y := y')) zero_le_one]
      · have hy' : 1 ≤ dist y y' := le_of_not_ge hy
        linarith [le_min (dist_nonneg (x := x) (y := x')) zero_le_one, le_min hy' le_rfl]
    have hbd : |c (x, y) - c (x', y')| ≤ M := by
      rw [abs_sub_le_iff]
      constructor <;> linarith [hc_bound (x, y), hc_bound (x', y')]
    calc |c (x, y) - c (x', y')| ≤ M := hbd
      _ = M * 1 := (mul_one M).symm
      _ ≤ max L M * 1 := mul_le_mul_of_nonneg_right (le_max_right L M) zero_le_one
      _ ≤ max L M * (min (dist x x') 1 + min (dist y y') 1) :=
          mul_le_mul_of_nonneg_left hsum1 (le_trans hM (le_max_right L M))

omit [MeasurableSpace X] [BorelSpace X] in
private theorem abs_sub_bounded_lipschitz_le_min {f : X → ℝ} {L B : ℝ}
    (hf_bd : ∀ x, |f x| ≤ B)
    (hf_lip : ∀ x x', |f x - f x'| ≤ L * dist x x')
    (x x' : X) :
    |f x - f x'| ≤ max L (2 * B) * min (dist x x') 1 := by
  by_cases h1 : dist x x' ≤ 1
  · rw [min_eq_left h1]
    exact (hf_lip x x').trans (mul_le_mul_of_nonneg_right (le_max_left L (2 * B)) dist_nonneg)
  · have hx1 : 1 ≤ dist x x' := le_of_not_ge h1
    rw [min_eq_right hx1, mul_one]
    have hbd : |f x - f x'| ≤ 2 * B := by
      rw [abs_sub_le_iff]
      have hx := abs_le.mp (hf_bd x)
      have hx' := abs_le.mp (hf_bd x')
      constructor <;> linarith
    exact hbd.trans (le_max_right L (2 * B))

private theorem ofReal_integral_le_lintegral_of_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {g : Ω → ℝ} {c : Ω → ℝ≥0∞}
    (hg : Integrable g μ) (hle : ∀ ω, ENNReal.ofReal (g ω) ≤ c ω) :
    ENNReal.ofReal (∫ ω, g ω ∂μ) ≤ ∫⁻ ω, c ω ∂μ := by
  have hg_pos : Integrable (fun ω ↦ max (g ω) 0) μ := hg.pos_part
  have h1 : ∫ ω, g ω ∂μ ≤ ∫ ω, max (g ω) 0 ∂μ :=
    integral_mono hg hg_pos (fun ω ↦ le_max_left _ _)
  calc ENNReal.ofReal (∫ ω, g ω ∂μ)
      ≤ ENNReal.ofReal (∫ ω, max (g ω) 0 ∂μ) := ENNReal.ofReal_le_ofReal h1
    _ = ∫⁻ ω, ENNReal.ofReal (max (g ω) 0) ∂μ :=
        ofReal_integral_eq_lintegral_ofReal hg_pos (ae_of_all _ fun _ ↦ le_max_right _ _)
    _ = ∫⁻ ω, ENNReal.ofReal (g ω) ∂μ := by
        refine lintegral_congr fun ω ↦ ?_
        by_cases h : 0 ≤ g ω
        · simp [max_eq_left h]
        · have h' := le_of_not_ge h
          simp [max_eq_right h', ENNReal.ofReal_of_nonpos h']
    _ ≤ ∫⁻ ω, c ω ∂μ := lintegral_mono hle

open OptimizationDynamics.Transport in
/-- **Bounded Lipschitz Kantorovich strong duality (`23.04`).** On arbitrary second-countable
Borel metric spaces `X, Y` (with no completeness or moment assumptions), for any nonnegative
bounded `L`-Lipschitz cost `c : X × Y → ℝ` and Borel probabilities `μ, ν`, there exist bounded
`L`-Lipschitz potentials `u* : X →ᵇ ℝ`, `v* : Y →ᵇ ℝ` with `u* x + v* y ≤ c (x, y)` attaining
the optimal transport value. -/
theorem exists_optimal_bounded_lipschitz_potentials
    [SecondCountableTopology X] [SecondCountableTopology Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ} {L M : ℝ≥0}
    (hc_bound : ∀ z, 0 ≤ c z ∧ c z ≤ (M : ℝ))
    (hc_lip : ∀ x x' y y', |c (x, y) - c (x', y')| ≤ (L : ℝ) * (dist x x' + dist y y')) :
    ∃ u : X →ᵇ ℝ, ∃ v : Y →ᵇ ℝ,
      (∀ x y, u x + v y ≤ c (x, y)) ∧
      (⨅ (π : Measure (X × Y)) (_ : ProbabilityTheory.IsCoupling π μ ν),
        ∫⁻ z, ENNReal.ofReal (c z) ∂π) =
        ENNReal.ofReal (∫ x, u x ∂μ + ∫ y, v y ∂ν) := by
  let : Nonempty X := nonempty_of_isProbabilityMeasure μ
  let : Nonempty Y := nonempty_of_isProbabilityMeasure ν
  let oX : X := Classical.arbitrary X
  let oY : Y := Classical.arbitrary Y
  obtain ⟨sX, hsX⟩ := TopologicalSpace.exists_dense_seq X
  obtain ⟨sY, hsY⟩ := TopologicalSpace.exists_dense_seq Y
  let r (k : ℕ) : ℝ := 1 / ((k : ℝ) + 1)
  have hr_pos (k : ℕ) : 0 < r k := by positivity
  have hNX_exists (k : ℕ) : ∃ N : ℕ,
      ∫ x, min (dist x (quantPts sX oX N (quantIdx sX (r k) N x))) 1 ∂μ < 2 * r k :=
    (eventually_integral_quantization_boundedMin hsX oX (hr_pos k) μ).exists
  have hNY_exists (k : ℕ) : ∃ N : ℕ,
      ∫ y, min (dist y (quantPts sY oY N (quantIdx sY (r k) N y))) 1 ∂ν < 2 * r k :=
    (eventually_integral_quantization_boundedMin hsY oY (hr_pos k) ν).exists
  choose NX hNX using hNX_exists
  choose NY hNY using hNY_exists
  let qX (k : ℕ) : X → Fin (NX k + 1) := quantIdx sX (r k) (NX k)
  let qY (k : ℕ) : Y → Fin (NY k + 1) := quantIdx sY (r k) (NY k)
  let ptsX (k : ℕ) : Fin (NX k + 1) → X := quantPts sX oX (NX k)
  let ptsY (k : ℕ) : Fin (NY k + 1) → Y := quantPts sY oY (NY k)
  have hqX_meas (k : ℕ) : Measurable (qX k) := measurable_quantIdx sX (r k) (NX k)
  have hqY_meas (k : ℕ) : Measurable (qY k) := measurable_quantIdx sY (r k) (NY k)
  let p (k : ℕ) (i : Fin (NX k + 1)) : ℝ := μ.real (qX k ⁻¹' {i})
  let q (k : ℕ) (j : Fin (NY k + 1)) : ℝ := ν.real (qY k ⁻¹' {j})
  let ck (k : ℕ) (i : Fin (NX k + 1)) (j : Fin (NY k + 1)) : ℝ := c (ptsX k i, ptsY k j)
  have hsum_eq (k : ℕ) : (∑ i, p k i) = ∑ j, q k j := by
    rw [sum_real_preimage_eq_one μ (hqX_meas k), sum_real_preimage_eq_one ν (hqY_meas k)]
  have hdual_exists (k : ℕ) : ∃ uk vk,
      IsDualFeasible (ck k) uk vk ∧
      dualTransportValue (p k) (q k) uk vk = optimalTransportCost (p k) (q k) (ck k) :=
    exists_kantorovich_potentials (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
      (hsum_eq k) (ck k)
  choose uk vk hdual hdual_eq using hdual_exists
  have hplan_exists (k : ℕ) : ∃ γ,
      IsCoupling (p k) (q k) γ ∧ transportCost (ck k) γ = optimalTransportCost (p k) (q k) (ck k) :=
    exists_optimalCoupling (fun _ ↦ measureReal_nonneg) (fun _ ↦ measureReal_nonneg)
      (hsum_eq k) (ck k)
  choose γ hγ hγ_eq using hplan_exists
  let Uk (k : ℕ) (x : X) : ℝ :=
    Finset.univ.inf' Finset.univ_nonempty (fun j ↦ c (x, ptsY k j) - vk k j)
  let uk_star (k : ℕ) (x : X) : ℝ := Uk k x - Uk k oX
  let vk_star (k : ℕ) (y : Y) : ℝ := sInf (Set.range fun x : X ↦ c (x, y) - uk_star k x)
  have hM_nonneg : (0 : ℝ) ≤ M := M.2
  have hL_nonneg : (0 : ℝ) ≤ L := L.2
  have huk_lip (k : ℕ) : LipschitzWith L (uk_star k) := by
    have hU := lipschitzWith_finset_inf'_cost Finset.univ Finset.univ_nonempty
      hc_lip (ptsY k) (vk k)
    rw [lipschitzWith_iff_dist_le_mul] at hU ⊢
    intro x x'
    simpa [uk_star, Real.dist_eq] using hU x x'
  have huk_bd (k : ℕ) (x : X) : |uk_star k x| ≤ (M : ℝ) := by
    have hle (a b : X) : Uk k a - Uk k b ≤ (M : ℝ) := by
      dsimp [Uk]
      obtain ⟨j, hj, hmin⟩ := Finset.univ.exists_mem_eq_inf' Finset.univ_nonempty
        (fun j ↦ c (b, ptsY k j) - vk k j)
      rw [hmin]
      have h1 := Finset.univ.inf'_le (fun l ↦ c (a, ptsY k l) - vk k l) hj
      linarith [hc_bound (a, ptsY k j), hc_bound (b, ptsY k j)]
    rw [abs_le]
    exact ⟨by linarith [hle oX x], hle x oX⟩
  have hvk_bdd (k : ℕ) (y : Y) : BddBelow (Set.range fun x : X ↦ c (x, y) - uk_star k x) := by
    refine ⟨-(M : ℝ), ?_⟩
    rintro _ ⟨x, rfl⟩
    linarith [(hc_bound (x, y)).1, (abs_le.mp (huk_bd k x)).2]
  have hvk_bd (k : ℕ) (y : Y) : |vk_star k y| ≤ 2 * (M : ℝ) := by
    have hlow : -2 * (M : ℝ) ≤ vk_star k y := by
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      linarith [(hc_bound (x, y)).1, (abs_le.mp (huk_bd k x)).2, hM_nonneg]
    have hup : vk_star k y ≤ 2 * (M : ℝ) := by
      have hle := csInf_le (hvk_bdd k y) ⟨oX, rfl⟩
      linarith [(hc_bound (oX, y)).2, (abs_le.mp (huk_bd k oX)).1, hM_nonneg]
    exact abs_le.mpr ⟨by linarith [hM_nonneg], hup⟩
  have hvk_lip (k : ℕ) : LipschitzWith L (vk_star k) := by
    rw [lipschitzWith_iff_dist_le_mul]
    intro y y'
    rw [Real.dist_eq, abs_sub_le_iff]
    have h1 (a b : Y) : vk_star k a - vk_star k b ≤ (L : ℝ) * dist a b := by
      suffices h : vk_star k a - (L : ℝ) * dist a b ≤ vk_star k b by linarith
      refine le_csInf (Set.range_nonempty _) ?_
      rintro _ ⟨x, rfl⟩
      have h2 := csInf_le (hvk_bdd k a) ⟨x, rfl⟩
      have hlip := hc_lip x x a b
      rw [dist_self, zero_add] at hlip
      linarith [(le_abs_self _).trans hlip]
    exact ⟨h1 y y', by simpa [dist_comm y' y] using h1 y' y⟩
  have hfeasible_k (k : ℕ) (x : X) (y : Y) : uk_star k x + vk_star k y ≤ c (x, y) := by
    have hle := csInf_le (hvk_bdd k y) ⟨x, rfl⟩
    linarith
  let primal : ℝ≥0∞ :=
    ⨅ (π : Measure (X × Y)) (_ : ProbabilityTheory.IsCoupling π μ ν),
      ∫⁻ z, ENNReal.ofReal (c z) ∂π
  have hprimal_fin : primal < ∞ := by
    refine (iInf₂_le (μ.prod ν) (ProbabilityTheory.isCoupling_prod μ ν)).trans_lt ?_
    let : IsProbabilityMeasure (μ.prod ν) :=
      (ProbabilityTheory.isCoupling_prod μ ν).isProbabilityMeasure
    calc ∫⁻ z, ENNReal.ofReal (c z) ∂(μ.prod ν)
        ≤ ∫⁻ _, ENNReal.ofReal (M : ℝ) ∂(μ.prod ν) :=
          lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (hc_bound z).2
      _ = ENNReal.ofReal (M : ℝ) := by simp
      _ < ∞ := ENNReal.ofReal_lt_top
  have hgap (k : ℕ) : primal.toReal - 4 * (max (L : ℝ) (M : ℝ) + max (L : ℝ) (4 * (M : ℝ))) * r k ≤
      ∫ x, uk_star k x ∂μ + ∫ y, vk_star k y ∂ν := by
    let Γ := liftFiniteCoupling μ ν (qX k) (qY k) (γ k)
    have hΓ := isCoupling_liftFiniteCoupling μ ν (hqX_meas k) (hqY_meas k) (hγ k)
    let : IsProbabilityMeasure Γ := hΓ.isProbabilityMeasure
    have hc_cont : Continuous c := by
      rw [Metric.continuous_iff]
      intro z ε hε
      refine ⟨ε / (2 * ((L : ℝ) + 1)), by positivity, fun p hp ↦ ?_⟩
      have hlip := hc_lip p.1 z.1 p.2 z.2
      rw [Prod.dist_eq] at hp
      have hp1 : dist p.1 z.1 < ε / (2 * ((L : ℝ) + 1)) := (le_max_left _ _).trans_lt hp
      have hp2 : dist p.2 z.2 < ε / (2 * ((L : ℝ) + 1)) := (le_max_right _ _).trans_lt hp
      have hratio : (L : ℝ) / ((L : ℝ) + 1) < 1 :=
        (div_lt_one (by positivity : (0 : ℝ) < (L : ℝ) + 1)).mpr (lt_add_one _)
      have hL1 : (L : ℝ) + 1 ≠ 0 := by positivity
      rw [Real.dist_eq]
      calc |c p - c z| ≤ (L : ℝ) * (dist p.1 z.1 + dist p.2 z.2) := hlip
        _ ≤ (L : ℝ) * (ε / (2 * ((L : ℝ) + 1)) + ε / (2 * ((L : ℝ) + 1))) :=
            mul_le_mul_of_nonneg_left (add_le_add hp1.le hp2.le) hL_nonneg
        _ = ((L : ℝ) / ((L : ℝ) + 1)) * ε := by field_simp [hL1]; ring
        _ < 1 * ε := mul_lt_mul_of_pos_right hratio hε
        _ = ε := one_mul _
    have hc_int_Γ : Integrable c Γ :=
      Integrable.of_bound hc_cont.aestronglyMeasurable (M : ℝ) (ae_of_all _ fun z ↦ by
        rw [Real.norm_of_nonneg (hc_bound z).1]; exact (hc_bound z).2)
    have hprimal_le : primal.toReal ≤ ∫ z, c z ∂Γ := by
      have h1 : primal ≤ ∫⁻ z, ENNReal.ofReal (c z) ∂Γ := iInf₂_le Γ hΓ
      have hlin : (∫⁻ z, ENNReal.ofReal (c z) ∂Γ) = ENNReal.ofReal (∫ z, c z ∂Γ) :=
        (ofReal_integral_eq_lintegral_ofReal hc_int_Γ (ae_of_all _ fun z ↦ (hc_bound z).1)).symm
      rw [hlin] at h1
      have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
      rwa [ENNReal.toReal_ofReal (integral_nonneg fun z ↦ (hc_bound z).1)] at hto
    have hm_X : Measurable (fun x : X ↦ min (dist x (ptsX k (qX k x))) 1) :=
      (measurable_dist_quantPts sX oX (r k) (NX k)).min measurable_const
    have hm_Y : Measurable (fun y : Y ↦ min (dist y (ptsY k (qY k y))) 1) :=
      (measurable_dist_quantPts sY oY (r k) (NY k)).min measurable_const
    have hm_X_int : Integrable (fun x : X ↦ min (dist x (ptsX k (qX k x))) 1) μ :=
      Integrable.of_bound hm_X.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]; exact min_le_right _ _)
    have hm_Y_int : Integrable (fun y : Y ↦ min (dist y (ptsY k (qY k y))) 1) ν :=
      Integrable.of_bound hm_Y.aestronglyMeasurable 1 (ae_of_all _ fun _ ↦ by
        rw [Real.norm_of_nonneg (le_min dist_nonneg zero_le_one)]; exact min_le_right _ _)
    have hc_disc_Γ : ∫ z : X × Y, c z ∂Γ ≤
        optimalTransportCost (p k) (q k) (ck k) +
          max (L : ℝ) (M : ℝ) * (∫ x, min (dist x (ptsX k (qX k x))) 1 ∂μ +
            ∫ y, min (dist y (ptsY k (qY k y))) 1 ∂ν) := by
      have ha_c : Integrable (fun z : X × Y ↦ c (ptsX k (qX k z.1), ptsY k (qY k z.2))) Γ :=
        integrable_comp_fintype ((hqX_meas k).prodMap (hqY_meas k))
          (fun p : Fin (NX k + 1) × Fin (NY k + 1) ↦ c (ptsX k p.1, ptsY k p.2))
      have ha_X : Integrable (fun z : X × Y ↦ max (L : ℝ) (M : ℝ) *
          min (dist z.1 (ptsX k (qX k z.1))) 1) Γ := by
        have h := hm_X_int.const_mul (max (L : ℝ) (M : ℝ))
        rw [← hΓ.map_fst] at h
        exact h.comp_measurable measurable_fst
      have ha_Y : Integrable (fun z : X × Y ↦ max (L : ℝ) (M : ℝ) *
          min (dist z.2 (ptsY k (qY k z.2))) 1) Γ := by
        have h := hm_Y_int.const_mul (max (L : ℝ) (M : ℝ))
        rw [← hΓ.map_snd] at h
        exact h.comp_measurable measurable_snd
      have hsum_X : ∫ z : X × Y, max (L : ℝ) (M : ℝ) * min (dist z.1 (ptsX k (qX k z.1))) 1 ∂Γ =
          max (L : ℝ) (M : ℝ) * ∫ x, min (dist x (ptsX k (qX k x))) 1 ∂μ := by
        have h := integral_map (φ := Prod.fst) (μ := Γ) measurable_fst.aemeasurable
          (by rw [hΓ.map_fst]; exact hm_X_int.aestronglyMeasurable)
        rw [hΓ.map_fst] at h
        rw [integral_const_mul, ← h]
      have hsum_Y : ∫ z : X × Y, max (L : ℝ) (M : ℝ) * min (dist z.2 (ptsY k (qY k z.2))) 1 ∂Γ =
          max (L : ℝ) (M : ℝ) * ∫ y, min (dist y (ptsY k (qY k y))) 1 ∂ν := by
        have h := integral_map (φ := Prod.snd) (μ := Γ) measurable_snd.aemeasurable
          (by rw [hΓ.map_snd]; exact hm_Y_int.aestronglyMeasurable)
        rw [hΓ.map_snd] at h
        rw [integral_const_mul, ← h]
      have hcost_eq : ∫ z : X × Y, c (ptsX k (qX k z.1), ptsY k (qY k z.2)) ∂Γ =
          optimalTransportCost (p k) (q k) (ck k) := by
        rw [integral_comp_liftFiniteCoupling μ ν (hqX_meas k) (hqY_meas k) (hγ k) (ck k)]
        exact hγ_eq k
      have hadd1 := integral_add ha_c ha_X
      have hadd2 := integral_add (ha_c.add ha_X) ha_Y
      simp only [Pi.add_apply] at hadd1 hadd2
      calc ∫ z : X × Y, c z ∂Γ
          ≤ ∫ z : X × Y, (c (ptsX k (qX k z.1), ptsY k (qY k z.2)) +
              max (L : ℝ) (M : ℝ) * min (dist z.1 (ptsX k (qX k z.1))) 1 +
              max (L : ℝ) (M : ℝ) * min (dist z.2 (ptsY k (qY k z.2))) 1) ∂Γ := by
            refine integral_mono hc_int_Γ ((ha_c.add ha_X).add ha_Y) fun z ↦ ?_
            have hbd := abs_sub_le_boundedMin hM_nonneg hc_bound hc_lip z.1 (ptsX k (qX k z.1))
              z.2 (ptsY k (qY k z.2))
            have hb : c (z.1, z.2) - c (ptsX k (qX k z.1), ptsY k (qY k z.2)) ≤
                max (L : ℝ) (M : ℝ) *
                  (min (dist z.1 (ptsX k (qX k z.1))) 1 +
                    min (dist z.2 (ptsY k (qY k z.2))) 1) :=
              (le_abs_self _).trans hbd
            change c (z.1, z.2) ≤ _
            linarith
        _ = optimalTransportCost (p k) (q k) (ck k) +
              max (L : ℝ) (M : ℝ) * (∫ x, min (dist x (ptsX k (qX k x))) 1 ∂μ +
                ∫ y, min (dist y (ptsY k (qY k y))) 1 ∂ν) := by
            rw [hadd2, hadd1, hsum_X, hsum_Y, hcost_eq]
            ring
    have hdualsum : optimalTransportCost (p k) (q k) (ck k) ≤
        ∫ x, uk_star k (ptsX k (qX k x)) ∂μ + ∫ y, vk_star k (ptsY k (qY k y)) ∂ν := by
      rw [← hdual_eq k,
        integral_comp_singleton_measure μ (hqX_meas k) (fun i ↦ uk_star k (ptsX k i)),
        integral_comp_singleton_measure ν (hqY_meas k) (fun j ↦ vk_star k (ptsY k j))]
      have hu (i : Fin (NX k + 1)) : uk k i ≤ Uk k (ptsX k i) := by
        refine Finset.le_inf' _ _ fun j _ ↦ ?_
        linarith [hdual k i j]
      have hv (j : Fin (NY k + 1)) : vk k j + Uk k oX ≤ vk_star k (ptsY k j) := by
        refine le_csInf (Set.range_nonempty _) ?_
        rintro _ ⟨x, rfl⟩
        have hU := Finset.univ.inf'_le (fun l ↦ c (x, ptsY k l) - vk k l) (Finset.mem_univ j)
        change Uk k x ≤ c (x, ptsY k j) - vk k j at hU
        dsimp [uk_star]
        linarith
      have hp_sum : ∑ i, p k i = 1 := sum_real_preimage_eq_one μ (hqX_meas k)
      have hq_sum : ∑ j, q k j = 1 := sum_real_preimage_eq_one ν (hqY_meas k)
      calc dualTransportValue (p k) (q k) (uk k) (vk k)
          = ∑ i, p k i * uk k i + ∑ j, q k j * vk k j := rfl
        _ ≤ ∑ i, p k i * Uk k (ptsX k i) + ∑ j, q k j * (vk_star k (ptsY k j) - Uk k oX) :=
            add_le_add
              (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hu i) measureReal_nonneg)
              (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (by linarith [hv j])
                measureReal_nonneg)
        _ = ∑ i, p k i * (Uk k (ptsX k i) - Uk k oX) + ∑ j, q k j * vk_star k (ptsY k j) := by
            simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, hq_sum, one_mul]
            ring
    have huk_int : Integrable (uk_star k) μ :=
      Integrable.of_bound (huk_lip k).continuous.aestronglyMeasurable (M : ℝ)
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact huk_bd k x)
    have hvk_int : Integrable (vk_star k) ν :=
      Integrable.of_bound (hvk_lip k).continuous.aestronglyMeasurable (2 * (M : ℝ))
        (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hvk_bd k y)
    have hukq_int : Integrable (fun x ↦ uk_star k (ptsX k (qX k x))) μ :=
      integrable_comp_fintype (hqX_meas k) (fun i ↦ uk_star k (ptsX k i))
    have hvkq_int : Integrable (fun y ↦ vk_star k (ptsY k (qY k y))) ν :=
      integrable_comp_fintype (hqY_meas k) (fun j ↦ vk_star k (ptsY k j))
    have herr_u : ∫ x, uk_star k (ptsX k (qX k x)) ∂μ - ∫ x, uk_star k x ∂μ ≤
        max (L : ℝ) (4 * (M : ℝ)) * (2 * r k) := by
      rw [← integral_sub hukq_int huk_int]
      have hlip_min : max (L : ℝ) (2 * (M : ℝ)) ≤ max (L : ℝ) (4 * (M : ℝ)) :=
        max_le_max_left _ (by linarith [hM_nonneg])
      calc ∫ x, uk_star k (ptsX k (qX k x)) - uk_star k x ∂μ
          ≤ ∫ x, max (L : ℝ) (4 * (M : ℝ)) * min (dist x (ptsX k (qX k x))) 1 ∂μ := by
            refine integral_mono (hukq_int.sub huk_int) (hm_X_int.const_mul _) fun x ↦ ?_
            have hb := abs_sub_bounded_lipschitz_le_min (huk_bd k)
              (fun a b ↦ by simpa [Real.dist_eq] using (huk_lip k).dist_le_mul a b)
              (ptsX k (qX k x)) x
            rw [dist_comm] at hb
            exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_right hlip_min
              (le_min dist_nonneg zero_le_one)))
        _ = max (L : ℝ) (4 * (M : ℝ)) * ∫ x, min (dist x (ptsX k (qX k x))) 1 ∂μ :=
            integral_const_mul _ _
        _ ≤ max (L : ℝ) (4 * (M : ℝ)) * (2 * r k) :=
            mul_le_mul_of_nonneg_left (hNX k).le (le_trans hL_nonneg (le_max_left _ _))
    have herr_v : ∫ y, vk_star k (ptsY k (qY k y)) ∂ν - ∫ y, vk_star k y ∂ν ≤
        max (L : ℝ) (4 * (M : ℝ)) * (2 * r k) := by
      rw [← integral_sub hvkq_int hvk_int]
      calc ∫ y, vk_star k (ptsY k (qY k y)) - vk_star k y ∂ν
          ≤ ∫ y, max (L : ℝ) (4 * (M : ℝ)) * min (dist y (ptsY k (qY k y))) 1 ∂ν := by
            refine integral_mono (hvkq_int.sub hvk_int) (hm_Y_int.const_mul _) fun y ↦ ?_
            have hb := abs_sub_bounded_lipschitz_le_min (hvk_bd k)
              (fun a b ↦ by simpa [Real.dist_eq] using (hvk_lip k).dist_le_mul a b)
              (ptsY k (qY k y)) y
            rw [dist_comm] at hb
            simpa only [show 2 * (2 * (M : ℝ)) = 4 * (M : ℝ) by ring] using (le_abs_self _).trans hb
        _ = max (L : ℝ) (4 * (M : ℝ)) * ∫ y, min (dist y (ptsY k (qY k y))) 1 ∂ν :=
            integral_const_mul _ _
        _ ≤ max (L : ℝ) (4 * (M : ℝ)) * (2 * r k) :=
            mul_le_mul_of_nonneg_left (hNY k).le (le_trans hL_nonneg (le_max_left _ _))
    have hmax_nonneg : 0 ≤ max (L : ℝ) (M : ℝ) := le_trans hL_nonneg (le_max_left _ _)
    have hc12 : max (L : ℝ) (M : ℝ) * (∫ x, min (dist x (ptsX k (qX k x))) 1 ∂μ +
        ∫ y, min (dist y (ptsY k (qY k y))) 1 ∂ν) ≤ max (L : ℝ) (M : ℝ) * (4 * r k) :=
      mul_le_mul_of_nonneg_left (by linarith [hNX k, hNY k]) hmax_nonneg
    linarith
  obtain ⟨τ₁, hτ₁_mono, hτ₁_conv⟩ :=
    exists_subseq_forall_tendsto (f := fun k n ↦ uk_star k (sX n)) (B := fun _ ↦ (M : ℝ))
      (fun k n ↦ huk_bd k (sX n))
  obtain ⟨τ₂, hτ₂_mono, hτ₂_conv⟩ :=
    exists_subseq_forall_tendsto (f := fun k n ↦ vk_star (τ₁ k) (sY n))
      (B := fun _ ↦ 2 * (M : ℝ)) (fun k n ↦ hvk_bd (τ₁ k) (sY n))
  let τ (k : ℕ) : ℕ := τ₁ (τ₂ k)
  have hτ_mono : StrictMono τ := hτ₁_mono.comp hτ₂_mono
  have hu_conv (n : ℕ) : ∃ l, Tendsto (fun k ↦ uk_star (τ k) (sX n)) atTop (𝓝 l) := by
    obtain ⟨l, hl⟩ := hτ₁_conv n
    exact ⟨l, hl.comp hτ₂_mono.tendsto_atTop⟩
  obtain ⟨u0, hu_lip, hu_lim⟩ :=
    exists_pointwise_limit_of_dense_lipschitz hsX (fun k ↦ huk_lip (τ k)) hu_conv
  obtain ⟨v0, hv_lip, hv_lim⟩ :=
    exists_pointwise_limit_of_dense_lipschitz hsY (fun k ↦ hvk_lip (τ k)) hτ₂_conv
  have hu_bd (x : X) : |u0 x| ≤ (M : ℝ) :=
    le_of_tendsto (hu_lim x).abs (Eventually.of_forall fun k ↦ huk_bd (τ k) x)
  have hv_bd (y : Y) : |v0 y| ≤ 2 * (M : ℝ) :=
    le_of_tendsto (hv_lim y).abs (Eventually.of_forall fun k ↦ hvk_bd (τ k) y)
  let u : X →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨u0, hu_lip.continuous⟩ (2 * (M : ℝ))
    fun x y ↦ by
      change |u0 x - u0 y| ≤ 2 * (M : ℝ)
      rw [abs_sub_le_iff]
      have hx := abs_le.mp (hu_bd x)
      have hy := abs_le.mp (hu_bd y)
      constructor <;> linarith
  let v : Y →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨v0, hv_lip.continuous⟩ (4 * (M : ℝ))
    fun x y ↦ by
      change |v0 x - v0 y| ≤ 4 * (M : ℝ)
      rw [abs_sub_le_iff]
      have hx := abs_le.mp (hv_bd x)
      have hy := abs_le.mp (hv_bd y)
      constructor <;> linarith
  have huv_feas (x : X) (y : Y) : u x + v y ≤ c (x, y) := by
    refine le_of_tendsto ((hu_lim x).add (hv_lim y)) (Eventually.of_forall fun k ↦ ?_)
    exact hfeasible_k (τ k) x y
  have hu_tend : Tendsto (fun k ↦ ∫ x, uk_star (τ k) x ∂μ) atTop (𝓝 (∫ x, u x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ (M : ℝ))
      (fun k ↦ (huk_lip (τ k)).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact huk_bd (τ k) x)
      (ae_of_all _ hu_lim)
  have hv_tend : Tendsto (fun k ↦ ∫ y, vk_star (τ k) y ∂ν) atTop (𝓝 (∫ y, v y ∂ν)) :=
    tendsto_integral_of_dominated_convergence (fun _ ↦ 2 * (M : ℝ))
      (fun k ↦ (hvk_lip (τ k)).continuous.aestronglyMeasurable) (integrable_const _)
      (fun k ↦ ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hvk_bd (τ k) y)
      (ae_of_all _ hv_lim)
  have hr_tend : Tendsto (fun k ↦ primal.toReal -
      4 * (max (L : ℝ) (M : ℝ) + max (L : ℝ) (4 * (M : ℝ))) * r (τ k))
      atTop (𝓝 primal.toReal) := by
    have hinv : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hr0 : Tendsto (fun k ↦ r (τ k)) atTop (𝓝 0) := hinv.comp hτ_mono.tendsto_atTop
    simpa using tendsto_const_nhds.sub (tendsto_const_nhds.mul hr0)
  have hge_real : primal.toReal ≤ ∫ x, u x ∂μ + ∫ y, v y ∂ν :=
    le_of_tendsto_of_tendsto hr_tend (hu_tend.add hv_tend)
      (Eventually.of_forall fun k ↦ hgap (τ k))
  have hge : primal ≤ ENNReal.ofReal (∫ x, u x ∂μ + ∫ y, v y ∂ν) := by
    have := ENNReal.ofReal_le_ofReal hge_real
    rwa [ENNReal.ofReal_toReal hprimal_fin.ne] at this
  have hle : ENNReal.ofReal (∫ x, u x ∂μ + ∫ y, v y ∂ν) ≤ primal := by
    refine le_iInf₂ fun π hπ ↦ ?_
    let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let u_fst : X × Y →ᵇ ℝ := u.compContinuous ⟨Prod.fst, continuous_fst⟩
    let v_snd : X × Y →ᵇ ℝ := v.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hu_π : Integrable (fun z : X × Y ↦ u z.1) π := u_fst.integrable π
    have hv_π : Integrable (fun z : X × Y ↦ v z.2) π := v_snd.integrable π
    have hint_eq : ∫ x, u x ∂μ + ∫ y, v y ∂ν = ∫ z : X × Y, (u z.1 + v z.2) ∂π := by
      have hm1 : ∫ x, u x ∂μ = ∫ z : X × Y, u z.1 ∂π := by
        rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable
          (hπ.map_fst ▸ (u.integrable μ).aestronglyMeasurable)]
      have hm2 : ∫ y, v y ∂ν = ∫ z : X × Y, v z.2 ∂π := by
        rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable
          (hπ.map_snd ▸ (v.integrable ν).aestronglyMeasurable)]
      rw [hm1, hm2, ← integral_add hu_π hv_π]
    rw [hint_eq]
    exact ofReal_integral_le_lintegral_of_le (hu_π.add hv_π)
      fun z ↦ ENNReal.ofReal_le_ofReal (huv_feas z.1 z.2)
  exact ⟨u, v, huv_feas, le_antisymm hge hle⟩

end BoundedLipschitzKantorovich

section PolishLSCKantorovich

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

private noncomputable def lscInfConv (c : X × Y → ℝ≥0∞) (m : ℕ) (z : X × Y) : ℝ :=
  sInf (Set.range fun p : X × Y ↦
    (min (c p) (m : ℝ≥0∞)).toReal + (m : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_bddBelow
    (c : X × Y → ℝ≥0∞) (m : ℕ) (z : X × Y) :
    BddBelow (Set.range fun p : X × Y ↦
      (min (c p) (m : ℝ≥0∞)).toReal + (m : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1)) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨p, rfl⟩
  exact add_nonneg ENNReal.toReal_nonneg
    (mul_nonneg (Nat.cast_nonneg m) (add_nonneg (le_min dist_nonneg zero_le_one)
      (le_min dist_nonneg zero_le_one)))

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_bounds (c : X × Y → ℝ≥0∞) (m : ℕ) (z : X × Y) :
    0 ≤ lscInfConv c m z ∧ lscInfConv c m z ≤ (m : ℝ) := by
  have : Nonempty (X × Y) := ⟨z⟩
  refine ⟨le_csInf (Set.range_nonempty _) ?_, ?_⟩
  · rintro _ ⟨p, rfl⟩
    exact add_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Nat.cast_nonneg m) (add_nonneg (le_min dist_nonneg zero_le_one)
        (le_min dist_nonneg zero_le_one)))
  · have hle := csInf_le (lscInfConv_bddBelow c m z) ⟨z, rfl⟩
    simp only [dist_self, zero_le_one, inf_of_le_left, add_zero, mul_zero] at hle
    have hm : (min (c z) (m : ℝ≥0∞)).toReal ≤ (m : ℝ) := by
      have := ENNReal.toReal_mono (ENNReal.natCast_ne_top m) (min_le_right (c z) (m : ℝ≥0∞))
      simpa using this
    exact hle.trans hm

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_le_cost (c : X × Y → ℝ≥0∞) (m : ℕ) (z : X × Y) :
    ENNReal.ofReal (lscInfConv c m z) ≤ c z := by
  have : Nonempty (X × Y) := ⟨z⟩
  have hle := csInf_le (lscInfConv_bddBelow c m z) ⟨z, rfl⟩
  simp only [dist_self, zero_le_one, inf_of_le_left, add_zero, mul_zero] at hle
  calc ENNReal.ofReal (lscInfConv c m z)
      ≤ ENNReal.ofReal ((min (c z) (m : ℝ≥0∞)).toReal) := ENNReal.ofReal_le_ofReal hle
    _ = min (c z) (m : ℝ≥0∞) :=
        ENNReal.ofReal_toReal
          ((min_le_right (c z) (m : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top m)).ne
    _ ≤ c z := min_le_left _ _

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_mono (c : X × Y → ℝ≥0∞) {m n : ℕ} (hmn : m ≤ n) (z : X × Y) :
    lscInfConv c m z ≤ lscInfConv c n z := by
  have : Nonempty (X × Y) := ⟨z⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨p, rfl⟩
  refine (csInf_le (lscInfConv_bddBelow c m z) ⟨p, rfl⟩).trans ?_
  have hfin : min (c p) (n : ℝ≥0∞) ≠ ∞ :=
    ((min_le_right (c p) (n : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top n)).ne
  have h1 : (min (c p) (m : ℝ≥0∞)).toReal ≤ (min (c p) (n : ℝ≥0∞)).toReal :=
    ENNReal.toReal_mono hfin (min_le_min_left _ (Nat.cast_le.mpr hmn))
  have h2 : (m : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1) ≤
      (n : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1) :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hmn)
      (add_nonneg (le_min dist_nonneg zero_le_one) (le_min dist_nonneg zero_le_one))
  exact add_le_add h1 h2

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_lipschitz (c : X × Y → ℝ≥0∞) (m : ℕ)
    (x x' : X) (y y' : Y) :
    |lscInfConv c m (x, y) - lscInfConv c m (x', y')| ≤
      (m : ℝ) * (dist x x' + dist y y') := by
  have : Nonempty (X × Y) := ⟨(x, y)⟩
  rw [abs_sub_le_iff]
  have h1 (a a' : X) (b b' : Y) :
      lscInfConv c m (a, b) - lscInfConv c m (a', b') ≤ (m : ℝ) * (dist a a' + dist b b') := by
    suffices h :
        lscInfConv c m (a, b) - (m : ℝ) * (dist a a' + dist b b') ≤ lscInfConv c m (a', b') by
      linarith
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    have hle := csInf_le (lscInfConv_bddBelow c m (a, b)) ⟨p, rfl⟩
    change lscInfConv c m (a, b) ≤ (min (c p) (m : ℝ≥0∞)).toReal +
      (m : ℝ) * (min (dist a p.1) 1 + min (dist b p.2) 1) at hle
    have hm1 : min (dist a p.1) 1 - min (dist a' p.1) 1 ≤ dist a a' := by
      rcases le_total (dist a' p.1) 1 with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (dist a p.1) 1, dist_triangle a a' p.1]
      · rw [min_eq_right h]
        linarith [min_le_right (dist a p.1) 1, dist_nonneg (x := a) (y := a')]
    have hm2 : min (dist b p.2) 1 - min (dist b' p.2) 1 ≤ dist b b' := by
      rcases le_total (dist b' p.2) 1 with h | h
      · rw [min_eq_left h]
        linarith [min_le_left (dist b p.2) 1, dist_triangle b b' p.2]
      · rw [min_eq_right h]
        linarith [min_le_right (dist b p.2) 1, dist_nonneg (x := b) (y := b')]
    have hmul : (m : ℝ) * (min (dist a p.1) 1 + min (dist b p.2) 1) -
        (m : ℝ) * (min (dist a' p.1) 1 + min (dist b' p.2) 1) ≤
        (m : ℝ) * (dist a a' + dist b b') := by
      calc (m : ℝ) * (min (dist a p.1) 1 + min (dist b p.2) 1) -
            (m : ℝ) * (min (dist a' p.1) 1 + min (dist b' p.2) 1)
          = (m : ℝ) * ((min (dist a p.1) 1 - min (dist a' p.1) 1) +
              (min (dist b p.2) 1 - min (dist b' p.2) 1)) := by ring
        _ ≤ (m : ℝ) * (dist a a' + dist b b') :=
            mul_le_mul_of_nonneg_left (add_le_add hm1 hm2) (Nat.cast_nonneg m)
    linarith
  exact ⟨h1 x x' y y', by simpa [dist_comm x' x, dist_comm y' y] using h1 x' x y' y⟩

omit [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y] in
private theorem lscInfConv_iSup {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) (z : X × Y) :
    (⨆ m : ℕ, ENNReal.ofReal (lscInfConv c m z)) = c z := by
  have : Nonempty (X × Y) := ⟨z⟩
  refine le_antisymm (iSup_le fun m ↦ lscInfConv_le_cost c m z) ?_
  refine le_of_forall_lt fun t ht ↦ ?_
  obtain ⟨s, hts, hsc⟩ := exists_between ht
  have hs_pos : 0 < s := (zero_le : 0 ≤ t).trans_lt hts
  have hs_ne_top : s ≠ ⊤ := hsc.ne_top
  let r : ℝ := s.toReal
  have hr_pos : 0 < r := ENNReal.toReal_pos hs_pos.ne' hs_ne_top
  have hopen : IsOpen (c ⁻¹' Set.Ioi s) := hc.isOpen_preimage s
  have hz_mem : z ∈ c ⁻¹' Set.Ioi s := hsc
  rw [Metric.isOpen_iff] at hopen
  obtain ⟨ε, hε, hball⟩ := hopen z hz_mem
  let δ : ℝ := min ε 1
  have hδ_pos : 0 < δ := lt_min hε zero_lt_one
  have hδ_le_one : δ ≤ 1 := min_le_right ε 1
  let m : ℕ := Nat.ceil (r / δ) + Nat.ceil r + 1
  have hm_r : r ≤ (m : ℝ) := by
    have h1 : r ≤ (Nat.ceil r : ℝ) := Nat.le_ceil r
    have h2 : (Nat.ceil r : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    exact h1.trans h2
  have hm_δ : r ≤ (m : ℝ) * δ := by
    have h1 : r / δ ≤ (Nat.ceil (r / δ) : ℝ) := Nat.le_ceil (r / δ)
    have h2 : (Nat.ceil (r / δ) : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr (by omega)
    exact (div_le_iff₀ hδ_pos).mp (h1.trans h2)
  have hlow : r ≤ lscInfConv c m z := by
    refine le_csInf (Set.range_nonempty _) ?_
    rintro _ ⟨p, rfl⟩
    by_cases hp : dist z p < δ
    · have hp_mem : p ∈ Metric.ball z ε := Metric.mem_ball_comm.mpr (hp.trans_le (min_le_left _ _))
      have hcp : s < c p := hball hp_mem
      have hs_le_min : s ≤ min (c p) (m : ℝ≥0∞) := by
        refine le_min hcp.le ?_
        calc s = ENNReal.ofReal r := (ENNReal.ofReal_toReal hs_ne_top).symm
          _ ≤ ENNReal.ofReal (m : ℝ) := ENNReal.ofReal_le_ofReal hm_r
          _ = (m : ℝ≥0∞) := ENNReal.ofReal_natCast m
      have hterm1 : r ≤ (min (c p) (m : ℝ≥0∞)).toReal := by
        have := ENNReal.toReal_mono
          ((min_le_right (c p) (m : ℝ≥0∞)).trans_lt (ENNReal.natCast_lt_top m)).ne hs_le_min
        simpa [r] using this
      have hterm2 : 0 ≤ (m : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1) :=
        mul_nonneg (Nat.cast_nonneg m) (add_nonneg (le_min dist_nonneg zero_le_one)
          (le_min dist_nonneg zero_le_one))
      linarith
    · have hδ_le : δ ≤ max (dist z.1 p.1) (dist z.2 p.2) := by
        simpa [Prod.dist_eq] using le_of_not_gt hp
      have hmin_ge : δ ≤ min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1 := by
        rcases le_max_iff.mp hδ_le with hx | hy
        · have h1 : δ ≤ min (dist z.1 p.1) 1 := le_min hx hδ_le_one
          linarith [le_min (dist_nonneg (x := z.2) (y := p.2)) zero_le_one]
        · have h2 : δ ≤ min (dist z.2 p.2) 1 := le_min hy hδ_le_one
          linarith [le_min (dist_nonneg (x := z.1) (y := p.1)) zero_le_one]
      have hmul : r ≤ (m : ℝ) * (min (dist z.1 p.1) 1 + min (dist z.2 p.2) 1) :=
        hm_δ.trans (mul_le_mul_of_nonneg_left hmin_ge (Nat.cast_nonneg m))
      linarith [ENNReal.toReal_nonneg (a := min (c p) (m : ℝ≥0∞))]
  have hs_le : s ≤ ENNReal.ofReal (lscInfConv c m z) := by
    calc s = ENNReal.ofReal r := (ENNReal.ofReal_toReal hs_ne_top).symm
      _ ≤ ENNReal.ofReal (lscInfConv c m z) := ENNReal.ofReal_le_ofReal hlow
  exact hts.trans_le (hs_le.trans (le_iSup (fun k ↦ ENNReal.ofReal (lscInfConv c k z)) m))

/-- **General Polish Kantorovich strong duality (`23.04`).** On any complete second-countable
Borel metric spaces `X, Y` (Polish spaces), for arbitrary Borel probabilities `μ, ν` and any
nonnegative lower-semicontinuous cost `c : X × Y → ℝ≥0∞`, the infimum coupling transport cost
equals the supremum over bounded continuous dual pairs `(u, v) ∈ C_b(X) × C_b(Y)` satisfying
`u(x) + v(y) ≤ c(x, y)` (`[villani2009]`, Theorem 5.10). This differs from `[villani2009]` by
approximating `c` monotonically via Moreau–Yosida inf-convolution and taking a compact cluster
point of bounded Lipschitz optimal plans. -/
@[main_result,
  cite villani2009 "Theorem 5.10 (General Polish Kantorovich duality)" (relation := adapted)]
theorem kantorovich_strong_duality_lsc
    [CompleteSpace X] [SecondCountableTopology X]
    [CompleteSpace Y] [SecondCountableTopology Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {c : X × Y → ℝ≥0∞} (hc : LowerSemicontinuous c) :
    (⨅ (π : Measure (X × Y)) (_ : ProbabilityTheory.IsCoupling π μ ν), ∫⁻ z, c z ∂π) =
      ⨆ (p : {p : (X →ᵇ ℝ) × (Y →ᵇ ℝ) // ∀ x y, ENNReal.ofReal (p.1 x + p.2 y) ≤ c (x, y)}),
        ENNReal.ofReal (∫ x, p.1.1 x ∂μ + ∫ y, p.1.2 y ∂ν) := by
  let primal : ℝ≥0∞ :=
    ⨅ (π : Measure (X × Y)) (_ : ProbabilityTheory.IsCoupling π μ ν), ∫⁻ z, c z ∂π
  let dual : ℝ≥0∞ :=
    ⨆ (p : {p : (X →ᵇ ℝ) × (Y →ᵇ ℝ) // ∀ x y, ENNReal.ofReal (p.1 x + p.2 y) ≤ c (x, y)}),
      ENNReal.ofReal (∫ x, p.1.1 x ∂μ + ∫ y, p.1.2 y ∂ν)
  have hweak : dual ≤ primal := by
    refine iSup_le fun p ↦ le_iInf₂ fun π hπ ↦ ?_
    let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    let u_fst : X × Y →ᵇ ℝ := p.1.1.compContinuous ⟨Prod.fst, continuous_fst⟩
    let v_snd : X × Y →ᵇ ℝ := p.1.2.compContinuous ⟨Prod.snd, continuous_snd⟩
    have hu_π : Integrable (fun z : X × Y ↦ p.1.1 z.1) π := u_fst.integrable π
    have hv_π : Integrable (fun z : X × Y ↦ p.1.2 z.2) π := v_snd.integrable π
    have hint_eq : ∫ x, p.1.1 x ∂μ + ∫ y, p.1.2 y ∂ν = ∫ z : X × Y, (p.1.1 z.1 + p.1.2 z.2) ∂π := by
      have hm1 : ∫ x, p.1.1 x ∂μ = ∫ z : X × Y, p.1.1 z.1 ∂π := by
        rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable
          (hπ.map_fst ▸ (p.1.1.integrable μ).aestronglyMeasurable)]
      have hm2 : ∫ y, p.1.2 y ∂ν = ∫ z : X × Y, p.1.2 z.2 ∂π := by
        rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable
          (hπ.map_snd ▸ (p.1.2.integrable ν).aestronglyMeasurable)]
      rw [hm1, hm2, ← integral_add hu_π hv_π]
    rw [hint_eq]
    exact ofReal_integral_le_lintegral_of_le (hu_π.add hv_π) fun z ↦ p.2 z.1 z.2
  suffices hstrong : primal ≤ dual from le_antisymm hstrong hweak
  by_cases htop : dual = ⊤
  · rw [htop]; exact le_top
  let I (m : ℕ) : ℝ≥0∞ :=
    ⨅ (π : Measure (X × Y)) (_ : ProbabilityTheory.IsCoupling π μ ν),
      ∫⁻ z, ENNReal.ofReal (lscInfConv c m z) ∂π
  have hI_le_dual (m : ℕ) : I m ≤ dual := by
    obtain ⟨u, v, huv, heq⟩ := exists_optimal_bounded_lipschitz_potentials μ ν (L := m) (M := m)
      (fun z ↦ lscInfConv_bounds c m z) (fun x x' y y' ↦ lscInfConv_lipschitz c m x x' y y')
    dsimp [I]
    rw [heq]
    have hfeas : ∀ x y, ENNReal.ofReal (u x + v y) ≤ c (x, y) := fun x y ↦
      (ENNReal.ofReal_le_ofReal (huv x y)).trans (lscInfConv_le_cost c m (x, y))
    exact le_iSup (fun p : {p : (X →ᵇ ℝ) × (Y →ᵇ ℝ) //
        ∀ x y, ENNReal.ofReal (p.1 x + p.2 y) ≤ c (x, y)} ↦
      ENNReal.ofReal (∫ x, p.1.1 x ∂μ + ∫ y, p.1.2 y ∂ν)) ⟨(u, v), hfeas⟩
  have hcont (m : ℕ) : Continuous (lscInfConv c m) := by
    rw [Metric.continuous_iff]
    intro z ε hε
    refine ⟨ε / (2 * ((m : ℝ) + 1)), by positivity, fun p hp ↦ ?_⟩
    rw [Prod.dist_eq] at hp
    have hp1 : dist z.1 p.1 < ε / (2 * ((m : ℝ) + 1)) :=
      (le_max_left _ _).trans_lt (by simpa [dist_comm] using hp)
    have hp2 : dist z.2 p.2 < ε / (2 * ((m : ℝ) + 1)) :=
      (le_max_right _ _).trans_lt (by simpa [dist_comm] using hp)
    have hlip := lscInfConv_lipschitz c m p.1 z.1 p.2 z.2
    rw [Real.dist_eq]
    have hratio : (m : ℝ) / ((m : ℝ) + 1) < 1 :=
      (div_lt_one (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mpr (lt_add_one _)
    have hm1 : (m : ℝ) + 1 ≠ 0 := by positivity
    calc |lscInfConv c m p - lscInfConv c m z|
        ≤ (m : ℝ) * (dist p.1 z.1 + dist p.2 z.2) := hlip
      _ = (m : ℝ) * (dist z.1 p.1 + dist z.2 p.2) := by rw [dist_comm p.1 z.1, dist_comm p.2 z.2]
      _ ≤ (m : ℝ) * (ε / (2 * ((m : ℝ) + 1)) + ε / (2 * ((m : ℝ) + 1))) :=
          mul_le_mul_of_nonneg_left (add_le_add hp1.le hp2.le) (Nat.cast_nonneg m)
      _ = ((m : ℝ) / ((m : ℝ) + 1)) * ε := by field_simp [hm1]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right hratio hε
      _ = ε := one_mul _
  have hplan (m : ℕ) : ∃ π : ProbabilityMeasure (X × Y),
      π ∈ ProbabilityTheory.probabilityCouplings μ.toProbabilityMeasure ν.toProbabilityMeasure ∧
      (∫⁻ z, ENNReal.ofReal (lscInfConv c m z) ∂(π : Measure (X × Y))) = I m := by
    have hC : LowerSemicontinuous (fun z : X × Y ↦ ENNReal.ofReal (lscInfConv c m z)) :=
      (ENNReal.continuous_ofReal.comp (hcont m)).lowerSemicontinuous
    obtain ⟨π, hπ, hmin⟩ := ProbabilityTheory.exists_isCoupling_minimal_cost
      μ.toProbabilityMeasure ν.toProbabilityMeasure hC
    let : IsProbabilityMeasure π := hπ.isProbabilityMeasure
    refine ⟨π.toProbabilityMeasure, ?_, ?_⟩
    · exact ProbabilityTheory.IsCoupling.mk hπ.map_fst hπ.map_snd
    · refine le_antisymm (le_iInf₂ fun ρ hρ ↦ hmin ρ hρ) (iInf₂_le π hπ)
  choose π_seq hπ_mem hπ_min using hplan
  have hK : IsCompact
      (ProbabilityTheory.probabilityCouplings μ.toProbabilityMeasure ν.toProbabilityMeasure) :=
    ProbabilityTheory.isCompact_probabilityCouplings μ.toProbabilityMeasure ν.toProbabilityMeasure
  have hle_pr : Filter.map π_seq (atTop : Filter ℕ) ≤
      𝓟 (ProbabilityTheory.probabilityCouplings μ.toProbabilityMeasure ν.toProbabilityMeasure) :=
    tendsto_principal.mpr (Eventually.of_forall hπ_mem)
  obtain ⟨π_star, hπ_star_mem, hclust⟩ := hK.exists_clusterPt hle_pr
  have hπ_star_coupling : ProbabilityTheory.IsCoupling (π_star : Measure (X × Y)) μ ν :=
    hπ_star_mem
  have hbound_k (k : ℕ) :
      (∫⁻ z, ENNReal.ofReal (lscInfConv c k z) ∂(π_star : Measure (X × Y))) ≤ dual := by
    let gk : X × Y →ᵇ ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨lscInfConv c k, hcont k⟩ (k : ℝ) fun z z' ↦ by
        change |lscInfConv c k z - lscInfConv c k z'| ≤ (k : ℝ)
        rw [abs_sub_le_iff]
        have hz := lscInfConv_bounds c k z
        have hz' := lscInfConv_bounds c k z'
        constructor <;> linarith
    let F : Set (ProbabilityMeasure (X × Y)) :=
      {ρ | ∫ z, gk z ∂(ρ : Measure (X × Y)) ≤ dual.toReal}
    have hF_closed : IsClosed F :=
      isClosed_Iic.preimage (ProbabilityMeasure.continuous_integral_boundedContinuousFunction gk)
    have hF_ev : ∀ᶠ m in atTop, π_seq m ∈ F := by
      refine eventually_atTop.mpr ⟨k, fun m hm ↦ ?_⟩
      change ∫ z, gk z ∂(π_seq m : Measure (X × Y)) ≤ dual.toReal
      have hm_le : (∫⁻ z, ENNReal.ofReal (lscInfConv c k z) ∂(π_seq m : Measure (X × Y))) ≤
          dual := by
        calc ∫⁻ z, ENNReal.ofReal (lscInfConv c k z) ∂(π_seq m : Measure (X × Y))
            ≤ ∫⁻ z, ENNReal.ofReal (lscInfConv c m z) ∂(π_seq m : Measure (X × Y)) :=
              lintegral_mono fun z ↦ ENNReal.ofReal_le_ofReal (lscInfConv_mono c hm z)
          _ = I m := hπ_min m
          _ ≤ dual := hI_le_dual m
      have hlin : ∫⁻ z, ENNReal.ofReal (gk z) ∂(π_seq m : Measure (X × Y)) =
          ENNReal.ofReal (∫ z, gk z ∂(π_seq m : Measure (X × Y))) :=
        (ofReal_integral_eq_lintegral_ofReal (gk.integrable _)
          (ae_of_all _ fun z ↦ (lscInfConv_bounds c k z).1)).symm
      rw [show (fun z ↦ ENNReal.ofReal (lscInfConv c k z)) = fun z ↦ ENNReal.ofReal (gk z) from rfl,
        hlin] at hm_le
      have hto := ENNReal.toReal_mono htop hm_le
      change (ENNReal.ofReal (∫ z, gk z ∂(π_seq m : Measure (X × Y)))).toReal ≤ dual.toReal at hto
      rwa [ENNReal.toReal_ofReal
        (integral_nonneg fun z ↦ show 0 ≤ gk z from (lscInfConv_bounds c k z).1)] at hto
    have hmem : π_star ∈ F := hF_closed.mem_of_mapClusterPt hclust hF_ev
    have hlin_star : ∫⁻ z, ENNReal.ofReal (lscInfConv c k z) ∂(π_star : Measure (X × Y)) =
        ENNReal.ofReal (∫ z, gk z ∂(π_star : Measure (X × Y))) :=
      (ofReal_integral_eq_lintegral_ofReal (gk.integrable _)
        (ae_of_all _ fun z ↦ (lscInfConv_bounds c k z).1)).symm
    rw [hlin_star]
    calc ENNReal.ofReal (∫ z, gk z ∂(π_star : Measure (X × Y)))
        ≤ ENNReal.ofReal dual.toReal := ENNReal.ofReal_le_ofReal hmem
      _ = dual := ENNReal.ofReal_toReal htop
  have hc_sup : ∫⁻ z, c z ∂(π_star : Measure (X × Y)) ≤ dual := by
    have hmono : Monotone (fun k z ↦ ENNReal.ofReal (lscInfConv c k z)) :=
      fun _ _ hmn z ↦ ENNReal.ofReal_le_ofReal (lscInfConv_mono c hmn z)
    have hmeas (k : ℕ) : Measurable (fun z ↦ ENNReal.ofReal (lscInfConv c k z)) :=
      ENNReal.continuous_ofReal.measurable.comp (hcont k).measurable
    have hsup_eq : c = fun z ↦ ⨆ k : ℕ, ENNReal.ofReal (lscInfConv c k z) := by
      funext z
      exact (lscInfConv_iSup hc z).symm
    conv_lhs => rw [hsup_eq]
    rw [lintegral_iSup hmeas hmono]
    exact iSup_le hbound_k
  exact (iInf₂_le (π_star : Measure (X × Y)) hπ_star_coupling).trans hc_sup

end PolishLSCKantorovich

end OptimizationDynamics
