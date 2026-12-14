/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.TransportDamping.Floor
public import OptimizationDynamics.PDE.Viscosity.Strip
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import OptimizationDynamics.PDE.Viscosity.Comparison

/-!
# Comparison for the slope-floor transport–damping equation

Comparison holds on any compact spatial interval with positive damping
on the tested part. The damping may vanish at the right boundary.
-/

public section

namespace OptimizationDynamics.TransportDamping

open Set Filter Topology

open PDE.Viscosity

variable {A B μ : ℝ → ℝ} {a b T ℓ : ℝ}

private theorem exists_abs_bound {E : Type*} [TopologicalSpace E] {S : Set E}
    (hS : IsCompact S) {f : E → ℝ} (hf : ContinuousOn f S) :
    ∃ R ≥ 0, ∀ x ∈ S, |f x| ≤ R := by
  obtain ⟨R, hR⟩ := (hS.image_of_continuousOn hf.abs).bddAbove
  exact ⟨max R 0, le_max_right _ _, fun x hx ↦ (hR (mem_image_of_mem _ hx)).trans (le_max_left _ _)⟩

private theorem floorHamiltonian_hasLocalSpatialModulus
    (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hμ : ContinuousOn μ (Icc a b)) (hpos : ∀ x ∈ Ico a b, 0 < B x)
    (hℓ : 0 < ℓ) {R : ℝ} (hR : 0 ≤ R) :
    HasLocalSpatialModulus (floorHamiltonian ℓ A B μ) (Ico a b) (fun z ↦ |z| ≤ R) := by
  obtain ⟨M, hM, hμb⟩ := exists_abs_bound isCompact_Icc hμ
  intro x hx ε hε
  have hx' : x ∈ Icc a b := ⟨hx.1, hx.2.le⟩
  let m := B x / 2
  have hm : 0 < m := half_pos (hpos x hx)
  let d := min m (ε * (ℓ * m) / (6 * (R + M + 1)))
  have hd : 0 < d := lt_min hm (by dsimp [m]; positivity)
  have he : 0 < ε * ℓ / 6 := by positivity
  obtain ⟨rA, hrA, hAl⟩ := Metric.continuousWithinAt_iff.mp (hA x hx') (ε / 6) (by positivity)
  obtain ⟨rB, hrB, hBl⟩ := Metric.continuousWithinAt_iff.mp (hB x hx') d hd
  obtain ⟨rμ, hrμ, hμl⟩ := Metric.continuousWithinAt_iff.mp (hμ x hx') (ε * ℓ / 6) he
  refine ⟨min rA (min rB rμ), lt_min hrA (lt_min hrB hrμ), ?_⟩
  intro c y hc hy hcx hyx z p hz
  have hcb : c ∈ Icc a b := ⟨hc.1, hc.2.le⟩
  have hyb : y ∈ Icc a b := ⟨hy.1, hy.2.le⟩
  have hboundA : |A c - A y| ≤ ε / 3 := by
    have hcA := hAl hcb (lt_of_lt_of_le hcx (min_le_left _ _))
    have hyA := hAl hyb (lt_of_lt_of_le hyx (min_le_left _ _))
    simp only [Real.dist_eq] at hcA hyA
    linarith [abs_sub_le (A c) (A x) (A y), abs_sub_comm (A x) (A y)]
  have hcB := hBl hcb (lt_of_lt_of_le hcx ((min_le_right _ _).trans (min_le_left _ _)))
  have hyB := hBl hyb (lt_of_lt_of_le hyx ((min_le_right _ _).trans (min_le_left _ _)))
  simp only [Real.dist_eq] at hcB hyB
  have lowerBound {w : ℝ} (hw : |w - B x| < d) : m ≤ w := by
    have hwm := hw.trans_le (min_le_left _ _)
    have := (abs_lt.mp hwm).1
    dsimp [m] at *
    linarith
  have hboundB : |B c - B y| / (ℓ * m) ≤ ε / (3 * (R + M + 1)) := by
    apply (div_le_iff₀ (mul_pos hℓ hm)).2
    have hc' := hcB.trans_le (min_le_right _ _)
    have hy' := hyB.trans_le (min_le_right _ _)
    have hab := abs_sub_le (B c) (B x) (B y)
    rw [abs_sub_comm (B x) (B y)] at hab
    convert hab.trans (add_le_add hc'.le hy'.le) using 1
    have hRm : R + M + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hboundμ : |μ c - μ y| / ℓ ≤ ε / 3 := by
    apply (div_le_iff₀ hℓ).2
    have hcμ := hμl hcb (lt_of_lt_of_le hcx ((min_le_right _ _).trans (min_le_right _ _)))
    have hyμ := hμl hyb (lt_of_lt_of_le hyx ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [Real.dist_eq] at hcμ hyμ
    linarith [abs_sub_le (μ c) (μ x) (μ y), abs_sub_comm (μ x) (μ y)]
  have hboundB' : (R + M) * (|B c - B y| / (ℓ * m)) ≤ ε / 3 := by
    calc
      _ ≤ (R + M + 1) * (|B c - B y| / (ℓ * m)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ (R + M + 1) * (ε / (3 * (R + M + 1))) :=
        mul_le_mul_of_nonneg_left hboundB (by positivity)
      _ = ε / 3 := by
        have hRm : R + M + 1 ≠ 0 := by positivity
        field_simp
  have h := floorHamiltonian_sub_le (A := A) (p := p) hℓ hm
    (lowerBound hcB) (lowerBound hyB) hz (hμb c hcb)
  linarith

/-- Comparison of continuous sub- and supersolutions for the floor-clamped equation, with order
imposed at initial time and at the right boundary of the strip. -/
theorem floor_comparison (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hμ : ContinuousOn μ (Icc a b)) (hpos : ∀ x ∈ Ico a b, 0 < B x) (hℓ : 0 < ℓ)
    {u v : ℝ → ℝ → ℝ}
    (hu : ContinuousOn (fun q : ℝ × ℝ ↦ u q.1 q.2) (strip T a b))
    (hv : ContinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (strip T a b))
    (hsub : IsStripSubsolution (floorHamiltonian ℓ A B μ) T a b u)
    (hsuper : IsStripSupersolution (floorHamiltonian ℓ A B μ) T a b v)
    (hinit : ∀ x ∈ Icc a b, u 0 x ≤ v 0 x)
    (hright : ∀ t ∈ Icc 0 T, u t b ≤ v t b) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ Icc a b, u t x ≤ v t x := by
  have hC := isCompact_strip T a b
  obtain ⟨Ru, hRu, hub⟩ := exists_abs_bound hC hu
  obtain ⟨Rv, _, hvb⟩ := exists_abs_bound hC hv
  let R := max Ru Rv
  have hR : 0 ≤ R := hRu.trans (le_max_left _ _)
  have hopen : TestDomainIsRelativelyOpen (strip T a b) (Ioc 0 T) (Ico a b) := by
    intro q hq htest
    have ho : IsOpen (Ioi (0 : ℝ) ×ˢ Iio b) := isOpen_Ioi.prod isOpen_Iio
    filter_upwards [nhdsWithin_le_nhds (ho.mem_nhds ⟨htest.1.1, htest.2.2⟩),
      self_mem_nhdsWithin] with z hz hzQ
    exact ⟨⟨hz.1, hzQ.1.2⟩, ⟨hzQ.2.1, hz.2⟩⟩
  have h := comparison_of_bounded_range (floorHamiltonian ℓ A B μ) T R hC hopen
      (fun q hq ↦ hq.1) (fun t ht ↦ ht.1.le)
      (fun q hq ↦ ⟨⟨hq.1.1.le, hq.1.2⟩, ⟨hq.2.1, hq.2.2.le⟩⟩) hR
      (fun c hc z z' p _ _ hle ↦ floorHamiltonian_mono hℓ (hpos c hc).le hle)
      (floorHamiltonian_hasLocalSpatialModulus hA hB hμ hpos hℓ hR) u v
      hu.upperSemicontinuousOn hv.lowerSemicontinuousOn
      (fun q hq ↦ (hub q hq).trans (le_max_left _ _))
      (fun q hq ↦ (hvb q hq).trans (le_max_right _ _)) hsub hsuper ?_
  · exact fun t ht c hc ↦ h (t, c) ⟨ht, hc⟩
  · rintro ⟨t, c⟩ ⟨ht, hc⟩ htest
    rcases eq_or_lt_of_le ht.1 with h0 | h0
    · exact h0 ▸ hinit c hc
    rcases eq_or_lt_of_le hc.2 with hb | hb
    · exact hb.symm ▸ hright t ht
    · exact False.elim (htest ⟨⟨h0, ht.2⟩, ⟨hc.1, hb⟩⟩)

end OptimizationDynamics.TransportDamping
