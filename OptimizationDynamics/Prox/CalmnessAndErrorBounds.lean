/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.RobinsonUrsescu
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Convex.LinearProgramming

/-!
# Metric regularity, Aubin property, calmness, and Hoffman error bounds (`2.16`)

This module formalizes set-valued metric regularity, Lipschitz-like (Aubin) continuity, metric
subregularity, calmness, and global polyhedral error bounds:

* **`setInv`**: graph-inverse multifunction `y ↦ {x | y ∈ F x}`.
* **`hasMetricRegularityAt_iff_hasAubinPropertyAt_inv`**: exact equivalence between metric
  regularity of `F` at `(x₀, y₀)` with modulus `κ > 0` and the Aubin (pseudo-Lipschitz)
  property of `setInv F` at `(y₀, x₀)` with the same modulus `κ` (`[aubin1984]`).
* **`hasMetricSubregularityAt_iff_isCalmAt_inv`**: exact equivalence between metric subregularity
  of `F` at `(x₀, y₀)` with modulus `κ > 0` and calmness of `setInv F` at `(y₀, x₀)` with the
  same modulus `κ` (`[aubin1984]`).
* **`hoffman_linear_inequality_error_bound`**: Hoffman's global error bound `[hoffman1952]` for any
  finite system of continuous linear inequalities `a i x ≤ b i` on an arbitrary real normed space
  `E` (no finite-dimensionality or completeness hypothesis required).
* **Bridges to `2.01`**: `robinson_generalized_equation_hasMetricRegularityAt` and
  `robinson_generalized_equation_hasAubinPropertyAt_inv` derive local metric regularity and the
  Aubin property of perturbed nonlinear generalized equations from
  `robinson_generalized_equation_stability`.
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexAnalysis

section MetricRegularityCalmness

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]

/-- Set-valued inverse `F⁻¹(y) := {x | y ∈ F x}` of a multifunction `F : X → Set Y`. -/
def setInv (F : X → Set Y) (y : Y) : Set X := {x : X | y ∈ F x}

/-- Metric regularity of `F : X → Set Y` at `(x₀, y₀)` with modulus `κ`: near `(x₀, y₀)`,
the inverse image `(setInv F y)` is nonempty whenever `F x` is nonempty, and
`infDist x (setInv F y) ≤ κ * dist y y'` for every `y' ∈ F x`. -/
def HasMetricRegularityAt (F : X → Set Y) (x₀ : X) (y₀ : Y) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ δx > 0, ∃ δy > 0,
    ∀ x ∈ Metric.ball x₀ δx, ∀ y ∈ Metric.ball y₀ δy, ∀ y' ∈ F x,
      (setInv F y).Nonempty ∧ Metric.infDist x (setInv F y) ≤ κ * dist y y'

/-- The Aubin (pseudo-Lipschitz) property of `G : Y → Set X` at `(y₀, x₀)` with modulus `κ`:
near `(y₀, x₀)`, `G y₂` is nonempty and `infDist x₁ (G y₂) ≤ κ * dist y₁ y₂` for all
`x₁ ∈ G y₁ ∩ ball x₀ δx`. -/
def HasAubinPropertyAt (G : Y → Set X) (y₀ : Y) (x₀ : X) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ δy > 0, ∃ δx > 0,
    ∀ y₁ ∈ Metric.ball y₀ δy, ∀ y₂ ∈ Metric.ball y₀ δy, ∀ x₁ ∈ G y₁ ∩ Metric.ball x₀ δx,
      (G y₂).Nonempty ∧ Metric.infDist x₁ (G y₂) ≤ κ * dist y₁ y₂

/-- Metric subregularity of `F : X → Set Y` at `(x₀, y₀)` with modulus `κ`: near `x₀`,
`infDist x (setInv F y₀) ≤ κ * dist y₀ y'` for all `y' ∈ F x`. -/
def HasMetricSubregularityAt (F : X → Set Y) (x₀ : X) (y₀ : Y) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ δx > 0, ∀ x ∈ Metric.ball x₀ δx, ∀ y' ∈ F x,
    Metric.infDist x (setInv F y₀) ≤ κ * dist y₀ y'

/-- Calmness of `G : Y → Set X` at `(y₀, x₀)` with modulus `κ`: near `(y₀, x₀)`,
`infDist x (G y₀) ≤ κ * dist y y₀` for all `x ∈ G y ∩ ball x₀ δx`. -/
def IsCalmAt (G : Y → Set X) (y₀ : Y) (x₀ : X) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ ∃ δy > 0, ∃ δx > 0, ∀ y ∈ Metric.ball y₀ δy, ∀ x ∈ G y ∩ Metric.ball x₀ δx,
    Metric.infDist x (G y₀) ≤ κ * dist y y₀

/-- **Metric regularity ↔ Aubin property** `[aubin1984]`: for `κ > 0` and `y₀ ∈ F x₀`,
`F` is metrically regular at `(x₀, y₀)` with modulus `κ` if and only if `setInv F` has the Aubin
(Lipschitz-like) property at `(y₀, x₀)` with modulus `κ`. -/
@[main_result, cite aubin1984 "Section 9.4, Metric regularity and pseudo-Lipschitz inverse"]
theorem hasMetricRegularityAt_iff_hasAubinPropertyAt_inv
    {F : X → Set Y} {x₀ : X} {y₀ : Y} {κ : ℝ} (hy₀ : y₀ ∈ F x₀) (hκ : 0 < κ) :
    HasMetricRegularityAt F x₀ y₀ κ ↔ HasAubinPropertyAt (setInv F) y₀ x₀ κ := by
  constructor
  · rintro ⟨hκ0, δx, hδx, δy, hδy, hreg⟩
    refine ⟨hκ0, δy, hδy, δx, hδx, fun y₁ hy₁ y₂ hy₂ x₁ hx₁ ↦ ?_⟩
    obtain ⟨hne, hdist⟩ := hreg x₁ hx₁.2 y₂ hy₂ y₁ hx₁.1
    exact ⟨hne, by simpa only [dist_comm y₂ y₁] using hdist⟩
  · rintro ⟨hκ0, δy, hδy, δx, hδx, haub⟩
    refine ⟨hκ0, min δx (κ * δy / 3), lt_min hδx (by positivity), δy / 3, by positivity,
      fun x hx y hy y' hy' ↦ ?_⟩
    have hx_dx : x ∈ Metric.ball x₀ δx := (Metric.ball_subset_ball (min_le_left _ _)) hx
    have hy_dy : y ∈ Metric.ball y₀ δy :=
      (Metric.ball_subset_ball (show δy / 3 ≤ δy by linarith)) hy
    have hx₀_mem : x₀ ∈ setInv F y₀ ∩ Metric.ball x₀ δx :=
      ⟨hy₀, Metric.mem_ball_self hδx⟩
    obtain ⟨hy_ne, hx₀_dist⟩ :=
      haub y₀ (Metric.mem_ball_self hδy) y hy_dy x₀ hx₀_mem
    refine ⟨hy_ne, ?_⟩
    by_cases hy'_ball : y' ∈ Metric.ball y₀ δy
    · obtain ⟨_, hdist⟩ := haub y' hy'_ball y hy_dy x ⟨hy', hx_dx⟩
      simpa only [dist_comm y y'] using hdist
    · have hnot : δy ≤ dist y' y₀ := not_lt.mp (by simpa [Metric.mem_ball] using hy'_ball)
      have hy_lt : dist y y₀ < δy / 3 := by simpa [Metric.mem_ball] using hy
      have hyy' : (2 / 3 : ℝ) * δy ≤ dist y y' := by
        have htri : dist y' y₀ ≤ dist y' y + dist y y₀ := dist_triangle y' y y₀
        rw [dist_comm y' y] at htri
        linarith
      have hx_lt : dist x x₀ ≤ κ * δy / 3 := by
        have hmem : dist x x₀ < min δx (κ * δy / 3) := by simpa [Metric.mem_ball] using hx
        exact hmem.le.trans (min_le_right _ _)
      have hinf_tri : Metric.infDist x (setInv F y) ≤
          dist x x₀ + Metric.infDist x₀ (setInv F y) := by
        rw [← sub_le_iff_le_add']
        refine Metric.le_infDist hy_ne |>.mpr fun w hw ↦ ?_
        have hxw : Metric.infDist x (setInv F y) ≤ dist x w := Metric.infDist_le_dist_of_mem hw
        have htri := dist_triangle x x₀ w
        linarith
      calc Metric.infDist x (setInv F y)
          ≤ dist x x₀ + Metric.infDist x₀ (setInv F y) := hinf_tri
        _ ≤ κ * δy / 3 + κ * dist y₀ y := by gcongr
        _ ≤ κ * δy / 3 + κ * (δy / 3) := by
            gcongr; rw [dist_comm]; exact hy_lt.le
        _ = κ * ((2 / 3 : ℝ) * δy) := by ring
        _ ≤ κ * dist y y' := by gcongr

/-- **Metric subregularity ↔ Calmness** `[aubin1984]`: for `κ > 0` and `y₀ ∈ F x₀`,
`F` is metrically subregular at `(x₀, y₀)` with modulus `κ` if and only if `setInv F` is calm at
`(y₀, x₀)` with modulus `κ`. -/
@[main_result, cite aubin1984 "Section 9.4, Metric subregularity and calmness"]
theorem hasMetricSubregularityAt_iff_isCalmAt_inv
    {F : X → Set Y} {x₀ : X} {y₀ : Y} {κ : ℝ} (hy₀ : y₀ ∈ F x₀) (hκ : 0 < κ) :
    HasMetricSubregularityAt F x₀ y₀ κ ↔ IsCalmAt (setInv F) y₀ x₀ κ := by
  constructor
  · rintro ⟨hκ0, δx, hδx, hsub⟩
    refine ⟨hκ0, 1, one_pos, δx, hδx, fun y _ x hx ↦ ?_⟩
    simpa only [dist_comm y y₀] using hsub x hx.2 y hx.1
  · rintro ⟨hκ0, δy, hδy, δx, hδx, hcalm⟩
    refine ⟨hκ0, min δx (κ * δy), lt_min hδx (by positivity), fun x hx y' hy' ↦ ?_⟩
    have hx_dx : x ∈ Metric.ball x₀ δx := (Metric.ball_subset_ball (min_le_left _ _)) hx
    by_cases hy'_ball : y' ∈ Metric.ball y₀ δy
    · simpa only [dist_comm y' y₀] using hcalm y' hy'_ball x ⟨hy', hx_dx⟩
    · have hnot : δy ≤ dist y' y₀ := not_lt.mp (by simpa [Metric.mem_ball] using hy'_ball)
      have hx_le : dist x x₀ ≤ κ * δy := by
        have hmem : dist x x₀ < min δx (κ * δy) := by simpa [Metric.mem_ball] using hx
        exact hmem.le.trans (min_le_right _ _)
      have hinf_le : Metric.infDist x (setInv F y₀) ≤ dist x x₀ :=
        Metric.infDist_le_dist_of_mem hy₀
      calc Metric.infDist x (setInv F y₀)
          ≤ dist x x₀ := hinf_le
        _ ≤ κ * δy := hx_le
        _ ≤ κ * dist y₀ y' := by
            rw [dist_comm y₀ y']
            exact mul_le_mul_of_nonneg_left hnot hκ.le

end MetricRegularityCalmness

section HoffmanErrorBound

open OptimizationDynamics.ConvexDuality

/-- Carathéodory linear-independence extraction for conic combinations of finite vectors. -/
private lemma exists_linearIndependent_conic_rep {W : Type*} [AddCommGroup W] [Module ℝ W]
    {ι : Type*} [Fintype ι] (v : ι → W) {s : W}
    (hs : ∃ μ : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i, μ i • v i = s) :
    ∃ (J : Finset ι), LinearIndependent ℝ (fun i : J ↦ v i.1) ∧
      ∃ μ : J → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i : J, μ i • v i.1 = s := by
  classical
  have hgen : ∀ (n : ℕ) (S : Finset ι), S.card = n →
      (∃ c : S → ℝ, (∀ i, 0 ≤ c i) ∧ ∑ i : S, c i • v i.1 = s) →
      ∃ (J : Finset ι), LinearIndependent ℝ (fun i : J ↦ v i.1) ∧
        ∃ d : J → ℝ, (∀ i, 0 ≤ d i) ∧ ∑ i : J, d i • v i.1 = s := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro S rfl ⟨c, hc0, hcsum⟩
      by_cases hli : LinearIndependent ℝ (fun i : S ↦ v i.1)
      · exact ⟨S, hli, c, hc0, hcsum⟩
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨α₀, hα₀sum, i₀, hi₀ne⟩ := hli
        let α : S → ℝ := if 0 < α₀ i₀ then α₀ else -α₀
        have hαsum : ∑ i : S, α i • v i.1 = 0 := by
          by_cases hpos : 0 < α₀ i₀
          · have hEq : α = α₀ := by ext i; simp [α, hpos]
            rw [hEq, hα₀sum]
          · have hEq : α = -α₀ := by ext i; simp [α, hpos]
            rw [hEq]
            simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hα₀sum
        have hi₀pos : 0 < α i₀ := by
          dsimp [α]
          split_ifs with h
          · exact h
          · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hi₀ne)
        let P : Finset S := univ.filter (fun i : S ↦ 0 < α i)
        have hPne : P.Nonempty := ⟨i₀, mem_filter.mpr ⟨mem_univ _, hi₀pos⟩⟩
        obtain ⟨imin, himin_mem, himin_le⟩ :=
          P.exists_min_image (fun i : S ↦ c i / α i) hPne
        have himin_pos : 0 < α imin := (mem_filter.mp himin_mem).2
        let t : ℝ := c imin / α imin
        have ht0 : 0 ≤ t := div_nonneg (hc0 imin) himin_pos.le
        let c' : S → ℝ := fun i ↦ c i - t * α i
        have hc'0 (i : S) : 0 ≤ c' i := by
          dsimp [c']
          by_cases hi : 0 < α i
          · have hle := himin_le i (mem_filter.mpr ⟨mem_univ _, hi⟩)
            have hmul : t * α i ≤ c i := (le_div_iff₀ hi).mp hle
            linarith
          · have hle : α i ≤ 0 := not_lt.mp hi
            have hneg : 0 ≤ -(t * α i) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hle)
            linarith [hc0 i]
        have hc'min : c' imin = 0 := by
          dsimp [c', t]
          rw [div_mul_cancel₀ _ himin_pos.ne']
          ring
        have hc'sum : ∑ i : S, c' i • v i.1 = s := by
          calc ∑ i : S, (c i - t * α i) • v i.1
              = ∑ i : S, (c i • v i.1 - t • (α i • v i.1)) := by
                  refine sum_congr rfl fun i _ ↦ ?_
                  rw [sub_smul, smul_smul]
            _ = (∑ i : S, c i • v i.1) - t • ∑ i : S, α i • v i.1 := by
                  rw [sum_sub_distrib, smul_sum]
            _ = s := by rw [hcsum, hαsum, smul_zero, sub_zero]
        let S' : Finset ι := S.erase imin.1
        have hcard : S'.card < S.card := card_erase_lt_of_mem imin.2
        have hsub : ∀ i : S', i.1 ∈ S := fun i ↦ mem_of_mem_erase i.2
        let d : S' → ℝ := fun i ↦ c' ⟨i.1, hsub i⟩
        have hd0 : ∀ i : S', 0 ≤ d i := fun i ↦ hc'0 ⟨i.1, hsub i⟩
        have hdsum : ∑ i : S', d i • v i.1 = s := by
          rw [← hc'sum]
          have hsplit : ∑ i : S, c' i • v i.1 =
              c' imin • v imin.1 + ∑ i ∈ (univ : Finset S).erase imin, c' i • v i.1 :=
            (add_sum_erase univ (fun i : S ↦ c' i • v i.1) (mem_univ imin)).symm
          rw [hsplit, hc'min, zero_smul, zero_add]
          refine Finset.sum_bij (fun (i : S') _ ↦ (⟨i.1, hsub i⟩ : S)) ?_ ?_ ?_ ?_
          · intro i _
            rw [mem_erase]
            exact ⟨fun h ↦ (mem_erase.mp i.2).1 (congrArg Subtype.val h), mem_univ _⟩
          · intro i₁ _ i₂ _ h
            exact Subtype.ext (congrArg (fun (x : S) ↦ x.1) h)
          · intro i hi
            rw [mem_erase] at hi
            exact ⟨⟨i.1, mem_erase.mpr ⟨fun h ↦ hi.1 (Subtype.ext h), i.2⟩⟩, mem_univ _, rfl⟩
          · intro _ _
            rfl
        exact ih S'.card hcard S' rfl ⟨d, hd0, hdsum⟩
  obtain ⟨μ, hμ0, hμsum⟩ := hs
  exact hgen Finset.univ.card Finset.univ rfl ⟨fun i ↦ μ i.1, fun i ↦ hμ0 i.1, by
    simpa only [Finset.univ_eq_attach] using
      (Finset.sum_coe_sort univ fun i ↦ μ i • v i).trans hμsum⟩

/-- Finite-dimensional `ℓ¹` coercivity constant for a linearly independent finite family in a
real normed space: `∃ c > 0, ∀ μ, ∑ i, |μ i| ≤ c * ‖∑ i, μ i • v i‖`. -/
private lemma exists_l1_bound_of_linearIndependent {W : Type*} [NormedAddCommGroup W]
    [NormedSpace ℝ W] {ι : Type*} [Fintype ι] {v : ι → W} (hv : LinearIndependent ℝ v) :
    ∃ c > 0, ∀ μ : ι → ℝ, ∑ i, |μ i| ≤ c * ‖∑ i, μ i • v i‖ := by
  classical
  by_cases hι : IsEmpty ι
  · refine ⟨1, one_pos, fun μ ↦ ?_⟩
    simp [Finset.univ_eq_empty]
  have hne : Nonempty ι := not_isEmpty_iff.mp hι
  let L : (ι → ℝ) →ₗ[ℝ] W :=
    { toFun := fun μ ↦ ∑ i, μ i • v i
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun r a ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, smul_sum, smul_smul] }
  have hLcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
    obtain ⟨i₀⟩ := hne
    refine ⟨Pi.single i₀ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  obtain ⟨μ₀, hμ₀_mem, hμ₀_min⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne hLcont.norm.continuousOn
  have hμ₀_norm : ‖μ₀‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hμ₀_mem
  have hLμ₀_ne : L μ₀ ≠ 0 := by
    intro h0
    have hμ₀_zero : μ₀ = 0 := by
      ext i
      exact (Fintype.linearIndependent_iff.mp hv) μ₀ h0 i
    rw [hμ₀_zero, norm_zero] at hμ₀_norm
    norm_num at hμ₀_norm
  let m₀ : ℝ := ‖L μ₀‖
  have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr hLμ₀_ne
  refine ⟨(Fintype.card ι : ℝ) / m₀ + 1, by positivity, fun μ ↦ ?_⟩
  have hnorm_le : m₀ * ‖μ‖ ≤ ‖L μ‖ := by
    by_cases hμ : μ = 0
    · simp [hμ]
    · have hμ_pos : 0 < ‖μ‖ := norm_pos_iff.mpr hμ
      let u : ι → ℝ := (‖μ‖⁻¹) • μ
      have hu_mem : u ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_of_nonneg (by positivity),
          inv_mul_cancel₀ hμ_pos.ne']
      have hmin : m₀ ≤ ‖L u‖ := hμ₀_min hu_mem
      have hLu : ‖L u‖ = ‖μ‖⁻¹ * ‖L μ‖ := by
        dsimp [u]
        rw [L.map_smul, norm_smul, Real.norm_of_nonneg (by positivity)]
      rw [hLu] at hmin
      simpa only [mul_comm] using (le_inv_mul_iff₀ hμ_pos).mp hmin
  have hl1_le : ∑ i : ι, |μ i| ≤ (Fintype.card ι : ℝ) * ‖μ‖ := by
    calc ∑ i : ι, |μ i|
        ≤ ∑ _i : ι, ‖μ‖ := Finset.sum_le_sum fun i _ ↦ by
          simpa only [Real.norm_eq_abs] using norm_le_pi_norm μ i
      _ = (Fintype.card ι : ℝ) * ‖μ‖ := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc ∑ i : ι, |μ i|
      ≤ (Fintype.card ι : ℝ) * ‖μ‖ := hl1_le
    _ = ((Fintype.card ι : ℝ) / m₀) * (m₀ * ‖μ‖) := by field_simp [hm₀_pos.ne']
    _ ≤ ((Fintype.card ι : ℝ) / m₀) * ‖L μ‖ := by gcongr
    _ ≤ ((Fintype.card ι : ℝ) / m₀ + 1) * ‖L μ‖ := by
        gcongr
        linarith

/-- Matrix-space Hoffman error bound: for any `M : Matrix (Fin m) (Fin k) ℝ` and `b : Fin m → ℝ`
such that `{z | ∀ i, (M *ᵥ z) i ≤ b i}` is nonempty, there exists `κ > 0` (independent of `z₀`)
such that every `z₀ : EuclideanSpace ℝ (Fin k)` has distance at most
`κ * ∑ i, max 0 ((M *ᵥ z₀.ofLp) i - b i)` to a feasible point `z`. -/
private lemma hoffman_matrix {m k : ℕ} (M : Matrix (Fin m) (Fin k) ℝ) (b : Fin m → ℝ)
    (hne : ∃ z : Fin k → ℝ, ∀ i, (M *ᵥ z) i ≤ b i) :
    ∃ κ > 0, ∀ z₀ : EuclideanSpace ℝ (Fin k),
      ∃ z : EuclideanSpace ℝ (Fin k),
        (∀ i, (M *ᵥ z.ofLp) i ≤ b i) ∧
          ‖z₀ - z‖ ≤ κ * ∑ i, max 0 ((M *ᵥ z₀.ofLp) i - b i) := by
  classical
  let cOf (J : Finset (Fin m)) : ℝ :=
    if hli : LinearIndependent ℝ (fun i : J ↦ M i.1) then
      (exists_l1_bound_of_linearIndependent hli).choose
    else 0
  have hcOf_spec (J : Finset (Fin m)) (hli : LinearIndependent ℝ (fun i : J ↦ M i.1)) :
      0 < cOf J ∧ ∀ μ : J → ℝ, ∑ i, |μ i| ≤ cOf J * ‖∑ i, μ i • M i.1‖ := by
    simpa [cOf, hli] using (exists_l1_bound_of_linearIndependent hli).choose_spec
  let κ : ℝ := 1 + ∑ J : Finset (Fin m), cOf J
  have hcOf_nn (J : Finset (Fin m)) : 0 ≤ cOf J := by
    by_cases hli : LinearIndependent ℝ (fun i : J ↦ M i.1)
    · exact (hcOf_spec J hli).1.le
    · simp [cOf, hli]
  have hκ_pos : 0 < κ := by
    have : 0 ≤ ∑ J : Finset (Fin m), cOf J := Finset.sum_nonneg fun J _ ↦ hcOf_nn J
    linarith
  have hc_le_κ (J : Finset (Fin m)) : cOf J ≤ κ := by
    have hmem : cOf J ≤ ∑ J' : Finset (Fin m), cOf J' :=
      Finset.single_le_sum (fun J' _ ↦ hcOf_nn J') (Finset.mem_univ J)
    linarith
  refine ⟨κ, hκ_pos, fun z₀ ↦ ?_⟩
  let P_M : Set (EuclideanSpace ℝ (Fin k)) := {z | ∀ i, (M *ᵥ z.ofLp) i ≤ b i}
  have hP_closed : IsClosed P_M := by
    have heq : P_M = ⋂ i : Fin m, {z : EuclideanSpace ℝ (Fin k) | (M *ᵥ z.ofLp) i ≤ b i} := by
      ext z; simp [P_M]
    rw [heq]
    refine isClosed_iInter fun i ↦ isClosed_le ?_ continuous_const
    have hcont : Continuous (fun z : EuclideanSpace ℝ (Fin k) ↦ ∑ j : Fin k, M i j * z j) :=
      continuous_finsetSum _ fun j _ ↦ continuous_const.mul (PiLp.continuous_apply 2 _ j)
    simpa only [mulVec, dotProduct] using hcont
  obtain ⟨z_feas0, hz_feas0⟩ := hne
  let z_feas : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 z_feas0
  have hz_feas_mem : z_feas ∈ P_M := hz_feas0
  let K : Set (EuclideanSpace ℝ (Fin k)) := P_M ∩ Metric.closedBall z₀ ‖z₀ - z_feas‖
  have hK_compact : IsCompact K := (isCompact_closedBall z₀ ‖z₀ - z_feas‖).inter_left hP_closed
  have hK_ne : K.Nonempty := ⟨z_feas, hz_feas_mem, by
    rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]⟩
  obtain ⟨z, hzK, hz_min⟩ :=
    hK_compact.exists_isMinOn hK_ne (continuous_const.sub continuous_id).norm.continuousOn
  have hz_P : z ∈ P_M := hzK.1
  have hz_min_P : ∀ w ∈ P_M, ‖z₀ - z‖ ≤ ‖z₀ - w‖ := by
    intro w hwP
    by_cases hw_ball : w ∈ Metric.closedBall z₀ ‖z₀ - z_feas‖
    · exact hz_min ⟨hwP, hw_ball⟩
    · have hzf : z_feas ∈ K := ⟨hz_feas_mem, by rw [Metric.mem_closedBall, dist_comm, dist_eq_norm]⟩
      have hw_gt : ‖z₀ - z_feas‖ < ‖z₀ - w‖ := by
        simpa [Metric.mem_closedBall, dist_comm, dist_eq_norm] using hw_ball
      exact (hz_min hzf).trans hw_gt.le
  refine ⟨z, hz_P, ?_⟩
  by_cases hzz₀ : z = z₀
  · subst hzz₀
    rw [sub_self, norm_zero]
    exact mul_nonneg hκ_pos.le (Finset.sum_nonneg fun _ _ ↦ le_max_left _ _)
  let s : Fin k → ℝ := (z₀ - z).ofLp
  have hs_pos : 0 < ‖z₀ - z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hzz₀))
  let I : Finset (Fin m) := univ.filter fun i ↦ (M *ᵥ z.ofLp) i = b i
  have hvar : ∀ d : Fin k → ℝ, (∀ i ∈ I, 0 ≤ (M *ᵥ d) i) → 0 ≤ s ⬝ᵥ d := by
    intro d hd
    let d_neg : Fin k → ℝ := -d
    have hneg_I : ∀ i ∈ I, (M *ᵥ d_neg) i ≤ 0 := fun i hi ↦ by
      change (M *ᵥ (-d)) i ≤ 0
      rw [mulVec_neg, Pi.neg_apply, neg_nonpos]
      exact hd i hi
    let Q : Finset (Fin m) := univ.filter fun i ↦ i ∉ I ∧ 0 < (M *ᵥ d_neg) i
    have hstep_pos : ∃ t₀ > 0, ∀ i : Fin m, (M *ᵥ z.ofLp) i + t₀ * (M *ᵥ d_neg) i ≤ b i := by
      by_cases hQ : Q.Nonempty
      · have hQ_pos : ∀ i ∈ Q, 0 < (b i - (M *ᵥ z.ofLp) i) / (M *ᵥ d_neg) i := fun i hi ↦ by
          have hi_mem := mem_filter.mp hi
          have hnotI : (M *ᵥ z.ofLp) i ≠ b i :=
            fun heq ↦ hi_mem.2.1 (mem_filter.mpr ⟨mem_univ _, heq⟩)
          have hlt : (M *ᵥ z.ofLp) i < b i := lt_of_le_of_ne (hz_P i) hnotI
          exact div_pos (sub_pos.mpr hlt) hi_mem.2.2
        obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
          Q.exists_min_image (fun i ↦ (b i - (M *ᵥ z.ofLp) i) / (M *ᵥ d_neg) i) hQ
        let t₀ : ℝ := (b i₀ - (M *ᵥ z.ofLp) i₀) / (M *ᵥ d_neg) i₀
        refine ⟨t₀, hQ_pos i₀ hi₀_mem, fun i ↦ ?_⟩
        by_cases hiI : i ∈ I
        · have hle : (M *ᵥ d_neg) i ≤ 0 := hneg_I i hiI
          have h1 : t₀ * (M *ᵥ d_neg) i ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (hQ_pos i₀ hi₀_mem).le hle
          linarith [hz_P i]
        · by_cases hi_pos : 0 < (M *ᵥ d_neg) i
          · have hiQ : i ∈ Q := mem_filter.mpr ⟨mem_univ _, hiI, hi_pos⟩
            have hle := hi₀_min i hiQ
            have hmul : t₀ * (M *ᵥ d_neg) i ≤ b i - (M *ᵥ z.ofLp) i := (le_div_iff₀ hi_pos).mp hle
            linarith
          · have hle : (M *ᵥ d_neg) i ≤ 0 := not_lt.mp hi_pos
            have h1 : t₀ * (M *ᵥ d_neg) i ≤ 0 :=
              mul_nonpos_of_nonneg_of_nonpos (hQ_pos i₀ hi₀_mem).le hle
            linarith [hz_P i]
      · refine ⟨1, one_pos, fun i ↦ ?_⟩
        by_cases hiI : i ∈ I
        · linarith [hz_P i, hneg_I i hiI]
        · have hnotQ : ¬ (i ∉ I ∧ 0 < (M *ᵥ d_neg) i) :=
            fun h ↦ hQ ⟨i, mem_filter.mpr ⟨mem_univ _, h⟩⟩
          have hle : (M *ᵥ d_neg) i ≤ 0 := not_lt.mp fun hpos ↦ hnotQ ⟨hiI, hpos⟩
          linarith [hz_P i]
    obtain ⟨t₀, ht₀_pos, ht₀_le⟩ := hstep_pos
    let d_E : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 d_neg
    have hfeas_t : ∀ t : ℝ, 0 ≤ t → t ≤ t₀ → z + t • d_E ∈ P_M := fun t ht0 htt0 i ↦ by
      have hlin : (M *ᵥ (z + t • d_E).ofLp) i = (M *ᵥ z.ofLp) i + t * (M *ᵥ d_neg) i := by
        change (M *ᵥ (z.ofLp + t • d_neg)) i = _
        rw [mulVec_add, mulVec_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hlin]
      by_cases hi_pos : 0 ≤ (M *ᵥ d_neg) i
      · calc (M *ᵥ z.ofLp) i + t * (M *ᵥ d_neg) i
            ≤ (M *ᵥ z.ofLp) i + t₀ * (M *ᵥ d_neg) i := by gcongr
          _ ≤ b i := ht₀_le i
      · have hle : (M *ᵥ d_neg) i ≤ 0 := le_of_not_ge hi_pos
        have : t * (M *ᵥ d_neg) i ≤ 0 := mul_nonpos_of_nonneg_of_nonpos ht0 hle
        linarith [hz_P i]
    have hinner_neg : inner ℝ (z₀ - z) d_E ≤ 0 := by
      by_contra hpos
      have hpos' : 0 < inner ℝ (z₀ - z) d_E := lt_of_not_ge hpos
      let t : ℝ := min t₀ (inner ℝ (z₀ - z) d_E / (‖d_E‖ ^ 2 + 1))
      have ht_pos : 0 < t := lt_min ht₀_pos (div_pos hpos' (by positivity))
      have ht_le : t ≤ t₀ := min_le_left _ _
      have ht_bound : t * (‖d_E‖ ^ 2 + 1) ≤ inner ℝ (z₀ - z) d_E :=
        (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
      have hmin_t := hz_min_P (z + t • d_E) (hfeas_t t ht_pos.le ht_le)
      have hsq : ‖z₀ - z‖ ^ 2 ≤ ‖(z₀ - z) - t • d_E‖ ^ 2 := by
        have hsub_eq : z₀ - (z + t • d_E) = (z₀ - z) - t • d_E := by abel
        rw [← hsub_eq]
        exact sq_le_sq'
          (by linarith [norm_nonneg (z₀ - z), norm_nonneg (z₀ - (z + t • d_E))]) hmin_t
      rw [norm_sub_sq_real (z₀ - z) (t • d_E), inner_smul_right, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at hsq
      have hneg_dot : t * (2 * inner ℝ (z₀ - z) d_E - t * ‖d_E‖ ^ 2) ≤ 0 := by
        nlinarith [sq_nonneg ‖d_E‖]
      have hdiv : 2 * inner ℝ (z₀ - z) d_E - t * ‖d_E‖ ^ 2 ≤ 0 :=
        nonpos_of_mul_nonpos_right hneg_dot ht_pos
      have hstrict : t * ‖d_E‖ ^ 2 < 2 * inner ℝ (z₀ - z) d_E := by
        have : t * ‖d_E‖ ^ 2 ≤ t * (‖d_E‖ ^ 2 + 1) := by gcongr; linarith
        linarith
      linarith
    have hdot_eq : inner ℝ (z₀ - z) d_E = -(s ⬝ᵥ d) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, s, d_E, d_neg, dotProduct,
        Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]
      refine congrArg Neg.neg (Finset.sum_congr rfl fun j _ ↦ by ring)
    rw [hdot_eq, neg_nonpos] at hinner_neg
    exact hinner_neg
  let A : Matrix (Fin k) I ℝ := Matrix.of fun j i ↦ M i.1 j
  have hAT (d : Fin k → ℝ) (i : I) : (Aᵀ *ᵥ d) i = (M *ᵥ d) i.1 := by
    simp [A, mulVec, dotProduct]
  have hfarkas_rhs : ∀ d : Fin k → ℝ, (∀ i : I, 0 ≤ (Aᵀ *ᵥ d) i) → 0 ≤ s ⬝ᵥ d := by
    intro d hd
    exact hvar d fun i hi ↦ by simpa only [hAT] using hd ⟨i, hi⟩
  obtain ⟨μI, hμI0, hμI_eq⟩ := (farkas_lemma_eq A s).mpr hfarkas_rhs
  have hs_conic : ∃ μ : I → ℝ, (∀ i, 0 ≤ μ i) ∧ ∑ i : I, μ i • M i.1 = s := by
    refine ⟨μI, hμI0, ?_⟩
    ext j
    have hj := congrFun hμI_eq j
    simpa [A, mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm] using hj
  obtain ⟨T, hT_li, μT, hμT0, hμT_sum⟩ :=
    exists_linearIndependent_conic_rep (fun i : I ↦ M i.1) hs_conic
  let J : Finset (Fin m) := T.image Subtype.val
  have hJ_sub : ∀ i ∈ J, i ∈ I := by
    intro i hi
    rcases Finset.mem_image.mp hi with ⟨i', _, rfl⟩
    exact i'.2
  have hJ_li : LinearIndependent ℝ (fun i : J ↦ M i.1) := by
    rw [Fintype.linearIndependent_iff]
    intro α hα iJ
    have hαT : ∑ t : T, α ⟨t.1.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩ • M t.1.1 = 0 := by
      have hbij : ∑ t : T, α ⟨t.1.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩ • M t.1.1 =
          ∑ i : J, α i • M i.1 := by
        refine Finset.sum_bij (fun (t : T) _ ↦ ⟨t.1.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩)
          ?_ ?_ ?_ ?_
        · intro _ _; exact mem_univ _
        · intro t₁ _ t₂ _ h
          exact Subtype.ext (Subtype.ext (congrArg (fun x : J ↦ x.1) h))
        · intro j _
          rcases Finset.mem_image.mp j.2 with ⟨t, ht, htv⟩
          exact ⟨⟨t, ht⟩, mem_univ _, Subtype.ext htv⟩
        · intro _ _; rfl
      rw [hbij, hα]
    have hzero := (Fintype.linearIndependent_iff.mp hT_li)
      (fun t : T ↦ α ⟨t.1.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩) hαT
    rcases Finset.mem_image.mp iJ.2 with ⟨t, ht, htv⟩
    have h := hzero ⟨t, ht⟩
    simpa [Subtype.ext_iff, htv] using h
  let μJ : J → ℝ := fun j ↦
    if hj : (⟨j.1, hJ_sub j.1 j.2⟩ : I) ∈ T then
      μT ⟨⟨j.1, hJ_sub j.1 j.2⟩, hj⟩
    else 0
  have hμJ0 : ∀ j : J, 0 ≤ μJ j := fun j ↦ by
    dsimp [μJ]; split_ifs
    · exact hμT0 _
    · exact le_rfl
  have hμJ_sum : ∑ j : J, μJ j • M j.1 = s := by
    rw [← hμT_sum]
    refine (Finset.sum_bij (fun (t : T) _ ↦ ⟨t.1.1, Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩⟩)
      ?_ ?_ ?_ ?_).symm
    · intro _ _; exact mem_univ _
    · intro t₁ _ t₂ _ h; exact Subtype.ext (Subtype.ext (congrArg (fun x : J ↦ x.1) h))
    · intro j _
      rcases Finset.mem_image.mp j.2 with ⟨t, ht, htv⟩
      exact ⟨⟨t, ht⟩, mem_univ _, Subtype.ext htv⟩
    · intro t _
      have ht_mem : (⟨t.1.1, hJ_sub t.1.1 (Finset.mem_image.mpr ⟨t.1, t.2, rfl⟩)⟩ : I) ∈ T := by
        simp [t.2]
      simp [μJ, ht_mem]
  have hs_norm_eq : ‖∑ j : J, μJ j • M j.1‖ ≤ ‖z₀ - z‖ := by
    rw [hμJ_sum]
    have hpi : ‖s‖ ≤ ‖z₀ - z‖ := by
      rw [pi_norm_le_iff_of_nonneg (norm_nonneg (z₀ - z))]
      intro j
      exact PiLp.norm_apply_le (z₀ - z) j
    exact hpi
  have hμJ_l1 : ∑ j : J, μJ j ≤ κ * ‖z₀ - z‖ := by
    have hl1 := (hcOf_spec J hJ_li).2 μJ
    have habs : ∑ j : J, |μJ j| = ∑ j : J, μJ j :=
      Finset.sum_congr rfl fun j _ ↦ abs_of_nonneg (hμJ0 j)
    rw [habs] at hl1
    calc ∑ j : J, μJ j
        ≤ cOf J * ‖∑ j : J, μJ j • M j.1‖ := hl1
      _ ≤ κ * ‖z₀ - z‖ := by gcongr; exact hc_le_κ J
  have hsq_eq : ‖z₀ - z‖ ^ 2 = ∑ j : J, μJ j * ((M *ᵥ z₀.ofLp) j.1 - (M *ᵥ z.ofLp) j.1) := by
    have hinner_sq : ‖z₀ - z‖ ^ 2 = s ⬝ᵥ s := by
      rw [EuclideanSpace.norm_sq_eq]
      simp only [s, dotProduct, Real.norm_eq_abs, sq_abs]
      refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hinner_sq]
    calc s ⬝ᵥ s
        = (∑ j : J, μJ j • M j.1) ⬝ᵥ s := by rw [hμJ_sum]
      _ = ∑ j : J, μJ j * (M j.1 ⬝ᵥ s) := by
          simp only [dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun l _ ↦ by ring
      _ = ∑ j : J, μJ j * ((M *ᵥ z₀.ofLp) j.1 - (M *ᵥ z.ofLp) j.1) := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          congr 1
          simp only [s, mulVec, dotProduct, PiLp.sub_apply, mul_sub, Finset.sum_sub_distrib]
  let err : ℝ := ∑ i, max 0 ((M *ᵥ z₀.ofLp) i - b i)
  have herr_nn : 0 ≤ err := Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
  have hsq_le : ‖z₀ - z‖ ^ 2 ≤ (κ * ‖z₀ - z‖) * err := by
    rw [hsq_eq]
    calc ∑ j : J, μJ j * ((M *ᵥ z₀.ofLp) j.1 - (M *ᵥ z.ofLp) j.1)
        ≤ ∑ j : J, μJ j * err := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hjI : (M *ᵥ z.ofLp) j.1 = b j.1 := (mem_filter.mp (hJ_sub j.1 j.2)).2
          have hterm : (M *ᵥ z₀.ofLp) j.1 - (M *ᵥ z.ofLp) j.1 ≤ err := by
            rw [hjI]
            exact (le_max_right 0 _).trans
              (Finset.single_le_sum (fun i _ ↦ le_max_left 0 ((M *ᵥ z₀.ofLp) i - b i))
                (Finset.mem_univ j.1))
          exact mul_le_mul_of_nonneg_left hterm (hμJ0 j)
      _ = (∑ j : J, μJ j) * err := by rw [← Finset.sum_mul]
      _ ≤ (κ * ‖z₀ - z‖) * err := mul_le_mul_of_nonneg_right hμJ_l1 herr_nn
  have hmul_le : ‖z₀ - z‖ * ‖z₀ - z‖ ≤ ‖z₀ - z‖ * (κ * err) := by
    calc ‖z₀ - z‖ * ‖z₀ - z‖ = ‖z₀ - z‖ ^ 2 := by ring
      _ ≤ (κ * ‖z₀ - z‖) * err := hsq_le
      _ = ‖z₀ - z‖ * (κ * err) := by ring
  exact le_of_mul_le_mul_left hmul_le hs_pos

/-- **Hoffman's global error bound** `[hoffman1952]`: for any finite system of continuous linear
inequalities `a i x ≤ b i` on a real normed space `E` with nonempty feasible polyhedron
`P = {x | ∀ i, a i x ≤ b i}`, there exists a global constant `κ > 0` such that every `x : E` has
distance at most `κ * ∑ i, max 0 (a i x - b i)` to `P` (indeed `∃ x' ∈ P, ‖x - x'‖ ≤ ...`). -/
@[main_result, cite hoffman1952 "Theorem 1, Hoffman error bound for linear inequality systems"]
theorem hoffman_linear_inequality_error_bound {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {m : ℕ} (a : Fin m → StrongDual ℝ E) (b : Fin m → ℝ)
    (hne : {x : E | ∀ i, a i x ≤ b i}.Nonempty) :
    ∃ κ > 0, ∀ x : E, ∃ x' : E, (∀ i, a i x' ≤ b i) ∧
      ‖x - x'‖ ≤ κ * ∑ i, max 0 (a i x - b i) := by
  classical
  let T : E →ₗ[ℝ] (Fin m → ℝ) :=
    { toFun := fun x i ↦ a i x
      map_add' := fun x y ↦ by ext i; simp
      map_smul' := fun r x ↦ by ext i; simp }
  let R : Submodule ℝ (Fin m → ℝ) := LinearMap.range T
  let k : ℕ := Module.finrank ℝ R
  let bR : Module.Basis (Fin k) ℝ R := Module.finBasis ℝ R
  have hu_ex : ∀ j : Fin k, ∃ u : E, T u = (bR j).1 := fun j ↦
    LinearMap.mem_range.mp (bR j).2
  let u : Fin k → E := fun j ↦ (hu_ex j).choose
  have hu_eq (j : Fin k) : T (u j) = (bR j).1 := (hu_ex j).choose_spec
  let Slin : EuclideanSpace ℝ (Fin k) →ₗ[ℝ] E :=
    { toFun := fun z ↦ ∑ j : Fin k, z j • u j
      map_add' := fun z₁ z₂ ↦ by
        simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r z ↦ by
        simp only [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul, Finset.smul_sum, smul_smul] }
  let S : EuclideanSpace ℝ (Fin k) →L[ℝ] E :=
    ⟨Slin, LinearMap.continuous_of_finiteDimensional Slin⟩
  let M : Matrix (Fin m) (Fin k) ℝ := Matrix.of fun i j ↦ (bR j).1 i
  have hTS (z : EuclideanSpace ℝ (Fin k)) : T (S z) = M *ᵥ z.ofLp := by
    ext i
    change (T (∑ j : Fin k, z j • u j)) i = ∑ j : Fin k, (bR j).1 i * z j
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul, hu_eq]
    refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  let zOf (x : E) : EuclideanSpace ℝ (Fin k) :=
    WithLp.toLp 2 (fun j ↦ bR.repr ⟨T x, LinearMap.mem_range_self T x⟩ j)
  have hTzOf (x : E) : M *ᵥ (zOf x).ofLp = T x := by
    have hsum : (∑ j : Fin k, (zOf x) j • (bR j).1) = T x := by
      have hr := bR.sum_repr ⟨T x, LinearMap.mem_range_self T x⟩
      have hv := congrArg Subtype.val hr
      simpa only [Submodule.coe_sum, SetLike.val_smul, bR.repr_apply_eq] using hv
    ext i
    have hi := congrFun hsum i
    simpa [M, mulVec, dotProduct, mul_comm, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hi
  obtain ⟨x_feas, hx_feas⟩ := hne
  have hM_ne : ∃ z : Fin k → ℝ, ∀ i, (M *ᵥ z) i ≤ b i := by
    refine ⟨(zOf x_feas).ofLp, fun i ↦ ?_⟩
    rw [hTzOf x_feas]
    exact hx_feas i
  obtain ⟨κ_M, hκ_M_pos, hhoff⟩ := hoffman_matrix M b hM_ne
  refine ⟨(‖S‖ + 1) * κ_M, by positivity, fun x ↦ ?_⟩
  obtain ⟨z, hz_feas, hz_dist⟩ := hhoff (zOf x)
  let x' : E := x + S (z - zOf x)
  have hTx' : T x' = M *ᵥ z.ofLp := by
    dsimp [x']
    rw [map_add, hTS, show (z - zOf x).ofLp = z.ofLp - (zOf x).ofLp from rfl,
      mulVec_sub, hTzOf x]
    abel
  refine ⟨x', fun i ↦ ?_, ?_⟩
  · have hi := congrFun hTx' i
    change (T x') i ≤ b i
    rw [hi]
    exact hz_feas i
  · have hdiff : x - x' = -S (z - zOf x) := by dsimp [x']; abel
    have hviol : ∀ i, (M *ᵥ (zOf x).ofLp) i - b i = a i x - b i := fun i ↦ by
      rw [hTzOf x]
      rfl
    calc ‖x - x'‖
        = ‖S (z - zOf x)‖ := by rw [hdiff, norm_neg]
      _ ≤ ‖S‖ * ‖z - zOf x‖ := S.le_opNorm _
      _ ≤ (‖S‖ + 1) * ‖zOf x - z‖ := by
          rw [norm_sub_rev]
          gcongr
          linarith
      _ ≤ (‖S‖ + 1) * (κ_M * ∑ i, max 0 ((M *ᵥ (zOf x).ofLp) i - b i)) := by gcongr
      _ = ((‖S‖ + 1) * κ_M) * ∑ i, max 0 (a i x - b i) := by
          simp_rw [hviol]
          ring

end HoffmanErrorBound

section RobinsonBridge

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Bridge from `2.01` to `2.16` (Aubin property of solution map)**: under the Robinson
constraint qualification (`robinson_generalized_equation_stability`), the solution mapping
`p ↦ {x | p - f x ∈ G x}` has the Aubin (pseudo-Lipschitz) property at `(0, x₀)`. -/
theorem robinson_generalized_equation_hasAubinPropertyAt_inv
    {f : X → Y} {Df : X →L[ℝ] Y} {G : X → Set Y} {x₀ : X}
    (hGclosed : IsClosed {p : X × Y | p.2 ∈ G p.1})
    (hGconv : Convex ℝ {p : X × Y | p.2 ∈ G p.1})
    (h0G : -f x₀ ∈ G x₀)
    (hf : HasStrictFDerivAt f Df x₀)
    (hcore : IsAlgebraicInterior (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) 0) :
    ∃ κ > 0, HasAubinPropertyAt
      (setInv (fun x ↦ {y : Y | y - f x ∈ G x})) 0 x₀ κ := by
  obtain ⟨ρ, hρ_pos, κ, hκ_pos, hstab⟩ :=
    robinson_generalized_equation_stability hGclosed hGconv h0G hf hcore
  refine ⟨κ, hκ_pos, hκ_pos.le, ρ, hρ_pos, ρ, hρ_pos, fun y₁ hy₁ y₂ hy₂ x₁ hx₁ ↦ ?_⟩
  have hy₁b : y₁ ∈ Metric.closedBall (0 : Y) ρ := Metric.ball_subset_closedBall hy₁
  have hy₂b : y₂ ∈ Metric.closedBall (0 : Y) ρ := Metric.ball_subset_closedBall hy₂
  have hx₁b : x₁ ∈ Metric.closedBall x₀ ρ := Metric.ball_subset_closedBall hx₁.2
  obtain ⟨x₂, hx₂_mem, hx₂_dist⟩ := hstab x₁ y₁ y₂ hx₁b hx₁.1 hy₁b hy₂b
  refine ⟨⟨x₂, hx₂_mem⟩, ?_⟩
  calc Metric.infDist x₁ (setInv (fun u ↦ {v | v - f u ∈ G u}) y₂)
      ≤ dist x₁ x₂ := Metric.infDist_le_dist_of_mem hx₂_mem
    _ = ‖x₂ - x₁‖ := by rw [dist_comm, dist_eq_norm]
    _ ≤ κ * ‖y₂ - y₁‖ := hx₂_dist
    _ = κ * dist y₁ y₂ := by rw [norm_sub_rev, dist_eq_norm]

/-- **Bridge from `2.01` to `2.16` (metric regularity)**: under the Robinson constraint
qualification (`robinson_generalized_equation_stability`), the generalized-equation operator
`F x := {y | y - f x ∈ G x}` is metrically regular at `(x₀, 0)`. -/
theorem robinson_generalized_equation_hasMetricRegularityAt
    {f : X → Y} {Df : X →L[ℝ] Y} {G : X → Set Y} {x₀ : X}
    (hGclosed : IsClosed {p : X × Y | p.2 ∈ G p.1})
    (hGconv : Convex ℝ {p : X × Y | p.2 ∈ G p.1})
    (h0G : -f x₀ ∈ G x₀)
    (hf : HasStrictFDerivAt f Df x₀)
    (hcore : IsAlgebraicInterior (⋃ x, {y | y - (f x₀ + Df (x - x₀)) ∈ G x}) 0) :
    ∃ κ > 0, HasMetricRegularityAt (fun x ↦ {y : Y | y - f x ∈ G x}) x₀ 0 κ := by
  obtain ⟨κ, hκ_pos, haub⟩ :=
    robinson_generalized_equation_hasAubinPropertyAt_inv hGclosed hGconv h0G hf hcore
  have h0_mem : (0 : Y) ∈ (fun x ↦ {y : Y | y - f x ∈ G x}) x₀ := by
    simpa only [Set.mem_ofPred_eq, zero_sub] using h0G
  exact ⟨κ, hκ_pos,
    (hasMetricRegularityAt_iff_hasAubinPropertyAt_inv
      (F := fun x ↦ {y : Y | y - f x ∈ G x}) h0_mem hκ_pos).mpr haub⟩

end RobinsonBridge

end OptimizationDynamics.ConvexAnalysis
