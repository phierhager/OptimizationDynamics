/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Defs
import Mathlib.Analysis.InnerProductSpace.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Firmly nonexpansive and averaged maps

Firm nonexpansiveness is the inequality `‖T x - T y‖² ≤ ⟪T x - T y, x - y⟫`. Averagedness
with weight `α ∈ (0, 1)` means that the map is a convex combination of the identity and a
nonexpansive map. The reflection `2 • T - id` characterizes firm nonexpansiveness.

## References

* [bauschke2017], the chapters on nonexpansive and averaged operators.
-/

@[expose] public section

open scoped InnerProductSpace

namespace OptimizationDynamics

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {T : H → H}

/-- Firm nonexpansiveness of an operator defined on the whole Hilbert space. -/
def FirmlyNonexpansive (T : H → H) : Prop :=
  ∀ x y, ‖T x - T y‖ ^ 2 ≤ ⟪T x - T y, x - y⟫_ℝ

/-- An `α`-averaged map is `(1 - α) id + α R` with `0 < α < 1` and `R` nonexpansive. -/
def IsAveraged (α : ℝ) (T : H → H) : Prop :=
  0 < α ∧ α < 1 ∧ ∃ R : H → H, LipschitzWith 1 R ∧
    ∀ x, T x = (1 - α) • x + α • R x

/-- The reflected map `2T - Id`. -/
def reflected (T : H → H) (x : H) : H := (2 : ℝ) • T x - x

theorem FirmlyNonexpansive.norm_sub_le (hT : FirmlyNonexpansive T) (x y : H) :
    ‖T x - T y‖ ≤ ‖x - y‖ := by
  have h := (hT x y).trans (real_inner_le_norm (T x - T y) (x - y))
  nlinarith [norm_nonneg (T x - T y), norm_nonneg (x - y)]

theorem FirmlyNonexpansive.lipschitzWith_one (hT : FirmlyNonexpansive T) : LipschitzWith 1 T :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by simpa [dist_eq_norm] using hT.norm_sub_le x y

/-- The residual of a firmly nonexpansive map is firmly nonexpansive. -/
theorem FirmlyNonexpansive.id_sub (hT : FirmlyNonexpansive T) :
    FirmlyNonexpansive (fun x ↦ x - T x) := by
  intro x y
  change ‖x - T x - (y - T y)‖ ^ 2 ≤ _
  rw [show x - T x - (y - T y) = (x - y) - (T x - T y) by abel]
  have h := hT x y
  set d := x - y
  set e := T x - T y
  change ‖d - e‖ ^ 2 ≤ ⟪d - e, d⟫_ℝ
  rw [norm_sub_sq_real, inner_sub_left d e d, real_inner_self_eq_norm_sq, real_inner_comm d e]
  rw [real_inner_comm d e] at h
  linarith

/-- A map is firmly nonexpansive exactly when its reflector is nonexpansive.
See [bauschke2017] for the reflection characterization. -/
@[main_result, cite bauschke2017 "Firmly nonexpansive operators" (relation := exact)]
theorem firmlyNonexpansive_iff_lipschitzWith_one_reflected :
    FirmlyNonexpansive T ↔ LipschitzWith 1 (reflected T) := by
  have hs (x y : H) : ‖reflected T x - reflected T y‖ ^ 2 =
      4 * ‖T x - T y‖ ^ 2 - 4 * ⟪T x - T y, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
    rw [show reflected T x - reflected T y = (2 : ℝ) • (T x - T y) - (x - y) by
      simp only [reflected, smul_sub]; abel,
      norm_sub_sq_real, norm_smul, real_inner_smul_left, Real.norm_of_nonneg (by norm_num)]
    ring
  constructor
  · intro h
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [hs]
    linarith [h x y]
  · intro h x y
    have hle : ‖reflected T x - reflected T y‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using h.dist_le_mul x y
    have hsq := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr hle
    rw [hs] at hsq
    linarith

/-- Firm nonexpansiveness is `1/2`-averagedness. -/
theorem firmlyNonexpansive_iff_isAveraged_half : FirmlyNonexpansive T ↔ IsAveraged (1 / 2) T := by
  rw [firmlyNonexpansive_iff_lipschitzWith_one_reflected]
  constructor
  · intro h
    refine ⟨by norm_num, by norm_num, reflected T, h, fun x ↦ ?_⟩
    simp only [reflected]
    module
  · rintro ⟨_, _, R, hR, h⟩
    suffices reflected T = R by rwa [this]
    ext x
    rw [reflected, h x]
    module

theorem IsAveraged.lipschitzWith_one {α : ℝ} (hT : IsAveraged α T) : LipschitzWith 1 T := by
  obtain ⟨ha, ha', R, hR, h⟩ := hT
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  simp only [NNReal.coe_one, one_mul, dist_eq_norm, h x, h y]
  rw [show (1 - α) • x + α • R x - ((1 - α) • y + α • R y) =
    (1 - α) • (x - y) + α • (R x - R y) by simp only [smul_sub]; abel]
  have hRxy : ‖R x - R y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hR.dist_le_mul x y
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ha'.le), Real.norm_of_nonneg ha.le]
  nlinarith [mul_le_mul_of_nonneg_left hRxy ha.le]

/-- Compositions of averaged maps are averaged. The coefficient here is obtained by expanding
the two convex combinations of the identity. -/
theorem IsAveraged.comp {S : H → H} {a b : ℝ} (hS : IsAveraged a S) (hT : IsAveraged b T) :
    IsAveraged (a + (1 - a) * b) (S ∘ T) := by
  have hTL := hT.lipschitzWith_one
  obtain ⟨ha0, ha1, R, hRL, hR⟩ := hS
  obtain ⟨hb0, hb1, Q, hQL, hQ⟩ := hT
  let k := (1 - a) * b
  let c := a + k
  have hk : 0 ≤ k := mul_nonneg (sub_nonneg.mpr ha1.le) hb0.le
  have hc : 0 < c := add_pos_of_pos_of_nonneg ha0 hk
  have hc1 : c < 1 := by
    have h := mul_pos (sub_pos.mpr ha1) (sub_pos.mpr hb1)
    dsimp [c, k]
    nlinarith
  let W := fun x ↦ c⁻¹ • (a • R (T x) + k • Q x)
  have hW : LipschitzWith 1 W := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    have hRxy : ‖R (T x) - R (T y)‖ ≤ ‖x - y‖ := by
      simpa [dist_eq_norm] using (hRL.comp hTL).dist_le_mul x y
    have hQxy : ‖Q x - Q y‖ ≤ ‖x - y‖ := by simpa [dist_eq_norm] using hQL.dist_le_mul x y
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, W]
    rw [← smul_sub, show a • R (T x) + k • Q x - (a • R (T y) + k • Q y) =
      a • (R (T x) - R (T y)) + k • (Q x - Q y) by simp only [smul_sub]; abel,
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc.le)]
    have hnorm := norm_add_le (a • (R (T x) - R (T y))) (k • (Q x - Q y))
    rw [norm_smul, norm_smul, Real.norm_of_nonneg ha0.le, Real.norm_of_nonneg hk] at hnorm
    calc
      _ ≤ c⁻¹ * (a * ‖x - y‖ + k * ‖x - y‖) := mul_le_mul_of_nonneg_left
        (hnorm.trans (add_le_add (mul_le_mul_of_nonneg_left hRxy ha0.le)
          (mul_le_mul_of_nonneg_left hQxy hk))) (inv_nonneg.mpr hc.le)
      _ = _ := by rw [← add_mul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  refine ⟨hc, hc1, W, hW, fun x ↦ ?_⟩
  change S (T x) = (1 - c) • x + c • W x
  rw [show c • W x = a • R (T x) + k • Q x by
    dsimp only [W]; rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]]
  calc
    S (T x) = (1 - a) • T x + a • R (T x) := hR _
    _ = (1 - a) • ((1 - b) • x + b • Q x) + a • R (T x) := by nth_rw 1 [hQ x]
    _ = _ := by dsimp [c, k]; module

end OptimizationDynamics
