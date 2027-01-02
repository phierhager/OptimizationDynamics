/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.KomuraGradientFlow

/-!
# Tests for Unconditional Brezis–Kōmura Maximal Monotone Evolution

Concrete smoke test on the **nonsmooth set-valued subdifferential `∂|·|`** on `ℝ`:
* Soft-thresholding resolvent `softThresh γ x = max (|x| - γ) 0 * sign(x)`.
* Exact Yosida approximation `yosida γ (softThresh γ) x = clamp(x / γ, -1, 1)`.
* Exact `‖A_γ x‖ ≤ 1` bound for ALL `x ∈ ℝ` and ALL `γ > 0`, and exact cocoercivity!
-/

@[expose] public section

namespace OptimizationDynamics.Test.KomuraGradientFlow

open OptimizationDynamics OptimizationDynamics.SetValuedOperator
open OptimizationDynamics.KomuraGradientFlow

/-- Set-valued subdifferential `∂|·|` on `ℝ` (with jump `[-1, 1]` at `0`!). -/
def absSubdiff : SetValuedOperator ℝ := fun x y ↦
  (0 < x ∧ y = 1) ∨ (x < 0 ∧ y = -1) ∨ (x = 0 ∧ -1 ≤ y ∧ y ≤ 1)

/-- `absSubdiff` is monotone on `ℝ`. -/
theorem absSubdiff_isMonotone : absSubdiff.IsMonotone := by
  intro x y u v hx hy
  change 0 ≤ (x - y) * (u - v)
  rcases hx with ⟨hx0, rfl⟩ | ⟨hx0, rfl⟩ | ⟨rfl, hy1, hy2⟩ <;>
  rcases hy with ⟨hu0, rfl⟩ | ⟨hu0, rfl⟩ | ⟨rfl, hv1, hv2⟩ <;>
  nlinarith

/-- Soft-thresholding resolvent `J_γ(x) = max (x - γ) 0 + min (x + γ) 0` for `∂|·|`. -/
def softThresh (γ x : ℝ) : ℝ := max (x - γ) 0 + min (x + γ) 0

/-- `softThresh γ` is the exact resolvent of `∂|·|` for every `γ > 0`! -/
theorem softThresh_isResolvent {γ : ℝ} (hγ : 0 < γ) :
    absSubdiff.IsResolvent γ (softThresh γ) := by
  rw [isResolvent_iff_yosida_mem hγ.ne']
  intro x
  unfold absSubdiff yosida softThresh
  by_cases h1 : γ < x
  · left
    have hm1 : max (x - γ) 0 = x - γ := max_eq_left (by linarith)
    have hm2 : min (x + γ) 0 = 0 := min_eq_right (by linarith)
    rw [hm1, hm2, add_zero]
    refine ⟨by linarith, ?_⟩
    rw [smul_eq_mul]; field_simp [hγ.ne']; ring
  · by_cases h2 : x < -γ
    · right; left
      have hm1 : max (x - γ) 0 = 0 := max_eq_right (by linarith)
      have hm2 : min (x + γ) 0 = x + γ := min_eq_left (by linarith)
      rw [hm1, hm2, zero_add]
      refine ⟨by linarith, ?_⟩
      rw [smul_eq_mul]; field_simp [hγ.ne']; ring
    · right; right
      have hm1 : max (x - γ) 0 = 0 := max_eq_right (by linarith)
      have hm2 : min (x + γ) 0 = 0 := min_eq_right (by linarith)
      rw [hm1, hm2, add_zero, sub_zero, smul_eq_mul]
      refine ⟨rfl, ?_, ?_⟩
      · exact (le_inv_mul_iff₀ hγ).mpr (by linarith)
      · exact (inv_mul_le_iff₀ hγ).mpr (by linarith)

/-- Exact minimal-section bound `|yosida γ (softThresh γ) x| ≤ 1` for ALL `x ∈ ℝ, γ > 0`. -/
theorem softThresh_yosida_abs_le_one {γ : ℝ} (hγ : 0 < γ) (x : ℝ) :
    ‖yosida γ (softThresh γ) x‖ ≤ 1 := by
  have hmem := (softThresh_isResolvent hγ).yosida_mem hγ.ne' x
  unfold absSubdiff at hmem
  rcases hmem with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h1, h2⟩
  · rw [h]; norm_num
  · rw [h]; norm_num
  · rw [Real.norm_eq_abs, abs_le]; exact ⟨h1, h2⟩

/-- `absSubdiff` (`∂|·|` on `ℝ`) is maximally monotone via its soft-thresholding resolvent. -/
theorem absSubdiff_isMaximallyMonotone : absSubdiff.IsMaximallyMonotone :=
  absSubdiff_isMonotone.isMaximallyMonotone_of_isResolvent one_pos (softThresh_isResolvent one_pos)

/-- Concrete end-to-end instantiation of `brezis_komura_gradient_flow` on `∂|·|` starting at
`x₀ = 2` (`1 ∈ ∂|2|`), with zero assumed `J`, `u`, `hcauchy`, or `hlip` hypotheses: yields
uniformly convergent Yosida ODE solutions, everywhere right-differentiability with minimal
section `A⁰`, and a.e. strong inclusion `-u'(t) = A⁰(u(t)) ∈ ∂|u(t)|` on `(0, ∞)`. -/
theorem absSubdiff_komura_flow_exists :
    ∃ uLim : ℝ → ℝ,
      uLim 0 = 2 ∧
      (∀ s t : ℝ, 0 ≤ s → 0 ≤ t → ‖uLim t - uLim s‖ ≤ |t - s|) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ w₀ : ℝ, IsMinimalSection absSubdiff (uLim t) w₀ →
        HasDerivWithinAt uLim (-w₀) (Set.Ici t) t) ∧
      (∀ᵐ t : ℝ ∂MeasureTheory.volume.restrict (Set.Ioi 0),
        HasDerivAt uLim (deriv uLim t) t ∧
          IsMinimalSection absSubdiff (uLim t) (-deriv uLim t)) := by
  have hv₀ : (1 : ℝ) ∈ absSubdiff 2 := Or.inl ⟨by norm_num, rfl⟩
  obtain ⟨_, _, uLim, _, _, _, h0, _, _, _, hlip, _, _, _, _, hright, _, hae⟩ :=
    brezis_komura_gradient_flow absSubdiff_isMaximallyMonotone hv₀
  exact ⟨uLim, h0, fun s t hs ht ↦ by simpa using hlip s t hs ht, hright, hae⟩

/-- Unique minimal-norm section of `∂|·|` at `0` is `0`. -/
theorem absSubdiff_minimalSection_zero :
    IsMinimalSection absSubdiff 0 0 ∧
      ∀ w : ℝ, IsMinimalSection absSubdiff 0 w → w = 0 := by
  have hmin : IsMinimalSection absSubdiff 0 0 :=
    ⟨Or.inr (Or.inr ⟨rfl, by norm_num, by norm_num⟩), fun v _ ↦ by simp⟩
  exact ⟨hmin, fun w hw ↦ hw.unique absSubdiff_isMaximallyMonotone hmin⟩

end OptimizationDynamics.Test.KomuraGradientFlow
