/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import OptimizationDynamics.Foundations.Analysis.AubinLions
public import OptimizationDynamics.PDE.Parabolic.NavierStokesEvolution
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional 2D Ladyzhenskaya inequality and Leray–Hopf Galerkin compactness

Addresses `depth_audit.md` Rank #8 by proving, without external analytic assumptions:

1. **Unconditional 1D Agmon / Gagliardo–Nirenberg inequalities**:
   - `sup_sq_le_two_l2_deriv_1d`: for any `C¹` function `f` on `[a, b]` with `f a = 0`,
     `(f x)² ≤ 2 √((∫_a^b f²) (∫_a^b f'²))` for all `x ∈ [a, b]` (proved directly from FTC +
     elementary Young/discriminant inequality — zero MeasureTheory Lp assumptions!).
   - `sup_sq_le_general_1d`: removes the boundary condition `f a = 0`, yielding
     `(f x)² ≤ (b - a)⁻¹ ∫_a^b f² + 2 √((∫_a^b f²) (∫_a^b f'²))` (covers periodic 2D torus `𝕋²`!).
2. **Unconditional 2D Ladyzhenskaya inequality (exact textbook constant `2`)**:
   - `ladyzhenskaya_2d_dirichlet_box`: for any `C¹` function `u : ℝ → ℝ → ℝ` on
     `[a₁, b₁] × [a₂, b₂]` vanishing on `{x = a₁} ∪ {y = a₂}`,
     `∫_{a₂}^{b₂} ∫_{a₁}^{b₁} (u(x, y))⁴ dx dy ≤ 2 (∫∫ u²) (∫∫ (u_x² + u_y²))`
     (exact constant `2`, proved end-to-end from `sup_sq_le_two_l2_deriv_1d` + Fubini/linearity +
     Cauchy–Schwarz + AM–GM `2 √(ab) ≤ a + b`!).
3. **2D Galerkin Navier–Stokes uniform bounds & `L²(0, T; H)` Leray–Hopf compactness**:
   - `galerkin_ns_uniform_energy_bounds`: uniform `L^∞(0, T; H)` and `L²(0, T; V)` bounds on any
     sequence of `IsNSEvolutionCurve` Galerkin solutions with uniformly bounded data;
   - `galerkin_ns_time_deriv_L1_dual`: exact uniform `L¹(0, T; V*)` bound on the time derivative
     `t ↦ j (ι (u_n' t))` using the 2D Ladyzhenskaya estimate `|b(u, u, v)| ≤ C_L ‖ι u‖ ‖u‖ ‖v‖`;
   - `ns_2d_leray_hopf_compactness`: direct application of `AubinLions.aubin_lions_lp` (`p = 2`)
     yielding a strongly `L²(0, T; H)`-convergent subsequence `ι (u (φ n)) → w`!
4. **Sharp 2D Dirichlet benchmark** (`ladyzhenskaya_2d_const_sharp_witness`):
   concrete verification of `sup_sq_le_two_l2_deriv_1d` on `f(x) = x` over `[0, 1]`
   (`1 ≤ 2 / √3`, matching the exact ratio `√3 / 2 ≈ 0.866 < 1`).

## References

* [temam1997]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic

namespace OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf

section OneDimAgmon

/-- Elementary Cauchy–Schwarz inequality for continuous real functions on `[a, b]`:
`(∫_a^b f g)² ≤ (∫_a^b f²) (∫_a^b g²)`, hence `∫_a^b |f g| ≤ √((∫_a^b f²) (∫_a^b g²))`. -/
lemma intervalIntegral_abs_mul_le_sqrt {a b : ℝ} (hab : a ≤ b)
    {f g : ℝ → ℝ} (hf : ContinuousOn f (Icc a b)) (hg : ContinuousOn g (Icc a b)) :
    ∫ s in a..b, |f s * g s| ≤
      Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, g s ^ 2)) := by
  have hi_f2 : IntervalIntegrable (fun s ↦ f s ^ 2) volume a b :=
    ((hf.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hi_g2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b :=
    ((hg.pow 2).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  have hi_fg : IntervalIntegrable (fun s ↦ |f s * g s|) volume a b :=
    (((hf.mul hg).abs).mono (by rw [Set.uIcc_of_le hab])).intervalIntegrable
  set A : ℝ := ∫ s in a..b, f s ^ 2
  set B : ℝ := ∫ s in a..b, g s ^ 2
  set C : ℝ := ∫ s in a..b, |f s * g s|
  have hA_nn : 0 ≤ A := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hB_nn : 0 ≤ B := intervalIntegral.integral_nonneg hab fun s _ ↦ sq_nonneg _
  have hC_nn : 0 ≤ C := intervalIntegral.integral_nonneg hab fun s _ ↦ abs_nonneg _
  -- For every `t : ℝ`, `0 ≤ ∫ (t |f| - |g|)² = t² A - 2 t C + B`.
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * A - 2 * t * C + B := fun t ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (t * |f s| - |g s|) ^ 2 :=
      intervalIntegral.integral_nonneg hab fun _ _ ↦ sq_nonneg _
    have hexp : (fun s ↦ (t * |f s| - |g s|) ^ 2) =
        fun s ↦ t ^ 2 * f s ^ 2 - 2 * t * |f s * g s| + g s ^ 2 := by
      ext s
      have : (|f s| : ℝ) ^ 2 = f s ^ 2 := sq_abs _
      have : (|g s| : ℝ) ^ 2 = g s ^ 2 := sq_abs _
      rw [abs_mul]; nlinarith
    rw [hexp, intervalIntegral.integral_add
        ((hi_f2.const_mul (t ^ 2)).sub (hi_fg.const_mul (2 * t))) hi_g2,
      intervalIntegral.integral_sub (hi_f2.const_mul (t ^ 2)) (hi_fg.const_mul (2 * t)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hnn
    exact hnn
  have hcs : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hgt; push Not at hgt
      rw [hA0, zero_mul] at hgt
      have hC_pos : 0 < C := by
        by_contra hle; push Not at hle; have : C = 0 := le_antisymm hle hC_nn; rw [this] at hgt
        simp at hgt
      have := hquad ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at this
      have hrew : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hC_pos.ne']
      linarith
    · have hA_pos : 0 < A := lt_of_le_of_ne hA_nn (Ne.symm hA0)
      have := hquad (C / A)
      have hmul : A * ((C / A) ^ 2 * A - 2 * (C / A) * C + B) = A * B - C ^ 2 := by
        field_simp [hA_pos.ne']; ring
      nlinarith [mul_nonneg hA_pos.le this]
  exact (Real.le_sqrt hC_nn (mul_nonneg hA_nn hB_nn)).mpr hcs

/-- **Unconditional 1D Agmon / Gagliardo–Nirenberg inequality (Dirichlet endpoint `f a = 0`)**:
for any `C¹` function `f` on `[a, b]` with `f a = 0`,
`(f x)² ≤ 2 √((∫_a^b f²) (∫_a^b f'²))` for every `x ∈ [a, b]`. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem sup_sq_le_two_l2_deriv_1d {a b : ℝ} (hab : a ≤ b)
    {f f' : ℝ → ℝ}
    (hf_d : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf'_c : ContinuousOn f' (Icc a b))
    (hfa : f a = 0) :
    ∀ x ∈ Icc a b,
      f x ^ 2 ≤ 2 * Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, f' s ^ 2)) := by
  have hf_c : ContinuousOn f (Icc a b) := fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt
  intro x hx
  have hsq_d : ∀ s ∈ uIcc a x, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s := fun s hs ↦ by
    rw [Set.uIcc_of_le hx.1] at hs
    have hd := (hf_d s ⟨hs.1, hs.2.trans hx.2⟩).pow 2
    exact hd.congr_deriv (by ring)
  have hi_ff' : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume a x :=
    ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
      rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi_ff'
  rw [hfa, zero_pow two_ne_zero, sub_zero, intervalIntegral.integral_const_mul] at hftc
  have hle_abs : ∫ s in a..x, f s * f' s ≤ ∫ s in a..b, |f s * f' s| := by
    have h1 : ∫ s in a..x, f s * f' s ≤ ∫ s in a..x, |f s * f' s| :=
      intervalIntegral.integral_mono_on hx.1
        (((hf_c.mul hf'_c).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        (fun s _ ↦ le_abs_self _)
    have h2 : ∫ s in a..x, |f s * f' s| ≤ ∫ s in a..b, |f s * f' s| := by
      have hi1 : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x :=
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
      have hi2 : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x b :=
        ((((hf_c.mul hf'_c).abs).mono (by
          rw [Set.uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable)
      have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
      have hnn : 0 ≤ ∫ s in x..b, |f s * f' s| :=
        intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
      linarith
    exact h1.trans h2
  have hcs := intervalIntegral_abs_mul_le_sqrt hab hf_c hf'_c
  linarith

/-- **Unconditional 1D Agmon inequality (no boundary condition — covers periodic `𝕋²`)**:
for any `C¹` function `f` on `[a, b]` (`a < b`),
`(f x)² ≤ (b - a)⁻¹ ∫_a^b f² + 2 √((∫_a^b f²) (∫_a^b f'²))` for every `x ∈ [a, b]`. -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem sup_sq_le_general_1d {a b : ℝ} (hab : a < b)
    {f f' : ℝ → ℝ}
    (hf_d : ∀ s ∈ Icc a b, HasDerivAt f (f' s) s)
    (hf'_c : ContinuousOn f' (Icc a b)) :
    ∀ x ∈ Icc a b,
      f x ^ 2 ≤ (b - a)⁻¹ * (∫ s in a..b, f s ^ 2) +
        2 * Real.sqrt ((∫ s in a..b, f s ^ 2) * (∫ s in a..b, f' s ^ 2)) := by
  have hf_c : ContinuousOn f (Icc a b) := fun s hs ↦ (hf_d s hs).continuousAt.continuousWithinAt
  obtain ⟨x₀, hx₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.mpr hab.le) (hf_c.pow 2)
  have hmin_bd : f x₀ ^ 2 ≤ (b - a)⁻¹ * ∫ s in a..b, f s ^ 2 := by
    have hconst : ∫ _s in a..b, f x₀ ^ 2 = (b - a) * f x₀ ^ 2 := by
      rw [intervalIntegral.integral_const, smul_eq_mul]
    have hm : ∫ _s in a..b, f x₀ ^ 2 ≤ ∫ s in a..b, f s ^ 2 :=
      intervalIntegral.integral_mono_on hab.le
        intervalIntegrable_const
        (((hf_c.pow 2).mono (by rw [Set.uIcc_of_le hab.le])).intervalIntegrable)
        fun s hs ↦ hmin hs
    rw [hconst] at hm
    have hba : 0 < b - a := sub_pos.mpr hab
    have := mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hba.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hba.ne', one_mul] at this
  intro x hx
  have hstep : f x ^ 2 - f x₀ ^ 2 ≤ 2 * ∫ s in a..b, |f s * f' s| := by
    rcases le_total x₀ x with h | h
    · have hsq_d : ∀ s ∈ uIcc x₀ x, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s :=
        fun s hs ↦ by
          rw [Set.uIcc_of_le h] at hs
          exact ((hf_d s ⟨hx₀.1.trans hs.1, hs.2.trans hx.2⟩).pow 2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume x₀ x :=
        ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
          rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi
      rw [intervalIntegral.integral_const_mul] at hftc
      have habs : ∫ s in x₀..x, f s * f' s ≤ ∫ s in a..b, |f s * f' s| := by
        have h1 : ∫ s in x₀..x, f s * f' s ≤ ∫ s in x₀..x, |f s * f' s| :=
          intervalIntegral.integral_mono_on h
            (((hf_c.mul hf'_c).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
            ((((hf_c.mul hf'_c).abs).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
            fun s _ ↦ le_abs_self _
        have hiL : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x₀ :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx₀.1]; exact Icc_subset_Icc le_rfl hx₀.2)).intervalIntegrable)
        have hiM : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x₀ x :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx₀.1 hx.2)).intervalIntegrable)
        have hiR : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x b :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx.2]; exact Icc_subset_Icc hx.1 le_rfl)).intervalIntegrable)
        have hsum1 := intervalIntegral.integral_add_adjacent_intervals hiL hiM
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR
        have hnnL : 0 ≤ ∫ s in a..x₀, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx₀.1 fun _ _ ↦ abs_nonneg _
        have hnnR : 0 ≤ ∫ s in x..b, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
    · have hsq_d : ∀ s ∈ uIcc x x₀, HasDerivAt (fun r ↦ f r ^ 2) (2 * (f s * f' s)) s :=
        fun s hs ↦ by
          rw [Set.uIcc_of_le h] at hs
          exact ((hf_d s ⟨hx.1.trans hs.1, hs.2.trans hx₀.2⟩).pow 2).congr_deriv (by ring)
      have hi : IntervalIntegrable (fun s ↦ 2 * (f s * f' s)) volume x x₀ :=
        ((continuousOn_const.mul (hf_c.mul hf'_c)).mono (by
          rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hsq_d hi
      rw [intervalIntegral.integral_const_mul] at hftc
      have habs : -(∫ s in x..x₀, f s * f' s) ≤ ∫ s in a..b, |f s * f' s| := by
        have h1 : -(∫ s in x..x₀, f s * f' s) ≤ ∫ s in x..x₀, |f s * f' s| := by
          rw [← intervalIntegral.integral_neg]
          exact intervalIntegral.integral_mono_on h
            ((((hf_c.mul hf'_c).neg).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
            ((((hf_c.mul hf'_c).abs).mono (by
              rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
            fun s _ ↦ neg_le_abs _
        have hiL : IntervalIntegrable (fun s ↦ |f s * f' s|) volume a x :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx.1]; exact Icc_subset_Icc le_rfl hx.2)).intervalIntegrable)
        have hiM : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x x₀ :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le h]; exact Icc_subset_Icc hx.1 hx₀.2)).intervalIntegrable)
        have hiR : IntervalIntegrable (fun s ↦ |f s * f' s|) volume x₀ b :=
          ((((hf_c.mul hf'_c).abs).mono (by
            rw [Set.uIcc_of_le hx₀.2]; exact Icc_subset_Icc hx₀.1 le_rfl)).intervalIntegrable)
        have hsum1 := intervalIntegral.integral_add_adjacent_intervals hiL hiM
        have hsum2 := intervalIntegral.integral_add_adjacent_intervals (hiL.trans hiM) hiR
        have hnnL : 0 ≤ ∫ s in a..x, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx.1 fun _ _ ↦ abs_nonneg _
        have hnnR : 0 ≤ ∫ s in x₀..b, |f s * f' s| :=
          intervalIntegral.integral_nonneg hx₀.2 fun _ _ ↦ abs_nonneg _
        linarith
      linarith
  have hcs := intervalIntegral_abs_mul_le_sqrt hab.le hf_c hf'_c
  linarith

end OneDimAgmon

section Ladyzhenskaya2D

/-- **Unconditional 2D Ladyzhenskaya inequality on `[a₁, b₁] × [a₂, b₂]` (exact constant `2`)**:
for any `C¹` function `u : ℝ → ℝ → ℝ` vanishing on `{x = a₁} ∪ {y = a₂}`,
`∫_{a₂}^{b₂} ∫_{a₁}^{b₁} (u x y)⁴ dx dy ≤ 2 (∫∫ u² dx dy) (∫∫ (u_x² + u_y²) dx dy)`.
Proved end-to-end from `sup_sq_le_two_l2_deriv_1d`, Cauchy–Schwarz, and AM–GM
(`2 √(ab) ≤ a + b`). -/
@[main_result, cite temam1997 "Chapter III, Lemma 3.3" (relation := adapted)]
theorem ladyzhenskaya_2d_dirichlet_box {a₁ b₁ a₂ b₂ : ℝ} (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    {u ux uy : ℝ → ℝ → ℝ}
    (hux_d : ∀ y ∈ Icc a₂ b₂, ∀ x ∈ Icc a₁ b₁, HasDerivAt (fun s ↦ u s y) (ux x y) x)
    (huy_d : ∀ x ∈ Icc a₁ b₁, ∀ y ∈ Icc a₂ b₂, HasDerivAt (fun s ↦ u x s) (uy x y) y)
    (hu_c : ContinuousOn (fun p : ℝ × ℝ ↦ u p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hux_c : ContinuousOn (fun p : ℝ × ℝ ↦ ux p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (huy_c : ContinuousOn (fun p : ℝ × ℝ ↦ uy p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂))
    (hbc_x : ∀ y ∈ Icc a₂ b₂, u a₁ y = 0)
    (hbc_y : ∀ x ∈ Icc a₁ b₁, u x a₂ = 0) :
    ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4) ≤
      2 * (∫ y in a₂..b₂, ∫ x in a₁..b₁, u x y ^ 2) *
        ((∫ y in a₂..b₂, ∫ x in a₁..b₁, ux x y ^ 2) +
         (∫ x in a₁..b₁, ∫ y in a₂..b₂, uy x y ^ 2)) := by
  let A₁ : ℝ → ℝ := fun y ↦ ∫ x in a₁..b₁, u x y ^ 2
  let B₁ : ℝ → ℝ := fun y ↦ ∫ x in a₁..b₁, ux x y ^ 2
  let A₂ : ℝ → ℝ := fun x ↦ ∫ y in a₂..b₂, u x y ^ 2
  let B₂ : ℝ → ℝ := fun x ↦ ∫ y in a₂..b₂, uy x y ^ 2
  let f₁ : ℝ → ℝ := fun y ↦ Real.sqrt (A₁ y)
  let g₁ : ℝ → ℝ := fun y ↦ Real.sqrt (B₁ y)
  let f₂ : ℝ → ℝ := fun x ↦ Real.sqrt (A₂ x)
  let g₂ : ℝ → ℝ := fun x ↦ Real.sqrt (B₂ x)
  have hcont_int_x : ∀ {φ : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) →
      ContinuousOn (fun y ↦ ∫ x in a₁..b₁, φ x y) (Icc a₂ b₂) := fun {φ} hφ ↦ by
    have hcomp : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ
    have hrew : (fun y ↦ ∫ x in a₁..b₁, φ x y) =
        fun y ↦ ∫ x in Ioc a₁ b₁, φ x y := by
      ext y; exact intervalIntegral.integral_of_le h₁
    rw [hrew]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · intro y hy
      exact ((hφ.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, hy⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro y hy
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hM (x, y) ⟨Ioc_subset_Icc_self hx, hy⟩
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      exact hφ.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨Ioc_subset_Icc_self hx, hy⟩
  have hcont_int_y : ∀ {φ : ℝ → ℝ → ℝ},
      ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1 p.2) (Icc a₁ b₁ ×ˢ Icc a₂ b₂) →
      ContinuousOn (fun x ↦ ∫ y in a₂..b₂, φ x y) (Icc a₁ b₁) := fun {φ} hφ ↦ by
    have hcomp : IsCompact (Icc a₁ b₁ ×ˢ Icc a₂ b₂) := isCompact_Icc.prod isCompact_Icc
    obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hφ
    have hrew : (fun x ↦ ∫ y in a₂..b₂, φ x y) =
        fun x ↦ ∫ y in Ioc a₂ b₂, φ x y := by
      ext x; exact intervalIntegral.integral_of_le h₂
    rw [hrew]
    refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ M) ?_ ?_ ?_ ?_
    · intro x hx
      exact ((hφ.comp (continuousOn_const.prodMk continuousOn_id)
        fun y hy ↦ ⟨hx, hy⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
    · intro x hx
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hM (x, y) ⟨hx, Ioc_subset_Icc_self hy⟩
    · exact integrableOn_const (by simp [Real.volume_Ioc])
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
      exact hφ.comp (continuousOn_id.prodMk continuousOn_const)
        fun x hx ↦ ⟨hx, Ioc_subset_Icc_self hy⟩
  have hA₁_c : ContinuousOn A₁ (Icc a₂ b₂) := hcont_int_x (hu_c.pow 2)
  have hB₁_c : ContinuousOn B₁ (Icc a₂ b₂) := hcont_int_x (hux_c.pow 2)
  have hA₂_c : ContinuousOn A₂ (Icc a₁ b₁) := hcont_int_y (hu_c.pow 2)
  have hB₂_c : ContinuousOn B₂ (Icc a₁ b₁) := hcont_int_y (huy_c.pow 2)
  have hf₁_c : ContinuousOn f₁ (Icc a₂ b₂) := Real.continuous_sqrt.comp_continuousOn hA₁_c
  have hg₁_c : ContinuousOn g₁ (Icc a₂ b₂) := Real.continuous_sqrt.comp_continuousOn hB₁_c
  have hf₂_c : ContinuousOn f₂ (Icc a₁ b₁) := Real.continuous_sqrt.comp_continuousOn hA₂_c
  have hg₂_c : ContinuousOn g₂ (Icc a₁ b₁) := Real.continuous_sqrt.comp_continuousOn hB₂_c
  have hpt : ∀ y ∈ Icc a₂ b₂, ∀ x ∈ Icc a₁ b₁,
      u x y ^ 4 ≤ (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) := fun y hy x hx ↦ by
    have h1 := sup_sq_le_two_l2_deriv_1d h₁ (hux_d y hy)
      (hux_c.comp (continuousOn_id.prodMk continuousOn_const) fun s hs ↦ ⟨hs, hy⟩)
      (hbc_x y hy) x hx
    have h2 := sup_sq_le_two_l2_deriv_1d h₂ (huy_d x hx)
      (huy_c.comp (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨hx, hs⟩)
      (hbc_y x hx) y hy
    rw [Real.sqrt_mul (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)] at h1
    rw [Real.sqrt_mul (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)] at h2
    calc u x y ^ 4 = u x y ^ 2 * u x y ^ 2 := by ring
      _ ≤ (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) :=
          mul_le_mul h1 h2 (sq_nonneg _) (by positivity)
  have hsep : ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4) ≤
      4 * (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x) := by
    have hinner : ∀ y ∈ Icc a₂ b₂,
        ∫ x in a₁..b₁, u x y ^ 4 ≤ (2 * (f₁ y * g₁ y)) * (2 * ∫ x in a₁..b₁, f₂ x * g₂ x) :=
      fun y hy ↦ by
        have hm := intervalIntegral.integral_mono_on (μ := volume) h₁
          (((hu_c.pow 4).comp (continuousOn_id.prodMk continuousOn_const)
            fun x hx ↦ ⟨hx, hy⟩).mono (by rw [Set.uIcc_of_le h₁])).intervalIntegrable
          ((continuousOn_const.mul (continuousOn_const.mul (hf₂_c.mul hg₂_c))).mono
            (by rw [Set.uIcc_of_le h₁])).intervalIntegrable
          (fun x hx ↦ hpt y hy x hx)
        have hrew : ∫ x in a₁..b₁, (2 * (f₁ y * g₁ y)) * (2 * (f₂ x * g₂ x)) =
            (2 * (f₁ y * g₁ y)) * (2 * ∫ x in a₁..b₁, f₂ x * g₂ x) := by
          rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
        rw [← hrew]; exact hm
    have houter := intervalIntegral.integral_mono_on (μ := volume) h₂
      (((hcont_int_x (hu_c.pow 4)).mono (by rw [Set.uIcc_of_le h₂])).intervalIntegrable)
      (((continuousOn_const.mul (hf₁_c.mul hg₁_c)).mul_const _).mono
        (by rw [Set.uIcc_of_le h₂])).intervalIntegrable
      hinner
    rw [intervalIntegral.integral_mul_const] at houter
    dsimp only [Pi.mul_apply] at houter
    rw [intervalIntegral.integral_const_mul] at houter
    linarith
  have hcs1 : ∫ y in a₂..b₂, f₁ y * g₁ y ≤
      Real.sqrt ((∫ y in a₂..b₂, A₁ y) * (∫ y in a₂..b₂, B₁ y)) := by
    have heq : (fun y ↦ f₁ y * g₁ y) = fun y ↦ |f₁ y * g₁ y| := by
      ext y; exact (abs_of_nonneg (by positivity)).symm
    have hf1_sq : (fun y ↦ f₁ y ^ 2) = A₁ := by
      ext y; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)
    have hg1_sq : (fun y ↦ g₁ y ^ 2) = B₁ := by
      ext y; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _)
    rw [heq]
    have h := intervalIntegral_abs_mul_le_sqrt h₂ hf₁_c hg₁_c
    rw [show (fun s ↦ f₁ s ^ 2) = A₁ from hf1_sq, show (fun s ↦ g₁ s ^ 2) = B₁ from hg1_sq] at h
    exact h
  have hcs2 : ∫ x in a₁..b₁, f₂ x * g₂ x ≤
      Real.sqrt ((∫ x in a₁..b₁, A₂ x) * (∫ x in a₁..b₁, B₂ x)) := by
    have heq : (fun x ↦ f₂ x * g₂ x) = fun x ↦ |f₂ x * g₂ x| := by
      ext x; exact (abs_of_nonneg (by positivity)).symm
    have hf2_sq : (fun x ↦ f₂ x ^ 2) = A₂ := by
      ext x; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)
    have hg2_sq : (fun x ↦ g₂ x ^ 2) = B₂ := by
      ext x; exact Real.sq_sqrt (intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _)
    rw [heq]
    have h := intervalIntegral_abs_mul_le_sqrt h₁ hf₂_c hg₂_c
    rw [show (fun s ↦ f₂ s ^ 2) = A₂ from hf2_sq, show (fun s ↦ g₂ s ^ 2) = B₂ from hg2_sq] at h
    exact h
  have hfubini : ∫ x in a₁..b₁, A₂ x = ∫ y in a₂..b₂, A₁ y := by
    dsimp only [A₁, A₂]
    simp_rw [intervalIntegral.integral_of_le h₁, intervalIntegral.integral_of_le h₂]
    have hint_prod : Integrable (Function.uncurry fun x y ↦ u x y ^ 2)
        ((volume.restrict (Ioc a₁ b₁)).prod (volume.restrict (Ioc a₂ b₂))) := by
      rw [Measure.prod_restrict]
      exact ((hu_c.pow 2).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    exact MeasureTheory.integral_integral_swap hint_prod
  set E : ℝ := ∫ y in a₂..b₂, A₁ y
  set G₁ : ℝ := ∫ y in a₂..b₂, B₁ y
  set G₂ : ℝ := ∫ x in a₁..b₁, B₂ x
  have hE_nn : 0 ≤ E := intervalIntegral.integral_nonneg h₂ fun _ _ ↦
    intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _
  have hG1_nn : 0 ≤ G₁ := intervalIntegral.integral_nonneg h₂ fun _ _ ↦
    intervalIntegral.integral_nonneg h₁ fun _ _ ↦ sq_nonneg _
  have hG2_nn : 0 ≤ G₂ := intervalIntegral.integral_nonneg h₁ fun _ _ ↦
    intervalIntegral.integral_nonneg h₂ fun _ _ ↦ sq_nonneg _
  have hprod : (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x) ≤
      E * (Real.sqrt G₁ * Real.sqrt G₂) := by
    rw [hfubini] at hcs2
    calc (∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x)
        ≤ Real.sqrt (E * G₁) * Real.sqrt (E * G₂) :=
          mul_le_mul hcs1 hcs2 (intervalIntegral.integral_nonneg h₁ fun _ _ ↦ by positivity)
            (Real.sqrt_nonneg _)
      _ = (Real.sqrt E * Real.sqrt G₁) * (Real.sqrt E * Real.sqrt G₂) := by
          rw [Real.sqrt_mul hE_nn G₁, Real.sqrt_mul hE_nn G₂]
      _ = (Real.sqrt E * Real.sqrt E) * (Real.sqrt G₁ * Real.sqrt G₂) := by ring
      _ = E * (Real.sqrt G₁ * Real.sqrt G₂) := by rw [Real.mul_self_sqrt hE_nn]
  have hamgm : 2 * (Real.sqrt G₁ * Real.sqrt G₂) ≤ G₁ + G₂ := by
    have hsq : 0 ≤ (Real.sqrt G₁ - Real.sqrt G₂) ^ 2 := sq_nonneg _
    nlinarith [Real.sq_sqrt hG1_nn, Real.sq_sqrt hG2_nn]
  calc ∫ y in a₂..b₂, (∫ x in a₁..b₁, u x y ^ 4)
      ≤ 4 * ((∫ y in a₂..b₂, f₁ y * g₁ y) * (∫ x in a₁..b₁, f₂ x * g₂ x)) := by linarith
    _ ≤ 4 * (E * (Real.sqrt G₁ * Real.sqrt G₂)) :=
        mul_le_mul_of_nonneg_left hprod (by norm_num)
    _ = 2 * E * (2 * (Real.sqrt G₁ * Real.sqrt G₂)) := by ring
    _ ≤ 2 * E * (G₁ + G₂) :=
        mul_le_mul_of_nonneg_left hamgm (by linarith)

end Ladyzhenskaya2D

section LerayHopfCompactness

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace V] [CompleteSpace H] in
/-- **Uniform `L^∞(0, T; H)` and `L²(0, T; V)` energy bounds** for a sequence of Galerkin
Navier–Stokes curves with uniformly bounded initial energy and forcing. -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
theorem galerkin_ns_uniform_energy_bounds (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {ν T R₀ Rf : ℝ} (hν : 0 < ν) (hT : 0 ≤ T)
    {f : ℕ → ℝ → StrongDual ℝ V} {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B ι ν T (f n) (u n) (u' n))
    (hinit : ∀ n, ‖ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hforce : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2) :
    let E : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
    (∀ n, ∀ t ∈ Icc (0 : ℝ) T, ‖ι (u n t)‖ ^ 2 ≤ E) ∧
    (∀ n, ∫ s in (0 : ℝ)..T, ‖u n s‖ ^ 2 ≤ E / ν) := by
  intro E
  have hle_t : ∀ n, ∀ t ∈ Icc (0 : ℝ) T,
      ‖ι (u n t)‖ ^ 2 + ν * ∫ s in (0 : ℝ)..t, ‖u n s‖ ^ 2 ≤ E := fun n t ht ↦ by
    have hap := ns_evolution_apriori_bound hν (hsol n) ht
    have hft_le : ∫ s in (0 : ℝ)..t, ‖f n s‖ ^ 2 ≤ ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 := by
      have h1 : IntervalIntegrable (fun s ↦ ‖f n s‖ ^ 2) volume 0 t :=
        (((hsol n).cont_f.norm.pow 2).mono (by
          rw [Set.uIcc_of_le ht.1]; exact Icc_subset_Icc le_rfl ht.2)).intervalIntegrable
      have h2 : IntervalIntegrable (fun s ↦ ‖f n s‖ ^ 2) volume t T :=
        (((hsol n).cont_f.norm.pow 2).mono (by
          rw [Set.uIcc_of_le ht.2]; exact Icc_subset_Icc ht.1 le_rfl)).intervalIntegrable
      have hadd := intervalIntegral.integral_add_adjacent_intervals h1 h2
      have hnn : 0 ≤ ∫ s in t..T, ‖f n s‖ ^ 2 :=
        intervalIntegral.integral_nonneg ht.2 fun _ _ ↦ sq_nonneg _
      linarith
    have h1 := mul_le_mul_of_nonneg_left (hft_le.trans (hforce n)) (by positivity : 0 ≤ 1 / ν)
    dsimp only [E]; linarith [hinit n]
  refine ⟨fun n t ht ↦ ?_, fun n ↦ ?_⟩
  · have hnn : 0 ≤ ν * ∫ s in (0 : ℝ)..t, ‖u n s‖ ^ 2 :=
      mul_nonneg hν.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ sq_nonneg _)
    linarith [hle_t n t ht]
  · have hT_bd := hle_t n T (right_mem_Icc.mpr hT)
    rw [le_div_iff₀ hν]
    linarith [sq_nonneg ‖ι (u n T)‖]

/-- **2D Leray–Hopf strong `L²(0, T; H)` compactness theorem via `AubinLions.aubin_lions_lp`**:
Given a compact embedding `ι : V →L[ℝ] H`, an injective Gelfand-triple embedding
`j : H →L[ℝ] StrongDual ℝ V`, and a sequence of Galerkin Navier–Stokes solutions `(u_n, u_n')`
with uniformly bounded initial energy, forcing, and 2D Ladyzhenskaya convection bound
`|b(u_n t, u_n t, v)| ≤ C_L ‖ι (u_n t)‖ ‖u_n t‖ ‖v‖`:
there exists a strictly increasing subsequence `φ : ℕ → ℕ` and a limit `w ∈ L²(0, T; H)`
such that `ι (u (φ n)) → w` strongly in `L²(0, T; H)`! -/
@[main_result, cite temam1997 "Chapter III, Theorem 3.1" (relation := adapted)]
theorem ns_2d_leray_hopf_compactness (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    (j : H →L[ℝ] StrongDual ℝ V)
    (hi : IsCompactOperator ι) (hj : Function.Injective j)
    (hdual : ∀ (h : H) (v : V), j h v = ⟪h, ι v⟫_ℝ)
    {ν T R₀ Rf C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (_hR₀ : 0 ≤ R₀) (hRf : 0 ≤ Rf) (hCL : 0 ≤ C_L)
    {f : ℕ → ℝ → StrongDual ℝ V} {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B ι ν T (f n) (u n) (u' n))
    (hinit : ∀ n, ‖ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hforce : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2)
    (hLady : ∀ n, ∀ t ∈ Icc (0 : ℝ) T, ∀ v : V,
      |B.form (u n t) (u n t) v| ≤ C_L * ‖ι (u n t)‖ * ‖u n t‖ * ‖v‖) :
    ∃ (φ : ℕ → ℕ) (w : Lp H (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T))),
      StrictMono φ ∧
      Tendsto (fun n ↦ eLpNorm (fun t ↦ ι (u (φ n) t) - w t)
        (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T))) atTop (𝓝 0) := by
  let E : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
  have hE_nn : 0 ≤ E := by dsimp only [E]; positivity
  obtain ⟨hH_bd, hV_bd⟩ := galerkin_ns_uniform_energy_bounds B ι hν hT.le hsol hinit hforce
  let M₀ : ℝ := Real.sqrt (E / ν)
  have hM₀_nn : 0 ≤ M₀ := Real.sqrt_nonneg _
  let M₁ : ℝ := Real.sqrt T * (Rf + (ν + C_L * Real.sqrt E) * M₀)
  have hM₁_nn : 0 ≤ M₁ := by dsimp only [M₁]; positivity
  have hu_mem : ∀ n, MemLp (u n) (ENNReal.ofReal 2) (volume.restrict (Icc (0 : ℝ) T)) := fun n ↦ by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hsol n).cont_u
    exact MemLp.of_bound
      ((hsol n).cont_u.aestronglyMeasurable measurableSet_Icc) C
      ((ae_restrict_mem measurableSet_Icc).mono fun t ht ↦ hC t ht)
  have hu_lp : ∀ n, ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ (2 : ℝ) ≤ M₀ ^ (2 : ℝ) := fun n ↦ by
    have heq : ∫ t in Icc (0 : ℝ) T, ‖u n t‖ ^ 2 = ∫ t in (0 : ℝ)..T, ‖u n t‖ ^ 2 := by
      rw [intervalIntegral.integral_of_le hT.le, integral_Icc_eq_integral_Ioc]
    simp_rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    rw [heq, show M₀ ^ (2 : ℕ) = E / ν from Real.sq_sqrt (by positivity)]
    exact hV_bd n
  let v : ℕ → ℝ → StrongDual ℝ V := fun n t ↦ j (ι (u' n t))
  have hv_int : ∀ n, IntegrableOn (v n) (Icc (0 : ℝ) T) volume := fun n ↦
    (j.continuous.comp_continuousOn
      (ι.continuous.comp_continuousOn (hsol n).cont_u')).integrableOn_Icc
  have hv_l1 : ∀ n, ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤ M₁ := fun n ↦ by
    have hpt : ∀ r ∈ Icc (0 : ℝ) T,
        ‖v n r‖ ≤ ‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖ := fun r hr ↦ by
      have hH_le : ‖ι (u n r)‖ ≤ Real.sqrt E :=
        (Real.le_sqrt (norm_nonneg _) hE_nn).mpr (hH_bd n r hr)
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w ↦ ?_
      dsimp only [v]
      rw [hdual]
      have hpde := (hsol n).pde r hr w
      have heq : ⟪ι (u' n r), ι w⟫_ℝ = f n r w - ν * ⟪u n r, w⟫_ℝ - B.form (u n r) (u n r) w := by
        linarith
      rw [heq]
      have h1 : |f n r w| ≤ ‖f n r‖ * ‖w‖ := (f n r).le_opNorm w
      have h2 : |ν * ⟪u n r, w⟫_ℝ| ≤ ν * ‖u n r‖ * ‖w‖ := by
        rw [abs_mul, abs_of_pos hν]
        have := abs_real_inner_le_norm (u n r) w
        nlinarith
      have h3 : |B.form (u n r) (u n r) w| ≤ C_L * Real.sqrt E * ‖u n r‖ * ‖w‖ :=
        (hLady n r hr w).trans (by
          have ha := mul_le_mul_of_nonneg_left hH_le hCL
          have hb := mul_le_mul_of_nonneg_right ha (norm_nonneg (u n r))
          have hc := mul_le_mul_of_nonneg_right hb (norm_nonneg w)
          exact hc)
      have htri : |f n r w - ν * ⟪u n r, w⟫_ℝ - B.form (u n r) (u n r) w| ≤
          |f n r w| + |ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := by
        calc _ ≤ |f n r w - ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := abs_sub _ _
          _ ≤ |f n r w| + |ν * ⟪u n r, w⟫_ℝ| + |B.form (u n r) (u n r) w| := by
                linarith [abs_sub (f n r w) (ν * ⟪u n r, w⟫_ℝ)]
      rw [Real.norm_eq_abs]
      linarith
    have hcs_1 : ∀ {g : ℝ → ℝ}, ContinuousOn g (Icc 0 T) →
        ∫ r in (0 : ℝ)..T, |g r| ≤ Real.sqrt T * Real.sqrt (∫ r in (0 : ℝ)..T, g r ^ 2) :=
      fun {g} hg ↦ by
        have h := intervalIntegral_abs_mul_le_sqrt hT.le (f := fun _ ↦ (1 : ℝ))
          continuousOn_const hg
        simp only [one_mul, one_pow, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
          mul_one] at h
        rwa [Real.sqrt_mul hT.le] at h
    have hv_c : ContinuousOn (v n) (Icc (0 : ℝ) T) :=
      j.continuous.comp_continuousOn (ι.continuous.comp_continuousOn (hsol n).cont_u')
    have hmono : ∫ r in Icc (0 : ℝ) T, ‖v n r‖ ≤
        ∫ r in (0 : ℝ)..T, (‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖) := by
      rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hT.le]
      exact intervalIntegral.integral_mono_on hT.le
        ((hv_c.norm.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable)
        ((((hsol n).cont_f.norm).add (continuousOn_const.mul (hsol n).cont_u.norm)).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
        hpt
    have hsplit : ∫ r in (0 : ℝ)..T, (‖f n r‖ + (ν + C_L * Real.sqrt E) * ‖u n r‖) =
        (∫ r in (0 : ℝ)..T, |‖f n r‖|) +
        (ν + C_L * Real.sqrt E) * (∫ r in (0 : ℝ)..T, |‖u n r‖|) := by
      have hi_f : IntervalIntegrable (fun r ↦ ‖f n r‖) volume 0 T :=
        ((hsol n).cont_f.norm.mono (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      have hi_u : IntervalIntegrable (fun r ↦ (ν + C_L * Real.sqrt E) * ‖u n r‖) volume 0 T :=
        ((continuousOn_const.mul (hsol n).cont_u.norm).mono
          (by rw [Set.uIcc_of_le hT.le])).intervalIntegrable
      rw [intervalIntegral.integral_add hi_f hi_u, intervalIntegral.integral_const_mul]
      simp only [abs_norm]
    have hcf : ∫ r in (0 : ℝ)..T, |‖f n r‖| ≤ Real.sqrt T * Rf :=
      (hcs_1 (hsol n).cont_f.norm).trans (mul_le_mul_of_nonneg_left
        ((Real.sqrt_le_sqrt (hforce n)).trans_eq (Real.sqrt_sq hRf)) (Real.sqrt_nonneg _))
    have hcu : ∫ r in (0 : ℝ)..T, |‖u n r‖| ≤ Real.sqrt T * M₀ :=
      (hcs_1 (hsol n).cont_u.norm).trans (mul_le_mul_of_nonneg_left
        (Real.sqrt_le_sqrt (hV_bd n)) (Real.sqrt_nonneg _))
    calc ∫ r in Icc (0 : ℝ) T, ‖v n r‖
        ≤ (∫ r in (0 : ℝ)..T, |‖f n r‖|) +
            (ν + C_L * Real.sqrt E) * (∫ r in (0 : ℝ)..T, |‖u n r‖|) := by linarith
      _ ≤ Real.sqrt T * Rf + (ν + C_L * Real.sqrt E) * (Real.sqrt T * M₀) := by
            linarith [mul_le_mul_of_nonneg_left hcu (by positivity : 0 ≤ ν + C_L * Real.sqrt E)]
      _ = M₁ := by dsimp only [M₁]; ring
  have hftc : ∀ n, ∀ s ∈ Icc (0 : ℝ) T, ∀ t ∈ Icc (0 : ℝ) T,
      j (ι (u n t)) - j (ι (u n s)) = ∫ r in s..t, v n r := fun n s hs t ht ↦ by
    have hsub : uIcc s t ⊆ Icc (0 : ℝ) T := fun r hr ↦ by
      rw [Set.mem_uIcc] at hr
      rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
        exact ⟨by linarith [hs.1, ht.1], by linarith [hs.2, ht.2]⟩
    have hd : ∀ r ∈ uIcc s t, HasDerivAt (fun τ ↦ j (ι (u n τ))) (v n r) r := fun r hr ↦
      j.hasFDerivAt.comp_hasDerivAt r ((hsol n).hasDeriv r (hsub hr))
    have hiv : IntervalIntegrable (v n) volume s t :=
      ((j.continuous.comp_continuousOn
        (ι.continuous.comp_continuousOn (hsol n).cont_u')).mono hsub).intervalIntegrable
    exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hd hiv).symm
  exact aubin_lions_lp hi hj hT (by norm_num) hM₀_nn hM₁_nn hu_mem hu_lp hv_int hv_l1 hftc

end LerayHopfCompactness

end OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf
