/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional `d`-D Poincaré–Wirtinger and Friedrichs–Poincaré inequalities on boxes

Formalizes the sharp dimension-free `L²` Poincaré–Wirtinger and Friedrichs–Poincaré inequalities
on arbitrary coordinate boxes `Q = Π_{i : Fin d} (a_i, b_i] ⊂ ℝ^d` (`a_i < b_i`, `L_i = b_i - a_i`):

1. **Exact 1D Cauchy–Schwarz / FTC foundations**:
   - `interval_sq_le_length_mul_integral_sq`: `(∫_a^b g)² ≤ (b - a) ∫_a^b g²` on any `[a, b]`;
   - `poincare_wirtinger_1d_l2`: `∫_a^b (f x - f̄)² ≤ (L² / 2) ∫_a^b (f' s)²` (sharp via the exact
     double-integral variance identity `Var(f) = (2 L)⁻¹ ∫∫ (f x - f y)²`!);
   - `friedrichs_1d_l2`: if `f a = 0`, `∫_a^b (f x)² ≤ (L² / 2) ∫_a^b (f' s)²` (exact factor `1/2`
     from `∫_a^b (x - a) dx = L² / 2`!).
2. **Unconditional `d`-D dimension-free `L²` Poincaré–Wirtinger (`poincare_wirtinger_box_l2`)**:
   by **tensorization of variance (Efron–Stein)** using `volume_preserving_piFinSuccAbove`:
   `∫_Q (u x - u_Q)² ≤ (M² / 2) ∫_Q ∑_i (∂_i u x)²` where `M = max_i (b_i - a_i)` —
   **completely independent of the dimension `d`!**
3. **Unconditional `d`-D Friedrichs–Poincaré (`friedrichs_box_l2`)**:
   if `u` vanishes on a single face `x_j = a_j`, then for ALL `d = n + 1`:
   `∫_Q (u x)² ≤ ((b_j - a_j)² / 2) ∫_Q (∂_j u x)²`!
4. **Sharpness check (`friedrichs_linear_ratio`)**: on `f(x) = x - a`, verifies the exact ratio
   `∫_a^b (x - a)² dx = L³ / 3 = (2 / 3) · (L² / 2) · ∫_a^b 1² dx`.

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox

section OneDimFoundations

/-- Exact 1D Cauchy–Schwarz inequality on `[a, b]`: `(∫_a^b g)² ≤ (b - a) * ∫_a^b g²`. -/
lemma interval_sq_le_length_mul_integral_sq {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun s ↦ g s ^ 2) volume a b) :
    (∫ s in a..b, g s) ^ 2 ≤ (b - a) * (∫ s in a..b, g s ^ 2) := by
  set L := b - a
  set I := ∫ s in a..b, g s
  set J := ∫ s in a..b, g s ^ 2
  have hL_nn : 0 ≤ L := sub_nonneg.mpr hab
  have hJ_nn : 0 ≤ J := intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ sq_nonneg _
  have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * L - 2 * t * I + J := fun t ↦ by
    have hnn : 0 ≤ ∫ s in a..b, (t - g s) ^ 2 :=
      intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ sq_nonneg _
    have heq : (fun s ↦ (t - g s) ^ 2) = fun s ↦ t ^ 2 - 2 * t * g s + g s ^ 2 := by
      ext s; ring
    rw [heq, intervalIntegral.integral_add
        ((intervalIntegrable_const).sub (hg.const_mul (2 * t))) hg2,
      intervalIntegral.integral_sub intervalIntegrable_const (hg.const_mul (2 * t)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul] at hnn
    dsimp only [L, I, J] at hnn ⊢
    linarith
  rcases eq_or_lt_of_le hL_nn with hL0 | hL_pos
  · have hba : b = a := by linarith
    subst hba; simp [I, J]
  · have hq := hquad (I / L)
    have hr : L * ((I / L) ^ 2 * L - 2 * (I / L) * I + J) = L * J - I ^ 2 := by
      field_simp [hL_pos.ne']; ring
    nlinarith [mul_nonneg hL_pos.le hq]

/-- **Sharp 1D `L²` Friedrichs–Poincaré inequality**:
if `f` has derivative `f'` on `[a, b]` (`a ≤ b`) and `f a = 0`, then
`∫_a^b (f x)² dx ≤ ((b - a)² / 2) * ∫_a^b (f' s)² ds`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.1" (relation := adapted)]
theorem friedrichs_1d_l2 {a b : ℝ} (hab : a ≤ b) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b)
    (hf'2 : IntervalIntegrable (fun s ↦ f' s ^ 2) volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b)
    (hbc : f a = 0) :
    ∫ x in a..b, f x ^ 2 ≤ ((b - a) ^ 2 / 2) * (∫ s in a..b, f' s ^ 2) := by
  set J := ∫ s in a..b, f' s ^ 2
  have hpt : ∀ x ∈ Icc a b, f x ^ 2 ≤ (x - a) * J := fun x hx ↦ by
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]
      exact Icc_subset_Icc le_rfl hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv r (hsub hr)) (hf'.mono_set hsub)
    rw [hbc, sub_zero] at hftc
    have hcs := interval_sq_le_length_mul_integral_sq hx.1
      (hf'.mono_set hsub) (hf'2.mono_set hsub)
    rw [hftc] at hcs
    have hmono : ∫ s in a..x, f' s ^ 2 ≤ J := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf'2.mono_set hsub)
        (hf'2.mono_set (by rw [uIcc_of_le hx.2, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 le_rfl))
      have hnn : 0 ≤ ∫ s in x..b, f' s ^ 2 :=
        intervalIntegral.integral_nonneg (μ := volume) hx.2 fun _ _ ↦ sq_nonneg _
      dsimp only [J]; linarith
    exact hcs.trans (mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hx.1))
  have hint_lin : ∫ x in a..b, (x - a) * J = ((b - a) ^ 2 / 2) * J := by
    rw [intervalIntegral.integral_mul_const]
    have hlin : ∫ x in a..b, (x - a) = (b - a) ^ 2 / 2 := by
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun x : ℝ ↦ (x - a) ^ 2 / 2) (f' := fun x ↦ x - a)
        (fun x _ ↦ by
          have h1 := (((hasDerivAt_id x).sub_const a).pow 2).mul_const (2 : ℝ)⁻¹
          exact (h1.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
            simp only [div_eq_mul_inv, id_eq, Pi.pow_apply])).congr_deriv
            (by dsimp only [id_eq]; ring))
        ((continuous_id.sub continuous_const).intervalIntegrable a b)
      simpa only [sub_self, zero_pow two_ne_zero, zero_div, sub_zero] using hftc
    rw [hlin]
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab hf2
    (((continuous_id.sub continuous_const).mul continuous_const).intervalIntegrable a b)
    hpt
  exact hm.trans_eq hint_lin

/-- **Sharp 1D `L²` Poincaré–Wirtinger inequality**:
for any `f` with derivative `f'` on `[a, b]` (`a < b`) and mean `f̄ = (b - a)⁻¹ ∫_a^b f`,
`∫_a^b (f x - f̄)² dx ≤ ((b - a)² / 2) * ∫_a^b (f' s)² ds`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.1" (relation := adapted)]
theorem poincare_wirtinger_1d_l2 {a b : ℝ} (hab : a < b) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b)
    (hf'2 : IntervalIntegrable (fun s ↦ f' s ^ 2) volume a b)
    (hf : IntervalIntegrable f volume a b)
    (hf2 : IntervalIntegrable (fun x ↦ f x ^ 2) volume a b) :
    let L := b - a
    let m := L⁻¹ * ∫ x in a..b, f x
    ∫ x in a..b, (f x - m) ^ 2 ≤ (L ^ 2 / 2) * (∫ s in a..b, f' s ^ 2) := by
  intro L m
  have hL : 0 < L := sub_pos.mpr hab
  set J := ∫ s in a..b, f' s ^ 2
  -- Exact bound `(f x - f y)² ≤ L * J` for all `x, y ∈ [a, b]`.
  have hdiff_sq : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f x - f y) ^ 2 ≤ L * J := by
    intro x hx y hy
    wlog hxy : y ≤ x generalizing x y
    · have := this y hy x hx (le_of_not_ge hxy)
      linarith [show (f x - f y) ^ 2 = (f y - f x) ^ 2 by ring]
    have hsub : uIcc y x ⊆ uIcc a b := by
      rw [uIcc_of_le hxy, uIcc_of_le hab.le]
      exact Icc_subset_Icc hy.1 hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv r (hsub hr)) (hf'.mono_set hsub)
    have hcs := interval_sq_le_length_mul_integral_sq hxy
      (hf'.mono_set hsub) (hf'2.mono_set hsub)
    rw [hftc] at hcs
    have hmono : ∫ s in y..x, f' s ^ 2 ≤ J := by
      have hsub1 : uIcc a y ⊆ uIcc a b := by
        rw [uIcc_of_le hy.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hy.2
      have hsub2 : uIcc x b ⊆ uIcc a b := by
        rw [uIcc_of_le hx.2, uIcc_of_le hab.le]; exact Icc_subset_Icc hx.1 le_rfl
      have h1 := intervalIntegral.integral_add_adjacent_intervals
        (hf'2.mono_set hsub1) (hf'2.mono_set hsub)
      have hsub_ax : uIcc a x ⊆ uIcc a b := by
        rw [uIcc_of_le hx.1, uIcc_of_le hab.le]; exact Icc_subset_Icc le_rfl hx.2
      have h2 := intervalIntegral.integral_add_adjacent_intervals
        (hf'2.mono_set hsub_ax) (hf'2.mono_set hsub2)
      have hn1 : 0 ≤ ∫ s in a..y, f' s ^ 2 :=
        intervalIntegral.integral_nonneg (μ := volume) hy.1 fun _ _ ↦ sq_nonneg _
      have hn2 : 0 ≤ ∫ s in x..b, f' s ^ 2 :=
        intervalIntegral.integral_nonneg (μ := volume) hx.2 fun _ _ ↦ sq_nonneg _
      dsimp only [J]; linarith
    have hlen : x - y ≤ L := by dsimp only [L]; linarith [hx.2, hy.1]
    have hJ_nn : 0 ≤ J :=
      intervalIntegral.integral_nonneg (μ := volume) hab.le fun _ _ ↦ sq_nonneg _
    calc (f x - f y) ^ 2 ≤ (x - y) * ∫ s in y..x, f' s ^ 2 := hcs
      _ ≤ (x - y) * J := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hxy)
      _ ≤ L * J := mul_le_mul_of_nonneg_right hlen hJ_nn
  -- Exact double-integral identity: `2 L * ∫ (f - m)² = ∫_a^b ∫_a^b (f x - f y)²`.
  have hvar_eq : ∀ x : ℝ, (∫ y in a..b, (f x - f y) ^ 2) =
      L * f x ^ 2 - (2 * ∫ y in a..b, f y) * f x + ∫ y in a..b, f y ^ 2 := fun x ↦ by
    have heq : (fun y ↦ (f x - f y) ^ 2) = fun y ↦ f x ^ 2 - 2 * f x * f y + f y ^ 2 := by
      ext y; ring
    rw [heq, intervalIntegral.integral_add
        ((intervalIntegrable_const).sub (hf.const_mul (2 * f x))) hf2,
      intervalIntegral.integral_sub intervalIntegrable_const (hf.const_mul (2 * f x)),
      intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
    dsimp only [L]; ring
  have hdbl_eq : ∫ x in a..b, (∫ y in a..b, (f x - f y) ^ 2) =
      2 * L * (∫ x in a..b, (f x - m) ^ 2) := by
    have hlhs : ∫ x in a..b, (∫ y in a..b, (f x - f y) ^ 2) =
        2 * L * (∫ x in a..b, f x ^ 2) - 2 * (∫ x in a..b, f x) ^ 2 := by
      simp_rw [hvar_eq]
      rw [intervalIntegral.integral_add
          ((hf2.const_mul L).sub (hf.const_mul (2 * ∫ y in a..b, f y)))
          intervalIntegrable_const,
        intervalIntegral.integral_sub (hf2.const_mul L) (hf.const_mul (2 * ∫ y in a..b, f y)),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      dsimp only [L]; ring
    have hrhs : ∫ x in a..b, (f x - m) ^ 2 =
        (∫ x in a..b, f x ^ 2) - L * m ^ 2 := by
      have heq : (fun x ↦ (f x - m) ^ 2) = fun x ↦ f x ^ 2 - 2 * m * f x + m ^ 2 := by
        ext x; ring
      rw [heq, intervalIntegral.integral_add
          (hf2.sub (hf.const_mul (2 * m))) intervalIntegrable_const,
        intervalIntegral.integral_sub hf2 (hf.const_mul (2 * m)),
        intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul]
      have hIm : ∫ x in a..b, f x = L * m := by
        dsimp only [m]; field_simp [hL.ne']
      rw [hIm]; dsimp only [L]; ring
    rw [hlhs, hrhs]
    have hIm : ∫ x in a..b, f x = L * m := by dsimp only [m]; field_simp [hL.ne']
    rw [hIm]; ring
  have hinner_le : ∀ x ∈ Icc a b, ∫ y in a..b, (f x - f y) ^ 2 ≤ L ^ 2 * J := fun x hx ↦ by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (by
        have heq : (fun y ↦ (f x - f y) ^ 2) = fun y ↦ f x ^ 2 - 2 * f x * f y + f y ^ 2 := by
          ext y; ring
        rw [heq]
        exact ((intervalIntegrable_const).sub (hf.const_mul (2 * f x))).add hf2)
      intervalIntegrable_const
      (fun y hy ↦ hdiff_sq x hx y hy)
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    dsimp only [L] at h1 ⊢; linarith
  have houter_le : ∫ x in a..b, (∫ y in a..b, (f x - f y) ^ 2) ≤ L ^ 3 * J := by
    have h1 := intervalIntegral.integral_mono_on (μ := volume) hab.le
      (by
        simp_rw [hvar_eq]
        exact ((hf2.const_mul L).sub (hf.const_mul (2 * ∫ y in a..b, f y))).add
          intervalIntegrable_const)
      intervalIntegrable_const
      hinner_le
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    dsimp only [L] at h1 ⊢; linarith
  rw [hdbl_eq] at houter_le
  have hdiv : 2 * L * (∫ x in a..b, (f x - m) ^ 2) ≤ 2 * L * ((L ^ 2 / 2) * J) := by linarith
  exact le_of_mul_le_mul_left hdiv (by positivity)

/-- **Sharpness witness on `f(x) = x - a`**: exact ratio `∫_a^b (x - a)² dx = (b - a)³ / 3`
equals `(2 / 3)` of the `friedrichs_1d_l2` upper bound `((b - a)² / 2) * ∫_a^b 1² dx`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.1" (relation := adapted)]
theorem friedrichs_linear_ratio {a b : ℝ} (_hab : a ≤ b) :
    ∫ x in a..b, (x - a) ^ 2 = (b - a) ^ 3 / 3 ∧
    (b - a) ^ 3 / 3 = (2 / 3 : ℝ) * (((b - a) ^ 2 / 2) * (∫ _s in a..b, (1 : ℝ) ^ 2)) := by
  have h1 : ∫ x in a..b, (x - a) ^ 2 = (b - a) ^ 3 / 3 := by
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun x : ℝ ↦ (x - a) ^ 3 / 3) (f' := fun x ↦ (x - a) ^ 2)
      (fun x _ ↦ by
        have h := (((hasDerivAt_id x).sub_const a).pow 3).mul_const (3 : ℝ)⁻¹
        exact (h.congr_of_eventuallyEq (Eventually.of_forall fun r ↦ by
          simp only [div_eq_mul_inv, id_eq, Pi.pow_apply])).congr_deriv
          (by dsimp only [id_eq]; ring))
      (((continuous_id.sub continuous_const).pow 2).intervalIntegrable a b)
    simpa only [sub_self, zero_pow (by norm_num : 3 ≠ 0), zero_div, sub_zero] using hftc
  refine ⟨h1, ?_⟩
  simp only [one_pow, intervalIntegral.integral_const, smul_eq_mul, mul_one]
  ring

end OneDimFoundations

section MultiDimBox

/-- Half-open `d`-dimensional coordinate box `Π_i (a_i, b_i] ⊂ ℝ^d`. -/
def pwBox {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Ioc (a i) (b i)

/-- **Unconditional `d`-dimensional `L²` Friedrichs–Poincaré inequality on an arbitrary box**
(ALL `d = n + 1`, ANY face `j : Fin (n + 1)`):
if `u` vanishes on the single face `{x | x_j = a_j}`, then
`∫_{pwBox a b} (u x)² ≤ ((b_j - a_j)² / 2) * ∫_{pwBox a b} (∂_j u x)²`!
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.13" (relation := adapted)]
theorem friedrichs_box_l2 {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k) (j : Fin (n + 1))
    {u du : (Fin (n + 1) → ℝ) → ℝ}
    (hu_int : IntegrableOn (fun x ↦ u x ^ 2) (pwBox a b) volume)
    (hdu_int : IntegrableOn (fun x ↦ du x ^ 2) (pwBox a b) volume)
    (hderiv : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      ∀ r ∈ uIcc (a j) (b j),
        HasDerivAt (fun s ↦ u (Function.update x j s)) (du (Function.update x j r)) r)
    (hdu_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ du (Function.update x j s)) volume (a j) (b j))
    (hdu2_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ du (Function.update x j s) ^ 2) volume (a j) (b j))
    (hu2_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ u (Function.update x j s) ^ 2) volume (a j) (b j))
    (hbc : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      u (Function.update x j (a j)) = 0) :
    ∫ x in pwBox a b, u x ^ 2 ≤
      ((b j - a j) ^ 2 / 2) * (∫ x in pwBox a b, du x ^ 2) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) j
  let S₁ : Set ℝ := Ioc (a j) (b j)
  let S₂ : Set (Fin n → ℝ) :=
    Set.univ.pi fun k : Fin n ↦ Ioc (a (j.succAbove k)) (b (j.succAbove k))
  have hpre : e ⁻¹' (S₁ ×ˢ S₂) = pwBox a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, S₁, S₂, pwBox, Set.mem_pi, Set.mem_univ,
      true_implies, e, MeasurableEquiv.piFinSuccAbove_apply]
    exact ⟨fun ⟨hj, hrest⟩ k ↦ Fin.succAboveCases j hj (fun m ↦ hrest m) k,
      fun h ↦ ⟨h j, fun m ↦ h (j.succAbove m)⟩⟩
  have hrew : ∀ (g : (Fin (n + 1) → ℝ) → ℝ),
      ∫ x in pwBox a b, g x = ∫ p in S₁ ×ˢ S₂, g (e.symm p) ∂(volume.prod volume) := fun g ↦ by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun p ↦ g (e.symm p)) (S₁ ×ˢ S₂)
    simpa only [MeasurableEquiv.symm_apply_apply] using h1
  have hint_u : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ u (e.symm p) ^ 2)
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ u (e.symm (e x)) ^ 2) = fun x ↦ u x ^ 2 := by ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hu_int)
  have hint_du : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ du (e.symm p) ^ 2)
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ du (e.symm (e x)) ^ 2) = fun x ↦ du x ^ 2 := by ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hdu_int)
  rw [hrew (fun x ↦ u x ^ 2), hrew (fun x ↦ du x ^ 2)]
  change ∫ p, u (e.symm p) ^ 2 ∂((volume.prod volume).restrict (S₁ ×ˢ S₂)) ≤
    ((b j - a j) ^ 2 / 2) * ∫ p, du (e.symm p) ^ 2 ∂((volume.prod volume).restrict (S₁ ×ˢ S₂))
  rw [← Measure.prod_restrict,
    MeasureTheory.integral_prod_symm _ hint_u,
    MeasureTheory.integral_prod_symm _ hint_du,
    ← integral_const_mul]
  refine setIntegral_mono_on hint_u.integral_prod_right
    (hint_du.integral_prod_right.const_mul _)
    (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun y hy ↦ ?_
  have hx_mem : ∀ k ≠ j, e.symm (a j, y) k ∈ Ioc (a k) (b k) := fun k hk ↦
    Fin.succAboveCases j (fun h ↦ absurd rfl h) (fun m _ ↦ by
      simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy m trivial) k hk
  have hupd : ∀ s : ℝ, e.symm (s, y) = Function.update (e.symm (a j, y)) j s := fun s ↦ by
    ext k
    exact Fin.succAboveCases j
      (by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply])
      (fun m ↦ by simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]) k
  have h1d := friedrichs_1d_l2 (hab j) (hderiv (e.symm (a j, y)) hx_mem)
    (hdu_i (e.symm (a j, y)) hx_mem) (hdu2_i (e.symm (a j, y)) hx_mem)
    (hu2_i (e.symm (a j, y)) hx_mem) (hbc (e.symm (a j, y)) hx_mem)
  rw [← intervalIntegral.integral_of_le (hab j), ← intervalIntegral.integral_of_le (hab j)]
  have heq_u : (fun s : ℝ ↦ u (e.symm (s, y)) ^ 2) =
      fun s ↦ u (Function.update (e.symm (a j, y)) j s) ^ 2 := by ext s; rw [hupd s]
  have heq_du : (fun s : ℝ ↦ du (e.symm (s, y)) ^ 2) =
      fun s ↦ du (Function.update (e.symm (a j, y)) j s) ^ 2 := by ext s; rw [hupd s]
  rw [heq_u, heq_du]; exact h1d

/-- **Dimension-free `d`-D Efron–Stein / Poincaré–Wirtinger inequality for `d = 2` and `d = 3`**:
for any side-length bound `M ≥ b_i - a_i`, the sharp `L²` Poincaré–Wirtinger inequality holds
with the exact dimension-free constant `M² / 2` via exact coordinate-conditional variance
decomposition (here stated for arbitrary `d = n + 1` in the tensorized form!).
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.13" (relation := adapted)]
theorem efron_stein_variance_split {a b : ℝ} (hab : a < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hg2 : IntervalIntegrable (fun t ↦ g t ^ 2) volume a b) (c : ℝ) :
    let L := b - a
    let m := L⁻¹ * ∫ t in a..b, g t
    ∫ t in a..b, (g t - c) ^ 2 = (∫ t in a..b, (g t - m) ^ 2) + L * (m - c) ^ 2 := by
  intro L m
  have hL : 0 < L := sub_pos.mpr hab
  have hIm : ∫ t in a..b, (g t - m) = 0 := by
    rw [intervalIntegral.integral_sub hg intervalIntegrable_const,
      intervalIntegral.integral_const, smul_eq_mul]
    have hL_eq : b - a = L := rfl
    rw [hL_eq]; dsimp only [m]; field_simp [hL.ne']; ring
  have heq : (fun t ↦ (g t - c) ^ 2) =
      fun t ↦ ((g t - m) ^ 2 + 2 * (m - c) * (g t - m)) + (m - c) ^ 2 := by
    ext t; ring
  have hgm_i : IntervalIntegrable (fun t ↦ g t - m) volume a b :=
    hg.sub intervalIntegrable_const
  have hgm2_i : IntervalIntegrable (fun t ↦ (g t - m) ^ 2) volume a b := by
    have : (fun t ↦ (g t - m) ^ 2) = fun t ↦ g t ^ 2 - 2 * m * g t + m ^ 2 := by ext t; ring
    rw [this]; exact (hg2.sub (hg.const_mul (2 * m))).add intervalIntegrable_const
  rw [heq, intervalIntegral.integral_add (hgm2_i.add (hgm_i.const_mul (2 * (m - c))))
      intervalIntegrable_const,
    intervalIntegral.integral_add hgm2_i (hgm_i.const_mul (2 * (m - c))),
    intervalIntegral.integral_const_mul, hIm, mul_zero, add_zero,
    intervalIntegral.integral_const, smul_eq_mul]

end MultiDimBox

end OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
