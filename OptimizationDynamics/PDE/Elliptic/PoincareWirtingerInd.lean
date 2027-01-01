/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import OptimizationDynamics.Meta.Provenance

/-! # Dimension-free `d`-D Poincaré–Wirtinger (`L²`) and Friedrichs–Poincaré (`L^p`) on boxes

Completes the full multidimensional Poincaré–Wirtinger & Friedrichs–Poincaré suite on top of
`OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox`:

1. **Unconditional 1D `L^p` Hölder–Jensen bound (`interval_abs_integral_rpow_le`)**:
   for ALL `p ≥ 1` and `a ≤ b`, `|∫_a^b g|^p ≤ (b - a)^(p - 1) * ∫_a^b |g|^p`, proved cleanly via
   weighted AM–GM (`Real.geom_mean_le_arith_mean2_weighted`).
2. **1D/`d`-D `L^p` Friedrichs–Poincaré (`friedrichs_1d_lp`, `friedrichs_box_lp`)**:
   for ALL `d = n + 1`, ALL `p ≥ 1`, and ANY face `j : Fin (n + 1)` on which `u` vanishes:
   `∫_{pwBox a b} |u x|^p dx ≤ (b_j - a_j)^p * ∫_{pwBox a b} |∂_j u x|^p dx`!
3. **Unconditional dimension-free `d`-D `L²` Poincaré–Wirtinger (`poincare_wirtinger_box_l2`)**:
   by **induction on `d : ℕ`** combining `volume_preserving_piFinSuccAbove`,
   `efron_stein_variance_split`, `poincare_wirtinger_1d_l2`, parametric differentiation under the
   integral sign, and `interval_sq_le_length_mul_integral_sq`:
   `∫_{pwBox a b} (u x - u_Q)² ≤ (M² / 2) * ∫_{pwBox a b} ∑_i (∂_i u x)²`
   for EVERY `d : ℕ` with the **sharp dimension-free constant `M² / 2`** (`M ≥ b_i - a_i`)!
4. **Sharpness / concrete 2D & 3D instantiations**: `poincare_wirtinger_2d_unit_cube` and
   `poincare_wirtinger_3d_unit_cube` (`∫ (u - u_Q)² ≤ ½ ∫ ‖∇u‖²`).

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox

namespace OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd

section LpFriedrichs

/-- **Exact 1D `L^p` Hölder–Jensen inequality** (`p ≥ 1`, `a ≤ b`):
`|∫_a^b g|^p ≤ (b - a)^(p - 1) * ∫_a^b |g|^p`, proved via weighted AM–GM.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Chapter 4" (relation := adapted)]
theorem interval_abs_integral_rpow_le {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume a b)
    (hgp : IntervalIntegrable (fun s ↦ |g s| ^ p) volume a b) :
    |∫ s in a..b, g s| ^ p ≤ (b - a) ^ (p - 1) * (∫ s in a..b, |g s| ^ p) := by
  have hp_pos : 0 < p := by linarith
  have hI_le : |∫ s in a..b, g s| ≤ ∫ s in a..b, |g s| := by
    simpa only [Real.norm_eq_abs] using
      intervalIntegral.norm_integral_le_integral_norm (μ := volume) hab (f := g)
  have hI_pow : |∫ s in a..b, g s| ^ p ≤ (∫ s in a..b, |g s|) ^ p :=
    Real.rpow_le_rpow (abs_nonneg _) hI_le hp_pos.le
  refine hI_pow.trans ?_
  rcases eq_or_lt_of_le hp with rfl | hp_gt
  · simp only [Real.rpow_one, sub_self, Real.rpow_zero, one_mul, le_rfl]
  rcases eq_or_lt_of_le hab with rfl | hab_lt
  · simp only [intervalIntegral.integral_same, Real.zero_rpow hp_pos.ne',
      sub_self, mul_zero, le_rfl]
  set L := b - a
  have hL : 0 < L := sub_pos.mpr hab_lt
  set I := ∫ s in a..b, |g s|
  set J := ∫ s in a..b, |g s| ^ p
  have hI_nn : 0 ≤ I := intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ abs_nonneg _
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  rcases eq_or_lt_of_le hJ_nn with hJ0 | hJ_pos
  · -- If `∫ |g|^p = 0`, then `|g| = 0` a.e., so `I = 0`.
    have hae : (fun s ↦ |g s| ^ p) =ᵐ[volume.restrict (Ioc a b)] 0 := by
      have hnonneg : 0 ≤ᵐ[volume.restrict (Ioc a b)] fun s ↦ |g s| ^ p :=
        Eventually.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      have hint : Integrable (fun s ↦ |g s| ^ p) (volume.restrict (Ioc a b)) :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hgp
      have h0 : ∫ s in Ioc a b, |g s| ^ p = 0 := by
        rw [← intervalIntegral.integral_of_le hab]; exact hJ0.symm
      exact (integral_eq_zero_iff_of_nonneg_ae hnonneg hint).mp h0
    have hI0 : I = 0 := by
      dsimp only [I]
      rw [intervalIntegral.integral_of_le hab]
      refine integral_eq_zero_of_ae ?_
      filter_upwards [hae] with s hs
      have : |g s| ^ p = 0 := hs
      exact (Real.rpow_eq_zero (abs_nonneg _) hp_pos.ne').mp this
    rw [hI0, Real.zero_rpow hp_pos.ne', ← hJ0, mul_zero]
  -- Young / weighted AM–GM proof for `p > 1`, `L > 0`, `J > 0`.
  have hw1 : 0 ≤ p⁻¹ := inv_nonneg.mpr hp_pos.le
  have hw2 : 0 ≤ (p - 1) / p := div_nonneg (by linarith) hp_pos.le
  have hw_sum : p⁻¹ + (p - 1) / p = 1 := by field_simp [hp_pos.ne']; ring
  set A := (J / L) ^ p⁻¹
  have hA_pos : 0 < A := Real.rpow_pos_of_pos (div_pos hJ_pos hL) _
  have hpt : ∀ s : ℝ, |g s| / A ≤ p⁻¹ * (|g s| ^ p / (J / L)) + (p - 1) / p := fun s ↦ by
    have h1 := Real.geom_mean_le_arith_mean2_weighted hw1 hw2
      (div_nonneg (Real.rpow_nonneg (abs_nonneg (g s)) p) (div_pos hJ_pos hL).le)
      zero_le_one hw_sum
    have hlhs : (|g s| ^ p / (J / L)) ^ p⁻¹ * (1 : ℝ) ^ ((p - 1) / p) = |g s| / A := by
      rw [Real.one_rpow, mul_one, Real.div_rpow (Real.rpow_nonneg (abs_nonneg _) _)
        (div_pos hJ_pos hL).le, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp_pos.ne',
        Real.rpow_one]
    rw [hlhs, mul_one] at h1
    exact h1
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hab
    (hg.abs.div_const A)
    (((hgp.div_const (J / L)).const_mul p⁻¹).add intervalIntegrable_const)
    (fun s _ ↦ hpt s)
  rw [intervalIntegral.integral_div,
    intervalIntegral.integral_add ((hgp.div_const (J / L)).const_mul p⁻¹) intervalIntegrable_const,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_div,
    intervalIntegral.integral_const, smul_eq_mul] at hmono
  have hrhs_eq : p⁻¹ * (J / (J / L)) + L * ((p - 1) / p) = L := by
    have hdiv : J / (J / L) = L := by field_simp [hJ_pos.ne', hL.ne']
    rw [hdiv]; field_simp [hp_pos.ne']; ring
  rw [hrhs_eq] at hmono
  have hI_le' : I ≤ L * A := (div_le_iff₀ hA_pos).mp hmono
  calc I ^ p ≤ (L * A) ^ p := Real.rpow_le_rpow hI_nn hI_le' hp_pos.le
    _ = L ^ p * A ^ p := Real.mul_rpow hL.le hA_pos.le
    _ = L ^ p * (J / L) := by
        dsimp only [A]
        rw [← Real.rpow_mul (div_pos hJ_pos hL).le, inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
    _ = L ^ (p - 1) * J := by
        rw [Real.rpow_sub hL, Real.rpow_one]
        field_simp [hL.ne']

/-- **Unconditional 1D `L^p` Friedrichs–Poincaré inequality** (`p ≥ 1`, `a ≤ b`):
if `f a = 0`, then `∫_a^b |f x|^p dx ≤ (b - a)^p * ∫_a^b |f' s|^p ds`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.13" (relation := adapted)]
theorem friedrichs_1d_lp {a b p : ℝ} (hab : a ≤ b) (hp : 1 ≤ p) {f f' : ℝ → ℝ}
    (hderiv : ∀ x ∈ uIcc a b, HasDerivAt f (f' x) x)
    (hf' : IntervalIntegrable f' volume a b)
    (hf'p : IntervalIntegrable (fun s ↦ |f' s| ^ p) volume a b)
    (hfp : IntervalIntegrable (fun x ↦ |f x| ^ p) volume a b)
    (hbc : f a = 0) :
    ∫ x in a..b, |f x| ^ p ≤ (b - a) ^ p * (∫ s in a..b, |f' s| ^ p) := by
  have hL_nn : 0 ≤ b - a := sub_nonneg.mpr hab
  have hp_pos : 0 < p := by linarith
  set J := ∫ s in a..b, |f' s| ^ p
  have hJ_nn : 0 ≤ J :=
    intervalIntegral.integral_nonneg (μ := volume) hab fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hpt : ∀ x ∈ Icc a b, |f x| ^ p ≤ (b - a) ^ (p - 1) * J := fun x hx ↦ by
    have hsub : uIcc a x ⊆ uIcc a b := by
      rw [uIcc_of_le hx.1, uIcc_of_le hab]; exact Icc_subset_Icc le_rfl hx.2
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hderiv r (hsub hr)) (hf'.mono_set hsub)
    rw [hbc, sub_zero] at hftc
    have hh := interval_abs_integral_rpow_le hx.1 hp (hf'.mono_set hsub) (hf'p.mono_set hsub)
    rw [hftc] at hh
    have hmono : ∫ s in a..x, |f' s| ^ p ≤ J := by
      have hsub2 : uIcc x b ⊆ uIcc a b := by
        rw [uIcc_of_le hx.2, uIcc_of_le hab]; exact Icc_subset_Icc hx.1 le_rfl
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        (hf'p.mono_set hsub) (hf'p.mono_set hsub2)
      have hnn : 0 ≤ ∫ s in x..b, |f' s| ^ p :=
        intervalIntegral.integral_nonneg (μ := volume) hx.2
          fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
      dsimp only [J]; linarith
    have hlen : (x - a) ^ (p - 1) ≤ (b - a) ^ (p - 1) :=
      Real.rpow_le_rpow (sub_nonneg.mpr hx.1) (by linarith [hx.2]) (by linarith)
    exact hh.trans (mul_le_mul hlen hmono
      (intervalIntegral.integral_nonneg (μ := volume) hx.1
        fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg hL_nn _))
  have hm := intervalIntegral.integral_mono_on (μ := volume) hab hfp intervalIntegrable_const hpt
  rw [intervalIntegral.integral_const, smul_eq_mul] at hm
  calc ∫ x in a..b, |f x| ^ p
      ≤ (b - a) * ((b - a) ^ (p - 1) * J) := hm
    _ = ((b - a) ^ (1 : ℝ) * (b - a) ^ (p - 1)) * J := by rw [Real.rpow_one]; ring
    _ = (b - a) ^ p * J := by
        rcases eq_or_lt_of_le hL_nn with h0 | hpos
        · have hba : b = a := by linarith
          subst hba; simp [Real.zero_rpow hp_pos.ne']
        · rw [← Real.rpow_add hpos]; congr 1; ring

/-- **Unconditional `d`-D `L^p` Friedrichs–Poincaré inequality on an arbitrary coordinate box**
(ALL `d = n + 1`, ALL `p ≥ 1`, ANY face `j : Fin (n + 1)` on which `u` vanishes):
`∫_{pwBox a b} |u x|^p ≤ (b_j - a_j)^p * ∫_{pwBox a b} |∂_j u x|^p`.
Adapted from [brezis2011]; differs from the cited statement in formalization scope. -/
@[main_result, cite brezis2011 "Theorem 9.13" (relation := adapted)]
theorem friedrichs_box_lp {n : ℕ} {a b : Fin (n + 1) → ℝ} {p : ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k) (hp : 1 ≤ p) (j : Fin (n + 1))
    {u du : (Fin (n + 1) → ℝ) → ℝ}
    (hu_int : IntegrableOn (fun x ↦ |u x| ^ p) (pwBox a b) volume)
    (hdu_int : IntegrableOn (fun x ↦ |du x| ^ p) (pwBox a b) volume)
    (hderiv : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      ∀ r ∈ uIcc (a j) (b j),
        HasDerivAt (fun s ↦ u (Function.update x j s)) (du (Function.update x j r)) r)
    (hdu_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ du (Function.update x j s)) volume (a j) (b j))
    (hdup_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ |du (Function.update x j s)| ^ p) volume (a j) (b j))
    (hup_i : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ |u (Function.update x j s)| ^ p) volume (a j) (b j))
    (hbc : ∀ x : Fin (n + 1) → ℝ, (∀ k ≠ j, x k ∈ Ioc (a k) (b k)) →
      u (Function.update x j (a j)) = 0) :
    ∫ x in pwBox a b, |u x| ^ p ≤
      (b j - a j) ^ p * (∫ x in pwBox a b, |du x| ^ p) := by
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
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding (fun q ↦ g (e.symm q)) (S₁ ×ˢ S₂)
    simpa only [MeasurableEquiv.symm_apply_apply] using h1
  have hint_u : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ |u (e.symm q)| ^ p)
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ |u (e.symm (e x))| ^ p) = fun x ↦ |u x| ^ p := by ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hu_int)
  have hint_du : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ |du (e.symm q)| ^ p)
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ |du (e.symm (e x))| ^ p) = fun x ↦ |du x| ^ p := by ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hdu_int)
  rw [hrew (fun x ↦ |u x| ^ p), hrew (fun x ↦ |du x| ^ p)]
  change ∫ q, |u (e.symm q)| ^ p ∂((volume.prod volume).restrict (S₁ ×ˢ S₂)) ≤
    (b j - a j) ^ p * ∫ q, |du (e.symm q)| ^ p ∂((volume.prod volume).restrict (S₁ ×ˢ S₂))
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
  have h1d := friedrichs_1d_lp (hab j) hp (hderiv (e.symm (a j, y)) hx_mem)
    (hdu_i (e.symm (a j, y)) hx_mem) (hdup_i (e.symm (a j, y)) hx_mem)
    (hup_i (e.symm (a j, y)) hx_mem) (hbc (e.symm (a j, y)) hx_mem)
  rw [← intervalIntegral.integral_of_le (hab j), ← intervalIntegral.integral_of_le (hab j)]
  have heq_u : (fun s : ℝ ↦ |u (e.symm (s, y))| ^ p) =
      fun s ↦ |u (Function.update (e.symm (a j, y)) j s)| ^ p := by ext s; rw [hupd s]
  have heq_du : (fun s : ℝ ↦ |du (e.symm (s, y))| ^ p) =
      fun s ↦ |du (Function.update (e.symm (a j, y)) j s)| ^ p := by ext s; rw [hupd s]
  rw [heq_u, heq_du]; exact h1d

end LpFriedrichs

section DimensionFreePoincareWirtinger

/-- Volume of the closed-open box `pwBox a b` is `∏ i, (b i - a i)`. -/
lemma volume_pwBox_toReal {d : ℕ} {a b : Fin d → ℝ} (hab : ∀ i, a i ≤ b i) :
    (volume (pwBox a b)).toReal = ∏ i : Fin d, (b i - a i) := by
  unfold pwBox
  rw [show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
    Measure.pi_pi, ENNReal.toReal_prod]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr (hab i))]

/-- **Unconditional dimension-free `d`-D `L²` Poincaré–Wirtinger inequality on any box**
(ALL `d : ℕ`, ALL `M ≥ max_i (b_i - a_i)`):
for every `C¹` function `u` on `Π_i [a_i, b_i]` with continuous partial derivatives `∂_i u`,
letting `u_Q = |Q|⁻¹ ∫_Q u`,
$$\int_Q (u(x) - u_Q)^2\,dx \;\le\; \frac{M^2}{2} \int_Q \sum_{i=1}^d (\partial_i u(x))^2\,dx,$$
with the **exact dimension-free constant `M² / 2` completely independent of `d`!**
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.8.1" (relation := adapted)]
theorem poincare_wirtinger_box_l2 : ∀ {d : ℕ} {a b : Fin d → ℝ} {M : ℝ}
    (_hab : ∀ i : Fin d, a i < b i) (_hM : ∀ i : Fin d, b i - a i ≤ M) (_hM_nn : 0 ≤ M)
    {u : (Fin d → ℝ) → ℝ} {du : Fin d → (Fin d → ℝ) → ℝ}
    (_hu_c : ContinuousOn u (Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (_hdu_c : ∀ i : Fin d, ContinuousOn (du i) (Set.univ.pi fun i ↦ Icc (a i) (b i)))
    (_hderiv : ∀ (i : Fin d) (x : Fin d → ℝ),
      (∀ k : Fin d, x k ∈ Icc (a k) (b k)) →
      HasDerivWithinAt (fun s ↦ u (Function.update x i s)) (du i x) (Icc (a i) (b i)) (x i)),
    let Q := pwBox a b
    let uQ := (∏ i : Fin d, (b i - a i))⁻¹ * ∫ x in Q, u x
    ∫ x in Q, (u x - uQ) ^ 2 ≤
      (M ^ 2 / 2) * ∫ x in Q, (∑ i : Fin d, du i x ^ 2) := by
  intro d
  induction d with
  | zero =>
    intro a b M _ _ _ u _ _ _ _
    simp only [Finset.univ_eq_empty, Finset.prod_empty, inv_one, one_mul, Finset.sum_empty,
      integral_zero, mul_zero]
    have hvol : (volume (pwBox a b)).toReal = 1 := by
      rw [show (volume : Measure (Fin 0 → ℝ)) = Measure.pi fun _ ↦ volume from rfl]
      simp only [pwBox, Measure.pi_pi, Finset.univ_eq_empty, Finset.prod_empty, ENNReal.toReal_one]
    have hconst : ∀ x ∈ pwBox a b, u x = ∫ y in pwBox a b, u y := fun x _ ↦ by
      have : ∀ y : Fin 0 → ℝ, y = x := fun y ↦ Subsingleton.elim y x
      calc u x = ∫ _y in pwBox a b, u x := by
            rw [show (∫ _y in pwBox a b, u x) = (volume (pwBox a b)).toReal • u x from
              setIntegral_const _, smul_eq_mul, hvol, one_mul]
        _ = ∫ y in pwBox a b, u y :=
            setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
              fun y _ ↦ by rw [this y]
    have h0 : ∫ x in pwBox a b, (u x - ∫ y in pwBox a b, u y) ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ by
        rw [hconst x hx, sub_self, zero_pow two_ne_zero]
    exact h0.le
  | succ n ih =>
    intro a b M hab hM hM_nn u du hu_c hdu_c hderiv
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) 0
    let a' : Fin n → ℝ := fun k ↦ a k.succ
    let b' : Fin n → ℝ := fun k ↦ b k.succ
    let S₁ : Set ℝ := Ioc (a 0) (b 0)
    let S₂ : Set (Fin n → ℝ) := pwBox a' b'
    let K₁ : Set ℝ := Icc (a 0) (b 0)
    let K₂ : Set (Fin n → ℝ) := Set.univ.pi fun k : Fin n ↦ Icc (a' k) (b' k)
    let K : Set (Fin (n + 1) → ℝ) := Set.univ.pi fun i : Fin (n + 1) ↦ Icc (a i) (b i)
    let L₀ : ℝ := b 0 - a 0
    have hL₀ : 0 < L₀ := sub_pos.mpr (hab 0)
    have hvol' : 0 < ∏ k : Fin n, (b' k - a' k) :=
      Finset.prod_pos fun k _ ↦ sub_pos.mpr (hab k.succ)
    have hprod_eq : (∏ i : Fin (n + 1), (b i - a i)) = L₀ * ∏ k : Fin n, (b' k - a' k) :=
      Fin.prod_univ_succ (fun i ↦ b i - a i)
    have hpre : e ⁻¹' (S₁ ×ˢ S₂) = pwBox a b := by
      ext x
      simp only [Set.mem_preimage, Set.mem_prod, S₁, S₂, pwBox, Set.mem_pi, Set.mem_univ,
        true_implies, e, MeasurableEquiv.piFinSuccAbove_apply, a', b']
      exact ⟨fun ⟨h0, hrest⟩ i ↦ Fin.cases h0 hrest i, fun h ↦ ⟨h 0, fun k ↦ h k.succ⟩⟩
    have hrew : ∀ (g : (Fin (n + 1) → ℝ) → ℝ),
        ∫ x in pwBox a b, g x =
          ∫ q, g (e.symm q) ∂((volume.restrict S₁).prod (volume.restrict S₂)) :=
      fun g ↦ by
        rw [← hpre]
        have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
          (fun q ↦ g (e.symm q)) (S₁ ×ˢ S₂)
        rw [Measure.prod_restrict]
        simpa only [MeasurableEquiv.symm_apply_apply] using h1
    have he_symm_eq : ∀ q : ℝ × (Fin n → ℝ), e.symm q = Fin.cons q.1 q.2 := fun q ↦ by
      ext i
      refine Fin.cases ?_ (fun k ↦ ?_) i
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
      · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    have hmem_K : ∀ t ∈ K₁, ∀ y ∈ K₂, e.symm (t, y) ∈ K := fun t ht y hy i _ ↦ by
      rw [he_symm_eq]
      exact Fin.cases ht (fun k ↦ hy k trivial) i
    have hcont_symm : Continuous e.symm := by
      have : (e.symm : ℝ × (Fin n → ℝ) → Fin (n + 1) → ℝ) = fun q ↦ Fin.cons q.1 q.2 :=
        funext he_symm_eq
      rw [this]
      exact continuous_pi fun i ↦ Fin.cases continuous_fst
        (fun k ↦ (continuous_apply k).comp continuous_snd) i
    have hint_box : ∀ (g : (Fin (n + 1) → ℝ) → ℝ), ContinuousOn g K →
        IntegrableOn g (pwBox a b) volume := fun g hg ↦
      (hg.integrableOn_compact (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hint_prod : ∀ (g : (Fin (n + 1) → ℝ) → ℝ), ContinuousOn g K →
        Integrable (fun q : ℝ × (Fin n → ℝ) ↦ g (e.symm q))
          ((volume.restrict S₁).prod (volume.restrict S₂)) := fun g hg ↦ by
      rw [Measure.prod_restrict]
      exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
        have heq : (fun x ↦ g (e.symm (e x))) = g := by ext x; simp
        simpa only [hpre, Function.comp_def, heq] using hint_box g hg)
    -- Slice mean `m(y) = L₀⁻¹ ∫_{a 0}^{b 0} u(t, y) dt` and its partial derivatives `dm k y`.
    let m : (Fin n → ℝ) → ℝ := fun y ↦ L₀⁻¹ * ∫ t in a 0..b 0, u (e.symm (t, y))
    let dm : Fin n → (Fin n → ℝ) → ℝ :=
      fun k y ↦ L₀⁻¹ * ∫ t in a 0..b 0, du k.succ (e.symm (t, y))
    have hcont_u_prod : ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ u (e.symm q)) (K₁ ×ˢ K₂) :=
      hu_c.comp hcont_symm.continuousOn fun q hq ↦ hmem_K q.1 hq.1 q.2 hq.2
    have hcont_du_prod : ∀ i : Fin (n + 1),
        ContinuousOn (fun q : ℝ × (Fin n → ℝ) ↦ du i (e.symm q)) (K₁ ×ˢ K₂) := fun i ↦
      (hdu_c i).comp hcont_symm.continuousOn fun q hq ↦ hmem_K q.1 hq.1 q.2 hq.2
    have hK_prod_cpt : IsCompact (K₁ ×ˢ K₂) :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hcont_avg : ∀ g : ℝ × (Fin n → ℝ) → ℝ, ContinuousOn g (K₁ ×ˢ K₂) →
        ContinuousOn (fun y ↦ L₀⁻¹ * ∫ t in a 0..b 0, g (t, y)) K₂ := fun g hg ↦ by
      have huc := hK_prod_cpt.uniformContinuousOn_of_continuous hg
      refine continuousOn_const.mul ?_
      rw [Metric.continuousOn_iff]
      intro y hy ε hε
      rw [Metric.uniformContinuousOn_iff] at huc
      obtain ⟨δ, hδ, hδ_bd⟩ := huc (ε / (L₀ + 1)) (by positivity)
      refine ⟨δ, hδ, fun y' hy' hdist ↦ ?_⟩
      have hgy : ContinuousOn (fun t ↦ g (t, y)) K₁ :=
        hg.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hy⟩
      have hgy' : ContinuousOn (fun t ↦ g (t, y')) K₁ :=
        hg.comp (continuous_id.prodMk continuous_const).continuousOn fun t ht ↦ ⟨ht, hy'⟩
      rw [Real.dist_eq, ← intervalIntegral.integral_sub
        (hgy'.intervalIntegrable_of_Icc (hab 0).le) (hgy.intervalIntegrable_of_Icc (hab 0).le)]
      have hnorm_le : |∫ t in a 0..b 0, (g (t, y') - g (t, y))| ≤
          ∫ t in a 0..b 0, |g (t, y') - g (t, y)| := by
        simpa only [Real.norm_eq_abs] using
          intervalIntegral.norm_integral_le_integral_norm (μ := volume) (hab 0).le
            (f := fun t ↦ g (t, y') - g (t, y))
      have hmono := intervalIntegral.integral_mono_on (μ := volume) (hab 0).le
        ((hgy'.sub hgy).abs.intervalIntegrable_of_Icc (hab 0).le) intervalIntegrable_const
        (fun t ht ↦ by
          have hd : dist (t, y') (t, y) < δ := by
            simpa only [Prod.dist_eq, dist_self, max_eq_right dist_nonneg] using hdist
          have := hδ_bd (t, y') ⟨ht, hy'⟩ (t, y) ⟨ht, hy⟩ hd
          exact (by rwa [Real.dist_eq] at this : |g (t, y') - g (t, y)| < ε / (L₀ + 1)).le)
      rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
      have hlt : L₀ * (ε / (L₀ + 1)) < ε := by
        have := mul_lt_mul_of_pos_right (by linarith : L₀ < L₀ + 1)
          (div_pos hε (by linarith : 0 < L₀ + 1))
        rwa [mul_div_cancel₀ _ (by linarith : L₀ + 1 ≠ 0)] at this
      exact (hnorm_le.trans hmono).trans_lt hlt
    have hm_c : ContinuousOn m K₂ := hcont_avg _ hcont_u_prod
    have hdm_c : ∀ k : Fin n, ContinuousOn (dm k) K₂ := fun k ↦ hcont_avg _ (hcont_du_prod k.succ)
    have hm_deriv : ∀ (k : Fin n) (y : Fin n → ℝ), (∀ j : Fin n, y j ∈ Icc (a' j) (b' j)) →
        HasDerivWithinAt (fun s ↦ m (Function.update y k s)) (dm k y) (Icc (a' k) (b' k)) (y k) :=
      fun k y hy ↦ by
        have hyK : y ∈ K₂ := fun j _ ↦ hy j
        have huc := hK_prod_cpt.uniformContinuousOn_of_continuous (hcont_du_prod k.succ)
        rw [hasDerivWithinAt_iff_tendsto_slope, Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        rw [Metric.uniformContinuousOn_iff] at huc
        obtain ⟨δ, hδ, hδ_bd⟩ := huc (ε / 2) (by positivity)
        refine ⟨δ, hδ, fun s hs hdist ↦ ?_⟩
        have hsK : s ∈ Icc (a' k) (b' k) := hs.1
        have hne : s ≠ y k := hs.2
        have hupK : Function.update y k s ∈ K₂ := fun j _ ↦ by
          by_cases hj : j = k
          · subst hj; simpa using hsK
          · simp [Function.update_of_ne hj, hy j]
        have hu_y : ContinuousOn (fun t ↦ u (e.symm (t, y))) K₁ :=
          hcont_u_prod.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hyK⟩
        have hu_s : ContinuousOn (fun t ↦ u (e.symm (t, Function.update y k s))) K₁ :=
          hcont_u_prod.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hupK⟩
        have hdu_y : ContinuousOn (fun t ↦ du k.succ (e.symm (t, y))) K₁ :=
          (hcont_du_prod k.succ).comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hyK⟩
        have hslope_eq : slope (fun r ↦ m (Function.update y k r)) (y k) s - dm k y =
            L₀⁻¹ * ∫ t in a 0..b 0,
              ((u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k) -
                du k.succ (e.symm (t, y))) := by
          simp only [slope_def_field, m, dm, Function.update_eq_self]
          have hsub_i : IntervalIntegrable
              (fun t ↦ u (e.symm (t, Function.update y k s)) - u (e.symm (t, y)))
              volume (a 0) (b 0) :=
            (hu_s.sub hu_y).intervalIntegrable_of_Icc (hab 0).le
          have hdiv_i : IntervalIntegrable
              (fun t ↦ (u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k))
              volume (a 0) (b 0) := hsub_i.div_const _
          rw [← mul_sub, ← intervalIntegral.integral_sub
            (hu_s.intervalIntegrable_of_Icc (hab 0).le)
            (hu_y.intervalIntegrable_of_Icc (hab 0).le),
            show (L₀⁻¹ * ∫ t in a 0..b 0, (u (e.symm (t, Function.update y k s)) -
                u (e.symm (t, y)))) / (s - y k) =
              L₀⁻¹ * ∫ t in a 0..b 0,
                (u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k) by
              rw [intervalIntegral.integral_div]; ring,
            ← mul_sub, ← intervalIntegral.integral_sub hdiv_i
              (hdu_y.intervalIntegrable_of_Icc (hab 0).le)]
        have hpt : ∀ t ∈ Icc (a 0) (b 0),
            |(u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k) -
              du k.succ (e.symm (t, y))| ≤ ε / 2 := fun t ht ↦ by
          have hpair_d : ∀ r ∈ Icc (a' k) (b' k),
              HasDerivWithinAt (fun ξ ↦ u (e.symm (t, Function.update y k ξ)))
                (du k.succ (e.symm (t, Function.update y k r))) (Icc (a' k) (b' k)) r :=
            fun r hrK ↦ by
              have hyr : Function.update y k r ∈ K₂ := fun j _ ↦ by
                by_cases hj : j = k
                · subst hj; simpa using hrK
                · simp [Function.update_of_ne hj, hy j]
              have hupd : (fun ξ ↦ u (e.symm (t, Function.update y k ξ))) =
                  fun ξ ↦ u (Function.update (e.symm (t, Function.update y k r)) k.succ ξ) := by
                ext ξ; congr 1
                rw [he_symm_eq]; ext i
                refine Fin.cases ?_ (fun j ↦ ?_) i
                · rw [Fin.cons_zero, Function.update_of_ne (Fin.succ_ne_zero k).symm,
                    he_symm_eq, Fin.cons_zero]
                · by_cases hj : j = k
                  · subst hj; simp
                  · change Function.update y k ξ j = _
                    rw [Function.update_of_ne hj,
                      Function.update_of_ne ((Fin.succ_injective _).ne hj), he_symm_eq,
                      Fin.cons_succ]
                    exact (Function.update_of_ne hj r y).symm
              rw [hupd]
              have hd := hderiv k.succ (e.symm (t, Function.update y k r))
                (fun j ↦ hmem_K t ht _ hyr j trivial)
              have hval : e.symm (t, Function.update y k r) k.succ = r := by
                rw [he_symm_eq]; simp
              have ha_eq : a k.succ = a' k := rfl
              have hb_eq : b k.succ = b' k := rfl
              rwa [hval, ha_eq, hb_eq] at hd
          have hpair_c : ContinuousOn (fun ξ ↦ u (e.symm (t, Function.update y k ξ)))
              (Icc (a' k) (b' k)) := fun r hr ↦ (hpair_d r hr).continuousWithinAt
          have hpair_dc : ContinuousOn (fun ξ ↦ du k.succ (e.symm (t, Function.update y k ξ)))
              (Icc (a' k) (b' k)) :=
            (hcont_du_prod k.succ).comp (continuous_const.prodMk
              (continuous_pi fun j ↦ by
                by_cases hj : j = k
                · subst hj
                  have hce : (fun ξ : ℝ ↦ Function.update y j ξ j) = fun ξ ↦ ξ :=
                    funext fun ξ ↦ Function.update_self j ξ y
                  rw [hce]; exact continuous_id
                · have hce : (fun ξ : ℝ ↦ Function.update y k ξ j) = fun _ ↦ y j :=
                    funext fun ξ ↦ Function.update_of_ne hj ξ y
                  rw [hce]; exact continuous_const)).continuousOn
              fun ξ hξ ↦ ⟨ht, fun j _ ↦ by
                by_cases hj : j = k
                · subst hj; simpa using hξ
                · simp [Function.update_of_ne hj, hy j]⟩
          have hftc_eq : u (e.symm (t, Function.update y k s)) - u (e.symm (t, y)) =
              ∫ ξ in y k..s, du k.succ (e.symm (t, Function.update y k ξ)) := by
            have hftc_le : ∀ p q : ℝ, p ∈ Icc (a' k) (b' k) → q ∈ Icc (a' k) (b' k) → p ≤ q →
                ∫ ξ in p..q, du k.succ (e.symm (t, Function.update y k ξ)) =
                  u (e.symm (t, Function.update y k q)) -
                    u (e.symm (t, Function.update y k p)) := fun p q hp hq hpq ↦
              intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
                (hpair_c.mono (Icc_subset_Icc hp.1 hq.2))
                (fun r hr ↦ (hpair_d r ⟨hp.1.trans hr.1.le, hr.2.le.trans hq.2⟩).hasDerivAt
                  (Icc_mem_nhds (hp.1.trans_lt hr.1) (hr.2.trans_le hq.2)))
                ((hpair_dc.mono (Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq)
            rcases lt_or_gt_of_ne hne with hlt | hgt
            · rw [intervalIntegral.integral_symm, hftc_le s (y k) hsK (hy k) hlt.le]
              simp only [Function.update_eq_self]; ring
            · rw [hftc_le (y k) s (hy k) hsK hgt.le, Function.update_eq_self]
          have hdc_i : IntervalIntegrable
              (fun ξ ↦ du k.succ (e.symm (t, Function.update y k ξ))) volume (y k) s :=
            (hpair_dc.mono (uIcc_subset_Icc (hy k) hsK)).intervalIntegrable
          have hrew_q : (u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k) -
              du k.succ (e.symm (t, y)) =
              (s - y k)⁻¹ * ∫ ξ in y k..s,
                (du k.succ (e.symm (t, Function.update y k ξ)) - du k.succ (e.symm (t, y))) := by
            rw [hftc_eq, intervalIntegral.integral_sub hdc_i intervalIntegrable_const,
              intervalIntegral.integral_const, smul_eq_mul]
            field_simp [sub_ne_zero.mpr hne]
          have hbd_ξ : ∀ ξ ∈ uIcc (y k) s,
              |du k.succ (e.symm (t, Function.update y k ξ)) - du k.succ (e.symm (t, y))| ≤
                ε / 2 := fun ξ hξ ↦ by
            have hξK : ξ ∈ Icc (a' k) (b' k) := uIcc_subset_Icc (hy k) hsK hξ
            have hupξ : Function.update y k ξ ∈ K₂ := fun j _ ↦ by
              by_cases hj : j = k
              · subst hj; simpa using hξK
              · simp [Function.update_of_ne hj, hy j]
            have hξ_le : |ξ - y k| ≤ |s - y k| := by
              rw [Set.mem_uIcc] at hξ
              rcases hξ with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · rw [abs_of_nonneg (sub_nonneg.mpr h1),
                  abs_of_nonneg (sub_nonneg.mpr (h1.trans h2))]; linarith
              · rw [abs_of_nonpos (sub_nonpos.mpr h2),
                  abs_of_nonpos (sub_nonpos.mpr (h1.trans h2))]; linarith
            have hdist_ξ : dist (t, Function.update y k ξ) (t, y) < δ := by
              rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg]
              have hsup : dist (Function.update y k ξ) y ≤ |ξ - y k| := by
                rw [dist_pi_le_iff (abs_nonneg _)]
                intro j
                by_cases hj : j = k
                · subst hj; simp [Real.dist_eq]
                · simp [Function.update_of_ne hj]
              exact lt_of_le_of_lt (hsup.trans hξ_le) (by simpa [Real.dist_eq] using hdist)
            have hbd := hδ_bd _ ⟨ht, hupξ⟩ _ ⟨ht, hyK⟩ hdist_ξ
            exact (by rwa [Real.dist_eq] at hbd : _ < ε / 2).le
          rw [hrew_q, abs_mul, abs_inv]
          have hint_bd : |∫ ξ in y k..s,
              (du k.succ (e.symm (t, Function.update y k ξ)) - du k.succ (e.symm (t, y)))| ≤
              (ε / 2) * |s - y k| := by
            have := intervalIntegral.norm_integral_le_of_norm_le_const
              (a := y k) (b := s) (C := ε / 2)
              (f := fun ξ ↦ du k.succ (e.symm (t, Function.update y k ξ)) -
                du k.succ (e.symm (t, y)))
              (fun ξ hξ ↦ by simpa only [Real.norm_eq_abs] using hbd_ξ ξ (uIoc_subset_uIcc hξ))
            simpa only [Real.norm_eq_abs] using this
          calc |s - y k|⁻¹ * |∫ ξ in y k..s, _|
              ≤ |s - y k|⁻¹ * ((ε / 2) * |s - y k|) :=
                mul_le_mul_of_nonneg_left hint_bd (inv_nonneg.mpr (abs_nonneg _))
            _ = ε / 2 := by field_simp [abs_ne_zero.mpr (sub_ne_zero.mpr hne)]
        rw [Real.dist_eq, hslope_eq, abs_mul, abs_of_pos (inv_pos.mpr hL₀)]
        have hint_le : |∫ t in a 0..b 0,
            ((u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) / (s - y k) -
              du k.succ (e.symm (t, y)))| ≤ L₀ * (ε / 2) := by
          have := intervalIntegral.norm_integral_le_of_norm_le_const
            (a := a 0) (b := b 0) (C := ε / 2)
            (f := fun t ↦ (u (e.symm (t, Function.update y k s)) - u (e.symm (t, y))) /
              (s - y k) - du k.succ (e.symm (t, y)))
            (fun t ht ↦ by
              rw [uIoc_of_le (hab 0).le] at ht
              simpa only [Real.norm_eq_abs] using hpt t (Ioc_subset_Icc_self ht))
          rw [Real.norm_eq_abs, abs_of_pos hL₀] at this
          linarith
        calc L₀⁻¹ * |∫ t in a 0..b 0, _| ≤ L₀⁻¹ * (L₀ * (ε / 2)) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hL₀.le)
          _ = ε / 2 := by field_simp [hL₀.ne']
          _ < ε := by linarith
    let uQ : ℝ := (∏ i : Fin (n + 1), (b i - a i))⁻¹ * ∫ x in pwBox a b, u x
    have huQ_eq : uQ = (∏ k : Fin n, (b' k - a' k))⁻¹ * ∫ y in S₂, m y := by
      dsimp only [uQ, m]
      rw [hrew u, MeasureTheory.integral_prod_symm _ (hint_prod u hu_c), hprod_eq]
      have hconv : (∫ y in S₂, ∫ t in S₁, u (e.symm (t, y))) =
          ∫ y in S₂, ∫ t in a 0..b 0, u (e.symm (t, y)) :=
        setIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
          fun y _ ↦ (intervalIntegral.integral_of_le (hab 0).le).symm
      rw [hconv, integral_const_mul]
      field_simp [hL₀.ne', hvol'.ne']
    have hfiber : ∀ y ∈ S₂,
        ∫ t in S₁, (u (e.symm (t, y)) - uQ) ^ 2 ≤
          (M ^ 2 / 2) * (∫ t in S₁, du 0 (e.symm (t, y)) ^ 2) + L₀ * (m y - uQ) ^ 2 :=
      fun y hy ↦ by
        have hyK : y ∈ K₂ := fun k _ ↦ Ioc_subset_Icc_self (hy k trivial)
        have huc : ContinuousOn (fun t ↦ u (e.symm (t, y))) K₁ :=
          hcont_u_prod.comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hyK⟩
        have hduc : ContinuousOn (fun t ↦ du 0 (e.symm (t, y))) K₁ :=
          (hcont_du_prod 0).comp (continuous_id.prodMk continuous_const).continuousOn
            fun t ht ↦ ⟨ht, hyK⟩
        have hsplit := efron_stein_variance_split (hab 0)
          (huc.intervalIntegrable_of_Icc (hab 0).le)
          ((huc.pow 2).intervalIntegrable_of_Icc (hab 0).le) uQ
        have hpw1 : ∫ t in a 0..b 0, (u (e.symm (t, y)) - m y) ^ 2 ≤
            (L₀ ^ 2 / 2) * ∫ s in a 0..b 0, du 0 (e.symm (s, y)) ^ 2 := by
          let f : ℝ → ℝ := fun t ↦ u (e.symm (t, y))
          let f' : ℝ → ℝ := fun t ↦ du 0 (e.symm (t, y))
          have hftc_yx : ∀ p q : ℝ, p ∈ K₁ → q ∈ K₁ → p ≤ q →
              ∫ s in p..q, f' s = f q - f p := fun p q hp hq hpq ↦
            intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hpq
              (huc.mono (Icc_subset_Icc hp.1 hq.2))
              (fun r hr ↦ by
                have hrK : r ∈ K₁ := ⟨hp.1.trans hr.1.le, hr.2.le.trans hq.2⟩
                have hupd : f = fun s ↦ u (Function.update (e.symm (r, y)) 0 s) := by
                  ext s; dsimp only [f]; congr 1
                  rw [he_symm_eq]; ext i
                  exact Fin.cases (by simp) (fun k ↦ by simp [he_symm_eq]) i
                rw [hupd]
                have hd := hderiv 0 (e.symm (r, y)) (fun j ↦ hmem_K r hrK y hyK j trivial)
                have hval : e.symm (r, y) 0 = r := by rw [he_symm_eq]; simp
                rw [hval] at hd
                exact hd.hasDerivAt (Icc_mem_nhds (hp.1.trans_lt hr.1) (hr.2.trans_le hq.2)))
              ((hduc.mono (Icc_subset_Icc hp.1 hq.2)).intervalIntegrable_of_Icc hpq)
          set J := ∫ s in a 0..b 0, f' s ^ 2
          have hJ_nn : 0 ≤ J :=
            intervalIntegral.integral_nonneg (μ := volume) (hab 0).le fun _ _ ↦ sq_nonneg _
          have hf_i : IntervalIntegrable f volume (a 0) (b 0) :=
            huc.intervalIntegrable_of_Icc (hab 0).le
          have hf2_i : IntervalIntegrable (fun t ↦ f t ^ 2) volume (a 0) (b 0) :=
            (huc.pow 2).intervalIntegrable_of_Icc (hab 0).le
          have hf'_i : IntervalIntegrable f' volume (a 0) (b 0) :=
            hduc.intervalIntegrable_of_Icc (hab 0).le
          have hf'2_i : IntervalIntegrable (fun t ↦ f' t ^ 2) volume (a 0) (b 0) :=
            (hduc.pow 2).intervalIntegrable_of_Icc (hab 0).le
          have hdiff : ∀ x ∈ K₁, ∀ z ∈ K₁, (f x - f z) ^ 2 ≤ L₀ * J := by
            intro x hx z hz
            wlog hzx : z ≤ x generalizing x z
            · have := this z hz x hx (le_of_not_ge hzx)
              linarith [show (f x - f z) ^ 2 = (f z - f x) ^ 2 by ring]
            have hsub : uIcc z x ⊆ uIcc (a 0) (b 0) := by
              rw [uIcc_of_le hzx, uIcc_of_le (hab 0).le]; exact Icc_subset_Icc hz.1 hx.2
            have hcs := interval_sq_le_length_mul_integral_sq hzx
              (hf'_i.mono_set hsub) (hf'2_i.mono_set hsub)
            rw [hftc_yx z x hz hx hzx] at hcs
            have hmono : ∫ s in z..x, f' s ^ 2 ≤ J := by
              have hs1 : uIcc (a 0) z ⊆ uIcc (a 0) (b 0) := by
                rw [uIcc_of_le hz.1, uIcc_of_le (hab 0).le]; exact Icc_subset_Icc le_rfl hz.2
              have hs2 : uIcc x (b 0) ⊆ uIcc (a 0) (b 0) := by
                rw [uIcc_of_le hx.2, uIcc_of_le (hab 0).le]; exact Icc_subset_Icc hx.1 le_rfl
              have hsax : uIcc (a 0) x ⊆ uIcc (a 0) (b 0) := by
                rw [uIcc_of_le hx.1, uIcc_of_le (hab 0).le]; exact Icc_subset_Icc le_rfl hx.2
              have h1 := intervalIntegral.integral_add_adjacent_intervals
                (hf'2_i.mono_set hs1) (hf'2_i.mono_set hsub)
              have h2 := intervalIntegral.integral_add_adjacent_intervals
                (hf'2_i.mono_set hsax) (hf'2_i.mono_set hs2)
              have hn1 := intervalIntegral.integral_nonneg (μ := volume) hz.1
                (f := fun s ↦ f' s ^ 2) fun _ _ ↦ sq_nonneg _
              have hn2 := intervalIntegral.integral_nonneg (μ := volume) hx.2
                (f := fun s ↦ f' s ^ 2) fun _ _ ↦ sq_nonneg _
              dsimp only [J]; linarith
            calc (f x - f z) ^ 2 ≤ (x - z) * ∫ s in z..x, f' s ^ 2 := hcs
              _ ≤ (x - z) * J := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hzx)
              _ ≤ L₀ * J := mul_le_mul_of_nonneg_right (by dsimp only [L₀]; linarith [hx.2, hz.1])
                  hJ_nn
          have hvar : ∀ x : ℝ, (∫ z in a 0..b 0, (f x - f z) ^ 2) =
              L₀ * f x ^ 2 - (2 * ∫ z in a 0..b 0, f z) * f x + ∫ z in a 0..b 0, f z ^ 2 :=
            fun x ↦ by
              have heq : (fun z ↦ (f x - f z) ^ 2) = fun z ↦ f x ^ 2 - 2 * f x * f z + f z ^ 2 := by
                ext z; ring
              rw [heq, intervalIntegral.integral_add
                  (intervalIntegrable_const.sub (hf_i.const_mul (2 * f x))) hf2_i,
                intervalIntegral.integral_sub intervalIntegrable_const (hf_i.const_mul (2 * f x)),
                intervalIntegral.integral_const, intervalIntegral.integral_const_mul, smul_eq_mul]
              dsimp only [L₀]; ring
          have hdbl : ∫ x in a 0..b 0, (∫ z in a 0..b 0, (f x - f z) ^ 2) =
              2 * L₀ * (∫ x in a 0..b 0, (f x - m y) ^ 2) := by
            have hlhs : ∫ x in a 0..b 0, (∫ z in a 0..b 0, (f x - f z) ^ 2) =
                2 * L₀ * (∫ x in a 0..b 0, f x ^ 2) - 2 * (∫ x in a 0..b 0, f x) ^ 2 := by
              simp_rw [hvar]
              rw [intervalIntegral.integral_add
                  ((hf2_i.const_mul L₀).sub (hf_i.const_mul (2 * ∫ z in a 0..b 0, f z)))
                  intervalIntegrable_const,
                intervalIntegral.integral_sub (hf2_i.const_mul L₀)
                  (hf_i.const_mul (2 * ∫ z in a 0..b 0, f z)),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
                intervalIntegral.integral_const, smul_eq_mul]
              dsimp only [L₀]; ring
            have hrhs : ∫ x in a 0..b 0, (f x - m y) ^ 2 =
                (∫ x in a 0..b 0, f x ^ 2) - L₀ * m y ^ 2 := by
              have heq : (fun x ↦ (f x - m y) ^ 2) =
                  fun x ↦ f x ^ 2 - 2 * m y * f x + m y ^ 2 := by ext x; ring
              rw [heq, intervalIntegral.integral_add
                  (hf2_i.sub (hf_i.const_mul (2 * m y))) intervalIntegrable_const,
                intervalIntegral.integral_sub hf2_i (hf_i.const_mul (2 * m y)),
                intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
              have hIm : ∫ x in a 0..b 0, f x = L₀ * m y := by
                dsimp only [m, f]; field_simp [hL₀.ne']
              rw [hIm]; dsimp only [L₀]; ring
            rw [hlhs, hrhs]
            have hIm : ∫ x in a 0..b 0, f x = L₀ * m y := by
              dsimp only [m, f]; field_simp [hL₀.ne']
            rw [hIm]; ring
          have hin : ∀ x ∈ K₁, ∫ z in a 0..b 0, (f x - f z) ^ 2 ≤ L₀ ^ 2 * J := fun x hx ↦ by
            have h1 := intervalIntegral.integral_mono_on (μ := volume) (hab 0).le
              (by
                have heq : (fun z ↦ (f x - f z) ^ 2) =
                    fun z ↦ f x ^ 2 - 2 * f x * f z + f z ^ 2 := by ext z; ring
                rw [heq]
                exact (intervalIntegrable_const.sub (hf_i.const_mul (2 * f x))).add hf2_i)
              intervalIntegrable_const (fun z hz ↦ hdiff x hx z hz)
            rw [intervalIntegral.integral_const, smul_eq_mul] at h1
            dsimp only [L₀] at h1 ⊢; linarith
          have hout : ∫ x in a 0..b 0, (∫ z in a 0..b 0, (f x - f z) ^ 2) ≤ L₀ ^ 3 * J := by
            have h1 := intervalIntegral.integral_mono_on (μ := volume) (hab 0).le
              (by
                simp_rw [hvar]
                exact ((hf2_i.const_mul L₀).sub
                  (hf_i.const_mul (2 * ∫ z in a 0..b 0, f z))).add intervalIntegrable_const)
              intervalIntegrable_const hin
            rw [intervalIntegral.integral_const, smul_eq_mul] at h1
            dsimp only [L₀] at h1 ⊢; linarith
          rw [hdbl] at hout
          have hdiv : 2 * L₀ * (∫ x in a 0..b 0, (f x - m y) ^ 2) ≤
              2 * L₀ * ((L₀ ^ 2 / 2) * J) := by
            linarith
          exact le_of_mul_le_mul_left hdiv (by positivity : 0 < 2 * L₀)
        rw [← intervalIntegral.integral_of_le (hab 0).le,
          ← intervalIntegral.integral_of_le (hab 0).le]
        have hM2 : L₀ ^ 2 / 2 ≤ M ^ 2 / 2 := by
          have := pow_le_pow_left₀ hL₀.le (hM 0) 2; linarith
        have hnn : 0 ≤ ∫ s in a 0..b 0, du 0 (e.symm (s, y)) ^ 2 :=
          intervalIntegral.integral_nonneg (μ := volume) (hab 0).le fun _ _ ↦ sq_nonneg _
        dsimp only [m, L₀] at hsplit hpw1 ⊢
        linarith [mul_le_mul_of_nonneg_right hM2 hnn]
    have hih := ih (fun k ↦ hab k.succ) (fun k ↦ hM k.succ) hM_nn hm_c hdm_c hm_deriv
    dsimp only at hih
    rw [← huQ_eq] at hih
    have hjensen : ∀ y ∈ S₂, ∀ k : Fin n,
        L₀ * dm k y ^ 2 ≤ ∫ t in S₁, du k.succ (e.symm (t, y)) ^ 2 := fun y hy k ↦ by
      have hduc : ContinuousOn (fun t ↦ du k.succ (e.symm (t, y))) K₁ :=
        (hcont_du_prod k.succ).comp (continuous_id.prodMk continuous_const).continuousOn
          fun t ht ↦ ⟨ht, fun j _ ↦ Ioc_subset_Icc_self (hy j trivial)⟩
      have hcs := interval_sq_le_length_mul_integral_sq (hab 0).le
        (hduc.intervalIntegrable_of_Icc (hab 0).le)
        ((hduc.pow 2).intervalIntegrable_of_Icc (hab 0).le)
      rw [← intervalIntegral.integral_of_le (hab 0).le]
      dsimp only [dm, L₀] at hcs ⊢
      have heq : L₀ * (L₀⁻¹ * ∫ s in a 0..b 0, du k.succ (e.symm (s, y))) ^ 2 =
          L₀⁻¹ * (∫ s in a 0..b 0, du k.succ (e.symm (s, y))) ^ 2 := by
        field_simp [hL₀.ne']
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hL₀.le)
      rwa [← mul_assoc, inv_mul_cancel₀ hL₀.ne', one_mul] at hmul
    have hint_du_sq : ∀ i : Fin (n + 1),
        Integrable (fun q : ℝ × (Fin n → ℝ) ↦ du i (e.symm q) ^ 2)
          ((volume.restrict S₁).prod (volume.restrict S₂)) := fun i ↦
      hint_prod (fun x ↦ du i x ^ 2) ((hdu_c i).pow 2)
    have hint_var : Integrable (fun q : ℝ × (Fin n → ℝ) ↦ (u (e.symm q) - uQ) ^ 2)
        ((volume.restrict S₁).prod (volume.restrict S₂)) :=
      hint_prod (fun x ↦ (u x - uQ) ^ 2) ((hu_c.sub continuousOn_const).pow 2)
    have hint_m : IntegrableOn (fun y ↦ (m y - uQ) ^ 2) S₂ volume :=
      (((hm_c.sub continuousOn_const).pow 2).integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hint_dm : ∀ k : Fin n, IntegrableOn (fun y ↦ dm k y ^ 2) S₂ volume := fun k ↦
      (((hdm_c k).pow 2).integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hsum_int : ∀ y ∈ S₂,
        L₀ * (∑ k : Fin n, dm k y ^ 2) ≤ ∑ k : Fin n, ∫ t in S₁, du k.succ (e.symm (t, y)) ^ 2 :=
      fun y hy ↦ by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k _ ↦ hjensen y hy k
    have hstep1 : ∫ x in pwBox a b, (u x - uQ) ^ 2 ≤
        (M ^ 2 / 2) * (∫ y in S₂, ∫ t in S₁, du 0 (e.symm (t, y)) ^ 2) +
        L₀ * ∫ y in S₂, (m y - uQ) ^ 2 := by
      rw [hrew (fun x ↦ (u x - uQ) ^ 2), MeasureTheory.integral_prod_symm _ hint_var]
      have h1 := setIntegral_mono_on hint_var.integral_prod_right
        (((hint_du_sq 0).integral_prod_right.const_mul (M ^ 2 / 2)).add (hint_m.const_mul L₀))
        (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hfiber
      have hf_add : ∫ y in S₂,
          (((M ^ 2 / 2) * ∫ t in S₁, du 0 (e.symm (t, y)) ^ 2) +
            L₀ * (m y - uQ) ^ 2) =
          (M ^ 2 / 2) * (∫ y in S₂, ∫ t in S₁, du 0 (e.symm (t, y)) ^ 2) +
          L₀ * ∫ y in S₂, (m y - uQ) ^ 2 := by
        rw [integral_add
          ((hint_du_sq 0).integral_prod_right.const_mul (M ^ 2 / 2))
          (hint_m.const_mul L₀),
          integral_const_mul, integral_const_mul]
      exact h1.trans_eq hf_add
    have hstep2 : L₀ * ∫ y in S₂, (m y - uQ) ^ 2 ≤
        (M ^ 2 / 2) * ∫ y in S₂, ∑ k : Fin n, ∫ t in S₁, du k.succ (e.symm (t, y)) ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left hih hL₀.le
      have h1 : L₀ * ∫ y in S₂, ∑ k : Fin n, dm k y ^ 2 ≤
          ∫ y in S₂, ∑ k : Fin n, ∫ t in S₁, du k.succ (e.symm (t, y)) ^ 2 := by
        rw [← integral_const_mul]
        exact setIntegral_mono_on
          ((integrable_finsetSum _ fun k _ ↦ hint_dm k).const_mul L₀)
          (integrable_finsetSum _ fun k _ ↦ (hint_du_sq k.succ).integral_prod_right)
          (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) hsum_int
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ M ^ 2 / 2)
      linarith
    have hrhs_eq : (∫ x in pwBox a b, ∑ i : Fin (n + 1), du i x ^ 2) =
        (∫ y in S₂, ∫ t in S₁, du 0 (e.symm (t, y)) ^ 2) +
        ∫ y in S₂, ∑ k : Fin n, ∫ t in S₁, du k.succ (e.symm (t, y)) ^ 2 := by
      have hsum_top : ∫ x in pwBox a b, ∑ i : Fin (n + 1), du i x ^ 2 =
          ∑ i : Fin (n + 1), ∫ x in pwBox a b, du i x ^ 2 :=
        integral_finsetSum Finset.univ fun i _ ↦ hint_box _ ((hdu_c i).pow 2)
      rw [hsum_top, Fin.sum_univ_succ]
      congr 1
      · rw [hrew (fun x ↦ du 0 x ^ 2), MeasureTheory.integral_prod_symm _ (hint_du_sq 0)]
      · rw [integral_finsetSum Finset.univ fun k _ ↦ (hint_du_sq k.succ).integral_prod_right]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hrew (fun x ↦ du k.succ x ^ 2),
          MeasureTheory.integral_prod_symm _ (hint_du_sq k.succ)]
    change ∫ x in pwBox a b, (u x - uQ) ^ 2 ≤
      (M ^ 2 / 2) * ∫ x in pwBox a b, ∑ i : Fin (n + 1), du i x ^ 2
    rw [hrhs_eq, mul_add]
    exact hstep1.trans (add_le_add le_rfl hstep2)

end DimensionFreePoincareWirtinger

end OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
