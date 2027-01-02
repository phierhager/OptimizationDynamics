/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.PDE.Parabolic.Variational

/-!
# Time-stepping discretization error estimates for linear parabolic evolutions

For a coercive (not necessarily symmetric) bilinear form `a` on a real Hilbert space `V` with a
continuous dense embedding `ι : V →L[ℝ] H` into a real Hilbert pivot space `H`, we analyze the
implicit **backward Euler** and **Crank–Nicolson** time-stepping schemes built directly on the
variational resolvent `resolventH` from `OptimizationDynamics.PDE.Parabolic.Variational`:

- **Stability & discrete energy dissipation**:
  - `resolventH_norm_le`, `resolventH_energy_identity`: exact backward Euler energy balance
    `‖R_τ z‖² + ‖R_τ z - z‖² + 2 τ a u u = ‖z‖²` and contractivity `‖R_τ‖ ≤ 1`.
  - `crankNicolsonOp`, `crankNicolson_energy_identity`, `crankNicolsonOp_norm_le_one`: exact
    Crank–Nicolson energy balance `‖C_τ z‖² + 2 τ a u u = ‖z‖²` and contractivity `‖C_τ‖ ≤ 1`
    without requiring symmetry of `a`.
- **Optimal `O(τ)` backward Euler error estimates**:
  - `backwardEuler_inhomogeneous_error_le` and `backwardEuler_homogeneous_error_le`:
    `‖y^n - y(n τ)‖ ≤ τ * ∫ s in 0..(n τ), ‖y'' s‖` for `C²` solutions of `y' + A y = g`.
  - `backwardEuler_semigroup_domain_error_le`: concrete instantiation on `semigroup` domain
    trajectories (`w₀ ∈ A v₀`, `z₀ ∈ A w₀`) giving `‖R_τ^n v₀ - S(n τ) v₀‖ ≤ n τ² ‖z₀‖`.
- **Optimal `O(τ²)` Crank–Nicolson error estimates**:
  - `crankNicolson_inhomogeneous_error_le` and `crankNicolson_homogeneous_error_le`:
    `‖y_{CN}^n - y(n τ)‖ ≤ (τ² / 8) * ∫ s in 0..(n τ), ‖y''' s‖` for `C³` solutions of
    `y' + A y = g`.
  - `crankNicolson_semigroup_domain_error_le`: concrete instantiation on `semigroup` domain
    trajectories (`w₀ ∈ A v₀`, `z₀ ∈ A w₀`, `u₀ ∈ A z₀`) giving
    `‖C_τ^n v₀ - S(n τ) v₀‖ ≤ (n τ³ / 8) ‖u₀‖`.

## References

* [pazy1983], Chapter 3, for semigroup resolvent approximations of abstract Cauchy problems.
* [engel2000], Chapter III, for implicit Euler stability and Trotter–Kato-type estimates.
* Standard finite-difference parabolic analysis follows Thomée (2006), Chapters 1 and 7
  (`thomee2006`, pending addition to `docs/references.bib`).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open OptimizationDynamics.PDE.Elliptic
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Parabolic

section StabilityAndEnergy

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)

omit [CompleteSpace H] in
/-- Exact backward Euler discrete energy dissipation identity for any coercive (possibly
non-symmetric) variational form `a`. -/
@[main_result, folklore]
theorem resolventH_energy_identity (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) (z : H) :
    let u := resolventV ι a ha hτ z
    ‖resolventH ι a ha hτ z‖ ^ 2 + ‖resolventH ι a ha hτ z - z‖ ^ 2 + 2 * τ * a u u = ‖z‖ ^ 2 := by
  intro u
  have hsp : ‖resolventH ι a ha hτ z‖ ^ 2 + τ * a u u = ⟪z, resolventH ι a ha hτ z⟫_ℝ := by
    have h := resolventV_spec ι a ha hτ z u
    change ⟪resolventH ι a ha hτ z, resolventH ι a ha hτ z⟫_ℝ + τ * a u u =
      ⟪z, resolventH ι a ha hτ z⟫_ℝ at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hsub : ‖resolventH ι a ha hτ z - z‖ ^ 2 =
      ‖resolventH ι a ha hτ z‖ ^ 2 - 2 * ⟪z, resolventH ι a ha hτ z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_comm]
  linarith

omit [CompleteSpace H] in
/-- Contractivity of the variational resolvent: `‖R_τ z‖ ≤ ‖z‖`. -/
theorem resolventH_norm_le (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) (z : H) :
    ‖resolventH ι a ha hτ z‖ ≤ ‖z‖ := by
  have ⟨c, hc, hco⟩ := ha
  have hE := resolventH_energy_identity ι a ha hτ z
  dsimp only at hE
  have ha_nn : 0 ≤ 2 * τ * a (resolventV ι a ha hτ z) (resolventV ι a ha hτ z) :=
    mul_nonneg (by positivity)
      ((mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans (hco _))
  have hsq : ‖resolventH ι a ha hτ z‖ ^ 2 ≤ ‖z‖ ^ 2 := by
    nlinarith [sq_nonneg ‖resolventH ι a ha hτ z - z‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

omit [CompleteSpace H] in
/-- Operator-norm contractivity `‖R_τ‖ ≤ 1`. -/
theorem resolventH_opNorm_le_one (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) :
    ‖resolventH ι a ha hτ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa only [one_mul] using resolventH_norm_le ι a ha hτ z

omit [CompleteSpace H] in
/-- Left-inverse property of `resolventH`: if `w ∈ parabolicOperator ι a y`, then
`R_τ (y + τ • w) = y`. -/
theorem resolventH_apply_add_smul_eq (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ)
    {y w : H} (hw : w ∈ parabolicOperator ι a y) :
    resolventH ι a ha hτ (y + τ • w) = y :=
  (parabolicOperator_isMonotone ι a ha).eq_of_mem_resolvent hτ.le
    (resolventH_isResolvent ι a ha hτ (y + τ • w)) ⟨w, hw, rfl⟩

/-- The Crank–Nicolson step operator `C_τ = (I - (τ/2) A)(I + (τ/2) A)⁻¹ = 2 R_{τ/2} - I`. -/
def crankNicolsonOp (ha : IsCoercive a) (τ : ℝ) (hτ : 0 < τ) : H →L[ℝ] H :=
  (2 : ℝ) • resolventH ι a ha (half_pos hτ) - ContinuousLinearMap.id ℝ H

omit [CompleteSpace H] in
@[simp]
theorem crankNicolsonOp_apply (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) (z : H) :
    crankNicolsonOp ι a ha τ hτ z = (2 : ℝ) • resolventH ι a ha (half_pos hτ) z - z := rfl

omit [CompleteSpace H] in
/-- Exact Crank–Nicolson discrete energy dissipation identity for any coercive (possibly
non-symmetric) variational form `a`: `‖C_τ z‖² + 2 τ a u u = ‖z‖²`. -/
@[main_result, folklore]
theorem crankNicolson_energy_identity (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) (z : H) :
    let u := resolventV ι a ha (half_pos hτ) z
    ‖crankNicolsonOp ι a ha τ hτ z‖ ^ 2 + 2 * τ * a u u = ‖z‖ ^ 2 := by
  intro u
  have hsp : ‖resolventH ι a ha (half_pos hτ) z‖ ^ 2 + (τ / 2) * a u u =
      ⟪z, resolventH ι a ha (half_pos hτ) z⟫_ℝ := by
    have h := resolventV_spec ι a ha (half_pos hτ) z u
    change ⟪resolventH ι a ha (half_pos hτ) z, resolventH ι a ha (half_pos hτ) z⟫_ℝ +
        (τ / 2) * a u u = ⟪z, resolventH ι a ha (half_pos hτ) z⟫_ℝ at h
    rwa [real_inner_self_eq_norm_sq] at h
  have hcn : ‖crankNicolsonOp ι a ha τ hτ z‖ ^ 2 =
      4 * ‖resolventH ι a ha (half_pos hτ) z‖ ^ 2 -
        4 * ⟪z, resolventH ι a ha (half_pos hτ) z⟫_ℝ + ‖z‖ ^ 2 := by
    rw [crankNicolsonOp_apply, norm_sub_sq_real, norm_smul, Real.norm_ofNat,
      real_inner_smul_left, real_inner_comm]
    ring
  linarith

omit [CompleteSpace H] in
/-- Unconditional `H`-contractivity of the Crank–Nicolson operator: `‖C_τ z‖ ≤ ‖z‖`. -/
@[main_result, folklore]
theorem crankNicolsonOp_norm_le (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) (z : H) :
    ‖crankNicolsonOp ι a ha τ hτ z‖ ≤ ‖z‖ := by
  have ⟨c, hc, hco⟩ := ha
  have hE := crankNicolson_energy_identity ι a ha hτ z
  dsimp only at hE
  have ha_nn : 0 ≤ 2 * τ * a (resolventV ι a ha (half_pos hτ) z)
      (resolventV ι a ha (half_pos hτ) z) :=
    mul_nonneg (by positivity)
      ((mul_nonneg (mul_nonneg hc.le (norm_nonneg _)) (norm_nonneg _)).trans (hco _))
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith)

omit [CompleteSpace H] in
/-- Operator-norm contractivity `‖C_τ‖ ≤ 1`. -/
theorem crankNicolsonOp_opNorm_le_one (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ) :
    ‖crankNicolsonOp ι a ha τ hτ‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by
    simpa only [one_mul] using crankNicolsonOp_norm_le ι a ha hτ z

omit [CompleteSpace H] in
/-- Exact operator relation `R_{τ/2} (y - (τ/2) • w) = C_τ y` whenever `w ∈ A y`. -/
theorem crankNicolsonOp_eq_resolventH_sub (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ)
    {y w : H} (hw : w ∈ parabolicOperator ι a y) :
    resolventH ι a ha (half_pos hτ) (y - (τ / 2) • w) = crankNicolsonOp ι a ha τ hτ y := by
  have heq : y - (τ / 2) • w = (2 : ℝ) • y - (y + (τ / 2) • w) := by
    rw [two_smul]; abel
  rw [heq, map_sub, map_smul, resolventH_apply_add_smul_eq ι a ha (half_pos hτ) hw,
    crankNicolsonOp_apply]

end StabilityAndEnergy

section TaylorRemainders

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

/-- Backward Euler Taylor remainder with integral form:
`y b - y a - (b - a) • y' b = ∫ s in a..b, (a - s) • y'' s`.
Only requires `HasDerivAt` on `Ioo a b` and `ContinuousOn` on `Icc a b`. -/
private theorem backwardEuler_taylor_eq {y y' y'' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy'_cont : ContinuousOn y' (Icc a b))
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (y'' t) t)
    (hy'' : ContinuousOn y'' (Icc a b)) :
    y b - y a - (b - a) • y' b = ∫ s in a..b, (a - s) • y'' s := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let F : ℝ → H := fun s ↦ (a - s) • y' s + y s
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((continuous_const.sub continuous_id).continuousOn.smul hy'_cont).add hy_cont
  have hF : ∀ s ∈ Ioo a b, HasDerivAt F ((a - s) • y'' s) s := by
    intro s hs
    have h1 : HasDerivAt (fun r ↦ a - r) (-1) s :=
      ((hasDerivAt_id s).const_sub a).congr_deriv (by ring)
    have h2 : HasDerivAt (fun r ↦ (a - r) • y' r) ((a - s) • y'' s + (-1 : ℝ) • y' s) s :=
      h1.smul (hy' s hs)
    refine (h2.add (hy s hs)).congr_deriv ?_
    simp only [neg_one_smul]
    abel
  have hint : IntervalIntegrable (fun s ↦ (a - s) • y'' s) volume a b :=
    ((continuous_const.sub continuous_id).continuousOn.smul hy'').intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hF hint
    ((hF_cont a (left_mem_Icc.mpr hab)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hlt)))
    ((hF_cont b (right_mem_Icc.mpr hab)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hlt)))
  have hval : F b - F a = y b - y a - (b - a) • y' b := by
    dsimp only [F]
    rw [sub_self, zero_smul, zero_add]
    have hneg : a - b = -(b - a) := by ring
    rw [hneg, neg_smul]
    abel
  exact hval.symm.trans hftc.symm

/-- Backward Euler local truncation error bound on `[a, b]`. -/
private theorem backwardEuler_taylor_norm_le {y y' y'' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy'_cont : ContinuousOn y' (Icc a b))
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (y'' t) t)
    (hy'' : ContinuousOn y'' (Icc a b)) :
    ‖y b - y a - (b - a) • y' b‖ ≤ (b - a) * ∫ s in a..b, ‖y'' s‖ := by
  rw [backwardEuler_taylor_eq hab hy_cont hy'_cont hy hy' hy'']
  have hnorm_int : IntervalIntegrable (fun s ↦ (b - a) * ‖y'' s‖) volume a b :=
    (hy''.norm.intervalIntegrable_of_Icc hab).const_mul (b - a)
  calc ‖∫ s in a..b, (a - s) • y'' s‖
      ≤ ∫ s in a..b, (b - a) * ‖y'' s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hnorm_int
        filter_upwards with s hs
        rw [norm_smul, Real.norm_eq_abs]
        have habs : |a - s| ≤ b - a := by
          rw [abs_of_nonpos (by linarith [hs.1])]
          linarith [hs.2]
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = (b - a) * ∫ s in a..b, ‖y'' s‖ := intervalIntegral.integral_const_mul _ _

/-- Crank–Nicolson trapezoidal Taylor remainder with integral form:
`y b - y a - ((b - a) / 2) • (y' a + y' b) = ∫ s in a..b, ((s - a) * (s - b) / 2) • y''' s`.
Only requires `HasDerivAt` on `Ioo a b` and `ContinuousOn` on `Icc a b`. -/
private theorem crankNicolson_taylor_eq {y y' y'' y''' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy'_cont : ContinuousOn y' (Icc a b))
    (hy''_cont : ContinuousOn y'' (Icc a b))
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Ioo a b, HasDerivAt y'' (y''' t) t)
    (hy''' : ContinuousOn y''' (Icc a b)) :
    y b - y a - ((b - a) / 2) • (y' a + y' b) =
      ∫ s in a..b, ((s - a) * (s - b) / 2) • y''' s := by
  rcases hab.eq_or_lt with rfl | hlt
  · simp
  let m : ℝ := (a + b) / 2
  let q : ℝ → ℝ := fun s ↦ (s - a) * (s - b) / 2
  let F : ℝ → H := fun s ↦ q s • y'' s - (s - m) • y' s + y s
  have hq_cont : Continuous q := by dsimp only [q]; fun_prop
  have hF_cont : ContinuousOn F (Icc a b) :=
    ((hq_cont.continuousOn.smul hy''_cont).sub
      ((continuous_id.sub continuous_const).continuousOn.smul hy'_cont)).add hy_cont
  have hF : ∀ s ∈ Ioo a b, HasDerivAt F (q s • y''' s) s := by
    intro s hs
    have hq : HasDerivAt q (s - m) s := by
      have hd1 : HasDerivAt (fun r ↦ r - a) 1 s := (hasDerivAt_id s).sub_const a
      have hd2 : HasDerivAt (fun r ↦ r - b) 1 s := (hasDerivAt_id s).sub_const b
      exact ((hd1.mul hd2).div_const 2).congr_deriv (by dsimp only [m]; ring)
    have hl : HasDerivAt (fun r ↦ r - m) 1 s := (hasDerivAt_id s).sub_const m
    have h1 := hq.smul (hy'' s hs)
    have h2 := hl.smul (hy' s hs)
    refine ((h1.sub h2).add (hy s hs)).congr_deriv ?_
    simp only [one_smul]
    abel
  have hint : IntervalIntegrable (fun s ↦ q s • y''' s) volume a b :=
    (hq_cont.continuousOn.smul hy''').intervalIntegrable_of_Icc hab
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto hlt hF hint
    ((hF_cont a (left_mem_Icc.mpr hab)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsGT hlt)))
    ((hF_cont b (right_mem_Icc.mpr hab)).mono_left (nhdsWithin_le_iff.mpr (Icc_mem_nhdsLT hlt)))
  have hval : F b - F a = y b - y a - ((b - a) / 2) • (y' a + y' b) := by
    dsimp only [F, q, m]
    have hqb : (b - a) * (b - b) / 2 = 0 := by ring
    have hqa : (a - a) * (a - b) / 2 = 0 := by ring
    have hmb : b - (a + b) / 2 = (b - a) / 2 := by ring
    have hma : a - (a + b) / 2 = -((b - a) / 2) := by ring
    rw [hqb, hqa, hmb, hma, zero_smul, zero_smul, zero_sub, zero_sub, neg_smul,
      smul_add]
    abel
  exact hval.symm.trans hftc.symm

/-- Crank–Nicolson local truncation error bound on `[a, b]` with sharp constant `1/8`. -/
private theorem crankNicolson_taylor_norm_le {y y' y'' y''' : ℝ → H} {a b : ℝ} (hab : a ≤ b)
    (hy_cont : ContinuousOn y (Icc a b))
    (hy'_cont : ContinuousOn y' (Icc a b))
    (hy''_cont : ContinuousOn y'' (Icc a b))
    (hy : ∀ t ∈ Ioo a b, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo a b, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Ioo a b, HasDerivAt y'' (y''' t) t)
    (hy''' : ContinuousOn y''' (Icc a b)) :
    ‖y b - y a - ((b - a) / 2) • (y' a + y' b)‖ ≤
      ((b - a) ^ 2 / 8) * ∫ s in a..b, ‖y''' s‖ := by
  rw [crankNicolson_taylor_eq hab hy_cont hy'_cont hy''_cont hy hy' hy'' hy''']
  have hnorm_int : IntervalIntegrable (fun s ↦ ((b - a) ^ 2 / 8) * ‖y''' s‖) volume a b :=
    (hy'''.norm.intervalIntegrable_of_Icc hab).const_mul ((b - a) ^ 2 / 8)
  calc ‖∫ s in a..b, ((s - a) * (s - b) / 2) • y''' s‖
      ≤ ∫ s in a..b, ((b - a) ^ 2 / 8) * ‖y''' s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le hab ?_ hnorm_int
        filter_upwards with s hs
        rw [norm_smul, Real.norm_eq_abs]
        have hnonpos : (s - a) * (s - b) / 2 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg
            (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hs.1.le) (sub_nonpos.mpr hs.2))
            (by norm_num)
        have habs : |(s - a) * (s - b) / 2| ≤ (b - a) ^ 2 / 8 := by
          rw [abs_of_nonpos hnonpos]
          nlinarith [sq_nonneg (s - (a + b) / 2)]
        exact mul_le_mul_of_nonneg_right habs (norm_nonneg _)
    _ = ((b - a) ^ 2 / 8) * ∫ s in a..b, ‖y''' s‖ := intervalIntegral.integral_const_mul _ _

/-- Summing cellwise norm integrals across a uniform grid `[0, n * τ]`. -/
private theorem sum_intervalIntegral_grid {f : ℝ → ℝ} {T τ : ℝ} (hτ : 0 < τ)
    (hf : ContinuousOn f (Icc 0 T)) (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    ∑ k ∈ Finset.range n, ∫ s in ((k : ℝ) * τ)..(((k : ℝ) + 1) * τ), f s =
      ∫ s in (0 : ℝ)..((n : ℝ) * τ), f s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn_le : (n : ℝ) * τ ≤ T := by
      have h1 : (n : ℝ) * τ ≤ ((n + 1 : ℕ) : ℝ) * τ := by
        push_cast; nlinarith [hτ.le]
      exact h1.trans hn
    rw [Finset.sum_range_succ, ih hn_le]
    have h1 : IntervalIntegrable f volume 0 ((n : ℝ) * τ) :=
      (hf.mono (Icc_subset_Icc_right hn_le)).intervalIntegrable_of_Icc (by positivity)
    have h2 : IntervalIntegrable f volume ((n : ℝ) * τ) (((n : ℝ) + 1) * τ) :=
      (hf.mono (Icc_subset_Icc (by positivity)
        (by push_cast at hn; exact hn))).intervalIntegrable_of_Icc (by linarith)
    simpa only [Nat.cast_add, Nat.cast_one] using
      intervalIntegral.integral_add_adjacent_intervals h1 h2

end TaylorRemainders

section BackwardEulerAndCrankNicolson

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)

/-- Inhomogeneous backward Euler recursion `y^{k+1} = R_τ (y^k + τ • g (k + 1))`. -/
def backwardEulerSeq (ha : IsCoercive a) (τ : ℝ) (hτ : 0 < τ) (y₀ : H) (g : ℕ → H) : ℕ → H
  | 0 => y₀
  | k + 1 => resolventH ι a ha hτ (backwardEulerSeq ha τ hτ y₀ g k + τ • g (k + 1))

omit [CompleteSpace H] in
theorem backwardEulerSeq_zero_forcing (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ)
    (y₀ : H) (n : ℕ) :
    backwardEulerSeq ι a ha τ hτ y₀ (fun _ ↦ 0) n =
      ((resolventH ι a ha hτ : H → H)^[n]) y₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [backwardEulerSeq, Function.iterate_succ_apply', ih]

/-- Inhomogeneous Crank–Nicolson recursion
`y^{k+1} = C_τ y^k + (τ/2) • R_{τ/2} (g k + g (k + 1))`. -/
def crankNicolsonSeq (ha : IsCoercive a) (τ : ℝ) (hτ : 0 < τ) (y₀ : H) (g : ℕ → H) : ℕ → H
  | 0 => y₀
  | k + 1 =>
    crankNicolsonOp ι a ha τ hτ (crankNicolsonSeq ha τ hτ y₀ g k) +
      (τ / 2) • resolventH ι a ha (half_pos hτ) (g k + g (k + 1))

omit [CompleteSpace H] in
theorem crankNicolsonSeq_zero_forcing (ha : IsCoercive a) {τ : ℝ} (hτ : 0 < τ)
    (y₀ : H) (n : ℕ) :
    crankNicolsonSeq ι a ha τ hτ y₀ (fun _ ↦ 0) n =
      ((crankNicolsonOp ι a ha τ hτ : H → H)^[n]) y₀ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [crankNicolsonSeq, Function.iterate_succ_apply', ih]

/-- **Optimal `O(τ)` backward Euler error estimate for inhomogeneous parabolic equations.**
For any `C²` strong solution `y` of `y' + A y = g` on `[0, T]` with coercive (possibly
non-symmetric) bilinear form `a`,
`‖y^n - y(n τ)‖ ≤ τ * ∫ s in 0..(n τ), ‖y'' s‖`. -/
@[main_result, folklore]
theorem backwardEuler_inhomogeneous_error_le (ha : IsCoercive a)
    {y y' y'' g : ℝ → H} {T τ : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy'_cont : ContinuousOn y' (Icc 0 T))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ContinuousOn y'' (Icc 0 T))
    (hpde : ∀ t ∈ Icc 0 T, g t - y' t ∈ parabolicOperator ι a (y t))
    (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    ‖backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y ((n : ℝ) * τ)‖ ≤
      τ * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖y'' s‖ := by
  have hsum : ‖backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n -
      y ((n : ℝ) * τ)‖ ≤
      τ * ∑ k ∈ Finset.range n,
        ∫ s in ((k : ℝ) * τ)..(((k : ℝ) + 1) * τ), ‖y'' s‖ := by
    induction n with
    | zero => simp [backwardEulerSeq]
    | succ n ih =>
      let tn : ℝ := (n : ℝ) * τ
      let tn1 : ℝ := ((n : ℝ) + 1) * τ
      have htn_nn : 0 ≤ tn := by dsimp [tn]; positivity
      have htn_le_tn1 : tn ≤ tn1 := by dsimp [tn, tn1]; linarith
      have htn1_le_T : tn1 ≤ T := by dsimp [tn1]; push_cast at hn; exact hn
      have htn_le_T : tn ≤ T := htn_le_tn1.trans htn1_le_T
      have hsub : Icc tn tn1 ⊆ Icc 0 T := Icc_subset_Icc htn_nn htn1_le_T
      have hsub_oo : Ioo tn tn1 ⊆ Ioo 0 T := fun t ht ↦
        ⟨htn_nn.trans_lt ht.1, ht.2.trans_le htn1_le_T⟩
      let d := y tn1 - y tn - τ • y' tn1
      have hy_res : y tn1 = resolventH ι a ha hτ (y tn + τ • g tn1 + d) := by
        have harg : y tn + τ • g tn1 + d = y tn1 + τ • (g tn1 - y' tn1) := by
          dsimp only [d]; rw [smul_sub]; abel
        rw [harg]
        exact (resolventH_apply_add_smul_eq ι a ha hτ
          (hpde tn1 ⟨htn_nn.trans htn_le_tn1, htn1_le_T⟩)).symm
      have herr_eq :
          backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) (n + 1) -
            y (((n + 1 : ℕ) : ℝ) * τ) =
          resolventH ι a ha hτ
            (backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y tn - d) := by
        rw [backwardEulerSeq, show (((n + 1 : ℕ) : ℝ) * τ) = tn1 by push_cast; rfl]
        rw [hy_res, ← map_sub]
        congr 1; abel
      have hd_le : ‖d‖ ≤ τ * ∫ s in tn..tn1, ‖y'' s‖ := by
        have hraw := backwardEuler_taylor_norm_le htn_le_tn1
          (hy_cont.mono hsub) (hy'_cont.mono hsub)
          (fun t ht ↦ hy t (hsub_oo ht)) (fun t ht ↦ hy' t (hsub_oo ht)) (hy''.mono hsub)
        have hlen : tn1 - tn = τ := by dsimp [tn, tn1]; ring
        rwa [hlen] at hraw
      have hstep :
          ‖backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) (n + 1) -
            y (((n + 1 : ℕ) : ℝ) * τ)‖ ≤
          ‖backwardEulerSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y tn‖ + ‖d‖ := by
        rw [herr_eq]
        exact (resolventH_norm_le ι a ha hτ _).trans (norm_sub_le _ _)
      rw [Finset.sum_range_succ, mul_add]
      exact hstep.trans (add_le_add (ih htn_le_T) hd_le)
  rwa [sum_intervalIntegral_grid hτ hy''.norm n hn] at hsum

/-- **Optimal `O(τ)` backward Euler error estimate for homogeneous parabolic equations.** -/
@[main_result, folklore]
theorem backwardEuler_homogeneous_error_le (ha : IsCoercive a)
    {y y' y'' : ℝ → H} {T τ : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy'_cont : ContinuousOn y' (Icc 0 T))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ContinuousOn y'' (Icc 0 T))
    (hpde : ∀ t ∈ Icc 0 T, -y' t ∈ parabolicOperator ι a (y t))
    (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    ‖((resolventH ι a ha hτ : H → H)^[n]) (y 0) - y ((n : ℝ) * τ)‖ ≤
      τ * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖y'' s‖ := by
  rw [← backwardEulerSeq_zero_forcing ι a ha hτ (y 0) n]
  exact backwardEuler_inhomogeneous_error_le ι a ha (g := fun _ ↦ 0) hτ hy_cont hy'_cont hy hy' hy''
    (fun t ht ↦ by simpa only [zero_sub] using hpde t ht) n hn

/-- **Optimal `O(τ²)` Crank–Nicolson error estimate for inhomogeneous parabolic equations.**
For any `C³` strong solution `y` of `y' + A y = g` on `[0, T]` with coercive (possibly
non-symmetric) bilinear form `a`,
`‖y_{CN}^n - y(n τ)‖ ≤ (τ² / 8) * ∫ s in 0..(n τ), ‖y''' s‖`. -/
@[main_result, folklore]
theorem crankNicolson_inhomogeneous_error_le (ha : IsCoercive a)
    {y y' y'' y''' g : ℝ → H} {T τ : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy'_cont : ContinuousOn y' (Icc 0 T))
    (hy''_cont : ContinuousOn y'' (Icc 0 T))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Ioo 0 T, HasDerivAt y'' (y''' t) t)
    (hy''' : ContinuousOn y''' (Icc 0 T))
    (hpde : ∀ t ∈ Icc 0 T, g t - y' t ∈ parabolicOperator ι a (y t))
    (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    ‖crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y ((n : ℝ) * τ)‖ ≤
      (τ ^ 2 / 8) * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖y''' s‖ := by
  have hsum : ‖crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n -
      y ((n : ℝ) * τ)‖ ≤
      (τ ^ 2 / 8) * ∑ k ∈ Finset.range n,
        ∫ s in ((k : ℝ) * τ)..(((k : ℝ) + 1) * τ), ‖y''' s‖ := by
    induction n with
    | zero => simp [crankNicolsonSeq]
    | succ n ih =>
      let tn : ℝ := (n : ℝ) * τ
      let tn1 : ℝ := ((n : ℝ) + 1) * τ
      have htn_nn : 0 ≤ tn := by dsimp [tn]; positivity
      have htn_le_tn1 : tn ≤ tn1 := by dsimp [tn, tn1]; linarith
      have htn1_le_T : tn1 ≤ T := by dsimp [tn1]; push_cast at hn; exact hn
      have htn_le_T : tn ≤ T := htn_le_tn1.trans htn1_le_T
      have hsub : Icc tn tn1 ⊆ Icc 0 T := Icc_subset_Icc htn_nn htn1_le_T
      have hsub_oo : Ioo tn tn1 ⊆ Ioo 0 T := fun t ht ↦
        ⟨htn_nn.trans_lt ht.1, ht.2.trans_le htn1_le_T⟩
      let d := y tn1 - y tn - (τ / 2) • (y' tn + y' tn1)
      have hy_res : y tn1 =
          crankNicolsonOp ι a ha τ hτ (y tn) +
            (τ / 2) • resolventH ι a ha (half_pos hτ) (g tn + g tn1) +
            resolventH ι a ha (half_pos hτ) d := by
        have hLHS := resolventH_apply_add_smul_eq ι a ha (half_pos hτ)
          (hpde tn1 ⟨htn_nn.trans htn_le_tn1, htn1_le_T⟩)
        have harg : y tn1 + (τ / 2) • (g tn1 - y' tn1) =
            (y tn - (τ / 2) • (g tn - y' tn)) + (τ / 2) • (g tn + g tn1) + d := by
          dsimp only [d]; rw [smul_sub, smul_sub, smul_add, smul_add]; abel
        rw [harg, map_add, map_add, map_smul,
          crankNicolsonOp_eq_resolventH_sub ι a ha hτ (hpde tn ⟨htn_nn, htn_le_T⟩)] at hLHS
        exact hLHS.symm
      have herr_eq :
          crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) (n + 1) -
            y (((n + 1 : ℕ) : ℝ) * τ) =
          crankNicolsonOp ι a ha τ hτ
            (crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y tn) -
            resolventH ι a ha (half_pos hτ) d := by
        rw [crankNicolsonSeq, show (((n + 1 : ℕ) : ℝ) * τ) = tn1 by push_cast; rfl]
        rw [hy_res, map_sub]
        dsimp only [tn]
        simp only [map_add, map_sub, smul_add]
        abel
      have hd_le : ‖d‖ ≤ (τ ^ 2 / 8) * ∫ s in tn..tn1, ‖y''' s‖ := by
        have hraw := crankNicolson_taylor_norm_le htn_le_tn1
          (hy_cont.mono hsub) (hy'_cont.mono hsub) (hy''_cont.mono hsub)
          (fun t ht ↦ hy t (hsub_oo ht)) (fun t ht ↦ hy' t (hsub_oo ht))
          (fun t ht ↦ hy'' t (hsub_oo ht)) (hy'''.mono hsub)
        have hlen : tn1 - tn = τ := by dsimp [tn, tn1]; ring
        rwa [hlen] at hraw
      have hstep :
          ‖crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) (n + 1) -
            y (((n + 1 : ℕ) : ℝ) * τ)‖ ≤
          ‖crankNicolsonSeq ι a ha τ hτ (y 0) (fun k ↦ g ((k : ℝ) * τ)) n - y tn‖ + ‖d‖ := by
        rw [herr_eq]
        exact (norm_sub_le _ _).trans (add_le_add
          (crankNicolsonOp_norm_le ι a ha hτ _)
          (resolventH_norm_le ι a ha (half_pos hτ) _))
      rw [Finset.sum_range_succ, mul_add]
      exact hstep.trans (add_le_add (ih htn_le_T) hd_le)
  rwa [sum_intervalIntegral_grid hτ hy'''.norm n hn] at hsum

/-- **Optimal `O(τ²)` Crank–Nicolson error estimate for homogeneous parabolic equations.** -/
@[main_result, folklore]
theorem crankNicolson_homogeneous_error_le (ha : IsCoercive a)
    {y y' y'' y''' : ℝ → H} {T τ : ℝ} (hτ : 0 < τ)
    (hy_cont : ContinuousOn y (Icc 0 T))
    (hy'_cont : ContinuousOn y' (Icc 0 T))
    (hy''_cont : ContinuousOn y'' (Icc 0 T))
    (hy : ∀ t ∈ Ioo 0 T, HasDerivAt y (y' t) t)
    (hy' : ∀ t ∈ Ioo 0 T, HasDerivAt y' (y'' t) t)
    (hy'' : ∀ t ∈ Ioo 0 T, HasDerivAt y'' (y''' t) t)
    (hy''' : ContinuousOn y''' (Icc 0 T))
    (hpde : ∀ t ∈ Icc 0 T, -y' t ∈ parabolicOperator ι a (y t))
    (n : ℕ) (hn : (n : ℝ) * τ ≤ T) :
    ‖((crankNicolsonOp ι a ha τ hτ : H → H)^[n]) (y 0) - y ((n : ℝ) * τ)‖ ≤
      (τ ^ 2 / 8) * ∫ s in (0 : ℝ)..((n : ℝ) * τ), ‖y''' s‖ := by
  rw [← crankNicolsonSeq_zero_forcing ι a ha hτ (y 0) n]
  exact crankNicolson_inhomogeneous_error_le ι a ha (g := fun _ ↦ 0) hτ hy_cont hy'_cont hy''_cont
    hy hy' hy'' hy''' (fun t ht ↦ by simpa only [zero_sub] using hpde t ht) n hn

end BackwardEulerAndCrankNicolson

section SemigroupInstantiation

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  (ι : V →L[ℝ] H) (a : V →L[ℝ] V →L[ℝ] ℝ)
  (hι_dense : DenseRange ι) (ha : IsCoercive a)

/-- **Concrete `O(τ)` backward Euler convergence on variational semigroup domain trajectories.**
If `w₀ ∈ A v₀` and `z₀ ∈ A w₀`, then `‖R_τ^n v₀ - S(n τ) v₀‖ ≤ n τ² ‖z₀‖` for all `τ > 0`
and `n : ℕ`. Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 3, implicit Euler approximation" (relation := adapted)]
theorem backwardEuler_semigroup_domain_error_le {v₀ w₀ z₀ : H}
    (hw : w₀ ∈ parabolicOperator ι a v₀) (hz : z₀ ∈ parabolicOperator ι a w₀)
    {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖((resolventH ι a ha hτ : H → H)^[n]) v₀ - semigroup ι a hι_dense ha ((n : ℝ) * τ) v₀‖ ≤
      (n : ℝ) * τ ^ 2 * ‖z₀‖ := by
  let T : ℝ := (n : ℝ) * τ
  let y : ℝ → H := fun t ↦ semigroup ι a hι_dense ha t v₀
  let y' : ℝ → H := fun t ↦ -semigroup ι a hι_dense ha t w₀
  let y'' : ℝ → H := fun t ↦ semigroup ι a hι_dense ha t z₀
  have hraw := backwardEuler_homogeneous_error_le ι a ha (y := y) (y' := y') (y'' := y'')
    (T := T) hτ
    ((continuousOn_semigroup_apply ι a hι_dense ha v₀).mono fun _ ht ↦ ht.1)
    ((continuousOn_semigroup_apply ι a hι_dense ha w₀).neg.mono fun _ ht ↦ ht.1)
    (fun t ht ↦ (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw ht.1).1)
    (fun t ht ↦ by
      have hd := (hasDerivAt_semigroup_of_mem ι a hι_dense ha hz ht.1).1.neg
      exact hd.congr_deriv (neg_neg _))
    ((continuousOn_semigroup_apply ι a hι_dense ha z₀).mono fun _ ht ↦ ht.1)
    (fun t ht ↦ by
      dsimp only [y, y']
      rw [neg_neg]
      rcases ht.1.eq_or_lt with rfl | hpos
      · simpa only [semigroup_zero, ContinuousLinearMap.id_apply] using hw
      · exact (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw hpos).2)
    n le_rfl
  have h0 : y 0 = v₀ := by simp [y, semigroup_zero]
  rw [h0] at hraw
  have hint_le : ∫ s in (0 : ℝ)..T, ‖y'' s‖ ≤ T * ‖z₀‖ := by
    calc ∫ s in (0 : ℝ)..T, ‖y'' s‖
        ≤ ∫ _ in (0 : ℝ)..T, ‖z₀‖ :=
          intervalIntegral.integral_mono_on (by dsimp [T]; positivity)
            (((continuousOn_semigroup_apply ι a hι_dense ha z₀).norm.mono fun _ ht ↦
              ht.1).intervalIntegrable_of_Icc (by dsimp [T]; positivity))
            intervalIntegrable_const
            (fun s _ ↦ semigroup_norm_le ι a hι_dense ha s z₀)
      _ = T * ‖z₀‖ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hint_le hτ.le).trans_eq (by dsimp [T]; ring))

/-- **Concrete `O(τ²)` Crank–Nicolson convergence on variational semigroup domain trajectories.**
If `w₀ ∈ A v₀`, `z₀ ∈ A w₀`, and `u₀ ∈ A z₀`, then
`‖C_τ^n v₀ - S(n τ) v₀‖ ≤ (n τ³ / 8) ‖u₀‖` for all `τ > 0` and `n : ℕ`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983 "Chapter 3, resolvent approximation" (relation := adapted)]
theorem crankNicolson_semigroup_domain_error_le {v₀ w₀ z₀ u₀ : H}
    (hw : w₀ ∈ parabolicOperator ι a v₀) (hz : z₀ ∈ parabolicOperator ι a w₀)
    (hu : u₀ ∈ parabolicOperator ι a z₀) {τ : ℝ} (hτ : 0 < τ) (n : ℕ) :
    ‖((crankNicolsonOp ι a ha τ hτ : H → H)^[n]) v₀ -
        semigroup ι a hι_dense ha ((n : ℝ) * τ) v₀‖ ≤
      (n : ℝ) * τ ^ 3 / 8 * ‖u₀‖ := by
  let T : ℝ := (n : ℝ) * τ
  let y : ℝ → H := fun t ↦ semigroup ι a hι_dense ha t v₀
  let y' : ℝ → H := fun t ↦ -semigroup ι a hι_dense ha t w₀
  let y'' : ℝ → H := fun t ↦ semigroup ι a hι_dense ha t z₀
  let y''' : ℝ → H := fun t ↦ -semigroup ι a hι_dense ha t u₀
  have hraw := crankNicolson_homogeneous_error_le ι a ha
    (y := y) (y' := y') (y'' := y'') (y''' := y''') (T := T) hτ
    ((continuousOn_semigroup_apply ι a hι_dense ha v₀).mono fun _ ht ↦ ht.1)
    ((continuousOn_semigroup_apply ι a hι_dense ha w₀).neg.mono fun _ ht ↦ ht.1)
    ((continuousOn_semigroup_apply ι a hι_dense ha z₀).mono fun _ ht ↦ ht.1)
    (fun t ht ↦ (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw ht.1).1)
    (fun t ht ↦ by
      have hd := (hasDerivAt_semigroup_of_mem ι a hι_dense ha hz ht.1).1.neg
      exact hd.congr_deriv (neg_neg _))
    (fun t ht ↦ (hasDerivAt_semigroup_of_mem ι a hι_dense ha hu ht.1).1)
    ((continuousOn_semigroup_apply ι a hι_dense ha u₀).neg.mono fun _ ht ↦ ht.1)
    (fun t ht ↦ by
      dsimp only [y, y']
      rw [neg_neg]
      rcases ht.1.eq_or_lt with rfl | hpos
      · simpa only [semigroup_zero, ContinuousLinearMap.id_apply] using hw
      · exact (hasDerivAt_semigroup_of_mem ι a hι_dense ha hw hpos).2)
    n le_rfl
  have h0 : y 0 = v₀ := by simp [y, semigroup_zero]
  rw [h0] at hraw
  have hint_le : ∫ s in (0 : ℝ)..T, ‖y''' s‖ ≤ T * ‖u₀‖ := by
    calc ∫ s in (0 : ℝ)..T, ‖y''' s‖
        ≤ ∫ _ in (0 : ℝ)..T, ‖u₀‖ :=
          intervalIntegral.integral_mono_on (by dsimp [T]; positivity)
            (((continuousOn_semigroup_apply ι a hι_dense ha u₀).neg.norm.mono fun _ ht ↦
              ht.1).intervalIntegrable_of_Icc (by dsimp [T]; positivity))
            intervalIntegrable_const
            (fun s _ ↦ by
              dsimp only [y''']
              rw [norm_neg]
              exact semigroup_norm_le ι a hι_dense ha s u₀)
      _ = T * ‖u₀‖ := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  exact hraw.trans ((mul_le_mul_of_nonneg_left hint_le (by positivity)).trans_eq
    (by dsimp [T]; ring))

end SemigroupInstantiation

end OptimizationDynamics.PDE.Parabolic
