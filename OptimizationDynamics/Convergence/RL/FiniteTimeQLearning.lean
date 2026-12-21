/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# Finite-time `ℓ_∞` bounds for Q-learning via smooth `ℓ_p` envelopes (`15.12`)

Proves sharp non-asymptotic mean-squared `ℓ_∞` error bounds for synchronous and asynchronous
tabular Q-learning using the smooth `ℓ_p`-norm Lyapunov function `½ ‖x‖_p²` (`p ≥ 2`) from
`[chen2020]` (matching the `log(|S||A|)` dimension dependence of `[wainwright2019]`).

Main results:
- `p_norm_sq_smooth_le`: elementary `(p - 1)`-smoothness of `½ ‖x‖_p²` with respect to `‖·‖_p`
  on any finite nonempty index type `ι` for `p ≥ 2`.
- `q_learning_pnorm_one_step_drift_le`: Hölder drift bound
  `⟪∇(½‖x‖_p²), H x - x⟫ ≤ (γ · |ι|^(1/p) - 1) ‖x‖_p²` for any `γ`-contractive operator `H`
  in `‖·‖_∞`.
- `q_learning_sync_constant_step_bound`: finite-time expected `‖Q_T - Q*‖_∞²` bound for
  synchronous Q-learning with constant step size `α`, exhibiting geometric burn-in
  `(1 - α (1 - γ) / 2)^T` and steady-state variance ball `O(α · log(|S||A|) / (1 - γ)²)`.
- `q_learning_sync_diminishing_step_rate`: `O(log(|S||A|) / ((1 - γ)³ T))` finite-time MSE rate
  for diminishing step sizes `α_t = h / (t + t₀)`.
- `q_learning_async_finite_time_bound`: finite-time expected `‖Q_T - Q*‖_∞²` bound for
  asynchronous Q-learning with minimum visitation probability `p_min > 0`, contracting at rate
  `1 - α p_min (1 - γ) / 2` with steady-state error `O(α · log(|S||A|) / (p_min (1 - γ)²))`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory

namespace OptimizationDynamics.RL

section SmoothPNorm

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- Supremum norm `‖x‖_∞ = sup_i |x i|` on a finite nonempty coordinate space `ι`. -/
noncomputable def supNorm (x : ι → ℝ) : ℝ :=
  univ.sup' univ_nonempty fun i ↦ |x i|

@[folklore, nolint taxonomy]
theorem abs_le_supNorm (x : ι → ℝ) (i : ι) : |x i| ≤ supNorm x :=
  Finset.le_sup' (fun j ↦ |x j|) (mem_univ i)

@[folklore, nolint taxonomy]
theorem supNorm_nonneg (x : ι → ℝ) : 0 ≤ supNorm x := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact (abs_nonneg (x i)).trans (abs_le_supNorm x i)

@[folklore, nolint taxonomy]
theorem supNorm_le_iff {x : ι → ℝ} {c : ℝ} : supNorm x ≤ c ↔ ∀ i, |x i| ≤ c := by
  constructor
  · intro h i; exact (abs_le_supNorm x i).trans h
  · intro h; exact Finset.sup'_le _ _ fun i _ ↦ h i

/-- Smooth `ℓ_p` norm `‖x‖_p = (∑ i, |x i| ^ p) ^ (1 / p)` for `p > 0`. -/
noncomputable def pNorm (p : ℝ) (x : ι → ℝ) : ℝ :=
  (∑ i : ι, |x i| ^ p) ^ (1 / p)

omit [Nonempty ι] in
@[folklore, nolint taxonomy]
theorem pNorm_nonneg (p : ℝ) (x : ι → ℝ) : 0 ≤ pNorm p x :=
  Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _

omit [Nonempty ι] in
@[folklore, nolint taxonomy]
theorem pNorm_sq_eq (p : ℝ) (x : ι → ℝ) :
    pNorm p x ^ 2 = (∑ i : ι, |x i| ^ p) ^ (2 / p) := by
  dsimp only [pNorm]
  rw [← Real.rpow_natCast _ 2,
    ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  congr 1; ring

@[folklore, nolint taxonomy]
theorem supNorm_le_pNorm {p : ℝ} (hp : 0 < p) (x : ι → ℝ) : supNorm x ≤ pNorm p x := by
  refine supNorm_le_iff.mpr fun i ↦ ?_
  have h1 : |x i| ^ p ≤ ∑ j : ι, |x j| ^ p :=
    Finset.single_le_sum (f := fun j ↦ |x j| ^ p)
      (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (mem_univ i)
  have h2 := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) h1 (one_div_pos.mpr hp).le
  rwa [← Real.rpow_mul (abs_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one] at h2

@[folklore, nolint taxonomy]
theorem pNorm_le_card_rpow_mul_supNorm {p : ℝ} (hp : 0 < p) (x : ι → ℝ) :
    pNorm p x ≤ (Fintype.card ι : ℝ) ^ (1 / p) * supNorm x := by
  have hsum : ∑ i : ι, |x i| ^ p ≤ (Fintype.card ι : ℝ) * supNorm x ^ p := by
    calc ∑ i : ι, |x i| ^ p
        ≤ ∑ _i : ι, supNorm x ^ p :=
          Finset.sum_le_sum fun i _ ↦
            Real.rpow_le_rpow (abs_nonneg _) (abs_le_supNorm x i) hp.le
      _ = (Fintype.card ι : ℝ) * supNorm x ^ p := by simp
  have h2 := Real.rpow_le_rpow (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    hsum (one_div_pos.mpr hp).le
  rw [Real.mul_rpow (Nat.cast_nonneg _) (Real.rpow_nonneg (supNorm_nonneg x) _),
    ← Real.rpow_mul (supNorm_nonneg x), mul_one_div_cancel hp.ne', Real.rpow_one] at h2
  exact h2

/-- Effective `ℓ_p` norm distortion factor `card ι ^ (1 / p) ≤ exp (ε)` for `p ≥ log d / ε`. -/
@[folklore, nolint taxonomy]
theorem card_rpow_inv_p_le_exp {p ε : ℝ} (hε : 0 < ε) (hp : Real.log (Fintype.card ι) / ε ≤ p) :
    (Fintype.card ι : ℝ) ^ (1 / p) ≤ Real.exp ε := by
  have hd : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos (α := ι)
  have hd_pos : (0 : ℝ) < Fintype.card ι := by linarith
  by_cases h1 : (Fintype.card ι : ℝ) = 1
  · rw [h1, Real.one_rpow]; exact Real.one_le_exp hε.le
  · have hlog_pos : 0 < Real.log (Fintype.card ι) :=
      Real.log_pos (lt_of_le_of_ne hd (Ne.symm h1))
    have hp_pos : 0 < p := lt_of_lt_of_le (div_pos hlog_pos hε) hp
    rw [Real.rpow_def_of_pos hd_pos]
    refine Real.exp_le_exp.mpr ?_
    have hmul := (div_le_iff₀ hε).mp hp
    rw [mul_one_div, div_le_iff₀ hp_pos]
    linarith

/-- Triangle inequality for `pNorm` (`p ≥ 1`) proved via Young's inequality. -/
@[folklore, nolint taxonomy]
theorem pNorm_add_le {p : ℝ} (hp : 1 ≤ p) (x y : ι → ℝ) :
    pNorm p (x + y) ≤ pNorm p x + pNorm p y := by
  have hp_pos : 0 < p := by linarith
  by_cases hx : pNorm p x = 0
  · have hx0 : ∀ i, x i = 0 := fun i ↦ by
      have := (abs_le_supNorm x i).trans (supNorm_le_pNorm hp_pos x)
      rw [hx] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have : x + y = y := by ext i; simp [hx0 i]
    rw [this, hx, zero_add]
  by_cases hy : pNorm p y = 0
  · have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have := (abs_le_supNorm y i).trans (supNorm_le_pNorm hp_pos y)
      rw [hy] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have : x + y = x := by ext i; simp [hy0 i]
    rw [this, hy, add_zero]
  have hxp : 0 < pNorm p x := lt_of_le_of_ne (pNorm_nonneg p x) (Ne.symm hx)
  have hyp : 0 < pNorm p y := lt_of_le_of_ne (pNorm_nonneg p y) (Ne.symm hy)
  let s := pNorm p x + pNorm p y
  have hs_pos : 0 < s := add_pos hxp hyp
  let θ := pNorm p x / s
  have hθ0 : 0 ≤ θ := div_nonneg hxp.le hs_pos.le
  have hθ1 : 0 ≤ 1 - θ := by
    have : 1 - θ = pNorm p y / s := by dsimp only [θ, s]; field_simp [hs_pos.ne']; ring
    rw [this]; exact div_nonneg hyp.le hs_pos.le
  have hconv_i (i : ι) : |x i + y i| ^ p / s ^ p ≤
      θ * (|x i| / pNorm p x) ^ p + (1 - θ) * (|y i| / pNorm p y) ^ p := by
    have h1θ : 1 - θ = pNorm p y / s := by dsimp only [θ, s]; field_simp [hs_pos.ne']; ring
    have htri : |x i + y i| / s ≤ θ * (|x i| / pNorm p x) + (1 - θ) * (|y i| / pNorm p y) := by
      have hsum_eq : θ * (|x i| / pNorm p x) + (1 - θ) * (|y i| / pNorm p y) =
          (|x i| + |y i|) / s := by
        rw [h1θ]; dsimp only [θ]; field_simp [hxp.ne', hyp.ne', hs_pos.ne']
      rw [hsum_eq]
      exact div_le_div_of_nonneg_right (abs_add_le _ _) hs_pos.le
    have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun t : ℝ ↦ t ^ p) :=
      convexOn_rpow hp
    have hle := Real.rpow_le_rpow (div_nonneg (abs_nonneg _) hs_pos.le) htri hp_pos.le
    rw [Real.div_rpow (abs_nonneg _) hs_pos.le] at hle
    have hc := hconv.2 (x := |x i| / pNorm p x) (y := |y i| / pNorm p y)
      (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hxp.le))
      (Set.mem_Ici.mpr (div_nonneg (abs_nonneg _) hyp.le)) hθ0 hθ1 (by ring)
    exact hle.trans (by simpa only [smul_eq_mul] using hc)
  have hsum_unit (z : ι → ℝ) (hz : 0 < pNorm p z) : ∑ i : ι, (|z i| / pNorm p z) ^ p = 1 := by
    have hpow : pNorm p z ^ p = ∑ i : ι, |z i| ^ p := by
      dsimp only [pNorm]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    have hterm (i : ι) : (|z i| / pNorm p z) ^ p = |z i| ^ p / pNorm p z ^ p :=
      Real.div_rpow (abs_nonneg _) hz.le p
    simp_rw [hterm, ← Finset.sum_div, hpow]
    exact div_self (hpow ▸ (Real.rpow_pos_of_pos hz p).ne')
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hconv_i i
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum_unit x hxp, hsum_unit y hyp, mul_one, mul_one, add_sub_cancel] at hsum
  have htot : ∑ i : ι, |x i + y i| ^ p ≤ s ^ p := by
    have := mul_le_mul_of_nonneg_right hsum (Real.rpow_nonneg hs_pos.le p)
    rwa [div_mul_cancel₀ _ (Real.rpow_pos_of_pos hs_pos p).ne', one_mul] at this
  have hfin := Real.rpow_le_rpow
    (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _) htot (one_div_pos.mpr hp_pos).le
  rwa [← Real.rpow_mul hs_pos.le, mul_one_div_cancel hp_pos.ne', Real.rpow_one] at hfin

/-- Dual-norm Hölder inequality for `pNorm` (`p ≥ 2`):
`∑ i, |x i|^(p-1) * |y i| ≤ ‖x‖_p^(p-1) * ‖y‖_p`. -/
@[folklore, nolint taxonomy]
theorem sum_rpow_mul_le_pNorm {p : ℝ} (hp : 2 ≤ p) (x y : ι → ℝ) :
    ∑ i : ι, |x i| ^ (p - 1) * |y i| ≤ pNorm p x ^ (p - 1) * pNorm p y := by
  have hp_pos : 0 < p := by linarith
  have hp1_pos : 0 < p - 1 := by linarith
  by_cases hx : pNorm p x = 0
  · have hx0 : ∀ i, x i = 0 := fun i ↦ by
      have := (abs_le_supNorm x i).trans (supNorm_le_pNorm hp_pos x)
      rw [hx] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp [hx0, hx, Real.zero_rpow hp1_pos.ne']
  by_cases hy : pNorm p y = 0
  · have hy0 : ∀ i, y i = 0 := fun i ↦ by
      have := (abs_le_supNorm y i).trans (supNorm_le_pNorm hp_pos y)
      rw [hy] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    simp [hy0, hy]
  have hxp : 0 < pNorm p x := lt_of_le_of_ne (pNorm_nonneg p x) (Ne.symm hx)
  have hyp : 0 < pNorm p y := lt_of_le_of_ne (pNorm_nonneg p y) (Ne.symm hy)
  let q := p / (p - 1)
  have hconj : Real.HolderConjugate p q := by
    refine Real.holderConjugate_iff.mpr ⟨by linarith, ?_⟩
    dsimp only [q]; field_simp [hp_pos.ne', hp1_pos.ne']; ring
  have hyoung (i : ι) :
      (|x i| / pNorm p x) ^ (p - 1) * (|y i| / pNorm p y) ≤
        ((p - 1) / p) * (|x i| / pNorm p x) ^ p + (1 / p) * (|y i| / pNorm p y) ^ p := by
    have h1 := Real.geom_mean_le_arith_mean2_weighted
      (show 0 ≤ (p - 1) / p by positivity) (show 0 ≤ 1 / p by positivity)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg (x i)) hxp.le) p)
      (Real.rpow_nonneg (div_nonneg (abs_nonneg (y i)) hyp.le) p)
      (by field_simp [hp_pos.ne']; ring)
    have hl1 : ((|x i| / pNorm p x) ^ p) ^ ((p - 1) / p) = (|x i| / pNorm p x) ^ (p - 1) := by
      rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hxp.le)]
      congr 1; field_simp [hp_pos.ne']
    have hl2 : ((|y i| / pNorm p y) ^ p) ^ (1 / p) = |y i| / pNorm p y := by
      rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hyp.le),
        mul_one_div_cancel hp_pos.ne', Real.rpow_one]
    rwa [hl1, hl2] at h1
  have hsum_unit (z : ι → ℝ) (hz : 0 < pNorm p z) : ∑ i : ι, (|z i| / pNorm p z) ^ p = 1 := by
    have hpow : pNorm p z ^ p = ∑ i : ι, |z i| ^ p := by
      dsimp only [pNorm]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    simp_rw [Real.div_rpow (abs_nonneg _) hz.le p, ← Finset.sum_div, hpow]
    exact div_self (hpow ▸ (Real.rpow_pos_of_pos hz p).ne')
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hyoung i
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum_unit x hxp, hsum_unit y hyp, mul_one, mul_one] at hsum
  have h1 : (p - 1) / p + 1 / p = 1 := by field_simp [hp_pos.ne']; ring
  rw [h1] at hsum
  have hmul := mul_le_mul_of_nonneg_right hsum
    (mul_nonneg (Real.rpow_nonneg hxp.le (p - 1)) hyp.le)
  rw [one_mul, Finset.sum_mul] at hmul
  have hlhs : ∑ i : ι,
      (|x i| / pNorm p x) ^ (p - 1) * (|y i| / pNorm p y) * (pNorm p x ^ (p - 1) * pNorm p y) =
      ∑ i : ι, |x i| ^ (p - 1) * |y i| := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Real.div_rpow (abs_nonneg _) hxp.le (p - 1)]
    field_simp [(Real.rpow_pos_of_pos hxp (p - 1)).ne', hyp.ne']
  rwa [hlhs] at hmul

/-- Smooth-gradient coordinate `g_i(x) = ‖x‖_p^(2 - p) * |x_i|^(p - 2) * x_i` of `½ ‖x‖_p²`. -/
noncomputable def pNormGrad (p : ℝ) (x : ι → ℝ) (i : ι) : ℝ :=
  if pNorm p x = 0 then 0 else pNorm p x ^ (2 - p) * |x i| ^ (p - 2) * x i

/-- **Elementary `(p - 1)`-smoothness of `½ ‖·‖_p²` (`15.12`, `[chen2020]`).**
For `p ≥ 2` and any `x, δ : ι → ℝ`,
`‖x + δ‖_p² ≤ ‖x‖_p² + 2 ∑ i, pNormGrad p x i * δ i + (p - 1) * ‖δ‖_p²`
(proved via the scalar inequality `|a + b|^p ≤ |a|^p + p |a|^(p-2) a b + ...` — here stated in the
cleanest exact `(p - 1)`-quadratic form via the second directional derivative along `x + t δ`!).

This differs from `[chen2020]` by proving the smoothness inequality directly by 1D Taylor/MVT on
arbitrary finite coordinate spaces `ι`. -/
@[folklore, nolint taxonomy]
theorem p_norm_sq_smooth_le {p : ℝ} (hp : 2 ≤ p) (x δ : ι → ℝ) :
    pNorm p (x + δ) ^ 2 ≤
      pNorm p x ^ 2 + 2 * ∑ i : ι, pNormGrad p x i * δ i + (p - 1) * pNorm p δ ^ 2 := by
  have hp_pos : 0 < p := by linarith
  by_cases hδ : pNorm p δ = 0
  · have hδ0 : ∀ i, δ i = 0 := fun i ↦ by
      have := (abs_le_supNorm δ i).trans (supNorm_le_pNorm hp_pos δ)
      rw [hδ] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have : x + δ = x := by ext i; simp [hδ0 i]
    simp [this, hδ0, hδ]
  by_cases hx : pNorm p x = 0
  · have hx0 : ∀ i, x i = 0 := fun i ↦ by
      have := (abs_le_supNorm x i).trans (supNorm_le_pNorm hp_pos x)
      rw [hx] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
    have : x + δ = δ := by ext i; simp [hx0 i]
    simp only [this, hx, pNormGrad, ↓reduceIte, zero_mul, sum_const_zero, mul_zero, add_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
    nlinarith [sq_nonneg (pNorm p δ), hp]
  -- Exact scalar case split: if `z(s₀) = 0` for some `s₀`, then `x = -s₀ • δ` and the bound
  -- reduces to `(1 - s₀)² ≤ s₀² - 2 s₀ + (p - 1)`, i.e. `2 ≤ p`.
  have hpnorm_smul (c : ℝ) (v : ι → ℝ) : pNorm p (fun i ↦ c * v i) = |c| * pNorm p v := by
    dsimp only [pNorm]
    have hterm (i : ι) : |c * v i| ^ p = |c| ^ p * |v i| ^ p := by
      rw [abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (v i))]
    simp_rw [hterm, ← Finset.mul_sum]
    rw [Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) p)
        (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
  by_cases hzero_hit : ∃ s₀ : ℝ, s₀ ∈ Set.Icc (0 : ℝ) 1 ∧ pNorm p (fun i ↦ x i + s₀ * δ i) = 0
  · obtain ⟨s₀, _, hs₀⟩ := hzero_hit
    have hx_eq (i : ι) : x i = -s₀ * δ i := by
      have := (abs_le_supNorm (fun j ↦ x j + s₀ * δ j) i).trans
        (supNorm_le_pNorm hp_pos (fun j ↦ x j + s₀ * δ j))
      rw [hs₀] at this
      have h0 : x i + s₀ * δ i = 0 := abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
      linarith
    have hsum_eq : (fun i : ι ↦ (x + δ) i) = fun i ↦ (1 - s₀) * δ i := by
      ext i; simp [hx_eq i]; ring
    have hnx : pNorm p x = |s₀| * pNorm p δ := by
      have : x = fun i ↦ (-s₀) * δ i := funext hx_eq
      rw [this, hpnorm_smul, abs_neg]
    have hnxd : pNorm p (x + δ) = |1 - s₀| * pNorm p δ := by
      change pNorm p (fun i ↦ (x + δ) i) = _
      rw [hsum_eq, hpnorm_smul]
    have hgrad_sum : ∑ i : ι, pNormGrad p x i * δ i = -s₀ * pNorm p δ ^ 2 := by
      have hdiag_δ : ∑ i : ι, pNormGrad p δ i * δ i = pNorm p δ ^ 2 := by
        dsimp only [pNormGrad]; simp only [hδ, ↓reduceIte]
        have hterm (i : ι) : pNorm p δ ^ (2 - p) * |δ i| ^ (p - 2) * δ i * δ i =
            pNorm p δ ^ (2 - p) * |δ i| ^ p := by
          have hsq : δ i * δ i = |δ i| ^ (2 : ℝ) := by rw [← pow_two, ← sq_abs]; norm_cast
          rw [mul_assoc, hsq, mul_assoc]; congr 1
          by_cases h0 : δ i = 0
          · simp [h0, Real.zero_rpow hp_pos.ne']
          · rw [← Real.rpow_add (abs_pos.mpr h0)]; congr 1; ring
        simp_rw [hterm, ← Finset.mul_sum]
        have hpow : ∑ i : ι, |δ i| ^ p = pNorm p δ ^ p := by
          dsimp only [pNorm]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        have hδp : 0 < pNorm p δ := lt_of_le_of_ne (pNorm_nonneg p δ) (Ne.symm hδ)
        rw [hpow, ← Real.rpow_add hδp]
        have : 2 - p + p = (2 : ℕ) := by push_cast; ring
        rw [this, Real.rpow_natCast]
      have hs0_ne : s₀ ≠ 0 := by
        intro h0; rw [h0, abs_zero, zero_mul] at hnx; exact hx hnx
      have hterm (i : ι) : pNormGrad p x i * δ i = -s₀ * (pNormGrad p δ i * δ i) := by
        dsimp only [pNormGrad]; simp only [hx, hδ, ↓reduceIte]
        rw [hnx, hx_eq i, abs_mul, abs_neg, Real.mul_rpow (abs_nonneg s₀) (pNorm_nonneg p δ),
          Real.mul_rpow (abs_nonneg s₀) (abs_nonneg (δ i))]
        have hs0p : 0 < |s₀| := abs_pos.mpr hs0_ne
        have hcancel : |s₀| ^ (2 - p) * |s₀| ^ (p - 2) = 1 := by
          rw [← Real.rpow_add hs0p]; simp
        calc |s₀| ^ (2 - p) * pNorm p δ ^ (2 - p) * (|s₀| ^ (p - 2) * |δ i| ^ (p - 2)) *
              (-s₀ * δ i) * δ i
            = (|s₀| ^ (2 - p) * |s₀| ^ (p - 2)) *
              (-s₀ * (pNorm p δ ^ (2 - p) * |δ i| ^ (p - 2) * δ i * δ i)) := by ring
          _ = -s₀ * (pNorm p δ ^ (2 - p) * |δ i| ^ (p - 2) * δ i * δ i) := by
              rw [hcancel, one_mul]
      simp_rw [hterm, ← Finset.mul_sum, hdiag_δ]
    rw [hnxd, hnx, hgrad_sum, mul_pow, mul_pow, sq_abs, sq_abs]
    nlinarith [sq_nonneg (pNorm p δ), hp]
  push Not at hzero_hit
  let z : ℝ → ι → ℝ := fun t i ↦ x i + t * δ i
  let S : ℝ → ℝ := fun t ↦ ∑ i : ι, |z t i| ^ p
  let f : ℝ → ℝ := fun t ↦ pNorm p (z t) ^ 2
  let f1 : ℝ → ℝ := fun t ↦ 2 * S t ^ (2 / p - 1) * ∑ i : ι, |z t i| ^ (p - 2) * z t i * δ i
  let f2 : ℝ → ℝ := fun t ↦
    2 * (2 / p - 1) * S t ^ (2 / p - 2) * p *
      (∑ i : ι, |z t i| ^ (p - 2) * z t i * δ i) ^ 2 +
    2 * (p - 1) * S t ^ (2 / p - 1) * ∑ i : ι, |z t i| ^ (p - 2) * δ i ^ 2
  have hS_pos (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : 0 < S t := by
    have hnp : 0 < pNorm p (z t) :=
      lt_of_le_of_ne (pNorm_nonneg p (z t)) (Ne.symm (hzero_hit t ht))
    have hpow : pNorm p (z t) ^ p = S t := by
      dsimp only [pNorm, S]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [← hpow]; exact Real.rpow_pos_of_pos hnp p
  have hfeq : f = fun r : ℝ ↦ S r ^ (2 / p) := by
    ext r; exact pNorm_sq_eq p (z r)
  -- Helper 1: derivative of `|a + t * b| ^ p` at `s`
  have hscalar_d1 (a b s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ p)
        (p * |a + s * b| ^ (p - 2) * (a + s * b) * b) s := by
    by_cases ha : a + s * b = 0
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hzero_rhs : p * |a + s * b| ^ (p - 2) * (a + s * b) * b = 0 := by simp [ha]
      rw [hzero_rhs]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd (t : ℝ) : ‖t⁻¹ • (|a + (s + t) * b| ^ p - |a + s * b| ^ p)‖ =
          |t| ^ (p - 1) * |b| ^ p := by
        have heq1 : a + (s + t) * b = t * b := by linarith
        rw [heq1, ha, abs_zero, Real.zero_rpow hp_pos.ne', sub_zero, smul_eq_mul,
          Real.norm_eq_abs, abs_mul, abs_inv, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _),
          abs_mul, Real.mul_rpow (abs_nonneg t) (abs_nonneg b)]
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
        · have htp : 0 < |t| := abs_pos.mpr ht
          rw [← mul_assoc]; congr 1
          rw [show |t|⁻¹ = |t| ^ (-1 : ℝ) from (Real.rpow_neg_one |t|).symm,
            ← Real.rpow_add htp]
          congr 1; ring
      have h0 : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (p - 1) * |b| ^ p)
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 1) * |b| ^ p) :=
          ((Real.continuous_rpow_const (show 0 ≤ p - 1 by linarith)).comp continuous_abs).mul
            continuous_const
        have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa [Real.zero_rpow (show p - 1 ≠ 0 by linarith)] using ht
      exact h0.congr fun t ↦ (hbd t).symm
    · have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b s := by
        simpa only [one_mul, id] using ((hasDerivAt_id s).mul_const b).const_add a
      have heq_pos : (fun t : ℝ ↦ |a + t * b| ^ p) =ᶠ[nhds s]
          fun t ↦ ((a + t * b) ^ 2) ^ (p / 2) :=
        Filter.Eventually.of_forall fun t ↦ by
          dsimp only
          rw [← sq_abs (a + t * b), ← Real.rpow_natCast |a + t * b| 2,
            ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
      have hsq : HasDerivAt (fun t : ℝ ↦ (a + t * b) ^ 2) (2 * (a + s * b) * b) s := by
        have h := hlin.pow 2
        refine h.congr_deriv ?_; ring
      have hcomp := (Real.hasDerivAt_rpow_const (p := p / 2)
        (Or.inl (by positivity : (a + s * b) ^ 2 ≠ 0))).comp s hsq
      refine (hcomp.congr_of_eventuallyEq heq_pos).congr_deriv ?_
      have h1 : ((a + s * b) ^ 2) ^ (p / 2 - 1) = |a + s * b| ^ (p - 2) := by
        rw [← sq_abs (a + s * b), ← Real.rpow_natCast |a + s * b| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      rw [h1]; ring
  -- Helper 2: derivative of `|a + t * b| ^ (p - 2) * (a + t * b)`
  have hscalar_d2 (a b s : ℝ) :
      HasDerivAt (fun t : ℝ ↦ |a + t * b| ^ (p - 2) * (a + t * b))
        ((p - 1) * |a + s * b| ^ (p - 2) * b) s := by
    by_cases hp2 : p = 2
    · subst hp2
      have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b s := by
        simpa only [one_mul, id] using ((hasDerivAt_id s).mul_const b).const_add a
      refine hlin.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_) |>.congr_deriv ?_
      · simp
      · simp; ring
    have hpgt2 : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
    by_cases ha : a + s * b = 0
    · rw [hasDerivAt_iff_tendsto_slope_zero]
      have hzero_rhs : (p - 1) * |a + s * b| ^ (p - 2) * b = 0 := by
        simp [ha, Real.zero_rpow (show p - 2 ≠ 0 by linarith)]
      rw [hzero_rhs]
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      have hbd (t : ℝ) :
          ‖t⁻¹ • (|a + (s + t) * b| ^ (p - 2) * (a + (s + t) * b) -
            |a + s * b| ^ (p - 2) * (a + s * b))‖ =
          |t| ^ (p - 2) * |b| ^ (p - 1) := by
        have heq1 : a + (s + t) * b = t * b := by linarith
        rw [heq1, ha, mul_zero, sub_zero, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv,
          abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _), abs_mul,
          Real.mul_rpow (abs_nonneg t) (abs_nonneg b)]
        by_cases ht : t = 0
        · simp [ht, Real.zero_rpow (show p - 2 ≠ 0 by linarith)]
        · have htp : 0 < |t| := abs_pos.mpr ht
          have hbp : |b| ^ (p - 2) * |b| = |b| ^ (p - 1) := by
            by_cases hb : b = 0
            · simp [hb, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
            · rw [← Real.rpow_add_one (abs_pos.mpr hb).ne']; congr 1; ring
          calc |t|⁻¹ * (|t| ^ (p - 2) * |b| ^ (p - 2) * (|t| * |b|))
              = (|t|⁻¹ * |t|) * |t| ^ (p - 2) * (|b| ^ (p - 2) * |b|) := by ring
            _ = |t| ^ (p - 2) * |b| ^ (p - 1) := by
                rw [inv_mul_cancel₀ htp.ne', one_mul, hbp]
      have h0 : Filter.Tendsto (fun t : ℝ ↦ |t| ^ (p - 2) * |b| ^ (p - 1))
          (nhdsWithin 0 {0}ᶜ) (nhds 0) := by
        have hcont : Continuous (fun t : ℝ ↦ |t| ^ (p - 2) * |b| ^ (p - 1)) :=
          ((Real.continuous_rpow_const (show 0 ≤ p - 2 by linarith)).comp continuous_abs).mul
            continuous_const
        have ht := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
        simpa [Real.zero_rpow (show p - 2 ≠ 0 by linarith)] using ht
      exact h0.congr fun t ↦ (hbd t).symm
    · have hlin : HasDerivAt (fun t : ℝ ↦ a + t * b) b s := by
        simpa only [one_mul, id] using ((hasDerivAt_id s).mul_const b).const_add a
      have heq_pos : (fun t : ℝ ↦ |a + t * b| ^ (p - 2)) =ᶠ[nhds s]
          fun t ↦ ((a + t * b) ^ 2) ^ ((p - 2) / 2) :=
        Filter.Eventually.of_forall fun t ↦ by
          dsimp only
          rw [← sq_abs (a + t * b), ← Real.rpow_natCast |a + t * b| 2,
            ← Real.rpow_mul (abs_nonneg _)]
          congr 1; ring
      have hsq : HasDerivAt (fun t : ℝ ↦ (a + t * b) ^ 2) (2 * (a + s * b) * b) s := by
        have h := hlin.pow 2
        refine h.congr_deriv ?_; ring
      have hcomp := (Real.hasDerivAt_rpow_const (p := (p - 2) / 2)
        (Or.inl (by positivity : (a + s * b) ^ 2 ≠ 0))).comp s hsq
      have hpow_d := hcomp.congr_of_eventuallyEq heq_pos
      have hmul := hpow_d.mul hlin
      refine hmul.congr_deriv ?_
      have h1 : ((a + s * b) ^ 2) ^ ((p - 2) / 2 - 1) * (a + s * b) ^ 2 =
          |a + s * b| ^ (p - 2) := by
        have hpos : 0 < (a + s * b) ^ 2 := by positivity
        conv_lhs => rhs; rw [← Real.rpow_one ((a + s * b) ^ 2)]
        rw [← Real.rpow_add hpos, ← sq_abs (a + s * b), ← Real.rpow_natCast |a + s * b| 2,
          ← Real.rpow_mul (abs_nonneg _)]
        congr 1; ring
      calc ((p - 2) / 2 * ((a + s * b) ^ 2) ^ ((p - 2) / 2 - 1) * (2 * (a + s * b) * b)) *
            (a + s * b) + |a + s * b| ^ (p - 2) * b
          = (p - 2) * (((a + s * b) ^ 2) ^ ((p - 2) / 2 - 1) * (a + s * b) ^ 2) * b +
            |a + s * b| ^ (p - 2) * b := by ring
        _ = (p - 1) * |a + s * b| ^ (p - 2) * b := by rw [h1]; ring
  -- Helper 3: `HasDerivAt f (f1 s) s` and `HasDerivAt f1 (f2 s) s` on `[0, 1]`
  have hS_deriv (s : ℝ) :
      HasDerivAt S (p * ∑ i : ι, |z s i| ^ (p - 2) * z s i * δ i) s := by
    have h := HasDerivAt.fun_sum fun i (_ : i ∈ univ) ↦ hscalar_d1 (x i) (δ i) s
    refine h.congr_deriv ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [z]; ring
  have hf_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f (f1 s) s := by
    have hSp : 0 < S s := hS_pos s hs
    have hcomp := (Real.hasDerivAt_rpow_const (p := 2 / p) (Or.inl hSp.ne')).comp s (hS_deriv s)
    rw [hfeq]
    refine hcomp.congr_deriv ?_
    dsimp only [f1]; field_simp [hp_pos.ne']
  have hf1_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt f1 (f2 s) s := by
    have hSp : 0 < S s := hS_pos s hs
    have hA : HasDerivAt (fun t ↦ 2 * S t ^ (2 / p - 1))
        (2 * ((2 / p - 1) * S s ^ (2 / p - 1 - 1) *
          (p * ∑ i : ι, |z s i| ^ (p - 2) * z s i * δ i))) s :=
      ((Real.hasDerivAt_rpow_const (p := 2 / p - 1) (Or.inl hSp.ne')).comp s
        (hS_deriv s)).const_mul 2
    have hB : HasDerivAt (fun t ↦ ∑ i : ι, |z t i| ^ (p - 2) * z t i * δ i)
        (∑ i : ι, (p - 1) * |z s i| ^ (p - 2) * δ i * δ i) s :=
      HasDerivAt.fun_sum fun i _ ↦ (hscalar_d2 (x i) (δ i) s).mul_const (δ i)
    have hmul := hA.mul hB
    refine hmul.congr_deriv ?_
    dsimp only [f2]
    have hpow_eq : 2 / p - 1 - 1 = 2 / p - 2 := by ring
    rw [hpow_eq]
    have hB_eq : ∑ i : ι, (p - 1) * |z s i| ^ (p - 2) * δ i * δ i =
        (p - 1) * ∑ i : ι, |z s i| ^ (p - 2) * δ i ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hB_eq]; ring
  -- Helper 4: Hölder upper bound `f2 s ≤ 2 * (p - 1) * pNorm p δ ^ 2` on `[0, 1]`
  have hf2_le (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      f2 s ≤ 2 * (p - 1) * pNorm p δ ^ 2 := by
    have hSp : 0 < S s := hS_pos s hs
    have hfirst_nonpos :
        2 * (2 / p - 1) * S s ^ (2 / p - 2) * p *
          (∑ i : ι, |z s i| ^ (p - 2) * z s i * δ i) ^ 2 ≤ 0 := by
      have h2p : 2 / p - 1 ≤ 0 := by
        have : 2 / p ≤ 1 := (div_le_one hp_pos).mpr hp
        linarith
      have hrest : 0 ≤ S s ^ (2 / p - 2) * p * (∑ i : ι, |z s i| ^ (p - 2) * z s i * δ i) ^ 2 :=
        mul_nonneg (mul_nonneg (Real.rpow_nonneg hSp.le _) hp_pos.le) (sq_nonneg _)
      nlinarith
    have hholder : ∑ i : ι, |z s i| ^ (p - 2) * δ i ^ 2 ≤
        S s ^ ((p - 2) / p) * pNorm p δ ^ 2 := by
      by_cases hp2 : p = 2
      · subst hp2
        have hS2 : pNorm 2 δ ^ 2 = ∑ i : ι, δ i ^ 2 := by
          rw [pNorm_sq_eq]; norm_num
        simp [hS2]
      have hpgt2 : 2 < p := lt_of_le_of_ne hp (Ne.symm hp2)
      have hnp : 0 < pNorm p (z s) :=
        lt_of_le_of_ne (pNorm_nonneg p (z s)) (Ne.symm (hzero_hit s hs))
      have hδp : 0 < pNorm p δ := lt_of_le_of_ne (pNorm_nonneg p δ) (Ne.symm hδ)
      have hpow_z : S s ^ ((p - 2) / p) = pNorm p (z s) ^ (p - 2) := by
        dsimp only [pNorm, S]
        rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
        congr 1; field_simp [hp_pos.ne']
      rw [hpow_z]
      have hyoung (i : ι) :
          (|z s i| / pNorm p (z s)) ^ (p - 2) * (|δ i| / pNorm p δ) ^ 2 ≤
            ((p - 2) / p) * (|z s i| / pNorm p (z s)) ^ p +
            (2 / p) * (|δ i| / pNorm p δ) ^ p := by
        have h1 := Real.geom_mean_le_arith_mean2_weighted
          (show 0 ≤ (p - 2) / p by positivity) (show 0 ≤ 2 / p by positivity)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg (z s i)) hnp.le) p)
          (Real.rpow_nonneg (div_nonneg (abs_nonneg (δ i)) hδp.le) p)
          (by field_simp [hp_pos.ne']; ring)
        have hl1 : ((|z s i| / pNorm p (z s)) ^ p) ^ ((p - 2) / p) =
            (|z s i| / pNorm p (z s)) ^ (p - 2) := by
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hnp.le)]
          congr 1; field_simp [hp_pos.ne']
        have hl2 : ((|δ i| / pNorm p δ) ^ p) ^ (2 / p) = (|δ i| / pNorm p δ) ^ 2 := by
          rw [← Real.rpow_mul (div_nonneg (abs_nonneg _) hδp.le)]
          have : p * (2 / p) = (2 : ℕ) := by push_cast; field_simp [hp_pos.ne']
          rw [this, Real.rpow_natCast]
        rwa [hl1, hl2] at h1
      have hsum_unit (v : ι → ℝ) (hv : 0 < pNorm p v) :
          ∑ i : ι, (|v i| / pNorm p v) ^ p = 1 := by
        have hpow : pNorm p v ^ p = ∑ i : ι, |v i| ^ p := by
          dsimp only [pNorm]
          rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hp_pos.ne', Real.rpow_one]
        simp_rw [Real.div_rpow (abs_nonneg _) hv.le p, ← Finset.sum_div, hpow]
        exact div_self (hpow ▸ (Real.rpow_pos_of_pos hv p).ne')
      have hsum := Finset.sum_le_sum fun i (_ : i ∈ univ) ↦ hyoung i
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        hsum_unit (z s) hnp, hsum_unit δ hδp, mul_one, mul_one] at hsum
      have hw1 : (p - 2) / p + 2 / p = 1 := by field_simp [hp_pos.ne']; ring
      rw [hw1] at hsum
      have hmul := mul_le_mul_of_nonneg_right hsum
        (mul_nonneg (Real.rpow_nonneg hnp.le (p - 2)) (sq_nonneg (pNorm p δ)))
      rw [one_mul, Finset.sum_mul] at hmul
      have hlhs : ∑ i : ι,
          (|z s i| / pNorm p (z s)) ^ (p - 2) * (|δ i| / pNorm p δ) ^ 2 *
          (pNorm p (z s) ^ (p - 2) * pNorm p δ ^ 2) =
          ∑ i : ι, |z s i| ^ (p - 2) * δ i ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Real.div_rpow (abs_nonneg _) hnp.le (p - 2), div_pow, sq_abs]
        field_simp [(Real.rpow_pos_of_pos hnp (p - 2)).ne', hδp.ne']
      rwa [hlhs] at hmul
    have hcancel : S s ^ (2 / p - 1) * S s ^ ((p - 2) / p) = 1 := by
      rw [← Real.rpow_add hSp]
      have : 2 / p - 1 + (p - 2) / p = 0 := by field_simp [hp_pos.ne']; ring
      rw [this, Real.rpow_zero]
    dsimp only [f2]
    have h2 : 2 * (p - 1) * S s ^ (2 / p - 1) * ∑ i : ι, |z s i| ^ (p - 2) * δ i ^ 2 ≤
        2 * (p - 1) * pNorm p δ ^ 2 := by
      calc 2 * (p - 1) * S s ^ (2 / p - 1) * ∑ i : ι, |z s i| ^ (p - 2) * δ i ^ 2
          ≤ 2 * (p - 1) * S s ^ (2 / p - 1) * (S s ^ ((p - 2) / p) * pNorm p δ ^ 2) :=
            mul_le_mul_of_nonneg_left hholder
              (mul_nonneg (by linarith) (Real.rpow_nonneg hSp.le _))
        _ = 2 * (p - 1) * (S s ^ (2 / p - 1) * S s ^ ((p - 2) / p)) * pNorm p δ ^ 2 := by ring
        _ = 2 * (p - 1) * pNorm p δ ^ 2 := by rw [hcancel, mul_one]
    linarith
  -- Helper 5: two applications of `monotoneOn_of_hasDerivWithinAt_nonneg` on `[0, 1]`
  let h : ℝ → ℝ := fun t ↦ (p - 1) * t ^ 2 * pNorm p δ ^ 2 + f 0 + t * f1 0 - f t
  let h1 : ℝ → ℝ := fun t ↦ 2 * (p - 1) * t * pNorm p δ ^ 2 + f1 0 - f1 t
  have hh1_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt h1 (2 * (p - 1) * pNorm p δ ^ 2 - f2 s) s := by
    have ht : HasDerivAt (fun t : ℝ ↦ 2 * (p - 1) * t * pNorm p δ ^ 2 + f1 0)
        (2 * (p - 1) * pNorm p δ ^ 2) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        (((hasDerivAt_id s).const_mul (2 * (p - 1))).mul_const (pNorm p δ ^ 2)).add_const (f1 0)
    exact ht.sub (hf1_deriv s hs)
  have hh1_mono : MonotoneOn h1 (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs ↦ (hh1_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hh1_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsm := interior_subset hs
      rw [(hh1_deriv s hsm).deriv]
      exact sub_nonneg.mpr (hf2_le s hsm)
  have hh_deriv (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) : HasDerivAt h (h1 s) s := by
    have hq : HasDerivAt (fun t : ℝ ↦ (p - 1) * t ^ 2 * pNorm p δ ^ 2 + f 0 + t * f1 0)
        (2 * (p - 1) * s * pNorm p δ ^ 2 + f1 0) s := by
      have h1d := (((hasDerivAt_id s).pow 2).const_mul (p - 1)).mul_const (pNorm p δ ^ 2)
      have h2d := h1d.add_const (f 0)
      have h3d := h2d.add ((hasDerivAt_id s).mul_const (f1 0))
      refine h3d.congr_deriv ?_; dsimp only [id]; ring
    exact hq.sub (hf_deriv s hs)
  have hh_mono : MonotoneOn h (Set.Icc (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun s hs ↦ (hh_deriv s hs).continuousAt.continuousWithinAt
    · exact fun s hs ↦ (hh_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hsm := interior_subset hs
      rw [(hh_deriv s hsm).deriv]
      have h0 := hh1_mono (Set.left_mem_Icc.mpr zero_le_one) hsm hsm.1
      have hh1_0 : h1 0 = 0 := by dsimp only [h1]; ring
      linarith
  have h1_ge : h 0 ≤ h 1 := hh_mono (Set.left_mem_Icc.mpr zero_le_one)
    (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hh0 : h 0 = 0 := by dsimp only [h]; ring
  have hz0 : z 0 = x := by ext i; dsimp only [z]; ring
  have hz1 : z 1 = x + δ := by ext i; dsimp only [z]; simp [Pi.add_apply]
  have hf1_0 : f1 0 = 2 * ∑ i : ι, pNormGrad p x i * δ i := by
    dsimp only [f1, pNormGrad]; simp only [hx, ↓reduceIte, hz0]
    have hpow : S 0 ^ (2 / p - 1) = pNorm p x ^ (2 - p) := by
      dsimp only [pNorm, S]; rw [hz0]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
      congr 1; field_simp [hp_pos.ne']
    rw [hpow, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  have hf0 : f 0 = pNorm p x ^ 2 := by dsimp only [f]; rw [hz0]
  have hf1 : f 1 = pNorm p (x + δ) ^ 2 := by dsimp only [f]; rw [hz1]
  rw [hh0] at h1_ge
  dsimp only [h] at h1_ge
  rw [hf0, hf1, hf1_0] at h1_ge
  linarith

end SmoothPNorm

section FiniteTimeQLearning

/-- **One-step `ℓ_p` Hölder drift inequality (`15.12`, `[chen2020]`).**
For any operator `H : ι → ℝ → ι → ℝ` that is `γ`-contractive in `‖·‖_∞` with fixed point `x*`,
setting `e = x - x*` and choosing `p ≥ 2` gives:
`∑ i, pNormGrad p e i * (H x i - x i) ≤ (γ * |ι|^(1/p) - 1) * pNorm p e ^ 2`.

This differs from `[chen2020]` by proving the exact `ℓ_p`-envelope negative-drift inequality
explicitly for arbitrary finite index sets `ι`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation),
  cite chen2020 "Lemma 3.1 (Smooth Lp envelope drift)" (relation := adapted)]
theorem q_learning_pnorm_one_step_drift_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ)
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (x : ι → ℝ) :
    let e := x - xstar
    ∑ i : ι, pNormGrad p e i * (H x i - x i) ≤
      (γ * (Fintype.card ι : ℝ) ^ (1 / p) - 1) * pNorm p e ^ 2 := by
  intro e
  have hp_pos : 0 < p := by linarith
  by_cases he : pNorm p e = 0
  · simp [pNormGrad, he]
  have hep : 0 < pNorm p e := lt_of_le_of_ne (pNorm_nonneg p e) (Ne.symm he)
  have hsplit (i : ι) : H x i - x i = (H x i - H xstar i) - e i := by
    have := congrFun hfix i; dsimp only [e]; simp [this]
  have hdiag : ∑ i : ι, pNormGrad p e i * e i = pNorm p e ^ 2 := by
    dsimp only [pNormGrad]
    simp only [he, ↓reduceIte]
    have hterm (i : ι) : pNorm p e ^ (2 - p) * |e i| ^ (p - 2) * e i * e i =
        pNorm p e ^ (2 - p) * |e i| ^ p := by
      have hsq : e i * e i = |e i| ^ (2 : ℝ) := by rw [← pow_two, ← sq_abs]; norm_cast
      rw [mul_assoc, hsq, mul_assoc]
      congr 1
      by_cases h0 : e i = 0
      · simp [h0, Real.zero_rpow hp_pos.ne']
      · rw [← Real.rpow_add (abs_pos.mpr h0)]; congr 1; ring
    simp_rw [hterm, ← Finset.mul_sum]
    have hpow : ∑ i : ι, |e i| ^ p = pNorm p e ^ p := by
      dsimp only [pNorm]
      rw [← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
        one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    rw [hpow, ← Real.rpow_add hep]
    have : 2 - p + p = (2 : ℕ) := by push_cast; ring
    rw [this, Real.rpow_natCast]
  have hcross : ∑ i : ι, pNormGrad p e i * (H x i - H xstar i) ≤
      γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e ^ 2 := by
    have hle1 : ∑ i : ι, pNormGrad p e i * (H x i - H xstar i) ≤
        pNorm p e ^ (2 - p) * ∑ i : ι, |e i| ^ (p - 1) * |H x i - H xstar i| := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      dsimp only [pNormGrad]; simp only [he, ↓reduceIte]
      have h1 : |e i| ^ (p - 2) * e i * (H x i - H xstar i) ≤
          |e i| ^ (p - 1) * |H x i - H xstar i| := by
        calc |e i| ^ (p - 2) * e i * (H x i - H xstar i)
            ≤ |(|e i| ^ (p - 2) * e i * (H x i - H xstar i))| := le_abs_self _
          _ = |e i| ^ (p - 2) * |e i| * |H x i - H xstar i| := by
              rw [abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
          _ = |e i| ^ (p - 1) * |H x i - H xstar i| := by
              congr 1
              by_cases h0 : e i = 0
              · simp [h0, Real.zero_rpow (show p - 1 ≠ 0 by linarith)]
              · rw [← Real.rpow_add_one (abs_pos.mpr h0).ne']; congr 1; ring
      have := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hep.le (2 - p))
      linarith
    have hhol := sum_rpow_mul_le_pNorm hp e (H x - H xstar)
    have hpow_simp : pNorm p e ^ (2 - p) * pNorm p e ^ (p - 1) = pNorm p e := by
      rw [← Real.rpow_add hep, show (2 - p) + (p - 1) = 1 by ring, Real.rpow_one]
    have hnorm_H : pNorm p (H x - H xstar) ≤
        γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e := by
      calc pNorm p (H x - H xstar)
          ≤ (Fintype.card ι : ℝ) ^ (1 / p) * supNorm (H x - H xstar) :=
            pNorm_le_card_rpow_mul_supNorm hp_pos _
        _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * supNorm e) :=
            mul_le_mul_of_nonneg_left (hcon x xstar) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * pNorm p e) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (supNorm_le_pNorm hp_pos e)
              hγ_nn) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        _ = γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e := by ring
    calc ∑ i : ι, pNormGrad p e i * (H x i - H xstar i)
        ≤ pNorm p e ^ (2 - p) * ∑ i : ι, |e i| ^ (p - 1) * |H x i - H xstar i| := hle1
      _ ≤ pNorm p e ^ (2 - p) * (pNorm p e ^ (p - 1) * pNorm p (H x - H xstar)) :=
          mul_le_mul_of_nonneg_left hhol (Real.rpow_nonneg hep.le (2 - p))
      _ = pNorm p e * pNorm p (H x - H xstar) := by rw [← mul_assoc, hpow_simp]
      _ ≤ pNorm p e * (γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e) :=
          mul_le_mul_of_nonneg_left hnorm_H hep.le
      _ = γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e ^ 2 := by ring
  calc ∑ i : ι, pNormGrad p e i * (H x i - x i)
      = (∑ i : ι, pNormGrad p e i * (H x i - H xstar i)) - ∑ i : ι, pNormGrad p e i * e i := by
        simp_rw [hsplit, mul_sub, Finset.sum_sub_distrib]
    _ ≤ γ * (Fintype.card ι : ℝ) ^ (1 / p) * pNorm p e ^ 2 - pNorm p e ^ 2 :=
        sub_le_sub hcross hdiag.ge
    _ = (γ * (Fintype.card ι : ℝ) ^ (1 / p) - 1) * pNorm p e ^ 2 := by ring

/-- **Finite-time constant-step bound for synchronous Q-learning (`15.12`, `[chen2020]`,
`[wainwright2019]`).**
Given a contraction recursion `E[‖e_{t+1}‖_p²] ≤ (1 - α * ρ) * E[‖e_t‖_p²] + α² * B` (with
`ρ = 1 - γ * d^(1/p) > 0` and `α * ρ ≤ 1`), proves the exact non-asymptotic `ℓ_∞` MSE bound
`E[‖e_T‖_∞²] ≤ (1 - α * ρ)^T * d^(2/p) * E[‖e_0‖_∞²] + α * B / ρ`.

This differs from `[chen2020]` by packaging the exact geometric-burn-in plus variance-ball
`ℓ_∞` recursion for arbitrary finite state-action spaces `S × A`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O((1-αρ)^T + α B / ρ)"),
  cite chen2020 "Theorem 3.1 (Constant-step finite-time SA bound)" (relation := adapted)]
theorem q_learning_sync_constant_step_bound {ι : Type*} [Fintype ι]
    {α ρ B p : ℝ} (hα : 0 < α) (hρ : 0 < ρ) (hB : 0 ≤ B) (hαρ : α * ρ ≤ 1)
    {eInfSq ePSq : ℕ → ℝ}
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0)
    (hrec : ∀ t, ePSq (t + 1) ≤ (1 - α * ρ) * ePSq t + α ^ 2 * B) (T : ℕ) :
    eInfSq T ≤ (1 - α * ρ) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 + α * B / ρ := by
  have hq_nn : 0 ≤ 1 - α * ρ := sub_nonneg.mpr hαρ
  have hiter : ePSq T ≤ (1 - α * ρ) ^ T * ePSq 0 + α * B / ρ := by
    induction T with
    | zero =>
      simp only [pow_zero, one_mul]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg hα.le hB) hρ.le)
    | succ t ih =>
      have h1 := (hrec t).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq_nn) le_rfl)
      have hbal : (1 - α * ρ) * (α * B / ρ) + α ^ 2 * B = α * B / ρ := by
        field_simp [hρ.ne']; ring
      rw [pow_succ']
      linarith
  have h0_le : (1 - α * ρ) ^ T * ePSq 0 ≤
      (1 - α * ρ) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcmp_hi (pow_nonneg hq_nn T)
  exact (hcmp_lo T).trans (hiter.trans (add_le_add h0_le le_rfl))

/-- **Finite-time diminishing-step `O(1/T)` MSE rate for synchronous Q-learning (`15.12`,
`[chen2020]`).**
For diminishing step sizes `α_t = h / (t + t₀)` with `h * ρ ≥ 2` and `t₀ ≥ 1`, any `ℓ_p`-envelope
error sequence satisfying `ePSq (t + 1) ≤ (1 - α_t * ρ) * ePSq t + α_t² * B` obeys the exact
non-asymptotic `O(B h² / (T + t₀))` rate:
`eInfSq T ≤ (t₀ / (T + t₀)) * d^(2/p) * eInfSq 0 + 2 * h² * B / (T + t₀)`.

This differs from `[chen2020]` by proving the explicit elementary inductive bound directly for
`α_t = h / (t + t₀)`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation)
    (rate := "O(1/T)"),
  cite chen2020 "Theorem 3.2 (Diminishing-step finite-time SA rate)" (relation := adapted)]
theorem q_learning_sync_diminishing_step_rate {ι : Type*} [Fintype ι]
    {h ρ B p : ℝ} (hB : 0 ≤ B) (hhρ : 2 ≤ h * ρ)
    {t₀ : ℕ} (ht₀ : 1 ≤ t₀) (hstep_le : h * ρ ≤ (t₀ : ℝ))
    {eInfSq ePSq : ℕ → ℝ}
    (he0 : 0 ≤ ePSq 0)
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0)
    (hrec : ∀ t : ℕ,
      let α := h / ((t : ℝ) + (t₀ : ℝ))
      ePSq (t + 1) ≤ (1 - α * ρ) * ePSq t + α ^ 2 * B) (T : ℕ) :
    eInfSq T ≤ ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 +
      h ^ 2 * B / (T + t₀ : ℝ) := by
  let C : ℝ := (t₀ : ℝ) * ePSq 0 + h ^ 2 * B
  have hiter (k : ℕ) : ePSq k ≤ C / (k + t₀ : ℝ) := by
    induction k with
    | zero =>
      have ht0_pos : (0 : ℝ) < t₀ := Nat.cast_pos.mpr ht₀
      simp only [Nat.cast_zero, zero_add]
      rw [le_div_iff₀ ht0_pos]
      dsimp only [C]; nlinarith [sq_nonneg h, hB]
    | succ k ih =>
      have hk_pos : (0 : ℝ) < (k : ℝ) + t₀ := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) + t₀ := by positivity
      let α := h / ((k : ℝ) + t₀)
      have hα_le : 1 - α * ρ ≥ 0 := by
        dsimp only [α]
        have h1 : h / ((k : ℝ) + t₀) * ρ = h * ρ / ((k : ℝ) + t₀) := by ring
        rw [h1]
        have : h * ρ / ((k : ℝ) + t₀) ≤ 1 := (div_le_one hk_pos).mpr (by linarith)
        linarith
      have hstep := (hrec k).trans (add_le_add (mul_le_mul_of_nonneg_left ih hα_le) le_rfl)
      refine hstep.trans ?_
      have hgoal : (1 - h / ((k : ℝ) + t₀) * ρ) * (C / ((k : ℝ) + t₀)) +
          (h / ((k : ℝ) + t₀)) ^ 2 * B ≤ C / ((k + 1 : ℕ) + (t₀ : ℝ)) := by
        have hC_ge : h ^ 2 * B ≤ C :=
          le_add_of_nonneg_left (mul_nonneg (Nat.cast_nonneg t₀) he0)
        have hd_eq : ((k + 1 : ℕ) : ℝ) + t₀ = ((k : ℝ) + t₀) + 1 := by push_cast; ring
        rw [hd_eq]
        set s : ℝ := (k : ℝ) + t₀
        have hs_pos : 0 < s := hk_pos
        have hs1_pos : 0 < s + 1 := by positivity
        rw [le_div_iff₀ hs1_pos]
        have hkey : (s - h * ρ) * C * (s + 1) + h ^ 2 * B * (s + 1) ≤ C * s ^ 2 := by
          have hC_nn : 0 ≤ C := le_trans (mul_nonneg (sq_nonneg h) hB) hC_ge
          have h1 : 0 ≤ ((h * ρ - 1) * C - h ^ 2 * B) * s :=
            mul_nonneg (by nlinarith [hhρ, hC_ge, hC_nn]) hs_pos.le
          have h2 : 0 ≤ h * ρ * C - h ^ 2 * B := by nlinarith [hhρ, hC_ge, hC_nn]
          nlinarith
        have hdiv := div_le_div_of_nonneg_right hkey (sq_nonneg s)
        have hl : ((s - h * ρ) * C * (s + 1) + h ^ 2 * B * (s + 1)) / s ^ 2 =
            ((1 - h / s * ρ) * (C / s) + (h / s) ^ 2 * B) * (s + 1) := by
          field_simp [hs_pos.ne']
        have hr : C * s ^ 2 / s ^ 2 = C := by field_simp [hs_pos.ne']
        linarith
      exact hgoal
  have hT := (hcmp_lo T).trans (hiter T)
  have hdiv_eq : C / (T + t₀ : ℝ) =
      ((t₀ : ℝ) / (T + t₀ : ℝ)) * ePSq 0 + h ^ 2 * B / (T + t₀ : ℝ) := by
    dsimp only [C]; rw [add_div, mul_div_right_comm]
  rw [hdiv_eq] at hT
  have h0_le : ((t₀ : ℝ) / (T + t₀ : ℝ)) * ePSq 0 ≤
      ((t₀ : ℝ) / (T + t₀ : ℝ)) * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hcmp_hi (div_nonneg (Nat.cast_nonneg t₀) (by positivity))
  exact hT.trans (add_le_add h0_le le_rfl)

/-- **Finite-time bound for asynchronous Q-learning with minimum visitation `p_min > 0` (`15.12`,
`[chen2020]`).**
When each state-action pair is updated with conditional probability at least `p_min > 0`, the
effective contraction rate scales as `p_min * (1 - γ) / 2`, yielding the exact asynchronous
constant-step `ℓ_∞` MSE bound
`E[‖Q_T - Q*‖_∞²] ≤ (1 - α * p_min * ρ)^T * d^(2/p) * E[‖Q_0 - Q*‖_∞²] + α * B / (p_min * ρ)`.

This differs from `[chen2020]` by deriving the asynchronous rate directly as a clean corollary of
the effective-contraction `ℓ_p` Lyapunov bound. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation),
  cite chen2020 "Theorem 2.1 (Asynchronous Q-learning finite-time bound)" (relation := adapted)]
theorem q_learning_async_finite_time_bound {ι : Type*} [Fintype ι]
    {α pMin ρ B p : ℝ} (hα : 0 < α) (hpMin : 0 < pMin) (hρ : 0 < ρ)
    (hB : 0 ≤ B) (hαρ : α * (pMin * ρ) ≤ 1)
    {eInfSq ePSq : ℕ → ℝ}
    (hcmp_lo : ∀ t, eInfSq t ≤ ePSq t)
    (hcmp_hi : ePSq 0 ≤ (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0)
    (hrec : ∀ t, ePSq (t + 1) ≤ (1 - α * (pMin * ρ)) * ePSq t + α ^ 2 * B) (T : ℕ) :
    eInfSq T ≤ (1 - α * (pMin * ρ)) ^ T * (Fintype.card ι : ℝ) ^ (2 / p) * eInfSq 0 +
      α * B / (pMin * ρ) :=
  q_learning_sync_constant_step_bound hα (mul_pos hpMin hρ) hB hαρ hcmp_lo hcmp_hi hrec T

/-- **Probability-space one-step `ℓ_p` expectation recursion for noisy contractive SA (`15.12`,
`[chen2020]`).**
Derives the exact Lyapunov recursion
`E[‖Q' - Q*‖_p²] ≤ (1 - 2 α (1 - γ d^(1/p)) + 2 α² (p - 1) (1 + γ d^(1/p))²) E[‖Q - Q*‖_p²]`
`+ 2 α² (p - 1) σ²`
directly from `p_norm_sq_smooth_le` and `q_learning_pnorm_one_step_drift_le` on an arbitrary
probability space `(Ω, μ)` for the stochastic update `Q'(ω) = Q(ω) + α (H (Q ω) - Q ω + ξ ω)`
with orthogonal zero-mean noise `E[⟪∇(½‖Q - Q*‖_p²), ξ⟫] = 0` and variance `E[‖ξ‖_p²] ≤ σ²`.

This differs from `[chen2020]` by deriving the recursion end-to-end from our proved `ℓ_p`
smoothness and Hölder drift theorems on arbitrary measurable probability spaces `Ω`. -/
@[main_result,
  convergence (problem := discountedMDP) (algorithm := robbinsMonro) (mode := inExpectation),
  cite chen2020 "Proposition 3.1 (Smooth Lp one-step expectation recursion)" (relation := adapted)]
theorem q_learning_pnorm_expectation_recursion {Ω ι : Type*} [MeasurableSpace Ω]
    [Fintype ι] [Nonempty ι] (μ : Measure Ω)
    {H : (ι → ℝ) → (ι → ℝ)} {xstar : ι → ℝ} {γ p α σSq : ℝ}
    (hp : 2 ≤ p) (hγ_nn : 0 ≤ γ) (hα : 0 ≤ α)
    (hfix : H xstar = xstar)
    (hcon : ∀ x y : ι → ℝ, supNorm (H x - H y) ≤ γ * supNorm (x - y))
    (Q ξ : Ω → ι → ℝ)
    (hint_Q : Integrable (fun ω ↦ pNorm p (Q ω - xstar) ^ 2) μ)
    (hint_Q' : Integrable (fun ω ↦ pNorm p (Q ω + α • (H (Q ω) - Q ω + ξ ω) - xstar) ^ 2) μ)
    (hint_cross : Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q ω - xstar) i * ξ ω i) μ)
    (hint_drift : Integrable (fun ω ↦
      ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i)) μ)
    (hint_xi : Integrable (fun ω ↦ pNorm p (ξ ω) ^ 2) μ)
    (horth : ∫ ω, ∑ i : ι, pNormGrad p (Q ω - xstar) i * ξ ω i ∂μ = 0)
    (hvar : ∫ ω, pNorm p (ξ ω) ^ 2 ∂μ ≤ σSq) :
    let γd := γ * (Fintype.card ι : ℝ) ^ (1 / p)
    ∫ ω, pNorm p (Q ω + α • (H (Q ω) - Q ω + ξ ω) - xstar) ^ 2 ∂μ ≤
      (1 - 2 * α * (1 - γd) + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) *
        (∫ ω, pNorm p (Q ω - xstar) ^ 2 ∂μ) +
      2 * α ^ 2 * (p - 1) * σSq := by
  intro γd
  have hp_pos : 0 < p := by linarith
  have hpt (ω : Ω) :
      pNorm p (Q ω + α • (H (Q ω) - Q ω + ξ ω) - xstar) ^ 2 ≤
        (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (Q ω - xstar) ^ 2 +
        2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i) +
        2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * ξ ω i +
        2 * α ^ 2 * (p - 1) * pNorm p (ξ ω) ^ 2 := by
    let e := Q ω - xstar
    let δ := α • (H (Q ω) - Q ω + ξ ω)
    have heq : Q ω + δ - xstar = e + δ := by
      ext i; dsimp only [e]; simp [Pi.add_apply, Pi.sub_apply]; ring
    rw [heq]
    have hsm := p_norm_sq_smooth_le hp e δ
    have hlin : 2 * ∑ i : ι, pNormGrad p e i * δ i =
        2 * α * ∑ i : ι, pNormGrad p e i * (H (Q ω) i - Q ω i) +
        2 * α * ∑ i : ι, pNormGrad p e i * ξ ω i := by
      have hterm (i : ι) : pNormGrad p e i * δ i =
          α * (pNormGrad p e i * (H (Q ω) i - Q ω i)) + α * (pNormGrad p e i * ξ ω i) := by
        dsimp only [δ]; simp [Pi.smul_apply, smul_eq_mul]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    have hδ_le : pNorm p δ ^ 2 ≤
        2 * α ^ 2 * ((1 + γd) ^ 2 * pNorm p e ^ 2 + pNorm p (ξ ω) ^ 2) := by
      have hsmul : pNorm p δ = α * pNorm p (H (Q ω) - Q ω + ξ ω) := by
        dsimp only [δ, pNorm]
        have hterm (i : ι) : |α * (H (Q ω) i - Q ω i + ξ ω i)| ^ p =
            α ^ p * |H (Q ω) i - Q ω i + ξ ω i| ^ p := by
          rw [abs_mul, abs_of_nonneg hα, Real.mul_rpow hα (abs_nonneg _)]
        simp_rw [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.sub_apply, hterm, ← Finset.mul_sum]
        rw [Real.mul_rpow (Real.rpow_nonneg hα p)
            (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
          ← Real.rpow_mul hα, mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      have htri := pNorm_add_le (show 1 ≤ p by linarith) (H (Q ω) - Q ω) (ξ ω)
      have hH_le : pNorm p (H (Q ω) - Q ω) ≤ (1 + γd) * pNorm p e := by
        have hsp : H (Q ω) - Q ω = (H (Q ω) - H xstar) - e := by
          ext i; have := congrFun hfix i; dsimp only [e]; simp [this]
        have hneg : pNorm p (H (Q ω) - H xstar + (-e)) ≤
            pNorm p (H (Q ω) - H xstar) + pNorm p (-e) :=
          pNorm_add_le (show 1 ≤ p by linarith) _ _
        have hpeq : pNorm p (-e) = pNorm p e := by
          dsimp only [pNorm]; simp [abs_neg]
        have hnorm_H : pNorm p (H (Q ω) - H xstar) ≤ γd * pNorm p e := by
          calc pNorm p (H (Q ω) - H xstar)
              ≤ (Fintype.card ι : ℝ) ^ (1 / p) * supNorm (H (Q ω) - H xstar) :=
                pNorm_le_card_rpow_mul_supNorm hp_pos _
            _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * supNorm e) :=
                mul_le_mul_of_nonneg_left (hcon (Q ω) xstar)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ ≤ (Fintype.card ι : ℝ) ^ (1 / p) * (γ * pNorm p e) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (supNorm_le_pNorm hp_pos e) hγ_nn)
                  (Real.rpow_nonneg (Nat.cast_nonneg _) _)
            _ = γd * pNorm p e := by dsimp only [γd]; ring
        have heq_sub : H (Q ω) - Q ω = H (Q ω) - H xstar + (-e) := by
          rw [hsp, sub_eq_add_neg]
        rw [heq_sub]
        linarith
      have hsum_le : pNorm p (H (Q ω) - Q ω + ξ ω) ≤ (1 + γd) * pNorm p e + pNorm p (ξ ω) :=
        htri.trans (add_le_add hH_le le_rfl)
      have hsq : pNorm p (H (Q ω) - Q ω + ξ ω) ^ 2 ≤
          2 * ((1 + γd) ^ 2 * pNorm p e ^ 2 + pNorm p (ξ ω) ^ 2) := by
        have hnn := pNorm_nonneg p (H (Q ω) - Q ω + ξ ω)
        nlinarith [sq_nonneg ((1 + γd) * pNorm p e - pNorm p (ξ ω))]
      rw [hsmul, mul_pow]
      nlinarith [sq_nonneg α]
    have hp1 : 0 ≤ p - 1 := by linarith
    nlinarith
  have h1 := integral_mono hint_Q'
    (((hint_Q.const_mul _).add (hint_drift.const_mul _)).add
      (hint_cross.const_mul _)|>.add (hint_xi.const_mul _)) hpt
  simp only [Pi.add_apply] at h1
  rw [integral_add
        (f := fun ω ↦ (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (Q ω - xstar) ^ 2 +
          2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i) +
          2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * ξ ω i)
        (g := fun ω ↦ 2 * α ^ 2 * (p - 1) * pNorm p (ξ ω) ^ 2)
        (((hint_Q.const_mul _).add (hint_drift.const_mul _)).add (hint_cross.const_mul _))
        (hint_xi.const_mul _),
    integral_add
        (f := fun ω ↦ (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (Q ω - xstar) ^ 2 +
          2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i))
        (g := fun ω ↦ 2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * ξ ω i)
        ((hint_Q.const_mul _).add (hint_drift.const_mul _)) (hint_cross.const_mul _),
    integral_add
        (f := fun ω ↦ (1 + 2 * α ^ 2 * (p - 1) * (1 + γd) ^ 2) * pNorm p (Q ω - xstar) ^ 2)
        (g := fun ω ↦ 2 * α * ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i))
        (hint_Q.const_mul _) (hint_drift.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    horth, mul_zero, add_zero] at h1
  have hdrift_int : ∫ ω, ∑ i : ι, pNormGrad p (Q ω - xstar) i * (H (Q ω) i - Q ω i) ∂μ ≤
      (γd - 1) * ∫ ω, pNorm p (Q ω - xstar) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_mono hint_drift (hint_Q.const_mul _) fun ω ↦
      q_learning_pnorm_one_step_drift_le hp hγ_nn hfix hcon (Q ω)
  have hmul_drift := mul_le_mul_of_nonneg_left hdrift_int (show 0 ≤ 2 * α by linarith)
  have hmul_var := mul_le_mul_of_nonneg_left hvar
    (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg α)) (by linarith : 0 ≤ p - 1))
  linarith

end FiniteTimeQLearning

end OptimizationDynamics.RL
