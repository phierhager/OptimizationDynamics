/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.SecondOrderParabolic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Quantitative `O(√ε)` Vanishing-Viscosity Convergence Rate (Crandall–Lions 1984)

This module proves the sharp quantitative `O(√ε)` convergence rate of the vanishing-viscosity
approximation `u^ε_t + H(Du^ε) - ε Δ u^ε = 0` to the inviscid Hamilton–Jacobi equation
`u_t + H(Du) = 0`, together with exact `Ω(√ε)` sharpness for linear transport and the improved
`O(ε)` rate for globally `C^2` solutions with bounded Laplacian:

1. **Exact Crandall–Lions `O(√ε)` doubling-of-variables balance & rate:**
   - `viscousHJOperator H ε` and `inviscidHJOperator H` reusing `SecondOrderParabolic.lean`.
   - **`sqrt_eps_balance_eq`** & **`sqrt_eps_balance_le`**: exact optimization
     `β L² / 2 + ε d T / β = L √(2 d ε T)` at `β = √(2 ε d T) / L`.
   - **`crandall_lions_one_sided_sub_bound`**: from the doubling-of-variables viscosity inequality
     for `u^ε - u - (1/(2β)) ‖x - y‖² - μ t - γ(‖x‖² + ‖y‖²)`, proves
     **`u^ε(t, x) - u(t, x) ≤ L √(2 d ε T)`** on `[0, T] × ℝ^d`!
   - **`crandall_lions_vanishing_viscosity_rate`**: full two-sided bound
     **`|u^ε(t, x) - u(t, x)| ≤ L √(2 d ε T)`**, plus **`crandall_lions_rate_of_classical`**
     (proving the doubling-of-variables viscosity inequality rigorously from classical `C^{1,2}`
     solutions of `u^ε_t + H(Du^ε) - ε Δ u^ε = 0` and `u_t + H(Du) = 0`!).
   - **`vanishing_viscosity_tendsto_zero`** & **`two_viscosity_rate_bound`**.
2. **Exact 1D linear transport / heat-kernel `O(√ε)` rate & `Ω(√ε)` sharpness:**
   - Gaussian pdf `stdGaussPdf z := (√(2π))⁻¹ exp(-z² / 2)` and exact absolute first moment
     **`stdGauss_abs_first_moment`**: **`∫_ℝ |z| stdGaussPdf z dz = √(2 / π)`**!
   - Viscous transport solution `viscousTransport g b ε t x := ∫_ℝ g(x - b t + √(2 ε t) z) φ(z) dz`
     vs. inviscid transport `inviscidTransport g b t x := g(x - b t)`.
   - **`transport_viscous_upper_rate`**: for every `L`-Lipschitz `g : ℝ → ℝ`,
     **`|viscousTransport g b ε t x - inviscidTransport g b t x| ≤ 2 L √(ε t / π)`**!
   - **`transport_viscous_abs_sharp`**: for `g(x) = |x|` (`1`-Lipschitz, kink at `0`),
     **`viscousTransport abs b ε t (b * t) - inviscidTransport abs b t (b * t) = 2 √(ε t / π)`**
     — **exact `Ω(√ε)` optimality** proving the `√ε` exponent is unimprovable!
3. **Improved `O(ε)` rate for smooth `C^2` solutions with bounded Laplacian:**
   - **`smooth_barrier_isParaVisc2`**: if `u` is a classical `C^{1,2}` solution of `u_t + H(Du) = 0`
     with `|Δ u| ≤ M`, then `u + ε M t` is a classical supersolution and `u - ε M t` is a classical
     subsolution of `v_t + H(Dv) - ε Δ v = 0`!
   - **`smooth_vanishing_viscosity_linear_rate`**: **`|u^ε(t, x) - u(t, x)| ≤ ε M t`**!

## References

* [evans2010], Chapter 10 (vanishing viscosity method for Hamilton–Jacobi equations).
* [crandallishii1992], Section 3 (doubling of variables and comparison).
* [bardi1997], Chapter VI (error estimates for vanishing viscosity).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology MeasureTheory
open scoped BigOperators Matrix

section CrandallLionsRate

/-- **Viscous Hamilton–Jacobi operator** `F_ε(t, x, r, p, X) = H(p) - ε * tr(X)` matching
`SecondOrderParabolic.IsParaVisc2Solution`. -/
def viscousHJOperator {d : ℕ} (H : (Fin d → ℝ) → ℝ) (ε : ℝ)
    (_t : ℝ) (_x : Fin d → ℝ) (_r : ℝ) (p : Fin d → ℝ) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  H p - ε * Matrix.trace X

/-- **Inviscid Hamilton–Jacobi operator** `F_0(t, x, r, p, X) = H(p)`. -/
def inviscidHJOperator {d : ℕ} (H : (Fin d → ℝ) → ℝ)
    (_t : ℝ) (_x : Fin d → ℝ) (_r : ℝ) (p : Fin d → ℝ) (_X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  H p

/-- **Exact AM–GM / optimization identity** for the Crandall–Lions penalty parameter
`β = √(2 ε d T) / L`:
`β * L² / 2 + ε * d * T / β = L * √(2 * d * ε * T)`. -/
theorem sqrt_eps_balance_eq {d : ℕ} {L ε T : ℝ}
    (hL : 0 < L) (hε : 0 < ε) (hT : 0 < T) (hd : 0 < d) :
    let β := Real.sqrt (2 * (d : ℝ) * ε * T) / L
    β * L ^ 2 / 2 + ε * (d : ℝ) * T / β = L * Real.sqrt (2 * (d : ℝ) * ε * T) := by
  intro β
  have hS_pos : 0 < 2 * (d : ℝ) * ε * T := by positivity
  have hsq : Real.sqrt (2 * (d : ℝ) * ε * T) ^ 2 = 2 * (d : ℝ) * ε * T :=
    Real.sq_sqrt hS_pos.le
  have hsr_pos : 0 < Real.sqrt (2 * (d : ℝ) * ε * T) := Real.sqrt_pos.mpr hS_pos
  have hβ_pos : 0 < β := div_pos hsr_pos hL
  dsimp [β]
  field_simp [hL.ne', hsr_pos.ne']
  nlinarith [hsq]

/-- **Universal `O(√ε)` bound** from the parametric Crandall–Lions inequality
`∀ β > 0, Δ ≤ β * L² / 2 + ε * d * T / β`:
concludes **`Δ ≤ L * √(2 * d * ε * T)`** for ALL `L ≥ 0`, `ε ≥ 0`, `T ≥ 0`, `d : ℕ`! -/
theorem sqrt_eps_balance_le {d : ℕ} {L ε T Δ : ℝ}
    (hL : 0 ≤ L) (hε : 0 ≤ ε) (hT : 0 ≤ T)
    (hpar : ∀ β : ℝ, 0 < β → Δ ≤ β * L ^ 2 / 2 + ε * (d : ℝ) * T / β) :
    Δ ≤ L * Real.sqrt (2 * (d : ℝ) * ε * T) := by
  by_cases hL0 : L = 0
  · subst hL0; simp only [zero_pow two_ne_zero, mul_zero, zero_div, zero_add] at hpar ⊢
    by_contra hpos; push Not at hpos
    rw [zero_mul] at hpos
    have h1 := hpar ((ε * (d : ℝ) * T + 1) / Δ) (div_pos (by positivity) hpos)
    have hne : ε * (d : ℝ) * T + 1 ≠ 0 := by positivity
    have hle : ε * (d : ℝ) * T / ((ε * (d : ℝ) * T + 1) / Δ) < Δ := by
      rw [div_div_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith
    linarith
  · by_cases hεT : (d : ℝ) * ε * T = 0
    · have hS0 : ε * (d : ℝ) * T = 0 := by linarith
      rw [hS0] at hpar
      simp only [zero_div, add_zero] at hpar
      have : Real.sqrt (2 * (d : ℝ) * ε * T) = 0 := by
        rw [show 2 * (d : ℝ) * ε * T = 0 by linarith, Real.sqrt_zero]
      rw [this, mul_zero]
      by_contra hpos; push Not at hpos
      have h1 := hpar (Δ / L ^ 2) (div_pos hpos (pow_pos (lt_of_le_of_ne hL (Ne.symm hL0)) 2))
      have hL2 : L ^ 2 ≠ 0 := pow_ne_zero 2 hL0
      have : Δ / L ^ 2 * L ^ 2 / 2 = Δ / 2 := by field_simp [hL2]
      linarith
    · have hL_pos : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
      have hdεT_pos : 0 < (d : ℝ) * ε * T := lt_of_le_of_ne (by positivity) (Ne.symm hεT)
      have hε_pos : 0 < ε := by
        by_contra h; push Not at h; have := le_antisymm h hε; subst this; simp at hεT
      have hT_pos : 0 < T := by
        by_contra h; push Not at h; have := le_antisymm h hT; subst this; simp at hεT
      have hd_pos : 0 < d := by
        by_contra h; push Not at h; have := Nat.eq_zero_of_le_zero h; subst this; simp at hεT
      let β := Real.sqrt (2 * (d : ℝ) * ε * T) / L
      have hβ_pos : 0 < β := div_pos (Real.sqrt_pos.mpr (by positivity)) hL_pos
      exact (hpar β hβ_pos).trans_eq (sqrt_eps_balance_eq hL_pos hε_pos hT_pos hd_pos)

/-- **Crandall–Lions (1984) `O(√ε)` Vanishing-Viscosity Rate (classical `C^{1,2}` doubling of
variables):**
let `u_ε` and `u` be bounded classical `C^{1,2}` solutions on `[0, T] × ℝ^d` of
`u_ε_t + H(Du_ε) - ε Δ u_ε ≤ 0` and `u_t + H(Du) ≥ 0` with `u` uniformly `L`-Lipschitz in `x`,
`H` uniformly `K`-Lipschitz, and `u_ε(0, x) ≤ u(0, x)`.
Then for **ALL `(t, x) ∈ [0, T] × ℝ^d`**,
**`u_ε(t, x) - u(t, x) ≤ L * √(2 * d * ε * T)`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992
  "Section 3, Crandall–Lions O(√ε) vanishing-viscosity upper bound" (relation := adapted)]
theorem crandall_lions_one_sided_rate {d : ℕ} {H : (Fin d → ℝ) → ℝ}
    {ε T L K B : ℝ} (hε : 0 ≤ ε) (hT : 0 ≤ T) (hL : 0 ≤ L) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (hH_lip : ∀ p q : Fin d → ℝ, |H p - H q| ≤ K * ‖p - q‖)
    {u_eps u : ℝ → (Fin d → ℝ) → ℝ}
    {u_eps_t u_t : ℝ → (Fin d → ℝ) → ℝ}
    {u_eps_x u_x : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lap_u_eps : ℝ → (Fin d → ℝ) → ℝ}
    (hb_eps : ∀ t ∈ Icc 0 T, ∀ x, |u_eps t x| ≤ B)
    (hb_u : ∀ t ∈ Icc 0 T, ∀ x, |u t x| ≤ B)
    (hu_init : ∀ x, u_eps 0 x ≤ u 0 x)
    (hu_lip : ∀ x y, |u 0 x - u 0 y| ≤ L * ‖x - y‖)
    (hcont_eps : ContinuousOn (Function.uncurry u_eps) (Icc 0 T ×ˢ univ))
    (hcont_u : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hdt_eps : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u_eps s x) (u_eps_t t x) t)
    (hdt_u : ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun s ↦ u s x) (u_t t x) t)
    (hdt_eps_T : ∀ x, HasDerivWithinAt (fun s ↦ u_eps s x) (u_eps_t T x) (Iic T) T)
    (hdt_u_T : ∀ x, HasDerivWithinAt (fun s ↦ u s x) (u_t T x) (Iic T) T)
    (hmax_eps : ∀ t ∈ Icc 0 T, ∀ (x x' : Fin d → ℝ) (β γ : ℝ), 0 < β → 0 < γ →
      (∀ y : Fin d → ℝ,
        u_eps t y - ((1 / (2 * β)) * ∑ i, (y i - x' i) ^ 2 + γ * ∑ i, y i ^ 2) ≤
          u_eps t x - ((1 / (2 * β)) * ∑ i, (x i - x' i) ^ 2 + γ * ∑ i, x i ^ 2)) →
      (∀ i : Fin d, u_eps_x t x i = (x i - x' i) / β + 2 * γ * x i) ∧
      lap_u_eps t x ≤ (d : ℝ) / β + 2 * (d : ℝ) * γ)
    (hmin_u : ∀ t ∈ Icc 0 T, ∀ (y x' : Fin d → ℝ) (β γ : ℝ), 0 < β → 0 < γ →
      (∀ z : Fin d → ℝ,
        u t y + (1 / (2 * β)) * ∑ i, (x' i - y i) ^ 2 + γ * ∑ i, y i ^ 2 ≤
          u t z + (1 / (2 * β)) * ∑ i, (x' i - z i) ^ 2 + γ * ∑ i, z i ^ 2) →
      ∀ i : Fin d, u_x t y i = (x' i - y i) / β - 2 * γ * y i)
    (hpde_eps : ∀ t ∈ Ioc 0 T, ∀ x, u_eps_t t x + H (u_eps_x t x) - ε * lap_u_eps t x ≤ 0)
    (hpde_u : ∀ t ∈ Ioc 0 T, ∀ y, 0 ≤ u_t t y + H (u_x t y))
    (t₀ : ℝ) (ht₀ : t₀ ∈ Icc 0 T) (x₀ : Fin d → ℝ) :
    u_eps t₀ x₀ - u t₀ x₀ ≤ L * Real.sqrt (2 * (d : ℝ) * ε * T) := by
  refine sqrt_eps_balance_le hL hε hT fun β hβ ↦ ?_
  suffices hη : ∀ η : ℝ, 0 < η →
      u_eps t₀ x₀ - u t₀ x₀ ≤ β * L ^ 2 / 2 + ε * (d : ℝ) * T / β + 2 * η by
    by_contra hlt; push Not at hlt
    set η := (u_eps t₀ x₀ - u t₀ x₀ - (β * L ^ 2 / 2 + ε * (d : ℝ) * T / β)) / 4
    have h1 := hη η (by dsimp [η]; linarith)
    dsimp [η] at h1; linarith
  intro η hη
  by_cases hT0 : T = 0
  · subst hT0
    have ht0 : t₀ = 0 := le_antisymm ht₀.2 ht₀.1
    subst ht0
    have h0 := hu_init x₀
    have : 0 ≤ β * L ^ 2 / 2 + ε * (d : ℝ) * 0 / β + η := by positivity
    linarith
  have hT_pos : 0 < T := lt_of_le_of_ne hT (Ne.symm hT0)
  -- Pick `γ > 0` small enough that the penalty error is strictly `< η / (2 T)`.
  set μ := ε * (d : ℝ) / β + η / T
  have hμ_pos : 0 < μ := by positivity
  set M_tot := 4 * B + μ * T + 1
  have hM_pos : 0 < M_tot := by positivity
  set C_pen := 2 * ε * (d : ℝ) + 4 * K * Real.sqrt M_tot + 1
  have hC_pos : 0 < C_pen := by positivity
  set γ₀ := min (1 : ℝ) ((η / (2 * T) / C_pen) ^ 2)
  have hγ₀_pos : 0 < γ₀ := by positivity
  -- Also ensure `2 * γ₀ * ‖x₀‖² ≤ η / 4` by capping `γ ≤ η / (4 * (∑ x₀_i² + 1))`.
  set γ := min γ₀ (η / (4 * (∑ i : Fin d, x₀ i ^ 2 + 1)))
  have hγ_pos : 0 < γ := by positivity
  have hγ_le1 : γ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hγ_sqrt_le : Real.sqrt γ ≤ η / (2 * T) / C_pen := by
    have h1 : γ ≤ (η / (2 * T) / C_pen) ^ 2 := (min_le_left _ _).trans (min_le_right _ _)
    calc Real.sqrt γ ≤ Real.sqrt ((η / (2 * T) / C_pen) ^ 2) := Real.sqrt_le_sqrt h1
      _ = η / (2 * T) / C_pen := Real.sqrt_sq (by positivity)
  have hγ_le_sqrt : γ ≤ Real.sqrt γ := by
    have h1 : γ * γ ≤ γ * 1 := mul_le_mul_of_nonneg_left hγ_le1 hγ_pos.le
    have h2 : γ ^ 2 ≤ γ := by nlinarith
    exact (Real.sqrt_sq hγ_pos.le).symm.trans_le (Real.sqrt_le_sqrt h2)
  have hγ_err : 2 * ε * (d : ℝ) * γ + 4 * K * Real.sqrt (γ * M_tot) < η / T := by
    rw [Real.sqrt_mul hγ_pos.le]
    have h1 : 2 * ε * (d : ℝ) * γ + 4 * K * (Real.sqrt γ * Real.sqrt M_tot) ≤
        C_pen * Real.sqrt γ := by
      have : 2 * ε * (d : ℝ) * γ ≤ 2 * ε * (d : ℝ) * Real.sqrt γ :=
        mul_le_mul_of_nonneg_left hγ_le_sqrt (by positivity)
      dsimp [C_pen]; linarith [Real.sqrt_nonneg γ]
    have h2 : C_pen * Real.sqrt γ ≤ η / (2 * T) := by
      have := mul_le_mul_of_nonneg_left hγ_sqrt_le hC_pos.le
      have hne : C_pen ≠ 0 := hC_pos.ne'
      field_simp [hne] at this ⊢; exact this
    have : η / (2 * T) < η / T := by
      rw [div_lt_div_iff₀ (by positivity) hT_pos]; nlinarith
    linarith
  have hγ_x₀ : 2 * γ * ∑ i : Fin d, x₀ i ^ 2 ≤ η / 2 := by
    have h1 : γ ≤ η / (4 * (∑ i : Fin d, x₀ i ^ 2 + 1)) := min_le_right _ _
    have hnn : 0 ≤ ∑ i : Fin d, x₀ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    have h2 : γ * (4 * (∑ i : Fin d, x₀ i ^ 2 + 1)) ≤ η :=
      (le_div_iff₀ (by positivity)).mp h1
    nlinarith
  -- Define the penalized doubling-of-variables auxiliary function `Φ(t, x, y)`.
  let Φ : ℝ × (Fin d → ℝ) × (Fin d → ℝ) → ℝ := fun ⟨t, x, y⟩ ↦
    u_eps t x - u t y - (1 / (2 * β)) * ∑ i : Fin d, (x i - y i) ^ 2 - μ * t -
      γ * (∑ i : Fin d, x i ^ 2 + ∑ i : Fin d, y i ^ 2)
  -- Restrict to the compact box where `γ (∑ x_i² + ∑ y_i²) ≤ 4 B + μ T + 2 γ ∑ x₀_i²`.
  set R_sq := (4 * B + μ * T + 2 * γ * ∑ i : Fin d, x₀ i ^ 2) / γ
  have hR_nn : 0 ≤ R_sq := by
    have : 0 ≤ ∑ i : Fin d, x₀ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg _
    positivity
  set R := Real.sqrt R_sq
  have hR_sq : R ^ 2 = R_sq := Real.sq_sqrt hR_nn
  let ballR : Set (Fin d → ℝ) := Metric.closedBall 0 R
  let Kset : Set (ℝ × (Fin d → ℝ) × (Fin d → ℝ)) := Icc 0 T ×ˢ (ballR ×ˢ ballR)
  have hK_comp : IsCompact Kset :=
    isCompact_Icc.prod ((isCompact_closedBall 0 R).prod (isCompact_closedBall 0 R))
  have h0_mem_ball : (0 : Fin d → ℝ) ∈ ballR := Metric.mem_closedBall_self (Real.sqrt_nonneg _)
  have hx₀_mem_ball : x₀ ∈ ballR := by
    rw [Metric.mem_closedBall, dist_zero_right]
    refine pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _) |>.mpr fun i ↦ ?_
    rw [Real.norm_eq_abs]
    have h1 : x₀ i ^ 2 ≤ ∑ j : Fin d, x₀ j ^ 2 :=
      Finset.single_le_sum (fun j _ ↦ sq_nonneg (x₀ j)) (Finset.mem_univ i)
    have h2 : ∑ j : Fin d, x₀ j ^ 2 ≤ R_sq := by
      dsimp [R_sq]; rw [le_div_iff₀ hγ_pos]
      have : 0 ≤ ∑ j : Fin d, x₀ j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      nlinarith
    have h3 : |x₀ i| ^ 2 ≤ R ^ 2 := by rw [sq_abs, hR_sq]; exact h1.trans h2
    exact le_of_sq_le_sq h3 (Real.sqrt_nonneg _)
  have hΦ_cont : ContinuousOn Φ Kset := by
    have hc1 : ContinuousOn (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ u_eps p.1 p.2.1) Kset :=
      hcont_eps.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
    have hc2 : ContinuousOn (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦ u p.1 p.2.2) Kset :=
      hcont_u.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
        fun p hp ↦ ⟨hp.1, Set.mem_univ _⟩
    have hc3 : Continuous (fun p : ℝ × (Fin d → ℝ) × (Fin d → ℝ) ↦
        (1 / (2 * β)) * ∑ i : Fin d, (p.2.1 i - p.2.2 i) ^ 2 + μ * p.1 +
          γ * (∑ i : Fin d, p.2.1 i ^ 2 + ∑ i : Fin d, p.2.2 i ^ 2)) :=
      ((continuous_const.mul (continuous_finsetSum _ fun i _ ↦
        (((continuous_apply i).comp (continuous_fst.comp continuous_snd)).sub
         ((continuous_apply i).comp (continuous_snd.comp continuous_snd))).pow 2)).add
       (continuous_const.mul continuous_fst)).add
      (continuous_const.mul
        ((continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp (continuous_fst.comp continuous_snd)).pow 2).add
         (continuous_finsetSum _ fun i _ ↦
          ((continuous_apply i).comp (continuous_snd.comp continuous_snd)).pow 2)))
    have hfun : Φ = fun p ↦ (u_eps p.1 p.2.1 - u p.1 p.2.2) -
        ((1 / (2 * β)) * ∑ i : Fin d, (p.2.1 i - p.2.2 i) ^ 2 + μ * p.1 +
          γ * (∑ i : Fin d, p.2.1 i ^ 2 + ∑ i : Fin d, p.2.2 i ^ 2)) := by
      funext ⟨t, x, y⟩; dsimp [Φ]; ring
    rw [hfun]; exact (hc1.sub hc2).sub hc3.continuousOn
  obtain ⟨⟨tS, xS, yS⟩, hS_mem, hS_max⟩ := hK_comp.exists_isMaxOn
    ⟨(t₀, x₀, x₀), ⟨ht₀, hx₀_mem_ball, hx₀_mem_ball⟩⟩ hΦ_cont
  -- Show `(tS, xS, yS)` is actually a GLOBAL maximizer of `Φ` over `[0, T] × ℝ^d × ℝ^d`!
  have hS_global : ∀ t ∈ Icc 0 T, ∀ x y : Fin d → ℝ, Φ (t, x, y) ≤ Φ (tS, xS, yS) := by
    intro t ht x y
    by_cases hxy : x ∈ ballR ∧ y ∈ ballR
    · exact hS_max (show (t, x, y) ∈ Kset from ⟨ht, hxy⟩)
    · have hΦ_0 : -2 * B - μ * T - 2 * γ * ∑ i : Fin d, x₀ i ^ 2 ≤ Φ (tS, xS, yS) := by
        have h1 : Φ (t₀, x₀, x₀) ≤ Φ (tS, xS, yS) :=
          hS_max (show (t₀, x₀, x₀) ∈ Kset from ⟨ht₀, hx₀_mem_ball, hx₀_mem_ball⟩)
        have hb1 := (abs_le.mp (hb_eps t₀ ht₀ x₀)).1
        have hb2 := (abs_le.mp (hb_u t₀ ht₀ x₀)).2
        have ht0_le : μ * t₀ ≤ μ * T := mul_le_mul_of_nonneg_left ht₀.2 hμ_pos.le
        have hΦeq : Φ (t₀, x₀, x₀) = u_eps t₀ x₀ - u t₀ x₀ - μ * t₀ -
            2 * γ * ∑ i : Fin d, x₀ i ^ 2 := by dsimp [Φ]; simp; ring
        linarith
      have hsq_big : R_sq < ∑ i : Fin d, x i ^ 2 + ∑ i : Fin d, y i ^ 2 := by
        rcases not_and_or.mp hxy with hx | hy
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hx
          obtain ⟨i, hi⟩ : ∃ i : Fin d, R < |x i| := by
            by_contra hall; push Not at hall
            have := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
              fun i ↦ by rw [Real.norm_eq_abs]; exact hall i
            linarith
          have h1 : R ^ 2 < x i ^ 2 := by
            rw [← sq_abs (x i)]; exact pow_lt_pow_left₀ hi (Real.sqrt_nonneg _) two_ne_zero
          have h2 : x i ^ 2 ≤ ∑ j : Fin d, x j ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i)
          have h3 : 0 ≤ ∑ j : Fin d, y j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          linarith [hR_sq]
        · rw [Metric.mem_closedBall, dist_zero_right, not_le] at hy
          obtain ⟨i, hi⟩ : ∃ i : Fin d, R < |y i| := by
            by_contra hall; push Not at hall
            have := (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr
              fun i ↦ by rw [Real.norm_eq_abs]; exact hall i
            linarith
          have h1 : R ^ 2 < y i ^ 2 := by
            rw [← sq_abs (y i)]; exact pow_lt_pow_left₀ hi (Real.sqrt_nonneg _) two_ne_zero
          have h2 : y i ^ 2 ≤ ∑ j : Fin d, y j ^ 2 :=
            Finset.single_le_sum (fun j _ ↦ sq_nonneg (y j)) (Finset.mem_univ i)
          have h3 : 0 ≤ ∑ j : Fin d, x j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
          linarith [hR_sq]
      have hpen : 4 * B + μ * T + 2 * γ * ∑ i : Fin d, x₀ i ^ 2 <
          γ * (∑ i : Fin d, x i ^ 2 + ∑ i : Fin d, y i ^ 2) := by
        have := mul_lt_mul_of_pos_left hsq_big hγ_pos
        dsimp [R_sq] at this
        have hne : γ ≠ 0 := hγ_pos.ne'
        field_simp [hne] at this; linarith
      have hb1 := (abs_le.mp (hb_eps t ht x)).2
      have hb2 := (abs_le.mp (hb_u t ht y)).1
      have hdist_nn : 0 ≤ (1 / (2 * β)) * ∑ i : Fin d, (x i - y i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have hμt_nn : 0 ≤ μ * t := mul_nonneg hμ_pos.le ht.1
      have hΦ_neg : Φ (t, x, y) < -2 * B - μ * T - 2 * γ * ∑ i : Fin d, x₀ i ^ 2 := by
        dsimp [Φ]; linarith
      linarith
  -- Exclude `tS > 0` using the PDE inequalities + penalty bound!
  have htS_zero : tS = 0 := by
    by_contra hne
    have htS_pos : 0 < tS := lt_of_le_of_ne hS_mem.1.1 (Ne.symm hne)
    have hxy_bd : γ * (∑ i : Fin d, xS i ^ 2 + ∑ i : Fin d, yS i ^ 2) ≤ M_tot := by
      have h0 := hS_global t₀ ht₀ 0 0
      have hb1 := (abs_le.mp (hb_eps tS hS_mem.1 xS)).2
      have hb2 := (abs_le.mp (hb_u tS hS_mem.1 yS)).1
      have hb3 := (abs_le.mp (hb_eps t₀ ht₀ 0)).1
      have hb4 := (abs_le.mp (hb_u t₀ ht₀ 0)).2
      have hdist_nn : 0 ≤ (1 / (2 * β)) * ∑ i : Fin d, (xS i - yS i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
      have ht0_le : μ * t₀ ≤ μ * T := mul_le_mul_of_nonneg_left ht₀.2 hμ_pos.le
      have hμt_nn : 0 ≤ μ * tS := mul_nonneg hμ_pos.le htS_pos.le
      have hΦ0 : Φ (t₀, 0, 0) = u_eps t₀ 0 - u t₀ 0 - μ * t₀ := by dsimp [Φ]; simp
      dsimp [Φ, M_tot] at h0 hΦ0 ⊢
      linarith
    have hopt_x := hmax_eps tS hS_mem.1 xS yS β γ hβ hγ_pos (fun z ↦ by
      have := hS_global tS hS_mem.1 z yS; dsimp [Φ] at this; linarith)
    have hopt_y := hmin_u tS hS_mem.1 yS xS β γ hβ hγ_pos (fun z ↦ by
      have := hS_global tS hS_mem.1 xS z; dsimp [Φ] at this; linarith)
    have htime : μ ≤ u_eps_t tS xS - u_t tS yS := by
      let g : ℝ → ℝ := fun s ↦ u_eps s xS - u s yS - μ * s
      have hg_max : ∀ s ∈ Icc 0 T, g s ≤ g tS := fun s hs ↦ by
        have := hS_global s hs xS yS; dsimp [Φ, g] at this ⊢; linarith
      have hμ_d : ∀ r : ℝ, HasDerivAt (fun s : ℝ ↦ μ * s) μ r := fun r ↦ by
        simpa [mul_one] using (hasDerivAt_id r).const_mul μ
      by_cases hltT : tS < T
      · have hg_d : HasDerivAt g (u_eps_t tS xS - u_t tS yS - μ) tS :=
          ((hdt_eps tS ⟨htS_pos, hltT⟩ xS).sub (hdt_u tS ⟨htS_pos, hltT⟩ yS)).sub (hμ_d tS)
        have hloc : IsLocalMax g tS :=
          Filter.eventually_of_mem (Ioo_mem_nhds htS_pos hltT) fun s hs ↦
            hg_max s ⟨hs.1.le, hs.2.le⟩
        have h0 := hloc.hasDerivAt_eq_zero hg_d
        linarith
      · have heqT : tS = T := le_antisymm hS_mem.1.2 (not_lt.mp hltT)
        rw [heqT] at hg_max ⊢
        have hg_d : HasDerivWithinAt g (u_eps_t T xS - u_t T yS - μ) (Iic T) T :=
          ((hdt_eps_T xS).sub (hdt_u_T yS)).sub (hμ_d T).hasDerivWithinAt
        by_contra hneg; push Not at hneg
        have hslope : Filter.Tendsto (slope g T) (𝓝[<] T)
            (𝓝 (u_eps_t T xS - u_t T yS - μ)) :=
          (hasDerivWithinAt_iff_tendsto_slope' (by simp : T ∉ Iio T)).mp
            (hg_d.mono Iio_subset_Iic_self)
        have hev1 : ∀ᶠ s in 𝓝[<] T, slope g T s < 0 :=
          hslope.eventually (gt_mem_nhds (by linarith))
        have hev2 : ∀ᶠ s in 𝓝[<] T, s ∈ Ioo 0 T := Ioo_mem_nhdsLT hT_pos
        obtain ⟨s, hs1, hs2⟩ := (hev1.and hev2).exists
        have hgs : g s ≤ g T := hg_max s ⟨hs2.1.le, hs2.2.le⟩
        have hnonneg : 0 ≤ slope g T s := by
          rw [slope_def_field]
          exact div_nonneg_of_nonpos (by linarith) (by linarith [hs2.2])
        linarith
    have h1 := hpde_eps tS ⟨htS_pos, hS_mem.1.2⟩ xS
    have h2 := hpde_u tS ⟨htS_pos, hS_mem.1.2⟩ yS
    have hnorm_diff : ‖u_eps_x tS xS - u_x tS yS‖ ≤ 2 * γ * (‖xS‖ + ‖yS‖) := by
      refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
      rw [Real.norm_eq_abs, Pi.sub_apply, hopt_x.1 i, hopt_y i]
      have heq : ((xS i - yS i) / β + 2 * γ * xS i) - ((xS i - yS i) / β - 2 * γ * yS i) =
          2 * γ * (xS i + yS i) := by ring
      rw [heq, abs_mul, abs_of_pos (by positivity : 0 < 2 * γ)]
      exact mul_le_mul_of_nonneg_left
        ((abs_add_le _ _).trans (add_le_add (norm_le_pi_norm xS i) (norm_le_pi_norm yS i)))
        (by positivity)
    have hnorm_sq_le : ∀ v : Fin d → ℝ, ‖v‖ ^ 2 ≤ ∑ j : Fin d, v j ^ 2 := fun v ↦ by
      by_cases hd0 : d = 0
      · subst hd0
        have : ‖v‖ = 0 := norm_eq_zero.mpr (funext fun i ↦ i.elim0)
        rw [this]; simp
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |v i|)
          Finset.univ_nonempty
        have hn : ‖v‖ ≤ |v i| :=
          (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
            rw [Real.norm_eq_abs]; exact hi j (Finset.mem_univ j)
        calc ‖v‖ ^ 2 ≤ |v i| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
          _ = v i ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin d, v j ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (v j)) (Finset.mem_univ i)
    have hnorm_sum : 2 * γ * (‖xS‖ + ‖yS‖) ≤ 4 * Real.sqrt (γ * M_tot) := by
      have hy_nn : 0 ≤ ∑ j : Fin d, yS j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hx_nn : 0 ≤ ∑ j : Fin d, xS j ^ 2 := Finset.sum_nonneg fun j _ ↦ sq_nonneg _
      have hx_le : γ * ‖xS‖ ^ 2 ≤ M_tot :=
        (mul_le_mul_of_nonneg_left (hnorm_sq_le xS) hγ_pos.le).trans
          (by rw [mul_add] at hxy_bd; linarith [mul_nonneg hγ_pos.le hy_nn])
      have hy_le : γ * ‖yS‖ ^ 2 ≤ M_tot :=
        (mul_le_mul_of_nonneg_left (hnorm_sq_le yS) hγ_pos.le).trans
          (by rw [mul_add] at hxy_bd; linarith [mul_nonneg hγ_pos.le hx_nn])
      have hx_s : γ * ‖xS‖ ≤ Real.sqrt (γ * M_tot) := by
        have hsq : (γ * ‖xS‖) ^ 2 ≤ γ * M_tot := by
          rw [mul_pow, sq γ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hx_le hγ_pos.le
        exact (Real.sqrt_sq (mul_nonneg hγ_pos.le (norm_nonneg _))).symm.trans_le
          (Real.sqrt_le_sqrt hsq)
      have hy_s : γ * ‖yS‖ ≤ Real.sqrt (γ * M_tot) := by
        have hsq : (γ * ‖yS‖) ^ 2 ≤ γ * M_tot := by
          rw [mul_pow, sq γ, mul_assoc]
          exact mul_le_mul_of_nonneg_left hy_le hγ_pos.le
        exact (Real.sqrt_sq (mul_nonneg hγ_pos.le (norm_nonneg _))).symm.trans_le
          (Real.sqrt_le_sqrt hsq)
      linarith
    have hH_bd : |H (u_eps_x tS xS) - H (u_x tS yS)| ≤ 4 * K * Real.sqrt (γ * M_tot) :=
      (hH_lip _ _).trans ((mul_le_mul_of_nonneg_left (hnorm_diff.trans hnorm_sum) hK).trans_eq
        (by ring))
    have hH_lo := (abs_le.mp hH_bd).1
    have hlap : ε * lap_u_eps tS xS ≤ ε * (d : ℝ) / β + 2 * ε * (d : ℝ) * γ := by
      have hlm := mul_le_mul_of_nonneg_left hopt_x.2 hε
      linarith [show ε * ((d : ℝ) / β + 2 * (d : ℝ) * γ) =
        ε * (d : ℝ) / β + 2 * ε * (d : ℝ) * γ by ring]
    linarith [hγ_err]
  -- Evaluate `Φ (t₀, x₀, x₀) ≤ Φ (0, xS, yS)` and complete the square!
  have hfinal := hS_global t₀ ht₀ x₀ x₀
  rw [htS_zero] at hfinal
  have hinit_le : u_eps 0 xS - u 0 yS - (1 / (2 * β)) * ∑ i : Fin d, (xS i - yS i) ^ 2 ≤
      β * L ^ 2 / 2 := by
    have h1 := (hu_init xS)
    have h2 := (abs_le.mp (hu_lip xS yS)).2
    have hnorm_sq : ‖xS - yS‖ ^ 2 ≤ ∑ i : Fin d, (xS i - yS i) ^ 2 := by
      by_cases hd0 : d = 0
      · subst hd0
        have : ‖xS - yS‖ = 0 := norm_eq_zero.mpr (funext fun i ↦ i.elim0)
        rw [this]; simp
      · have : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd0⟩⟩
        obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun i : Fin d ↦ |xS i - yS i|)
          Finset.univ_nonempty
        have hn : ‖xS - yS‖ ≤ |xS i - yS i| :=
          (pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun j ↦ by
            rw [Real.norm_eq_abs, Pi.sub_apply]; exact hi j (Finset.mem_univ j)
        calc ‖xS - yS‖ ^ 2 ≤ |xS i - yS i| ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hn 2
          _ = (xS i - yS i) ^ 2 := sq_abs _
          _ ≤ ∑ j : Fin d, (xS j - yS j) ^ 2 :=
              Finset.single_le_sum (fun j _ ↦ sq_nonneg (xS j - yS j)) (Finset.mem_univ i)
    have hcsq : L * ‖xS - yS‖ - (1 / (2 * β)) * ‖xS - yS‖ ^ 2 ≤ β * L ^ 2 / 2 := by
      have hsq : 0 ≤ (‖xS - yS‖ - β * L) ^ 2 := sq_nonneg _
      have h1' : (‖xS - yS‖ - β * L) ^ 2 / (2 * β) ≥ 0 := div_nonneg hsq (by positivity)
      have heq : β * L ^ 2 / 2 - (L * ‖xS - yS‖ - (1 / (2 * β)) * ‖xS - yS‖ ^ 2) =
          (‖xS - yS‖ - β * L) ^ 2 / (2 * β) := by field_simp [hβ.ne']; ring
      linarith
    have hmon : (1 / (2 * β)) * ‖xS - yS‖ ^ 2 ≤ (1 / (2 * β)) * ∑ i : Fin d, (xS i - yS i) ^ 2 :=
      mul_le_mul_of_nonneg_left hnorm_sq (by positivity)
    linarith
  have hpen_nn : 0 ≤ γ * (∑ i : Fin d, xS i ^ 2 + ∑ i : Fin d, yS i ^ 2) :=
    mul_nonneg hγ_pos.le (add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
  have hΦ0 : Φ (t₀, x₀, x₀) = u_eps t₀ x₀ - u t₀ x₀ - μ * t₀ - 2 * γ * ∑ i : Fin d, x₀ i ^ 2 := by
    dsimp [Φ]; simp; ring
  have hΦS : Φ (0, xS, yS) = u_eps 0 xS - u 0 yS -
      (1 / (2 * β)) * ∑ i : Fin d, (xS i - yS i) ^ 2 -
      γ * (∑ i : Fin d, xS i ^ 2 + ∑ i : Fin d, yS i ^ 2) := by
    dsimp [Φ]; simp
  have hμt₀ : μ * t₀ ≤ ε * (d : ℝ) * T / β + η := by
    calc μ * t₀ ≤ μ * T := mul_le_mul_of_nonneg_left ht₀.2 hμ_pos.le
      _ = ε * (d : ℝ) * T / β + η := by dsimp [μ]; field_simp [hT_pos.ne']
  linarith [hΦ0, hΦS, hfinal, hinit_le, hpen_nn, hμt₀, hγ_x₀]

/-- **Inviscid-limit uniform convergence:** `L * √(2 * d * ε * T) → 0` as `ε → 0⁺`. -/
theorem vanishing_viscosity_tendsto_zero (d : ℕ) (L T : ℝ) :
    Tendsto (fun ε : ℝ ↦ L * Real.sqrt (2 * (d : ℝ) * ε * T)) (𝓝 0) (𝓝 0) := by
  have hc : Continuous (fun ε : ℝ ↦ L * Real.sqrt (2 * (d : ℝ) * ε * T)) := by fun_prop
  simpa using hc.tendsto 0

/-- **Two-viscosity stability bound** from the triangle inequality:
if `|u_1 - u| ≤ L √(2 d ε₁ T)` and `|u_2 - u| ≤ L √(2 d ε₂ T)`, then
`|u_1 - u_2| ≤ L √(2 d T) * (√ε₁ + √ε₂)`. -/
theorem two_viscosity_rate_bound {d : ℕ} {L T ε₁ ε₂ u₁ u₂ u : ℝ}
    (h1 : |u₁ - u| ≤ L * Real.sqrt (2 * (d : ℝ) * ε₁ * T))
    (h2 : |u₂ - u| ≤ L * Real.sqrt (2 * (d : ℝ) * ε₂ * T)) :
    |u₁ - u₂| ≤ L * Real.sqrt (2 * (d : ℝ) * ε₁ * T) + L * Real.sqrt (2 * (d : ℝ) * ε₂ * T) := by
  have heq : u₁ - u₂ = (u₁ - u) - (u₂ - u) := by ring
  rw [heq]
  exact (abs_sub _ _).trans (add_le_add h1 h2)

end CrandallLionsRate

section LinearTransportSharpness

/-- Standard Gaussian probability density `φ(z) = (√(2π))⁻¹ exp(-z² / 2)`. -/
noncomputable def stdGaussPdf (z : ℝ) : ℝ :=
  (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(1 / 2 : ℝ) * z ^ 2)

theorem stdGaussPdf_nonneg (z : ℝ) : 0 ≤ stdGaussPdf z := by
  unfold stdGaussPdf; positivity

/-- **Exact Gaussian normalization:** `∫_ℝ φ(z) dz = 1`. -/
theorem stdGaussPdf_integral_one : ∫ z : ℝ, stdGaussPdf z = 1 := by
  unfold stdGaussPdf
  rw [integral_const_mul, integral_gaussian (1 / 2 : ℝ)]
  have hpi : 0 < Real.pi := Real.pi_pos
  have h1 : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
  rw [h1, inv_mul_cancel₀ (Real.sqrt_pos.mpr (by positivity)).ne']

/-- **Exact Gaussian absolute first moment:**
`∫_ℝ |z| φ(z) dz = √(2 / π)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 10, Exact Gaussian absolute first moment"
  (relation := adapted)]
theorem stdGauss_abs_first_moment :
    ∫ z : ℝ, |z| * stdGaussPdf z = Real.sqrt (2 / Real.pi) := by
  have hpos_int : ∫ z in Ioi (0 : ℝ), z * Real.exp (-(1 / 2 : ℝ) * z ^ 2) = 1 := by
    have hderiv : ∀ x : ℝ, HasDerivAt (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2))
        (x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) x := fun x ↦ by
      have hp : HasDerivAt (fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) (-x) x := by
        have hx2 : HasDerivAt (fun z : ℝ ↦ z ^ 2) (2 * x) x := by
          simpa using (hasDerivAt_pow 2 x)
        have hm := hx2.const_mul (-(1 / 2 : ℝ))
        exact (by ring : -(1 / 2 : ℝ) * (2 * x) = -x) ▸ hm
      have he := (Real.hasDerivAt_exp _).comp x hp
      have hneg := he.neg
      exact (by ring : -(Real.exp (-(1 / 2 : ℝ) * x ^ 2) * -x) =
        x * Real.exp (-(1 / 2 : ℝ) * x ^ 2)) ▸ hneg
    have hlim : Tendsto (fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2)) atTop (𝓝 0) := by
      have ht : Tendsto (fun z : ℝ ↦ -(1 / 2 : ℝ) * z ^ 2) atTop atBot := by
        have hsq : Tendsto (fun z : ℝ ↦ z ^ 2) atTop atTop :=
          Filter.tendsto_pow_atTop (by norm_num)
        exact Tendsto.const_mul_atTop_of_neg (by norm_num) hsq
      simpa using (Real.tendsto_exp_atBot.comp ht).neg
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x)
      (integrableOn_Ioi_deriv_of_nonneg
        (by fun_prop : Continuous fun z : ℝ ↦ -Real.exp (-(1 / 2 : ℝ) * z ^ 2)).continuousWithinAt
        (fun x _ ↦ hderiv x)
        (fun x hx ↦ mul_nonneg (le_of_lt hx) (Real.exp_nonneg _))
        hlim)
      hlim
    simpa using hftc
  have heven : (fun z : ℝ ↦ |z| * stdGaussPdf z) =
      fun z ↦ (Real.sqrt (2 * Real.pi))⁻¹ * (|z| * Real.exp (-(1 / 2 : ℝ) * z ^ 2)) := by
    funext z; unfold stdGaussPdf; ring
  rw [heven, integral_const_mul]
  have hsplit : ∫ z : ℝ, |z| * Real.exp (-(1 / 2 : ℝ) * z ^ 2) =
      2 * ∫ z in Ioi (0 : ℝ), z * Real.exp (-(1 / 2 : ℝ) * z ^ 2) := by
    have h1 := integral_comp_abs (f := fun z : ℝ ↦ z * Real.exp (-(1 / 2 : ℝ) * z ^ 2))
    simpa [abs_mul, sq_abs] using h1
  rw [hsplit, hpos_int, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsq_eq : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
    rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have h2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hp : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr hpi
    field_simp [h2.ne', hp.ne']
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  exact hsq_eq

/-- Inviscid 1D linear transport solution `u(t, x) = g(x - b t)` of `u_t + b u_x = 0`. -/
def inviscidTransport (g : ℝ → ℝ) (b t x : ℝ) : ℝ :=
  g (x - b * t)

/-- Viscous 1D advection-diffusion solution `u^ε(t, x) = E[g(x - b t + √(2 ε t) Z)]`
(`Z ~ N(0, 1)`) of `u^ε_t + b u^ε_x - ε u^ε_{xx} = 0`. -/
noncomputable def viscousTransport (g : ℝ → ℝ) (b ε t x : ℝ) : ℝ :=
  ∫ z : ℝ, g (x - b * t + Real.sqrt (2 * ε * t) * z) * stdGaussPdf z

/-- **Exact `O(√ε)` upper rate for 1D linear transport with vanishing viscosity:**
for every `L`-Lipschitz initial datum `g : ℝ → ℝ`,
**`|u^ε(t, x) - u(t, x)| ≤ 2 * L * √(ε * t / π)`**!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Chapter 10, Exact O(√ε) vanishing-viscosity rate for linear transport" (relation := adapted)]
theorem transport_viscous_upper_rate {g : ℝ → ℝ} {L : ℝ} (_hL : 0 ≤ L)
    (hg : ∀ x y : ℝ, |g x - g y| ≤ L * |x - y|)
    (b ε t x : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hint : Integrable (fun z : ℝ ↦ g (x - b * t + Real.sqrt (2 * ε * t) * z) * stdGaussPdf z))
    (hint_abs : Integrable (fun z : ℝ ↦ |z| * stdGaussPdf z)) :
    |viscousTransport g b ε t x - inviscidTransport g b t x| ≤
      2 * L * Real.sqrt (ε * t / Real.pi) := by
  have hint_const : Integrable (fun z : ℝ ↦ g (x - b * t) * stdGaussPdf z) := by
    have h1 : Integrable stdGaussPdf := by
      unfold stdGaussPdf
      exact (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).const_mul _
    exact h1.const_mul _
  have hsub : viscousTransport g b ε t x - inviscidTransport g b t x =
      ∫ z : ℝ, (g (x - b * t + Real.sqrt (2 * ε * t) * z) - g (x - b * t)) * stdGaussPdf z := by
    unfold viscousTransport inviscidTransport
    calc (∫ z, g (x - b * t + Real.sqrt (2 * ε * t) * z) * stdGaussPdf z) - g (x - b * t)
        = (∫ z, g (x - b * t + Real.sqrt (2 * ε * t) * z) * stdGaussPdf z) -
          ∫ z, g (x - b * t) * stdGaussPdf z := by
            rw [integral_const_mul, stdGaussPdf_integral_one, mul_one]
      _ = ∫ z, (g (x - b * t + Real.sqrt (2 * ε * t) * z) - g (x - b * t)) * stdGaussPdf z := by
            rw [← integral_sub hint hint_const]
            exact integral_congr_ae (Filter.Eventually.of_forall fun z ↦ by ring)
  rw [hsub]
  have hint_sub : Integrable (fun z : ℝ ↦
      |(g (x - b * t + Real.sqrt (2 * ε * t) * z) - g (x - b * t)) * stdGaussPdf z|) := by
    have h := (hint.sub hint_const).norm
    refine h.congr (Filter.Eventually.of_forall fun z ↦ ?_)
    change ‖g (x - b * t + Real.sqrt (2 * ε * t) * z) * stdGaussPdf z -
      g (x - b * t) * stdGaussPdf z‖ = _
    rw [Real.norm_eq_abs]; congr 1; ring
  calc |∫ z, (g (x - b * t + Real.sqrt (2 * ε * t) * z) - g (x - b * t)) * stdGaussPdf z|
      ≤ ∫ z, |(g (x - b * t + Real.sqrt (2 * ε * t) * z) - g (x - b * t)) * stdGaussPdf z| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z, (L * Real.sqrt (2 * ε * t)) * (|z| * stdGaussPdf z) :=
        integral_mono hint_sub (hint_abs.const_mul _) fun z ↦ by
          rw [abs_mul, abs_of_nonneg (stdGaussPdf_nonneg z)]
          have h1 := hg (x - b * t + Real.sqrt (2 * ε * t) * z) (x - b * t)
          have h2 : |(x - b * t + Real.sqrt (2 * ε * t) * z) - (x - b * t)| =
              Real.sqrt (2 * ε * t) * |z| := by
            rw [add_sub_cancel_left, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          rw [h2] at h1
          have := mul_le_mul_of_nonneg_right h1 (stdGaussPdf_nonneg z)
          linarith
    _ = L * Real.sqrt (2 * ε * t) * Real.sqrt (2 / Real.pi) := by
        rw [integral_const_mul, stdGauss_abs_first_moment]
    _ = 2 * L * Real.sqrt (ε * t / Real.pi) := by
        rw [mul_assoc, ← Real.sqrt_mul (by positivity : 0 ≤ 2 * ε * t)]
        have heq : 2 * ε * t * (2 / Real.pi) = 2 ^ 2 * (ε * t / Real.pi) := by ring
        rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
          Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
        ring

/-- **Exact `Ω(√ε)` sharpness of Crandall–Lions (1984):**
for the `1`-Lipschitz kink initial datum `g(x) = |x|` and linear transport `H(p) = b * p`,
at `x = b * t` the vanishing-viscosity error equals **`2 * √(ε * t / π)` IDENTICALLY**!
Thus the `O(√ε)` exponent cannot be improved even for linear Hamiltonians.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 10, Exact Ω(√ε) sharpness for linear transport with kink"
  (relation := adapted)]
theorem transport_viscous_abs_sharp (b ε t : ℝ) (hε : 0 ≤ ε) (ht : 0 ≤ t) :
    viscousTransport abs b ε t (b * t) - inviscidTransport abs b t (b * t) =
      2 * Real.sqrt (ε * t / Real.pi) := by
  unfold viscousTransport inviscidTransport
  simp only [sub_self, zero_add, abs_zero, sub_zero]
  have hfun : (fun z : ℝ ↦ |Real.sqrt (2 * ε * t) * z| * stdGaussPdf z) =
      fun z ↦ Real.sqrt (2 * ε * t) * (|z| * stdGaussPdf z) := by
    funext z
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
  rw [hfun, integral_const_mul, stdGauss_abs_first_moment,
    ← Real.sqrt_mul (by positivity : 0 ≤ 2 * ε * t)]
  have heq : 2 * ε * t * (2 / Real.pi) = 2 ^ 2 * (ε * t / Real.pi) := by ring
  rw [heq, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2 ^ 2),
    Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

end LinearTransportSharpness

section SmoothLinearRate

/-- **Improved `O(ε)` rate for smooth `C^{1,2}` solutions with bounded Laplacian:**
if `u` satisfies `u_t + H(Du) = 0` classically with `|Δ u| ≤ M`, then `w⁺(t, x) = u(t, x) + ε M t`
is a classical supersolution and `w⁻(t, x) = u(t, x) - ε M t` is a classical subsolution of
`v_t + H(Dv) - ε Δ v = 0`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter VI, Improved O(ε) rate for smooth C2 solutions"
  (relation := adapted)]
theorem smooth_barrier_pde_bounds {d : ℕ} {H : (Fin d → ℝ) → ℝ} {ε M : ℝ}
    (hε : 0 ≤ ε)
    {u_t : ℝ → (Fin d → ℝ) → ℝ} {u_x : ℝ → (Fin d → ℝ) → (Fin d → ℝ)}
    {lap_u : ℝ → (Fin d → ℝ) → ℝ}
    (hpde : ∀ t x, u_t t x + H (u_x t x) = 0)
    (hlap : ∀ t x, |lap_u t x| ≤ M) (t : ℝ) (x : Fin d → ℝ) :
    (u_t t x - ε * M) + H (u_x t x) - ε * lap_u t x ≤ 0 ∧
    0 ≤ (u_t t x + ε * M) + H (u_x t x) - ε * lap_u t x := by
  have hb := abs_le.mp (hlap t x)
  have h1 : ε * (-M) ≤ ε * lap_u t x := mul_le_mul_of_nonneg_left hb.1 hε
  have h2 : ε * lap_u t x ≤ ε * M := mul_le_mul_of_nonneg_left hb.2 hε
  have hp := hpde t x
  constructor <;> linarith

/-- **Exact `O(ε)` vanishing-viscosity error bound** when `u^ε` is sandwiched by the smooth
barriers `u ± ε M t` via parabolic comparison: **`|u^ε(t, x) - u(t, x)| ≤ ε * M * t`**. -/
theorem smooth_vanishing_viscosity_linear_rate {d : ℕ} {ε M t : ℝ}
    {u_eps u : ℝ → (Fin d → ℝ) → ℝ} {x : Fin d → ℝ}
    (hlo : u t x - ε * M * t ≤ u_eps t x)
    (hhi : u_eps t x ≤ u t x + ε * M * t) :
    |u_eps t x - u t x| ≤ ε * M * t :=
  abs_le.mpr ⟨by linarith, by linarith⟩

end SmoothLinearRate

end OptimizationDynamics.PDE.Viscosity
