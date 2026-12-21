/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanOn
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD

/-!
# General Online Convex Optimization in Hilbert and Banach Spaces (`12.01`)

Establishes general static-regret bounds for Online Gradient Descent (`OGD`) in arbitrary real
Hilbert spaces and Online Mirror Descent (`OMD`) in arbitrary real normed/Banach spaces (reusing
`OptimizationDynamics.BregmanRegularizerOn` and `OptimizationDynamics.ProxOracleOn`):

1. **Projected Online Gradient Descent (`OGD`)** on arbitrary closed convex subsets `K` of any
   complete real inner product space `H` (`[zinkevich2003]`, `[hazan2016]`):
   - `ogd_regret_le`: telescoping bound `D² / (2 η) + (η / 2) ∑ ‖g t‖²`.
   - `ogd_sqrt_regret_le`: tuned constant step `η = D / (G √T)` yielding `D G √T`.
   - `ogd_strongly_convex_log_regret_le`: `α`-strongly convex losses with decaying step
     `η t = 1 / (α (t + 1))` yielding `(G² / (2 α)) (1 + log T)`.
2. **Online Mirror Descent (`OMD`)** on arbitrary real normed spaces `E` (`[hazan2016]`):
   - `omd_regret_le`: Bregman telescoping bound `D_ψ(u, x 0) / η + (η / (2 c)) ∑ ‖g t‖²`.
   - `omd_sqrt_regret_le`: tuned constant step yielding `√(2 D_ψ / c) G √T`.
-/

@[expose] public section

open Finset Real Set
open scoped RealInnerProductSpace

namespace OptimizationDynamics.OnlineLearning

section HilbertOGD

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Characteristic variational inequality of metric projection onto a nonempty closed convex
subset `K` of a complete real inner product space: `‖P(z) - u‖² ≤ ‖z - u‖²` for all `u ∈ K`. -/
@[folklore, nolint taxonomy]
lemma norm_sub_sq_proj_le {K : Set H} {p z u : H}
    (hp : p ∈ K) (hmin : ∀ w ∈ K, ‖z - p‖ ≤ ‖z - w‖)
    (hconv : Convex ℝ K) (hu : u ∈ K) :
    ‖p - u‖ ^ 2 ≤ ‖z - u‖ ^ 2 := by
  have hvi : ⟪z - p, u - p⟫ ≤ 0 := by
    by_contra hpos
    push Not at hpos
    have hne : ‖u - p‖ ≠ 0 := by
      intro h0
      have : u = p := sub_eq_zero.mp (norm_eq_zero.mp h0)
      subst this; simp at hpos
    set t : ℝ := min 1 (⟪z - p, u - p⟫ / ‖u - p‖ ^ 2)
    have ht0 : 0 < t := lt_min zero_lt_one (div_pos hpos (sq_pos_of_ne_zero hne))
    have ht1 : t ≤ 1 := min_le_left _ _
    have hwt : p + t • (u - p) ∈ K := by
      have heq : p + t • (u - p) = (1 - t) • p + t • u := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]; exact hconv hp hu (by linarith) ht0.le (by ring)
    have hle := hmin _ hwt
    have hsq : ‖z - p‖ ^ 2 ≤ ‖z - (p + t • (u - p))‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hle 2
    have hexp : ‖z - (p + t • (u - p))‖ ^ 2 =
        ‖z - p‖ ^ 2 - 2 * t * ⟪z - p, u - p⟫ + t ^ 2 * ‖u - p‖ ^ 2 := by
      have hsub : z - (p + t • (u - p)) = (z - p) - t • (u - p) := by abel
      rw [hsub, norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg ht0.le]
      ring
    have ht_bd : t * ‖u - p‖ ^ 2 ≤ ⟪z - p, u - p⟫ := by
      have h1 : t ≤ ⟪z - p, u - p⟫ / ‖u - p‖ ^ 2 := min_le_right _ _
      exact (le_div_iff₀ (sq_pos_of_ne_zero hne)).mp h1
    nlinarith
  have hexp : ‖z - u‖ ^ 2 = ‖z - p‖ ^ 2 + ‖p - u‖ ^ 2 - 2 * ⟪z - p, u - p⟫ := by
    have hsub : z - u = (z - p) - (u - p) := by abel
    rw [hsub, norm_sub_sq_real, norm_sub_rev u p]
    ring
  nlinarith [sq_nonneg ‖z - p‖]

/-- **Online Gradient Descent (`OGD`) telescoping static regret bound in Hilbert space**
(`[zinkevich2003]`, `[hazan2016]`): for any sequence of convex losses on a closed convex set `K`
of diameter `D` in a complete real inner product space `H` with subgradient inequalities
`f t (x t) - f t u ≤ ⟪g t, x t - u⟫` and constant step size `η > 0`, projected OGD achieves
`∑ t ∈ range T, (f t (x t) - f t u) ≤ D² / (2 η) + (η / 2) ∑ t ∈ range T, ‖g t‖²`.
This statement differs from `[zinkevich2003]` by holding on arbitrary complete real inner product
spaces with no finite-dimensionality assumption. -/
@[main_result, cite zinkevich2003 "Theorem 1, OGD static regret bound" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient)
    (mode := regret) (rate := "D^2/(2*eta) + (eta/2)*sum ||g_t||^2")]
theorem ogd_regret_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g : ℕ → H} {η D : ℝ} (hη : 0 < η)
    (hx_mem : ∀ t, x t ∈ K)
    (hstep : ∀ t, ∀ w ∈ K, ‖(x t - η • g t) - x (t + 1)‖ ≤ ‖(x t - η • g t) - w‖)
    (hsub : ∀ t, ∀ u ∈ K, f t (x t) - f t u ≤ ⟪g t, x t - u⟫)
    {u : H} (hu : u ∈ K) (hdiam : ‖x 0 - u‖ ≤ D) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  have hper : ∀ t : ℕ,
      f t (x t) - f t u ≤
        (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η) + (η / 2) * ‖g t‖ ^ 2 := fun t ↦ by
    have hproj := norm_sub_sq_proj_le (hx_mem (t + 1)) (hstep t) hconv hu
    have hexp : ‖(x t - η • g t) - u‖ ^ 2 =
        ‖x t - u‖ ^ 2 - 2 * η * ⟪g t, x t - u⟫ + η ^ 2 * ‖g t‖ ^ 2 := by
      have hsub_eq : (x t - η • g t) - u = (x t - u) - η • g t := by abel
      rw [hsub_eq, norm_sub_sq_real, inner_smul_right, real_inner_comm (x t - u) (g t),
        norm_smul, Real.norm_of_nonneg hη.le]
      ring
    have hbound : ⟪g t, x t - u⟫ ≤
        (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η) + (η / 2) * ‖g t‖ ^ 2 := by
      have h1 : ⟪g t, x t - u⟫ * (2 * η) ≤
          ‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2 + η ^ 2 * ‖g t‖ ^ 2 := by linarith
      calc ⟪g t, x t - u⟫
          ≤ (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2 + η ^ 2 * ‖g t‖ ^ 2) / (2 * η) :=
            (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * η)).mpr h1
        _ = (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η) + (η / 2) * ‖g t‖ ^ 2 := by
            field_simp [hη.ne']
    exact (hsub t u hu).trans hbound
  have htel : ∑ t ∈ range T, (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) =
      ‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2 := by
    induction T with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ range T,
          ((‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η) + (η / 2) * ‖g t‖ ^ 2) :=
        sum_le_sum fun t _ ↦ hper t
    _ = (∑ t ∈ range T, (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2)) / (2 * η) +
          (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum]
    _ = (‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2) / (2 * η) + (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
        rw [htel]
    _ ≤ D ^ 2 / (2 * η) + (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
        have hsq : ‖x 0 - u‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hdiam 2
        have : ‖x 0 - u‖ ^ 2 - ‖x T - u‖ ^ 2 ≤ D ^ 2 := by linarith [sq_nonneg ‖x T - u‖]
        linarith [div_le_div_of_nonneg_right this (by linarith : (0 : ℝ) ≤ 2 * η)]

/-- **Tuned `O(√T)` OGD static regret bound in arbitrary real Hilbert spaces**
(`[zinkevich2003]`, Theorem 1): choosing `η = D / (G √T)` gives
`∑ t ∈ range T, (f t (x t) - f t u) ≤ D * G * √T`.
This statement differs from `[zinkevich2003]` by instantiating the exact constant on arbitrary
complete real inner product spaces. -/
@[main_result, cite zinkevich2003 "Theorem 1, O(sqrt T) OGD static regret" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient)
    (mode := regret) (rate := "D*G*sqrt(T)")]
theorem ogd_sqrt_regret_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g : ℕ → H} {D G : ℝ} (hD : 0 < D) (hG : 0 < G) {T : ℕ} (hT : 0 < T)
    (hx_mem : ∀ t, x t ∈ K)
    (hstep : ∀ t, ∀ w ∈ K,
      ‖(x t - (D / (G * Real.sqrt T)) • g t) - x (t + 1)‖ ≤
        ‖(x t - (D / (G * Real.sqrt T)) • g t) - w‖)
    (hsub : ∀ t, ∀ u ∈ K, f t (x t) - f t u ≤ ⟪g t, x t - u⟫)
    (hgnorm : ∀ t, ‖g t‖ ≤ G)
    {u : H} (hu : u ∈ K) (hdiam : ‖x 0 - u‖ ≤ D) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ D * G * Real.sqrt T := by
  have hsqrt_pos : 0 < Real.sqrt T := Real.sqrt_pos.mpr (by exact_mod_cast hT)
  set η : ℝ := D / (G * Real.sqrt T)
  have hη : 0 < η := div_pos hD (mul_pos hG hsqrt_pos)
  have h1 := ogd_regret_le hconv hη hx_mem hstep hsub hu hdiam T
  have hsum_g : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ range T, G ^ 2 :=
          sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hgnorm t) 2
      _ = (T : ℝ) * G ^ 2 := by simp
  have hsqT : Real.sqrt T * Real.sqrt T = (T : ℝ) := Real.mul_self_sqrt (Nat.cast_nonneg T)
  have hval : D ^ 2 / (2 * η) + (η / 2) * ((T : ℝ) * G ^ 2) = D * G * Real.sqrt T := by
    dsimp only [η]
    field_simp [hD.ne', hG.ne', hsqrt_pos.ne']
    nlinarith [hsqT]
  linarith [mul_le_mul_of_nonneg_left hsum_g (by linarith : (0 : ℝ) ≤ η / 2)]

/-- Elementary harmonic-sum logarithmic bound: `∑ t ∈ range T, 1 / (t + 1) ≤ 1 + log T`. -/
@[folklore, nolint taxonomy]
lemma harmonic_sum_le_one_add_log {T : ℕ} (hT : 0 < T) :
    ∑ t ∈ range T, (1 : ℝ) / ((t : ℝ) + 1) ≤ 1 + Real.log T := by
  induction T with
  | zero => exact absurd hT (lt_irrefl 0)
  | succ k ih =>
    cases k with
    | zero => simp
    | succ m =>
      have ih_m := ih (Nat.succ_pos m)
      rw [sum_range_succ]
      have hlog : (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) ≤
          Real.log ((m + 2 : ℕ) : ℝ) - Real.log ((m + 1 : ℕ) : ℝ) := by
        have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
        have hm2 : (0 : ℝ) < ((m + 2 : ℕ) : ℝ) := by positivity
        rw [← Real.log_div hm2.ne' hm1.ne']
        have hstep : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) ≤
            Real.log (((m + 2 : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ)) := by
          have := Real.log_le_sub_one_of_pos (div_pos hm1 hm2)
          rw [Real.log_div hm1.ne' hm2.ne'] at this
          rw [Real.log_div hm2.ne' hm1.ne']
          linarith
        have hfrac : 1 - ((m + 1 : ℕ) : ℝ) / ((m + 2 : ℕ) : ℝ) =
            (1 : ℝ) / ((m + 1 : ℕ) + 1 : ℝ) := by
          push_cast; field_simp; ring
        linarith
      push_cast at ih_m hlog ⊢
      have heq_m : (m : ℝ) + 1 + 1 = (m : ℝ) + 2 := by ring
      rw [heq_m] at hlog ⊢
      linarith

/-- **Logarithmic `O(log T)` OGD regret bound for `α`-strongly convex losses** (`[hazan2016]`):
with step size `η t = 1 / (α (t + 1))` and `‖g t‖ ≤ G` on an arbitrary closed convex set `K` in
a complete real inner product space `H`,
`∑ t ∈ range T, (f t (x t) - f t u) ≤ (G² / (2 α)) * (1 + log T)`.
This statement differs from `[hazan2016]` by holding on arbitrary complete real inner product
spaces with no finite-dimensionality assumption. -/
@[main_result, cite hazan2016 "Theorem 3.3, strongly convex OGD logarithmic regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient)
    (mode := regret) (rate := "(G^2/(2*alpha))*(1+log T)")]
theorem ogd_strongly_convex_log_regret_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g : ℕ → H} {α G : ℝ} (hα : 0 < α) {T : ℕ} (hT : 0 < T)
    (hx_mem : ∀ t, x t ∈ K)
    (hstep : ∀ t, ∀ w ∈ K,
      ‖(x t - (1 / (α * ((t : ℝ) + 1))) • g t) - x (t + 1)‖ ≤
        ‖(x t - (1 / (α * ((t : ℝ) + 1))) • g t) - w‖)
    (hsub : ∀ t, ∀ u ∈ K, f t (x t) - f t u ≤ ⟪g t, x t - u⟫ - (α / 2) * ‖x t - u‖ ^ 2)
    (hgnorm : ∀ t, ‖g t‖ ≤ G)
    {u : H} (hu : u ∈ K) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ (G ^ 2 / (2 * α)) * (1 + Real.log T) := by
  let η : ℕ → ℝ := fun t ↦ 1 / (α * ((t : ℝ) + 1))
  have hη_pos : ∀ t, 0 < η t := fun t ↦ by dsimp only [η]; positivity
  have hper : ∀ t : ℕ,
      f t (x t) - f t u ≤
        ((α * (t : ℝ)) / 2) * ‖x t - u‖ ^ 2 - ((α * ((t : ℝ) + 1)) / 2) * ‖x (t + 1) - u‖ ^ 2 +
          G ^ 2 / (2 * α) * (1 / ((t : ℝ) + 1)) := fun t ↦ by
    have hproj := norm_sub_sq_proj_le (hx_mem (t + 1)) (hstep t) hconv hu
    have hexp : ‖(x t - η t • g t) - u‖ ^ 2 =
        ‖x t - u‖ ^ 2 - 2 * η t * ⟪g t, x t - u⟫ + η t ^ 2 * ‖g t‖ ^ 2 := by
      have hsub_eq : (x t - η t • g t) - u = (x t - u) - η t • g t := by abel
      rw [hsub_eq, norm_sub_sq_real, inner_smul_right, real_inner_comm (x t - u) (g t),
        norm_smul, Real.norm_of_nonneg (hη_pos t).le]
      ring
    have hg_sq : ‖g t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgnorm t) 2
    have h1 : ⟪g t, x t - u⟫ ≤
        (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η t) + (η t / 2) * G ^ 2 := by
      have ha : 2 * η t * ⟪g t, x t - u⟫ ≤
          ‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2 + η t ^ 2 * G ^ 2 := by
        nlinarith [sq_nonneg (η t)]
      calc ⟪g t, x t - u⟫
          ≤ (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2 + η t ^ 2 * G ^ 2) / (2 * η t) :=
            (le_div_iff₀ (by linarith [hη_pos t] : (0 : ℝ) < 2 * η t)).mpr (by linarith)
        _ = (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η t) + (η t / 2) * G ^ 2 := by
            field_simp [(hη_pos t).ne']
    have h2 : (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) / (2 * η t) - (α / 2) * ‖x t - u‖ ^ 2 =
        ((α * (t : ℝ)) / 2) * ‖x t - u‖ ^ 2 - ((α * ((t : ℝ) + 1)) / 2) * ‖x (t + 1) - u‖ ^ 2 := by
      dsimp only [η]; field_simp [hα.ne']; ring
    have h3 : (η t / 2) * G ^ 2 = G ^ 2 / (2 * α) * (1 / ((t : ℝ) + 1)) := by
      dsimp only [η]; field_simp [hα.ne']
    linarith [hsub t u hu]
  have htel : ∑ t ∈ range T,
      (((α * (t : ℝ)) / 2) * ‖x t - u‖ ^ 2 - ((α * ((t : ℝ) + 1)) / 2) * ‖x (t + 1) - u‖ ^ 2) =
      -((α * (T : ℝ)) / 2) * ‖x T - u‖ ^ 2 := by
    clear hT
    induction T with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; push_cast; ring
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ range T,
          (((α * (t : ℝ)) / 2) * ‖x t - u‖ ^ 2 - ((α * ((t : ℝ) + 1)) / 2) * ‖x (t + 1) - u‖ ^ 2 +
            G ^ 2 / (2 * α) * (1 / ((t : ℝ) + 1))) := sum_le_sum fun t _ ↦ hper t
    _ = -((α * (T : ℝ)) / 2) * ‖x T - u‖ ^ 2 +
          G ^ 2 / (2 * α) * ∑ t ∈ range T, (1 / ((t : ℝ) + 1)) := by
        rw [sum_add_distrib, htel, ← mul_sum]
    _ ≤ G ^ 2 / (2 * α) * ∑ t ∈ range T, (1 / ((t : ℝ) + 1)) := by
        have hnn : 0 ≤ ((α * (T : ℝ)) / 2) * ‖x T - u‖ ^ 2 := by positivity
        linarith
    _ ≤ (G ^ 2 / (2 * α)) * (1 + Real.log T) :=
        mul_le_mul_of_nonneg_left (harmonic_sum_le_one_add_log hT) (by positivity)

end HilbertOGD

section BanachOMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Online Mirror Descent (`OMD`) Bregman regret bound on arbitrary real normed spaces**
(`[hazan2016]`): reusing `BregmanRegularizerOn` and `ProxOracleOn` directly, if `ψ` is
`c`-strongly convex (`CoercivePowerOn c 2`) and `P` is `FirstOrderOptimal` on `K`, then
`x (t + 1) = P.prox (x t) (η • g t)` achieves
`∑ t ∈ range T, (f t (x t) - f t u) ≤ ψ.divergence u (x 0) / η + (η / (2 c)) ∑ t ∈ range T, ‖g t‖²`.
This statement differs from `[hazan2016]` by reusing `BregmanRegularizerOn` / `ProxOracleOn` on
arbitrary (possibly non-Hilbert, infinite-dimensional) real normed spaces. -/
@[main_result, cite hazan2016 "Theorem 5.2, Online Mirror Descent Bregman regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent)
    (mode := regret) (rate := "D_psi(u,x_0)/eta + (eta/(2*c))*sum ||g_t||^2")]
theorem omd_regret_le (P : ProxOracleOn E) (hP : P.FirstOrderOptimal)
    {c : ℝ} (hc : 0 < c) (hcoerc : P.regularizer.CoercivePowerOn c 2)
    {f : ℕ → E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E} {η : ℝ} (hη : 0 < η)
    (hx_dom : ∀ t, x t ∈ P.domain)
    (hstep : ∀ t, x (t + 1) = P.prox (x t) (η • g t))
    (hsub : ∀ t, ∀ u ∈ P.feasible, f t (x t) - f t u ≤ g t (x t - u))
    {u : E} (hu : u ∈ P.feasible) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤
      P.regularizer.divergence u (x 0) / η + (η / (2 * c)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  have hper : ∀ t : ℕ,
      f t (x t) - f t u ≤
        (P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1))) / η +
          (η / (2 * c)) * ‖g t‖ ^ 2 := by
    intro t
    have hdiv := P.prox_inequality hP (hx_dom t) hu (η • g t)
    rw [← hstep t] at hdiv
    have hdual : η * g t (x t - x (t + 1)) - P.regularizer.divergence (x (t + 1)) (x t) ≤
        η ^ 2 / (2 * c) * ‖g t‖ ^ 2 := by
      have h1 := P.regularizer.mul_apply_le_of_coercivePowerOn_two hcoerc hc zero_lt_one
        (P.domain_subset (hx_dom (t + 1))) (hx_dom t) η (-g t)
      have hneg_app : (-g t) (x (t + 1) - x t) = g t (x t - x (t + 1)) := by
        rw [neg_apply, show x (t + 1) - x t = -(x t - x (t + 1)) by abel, map_neg, neg_neg]
      rw [hneg_app, norm_neg, one_mul, mul_one] at h1
      have h4_le_2 : η ^ 2 * ‖g t‖ ^ 2 / (4 * c) ≤ η ^ 2 / (2 * c) * ‖g t‖ ^ 2 := by
        have hnn : 0 ≤ η ^ 2 * ‖g t‖ ^ 2 := by positivity
        have h := div_le_div_of_nonneg_left hnn (by positivity : (0 : ℝ) < 2 * c)
          (by linarith : 2 * c ≤ 4 * c)
        calc η ^ 2 * ‖g t‖ ^ 2 / (4 * c) ≤ η ^ 2 * ‖g t‖ ^ 2 / (2 * c) := h
          _ = η ^ 2 / (2 * c) * ‖g t‖ ^ 2 := by ring
      linarith
    have hstep_ineq : η * g t (x t - u) ≤
        P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1)) +
          η ^ 2 / (2 * c) * ‖g t‖ ^ 2 := by
      have hdiv' : η * g t (x (t + 1) - u) ≤
          P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1)) -
            P.regularizer.divergence (x (t + 1)) (x t) := hdiv
      have hsplit : g t (x t - u) = g t (x t - x (t + 1)) + g t (x (t + 1) - u) := by
        rw [← map_add]; congr 1; abel
      rw [hsplit, mul_add]
      linarith
    have hmain : g t (x t - u) ≤
        (P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1))) / η +
          (η / (2 * c)) * ‖g t‖ ^ 2 := by
      calc g t (x t - u)
          ≤ (P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1)) +
              η ^ 2 / (2 * c) * ‖g t‖ ^ 2) / η :=
            (le_div_iff₀ hη).mpr (by linarith)
        _ = (P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1))) / η +
              (η / (2 * c)) * ‖g t‖ ^ 2 := by
            field_simp [hη.ne', hc.ne']
    exact (hsub t u hu).trans hmain
  have htel : ∑ t ∈ range T,
      (P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1))) =
      P.regularizer.divergence u (x 0) - P.regularizer.divergence u (x T) := by
    induction T with
    | zero => simp
    | succ k ih => rw [sum_range_succ, ih]; ring
  calc ∑ t ∈ range T, (f t (x t) - f t u)
      ≤ ∑ t ∈ range T,
          ((P.regularizer.divergence u (x t) - P.regularizer.divergence u (x (t + 1))) / η +
            (η / (2 * c)) * ‖g t‖ ^ 2) := sum_le_sum fun t _ ↦ hper t
    _ = (P.regularizer.divergence u (x 0) - P.regularizer.divergence u (x T)) / η +
          (η / (2 * c)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
        rw [sum_add_distrib, ← sum_div, ← mul_sum, htel]
    _ ≤ P.regularizer.divergence u (x 0) / η + (η / (2 * c)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
        have hnn : 0 ≤ P.regularizer.divergence u (x T) :=
          P.regularizer.divergence_nonneg hu (hx_dom T)
        linarith [div_le_div_of_nonneg_right (by linarith :
          P.regularizer.divergence u (x 0) - P.regularizer.divergence u (x T) ≤
            P.regularizer.divergence u (x 0)) hη.le]

/-- **Tuned `O(√T)` Online Mirror Descent regret bound on arbitrary real normed spaces**
(`[hazan2016]`): choosing `η = √(2 c R² / (G² T))` gives
`∑ t ∈ range T, (f t (x t) - f t u) ≤ G * √(2 R² T / c)`.
This statement differs from `[hazan2016]` by reusing `BregmanRegularizerOn` / `ProxOracleOn`
on arbitrary real normed spaces. -/
@[main_result, cite hazan2016 "Theorem 5.2, O(sqrt T) Online Mirror Descent regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent)
    (mode := regret) (rate := "G*sqrt(2*R^2*T/c)")]
theorem omd_sqrt_regret_le (P : ProxOracleOn E) (hP : P.FirstOrderOptimal)
    {c R G : ℝ} (hc : 0 < c) (hR : 0 < R) (hG : 0 < G) {T : ℕ} (hT : 0 < T)
    (hcoerc : P.regularizer.CoercivePowerOn c 2)
    {f : ℕ → E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E}
    (hx_dom : ∀ t, x t ∈ P.domain)
    (hstep : ∀ t, x (t + 1) = P.prox (x t) (Real.sqrt (2 * c * R ^ 2 / (G ^ 2 * T)) • g t))
    (hsub : ∀ t, ∀ u ∈ P.feasible, f t (x t) - f t u ≤ g t (x t - u))
    (hgnorm : ∀ t, ‖g t‖ ≤ G)
    {u : E} (hu : u ∈ P.feasible) (hD0 : P.regularizer.divergence u (x 0) ≤ R ^ 2) :
    ∑ t ∈ range T, (f t (x t) - f t u) ≤ G * Real.sqrt (2 * R ^ 2 * T / c) := by
  set η : ℝ := Real.sqrt (2 * c * R ^ 2 / (G ^ 2 * T))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have h1 := omd_regret_le P hP hc hcoerc hη hx_dom hstep hsub hu T
  have hsum_g : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ (T : ℝ) * G ^ 2 := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ range T, G ^ 2 :=
          sum_le_sum fun t _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hgnorm t) 2
      _ = (T : ℝ) * G ^ 2 := by simp
  have hD_le : P.regularizer.divergence u (x 0) / η ≤ R ^ 2 / η :=
    div_le_div_of_nonneg_right hD0 hη.le
  have hη_sq : η ^ 2 = 2 * c * R ^ 2 / (G ^ 2 * T) :=
    Real.sq_sqrt (by positivity)
  have htarget_sq : (G * Real.sqrt (2 * R ^ 2 * T / c)) ^ 2 = G ^ 2 * (2 * R ^ 2 * T / c) := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have heq : R ^ 2 / η + (η / (2 * c)) * ((T : ℝ) * G ^ 2) =
      G * Real.sqrt (2 * R ^ 2 * T / c) := by
    have hpos_r : 0 < R ^ 2 / η + (η / (2 * c)) * ((T : ℝ) * G ^ 2) := by positivity
    have hsq_eq : (R ^ 2 / η + (η / (2 * c)) * ((T : ℝ) * G ^ 2)) ^ 2 =
        (G * Real.sqrt (2 * R ^ 2 * T / c)) ^ 2 := by
      rw [htarget_sq]
      field_simp [hη.ne', hc.ne', hG.ne']
      have : η ^ 2 * (G ^ 2 * (T : ℝ)) = 2 * c * R ^ 2 := by
        rw [hη_sq]; field_simp [hG.ne', (show (T : ℝ) ≠ 0 by exact_mod_cast hT.ne')]
      nlinarith
    exact (sq_eq_sq₀ hpos_r.le (by positivity)).mp hsq_eq
  linarith [mul_le_mul_of_nonneg_left hsum_g (by positivity : (0 : ℝ) ≤ η / (2 * c))]

end BanachOMD

end OptimizationDynamics.OnlineLearning
