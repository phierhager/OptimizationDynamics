/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Geometry.BregmanOn
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import OptimizationDynamics.Convergence.OnlineLearning.OnlineConvexOpt

/-!
# Dynamic Regret Bounds in Arbitrary Hilbert and Banach Spaces (`12.02`)

Proves comparator-path-length dynamic regret bounds extending `OnlineConvexOpt.lean`:

1. **`pathLength`**: cumulative comparator drift `P_T = ∑ t ∈ range (T - 1), ‖u (t + 1) - u t‖`
   (with exact static collapse `pathLength_const = 0`).
2. **Projected OGD dynamic regret in arbitrary real Hilbert spaces** (`[zinkevich2003]`,
   `[jadbabaie2015]`):
   - `ogd_dynamic_regret_le`: `((D² + 2 D P_T) / (2 η)) + (η / 2) G² T`.
   - `ogd_dynamic_regret_sqrt_le`: tuned `η = √((D² + 2 D P_T) / (G² T))` yielding
     `G √(T (D² + 2 D P_T))` (`O(√(T (1 + P_T)))`, collapsing exactly to `D G √T` when `P_T = 0`).
   - `ogd_strongly_convex_dynamic_regret_le`: `O(1 + P_T)` dynamic tracking bound for `L`-Lipschitz
     `α`-strongly convex losses when iterates contract toward each comparator `u t`!
3. **Online Mirror Descent dynamic regret in arbitrary real normed spaces** (`[jadbabaie2015]`):
   - `omd_dynamic_regret_le`: Bregman dynamic regret
     `(D_ψ(u 0, x 0) + L_ψ P_T) / η + (η / (2 c)) G² T` reusing `BregmanRegularizerOn` and
     `ProxOracleOn`.
-/

@[expose] public section

open Finset Real Set
open scoped RealInnerProductSpace

namespace OptimizationDynamics.OnlineLearning

section PathLength

variable {E : Type*} [NormedAddCommGroup E]

/-- Total path length `P_T = ∑_{t = 0}^{T - 2} ‖u (t + 1) - u t‖` of a comparator sequence. -/
def pathLength (u : ℕ → E) (T : ℕ) : ℝ :=
  ∑ t ∈ range (T - 1), ‖u (t + 1) - u t‖

@[folklore, nolint taxonomy]
lemma pathLength_nonneg (u : ℕ → E) (T : ℕ) : 0 ≤ pathLength u T :=
  sum_nonneg fun _ _ ↦ norm_nonneg _

@[folklore, nolint taxonomy]
lemma pathLength_const (c : E) (T : ℕ) : pathLength (fun _ ↦ c) T = 0 := by
  simp [pathLength]

end PathLength

section HilbertDynamic

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Online Gradient Descent dynamic regret bound in arbitrary real Hilbert spaces**
(`[zinkevich2003]`, Theorem 2): for any comparator sequence `u : ℕ → H` inside a closed convex set
`K` of diameter `D` and constant step size `η > 0`,
`∑ t ∈ range T, (f t (x t) - f t (u t)) ≤ (D² + 2 D P_T) / (2 η) + (η / 2) G² T`.
This statement differs from `[zinkevich2003]` by holding on arbitrary complete real inner product
spaces with no finite-dimensionality assumption. -/
@[main_result, cite zinkevich2003 "Theorem 2, OGD dynamic regret bound" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient)
    (mode := regret) (rate := "(D^2 + 2*D*P_T)/(2*eta) + (eta/2)*G^2*T")]
theorem ogd_dynamic_regret_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g u : ℕ → H} {η D G : ℝ} (hη : 0 < η)
    (hx_mem : ∀ t, x t ∈ K) (hu_mem : ∀ t, u t ∈ K)
    (hdiam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hstep : ∀ t, ∀ w ∈ K, ‖(x t - η • g t) - x (t + 1)‖ ≤ ‖(x t - η • g t) - w‖)
    (hsub : ∀ t, ∀ w ∈ K, f t (x t) - f t w ≤ ⟪g t, x t - w⟫)
    (hgnorm : ∀ t, ‖g t‖ ≤ G) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t (u t)) ≤
      (D ^ 2 + 2 * D * pathLength u T) / (2 * η) + (η / 2) * G ^ 2 * T := by
  cases T with
  | zero => simp only [range_zero, sum_empty, pathLength, Nat.zero_sub, mul_zero, add_zero,
      Nat.cast_zero]; positivity
  | succ k =>
    have hper : ∀ t : ℕ,
        f t (x t) - f t (u t) ≤
          (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) / (2 * η) + (η / 2) * G ^ 2 := fun t ↦ by
      have hproj := norm_sub_sq_proj_le (hx_mem (t + 1)) (hstep t) hconv (hu_mem t)
      have hexp : ‖(x t - η • g t) - u t‖ ^ 2 =
          ‖x t - u t‖ ^ 2 - 2 * η * ⟪g t, x t - u t⟫ + η ^ 2 * ‖g t‖ ^ 2 := by
        have hsub_eq : (x t - η • g t) - u t = (x t - u t) - η • g t := by abel
        rw [hsub_eq, norm_sub_sq_real, inner_smul_right, real_inner_comm (x t - u t) (g t),
          norm_smul, Real.norm_of_nonneg hη.le]
        ring
      have hg_sq : ‖g t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgnorm t) 2
      have h1 : 2 * η * ⟪g t, x t - u t⟫ ≤
          ‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2 + η ^ 2 * G ^ 2 := by
        nlinarith [sq_nonneg η]
      have h2 : ⟪g t, x t - u t⟫ ≤
          (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) / (2 * η) + (η / 2) * G ^ 2 := by
        calc ⟪g t, x t - u t⟫
            ≤ (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2 + η ^ 2 * G ^ 2) / (2 * η) :=
              (le_div_iff₀ (by linarith : (0 : ℝ) < 2 * η)).mpr (by linarith)
          _ = (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) / (2 * η) + (η / 2) * G ^ 2 := by
              field_simp [hη.ne']
      exact (hsub t (u t) (hu_mem t)).trans h2
    have hshift : ∀ t : ℕ,
        ‖x (t + 1) - u (t + 1)‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2 ≤
          2 * D * ‖u (t + 1) - u t‖ := fun t ↦ by
      have hid : ‖x (t + 1) - u (t + 1)‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2 =
          ⟪(x (t + 1) - u (t + 1)) + (x (t + 1) - u t), u t - u (t + 1)⟫ := by
        have hdiff_sq : ∀ p q : H, ‖p‖ ^ 2 - ‖q‖ ^ 2 = ⟪p + q, p - q⟫ := fun p q ↦ by
          rw [← real_inner_self_eq_norm_sq p, ← real_inner_self_eq_norm_sq q,
            inner_add_left, inner_sub_right, inner_sub_right, real_inner_comm q p]
          ring
        rw [hdiff_sq, show (x (t + 1) - u (t + 1)) - (x (t + 1) - u t) = u t - u (t + 1) by abel]
      rw [hid]
      have hcs := real_inner_le_norm ((x (t + 1) - u (t + 1)) + (x (t + 1) - u t))
        (u t - u (t + 1))
      have htri : ‖(x (t + 1) - u (t + 1)) + (x (t + 1) - u t)‖ ≤ 2 * D := by
        calc ‖(x (t + 1) - u (t + 1)) + (x (t + 1) - u t)‖
            ≤ ‖x (t + 1) - u (t + 1)‖ + ‖x (t + 1) - u t‖ := norm_add_le _ _
          _ ≤ D + D := add_le_add
              (hdiam _ (hx_mem (t + 1)) _ (hu_mem (t + 1)))
              (hdiam _ (hx_mem (t + 1)) _ (hu_mem t))
          _ = 2 * D := by ring
      rw [norm_sub_rev (u t) (u (t + 1))] at hcs
      exact hcs.trans (mul_le_mul_of_nonneg_right htri (norm_nonneg _))
    have hsum_sq :
        ∑ t ∈ range (k + 1), (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) ≤
          D ^ 2 + 2 * D * pathLength u (k + 1) := by
      have htel : ∑ t ∈ range (k + 1), (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) =
          (‖x 0 - u 0‖ ^ 2 - ‖x (k + 1) - u k‖ ^ 2) +
            ∑ t ∈ range k, (‖x (t + 1) - u (t + 1)‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) := by
        induction k with
        | zero => simp
        | succ m ih =>
          rw [sum_range_succ, ih, sum_range_succ]
          ring
      rw [htel]
      have h0 : ‖x 0 - u 0‖ ^ 2 ≤ D ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hdiam _ (hx_mem 0) _ (hu_mem 0)) 2
      have hpl : ∑ t ∈ range k, (‖x (t + 1) - u (t + 1)‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) ≤
          2 * D * pathLength u (k + 1) := by
        dsimp only [pathLength]
        simp only [Nat.add_sub_cancel, mul_sum]
        exact sum_le_sum fun t _ ↦ hshift t
      linarith [sq_nonneg ‖x (k + 1) - u k‖]
    calc ∑ t ∈ range (k + 1), (f t (x t) - f t (u t))
        ≤ ∑ t ∈ range (k + 1),
            ((‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2) / (2 * η) + (η / 2) * G ^ 2) :=
          sum_le_sum fun t _ ↦ hper t
      _ = (∑ t ∈ range (k + 1), (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2)) / (2 * η) +
            (η / 2) * G ^ 2 * ((k + 1 : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ (D ^ 2 + 2 * D * pathLength u (k + 1)) / (2 * η) +
            (η / 2) * G ^ 2 * ((k + 1 : ℕ) : ℝ) := by
          linarith [div_le_div_of_nonneg_right hsum_sq (by linarith : (0 : ℝ) ≤ 2 * η)]

/-- **Tuned `O(√(T (1 + P_T)))` OGD dynamic regret bound in Hilbert space** (`[zinkevich2003]`,
`[jadbabaie2015]`): setting `η = √((D² + 2 D P_T) / (G² T))` gives
`∑ t ∈ range T, (f t (x t) - f t (u t)) ≤ G * √(T * (D² + 2 D P_T))`.
This statement differs from `[zinkevich2003]` by giving the exact optimal constant on arbitrary
complete real inner product spaces. -/
@[main_result, cite zinkevich2003 "Theorem 2, O(sqrt(T*(1+P_T))) dynamic regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := projectedGradient)
    (mode := regret) (rate := "G*sqrt(T*(D^2+2*D*P_T))")]
theorem ogd_dynamic_regret_sqrt_le {K : Set H} (hconv : Convex ℝ K)
    {f : ℕ → H → ℝ} {x g u : ℕ → H} {D G : ℝ} (hD : 0 < D) (hG : 0 < G) {T : ℕ} (hT : 0 < T)
    (hx_mem : ∀ t, x t ∈ K) (hu_mem : ∀ t, u t ∈ K)
    (hdiam : ∀ a ∈ K, ∀ b ∈ K, ‖a - b‖ ≤ D)
    (hstep : ∀ t, ∀ w ∈ K,
      ‖(x t - Real.sqrt ((D ^ 2 + 2 * D * pathLength u T) / (G ^ 2 * T)) • g t) - x (t + 1)‖ ≤
        ‖(x t - Real.sqrt ((D ^ 2 + 2 * D * pathLength u T) / (G ^ 2 * T)) • g t) - w‖)
    (hsub : ∀ t, ∀ w ∈ K, f t (x t) - f t w ≤ ⟪g t, x t - w⟫)
    (hgnorm : ∀ t, ‖g t‖ ≤ G) :
    ∑ t ∈ range T, (f t (x t) - f t (u t)) ≤
      G * Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * D * pathLength u T)) := by
  set B : ℝ := D ^ 2 + 2 * D * pathLength u T
  have hB : 0 < B := by have := pathLength_nonneg u T; positivity
  set η : ℝ := Real.sqrt (B / (G ^ 2 * T))
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have h1 := ogd_dynamic_regret_le hconv hη hx_mem hu_mem hdiam hstep hsub hgnorm T
  have hη_sq : η ^ 2 = B / (G ^ 2 * T) := Real.sq_sqrt (by positivity)
  have heq : B / (2 * η) + (η / 2) * G ^ 2 * (T : ℝ) = G * Real.sqrt ((T : ℝ) * B) := by
    have hpos : 0 < B / (2 * η) + (η / 2) * G ^ 2 * (T : ℝ) := by positivity
    have hsq : (B / (2 * η) + (η / 2) * G ^ 2 * (T : ℝ)) ^ 2 =
        (G * Real.sqrt ((T : ℝ) * B)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp [hη.ne']
      have : η ^ 2 * (G ^ 2 * (T : ℝ)) = B := by
        rw [hη_sq]; field_simp [hG.ne', (show (T : ℝ) ≠ 0 by exact_mod_cast hT.ne')]
      nlinarith
    exact (sq_eq_sq₀ hpos.le (by positivity)).mp hsq
  linarith

/-- **`O(1 + P_T)` dynamic tracking regret for strongly convex Lipschitz losses**
(`[jadbabaie2015]`): if iterates satisfy linear tracking contraction
`‖x (t + 1) - u t‖ ≤ ρ * ‖x t - u t‖` with `ρ ∈ [0, 1)` (as produced by gradient descent on
`α`-strongly convex `L_g`-smooth objectives with step `η < 2 / (α + L_g)`), and each `f t` is
`L`-Lipschitz on `K`, then
`∑ t ∈ range T, (f t (x t) - f t (u t)) ≤ (L / (1 - ρ)) * (‖x 0 - u 0‖ + pathLength u T)`.
This statement differs from `[jadbabaie2015]` by deriving the exact `O(1 + P_T)` tracking bound
directly on arbitrary real normed spaces. -/
@[main_result, cite jadbabaie2015 "Section 3, strongly convex dynamic tracking bound"
  (relation := adapted),
  convergence (problem := stronglyMonotone) (algorithm := projectedGradient)
    (mode := regret) (rate := "(L/(1-rho))*(||x_0-u_0|| + P_T)")]
theorem ogd_strongly_convex_dynamic_regret_le {E : Type*} [NormedAddCommGroup E]
    {f : ℕ → E → ℝ} {x u : ℕ → E} {ρ L : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (hL : 0 ≤ L)
    (hcontract : ∀ t, ‖x (t + 1) - u t‖ ≤ ρ * ‖x t - u t‖)
    (hlip : ∀ t, f t (x t) - f t (u t) ≤ L * ‖x t - u t‖) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t (u t)) ≤
      (L / (1 - ρ)) * (‖x 0 - u 0‖ + pathLength u T) := by
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, pathLength, Nat.zero_sub]
    positivity
  | succ k =>
    have hstep : ∀ t : ℕ, ‖x (t + 1) - u (t + 1)‖ ≤ ρ * ‖x t - u t‖ + ‖u (t + 1) - u t‖ :=
      fun t ↦ by
      have htri : ‖x (t + 1) - u (t + 1)‖ ≤ ‖x (t + 1) - u t‖ + ‖u t - u (t + 1)‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (x (t + 1) - u t) (u t - u (t + 1))
      rw [norm_sub_rev (u t) (u (t + 1))] at htri
      linarith [hcontract t]
    have hsum_d : ∑ t ∈ range (k + 1), ‖x t - u t‖ ≤
        (‖x 0 - u 0‖ + pathLength u (k + 1)) / (1 - ρ) := by
      have hsplit : ∑ t ∈ range (k + 1), ‖x t - u t‖ =
          ‖x 0 - u 0‖ + ∑ t ∈ range k, ‖x (t + 1) - u (t + 1)‖ := by
        rw [Finset.sum_range_succ']
        ring
      have hrec : ∑ t ∈ range k, ‖x (t + 1) - u (t + 1)‖ ≤
          ρ * ∑ t ∈ range k, ‖x t - u t‖ + pathLength u (k + 1) := by
        dsimp only [pathLength]
        simp only [Nat.add_sub_cancel, mul_sum, ← sum_add_distrib]
        exact sum_le_sum fun t _ ↦ hstep t
      have hle_tot : ∑ t ∈ range k, ‖x t - u t‖ ≤ ∑ t ∈ range (k + 1), ‖x t - u t‖ := by
        rw [sum_range_succ]; linarith [norm_nonneg (x k - u k)]
      have hmul : (1 - ρ) * ∑ t ∈ range (k + 1), ‖x t - u t‖ ≤
          ‖x 0 - u 0‖ + pathLength u (k + 1) := by nlinarith
      exact (le_div_iff₀ h1ρ).mpr (by linarith)
    calc ∑ t ∈ range (k + 1), (f t (x t) - f t (u t))
        ≤ ∑ t ∈ range (k + 1), L * ‖x t - u t‖ := sum_le_sum fun t _ ↦ hlip t
      _ = L * ∑ t ∈ range (k + 1), ‖x t - u t‖ := by rw [← mul_sum]
      _ ≤ L * ((‖x 0 - u 0‖ + pathLength u (k + 1)) / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left hsum_d hL
      _ = (L / (1 - ρ)) * (‖x 0 - u 0‖ + pathLength u (k + 1)) := by ring

end HilbertDynamic

section BanachDynamicOMD

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Online Mirror Descent dynamic regret bound on arbitrary real normed spaces**
(`[jadbabaie2015]`): reusing `BregmanRegularizerOn` and `ProxOracleOn` directly, if `ψ` is
`c`-strongly convex and its divergence satisfies first-argument Lipschitz regularity
`ψ.divergence u' x - ψ.divergence u x ≤ L_ψ ‖u' - u‖` on `dom`, then
`∑ t ∈ range T, (f t (x t) - f t (u t)) ≤ (D_ψ(u 0, x 0) + L_ψ P_T) / η + (η / (2 c)) G² T`.
This statement differs from `[jadbabaie2015]` by proving the Bregman dynamic regret bound on
arbitrary (possibly infinite-dimensional, non-Hilbert) real normed spaces. -/
@[main_result, cite jadbabaie2015 "Proposition 1, Bregman OMD dynamic regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := mirrorDescent)
    (mode := regret) (rate := "(D_psi(u_0,x_0) + L_psi*P_T)/eta + (eta/(2*c))*G^2*T")]
theorem omd_dynamic_regret_le (P : ProxOracleOn E) (hP : P.FirstOrderOptimal)
    {c L_ψ G η : ℝ} (hc : 0 < c) (hη : 0 < η) (hcoerc : P.regularizer.CoercivePowerOn c 2)
    (hdiv_lip : ∀ u' ∈ P.feasible, ∀ u ∈ P.feasible, ∀ w ∈ P.domain,
      P.regularizer.divergence u' w - P.regularizer.divergence u w ≤ L_ψ * ‖u' - u‖)
    {f : ℕ → E → ℝ} {x u : ℕ → E} {g : ℕ → StrongDual ℝ E}
    (hx_dom : ∀ t, x t ∈ P.domain) (hu_feas : ∀ t, u t ∈ P.feasible)
    (hstep : ∀ t, x (t + 1) = P.prox (x t) (η • g t))
    (hsub : ∀ t, ∀ w ∈ P.feasible, f t (x t) - f t w ≤ g t (x t - w))
    (hgnorm : ∀ t, ‖g t‖ ≤ G) (T : ℕ) :
    ∑ t ∈ range T, (f t (x t) - f t (u t)) ≤
      (P.regularizer.divergence (u 0) (x 0) + L_ψ * pathLength u T) / η +
        (η / (2 * c)) * G ^ 2 * T := by
  cases T with
  | zero =>
    simp only [range_zero, sum_empty, pathLength, Nat.zero_sub, mul_zero, add_zero,
      Nat.cast_zero]
    exact div_nonneg (P.regularizer.divergence_nonneg (hu_feas 0) (hx_dom 0)) hη.le
  | succ k =>
    have hper : ∀ t : ℕ,
        f t (x t) - f t (u t) ≤
          (P.regularizer.divergence (u t) (x t) -
            P.regularizer.divergence (u t) (x (t + 1))) / η +
            (η / (2 * c)) * G ^ 2 := fun t ↦ by
      have hdiv := P.prox_inequality hP (hx_dom t) (hu_feas t) (η • g t)
      rw [← hstep t] at hdiv
      have hdual : η * g t (x t - x (t + 1)) - P.regularizer.divergence (x (t + 1)) (x t) ≤
          η ^ 2 / (2 * c) * G ^ 2 := by
        have h1 := P.regularizer.mul_apply_le_of_coercivePowerOn_two hcoerc hc zero_lt_one
          (P.domain_subset (hx_dom (t + 1))) (hx_dom t) η (-g t)
        have hneg_app : (-g t) (x (t + 1) - x t) = g t (x t - x (t + 1)) := by
          rw [neg_apply, show x (t + 1) - x t = -(x t - x (t + 1)) by abel, map_neg, neg_neg]
        rw [hneg_app, norm_neg, one_mul, mul_one] at h1
        have hg_sq : ‖g t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgnorm t) 2
        have h4_le_2 : η ^ 2 * ‖g t‖ ^ 2 / (4 * c) ≤ η ^ 2 / (2 * c) * G ^ 2 := by
          have hnn : 0 ≤ η ^ 2 * ‖g t‖ ^ 2 := by positivity
          have h := div_le_div_of_nonneg_left hnn (by positivity : (0 : ℝ) < 2 * c)
            (by linarith : 2 * c ≤ 4 * c)
          have hmul := mul_le_mul_of_nonneg_left hg_sq (by positivity : (0 : ℝ) ≤ η ^ 2 / (2 * c))
          calc η ^ 2 * ‖g t‖ ^ 2 / (4 * c) ≤ η ^ 2 * ‖g t‖ ^ 2 / (2 * c) := h
            _ = η ^ 2 / (2 * c) * ‖g t‖ ^ 2 := by ring
            _ ≤ η ^ 2 / (2 * c) * G ^ 2 := hmul
        linarith
      have hdiv' : η * g t (x (t + 1) - u t) ≤
          P.regularizer.divergence (u t) (x t) - P.regularizer.divergence (u t) (x (t + 1)) -
            P.regularizer.divergence (x (t + 1)) (x t) := hdiv
      have hsplit : g t (x t - u t) = g t (x t - x (t + 1)) + g t (x (t + 1) - u t) := by
        rw [← map_add]; congr 1; abel
      have hmain : g t (x t - u t) ≤
          (P.regularizer.divergence (u t) (x t) -
            P.regularizer.divergence (u t) (x (t + 1))) / η +
            (η / (2 * c)) * G ^ 2 := by
        calc g t (x t - u t)
            ≤ (P.regularizer.divergence (u t) (x t) - P.regularizer.divergence (u t) (x (t + 1)) +
                η ^ 2 / (2 * c) * G ^ 2) / η := (le_div_iff₀ hη).mpr (by
              rw [hsplit, add_mul]; linarith)
          _ = (P.regularizer.divergence (u t) (x t) -
                P.regularizer.divergence (u t) (x (t + 1))) / η +
                (η / (2 * c)) * G ^ 2 := by field_simp [hη.ne', hc.ne']
      exact (hsub t (u t) (hu_feas t)).trans hmain
    have htel : ∑ t ∈ range (k + 1),
        (P.regularizer.divergence (u t) (x t) - P.regularizer.divergence (u t) (x (t + 1))) =
        (P.regularizer.divergence (u 0) (x 0) - P.regularizer.divergence (u k) (x (k + 1))) +
          ∑ t ∈ range k,
            (P.regularizer.divergence (u (t + 1)) (x (t + 1)) -
              P.regularizer.divergence (u t) (x (t + 1))) := by
      induction k with
      | zero => simp
      | succ m ih => rw [sum_range_succ, ih, sum_range_succ]; ring
    have hsum_d : ∑ t ∈ range (k + 1),
        (P.regularizer.divergence (u t) (x t) - P.regularizer.divergence (u t) (x (t + 1))) ≤
        P.regularizer.divergence (u 0) (x 0) + L_ψ * pathLength u (k + 1) := by
      rw [htel]
      have hpl : ∑ t ∈ range k,
          (P.regularizer.divergence (u (t + 1)) (x (t + 1)) -
            P.regularizer.divergence (u t) (x (t + 1))) ≤
          L_ψ * pathLength u (k + 1) := by
        dsimp only [pathLength]
        simp only [Nat.add_sub_cancel, mul_sum]
        exact sum_le_sum fun t _ ↦ hdiv_lip _ (hu_feas (t + 1)) _ (hu_feas t) _ (hx_dom (t + 1))
      have hnn : 0 ≤ P.regularizer.divergence (u k) (x (k + 1)) :=
        P.regularizer.divergence_nonneg (hu_feas k) (hx_dom (k + 1))
      linarith
    calc ∑ t ∈ range (k + 1), (f t (x t) - f t (u t))
        ≤ ∑ t ∈ range (k + 1),
            ((P.regularizer.divergence (u t) (x t) -
                P.regularizer.divergence (u t) (x (t + 1))) / η +
              (η / (2 * c)) * G ^ 2) := sum_le_sum fun t _ ↦ hper t
      _ = (∑ t ∈ range (k + 1),
            (P.regularizer.divergence (u t) (x t) -
              P.regularizer.divergence (u t) (x (t + 1)))) / η +
            (η / (2 * c)) * G ^ 2 * ((k + 1 : ℕ) : ℝ) := by
          rw [sum_add_distrib, ← sum_div, sum_const, card_range, nsmul_eq_mul]; ring
      _ ≤ (P.regularizer.divergence (u 0) (x 0) + L_ψ * pathLength u (k + 1)) / η +
            (η / (2 * c)) * G ^ 2 * ((k + 1 : ℕ) : ℝ) := by
          linarith [div_le_div_of_nonneg_right hsum_d hη.le]

end BanachDynamicOMD

end OptimizationDynamics.OnlineLearning
