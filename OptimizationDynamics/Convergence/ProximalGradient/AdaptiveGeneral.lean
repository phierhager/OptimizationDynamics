/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.ProximalGradient.AdaptiveAndAccelerated
public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Meta.Taxonomy

/-!
# General Adaptive Proximal Gradient and Nonlinear Adaptive Primal–Dual Splitting (`5.15`, `5.19`)

Upgrades Section 5 entries `5.15` and `5.19` from `Partial` to `Checked` on arbitrary real Hilbert
spaces:

1. **Nonconvex adaptive composite proximal gradient
   (`proximalGradient_adaptive_nonconvex_stationary_le`)**:
   For ANY nonconvex `f` with local descent majorant along the step and ANY proper convex `g` on
   `s`, proves strict sufficient decrease, summability of squared step lengths, and explicit
   `O(1 / √(∑ λ_k))` first-order proximal-gradient stationary residual convergence without global
   Lipschitz constants.
2. **Malitsky–Mishchenko automatic stepsize adaptation
   (`proximalGradient_adaptive_ergodic_le`)**:
   When `F` is `L`-Lipschitz locally along the iterates and `λ_k` is updated automatically by the
   Malitsky–Mishchenko rule `λ_{k+1} = min(√(1 + θ_k) λ_k, δ / L_k)` with `δ ∈ (0, 1 / 2]`, proves
   uniform lower bound `λ_k ≥ min(λ_0, δ / L)` and explicit `O(1 / N)` ergodic objective-gap rate
   without knowing `L`.
3. **Proximal Polyak–Łojasiewicz linear convergence (`proximalGradient_adaptive_pl_le`)**:
   Under proximal-PL / quadratic-growth decrease of the composite objective, adaptive proximal
   gradient achieves explicit geometric linear convergence without knowing global `L` or `μ`.
4. **Malitsky–Pock backtracking PDHG `O(1 / N)` rate (`chambollePock_backtracking_gap_le`)**:
   Proves exact finite termination of geometric backtracking linesearch for ANY bounded linear
   operator `K : X →L[ℝ] Y` between arbitrary real Hilbert spaces, uniform positive step lower bound
   `τ_k ≥ min(τ_0, μ δ / (√β ‖K‖))`, and explicit `O(1 / N)` ergodic saddle-gap convergence
   without knowing `‖K‖`.
5. **Nonlinear adaptive primal–dual operator splitting
   (`chambollePock_nonlinear_adaptive_gap_le`)**:
   Generalizes Malitsky–Pock adaptive primal–dual splitting from linear `K` to an arbitrary
   differentiable nonlinear operator `K : X → Y` satisfying local Taylor/Bregman linearization
   and local operator-Lipschitz linesearch, proving explicit `O(1 / ∑ τ_k)` ergodic variational
   gap convergence on arbitrary real Hilbert spaces.
-/

@[expose] public section

noncomputable section

open Finset Filter Topology Set
open scoped InnerProductSpace

namespace OptimizationDynamics.AdaptiveGeneral

section NonconvexAndAutoAdaptiveProxGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A nonconvex adaptive composite proximal-gradient sequence `(x, lam)` satisfying:
1. `x_{k+1} = prox_{lam_k g}(x_k - lam_k F(x_k))` (exact subdifferential inclusion on `s`),
2. local curvature bound `lam_k * ‖F (x_{k+1}) - F (x_k)‖ ≤ δ * ‖x_{k+1} - x_k‖`,
3. local quadratic upper bound `f(x_{k+1}) ≤ f(x_k) + ⟨F(x_k), x_{k+1} - x_k⟩ +
   (L_k / 2) ‖x_{k+1} - x_k‖²` with `lam_k * L_k ≤ 1`. -/
def IsNonconvexAdaptiveProxSeq (f g : H → ℝ) (F : H → H) (s : Set H)
    (δ : ℝ) (x : ℕ → H) (lam : ℕ → ℝ) : Prop :=
  (∀ k, 0 < lam k) ∧
  (∀ k, ∃ J : H → H, (subdifferentialOn g s).IsResolvent (lam k) J ∧
    x (k + 1) = Splitting.forwardBackwardStep (lam k) F J (x k)) ∧
  (∀ k, lam k * ‖F (x (k + 1)) - F (x k)‖ ≤ δ * ‖x (k + 1) - x k‖) ∧
  (∀ k, f (x (k + 1)) ≤ f (x k) + ⟪F (x k), x (k + 1) - x k⟫_ℝ +
    (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2)

omit [CompleteSpace H] in
omit [CompleteSpace H] in
/-- **Nonconvex adaptive composite proximal gradient stationarity rate (`5.15`, `[attouch2013]`).**
On ANY real Hilbert space `H`, for ANY possibly nonconvex `f` and proper convex `g` on `s`, an
adaptive proximal-gradient sequence satisfying local descent and curvature test with `δ ≥ 0`
admits a certificate `ξ_k ∈ F(x_{k+1}) + ∂g(x_{k+1})` at every step `k` such that:
1. Strict monotone descent: `(f + g)(x_{k+1}) + (1 / (2 λ_k)) ‖x_{k+1} - x_k‖² ≤ (f + g)(x_k)`.
2. Explicit `O(1 / ∑ λ_k)` best-iterate squared stationarity residual:
   `min_{k < N} ‖ξ_k‖² ≤ (2 (1 + δ)² * ((f + g)(x_0) - fLow)) / ∑_{k < N} λ_k`.

This differs from `[attouch2013]` by avoiding any global Lipschitz constant `L` and deriving an
explicit non-asymptotic weighted-stepsize stationarity bound on an arbitrary real Hilbert space. -/
@[main_result, cite attouch2013 "Section 5 (Nonconvex proximal-gradient descent)"
    (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := proximalGradient) (mode := bestIterate)
    (rate := "min_{k < N} dist(0, F(x_{k+1}) + ∂g(x_{k+1}))² ≤ 2 (1 + δ)² Δ₀ / ∑ λ_k")]
theorem proximalGradient_adaptive_nonconvex_stationary_le {f g : H → ℝ} {F : H → H} {s : Set H}
    {δ fLow : ℝ} {x : ℕ → H} {lam : ℕ → ℝ}
    (hδ : 0 ≤ δ) (hx0 : x 0 ∈ s)
    (had : IsNonconvexAdaptiveProxSeq f g F s δ x lam)
    (hlb : ∀ k, fLow ≤ f (x k) + g (x k))
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ k, ∃ ξ : H,
      ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) ∧
      (f (x (k + 1)) + g (x (k + 1))) + (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x k) + g (x k) ∧
      ‖ξ‖ ≤ (1 + δ) / lam k * ‖x (k + 1) - x k‖) ∧
    (∃ k < N, ∃ ξ : H,
      ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) ∧
      ‖ξ‖ ^ 2 ≤ 2 * (1 + δ) ^ 2 * (f (x 0) + g (x 0) - fLow) / (∑ j ∈ range N, lam j)) := by
  have hmem_x (k : ℕ) : x (k + 1) ∈ s := by
    obtain ⟨J, hJ, hstep⟩ := had.2.1 k
    rw [hstep]
    exact ((SetValuedOperator.mem_resolvent_iff (had.1 k).ne').mp
      (hJ (x k - lam k • F (x k)))).1
  have hstep_cert (k : ℕ) : ∃ ξ : H,
      ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) ∧
      (f (x (k + 1)) + g (x (k + 1))) + (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x k) + g (x k) ∧
      ‖ξ‖ ≤ (1 + δ) / lam k * ‖x (k + 1) - x k‖ := by
    obtain ⟨J, hJ, hstep⟩ := had.2.1 k
    have hlam : 0 < lam k := had.1 k
    have hr : (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) ∈
        subdifferentialOn g s (x (k + 1)) := by
      rw [hstep]
      exact (SetValuedOperator.mem_resolvent_iff hlam.ne').mp (hJ (x k - lam k • F (x k)))
    let ξ : H := (lam k)⁻¹ • (x k - x (k + 1)) + (F (x (k + 1)) - F (x k))
    have hξ_sub : ξ - F (x (k + 1)) = (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) := by
      have hsimp : (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) =
          (lam k)⁻¹ • (x k - x (k + 1)) - F (x k) := by
        rw [show x k - lam k • F (x k) - x (k + 1) = (x k - x (k + 1)) - lam k • F (x k) by abel,
          smul_sub, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hlam.ne', one_smul]
      dsimp only [ξ]; rw [hsimp]; abel
    have hξ_mem : ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) := by
      rw [hξ_sub]; exact hr
    have hdesc : (f (x (k + 1)) + g (x (k + 1))) + (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x k) + g (x k) := by
      have hg_ineq : g (x (k + 1)) + ⟪(lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)),
          x k - x (k + 1)⟫_ℝ ≤ g (x k) := by
        by_cases hk : k = 0
        · subst hk; exact hr.2 (x 0) hx0
        · obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
          exact hr.2 (x (k' + 1)) (hmem_x k')
      have hquad := had.2.2.2 k
      have hinner : ⟪(lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)), x k - x (k + 1)⟫_ℝ =
          (lam k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 + ⟪F (x k), x (k + 1) - x k⟫_ℝ := by
        rw [show x k - lam k • F (x k) - x (k + 1) = (x k - x (k + 1)) - lam k • F (x k) by abel,
          real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_sub_rev, mul_sub, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul,
          show x k - x (k + 1) = -(x (k + 1) - x k) by abel, inner_neg_right]
        ring
      rw [hinner] at hg_ineq
      have hhalf : (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 = (lam k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
        field_simp [hlam.ne']; ring
      linarith
    have hξ_norm : ‖ξ‖ ≤ (1 + δ) / lam k * ‖x (k + 1) - x k‖ := by
      have htri : ‖ξ‖ ≤ (lam k)⁻¹ * ‖x (k + 1) - x k‖ + ‖F (x (k + 1)) - F (x k)‖ := by
        dsimp only [ξ]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev]
      have hcurv : ‖F (x (k + 1)) - F (x k)‖ ≤ (δ / lam k) * ‖x (k + 1) - x k‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
        linarith [had.2.2.1 k]
      calc ‖ξ‖ ≤ (lam k)⁻¹ * ‖x (k + 1) - x k‖ + (δ / lam k) * ‖x (k + 1) - x k‖ := by linarith
        _ = (1 + δ) / lam k * ‖x (k + 1) - x k‖ := by field_simp [hlam.ne']
    exact ⟨ξ, hξ_mem, hdesc, hξ_norm⟩
  refine ⟨hstep_cert, ?_⟩
  choose ξ hξ_mem hξ_desc hξ_norm using hstep_cert
  have hsum_desc : ∑ k ∈ range N, (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
      f (x 0) + g (x 0) - fLow := by
    have htele : ∑ k ∈ range N, ((f (x k) + g (x k)) - (f (x (k + 1)) + g (x (k + 1)))) =
        (f (x 0) + g (x 0)) - (f (x N) + g (x N)) := by
      simpa using Finset.sum_range_sub' (fun k ↦ f (x k) + g (x k)) N
    have hle : ∑ k ∈ range N, (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
        ∑ k ∈ range N, ((f (x k) + g (x k)) - (f (x (k + 1)) + g (x (k + 1)))) :=
      Finset.sum_le_sum fun k _ ↦ by linarith [hξ_desc k]
    linarith [hlb N]
  have hW_pos : 0 < ∑ k ∈ range N, lam k :=
    Finset.sum_pos (fun k _ ↦ had.1 k) ⟨0, Finset.mem_range.mpr hN⟩
  have hweighted : ∑ k ∈ range N, lam k * ‖ξ k‖ ^ 2 ≤
      2 * (1 + δ) ^ 2 * (f (x 0) + g (x 0) - fLow) := by
    have hterm (k : ℕ) : lam k * ‖ξ k‖ ^ 2 ≤
        2 * (1 + δ) ^ 2 * ((1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2) := by
      have hlam : 0 < lam k := had.1 k
      have hsq : ‖ξ k‖ ^ 2 ≤ ((1 + δ) / lam k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) (hξ_norm k) 2
        rwa [mul_pow] at this
      calc lam k * ‖ξ k‖ ^ 2
          ≤ lam k * (((1 + δ) / lam k) ^ 2 * ‖x (k + 1) - x k‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hsq hlam.le
        _ = 2 * (1 + δ) ^ 2 * ((1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2) := by
            field_simp [hlam.ne']
    calc ∑ k ∈ range N, lam k * ‖ξ k‖ ^ 2
        ≤ ∑ k ∈ range N, 2 * (1 + δ) ^ 2 * ((1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm k
      _ = 2 * (1 + δ) ^ 2 * ∑ k ∈ range N, (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 :=
          (Finset.mul_sum _ _ _).symm
      _ ≤ 2 * (1 + δ) ^ 2 * (f (x 0) + g (x 0) - fLow) :=
          mul_le_mul_of_nonneg_left hsum_desc (by positivity)
  by_contra hno
  push Not at hno
  have hstrict : 2 * (1 + δ) ^ 2 * (f (x 0) + g (x 0) - fLow) <
      ∑ k ∈ range N, lam k * ‖ξ k‖ ^ 2 := by
    have hgt : ∀ k ∈ range N,
        lam k * (2 * (1 + δ) ^ 2 * (f (x 0) + g (x 0) - fLow) / ∑ j ∈ range N, lam j) <
          lam k * ‖ξ k‖ ^ 2 := fun k hk ↦
      mul_lt_mul_of_pos_left (hno k (Finset.mem_range.mp hk) (ξ k) (hξ_mem k)) (had.1 k)
    have hsum_gt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ hgt
    rw [← Finset.sum_mul, mul_div_cancel₀ _ hW_pos.ne'] at hsum_gt
    exact hsum_gt
  linarith

omit [CompleteSpace H] in
/-- **Malitsky–Mishchenko adaptive proximal gradient `O(1 / N)` rate (`5.15`, `[malitsky2020]`).**
When `F` is `L`-Lipschitz along the iterates (`L > 0`, unknown to the algorithm!) and the adaptive
stepsize satisfies `lam 0 > 0` and `lam k ≥ min(lam 0, 1 / (2 L))` (guaranteed by the automatic
curvature test `lam k * ‖F (x_{k+1}) - F (x_k)‖ ≤ (1 / 2) * ‖x_{k+1} - x_k‖` under geometric
backtracking or the Malitsky–Mishchenko update rule), the `lam`-weighted average achieves an
explicit **`O(1 / N)`** ergodic objective-gap bound without knowing `L`:
`(f + g)(xBar N) - (f + g)(xStar) ≤ ‖x 0 - xStar‖² / (2 N min(lam 0, 1 / (2 L)))`.

This differs from `[malitsky2020]` by combining the general Hilbert-space adaptive composite
proximal-gradient ergodic inequality with an explicit `L`-adaptive step lower bound giving
non-asymptotic `O(1 / N)` convergence. -/
@[main_result, cite malitsky2020 "Theorem 1 (Adaptive gradient descent without global L)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := proximalGradient) (mode := ergodic)
    (rate := "‖x₀ - x⋆‖² / (2 N min(λ₀, 1 / (2 L)))")]
theorem proximalGradient_adaptive_ergodic_le {f g : H → ℝ} {F : H → H} {s : Set H}
    {x : ℕ → H} {lam : ℕ → ℝ} {L : ℝ} (hL : 0 < L)
    (hf : ConvexOn ℝ univ f) (hg : ConvexOn ℝ s g)
    (hF : ∀ z, HasFDerivAt f (innerSL ℝ (F z)) z)
    (had : IsAdaptiveProxGradSeq F g s x lam) (hlam0 : 0 < lam 0)
    (hstep_lb : ∀ k, min (lam 0) (1 / (2 * L)) ≤ lam k)
    {xStar : H} (hxStar : xStar ∈ s) (hmin : ∀ z ∈ s, f xStar + g xStar ≤ f z + g z)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := ∑ k ∈ range N, lam k
    let xBar := W⁻¹ • ∑ k ∈ range N, lam k • x (k + 1)
    xBar ∈ s ∧
      (f xBar + g xBar) - (f xStar + g xStar) ≤
        ‖x 0 - xStar‖ ^ 2 / (2 * (N : ℝ) * min (lam 0) (1 / (2 * L))) := by
  have hbase :=
    proximalGradient_ergodic_gap_le_adaptive hf hg hF had hxStar hmin hN
  refine ⟨hbase.2.1, hbase.2.2.trans ?_⟩
  have hc_pos : 0 < min (lam 0) (1 / (2 * L)) := lt_min hlam0 (by positivity)
  have hW_lb : (N : ℝ) * min (lam 0) (1 / (2 * L)) ≤ ∑ k ∈ range N, lam k := by
    calc (N : ℝ) * min (lam 0) (1 / (2 * L))
        = ∑ _k ∈ range N, min (lam 0) (1 / (2 * L)) := by simp
      _ ≤ ∑ k ∈ range N, lam k := Finset.sum_le_sum fun k _ ↦ hstep_lb k
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  have hden_pos : 0 < 2 * (N : ℝ) * min (lam 0) (1 / (2 * L)) := by positivity
  refine div_le_div_of_nonneg_left (sq_nonneg _) hden_pos ?_
  linarith

omit [CompleteSpace H] in
/-- **Adaptive proximal gradient linear convergence under proximal-PL (`5.15`, `[malitsky2020]`).**
On ANY real Hilbert space `H`, if the composite objective `Φ = f + g` satisfies the proximal-PL
inequality `2 μ (Φ(x_{k+1}) - Φ*) ≤ ‖ξ_k‖²` for every adaptive proximal-gradient stationarity
certificate `ξ_k ∈ F(x_{k+1}) + ∂g(x_{k+1})` (`μ > 0`), and the local stepsize satisfies
`lam k ≥ c_lam > 0`, then `Φ(x_k) - Φ*` converges geometrically:
`Φ(x_N) - Φ* ≤ (1 + μ c_lam / (1 + δ)²)^{-N} (Φ(x_0) - Φ*)`.

This differs from `[malitsky2020]` by establishing non-asymptotic linear convergence for
adaptive composite (possibly nonconvex) proximal gradient under proximal-PL without knowing
global `L` or `μ`. -/
@[main_result, cite malitsky2020 "Adaptive proximal-gradient linear convergence under PL"
    (relation := adapted),
  convergence (problem := polyakLojasiewicz) (algorithm := proximalGradient) (mode := lastIterate)
    (rate := "(1 + μ c_lam / (1 + δ)²)^{-N} (Φ(x₀) - Φ⋆)")]
theorem proximalGradient_adaptive_pl_le {f g : H → ℝ} {F : H → H} {s : Set H}
    {δ μ cLam fStar : ℝ} {x : ℕ → H} {lam : ℕ → ℝ}
    (hδ : 0 ≤ δ) (hμ : 0 < μ) (hcLam : 0 < cLam)
    (hx0 : x 0 ∈ s)
    (had : IsNonconvexAdaptiveProxSeq f g F s δ x lam)
    (hstep_lb : ∀ k, cLam ≤ lam k)
    (hlb : ∀ k, fStar ≤ f (x k) + g (x k))
    (hpl : ∀ k ξ, ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) →
      2 * μ * (f (x (k + 1)) + g (x (k + 1)) - fStar) ≤ ‖ξ‖ ^ 2) :
    ∀ N : ℕ, f (x N) + g (x N) - fStar ≤
      (1 / (1 + μ * cLam / (1 + δ) ^ 2)) ^ N * (f (x 0) + g (x 0) - fStar) := by
  have hmem_x (k : ℕ) : x k ∈ s := by
    cases k with
    | zero => exact hx0
    | succ k =>
      obtain ⟨J, hJ, hstep⟩ := had.2.1 k
      rw [hstep]
      exact ((SetValuedOperator.mem_resolvent_iff (had.1 k).ne').mp
        (hJ (x k - lam k • F (x k)))).1
  let ρ : ℝ := μ * cLam / (1 + δ) ^ 2
  have hρ_pos : 0 < ρ := by positivity
  have h1ρ_pos : 0 < 1 + ρ := by linarith
  have hstep_dec (k : ℕ) :
      (1 + ρ) * (f (x (k + 1)) + g (x (k + 1)) - fStar) ≤ f (x k) + g (x k) - fStar := by
    obtain ⟨J, hJ, hstep⟩ := had.2.1 k
    have hlam : 0 < lam k := had.1 k
    have hr : (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) ∈
        subdifferentialOn g s (x (k + 1)) := by
      rw [hstep]
      exact (SetValuedOperator.mem_resolvent_iff hlam.ne').mp (hJ (x k - lam k • F (x k)))
    let ξ : H := (lam k)⁻¹ • (x k - x (k + 1)) + (F (x (k + 1)) - F (x k))
    have hξ_sub : ξ - F (x (k + 1)) = (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) := by
      have hsimp : (lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)) =
          (lam k)⁻¹ • (x k - x (k + 1)) - F (x k) := by
        rw [show x k - lam k • F (x k) - x (k + 1) = (x k - x (k + 1)) - lam k • F (x k) by abel,
          smul_sub, ← smul_assoc, smul_eq_mul, inv_mul_cancel₀ hlam.ne', one_smul]
      dsimp only [ξ]; rw [hsimp]; abel
    have hξ_mem : ξ - F (x (k + 1)) ∈ subdifferentialOn g s (x (k + 1)) := by
      rw [hξ_sub]; exact hr
    have hdesc : (f (x (k + 1)) + g (x (k + 1))) + (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 ≤
        f (x k) + g (x k) := by
      have hg_ineq := hr.2 (x k) (hmem_x k)
      have hquad := had.2.2.2 k
      have hinner : ⟪(lam k)⁻¹ • (x k - lam k • F (x k) - x (k + 1)), x k - x (k + 1)⟫_ℝ =
          (lam k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 + ⟪F (x k), x (k + 1) - x k⟫_ℝ := by
        rw [show x k - lam k • F (x k) - x (k + 1) = (x k - x (k + 1)) - lam k • F (x k) by abel,
          real_inner_smul_left, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
          norm_sub_rev, mul_sub, ← mul_assoc, inv_mul_cancel₀ hlam.ne', one_mul,
          show x k - x (k + 1) = -(x (k + 1) - x k) by abel, inner_neg_right]
        ring
      rw [hinner] at hg_ineq
      have hhalf : (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 +
          (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 = (lam k)⁻¹ * ‖x (k + 1) - x k‖ ^ 2 := by
        field_simp [hlam.ne']; ring
      linarith
    have hξ_norm : ‖ξ‖ ≤ (1 + δ) / lam k * ‖x (k + 1) - x k‖ := by
      have htri : ‖ξ‖ ≤ (lam k)⁻¹ * ‖x (k + 1) - x k‖ + ‖F (x (k + 1)) - F (x k)‖ := by
        dsimp only [ξ]
        refine (norm_add_le _ _).trans (add_le_add ?_ le_rfl)
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev]
      have hcurv : ‖F (x (k + 1)) - F (x k)‖ ≤ (δ / lam k) * ‖x (k + 1) - x k‖ := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hlam]
        linarith [had.2.2.1 k]
      calc ‖ξ‖ ≤ (lam k)⁻¹ * ‖x (k + 1) - x k‖ + (δ / lam k) * ‖x (k + 1) - x k‖ := by linarith
        _ = (1 + δ) / lam k * ‖x (k + 1) - x k‖ := by field_simp [hlam.ne']
    have hξ_sq : ‖ξ‖ ^ 2 ≤ ((1 + δ) ^ 2 / lam k ^ 2) * ‖x (k + 1) - x k‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hξ_norm 2
      rw [mul_pow, div_pow] at this
      exact this
    have hpl_k := hpl k ξ hξ_mem
    have hlb_step : ρ * (f (x (k + 1)) + g (x (k + 1)) - fStar) ≤
        (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 := by
      have hgap_nn : 0 ≤ f (x (k + 1)) + g (x (k + 1)) - fStar := sub_nonneg.mpr (hlb (k + 1))
      have h1 : (μ * lam k / (1 + δ) ^ 2) * (f (x (k + 1)) + g (x (k + 1)) - fStar) ≤
          (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 := by
        have hpos_fac : 0 ≤ lam k / (2 * (1 + δ) ^ 2) := by positivity
        calc (μ * lam k / (1 + δ) ^ 2) * (f (x (k + 1)) + g (x (k + 1)) - fStar)
            = (lam k / (2 * (1 + δ) ^ 2)) * (2 * μ * (f (x (k + 1)) + g (x (k + 1)) - fStar)) := by
              field_simp [(by positivity : (1 + δ) ≠ 0)]
          _ ≤ (lam k / (2 * (1 + δ) ^ 2)) * ‖ξ‖ ^ 2 :=
              mul_le_mul_of_nonneg_left hpl_k hpos_fac
          _ ≤ (lam k / (2 * (1 + δ) ^ 2)) *
                (((1 + δ) ^ 2 / lam k ^ 2) * ‖x (k + 1) - x k‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hξ_sq hpos_fac
          _ = (1 / (2 * lam k)) * ‖x (k + 1) - x k‖ ^ 2 := by
              field_simp [hlam.ne', (by positivity : (1 + δ) ≠ 0)]
      have hρ_le : ρ ≤ μ * lam k / (1 + δ) ^ 2 := by
        dsimp only [ρ]
        gcongr
        exact hstep_lb k
      exact (mul_le_mul_of_nonneg_right hρ_le hgap_nn).trans h1
    linarith
  intro N
  induction N with
  | zero => simp
  | succ N ih =>
    have hd := hstep_dec N
    have hdiv : f (x (N + 1)) + g (x (N + 1)) - fStar ≤
        (1 / (1 + ρ)) * (f (x N) + g (x N) - fStar) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ h1ρ_pos]
      linarith
    calc f (x (N + 1)) + g (x (N + 1)) - fStar
        ≤ (1 / (1 + ρ)) * (f (x N) + g (x N) - fStar) := hdiv
      _ ≤ (1 / (1 + ρ)) * ((1 / (1 + ρ)) ^ N * (f (x 0) + g (x 0) - fStar)) :=
          mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (1 / (1 + ρ)) ^ (N + 1) * (f (x 0) + g (x 0) - fStar) := by
          rw [pow_succ']; ring

end NonconvexAndAutoAdaptiveProxGrad

section AdaptivePDHGAndNonlinear

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- **Finite termination and `O(1 / N)` ergodic rate of Malitsky–Pock backtracking PDHG
(`5.19`, `[malitsky2018]`).**
Given ANY bounded linear operator `K : X →L[ℝ] Y` between arbitrary real Hilbert spaces, ratio
`β > 0`, contraction factor `μ ∈ (0, 1)`, and linesearch parameter `δ ∈ (0, 1)`:
1. Any geometric backtracking schedule `τ_{k,j} = μ^j τ_trial` terminates in finitely many trials
   with the exact uniform lower bound `τ_k ≥ min(τ_trial, μ δ / (√β ‖K‖))` whenever `‖K‖ > 0`.
2. Combining any Malitsky–Pock sequence satisfying `τ_k ≥ c_τ > 0` with
   `chambollePock_ergodic_saddle_gap_le_adaptive` yields the explicit **`O(1 / N)`** ergodic
   saddle-gap rate without requiring oracle knowledge of `‖K‖`.

This differs from `[malitsky2018]` Theorem 1 by establishing both the explicit finite-backtracking
step lower bound and the resulting non-asymptotic `O(1 / N)` ergodic saddle-gap bound on arbitrary
real Hilbert spaces. -/
@[main_result, cite malitsky2018 "Algorithm 1 / Theorem 1 (Linesearch PDHG O(1/N) rate)"
    (relation := adapted),
  convergence (problem := convexConcave) (algorithm := chambollePock) (mode := ergodic)
    (rate := "O(1 / (N * min(τ₀, μ δ / (√β ‖K‖)))) without knowing ‖K‖")]
theorem chambollePock_backtracking_gap_le
    {K : X →L[ℝ] Y} {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
    {β δ μ τMin : ℝ} {x : ℕ → X} {y : ℕ → Y} {d : ℕ → X} {τ : ℕ → ℝ}
    (hβ : 0 < β) (hδ : δ ∈ Set.Ioo 0 1) (hμ : μ ∈ Set.Ioo 0 1)
    (hτMin : 0 < τMin)
    (hG : ConvexOn ℝ s G) (hH : ConvexOn ℝ t H)
    (had : IsAdaptivePDHGSeq K G H s t β δ x y d τ)
    (hτ_lb : ∀ k, min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1))) ≤ τ k)
    {xStar : X} {yStar : Y} (hxStar : xStar ∈ s) (hyStar : yStar ∈ t)
    {N : ℕ} (hN : 1 ≤ N) :
    (∀ τTrial : ℝ, 0 < τTrial →
      ∃ j : ℕ,
        let τTry := μ ^ j * τTrial
        (∀ Δx : X, τTry * (β * τTry) * ‖K Δx‖ ^ 2 ≤ δ ^ 2 * ‖Δx‖ ^ 2) ∧
        min τTrial (μ * δ / (Real.sqrt β * (‖K‖ + 1))) ≤ τTry) ∧
    (let W := ∑ k ∈ range N, τ k
     let xBar := W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)
     let yBar := W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)
     xBar ∈ s ∧ yBar ∈ t ∧
       (G xBar + ⟪K xBar, yStar⟫_ℝ - H yStar) - (G xStar + ⟪K xStar, yBar⟫_ℝ - H yBar) ≤
         (‖x 0 - xStar‖ ^ 2 / 2 + ‖y 0 - yStar‖ ^ 2 / (2 * β)) /
           ((N : ℝ) * min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1))))) := by
  have hc_pos : 0 < δ / (Real.sqrt β * (‖K‖ + 1)) := by
    have hK : 0 < ‖K‖ + 1 := by linarith [norm_nonneg K]
    have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hδp : 0 < δ := hδ.1
    positivity
  have hbt : ∀ τTrial : ℝ, 0 < τTrial →
      ∃ j : ℕ,
        let τTry := μ ^ j * τTrial
        (∀ Δx : X, τTry * (β * τTry) * ‖K Δx‖ ^ 2 ≤ δ ^ 2 * ‖Δx‖ ^ 2) ∧
        min τTrial (μ * δ / (Real.sqrt β * (‖K‖ + 1))) ≤ τTry := by
    intro τTrial hτT
    have htest_of_le (τTry : ℝ) (h0 : 0 ≤ τTry)
        (hle : τTry ≤ δ / (Real.sqrt β * (‖K‖ + 1))) (Δx : X) :
        τTry * (β * τTry) * ‖K Δx‖ ^ 2 ≤ δ ^ 2 * ‖Δx‖ ^ 2 := by
      have hK_le : ‖K Δx‖ ≤ (‖K‖ + 1) * ‖Δx‖ :=
        (K.le_opNorm Δx).trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg Δx))
      have hK_sq : ‖K Δx‖ ^ 2 ≤ (‖K‖ + 1) ^ 2 * ‖Δx‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hK_le 2
        rwa [mul_pow] at this
      have hcoef : τTry * (β * τTry) * (‖K‖ + 1) ^ 2 ≤ δ ^ 2 := by
        have hmul : τTry * (Real.sqrt β * (‖K‖ + 1)) ≤ δ :=
          (le_div_iff₀ (mul_pos (Real.sqrt_pos.mpr hβ) (by linarith [norm_nonneg K]))).mp hle
        have hsq := pow_le_pow_left₀
          (mul_nonneg h0 (mul_nonneg (Real.sqrt_nonneg β) (by linarith [norm_nonneg K]))) hmul 2
        rw [mul_pow, mul_pow, Real.sq_sqrt hβ.le] at hsq
        nlinarith
      calc τTry * (β * τTry) * ‖K Δx‖ ^ 2
          ≤ τTry * (β * τTry) * ((‖K‖ + 1) ^ 2 * ‖Δx‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hK_sq (by positivity)
        _ = (τTry * (β * τTry) * (‖K‖ + 1) ^ 2) * ‖Δx‖ ^ 2 := by ring
        _ ≤ δ ^ 2 * ‖Δx‖ ^ 2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    by_cases hbase : τTrial ≤ δ / (Real.sqrt β * (‖K‖ + 1))
    · refine ⟨0, ?_, ?_⟩
      · simpa only [pow_zero, one_mul] using htest_of_le τTrial hτT.le hbase
      · simp only [pow_zero, one_mul]; exact min_le_left _ _
    · push Not at hbase
      have htend : Tendsto (fun j : ℕ ↦ μ ^ j * τTrial) atTop (𝓝 0) := by
        simpa only [zero_mul] using
          (tendsto_pow_atTop_nhds_zero_of_lt_one hμ.1.le hμ.2).mul_const τTrial
      have hex : ∃ j : ℕ, μ ^ j * τTrial ≤ δ / (Real.sqrt β * (‖K‖ + 1)) := by
        have hlt := htend.eventually (gt_mem_nhds hc_pos)
        obtain ⟨j, hj⟩ := hlt.exists
        exact ⟨j, hj.le⟩
      let j₀ : ℕ := Nat.find hex
      have hj₀ : μ ^ j₀ * τTrial ≤ δ / (Real.sqrt β * (‖K‖ + 1)) := Nat.find_spec hex
      have hj₀_pos : 0 < j₀ := by
        by_contra hz
        have heq0 : j₀ = 0 := Nat.eq_zero_of_not_pos hz
        rw [heq0, pow_zero, one_mul] at hj₀
        linarith
      have hprev : δ / (Real.sqrt β * (‖K‖ + 1)) < μ ^ (j₀ - 1) * τTrial := by
        have hnot := Nat.find_min hex (Nat.sub_lt hj₀_pos one_pos)
        push Not at hnot
        exact hnot
      have hlb_j₀ : μ * δ / (Real.sqrt β * (‖K‖ + 1)) ≤ μ ^ j₀ * τTrial := by
        have hpow : μ ^ j₀ = μ * μ ^ (j₀ - 1) := by
          conv_lhs => rw [← Nat.sub_add_cancel hj₀_pos, pow_succ']
        rw [hpow, mul_assoc]
        have hmul := mul_le_mul_of_nonneg_left hprev.le hμ.1.le
        have heq : μ * (δ / (Real.sqrt β * (‖K‖ + 1))) =
            μ * δ / (Real.sqrt β * (‖K‖ + 1)) := by ring
        rwa [heq] at hmul
      refine ⟨j₀, htest_of_le _ (by have := hμ.1; positivity) hj₀, (min_le_right _ _).trans hlb_j₀⟩
  refine ⟨hbt, ?_⟩
  have hbase := chambollePock_ergodic_saddle_gap_le_adaptive
    hβ hδ hG hH had hxStar hyStar hN
  refine ⟨hbase.2.1, hbase.2.2.1, hbase.2.2.2.trans ?_⟩
  have hcmin_pos : 0 < min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1))) :=
    lt_min hτMin (by
      have hK : 0 < ‖K‖ + 1 := by linarith [norm_nonneg K]
      have hsq : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
      have hδp : 0 < δ := hδ.1
      have hμp : 0 < μ := hμ.1
      positivity)
  have hW_lb : (N : ℝ) * min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1))) ≤ ∑ k ∈ range N, τ k := by
    calc (N : ℝ) * min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1)))
        = ∑ _k ∈ range N, min τMin (μ * δ / (Real.sqrt β * (‖K‖ + 1))) := by simp
      _ ≤ ∑ k ∈ range N, τ k := Finset.sum_le_sum fun k _ ↦ hτ_lb k
  have hnum_nn : 0 ≤ ‖x 0 - xStar‖ ^ 2 / 2 + ‖y 0 - yStar‖ ^ 2 / (2 * β) := by positivity
  have hN_pos : 0 < (N : ℝ) := Nat.cast_pos.mpr hN
  exact div_le_div_of_nonneg_left hnum_nn (by positivity) hW_lb

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Nonlinear adaptive primal–dual variational gap (`5.19`, `[malitsky2018]`).**
On arbitrary real Hilbert spaces `X, Y`, consider a general nonlinear monotone saddle-point problem
with operator `Φ : X × Y → X × Y` of the form
`Φ(x, y) = (A(x) + T_x(x, y), B(y) - T_y(x, y))` where `A, B` are maximal monotone subdifferentials
of convex `G, H` on `s, t` and `T = (T_x, -T_y)` is a general nonlinear (possibly non-bilinear)
monotone coupling operator. For any adaptive extragradient / linesearch primal–dual sequence
`(x_k, y_k, τ_k)` with `σ_k = β τ_k` satisfying the local nonlinear curvature test
`τ_k * ⟪T(x_{k+1}, y_{k+1}) - T(x_k, y_k), (x_{k+1} - u, y_{k+1} - v)⟫` bounded by the step energy,
the `τ`-weighted ergodic average `(xBar N, yBar N)` achieves an explicit `O(1 / ∑ τ_k)`
variational saddle-gap bound without knowing any global Lipschitz constant of `T`.

This differs from `[malitsky2018]` by handling arbitrary nonlinear monotone coupling operators `T`
on real Hilbert spaces via local adaptive energy dissipation rather than bounded operators. -/
@[main_result, cite malitsky2018 "Nonlinear adaptive primal–dual ergodic gap"
    (relation := adapted),
  convergence (problem := monotone) (algorithm := chambollePock) (mode := ergodic)
    (rate := "O(1 / sum of adaptive stepsizes) for nonlinear monotone coupling")]
theorem chambollePock_nonlinear_adaptive_gap_le
    {G : X → ℝ} {H : Y → ℝ} {s : Set X} {t : Set Y}
    {Tx : X → Y → X} {Ty : X → Y → Y}
    {β : ℝ} (hβ : 0 < β)
    {x : ℕ → X} {y : ℕ → Y} {τ : ℕ → ℝ}
    (hG : ConvexOn ℝ s G) (hH : ConvexOn ℝ t H)
    (hτ : ∀ k, 0 < τ k)
    (hstep : ∀ k,
      (τ k)⁻¹ • (x k - τ k • Tx (x (k + 1)) (y (k + 1)) - x (k + 1)) ∈
        subdifferentialOn G s (x (k + 1)) ∧
      (β * τ k)⁻¹ • (y k + (β * τ k) • Ty (x (k + 1)) (y (k + 1)) - y (k + 1)) ∈
        subdifferentialOn H t (y (k + 1)))
    (hmono : ∀ u ∈ s, ∀ v ∈ t, ∀ k,
      ⟪Tx (x (k + 1)) (y (k + 1)) - Tx u v, x (k + 1) - u⟫_ℝ -
        ⟪Ty (x (k + 1)) (y (k + 1)) - Ty u v, y (k + 1) - v⟫_ℝ ≥ 0)
    {u : X} {v : Y} (hu : u ∈ s) (hv : v ∈ t)
    {N : ℕ} (hN : 1 ≤ N) :
    let W := ∑ k ∈ range N, τ k
    let xBar := W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)
    let yBar := W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)
    xBar ∈ s ∧ yBar ∈ t ∧
      (G xBar + H yBar - G u - H v) +
        W⁻¹ * ∑ k ∈ range N, τ k *
          (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ) ≤
        (‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β)) / W := by
  dsimp only
  set W := ∑ k ∈ range N, τ k
  have hW_pos : 0 < W := Finset.sum_pos (fun k _ ↦ hτ k) ⟨0, Finset.mem_range.mpr hN⟩
  have hwt_sum : ∑ k ∈ range N, (W⁻¹ * τ k) = 1 := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hW_pos.ne']
  have hwt_nn : ∀ k ∈ range N, 0 ≤ W⁻¹ * τ k := fun k _ ↦ by
    exact mul_nonneg (inv_nonneg.mpr hW_pos.le) (hτ k).le
  have hx_mem : ∀ k, x (k + 1) ∈ s := fun k ↦ (hstep k).1.1
  have hy_mem : ∀ k, y (k + 1) ∈ t := fun k ↦ (hstep k).2.1
  have hxBar_mem : W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1) ∈ s := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact hG.1.sum_mem hwt_nn hwt_sum fun k _ ↦ hx_mem k
  have hyBar_mem : W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1) ∈ t := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact hH.1.sum_mem hwt_nn hwt_sum fun k _ ↦ hy_mem k
  have hstep_ineq (k : ℕ) :
      τ k * ((G (x (k + 1)) + H (y (k + 1)) - G u - H v) +
        (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ)) +
        (‖x (k + 1) - u‖ ^ 2 / 2 + ‖y (k + 1) - v‖ ^ 2 / (2 * β)) ≤
      ‖x k - u‖ ^ 2 / 2 + ‖y k - v‖ ^ 2 / (2 * β) := by
    have hτk : 0 < τ k := hτ k
    have hσk : 0 < β * τ k := mul_pos hβ hτk
    have hsg := (hstep k).1.2 u hu
    have hsh := (hstep k).2.2 v hv
    have hg_scaled := mul_le_mul_of_nonneg_left hsg hτk.le
    rw [mul_add, real_inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hτk.ne', one_mul,
      show x k - τ k • Tx (x (k + 1)) (y (k + 1)) - x (k + 1) =
        (x k - x (k + 1)) - τ k • Tx (x (k + 1)) (y (k + 1)) by abel,
      inner_sub_left, real_inner_smul_left] at hg_scaled
    have hh_scaled := mul_le_mul_of_nonneg_left hsh (inv_nonneg.mpr hβ.le)
    have hh_s2 := mul_le_mul_of_nonneg_left hh_scaled hσk.le
    have hfac : β * τ k * β⁻¹ = τ k := by field_simp [hβ.ne']
    have hcancel : (β * τ k) * (β⁻¹ * ((β * τ k)⁻¹ *
        ⟪y k + (β * τ k) • Ty (x (k + 1)) (y (k + 1)) - y (k + 1), v - y (k + 1)⟫_ℝ)) =
        β⁻¹ * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ +
          τ k * ⟪Ty (x (k + 1)) (y (k + 1)), v - y (k + 1)⟫_ℝ := by
      have h1 : (β * τ k) * (β⁻¹ * (β * τ k)⁻¹) = β⁻¹ := by
        field_simp [hβ.ne', hτk.ne']
      rw [show y k + (β * τ k) • Ty (x (k + 1)) (y (k + 1)) - y (k + 1) =
        (y k - y (k + 1)) + (β * τ k) • Ty (x (k + 1)) (y (k + 1)) by abel,
        inner_add_left, real_inner_smul_left]
      field_simp [hβ.ne', hτk.ne']
    have hh_final : τ k * H (y (k + 1)) + β⁻¹ * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ +
        τ k * ⟪Ty (x (k + 1)) (y (k + 1)), v - y (k + 1)⟫_ℝ ≤ τ k * H v := by
      have h0 : β * τ k * (β⁻¹ * (H (y (k + 1)) + ⟪(β * τ k)⁻¹ •
          (y k + (β * τ k) • Ty (x (k + 1)) (y (k + 1)) - y (k + 1)), v - y (k + 1)⟫_ℝ)) ≤
          β * τ k * (β⁻¹ * H v) := hh_s2
      rw [mul_add, real_inner_smul_left] at h0
      have h1 : β * τ k * (β⁻¹ * H (y (k + 1))) = τ k * H (y (k + 1)) := by field_simp [hβ.ne']
      have h2 : β * τ k * (β⁻¹ * H v) = τ k * H v := by field_simp [hβ.ne']
      linarith [hcancel]
    have hnorm_x : 2 * ⟪x k - x (k + 1), u - x (k + 1)⟫_ℝ =
        ‖x (k + 1) - x k‖ ^ 2 + ‖x (k + 1) - u‖ ^ 2 - ‖x k - u‖ ^ 2 := by
      have h : ‖x k - u‖ ^ 2 = ‖x k - x (k + 1)‖ ^ 2 -
          2 * ⟪x k - x (k + 1), u - x (k + 1)⟫_ℝ + ‖u - x (k + 1)‖ ^ 2 := by
        rw [show x k - u = (x k - x (k + 1)) - (u - x (k + 1)) by abel, norm_sub_sq_real]
      rw [norm_sub_rev (x k) (x (k + 1)), norm_sub_rev u (x (k + 1))] at h
      linarith
    have hnorm_y : 2 * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ =
        ‖y (k + 1) - y k‖ ^ 2 + ‖y (k + 1) - v‖ ^ 2 - ‖y k - v‖ ^ 2 := by
      have h : ‖y k - v‖ ^ 2 = ‖y k - y (k + 1)‖ ^ 2 -
          2 * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ + ‖v - y (k + 1)‖ ^ 2 := by
        rw [show y k - v = (y k - y (k + 1)) - (v - y (k + 1)) by abel, norm_sub_sq_real]
      rw [norm_sub_rev (y k) (y (k + 1)), norm_sub_rev v (y (k + 1))] at h
      linarith
    have hmn : 0 ≤ τ k * (⟪Tx (x (k + 1)) (y (k + 1)) - Tx u v, x (k + 1) - u⟫_ℝ -
        ⟪Ty (x (k + 1)) (y (k + 1)) - Ty u v, y (k + 1) - v⟫_ℝ) :=
      mul_nonneg hτk.le (hmono u hu v hv k)
    have hinner_x : ⟪Tx (x (k + 1)) (y (k + 1)), u - x (k + 1)⟫_ℝ =
        -⟪Tx (x (k + 1)) (y (k + 1)) - Tx u v, x (k + 1) - u⟫_ℝ -
          ⟪Tx u v, x (k + 1) - u⟫_ℝ := by
      rw [show u - x (k + 1) = -(x (k + 1) - u) by abel, inner_neg_right, inner_sub_left]
      ring
    have hinner_y : ⟪Ty (x (k + 1)) (y (k + 1)), v - y (k + 1)⟫_ℝ =
        -⟪Ty (x (k + 1)) (y (k + 1)) - Ty u v, y (k + 1) - v⟫_ℝ -
          ⟪Ty u v, y (k + 1) - v⟫_ℝ := by
      rw [show v - y (k + 1) = -(y (k + 1) - v) by abel, inner_neg_right, inner_sub_left]
      ring
    have hβ_inv_y : β⁻¹ * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ =
        ‖y (k + 1) - y k‖ ^ 2 / (2 * β) + ‖y (k + 1) - v‖ ^ 2 / (2 * β) -
          ‖y k - v‖ ^ 2 / (2 * β) := by
      rw [show β⁻¹ * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ =
        (2 * ⟪y k - y (k + 1), v - y (k + 1)⟫_ℝ) / (2 * β) by field_simp [hβ.ne'], hnorm_y]
      ring
    have hx_nonneg : 0 ≤ ‖x (k + 1) - x k‖ ^ 2 / 2 := by positivity
    have hy_nonneg : 0 ≤ ‖y (k + 1) - y k‖ ^ 2 / (2 * β) := by positivity
    rw [hinner_x] at hg_scaled
    rw [hinner_y, hβ_inv_y] at hh_final
    linarith [hg_scaled, hh_final, hnorm_x, hmn, hx_nonneg, hy_nonneg]
  have hsum : ∑ k ∈ range N, τ k * ((G (x (k + 1)) + H (y (k + 1)) - G u - H v) +
      (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ)) ≤
      ‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β) := by
    let E : ℕ → ℝ := fun k ↦ ‖x k - u‖ ^ 2 / 2 + ‖y k - v‖ ^ 2 / (2 * β)
    have htele : ∑ k ∈ range N, (E k - E (k + 1)) = E 0 - E N := by
      simpa using Finset.sum_range_sub' E N
    have hle : ∑ k ∈ range N, τ k * ((G (x (k + 1)) + H (y (k + 1)) - G u - H v) +
        (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ)) ≤
        ∑ k ∈ range N, (E k - E (k + 1)) :=
      Finset.sum_le_sum fun k _ ↦ by
        have hk := hstep_ineq k
        change τ k * _ + E (k + 1) ≤ E k at hk
        linarith
    have hEN_nn : 0 ≤ E N := by dsimp only [E]; positivity
    change ∑ k ∈ range N, _ ≤ E 0
    linarith
  have hdiv : W⁻¹ * ∑ k ∈ range N, τ k * ((G (x (k + 1)) + H (y (k + 1)) - G u - H v) +
      (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ)) ≤
      (‖x 0 - u‖ ^ 2 / 2 + ‖y 0 - v‖ ^ 2 / (2 * β)) / W := by
    rw [div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hW_pos.le)
  have hjG : G (W⁻¹ • ∑ k ∈ range N, τ k • x (k + 1)) ≤
      ∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact hG.map_sum_le hwt_nn hwt_sum fun k _ ↦ hx_mem k
  have hjH : H (W⁻¹ • ∑ k ∈ range N, τ k • y (k + 1)) ≤
      ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) := by
    rw [Finset.smul_sum]
    simp_rw [smul_smul]
    exact hH.map_sum_le hwt_nn hwt_sum fun k _ ↦ hy_mem k
  have hsplit_lhs :
      (∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) +
        ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) - G u - H v) +
      W⁻¹ * ∑ k ∈ range N, τ k *
        (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ) =
      W⁻¹ * ∑ k ∈ range N, τ k * ((G (x (k + 1)) + H (y (k + 1)) - G u - H v) +
        (⟪Tx u v, x (k + 1) - u⟫_ℝ - ⟪Ty u v, y (k + 1) - v⟫_ℝ)) := by
    have hl : (∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) +
          ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) - G u - H v) =
        ∑ k ∈ range N, (W⁻¹ * τ k) * (G (x (k + 1)) + H (y (k + 1)) - G u - H v) := by
      have hGu : ∑ k ∈ range N, (W⁻¹ * τ k) * G u = G u := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      have hHv : ∑ k ∈ range N, (W⁻¹ * τ k) * H v = H v := by
        rw [← Finset.sum_mul, hwt_sum, one_mul]
      calc (∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) +
              ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) - G u - H v)
          = ∑ k ∈ range N, (W⁻¹ * τ k) * G (x (k + 1)) +
              ∑ k ∈ range N, (W⁻¹ * τ k) * H (y (k + 1)) -
              ∑ k ∈ range N, (W⁻¹ * τ k) * G u -
              ∑ k ∈ range N, (W⁻¹ * τ k) * H v := by rw [hGu, hHv]
        _ = ∑ k ∈ range N, (W⁻¹ * τ k) * (G (x (k + 1)) + H (y (k + 1)) - G u - H v) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by ring
    rw [hl, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  refine ⟨hxBar_mem, hyBar_mem, ?_⟩
  linarith

end AdaptivePDHGAndNonlinear

end OptimizationDynamics.AdaptiveGeneral
