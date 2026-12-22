/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import OptimizationDynamics.Prox.Convex
public import OptimizationDynamics.Prox.Projection
public import OptimizationDynamics.Foundations.Analysis.Calculus.Clarke
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeCalculus
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Nonsmooth Subgradient Methods: Polyak, Diminishing, Stochastic, and Goldstein (`6.13`)

Extends `WeaklyConvexAndMoreau` and `DavisDrusvyatskiyStochastic` to close Section `6.13`
(`[polyak1964]`, `[zhang2020]`) on arbitrary real Hilbert spaces `H`:

1. **Convex projected subgradient with Polyak stepsize**:
   - `polyak_subgradient_rate`: derives the Fejér monotonicity and `O(1/√N)` best-iterate gap bound
     `∃ k < N, f (x k) - f xStar ≤ M * ‖x 0 - xStar‖ / √N` directly from the projected Polyak
     iteration `x (k + 1) = P (x k - α k • g k)` with `g k ∈ subdifferentialOn f s (x k)` and
     `‖g k‖ ≤ M`.
   - `polyak_subgradient_sharp_linear`: derives linear convergence
     `‖x k - xStar‖² ≤ (1 - μ² / M²) ^ k * ‖x 0 - xStar‖²` from the same projected Polyak iteration
     under sharp growth `μ * ‖x k - xStar‖ ≤ f (x k) - f xStar`.
2. **Convex projected subgradient with diminishing stepsize**:
   - `diminishing_subgradient_rate`: derives the exact `O((‖x 0 - xStar‖² + M² ∑ α_k²) / ∑ α_k)`
     best-iterate bound from the projected subgradient iteration `x (k + 1) = P (x k - α k • g k)`.
   - `diminishing_subgradient_ergodic_rate`: derives the weighted ergodic objective gap bound for
     `x̄ = ∑ (α_k / S) • x k`.
3. **Stochastic convex projected subgradient**:
   - `stoch_convex_subgradient_rate`: derives the expected weighted ergodic gap bound via the
     Bochner-integral one-step inequality for `x (k + 1) ω = Π (x k ω - α k • g k ω)` under an
     unbiased stochastic subgradient oracle and second-moment bound `∫ ‖g k ω‖² ∂P ≤ G²`.
4. **Goldstein `(δ, ε)`-stationarity for nonsmooth nonconvex locally Lipschitz functions**
   (`[zhang2020]`):
   - `IsGoldsteinStationary f δ ε x`: `∃ ξ ∈ closure (convexHull ℝ (⋃ y ∈ closedBall x δ, ∂_C f y))`
     with `‖ξ‖ ≤ ε`.
   - `goldstein_limit_clarke_stationary`: on ANY real normed space `E` (zero finite-dimensionality
     or weak-star compactness!), if `x_n → x`, `δ_n → 0`, `ε_n → 0`, and
     `IsGoldsteinStationary f (δ_n) (ε_n) (x_n)`, then `0 ∈ clarkeSubdiff f x`.
   - `zhang_goldstein_inner_loop_step`: inner-loop minimum-norm update via **Lebourg's mean value
     theorem** (`exists_mem_openSegment_clarkeSubdiff_eq`) either finds a `(δ, ε)`-Goldstein
     stationary point, finds a unit-scaled descent step `f(x - (δ / ‖g‖) g) ≤ f x - (δ / 4) ‖g‖`,
     or shrinks `‖g‖²` according to `‖g'‖² ≤ ‖g‖² * (1 - 9 * ‖g‖² / (64 * L²))`.
   - `zhang_goldstein_outer_complexity`: iterates `zhang_goldstein_inner_loop_step` on any globally
     `L`-Lipschitz function `f : H → ℝ` bounded below by `lb` on an arbitrary complete real Hilbert
     space `H`, proving termination at a `(δ, ε)`-Goldstein stationary point in at most
     `K ≤ 4 * (f x0 - lb) / (δ * ε)` outer steps and at most
     `m ≤ (K + 1) * (64 * L² / (9 * ε²))` total inner-loop contractions.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open OptimizationDynamics.Prox OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section PolyakAndDiminishing

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- One-step squared-distance inequality for projected subgradient descent on `s`. -/
private lemma proj_subgrad_one_step {f : H → ℝ} {s : Set H} {P : H → H}
    {x x1 g xStar : H} {α : ℝ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hg : g ∈ subdifferentialOn f s x) (hα : 0 ≤ α)
    (hx1 : x1 = P (x - α • g)) :
    ‖x1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * α * (f x - f xStar) + α ^ 2 * ‖g‖ ^ 2 := by
  have h1 : ‖x1 - xStar‖ ≤ ‖(x - xStar) - α • g‖ := by
    have hproj := hP.norm_sub_le (x - α • g) xStar
    rw [← hx1, hP.apply_of_mem hxStar, show (x - α • g) - xStar = (x - xStar) - α • g by abel]
      at hproj
    exact hproj
  have hsq : ‖x1 - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * (α * ⟪x - xStar, g⟫_ℝ) + α ^ 2 * ‖g‖ ^ 2 := by
    calc ‖x1 - xStar‖ ^ 2 ≤ ‖(x - xStar) - α • g‖ ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖x - xStar‖ ^ 2 - 2 * (α * ⟪x - xStar, g⟫_ℝ) + α ^ 2 * ‖g‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow]
  have hsup := hg.2 xStar hxStar
  rw [← neg_sub x xStar, inner_neg_right, real_inner_comm (x - xStar) g] at hsup
  have hlin : f x - f xStar ≤ ⟪x - xStar, g⟫_ℝ := by linarith
  linarith [mul_le_mul_of_nonneg_left hlin (show 0 ≤ 2 * α by positivity)]

/-- One-step Polyak contraction for projected subgradient descent with exact Polyak stepsize. -/
private lemma proj_polyak_one_step {f : H → ℝ} {s : Set H} {P : H → H}
    {x x1 g xStar : H} {α M : ℝ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hg : g ∈ subdifferentialOn f s x) (hopt : f xStar ≤ f x)
    (_hM : 0 < M) (hg_bd : ‖g‖ ≤ M)
    (hα_zero : g = 0 → α = 0)
    (hα_polyak : g ≠ 0 → α = (f x - f xStar) / ‖g‖ ^ 2)
    (hx1 : x1 = P (x - α • g)) :
    ‖x1 - xStar‖ ^ 2 ≤ ‖x - xStar‖ ^ 2 - (f x - f xStar) ^ 2 / M ^ 2 := by
  by_cases hg0 : g = 0
  · have hα0 : α = 0 := hα_zero hg0
    subst hg0 hα0
    have hsup : f x ≤ f xStar := by simpa using hg.2 xStar hxStar
    have hgap0 : f x - f xStar = 0 := by linarith
    rw [hx1, zero_smul, sub_zero, hP.apply_of_mem hg.1, hgap0]
    norm_num
  · have hgn_pos : 0 < ‖g‖ := norm_pos_iff.mpr hg0
    have hα_eq : α = (f x - f xStar) / ‖g‖ ^ 2 := hα_polyak hg0
    have hα_nn : 0 ≤ α := hα_eq ▸ div_nonneg (sub_nonneg.mpr hopt) (sq_nonneg _)
    have hbase := proj_subgrad_one_step hP hxStar hg hα_nn hx1
    have hsimp : -2 * α * (f x - f xStar) + α ^ 2 * ‖g‖ ^ 2 =
        -((f x - f xStar) ^ 2 / ‖g‖ ^ 2) := by
      rw [hα_eq]; field_simp [hgn_pos.ne']; ring
    have hdiv : (f x - f xStar) ^ 2 / M ^ 2 ≤ (f x - f xStar) ^ 2 / ‖g‖ ^ 2 :=
      div_le_div_of_nonneg_left (sq_nonneg _) (sq_pos_of_pos hgn_pos)
        (pow_le_pow_left₀ hgn_pos.le hg_bd 2)
    linarith

/-- **Polyak-stepsize convex projected subgradient `O(1/√N)` rate** `[polyak1964]`:
on an arbitrary real Hilbert space `H`, for the projected Polyak-stepsize subgradient iteration
`x (k + 1) = P (x k - α k • g k)` on `s` with `g k ∈ subdifferentialOn f s (x k)`, `‖g k‖ ≤ M`,
`xStar ∈ s`, `f xStar ≤ f (x k)`, and `α k = (f (x k) - f xStar) / ‖g k‖²` (or `0` if `g k = 0`):
1. Fejér monotonicity `‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖`, and
2. `∃ k < N, f (x k) - f xStar ≤ M * ‖x 0 - xStar‖ / √N` for every `N > 0`.
This statement differs from `[polyak1964]` by stating the exact finite-horizon Hilbert-space
sublinear rate directly for the projected Polyak-stepsize iteration. -/
@[main_result, cite polyak1964 "Section 1, Polyak stepsize subgradient rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := bestIterate) (rate := "O(1/sqrt(N)) Polyak subgradient gap")]
theorem polyak_subgradient_rate {f : H → ℝ} {s : Set H} {P : H → H}
    {x g : ℕ → H} {α : ℕ → ℝ} {xStar : H} {M : ℝ} {N : ℕ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hN : 0 < N) (hM : 0 < M)
    (hg : ∀ k < N, g k ∈ subdifferentialOn f s (x k))
    (hopt : ∀ k < N, f xStar ≤ f (x k))
    (hg_bd : ∀ k < N, ‖g k‖ ≤ M)
    (hα_zero : ∀ k < N, g k = 0 → α k = 0)
    (hα_polyak : ∀ k < N, g k ≠ 0 → α k = (f (x k) - f xStar) / ‖g k‖ ^ 2)
    (hstep : ∀ k < N, x (k + 1) = P (x k - α k • g k)) :
    (∀ k < N, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖) ∧
      ∃ k < N, f (x k) - f xStar ≤ M * ‖x 0 - xStar‖ / Real.sqrt (N : ℝ) := by
  have hcontr : ∀ k < N,
      ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - (f (x k) - f xStar) ^ 2 / M ^ 2 :=
    fun k hk ↦ proj_polyak_one_step hP hxStar (hg k hk) (hopt k hk) hM (hg_bd k hk)
      (hα_zero k hk) (hα_polyak k hk) (hstep k hk)
  have hfejer : ∀ k < N, ‖x (k + 1) - xStar‖ ≤ ‖x k - xStar‖ := fun k hk ↦ by
    have h1 := hcontr k hk
    have hnn : 0 ≤ (f (x k) - f xStar) ^ 2 / M ^ 2 := by positivity
    exact le_of_sq_le_sq (by linarith) (norm_nonneg _)
  have hteles : ∀ m : ℕ,
      ∑ k ∈ range m, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
        ‖x 0 - xStar‖ ^ 2 - ‖x m - xStar‖ ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : ∑ k ∈ range N, (f (x k) - f xStar) ^ 2 ≤ M ^ 2 * ‖x 0 - xStar‖ ^ 2 := by
    have h1 : ∑ k ∈ range N, (f (x k) - f xStar) ^ 2 / M ^ 2 ≤ ‖x 0 - xStar‖ ^ 2 := by
      calc ∑ k ∈ range N, (f (x k) - f xStar) ^ 2 / M ^ 2
          ≤ ∑ k ∈ range N, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) :=
            Finset.sum_le_sum fun k hk ↦ by linarith [hcontr k (Finset.mem_range.mp hk)]
        _ = ‖x 0 - xStar‖ ^ 2 - ‖x N - xStar‖ ^ 2 := hteles N
        _ ≤ ‖x 0 - xStar‖ ^ 2 := by linarith [sq_nonneg ‖x N - xStar‖]
    rw [← Finset.sum_div, div_le_iff₀ (sq_pos_of_pos hM)] at h1
    linarith
  refine ⟨hfejer, ?_⟩
  by_contra hno
  push Not at hno
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hgt : ∀ k ∈ range N,
      M ^ 2 * ‖x 0 - xStar‖ ^ 2 / (N : ℝ) < (f (x k) - f xStar) ^ 2 := by
    intro k hk
    have h1 := hno k (Finset.mem_range.mp hk)
    have hsq := pow_lt_pow_left₀ h1 (by positivity) two_ne_zero
    rw [div_pow, mul_pow, Real.sq_sqrt hN_pos.le] at hsq
    exact hsq
  have hsg := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ hgt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hN_pos.ne'] at hsg
  linarith

/-- **Polyak-stepsize linear convergence under sharp growth** `[polyak1964]`:
for the projected Polyak-stepsize subgradient iteration on `s ⊆ H`, if
`μ * ‖x k - xStar‖ ≤ f (x k) - f xStar` (`0 ≤ μ ≤ M`) and `‖g k‖ ≤ M`, then for every `k ≤ N`,
`‖x k - xStar‖² ≤ (1 - μ² / M²) ^ k * ‖x 0 - xStar‖²`.
This statement differs from `[polyak1964]` by stating the exact finite-horizon geometric
distance decay directly for the projected Polyak-stepsize iteration. -/
@[main_result, cite polyak1964 "Theorem 1, Polyak linear rate under sharp growth"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := lastIterate) (rate := "Linear convergence of Polyak subgradient")]
theorem polyak_subgradient_sharp_linear {f : H → ℝ} {s : Set H} {P : H → H}
    {x g : ℕ → H} {α : ℕ → ℝ} {xStar : H} {μ M : ℝ} {N : ℕ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hμ : 0 ≤ μ) (hM : 0 < M) (hμM : μ ≤ M)
    (hg : ∀ k < N, g k ∈ subdifferentialOn f s (x k))
    (hg_bd : ∀ k < N, ‖g k‖ ≤ M)
    (hsharp : ∀ k < N, μ * ‖x k - xStar‖ ≤ f (x k) - f xStar)
    (hα_zero : ∀ k < N, g k = 0 → α k = 0)
    (hα_polyak : ∀ k < N, g k ≠ 0 → α k = (f (x k) - f xStar) / ‖g k‖ ^ 2)
    (hstep : ∀ k < N, x (k + 1) = P (x k - α k • g k)) :
    ∀ k ≤ N, ‖x k - xStar‖ ^ 2 ≤ (1 - μ ^ 2 / M ^ 2) ^ k * ‖x 0 - xStar‖ ^ 2 := by
  have hcontr : ∀ k < N,
      ‖x (k + 1) - xStar‖ ^ 2 ≤ ‖x k - xStar‖ ^ 2 - (f (x k) - f xStar) ^ 2 / M ^ 2 :=
    fun k hk ↦ proj_polyak_one_step hP hxStar (hg k hk)
      (by linarith [hsharp k hk, mul_nonneg hμ (norm_nonneg (x k - xStar))])
      hM (hg_bd k hk) (hα_zero k hk) (hα_polyak k hk) (hstep k hk)
  have hfac_nn : 0 ≤ 1 - μ ^ 2 / M ^ 2 := by
    have hsq : μ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ hμ hμM 2
    rw [sub_nonneg, div_le_one (sq_pos_of_pos hM)]; exact hsq
  intro k; induction k with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hm_lt : m < N := Nat.lt_of_succ_le hm
    have ihm := ih (Nat.le_of_succ_le hm)
    have hsq : μ ^ 2 * ‖x m - xStar‖ ^ 2 ≤ (f (x m) - f xStar) ^ 2 := by
      have := pow_le_pow_left₀ (mul_nonneg hμ (norm_nonneg _)) (hsharp m hm_lt) 2
      linarith [show (μ * ‖x m - xStar‖) ^ 2 = μ ^ 2 * ‖x m - xStar‖ ^ 2 by ring]
    have hdiv : μ ^ 2 / M ^ 2 * ‖x m - xStar‖ ^ 2 ≤ (f (x m) - f xStar) ^ 2 / M ^ 2 := by
      rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right hsq (sq_pos_of_pos hM).le
    have h1 : ‖x (m + 1) - xStar‖ ^ 2 ≤ (1 - μ ^ 2 / M ^ 2) * ‖x m - xStar‖ ^ 2 := by
      linarith [hcontr m hm_lt]
    calc ‖x (m + 1) - xStar‖ ^ 2
        ≤ (1 - μ ^ 2 / M ^ 2) * ‖x m - xStar‖ ^ 2 := h1
      _ ≤ (1 - μ ^ 2 / M ^ 2) * ((1 - μ ^ 2 / M ^ 2) ^ m * ‖x 0 - xStar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ihm hfac_nn
      _ = (1 - μ ^ 2 / M ^ 2) ^ (m + 1) * ‖x 0 - xStar‖ ^ 2 := by rw [pow_succ]; ring

/-- **Diminishing-stepsize convex projected subgradient rate** `[polyak1964]`:
on an arbitrary real Hilbert space `H`, for the projected subgradient iteration
`x (k + 1) = P (x k - α k • g k)` on `s` with `g k ∈ subdifferentialOn f s (x k)`, `‖g k‖ ≤ M`,
`xStar ∈ s`, `α k ≥ 0`, and `∑_{k < N} α k > 0`:
`∃ k < N, f (x k) - f xStar ≤ (‖x 0 - xStar‖² + M² * ∑_{k<N} α k²) / (2 * ∑_{k<N} α k)`.
This statement differs from `[polyak1964]` by quantifying the exact finite-horizon weighted
bound directly for the projected subgradient iteration on real Hilbert spaces. -/
@[main_result, cite polyak1964 "Section 1, diminishing-stepsize subgradient rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := bestIterate) (rate := "O((D^2 + M^2 sum alpha_k^2) / sum alpha_k)")]
theorem diminishing_subgradient_rate {f : H → ℝ} {s : Set H} {P : H → H}
    {x g : ℕ → H} {α : ℕ → ℝ} {xStar : H} {M : ℝ} {N : ℕ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hg : ∀ k < N, g k ∈ subdifferentialOn f s (x k))
    (hg_bd : ∀ k < N, ‖g k‖ ≤ M)
    (hα_nn : ∀ k < N, 0 ≤ α k) (hα_sum : 0 < ∑ k ∈ range N, α k)
    (hstep : ∀ k < N, x (k + 1) = P (x k - α k • g k)) :
    ∃ k < N, f (x k) - f xStar ≤
      (‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ j ∈ range N, α j ^ 2) / (2 * ∑ j ∈ range N, α j) := by
  have hrec : ∀ k < N, ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 - 2 * α k * (f (x k) - f xStar) + α k ^ 2 * M ^ 2 := fun k hk ↦ by
    have hbase := proj_subgrad_one_step hP hxStar (hg k hk) (hα_nn k hk) (hstep k hk)
    have hsq : ‖g k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_bd k hk) 2
    nlinarith [sq_nonneg (α k)]
  have hteles : ∀ m : ℕ,
      ∑ k ∈ range m, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
        ‖x 0 - xStar‖ ^ 2 - ‖x m - xStar‖ ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : 2 * ∑ k ∈ range N, α k * (f (x k) - f xStar) ≤
      ‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
    calc 2 * ∑ k ∈ range N, α k * (f (x k) - f xStar)
        = ∑ k ∈ range N, 2 * α k * (f (x k) - f xStar) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ range N, ((‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) + α k ^ 2 * M ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [hrec k (Finset.mem_range.mp hk)]
      _ = (‖x 0 - xStar‖ ^ 2 - ‖x N - xStar‖ ^ 2) + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
          rw [Finset.sum_add_distrib, hteles N, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
          linarith [sq_nonneg ‖x N - xStar‖]
  by_contra hno
  push Not at hno
  set B : ℝ := (‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ j ∈ range N, α j ^ 2) / (2 * ∑ j ∈ range N, α j)
  have hsum_gt : (∑ k ∈ range N, α k) * B < ∑ k ∈ range N, α k * (f (x k) - f xStar) := by
    rw [Finset.sum_mul]
    have hex_pos : ∃ k ∈ range N, 0 < α k := by
      by_contra h0; push Not at h0
      have : ∑ k ∈ range N, α k ≤ 0 := Finset.sum_nonpos fun k hk ↦ h0 k hk
      linarith
    obtain ⟨k₀, hk₀, hα₀⟩ := hex_pos
    exact Finset.sum_lt_sum
      (fun k hk ↦ mul_le_mul_of_nonneg_left (hno k (Finset.mem_range.mp hk)).le
        (hα_nn k (Finset.mem_range.mp hk)))
      ⟨k₀, hk₀, mul_lt_mul_of_pos_left (hno k₀ (Finset.mem_range.mp hk₀)) hα₀⟩
  have hsimpl : 2 * ((∑ k ∈ range N, α k) * B) =
      ‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ j ∈ range N, α j ^ 2 := by
    dsimp only [B]; field_simp [hα_sum.ne']
  linarith

/-- **Ergodic weighted-average convex projected subgradient rate** `[polyak1964]`:
for convex `f` on convex `s` and the projected subgradient iteration
`x (k + 1) = P (x k - α k • g k)` with `g k ∈ subdifferentialOn f s (x k)` and `‖g k‖ ≤ M`,
the weighted ergodic iterate `x̄ = ∑ (α k / S) • x k` obeys
`f x̄ - f xStar ≤ (‖x 0 - xStar‖² + M² * ∑_{k<N} α k²) / (2 * ∑_{k<N} α k)`.
This statement differs from `[polyak1964]` by outputting the weighted ergodic iterate bound
directly for the projected subgradient iteration on arbitrary real Hilbert spaces. -/
@[main_result, cite polyak1964 "Section 1, ergodic convex subgradient rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := ergodic) (rate := "O((D^2 + M^2 sum alpha_k^2) / sum alpha_k)")]
theorem diminishing_subgradient_ergodic_rate {f : H → ℝ} {s : Set H} {P : H → H}
    {x g : ℕ → H} {α : ℕ → ℝ} {xStar : H} {M : ℝ} {N : ℕ}
    (hP : IsMetricProjection s P) (hxStar : xStar ∈ s)
    (hf_conv : ConvexOn ℝ s f)
    (hg : ∀ k < N, g k ∈ subdifferentialOn f s (x k))
    (hg_bd : ∀ k < N, ‖g k‖ ≤ M)
    (hα_nn : ∀ k < N, 0 ≤ α k) (hα_sum : 0 < ∑ k ∈ range N, α k)
    (hstep : ∀ k < N, x (k + 1) = P (x k - α k • g k)) :
    let S := ∑ j ∈ range N, α j
    let xBar := ∑ j ∈ range N, (α j / S) • x j
    f xBar - f xStar ≤ (‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ j ∈ range N, α j ^ 2) / (2 * S) := by
  intro S xBar
  have hS_pos : 0 < S := hα_sum
  have hrec : ∀ k < N, ‖x (k + 1) - xStar‖ ^ 2 ≤
      ‖x k - xStar‖ ^ 2 - 2 * α k * (f (x k) - f xStar) + α k ^ 2 * M ^ 2 := fun k hk ↦ by
    have hbase := proj_subgrad_one_step hP hxStar (hg k hk) (hα_nn k hk) (hstep k hk)
    have hsq : ‖g k‖ ^ 2 ≤ M ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hg_bd k hk) 2
    nlinarith [sq_nonneg (α k)]
  have hjensen := hf_conv.map_sum_le (t := range N) (w := fun j ↦ α j / S) (p := x)
    (fun j hj ↦ div_nonneg (hα_nn j (Finset.mem_range.mp hj)) hS_pos.le)
    (by rw [← Finset.sum_div]; exact div_self hS_pos.ne')
    (fun j hj ↦ (hg j (Finset.mem_range.mp hj)).1)
  have hteles : ∀ m : ℕ,
      ∑ k ∈ range m, (‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) =
        ‖x 0 - xStar‖ ^ 2 - ‖x m - xStar‖ ^ 2 := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : 2 * ∑ k ∈ range N, α k * (f (x k) - f xStar) ≤
      ‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
    calc 2 * ∑ k ∈ range N, α k * (f (x k) - f xStar)
        = ∑ k ∈ range N, 2 * α k * (f (x k) - f xStar) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ range N, ((‖x k - xStar‖ ^ 2 - ‖x (k + 1) - xStar‖ ^ 2) + α k ^ 2 * M ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [hrec k (Finset.mem_range.mp hk)]
      _ = (‖x 0 - xStar‖ ^ 2 - ‖x N - xStar‖ ^ 2) + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
          rw [Finset.sum_add_distrib, hteles N, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
          linarith [sq_nonneg ‖x N - xStar‖]
  have hgap_w : ∑ j ∈ range N, (α j / S) * f (x j) - f xStar =
      (∑ j ∈ range N, α j * (f (x j) - f xStar)) / S := by
    have heq : ∑ j ∈ range N, α j * (f (x j) - f xStar) =
        ∑ j ∈ range N, α j * f (x j) - S * f xStar := by
      simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1
      exact (Finset.sum_mul (range N) α (f xStar)).symm
    rw [heq, sub_div, mul_div_cancel_left₀ _ hS_pos.ne']
    congr 1; rw [Finset.sum_div]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
  calc f xBar - f xStar
      ≤ ∑ j ∈ range N, (α j / S) * f (x j) - f xStar := by
        simpa only [smul_eq_mul] using sub_le_sub_right hjensen (f xStar)
    _ = (∑ j ∈ range N, α j * (f (x j) - f xStar)) / S := hgap_w
    _ ≤ (‖x 0 - xStar‖ ^ 2 + M ^ 2 * ∑ j ∈ range N, α j ^ 2) / (2 * S) := by
        rw [div_le_div_iff₀ hS_pos (by positivity)]
        nlinarith

/-- One-step expected squared-distance inequality for projected stochastic subgradient descent. -/
private lemma stoch_proj_subgrad_one_step_expected
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : H → ℝ} {s : Set H} {proj : H → H} {x x1 g v : Ω → H} {xStar : H} {α : ℝ}
    (hproj : IsMetricProjection s proj) (hxStar : xStar ∈ s) (hα : 0 ≤ α)
    (hx1 : ∀ ω, x1 ω = proj (x ω - α • g ω))
    (hv : ∀ ω, v ω ∈ subdifferentialOn f s (x ω))
    (h_unbiased : ∫ ω, ⟪g ω - v ω, x ω - xStar⟫_ℝ ∂P = 0)
    (hd_int : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2) P)
    (hd1_int : Integrable (fun ω ↦ ‖x1 ω - xStar‖ ^ 2) P)
    (hgap_int : Integrable (fun ω ↦ f (x ω) - f xStar) P)
    (hgn_int : Integrable (fun ω ↦ ‖g ω‖ ^ 2) P)
    (hnoise_int : Integrable (fun ω ↦ ⟪g ω - v ω, x ω - xStar⟫_ℝ) P) :
    ∫ ω, ‖x1 ω - xStar‖ ^ 2 ∂P ≤
      ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P -
        2 * α * ∫ ω, (f (x ω) - f xStar) ∂P +
        α ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
  have hpw : ∀ ω, ‖x1 ω - xStar‖ ^ 2 ≤
      (‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar) -
        2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ) + α ^ 2 * ‖g ω‖ ^ 2 := fun ω ↦ by
    have h1 : ‖x1 ω - xStar‖ ≤ ‖(x ω - xStar) - α • g ω‖ := by
      have hproj1 := hproj.norm_sub_le (x ω - α • g ω) xStar
      rw [← hx1 ω, hproj.apply_of_mem hxStar,
        show (x ω - α • g ω) - xStar = (x ω - xStar) - α • g ω by abel] at hproj1
      exact hproj1
    have hsq : ‖x1 ω - xStar‖ ^ 2 ≤
        ‖x ω - xStar‖ ^ 2 - 2 * (α * ⟪x ω - xStar, g ω⟫_ℝ) + α ^ 2 * ‖g ω‖ ^ 2 := by
      calc ‖x1 ω - xStar‖ ^ 2 ≤ ‖(x ω - xStar) - α • g ω‖ ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖x ω - xStar‖ ^ 2 - 2 * (α * ⟪x ω - xStar, g ω⟫_ℝ) + α ^ 2 * ‖g ω‖ ^ 2 := by
            rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hα, mul_pow]
    have hsplit : ⟪x ω - xStar, g ω⟫_ℝ =
        ⟪x ω - xStar, v ω⟫_ℝ + ⟪g ω - v ω, x ω - xStar⟫_ℝ := by
      rw [real_inner_comm (x ω - xStar) (g ω - v ω), inner_sub_right]; ring
    have hsup := (hv ω).2 xStar hxStar
    rw [← neg_sub (x ω) xStar, inner_neg_right, real_inner_comm (x ω - xStar) (v ω)] at hsup
    have hlin : f (x ω) - f xStar ≤ ⟪x ω - xStar, v ω⟫_ℝ := by linarith
    have hmul : 2 * α * (f (x ω) - f xStar) ≤ 2 * α * ⟪x ω - xStar, v ω⟫_ℝ :=
      mul_le_mul_of_nonneg_left hlin (by positivity)
    rw [hsplit] at hsq
    linarith
  have hsub1 : Integrable (fun ω ↦ ‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar)) P :=
    hd_int.sub (hgap_int.const_mul (2 * α))
  have hsub2 : Integrable (fun ω ↦
      ‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar) -
        2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ) P :=
    hsub1.sub (hnoise_int.const_mul (2 * α))
  have hrhs_int : Integrable (fun ω ↦
      (‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar) -
        2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ) + α ^ 2 * ‖g ω‖ ^ 2) P :=
    hsub2.add (hgn_int.const_mul (α ^ 2))
  calc ∫ ω, ‖x1 ω - xStar‖ ^ 2 ∂P
      ≤ ∫ ω, ((‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar) -
          2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ) + α ^ 2 * ‖g ω‖ ^ 2) ∂P :=
        MeasureTheory.integral_mono hd1_int hrhs_int hpw
    _ = ∫ ω, (‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar) -
          2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ) ∂P +
          ∫ ω, α ^ 2 * ‖g ω‖ ^ 2 ∂P :=
        MeasureTheory.integral_add hsub2 (hgn_int.const_mul (α ^ 2))
    _ = (∫ ω, (‖x ω - xStar‖ ^ 2 - 2 * α * (f (x ω) - f xStar)) ∂P -
          ∫ ω, 2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ ∂P) +
          ∫ ω, α ^ 2 * ‖g ω‖ ^ 2 ∂P := by
        rw [MeasureTheory.integral_sub hsub1 (hnoise_int.const_mul (2 * α))]
    _ = (∫ ω, ‖x ω - xStar‖ ^ 2 ∂P - ∫ ω, 2 * α * (f (x ω) - f xStar) ∂P -
          ∫ ω, 2 * α * ⟪g ω - v ω, x ω - xStar⟫_ℝ ∂P) +
          ∫ ω, α ^ 2 * ‖g ω‖ ^ 2 ∂P := by
        rw [MeasureTheory.integral_sub hd_int (hgap_int.const_mul (2 * α))]
    _ = ∫ ω, ‖x ω - xStar‖ ^ 2 ∂P -
          2 * α * ∫ ω, (f (x ω) - f xStar) ∂P +
          α ^ 2 * ∫ ω, ‖g ω‖ ^ 2 ∂P := by
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
          MeasureTheory.integral_const_mul, h_unbiased, mul_zero, sub_zero]

/-- **Stochastic convex projected subgradient expected weighted-average rate** `[polyak1964]`:
on an arbitrary real Hilbert space `H` and measure space `(Ω, mΩ, P)`, for the projected
stochastic subgradient iteration `x (k + 1) ω = proj (x k ω - α k • g k ω)` onto `s` with an
unbiased conditional subgradient `v k ω ∈ subdifferentialOn f s (x k ω)`
(`∫ ⟪g k ω - v k ω, x k ω - xStar⟫ ∂P = 0`) and uniform second-moment bound
`∫ ‖g k ω‖² ∂P ≤ G²`, the expected weighted objective gap satisfies
`(∑ α k * ∫ (f (x k ω) - f xStar) ∂P) / (∑ α k) ≤`
`(∫ ‖x 0 ω - xStar‖² ∂P + G² * ∑ α k²) / (2 * ∑ α k)`.
This statement differs from `[polyak1964]` by deriving the expected weighted gap bound directly
via the Bochner-integral one-step inequality for projected stochastic subgradient descent. -/
@[main_result, cite polyak1964 "Section 1, stochastic convex subgradient rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := subgradient)
    (mode := inExpectation) (rate := "O((D^2 + G^2 sum alpha_k^2) / sum alpha_k)")]
theorem stoch_convex_subgradient_rate
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : H → ℝ} {s : Set H} {proj : H → H}
    {x g v : ℕ → Ω → H} {α : ℕ → ℝ} {xStar : H} {G : ℝ} {N : ℕ}
    (hproj : IsMetricProjection s proj) (hxStar : xStar ∈ s)
    (hα_nn : ∀ k < N, 0 ≤ α k) (hα_sum : 0 < ∑ k ∈ range N, α k)
    (hstep : ∀ k < N, ∀ ω, x (k + 1) ω = proj (x k ω - α k • g k ω))
    (hv : ∀ k < N, ∀ ω, v k ω ∈ subdifferentialOn f s (x k ω))
    (h_unbiased : ∀ k < N, ∫ ω, ⟪g k ω - v k ω, x k ω - xStar⟫_ℝ ∂P = 0)
    (h_moment : ∀ k < N, ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ G ^ 2)
    (hd_int : ∀ k ≤ N, Integrable (fun ω ↦ ‖x k ω - xStar‖ ^ 2) P)
    (hgap_int : ∀ k < N, Integrable (fun ω ↦ f (x k ω) - f xStar) P)
    (hgn_int : ∀ k < N, Integrable (fun ω ↦ ‖g k ω‖ ^ 2) P)
    (hnoise_int : ∀ k < N, Integrable (fun ω ↦ ⟪g k ω - v k ω, x k ω - xStar⟫_ℝ) P) :
    (∑ k ∈ range N, α k * ∫ ω, (f (x k ω) - f xStar) ∂P) / (∑ k ∈ range N, α k) ≤
      (∫ ω, ‖x 0 ω - xStar‖ ^ 2 ∂P + G ^ 2 * ∑ k ∈ range N, α k ^ 2) /
        (2 * ∑ k ∈ range N, α k) := by
  let Edist : ℕ → ℝ := fun k ↦ ∫ ω, ‖x k ω - xStar‖ ^ 2 ∂P
  let Egap : ℕ → ℝ := fun k ↦ ∫ ω, (f (x k ω) - f xStar) ∂P
  have hrec : ∀ k < N, Edist (k + 1) ≤ Edist k - 2 * α k * Egap k + α k ^ 2 * G ^ 2 := by
    intro k hk
    have h1 := stoch_proj_subgrad_one_step_expected hproj hxStar (hα_nn k hk) (hstep k hk)
      (hv k hk) (h_unbiased k hk) (hd_int k hk.le) (hd_int (k + 1) hk) (hgap_int k hk)
      (hgn_int k hk) (hnoise_int k hk)
    have h2 : α k ^ 2 * ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ α k ^ 2 * G ^ 2 :=
      mul_le_mul_of_nonneg_left (h_moment k hk) (sq_nonneg (α k))
    linarith
  have hEdist_nn : 0 ≤ Edist N :=
    MeasureTheory.integral_nonneg fun ω ↦ sq_nonneg ‖x N ω - xStar‖
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (Edist k - Edist (k + 1)) = Edist 0 - Edist m := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum : 2 * ∑ k ∈ range N, α k * Egap k ≤ Edist 0 + G ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
    calc 2 * ∑ k ∈ range N, α k * Egap k
        = ∑ k ∈ range N, 2 * α k * Egap k := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ ∑ k ∈ range N, ((Edist k - Edist (k + 1)) + α k ^ 2 * G ^ 2) :=
          Finset.sum_le_sum fun k hk ↦ by linarith [hrec k (Finset.mem_range.mp hk)]
      _ = (Edist 0 - Edist N) + G ^ 2 * ∑ k ∈ range N, α k ^ 2 := by
          rw [Finset.sum_add_distrib, hteles N, Finset.mul_sum]
          congr 1; refine Finset.sum_congr rfl fun _ _ ↦ by ring
      _ ≤ Edist 0 + G ^ 2 * ∑ k ∈ range N, α k ^ 2 := by linarith
  change (∑ k ∈ range N, α k * Egap k) / (∑ k ∈ range N, α k) ≤
    (Edist 0 + G ^ 2 * ∑ k ∈ range N, α k ^ 2) / (2 * ∑ k ∈ range N, α k)
  rw [div_le_div_iff₀ hα_sum (by positivity)]
  nlinarith

end PolyakAndDiminishing

section GoldsteinStationarity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Goldstein `δ`-subdifferential** `[zhang2020]`:
`closure (convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y))`. -/
def goldsteinSubdiff (f : E → ℝ) (δ : ℝ) (x : E) : Set (StrongDual ℝ E) :=
  closure (convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y))

/-- **`(δ, ε)`-Goldstein stationarity** `[zhang2020]`: existence of an element of norm at most
`ε` in the Goldstein `δ`-subdifferential `goldsteinSubdiff f δ x`. -/
def IsGoldsteinStationary (f : E → ℝ) (δ ε : ℝ) (x : E) : Prop :=
  ∃ ξ ∈ goldsteinSubdiff f δ x, ‖ξ‖ ≤ ε

/-- Global `L`-Lipschitzness bounds the dual norm of every Clarke generalized gradient by `L`. -/
private lemma clarke_norm_le_of_lipschitz {f : E → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ u v, |f u - f v| ≤ L * ‖u - v‖) (x : E) {ξ : StrongDual ℝ E}
    (hξ : ξ ∈ clarkeSubdiff f x) : ‖ξ‖ ≤ L := by
  have hbd : ∀ d : E, ξ d ≤ L * ‖d‖ := fun d ↦ by
    have h1 := hξ d
    have h2 : clarkeDirDeriv f x d ≤ ((L * ‖d‖ : ℝ) : EReal) := by
      rw [clarkeDirDeriv_def]
      refine (Filter.limsup_le_limsup (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ?_).trans_eq
        (Filter.limsup_const (f := 𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ((L * ‖d‖ : ℝ) : EReal))
      filter_upwards [Filter.prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ))
        (a := (0 : ℝ)))] with p ⟨_, hp_pos⟩
      rw [EReal.coe_le_coe_iff]
      refine (div_le_iff₀ hp_pos).mpr ?_
      have hlip := (abs_le.mp (hf (p.1 + p.2 • d) p.1)).2
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hp_pos.le] at hlip
      linarith
    exact EReal.coe_le_coe_iff.mp (h1.trans h2)
  refine ContinuousLinearMap.opNorm_le_bound _ hL fun d ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hbd d⟩
  have := hbd (-d); rw [map_neg, norm_neg] at this; linarith

/-- **Goldstein-to-Clarke limiting stationarity on arbitrary real normed spaces** `[zhang2020]`:
if `f : E → ℝ` is locally Lipschitz at `x`, `x_n → x`, `δ_n → 0`, `ε_n → 0`, and
`IsGoldsteinStationary f (δ_n) (ε_n) (x_n)` for all `n`, then `0 ∈ clarkeSubdiff f x` — requiring
zero finite-dimensionality or weak-star compactness!
This statement differs from `[zhang2020]` by proving the limit directly on arbitrary real normed
spaces via joint upper semicontinuity of `clarkeDirDeriv`. -/
@[main_result, cite zhang2020 "Section 2, Goldstein-to-Clarke limit" (relation := adapted),
  convergence (problem := general) (algorithm := subgradient)
    (mode := lastIterate) (rate := "Goldstein limit yields exact Clarke stationarity")]
theorem goldstein_limit_clarke_stationary {f : E → ℝ} {x : E} {xn : ℕ → E} {δn εn : ℕ → ℝ}
    (hf : IsLocallyLipschitzAt f x)
    (hxn : Tendsto xn atTop (𝓝 x)) (hδn : Tendsto δn atTop (𝓝 0))
    (hεn : Tendsto εn atTop (𝓝 0))
    (hstat : ∀ n, IsGoldsteinStationary f (δn n) (εn n) (xn n)) :
    (0 : StrongDual ℝ E) ∈ clarkeSubdiff f x := by
  intro d
  rw [zero_apply]
  obtain ⟨K, hK⟩ := hf
  rcases (isLocallyLipschitzWithAt_iff).mp hK with ⟨hK_nn, U, hU, hlipU⟩
  rw [← hK.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff]
  by_contra hlt
  push Not at hlt
  set a : ℝ := (clarkeDirDeriv f x d).toReal / 2
  have ha_gt : (clarkeDirDeriv f x d).toReal < a := by dsimp [a]; linarith
  have ha_neg : a < 0 := by dsimp [a]; linarith
  have hev := IsLocallyLipschitzWithAt.eventually_toReal_clarkeDirDeriv_lt hK ha_gt
  have hprod : ∀ᶠ y : E in 𝓝 x, (clarkeDirDeriv f y d).toReal < a ∧ y ∈ interior U := by
    rw [nhds_prod_eq] at hev
    obtain ⟨V₁, hV₁, V₂, hV₂, hV⟩ := Filter.eventually_prod_iff.mp hev
    exact (hV₁.and (interior_mem_nhds.mpr hU)).mono fun y ⟨hy1, hy2⟩ ↦
      ⟨hV hy1 (mem_of_mem_nhds hV₂), hy2⟩
  obtain ⟨r, hr_pos, hr⟩ := Metric.mem_nhds_iff.mp hprod
  have hxn_r : ∀ᶠ n in atTop, dist (xn n) x < r / 2 :=
    Metric.tendsto_atTop.mp hxn (r / 2) (half_pos hr_pos) |> Filter.eventually_atTop.mpr
  have hδn_r : ∀ᶠ n in atTop, δn n < r / 2 := (tendsto_order.mp hδn).2 (r / 2) (half_pos hr_pos)
  have hεn_bd : ∀ᶠ n in atTop, εn n * (‖d‖ + 1) < -a := by
    have h0 : Tendsto (fun n ↦ εn n * (‖d‖ + 1)) atTop (𝓝 0) := by
      simpa only [zero_mul] using hεn.mul_const (‖d‖ + 1)
    exact (tendsto_order.mp h0).2 (-a) (by linarith)
  obtain ⟨n, hxn_n, hδn_n, hεn_n⟩ := (hxn_r.and (hδn_r.and hεn_bd)).exists
  obtain ⟨ξ, hξ_mem, hξ_norm⟩ := hstat n
  have hsub_closed : goldsteinSubdiff f (δn n) (xn n) ⊆ {η : StrongDual ℝ E | η d ≤ a} := by
    refine closure_minimal ?_ (isClosed_le (ContinuousLinearMap.apply ℝ ℝ d).continuous
      continuous_const)
    refine convexHull_min ?_ (fun η₁ h₁ η₂ h₂ t₁ t₂ ht₁ ht₂ ht ↦ ?_)
    · rintro η hη
      simp only [mem_iUnion] at hη
      obtain ⟨y, hy_ball, hη_y⟩ := hη
      have hy_r : y ∈ Metric.ball x r := by
        rw [Metric.mem_ball]
        calc dist y x ≤ dist y (xn n) + dist (xn n) x := dist_triangle y (xn n) x
          _ ≤ δn n + dist (xn n) x := add_le_add (Metric.mem_closedBall.mp hy_ball) le_rfl
          _ < r / 2 + r / 2 := add_lt_add hδn_n hxn_n
          _ = r := add_halves r
      obtain ⟨hdir_y, hy_intU⟩ := hr hy_r
      have hK_y : IsLocallyLipschitzWithAt K f y :=
        (isLocallyLipschitzWithAt_iff).mpr ⟨hK_nn, U, mem_interior_iff_mem_nhds.mp hy_intU, hlipU⟩
      have hle_y := hη_y d
      rw [← hK_y.coe_toReal_clarkeDirDeriv d, EReal.coe_le_coe_iff] at hle_y
      exact hle_y.trans hdir_y.le
    · change (t₁ • η₁ + t₂ • η₂) d ≤ a
      rw [_root_.add_apply, _root_.smul_apply, _root_.smul_apply, smul_eq_mul, smul_eq_mul]
      have h1 : η₁ d ≤ a := h₁
      have h2 : η₂ d ≤ a := h₂
      nlinarith
  have hξ_le : ξ d ≤ a := hsub_closed hξ_mem
  have hξ_ge : -εn n * ‖d‖ ≤ ξ d := by
    have h1 := abs_le.mp (by
      simpa only [Real.norm_eq_abs] using (ξ.le_opNorm d).trans
        (mul_le_mul_of_nonneg_right hξ_norm (norm_nonneg d)))
    linarith
  have hε_nn : 0 ≤ εn n := (norm_nonneg ξ).trans hξ_norm
  nlinarith [norm_nonneg d]

end GoldsteinStationarity

section ZhangGoldsteinHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Zhang et al. (2020) inner-loop Goldstein contraction via Lebourg's MVT** `[zhang2020]`:
on an arbitrary complete real Hilbert space `H`, let `f : H → ℝ` be `L`-Lipschitz (`L > 0`),
`x ∈ H`, `δ > 0`, and `g ∈ convexHull ℝ (⋃ y ∈ closedBall x δ, clarkeSubdiff f y)` with `‖g‖ > 0`
(represented via Riesz isomorphism `innerSL ℝ`).
For the normalized step `x' = x - (δ / ‖g‖) • g`, EITHER:
1. `x'` achieves sufficient decrease `f x' ≤ f x - (δ / 4) * ‖g‖`, OR
2. by Lebourg's nonsmooth mean value theorem (`exists_mem_openSegment_clarkeSubdiff_eq`), there
   exists `η ∈ clarkeSubdiff f z` (`z ∈ closedBall x δ`) such that the convex combination
   `g' = (1 - t) • g + t • riesz(η)` (`t = 3 * ‖g‖² / (16 * L²) ∈ (0, 3/16]`) stays in
   `convexHull ℝ (⋃ y ∈ closedBall x δ, clarkeSubdiff f y)` and obeys
   `‖g'‖² ≤ ‖g‖² * (1 - 9 * ‖g‖² / (64 * L²))`.
This statement differs from `[zhang2020]` by deriving the deterministic inner-loop contraction
directly from Lebourg's mean value theorem on arbitrary complete real Hilbert spaces. -/
@[main_result, cite zhang2020 "Algorithm 1, INGD inner-loop contraction" (relation := adapted),
  convergence (problem := general) (algorithm := subgradient)
    (mode := lastIterate) (rate := "Goldstein inner-loop squared-norm contraction")]
theorem zhang_goldstein_inner_loop_step {f : H → ℝ} {L δ : ℝ} {x : H}
    {g : StrongDual ℝ H}
    (hL : 0 < L) (hδ : 0 < δ)
    (hf : ∀ u v, |f u - f v| ≤ L * ‖u - v‖)
    (hg_mem : g ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y))
    (hg_pos : 0 < ‖g‖) :
    let gv : H := (InnerProductSpace.toDual ℝ H).symm g
    let x' : H := x - (δ / ‖gv‖) • gv
    f x' ≤ f x - (δ / 4) * ‖g‖ ∨
      ∃ g' ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y),
        ‖g'‖ ^ 2 ≤ ‖g‖ ^ 2 * (1 - 9 * ‖g‖ ^ 2 / (64 * L ^ 2)) := by
  intro gv x'
  have hgv_norm : ‖gv‖ = ‖g‖ := LinearIsometryEquiv.norm_map _ g
  by_cases hdec : f x' ≤ f x - (δ / 4) * ‖g‖
  · exact Or.inl hdec
  · right
    push Not at hdec
    have hx'_ne : x ≠ x' := by
      intro heq
      have : ‖x - x'‖ = 0 := by rw [heq, sub_self, norm_zero]
      have hdist : ‖x - x'‖ = δ := by
        dsimp only [x']; rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg
          (div_nonneg hδ.le (norm_nonneg _)),
          div_mul_cancel₀ _ (by rw [hgv_norm]; exact hg_pos.ne')]
      linarith
    have hseg_lip : ∀ z ∈ segment ℝ x x', IsLocallyLipschitzAt f z := fun z _ ↦
      ⟨L, hL.le, univ, univ_mem, fun u _ v _ ↦ hf u v⟩
    obtain ⟨z, hz_open, η, hη_clarke, hmv⟩ :=
      exists_mem_openSegment_clarkeSubdiff_eq hx'_ne hseg_lip
    have hz_ball : z ∈ Metric.closedBall x δ := by
      obtain ⟨a, b, ha, hb, hab, rfl⟩ := hz_open
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hdiff : a • x + b • x' - x = b • (x' - x) := by
        calc a • x + b • x' - x = a • x + b • x' - (a + b) • x := by rw [hab, one_smul]
          _ = b • (x' - x) := by module
      rw [hdiff, norm_smul, Real.norm_of_nonneg hb.le]
      have hx'x : ‖x' - x‖ = δ := by
        dsimp only [x']; rw [sub_sub_cancel_left, norm_neg, norm_smul,
          Real.norm_of_nonneg (div_nonneg hδ.le (norm_nonneg _)),
          div_mul_cancel₀ _ (by rw [hgv_norm]; exact hg_pos.ne')]
      rw [hx'x]
      exact mul_le_of_le_one_left hδ.le (by linarith)
    have hη_mem : η ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y) :=
      subset_convexHull ℝ _ (mem_biUnion hz_ball hη_clarke)
    have hη_norm : ‖η‖ ≤ L := clarke_norm_le_of_lipschitz hL.le hf z hη_clarke
    have hg_norm : ‖g‖ ≤ L := by
      have hsub : convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y) ⊆
          Metric.closedBall (0 : StrongDual ℝ H) L := by
        refine convexHull_min ?_ (convex_closedBall 0 L)
        rintro ζ hζ
        simp only [mem_iUnion] at hζ
        obtain ⟨y, _, hζ_y⟩ := hζ
        simpa [Metric.mem_closedBall, dist_zero_right] using
          clarke_norm_le_of_lipschitz hL.le hf y hζ_y
      simpa [Metric.mem_closedBall, dist_zero_right] using hsub hg_mem
    let ηv : H := (InnerProductSpace.toDual ℝ H).symm η
    have hηv_norm : ‖ηv‖ = ‖η‖ := LinearIsometryEquiv.norm_map _ η
    have hinner_lt : ⟪ηv, gv⟫_ℝ < (1 / 4 : ℝ) * ‖g‖ ^ 2 := by
      have h1 : f x' - f x = η (x' - x) := hmv
      have h2 : η (x' - x) = ⟪ηv, x' - x⟫_ℝ := by
        simp [ηv, InnerProductSpace.toDual_symm_apply]
      have h3 : x' - x = -(δ / ‖g‖) • gv := by
        dsimp only [x']; rw [hgv_norm]; module
      rw [h2, h3, real_inner_smul_right] at h1
      have h4 : -(δ / 4) * ‖g‖ < -(δ / ‖g‖) * ⟪ηv, gv⟫_ℝ := by linarith
      have h5 : (δ / ‖g‖) * ⟪ηv, gv⟫_ℝ < (δ / 4) * ‖g‖ := by linarith
      have hdiv : 0 < δ / ‖g‖ := div_pos hδ hg_pos
      exact (mul_lt_mul_iff_right₀ hdiv).mp
        (show (δ / ‖g‖) * ⟪ηv, gv⟫_ℝ < (δ / ‖g‖) * ((1 / 4 : ℝ) * ‖g‖ ^ 2) by
          have hs : (δ / ‖g‖) * ((1 / 4 : ℝ) * ‖g‖ ^ 2) = (δ / 4) * ‖g‖ := by
            field_simp [hg_pos.ne']
          linarith)
    set t : ℝ := 3 * ‖g‖ ^ 2 / (16 * L ^ 2)
    have ht_pos : 0 < t := by positivity
    have ht_le1 : t ≤ 1 := by
      dsimp only [t]
      rw [div_le_one (by positivity)]
      have hsq : ‖g‖ ^ 2 ≤ L ^ 2 := pow_le_pow_left₀ hg_pos.le hg_norm 2
      nlinarith
    let g' : StrongDual ℝ H := (1 - t) • g + t • η
    have hg'_mem : g' ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y) :=
      (convex_convexHull ℝ _) hg_mem hη_mem (by linarith) ht_pos.le (by ring)
    refine ⟨g', hg'_mem, ?_⟩
    have hnorm_eq : ‖g'‖ = ‖(1 - t) • gv + t • ηv‖ := by
      have hmap : (InnerProductSpace.toDual ℝ H).symm g' = (1 - t) • gv + t • ηv := by
        dsimp only [g', gv, ηv]; simp [map_add, map_smul]
      rw [← hmap, LinearIsometryEquiv.norm_map]
    rw [hnorm_eq]
    have hvec : (1 - t) • gv + t • ηv = gv + t • (ηv - gv) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [hvec, norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
      mul_pow]
    have hcross : ⟪gv, ηv - gv⟫_ℝ < -(3 / 4 : ℝ) * ‖g‖ ^ 2 := by
      rw [inner_sub_right, real_inner_comm ηv gv, real_inner_self_eq_norm_sq, hgv_norm]
      linarith
    have hdiff_sq : ‖ηv - gv‖ ^ 2 ≤ 4 * L ^ 2 := by
      have htri : ‖ηv - gv‖ ≤ 2 * L := by
        calc ‖ηv - gv‖ ≤ ‖ηv‖ + ‖gv‖ := norm_sub_le _ _
          _ ≤ L + L := by rw [hηv_norm, hgv_norm]; linarith
          _ = 2 * L := by ring
      have := pow_le_pow_left₀ (norm_nonneg _) htri 2
      linarith
    have ht_eq : 2 * t * (-(3 / 4 : ℝ) * ‖g‖ ^ 2) + t ^ 2 * (4 * L ^ 2) =
        -(9 * ‖g‖ ^ 4 / (64 * L ^ 2)) := by
      dsimp only [t]; field_simp [hL.ne']; ring
    rw [hgv_norm]
    have hbound1 : ‖g‖ ^ 2 + 2 * (t * ⟪gv, ηv - gv⟫_ℝ) + t ^ 2 * ‖ηv - gv‖ ^ 2 ≤
        ‖g‖ ^ 2 + 2 * t * (-(3 / 4 : ℝ) * ‖g‖ ^ 2) + t ^ 2 * (4 * L ^ 2) := by
      have h1 : 2 * (t * ⟪gv, ηv - gv⟫_ℝ) ≤ 2 * t * (-(3 / 4 : ℝ) * ‖g‖ ^ 2) := by nlinarith
      have h2 : t ^ 2 * ‖ηv - gv‖ ^ 2 ≤ t ^ 2 * (4 * L ^ 2) :=
        mul_le_mul_of_nonneg_left hdiff_sq (sq_nonneg t)
      linarith
    linarith [hbound1, ht_eq,
      show ‖g‖ ^ 2 * (1 - 9 * ‖g‖ ^ 2 / (64 * L ^ 2)) =
        ‖g‖ ^ 2 - 9 * ‖g‖ ^ 4 / (64 * L ^ 2) by ring]

/-- Iterating `zhang_goldstein_inner_loop_step` yields either a `(δ, ε)`-Goldstein stationary
point or sufficient decrease `f x' ≤ f x - (δ / 4) * ε` in at most `fuel` contractions. -/
private lemma goldstein_inner_loop_from {f : H → ℝ} {L δ ε : ℝ} {x : H}
    (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∀ u v, |f u - f v| ≤ L * ‖u - v‖) :
    ∀ (fuel : ℕ) {g : StrongDual ℝ H},
      g ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y) →
      (ε < ‖g‖ → 1 / ε ^ 2 - 1 / ‖g‖ ^ 2 < (fuel : ℝ) * (9 / (64 * L ^ 2))) →
      ∃ j ≤ fuel, IsGoldsteinStationary f δ ε x ∨
        ∃ x' : H, f x' ≤ f x - (δ / 4) * ε := by
  intro fuel
  induction fuel with
  | zero =>
    intro g hg_mem hbud
    by_cases hle : ‖g‖ ≤ ε
    · exact ⟨0, le_rfl, Or.inl ⟨g, subset_closure hg_mem, hle⟩⟩
    · push Not at hle
      have h1 := hbud hle
      have hinv : 1 / ‖g‖ ^ 2 < 1 / ε ^ 2 :=
        one_div_lt_one_div_of_lt (sq_pos_of_pos hε) (pow_lt_pow_left₀ hle hε.le two_ne_zero)
      simp only [Nat.cast_zero, zero_mul] at h1
      linarith
  | succ n ih =>
    intro g hg_mem hbud
    by_cases hle : ‖g‖ ≤ ε
    · exact ⟨0, Nat.zero_le _, Or.inl ⟨g, subset_closure hg_mem, hle⟩⟩
    · push Not at hle
      have hg_pos : 0 < ‖g‖ := hε.trans hle
      rcases zhang_goldstein_inner_loop_step hL hδ hf hg_mem hg_pos with
        hdec | ⟨g', hg'_mem, hcontr⟩
      · refine ⟨0, Nat.zero_le _, Or.inr ⟨x - (δ / ‖(InnerProductSpace.toDual ℝ H).symm g‖) •
          (InnerProductSpace.toDual ℝ H).symm g, ?_⟩⟩
        linarith [mul_le_mul_of_nonneg_left hle.le (by positivity : 0 ≤ δ / 4)]
      · by_cases hle' : ‖g'‖ ≤ ε
        · exact ⟨1, Nat.succ_le_succ (Nat.zero_le _),
            Or.inl ⟨g', subset_closure hg'_mem, hle'⟩⟩
        · push Not at hle'
          have hg'_pos : 0 < ‖g'‖ := hε.trans hle'
          have hdiff : 9 * ‖g‖ ^ 4 / (64 * L ^ 2) ≤ ‖g‖ ^ 2 - ‖g'‖ ^ 2 := by
            linarith [show ‖g‖ ^ 2 * (1 - 9 * ‖g‖ ^ 2 / (64 * L ^ 2)) =
              ‖g‖ ^ 2 - 9 * ‖g‖ ^ 4 / (64 * L ^ 2) by ring]
          have hle_sq : ‖g'‖ ^ 2 ≤ ‖g‖ ^ 2 := by
            have hnn : 0 ≤ 9 * ‖g‖ ^ 4 / (64 * L ^ 2) := by positivity
            linarith
          have hinv_step : 9 / (64 * L ^ 2) ≤ 1 / ‖g'‖ ^ 2 - 1 / ‖g‖ ^ 2 := by
            have hmul_pos : 0 < ‖g‖ ^ 2 * ‖g'‖ ^ 2 := by positivity
            calc 9 / (64 * L ^ 2)
                ≤ (9 / (64 * L ^ 2)) * (‖g‖ ^ 2 / ‖g'‖ ^ 2) :=
                  le_mul_of_one_le_right (by positivity)
                    ((one_le_div (sq_pos_of_pos hg'_pos)).mpr hle_sq)
              _ = (9 * ‖g‖ ^ 4 / (64 * L ^ 2)) / (‖g‖ ^ 2 * ‖g'‖ ^ 2) := by
                  field_simp [hL.ne', hg_pos.ne', hg'_pos.ne']
              _ ≤ (‖g‖ ^ 2 - ‖g'‖ ^ 2) / (‖g‖ ^ 2 * ‖g'‖ ^ 2) :=
                  div_le_div_of_nonneg_right hdiff hmul_pos.le
              _ = 1 / ‖g'‖ ^ 2 - 1 / ‖g‖ ^ 2 := by
                  field_simp [hg_pos.ne', hg'_pos.ne']
          have hbud' : ε < ‖g'‖ →
              1 / ε ^ 2 - 1 / ‖g'‖ ^ 2 < (n : ℝ) * (9 / (64 * L ^ 2)) := by
            intro _
            have h1 := hbud hle
            rw [Nat.cast_succ] at h1
            linarith
          obtain ⟨j, hj, hres⟩ := ih hg'_mem hbud'
          exact ⟨j + 1, Nat.succ_le_succ hj, hres⟩

/-- **Zhang et al. (2020) `O(Δ L² / (δ ε³))` complexity for finding a `(δ, ε)`-Goldstein
stationary point** `[zhang2020]`:
for any globally `L`-Lipschitz (possibly nonconvex and non-weakly-convex) function `f : H → ℝ`
on an arbitrary complete real Hilbert space `H` bounded below by `lb` everywhere, iterating
`zhang_goldstein_inner_loop_step` from any initial point `x0 ∈ H` terminates at an actual
`(δ, ε)`-Goldstein stationary point `x` in `K` outer descent steps and `m` total inner-loop
contractions satisfying:
1. `(K : ℝ) ≤ 4 * (f x0 - lb) / (δ * ε)`,
2. `(m : ℝ) ≤ (K + 1 : ℝ) * (64 * L² / (9 * ε²))`, and
3. `(m : ℝ) ≤ 256 * (f x0 - lb) * L² / (9 * δ * ε³) + 64 * L² / (9 * ε²)`.
This statement differs from `[zhang2020]` by deriving termination and the exact finite-horizon
deterministic oracle complexity directly from `zhang_goldstein_inner_loop_step` on arbitrary
complete real Hilbert spaces. -/
@[main_result, cite zhang2020 "Theorem 7, O(Delta L^2 / (delta eps^3)) Goldstein complexity"
  (relation := adapted),
  convergence (problem := general) (algorithm := subgradient)
    (mode := bestIterate) (rate := "O(Delta L^2 / (delta eps^3)) Goldstein complexity")]
theorem zhang_goldstein_outer_complexity {f : H → ℝ} {L δ ε lb : ℝ} (x0 : H)
    (hL : 0 < L) (hδ : 0 < δ) (hε : 0 < ε)
    (hf : ∀ u v, |f u - f v| ≤ L * ‖u - v‖)
    (hlb : ∀ x, lb ≤ f x) :
    ∃ (K m : ℕ) (x : H),
      (K : ℝ) ≤ 4 * (f x0 - lb) / (δ * ε) ∧
      (m : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (64 * L ^ 2 / (9 * ε ^ 2)) ∧
      (m : ℝ) ≤ 256 * (f x0 - lb) * L ^ 2 / (9 * δ * ε ^ 3) + 64 * L ^ 2 / (9 * ε ^ 2) ∧
      IsGoldsteinStationary f δ ε x := by
  set M_in : ℕ := Nat.floor (64 * L ^ 2 / (9 * ε ^ 2))
  have hM_in_le : (M_in : ℝ) ≤ 64 * L ^ 2 / (9 * ε ^ 2) := Nat.floor_le (by positivity)
  have hinner : ∀ x : H, ∃ j ≤ M_in, IsGoldsteinStationary f δ ε x ∨
      ∃ x' : H, f x' ≤ f x - (δ / 4) * ε := fun x ↦ by
    have hlip_x : IsLocallyLipschitzAt f x := ⟨L, hL.le, univ, univ_mem, fun u _ v _ ↦ hf u v⟩
    obtain ⟨g0, hg0⟩ := hlip_x.nonempty_clarkeSubdiff
    have hg0_hull : g0 ∈ convexHull ℝ (⋃ y ∈ Metric.closedBall x δ, clarkeSubdiff f y) :=
      subset_convexHull ℝ _ (mem_biUnion (Metric.mem_closedBall_self hδ.le) hg0)
    have hg0_norm : ‖g0‖ ≤ L := clarke_norm_le_of_lipschitz hL.le hf x hg0
    refine goldstein_inner_loop_from hL hδ hε hf M_in hg0_hull ?_
    intro hg0_gt
    have hg0_pos : 0 < ‖g0‖ := hε.trans hg0_gt
    have hinv_ge : 1 / L ^ 2 ≤ 1 / ‖g0‖ ^ 2 :=
      one_div_le_one_div_of_le (sq_pos_of_pos hg0_pos) (pow_le_pow_left₀ hg0_pos.le hg0_norm 2)
    have hfloor_gt : 64 * L ^ 2 / (9 * ε ^ 2) - 1 < (M_in : ℝ) := by
      have := Nat.lt_floor_add_one (64 * L ^ 2 / (9 * ε ^ 2)); linarith
    have hmul : (64 * L ^ 2 / (9 * ε ^ 2) - 1) * (9 / (64 * L ^ 2)) <
        (M_in : ℝ) * (9 / (64 * L ^ 2)) :=
      mul_lt_mul_of_pos_right hfloor_gt (by positivity)
    have hlhs : (64 * L ^ 2 / (9 * ε ^ 2) - 1) * (9 / (64 * L ^ 2)) =
        1 / ε ^ 2 - 9 / (64 * L ^ 2) := by
      field_simp [hL.ne', hε.ne']
    have h964 : 9 / (64 * L ^ 2) ≤ 1 / L ^ 2 := by
      rw [div_le_div_iff₀ (by positivity) (sq_pos_of_pos hL)]; nlinarith [sq_pos_of_pos hL]
    linarith
  have houter : ∀ (Kmax : ℕ) (x : H),
      f x - lb < ((Kmax + 1 : ℕ) : ℝ) * ((δ / 4) * ε) →
      ∃ (K m : ℕ) (xStar : H),
        K ≤ Kmax ∧
        (m : ℝ) ≤ ((K + 1 : ℕ) : ℝ) * (64 * L ^ 2 / (9 * ε ^ 2)) ∧
        IsGoldsteinStationary f δ ε xStar := by
    intro Kmax
    induction Kmax with
    | zero =>
      intro x hx
      obtain ⟨j, hj, hres⟩ := hinner x
      rcases hres with hstat | ⟨x', hdec⟩
      · refine ⟨0, j, x, le_rfl, ?_, hstat⟩
        simpa using (Nat.cast_le.mpr hj).trans hM_in_le
      · simp only [zero_add, Nat.cast_one, one_mul] at hx
        linarith [hlb x']
    | succ k ih =>
      intro x hx
      obtain ⟨j, hj, hres⟩ := hinner x
      rcases hres with hstat | ⟨x', hdec⟩
      · refine ⟨0, j, x, Nat.zero_le _, ?_, hstat⟩
        simpa using (Nat.cast_le.mpr hj).trans hM_in_le
      · have hx' : f x' - lb < ((k + 1 : ℕ) : ℝ) * ((δ / 4) * ε) := by
          push_cast at hx ⊢; linarith
        obtain ⟨K', m', xStar, hK', hm', hstat'⟩ := ih x' hx'
        refine ⟨K' + 1, j + m', xStar, Nat.succ_le_succ hK', ?_, hstat'⟩
        have hj_bd : (j : ℝ) ≤ 64 * L ^ 2 / (9 * ε ^ 2) := (Nat.cast_le.mpr hj).trans hM_in_le
        push_cast at hm' ⊢
        linarith
  set Kmax : ℕ := Nat.floor (4 * (f x0 - lb) / (δ * ε))
  have hKmax_le : (Kmax : ℝ) ≤ 4 * (f x0 - lb) / (δ * ε) :=
    Nat.floor_le (div_nonneg (by linarith [hlb x0]) (mul_pos hδ hε).le)
  have hx0_bd : f x0 - lb < ((Kmax + 1 : ℕ) : ℝ) * ((δ / 4) * ε) := by
    have hlt := Nat.lt_floor_add_one (4 * (f x0 - lb) / (δ * ε))
    have hmul := mul_lt_mul_of_pos_right hlt (by positivity : 0 < (δ / 4) * ε)
    have hlhs : 4 * (f x0 - lb) / (δ * ε) * ((δ / 4) * ε) = f x0 - lb := by
      field_simp [hδ.ne', hε.ne']
    push_cast; linarith
  obtain ⟨K, m, xStar, hK_le, hm_le, hstat⟩ := houter Kmax x0 hx0_bd
  have hK_bd : (K : ℝ) ≤ 4 * (f x0 - lb) / (δ * ε) := (Nat.cast_le.mpr hK_le).trans hKmax_le
  refine ⟨K, m, xStar, hK_bd, hm_le, ?_, hstat⟩
  calc (m : ℝ)
      ≤ ((K + 1 : ℕ) : ℝ) * (64 * L ^ 2 / (9 * ε ^ 2)) := hm_le
    _ = ((K : ℝ) + 1) * (64 * L ^ 2 / (9 * ε ^ 2)) := by push_cast; ring
    _ ≤ (4 * (f x0 - lb) / (δ * ε) + 1) * (64 * L ^ 2 / (9 * ε ^ 2)) :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    _ = 256 * (f x0 - lb) * L ^ 2 / (9 * δ * ε ^ 3) + 64 * L ^ 2 / (9 * ε ^ 2) := by
        field_simp [hδ.ne', hε.ne']; ring

end ZhangGoldsteinHilbert

end OptimizationDynamics.Nonconvex
