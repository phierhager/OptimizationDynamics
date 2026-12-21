/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Prox.Projection
import OptimizationDynamics.Meta.Provenance

/-!
# Unbounded, Adaptive, and Dynamic-Regret FTRL Extensions (`11.10`)

Extends `OptimizationDynamics.Convergence.Game.GeneralFTRL` with unbounded-domain strongly convex
FTRL, data-dependent AdaGrad-Norm and coordinate-wise AdaGrad proximal FTRL (`[mcmahan2017]`,
`[duchi2011]`), and dynamic-regret bounds against arbitrary comparator trajectories
(`[zinkevich2003]`):

1. `unbounded_ftrl_strong_convex_regret_le`: exact `O(μ‖u‖² + μ⁻¹ ∑ ‖g_t‖²)` regret for
   `linearizedFTRL` with the unconstrained Euclidean mirror map on an arbitrary real Hilbert space
   `H` (no boundedness or compactness of the domain).
2. `adaGradNorm_proximal_ftrl_regret_le`: data-dependent `O((D_max²/η + η) √(δ² + ∑ ‖g_t‖²))`
   regret derived from the actual projected AdaGrad-Norm iterates
   `x (t + 1) = proj (x t - (η / √(δ² + ∑_{k ≤ t} ‖g k‖²)) • g t)` on arbitrary convex `K ⊆ H`
   (including unbounded `K = univ`, `[mcmahan2017]`).
3. `adagrad_coord_regret_le`: coordinate-wise diagonal AdaGrad regret bound on `Fin d → ℝ`
   derived from the actual per-coordinate projected iterates (`[duchi2011]`).
4. `dynamic_regret_proximal_ftrl_le` and `dynamic_regret_tuned_sqrt_le`: dynamic regret
   `O((D² + D P_T) / η + η ∑ ‖g_t‖²)` and tuned `O(√(T (1 + P_T)))` against arbitrary comparator
   trajectories `u : ℕ → H` with path length `P_T = ∑_{t < T} ‖u (t + 1) - u t‖` on arbitrary real
   Hilbert spaces `H` (`[zinkevich2003]`).
-/

@[expose] public section

open Finset Set
open scoped InnerProductSpace

namespace OptimizationDynamics.Game

section Helpers

/-- Elementary AdaGrad telescoping bound: for `a k ≥ 0` and `δ > 0`,
`∑_{k < T} a k / √(δ² + ∑_{j ≤ k} a j) ≤ 2 * (√(δ² + ∑_{k < T} a k) - δ)`. -/
private lemma adagrad_sum_div_sqrt_le {a : ℕ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (ha : ∀ k, 0 ≤ a k) (T : ℕ) :
    ∑ k ∈ range T, a k / Real.sqrt (δ ^ 2 + ∑ j ∈ range (k + 1), a j) ≤
      2 * (Real.sqrt (δ ^ 2 + ∑ j ∈ range T, a j) - δ) := by
  induction T with
  | zero => simp [Real.sqrt_sq hδ.le]
  | succ n ih =>
    rw [Finset.sum_range_succ]
    set S_prev : ℝ := δ ^ 2 + ∑ j ∈ range n, a j
    set S_curr : ℝ := δ ^ 2 + ∑ j ∈ range (n + 1), a j
    have hS_eq : S_curr = S_prev + a n := by
      dsimp only [S_curr, S_prev]; rw [Finset.sum_range_succ]; ring
    have hprev_pos : 0 < S_prev :=
      add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ) (Finset.sum_nonneg fun j _ ↦ ha j)
    have hcurr_pos : 0 < S_curr := by linarith [ha n]
    have hsq_prev : Real.sqrt S_prev ^ 2 = S_prev := Real.sq_sqrt hprev_pos.le
    have hsq_curr : Real.sqrt S_curr ^ 2 = S_curr := Real.sq_sqrt hcurr_pos.le
    have hstep : a n / Real.sqrt S_curr ≤ 2 * (Real.sqrt S_curr - Real.sqrt S_prev) := by
      rw [div_le_iff₀ (Real.sqrt_pos.mpr hcurr_pos)]
      have hle : Real.sqrt S_prev ≤ Real.sqrt S_curr := Real.sqrt_le_sqrt (by linarith [ha n])
      nlinarith [sq_nonneg (Real.sqrt S_curr - Real.sqrt S_prev), hsq_prev, hsq_curr, hS_eq]
    have hcurr_def : S_curr = δ ^ 2 + ∑ j ∈ range (n + 1), a j := rfl
    linarith [ih, hstep, hcurr_def]

/-- Telescoping identity for `∑_{k < T} (s k - s (k + 1)) = s 0 - s T`. -/
private lemma sum_sub_succ_eq (s : ℕ → ℝ) (T : ℕ) :
    ∑ k ∈ range T, (s k - s (k + 1)) = s 0 - s T := by
  induction T with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih]; ring

/-- Mirror map associated to `(1 / 2) * ‖x‖²` on any `K ⊆ H` equipped with a metric projection. -/
noncomputable def euclidMirrorMap {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {K : Set H} {proj : H → H} (hproj : IsMetricProjection K proj) :
    MirrorMapOn H K where
  regularizer x := (1 / 2 : ℝ) * ‖x‖ ^ 2
  choice y := proj ((InnerProductSpace.toDual ℝ H).symm y)
  choice_mem y := hproj.mem _
  le_choice y p hp := by
    set v : H := (InnerProductSpace.toDual ℝ H).symm y
    set q : H := proj v
    have hvi : ⟪v - q, p - q⟫_ℝ ≤ 0 := hproj.inner_sub_apply_le_zero v hp
    have hyp : y p = ⟪v, p⟫_ℝ := by simp [v]
    have hyq : y q = ⟪v, q⟫_ℝ := by simp [v]
    have hnorm : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := norm_sub_sq_real p q
    have hid : (⟪v, q⟫_ℝ - (1 / 2 : ℝ) * ‖q‖ ^ 2) - (⟪v, p⟫_ℝ - (1 / 2 : ℝ) * ‖p‖ ^ 2) =
        (1 / 2 : ℝ) * ‖p - q‖ ^ 2 - ⟪v - q, p - q⟫_ℝ := by
      rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
        real_inner_comm q p]
      ring
    rw [hyp, hyq]
    linarith [sq_nonneg ‖p - q‖]

/-- `euclidMirrorMap` has `(1 / 2)`-quadratic Fenchel coupling on `K`. -/
@[folklore, nolint taxonomy]
lemma isQuadraticFenchelCoupling_euclidMirrorMap {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {K : Set H} {proj : H → H}
    (hproj : IsMetricProjection K proj) :
    IsQuadraticFenchelCoupling (euclidMirrorMap hproj) (1 / 2) := by
  intro p hp y
  set v : H := (InnerProductSpace.toDual ℝ H).symm y
  set q : H := proj v
  have hvi : ⟪v - q, p - q⟫_ℝ ≤ 0 := hproj.inner_sub_apply_le_zero v hp
  have hyp : y p = ⟪v, p⟫_ℝ := by simp [v]
  have hyq : y q = ⟪v, q⟫_ℝ := by simp [v]
  have hnorm : ‖p - q‖ ^ 2 = ‖p‖ ^ 2 - 2 * ⟪p, q⟫_ℝ + ‖q‖ ^ 2 := norm_sub_sq_real p q
  change (1 / 2 : ℝ) * ‖p - q‖ ^ 2 ≤
    (1 / 2 : ℝ) * ‖p‖ ^ 2 + (y q - (1 / 2 : ℝ) * ‖q‖ ^ 2) - y p
  rw [hyp, hyq]
  have hid : (1 / 2 : ℝ) * ‖p‖ ^ 2 + (⟪v, q⟫_ℝ - (1 / 2 : ℝ) * ‖q‖ ^ 2) - ⟪v, p⟫_ℝ =
      (1 / 2 : ℝ) * ‖p - q‖ ^ 2 - ⟪v - q, p - q⟫_ℝ := by
    rw [hnorm, inner_sub_left, inner_sub_right, inner_sub_right, real_inner_self_eq_norm_sq,
      real_inner_comm q p]
    ring
  linarith

end Helpers

section UnboundedAndAdaGrad

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Unbounded-domain strongly convex linearized FTRL regret bound** `[mcmahan2017]`:
on an arbitrary real Hilbert space `H` (with NO boundedness or compactness of `K = univ`),
the unconstrained linearized FTRL iterates `x_t = - μ⁻¹ • ∑_{k < t} g_k` satisfy, for EVERY
comparator `u ∈ H` and every horizon `T : ℕ`,
`∑_{t < T} ⟪g_t, x_t - u⟫_ℝ ≤ (μ / 2) * ‖u‖² + (1 / (2 * μ)) * ∑_{t < T} ‖g_t‖²`.
This statement differs from `[mcmahan2017]` by giving the explicit unconstrained Hilbert-space
constant-regularization bound via the exact Euclidean Fenchel coupling identity. -/
@[main_result, cite mcmahan2017 "Theorem 1, proximal/unbounded FTRL regret bound"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem unbounded_ftrl_strong_convex_regret_le {μ : ℝ} (hμ : 0 < μ)
    (g : ℕ → H) (u : H) (T : ℕ) :
    let x : ℕ → H := fun t ↦ -(μ⁻¹) • ∑ k ∈ range t, g k
    ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ ≤
      (μ / 2) * ‖u‖ ^ 2 + (1 / (2 * μ)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  intro x
  let S : ℕ → H := fun t ↦ ∑ k ∈ range t, g k
  have hS_succ : ∀ t, S (t + 1) = S t + g t := fun t ↦ Finset.sum_range_succ g t
  have hstep : ∀ t, ⟪g t, x t⟫_ℝ ≤
      (1 / (2 * μ)) * (‖S t‖ ^ 2 - ‖S (t + 1)‖ ^ 2) + (1 / (2 * μ)) * ‖g t‖ ^ 2 := by
    intro t
    have hnorm : ‖S (t + 1)‖ ^ 2 = ‖S t‖ ^ 2 + 2 * ⟪S t, g t⟫_ℝ + ‖g t‖ ^ 2 := by
      rw [hS_succ, norm_add_sq_real]
    have hgx : ⟪g t, x t⟫_ℝ = -(μ⁻¹) * ⟪S t, g t⟫_ℝ := by
      dsimp only [x]; rw [real_inner_smul_right, real_inner_comm (g t) (S t)]
    rw [hgx, hnorm]
    have hμne : μ ≠ 0 := hμ.ne'
    have heq : (1 / (2 * μ)) * (‖S t‖ ^ 2 - (‖S t‖ ^ 2 + 2 * ⟪S t, g t⟫_ℝ + ‖g t‖ ^ 2)) +
        (1 / (2 * μ)) * ‖g t‖ ^ 2 = -(μ⁻¹) * ⟪S t, g t⟫_ℝ := by
      field_simp; ring
    linarith
  have hsum_x : ∑ t ∈ range T, ⟪g t, x t⟫_ℝ ≤
      -(1 / (2 * μ)) * ‖S T‖ ^ 2 + (1 / (2 * μ)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
    calc ∑ t ∈ range T, ⟪g t, x t⟫_ℝ
        ≤ ∑ t ∈ range T, ((1 / (2 * μ)) * (‖S t‖ ^ 2 - ‖S (t + 1)‖ ^ 2) +
            (1 / (2 * μ)) * ‖g t‖ ^ 2) := Finset.sum_le_sum fun t _ ↦ hstep t
      _ = (1 / (2 * μ)) * (∑ t ∈ range T, (‖S t‖ ^ 2 - ‖S (t + 1)‖ ^ 2)) +
            (1 / (2 * μ)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = -(1 / (2 * μ)) * ‖S T‖ ^ 2 + (1 / (2 * μ)) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
          rw [sum_sub_succ_eq (fun t ↦ ‖S t‖ ^ 2) T]
          simp [S]
  have hsum_u : ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ =
      ∑ t ∈ range T, ⟪g t, x t⟫_ℝ - ⟪S T, u⟫_ℝ := by
    have hu : ∑ t ∈ range T, ⟪g t, u⟫_ℝ = ⟪S T, u⟫_ℝ := (sum_inner (range T) g u).symm
    rw [← hu, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun t _ ↦ inner_sub_right (g t) (x t) u
  have hcs : -⟪S T, u⟫_ℝ ≤ (1 / (2 * μ)) * ‖S T‖ ^ 2 + (μ / 2) * ‖u‖ ^ 2 := by
    have h1 := neg_le_abs ⟪S T, u⟫_ℝ
    have h2 : |⟪S T, u⟫_ℝ| ≤ ‖S T‖ * ‖u‖ := abs_real_inner_le_norm (S T) u
    have hsq : 0 ≤ (‖S T‖ - μ * ‖u‖) ^ 2 := sq_nonneg _
    have hdiv : ‖S T‖ * ‖u‖ ≤ (1 / (2 * μ)) * ‖S T‖ ^ 2 + (μ / 2) * ‖u‖ ^ 2 := by
      rw [show (1 / (2 * μ)) * ‖S T‖ ^ 2 + (μ / 2) * ‖u‖ ^ 2 =
          (‖S T‖ ^ 2 + μ ^ 2 * ‖u‖ ^ 2) / (2 * μ) by field_simp [hμ.ne']]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  linarith

/-- One-step projected subgradient distance inequality (local helper). -/
private lemma ftrl_proj_step_le {K : Set H} {proj : H → H} {x x1 g u : H} {η : ℝ}
    (hproj : IsMetricProjection K proj) (hu : u ∈ K) (hη : 0 ≤ η)
    (hx1 : x1 = proj (x - η • g)) :
    2 * η * ⟪g, x - u⟫_ℝ ≤ ‖x - u‖ ^ 2 - ‖x1 - u‖ ^ 2 + η ^ 2 * ‖g‖ ^ 2 := by
  have h1 : ‖x1 - u‖ ≤ ‖(x - u) - η • g‖ := by
    have hp := hproj.norm_sub_le (x - η • g) u
    rw [← hx1, hproj.apply_of_mem hu, show (x - η • g) - u = (x - u) - η • g by abel] at hp
    exact hp
  have hsq : ‖x1 - u‖ ^ 2 ≤ ‖x - u‖ ^ 2 - 2 * (η * ⟪x - u, g⟫_ℝ) + η ^ 2 * ‖g‖ ^ 2 := by
    calc ‖x1 - u‖ ^ 2 ≤ ‖(x - u) - η • g‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = ‖x - u‖ ^ 2 - 2 * (η * ⟪x - u, g⟫_ℝ) + η ^ 2 * ‖g‖ ^ 2 := by
          rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hη, mul_pow]
  rw [real_inner_comm g (x - u)] at hsq
  linarith

/-- **AdaGrad-Norm adaptive proximal FTRL regret bound** `[mcmahan2017]`:
on an arbitrary real Hilbert space `H` and any convex set `K ⊆ H` with metric projection `proj`
(including unbounded `K = univ`), the adaptive projected iteration
`x (t + 1) = proj (x t - η_t • g t)` with `η_t = η / √(δ² + ∑_{k ≤ t} ‖g k‖²)` (`η > 0, δ > 0`)
achieves data-dependent regret
`∑_{t < T} ⟪g t, x t - u⟫_ℝ ≤ (D² / (2 * η) + η) * √(δ² + ∑_{t < T} ‖g t‖²)`
for every `u ∈ K` whenever `∀ t ≤ T, ‖x t - u‖ ≤ D` (no boundedness of `K` required).
This statement differs from `[mcmahan2017]` by deriving the exact AdaGrad-Norm bound directly
from the projected proximal iterates on arbitrary real Hilbert spaces. -/
@[main_result, cite mcmahan2017 "Section 3, AdaGrad-Norm adaptive FTRL regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem adaGradNorm_proximal_ftrl_regret_le {K : Set H} {proj : H → H}
    {x g : ℕ → H} {η δ D : ℝ} {u : H} {T : ℕ}
    (hproj : IsMetricProjection K proj) (hu : u ∈ K)
    (hη : 0 < η) (hδ : 0 < δ)
    (hD : ∀ t ≤ T, ‖x t - u‖ ≤ D)
    (hstep : ∀ t < T, x (t + 1) =
      proj (x t - (η / Real.sqrt (δ ^ 2 + ∑ k ∈ range (t + 1), ‖g k‖ ^ 2)) • g t)) :
    ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ ≤
      (D ^ 2 / (2 * η) + η) * Real.sqrt (δ ^ 2 + ∑ k ∈ range T, ‖g k‖ ^ 2) := by
  let G : ℕ → ℝ := fun t ↦ Real.sqrt (δ ^ 2 + ∑ k ∈ range t, ‖g k‖ ^ 2)
  let s : ℕ → ℝ := fun t ↦ η / G t
  have hG_pos : ∀ t, 0 < G t := fun t ↦
    Real.sqrt_pos.mpr (add_pos_of_pos_of_nonneg (sq_pos_of_pos hδ)
      (Finset.sum_nonneg fun k _ ↦ sq_nonneg ‖g k‖))
  have hs_pos : ∀ t, 0 < s t := fun t ↦ div_pos hη (hG_pos t)
  have hG_mono : ∀ t, G t ≤ G (t + 1) := fun t ↦
    Real.sqrt_le_sqrt (by rw [Finset.sum_range_succ]; linarith [sq_nonneg ‖g t‖])
  have hsum_step : ∀ t < T, ⟪g t, x t - u⟫_ℝ ≤
      (G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) +
        (η / 2) * (‖g t‖ ^ 2 / G (t + 1)) := by
    intro t ht
    have hbase := ftrl_proj_step_le hproj hu (hs_pos (t + 1)).le (hstep t ht)
    have hmul := mul_le_mul_of_nonneg_left hbase (by positivity : 0 ≤ (2 * s (t + 1))⁻¹)
    have hne : s (t + 1) ≠ 0 := (hs_pos (t + 1)).ne'
    have hGne : G (t + 1) ≠ 0 := (hG_pos (t + 1)).ne'
    have hlhs : (2 * s (t + 1))⁻¹ * (2 * s (t + 1) * ⟪g t, x t - u⟫_ℝ) = ⟪g t, x t - u⟫_ℝ := by
      field_simp
    have hrhs : (2 * s (t + 1))⁻¹ *
        (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2 + s (t + 1) ^ 2 * ‖g t‖ ^ 2) =
        (G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) +
          (η / 2) * (‖g t‖ ^ 2 / G (t + 1)) := by
      dsimp only [s]; field_simp [hη.ne', hGne]
    linarith
  have hdist_sum : ∑ t ∈ range T, (G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) ≤
      (D ^ 2 / (2 * η)) * G T := by
    cases T with
    | zero => simp only [range_zero, sum_empty]; positivity
    | succ n =>
      have hre : ∀ m : ℕ, ∑ t ∈ range (m + 1), G (t + 1) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) =
          G 1 * ‖x 0 - u‖ ^ 2 - G (m + 1) * ‖x (m + 1) - u‖ ^ 2 +
            ∑ t ∈ range m, (G (t + 2) - G (t + 1)) * ‖x (t + 1) - u‖ ^ 2 := by
        intro m; induction m with
        | zero => simp; ring
        | succ m ih =>
          rw [Finset.sum_range_succ, ih, Finset.sum_range_succ]
          ring
      have hre_n := hre n
      have hD_sq : ∀ t ≤ n + 1, ‖x t - u‖ ^ 2 ≤ D ^ 2 := fun t ht ↦
        pow_le_pow_left₀ (norm_nonneg _) (hD t ht) 2
      have hbd1 : G 1 * ‖x 0 - u‖ ^ 2 ≤ G 1 * D ^ 2 :=
        mul_le_mul_of_nonneg_left (hD_sq 0 (Nat.zero_le _)) (hG_pos 1).le
      have hbd2 : ∑ t ∈ range n, (G (t + 2) - G (t + 1)) * ‖x (t + 1) - u‖ ^ 2 ≤
          ∑ t ∈ range n, (G (t + 2) - G (t + 1)) * D ^ 2 :=
        Finset.sum_le_sum fun t ht ↦
          mul_le_mul_of_nonneg_left (hD_sq (t + 1) (by
            have := Finset.mem_range.mp ht; omega)) (sub_nonneg.mpr (hG_mono (t + 1)))
      have htel : ∑ t ∈ range n, (G (t + 2) - G (t + 1)) = G (n + 1) - G 1 := by
        have := sum_sub_succ_eq (fun t ↦ G (t + 1)) n
        have hsum_neg : ∑ t ∈ range n, (G (t + 2) - G (t + 1)) =
            - ∑ t ∈ range n, (G (t + 1) - G (t + 2)) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun _ _ ↦ by ring
        linarith
      have htot : ∑ t ∈ range (n + 1), G (t + 1) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) ≤
          D ^ 2 * G (n + 1) := by
        rw [← Finset.sum_mul, htel] at hbd2
        have hnn : 0 ≤ G (n + 1) * ‖x (n + 1) - u‖ ^ 2 := by
          exact mul_nonneg (hG_pos (n + 1)).le (sq_nonneg _)
        linarith
      calc ∑ t ∈ range (n + 1), (G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2)
          = (2 * η)⁻¹ * ∑ t ∈ range (n + 1), G (t + 1) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ (2 * η)⁻¹ * (D ^ 2 * G (n + 1)) :=
            mul_le_mul_of_nonneg_left htot (by positivity)
        _ = (D ^ 2 / (2 * η)) * G (n + 1) := by ring
  have hgrad_sum : ∑ t ∈ range T, (η / 2) * (‖g t‖ ^ 2 / G (t + 1)) ≤ η * G T := by
    have hada := adagrad_sum_div_sqrt_le (a := fun k ↦ ‖g k‖ ^ 2) hδ (fun _ ↦ sq_nonneg _) T
    rw [← Finset.mul_sum]
    calc (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 / G (t + 1)
        ≤ (η / 2) * (2 * (G T - δ)) := mul_le_mul_of_nonneg_left hada (by positivity)
      _ = η * (G T - δ) := by ring
      _ ≤ η * G T := by nlinarith
  calc ∑ t ∈ range T, ⟪g t, x t - u⟫_ℝ
      ≤ ∑ t ∈ range T, ((G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) +
          (η / 2) * (‖g t‖ ^ 2 / G (t + 1))) :=
        Finset.sum_le_sum fun t ht ↦ hsum_step t (Finset.mem_range.mp ht)
    _ = ∑ t ∈ range T, (G (t + 1) / (2 * η)) * (‖x t - u‖ ^ 2 - ‖x (t + 1) - u‖ ^ 2) +
          ∑ t ∈ range T, (η / 2) * (‖g t‖ ^ 2 / G (t + 1)) := Finset.sum_add_distrib
    _ ≤ (D ^ 2 / (2 * η)) * G T + η * G T := add_le_add hdist_sum hgrad_sum
    _ = (D ^ 2 / (2 * η) + η) * G T := by ring

/-- **Coordinate-wise diagonal AdaGrad regret bound** `[duchi2011]`:
on `Fin d → ℝ`, running coordinate-wise projected AdaGrad
`x (t + 1) i = proj i (x t i - (η / √(δ² + ∑_{k ≤ t} (g k i)²)) * g t i)` yields the
per-coordinate adaptive regret bound
`∑_{t < T} ∑_i g t i * (x t i - u i) ≤ ∑_i (D i ^ 2 / (2 * η) + η) * √(δ² + ∑_{t < T} (g t i)²)`.
This statement differs from `[duchi2011]` by deriving the bound from the exact per-coordinate
projected AdaGrad recursion on arbitrary product intervals in `Fin d → ℝ`. -/
@[main_result, cite duchi2011 "Theorem 5, diagonal AdaGrad regret bound" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem adagrad_coord_regret_le {d : ℕ} {K : Fin d → Set ℝ} {proj : Fin d → ℝ → ℝ}
    {x g : ℕ → Fin d → ℝ} {η δ : ℝ} {D u : Fin d → ℝ} {T : ℕ}
    (hproj : ∀ i, IsMetricProjection (K i) (proj i))
    (hu : ∀ i, u i ∈ K i)
    (hη : 0 < η) (hδ : 0 < δ)
    (hD : ∀ i, ∀ t ≤ T, |x t i - u i| ≤ D i)
    (hstep : ∀ i, ∀ t < T, x (t + 1) i =
      proj i (x t i - (η / Real.sqrt (δ ^ 2 + ∑ k ∈ range (t + 1), (g k i) ^ 2)) * g t i)) :
    ∑ t ∈ range T, ∑ i : Fin d, g t i * (x t i - u i) ≤
      ∑ i : Fin d, (D i ^ 2 / (2 * η) + η) *
        Real.sqrt (δ ^ 2 + ∑ k ∈ range T, (g k i) ^ 2) := by
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := adaGradNorm_proximal_ftrl_regret_le (H := ℝ) (hproj i) (hu i) hη hδ
    (x := fun t ↦ x t i) (g := fun t ↦ g t i) (D := D i) (u := u i) (T := T)
    (fun t ht ↦ by simpa [Real.norm_eq_abs] using hD i t ht)
    (fun t ht ↦ by simpa [Real.norm_eq_abs, sq_abs, smul_eq_mul] using hstep i t ht)
  simpa [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs, mul_comm] using h1

end UnboundedAndAdaGrad

section DynamicRegret

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Dynamic-regret bound for proximal FTRL / online projected gradient** `[zinkevich2003]`:
on an arbitrary real Hilbert space `H` and any convex set `K ⊆ H` with metric projection `proj`,
the iterates `x (t + 1) = proj (x t - η • g t)` (`η > 0`) satisfy, against ANY comparator
trajectory `u : ℕ → H` (`∀ t ≤ T, u t ∈ K`) with path length
`P_T = ∑_{t < T} ‖u (t + 1) - u t‖` and `∀ t ≤ T, ‖x t - u t‖ ≤ D`:
`∑_{t < T} ⟪g t, x t - u t⟫_ℝ ≤ (‖x 0 - u 0‖² + 2 * D * P_T)/(2 * η) + (η/2) * ∑_{t < T} ‖g t‖²`.
This statement differs from `[zinkevich2003]` by proving the exact dynamic-regret inequality
with arbitrary comparator path length on arbitrary real Hilbert spaces. -/
@[main_result, cite zinkevich2003 "Theorem 2, dynamic regret of online projected gradient"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem dynamic_regret_proximal_ftrl_le {K : Set H} {proj : H → H}
    {x g u : ℕ → H} {η D : ℝ} {T : ℕ}
    (hproj : IsMetricProjection K proj)
    (hu : ∀ t ≤ T, u t ∈ K) (hη : 0 < η)
    (hD : ∀ t ≤ T, ‖x t - u t‖ ≤ D)
    (hstep : ∀ t < T, x (t + 1) = proj (x t - η • g t)) :
    ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ ≤
      (‖x 0 - u 0‖ ^ 2 + 2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖) / (2 * η) +
        (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  have hstep_dyn : ∀ t < T,
      2 * η * ⟪g t, x t - u t⟫_ℝ ≤
        (‖x t - u t‖ ^ 2 - ‖x (t + 1) - u (t + 1)‖ ^ 2) +
          2 * D * ‖u (t + 1) - u t‖ + η ^ 2 * ‖g t‖ ^ 2 := by
    intro t ht
    have hbase := ftrl_proj_step_le hproj (hu t ht.le) hη.le (hstep t ht)
    have hshift : ‖x (t + 1) - u (t + 1)‖ ^ 2 - ‖x (t + 1) - u t‖ ^ 2 ≤
        2 * D * ‖u (t + 1) - u t‖ := by
      set a : H := x (t + 1) - u (t + 1)
      set b : H := u (t + 1) - u t
      have hab : x (t + 1) - u t = a + b := by dsimp only [a, b]; abel
      rw [hab, norm_add_sq_real]
      have hcs : -⟪a, b⟫_ℝ ≤ ‖a‖ * ‖b‖ := (neg_le_abs _).trans (abs_real_inner_le_norm a b)
      have hD1 : ‖a‖ ≤ D := hD (t + 1) ht
      nlinarith [sq_nonneg ‖b‖, norm_nonneg b]
    linarith
  have hsum : 2 * η * ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ ≤
      ‖x 0 - u 0‖ ^ 2 + 2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖ +
        η ^ 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
    calc 2 * η * ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ
        = ∑ t ∈ range T, 2 * η * ⟪g t, x t - u t⟫_ℝ := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ range T, ((‖x t - u t‖ ^ 2 - ‖x (t + 1) - u (t + 1)‖ ^ 2) +
            2 * D * ‖u (t + 1) - u t‖ + η ^ 2 * ‖g t‖ ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ hstep_dyn t (Finset.mem_range.mp ht)
      _ = (‖x 0 - u 0‖ ^ 2 - ‖x T - u T‖ ^ 2) +
            2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖ +
            η ^ 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
            sum_sub_succ_eq (fun t ↦ ‖x t - u t‖ ^ 2) T,
            ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ‖x 0 - u 0‖ ^ 2 + 2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖ +
            η ^ 2 * ∑ t ∈ range T, ‖g t‖ ^ 2 := by linarith [sq_nonneg ‖x T - u T‖]
  have hdiv := div_le_div_of_nonneg_right hsum (by positivity : 0 ≤ 2 * η)
  have hlhs : (2 * η * ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ) / (2 * η) =
      ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ := by field_simp [hη.ne']
  have hrhs : (‖x 0 - u 0‖ ^ 2 + 2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖ +
      η ^ 2 * ∑ t ∈ range T, ‖g t‖ ^ 2) / (2 * η) =
      (‖x 0 - u 0‖ ^ 2 + 2 * D * ∑ t ∈ range T, ‖u (t + 1) - u t‖) / (2 * η) +
        (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by field_simp [hη.ne']
  linarith

/-- **Tuned `O(√(T (1 + P_T)))` dynamic regret** `[zinkevich2003]`:
with `η = √((D² + 2 D P_T) / (G² T))` on an arbitrary real Hilbert space `H`, assuming `‖g t‖ ≤ G`
and `‖x t - u t‖ ≤ D` for all `t ≤ T`, the projected iteration achieves dynamic regret
`∑_{t < T} ⟪g t, x t - u t⟫_ℝ ≤ G * √(T * (D² + 2 * D * P_T))`.
This statement differs from `[zinkevich2003]` by giving the exact closed-form tuned
path-length-dependent dynamic-regret bound on arbitrary real Hilbert spaces. -/
@[main_result, cite zinkevich2003 "Corollary, tuned O(sqrt(T(1 + P_T))) dynamic regret"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem dynamic_regret_tuned_sqrt_le {K : Set H} {proj : H → H}
    {x g u : ℕ → H} {D G : ℝ} {T : ℕ}
    (hproj : IsMetricProjection K proj)
    (hu : ∀ t ≤ T, u t ∈ K) (hT : 0 < T) (hD_pos : 0 < D) (hG_pos : 0 < G)
    (hD : ∀ t ≤ T, ‖x t - u t‖ ≤ D)
    (hg : ∀ t < T, ‖g t‖ ≤ G)
    (hstep : ∀ t < T, x (t + 1) = proj (x t -
      Real.sqrt ((D ^ 2 + 2 * D * ∑ k ∈ range T, ‖u (k + 1) - u k‖) / (G ^ 2 * (T : ℝ))) • g t)) :
    ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ ≤
      G * Real.sqrt ((T : ℝ) * (D ^ 2 + 2 * D * ∑ k ∈ range T, ‖u (k + 1) - u k‖)) := by
  set P_T : ℝ := ∑ k ∈ range T, ‖u (k + 1) - u k‖
  set A : ℝ := D ^ 2 + 2 * D * P_T
  have hP_nn : 0 ≤ P_T := Finset.sum_nonneg fun k _ ↦ norm_nonneg _
  have hA_pos : 0 < A := add_pos_of_pos_of_nonneg (sq_pos_of_pos hD_pos) (by positivity)
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  set η : ℝ := Real.sqrt (A / (G ^ 2 * (T : ℝ)))
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hbase := dynamic_regret_proximal_ftrl_le hproj hu hη_pos hD hstep
  have h0_le : ‖x 0 - u 0‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hD 0 (Nat.zero_le _)) 2
  have hg_sum : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ G ^ 2 * (T : ℝ) := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ range T, G ^ 2 :=
          Finset.sum_le_sum fun t ht ↦
            pow_le_pow_left₀ (norm_nonneg _) (hg t (Finset.mem_range.mp ht)) 2
      _ = G ^ 2 * (T : ℝ) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_comm]
  have hbound : ∑ t ∈ range T, ⟪g t, x t - u t⟫_ℝ ≤ A / (2 * η) + (η / 2) * (G ^ 2 * (T : ℝ)) := by
    have h1 : (‖x 0 - u 0‖ ^ 2 + 2 * D * P_T) / (2 * η) ≤ A / (2 * η) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have h2 : (η / 2) * ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ (η / 2) * (G ^ 2 * (T : ℝ)) :=
      mul_le_mul_of_nonneg_left hg_sum (by positivity)
    linarith
  have hη_sq : η ^ 2 = A / (G ^ 2 * (T : ℝ)) := Real.sq_sqrt (by positivity)
  have heq : A / (2 * η) + (η / 2) * (G ^ 2 * (T : ℝ)) = G * Real.sqrt ((T : ℝ) * A) := by
    have hsq_rhs : (G * Real.sqrt ((T : ℝ) * A)) ^ 2 = G ^ 2 * (T : ℝ) * A := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
    have hmul : η * (G * Real.sqrt ((T : ℝ) * A)) = A := by
      apply le_antisymm
      · exact le_of_sq_le_sq (by
          rw [mul_pow, hη_sq, hsq_rhs]; field_simp [hG_pos.ne', hT_pos.ne']; rfl) (by positivity)
      · exact le_of_sq_le_sq (by
          rw [mul_pow, hη_sq, hsq_rhs]; field_simp [hG_pos.ne', hT_pos.ne']; rfl) (by positivity)
    have hmul2 : η ^ 2 * (G ^ 2 * (T : ℝ)) = A := by rw [hη_sq]; field_simp [hG_pos.ne', hT_pos.ne']
    have hmul3 : η * (G * Real.sqrt ((T : ℝ) * A)) = A := hmul
    field_simp [hη_pos.ne']
    rw [show A + η ^ 2 * G ^ 2 * (T : ℝ) = 2 * A by linarith,
      show 2 * η * G * Real.sqrt (A * (T : ℝ)) = 2 * A by rw [mul_comm A (T : ℝ)]; linarith]
  linarith

end DynamicRegret

end OptimizationDynamics.Game
