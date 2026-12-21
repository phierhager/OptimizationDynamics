/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Game.ZeroSum
import OptimizationDynamics.Game.Bilinear

/-!
# Convergence of General FTRL, Optimistic FTRL, and Dual Averaging

This file formalizes regret and game-convergence bounds for follow-the-regularized-leader (FTRL),
optimistic FTRL, and anytime dual averaging (`11.10`–`11.12`):

* `11.10` General FTRL dynamics:
  * `followTheLeader_regret_le`: Be-The-Leader lemma for arbitrary sequential objectives.
  * `generalFTRL_regret_le`: telescoping regret bound for time-varying nondecreasing regularizers
    `R_t ≤ R_{t+1}` and general losses (`[mcmahan2011]`).
  * `linearizedFTRL_regret_le` and `linearizedFTRL_sqrt_regret_le`: finite-horizon `O(√T)`
    regret for `linearizedFTRL` under quadratic Fenchel coupling.
* `11.11` Optimistic FTRL regret bounds:
  * `optimisticFTRL_rvu_regret_le`: Regret bounded by Variation in Utilities (RVU) with explicit
    `- c / (4 η) ∑ ‖x_{t+1} - x_t‖²` negative stability term (`[rakhlin2013]`).
  * `optimisticFTRL_regret_le` and `optimisticFTRL_variation_regret_le`: tight predictable and
    gradient-variation regret bounds.
  * `optimisticFTRL_bilinear_ergodic_rate`: `O(1/T)` ergodic duality-gap rate for two-player
    simultaneous optimistic FTRL self-play in a bilinear zero-sum game.
* `11.12` Dual averaging:
  * `dualAveraging_regret_le`: regret bound for `anytimeDualAveraging` with arbitrary
    nonincreasing step sizes `η_t` (`[xiao2010]`).
  * `dualAveraging_anytime_sqrt_regret_le`: `O(√T)` anytime regret with `η_t = α / √(t + 1)`
    without advance knowledge of the horizon `T`.
  * `simplexEntropyDualAveraging_regret_le`: `O(√(T log |ι|))` anytime regret for entropic
    dual averaging on the probability simplex (`[nesterov2013]`).
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

namespace Game

section GeneralFTRL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma followTheLeader_be_the_leader {ϕ : ℕ → E → ℝ} {x : ℕ → E}
    (hx : ∀ t, x t ∈ K)
    (hmin : ∀ t, ∀ u ∈ K, ∑ k ∈ range t, ϕ k (x t) ≤ ∑ k ∈ range t, ϕ k u)
    (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, ϕ t (x (t + 1)) ≤ ∑ t ∈ range T, ϕ t u := by
  induction T generalizing u with
  | zero => simp
  | succ T ih =>
    have hprev := ih (hx (T + 1))
    have hT := hmin (T + 1) u hu
    rw [sum_range_succ] at hT ⊢
    linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **Be-The-Leader / FTL regret lemma.** If `x t ∈ K` minimizes `u ↦ ∑_{k < t} ϕ_k(u)` over `K`
for every `t`, then the cumulative regret against any comparator `u ∈ K` is at most the sum of
one-step lookahead differences `ϕ_t(x_t) - ϕ_t(x_{t+1})` ([mcmahan2011], Lemma 1). -/
@[main_result, cite mcmahan2011 "Lemma 1 (Be-The-Leader)" (relation := exact),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem followTheLeader_regret_le {ϕ : ℕ → E → ℝ} {x : ℕ → E}
    (hx : ∀ t, x t ∈ K)
    (hmin : ∀ t, ∀ u ∈ K, ∑ k ∈ range t, ϕ k (x t) ≤ ∑ k ∈ range t, ϕ k u)
    (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, ϕ t (x t) - ∑ t ∈ range T, ϕ t u ≤
      ∑ t ∈ range T, (ϕ t (x t) - ϕ t (x (t + 1))) := by
  have hbtl := followTheLeader_be_the_leader hx hmin T hu
  rw [sum_sub_distrib]
  linarith

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma sum_ftrlShift_eq (R : ℕ → E → ℝ) (f : ℕ → E → ℝ) (t : ℕ) (u : E) :
    ∑ k ∈ range (t + 1), (match k with
      | 0 => R 0 u
      | k + 1 => R (k + 1) u - R k u + f k u) = R t u + ∑ k ∈ range t, f k u := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ, ih, sum_range_succ]
    ring

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
/-- **General FTRL regret bound** for time-varying nondecreasing regularizers `R_t ≤ R_{t+1}` and
arbitrary loss functions `f_t`. If `x_t ∈ K` minimizes `R_t(u) + ∑_{k < t} f_k(u)` over `K` at
every round, then for every horizon `T` and comparator `u ∈ K`,
`∑_{t < T} (f_t(x_t) - f_t(u)) ≤ R_T(u) - R_0(x_0) + ∑_{t < T} (f_t(x_t) - f_t(x_{t+1}))`
([mcmahan2011], Theorem 1). -/
@[main_result, cite mcmahan2011 "Theorem 1 (General FTRL telescoping bound)"
    (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem generalFTRL_regret_le {R f : ℕ → E → ℝ} {x : ℕ → E}
    (hx : ∀ t, x t ∈ K)
    (hR : ∀ t, ∀ u ∈ K, R t u ≤ R (t + 1) u)
    (hmin : ∀ t, ∀ u ∈ K, R t (x t) + ∑ k ∈ range t, f k (x t) ≤ R t u + ∑ k ∈ range t, f k u)
    (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, f t (x t) - ∑ t ∈ range T, f t u ≤
      R T u - R 0 (x 0) + ∑ t ∈ range T, (f t (x t) - f t (x (t + 1))) := by
  let ψ : ℕ → E → ℝ := fun k u ↦ match k with
    | 0 => R 0 u
    | k + 1 => R (k + 1) u - R k u + f k u
  let y : ℕ → E := fun k ↦ match k with
    | 0 => x 0
    | k + 1 => x k
  have hy : ∀ t, y t ∈ K := by
    intro t
    cases t with
    | zero => exact hx 0
    | succ t => exact hx t
  have hminy : ∀ t, ∀ v ∈ K, ∑ k ∈ range t, ψ k (y t) ≤ ∑ k ∈ range t, ψ k v := by
    intro t v hv
    cases t with
    | zero => simp
    | succ t =>
      change ∑ k ∈ range (t + 1), ψ k (x t) ≤ ∑ k ∈ range (t + 1), ψ k v
      rw [sum_ftrlShift_eq, sum_ftrlShift_eq]
      exact hmin t v hv
  have hbtl := followTheLeader_be_the_leader hy hminy (T + 1) hu
  have hlhs : ∑ k ∈ range (T + 1), ψ k (y (k + 1)) =
      R 0 (x 0) + ∑ t ∈ range T, (R (t + 1) (x (t + 1)) - R t (x (t + 1)) + f t (x (t + 1))) := by
    rw [sum_range_succ']
    simp [y, ψ, add_comm]
  have hrhs : ∑ k ∈ range (T + 1), ψ k u = R T u + ∑ t ∈ range T, f t u :=
    sum_ftrlShift_eq R f T u
  rw [hlhs, hrhs] at hbtl
  have hreg : 0 ≤ ∑ t ∈ range T, (R (t + 1) (x (t + 1)) - R t (x (t + 1))) :=
    sum_nonneg fun t _ ↦ sub_nonneg.mpr (hR t (x (t + 1)) (hx (t + 1)))
  have hRT : R T u ≤ R (T + 1) u := hR T u hu
  have hsum : ∑ t ∈ range T, (R (t + 1) (x (t + 1)) - R t (x (t + 1)) + f t (x (t + 1))) =
      ∑ t ∈ range T, (R (t + 1) (x (t + 1)) - R t (x (t + 1))) +
        ∑ t ∈ range T, f t (x (t + 1)) :=
    sum_add_distrib
  rw [hsum] at hbtl
  rw [sum_sub_distrib]
  linarith

/-- **Linearized FTRL regret bound.** Under `c`-quadratic Fenchel coupling (`0 < c`) and constant
step size `0 < η`, `linearizedFTRL M y₀ (fun k ↦ η • g k)` satisfies
`∑_{t < T} g_t(x_t - u) ≤ F(u, y₀) / η + η / (2 c) ∑_{t < T} ‖g_t‖²`
([mcmahan2011], Section 3). -/
@[main_result, cite mcmahan2011 "Section 3 (Linearized FTRL regret bound)"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem linearizedFTRL_regret_le {M : MirrorMapOn E K} {c η : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hη : 0 < η)
    (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (linearizedFTRL M y₀ (fun k ↦ η • g k) t - u) ≤
      M.fenchelCoupling u y₀ / η + η / (2 * c) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
  let x := fun t ↦ linearizedFTRL M y₀ (fun k ↦ η • g k) t
  let R : ℕ → E → ℝ := fun _ v ↦ (M.regularizer v - y₀ v) / η
  let f : ℕ → E → ℝ := fun t v ↦ g t v
  have hx : ∀ t, x t ∈ K := fun t ↦ M.choice_mem _
  have hmin : ∀ t, ∀ v ∈ K,
      R t (x t) + ∑ k ∈ range t, f k (x t) ≤ R t v + ∑ k ∈ range t, f k v := by
    intro t v hv
    let S := dualAveragingScore y₀ (fun k ↦ η • g k) t
    have hle := M.le_choice S v hv
    have hS : S v = y₀ v - η * ∑ k ∈ range t, g k v := by
      simp [S, dualAveragingScore, mul_sum]
    have hSx : S (x t) = y₀ (x t) - η * ∑ k ∈ range t, g k (x t) := by
      simp [S, dualAveragingScore, mul_sum]
    change S v - M.regularizer v ≤ S (x t) - M.regularizer (x t) at hle
    rw [hS, hSx] at hle
    have hscaled : (M.regularizer (x t) - y₀ (x t)) + η * ∑ k ∈ range t, g k (x t) ≤
        (M.regularizer v - y₀ v) + η * ∑ k ∈ range t, g k v := by linarith
    have hdiv := div_le_div_of_nonneg_right hscaled hη.le
    simpa [R, f, add_div, mul_div_cancel_left₀ _ hη.ne'] using hdiv
  have hgen := generalFTRL_regret_le hx (fun _ _ _ ↦ le_rfl) hmin T hu
  have hfc : R T u - R 0 (x 0) = M.fenchelCoupling u y₀ / η := by
    have hx0 : x 0 = M.choice y₀ := by simp [x, linearizedFTRL, dualAveragingScore_zero]
    rw [hx0]
    simp [R, MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate]
    ring
  have hstep : ∑ t ∈ range T, (f t (x t) - f t (x (t + 1))) ≤
      η / (2 * c) * ∑ t ∈ range T, ‖g t‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    change g t (x t) - g t (x (t + 1)) ≤ η / (2 * c) * ‖g t‖ ^ 2
    rw [← map_sub]
    have hop : g t (x t - x (t + 1)) ≤ ‖g t‖ * ‖x t - x (t + 1)‖ :=
      (le_abs_self _).trans ((g t).le_opNorm (x t - x (t + 1)))
    have hdiff : dualAveragingScore y₀ (fun k ↦ η • g k) t -
        dualAveragingScore y₀ (fun k ↦ η • g k) (t + 1) = η • g t := by
      rw [dualAveragingScore_succ]
      abel
    have hlip : ‖x t - x (t + 1)‖ ≤ η * ‖g t‖ / (2 * c) := by
      have h1 := norm_choice_sub_le_of_isQuadratic hM hc
        (dualAveragingScore y₀ (fun k ↦ η • g k) t)
        (dualAveragingScore y₀ (fun k ↦ η • g k) (t + 1))
      rw [hdiff, norm_smul, Real.norm_of_nonneg hη.le] at h1
      exact h1
    have hmul : ‖g t‖ * ‖x t - x (t + 1)‖ ≤ ‖g t‖ * (η * ‖g t‖ / (2 * c)) :=
      mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    calc g t (x t - x (t + 1)) ≤ ‖g t‖ * (η * ‖g t‖ / (2 * c)) := hop.trans hmul
      _ = η / (2 * c) * ‖g t‖ ^ 2 := by ring
  have hrew : ∑ t ∈ range T, g t (x t - u) = ∑ t ∈ range T, f t (x t) - ∑ t ∈ range T, f t u := by
    simp only [f, map_sub, sum_sub_distrib]
  rw [hrew]
  linarith

/-- **Sublinear `O(√T)` regret for linearized FTRL on convex losses.** Given convex losses `f_t`
with subgradients `g_t` (`f_t(x_t) - f_t(u) ≤ g_t(x_t - u)`) bounded by `‖g_t‖ ≤ G` and
Fenchel coupling bounded by `D`, tuning `η = √(2 c D / (T G²))` gives
`∑_{t < T} (f_t(x_t) - f_t(u)) ≤ G * √(2 D T / c)` ([mcmahan2011], Section 3). -/
@[main_result, cite mcmahan2011 "Section 3 (Fixed-horizon O(sqrt T) FTRL)"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem linearizedFTRL_sqrt_regret_le {M : MirrorMapOn E K} {c D G : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hD : 0 < D) (hG : 0 < G)
    (y₀ : StrongDual ℝ E) (f : ℕ → E → ℝ) (g : ℕ → StrongDual ℝ E)
    {T : ℕ} (hT : 0 < T) {u : E} (hu : u ∈ K)
    (hsub : ∀ t < T, f t (linearizedFTRL M y₀
        (fun k ↦ Real.sqrt (2 * c * D / (T * G ^ 2)) • g k) t) - f t u ≤
      g t (linearizedFTRL M y₀
        (fun k ↦ Real.sqrt (2 * c * D / (T * G ^ 2)) • g k) t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hbound : M.fenchelCoupling u y₀ ≤ D) :
    ∑ t ∈ range T, (f t (linearizedFTRL M y₀
        (fun k ↦ Real.sqrt (2 * c * D / (T * G ^ 2)) • g k) t) - f t u) ≤
      G * Real.sqrt (2 * D * T / c) := by
  let η := Real.sqrt (2 * c * D / (T * G ^ 2))
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hη : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hlin := linearizedFTRL_regret_le hM hc hη y₀ g T hu
  have hreg : ∑ t ∈ range T,
      (f t (linearizedFTRL M y₀ (fun k ↦ η • g k) t) - f t u) ≤
      ∑ t ∈ range T, g t (linearizedFTRL M y₀ (fun k ↦ η • g k) t - u) :=
    sum_le_sum fun t ht ↦ hsub t (mem_range.mp ht)
  have hnorm_sum : ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ T * G ^ 2 := by
    calc ∑ t ∈ range T, ‖g t‖ ^ 2
        ≤ ∑ _t ∈ range T, G ^ 2 := sum_le_sum fun t ht ↦
          pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
      _ = T * G ^ 2 := by simp [nsmul_eq_mul]
  have hD_div : M.fenchelCoupling u y₀ / η ≤ D / η :=
    div_le_div_of_nonneg_right hbound hη.le
  have hstep : η / (2 * c) * ∑ t ∈ range T, ‖g t‖ ^ 2 ≤ η / (2 * c) * (T * G ^ 2) :=
    mul_le_mul_of_nonneg_left hnorm_sum (by positivity)
  have hcomb : D / η + η / (2 * c) * (T * G ^ 2) = G * Real.sqrt (2 * D * T / c) := by
    have hη_sq : η ^ 2 = 2 * c * D / (T * G ^ 2) := Real.sq_sqrt (by positivity)
    have hsq_eq : (D / η + η / (2 * c) * (T * G ^ 2)) ^ 2 =
        (G * Real.sqrt (2 * D * T / c)) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by positivity)]
      field_simp
      rw [hη_sq]
      field_simp
      ring
    have h1 : 0 ≤ D / η + η / (2 * c) * (T * G ^ 2) := by positivity
    have h2 : 0 ≤ G * Real.sqrt (2 * D * T / c) := by positivity
    nlinarith [sq_nonneg ((D / η + η / (2 * c) * (T * G ^ 2)) - G * Real.sqrt (2 * D * T / c))]
  exact (hreg.trans hlin).trans ((add_le_add hD_div hstep).trans_eq hcomb)

end GeneralFTRL

section OptimisticFTRL

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

private lemma optimisticFTRL_step_identity (M : MirrorMapOn E K) (y₀ : StrongDual ℝ E)
    (g m : ℕ → StrongDual ℝ E) (η : ℝ) (n : ℕ) :
    let y := fun k ↦ dualAveragingScore y₀ (fun i ↦ η • g i) k
    let yt := fun k ↦ y k - η • m k
    let x := fun k ↦ M.choice (yt k)
    let z := fun k ↦ M.choice (y k)
    M.conjugate (y (n + 1)) - M.conjugate (y n) + (η • g n) (x n) =
      (η • (g n - m n)) (x n - z (n + 1)) -
        M.fenchelCoupling (z (n + 1)) (yt n) - M.fenchelCoupling (x n) (y n) := by
  intro y yt x z
  have h1 : M.conjugate (y (n + 1)) - M.conjugate (y n) + (η • g n) (x n) =
      M.fenchelCoupling (x n) (y (n + 1)) - M.fenchelCoupling (x n) (y n) := by
    have hy : y (n + 1) = y n - η • g n := by simp [y, dualAveragingScore_succ]
    simp only [MirrorMapOn.fenchelCoupling, hy, sub_apply]
    ring
  have hhsym := fenchelCoupling_symm_eq M (yt n) (y (n + 1))
  have hdiff : yt n - y (n + 1) = η • (g n - m n) := by
    have hy : y (n + 1) = y n - η • g n := by simp [y, dualAveragingScore_succ]
    simp only [yt, hy, smul_sub]
    abel
  change M.conjugate (y (n + 1)) - M.conjugate (y n) + (η • g n) (x n) = _
  rw [h1]
  have hsym' : M.fenchelCoupling (x n) (y (n + 1)) + M.fenchelCoupling (z (n + 1)) (yt n) =
      (η • (g n - m n)) (x n - z (n + 1)) := by
    change M.fenchelCoupling (M.choice (yt n)) (y (n + 1)) +
        M.fenchelCoupling (M.choice (y (n + 1))) (yt n) = _
    rw [hhsym, hdiff]
  linarith

private lemma rvu_stability_sum_le {E : Type*} [NormedAddCommGroup E] (x z : ℕ → E)
    (c : ℝ) (hc : 0 ≤ c) (T : ℕ) :
    ∑ t ∈ range (T - 1), (c / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤
      ∑ t ∈ range T, ((c / 2) * ‖z (t + 1) - x t‖ ^ 2 + c * ‖x t - z t‖ ^ 2) := by
  cases T with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_sub_one]
    have hsplit : ∑ t ∈ range (k + 1), ((c / 2) * ‖z (t + 1) - x t‖ ^ 2 + c * ‖x t - z t‖ ^ 2) =
        ∑ t ∈ range (k + 1), (c / 2) * ‖z (t + 1) - x t‖ ^ 2 +
          ∑ t ∈ range (k + 1), c * ‖x t - z t‖ ^ 2 := sum_add_distrib
    rw [hsplit]
    have hleft : ∑ t ∈ range k, (c / 2) * ‖z (t + 1) - x t‖ ^ 2 ≤
        ∑ t ∈ range (k + 1), (c / 2) * ‖z (t + 1) - x t‖ ^ 2 := by
      rw [sum_range_succ]
      have hnn : 0 ≤ (c / 2) * ‖z (k + 1) - x k‖ ^ 2 := by positivity
      linarith
    have hright : ∑ t ∈ range k, c * ‖x (t + 1) - z (t + 1)‖ ^ 2 ≤
        ∑ t ∈ range (k + 1), c * ‖x t - z t‖ ^ 2 := by
      rw [sum_range_succ']
      have hnn : 0 ≤ c * ‖x 0 - z 0‖ ^ 2 := by positivity
      linarith
    have hcomb : ∑ t ∈ range k, (c / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤
        ∑ t ∈ range k, (c / 2) * ‖z (t + 1) - x t‖ ^ 2 +
          ∑ t ∈ range k, c * ‖x (t + 1) - z (t + 1)‖ ^ 2 := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro t _
      have htri : ‖x (t + 1) - x t‖ ≤ ‖x (t + 1) - z (t + 1)‖ + ‖z (t + 1) - x t‖ :=
        norm_sub_le_norm_sub_add_norm_sub (x (t + 1)) (z (t + 1)) (x t)
      have hsq : ‖x (t + 1) - x t‖ ^ 2 ≤
          (‖x (t + 1) - z (t + 1)‖ + ‖z (t + 1) - x t‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      have hquad : (‖x (t + 1) - z (t + 1)‖ + ‖z (t + 1) - x t‖) ^ 2 ≤
          2 * ‖x (t + 1) - z (t + 1)‖ ^ 2 + 2 * ‖z (t + 1) - x t‖ ^ 2 := by
        nlinarith [sq_nonneg (‖x (t + 1) - z (t + 1)‖ - ‖z (t + 1) - x t‖)]
      have hle : (c / 4) * ‖x (t + 1) - x t‖ ^ 2 ≤
          (c / 2) * ‖z (t + 1) - x t‖ ^ 2 + (c / 2) * ‖x (t + 1) - z (t + 1)‖ ^ 2 := by
        nlinarith [mul_le_mul_of_nonneg_left (hsq.trans hquad) (by positivity : 0 ≤ c / 4)]
      have hhalf : (c / 2) * ‖x (t + 1) - z (t + 1)‖ ^ 2 ≤
          c * ‖x (t + 1) - z (t + 1)‖ ^ 2 := by
        nlinarith [sq_nonneg ‖x (t + 1) - z (t + 1)‖]
      linarith
    exact hcomb.trans (add_le_add hleft hright)

/-- **RVU regret bound for optimistic FTRL.** Under `c`-quadratic Fenchel coupling (`0 < c`)
and constant step size `0 < η`, the iterates `x_t = optimisticFTRL M y₀ (η • g) (η • m) t`
satisfy the Regret bounded by Variation in Utilities (RVU) inequality
`∑_{t < T} g_t(x_t - u) ≤ F(u, y₀) / η + η / (2 c) ∑_{t < T} ‖g_t - m_t‖² -
  c / (4 η) ∑_{t < T - 1} ‖x_{t+1} - x_t‖²`.

This differs from [rakhlin2013] by retaining the explicit negative path-variation stability
term `- c / (4 η) ∑ ‖x_{t+1} - x_t‖²` for `MirrorMapOn` with quadratic Fenchel coupling. -/
@[main_result, cite rakhlin2013 "Lemma 1 / Optimistic FTRL RVU bound" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem optimisticFTRL_rvu_regret_le {M : MirrorMapOn E K} {c η : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hη : 0 < η)
    (y₀ : StrongDual ℝ E) (g m : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K) :
    let x := optimisticFTRL M y₀ (fun k ↦ η • g k) (fun k ↦ η • m k)
    ∑ t ∈ range T, g t (x t - u) ≤
      M.fenchelCoupling u y₀ / η + η / (2 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        c / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 := by
  intro x
  let y := fun k ↦ dualAveragingScore y₀ (fun i ↦ η • g i) k
  let yt := fun k ↦ y k - η • m k
  let z := fun k ↦ M.choice (y k)
  have hfcT : 0 ≤ M.fenchelCoupling u (y T) := M.fenchelCoupling_nonneg hu (y T)
  have hyT : y T - y₀ = - ∑ t ∈ range T, η • g t := by
    simp [y, dualAveragingScore]
  have htel : ∑ t ∈ range T, (η • g t) (x t - u) ≤
      M.fenchelCoupling u y₀ +
        ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t)) := by
    have hconj : ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t)) =
        M.conjugate (y T) - M.conjugate y₀ := by
      rw [sum_range_sub (fun k ↦ M.conjugate (y k)) T]
      simp [y, dualAveragingScore_zero]
    have hu_sum : ∑ t ∈ range T, (η • g t) (-u) = (y T - y₀) u := by
      rw [hyT, neg_apply, ← Finset.sum_apply]
      simp [map_neg, sum_neg_distrib]
    have hexpand : ∑ t ∈ range T, (η • g t) (x t - u) =
        ∑ t ∈ range T, (η • g t) (x t) + (y T - y₀) u := by
      rw [← hu_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      rw [← map_add, sub_eq_add_neg]
    have hdiff : M.fenchelCoupling u y₀ - M.fenchelCoupling u (y T) =
        M.conjugate y₀ - M.conjugate (y T) + (y T - y₀) u := by
      simp only [MirrorMapOn.fenchelCoupling, sub_apply]
      ring
    rw [sum_add_distrib, hconj, hexpand]
    linarith
  have hstep : ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t)) ≤
      η ^ 2 / (2 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        ∑ t ∈ range T, ((c / 2) * ‖z (t + 1) - x t‖ ^ 2 + c * ‖x t - z t‖ ^ 2) := by
    rw [mul_sum, ← sum_sub_distrib]
    apply sum_le_sum
    intro t _
    change M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t) ≤ _
    dsimp only [x, optimisticFTRL]
    rw [optimisticFTRL_step_identity M y₀ g m η t]
    have hq1 : c * ‖z (t + 1) - x t‖ ^ 2 ≤ M.fenchelCoupling (z (t + 1)) (yt t) :=
      hM (M.choice_mem (y (t + 1))) (yt t)
    have hq2 : c * ‖x t - z t‖ ^ 2 ≤ M.fenchelCoupling (x t) (y t) :=
      hM (M.choice_mem (yt t)) (y t)
    have hop : (η • (g t - m t)) (x t - z (t + 1)) ≤
        η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ := by
      calc (η • (g t - m t)) (x t - z (t + 1))
          ≤ ‖η • (g t - m t)‖ * ‖x t - z (t + 1)‖ :=
            (le_abs_self _).trans ((η • (g t - m t)).le_opNorm _)
        _ = η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη.le, norm_sub_rev (x t) (z (t + 1))]
    have hyoung : η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ - (c / 2) * ‖z (t + 1) - x t‖ ^ 2 ≤
        η ^ 2 / (2 * c) * ‖g t - m t‖ ^ 2 := by
      have hsq : 0 ≤ (c * ‖z (t + 1) - x t‖ - η * ‖g t - m t‖) ^ 2 := sq_nonneg _
      conv_rhs => rw [div_mul_eq_mul_div]
      rw [le_div_iff₀ (by positivity)]
      linarith
    change (η • (g t - m t)) (x t - z (t + 1)) -
        M.fenchelCoupling (z (t + 1)) (yt t) - M.fenchelCoupling (x t) (y t) ≤
      η ^ 2 / (2 * c) * ‖g t - m t‖ ^ 2 -
        ((c / 2) * ‖z (t + 1) - x t‖ ^ 2 + c * ‖x t - z t‖ ^ 2)
    linarith
  have hstab := rvu_stability_sum_le x z c hc.le T
  have hcomb : ∑ t ∈ range T, (η • g t) (x t - u) ≤
      M.fenchelCoupling u y₀ + η ^ 2 / (2 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
        (c / 4) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 := by
    have h4 : ∑ t ∈ range (T - 1), (c / 4) * ‖x (t + 1) - x t‖ ^ 2 =
        (c / 4) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 := by rw [mul_sum]
    linarith
  have hdiv := div_le_div_of_nonneg_right hcomb hη.le
  have hlhs : (∑ t ∈ range T, (η • g t) (x t - u)) / η = ∑ t ∈ range T, g t (x t - u) := by
    simp only [smul_apply, smul_eq_mul, ← mul_sum, mul_div_cancel_left₀ _ hη.ne']
  rw [hlhs] at hdiv
  calc ∑ t ∈ range T, g t (x t - u)
      ≤ (M.fenchelCoupling u y₀ + η ^ 2 / (2 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
          (c / 4) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2) / η := hdiv
    _ = M.fenchelCoupling u y₀ / η + η / (2 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 -
          c / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 := by
        field_simp

/-- **Optimistic FTRL regret bound** with predictable vectors `m_t`:
`∑_{t < T} g_t(x_t - u) ≤ F(u, y₀) / η + η / (4 c) ∑_{t < T} ‖g_t - m_t‖²`
([rakhlin2013], Theorem 1). -/
@[main_result, cite rakhlin2013 "Theorem 1 (Optimistic FTRL regret bound)"
    (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem optimisticFTRL_regret_le {M : MirrorMapOn E K} {c η : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hη : 0 < η)
    (y₀ : StrongDual ℝ E) (g m : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (optimisticFTRL M y₀ (fun k ↦ η • g k) (fun k ↦ η • m k) t - u) ≤
      M.fenchelCoupling u y₀ / η + η / (4 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 := by
  let y := fun k ↦ dualAveragingScore y₀ (fun i ↦ η • g i) k
  let yt := fun k ↦ y k - η • m k
  let x := fun k ↦ M.choice (yt k)
  let z := fun k ↦ M.choice (y k)
  have hfcT : 0 ≤ M.fenchelCoupling u (y T) := M.fenchelCoupling_nonneg hu (y T)
  have hyT : y T - y₀ = - ∑ t ∈ range T, η • g t := by simp [y, dualAveragingScore]
  have htel : ∑ t ∈ range T, (η • g t) (x t - u) ≤
      M.fenchelCoupling u y₀ +
        ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t)) := by
    have hconj : ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t)) =
        M.conjugate (y T) - M.conjugate y₀ := by
      rw [sum_range_sub (fun k ↦ M.conjugate (y k)) T]
      simp [y, dualAveragingScore_zero]
    have hu_sum2 : ∑ t ∈ range T, (η • g t) (-u) = (y T - y₀) u := by
      rw [hyT, neg_apply, ← Finset.sum_apply]
      simp [map_neg, sum_neg_distrib]
    have hexpand : ∑ t ∈ range T, (η • g t) (x t - u) =
        ∑ t ∈ range T, (η • g t) (x t) + (y T - y₀) u := by
      rw [← hu_sum2, ← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      rw [← map_add, sub_eq_add_neg]
    have hdiff : M.fenchelCoupling u y₀ - M.fenchelCoupling u (y T) =
        M.conjugate y₀ - M.conjugate (y T) + (y T - y₀) u := by
      simp only [MirrorMapOn.fenchelCoupling, sub_apply]
      ring
    rw [sum_add_distrib, hconj, hexpand]
    linarith
  have hstep : ∑ t ∈ range T, (M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t)) ≤
      η ^ 2 / (4 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 := by
    rw [mul_sum]
    apply sum_le_sum
    intro t _
    change M.conjugate (y (t + 1)) - M.conjugate (y t) + (η • g t) (x t) ≤ _
    dsimp only [x, optimisticFTRL]
    rw [optimisticFTRL_step_identity M y₀ g m η t]
    have hq1 : c * ‖z (t + 1) - x t‖ ^ 2 ≤ M.fenchelCoupling (z (t + 1)) (yt t) :=
      hM (M.choice_mem (y (t + 1))) (yt t)
    have hq2 : 0 ≤ M.fenchelCoupling (x t) (y t) :=
      M.fenchelCoupling_nonneg (M.choice_mem (yt t)) (y t)
    have hop : (η • (g t - m t)) (x t - z (t + 1)) ≤
        η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ := by
      calc (η • (g t - m t)) (x t - z (t + 1))
          ≤ ‖η • (g t - m t)‖ * ‖x t - z (t + 1)‖ :=
            (le_abs_self _).trans ((η • (g t - m t)).le_opNorm _)
        _ = η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ := by
            rw [norm_smul, Real.norm_of_nonneg hη.le, norm_sub_rev (x t) (z (t + 1))]
    have hyoung : η * ‖g t - m t‖ * ‖z (t + 1) - x t‖ - c * ‖z (t + 1) - x t‖ ^ 2 ≤
        η ^ 2 / (4 * c) * ‖g t - m t‖ ^ 2 := by
      have hsq : 0 ≤ (2 * c * ‖z (t + 1) - x t‖ - η * ‖g t - m t‖) ^ 2 := sq_nonneg _
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      linarith
    linarith
  have hdiv := div_le_div_of_nonneg_right (htel.trans (add_le_add le_rfl hstep)) hη.le
  have hlhs : (∑ t ∈ range T, (η • g t) (x t - u)) / η = ∑ t ∈ range T, g t (x t - u) := by
    simp only [smul_apply, smul_eq_mul, ← mul_sum, mul_div_cancel_left₀ _ hη.ne']
  change ∑ t ∈ range T, g t (x t - u) ≤ _
  rw [← hlhs]
  calc (∑ t ∈ range T, (η • g t) (x t - u)) / η
      ≤ (M.fenchelCoupling u y₀ + η ^ 2 / (4 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2) / η := hdiv
    _ = M.fenchelCoupling u y₀ / η + η / (4 * c) * ∑ t ∈ range T, ‖g t - m t‖ ^ 2 := by
        field_simp

/-- **Gradient-variation regret bound for optimistic FTRL.** Setting `m_0 = 0` and `m_{t+1} = g_t`
yields regret bounded by cumulative gradient variation `‖g_0‖² + ∑_{t < T - 1} ‖g_{t+1} - g_t‖²`
([rakhlin2013], Theorem 1). -/
@[main_result, cite rakhlin2013 "Theorem 1 (Previous-gradient optimism variation bound)"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem optimisticFTRL_variation_regret_le {M : MirrorMapOn E K} {c η : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hη : 0 < η)
    (y₀ : StrongDual ℝ E) (g : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K) :
    let m : ℕ → StrongDual ℝ E := fun k ↦ match k with
      | 0 => 0
      | k + 1 => g k
    ∑ t ∈ range T, g t (optimisticFTRL M y₀ (fun k ↦ η • g k) (fun k ↦ η • m k) t - u) ≤
      M.fenchelCoupling u y₀ / η +
        η / (4 * c) * ((if T = 0 then 0 else ‖g 0‖ ^ 2) +
          ∑ t ∈ range (T - 1), ‖g (t + 1) - g t‖ ^ 2) := by
  intro m
  have h := optimisticFTRL_regret_le hM hc hη y₀ g m T hu
  cases T with
  | zero => simpa using h
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one]
    have hrhs : ∑ t ∈ range (k + 1), ‖g t - m t‖ ^ 2 =
        ‖g 0‖ ^ 2 + ∑ t ∈ range k, ‖g (t + 1) - g t‖ ^ 2 := by
      rw [sum_range_succ']
      simp [m, add_comm]
    rw [hrhs] at h
    exact h

end OptimisticFTRL

section OptimisticBilinear

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}

/-- **Ergodic `O(1/T)` duality gap for optimistic FTRL in bilinear zero-sum games.** When both
players run simultaneous optimistic FTRL with previous-gradient predictions (`m_{t+1} = g_t`)
and step size `2 η² ‖B‖² ≤ c₁ c₂`, the path-variation terms in the RVU bounds cancel against
the negative iterate-stability terms, yielding a constant cumulative saddle residual and hence
`O(1/T)` duality gap for the averaged strategy profile
`(x̄_T, ȳ_T) = (T⁻¹ ∑ x_t, T⁻¹ ∑ y_t)`.

This differs from [rakhlin2013] by operating directly on arbitrary `MirrorMapOn` with quadratic
Fenchel coupling and continuous bilinear payoffs `B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ`. -/
@[main_result, cite rakhlin2013 "Proposition 7 (Zero-sum game O(1/T) duality gap)"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := followTheRegularizedLeader)
    (mode := ergodic)]
theorem optimisticFTRL_bilinear_ergodic_rate {M₁ : MirrorMapOn E₁ K₁} {M₂ : MirrorMapOn E₂ K₂}
    {c₁ c₂ D₁ D₂ η : ℝ} (hM₁ : IsQuadraticFenchelCoupling M₁ c₁)
    (hM₂ : IsQuadraticFenchelCoupling M₂ c₂) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hη : 0 < η)
    (B : E₁ →L[ℝ] E₂ →L[ℝ] ℝ) (hstep : 2 * η ^ 2 * ‖B‖ ^ 2 ≤ c₁ * c₂)
    (y₀₁ : StrongDual ℝ E₁) (y₀₂ : StrongDual ℝ E₂)
    (hK₁ : K₁.Nonempty) (hK₂ : K₂.Nonempty)
    (hD₁ : ∀ u ∈ K₁, M₁.fenchelCoupling u y₀₁ ≤ D₁)
    (hD₂ : ∀ v ∈ K₂, M₂.fenchelCoupling v y₀₂ ≤ D₂)
    {T : ℕ} (hT : 0 < T) :
    let x := optimisticBilinearX M₁ M₂ B y₀₁ y₀₂ η
    let y := optimisticBilinearY M₁ M₂ B y₀₁ y₀₂ η
    dualityGap K₁ K₂ (fun a b ↦ B a b)
        ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤
      ((D₁ + D₂) / η + η * (‖B.flip (y 0)‖ ^ 2 / (2 * c₁) + ‖B (x 0)‖ ^ 2 / (2 * c₂))) / T := by
  intro x y
  let g₁ : ℕ → StrongDual ℝ E₁ := fun t ↦ B.flip (y t)
  let g₂ : ℕ → StrongDual ℝ E₂ := fun t ↦ -(B (x t))
  let m₁ : ℕ → StrongDual ℝ E₁ := fun t ↦ (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η t).pred₁
  let m₂ : ℕ → StrongDual ℝ E₂ := fun t ↦ (optimisticBilinearState M₁ M₂ B y₀₁ y₀₂ η t).pred₂
  have hx_eq : x = optimisticFTRL M₁ y₀₁ (fun k ↦ η • g₁ k) (fun k ↦ η • m₁ k) := by
    funext t
    exact optimisticBilinearX_eq_optimisticFTRL M₁ M₂ B y₀₁ y₀₂ η t
  have hy_eq : y = optimisticFTRL M₂ y₀₂ (fun k ↦ η • g₂ k) (fun k ↦ η • m₂ k) := by
    funext t
    exact optimisticBilinearY_eq_optimisticFTRL M₁ M₂ B y₀₁ y₀₂ η t
  have hm₁_eq : m₁ = fun k ↦ match k with | 0 => 0 | k + 1 => g₁ k :=
    optimisticBilinearState_pred₁_eq M₁ M₂ B y₀₁ y₀₂ η
  have hm₂_eq : m₂ = fun k ↦ match k with | 0 => 0 | k + 1 => g₂ k :=
    optimisticBilinearState_pred₂_eq M₁ M₂ B y₀₁ y₀₂ η
  let C := (D₁ + D₂) / η + η * (‖B.flip (y 0)‖ ^ 2 / (2 * c₁) + ‖B (x 0)‖ ^ 2 / (2 * c₂))
  have hres : ∀ u ∈ K₁, ∀ v ∈ K₂, ∑ t ∈ range T, (B (x t) v - B u (y t)) ≤ C := by
    intro u hu v hv
    have hr1 := optimisticFTRL_rvu_regret_le hM₁ hc₁ hη y₀₁ g₁ m₁ T hu
    have hr2 := optimisticFTRL_rvu_regret_le hM₂ hc₂ hη y₀₂ g₂ m₂ T hv
    rw [← hx_eq] at hr1
    rw [← hy_eq] at hr2
    have hlhs : ∑ t ∈ range T, (B (x t) v - B u (y t)) =
        ∑ t ∈ range T, g₁ t (x t - u) + ∑ t ∈ range T, g₂ t (y t - v) := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro t _
      simp only [g₁, g₂, ContinuousLinearMap.flip_apply, neg_apply, map_sub]
      ring
    have hvar1 : ∑ t ∈ range T, ‖g₁ t - m₁ t‖ ^ 2 ≤
        ‖B.flip (y 0)‖ ^ 2 + ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by
      cases T with
      | zero => exact absurd hT (Nat.lt_irrefl 0)
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [sum_range_succ']
        have h0 : ‖g₁ 0 - m₁ 0‖ ^ 2 = ‖B.flip (y 0)‖ ^ 2 := by
          simp [g₁, hm₁_eq]
        rw [h0, add_comm]
        apply add_le_add le_rfl
        apply sum_le_sum
        intro t _
        have hm : m₁ (t + 1) = g₁ t := by simp [hm₁_eq]
        rw [hm]
        have hd : g₁ (t + 1) - g₁ t = B.flip (y (t + 1) - y t) := by
          simp [g₁, map_sub]
        rw [hd]
        have hop : ‖B.flip (y (t + 1) - y t)‖ ≤ ‖B‖ * ‖y (t + 1) - y t‖ := by
          calc ‖B.flip (y (t + 1) - y t)‖
              ≤ ‖B.flip‖ * ‖y (t + 1) - y t‖ := B.flip.le_opNorm _
            _ = ‖B‖ * ‖y (t + 1) - y t‖ := by rw [B.opNorm_flip]
        calc ‖B.flip (y (t + 1) - y t)‖ ^ 2
            ≤ (‖B‖ * ‖y (t + 1) - y t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 := by ring
    have hvar2 : ∑ t ∈ range T, ‖g₂ t - m₂ t‖ ^ 2 ≤
        ‖B (x 0)‖ ^ 2 + ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by
      cases T with
      | zero => exact absurd hT (Nat.lt_irrefl 0)
      | succ k =>
        simp only [Nat.succ_sub_one]
        rw [sum_range_succ']
        have h0 : ‖g₂ 0 - m₂ 0‖ ^ 2 = ‖B (x 0)‖ ^ 2 := by
          simp [g₂, hm₂_eq]
        rw [h0, add_comm]
        apply add_le_add le_rfl
        apply sum_le_sum
        intro t _
        have hm : m₂ (t + 1) = g₂ t := by simp [hm₂_eq]
        rw [hm]
        have hd : g₂ (t + 1) - g₂ t = -(B (x (t + 1) - x t)) := by
          simp only [g₂, map_sub]
          abel
        rw [hd, norm_neg]
        have hop : ‖B (x (t + 1) - x t)‖ ≤ ‖B‖ * ‖x (t + 1) - x t‖ := B.le_opNorm _
        calc ‖B (x (t + 1) - x t)‖ ^ 2
            ≤ (‖B‖ * ‖x (t + 1) - x t‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
          _ = ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 := by ring
    have hcancel_x : η / (2 * c₂) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2 -
        c₁ / (4 * η) * ∑ t ∈ range (T - 1), ‖x (t + 1) - x t‖ ^ 2 ≤ 0 := by
      rw [← mul_sum, ← mul_assoc, ← sub_mul]
      have hcoef : η / (2 * c₂) * ‖B‖ ^ 2 - c₁ / (4 * η) ≤ 0 := by
        rw [sub_nonpos, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hcancel_y : η / (2 * c₁) * ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2 -
        c₂ / (4 * η) * ∑ t ∈ range (T - 1), ‖y (t + 1) - y t‖ ^ 2 ≤ 0 := by
      rw [← mul_sum, ← mul_assoc, ← sub_mul]
      have hcoef : η / (2 * c₁) * ‖B‖ ^ 2 - c₂ / (4 * η) ≤ 0 := by
        rw [sub_nonpos, div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      exact mul_nonpos_of_nonpos_of_nonneg hcoef (sum_nonneg fun _ _ ↦ sq_nonneg _)
    have hfc1 : M₁.fenchelCoupling u y₀₁ / η ≤ D₁ / η :=
      div_le_div_of_nonneg_right (hD₁ u hu) hη.le
    have hfc2 : M₂.fenchelCoupling v y₀₂ / η ≤ D₂ / η :=
      div_le_div_of_nonneg_right (hD₂ v hv) hη.le
    have hmul1 : η / (2 * c₁) * ∑ t ∈ range T, ‖g₁ t - m₁ t‖ ^ 2 ≤
        η / (2 * c₁) * (‖B.flip (y 0)‖ ^ 2 +
          ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖y (t + 1) - y t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hvar1 (by positivity)
    have hmul2 : η / (2 * c₂) * ∑ t ∈ range T, ‖g₂ t - m₂ t‖ ^ 2 ≤
        η / (2 * c₂) * (‖B (x 0)‖ ^ 2 +
          ∑ t ∈ range (T - 1), ‖B‖ ^ 2 * ‖x (t + 1) - x t‖ ^ 2) :=
      mul_le_mul_of_nonneg_left hvar2 (by positivity)
    rw [hlhs]
    have hC_eq : C = D₁ / η + D₂ / η + η / (2 * c₁) * ‖B.flip (y 0)‖ ^ 2 +
        η / (2 * c₂) * ‖B (x 0)‖ ^ 2 := by
      simp only [C]
      ring
    rw [hC_eq]
    linarith
  have hB : dualityGap K₁ K₂ (fun a b ↦ B a b)
      ((T : ℝ)⁻¹ • ∑ t ∈ range T, x t) ((T : ℝ)⁻¹ • ∑ t ∈ range T, y t) ≤ C / T := by
    let BL : E₁ →ₗ[ℝ] E₂ →ₗ[ℝ] ℝ := (ContinuousLinearMap.coeLM ℝ).comp B.toLinearMap
    exact dualityGap_bilinear_average_le (B := BL) hK₁ hK₂ hT hres
  exact hB

end OptimisticBilinear

section DualAveraging

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Anytime dual averaging regret bound.** For `M : MirrorMapOn E K` with `c`-quadratic
Fenchel coupling (`0 < c`) and any positive nonincreasing step-size sequence `η : ℕ → ℝ`
(`η (t + 1) ≤ η t`), `x_t = anytimeDualAveraging M η g t` satisfies
`∑_{t < T} g_t(x_t - u) ≤ F(u, 0) / η_T + ∑_{t < T} η_t ‖g_t‖² / (4 c)`
([xiao2010], Theorem 1). -/
@[main_result, cite xiao2010 "Theorem 1 (Dual averaging regret bound)"
    (relation := generalizes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem dualAveraging_regret_le {M : MirrorMapOn E K} {c : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    {η : ℕ → ℝ} (hη_pos : ∀ t, 0 < η t) (hη_anti : ∀ t, η (t + 1) ≤ η t)
    (g : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K) :
    ∑ t ∈ range T, g t (anytimeDualAveraging M η g t - u) ≤
      M.fenchelCoupling u 0 / η T + ∑ t ∈ range T, η t * ‖g t‖ ^ 2 / (4 * c) := by
  let S : ℕ → StrongDual ℝ E := fun t ↦ dualAveragingScore 0 g t
  let x : ℕ → E := fun t ↦ anytimeDualAveraging M η g t
  let β : ℕ → ℝ := fun t ↦ (η t)⁻¹
  let ψ : E → ℝ := fun v ↦ M.fenchelCoupling v 0
  let Φ : ℕ → ℝ := fun t ↦ S t (x t) - β t * ψ (x t)
  have hψ_nonneg : ∀ v ∈ K, 0 ≤ ψ v := fun v hv ↦ M.fenchelCoupling_nonneg hv 0
  have hΦ0 : Φ 0 = 0 := by
    have hx0 : x 0 = M.choice 0 := by simp [x, anytimeDualAveraging, dualAveragingScore_zero]
    have hS0 : S 0 = 0 := dualAveragingScore_zero 0 g
    simp [Φ, hS0, hx0, ψ, MirrorMapOn.fenchelCoupling_choice]
  have hS_sum : S T u = - ∑ t ∈ range T, g t u := by
    simp [S, dualAveragingScore]
  have hΦT : S T u - β T * ψ u ≤ Φ T := by
    have hch := M.le_choice (η T • S T) u hu
    have hpos := hη_pos T
    change (η T • S T) u - M.regularizer u ≤ (η T • S T) (x T) - M.regularizer (x T) at hch
    have hscaled : η T * S T u - (M.regularizer u + M.conjugate 0) ≤
        η T * S T (x T) - (M.regularizer (x T) + M.conjugate 0) := by
      simp only [_root_.smul_apply, smul_eq_mul] at hch
      linarith
    have hmul := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hpos.le)
    have hψu : ψ u = M.regularizer u + M.conjugate 0 := by
      simp [ψ, MirrorMapOn.fenchelCoupling]
    have hψx : ψ (x T) = M.regularizer (x T) + M.conjugate 0 := by
      simp [ψ, MirrorMapOn.fenchelCoupling]
    simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
    simpa [Φ, β, hψu, hψx] using hmul
  have hstep : ∀ t, Φ (t + 1) - Φ t + g t (x t) ≤ η t * ‖g t‖ ^ 2 / (4 * c) := by
    intro t
    let x' := M.choice (η t • S (t + 1))
    have hβ : β t ≤ β (t + 1) :=
      inv_anti₀ (hη_pos (t + 1)) (hη_anti t)
    have hdrop : Φ (t + 1) ≤ S (t + 1) (x (t + 1)) - β t * ψ (x (t + 1)) := by
      have hψx := hψ_nonneg (x (t + 1)) (M.choice_mem _)
      have hmul : β t * ψ (x (t + 1)) ≤ β (t + 1) * ψ (x (t + 1)) :=
        mul_le_mul_of_nonneg_right hβ hψx
      dsimp only [Φ]
      linarith
    have hopt : S (t + 1) (x (t + 1)) - β t * ψ (x (t + 1)) ≤ S (t + 1) x' - β t * ψ x' := by
      have hch := M.le_choice (η t • S (t + 1)) (x (t + 1)) (M.choice_mem _)
      have hpos := hη_pos t
      change (η t • S (t + 1)) (x (t + 1)) - M.regularizer (x (t + 1)) ≤
          (η t • S (t + 1)) x' - M.regularizer x' at hch
      have hscaled : η t * S (t + 1) (x (t + 1)) - (M.regularizer (x (t + 1)) + M.conjugate 0) ≤
          η t * S (t + 1) x' - (M.regularizer x' + M.conjugate 0) := by
        simp only [_root_.smul_apply, smul_eq_mul] at hch
        linarith
      have hmul := mul_le_mul_of_nonneg_left hscaled (inv_nonneg.mpr hpos.le)
      have hψ1 : ψ (x (t + 1)) = M.regularizer (x (t + 1)) + M.conjugate 0 := by
        simp [ψ, MirrorMapOn.fenchelCoupling]
      have hψ2 : ψ x' = M.regularizer x' + M.conjugate 0 := by
        simp [ψ, MirrorMapOn.fenchelCoupling]
      simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ hpos.ne', one_mul] at hmul
      simpa [β, hψ1, hψ2] using hmul
    have hid : (S (t + 1) x' - β t * ψ x') - Φ t + g t (x t) =
        β t * M.fenchelCoupling (x t) (η t • S (t + 1)) := by
      have hSt : S (t + 1) = S t - g t := by simp [S, dualAveragingScore_succ]
      have hx' : M.conjugate (η t • S (t + 1)) =
          (η t • S (t + 1)) x' - M.regularizer x' := rfl
      have hψ1 : ψ (x t) = M.regularizer (x t) + M.conjugate 0 := by
        simp [ψ, MirrorMapOn.fenchelCoupling]
      have hψ2 : ψ x' = M.regularizer x' + M.conjugate 0 := by
        simp [ψ, MirrorMapOn.fenchelCoupling]
      have hSt_x : S (t + 1) (x t) = S t (x t) - g t (x t) := by
        simp [hSt, sub_apply]
      dsimp only [Φ]
      rw [MirrorMapOn.fenchelCoupling, hx', hψ1, hψ2]
      simp only [_root_.smul_apply, smul_eq_mul, β]
      rw [hSt_x]
      have hηne : η t ≠ 0 := (hη_pos t).ne'
      field_simp
      ring
    have hfc : M.fenchelCoupling (x t) (η t • S (t + 1)) ≤
        (η t) ^ 2 * ‖g t‖ ^ 2 / (4 * c) := by
      have hq := fenchelCoupling_le_of_isQuadratic hM hc (η t • S t) (η t • S (t + 1))
      have hd : η t • S t - η t • S (t + 1) = η t • g t := by
        simp [S, dualAveragingScore_succ, smul_sub]
      rw [hd, norm_smul, Real.norm_of_nonneg (hη_pos t).le, mul_pow] at hq
      exact hq
    have hmul := mul_le_mul_of_nonneg_left hfc (inv_nonneg.mpr (hη_pos t).le)
    have hsimp : β t * ((η t) ^ 2 * ‖g t‖ ^ 2 / (4 * c)) = η t * ‖g t‖ ^ 2 / (4 * c) := by
      simp only [β]
      have hηne : η t ≠ 0 := (hη_pos t).ne'
      field_simp
    linarith [hdrop, hopt, hid, hmul, hsimp]
  have htel : Φ T = ∑ t ∈ range T, (Φ (t + 1) - Φ t) := by
    rw [sum_range_sub Φ T, hΦ0, sub_zero]
  have hreg : ∑ t ∈ range T, g t (x t - u) = ∑ t ∈ range T, g t (x t) + S T u := by
    rw [hS_sum, ← sub_eq_add_neg, ← sum_sub_distrib]
    apply sum_congr rfl
    intro t _
    rw [map_sub]
  have hsum : ∑ t ∈ range T, (Φ (t + 1) - Φ t + g t (x t)) ≤
      ∑ t ∈ range T, η t * ‖g t‖ ^ 2 / (4 * c) :=
    sum_le_sum fun t _ ↦ hstep t
  rw [sum_add_distrib, ← htel] at hsum
  change ∑ t ∈ range T, g t (x t - u) ≤ M.fenchelCoupling u 0 / η T + _
  rw [hreg]
  have hβ_eq : β T * ψ u = M.fenchelCoupling u 0 / η T := by
    simp [β, ψ, div_eq_inv_mul]
  linarith [hΦT, hsum, hβ_eq]

private lemma sum_inv_sqrt_succ_le (T : ℕ) :
    ∑ t ∈ range T, (Real.sqrt ((t : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt T := by
  induction T with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    have hstep : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * Real.sqrt ((k : ℝ) + 1) - 2 * Real.sqrt k := by
      have hk : 0 ≤ (k : ℝ) := Nat.cast_nonneg k
      have hk1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by linarith)
      have hsum_pos : 0 < Real.sqrt ((k : ℝ) + 1) + Real.sqrt k := by positivity
      have hrat : Real.sqrt ((k : ℝ) + 1) - Real.sqrt k =
          (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ := by
        rw [← one_div, eq_div_iff hsum_pos.ne']
        have hsq : Real.sqrt ((k : ℝ) + 1) ^ 2 - Real.sqrt k ^ 2 = 1 := by
          rw [Real.sq_sqrt (by linarith), Real.sq_sqrt hk]
          ring
        linarith
      have hden : Real.sqrt ((k : ℝ) + 1) + Real.sqrt k ≤ 2 * Real.sqrt ((k : ℝ) + 1) := by
        have hle : Real.sqrt k ≤ Real.sqrt ((k : ℝ) + 1) :=
          Real.sqrt_le_sqrt (by linarith)
        linarith
      have hinv : (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ :=
        inv_anti₀ hsum_pos hden
      have h2 : (Real.sqrt ((k : ℝ) + 1))⁻¹ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ := by
        calc (Real.sqrt ((k : ℝ) + 1))⁻¹ = 2 * (2 * Real.sqrt ((k : ℝ) + 1))⁻¹ := by
              rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]
          _ ≤ 2 * (Real.sqrt ((k : ℝ) + 1) + Real.sqrt k)⁻¹ :=
              mul_le_mul_of_nonneg_left hinv (by norm_num)
      linarith
    push_cast
    linarith

/-- **Anytime `O(√T)` dual averaging regret bound.** With horizon-independent step sizes
`η_t = α / √(t + 1)` (`0 < α`), convex losses `f_t` having subgradients `‖g_t‖ ≤ G`, and
`F(u, 0) ≤ D`, `anytimeDualAveraging M η g` achieves
`∑_{t < T} (f_t(x_t) - f_t(u)) ≤ (D / α) √(T + 1) + (α G² / (2 c)) √T` simultaneously for every
`T : ℕ` ([xiao2010], Corollary 2). -/
@[main_result, cite xiao2010 "Corollary 2 (Anytime O(sqrt T) dual averaging)"
    (relation := specializes),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem dualAveraging_anytime_sqrt_regret_le {M : MirrorMapOn E K} {c α D G : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hα : 0 < α)
    (f : ℕ → E → ℝ) (g : ℕ → StrongDual ℝ E) (T : ℕ) {u : E} (hu : u ∈ K)
    (hsub : ∀ t < T, f t (anytimeDualAveraging M (fun k ↦ α / Real.sqrt (k + 1)) g t) - f t u ≤
      g t (anytimeDualAveraging M (fun k ↦ α / Real.sqrt (k + 1)) g t - u))
    (hg : ∀ t < T, ‖g t‖ ≤ G) (hbound : M.fenchelCoupling u 0 ≤ D) :
    ∑ t ∈ range T, (f t (anytimeDualAveraging M (fun k ↦ α / Real.sqrt (k + 1)) g t) - f t u) ≤
      D / α * Real.sqrt (T + 1) + α * G ^ 2 / (2 * c) * Real.sqrt T := by
  let η : ℕ → ℝ := fun k ↦ α / Real.sqrt (k + 1)
  have hη_pos : ∀ t, 0 < η t := fun t ↦ div_pos hα (Real.sqrt_pos.mpr (by positivity))
  have hη_anti : ∀ t, η (t + 1) ≤ η t := by
    intro t
    apply div_le_div_of_nonneg_left hα.le (Real.sqrt_pos.mpr (by positivity))
    apply Real.sqrt_le_sqrt
    push_cast
    linarith
  have hda := dualAveraging_regret_le hM hc hη_pos hη_anti g T hu
  have hreg : ∑ t ∈ range T, (f t (anytimeDualAveraging M η g t) - f t u) ≤
      ∑ t ∈ range T, g t (anytimeDualAveraging M η g t - u) :=
    sum_le_sum fun t ht ↦ hsub t (mem_range.mp ht)
  have hfirst : M.fenchelCoupling u 0 / η T ≤ D / α * Real.sqrt (T + 1) := by
    have hdiv : M.fenchelCoupling u 0 / η T ≤ D / η T :=
      div_le_div_of_nonneg_right hbound (hη_pos T).le
    have hrewrite : D / η T = D / α * Real.sqrt (T + 1) := by
      simp only [η]
      rw [div_div_eq_mul_div, div_mul_eq_mul_div, mul_comm D]
    linarith
  have hsecond : ∑ t ∈ range T, η t * ‖g t‖ ^ 2 / (4 * c) ≤
      α * G ^ 2 / (2 * c) * Real.sqrt T := by
    have hle : ∑ t ∈ range T, η t * ‖g t‖ ^ 2 / (4 * c) ≤
        ∑ t ∈ range T, (α * G ^ 2 / (4 * c)) * (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
      apply sum_le_sum
      intro t ht
      have hgt : ‖g t‖ ^ 2 ≤ G ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) (hg t (mem_range.mp ht)) 2
      have hmul : η t * ‖g t‖ ^ 2 / (4 * c) ≤ η t * G ^ 2 / (4 * c) := by
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact mul_le_mul_of_nonneg_left hgt (hη_pos t).le
      have heq : η t * G ^ 2 / (4 * c) =
          (α * G ^ 2 / (4 * c)) * (Real.sqrt ((t : ℝ) + 1))⁻¹ := by
        simp only [η, div_eq_mul_inv]
        ring
      exact hmul.trans_eq heq
    rw [← mul_sum] at hle
    have hsum := mul_le_mul_of_nonneg_left (sum_inv_sqrt_succ_le T)
      (show 0 ≤ α * G ^ 2 / (4 * c) by positivity)
    have hsimp : α * G ^ 2 / (4 * c) * (2 * Real.sqrt T) = α * G ^ 2 / (2 * c) * Real.sqrt T := by
      ring
    exact (hle.trans hsum).trans_eq hsimp
  exact (hreg.trans hda).trans (add_le_add hfirst hsecond)

/-- **Simplex entropic dual averaging regret bound.** Instantiating `anytimeDualAveraging` with
`entropyMirrorMap ι` and `η_t = α / √(t + 1)` gives explicit `O(√(T log |ι|))` anytime regret
against every strategy `u ∈ simplex ι`.

This differs from [nesterov2013] by using `IsQuadraticFenchelCoupling (entropyMirrorMap ι) (1/4)`
for the supremum norm on `ι → ℝ` and `F(u, 0) ≤ log |ι|`. -/
@[main_result, cite nesterov2013 "Section 6 (Simplex dual averaging)" (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := followTheRegularizedLeader)
    (mode := regret)]
theorem simplexEntropyDualAveraging_regret_le (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {α G : ℝ} (hα : 0 < α) (g : ℕ → StrongDual ℝ (ι → ℝ))
    (T : ℕ) {u : ι → ℝ} (hu : u ∈ simplex ι) (hg : ∀ t < T, ‖g t‖ ≤ G) :
    ∑ t ∈ range T,
        g t (anytimeDualAveraging (entropyMirrorMap ι) (fun k ↦ α / Real.sqrt (k + 1)) g t - u) ≤
      Real.log (Fintype.card ι) / α * Real.sqrt (T + 1) + 2 * α * G ^ 2 * Real.sqrt T := by
  have hlog : 0 ≤ Real.log (Fintype.card ι : ℝ) := by
    apply Real.log_nonneg
    exact Nat.one_le_cast.mpr Fintype.card_pos
  have hda := dualAveraging_anytime_sqrt_regret_le (isQuadraticFenchelCoupling_entropyMirrorMap ι)
    (by norm_num) hα (fun t x ↦ g t x) g T hu
    (fun t _ ↦ (map_sub (g t) _ u).ge) hg (entropyMirrorMap_fenchelCoupling_zero_le ι hu)
  have hsim : α * G ^ 2 / (2 * (1 / 4 : ℝ)) * Real.sqrt T = 2 * α * G ^ 2 * Real.sqrt T := by
    ring
  simpa only [map_sub, hsim] using hda

end DualAveraging

end Game

end OptimizationDynamics
