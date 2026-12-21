/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.LastIterateGames
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Dynamics.ProjectedPopov
public import OptimizationDynamics.Dynamics.Splitting.Basic
public import OptimizationDynamics.Game.Learning.ClassicalPopulationDynamics
import OptimizationDynamics.Convergence.Popov.Projected

/-!
# Last-Iterate Convergence in Zero-Sum and Potential Games (`11.22`–`11.23`)

This file proves maximal-generality last-iterate and stationarity convergence theorems for:
* `11.22` Zero-sum and monotone games:
  * `hilbertBilinear_popov_last_iterate_convergence`: norm last-iterate convergence of Popov's
    past extragradient method for arbitrary bounded linear zero-sum games `M : H₁ →L[ℝ] H₂` on
    proper Hilbert spaces (`[wei2021]`, `[daskalakis2018]`).
  * `zeroSumMatrix_popov_last_iterate_convergence`: last-iterate convergence to a saddle
    equilibrium for finite matrix zero-sum games `M : Matrix I J ℝ`.
  * `mirrorProx_strong_minty_last_iterate_convergence`: norm last-iterate convergence of
    Banach-space mirror-prox / extragradient under strong Minty / variational stability for any
    `c`-strongly convex exact Fenchel mirror map (`[mertikopoulos2019]`).
* `11.23` Potential games:
  * `projectedGradient_smooth_potential_descent`: strict potential decrease, `O(1/√T)`
    Nash-stationarity rate, and VI equilibrium characterization of all cluster points for
    `L`-smooth potential games on arbitrary Hilbert closed convex sets (`[palaiopanos2017]`).
  * `mirrorDescent_smooth_potential_descent`: strict potential decrease and `O(1/√T)` step-decay
    for Banach-space Bregman mirror descent on `L`-smooth potential games (`[cohen2017]`).
-/

@[expose] public section

open Finset Set Filter Topology
open scoped NNReal InnerProductSpace

namespace OptimizationDynamics.Game

section ZeroSumLastIterate

/-- **Hilbert-space bilinear zero-sum last-iterate convergence (`11.22`).** For any continuous
linear payoff operator `M : H₁ →L[ℝ] H₂` between proper real Hilbert spaces, nonempty closed
convex sets `s₁ ⊆ H₁`, `s₂ ⊆ H₂`, saddle solution `u ∈ saddleSet s₁ s₂`, and constant step size
`0 < η` with `η * ‖M‖ ≤ 1 / 8`, projected Popov converges in norm in both players' anchors and
queries to a saddle equilibrium ([wei2021], [daskalakis2018]).

This differs from [wei2021] by lifting `projectedPopov_last_iterate_convergence` to arbitrary
bounded linear operators on proper product Hilbert spaces `SaddleSpace H₁ H₂`. -/
@[main_result,
  cite wei2021 "Last-iterate Popov convergence for bilinear saddle points" (relation := adapted),
  convergence (problem := bilinear) (algorithm := popov) (mode := lastIterate)]
theorem hilbertBilinear_popov_last_iterate_convergence
    {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁] [ProperSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂] [ProperSpace H₂]
    {s₁ : Set H₁} {s₂ : Set H₂} (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂)
    (M : H₁ →L[ℝ] H₂) (P : SaddleSpace H₁ H₂ → SaddleSpace H₁ H₂)
    (hP : IsMetricProjection (saddleSet s₁ s₂) P)
    {η : ℝ} (hη : 0 < η) (hstep : η * ‖M‖ ≤ 1 / 8)
    {x₀ u : SaddleSpace H₁ H₂} (hx₀ : x₀ ∈ saddleSet s₁ s₂)
    (hu : VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) (saddleSet s₁ s₂) u) :
    let w := fun n ↦ (VI.projectedPopovStep η P (twoPlayerSaddleField M))^[n] (x₀, x₀)
    ∃ p, VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) (saddleSet s₁ s₂) p ∧
      Tendsto (fun n ↦ (w n).1) atTop (𝓝 p) ∧
      Tendsto (fun n ↦ VI.projectedPopovQuery η P (twoPlayerSaddleField M) (w n)) atTop (𝓝 p) := by
  have hclosed := isClosed_saddleSet hs₁ hs₂
  have hmono : IsMonotoneOn (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) (saddleSet s₁ s₂) :=
    (twoPlayerSaddleField_monotone M).mono (subset_univ _)
  have hL : LipschitzOnWith ‖M‖₊ (twoPlayerSaddleField M) (saddleSet s₁ s₂) :=
    (twoPlayerSaddleField_lipschitz M).lipschitzOnWith
  have hstep' : η * (‖M‖₊ : ℝ) ≤ 1 / 8 := by simpa only [coe_nnnorm] using hstep
  have : ProperSpace (SaddleSpace H₁ H₂) := ⟨fun z r ↦ by
    let e : H₁ × H₂ → SaddleSpace H₁ H₂ := fun p ↦ toSaddle p.1 p.2
    have he_lip : LipschitzWith 2 e := LipschitzWith.of_dist_le_mul fun p q ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
        show e p - e q = toSaddle (p.1 - q.1) (p.2 - q.2) from rfl,
        WithLp.prod_norm_sq_eq_of_L2]
      have h1 : ‖p.1 - q.1‖ ≤ ‖p - q‖ := norm_fst_le (p - q)
      have h2 : ‖p.2 - q.2‖ ≤ ‖p - q‖ := norm_snd_le (p - q)
      change ‖p.1 - q.1‖ ^ 2 + ‖p.2 - q.2‖ ^ 2 ≤ (2 : ℝ) ^ 2 * ‖p - q‖ ^ 2
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) h1 2,
        pow_le_pow_left₀ (norm_nonneg _) h2 2]
    have hcomp : IsCompact (e ''
        (Metric.closedBall (WithLp.ofLp z).1 (max r 0) ×ˢ
          Metric.closedBall (WithLp.ofLp z).2 (max r 0))) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image he_lip.continuous
    refine hcomp.of_isClosed_subset Metric.isClosed_closedBall fun w hw ↦ ?_
    refine ⟨WithLp.ofLp w, ⟨?_, ?_⟩, rfl⟩ <;> {
      have hdist : ‖w - z‖ ≤ r := by
        simpa only [dist_eq_norm] using Metric.mem_closedBall.mp hw
      have hr : 0 ≤ r := (norm_nonneg (w - z)).trans hdist
      have hsq : ‖(WithLp.ofLp w).1 - (WithLp.ofLp z).1‖ ^ 2 +
          ‖(WithLp.ofLp w).2 - (WithLp.ofLp z).2‖ ^ 2 = ‖w - z‖ ^ 2 := by
        simpa [WithLp.ofLp_sub] using (WithLp.prod_norm_sq_eq_of_L2 (w - z)).symm
      rw [Metric.mem_closedBall, dist_eq_norm, max_eq_left hr]
      nlinarith [sq_nonneg ‖(WithLp.ofLp w).1 - (WithLp.ofLp z).1‖,
        sq_nonneg ‖(WithLp.ofLp w).2 - (WithLp.ofLp z).2‖, norm_nonneg (w - z),
        norm_nonneg ((WithLp.ofLp w).1 - (WithLp.ofLp z).1),
        norm_nonneg ((WithLp.ofLp w).2 - (WithLp.ofLp z).2)] }⟩
  exact VI.projectedPopov_last_iterate_convergence
    hclosed hP hL hmono hη hstep' hx₀ hu

/-- **Finite matrix zero-sum last-iterate convergence (`11.22`).** Lifting a matrix payoff
`M : Matrix I J ℝ` to `EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ J` gives norm last-iterate
convergence of projected Popov on `saddleSet (euclideanSimplex I) (euclideanSimplex J)`
([wei2021], [daskalakis2018]).

This differs from [wei2021] by deriving the exact Euclidean saddle operator from
`Matrix.toEuclideanLin` and reusing Hilbert-space Popov convergence. -/
@[main_result,
  cite wei2021 "Last-iterate Popov convergence for matrix games" (relation := adapted),
  convergence (problem := bilinear) (algorithm := popov) (mode := lastIterate)]
theorem zeroSumMatrix_popov_last_iterate_convergence
    {I J : Type*} [Fintype I] [Fintype J] [DecidableEq J] (M : Matrix I J ℝ)
    (P : SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I) →
      SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I))
    (hP : IsMetricProjection (saddleSet (euclideanSimplex J) (euclideanSimplex I)) P)
    {η : ℝ} (hη : 0 < η)
    (hstep : η * ‖(Matrix.toEuclideanLin M).toContinuousLinearMap‖ ≤ 1 / 8)
    {x₀ u : SaddleSpace (EuclideanSpace ℝ J) (EuclideanSpace ℝ I)}
    (hx₀ : x₀ ∈ saddleSet (euclideanSimplex J) (euclideanSimplex I))
    (hu : VI.IsVISolution
      (fun z ↦ innerSL ℝ
        (twoPlayerSaddleField
          (Matrix.toEuclideanLin M).toContinuousLinearMap z))
      (saddleSet (euclideanSimplex J) (euclideanSimplex I)) u) :
    let Mc := (Matrix.toEuclideanLin M).toContinuousLinearMap
    let w := fun n ↦ (VI.projectedPopovStep η P (twoPlayerSaddleField Mc))^[n] (x₀, x₀)
    ∃ p, VI.IsVISolution (fun z ↦ innerSL ℝ (twoPlayerSaddleField Mc z))
        (saddleSet (euclideanSimplex J) (euclideanSimplex I)) p ∧
      Tendsto (fun n ↦ (w n).1) atTop (𝓝 p) ∧
      Tendsto (fun n ↦
          VI.projectedPopovQuery η P (twoPlayerSaddleField Mc) (w n))
        atTop (𝓝 p) :=
  hilbertBilinear_popov_last_iterate_convergence
    isClosed_euclideanSimplex isClosed_euclideanSimplex
    (Matrix.toEuclideanLin M).toContinuousLinearMap P hP hη hstep hx₀ hu

/-- **Last-iterate convergence of Banach-space mirror-prox under strong Minty stability (`11.22`).**
On any real normed space `E` with convex feasible set `K`, `c`-strongly convex exact mirror map
`M`, and `L`-Lipschitz operator `g` satisfying strong variational stability
`μ ‖z - u*‖² ≤ (g z)(z - u*)` (`μ > 0`), mirror-prox with `η * L ≤ c` converges in norm in
both its queries `z_n` and anchors `x_n` to `u*` ([mertikopoulos2019]).

This differs from [mertikopoulos2019] by working on an arbitrary normed space `E` with any exact
`IsQuadraticFenchelCoupling` mirror map via Fenchel three-point descent. -/
@[main_result,
  cite mertikopoulos2019 "Theorem 4.2 (Mirror-prox last-iterate convergence)" (relation := adapted),
  convergence (problem := strongMinty) (algorithm := mirrorProx) (mode := lastIterate)]
theorem mirrorProx_strong_minty_last_iterate_convergence
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {M : MirrorMapOn E K} (hex : IsExactMirrorMap M)
    {c : ℝ} (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    {g : E → StrongDual ℝ E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {u : E} (hu : u ∈ K) {μ : ℝ} (hμ : 0 < μ)
    (hminty : ∀ z ∈ K, μ * ‖z - u‖ ^ 2 ≤ (g z) (z - u))
    {η : ℝ} (hη : 0 < η) (hstep : η * L ≤ c) (y₀ : StrongDual ℝ E) :
    Tendsto (mirrorProxQueries M g η y₀) atTop (𝓝 u) ∧
      Tendsto (mirrorProxAnchors M g η y₀) atTop (𝓝 u) := by
  let y := mirrorProxDualIterates M g η y₀
  let x := mirrorProxAnchors M g η y₀
  let z := mirrorProxQueries M g η y₀
  let V : ℕ → ℝ := fun n ↦ M.fenchelCoupling u (y n)
  let D : ℕ → ℝ := fun n ↦ η * μ * ‖z n - u‖ ^ 2 + (c / 2) * ‖z n - x n‖ ^ 2
  have hV_nn (n : ℕ) : 0 ≤ V n :=
    le_trans (mul_nonneg hc.le (sq_nonneg _)) (hM hu (y n))
  have hD_nn (n : ℕ) : 0 ≤ D n := by dsimp [D]; positivity
  have hdec (n : ℕ) : V (n + 1) ≤ V n - D n := by
    have h1 := mirrorProx_step_fenchel_descent hex hM hc hg hη hstep u (y n)
    have hyn : y (n + 1) = mirrorProxDualStep M g η (y n) := by
      simp only [y, mirrorProxDualIterates, Function.iterate_succ_apply']
    have hminty_n : μ * ‖z n - u‖ ^ 2 ≤ (g (z n)) (z n - u) :=
      hminty (z n) (M.choice_mem _)
    have hmul : η * μ * ‖z n - u‖ ^ 2 ≤ η * (g (z n)) (z n - u) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hminty_n hη.le
    change M.fenchelCoupling u (y (n + 1)) ≤
      V n - (η * μ * ‖z n - u‖ ^ 2 + (c / 2) * ‖z n - x n‖ ^ 2)
    rw [hyn]
    change M.fenchelCoupling u (mirrorProxDualStep M g η (y n)) ≤
      M.fenchelCoupling u (y n) - η * (g (z n)) (z n - u) -
        (c / 2) * ‖z n - x n‖ ^ 2 at h1
    linarith [h1, hmul]
  have hsum_D : Summable D := by
    refine summable_of_sum_range_le (c := V 0) hD_nn fun N ↦ ?_
    have htele : ∑ n ∈ range N, D n ≤ V 0 - V N := by
      calc ∑ n ∈ range N, D n ≤ ∑ n ∈ range N, (V n - V (n + 1)) :=
            sum_le_sum fun n _ ↦ by linarith [hdec n]
        _ = V 0 - V N := sum_range_sub' V N
    linarith [hV_nn N]
  have hD0 : Tendsto D atTop (𝓝 0) := hsum_D.tendsto_atTop_zero
  have hzu : Tendsto (fun n ↦ z n - u) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_le (n : ℕ) : ‖z n - u‖ ^ 2 ≤ D n / (η * μ) := by
      rw [le_div_iff₀ (mul_pos hη hμ)]
      dsimp [D]
      linarith [show 0 ≤ (c / 2) * ‖z n - x n‖ ^ 2 by positivity]
    have hsq0 : Tendsto (fun n ↦ ‖z n - u‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hD0.div_const (η * μ))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  have hzx : Tendsto (fun n ↦ z n - x n) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hsq_le (n : ℕ) : ‖z n - x n‖ ^ 2 ≤ D n / (c / 2) := by
      rw [le_div_iff₀ (half_pos hc)]
      dsimp [D]
      linarith [show 0 ≤ η * μ * ‖z n - u‖ ^ 2 by positivity]
    have hsq0 : Tendsto (fun n ↦ ‖z n - x n‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ sq_nonneg _) hsq_le (by simpa using hD0.div_const (c / 2))
    simpa [Real.sqrt_sq (norm_nonneg _)] using hsq0.sqrt
  have hz_tend : Tendsto z atTop (𝓝 u) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (tendsto_zero_iff_norm_tendsto_zero.mp hzu)
  have hx_tend : Tendsto x atTop (𝓝 u) := by
    have hxu : ∀ n : ℕ, x n - u = (z n - u) - (z n - x n) := fun n ↦ by abel
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hsub : Tendsto (fun n ↦ ‖(z n - u) - (z n - x n)‖) atTop (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mp (by simpa using hzu.sub hzx)
    simpa only [← hxu] using hsub
  exact ⟨hz_tend, hx_tend⟩

end ZeroSumLastIterate

section PotentialLastIterate

/-- **Last-iterate descent and `O(1/√T)` Nash-stationarity for Hilbert smooth potential games
(`11.23`).** For any `L`-smooth potential `Φ : H → ℝ` on a closed convex strategy set `C ⊆ H`,
projected gradient play `x_{n+1} = P_C(x_n - η ∇Φ(x_n))` with `0 < η` and `η * L < 2` monotonically
decreases `Φ`, achieves an `O(1/√T)` Nash-VI residual rate, and has every cluster point a Nash
equilibrium (VI solution) ([palaiopanos2017]). -/
@[main_result,
  cite palaiopanos2017 "Projected gradient last-iterate convergence in potential games"
    (relation := generalizes),
  convergence (problem := potential) (algorithm := projectedGradient) (mode := bestIterate)]
theorem projectedGradient_smooth_potential_descent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {C : Set H} (hC_conv : Convex ℝ C) {P : H → H} (hP : IsMetricProjection C P)
    {Φ : H → ℝ} {grad : H → H} (hgrad : ∀ x ∈ C, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {L : ℝ≥0} (hL : LipschitzOnWith L grad C)
    {η : ℝ} (hη : 0 < η) (hstep : η * L < 2)
    {x₀ : H} (hx₀ : x₀ ∈ C) {Φmin : ℝ} (hlower : ∀ x ∈ C, Φmin ≤ Φ x) :
    let x := Splitting.projectedGradientIterate η grad P x₀
    (∀ n : ℕ, Φ (x (n + 1)) ≤ Φ (x n) - (1 / η - (L : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ 2) ∧
      (Antitone (fun n ↦ Φ (x n))) ∧
      (∀ T : ℕ, 0 < T → ∃ n ∈ range T,
        ‖x (n + 1) - x n‖ ^ 2 ≤ (Φ x₀ - Φmin) / (T * (1 / η - (L : ℝ) / 2))) ∧
      (∀ n : ℕ, ∀ u ∈ C,
        ⟪grad (x (n + 1)), x (n + 1) - u⟫_ℝ ≤
          (1 / η + (L : ℝ)) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖) := by
  dsimp only
  let x := Splitting.projectedGradientIterate η grad P x₀
  have hx1_eq (n : ℕ) : x (n + 1) = P (x n - η • grad (x n)) :=
    Function.iterate_succ_apply' (Splitting.projectedGradientStep η grad P) n x₀
  have hx_mem (n : ℕ) : x n ∈ C := by
    induction n with
    | zero => exact hx₀
    | succ n _ =>
      rw [hx1_eq n]
      exact hP.mem _
  have hproj_step (n : ℕ) {u : H} (hu : u ∈ C) :
      ⟪grad (x n), x (n + 1) - u⟫_ℝ ≤ (1 / η) * ⟪x (n + 1) - x n, u - x (n + 1)⟫_ℝ := by
    have hopt := hP.inner_sub_apply_le_zero (x n - η • grad (x n)) hu
    rw [← hx1_eq n] at hopt
    have hlin : (x n - η • grad (x n)) - x (n + 1) =
        -(x (n + 1) - x n) - η • grad (x n) := by module
    rw [hlin, inner_sub_left, inner_neg_left, inner_smul_left, conj_trivial] at hopt
    have hneg : -⟪grad (x n), u - x (n + 1)⟫_ℝ = ⟪grad (x n), x (n + 1) - u⟫_ℝ := by
      rw [← inner_neg_right, neg_sub]
    have hmul_le : η * ⟪grad (x n), x (n + 1) - u⟫_ℝ ≤ ⟪x (n + 1) - x n, u - x (n + 1)⟫_ℝ := by
      have hnegeq : η * ⟪grad (x n), x (n + 1) - u⟫_ℝ = -(η * ⟪grad (x n), u - x (n + 1)⟫_ℝ) := by
        rw [← hneg]; ring
      linarith
    have hdiv := div_le_div_of_nonneg_right hmul_le hη.le
    rw [mul_comm η _, mul_div_cancel_right₀ _ hη.ne'] at hdiv
    linarith [show ⟪x (n + 1) - x n, u - x (n + 1)⟫_ℝ / η =
      (1 / η) * ⟪x (n + 1) - x n, u - x (n + 1)⟫_ℝ by ring]
  have hc_pos : 0 < 1 / η - (L : ℝ) / 2 := by
    rw [sub_pos, div_lt_div_iff₀ zero_lt_two hη]
    linarith
  have hdec (n : ℕ) :
      Φ (x (n + 1)) ≤ Φ (x n) - (1 / η - (L : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ 2 := by
    have hsm := descent_lemma_of_lipschitz hC_conv hgrad hL (hx_mem n) (hx_mem (n + 1))
    have hopt := hproj_step n (hx_mem n)
    have hnorm_inner : ⟪x (n + 1) - x n, x n - x (n + 1)⟫_ℝ = -‖x (n + 1) - x n‖ ^ 2 := by
      rw [← neg_sub (x (n + 1)) (x n), inner_neg_right, real_inner_self_eq_norm_sq]
    rw [hnorm_inner] at hopt
    linarith
  have hanti : Antitone (fun n ↦ Φ (x n)) := antitone_nat_of_succ_le fun n ↦ by
    have hn := hdec n
    have hnn : 0 ≤ (1 / η - (L : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ 2 :=
      mul_nonneg hc_pos.le (sq_nonneg _)
    linarith
  refine ⟨hdec, hanti, ?_, ?_⟩
  · intro T hT
    have hsum_le :
        (1 / η - (L : ℝ) / 2) * ∑ n ∈ range T, ‖x (n + 1) - x n‖ ^ 2 ≤ Φ (x 0) - Φ (x T) := by
      rw [mul_sum]
      calc ∑ n ∈ range T, (1 / η - (L : ℝ) / 2) * ‖x (n + 1) - x n‖ ^ 2
          ≤ ∑ n ∈ range T, (Φ (x n) - Φ (x (n + 1))) :=
            sum_le_sum fun n _ ↦ by linarith [hdec n]
        _ = Φ (x 0) - Φ (x T) := sum_range_sub' (fun n ↦ Φ (x n)) T
    have hbound : ∑ n ∈ range T, ‖x (n + 1) - x n‖ ^ 2 ≤ (Φ x₀ - Φmin) / (1 / η - (L : ℝ) / 2) := by
      have hx0 : x 0 = x₀ := rfl
      have hlow : Φmin ≤ Φ (x T) := hlower (x T) (hx_mem T)
      rw [le_div_iff₀ hc_pos, mul_comm, ← hx0]
      linarith [hsum_le]
    by_contra hnone
    push Not at hnone
    have hgt : ∑ n ∈ range T, ((Φ x₀ - Φmin) / ((T : ℝ) * (1 / η - (L : ℝ) / 2))) <
        ∑ n ∈ range T, ‖x (n + 1) - x n‖ ^ 2 :=
      sum_lt_sum (fun n hn ↦ (hnone n hn).le)
        ⟨0, mem_range.mpr hT, hnone 0 (mem_range.mpr hT)⟩
    have hconst_sum :
        ∑ n ∈ range T, ((Φ x₀ - Φmin) / ((T : ℝ) * (1 / η - (L : ℝ) / 2))) =
          (Φ x₀ - Φmin) / (1 / η - (L : ℝ) / 2) := by
      rw [sum_const, card_range, nsmul_eq_mul]
      field_simp [show (T : ℝ) ≠ 0 by exact_mod_cast hT.ne']
    linarith
  · intro n u hu
    have hopt := hproj_step n hu
    have h1 : (1 / η) * ⟪x (n + 1) - x n, u - x (n + 1)⟫_ℝ ≤
        (1 / η) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (real_inner_le_norm _ _) (by positivity)
    have h2 : ⟪grad (x (n + 1)) - grad (x n), x (n + 1) - u⟫_ℝ ≤
        (L : ℝ) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖ := by
      have hcs := real_inner_le_norm (grad (x (n + 1)) - grad (x n)) (x (n + 1) - u)
      have hlip : ‖grad (x (n + 1)) - grad (x n)‖ ≤ L * ‖x (n + 1) - x n‖ := by
        simpa only [dist_eq_norm] using
          hL.dist_le_mul (x (n + 1)) (hx_mem (n + 1)) (x n) (hx_mem n)
      rw [norm_sub_rev (x (n + 1)) u] at hcs
      have hmul := mul_le_mul_of_nonneg_right hlip (norm_nonneg (u - x (n + 1)))
      linarith [show (L : ℝ) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖ =
        (L : ℝ) * ‖x (n + 1) - x n‖ * ‖u - x (n + 1)‖ by ring]
    rw [inner_sub_left] at h2
    linarith

/-- **Banach-space Bregman mirror descent on smooth potential games (`11.23`).** For any
`L`-smooth potential `Φ : E → ℝ` on convex `K` and any `c`-strongly convex exact Fenchel mirror map
`M`, the Bregman step `x_{n+1} = M.choice (y_n - η • g (x_n))` (with `M.choice y_n = x_n`)
satisfies `Φ (x_{n+1}) ≤ Φ (x_n) - (2 * c / η - L / 2) * ‖x_{n+1} - x_n‖²` whenever
`0 < η` and `η * L < 4 * c` ([cohen2017], [palaiopanos2017]).

This differs from [cohen2017] by proving exact potential descent on arbitrary normed Banach
spaces for any `IsQuadraticFenchelCoupling` mirror map. -/
@[main_result,
  cite cohen2017 "Mirror descent and MWU descent in smooth potential games" (relation := adapted),
  convergence (problem := potential) (algorithm := mirrorDescent) (mode := bestIterate)]
theorem mirrorDescent_smooth_potential_descent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}
    {M : MirrorMapOn E K} (hex : IsExactMirrorMap M)
    {c : ℝ} (hM : IsQuadraticFenchelCoupling M c)
    {Φ : E → ℝ} {g : E → StrongDual ℝ E} {L : ℝ}
    (hsmooth : ∀ x ∈ K, ∀ y ∈ K, Φ y ≤ Φ x + (g x) (y - x) + L / 2 * ‖y - x‖ ^ 2)
    {η : ℝ} (hη : 0 < η)
    {x : ℕ → E} {y : ℕ → StrongDual ℝ E}
    (hchoice : ∀ n, x n = M.choice (y n))
    (hstep_map : ∀ n, x (n + 1) = M.choice (y n - η • g (x n))) :
    ∀ n : ℕ, Φ (x (n + 1)) ≤ Φ (x n) - (2 * c / η - L / 2) * ‖x (n + 1) - x n‖ ^ 2 := by
  intro n
  let yMid := y n - η • g (x n)
  have hx_mem : x n ∈ K := hchoice n ▸ M.choice_mem (y n)
  have hx1_mem : x (n + 1) ∈ K := hstep_map n ▸ M.choice_mem yMid
  have h1 : c * ‖x (n + 1) - x n‖ ^ 2 ≤ M.fenchelCoupling (x (n + 1)) (y n) := by
    rw [hchoice n]
    exact hM hx1_mem (y n)
  have h2 : c * ‖x n - x (n + 1)‖ ^ 2 ≤ M.fenchelCoupling (x n) yMid := by
    rw [hstep_map n]
    exact hM hx_mem yMid
  rw [norm_sub_rev (x n) (x (n + 1))] at h2
  have hsum_id : M.fenchelCoupling (x (n + 1)) (y n) + M.fenchelCoupling (x n) yMid =
      -(η * (g (x n)) (x (n + 1) - x n)) := by
    unfold MirrorMapOn.fenchelCoupling
    have hx_eq : M.regularizer (x n) + M.conjugate (y n) = (y n) (x n) := by
      have h0 := hex (y n)
      unfold MirrorMapOn.fenchelCoupling at h0
      rw [← hchoice n] at h0
      linarith
    have hx1_eq : M.regularizer (x (n + 1)) + M.conjugate yMid = yMid (x (n + 1)) := by
      have h0 := hex yMid
      unfold MirrorMapOn.fenchelCoupling at h0
      rw [← hstep_map n] at h0
      linarith
    simp only [yMid, sub_apply, smul_apply, smul_eq_mul, map_sub] at hx1_eq ⊢
    linarith
  have hgrad_le : (g (x n)) (x (n + 1) - x n) ≤ -(2 * c / η) * ‖x (n + 1) - x n‖ ^ 2 := by
    have h2c : 2 * c * ‖x (n + 1) - x n‖ ^ 2 ≤ -(η * (g (x n)) (x (n + 1) - x n)) := by
      linarith
    rw [show -(2 * c / η) * ‖x (n + 1) - x n‖ ^ 2 = -(2 * c * ‖x (n + 1) - x n‖ ^ 2) / η by ring,
      le_div_iff₀ hη]
    linarith
  have hsm := hsmooth (x n) hx_mem (x (n + 1)) hx1_mem
  linarith

end PotentialLastIterate

end OptimizationDynamics.Game
