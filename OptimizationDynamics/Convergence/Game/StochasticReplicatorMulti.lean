/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.GlobalMultiSDE
public import OptimizationDynamics.Probability.Multidim.LyapunovFokkerPlanck
public import OptimizationDynamics.Game.Learning.EvolutionaryDynamics
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.Multidim.EulerGrid

/-! # Multidimensional `d`-Simplex Stochastic Replicator Dynamics (`11.20`)

This module upgrades the 2-strategy scalar log-odds stochastic replicator analysis in
`OptimizationDynamics.Convergence.Game.EvolutionaryDynamics` to arbitrary `d`-strategy simplex
dynamics on
`Δ^{d-1}` driven by `m`-dimensional orthogonal filtered Brownian motion `W` (`MultiState d` logit
coordinates `Y_t` with strategy shares `X_t = multiSoftmax Y_t`):

* `multiSoftmax`, `multiLogit`: diffeomorphic simplex–logit coordinates with global Lipschitz
  bound (`lipschitzWith_multiSoftmax`) and strict positive invariance
  (`multiSoftmax_mem_positiveSimplex`).
* `multiReplicatorData`: global `NonautonomousMultiSDEData` for the Itô-corrected logit SDE
  `dY_i = (v_i(softmax Y) - ½ ∑_j σ_{i,j}²) dt + ∑_j σ_{i,j} dW^j`.
* `sigmoidLinearSmoothData`: bounded `C²` sigmoid-of-linear-functional `MultiItoSmoothData d`.
* `klSoftmaxSmoothData`: bounded-derivative `C²` relative entropy `KL(p ‖ multiSoftmax y)` valid
  for **every** `p ∈ simplex (Fin d)` (both interior and boundary ESS / Nash equilibria).
* `multi_stochastic_replicator_exists_unique`: global `[0, ∞)` strong existence, uniqueness, a.s.
  continuity, and strict `positiveSimplex (Fin d)` invariance.
* `multi_stochastic_replicator_dominated_exit_prob`: explicit `[0, T]` exit/invasion probability
  bound for any strategy strictly dominated by any pure/mixed reference `q ∈ simplex (Fin d)`.
* `multi_stochastic_replicator_dominated_extinction`: exponential tail decay and almost-sure
  continuous-time extinction of strictly dominated strategies on the full `d`-simplex.
* `multi_stochastic_replicator_kl_ess_decay`: exact KL-divergence generator cancellation and
  exponential Lyapunov decay to the noise ball (exact zero-offset decay under common noise) for
  both interior and boundary ESS / strongly stable games.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset Topology
open MathFin.FilteredIto.CommonPredictable (trimMeasureT timeMeasureT)
open MathFin.FilteredIto.CommonStopping (IsStop)
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.Game
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.Game

section SimplexLogit

/-- Softmax map from Euclidean logit space `MultiState d` to the simplex `Fin d → ℝ`. -/
noncomputable def multiSoftmax {d : ℕ} (y : MultiState d) : Fin d → ℝ :=
  softmax (fun i ↦ y i)

/-- Logit map from strictly positive simplex vectors to `MultiState d`. -/
noncomputable def multiLogit {d : ℕ} (p : Fin d → ℝ) : MultiState d :=
  WithLp.toLp 2 (fun i ↦ Real.log (p i))

@[original, nolint taxonomy]
lemma multiSoftmax_mem_positiveSimplex {d : ℕ} [NeZero d] (y : MultiState d) :
    multiSoftmax y ∈ positiveSimplex (Fin d) :=
  softmax_mem_positiveSimplex (fun i ↦ y i)

@[original, nolint taxonomy]
lemma multiSoftmax_mem_simplex {d : ℕ} [NeZero d] (y : MultiState d) :
    multiSoftmax y ∈ simplex (Fin d) :=
  softmax_mem_simplex (fun i ↦ y i)

@[original, nolint taxonomy]
lemma multiSoftmax_multiLogit {d : ℕ} {p : Fin d → ℝ} (hp : p ∈ positiveSimplex (Fin d)) :
    multiSoftmax (multiLogit p) = p := by
  ext i
  simp only [multiSoftmax, multiLogit, softmax_apply]
  simp_rw [Real.exp_log (hp.1 _)]
  rw [hp.2, div_one]

/-- `logSumExp` is `1`-Lipschitz in the `ℓ^∞` norm (and hence on `MultiState d`). -/
@[folklore, nolint taxonomy]
lemma abs_logSumExp_sub_le {d : ℕ} [NeZero d] (y z : MultiState d) :
    |logSumExp (fun i ↦ y i) - logSumExp (fun i ↦ z i)| ≤ ‖y - z‖ := by
  have hbound (a b : MultiState d) :
      logSumExp (fun i ↦ a i) - logSumExp (fun i ↦ b i) ≤ ‖a - b‖ := by
    have hsum : ∑ i : Fin d, Real.exp (a i) ≤
        Real.exp ‖a - b‖ * ∑ i : Fin d, Real.exp (b i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [← Real.exp_add]
      refine Real.exp_le_exp.mpr ?_
      have hi : a i - b i ≤ ‖a - b‖ :=
        (le_abs_self _).trans (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (a - b) i)
      linarith
    have hb_pos : 0 < ∑ i : Fin d, Real.exp (b i) :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have ha_pos : 0 < ∑ i : Fin d, Real.exp (a i) :=
      Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hlog := Real.log_le_log ha_pos hsum
    rw [Real.log_mul (Real.exp_pos _).ne' hb_pos.ne', Real.log_exp] at hlog
    change Real.log (∑ i : Fin d, Real.exp (a i)) -
      Real.log (∑ i : Fin d, Real.exp (b i)) ≤ ‖a - b‖
    linarith
  refine abs_le.mpr ⟨?_, hbound y z⟩
  have h := hbound z y
  rw [norm_sub_rev] at h
  linarith

/-- Global Lipschitz property of each coordinate of `multiSoftmax` (with constant `1`). -/
@[folklore, nolint taxonomy]
lemma abs_multiSoftmax_sub_le {d : ℕ} [NeZero d] (y z : MultiState d) (i : Fin d) :
    |multiSoftmax y i - multiSoftmax z i| ≤ 2 * ‖y - z‖ := by
  have h1 : ∀ u v : ℝ, |Real.exp u - Real.exp v| ≤ max (Real.exp u) (Real.exp v) * |u - v| :=
    fun u v ↦ by
      have hsub : ∀ a b : ℝ, a ≤ b → Real.exp b - Real.exp a ≤ Real.exp b * (b - a) :=
        fun a b hab ↦ by
          have := Real.exp_le_exp.mpr (le_refl b)
          have hcv := Convex.norm_image_sub_le_of_norm_deriv_le (s := Set.Icc a b)
            (f := Real.exp) (fun x _ ↦ Real.differentiableAt_exp)
            (fun x hx ↦ by
              rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
              exact Real.exp_le_exp.mpr hx.2)
            (convex_Icc a b) (Set.left_mem_Icc.mpr hab) (Set.right_mem_Icc.mpr hab)
          simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab),
            abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hab))] using hcv
      rcases le_total u v with huv | hvu
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr huv)),
          abs_sub_comm u v, abs_of_nonneg (sub_nonneg.mpr huv)]
        exact (hsub u v huv).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
          (sub_nonneg.mpr huv))
      · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hvu)),
          abs_of_nonneg (sub_nonneg.mpr hvu)]
        exact (hsub v u hvu).trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
          (sub_nonneg.mpr hvu))
  let u := y i - logSumExp (fun k ↦ y k)
  let v := z i - logSumExp (fun k ↦ z k)
  have hu : Real.exp u ≤ 1 := by
    rw [← softmax_eq_exp_sub]
    exact le_one_of_mem_simplex (multiSoftmax_mem_simplex y) i
  have hv : Real.exp v ≤ 1 := by
    rw [← softmax_eq_exp_sub]
    exact le_one_of_mem_simplex (multiSoftmax_mem_simplex z) i
  have hmax_le : max (Real.exp u) (Real.exp v) ≤ 1 := max_le hu hv
  have hdiff : |u - v| ≤ 2 * ‖y - z‖ := by
    have hi : |y i - z i| ≤ ‖y - z‖ := by
      simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (y - z) i
    have hl := abs_logSumExp_sub_le y z
    calc |u - v|
        = |(y i - z i) - (logSumExp (fun k ↦ y k) - logSumExp (fun k ↦ z k))| := by
            dsimp only [u, v]; ring_nf
      _ ≤ |y i - z i| + |logSumExp (fun k ↦ y k) - logSumExp (fun k ↦ z k)| := abs_sub _ _
      _ ≤ ‖y - z‖ + ‖y - z‖ := add_le_add hi hl
      _ = 2 * ‖y - z‖ := by ring
  change |softmax (fun k ↦ y k) i - softmax (fun k ↦ z k) i| ≤ 2 * ‖y - z‖
  rw [softmax_eq_exp_sub, softmax_eq_exp_sub]
  calc |Real.exp u - Real.exp v|
      ≤ max (Real.exp u) (Real.exp v) * |u - v| := h1 u v
    _ ≤ 1 * (2 * ‖y - z‖) := mul_le_mul hmax_le hdiff (abs_nonneg _) (by norm_num)
    _ = 2 * ‖y - z‖ := one_mul _

/-- `multiSoftmax : MultiState d → Fin d → ℝ` is globally `2`-Lipschitz (in the sup norm). -/
@[folklore, nolint taxonomy]
theorem lipschitzWith_multiSoftmax {d : ℕ} [NeZero d] :
    LipschitzWith 2 (multiSoftmax (d := d)) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [dist_pi_le_iff (by positivity)]
  intro i
  simpa [Real.dist_eq, dist_eq_norm] using abs_multiSoftmax_sub_le y z i

@[original, nolint taxonomy]
lemma continuous_multiSoftmax {d : ℕ} [NeZero d] : Continuous (multiSoftmax (d := d)) :=
  lipschitzWith_multiSoftmax.continuous

/-- Squared Euclidean row norm `∑_j σ_{i,j}²` of the strategy volatility matrix. -/
def rowVolSq {d m : ℕ} (σ : Fin d → Fin m → ℝ) (i : Fin d) : ℝ :=
  ∑ j : Fin m, (σ i j) ^ 2

@[original, nolint taxonomy]
lemma rowVolSq_nonneg {d m : ℕ} (σ : Fin d → Fin m → ℝ) (i : Fin d) : 0 ≤ rowVolSq σ i :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Drift of the `d`-strategy Itô-corrected stochastic replicator logit SDE:
`b_i(y) = v_i(softmax y) - ½ ∑_j σ_{i,j}²`. -/
noncomputable def multiReplicatorLogitDrift {d m : ℕ}
    (v : (Fin d → ℝ) → Fin d → ℝ) (σ : Fin d → Fin m → ℝ) (y : MultiState d) : MultiState d :=
  WithLp.toLp 2 (fun i ↦ v (multiSoftmax y) i - (1 / 2 : ℝ) * rowVolSq σ i)

/-- Constant diffusion column `j ↦ (i ↦ σ i j)` in `MultiState d`. -/
noncomputable def multiReplicatorDiffCol {d m : ℕ}
    (σ : Fin d → Fin m → ℝ) (j : Fin m) : MultiState d :=
  WithLp.toLp 2 (fun i ↦ σ i j)

@[original, nolint taxonomy]
lemma lipschitzWith_multiReplicatorLogitDrift {d m : ℕ} [NeZero d]
    {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ) :
    LipschitzWith (2 * Lv * (Real.sqrt d).toNNReal) (multiReplicatorLogitDrift v σ) := by
  refine LipschitzWith.of_dist_le_mul fun y z ↦ ?_
  rw [dist_eq_norm, dist_eq_norm, EuclideanSpace.norm_eq]
  have hterm (i : Fin d) :
      ‖(multiReplicatorLogitDrift v σ y - multiReplicatorLogitDrift v σ z) i‖ ^ 2 ≤
        (2 * (Lv : ℝ) * ‖y - z‖) ^ 2 := by
    have hci : (multiReplicatorLogitDrift v σ y - multiReplicatorLogitDrift v σ z) i =
        v (multiSoftmax y) i - v (multiSoftmax z) i := by
      change (v (multiSoftmax y) i - (1 / 2 : ℝ) * rowVolSq σ i) -
        (v (multiSoftmax z) i - (1 / 2 : ℝ) * rowVolSq σ i) = _
      ring
    rw [hci]
    have h1 : |v (multiSoftmax y) i - v (multiSoftmax z) i| ≤
        dist (v (multiSoftmax y)) (v (multiSoftmax z)) := by
      simpa [Real.dist_eq] using dist_le_pi_dist (v (multiSoftmax y)) (v (multiSoftmax z)) i
    have h2 : dist (v (multiSoftmax y)) (v (multiSoftmax z)) ≤
        (Lv : ℝ) * dist (multiSoftmax y) (multiSoftmax z) :=
      hv.dist_le_mul _ _
    have h3 : dist (multiSoftmax y) (multiSoftmax z) ≤ 2 * ‖y - z‖ := by
      simpa [dist_eq_norm] using lipschitzWith_multiSoftmax.dist_le_mul y z
    have hle : ‖v (multiSoftmax y) i - v (multiSoftmax z) i‖ ≤ 2 * (Lv : ℝ) * ‖y - z‖ := by
      rw [Real.norm_eq_abs]
      calc |v (multiSoftmax y) i - v (multiSoftmax z) i|
          ≤ (Lv : ℝ) * (2 * ‖y - z‖) := h1.trans (h2.trans
              (mul_le_mul_of_nonneg_left h3 Lv.coe_nonneg))
        _ = 2 * (Lv : ℝ) * ‖y - z‖ := by ring
    exact pow_le_pow_left₀ (norm_nonneg _) hle 2
  calc √(∑ i : Fin d, ‖(multiReplicatorLogitDrift v σ y - multiReplicatorLogitDrift v σ z) i‖ ^ 2)
      ≤ √(∑ _i : Fin d, (2 * (Lv : ℝ) * ‖y - z‖) ^ 2) :=
        Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ hterm i)
    _ = √((d : ℝ) * (2 * (Lv : ℝ) * ‖y - z‖) ^ 2) := by
        simp [Finset.sum_const, Fintype.card_fin, nsmul_eq_mul]
    _ = √(d : ℝ) * (2 * (Lv : ℝ) * ‖y - z‖) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (by positivity)]
    _ = ((2 * Lv * (Real.sqrt d).toNNReal : ℝ≥0) : ℝ) * ‖y - z‖ := by
        simp only [NNReal.coe_mul, NNReal.coe_ofNat, Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
        ring

/-- Nonautonomous SDE data for the `d`-strategy stochastic replicator logit SDE. -/
noncomputable def multiReplicatorData {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {d m : ℕ} [NeZero d] {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ) : NonautonomousMultiSDEData ℱ μ d m :=
  NonautonomousMultiSDEData.ofDeterministic
    (fun _ y ↦ multiReplicatorLogitDrift v σ y)
    (fun _ _ j ↦ multiReplicatorDiffCol σ j)
    ((lipschitzWith_multiReplicatorLogitDrift hv σ).continuous.comp continuous_snd)
    (fun _ ↦ continuous_const)
    (fun _ ↦ lipschitzWith_multiReplicatorLogitDrift hv σ)
    (fun _ _ ↦ LipschitzWith.const _)

end SimplexLogit

section SmoothLyapunovFunctions

private lemma norm_innerSL_le {d : ℕ} (v : MultiState d) : ‖innerSL ℝ v‖ ≤ ‖v‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg v) fun h ↦ by
    simpa [Real.norm_eq_abs] using abs_real_inner_le_norm v h

/-- Bounded `C²` sigmoid-of-linear-functional Lyapunov function
`V(y) = sigmoid (α * ∑_k w_k y_k)` on `MultiState d`. -/
noncomputable def sigmoidLinearSmoothData {d : ℕ} (w : MultiState d) (α : ℝ) :
    MultiItoSmoothData d where
  f _ y := sigmoid (α * ⟪w, y⟫)
  ft _ _ := 0
  fx _ y := (α * sigmoid (α * ⟪w, y⟫) * (1 - sigmoid (α * ⟪w, y⟫))) • innerSL ℝ w
  fxx _ y :=
    let s := sigmoid (α * ⟪w, y⟫)
    (α ^ 2 * s * (1 - s) * (1 - 2 * s)) •
      (innerSL ℝ w).smulRight (innerSL ℝ w)
  hasDerivAt_t t y := hasDerivAt_const t _
  hasFDerivAt_x _ y := by
    have hlin : HasFDerivAt (fun z : MultiState d ↦ α * ⟪w, z⟫) (α • innerSL ℝ w) y :=
      (innerSL ℝ w).hasFDerivAt.const_mul α
    have hcomp := (hasDerivAt_sigmoid (α * ⟪w, y⟫)).comp_hasFDerivAt y hlin
    refine hcomp.congr_fderiv ?_
    ext h
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  hasFDerivAt_xx _ y := by
    let g (t : ℝ) : ℝ := α * sigmoid t * (1 - sigmoid t)
    have hg (t : ℝ) : HasDerivAt g (α * sigmoid t * (1 - sigmoid t) * (1 - 2 * sigmoid t))
        t := by
      have hs := hasDerivAt_sigmoid t
      have h1 := (hs.const_mul α).mul ((hasDerivAt_const t (1 : ℝ)).sub hs)
      refine h1.congr_deriv ?_
      change α * (sigmoid t * (1 - sigmoid t)) * (1 - sigmoid t) +
        α * sigmoid t * (0 - sigmoid t * (1 - sigmoid t)) = _
      ring
    have hlin : HasFDerivAt (fun z : MultiState d ↦ α * ⟪w, z⟫) (α • innerSL ℝ w) y :=
      (innerSL ℝ w).hasFDerivAt.const_mul α
    have hsc := (hg (α * ⟪w, y⟫)).comp_hasFDerivAt y hlin
    have hsm := hsc.smul_const (innerSL ℝ w)
    refine hsm.congr_fderiv ?_
    ext h k
    simp only [ContinuousLinearMap.smulRight_apply, smul_apply,
      innerSL_apply_apply, smul_eq_mul]
    ring
  continuous_ft := continuous_const
  continuous_fx := by
    have hs : Continuous (fun p : ℝ × MultiState d ↦ sigmoid (α * ⟪w, p.2⟫)) :=
      lipschitzWith_sigmoid.continuous.comp
        (continuous_const.mul ((innerSL ℝ w).continuous.comp continuous_snd))
    exact ((continuous_const.mul hs).mul (continuous_const.sub hs)).smul continuous_const
  continuous_fxx := by
    have hs : Continuous (fun p : ℝ × MultiState d ↦ sigmoid (α * ⟪w, p.2⟫)) :=
      lipschitzWith_sigmoid.continuous.comp
        (continuous_const.mul ((innerSL ℝ w).continuous.comp continuous_snd))
    exact ((((continuous_const.mul hs).mul (continuous_const.sub hs)).mul
      (continuous_const.sub (continuous_const.mul hs)))).smul continuous_const
  bound := max |α| (α ^ 2) * max ‖w‖ (‖w‖ ^ 2)
  bound_nonneg := by positivity
  ft_bound _ _ := by simp only [abs_zero]; positivity
  fx_bound _ y := by
    set s := sigmoid (α * ⟪w, y⟫)
    have hs0 : 0 ≤ s := (sigmoid_pos _).le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (sigmoid_lt_one _).le
    have hs_prod : s * (1 - s) ≤ 1 := by nlinarith
    rw [norm_smul, Real.norm_eq_abs]
    have h1 : |α * s * (1 - s)| ≤ max |α| (α ^ 2) := by
      rw [mul_assoc, abs_mul, abs_of_nonneg (mul_nonneg hs0 hs1)]
      exact (mul_le_mul_of_nonneg_left hs_prod (abs_nonneg α)).trans (by simp)
    exact mul_le_mul h1 ((norm_innerSL_le w).trans (le_max_left ‖w‖ (‖w‖ ^ 2)))
      (norm_nonneg _) (by positivity)
  fxx_bound _ y := by
    set s := sigmoid (α * ⟪w, y⟫)
    have hs0 : 0 ≤ s := (sigmoid_pos _).le
    have hs1 : 0 ≤ 1 - s := sub_nonneg.mpr (sigmoid_lt_one _).le
    have hs_prod : s * (1 - s) ≤ 1 := by nlinarith
    have h12 : |1 - 2 * s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hc : |α ^ 2 * s * (1 - s) * (1 - 2 * s)| ≤ max |α| (α ^ 2) := by
      rw [show α ^ 2 * s * (1 - s) * (1 - 2 * s) = α ^ 2 * (s * (1 - s)) * (1 - 2 * s) by ring,
        abs_mul, abs_mul, abs_of_nonneg (sq_nonneg α), abs_of_nonneg (mul_nonneg hs0 hs1)]
      calc α ^ 2 * (s * (1 - s)) * |1 - 2 * s|
          ≤ α ^ 2 * 1 * 1 := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hs_prod (sq_nonneg α)) h12
              (abs_nonneg _) (by positivity)
        _ = α ^ 2 := by ring
        _ ≤ max |α| (α ^ 2) := le_max_right _ _
    have hclm : ‖(innerSL ℝ w).smulRight (innerSL ℝ w)‖ ≤ max ‖w‖ (‖w‖ ^ 2) := by
      refine (ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h ↦ ?_)
      rw [ContinuousLinearMap.smulRight_apply, norm_smul, Real.norm_eq_abs]
      have hh : |⟪w, h⟫| ≤ ‖w‖ * ‖h‖ := abs_real_inner_le_norm w h
      calc |⟪w, h⟫| * ‖innerSL ℝ w‖ ≤ (‖w‖ * ‖h‖) * ‖w‖ :=
            mul_le_mul hh (norm_innerSL_le w) (norm_nonneg _) (by positivity)
        _ = ‖w‖ ^ 2 * ‖h‖ := by ring
        _ ≤ max ‖w‖ (‖w‖ ^ 2) * ‖h‖ :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg h)
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul hc hclm (norm_nonneg _) (by positivity)

/-- Relative entropy `y ↦ KL(p ‖ multiSoftmax y)` expressed directly in logit coordinates:
`∑_i p_i log p_i - ∑_i p_i y_i + logSumExp y`. -/
noncomputable def klSoftmaxFn {d : ℕ} (p : Fin d → ℝ) (y : MultiState d) : ℝ :=
  (∑ i : Fin d, p i * Real.log (p i)) - (∑ i : Fin d, p i * y i) + logSumExp (fun i ↦ y i)

@[original, nolint taxonomy]
lemma klSoftmaxFn_eq_relativeEntropy {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : p ∈ simplex (Fin d)) (y : MultiState d) :
    klSoftmaxFn p y = relativeEntropy p (multiSoftmax y) := by
  unfold klSoftmaxFn relativeEntropy multiSoftmax
  have hlog : ∀ i : Fin d, Real.log (softmax (fun k ↦ y k) i) =
      y i - logSumExp (fun k ↦ y k) := fun i ↦ log_softmax (fun k ↦ y k) i
  have hsum : ∑ i : Fin d, p i * (Real.log (p i) - Real.log (softmax (fun k ↦ y k) i)) =
      (∑ i : Fin d, p i * Real.log (p i)) -
        ∑ i : Fin d, p i * (y i - logSumExp (fun k ↦ y k)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hlog i, mul_sub]
  rw [hsum]
  have h1 : ∑ i : Fin d, p i * (y i - logSumExp (fun k ↦ y k)) =
      (∑ i : Fin d, p i * y i) - logSumExp (fun k ↦ y k) := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
  rw [h1]; ring

@[original, nolint taxonomy]
lemma klSoftmaxFn_nonneg {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : p ∈ simplex (Fin d)) (y : MultiState d) : 0 ≤ klSoftmaxFn p y := by
  rw [klSoftmaxFn_eq_relativeEntropy hp y]
  exact relativeEntropy_nonneg_of_mem hp (multiSoftmax_mem_positiveSimplex y)

/-- Fréchet derivative of `y ↦ logSumExp y` is `h ↦ ∑_i softmax(y)_i * h_i`. -/
@[folklore, nolint taxonomy]
lemma hasFDerivAt_logSumExp {d : ℕ} [NeZero d] (y : MultiState d) :
    HasFDerivAt (fun z : MultiState d ↦ logSumExp (fun i ↦ z i))
      (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y))) y := by
  have hsum_d : HasFDerivAt (fun z : MultiState d ↦ ∑ i : Fin d, Real.exp (z i))
      (∑ i : Fin d, Real.exp (y i) • innerSL ℝ (basisVec d i)) y := by
    refine HasFDerivAt.fun_sum fun i _ ↦ ?_
    have hc : HasFDerivAt (fun z : MultiState d ↦ z i) (innerSL ℝ (basisVec d i)) y := by
      have heq : (fun z : MultiState d ↦ z i) = fun z ↦ ⟪basisVec d i, z⟫ := by
        ext z; simp [PiLp.inner_apply, basisVec]
      rw [heq]; exact (innerSL ℝ (basisVec d i)).hasFDerivAt
    exact (Real.hasDerivAt_exp (y i)).comp_hasFDerivAt y hc
  have hpos : ∑ i : Fin d, Real.exp (y i) ≠ 0 :=
    (Finset.sum_pos (fun i _ ↦ Real.exp_pos _) Finset.univ_nonempty).ne'
  have hlog := (Real.hasDerivAt_log hpos).comp_hasFDerivAt y hsum_d
  refine hlog.congr_fderiv ?_
  ext h
  simp only [smul_apply, _root_.sum_apply,
    innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
    multiSoftmax, softmax_apply, basisVec, inv_mul_eq_div]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hdot : ∑ k : Fin d, h k * (PiLp.single 2 i (1 : ℝ) : MultiState d) k = h i := by
    simp [PiLp.single_apply]
  rw [hdot]; ring

/-- Fréchet derivative of `y ↦ multiSoftmax y i`. -/
@[folklore, nolint taxonomy]
lemma hasFDerivAt_multiSoftmax_coord {d : ℕ} [NeZero d] (y : MultiState d) (i : Fin d) :
    HasFDerivAt (fun z : MultiState d ↦ multiSoftmax z i)
      (multiSoftmax y i • (innerSL ℝ (basisVec d i) -
        innerSL ℝ (WithLp.toLp 2 (multiSoftmax y)))) y := by
  have heq : (fun z : MultiState d ↦ multiSoftmax z i) =
      fun z ↦ Real.exp (z i - logSumExp (fun k ↦ z k)) := by
    ext z; exact softmax_eq_exp_sub (fun k ↦ z k) i
  rw [heq]
  have hc : HasFDerivAt (fun z : MultiState d ↦ z i) (innerSL ℝ (basisVec d i)) y := by
    have hdot : (fun z : MultiState d ↦ z i) = fun z ↦ ⟪basisVec d i, z⟫ := by
      ext z; simp [PiLp.inner_apply, basisVec]
    rw [hdot]; exact (innerSL ℝ (basisVec d i)).hasFDerivAt
  have hcomp := (Real.hasDerivAt_exp (y i - logSumExp (fun k ↦ y k))).comp_hasFDerivAt y
    (hc.sub (hasFDerivAt_logSumExp y))
  refine hcomp.congr_fderiv ?_
  ext h
  simp only [smul_apply, sub_apply,
    innerSL_apply_apply, smul_eq_mul, multiSoftmax]
  rw [← softmax_eq_exp_sub]

/-- Smooth `C²` KL-divergence Lyapunov data `KL(p ‖ multiSoftmax y)` with uniformly bounded first
and second Fréchet derivatives (`bound = 2`), valid for EVERY `p ∈ simplex (Fin d)`. -/
noncomputable def klSoftmaxSmoothData {d : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : p ∈ simplex (Fin d)) : MultiItoSmoothData d where
  f _ y := klSoftmaxFn p y
  ft _ _ := 0
  fx _ y := innerSL ℝ (WithLp.toLp 2 (multiSoftmax y - p))
  fxx _ y :=
    (∑ i : Fin d, multiSoftmax y i •
      (innerSL ℝ (basisVec d i)).smulRight (innerSL ℝ (basisVec d i))) -
    (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y))).smulRight
      (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y)))
  hasDerivAt_t t y := hasDerivAt_const t _
  hasFDerivAt_x _ y := by
    unfold klSoftmaxFn
    have h1 := hasFDerivAt_const (𝕜 := ℝ) (E := MultiState d)
      (∑ i : Fin d, p i * Real.log (p i)) y
    have h2 : HasFDerivAt (fun z : MultiState d ↦ ∑ i : Fin d, p i * z i)
        (innerSL ℝ (WithLp.toLp 2 p : MultiState d)) y := by
      have heq : (fun z : MultiState d ↦ ∑ i : Fin d, p i * z i) =
          fun z ↦ ⟪(WithLp.toLp 2 p : MultiState d), z⟫ := by
        ext z; simp [PiLp.inner_apply, mul_comm]
      rw [heq]; exact (innerSL ℝ (WithLp.toLp 2 p : MultiState d)).hasFDerivAt
    have h3 := hasFDerivAt_logSumExp y
    refine ((h1.sub h2).add h3).congr_fderiv ?_
    ext h
    simp only [add_apply, neg_apply,
      innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      zero_sub, Pi.sub_apply]
    rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change -(h i * p i) + h i * multiSoftmax y i = h i * (multiSoftmax y i - p i)
    ring
  hasFDerivAt_xx _ y := by
    have heq : (fun z : MultiState d ↦
          innerSL ℝ (WithLp.toLp 2 (multiSoftmax z - p) : MultiState d)) =
        fun z ↦ (∑ i : Fin d, multiSoftmax z i • innerSL ℝ (basisVec d i)) -
          innerSL ℝ (WithLp.toLp 2 p : MultiState d) := by
      ext z h
      simp only [sub_apply, _root_.sum_apply, smul_apply, innerSL_apply_apply, PiLp.inner_apply,
        RCLike.inner_apply, conj_trivial, smul_eq_mul, Pi.sub_apply, basisVec]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [PiLp.single_apply, mul_sub]; ring
    rw [heq]
    have hsum : HasFDerivAt
        (fun z : MultiState d ↦ ∑ i : Fin d, multiSoftmax z i • innerSL ℝ (basisVec d i))
        (∑ i : Fin d, (multiSoftmax y i • (innerSL ℝ (basisVec d i) -
          innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d))).smulRight
          (innerSL ℝ (basisVec d i))) y :=
      HasFDerivAt.fun_sum fun i _ ↦
        (hasFDerivAt_multiSoftmax_coord y i).smul_const (innerSL ℝ (basisVec d i))
    refine (hsum.sub (hasFDerivAt_const
      (innerSL ℝ (WithLp.toLp 2 p : MultiState d)) y)).congr_fderiv ?_
    ext h k
    simp only [sub_zero, sub_apply, _root_.sum_apply, ContinuousLinearMap.smulRight_apply,
      smul_apply, innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply,
      conj_trivial, basisVec, PiLp.single_apply]
    have hdot (v : MultiState d) (i : Fin d) :
        ∑ r : Fin d, v r * (if r = i then (1 : ℝ) else 0) = v i := by simp
    simp_rw [hdot]
    rw [show (∑ i : Fin d, multiSoftmax y i * (h i - ∑ r : Fin d, h r * multiSoftmax y r) * k i) =
        (∑ i : Fin d, multiSoftmax y i * (h i * k i)) -
          (∑ i : Fin d, h i * multiSoftmax y i) * (∑ i : Fin d, k i * multiSoftmax y i) by
      have hterm (i : Fin d) :
          multiSoftmax y i * (h i - ∑ r : Fin d, h r * multiSoftmax y r) * k i =
          multiSoftmax y i * (h i * k i) -
            (k i * multiSoftmax y i) * (∑ r : Fin d, h r * multiSoftmax y r) := by ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; ring]
  continuous_ft := continuous_const
  continuous_fx := by
    have hsm : Continuous (fun q : ℝ × MultiState d ↦
        (WithLp.toLp 2 (multiSoftmax q.2 - p) : MultiState d)) :=
      (PiLp.continuous_toLp 2 _).comp ((continuous_multiSoftmax.comp continuous_snd).sub
        continuous_const)
    exact (innerSL ℝ).continuous.comp hsm
  continuous_fxx := by
    have hsm_i (i : Fin d) : Continuous (fun q : ℝ × MultiState d ↦ multiSoftmax q.2 i) :=
      (continuous_apply i).comp (continuous_multiSoftmax.comp continuous_snd)
    have hsm_v : Continuous (fun q : ℝ × MultiState d ↦
        innerSL ℝ (WithLp.toLp 2 (multiSoftmax q.2) : MultiState d)) :=
      (innerSL ℝ).continuous.comp
        ((PiLp.continuous_toLp 2 _).comp (continuous_multiSoftmax.comp continuous_snd))
    refine (continuous_finsetSum Finset.univ fun i _ ↦ (hsm_i i).smul continuous_const).sub ?_
    exact (ContinuousLinearMap.smulRightL ℝ (MultiState d)
      (MultiState d →L[ℝ] ℝ)).continuous₂.comp (hsm_v.prodMk hsm_v)
  bound := 2
  bound_nonneg := by norm_num
  ft_bound _ _ := by norm_num
  fx_bound _ y := by
    refine (norm_innerSL_le (WithLp.toLp 2 (multiSoftmax y - p))).trans ?_
    rw [EuclideanSpace.norm_eq]
    have hle : ∑ i : Fin d, ‖multiSoftmax y i - p i‖ ^ 2 ≤ 4 := by
      have h1 (i : Fin d) : |multiSoftmax y i - p i| ≤ multiSoftmax y i + p i := by
        have hx := (multiSoftmax_mem_simplex y).1 i
        have hp' := hp.1 i
        exact abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 (i : Fin d) : (multiSoftmax y i - p i) ^ 2 ≤ (multiSoftmax y i + p i) * 2 := by
        have hx1 := le_one_of_mem_simplex (multiSoftmax_mem_simplex y) i
        have hp1 := le_one_of_mem_simplex hp i
        have hsum2 : multiSoftmax y i + p i ≤ 2 := by linarith
        calc (multiSoftmax y i - p i) ^ 2
            = |multiSoftmax y i - p i| ^ 2 := (sq_abs _).symm
          _ ≤ (multiSoftmax y i + p i) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h1 i) 2
          _ ≤ (multiSoftmax y i + p i) * 2 := by
              nlinarith [sq_nonneg (multiSoftmax y i + p i), (multiSoftmax_mem_simplex y).1 i,
                hp.1 i]
      calc ∑ i : Fin d, ‖multiSoftmax y i - p i‖ ^ 2
          = ∑ i : Fin d, (multiSoftmax y i - p i) ^ 2 :=
            Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, sq_abs]
        _ ≤ ∑ i : Fin d, (multiSoftmax y i + p i) * 2 := Finset.sum_le_sum fun i _ ↦ h2 i
        _ = (∑ i : Fin d, multiSoftmax y i + ∑ i : Fin d, p i) * 2 := by
            rw [← Finset.sum_mul, Finset.sum_add_distrib]
        _ = 4 := by rw [(multiSoftmax_mem_simplex y).2, hp.2]; norm_num
    exact (Real.sqrt_le_sqrt hle).trans_eq (by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)])
  fxx_bound _ y := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun h ↦ ?_
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun k ↦ ?_
    have hval : ((∑ i : Fin d, multiSoftmax y i •
        (innerSL ℝ (basisVec d i)).smulRight (innerSL ℝ (basisVec d i))) -
        (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d)).smulRight
          (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d))) h k =
      (∑ i : Fin d, multiSoftmax y i * (h i * k i)) -
        (∑ i : Fin d, multiSoftmax y i * h i) * (∑ i : Fin d, multiSoftmax y i * k i) := by
      simp only [sub_apply, _root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        basisVec, PiLp.single_apply]
      have hd (i : Fin d) (v : MultiState d) :
          ∑ r : Fin d, v r * (if r = i then (1 : ℝ) else 0) = v i := by simp
      simp_rw [hd]
      congr 1
      exact congrArg₂ (· * ·)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
        (Finset.sum_congr rfl fun i _ ↦ mul_comm _ _)
    rw [Real.norm_eq_abs, hval]
    have hx_nn := (multiSoftmax_mem_simplex y).1
    have hx_sum := (multiSoftmax_mem_simplex y).2
    have ht1 : |∑ i : Fin d, multiSoftmax y i * (h i * k i)| ≤ ‖h‖ * ‖k‖ := by
      calc |∑ i : Fin d, multiSoftmax y i * (h i * k i)|
          ≤ ∑ i : Fin d, |multiSoftmax y i * (h i * k i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, multiSoftmax y i * (‖h‖ * ‖k‖) := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hx_nn i), abs_mul]
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le h i)
                (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le k i)
                (abs_nonneg _) (norm_nonneg _)) (hx_nn i)
        _ = ‖h‖ * ‖k‖ := by rw [← Finset.sum_mul, hx_sum, one_mul]
    have ht_lin (v : MultiState d) : |∑ i : Fin d, multiSoftmax y i * v i| ≤ ‖v‖ := by
      calc |∑ i : Fin d, multiSoftmax y i * v i|
          ≤ ∑ i : Fin d, |multiSoftmax y i * v i| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i : Fin d, multiSoftmax y i * ‖v‖ := Finset.sum_le_sum fun i _ ↦ by
            rw [abs_mul, abs_of_nonneg (hx_nn i)]
            exact mul_le_mul_of_nonneg_left
              (by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v i) (hx_nn i)
        _ = ‖v‖ := by rw [← Finset.sum_mul, hx_sum, one_mul]
    calc |(∑ i : Fin d, multiSoftmax y i * (h i * k i)) -
            (∑ i : Fin d, multiSoftmax y i * h i) * (∑ i : Fin d, multiSoftmax y i * k i)|
        ≤ |∑ i : Fin d, multiSoftmax y i * (h i * k i)| +
            |∑ i : Fin d, multiSoftmax y i * h i| * |∑ i : Fin d, multiSoftmax y i * k i| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ‖h‖ * ‖k‖ + ‖h‖ * ‖k‖ :=
          add_le_add ht1 (mul_le_mul (ht_lin h) (ht_lin k) (abs_nonneg _) (norm_nonneg _))
      _ = 2 * ‖h‖ * ‖k‖ := by ring

/-- Exact infinitesimal generator identity for `KL(p ‖ multiSoftmax y)` along the `d`-strategy
stochastic replicator logit SDE, exhibiting the exact Itô cancellation
`-½ ∑_i x_i ‖σ_i‖² + ½ ∑_i x_i ‖σ_i‖² = 0`. -/
@[original, nolint taxonomy]
lemma multiGenerator_klSoftmax {d m : ℕ} [NeZero d] {p : Fin d → ℝ}
    (hp : p ∈ simplex (Fin d)) (v : (Fin d → ℝ) → Fin d → ℝ)
    (σ : Fin d → Fin m → ℝ) (t : ℝ) (y : MultiState d) :
    multiGenerator (klSoftmaxSmoothData hp)
      (multiReplicatorLogitDrift v σ y) (multiReplicatorDiffCol σ) t y =
    (∑ i : Fin d, (multiSoftmax y i - p i) * v (multiSoftmax y) i) +
      (1 / 2 : ℝ) * (∑ i : Fin d, p i * rowVolSq σ i) -
      (1 / 2 : ℝ) * (∑ j : Fin m, (∑ i : Fin d, multiSoftmax y i * σ i j) ^ 2) := by
  unfold multiGenerator klSoftmaxSmoothData multiReplicatorLogitDrift multiReplicatorDiffCol
  dsimp only
  have h1 : (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y - p) : MultiState d))
      (WithLp.toLp 2 (fun i ↦ v (multiSoftmax y) i - (1 / 2 : ℝ) * rowVolSq σ i) : MultiState d) =
      (∑ i : Fin d, (multiSoftmax y i - p i) * v (multiSoftmax y) i) -
        (1 / 2 : ℝ) * (∑ i : Fin d, multiSoftmax y i * rowVolSq σ i) +
        (1 / 2 : ℝ) * (∑ i : Fin d, p i * rowVolSq σ i) := by
    simp only [innerSL_apply_apply, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      Pi.sub_apply, mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    have ha : ∑ i : Fin d, (1 / 2 : ℝ) * (multiSoftmax y i * rowVolSq σ i) =
        ∑ i : Fin d, (1 / 2 : ℝ) * rowVolSq σ i * multiSoftmax y i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hb : ∑ i : Fin d, (1 / 2 : ℝ) * (p i * rowVolSq σ i) =
        ∑ i : Fin d, (1 / 2 : ℝ) * rowVolSq σ i * p i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hc : ∑ i : Fin d, v (multiSoftmax y) i * multiSoftmax y i =
        ∑ i : Fin d, multiSoftmax y i * v (multiSoftmax y) i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    have hd : ∑ i : Fin d, v (multiSoftmax y) i * p i =
        ∑ i : Fin d, p i * v (multiSoftmax y) i :=
      Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  have h2 : ∑ j : Fin m, ((∑ i : Fin d, multiSoftmax y i •
      (innerSL ℝ (basisVec d i)).smulRight (innerSL ℝ (basisVec d i))) -
      (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d)).smulRight
        (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d)))
      (WithLp.toLp 2 (fun i ↦ σ i j) : MultiState d)
      (WithLp.toLp 2 (fun i ↦ σ i j) : MultiState d) =
      (∑ i : Fin d, multiSoftmax y i * rowVolSq σ i) -
        ∑ j : Fin m, (∑ i : Fin d, multiSoftmax y i * σ i j) ^ 2 := by
    have hj (j : Fin m) : ((∑ i : Fin d, multiSoftmax y i •
        (innerSL ℝ (basisVec d i)).smulRight (innerSL ℝ (basisVec d i))) -
        (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d)).smulRight
          (innerSL ℝ (WithLp.toLp 2 (multiSoftmax y) : MultiState d)))
        (WithLp.toLp 2 (fun i ↦ σ i j) : MultiState d)
        (WithLp.toLp 2 (fun i ↦ σ i j) : MultiState d) =
      (∑ i : Fin d, multiSoftmax y i * (σ i j) ^ 2) -
        (∑ i : Fin d, multiSoftmax y i * σ i j) ^ 2 := by
      simp only [sub_apply, _root_.sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        basisVec, PiLp.single_apply]
      have hd (i : Fin d) :
          ∑ r : Fin d, σ r j * (if r = i then (1 : ℝ) else 0) = σ i j := by simp
      simp_rw [hd]
      congr 1
      · refine Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [sq]
        congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ by ring
    simp_rw [hj, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [rowVolSq, Finset.mul_sum]
  rw [zero_add, h1, h2]
  ring

end SmoothLyapunovFunctions

section MainResults

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} [NeZero d] {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **Global existence, uniqueness, and simplex invariance of `d`-strategy stochastic replicator
dynamics (`11.20`).**
For any Lipschitz population game `v` on `Fin d`, any volatility matrix `σ : Fin d → Fin m → ℝ`,
any `m`-dimensional orthogonal filtered Brownian motion `W`, and any `ℱ₀`-measurable `L²` initial
logit state `Y₀`, the Itô-corrected stochastic replicator logit SDE admits a unique global `[0, ∞)`
strong solution `Y`, and the strategy-share process `X_t := multiSoftmax (Y_t)` is a.s. continuous
and remains in the strictly positive simplex `positiveSimplex (Fin d)` for all `t ≥ 0` and `ω`.
This differs from [imhof2005] by proving global well-posedness and pathwise uniqueness via the
Lipschitz logit representation and `existsUnique_global_multi_nonautonomous_sde`. -/
@[main_result, nolint taxonomy, cite imhof2005 "Multidimensional stochastic replicator dynamics"
  (relation := adapted)]
theorem multi_stochastic_replicator_exists_unique
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ)
    {Y₀ : Ω → MultiState d} (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ) :
    ∃ Y : ℝ≥0 → Ω → MultiState d,
      IsGlobalMultiSDESolution hW (multiReplicatorData hv σ) Y₀ Y ∧
      (∀ᵐ ω ∂μ, Continuous (fun t : ℝ≥0 ↦ multiSoftmax (Y t ω))) ∧
      (∀ t ω, multiSoftmax (Y t ω) ∈ positiveSimplex (Fin d)) ∧
      (∀ Y' : ℝ≥0 → Ω → MultiState d,
        IsGlobalMultiSDESolution hW (multiReplicatorData hv σ) Y₀ Y' →
        ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, multiSoftmax (Y' t ω) = multiSoftmax (Y t ω)) := by
  obtain ⟨Y, hY, huniq⟩ :=
    existsUnique_global_multi_nonautonomous_sde hW (multiReplicatorData hv σ) hY₀ hY₀_mem
  refine ⟨Y, hY,
    hY.continuous.mono fun ω hω ↦ continuous_multiSoftmax.comp hω,
    fun t ω ↦ multiSoftmax_mem_positiveSimplex (Y t ω),
    fun Y' hY' ↦ (huniq Y' hY').mono fun ω hω t ↦ congrArg multiSoftmax (hω t)⟩

/-- **Dominated-strategy invasion/exit probability bound on the full `d`-simplex (`11.20`).**
Let `i : Fin d` be strictly dominated by a pure or mixed reference profile `q ∈ simplex (Fin d)`
in the sense that the effective Itô-corrected drift satisfies
`v x i - ∑_j q_j v x j - ½ (rowVolSq σ i - ∑_j q_j rowVolSq σ j) ≤ -δ` (`δ > 0`) for all
`x ∈ simplex (Fin d)`. For `0 < α ≤ 2 δ / (‖w_σ‖² + 1)` where `w = e_i - q`, any stopping time
`τ`, any horizon `T`, and any threshold `θ ∈ (0, 1)`, the exit probability satisfies
`μ.real {ω | τ ω ≤ T ∧ θ ≤ X_{τ ω} i} ≤ 𝔼[sigmoid (α ⟪e_i - q, Y₀⟫)] / sigmoid (α logit θ)`.
This differs from [fudenberg1992] by lifting the exit bound to arbitrary `d`-strategy simplices
and mixed dominating profiles via `multi_sde_lyapunov_exit_prob`. -/
@[main_result, cite fudenberg1992 "Stochastic replicator dominance and extinction"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := highProbability)]
theorem multi_stochastic_replicator_dominated_exit_prob
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ)
    {i : Fin d} {q : Fin d → ℝ} (hq : q ∈ simplex (Fin d))
    {δ α θ : ℝ} (_hδ : 0 < δ) (hα_pos : 0 < α)
    (hdom : ∀ x ∈ simplex (Fin d),
      (v x i - ∑ k : Fin d, q k * v x k) -
        (1 / 2 : ℝ) * (rowVolSq σ i - ∑ k : Fin d, q k * rowVolSq σ k) ≤ -δ)
    (hα_le : α ≤ 2 * δ / ((∑ j : Fin m, (σ i j - ∑ k : Fin d, q k * σ k j) ^ 2) + 1))
    (hθ0 : 0 < θ) (_hθ1 : θ < 1)
    {Y₀ : Ω → MultiState d} (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    {Y : ℝ≥0 → Ω → MultiState d}
    (hY : IsGlobalMultiSDESolution hW (multiReplicatorData hv σ) Y₀ Y)
    {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    let w : MultiState d := basisVec d i - WithLp.toLp 2 q
    μ.real {ω | τ ω ≤ T ∧ θ ≤ multiSoftmax (Y (τ ω) ω) i} ≤
      (∫ ω, sigmoid (α * ⟪w, Y₀ ω⟫) ∂μ) / sigmoid (α * Real.log θ) := by
  intro w
  let V := sigmoidLinearSmoothData w α
  have hV_nn : ∀ s ≤ T, ∀ x, 0 ≤ V.f (s : ℝ) x := fun _ _ x ↦ (sigmoid_pos _).le
  have hgen : ∀ s ≤ T, ∀ ω,
      (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ).generator V s ω (Y s ω) ≤ 0 := by
    intro s _ ω
    set y := Y s ω
    set x := multiSoftmax y
    have hx_simp : x ∈ simplex (Fin d) := multiSoftmax_mem_simplex y
    have hdrift : ⟪w, multiReplicatorLogitDrift v σ y⟫ =
        (v x i - ∑ k : Fin d, q k * v x k) -
          (1 / 2 : ℝ) * (rowVolSq σ i - ∑ k : Fin d, q k * rowVolSq σ k) := by
      simp only [w, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        basisVec, multiReplicatorLogitDrift, PiLp.single_apply]
      have hd : ∑ k : Fin d, (v x k - (1 / 2 : ℝ) * rowVolSq σ k) *
          (if k = i then (1 : ℝ) else 0) = v x i - (1 / 2 : ℝ) * rowVolSq σ i := by simp
      rw [hd]
      have hqsum : ∑ k : Fin d, (v x k - (1 / 2 : ℝ) * rowVolSq σ k) * q k =
          (∑ k : Fin d, q k * v x k) - (1 / 2 : ℝ) * (∑ k : Fin d, q k * rowVolSq σ k) := by
        simp only [sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
        congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hqsum]; ring
    have hdiff : ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ ^ 2 =
        ∑ j : Fin m, (σ i j - ∑ k : Fin d, q k * σ k j) ^ 2 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      congr 1
      simp only [w, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        basisVec, multiReplicatorDiffCol, PiLp.single_apply]
      have hd : ∑ k : Fin d, σ k j * (if k = i then (1 : ℝ) else 0) = σ i j := by simp
      rw [hd]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    set s0 := sigmoid (α * ⟪w, y⟫)
    have hs0_pos : 0 < s0 := sigmoid_pos _
    have h1s0_pos : 0 < 1 - s0 := sub_pos.mpr (sigmoid_lt_one _)
    have hgen_eq : (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ).generator V s ω y =
        (α * s0 * (1 - s0)) * (⟪w, multiReplicatorLogitDrift v σ y⟫ +
          (1 / 2 : ℝ) * α * (1 - 2 * s0) *
            ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ ^ 2) := by
      unfold NonautonomousMultiSDEData.generator multiGenerator V sigmoidLinearSmoothData
      rw [show (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ).drift s ω y =
            multiReplicatorLogitDrift v σ y from rfl,
        show (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ).diff s ω y =
            multiReplicatorDiffCol σ from rfl]
      dsimp only
      simp only [zero_add, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_eq_mul, Finset.mul_sum]
      change α * s0 * (1 - s0) * ⟪w, multiReplicatorLogitDrift v σ y⟫ +
          ∑ i : Fin m, (1 / 2 : ℝ) * (α ^ 2 * s0 * (1 - s0) * (1 - 2 * s0) *
            (⟪w, multiReplicatorDiffCol σ i⟫ * ⟪w, multiReplicatorDiffCol σ i⟫)) =
        α * s0 * (1 - s0) * (⟪w, multiReplicatorLogitDrift v σ y⟫ +
          ∑ i : Fin m, (1 / 2 : ℝ) * α * (1 - 2 * s0) *
            ⟪w, multiReplicatorDiffCol σ i⟫ ^ 2)
      rw [mul_add, Finset.mul_sum]
      congr 1
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hgen_eq, hdrift, hdiff]
    set vol2 := ∑ j : Fin m, (σ i j - ∑ k : Fin d, q k * σ k j) ^ 2
    have hvol2_nn : 0 ≤ vol2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hfac_nn : 0 ≤ α * s0 * (1 - s0) := by positivity
    have hbr : ((v x i - ∑ k : Fin d, q k * v x k) -
          (1 / 2 : ℝ) * (rowVolSq σ i - ∑ k : Fin d, q k * rowVolSq σ k)) +
        (1 / 2 : ℝ) * α * (1 - 2 * s0) * vol2 ≤ 0 := by
      have h12 : 1 - 2 * s0 ≤ 1 := by linarith [hs0_pos]
      have hq1 : (1 / 2 : ℝ) * α * (1 - 2 * s0) * vol2 ≤ (1 / 2 : ℝ) * α * (vol2 + 1) := by
        have hstep := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left h12 (by positivity : 0 ≤ (1 / 2 : ℝ) * α)) hvol2_nn
        linarith
      have hmul : α * (vol2 + 1) ≤ 2 * δ := (le_div_iff₀ (by positivity)).mp hα_le
      linarith [hdom x hx_simp]
    exact mul_nonpos_of_nonneg_of_nonpos hfac_nn hbr
  obtain ⟨bT, HT, hsolT⟩ := hY.horizon_solution T
  have hexit := multi_sde_lyapunov_exit_prob hW V hY₀ hY₀_mem hsolT hV_nn hgen hτ
    (sigmoid_pos (α * Real.log θ))
  have hsub : {ω | τ ω ≤ T ∧ θ ≤ multiSoftmax (Y (τ ω) ω) i} ⊆
      {ω | τ ω ≤ T ∧ sigmoid (α * Real.log θ) ≤ V.f (τ ω : ℝ) (Y (τ ω) ω)} := by
    intro ω ⟨hτT, hθ⟩
    refine ⟨hτT, ?_⟩
    set y := Y (τ ω) ω
    have hq_le : ∑ k : Fin d, q k * y k ≤ logSumExp (fun k ↦ y k) := by
      have hmax : ∀ k : Fin d, y k ≤ logSumExp (fun r ↦ y r) := fun k ↦ by
        have h1 : Real.exp (y k) ≤ ∑ r : Fin d, Real.exp (y r) :=
          Finset.single_le_sum (fun r _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k)
        exact (Real.log_exp (y k)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
      calc ∑ k : Fin d, q k * y k
          ≤ ∑ k : Fin d, q k * logSumExp (fun r ↦ y r) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmax k) (hq.1 k)
        _ = logSumExp (fun r ↦ y r) := by rw [← Finset.sum_mul, hq.2, one_mul]
    have hwy_eq : ⟪w, y⟫ = y i - ∑ k : Fin d, q k * y k := by
      simp only [w, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
        basisVec, PiLp.single_apply]
      have hd : ∑ k : Fin d, y k * (if k = i then (1 : ℝ) else 0) = y i := by simp
      rw [hd]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hlog_x : Real.log (multiSoftmax y i) ≤ ⟪w, y⟫ := by
      change Real.log (softmax (fun r ↦ y r) i) ≤ _
      rw [log_softmax, hwy_eq]; linarith
    have hlog_le : Real.log θ ≤ Real.log (multiSoftmax y i) := Real.log_le_log hθ0 hθ
    have harg : α * Real.log θ ≤ α * ⟪w, y⟫ :=
      mul_le_mul_of_nonneg_left (hlog_le.trans hlog_x) hα_pos.le
    rcases eq_or_lt_of_le harg with heq | hlt
    · simp only [V, sigmoidLinearSmoothData, heq, le_refl]
    · obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope sigmoid _ hlt
        lipschitzWith_sigmoid.continuous.continuousOn (fun r _ ↦ hasDerivAt_sigmoid r)
      have hcpos : 0 < sigmoid c * (1 - sigmoid c) :=
        mul_pos (sigmoid_pos c) (sub_pos.mpr (sigmoid_lt_one c))
      rw [eq_div_iff (sub_pos.mpr hlt).ne'] at hce
      change sigmoid (α * Real.log θ) ≤ sigmoid (α * ⟪w, y⟫)
      linarith [mul_pos hcpos (sub_pos.mpr hlt)]
  exact (measureReal_mono hsub).trans hexit

/-- **Almost-sure extinction and exponential tail decay of dominated strategies on the full
`d`-simplex (`11.20`).**
Suppose strategy `i : Fin d` is strictly dominated by `q ∈ simplex (Fin d)` with effective
Itô-corrected drift gap `δ > 0`:
`v x i - ∑_k q_k v x k - ½ (rowVolSq σ i - ∑_k q_k rowVolSq σ k) ≤ -δ` for all `x ∈ simplex`.
If the Brownian noise satisfies the Gaussian-tail Borel–Cantelli condition (automatic for every
filtered Brownian motion via `P(‖W_n‖ ≥ ε n) ≤ 2 exp(-ε² n / 2)`), then along the global solution
`Y` of `multiReplicatorData hv σ`, the strategy share `X_t i := multiSoftmax (Y_t) i` satisfies
`Tendsto (fun t : ℝ≥0 ↦ X_t ω i) atTop (𝓝 0)` almost surely!
This differs from [imhof2005] by proving continuous-time extinction directly on `Δ^{d-1}` from
the logit SDE representation and linear-growth Brownian SLLN. -/
@[main_result, cite imhof2005 "Multidimensional stochastic replicator dynamics"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := almostSure)]
theorem multi_stochastic_replicator_dominated_extinction
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ)
    {i : Fin d} {q : Fin d → ℝ} (hq : q ∈ simplex (Fin d))
    {δ : ℝ} (hδ : 0 < δ)
    (hdom : ∀ x ∈ simplex (Fin d),
      (v x i - ∑ k : Fin d, q k * v x k) -
        (1 / 2 : ℝ) * (rowVolSq σ i - ∑ k : Fin d, q k * rowVolSq σ k) ≤ -δ)
    {Y₀ : Ω → MultiState d} (_hY₀ : StronglyMeasurable[ℱ 0] Y₀) (_hY₀_mem : MemLp Y₀ 2 μ)
    {Y : ℝ≥0 → Ω → MultiState d}
    (hY : IsGlobalMultiSDESolution hW (multiReplicatorData hv σ) Y₀ Y)
    (hW_slln : ∀ j : Fin m, ∀ᵐ ω ∂μ,
      Tendsto (fun t : ℝ≥0 ↦ W j t ω / (t : ℝ)) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ≥0 ↦ multiSoftmax (Y t ω) i) atTop (𝓝 0) := by
  let w : MultiState d := basisVec d i - WithLp.toLp 2 q
  have heq_n (N : ℕ) : ∀ᵐ ω ∂μ, ∀ t ≤ (N : ℝ≥0),
      ⟪w, Y t ω⟫ ≤ ⟪w, Y₀ ω⟫ - δ * (t : ℝ) +
        ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * W j t ω := by
    obtain ⟨bN, HN, hsolN⟩ := hY.horizon_solution (N : ℝ≥0)
    have hdrift_ae : ∀ᵐ z ∂(trimMeasureT (μ := μ) (N : ℝ≥0) ℱ), ∀ a : Fin d,
        bN a z = (multiReplicatorLogitDrift v σ (Y z.1 z.2)) a :=
      ae_all_iff.mpr fun a ↦ hsolN.drift_ae a
    have hdiff_ae : ∀ᵐ z ∂(trimMeasureT (μ := μ) (N : ℝ≥0) ℱ), ∀ a : Fin d, ∀ j : Fin m,
        HN a j z = (multiReplicatorDiffCol σ j) a :=
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ hsolN.diff_ae a j
    have hbd_ae : ∀ᵐ ω ∂μ, ∀ t ≤ (N : ℝ≥0),
        ⟪w, multiDriftProcess (N : ℝ≥0) ℱ bN t ω⟫ ≤ -δ * (t : ℝ) := by
      have hcoord (a : Fin d) :=
        scalarDriftMod_eq_setIntegral_all (N : ℝ≥0) ℱ (bN a)
      have hprod_eq : ∀ᵐ z ∂((timeMeasureT (N : ℝ≥0)).prod μ), ∀ a : Fin d,
          bN a z = (multiReplicatorLogitDrift v σ (Y z.1 z.2)) a :=
        ae_of_ae_trim ℱ.predictable_le_prod hdrift_ae
      have hswap := Measure.measurePreserving_swap.quasiMeasurePreserving.ae hprod_eq
      have hint_prod (a : Fin d) : Integrable (fun z ↦ bN a z) ((timeMeasureT (N : ℝ≥0)).prod μ) :=
        (memLp_of_memLp_trim ℱ.predictable_le_prod (Lp.memLp (bN a))).integrable one_le_two
      have hint_ae : ∀ᵐ ω ∂μ, ∀ a : Fin d,
          Integrable (fun s ↦ bN a (s, ω)) (timeMeasureT (N : ℝ≥0)) :=
        ae_all_iff.mpr fun a ↦ (hint_prod a).prod_left_ae
      filter_upwards [Measure.ae_ae_of_ae_prod hswap, ae_all_iff.mpr hcoord, hint_ae]
        with ω hω hci hiω t htN
      have hsub : ∀ᵐ s ∂(MathFin.ItoIntegralL2.timeMeasure.restrict (Set.Ioc 0 t)),
          ∀ a : Fin d, bN a (s, ω) = (multiReplicatorLogitDrift v σ (Y s ω)) a :=
        ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htN) le_rfl) hω
      have hi_a (a : Fin d) : IntegrableOn (fun s ↦ bN a (s, ω)) (Set.Ioc 0 t)
          MathFin.ItoIntegralL2.timeMeasure :=
        (hiω a).mono_measure (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htN) le_rfl)
      have hsum : ⟪w, multiDriftProcess (N : ℝ≥0) ℱ bN t ω⟫ =
          ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ a : Fin d, w a * bN a (s, ω)
            ∂MathFin.ItoIntegralL2.timeMeasure := by
        rw [PiLp.inner_apply]
        simp only [RCLike.inner_apply, conj_trivial]
        have hstep : ∑ a : Fin d, multiDriftProcess (N : ℝ≥0) ℱ bN t ω a * w a =
            ∑ a : Fin d, ∫ s in Set.Ioc (0 : ℝ≥0) t, w a * bN a (s, ω)
              ∂MathFin.ItoIntegralL2.timeMeasure := Finset.sum_congr rfl fun a _ ↦ by
          change (scalarDriftMod (N : ℝ≥0) ℱ (bN a) t ω) * w a = _
          rw [hci a t htN, mul_comm, ← integral_const_mul]
        rw [hstep, ← integral_finsetSum Finset.univ fun a _ ↦ (hi_a a).const_mul (w a)]
      rw [hsum]
      calc ∫ s in Set.Ioc (0 : ℝ≥0) t, ∑ a : Fin d, w a * bN a (s, ω)
              ∂MathFin.ItoIntegralL2.timeMeasure
          ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) t, (-δ) ∂MathFin.ItoIntegralL2.timeMeasure := by
            refine setIntegral_mono_ae_restrict
              (integrable_finsetSum Finset.univ fun a _ ↦ (hi_a a).const_mul (w a))
              (integrableOn_const (by
                rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)) ?_
            refine hsub.mono fun s hs ↦ ?_
            have heq_w : ∑ a : Fin d, w a * bN a (s, ω) =
                (v (multiSoftmax (Y s ω)) i - ∑ k : Fin d, q k * v (multiSoftmax (Y s ω)) k) -
                (1 / 2 : ℝ) * (rowVolSq σ i - ∑ k : Fin d, q k * rowVolSq σ k) := by
              simp_rw [hs]
              simp only [w, PiLp.sub_apply, basisVec, multiReplicatorLogitDrift, PiLp.single_apply,
                sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
                Finset.sum_ite_eq', Finset.mem_univ, ite_true, mul_sub, Finset.mul_sum]
              ring_nf
            dsimp only
            rw [heq_w]; exact hdom _ (multiSoftmax_mem_simplex (Y s ω))
        _ = -δ * (t : ℝ) := by
            rw [setIntegral_const, Measure.real, MathFin.ItoIntegralL2.timeMeasure_Ioc,
              ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact t.coe_nonneg),
              NNReal.coe_zero, sub_zero, smul_eq_mul, mul_comm]
    have hito_ae : ∀ᵐ ω ∂μ, ∀ t ≤ (N : ℝ≥0),
        multiItoIntegralAt hW (N : ℝ≥0) HN t ω =
          ∑ j : Fin m, (W j t ω) • multiReplicatorDiffCol σ j := by
      have hcoord (a : Fin d) (j : Fin m) : ∀ᵐ ω ∂μ, ∀ t ≤ (N : ℝ≥0),
          MathFin.FilteredIto.CommonContinuous.itoContinuousMod
            (N : ℝ≥0) (hW.measurable j) (HN a j) t ω = σ a j * W j t ω := by
        have hc_m : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ σ a j) := stronglyMeasurable_const
        have hc_mem : MemLp (fun _ : Ω ↦ σ a j) 2 μ := memLp_const (σ a j)
        have heq_lp : HN a j = stepCellL2 (N : ℝ≥0) ℱ le_rfl (fun _ ↦ σ a j) hc_m hc_mem :=
          Lp.ext <| by
            have hprod : ∀ᵐ z ∂((timeMeasureT (N : ℝ≥0)).prod μ), z.1 ∈ Set.Ioc (0 : ℝ≥0) N :=
              Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst
                (ae_restrict_mem measurableSet_Ioc)
            have hIoc_ae : ∀ᵐ z ∂(trimMeasureT (μ := μ) (N : ℝ≥0) ℱ),
                z.1 ∈ Set.Ioc (0 : ℝ≥0) N := by
              have hms : MeasurableSet[ℱ.predictable]
                  (Set.Ioc (0 : ℝ≥0) N ×ˢ (Set.univ : Set Ω)) :=
                MeasureTheory.measurableSet_predictable_Ioc_prod (𝓕 := ℱ) 0 N MeasurableSet.univ
              have hcm : MeasurableSet[ℱ.predictable]
                  {z : ℝ≥0 × Ω | z.1 ∉ Set.Ioc (0 : ℝ≥0) N} := by
                have heq : {z : ℝ≥0 × Ω | z.1 ∉ Set.Ioc (0 : ℝ≥0) N} =
                    (Set.Ioc (0 : ℝ≥0) N ×ˢ (Set.univ : Set Ω))ᶜ := by
                  ext z; simp [Set.mem_prod]
                rw [heq]; exact hms.compl
              rw [ae_iff, trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hcm]
              exact ae_iff.mp hprod
            filter_upwards [hsolN.diff_ae a j,
              stepCellL2_ae (μ := μ) (T := (N : ℝ≥0)) (ℱ := ℱ) (a := 0) (b := (N : ℝ≥0))
                le_rfl (fun _ ↦ σ a j) hc_m hc_mem, hIoc_ae] with z hz hs hIoc
            rw [hz, hs, Set.indicator_of_mem (Set.mem_prod.mpr ⟨hIoc, Set.mem_univ z.2⟩)]
            rfl
        have hpt : ∀ t ≤ (N : ℝ≥0), (fun ω ↦
            MathFin.FilteredIto.CommonContinuous.itoContinuousMod
              (N : ℝ≥0) (hW.measurable j) (HN a j) t ω) =ᵐ[μ] fun ω ↦ σ a j * W j t ω := by
          intro t htN
          rw [heq_lp]
          have hstep := itoContinuousMod_stepCellL2 (hW.brownian j) (hW.measurable j)
            (hW.continuous_eval j) (bot_le : (0 : ℝ≥0) ≤ N) le_rfl (fun _ ↦ σ a j) hc_m hc_mem htN
          have hzero : ∀ᵐ ω ∂μ, W j 0 ω = 0 := by
            have hlaw := (hW.brownian j).toIsPreBrownianReal.hasLaw_eval 0
            rw [gaussianReal_zero_var] at hlaw
            have hne : μ (W j 0 ⁻¹' ({(0 : ℝ)} : Set ℝ)ᶜ) = 0 := by
              rw [← Measure.map_apply (hW.measurable j 0) (measurableSet_singleton 0).compl,
                hlaw.map_eq, Measure.dirac_apply' _ (measurableSet_singleton 0).compl]
              simp
            exact ae_iff.mpr hne
          filter_upwards [hstep, hzero] with ω hω h0
          simpa [min_eq_right htN, min_eq_left (bot_le : (0 : ℝ≥0) ≤ t), h0] using hω
        refine MathFin.FilteredIto.ae_forall_eq_of_continuousOn (N : ℝ≥0)
          (MathFin.FilteredIto.CommonContinuous.itoContinuousMod_continuousOn
            (hW.brownian j) (N : ℝ≥0) (hW.measurable j) (hW.continuous_eval j) (HN a j))
          (ae_of_all _ fun ω ↦ (continuous_const.mul (hW.continuous_eval j ω)).continuousOn)
          hpt
      filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ hcoord a j] with ω hω t htN
      ext a
      change ∑ j : Fin m,
        MathFin.FilteredIto.CommonContinuous.itoContinuousMod
          (N : ℝ≥0) (hW.measurable j) (HN a j) t ω = _
      simp_rw [hω a _ t htN]
      simp [multiReplicatorDiffCol, mul_comm]
    filter_upwards [hsolN.equation, hbd_ae, hito_ae] with ω hx hbd hito t htN
    rw [hx t htN, multiItoProcess, inner_add_right, inner_add_right, hito t htN,
      inner_sum]
    have hsm : ∑ j : Fin m, ⟪w, W j t ω • multiReplicatorDiffCol σ j⟫ =
        ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * W j t ω :=
      Finset.sum_congr rfl fun j _ ↦ by rw [inner_smul_right, mul_comm]
    rw [hsm]; linarith [hbd t htN]
  filter_upwards [ae_all_iff.mpr heq_n, ae_all_iff.mpr hW_slln] with ω hω hslln
  have hsum_slln : Tendsto (fun t : ℝ≥0 ↦
      (∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * (W j t ω / (t : ℝ)))) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum Finset.univ fun j _ ↦
      (hslln j).const_mul ⟪w, multiReplicatorDiffCol σ j⟫
  have htop_neg : Tendsto (fun t : ℝ≥0 ↦ ⟪w, Y t ω⟫) atTop atBot := by
    refine tendsto_atBot_mono' atTop (f₁ := fun t : ℝ≥0 ↦
        ⟪w, Y₀ ω⟫ - δ * (t : ℝ) + ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * W j t ω) ?_ ?_
    · filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with t ht
      exact hω ⌈t⌉₊ t (Nat.le_ceil t)
    · have h1 : Tendsto (fun t : ℝ≥0 ↦ ⟪w, Y₀ ω⟫ / (t : ℝ) - δ +
          ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * (W j t ω / (t : ℝ)))
          atTop (𝓝 (0 - δ + 0)) :=
        ((tendsto_const_nhds.div_atTop (NNReal.tendsto_coe_atTop.mpr tendsto_id)).sub
          tendsto_const_nhds).add hsum_slln
      have hneg : ∀ᶠ t : ℝ≥0 in atTop,
          ⟪w, Y₀ ω⟫ / (t : ℝ) - δ +
            ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * (W j t ω / (t : ℝ)) ≤ -(δ / 2) := by
        refine h1.eventually (Iic_mem_nhds ?_)
        linarith
      refine tendsto_atBot_mono' atTop ?_
        (tendsto_neg_atTop_atBot.comp
          ((NNReal.tendsto_coe_atTop.mpr tendsto_id).const_mul_atTop
            (by positivity : 0 < δ / 2)))
      filter_upwards [hneg, eventually_ge_atTop (1 : ℝ≥0)] with t ht ht1
      have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_lt_of_le (by norm_num) (NNReal.coe_le_coe.mpr ht1)
      have heq_t : ⟪w, Y₀ ω⟫ - δ * (t : ℝ) +
          ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * W j t ω =
        (t : ℝ) * (⟪w, Y₀ ω⟫ / (t : ℝ) - δ +
          ∑ j : Fin m, ⟪w, multiReplicatorDiffCol σ j⟫ * (W j t ω / (t : ℝ))) := by
        rw [mul_add, mul_sub, mul_div_cancel₀ _ ht_pos.ne', Finset.mul_sum]
        congr 1
        · ring
        · exact Finset.sum_congr rfl fun j _ ↦ by
            rw [← mul_assoc, mul_comm (t : ℝ), mul_assoc, mul_div_cancel₀ _ ht_pos.ne']
      rw [heq_t]
      dsimp only [Function.comp_apply, id_eq]
      nlinarith
  have hexp_zero : Tendsto (fun t : ℝ≥0 ↦ Real.exp ⟪w, Y t ω⟫) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp htop_neg
  refine squeeze_zero (fun t ↦ (multiSoftmax_mem_simplex (Y t ω)).1 i) (fun t ↦ ?_) hexp_zero
  set y := Y t ω
  have hq_le : ∑ k : Fin d, q k * y k ≤ logSumExp (fun k ↦ y k) := by
    have hmax : ∀ k : Fin d, y k ≤ logSumExp (fun r ↦ y r) := fun k ↦ by
      have h1 : Real.exp (y k) ≤ ∑ r : Fin d, Real.exp (y r) :=
        Finset.single_le_sum (fun r _ ↦ (Real.exp_pos _).le) (Finset.mem_univ k)
      exact (Real.log_exp (y k)).symm.trans_le (Real.log_le_log (Real.exp_pos _) h1)
    calc ∑ k : Fin d, q k * y k
        ≤ ∑ k : Fin d, q k * logSumExp (fun r ↦ y r) :=
          Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hmax k) (hq.1 k)
      _ = logSumExp (fun r ↦ y r) := by rw [← Finset.sum_mul, hq.2, one_mul]
  have hwy : ⟪w, y⟫ = y i - ∑ k : Fin d, q k * y k := by
    simp only [w, inner_sub_left, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      basisVec, PiLp.single_apply]
    have hd : ∑ k : Fin d, y k * (if k = i then (1 : ℝ) else 0) = y i := by simp
    rw [hd]; congr 1; refine Finset.sum_congr rfl fun k _ ↦ by ring
  change softmax (fun r ↦ y r) i ≤ Real.exp ⟪w, y⟫
  rw [softmax_eq_exp_sub, hwy]
  exact Real.exp_le_exp.mpr (by linarith)

/-- **KL-divergence Lyapunov exponential decay for interior & boundary ESS / strongly stable games
(`11.20`).**
For ANY target profile `p ∈ simplex (Fin d)` (interior **or** boundary, including pure ESS
vertices `p = e_i`) and any strongly stable population game satisfying
`∑_i (x_i - p_i) v_i(x) ≤ -c * KL(p ‖ x)` (`c > 0`) for all `x ∈ simplex (Fin d)`, along the
global solution `Y` of the `d`-strategy stochastic replicator logit SDE with strategy shares
`X_t := multiSoftmax (Y_t)`, the exact expected KL divergence satisfies:
`𝔼[KL(p ‖ X_t)] ≤ exp(-c * t) * 𝔼[KL(p ‖ X₀)] + (r / c) * (1 - exp(-c * t))`,
where `r := ½ ∑_i p_i rowVolSq σ i` (or any tighter upper bound `r` on
`½ (∑_i p_i rowVolSq σ i - ∑_j (∑_i x_i σ_{i,j})²)`). In particular, under common strategy noise
(`σ i j = σ₀ j`), `r = 0` and `𝔼[KL(p ‖ X_t)] ≤ exp(-c * t) * 𝔼[KL(p ‖ X₀)]`.
This differs from [imhof2005] by proving the exact KL generator cancellation and finite-time
exponential decay directly on `Δ^{d-1}` via `klSoftmaxSmoothData` and
`multi_sde_lyapunov_exp_decay`.
-/
@[main_result, cite imhof2005 "Multidimensional stochastic replicator dynamics"
  (relation := adapted),
  convergence (problem := finiteNormalForm) (algorithm := mirrorFlow) (mode := inExpectation)]
theorem multi_stochastic_replicator_kl_ess_decay
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {v : (Fin d → ℝ) → Fin d → ℝ} {Lv : ℝ≥0} (hv : LipschitzWith Lv v)
    (σ : Fin d → Fin m → ℝ)
    {p : Fin d → ℝ} (hp : p ∈ simplex (Fin d))
    {c r : ℝ} (hc : 0 < c)
    (hstable : ∀ x ∈ simplex (Fin d),
      (∑ i : Fin d, (x i - p i) * v x i) ≤ -c * relativeEntropy p x)
    (hnoise : ∀ x ∈ simplex (Fin d),
      (1 / 2 : ℝ) * (∑ i : Fin d, p i * rowVolSq σ i) -
        (1 / 2 : ℝ) * (∑ j : Fin m, (∑ i : Fin d, x i * σ i j) ^ 2) ≤ r)
    {Y₀ : Ω → MultiState d} (hY₀ : StronglyMeasurable[ℱ 0] Y₀) (hY₀_mem : MemLp Y₀ 2 μ)
    {Y : ℝ≥0 → Ω → MultiState d}
    (hY : IsGlobalMultiSDESolution hW (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ) Y₀ Y) :
    ∀ t ≤ T,
      (∫ ω, relativeEntropy p (multiSoftmax (Y t ω)) ∂μ) ≤
        Real.exp (-c * t) * (∫ ω, relativeEntropy p (multiSoftmax (Y₀ ω)) ∂μ) +
          (r / c) * (1 - Real.exp (-c * t)) := by
  let V := klSoftmaxSmoothData hp
  obtain ⟨bT, HT, hsolT⟩ := hY.horizon_solution T
  have hgen : ∀ s ≤ T, ∀ ω,
      (multiReplicatorData (μ := μ) (ℱ := ℱ) hv σ).generator V s ω (Y s ω) ≤
        -c * V.f (s : ℝ) (Y s ω) + r := by
    intro s _ ω
    change multiGenerator (klSoftmaxSmoothData hp)
      (multiReplicatorLogitDrift v σ (Y s ω)) (multiReplicatorDiffCol σ) (s : ℝ) (Y s ω) ≤
      -c * klSoftmaxFn p (Y s ω) + r
    rw [multiGenerator_klSoftmax hp v σ (s : ℝ) (Y s ω),
      klSoftmaxFn_eq_relativeEntropy hp (Y s ω)]
    have h1 := hstable (multiSoftmax (Y s ω)) (multiSoftmax_mem_simplex (Y s ω))
    have h2 := hnoise (multiSoftmax (Y s ω)) (multiSoftmax_mem_simplex (Y s ω))
    linarith
  intro t htT
  have hdec := multi_sde_lyapunov_exp_decay hW V hY₀ hY₀_mem hsolT hc hgen t htT
  have heq_t : ∫ ω, V.f (t : ℝ) (Y t ω) ∂μ =
      ∫ ω, relativeEntropy p (multiSoftmax (Y t ω)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ klSoftmaxFn_eq_relativeEntropy hp (Y t ω))
  have heq_0 : ∫ ω, V.f 0 (Y₀ ω) ∂μ =
      ∫ ω, relativeEntropy p (multiSoftmax (Y₀ ω)) ∂μ :=
    integral_congr_ae (ae_of_all _ fun ω ↦ klSoftmaxFn_eq_relativeEntropy hp (Y₀ ω))
  rwa [heq_t, heq_0] at hdec

end MainResults

end OptimizationDynamics.Game
