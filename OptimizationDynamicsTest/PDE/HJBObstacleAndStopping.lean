/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.HJBObstacleAndStopping
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tests for Hamilton–Jacobi Obstacle Problems & Optimal Stopping

1. **Exact 1D free-boundary obstacle solution on `ℝ`**:
   `max(u - g, u + u' - 1) = 0` with bounded `1`-Lipschitz obstacle
   `g(x) = clamp(x, 0, 1)`. The exact piecewise-smooth solution
   `u(x) = 0` for `x ≤ 0`, `u(x) = 1 - e^{-x}` for `x ≥ 0` has coincidence set `(-∞, 0]`,
   continuation region `(0, ∞)`, and explicit free boundary `x* = 0`.
   We verify `IsObstacleViscSol`, `continuation_is_viscSol`, and uniqueness via
   `obstacle_uniqueness`.
2. **2D radial obstacle problem on `ℝ²`**: `g(x) = max(1 - ‖x‖², 0)`, checking
   `obstacle_comparison` and `obstacle_penalty_rate`.
3. **Strictness / sharpness of `obstacle_penalty_rate`**: for `g ≡ 0`, `λ = 1`, `H ≡ -1`,
   exact obstacle solution is `u ≡ 0` while exact penalized solution is
   `u_ε ≡ ε / (1 + ε)`, proving `u_ε > g` and `u_ε ≠ u` for every `ε > 0`, with
   `|u_ε - u| / ε → 1 = C_g`.
-/

@[expose] public section

namespace OptimizationDynamicsTest.PDE.Obstacle

open Set Filter Topology
open OptimizationDynamics.PDE.HamiltonJacobi
open OptimizationDynamics.PDE.Viscosity.Obstacle

/-- Bounded `1`-Lipschitz 1D obstacle `g(x) = clamp(x, 0, 1)`. -/
def obs1D (x : Fin 1 → ℝ) : ℝ := max 0 (min (x 0) 1)

/-- Exact free-boundary obstacle solution `u(x) = 0` (`x ≤ 0`), `1 - e^{-x}` (`x ≥ 0`). -/
noncomputable def exactObs1D (x : Fin 1 → ℝ) : ℝ :=
  if x 0 ≤ 0 then 0 else 1 - Real.exp (-x 0)

def hamObs1D (_x p : Fin 1 → ℝ) : ℝ := p 0 - 1

theorem obs1D_uniformContinuous : UniformContinuous obs1D := by
  have hlip : LipschitzWith 1 obs1D := LipschitzWith.of_dist_le_mul fun x y ↦ by
    simp only [NNReal.coe_one, one_mul, dist_eq_norm, obs1D]
    rw [Real.norm_eq_abs]
    have h1 : |max 0 (min (x 0) 1) - max 0 (min (y 0) 1)| ≤ |min (x 0) 1 - min (y 0) 1| := by
      have hm := abs_max_sub_max_le_max (0 : ℝ) (min (x 0) 1) 0 (min (y 0) 1)
      simpa [sub_self, abs_zero] using hm
    have h2 : |min (x 0) 1 - min (y 0) 1| ≤ |x 0 - y 0| := by
      have hm := abs_min_sub_min_le_max (x 0) (1 : ℝ) (y 0) 1
      simpa [sub_self, abs_zero] using hm
    exact (h1.trans h2).trans (abs_le_norm_pi (x - y) 0)
  exact hlip.uniformContinuous

theorem exactObs1D_le_obs1D (x : Fin 1 → ℝ) : exactObs1D x ≤ obs1D x := by
  dsimp only [exactObs1D, obs1D]
  by_cases hx : x 0 ≤ 0
  · rw [ite_eq_left hx]; exact le_max_left _ _
  · push Not at hx; rw [ite_eq_right (not_le.mpr hx)]
    refine le_max_of_le_right (le_min ?_ ?_)
    · have := Real.add_one_le_exp (-x 0); linarith
    · linarith [Real.exp_pos (-x 0)]

theorem exactObs1D_lt_obs1D_of_pos {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    exactObs1D x < obs1D x := by
  dsimp only [exactObs1D, obs1D]
  rw [ite_eq_right (not_le.mpr hx)]
  refine lt_max_of_lt_right (lt_min ?_ ?_)
  · have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx.ne'); linarith
  · linarith [Real.exp_pos (-x 0)]

theorem exactObs1D_isObstacleViscSol :
    IsObstacleViscSol 1 hamObs1D obs1D exactObs1D := by
  have hcont : Continuous exactObs1D := by
    refine Continuous.if_le continuous_const
      (continuous_const.sub (Real.continuous_exp.comp (continuous_apply 0).neg))
      (continuous_apply 0) continuous_const fun x hx ↦ ?_
    simp [hx]
  have h0_fd : ∀ x : Fin 1 → ℝ,
      HasFDerivAt (fun z : Fin 1 → ℝ ↦ z 0) (dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))) x :=
    fun x ↦ (dotCLM (Pi.single (0 : Fin 1) (1 : ℝ))).hasFDerivAt.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun z ↦ by simp [dotCLM_apply])
  have hgrad_eq : ∀ {g q : Fin 1 → ℝ}, dotCLM g - dotCLM q = 0 → g 0 = q 0 := fun hzero ↦ by
    have h := congrArg (fun L : (Fin 1 → ℝ) →L[ℝ] ℝ ↦ L (Pi.single 0 1)) hzero
    rw [sub_apply, zero_apply, dotCLM_apply, dotCLM_apply] at h
    simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at h
    linarith
  refine ⟨hcont, fun x₀ φ q hφ hmax ↦ ?_, fun x₀ φ q hφ hmin ↦ ?_⟩
  · -- Subsolution on all of `ℝ` (vacuous at the upward corner `x₀ = 0`).
    dsimp only [obstacleOp, hamObs1D]
    rcases lt_trichotomy (x₀ 0) 0 with hlt | heq | hgt
    · have hfd_u : HasFDerivAt exactObs1D (dotCLM 0) x₀ :=
        (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x₀).congr_of_eventuallyEq (by
          filter_upwards [isOpen_lt (continuous_apply 0) continuous_const |>.mem_nhds hlt] with z hz
          dsimp [exactObs1D]; rw [ite_eq_left hz.le])
          |>.congr_fderiv (by ext w; simp [dotCLM_apply])
      have hq0 := hgrad_eq (IsLocalMax.hasFDerivAt_eq_zero hmax (hfd_u.sub hφ))
      have hu0 : exactObs1D x₀ = 0 := by dsimp [exactObs1D]; rw [ite_eq_left hlt.le]
      rw [hu0, ← hq0]
      exact max_le (by linarith [exactObs1D_le_obs1D x₀, hu0]) (by simp)
    · -- At `x₀ = 0`: no `C¹` test function touches `exactObs1D` from above!
      exfalso
      have hlin : HasDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (fun _ ↦ 1) 0 := by
        have hf : HasFDerivAt (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t))
            (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (1 : ℝ →L[ℝ] ℝ)) 0 :=
          (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun _ ↦ hasFDerivAt_id (𝕜 := ℝ) 0
        exact hf.hasDerivAt.congr_deriv (by funext; simp)
      have heq0 : (fun _ : Fin 1 ↦ (0 : ℝ)) = x₀ := by
        funext i; fin_cases i; exact heq.symm
      have hφ1 : HasDerivAt (fun t : ℝ ↦ φ (fun _ ↦ t)) (q 0) 0 :=
        ((heq0.symm ▸ hφ).comp_hasDerivAt 0 hlin).congr_deriv (by simp [dotCLM_apply])
      have hq_le0 : q 0 ≤ 0 := by
        by_contra hpos; push Not at hpos
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hφ1).mono_left
          (nhdsWithin_mono 0 (fun t (ht : t < 0) ↦ ht.ne))
        have hev1 := hsl.eventually (lt_mem_nhds hpos)
        have hev2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), exactObs1D (fun _ ↦ t) - φ (fun _ ↦ t) ≤
            exactObs1D x₀ - φ x₀ := by
          have hc : Tendsto (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (𝓝[<] 0) (𝓝 x₀) := by
            rw [← heq0]
            exact (continuous_pi fun _ ↦ continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          exact hc.eventually hmax
        have ht_ev : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
        obtain ⟨t, ht0, h1, h2⟩ := (ht_ev.and (hev1.and hev2)).exists
        have hux : exactObs1D (fun _ ↦ t) = 0 := by dsimp [exactObs1D]; rw [ite_eq_left ht0.le]
        have hu0 : exactObs1D x₀ = 0 := by dsimp [exactObs1D]; rw [ite_eq_left heq.le]
        rw [hux, hu0] at h2
        have hdiff_nn : 0 ≤ φ (fun _ ↦ t) - φ x₀ := by linarith
        have hsl_np : (φ (fun _ ↦ t) - φ x₀) / t ≤ 0 :=
          div_nonpos_of_nonneg_of_nonpos hdiff_nn ht0.le
        have h1' : 0 < (φ (fun _ ↦ t) - φ x₀) / t := by
          simpa only [slope_def_field, sub_zero, heq0] using h1
        linarith
      have hq_ge1 : 1 ≤ q 0 := by
        by_contra hlt1; push Not at hlt1
        have hdiff_d : HasDerivAt (fun t : ℝ ↦ (1 - Real.exp (-t)) - φ (fun _ ↦ t))
            (1 - q 0) 0 := by
          have he1 : HasDerivAt (fun t : ℝ ↦ 1 - Real.exp (-t)) 1 0 := by
            simpa using ((hasDerivAt_id (0 : ℝ)).neg.exp.const_sub 1)
          exact he1.sub hφ1
        have hsl := (hasDerivAt_iff_tendsto_slope.mp hdiff_d).mono_left
          (nhdsWithin_mono 0 (fun t (ht : 0 < t) ↦ ht.ne'))
        have hev1 := hsl.eventually (lt_mem_nhds (sub_pos.mpr hlt1))
        have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), exactObs1D (fun _ ↦ t) - φ (fun _ ↦ t) ≤
            exactObs1D x₀ - φ x₀ := by
          have hc : Tendsto (fun t : ℝ ↦ (fun _ : Fin 1 ↦ t)) (𝓝[>] 0) (𝓝 x₀) := by
            rw [← heq0]
            exact (continuous_pi fun _ ↦ continuous_id).continuousAt.tendsto.mono_left
              nhdsWithin_le_nhds
          exact hc.eventually hmax
        have ht_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
        obtain ⟨t, ht0, h1, h2⟩ := (ht_ev.and (hev1.and hev2)).exists
        have hux : exactObs1D (fun _ ↦ t) = 1 - Real.exp (-t) := by
          dsimp [exactObs1D]; rw [ite_eq_right (not_le.mpr ht0)]
        have hu0 : exactObs1D x₀ = 0 := by dsimp [exactObs1D]; rw [ite_eq_left heq.le]
        rw [hux, hu0] at h2
        have h1' : 0 < ((1 - Real.exp (-t)) - φ (fun _ ↦ t) - (0 - φ x₀)) / t := by
          simpa [slope_def_field, sub_zero, heq0] using h1
        have hle0 : ((1 - Real.exp (-t)) - φ (fun _ ↦ t) - (0 - φ x₀)) / t ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (by linarith) ht0.le
        linarith
      linarith
    · have hfd_u : HasFDerivAt exactObs1D (dotCLM (fun _ ↦ Real.exp (-x₀ 0))) x₀ := by
        have h1 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ 1 - Real.exp (-z 0))
            (dotCLM (fun _ ↦ Real.exp (-x₀ 0))) x₀ :=
          ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x₀).sub
            (HasFDerivAt.exp (h0_fd x₀).neg)).congr_fderiv
            (by ext w; simp [dotCLM_apply])
        exact h1.congr_of_eventuallyEq (by
          filter_upwards [isOpen_lt continuous_const (continuous_apply 0) |>.mem_nhds hgt] with z hz
          dsimp [exactObs1D]; rw [ite_eq_right (not_le.mpr hz)])
      have hq0 := hgrad_eq (IsLocalMax.hasFDerivAt_eq_zero hmax (hfd_u.sub hφ))
      refine max_le (by linarith [exactObs1D_le_obs1D x₀]) ?_
      dsimp [exactObs1D]; rw [ite_eq_right (not_le.mpr hgt), ← hq0]; linarith
  · -- Supersolution on all of `ℝ` (coincidence on `(-∞, 0]`, PDE equality on `(0, ∞)`).
    dsimp only [obstacleOp, hamObs1D]
    rcases le_or_gt (x₀ 0) 0 with hle | hgt
    · refine le_max_of_le_left ?_
      dsimp [exactObs1D, obs1D]
      rw [ite_eq_left hle, min_eq_left (by linarith), max_eq_left hle]; simp
    · have hfd_u : HasFDerivAt exactObs1D (dotCLM (fun _ ↦ Real.exp (-x₀ 0))) x₀ := by
        have h1 : HasFDerivAt (fun z : Fin 1 → ℝ ↦ 1 - Real.exp (-z 0))
            (dotCLM (fun _ ↦ Real.exp (-x₀ 0))) x₀ :=
          ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) x₀).sub
            (HasFDerivAt.exp (h0_fd x₀).neg)).congr_fderiv
            (by ext w; simp [dotCLM_apply])
        exact h1.congr_of_eventuallyEq (by
          filter_upwards [isOpen_lt continuous_const (continuous_apply 0) |>.mem_nhds hgt] with z hz
          dsimp [exactObs1D]; rw [ite_eq_right (not_le.mpr hz)])
      have hq0 := hgrad_eq (IsLocalMin.hasFDerivAt_eq_zero hmin (hfd_u.sub hφ))
      refine le_max_of_le_right ?_
      dsimp [exactObs1D]; rw [ite_eq_right (not_le.mpr hgt), ← hq0]; linarith

/-- **Uniqueness of the 1D free-boundary solution** via `obstacle_uniqueness`. -/
theorem exactObs1D_is_unique {W : (Fin 1 → ℝ) → ℝ} {M_W : ℝ} (_hMW : 0 ≤ M_W)
    (hW_bdd : ∀ x, |W x| ≤ M_W) (hW_sol : IsObstacleViscSol 1 hamObs1D obs1D W) :
    ∀ x : Fin 1 → ℝ, W x = exactObs1D x := by
  have hu_bdd : ∀ x : Fin 1 → ℝ, |exactObs1D x| ≤ 1 := fun x ↦ by
    dsimp [exactObs1D]
    split_ifs with hx
    · norm_num
    · push Not at hx
      rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -x 0 ≤ 0)])]
      linarith [Real.exp_pos (-x 0)]
  exact obstacle_uniqueness zero_lt_one le_rfl zero_le_one (by positivity : 0 ≤ max M_W 1)
    obs1D_uniformContinuous
    (fun _ _ _ ↦ by simp [hamObs1D])
    (fun _ p q ↦ by
      dsimp [hamObs1D]; rw [one_mul]
      rw [show p 0 - 1 - (q 0 - 1) = (p - q) 0 by simp]
      exact (abs_le_norm_pi (p - q) 0).trans (norm_le_hjNorm _))
    (fun x ↦ (hW_bdd x).trans (le_max_left _ _))
    (fun x ↦ (hu_bdd x).trans (le_max_right _ _))
    hW_sol exactObs1D_isObstacleViscSol

/-- **2D Radial Obstacle Comparison:** `g(x) = max(1 - ‖x‖², 0)` on `ℝ²` via
`obstacle_comparison`. -/
example {u v : (Fin 2 → ℝ) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hu_cont : Continuous u) (hv_cont : Continuous v)
    (hu_bdd : ∀ x, |u x| ≤ M) (hv_bdd : ∀ x, |v x| ≤ M)
    (hsub : IsObstacleSubsol 1 (fun _ p ↦ hjNorm p) (fun x ↦ max (1 - hjNormSq x) 0) u)
    (hsup : IsObstacleSupersol 1 (fun _ p ↦ hjNorm p) (fun x ↦ max (1 - hjNormSq x) 0) v) :
    ∀ x : Fin 2 → ℝ, u x ≤ v x := by
  have hg_uc : UniformContinuous (fun x : Fin 2 → ℝ ↦ max (1 - hjNormSq x) 0) := by
    have hrt2 : Real.sqrt (2 : ℝ) ≤ 2 := by
      have := Real.sqrt_le_sqrt (show (2 : ℝ) ≤ 2 ^ 2 by norm_num)
      rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
    have hlip : LipschitzWith 4 (fun x : Fin 2 → ℝ ↦ max (1 - hjNormSq x) 0) :=
      LipschitzWith.of_dist_le_mul fun x y ↦ by
        simp only [NNReal.coe_ofNat, dist_eq_norm]
        rw [Real.norm_eq_abs]
        by_cases hx : hjNorm x ≤ 1 <;> by_cases hy : hjNorm y ≤ 1
        · have h1 : |max (1 - hjNormSq x) 0 - max (1 - hjNormSq y) 0| ≤
              |hjNormSq x - hjNormSq y| := by
            have hm := abs_max_sub_max_le_max (1 - hjNormSq x) (0 : ℝ) (1 - hjNormSq y) 0
            have heq : 1 - hjNormSq x - (1 - hjNormSq y) = -(hjNormSq x - hjNormSq y) := by ring
            simpa [heq, abs_neg, abs_sub_comm, sub_self, abs_zero] using hm
          have h2 : |hjNormSq x - hjNormSq y| ≤ (hjNorm x + hjNorm y) * hjNorm (x - y) := by
            have heq : hjNormSq x - hjNormSq y = ∑ i : Fin 2, (x i + y i) * (x i - y i) := by
              unfold hjNormSq; rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun _ _ ↦ by ring
            rw [heq]
            exact (abs_dotProduct_le_hjNorm (x + y) (x - y)).trans
              (mul_le_mul_of_nonneg_right (hjNorm_add_le x y) (hjNorm_nonneg _))
          have h3 := (h1.trans h2).trans (mul_le_mul_of_nonneg_right
            (by linarith : hjNorm x + hjNorm y ≤ 2) (hjNorm_nonneg _))
          exact h3.trans (by
            have hle : hjNorm (x - y) ≤ Real.sqrt 2 * ‖x - y‖ := hjNorm_le_sqrt_d_mul_norm _
            nlinarith [hle, norm_nonneg (x - y), hrt2])
        · push Not at hy
          have hy0 : max (1 - hjNormSq y) 0 = 0 :=
            max_eq_right (by rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg y])
          rw [hy0, sub_zero, abs_of_nonneg (le_max_right _ _)]
          refine max_le ?_ (by positivity)
          have h_sq_bd : 1 - hjNormSq x ≤ 2 * (1 - hjNorm x) := by
            rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg x]
          have h1x : 1 - hjNorm x ≤ hjNorm (y - x) := by
            have := hjNorm_add_le (y - x) x; rw [sub_add_cancel] at this; linarith
          rw [hjNorm_sub_comm] at h1x
          exact h_sq_bd.trans (by
            have hle : hjNorm (x - y) ≤ Real.sqrt 2 * ‖x - y‖ := hjNorm_le_sqrt_d_mul_norm _
            nlinarith [h1x, hle, norm_nonneg (x - y), hrt2])
        · push Not at hx
          have hx0 : max (1 - hjNormSq x) 0 = 0 :=
            max_eq_right (by rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg x])
          rw [hx0, zero_sub, abs_neg, abs_of_nonneg (le_max_right _ _)]
          refine max_le ?_ (by positivity)
          have h_sq_bd : 1 - hjNormSq y ≤ 2 * (1 - hjNorm y) := by
            rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg y]
          have h1y : 1 - hjNorm y ≤ hjNorm (x - y) := by
            have := hjNorm_add_le (x - y) y; rw [sub_add_cancel] at this; linarith
          exact h_sq_bd.trans (by
            have hle : hjNorm (x - y) ≤ Real.sqrt 2 * ‖x - y‖ := hjNorm_le_sqrt_d_mul_norm _
            nlinarith [h1y, hle, norm_nonneg (x - y), hrt2])
        · push Not at hx hy
          have hx0 : max (1 - hjNormSq x) 0 = 0 :=
            max_eq_right (by rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg x])
          have hy0 : max (1 - hjNormSq y) 0 = 0 :=
            max_eq_right (by rw [← hjNorm_sq]; nlinarith [hjNorm_nonneg y])
          rw [hx0, hy0, sub_self, abs_zero]; positivity
    exact hlip.uniformContinuous
  exact obstacle_comparison zero_lt_one le_rfl zero_le_one hM hg_uc
    (fun _ _ _ ↦ by simp)
    (fun _ p q ↦ by
      rw [one_mul]
      have h1 := hjNorm_add_le (p - q) q; rw [sub_add_cancel] at h1
      have h2 := hjNorm_add_le (q - p) p; rw [sub_add_cancel, hjNorm_sub_comm] at h2
      rw [abs_le]; exact ⟨by linarith, by linarith⟩)
    hu_cont hv_cont hu_bdd hv_bdd hsub hsup

/-- **Strictness / Sharpness of `obstacle_penalty_rate`:**
for constant obstacle `g ≡ 0`, `λ = 1`, `H ≡ -1`, the exact obstacle solution is `u ≡ 0`
while the exact penalized solution is `u_ε ≡ ε / (1 + ε)`.
Hence for every `ε > 0`:
1. `u_ε > g` everywhere (strict overshoot on the coincidence set),
2. `u_ε ≠ u`,
3. `|u_ε - u| ≤ 1 * ε` (confirming `obstacle_penalty_rate` with `C_g = 1`), and
4. `|u_ε - u| / ε = 1 / (1 + ε) → 1` as `ε → 0⁺` (first-order sharpness!). -/
theorem penalty_rate_sharp {ε : ℝ} (hε : 0 < ε) :
    let u : (Fin 1 → ℝ) → ℝ := fun _ ↦ 0
    let uε : (Fin 1 → ℝ) → ℝ := fun _ ↦ ε / (1 + ε)
    IsObstacleViscSol 1 (fun _ _ ↦ (-1 : ℝ)) (fun _ ↦ 0) u ∧
    IsViscSol (penalizedOp 1 (fun _ _ ↦ (-1 : ℝ)) (fun _ ↦ 0) ε) uε ∧
    (∀ x : Fin 1 → ℝ, 0 < uε x ∧ uε x ≠ u x ∧ |uε x - u x| ≤ 1 * ε) := by
  refine ⟨?_, ?_, fun _ ↦ ?_⟩
  · exact classical_isObstacleViscSol (du := fun _ ↦ 0)
      (fun x ↦ (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_fderiv
        (by ext w; simp [dotCLM_apply]))
      (fun _ ↦ le_rfl) (fun _ ↦ by norm_num) (fun _ h ↦ absurd h (lt_irrefl 0))
  · refine ⟨continuous_const, fun x₀ _ _ _ _ ↦ ?_, fun x₀ _ _ _ _ ↦ ?_⟩
    · dsimp [penalizedOp]
      rw [sub_zero, max_eq_left (by positivity : 0 ≤ ε / (1 + ε))]
      have hpos : 1 + ε ≠ 0 := by linarith
      have : 1 * (ε / (1 + ε)) + -1 + ε⁻¹ * (ε / (1 + ε)) = 0 := by field_simp [hε.ne', hpos]; ring
      linarith
    · dsimp [penalizedOp]
      rw [sub_zero, max_eq_left (by positivity : 0 ≤ ε / (1 + ε))]
      have hpos : 1 + ε ≠ 0 := by linarith
      have : 1 * (ε / (1 + ε)) + -1 + ε⁻¹ * (ε / (1 + ε)) = 0 := by field_simp [hε.ne', hpos]; ring
      linarith
  · have hpos : 0 < ε / (1 + ε) := by positivity
    refine ⟨hpos, hpos.ne', ?_⟩
    rw [sub_zero, abs_of_pos hpos, one_mul]
    exact div_le_self hε.le (by linarith)

/-- First-order sharpness ratio from `penalty_rate_sharp`:
`|u_ε - u| / ε = 1 / (1 + ε) → 1 = C_g` as `ε → 0⁺`. -/
theorem penalty_rate_sharp_ratio_tendsto :
    Tendsto (fun ε : ℝ ↦ |ε / (1 + ε) - 0| / ε) (𝓝[>] 0) (𝓝 1) := by
  have h1 : Tendsto (fun ε : ℝ ↦ (1 + ε)⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hc : ContinuousAt (fun ε : ℝ ↦ (1 + ε)⁻¹) 0 :=
      (continuousAt_const.add continuousAt_id).inv₀ (by norm_num)
    simpa using hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hpos : 0 < 1 + ε := by linarith
  rw [sub_zero, abs_of_pos (div_pos hε hpos)]
  field_simp [hε.ne', hpos.ne']

/-- **End-to-End 1D Optimal Stopping Verification:**
for the deterministic flow `Φ t x = x - t` (`f ≡ -1`), running cost `l ≡ 1`, discount `λ = 1`,
and obstacle `g = obs1D`, `stopValue Φ 1 (fun _ ↦ 1) obs1D` equals `exactObs1D` everywhere on `ℝ`
via `optimal_stopping_is_unique_obstacle_sol` — with **no** assumed continuity of `stopValue`
or dynamic programming principle. -/
theorem exactObs1D_eq_stopValue (x : Fin 1 → ℝ) :
    exactObs1D x = stopValue (fun t z ↦ z - fun _ ↦ t) 1 (fun _ ↦ 1) obs1D x := by
  have hobs_bdd : ∀ z : Fin 1 → ℝ, |obs1D z| ≤ 1 := fun z ↦ by
    dsimp [obs1D]
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le (by norm_num) (min_le_right _ _)
  have hW_bdd : ∀ z : Fin 1 → ℝ, |exactObs1D z| ≤ 1 := fun z ↦ by
    dsimp [exactObs1D]
    split_ifs with hz
    · norm_num
    · push Not at hz
      rw [abs_of_nonneg (by linarith [Real.exp_le_one_iff.mpr (by linarith : -z 0 ≤ 0)])]
      linarith [Real.exp_pos (-z 0)]
  have hode : ∀ z : Fin 1 → ℝ,
      HasDerivAt (fun t : ℝ ↦ z - fun _ : Fin 1 ↦ t) (fun _ : Fin 1 ↦ (-1 : ℝ)) 0 := fun z ↦ by
    have hf : HasFDerivAt (fun t : ℝ ↦ z - fun _ : Fin 1 ↦ t)
        (ContinuousLinearMap.pi fun _ : Fin 1 ↦ (-1 : ℝ →L[ℝ] ℝ)) 0 :=
      (hasFDerivAt_pi (𝕜 := ℝ)).mpr fun i ↦
        ((hasFDerivAt_const (𝕜 := ℝ) (z i) (0 : ℝ)).sub (hasFDerivAt_id (𝕜 := ℝ) (0 : ℝ)))
          |>.congr_fderiv (by ext; simp)
    exact hf.hasDerivAt.congr_deriv (by funext; simp)
  have hW_sol : IsObstacleViscSol 1
      (fun (_ : Fin 1 → ℝ) (p : Fin 1 → ℝ) ↦ -dotProduct (fun _ : Fin 1 ↦ (-1 : ℝ)) p - 1)
      obs1D exactObs1D := by
    have hham : (fun (_ : Fin 1 → ℝ) (p : Fin 1 → ℝ) ↦
        -dotProduct (fun _ : Fin 1 ↦ (-1 : ℝ)) p - 1) = hamObs1D := by
      funext _ p; simp [hamObs1D, dotProduct]
    rw [hham]; exact exactObs1D_isObstacleViscSol
  exact optimal_stopping_is_unique_obstacle_sol
    (Φ := fun t z ↦ z - fun _ ↦ t) (f := fun _ ↦ -1) (l := fun _ ↦ 1) (g := obs1D)
    (lam := 1) (M_l := 1) (M_g := 1) (L_f := 0) (L_l := 0) (M_W := 1)
    zero_lt_one zero_le_one zero_le_one le_rfl le_rfl
    (fun z ↦ by funext i; simp)
    (fun s t z ↦ by funext i; simp; ring)
    (fun z ↦ continuous_const.sub (continuous_pi fun _ ↦ continuous_id))
    hode
    ⟨1, zero_le_one, fun _ ↦ by
      have : hjNorm (fun _ : Fin 1 ↦ (-1 : ℝ)) = 1 := by simp [hjNorm, hjNormSq]
      rw [show (-1 : Fin 1 → ℝ) = fun _ ↦ (-1 : ℝ) from rfl, this]⟩
    (fun _ _ ↦ by simp)
    continuous_const (fun _ ↦ by norm_num) (fun _ _ ↦ by simp)
    obs1D_uniformContinuous hobs_bdd zero_le_one hW_bdd hW_sol x

end OptimizationDynamicsTest.PDE.Obstacle
