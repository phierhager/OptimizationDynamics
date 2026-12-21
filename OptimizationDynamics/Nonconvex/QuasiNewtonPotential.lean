/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonAndDampedNewton
public import Mathlib.Analysis.InnerProductSpace.Symmetric
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Trace
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Structural BFGS Potential, Wolfe Line Search, and Secant Bounds

Structural convex-analysis, linear-algebra, Wolfe line-search, and Byrd–Nocedal
trace-determinant potential infrastructure for `6.17`, supporting
`OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonTrajectory` and
`OptimizationDynamics.Convergence.Nonconvex.BFGSSuperlinear`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics

section SecantAndBB

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Strong monotonicity of `g` and `L`-smoothness yield the curvature bounds required by
`lbfgs_uniform_posdef` for every non-zero secant pair `(x' - x, g x' - g x)`. -/
lemma secant_pair_bounds {g : H → H} {μ L : ℝ} (hL : 0 ≤ L)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g) {x x' : H} (hne : x' - x ≠ 0) :
    let s := x' - x
    let y := g x' - g x
    s ≠ 0 ∧ μ * ‖s‖ ^ 2 ≤ ⟪y, s⟫_ℝ ∧ ⟪y, s⟫_ℝ ≤ L * ‖s‖ ^ 2 ∧ ‖y‖ ≤ L * ‖s‖ := by
  intro s y
  have hy_norm : ‖y‖ ≤ L * ‖s‖ := by
    have h := hLip.dist_le_mul x' x
    rwa [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal L hL] at h
  have hys_le : ⟪y, s⟫_ℝ ≤ L * ‖s‖ ^ 2 := by
    calc ⟪y, s⟫_ℝ ≤ ‖y‖ * ‖s‖ := real_inner_le_norm _ _
      _ ≤ (L * ‖s‖) * ‖s‖ := mul_le_mul_of_nonneg_right hy_norm (norm_nonneg _)
      _ = L * ‖s‖ ^ 2 := by ring
  exact ⟨hne, hmono x' x, hys_le, hy_norm⟩

/-- Strong convexity implies quadratic growth, global minimality at `xStar`, and the PL
inequality. -/
lemma strongly_monotone_pl_and_min {f : H → ℝ} {g : H → H} {xStar : H} {μ : ℝ}
    (hμ : 0 < μ) (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hg0 : g xStar = 0) :
    (∀ z : H, f xStar + (μ / 2) * ‖z - xStar‖ ^ 2 ≤ f z) ∧
      (∀ z : H, f xStar ≤ f z) ∧
      (∀ z : H, 2 * μ * (f z - f xStar) ≤ ‖g z‖ ^ 2) := by
  have hquad_pair : ∀ x y : H, f y + ⟪g y, x - y⟫_ℝ + (μ / 2) * ‖x - y‖ ^ 2 ≤ f x := by
    intro x y
    let d := x - y
    let ψ : ℝ → ℝ := fun t ↦ f (y + t • d) - f y - t * ⟪g y, d⟫_ℝ - (μ / 2) * t ^ 2 * ‖d‖ ^ 2
    have hψ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt ψ (⟪g (y + t • d) - g y, d⟫_ℝ - μ * t * ‖d‖ ^ 2) t := by
      intro t _
      have hd : HasDerivAt (fun s : ℝ ↦ y + s • d) d t := by
        simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add y
      have hcomp := (hf (y + t • d)).comp_hasDerivAt t hd
      have h1 : HasDerivAt (fun s : ℝ ↦ f (y + s • d)) ⟪g (y + t • d), d⟫_ℝ t := by
        simpa only [Function.comp_def, innerSL_apply_apply] using hcomp
      have h2 : HasDerivAt (fun s : ℝ ↦ s * ⟪g y, d⟫_ℝ) ⟪g y, d⟫_ℝ t := by
        simpa using (hasDerivAt_id' t).mul_const ⟪g y, d⟫_ℝ
      have h3 : HasDerivAt (fun s : ℝ ↦ (μ / 2) * s ^ 2 * ‖d‖ ^ 2)
          ((μ / 2) * (2 * t) * ‖d‖ ^ 2) t := by
        have hp := (hasDerivAt_pow 2 t)
        simpa [mul_assoc] using (hp.const_mul (μ / 2)).mul_const (‖d‖ ^ 2)
      convert ((h1.sub (hasDerivAt_const t (f y))).sub h2).sub h3 using 1
      rw [inner_sub_left]
      ring
    have hmono_ψ : MonotoneOn ψ (Icc 0 1) := by
      apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (fun t ht ↦ (hψ_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hψ_deriv t (interior_subset ht)).hasDerivWithinAt)
      intro t ht
      have ht_pos : 0 < t := (interior_Icc (a := (0 : ℝ)) (b := 1) ▸ ht).1
      have h1 := hmono (y + t • d) y
      rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le,
        mul_pow] at h1
      have hnn : 0 ≤ t * (⟪g (y + t • d) - g y, d⟫_ℝ - μ * t * ‖d‖ ^ 2) := by linarith
      exact nonneg_of_mul_nonneg_right hnn ht_pos
    have h01 := hmono_ψ (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_le_one
    have hxy : y + d = x := by simp [d]
    simp only [ψ, zero_smul, add_zero, sub_self, zero_mul, sq, mul_zero,
      one_smul, one_mul, hxy] at h01
    linarith
  refine ⟨fun z ↦ ?_, fun z ↦ ?_, fun z ↦ ?_⟩
  · have h := hquad_pair z xStar
    rw [hg0, inner_zero_left, add_zero] at h
    exact h
  · have h := hquad_pair z xStar
    rw [hg0, inner_zero_left, add_zero] at h
    have hnn : 0 ≤ (μ / 2) * ‖z - xStar‖ ^ 2 := by positivity
    linarith
  · have h := hquad_pair xStar z
    have hcs : -⟪g z, xStar - z⟫_ℝ - (μ / 2) * ‖xStar - z‖ ^ 2 ≤ ‖g z‖ ^ 2 / (2 * μ) := by
      have h1 : -⟪g z, xStar - z⟫_ℝ ≤ ‖g z‖ * ‖xStar - z‖ := by
        rw [← inner_neg_right]
        exact (real_inner_le_norm _ _).trans_eq (by rw [norm_neg])
      have hsq : 0 ≤ (√μ * ‖xStar - z‖ - ‖g z‖ / √μ) ^ 2 / 2 := by positivity
      have hexp : (√μ * ‖xStar - z‖ - ‖g z‖ / √μ) ^ 2 / 2 =
          (μ / 2) * ‖xStar - z‖ ^ 2 - ‖g z‖ * ‖xStar - z‖ + ‖g z‖ ^ 2 / (2 * μ) := by
        have hsqrt_ne : √μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
        field_simp [hμ.ne', hsqrt_ne]
        rw [Real.sq_sqrt hμ.le]
        ring
      linarith
    have hmul : f z - f xStar ≤ ‖g z‖ ^ 2 / (2 * μ) := by linarith
    have hmul2 := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 * μ)
    have heq : 2 * μ * (‖g z‖ ^ 2 / (2 * μ)) = ‖g z‖ ^ 2 := by field_simp [hμ.ne']
    linarith

/-- Barzilai–Borwein initial Hessian scaling `⟪y, s⟫ / ‖y‖^2` automatically lies in
`[μ / L^2, 1 / μ]` whenever `μ ‖s‖^2 ≤ ⟪y, s⟫` and `‖y‖ ≤ L ‖s‖` (`s ≠ 0`). -/
theorem lbfgsBarzilaiBorwein_scale_bounds {μ L : ℝ} {s y : H}
    (hμ : 0 < μ) (hL : μ ≤ L) (hs : s ≠ 0)
    (hcurv : μ * ‖s‖ ^ 2 ≤ ⟪y, s⟫_ℝ) (hLip : ‖y‖ ≤ L * ‖s‖) :
    μ / L ^ 2 ≤ ⟪y, s⟫_ℝ / ‖y‖ ^ 2 ∧ ⟪y, s⟫_ℝ / ‖y‖ ^ 2 ≤ 1 / μ := by
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
  have hμs_le_y : μ * ‖s‖ ≤ ‖y‖ := by
    have h1 : μ * ‖s‖ ^ 2 ≤ ‖y‖ * ‖s‖ := hcurv.trans (real_inner_le_norm y s)
    nlinarith
  have hy_pos : 0 < ‖y‖ := lt_of_lt_of_le (mul_pos hμ hs_pos) hμs_le_y
  refine ⟨?_, ?_⟩
  · have hy_sq : ‖y‖ ^ 2 ≤ L ^ 2 * ‖s‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hLip 2
      simpa [mul_pow] using this
    rw [le_div_iff₀ (sq_pos_of_pos hy_pos)]
    calc (μ / L ^ 2) * ‖y‖ ^ 2
        ≤ (μ / L ^ 2) * (L ^ 2 * ‖s‖ ^ 2) := by gcongr
      _ = μ * ‖s‖ ^ 2 := by field_simp [hL_pos.ne']
      _ ≤ ⟪y, s⟫_ℝ := hcurv
  · rw [div_le_iff₀ (sq_pos_of_pos hy_pos)]
    have h1 : ⟪y, s⟫_ℝ ≤ ‖y‖ * ‖s‖ := real_inner_le_norm y s
    have h2 : ‖s‖ ≤ ‖y‖ / μ := (le_div_iff₀ hμ).mpr (by linarith)
    calc ⟪y, s⟫_ℝ ≤ ‖y‖ * (‖y‖ / μ) := h1.trans (mul_le_mul_of_nonneg_left h2 hy_pos.le)
      _ = (1 / μ) * ‖y‖ ^ 2 := by ring

end SecantAndBB

section WolfeStepSize

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Existence of Wolfe step sizes** `[nocedal2006]`:
for any differentiable objective `f : H → ℝ` bounded below by `lb`, any descent direction `d`
with `⟪g x, d⟫ < 0`, and Wolfe parameters `0 < c₁ < c₂ < 1`, there exists `η > 0` satisfying both
the Armijo condition `f (x + η • d) ≤ f x + c₁ * η * ⟪g x, d⟫` and the Wolfe curvature
condition `c₂ * ⟪g x, d⟫ ≤ ⟪g (x + η • d), d⟫`. -/
theorem exists_wolfe_stepSize {f : H → ℝ} {g : H → H} {x d : H} {c₁ c₂ lb : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hlb : ∀ z, lb ≤ f z)
    (hdesc : ⟪g x, d⟫_ℝ < 0) :
    ∃ η : ℝ, 0 < η ∧
      f (x + η • d) ≤ f x + c₁ * η * ⟪g x, d⟫_ℝ ∧
      c₂ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + η • d), d⟫_ℝ := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • d) - f x - c₁ * t * ⟪g x, d⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (⟪g (x + t • d), d⟫_ℝ - c₁ * ⟪g x, d⟫_ℝ) t := by
    intro t
    have hd : HasDerivAt (fun s : ℝ ↦ x + s • d) d t := by
      simpa only [one_smul] using ((hasDerivAt_id' t).smul_const d).const_add x
    have h1 : HasDerivAt (fun s : ℝ ↦ f (x + s • d)) ⟪g (x + t • d), d⟫_ℝ t := by
      simpa only [Function.comp_def, innerSL_apply_apply] using
        (hf (x + t • d)).comp_hasDerivAt t hd
    have h2 : HasDerivAt (fun s : ℝ ↦ c₁ * s * ⟪g x, d⟫_ℝ) (c₁ * ⟪g x, d⟫_ℝ) t := by
      have hid := ((hasDerivAt_id' t).const_mul c₁).mul_const ⟪g x, d⟫_ℝ
      exact hid.congr_deriv (by ring)
    convert (h1.sub (hasDerivAt_const t (f x))).sub h2 using 1
    ring
  have hφ_cont : Continuous φ :=
    continuous_iff_continuousAt.mpr fun t ↦ (hφ_deriv t).continuousAt
  have hneg_slope : 0 < -(c₁ * ⟪g x, d⟫_ℝ) := by nlinarith
  let T : ℝ := (f x - lb + 1) / (-(c₁ * ⟪g x, d⟫_ℝ))
  have hfx_ge_lb : lb ≤ f x := hlb x
  have hT_pos : 0 < T := div_pos (by linarith) hneg_slope
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφT_pos : 0 < φ T := by
    have h1 : lb - f x ≤ f (x + T • d) - f x := sub_le_sub_right (hlb _) (f x)
    have h2 : -(c₁ * T * ⟪g x, d⟫_ℝ) = f x - lb + 1 := by
      dsimp only [T]
      have hne1 : c₁ ≠ 0 := hc₁.ne'
      have hne2 : ⟪g x, d⟫_ℝ ≠ 0 := hdesc.ne
      field_simp [hne1, hne2]
    dsimp only [φ]
    linarith
  have hderiv0 : ⟪g x, d⟫_ℝ - c₁ * ⟪g x, d⟫_ℝ < 0 := by nlinarith
  have hneg_exists : ∃ δ ∈ Ioo 0 T, φ δ < 0 := by
    have hlim : Tendsto (fun t : ℝ ↦ t⁻¹ * (φ t - φ 0)) (𝓝[≠] 0)
        (𝓝 (⟪g x, d⟫_ℝ - c₁ * ⟪g x, d⟫_ℝ)) := by
      have hs := hasDerivAt_iff_tendsto_slope.mp (hφ_deriv 0)
      rw [zero_smul, add_zero] at hs
      refine hs.congr' (Eventually.of_forall fun t ↦ ?_)
      simp [slope_def_field, div_eq_inv_mul]
    have hev : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t⁻¹ * (φ t - φ 0) < 0 :=
      hlim (Iio_mem_nhds hderiv0)
    have hIoo : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 T ∧ t⁻¹ * (φ t - φ 0) < 0 := by
      have h1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < T := (nhdsWithin_le_nhds) (Iio_mem_nhds hT_pos)
      have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 : ℝ) < t := self_mem_nhdsWithin
      have h3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t⁻¹ * (φ t - φ 0) < 0 :=
        nhdsWithin_mono 0 (fun _ ht ↦ ne_of_gt ht) hev
      exact (h2.and h1).and h3 |>.mono fun t ⟨⟨ht0, htT⟩, hneg⟩ ↦ ⟨⟨ht0, htT⟩, hneg⟩
    obtain ⟨δ, hδ_Ioo, hδ_neg⟩ := hIoo.exists
    have hφδ : φ δ < 0 := by
      rw [hφ0, sub_zero] at hδ_neg
      have := mul_neg_of_pos_of_neg hδ_Ioo.1 hδ_neg
      rwa [mul_inv_cancel_left₀ hδ_Ioo.1.ne'] at this
    exact ⟨δ, hδ_Ioo, hφδ⟩
  obtain ⟨δ, hδ_Ioo, hφδ⟩ := hneg_exists
  obtain ⟨η, hη_Icc, hη_min⟩ := isCompact_Icc.exists_isMinOn
    (⟨0, left_mem_Icc.mpr hT_pos.le⟩ : (Icc 0 T).Nonempty) hφ_cont.continuousOn
  have hη_lt0 : φ η < 0 := (hη_min (Ioo_subset_Icc_self hδ_Ioo)).trans_lt hφδ
  have hη_ne0 : η ≠ 0 := by
    rintro rfl
    linarith [hφ0]
  have hη_neT : η ≠ T := by
    rintro rfl
    linarith [hφT_pos]
  have hη_pos : 0 < η := lt_of_le_of_ne hη_Icc.1 (Ne.symm hη_ne0)
  have hη_ltT : η < T := lt_of_le_of_ne hη_Icc.2 hη_neT
  have hloc_min : IsLocalMin φ η :=
    hη_min.isLocalMin (Icc_mem_nhds hη_pos hη_ltT)
  have hderiv_zero : ⟪g (x + η • d), d⟫_ℝ - c₁ * ⟪g x, d⟫_ℝ = 0 := by
    rw [← (hφ_deriv η).deriv]
    exact hloc_min.deriv_eq_zero
  refine ⟨η, hη_pos, ?_, ?_⟩
  · dsimp only [φ] at hη_lt0
    linarith
  · have heq : ⟪g (x + η • d), d⟫_ℝ = c₁ * ⟪g x, d⟫_ℝ := sub_eq_zero.mp hderiv_zero
    rw [heq]
    nlinarith

open Classical in
/-- Constructive unit-step-first Wolfe step size: returns `1` if the unit step `t = 1` satisfies
both Armijo (`c₁`) and curvature (`c₂`) conditions, and otherwise chooses a Wolfe step via
`exists_wolfe_stepSize`. -/
noncomputable def wolfeStepSize (f : H → ℝ) (g : H → H) (c₁ c₂ _lb : ℝ) (x d : H) : ℝ :=
  if f (x + d) ≤ f x + c₁ * ⟪g x, d⟫_ℝ ∧ c₂ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + d), d⟫_ℝ then 1
  else if h : ∃ η > 0, f (x + η • d) ≤ f x + c₁ * η * ⟪g x, d⟫_ℝ ∧
      c₂ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + η • d), d⟫_ℝ then
    Classical.choose h
  else 1

lemma wolfeStepSize_spec {f : H → ℝ} {g : H → H} {x d : H} {c₁ c₂ lb : ℝ}
    (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z) (hlb : ∀ z, lb ≤ f z)
    (hdesc : ⟪g x, d⟫_ℝ < 0) :
    let η := wolfeStepSize f g c₁ c₂ lb x d
    0 < η ∧ f (x + η • d) ≤ f x + c₁ * η * ⟪g x, d⟫_ℝ ∧
      c₂ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + η • d), d⟫_ℝ := by
  by_cases hunit : f (x + d) ≤ f x + c₁ * ⟪g x, d⟫_ℝ ∧ c₂ * ⟪g x, d⟫_ℝ ≤ ⟪g (x + d), d⟫_ℝ
  · have heq : wolfeStepSize f g c₁ c₂ lb x d = 1 := by
      unfold wolfeStepSize
      split_ifs
      rfl
    rw [heq]
    refine ⟨zero_lt_one, ?_, ?_⟩
    · simpa only [one_smul, mul_one] using hunit.1
    · simpa only [one_smul] using hunit.2
  · have hex := exists_wolfe_stepSize hc₁ hc₁₂ hc₂ hf hlb hdesc
    have heq : wolfeStepSize f g c₁ c₂ lb x d = Classical.choose hex := by
      unfold wolfeStepSize
      split_ifs
      rfl
    rw [heq]
    exact Classical.choose_spec hex

end WolfeStepSize

section BFGSPotential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- Existence of a symmetric positive definite square root `S : H ≃L[ℝ] H` (`S ∘ S = A`)
and continuous linear equivalence `A_eqv : H ≃L[ℝ] H` for any symmetric positive definite
`A : H →L[ℝ] H` on a finite-dimensional real inner product space. -/
theorem exists_symPosDefSqrt {A : H →L[ℝ] H}
    (hA_sym : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA_pd : ∀ v : H, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    ∃ (S : H ≃L[ℝ] H) (A_eqv : H ≃L[ℝ] H),
      (∀ v : H, S (S v) = A v) ∧
      (∀ u v : H, ⟪S u, v⟫_ℝ = ⟪u, S v⟫_ℝ) ∧
      (∀ u v : H, ⟪S.symm u, v⟫_ℝ = ⟪u, S.symm v⟫_ℝ) ∧
      (∀ v : H, A_eqv v = A v) := by
  let d := Module.finrank ℝ H
  let b : OrthonormalBasis (Fin d) ℝ H := LinearMap.IsSymmetric.eigenvectorBasis hA_sym rfl
  let lam : Fin d → ℝ := LinearMap.IsSymmetric.eigenvalues hA_sym rfl
  have heig (i : Fin d) : A (b i) = lam i • b i :=
    (LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis hA_sym rfl i).apply_eq_smul
  have hlam_pos (i : Fin d) : 0 < lam i := by
    have hb0 : b i ≠ 0 := by
      intro hz
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    have h1 := hA_pd (b i) hb0
    rw [heig i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at h1
    exact h1
  let scale (c : Fin d → ℝ) : H →ₗ[ℝ] H :=
    { toFun := fun v ↦ ∑ i : Fin d, (c i * ⟪b i, v⟫_ℝ) • b i
      map_add' := fun u v ↦ by
        simp only [inner_add_right, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, Finset.smul_sum, smul_smul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring_nf }
  have hscale_apply (c : Fin d → ℝ) (v : H) :
      scale c v = ∑ i : Fin d, (c i * ⟪b i, v⟫_ℝ) • b i := rfl
  have hscale_comp (c₁ c₂ : Fin d → ℝ) (v : H) :
      scale c₁ (scale c₂ v) = scale (fun i ↦ c₁ i * c₂ i) v := by
    rw [hscale_apply, hscale_apply, hscale_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [inner_sum]
    have hterm : ∀ j : Fin d, ⟪b i, (c₂ j * ⟪b j, v⟫_ℝ) • b j⟫_ℝ =
        if j = i then c₂ i * ⟪b i, v⟫_ℝ else 0 := by
      intro j
      rw [real_inner_smul_right]
      by_cases hij : j = i
      · subst hij
        rw [real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow, mul_one]
        simp only [↓reduceIte]
      · rw [b.orthonormal.2 (Ne.symm hij), mul_zero]
        simp only [hij, ↓reduceIte]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, mul_assoc]
  have hscale_id (v : H) : scale (fun _ ↦ 1) v = v := by
    rw [hscale_apply]
    simpa only [one_mul] using b.sum_repr' v
  have hscale_sym (c : Fin d → ℝ) (u v : H) :
      ⟪scale c u, v⟫_ℝ = ⟪u, scale c v⟫_ℝ := by
    rw [hscale_apply, hscale_apply, sum_inner, inner_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right, real_inner_comm u (b i)]
    ring
  let s_fun := fun i : Fin d ↦ √(lam i)
  let s_inv := fun i : Fin d ↦ (√(lam i))⁻¹
  let lam_inv := fun i : Fin d ↦ (lam i)⁻¹
  have hA_eq (v : H) : scale lam v = A v := by
    have hv : v = ∑ i : Fin d, ⟪b i, v⟫_ℝ • b i := (b.sum_repr' v).symm
    conv_rhs => rw [hv]; rw [map_sum]
    rw [hscale_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, heig i, smul_smul, mul_comm]
  let S_lin : H ≃ₗ[ℝ] H :=
    { toLinearMap := scale s_fun
      invFun := scale s_inv
      left_inv := fun v ↦ by
        change scale s_inv (scale s_fun v) = v
        rw [hscale_comp]
        have hf1 : (fun i ↦ s_inv i * s_fun i) = fun _ ↦ 1 :=
          funext fun i ↦ inv_mul_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne'
        rw [hf1, hscale_id]
      right_inv := fun v ↦ by
        change scale s_fun (scale s_inv v) = v
        rw [hscale_comp]
        have hf1 : (fun i ↦ s_fun i * s_inv i) = fun _ ↦ 1 :=
          funext fun i ↦ mul_inv_cancel₀ (Real.sqrt_pos.mpr (hlam_pos i)).ne'
        rw [hf1, hscale_id] }
  let A_lin : H ≃ₗ[ℝ] H :=
    { toLinearMap := scale lam
      invFun := scale lam_inv
      left_inv := fun v ↦ by
        change scale lam_inv (scale lam v) = v
        rw [hscale_comp]
        have hf1 : (fun i ↦ lam_inv i * lam i) = fun _ ↦ 1 :=
          funext fun i ↦ inv_mul_cancel₀ (hlam_pos i).ne'
        rw [hf1, hscale_id]
      right_inv := fun v ↦ by
        change scale lam (scale lam_inv v) = v
        rw [hscale_comp]
        have hf1 : (fun i ↦ lam i * lam_inv i) = fun _ ↦ 1 :=
          funext fun i ↦ mul_inv_cancel₀ (hlam_pos i).ne'
        rw [hf1, hscale_id] }
  let S : H ≃L[ℝ] H := S_lin.toContinuousLinearEquiv
  let A_eqv : H ≃L[ℝ] H := A_lin.toContinuousLinearEquiv
  refine ⟨S, A_eqv, ?_, ?_, ?_, ?_⟩
  · intro v
    change scale s_fun (scale s_fun v) = A v
    rw [hscale_comp, ← hA_eq v]
    have hf1 : (fun i ↦ s_fun i * s_fun i) = lam :=
      funext fun i ↦ Real.mul_self_sqrt (hlam_pos i).le
    rw [hf1]
  · intro u v; exact hscale_sym s_fun u v
  · intro u v; exact hscale_sym s_inv u v
  · intro v; exact hA_eq v

private lemma trace_smulRight_innerSL (u v : H) :
    LinearMap.trace ℝ H (ContinuousLinearMap.smulRight (innerSL ℝ u) v : H →ₗ[ℝ] H) =
      ⟪u, v⟫_ℝ := by
  let b := stdOrthonormalBasis ℝ H
  rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply,
    ContinuousLinearMap.coe_coe, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply,
    OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
    OrthonormalBasis.coe_toBasis]
  have heq : ∀ i, ⟪b i, ⟪u, b i⟫_ℝ • v⟫_ℝ = ⟪u, b i⟫_ℝ * ⟪b i, v⟫_ℝ := fun i ↦ by
    rw [real_inner_smul_right]
  simp_rw [heq]
  exact b.sum_inner_mul_inner u v

/-- **Trace identity for the BFGS rank-two update** `[nocedal2006]`:
`tr(bfgsUpdate B s y) = tr(B) - ‖B s‖² / ⟪B s, s⟫ + ‖y‖² / ⟪y, s⟫`. -/
theorem trace_bfgsUpdate (B : H →L[ℝ] H) (s y : H) :
    LinearMap.trace ℝ H (bfgsUpdate B s y : H →ₗ[ℝ] H) =
      LinearMap.trace ℝ H (B : H →ₗ[ℝ] H) - ‖B s‖ ^ 2 / ⟪B s, s⟫_ℝ + ‖y‖ ^ 2 / ⟪y, s⟫_ℝ := by
  have h1 : (bfgsUpdate B s y : H →ₗ[ℝ] H) =
      (B : H →ₗ[ℝ] H) - (⟪B s, s⟫_ℝ)⁻¹ •
        ((ContinuousLinearMap.smulRight (innerSL ℝ (B s)) (B s)) : H →ₗ[ℝ] H) +
      (⟪y, s⟫_ℝ)⁻¹ • ((ContinuousLinearMap.smulRight (innerSL ℝ y) y) : H →ₗ[ℝ] H) := by
    ext v
    simp [bfgsUpdate]
  rw [h1, map_add, map_sub, map_smul, map_smul, trace_smulRight_innerSL,
    trace_smulRight_innerSL, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
  simp only [smul_eq_mul]
  ring

/-- **Determinant identity for the BFGS rank-two update** `[nocedal2006]`:
for symmetric positive definite `B` and `0 < ⟪y, s⟫`,
`det(bfgsUpdate B s y) = det(B) * (⟪y, s⟫ / ⟪B s, s⟫)`. -/
theorem det_bfgsUpdate {B : H →L[ℝ] H}
    (hB_sym : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    {s y : H} (hys : 0 < ⟪y, s⟫_ℝ) :
    LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H) =
      LinearMap.det (B : H →ₗ[ℝ] H) * (⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    simp at hys
  have hBs_pos : 0 < ⟪B s, s⟫_ℝ := hB_pd s hs0
  have hBs_ne : B s ≠ 0 := by
    intro h
    rw [h, inner_zero_left] at hBs_pos
    exact lt_irrefl _ hBs_pos
  obtain ⟨_, B_eqv, _, _, _, hB_eq⟩ := exists_symPosDefSqrt hB_sym hB_pd
  let B_inv : H →ₗ[ℝ] H := (B_eqv.symm : H →L[ℝ] H)
  have hBB_inv (v : H) : B (B_inv v) = v := by
    have h1 := B_eqv.apply_symm_apply v
    rwa [← hB_eq]
  have hB_invB (v : H) : B_inv (B v) = v := by
    rw [← hB_eq v]
    exact B_eqv.symm_apply_apply v
  have hd_pos : 0 < Module.finrank ℝ H := by
    have : Nontrivial H := ⟨⟨s, 0, hs0⟩⟩
    exact Module.finrank_pos
  obtain ⟨k, hk_d⟩ := Nat.exists_eq_succ_of_ne_zero hd_pos.ne'
  let W : Submodule ℝ H := (Submodule.span ℝ {B s})ᗮ
  have hW_dim : Module.finrank ℝ W = k := by
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {B s}) = 1 :=
      finrank_span_singleton hBs_ne
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {B s})
    dsimp only [W]
    omega
  let bW : OrthonormalBasis (Fin k) ℝ W := stdOrthonormalBasis ℝ W |>.reindex (finCongr hW_dim)
  have hbW_orth (j : Fin k) : ⟪B s, (bW j : H)⟫_ℝ = 0 := by
    have hv := (bW j).2
    rw [Submodule.mem_orthogonal] at hv
    exact hv (B s) (Submodule.subset_span (Set.mem_singleton (B s)))
  let e_lin : (Fin (k + 1) → ℝ) ≃ₗ[ℝ] H :=
    { toFun := fun c ↦ c 0 • s + ∑ j : Fin k, c j.succ • (bW j : H)
      map_add' := fun c₁ c₂ ↦ by
        simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
        abel
      map_smul' := fun r c ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, smul_add, Finset.smul_sum, smul_smul,
          RingHom.id_apply]
      invFun := fun v ↦
        Fin.cons (α := fun _ ↦ ℝ) (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ)
          (fun j : Fin k ↦ ⟪(bW j : H), v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s⟫_ℝ)
      left_inv := fun c ↦ by
        ext i
        have hBs_v : ⟪B s, c 0 • s + ∑ j : Fin k, c j.succ • (bW j : H)⟫_ℝ / ⟪B s, s⟫_ℝ = c 0 := by
          rw [inner_add_right, real_inner_smul_right, inner_sum]
          have hzero : ∑ j : Fin k, ⟪B s, c j.succ • (bW j : H)⟫_ℝ = 0 := by
            refine Finset.sum_eq_zero fun j _ ↦ ?_
            rw [real_inner_smul_right, hbW_orth j, mul_zero]
          rw [hzero, add_zero]
          field_simp [hBs_pos.ne']
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · simpa using hBs_v
        · simp only [Fin.cons_succ]
          rw [hBs_v, add_sub_cancel_left, inner_sum]
          have hterm : ∀ j' : Fin k, ⟪(bW j : H), c j'.succ • (bW j' : H)⟫_ℝ =
              if j' = j then c j.succ else 0 := by
            intro j'
            rw [real_inner_smul_right]
            by_cases hj : j' = j
            · subst hj
              have hnorm : ⟪bW j', bW j'⟫_ℝ = 1 := by
                rw [real_inner_self_eq_norm_sq, bW.orthonormal.1 j', one_pow]
              change c j'.succ * ⟪bW j', bW j'⟫_ℝ = _
              rw [hnorm, mul_one]
              simp only [↓reduceIte]
            · have horth : ⟪bW j, bW j'⟫_ℝ = 0 := bW.orthonormal.2 (Ne.symm hj)
              change c j'.succ * ⟪bW j, bW j'⟫_ℝ = _
              rw [horth, mul_zero]
              simp only [hj, ↓reduceIte]
          simp [hterm]
      right_inv := fun v ↦ by
        let t := ⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ
        have hw_mem : v - t • s ∈ W := by
          rw [Submodule.mem_orthogonal]
          intro u hu
          rw [Submodule.mem_span_singleton] at hu
          obtain ⟨r, rfl⟩ := hu
          rw [real_inner_smul_left, inner_sub_right, real_inner_smul_right]
          have h1 : ⟪B s, v⟫_ℝ - t * ⟪B s, s⟫_ℝ = 0 := by
            dsimp only [t]
            field_simp [hBs_pos.ne']
            ring
          rw [h1, mul_zero]
        let w : W := ⟨v - t • s, hw_mem⟩
        have hw_sum : ∑ j : Fin k, ⟪(bW j : H), v - t • s⟫_ℝ • (bW j : H) = v - t • s := by
          have h1 := congrArg (Subtype.val : W → H) (bW.sum_repr' w)
          simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul,
            Submodule.coe_inner] at h1
          exact h1
        have hcomp_sum : ∑ j : Fin k,
            Fin.cons (α := fun _ ↦ ℝ) t
              (fun j : Fin k ↦ ⟪(bW j : H), v - t • s⟫_ℝ) j.succ • (bW j : H) =
            v - t • s := by
          simpa only [Fin.cons_succ] using hw_sum
        change t • s + ∑ j : Fin k,
            Fin.cons (α := fun _ ↦ ℝ) t
              (fun j : Fin k ↦ ⟪(bW j : H), v - t • s⟫_ℝ) j.succ • (bW j : H) = v
        rw [hcomp_sum]
        abel }
  let b : Module.Basis (Fin (k + 1)) ℝ H := Module.Basis.ofEquivFun e_lin.symm
  have hb0 : b 0 = s := by
    change Module.Basis.ofEquivFun e_lin.symm 0 = s
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change (Pi.single (M := fun _ ↦ ℝ) 0 1 0) • s +
        ∑ j : Fin k, (Pi.single (M := fun _ ↦ ℝ) 0 1 j.succ) • (bW j : H) = s
    simp
  have hbsucc (j : Fin k) : b j.succ = (bW j : H) := by
    change Module.Basis.ofEquivFun e_lin.symm j.succ = (bW j : H)
    rw [Module.Basis.coe_ofEquivFun, LinearEquiv.symm_symm]
    change (Pi.single (M := fun _ ↦ ℝ) j.succ 1 0) • s +
        ∑ j' : Fin k, (Pi.single (M := fun _ ↦ ℝ) j.succ 1 j'.succ) • (bW j' : H) = (bW j : H)
    have h0 : (Pi.single (M := fun _ ↦ ℝ) j.succ 1 0) = 0 :=
      Pi.single_eq_of_ne (Fin.succ_ne_zero j).symm 1
    have hsum_j : ∑ j' : Fin k, (Pi.single (M := fun _ ↦ ℝ) j.succ 1 j'.succ) • (bW j' : H) =
        (bW j : H) := by
      have hterm : ∀ j' : Fin k, (Pi.single (M := fun _ ↦ ℝ) j.succ 1 j'.succ) • (bW j' : H) =
          if j' = j then (bW j : H) else 0 := by
        intro j'
        by_cases hj : j' = j
        · subst hj
          simp [Pi.single_eq_same]
        · simp [hj]
      simp [hterm]
    rw [h0, zero_smul, zero_add, hsum_j]
  have hbrepr0 (v : H) : b.repr v 0 = ⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ := by
    simp [b, Module.Basis.ofEquivFun_repr_apply, e_lin]
  let S_shear : H →ₗ[ℝ] H :=
    { toFun := fun v ↦ v + (⟪y, v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s⟫_ℝ / ⟪y, s⟫_ℝ) • s
      map_add' := fun u v ↦ by
        rw [inner_add_right, add_div, add_smul]
        have hsub : u + v - ((⟪B s, u⟫_ℝ / ⟪B s, s⟫_ℝ) • s + (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s) =
            (u - (⟪B s, u⟫_ℝ / ⟪B s, s⟫_ℝ) • s) + (v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s) := by
          abel
        rw [hsub, inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_add, smul_smul]
        have hsub : r • v - (r * ⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s =
            r • (v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s) := by
          rw [smul_sub, smul_smul, mul_div_assoc]
        rw [hsub, real_inner_smul_right, mul_div_assoc] }
  let L_tri : H →ₗ[ℝ] H :=
    { toFun := fun v ↦ v + (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • (B_inv y - s)
      map_add' := fun u v ↦ by
        simp only [inner_add_right, add_div, add_smul]
        abel
      map_smul' := fun r v ↦ by
        simp only [real_inner_smul_right, RingHom.id_apply, smul_add, smul_smul, mul_div_assoc] }
  have hcomp_eq : L_tri.comp S_shear = B_inv.comp (bfgsUpdate B s y : H →ₗ[ℝ] H) := by
    ext v
    simp only [LinearMap.comp_apply, ContinuousLinearMap.coe_coe, L_tri, S_shear,
      LinearMap.coe_mk, AddHom.coe_mk]
    let t := ⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ
    let w := v - t • s
    let c := ⟪y, w⟫_ℝ / ⟪y, s⟫_ℝ
    have hBs_shear : ⟪B s, v + c • s⟫_ℝ / ⟪B s, s⟫_ℝ = t + c := by
      rw [inner_add_right, real_inner_smul_right]
      dsimp only [t]
      field_simp [hBs_pos.ne']
    rw [show ⟪B s, v + (⟪y, v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s⟫_ℝ / ⟪y, s⟫_ℝ) • s⟫_ℝ / ⟪B s, s⟫_ℝ =
        t + c from hBs_shear]
    rw [show ⟪y, v - (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) • s⟫_ℝ / ⟪y, s⟫_ℝ = c from rfl]
    have hy_v : ⟪y, v⟫_ℝ / ⟪y, s⟫_ℝ = t + c := by
      have hv_eq : v = t • s + w := by dsimp only [w]; abel
      conv_lhs => rw [hv_eq]
      rw [inner_add_right, real_inner_smul_right]
      dsimp only [c]
      field_simp [hys.ne']
    have hbfgs_v : (bfgsUpdate B s y) v = B v - t • B s + (t + c) • y := by
      simp only [bfgsUpdate, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply, smul_smul]
      have h1 : (⟪B s, s⟫_ℝ)⁻¹ * ⟪B s, v⟫_ℝ = t := by dsimp only [t]; ring
      have h2 : (⟪y, s⟫_ℝ)⁻¹ * ⟪y, v⟫_ℝ = t + c := by
        rw [← hy_v]
        ring
      rw [h1, h2]
    rw [hbfgs_v, map_add, map_sub, map_smul, map_smul, hB_invB v, hB_invB s]
    rw [add_smul, smul_sub, smul_sub, add_smul (⟪B s, v⟫_ℝ / ⟪B s, s⟫_ℝ) c (B_inv y)]
    dsimp only [t]
    abel
  have hS_upper : (LinearMap.toMatrix b b S_shear).IsUpperTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    have hji : (j : ℕ) < (i : ℕ) := hij
    revert hji
    refine Fin.cases (fun h_gt ↦ ?_) (fun j' h_gt ↦ ?_) j
    · have h0 : S_shear (b 0) = b 0 := by
        rw [hb0]
        simp only [S_shear, LinearMap.coe_mk, AddHom.coe_mk]
        have hdiv : ⟪B s, s⟫_ℝ / ⟪B s, s⟫_ℝ = 1 := div_self hBs_pos.ne'
        rw [hdiv, one_smul, sub_self, inner_zero_right, zero_div, zero_smul, add_zero]
      rw [h0, Module.Basis.repr_self]
      have hi0 : i ≠ 0 := by intro h; subst h; rw [Fin.val_zero] at h_gt; omega
      exact Finsupp.single_eq_of_ne hi0
    · have h_bsucc : S_shear (b j'.succ) =
          b j'.succ + (⟪y, (bW j' : H)⟫_ℝ / ⟪y, s⟫_ℝ) • b 0 := by
        rw [hbsucc j', hb0]
        simp only [S_shear, LinearMap.coe_mk, AddHom.coe_mk, hbW_orth j', zero_div, zero_smul,
          sub_zero]
      rw [h_bsucc, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Module.Basis.repr_self, Module.Basis.repr_self]
      have hi0 : i ≠ 0 := by intro h; subst h; rw [Fin.val_zero] at h_gt; omega
      have hij' : i ≠ j'.succ := by intro h; subst h; omega
      simp [Finsupp.single_eq_of_ne hi0, Finsupp.single_eq_of_ne hij']
  have hS_diag : ∀ i, LinearMap.toMatrix b b S_shear i i = 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h0 : S_shear (b 0) = b 0 := by
        rw [hb0]
        simp only [S_shear, LinearMap.coe_mk, AddHom.coe_mk]
        have hdiv : ⟪B s, s⟫_ℝ / ⟪B s, s⟫_ℝ = 1 := div_self hBs_pos.ne'
        rw [hdiv, one_smul, sub_self, inner_zero_right, zero_div, zero_smul, add_zero]
      rw [h0, Module.Basis.repr_self]
      simp
    · have hsuc : S_shear (b i'.succ) =
          b i'.succ + (⟪y, (bW i' : H)⟫_ℝ / ⟪y, s⟫_ℝ) • b 0 := by
        rw [hbsucc i', hb0]
        simp only [S_shear, LinearMap.coe_mk, AddHom.coe_mk, hbW_orth i', zero_div, zero_smul,
          sub_zero]
      rw [hsuc, map_add, map_smul, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, Module.Basis.repr_self, Module.Basis.repr_self]
      have hne : i'.succ ≠ 0 := Fin.succ_ne_zero i'
      simp [Finsupp.single_eq_of_ne hne]
  have hS_det : LinearMap.det S_shear = 1 := by
    rw [← LinearMap.det_toMatrix b S_shear, Matrix.det_of_isUpperTriangular hS_upper]
    simp [hS_diag]
  have hL_lower : (LinearMap.toMatrix b b L_tri).IsLowerTriangular := by
    intro i j hij
    rw [LinearMap.toMatrix_apply]
    have hij_nat : (i : ℕ) < (j : ℕ) := hij
    revert hij_nat
    refine Fin.cases (fun h_lt ↦ by rw [Fin.val_zero] at h_lt; omega) (fun j' h_lt ↦ ?_) j
    have hsuc : L_tri (b j'.succ) = b j'.succ := by
      rw [hbsucc j']
      simp only [L_tri, LinearMap.coe_mk, AddHom.coe_mk, hbW_orth j', zero_div, zero_smul,
        add_zero]
    rw [hsuc, Module.Basis.repr_self]
    have hne : i ≠ j'.succ := by intro h; subst h; omega
    exact Finsupp.single_eq_of_ne hne
  have hL_diag : ∀ i, LinearMap.toMatrix b b L_tri i i =
      if i = 0 then ⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ else 1 := by
    intro i
    rw [LinearMap.toMatrix_apply]
    refine Fin.cases ?_ (fun i' ↦ ?_) i
    · have h0 : L_tri (b 0) = B_inv y := by
        rw [hb0]
        simp only [L_tri, LinearMap.coe_mk, AddHom.coe_mk]
        have hdiv : ⟪B s, s⟫_ℝ / ⟪B s, s⟫_ℝ = 1 := div_self hBs_pos.ne'
        rw [hdiv, one_smul]
        abel
      rw [h0, hbrepr0]
      have hsym_inv : ⟪B s, B_inv y⟫_ℝ = ⟪s, y⟫_ℝ := by
        have h1 := hB_sym s (B_inv y)
        change ⟪B s, B_inv y⟫_ℝ = ⟪s, B (B_inv y)⟫_ℝ at h1
        rw [h1, hBB_inv y]
      rw [hsym_inv, real_inner_comm s y]
      simp
    · have hsuc : L_tri (b i'.succ) = b i'.succ := by
        rw [hbsucc i']
        simp only [L_tri, LinearMap.coe_mk, AddHom.coe_mk, hbW_orth i', zero_div, zero_smul,
          add_zero]
      rw [hsuc, Module.Basis.repr_self]
      simp [Fin.succ_ne_zero i']
  have hL_det : LinearMap.det L_tri = ⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ := by
    rw [← LinearMap.det_toMatrix b L_tri, Matrix.det_of_isLowerTriangular _ hL_lower]
    simp_rw [hL_diag, Fin.prod_univ_succ, Fin.succ_ne_zero]
    simp
  have hdet_Binv_B : LinearMap.det B_inv * LinearMap.det (B : H →ₗ[ℝ] H) = 1 := by
    rw [← LinearMap.det_comp]
    have hmul : B_inv.comp (B : H →ₗ[ℝ] H) = LinearMap.id := by
      ext v
      exact hB_invB v
    rw [hmul, LinearMap.det_id]
  have hdet_eq : LinearMap.det B_inv * LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H) =
      ⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ := by
    rw [← LinearMap.det_comp, ← hcomp_eq, LinearMap.det_comp, hL_det, hS_det, mul_one]
  calc LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H)
      = 1 * LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H) := (one_mul _).symm
    _ = (LinearMap.det (B : H →ₗ[ℝ] H) * LinearMap.det B_inv) *
          LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H) := by
        rw [mul_comm (LinearMap.det (B : H →ₗ[ℝ] H)), hdet_Binv_B]
    _ = LinearMap.det (B : H →ₗ[ℝ] H) *
          (LinearMap.det B_inv * LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H)) := by ring
    _ = LinearMap.det (B : H →ₗ[ℝ] H) * (⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ) := by rw [hdet_eq]

/-- For any symmetric positive definite operator `A : H →L[ℝ] H` on a finite-dimensional real
inner product space, `0 < det A` and `finrank ℝ H ≤ tr A - log (det A)`. -/
theorem trace_sub_log_det_ge_finrank {A : H →L[ℝ] H}
    (hA_sym : (A : H →ₗ[ℝ] H).IsSymmetric)
    (hA_pd : ∀ v : H, v ≠ 0 → 0 < ⟪A v, v⟫_ℝ) :
    0 < LinearMap.det (A : H →ₗ[ℝ] H) ∧
      (Module.finrank ℝ H : ℝ) ≤
        LinearMap.trace ℝ H (A : H →ₗ[ℝ] H) - Real.log (LinearMap.det (A : H →ₗ[ℝ] H)) := by
  let d := Module.finrank ℝ H
  let b : OrthonormalBasis (Fin d) ℝ H := LinearMap.IsSymmetric.eigenvectorBasis hA_sym rfl
  let lam : Fin d → ℝ := LinearMap.IsSymmetric.eigenvalues hA_sym rfl
  have heig (i : Fin d) : A (b i) = lam i • b i :=
    (LinearMap.IsSymmetric.hasEigenvector_eigenvectorBasis hA_sym rfl i).apply_eq_smul
  have hlam_pos (i : Fin d) : 0 < lam i := by
    have hb0 : b i ≠ 0 := by
      intro hz
      have hnorm : ‖b i‖ = 1 := b.orthonormal.1 i
      rw [hz, norm_zero] at hnorm
      norm_num at hnorm
    have h1 := hA_pd (b i) hb0
    rw [heig i, real_inner_smul_left, real_inner_self_eq_norm_sq, b.orthonormal.1 i,
      one_pow, mul_one] at h1
    exact h1
  have hmat : ∀ i j : Fin d,
      LinearMap.toMatrix b.toBasis b.toBasis (A : H →ₗ[ℝ] H) i j =
        if i = j then lam i else 0 := by
    intro i j
    rw [LinearMap.toMatrix_apply, ContinuousLinearMap.coe_coe,
      OrthonormalBasis.coe_toBasis, heig j,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply,
      real_inner_smul_right]
    by_cases hij : i = j
    · subst hij
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i, one_pow, mul_one]
      simp only [↓reduceIte]
    · rw [b.orthonormal.2 hij, mul_zero]
      simp only [hij, ↓reduceIte]
  have htr : LinearMap.trace ℝ H (A : H →ₗ[ℝ] H) = ∑ i : Fin d, lam i := by
    rw [LinearMap.trace_eq_matrix_trace ℝ b.toBasis]
    simp [Matrix.trace, hmat]
  have hdet : LinearMap.det (A : H →ₗ[ℝ] H) = ∏ i : Fin d, lam i := by
    rw [← LinearMap.det_toMatrix b.toBasis]
    have hdiag : LinearMap.toMatrix b.toBasis b.toBasis (A : H →ₗ[ℝ] H) = Matrix.diagonal lam := by
      ext i j
      rw [hmat i j, Matrix.diagonal_apply]
    rw [hdiag, Matrix.det_diagonal]
  have hdet_pos : 0 < LinearMap.det (A : H →ₗ[ℝ] H) := by
    rw [hdet]
    exact Finset.prod_pos fun i _ ↦ hlam_pos i
  have hlog : Real.log (LinearMap.det (A : H →ₗ[ℝ] H)) = ∑ i : Fin d, Real.log (lam i) := by
    rw [hdet, Real.log_prod fun i _ ↦ (hlam_pos i).ne']
  refine ⟨hdet_pos, ?_⟩
  rw [htr, hlog]
  have hsum : (d : ℝ) ≤ ∑ i : Fin d, (lam i - Real.log (lam i)) := by
    calc (d : ℝ) = ∑ _i : Fin d, (1 : ℝ) := by simp
      _ ≤ ∑ i : Fin d, (lam i - Real.log (lam i)) := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        have := Real.log_le_sub_one_of_pos (hlam_pos i)
        linarith
  simpa only [Finset.sum_sub_distrib] using hsum

/-- Elementary quadratic lower bound on `t ↦ t - 1 - log t` for `t > 0`:
if `t ≥ 4` then `t - 1 - log t ≥ 1`; if `0 < t ≤ 4` then `t - 1 - log t ≥ (1 / 32) * (t - 1)^2`. -/
theorem sub_one_sub_log_ge_sq {t : ℝ} (ht : 0 < t) :
    min 1 ((1 / 32 : ℝ) * (t - 1) ^ 2) ≤ t - 1 - Real.log t := by
  by_cases h4 : 4 ≤ t
  · refine (min_le_left _ _).trans ?_
    have hsqrt_pos : 0 < √t := Real.sqrt_pos.mpr ht
    have hlog : Real.log t ≤ 2 * (√t - 1) := by
      have h1 : Real.log (√t) ≤ √t - 1 := Real.log_le_sub_one_of_pos hsqrt_pos
      have h2 : Real.log t = 2 * Real.log (√t) := by
        conv_lhs => rw [← Real.sq_sqrt ht.le]
        rw [Real.log_pow]
        norm_num
      linarith
    have hsq : (√t - 1) ^ 2 = t - 1 - 2 * (√t - 1) := by
      nlinarith [Real.sq_sqrt ht.le]
    have hge2 : 2 ≤ √t := by
      have hsqrt4 := Real.sqrt_le_sqrt h4
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two] at hsqrt4
      exact hsqrt4
    have h1 : 1 ≤ (√t - 1) ^ 2 := by nlinarith
    linarith
  · push Not at h4
    refine (min_le_right _ _).trans ?_
    let ψ : ℝ → ℝ := fun s ↦ s - 1 - Real.log s - (1 / 32 : ℝ) * (s - 1) ^ 2
    have hψ_deriv : ∀ s ∈ Ioi (0 : ℝ),
        HasDerivAt ψ (1 - s⁻¹ - (1 / 16 : ℝ) * (s - 1)) s := by
      intro s hs
      have h1 : HasDerivAt (fun u : ℝ ↦ u - 1) 1 s := (hasDerivAt_id' s).sub_const 1
      have h2 : HasDerivAt Real.log s⁻¹ s := Real.hasDerivAt_log (ne_of_gt hs)
      have h3 : HasDerivAt (fun u : ℝ ↦ (1 / 32 : ℝ) * (u - 1) ^ 2)
          ((1 / 32 : ℝ) * (2 * (s - 1))) s := by
        have hp := ((hasDerivAt_id' s).sub_const 1).pow 2
        simpa using hp.const_mul (1 / 32 : ℝ)
      convert (h1.sub h2).sub h3 using 1
      ring
    have hψ1 : ψ 1 = 0 := by simp [ψ]
    rcases le_or_gt 1 t with ht1 | ht1
    · have hmono : MonotoneOn ψ (Icc 1 t) := by
        apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 1 t)
          (fun s hs ↦ (hψ_deriv s
            (lt_of_lt_of_le zero_lt_one hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hψ_deriv s
            (lt_of_lt_of_le zero_lt_one (interior_subset hs).1)).hasDerivWithinAt)
        intro s hs
        have hs' : s ∈ Icc 1 t := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one hs'.1
        have hs_le4 : s ≤ 4 := hs'.2.trans h4.le
        have hfac : (1 - s⁻¹ - (1 / 16 : ℝ) * (s - 1)) * s = (s - 1) * (16 - s) / 16 := by
          field_simp [hs_pos.ne']
        have hnn : 0 ≤ (1 - s⁻¹ - (1 / 16 : ℝ) * (s - 1)) * s := by
          rw [hfac]
          have : 0 ≤ s - 1 := sub_nonneg.mpr hs'.1
          have : 0 ≤ 16 - s := by linarith
          positivity
        exact nonneg_of_mul_nonneg_left hnn hs_pos
      have hψ_le := hmono (left_mem_Icc.mpr ht1) (right_mem_Icc.mpr ht1) ht1
      dsimp only [ψ] at hψ_le hψ1
      linarith
    · have hanti : AntitoneOn ψ (Icc t 1) := by
        apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc t 1)
          (fun s hs ↦ (hψ_deriv s (lt_of_lt_of_le ht hs.1)).continuousAt.continuousWithinAt)
          (fun s hs ↦ (hψ_deriv s (lt_of_lt_of_le ht (interior_subset hs).1)).hasDerivWithinAt)
        intro s hs
        have hs' : s ∈ Icc t 1 := interior_subset hs
        have hs_pos : 0 < s := lt_of_lt_of_le ht hs'.1
        have hfac : (1 - s⁻¹ - (1 / 16 : ℝ) * (s - 1)) * s = (s - 1) * (16 - s) / 16 := by
          field_simp [hs_pos.ne']
        have hnp : (1 - s⁻¹ - (1 / 16 : ℝ) * (s - 1)) * s ≤ 0 := by
          rw [hfac]
          have : s - 1 ≤ 0 := sub_nonpos.mpr hs'.2
          have : 0 ≤ 16 - s := by linarith [hs'.2]
          nlinarith
        exact nonpos_of_mul_nonpos_left hnp hs_pos
      have hψ_le := hanti (left_mem_Icc.mpr ht1.le) (right_mem_Icc.mpr ht1.le) ht1.le
      dsimp only [ψ] at hψ_le hψ1
      linarith

/-- Byrd–Nocedal potential `Ψ(B) = tr(B) - log det(B)` and its exact one-step update formula. -/
theorem bfgsPotential_step {B : H →L[ℝ] H}
    (hB_sym : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    {s y : H} (hys : 0 < ⟪y, s⟫_ℝ) :
    let B_next := bfgsUpdate B s y
    let Ψ := fun A : H →L[ℝ] H ↦
      LinearMap.trace ℝ H (A : H →ₗ[ℝ] H) - Real.log (LinearMap.det (A : H →ₗ[ℝ] H))
    let q := ⟪B s, s⟫_ℝ / ‖s‖ ^ 2
    let cos2 := ⟪B s, s⟫_ℝ ^ 2 / (‖B s‖ ^ 2 * ‖s‖ ^ 2)
    let m_k := ⟪y, s⟫_ℝ / ‖s‖ ^ 2
    let M_k := ‖y‖ ^ 2 / ⟪y, s⟫_ℝ
    0 < q ∧ 0 < cos2 ∧ cos2 ≤ 1 ∧ 0 < m_k ∧
      Ψ B_next - Ψ B =
        (M_k - 1 - Real.log m_k) + Real.log cos2 -
          (q / cos2 - 1 - Real.log (q / cos2)) := by
  intro B_next Ψ q cos2 m_k M_k
  have hs0 : s ≠ 0 := by rintro rfl; simp at hys
  have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr hs0
  have hBs_pos : 0 < ⟪B s, s⟫_ℝ := hB_pd s hs0
  have hBs_norm_pos : 0 < ‖B s‖ := by
    by_contra hle
    have h0 : B s = 0 := norm_eq_zero.mp (le_antisymm (not_lt.mp hle) (norm_nonneg _))
    rw [h0, inner_zero_left] at hBs_pos
    exact lt_irrefl _ hBs_pos
  have hq_pos : 0 < q := div_pos hBs_pos (sq_pos_of_pos hs_pos)
  have hcos2_pos : 0 < cos2 := by positivity
  have hcos2_le1 : cos2 ≤ 1 := by
    rw [div_le_one (by positivity)]
    have h1 := real_inner_le_norm (B s) s
    have h2 : 0 ≤ ⟪B s, s⟫_ℝ := hBs_pos.le
    calc ⟪B s, s⟫_ℝ ^ 2 ≤ (‖B s‖ * ‖s‖) ^ 2 := pow_le_pow_left₀ h2 h1 2
      _ = ‖B s‖ ^ 2 * ‖s‖ ^ 2 := by ring
  have hm_pos : 0 < m_k := div_pos hys (sq_pos_of_pos hs_pos)
  have hdetB_pos : 0 < LinearMap.det (B : H →ₗ[ℝ] H) :=
    (trace_sub_log_det_ge_finrank hB_sym hB_pd).1
  have htr := trace_bfgsUpdate B s y
  have hdet := det_bfgsUpdate hB_sym hB_pd hys
  have hratio_pos : 0 < ⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ := div_pos hys hBs_pos
  have hlog_det : Real.log (LinearMap.det (B_next : H →ₗ[ℝ] H)) -
      Real.log (LinearMap.det (B : H →ₗ[ℝ] H)) =
      Real.log m_k - Real.log q := by
    change Real.log (LinearMap.det (bfgsUpdate B s y : H →ₗ[ℝ] H)) -
      Real.log (LinearMap.det (B : H →ₗ[ℝ] H)) = _
    rw [hdet, Real.log_mul hdetB_pos.ne' hratio_pos.ne']
    have heq : ⟪y, s⟫_ℝ / ⟪B s, s⟫_ℝ = m_k / q := by
      dsimp only [m_k, q]
      field_simp [hs_pos.ne', hBs_pos.ne']
    rw [heq, Real.log_div hm_pos.ne' hq_pos.ne']
    ring
  have hq_div_cos2 : q / cos2 = ‖B s‖ ^ 2 / ⟪B s, s⟫_ℝ := by
    dsimp only [q, cos2]
    field_simp [hs_pos.ne', hBs_pos.ne', hBs_norm_pos.ne']
  have hlog_mul : Real.log cos2 + Real.log (q / cos2) = Real.log q := by
    rw [← Real.log_mul hcos2_pos.ne' (div_pos hq_pos hcos2_pos).ne']
    congr 1
    field_simp [hcos2_pos.ne']
  refine ⟨hq_pos, hcos2_pos, hcos2_le1, hm_pos, ?_⟩
  dsimp only [Ψ]
  have htr_sub : LinearMap.trace ℝ H (B_next : H →ₗ[ℝ] H) -
      LinearMap.trace ℝ H (B : H →ₗ[ℝ] H) = M_k - q / cos2 := by
    change LinearMap.trace ℝ H (bfgsUpdate B s y : H →ₗ[ℝ] H) -
      LinearMap.trace ℝ H (B : H →ₗ[ℝ] H) = _
    rw [htr, hq_div_cos2]
    dsimp only [M_k]
    ring
  linarith [htr_sub, hlog_det, hlog_mul]

open Classical in
/-- Constructive BFGS search direction `d` solving `B d = -g x` when `B` is invertible. -/
noncomputable def bfgsDir (B : H →L[ℝ] H) (gx : H) : H :=
  if h : ∃ d : H, B d = -gx then Classical.choose h else 0

open Classical in
/-- Constructive unit-step-first Wolfe BFGS step size at `(x, B)`. -/
noncomputable def bfgsStepEta (f : H → ℝ) (g : H → H) (c₁ c₂ lb : ℝ) (x : H) (B : H →L[ℝ] H) : ℝ :=
  if g x = 0 then 1 else wolfeStepSize f g c₁ c₂ lb x (bfgsDir B (g x))

open Classical in
/-- One step of the BFGS state `(x, B)`. -/
noncomputable def bfgsStepState (f : H → ℝ) (g : H → H) (c₁ c₂ lb : ℝ)
    (st : H × (H →L[ℝ] H)) : H × (H →L[ℝ] H) :=
  let x := st.1
  let B := st.2
  let d := bfgsDir B (g x)
  let η := bfgsStepEta f g c₁ c₂ lb x B
  let s := η • d
  let x' := x + s
  let y := g x' - g x
  let B' := if s = 0 then B else bfgsUpdate B s y
  (x', B')

/-- Constructive BFGS trajectory `(x n, B n)` from `(x₀, B₀)`. -/
noncomputable def bfgsTrajectory (f : H → ℝ) (g : H → H) (c₁ c₂ lb : ℝ)
    (x₀ : H) (B₀ : H →L[ℝ] H) (n : ℕ) : H × (H →L[ℝ] H) :=
  Nat.rec (x₀, B₀) (fun _ st ↦ bfgsStepState f g c₁ c₂ lb st) n

lemma bfgsDir_spec {B : H →L[ℝ] H}
    (hB_sym : (B : H →ₗ[ℝ] H).IsSymmetric)
    (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ) (gx : H) :
    B (bfgsDir B gx) = -gx := by
  obtain ⟨_, B_eqv, _, _, _, hB_eq⟩ := exists_symPosDefSqrt hB_sym hB_pd
  have hex : ∃ d : H, B d = -gx := ⟨B_eqv.symm (-gx), by
    rw [← hB_eq]; exact B_eqv.apply_symm_apply (-gx)⟩
  unfold bfgsDir
  simp only [hex, ↓reduceDIte]
  exact Classical.choose_spec hex

open Classical in
lemma bfgsStepState_of_grad_zero {f : H → ℝ} {g : H → H} {c₁ c₂ lb : ℝ}
    {x : H} {B : H →L[ℝ] H} (hB_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B v, v⟫_ℝ)
    (hB_sym : (B : H →ₗ[ℝ] H).IsSymmetric) (hgx : g x = 0) :
    bfgsStepState f g c₁ c₂ lb (x, B) = (x, B) := by
  have hd_spec : B (bfgsDir B (g x)) = 0 := by
    rw [bfgsDir_spec hB_sym hB_pd (g x), hgx, neg_zero]
  have hd0 : bfgsDir B (g x) = 0 := by
    by_contra hne
    have hpos := hB_pd _ hne
    rw [hd_spec, inner_zero_left] at hpos
    exact lt_irrefl _ hpos
  unfold bfgsStepState
  have hs0 : bfgsStepEta f g c₁ c₂ lb x B • bfgsDir B (g x) = 0 := by rw [hd0, smul_zero]
  dsimp only
  simp only [hs0, add_zero, ↓reduceIte]

open Classical in
lemma bfgsTrajectory_spd_and_wolfe
    {f : H → ℝ} {g : H → H} {c₁ c₂ lb : ℝ} {x₀ : H} {B₀ : H →L[ℝ] H} {μ L : ℝ}
    (hμ : 0 < μ) (hL : μ ≤ L) (hc₁ : 0 < c₁) (hc₁₂ : c₁ < c₂) (hc₂ : c₂ < 1)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g) (hlb : ∀ z, lb ≤ f z)
    (hB₀_sym : (B₀ : H →ₗ[ℝ] H).IsSymmetric)
    (hB₀_pd : ∀ v : H, v ≠ 0 → 0 < ⟪B₀ v, v⟫_ℝ)
    (n : ℕ) :
    ((bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2 : H →ₗ[ℝ] H).IsSymmetric ∧
    (∀ v : H, v ≠ 0 → 0 < ⟪(bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2 v, v⟫_ℝ) ∧
    (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2
      (bfgsDir (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2
        (g (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).1)) =
      -g (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).1 ∧
    0 < bfgsStepEta f g c₁ c₂ lb (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).1
      (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2 ∧
    (g (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).1 ≠ 0 →
      let x := fun k ↦ (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).1
      let B := fun k ↦ (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).2
      let η := bfgsStepEta f g c₁ c₂ lb (x n) (B n)
      let d := bfgsDir (B n) (g (x n))
      let s := η • d
      s ≠ 0 ∧
      μ * ‖s‖ ^ 2 ≤ ⟪g (x (n + 1)) - g (x n), s⟫_ℝ ∧
      ‖g (x (n + 1)) - g (x n)‖ ≤ L * ‖s‖ ∧
      f (x (n + 1)) ≤ f (x n) + c₁ * η * ⟪g (x n), d⟫_ℝ ∧
      c₂ * ⟪g (x n), d⟫_ℝ ≤ ⟪g (x (n + 1)), d⟫_ℝ) := by
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
  have hspd : ∀ k : ℕ, ((bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).2 : H →ₗ[ℝ] H).IsSymmetric ∧
      (∀ v : H, v ≠ 0 → 0 < ⟪(bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).2 v, v⟫_ℝ) := by
    intro k
    induction k with
    | zero => exact ⟨hB₀_sym, hB₀_pd⟩
    | succ k ih =>
      rcases ih with ⟨hk_sym, hk_pd⟩
      let xk := (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).1
      let Bk := (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ k).2
      let sk := bfgsStepEta f g c₁ c₂ lb xk Bk • bfgsDir Bk (g xk)
      by_cases hs0 : sk = 0
      · have hs0' : bfgsStepEta f g c₁ c₂ lb xk Bk • bfgsDir Bk (g xk) = 0 := hs0
        have hB_eq : (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ (k + 1)).2 = Bk := by
          change (bfgsStepState f g c₁ c₂ lb (xk, Bk)).2 = Bk
          unfold bfgsStepState
          dsimp only
          simp only [hs0', ↓reduceIte]
        rw [hB_eq]
        exact ⟨hk_sym, hk_pd⟩
      · have hs0' : bfgsStepEta f g c₁ c₂ lb xk Bk • bfgsDir Bk (g xk) ≠ 0 := hs0
        have hB_eq : (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ (k + 1)).2 =
            bfgsUpdate Bk sk (g (xk + sk) - g xk) := by
          change (bfgsStepState f g c₁ c₂ lb (xk, Bk)).2 = _
          unfold bfgsStepState
          dsimp only
          simp only [hs0', ↓reduceIte]
          rfl
        rw [hB_eq]
        have hys : 0 < ⟪g (xk + sk) - g xk, sk⟫_ℝ := by
          have h1 := hmono (xk + sk) xk
          rw [add_sub_cancel_left] at h1
          have hsn : 0 < ‖sk‖ := norm_pos_iff.mpr hs0
          exact lt_of_lt_of_le (by positivity) h1
        exact ⟨fun u v ↦ bfgsUpdate_symm hk_sym _ _ u v, bfgsUpdate_posdef hk_sym hk_pd hys⟩
  rcases hspd n with ⟨hn_sym, hn_pd⟩
  let xn := (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).1
  let Bn := (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ n).2
  let dn := bfgsDir Bn (g xn)
  let ηn := bfgsStepEta f g c₁ c₂ lb xn Bn
  let sn := ηn • dn
  have hd_eq : Bn dn = -g xn := bfgsDir_spec hn_sym hn_pd (g xn)
  by_cases hgn : g xn = 0
  · have hη1 : ηn = 1 := by
      dsimp only [ηn]
      unfold bfgsStepEta
      simp only [hgn, ↓reduceIte]
    refine ⟨hn_sym, hn_pd, hd_eq, ?_, fun hne ↦ absurd hgn hne⟩
    change 0 < ηn
    rw [hη1]
    exact zero_lt_one
  · have hd0 : dn ≠ 0 := by
      intro hz
      rw [hz, map_zero] at hd_eq
      exact hgn (neg_eq_zero.mp hd_eq.symm)
    have hdesc : ⟪g xn, dn⟫_ℝ < 0 := by
      have h1 : -⟪g xn, dn⟫_ℝ = ⟪Bn dn, dn⟫_ℝ := by rw [hd_eq, inner_neg_left]
      have h2 := hn_pd dn hd0
      linarith
    have hw := wolfeStepSize_spec hc₁ hc₁₂ hc₂ hf hlb hdesc
    have hη_eq : ηn = wolfeStepSize f g c₁ c₂ lb xn dn := by
      dsimp only [ηn, dn]
      unfold bfgsStepEta
      simp only [hgn, ↓reduceIte]
    rw [← hη_eq] at hw
    rcases hw with ⟨hη_pos, harm, hcurv⟩
    have hs0 : sn ≠ 0 := smul_ne_zero hη_pos.ne' hd0
    have hx_next : (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ (n + 1)).1 = xn + sn := rfl
    have hsec := secant_pair_bounds hL_pos.le hmono hLip (x := xn)
      (x' := (bfgsTrajectory f g c₁ c₂ lb x₀ B₀ (n + 1)).1)
      (by rw [hx_next, add_sub_cancel_left]; exact hs0)
    rw [hx_next, add_sub_cancel_left] at hsec
    refine ⟨hn_sym, hn_pd, hd_eq, hη_pos, fun _ ↦ ?_⟩
    dsimp only
    exact ⟨hs0, hsec.2.1, hsec.2.2.2, by simpa only [hx_next] using harm,
      by simpa only [hx_next] using hcurv⟩

end BFGSPotential

end OptimizationDynamics
