/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Dynamics.OptimalTransport.MultidimContinuity
import OptimizationDynamics.Dynamics.OptimalTransport.MultidimFokkerPlanck

/-!
# Multidimensional Nonlinear Viscous HJB via the Cole–Hopf Transformation (`20.11`)

Complements `OptimizationDynamics.Game.MeanField.CoupledHJBFokkerPlanck` by proving the
multidimensional nonlinear Cole–Hopf transformation (`[evans2010]`, Section 4.4.1):

1. **`cole_hopf_nonlinear_viscous_hjb`**: On arbitrary `E := EuclideanSpace ℝ (Fin d)`, for any
   diffusivity `ν > 0`, quadratic Hamiltonian weight `α > 0`, and forcing `F : ℝ → E → ℝ`, any
   positive `C²_x, C¹_t` solution `w(t, x) > 0` of the backward linear parabolic equation
   `∂_t w = -ν Δ w + (α / (2 ν)) F w` maps under `u(t, x) = -(2 ν / α) log w(t, x)` to a `C²`
   solution of the nonlinear viscous Hamilton–Jacobi–Bellman PDE
   `∂_t u = (α / 2) ‖∇ u‖² - ν Δ u - F`.
2. **`cole_hopf_heat_kernel_existence`**: Constructive global existence of smooth nonlinear viscous
   HJB solutions `u(t, x)` with `F = 0` for arbitrary `d : ℕ`, `ν > 0`, `α > 0`, `T ≥ 0`, and ANY
   bounded `C²` non-quadratic terminal cost `g : BoundedC2Test E`, using Gaussian heat-kernel
   smoothing of `exp(-(α / (2 ν)) g)` and `hasDerivAt_integral_gaussianKernelFlow` +
   `multidim_gaussian_stein_identity`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Gradient Laplacian

namespace OptimizationDynamics.MultidimColeHopf

section ColeHopfReduction

/-- **Multidimensional nonlinear viscous HJB Cole–Hopf transformation (`20.11`, `[evans2010]`).**
In arbitrary dimension `d : ℕ`, for any `ν > 0`, `α > 0`, forcing `F : ℝ → E → ℝ`, and time
interval `I`, if `w : ℝ → E → ℝ` is everywhere strictly positive, `C²` in space, and satisfies the
linear backward parabolic PDE `∂_t w = -ν Δ w + (α / (2 ν)) F w`, then the Cole–Hopf transform
`u t x := -(2 * ν / α) * Real.log (w t x)` is `C²` in space, satisfies exact gradient and
Laplacian identities (canceling the quadratic nonlinearity `(α / 2) ‖∇ u‖²`), and solves the
nonlinear viscous HJB equation
`∂_t u = (α / 2) ‖∇ u‖² - ν Δ u - F`.

This differs from `[evans2010]` Section 4.4.1 by working in the backward time-evolution sign
convention of `IsCoupledHJBFokkerPlanck` on `EuclideanSpace ℝ (Fin d)` for general `ν, α > 0`
and inhomogeneous forcing `F`. -/
@[main_result, cite evans2010 "Section 4.4.1 (Cole–Hopf transformation)"
    (relation := adapted)]
theorem cole_hopf_nonlinear_viscous_hjb {d : ℕ} {ν α : ℝ} (hν : 0 < ν) (hα : 0 < α)
    (F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) (I : Set ℝ)
    (w : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (hw_pos : ∀ t x, 0 < w t x)
    (hw_c2 : ∀ t, ContDiff ℝ 2 (w t))
    (hw_pde : ∀ t ∈ I, ∀ x : EuclideanSpace ℝ (Fin d),
      HasDerivAt (fun s ↦ w s x) (-ν * Δ (w t) x + (α / (2 * ν)) * F t x * w t x) t) :
    let u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ -(2 * ν / α) * Real.log (w t x)
    (∀ t, ContDiff ℝ 2 (u t)) ∧
      (∀ t x, gradient (u t) x = (-(2 * ν / α) / w t x) • gradient (w t) x) ∧
      (∀ t x, Δ (u t) x = (-(2 * ν / α) / w t x) * Δ (w t) x +
        (2 * ν / α) / w t x ^ 2 * ‖gradient (w t) x‖ ^ 2) ∧
      (∀ t ∈ I, ∀ x, HasDerivAt (fun s ↦ u s x)
        ((α / 2) * ‖gradient (u t) x‖ ^ 2 - ν * Δ (u t) x - F t x) t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let c : ℝ := -(2 * ν / α)
  let u : ℝ → E → ℝ := fun t x ↦ c * Real.log (w t x)
  have hu_c2 : ∀ t, ContDiff ℝ 2 (u t) := fun t ↦
    contDiff_const.mul ((hw_c2 t).log (fun x ↦ (hw_pos t x).ne'))
  have hu_grad : ∀ t (x : E), gradient (u t) x = (c / w t x) • gradient (w t) x := by
    intro t x
    have hfd_w : HasFDerivAt (w t) (fderiv ℝ (w t) x) x :=
      ((hw_c2 t).differentiable (by decide) x).hasFDerivAt
    have hfd_log : HasFDerivAt (fun z : E ↦ Real.log (w t z))
        ((w t x)⁻¹ • fderiv ℝ (w t) x) x :=
      (Real.hasDerivAt_log (hw_pos t x).ne').comp_hasFDerivAt x hfd_w
    have hfd_u : HasFDerivAt (u t) ((c / w t x) • fderiv ℝ (w t) x) x := by
      have hm := hfd_log.const_mul c
      convert hm using 1
      rw [smul_smul, div_eq_mul_inv]
    rw [gradient, hfd_u.fderiv, map_smul, gradient]
  have hu_lap : ∀ t (x : E), Δ (u t) x = (c / w t x) * Δ (w t) x +
      (2 * ν / α) / w t x ^ 2 * ‖gradient (w t) x‖ ^ 2 := by
    intro t x
    have hfd_all : fderiv ℝ (u t) = fun z : E ↦ (c * (w t z)⁻¹) • fderiv ℝ (w t) z := by
      funext z
      have hfd_w : HasFDerivAt (w t) (fderiv ℝ (w t) z) z :=
        ((hw_c2 t).differentiable (by decide) z).hasFDerivAt
      have hfd_u : HasFDerivAt (u t) ((c * (w t z)⁻¹) • fderiv ℝ (w t) z) z := by
        have hm := ((Real.hasDerivAt_log (hw_pos t z).ne').comp_hasFDerivAt z hfd_w).const_mul c
        convert hm using 1
        · funext y; rfl
        · rw [smul_smul]
      exact hfd_u.fderiv
    have hfd_w : HasFDerivAt (w t) (fderiv ℝ (w t) x) x :=
      ((hw_c2 t).differentiable (by decide) x).hasFDerivAt
    have hfd_inv : HasFDerivAt (fun z : E ↦ c * (w t z)⁻¹)
        ((-c / w t x ^ 2) • fderiv ℝ (w t) x) x := by
      have hi := ((hasDerivAt_inv (hw_pos t x).ne').comp_hasFDerivAt x hfd_w).const_mul c
      convert hi using 1
      · funext y; rfl
      · rw [smul_smul]
        congr 1
        ring
    have hfd_op : HasFDerivAt (fderiv ℝ (w t)) (fderiv ℝ (fderiv ℝ (w t)) x) x :=
      (((hw_c2 t).fderiv_right (m := 1) (by decide)).differentiable (by decide) x).hasFDerivAt
    have hfd_uu : HasFDerivAt (fderiv ℝ (u t))
        ((c * (w t x)⁻¹) • fderiv ℝ (fderiv ℝ (w t)) x +
          ((-c / w t x ^ 2) • fderiv ℝ (w t) x).smulRight (fderiv ℝ (w t) x)) x := by
      rw [hfd_all]
      exact hfd_inv.smul hfd_op
    rw [laplacian_eq_sum_fderiv_two, hfd_uu.fderiv]
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have h_split : ∑ i : Fin d,
        (((c * (w t x)⁻¹) • fderiv ℝ (fderiv ℝ (w t)) x +
          ((-c / w t x ^ 2) • fderiv ℝ (w t) x).smulRight (fderiv ℝ (w t) x)) (e i)) (e i) =
        (c * (w t x)⁻¹) * ∑ i : Fin d, (fderiv ℝ (fderiv ℝ (w t)) x (e i)) (e i) +
          (-c / w t x ^ 2) *
            ∑ i : Fin d, (fderiv ℝ (w t) x (e i)) * (fderiv ℝ (w t) x (e i)) := by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
        Finset.sum_add_distrib, ← Finset.mul_sum]
      refine congrArg₂ (· + ·) rfl ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      ring
    have h_parseval : ∑ i : Fin d, (fderiv ℝ (w t) x (e i)) * (fderiv ℝ (w t) x (e i)) =
        ‖gradient (w t) x‖ ^ 2 := by
      simp_rw [← inner_gradient_eq_fderiv]
      rw [← real_inner_self_eq_norm_sq]
      simpa only [real_inner_comm] using
        e.sum_inner_mul_inner (gradient (w t) x) (gradient (w t) x)
    have h_lap_w : ∑ i : Fin d, (fderiv ℝ (fderiv ℝ (w t)) x (e i)) (e i) = Δ (w t) x :=
      (laplacian_eq_sum_fderiv_two (w t) x).symm
    rw [h_split, h_parseval, h_lap_w]
    dsimp only [c]
    ring
  refine ⟨hu_c2, hu_grad, hu_lap, fun t ht x ↦ ?_⟩
  have hd_u : HasDerivAt (fun s ↦ u s x)
      (c * ((-ν * Δ (w t) x + (α / (2 * ν)) * F t x * w t x) / w t x)) t := by
    have hd_log := (Real.hasDerivAt_log (hw_pos t x).ne').comp t (hw_pde t ht x)
    convert hd_log.const_mul c using 1
    · funext s; rfl
    · ring
  convert hd_u using 1
  rw [hu_grad t x, hu_lap t x, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have hwne : w t x ≠ 0 := (hw_pos t x).ne'
  dsimp only [c]
  field_simp [hwne, hν.ne', hα.ne']
  ring

end ColeHopfReduction

section ConstructiveHeatKernelColeHopf

private lemma exp_boundedC2Test {d : ℕ} (κ : ℝ) (g : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    ∃ φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)),
      (∀ x, φ x = Real.exp (κ * g x)) ∧
      (∀ x, Real.exp (-|κ| * g.bound₀) ≤ φ x) ∧
      (∀ x, φ x ≤ Real.exp (|κ| * g.bound₀)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let M₀ : ℝ := Real.exp (|κ| * g.bound₀)
  let M₁ : ℝ := |κ| * M₀ * g.bound₁
  let M₂ : ℝ := κ ^ 2 * M₀ * g.bound₁ ^ 2 + |κ| * M₀ * g.bound₂
  let φfun : E → ℝ := fun x ↦ Real.exp (κ * g x)
  have hφ_c2 : ContDiff ℝ 2 φfun := (contDiff_const.mul g.contDiff).exp
  have hφ_pos : ∀ x, 0 < φfun x := fun x ↦ Real.exp_pos _
  have hφ_lb : ∀ x, Real.exp (-|κ| * g.bound₀) ≤ φfun x := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |κ * g x| ≤ |κ| * g.bound₀ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (g.le_bound₀ x) (abs_nonneg _)
    linarith [(abs_le.mp h1).1]
  have hφ_ub : ∀ x, φfun x ≤ M₀ := fun x ↦ by
    refine Real.exp_le_exp.mpr ?_
    have h1 : |κ * g x| ≤ |κ| * g.bound₀ := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (g.le_bound₀ x) (abs_nonneg _)
    linarith [(abs_le.mp h1).2]
  have hfd1_eq : fderiv ℝ φfun = fun x : E ↦ (κ * φfun x) • fderiv ℝ (g : E → ℝ) x := by
    funext x
    have hg1 : HasFDerivAt (fun z ↦ κ * g z) (κ • fderiv ℝ (g : E → ℝ) x) x :=
      (g.differentiable x).hasFDerivAt.const_mul κ
    have h1 := (Real.hasDerivAt_exp (κ * g x)).comp_hasFDerivAt x hg1
    change fderiv ℝ (Real.exp ∘ fun z ↦ κ * g z) x = _
    rw [h1.fderiv, smul_smul, mul_comm]
  have hfd1_bd : ∀ x, ‖fderiv ℝ φfun x‖ ≤ M₁ := fun x ↦ by
    rw [hfd1_eq, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
    calc |κ| * φfun x * ‖fderiv ℝ (g : E → ℝ) x‖
        ≤ |κ| * M₀ * g.bound₁ :=
          mul_le_mul (mul_le_mul_of_nonneg_left (hφ_ub x) (abs_nonneg _))
            (g.le_bound₁ x) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
      _ = M₁ := rfl
  have hfd2_eq : ∀ x : E, fderiv ℝ (fderiv ℝ φfun) x =
      ((κ * φfun x) • fderiv ℝ (fderiv ℝ (g : E → ℝ)) x +
        ((κ ^ 2 * φfun x) • fderiv ℝ (g : E → ℝ) x).smulRight (fderiv ℝ (g : E → ℝ) x)) := by
    intro x
    rw [hfd1_eq]
    have hg1 : HasFDerivAt (fun z ↦ κ * g z) (κ • fderiv ℝ (g : E → ℝ) x) x :=
      (g.differentiable x).hasFDerivAt.const_mul κ
    have h_sc : HasFDerivAt (fun z : E ↦ κ * φfun z)
        ((κ ^ 2 * φfun x) • fderiv ℝ (g : E → ℝ) x) x := by
      have h1 := ((Real.hasDerivAt_exp (κ * g x)).comp_hasFDerivAt x hg1).const_mul κ
      convert h1 using 1
      · funext y; rfl
      · dsimp only [φfun]
        rw [smul_smul, smul_smul]
        congr 1
        ring
    have h_op : HasFDerivAt (fderiv ℝ (g : E → ℝ)) (fderiv ℝ (fderiv ℝ (g : E → ℝ)) x) x :=
      (g.differentiable_fderiv x).hasFDerivAt
    exact (h_sc.smul h_op).fderiv
  have hfd2_bd : ∀ x, ‖fderiv ℝ (fderiv ℝ φfun) x‖ ≤ M₂ := fun x ↦ by
    rw [hfd2_eq x, add_comm]
    have h1 : ‖(((κ ^ 2 * φfun x) • fderiv ℝ (g : E → ℝ) x).smulRight
        (fderiv ℝ (g : E → ℝ) x))‖ ≤ κ ^ 2 * M₀ * g.bound₁ ^ 2 := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (sq_nonneg _), abs_of_pos (hφ_pos x)]
      calc (κ ^ 2 * φfun x * ‖fderiv ℝ (g : E → ℝ) x‖) * ‖fderiv ℝ (g : E → ℝ) x‖
          ≤ (κ ^ 2 * M₀ * g.bound₁) * g.bound₁ :=
            mul_le_mul
              (mul_le_mul (mul_le_mul_of_nonneg_left (hφ_ub x) (sq_nonneg _))
                (g.le_bound₁ x) (norm_nonneg _) (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le))
              (g.le_bound₁ x) (norm_nonneg _)
              (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) g.nonneg₁)
        _ = κ ^ 2 * M₀ * g.bound₁ ^ 2 := by ring
    have h2 : ‖(κ * φfun x) • fderiv ℝ (fderiv ℝ (g : E → ℝ)) x‖ ≤ |κ| * M₀ * g.bound₂ := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (hφ_pos x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hφ_ub x) (abs_nonneg _))
        (g.le_bound₂ x) (norm_nonneg _) (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le)
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  refine ⟨⟨φfun, hφ_c2, M₀, M₁, M₂, (Real.exp_pos _).le,
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) g.nonneg₁,
    add_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (Real.exp_pos _).le) (sq_nonneg _))
      (mul_nonneg (mul_nonneg (abs_nonneg _) (Real.exp_pos _).le) g.nonneg₂),
    fun x ↦ by rw [abs_of_pos (hφ_pos x)]; exact hφ_ub x, hfd1_bd, hfd2_bd⟩,
    fun _ ↦ rfl, hφ_lb, hφ_ub⟩

/-- **Global constructive Cole–Hopf solution for arbitrary bounded `C²` terminal costs
(`20.11`, `[evans2010]`).**
In any dimension `d : ℕ`, for any `ν > 0`, `α > 0`, horizon `T ≥ 0`, and ANY smooth bounded
(possibly non-convex, non-quadratic) terminal cost `g : BoundedC2Test (EuclideanSpace ℝ (Fin d))`,
the heat-kernel Cole–Hopf formula
`u(t, x) := -(2 * ν / α) * Real.log (∫ z, exp(-(α / (2 * ν)) * g(x + √(2 * ν * (T - t)) • z))`
`dγ_d(z))`
defines a globally smooth `C²_x` solution on `[0, T]` satisfying:
1. `ContDiff ℝ 2 (u t)` for all `t`,
2. the nonlinear viscous HJB PDE `∂_t u = (α / 2) ‖∇ u‖² - ν Δ u` on `(0, T)`, and
3. the exact terminal condition `u T x = g x`.

This differs from `[evans2010]` Section 4.4.1 by proving global smooth existence in arbitrary
dimension for any bounded `C²` non-quadratic terminal cost using heat-kernel smoothing and
Gaussian Stein integration by parts. -/
@[main_result, cite evans2010 "Section 4.4.1 (Global Cole–Hopf solution)" (relation := adapted)]
theorem cole_hopf_heat_kernel_existence {d : ℕ} {ν α T : ℝ}
    (hν : 0 < ν) (hα : 0 < α) (_hT : 0 ≤ T)
    (g : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    ∃ u : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      (∀ t, ContDiff ℝ 2 (u t)) ∧
      (∀ x, u T x = g x) ∧
      (∀ t ∈ Ioo 0 T, ∀ x : EuclideanSpace ℝ (Fin d),
        HasDerivAt (fun s ↦ u s x) ((α / 2) * ‖gradient (u t) x‖ ^ 2 - ν * Δ (u t) x) t) := by
  let E := EuclideanSpace ℝ (Fin d)
  let κ : ℝ := -(α / (2 * ν))
  obtain ⟨φ, hφ_eq, hφ_lb, _⟩ := exp_boundedC2Test κ g
  let σ : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (2 * ν * (T - t)))
  let w : ℝ → E → ℝ := fun t x ↦ ∫ z : E, φ (x + σ t • z) ∂stdGaussian E
  let u : ℝ → E → ℝ := fun t x ↦ -(2 * ν / α) * Real.log (w t x)
  have hw_pos : ∀ t x, 0 < w t x := fun t x ↦ by
    have h_int : Integrable (fun z : E ↦ φ (x + σ t • z)) (stdGaussian E) :=
      (integrable_const φ.bound₀).mono'
        (φ.continuous.comp
          (continuous_const.add (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)
    have h_lb_le : Real.exp (-|κ| * g.bound₀) ≤ w t x := by
      have hc : (∫ _ : E, Real.exp (-|κ| * g.bound₀) ∂stdGaussian E) =
          Real.exp (-|κ| * g.bound₀) := by simp
      rw [← hc]
      exact integral_mono (integrable_const _) h_int (fun z ↦ hφ_lb _)
    exact lt_of_lt_of_le (Real.exp_pos _) h_lb_le
  have hw_fderiv : ∀ t x,
      HasFDerivAt (w t) (∫ z : E, fderiv ℝ (φ : E → ℝ) (x + σ t • z) ∂stdGaussian E) x := by
    intro t x
    have h_int : ∀ x', Integrable (fun z : E ↦ φ (x' + σ t • z)) (stdGaussian E) := fun x' ↦
      (integrable_const φ.bound₀).mono'
        (φ.continuous.comp
          (continuous_const.add (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)
    have h_fderiv_int : Integrable (fun z : E ↦ fderiv ℝ (φ : E → ℝ) (x + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₁).mono'
        (φ.continuous_fderiv.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₁ _)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' z ↦ φ (x' + σ t • z))
      (F' := fun x' z ↦ fderiv ℝ (φ : E → ℝ) (x' + σ t • z))
      Filter.univ_mem
      (Eventually.of_forall fun x' ↦ (h_int x').aestronglyMeasurable) (h_int x)
      h_fderiv_int.aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ φ.le_bound₁ _) (integrable_const φ.bound₁)
      (ae_of_all _ fun z y _ ↦ by
        convert (φ.differentiable (y + σ t • z)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).add_const (σ t • z)) using 1
        · funext x'; rfl
        · rw [ContinuousLinearMap.comp_id])
  have hw_fderiv2 : ∀ t x,
      HasFDerivAt (fderiv ℝ (w t))
        (∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z) ∂stdGaussian E) x := by
    intro t x
    have h_eq : fderiv ℝ (w t) =
        fun x' : E ↦ ∫ z : E, fderiv ℝ (φ : E → ℝ) (x' + σ t • z) ∂stdGaussian E :=
      funext fun x' ↦ (hw_fderiv t x').fderiv
    rw [h_eq]
    have h_int : ∀ x', Integrable (fun z : E ↦ fderiv ℝ (φ : E → ℝ) (x' + σ t • z))
        (stdGaussian E) := fun x' ↦
      (integrable_const φ.bound₁).mono'
        (φ.continuous_fderiv.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₁ _)
    have h_fderiv2_int : Integrable (fun z : E ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₂).mono'
        (φ.continuous_fderiv_two.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₂ _)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun x' z ↦ fderiv ℝ (φ : E → ℝ) (x' + σ t • z))
      (F' := fun x' z ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x' + σ t • z))
      Filter.univ_mem
      (Eventually.of_forall fun x' ↦ (h_int x').aestronglyMeasurable) (h_int x)
      h_fderiv2_int.aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ φ.le_bound₂ _) (integrable_const φ.bound₂)
      (ae_of_all _ fun z y _ ↦ by
        convert (φ.differentiable_fderiv (y + σ t • z)).hasFDerivAt.comp y
          ((hasFDerivAt_id y).add_const (σ t • z)) using 1
        · funext x'; rfl
        · rw [ContinuousLinearMap.comp_id])
  have hw_c2 : ∀ t, ContDiff ℝ 2 (w t) := fun t ↦ by
    refine (contDiff_succ_iff_fderiv (n := (1 : ℕ))).mpr ⟨fun x ↦ ⟨_, hw_fderiv t x⟩, ?_, ?_⟩
    · simp
    refine (contDiff_succ_iff_fderiv (n := (0 : ℕ))).mpr
      ⟨fun x ↦ ⟨_, hw_fderiv2 t x⟩, by simp, contDiff_zero.mpr ?_⟩
    rw [continuous_iff_continuousAt]
    intro x₀
    have h_eq : fderiv ℝ (fderiv ℝ (w t)) =
        fun x' : E ↦ ∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x' + σ t • z) ∂stdGaussian E :=
      funext fun x' ↦ (hw_fderiv2 t x').fderiv
    rw [h_eq, ContinuousAt]
    refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ φ.bound₂)
      (Filter.Eventually.of_forall fun x' ↦ (φ.continuous_fderiv_two.comp (continuous_const.add
        (continuous_id.const_smul (σ t)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun x' ↦ ae_of_all _ fun z ↦ φ.le_bound₂ _)
      (integrable_const _) (ae_of_all _ fun z ↦ ?_)
    exact (φ.continuous_fderiv_two.comp (continuous_id.add continuous_const)).continuousAt
  have hw_lap : ∀ t x, Δ (w t) x = ∫ z : E, Δ (φ : E → ℝ) (x + σ t • z) ∂stdGaussian E := by
    intro t x
    rw [laplacian_eq_sum_fderiv_two, (hw_fderiv2 t x).fderiv]
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have h_int_f2 : Integrable (fun z : E ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₂).mono'
        (φ.continuous_fderiv_two.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₂ _)
    have h_apply1 : ∀ i : Fin d,
        (∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z) ∂stdGaussian E) (e i) =
          ∫ z : E, (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z)) (e i) ∂stdGaussian E :=
      fun i ↦ ContinuousLinearMap.integral_apply h_int_f2 (e i)
    have h_apply2 : ∀ i : Fin d,
        (∫ z : E, (fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z)) (e i) ∂stdGaussian E) (e i) =
          ∫ z : E, ((fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z)) (e i)) (e i)
            ∂stdGaussian E := fun i ↦ by
      refine ContinuousLinearMap.integral_apply ?_ (e i)
      exact (ContinuousLinearMap.apply ℝ _ (e i)).integrable_comp h_int_f2
    have h_sum_rw :
        ∑ i : Fin d, ((∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z) ∂stdGaussian E) (e i))
            (e i) =
          ∑ i : Fin d, ∫ z : E, ((fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z)) (e i)) (e i)
            ∂stdGaussian E :=
      Finset.sum_congr rfl fun i _ ↦ (h_apply1 i).symm ▸ (h_apply2 i)
    rw [h_sum_rw]
    have h_int_diag : ∀ i : Fin d, Integrable
        (fun z : E ↦ ((fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (x + σ t • z)) (e i)) (e i))
        (stdGaussian E) := fun i ↦
      (ContinuousLinearMap.apply ℝ ℝ (e i)).integrable_comp
        ((ContinuousLinearMap.apply ℝ _ (e i)).integrable_comp h_int_f2)
    rw [← integral_finsetSum _ fun i _ ↦ h_int_diag i]
    refine integral_congr_ae (ae_of_all _ fun z ↦ ?_)
    exact (laplacian_eq_sum_fderiv_two (φ : E → ℝ) (x + σ t • z)).symm
  have hw_pde : ∀ t ∈ Ioo 0 T, ∀ x : E,
      HasDerivAt (fun s ↦ w s x) (-ν * Δ (w t) x + (α / (2 * ν)) * 0 * w t x) t := by
    intro t ht x
    rw [mul_zero, zero_mul, add_zero]
    let a : ℝ → E → E := fun _ x₀ ↦ x₀
    let a' : ℝ → E → E := fun _ _ ↦ 0
    have ha : ∀ r, Measurable (a r) := fun _ ↦ measurable_id
    let δ : ℝ := (T - t) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr ht.2)
    let s : Set ℝ := Ioo (t - δ) (t + δ)
    have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    let q : ℝ → ℝ := fun r ↦ 2 * ν * (T - r)
    have hq_pos : ∀ r ∈ s, 0 < q r := fun r hr ↦ by
      have hr_lt : r < T := by dsimp only [s, δ] at hr; linarith [hr.2, ht.2]
      have : 0 < T - r := sub_pos.mpr hr_lt
      dsimp only [q]
      positivity
    let σ' : ℝ → ℝ := fun r ↦ -ν / σ r
    have hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r := fun r hr ↦ by
      have hq_d : HasDerivAt q (-2 * ν) r := by
        convert (((hasDerivAt_id r).const_sub T).const_mul (2 * ν)) using 1
        · funext τ; simp [q]
        · ring
      have h_eq : σ =ᶠ[𝓝 r] fun τ ↦ Real.sqrt (q τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
        dsimp only [σ]
        rw [max_eq_right (hq_pos τ hτ).le]
      refine (HasDerivAt.congr_of_eventuallyEq ?_ h_eq)
      convert hq_d.sqrt (hq_pos r hr).ne' using 1
      have hσ_r_pos : 0 < σ r := by
        dsimp only [σ]; rw [max_eq_right (hq_pos r hr).le]; exact Real.sqrt_pos.mpr (hq_pos r hr)
      dsimp only [σ', σ]
      rw [max_eq_right (hq_pos r hr).le]
      have hrt : √(q r) ≠ 0 := (Real.sqrt_pos.mpr (hq_pos r hr)).ne'
      field_simp [hrt]
    have hσ'_bound : ∃ M : ℝ, ∀ r ∈ s, |σ' r| ≤ M := by
      let c₀ : ℝ := 2 * ν * (T - (t + δ))
      have hTt : t + δ < T := by dsimp only [δ]; linarith [ht.2]
      have hc₀ : 0 < c₀ := by
        have : 0 < T - (t + δ) := sub_pos.mpr hTt
        dsimp only [c₀]; positivity
      refine ⟨ν / Real.sqrt c₀, fun r hr ↦ ?_⟩
      have hq_lb : c₀ ≤ q r := by
        have hr_le : r ≤ t + δ := hr.2.le
        dsimp only [c₀, q]
        nlinarith [hν.le]
      have hσ_lb : Real.sqrt c₀ ≤ σ r := by
        dsimp only [σ]
        rw [max_eq_right (hq_pos r hr).le]
        exact Real.sqrt_le_sqrt hq_lb
      dsimp only [σ']
      rw [abs_div, abs_neg, abs_of_pos hν,
        abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hc₀) hσ_lb)]
      exact div_le_div_of_nonneg_left hν.le (Real.sqrt_pos.mpr hc₀) hσ_lb
    obtain ⟨M, hσ'_bd⟩ := hσ'_bound
    let δx : ProbabilityMeasure E := ⟨Measure.dirac x, inferInstance⟩
    have h_kern := hasDerivAt_integral_gaussianKernelFlow δx
      a a' ha σ σ' (t := t) hs (fun _ ↦ (0 : ℝ)) (integrable_const _) M
      (fun r _ x₀ ↦ hasDerivAt_const r x₀) measurable_const
      (fun _ _ _ ↦ by dsimp only [a']; simp) hσ_deriv hσ'_bd φ
    have h_lhs : (fun r ↦ ∫ y, φ y ∂(gaussianKernelFlow δx a ha σ r : Measure E)) =
        fun r ↦ w r x := by
      funext r
      have hmap : Measurable (fun p : E × E ↦ a r p.1 + σ r • p.2) :=
        measurable_fst.add (measurable_snd.const_smul (σ r))
      have h_int_p : Integrable (fun p : E × E ↦ φ (a r p.1 + σ r • p.2))
          ((δx : Measure E).prod (stdGaussian E)) :=
        (integrable_const φ.bound₀).mono'
          (φ.continuous.comp
            (continuous_fst.add (continuous_snd.const_smul (σ r)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)
      rw [coe_gaussianKernelFlow, integral_map hmap.aemeasurable φ.continuous.aestronglyMeasurable,
        integral_prod _ h_int_p]
      simp [δx, a, w]
    rw [h_lhs] at h_kern
    convert h_kern using 1
    have hσt_pos : 0 < σ t := by
      dsimp only [σ]
      rw [max_eq_right (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩)).le]
      exact Real.sqrt_pos.mpr (hq_pos t (mem_Ioo.mpr ⟨by linarith, by linarith⟩))
    have h_rhs_eq :
        (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2)
          ∂((δx : Measure E).prod (stdGaussian E))) =
        σ' t * ∫ z : E, inner ℝ (gradient φ (x + σ t • z)) z ∂stdGaussian E := by
      have h_int_p : Integrable
          (fun p : E × E ↦ inner ℝ (gradient φ (p.1 + σ t • p.2)) (σ' t • p.2))
          ((Measure.dirac x).prod (stdGaussian E)) := by
        have hz_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
          (IsGaussian.integrable_id (μ := stdGaussian E)).norm
        refine (hz_norm.comp_snd (μ := Measure.dirac x) |>.const_mul (φ.bound₁ * |σ' t|)).mono'
          ?_ (ae_of_all _ fun p ↦ ?_)
        · exact ((continuous_gradient_of_boundedC2Test φ).comp
            (continuous_fst.add (continuous_snd.const_smul (σ t))) |>.inner
              (continuous_snd.const_smul (σ' t))).aestronglyMeasurable
        · rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
          calc ‖fderiv ℝ φ (p.1 + σ t • p.2) (σ' t • p.2)‖
              ≤ ‖fderiv ℝ φ (p.1 + σ t • p.2)‖ * ‖σ' t • p.2‖ :=
                ContinuousLinearMap.le_opNorm _ _
            _ ≤ φ.bound₁ * (|σ' t| * ‖p.2‖) :=
                mul_le_mul (φ.le_bound₁ _)
                  (le_of_eq (by rw [norm_smul, Real.norm_eq_abs]))
                  (norm_nonneg _) φ.nonneg₁
            _ = φ.bound₁ * |σ' t| * ‖p.2‖ := by ring
      have heq_p : (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2))
          (a' t p.1 + σ' t • p.2)) =
          fun p : E × E ↦ inner ℝ (gradient φ (p.1 + σ t • p.2)) (σ' t • p.2) := by
        funext p; simp [a, a']
      change (∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (a' t p.1 + σ' t • p.2)
          ∂((Measure.dirac x).prod (stdGaussian E))) = _
      rw [heq_p, integral_prod _ h_int_p, integral_dirac]
      simp_rw [real_inner_smul_right, integral_const_mul]
    dsimp only [E] at hw_lap
    rw [h_rhs_eq, multidim_gaussian_stein_identity φ x (σ t), hw_lap t x]
    dsimp only [σ']
    field_simp [hσt_pos.ne']
  obtain ⟨hu_c2, _, _, hu_pde⟩ :=
    cole_hopf_nonlinear_viscous_hjb hν hα (fun _ _ ↦ 0) (Ioo 0 T) w hw_pos hw_c2 hw_pde
  refine ⟨u, hu_c2, fun x ↦ ?_, fun t ht x ↦ ?_⟩
  · have hσT : σ T = 0 := by simp [σ]
    have hwT : w T x = φ x := by simp [w, hσT]
    dsimp only [u]
    rw [hwT, hφ_eq x, Real.log_exp]
    dsimp only [κ]
    field_simp [hν.ne', hα.ne']
  · simpa only [sub_zero] using hu_pde t ht x

end ConstructiveHeatKernelColeHopf

end OptimizationDynamics.MultidimColeHopf
