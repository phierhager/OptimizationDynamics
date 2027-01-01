/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import OptimizationDynamics.Meta.Provenance

/-!
# Hadamard Shape Derivative, Velocity-Method Calculus, and Topological Derivatives

This module formalizes core multidimensional shape-sensitivity calculus following
[sokolowski1992] and [delfour2011]:

1. **Identity-perturbation diffeomorphisms** `T_t(x) = x + t • V(x)`:
   - `perturbMap_dist_lower_bound` and `perturbMap_bijective` (via Banach contraction for
     `|t| * K < 1` on any complete real normed space).
   - `perturbMap_homeomorph`: explicit `Homeomorph E E` for `|t| * K < 1`.
   - `hasFDerivAt_perturbMap`: Fréchet derivative `id + t • DV`.
2. **Euler–Liouville Jacobian determinant derivative**:
   - `hasDerivAt_det_one_add_smul`: `(d/dt)|₀ det (1 + t • A) = trace A` (direct Leibniz
     permutation proof).
   - `hasDerivAt_abs_det_one_add_smul`: `(d/dt)|₀ |det (1 + t • A)| = trace A`.
3. **Reynolds transport theorem and volume shape derivative**:
   - `reynolds_transport_shape_deriv`: differentiates the pullback volume integral
     `∫ x in Ω, f t (x + t • V x) * |det (1 + t • DV x)|` at `t = 0` to obtain
     `∫ x in Ω, (∂_t f(0, x) + Df(0, x)(V x) + f(0, x) * trace (DV x))`.
   - `shape_deriv_volume`: special case `f = 1`, giving `∫ x in Ω, trace (DV x)`.
4. **Topological derivative for small ball exclusions**:
   - `HasTopologicalDerivative`: asymptotic expansion
     `J(Ω \ B̄_ε(x₀)) = J(Ω) + |B̄_ε(x₀)| * DJ + o(|B̄_ε(x₀)|)`.
   - `topological_derivative_volume_integral`: for continuous `g` at `x₀ ∈ Ω` (`IsOpen Ω`),
     `J(Ω) = ∫_Ω g` has topological derivative `-g(x₀)`.
   - `topological_derivative_nonneg_of_min`: first-order necessary topological optimality
     condition `0 ≤ DJ`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology
open scoped Matrix NNReal

namespace OptimizationDynamics.OptimalControl.HadamardShape

section PerturbationOfIdentity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Perturbation-of-identity domain map `T_t(x) = x + t • V(x)`. -/
def perturbMap (V : E → E) (t : ℝ) (x : E) : E :=
  x + t • V x

/-- Lower Lipschitz (anti-Lipschitz) bound for `perturbMap V t` when `V` is `K`-Lipschitz. -/
theorem perturbMap_dist_lower_bound {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    (t : ℝ) (x y : E) :
    (1 - |t| * (K : ℝ)) * dist x y ≤ dist (perturbMap V t x) (perturbMap V t y) := by
  have hdiff : perturbMap V t x - perturbMap V t y = (x - y) + t • (V x - V y) := by
    simp only [perturbMap, smul_sub]; abel
  have htri : ‖x - y‖ ≤ ‖(x - y) + t • (V x - V y)‖ + ‖t • (V x - V y)‖ := by
    have := norm_sub_le ((x - y) + t • (V x - V y)) (t • (V x - V y))
    rwa [add_sub_cancel_right] at this
  have hlip : ‖t • (V x - V y)‖ ≤ |t| * (K : ℝ) * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hV.dist_le_mul x y) (abs_nonneg t)
  rw [dist_eq_norm, dist_eq_norm, hdiff]
  linarith

/-- For `|t| * K < 1`, `perturbMap V t` is injective. -/
theorem perturbMap_injective {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    {t : ℝ} (ht : |t| * (K : ℝ) < 1) :
    Function.Injective (perturbMap V t) := by
  intro x y hxy
  have h := perturbMap_dist_lower_bound hV t x y
  rw [hxy, dist_self] at h
  have hpos : 0 < 1 - |t| * (K : ℝ) := by linarith
  have hd0 : dist x y = 0 :=
    le_antisymm (by nlinarith [dist_nonneg (x := x) (y := y)]) dist_nonneg
  exact dist_eq_zero.mp hd0

/-- **Perturbation-of-identity bijection theorem** ([sokolowski1992], §2.7; [delfour2011], §4.4):
on a complete real normed space, if `V` is globally `K`-Lipschitz and `|t| * K < 1`, then
`T_t(x) = x + t • V(x)` is a global bijection with `(1 - |t| * K)⁻¹`-Lipschitz inverse. -/
@[main_result, cite sokolowski1992 "Section 2.7, Perturbation of the identity"]
theorem perturbMap_bijective [CompleteSpace E] {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    {t : ℝ} (ht : |t| * (K : ℝ) < 1) :
    Function.Bijective (perturbMap V t) := by
  refine ⟨perturbMap_injective hV ht, fun y ↦ ?_⟩
  let g : E → E := fun x ↦ y - t • V x
  let q : ℝ≥0 := ⟨|t| * (K : ℝ), by positivity⟩
  have hq : q < 1 := by exact_mod_cast ht
  have hcontr : ContractingWith q g := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    have hsub : g x₁ - g x₂ = -(t • (V x₁ - V x₂)) := by
      simp only [g, smul_sub]; abel
    rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs]
    change |t| * ‖V x₁ - V x₂‖ ≤ |t| * (K : ℝ) * ‖x₁ - x₂‖
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using hV.dist_le_mul x₁ x₂) (abs_nonneg t)
  let xstar := hcontr.fixedPoint g
  have hfp : y - t • V xstar = xstar := hcontr.fixedPoint_isFixedPt
  refine ⟨xstar, ?_⟩
  change xstar + t • V xstar = y
  calc xstar + t • V xstar
      = (y - t • V xstar) + t • V xstar := congrArg (· + t • V xstar) hfp.symm
    _ = y := sub_add_cancel _ _

/-- Explicit `Homeomorph E E` for `perturbMap V t` when `|t| * K < 1`. -/
def perturbMap_homeomorph [CompleteSpace E] {V : E → E} {K : ℝ≥0} (hV : LipschitzWith K V)
    {t : ℝ} (ht : |t| * (K : ℝ) < 1) : E ≃ₜ E :=
  let e : E ≃ E := Equiv.ofBijective (perturbMap V t) (perturbMap_bijective hV ht)
  { toEquiv := e
    continuous_toFun := continuous_id.add (hV.continuous.const_smul t)
    continuous_invFun := by
      have hpos : 0 < 1 - |t| * (K : ℝ) := by linarith
      have hlip : LipschitzWith ⟨(1 - |t| * (K : ℝ))⁻¹, inv_nonneg.mpr hpos.le⟩ e.symm := by
        refine LipschitzWith.of_dist_le_mul fun y₁ y₂ ↦ ?_
        have h := perturbMap_dist_lower_bound hV t (e.symm y₁) (e.symm y₂)
        have h1 : perturbMap V t (e.symm y₁) = y₁ := e.apply_symm_apply y₁
        have h2 : perturbMap V t (e.symm y₂) = y₂ := e.apply_symm_apply y₂
        rw [h1, h2] at h
        change dist (e.symm y₁) (e.symm y₂) ≤ (1 - |t| * (K : ℝ))⁻¹ * dist y₁ y₂
        rw [← div_eq_inv_mul, le_div_iff₀ hpos]
        linarith
      exact hlip.continuous }

/-- Fréchet derivative of `perturbMap V t` at `x`. -/
theorem hasFDerivAt_perturbMap {V : E → E} {DV : E →L[ℝ] E} {x : E}
    (hV : HasFDerivAt V DV x) (t : ℝ) :
    HasFDerivAt (perturbMap V t) (ContinuousLinearMap.id ℝ E + t • DV) x :=
  (hasFDerivAt_id x).add (hV.const_smul t)

end PerturbationOfIdentity

section JacobianDeterminantDeriv

private lemma det_one_add_smul_eq_sum {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    (fun t : ℝ ↦ (1 + t • A).det) =
      fun t : ℝ ↦ ∑ σ : Equiv.Perm (Fin d),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d,
          ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + t * A (σ i) i) := by
  ext t
  rw [Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul]
  simp [Matrix.add_apply, Matrix.smul_apply]

private lemma hasDerivAt_det_one_add_smul_at {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ (1 + s • A).det)
      (∑ σ : Equiv.Perm (Fin d), (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * A (σ j) j)) *
            A (σ i) i) t := by
  rw [det_one_add_smul_eq_sum]
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))),
      HasDerivAt
        (fun s : ℝ ↦ (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d,
          ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + s * A (σ i) i))
        ((Equiv.Perm.sign σ : ℝ) * ∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * A (σ j) j)) *
            A (σ i) i) t := by
    intro σ _
    have hf : ∀ i ∈ (Finset.univ : Finset (Fin d)),
        HasDerivAt
          (fun s : ℝ ↦ (1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + s * A (σ i) i)
          (A (σ i) i) t := by
      intro i _
      have hd_i := ((hasDerivAt_id t).mul_const (A (σ i) i)).const_add
        ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i)
      rw [one_mul] at hd_i
      exact hd_i
    have hprod := HasDerivAt.finsetProd (u := Finset.univ) hf
    have hprod' :
        HasDerivAt
          (fun s : ℝ ↦ ∏ i : Fin d,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (σ i) i + s * A (σ i) i))
          (∑ i : Fin d,
            (∏ j ∈ Finset.univ.erase i,
              ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * A (σ j) j)) *
              A (σ i) i) t := by
      convert hprod using 1
      ext s; simp [Finset.prod_apply]
    exact hprod'.const_mul (Equiv.Perm.sign σ : ℝ)
  have hsum := HasDerivAt.sum hterm
  convert hsum using 1
  ext s; simp [Finset.sum_apply]

/-- **Jacobi / Euler determinant derivative formula**:
for every `A : Matrix (Fin d) (Fin d) ℝ`,
`(d / dt)|_{t = 0} det (1 + t • A) = trace A`. Ref: [sokolowski1992]. -/
@[main_result, cite sokolowski1992 "Section 2.11, Derivative of the Jacobian determinant"]
theorem hasDerivAt_det_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ (1 + t • A).det) (Matrix.trace A) 0 := by
  have hd := hasDerivAt_det_one_add_smul_at A 0
  refine hd.congr_deriv ?_
  have hterm : ∀ σ : Equiv.Perm (Fin d),
      (Equiv.Perm.sign σ : ℝ) *
        ∑ i : Fin d,
          (∏ j ∈ Finset.univ.erase i,
            ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + 0 * A (σ j) j)) *
            A (σ i) i =
      if σ = 1 then Matrix.trace A else 0 := by
    intro σ
    by_cases hσ : σ = 1
    · rw [ite_eq_left hσ, hσ, Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul]
      simp only [zero_mul, add_zero, Matrix.trace, Matrix.diag]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have h1 : ∀ j : Fin d,
          (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) j) j = 1 :=
        fun j ↦ by change (1 : Matrix (Fin d) (Fin d) ℝ) j j = 1; simp
      have hp : ∏ j ∈ Finset.univ.erase i,
          (1 : Matrix (Fin d) (Fin d) ℝ) ((1 : Equiv.Perm (Fin d)) j) j = 1 :=
        Finset.prod_eq_one fun j _ ↦ h1 j
      rw [hp, one_mul]
      rfl
    · simp only [hσ, ↓reduceIte, zero_mul, add_zero]
      have hzero_sum :
          ∑ i : Fin d,
            (∏ j ∈ Finset.univ.erase i, (1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j) *
              A (σ i) i = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have hex : ∃ j : Fin d, j ≠ i ∧ σ j ≠ j := by
          by_contra hall
          push Not at hall
          have hσi : σ i = i := by
            by_contra hne
            exact hne (σ.injective (hall (σ i) hne))
          exact hσ (Equiv.ext fun j ↦ by
            by_cases hj : j = i
            · rw [hj, hσi]; rfl
            · exact hall j hj)
        obtain ⟨j, hji, hσj⟩ := hex
        have hzero : ∏ k ∈ Finset.univ.erase i, (1 : Matrix (Fin d) (Fin d) ℝ) (σ k) k = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
            (by simp [Matrix.one_apply_ne hσj])
        rw [hzero, zero_mul]
      rw [hzero_sum, mul_zero]
  simp_rw [hterm]
  simp

/-- Derivative of the absolute Jacobian determinant `|det (1 + t • A)|` at `t = 0`:
since `det 1 = 1 > 0`, `|det (1 + t • A)| = det (1 + t • A)` near `t = 0`. -/
theorem hasDerivAt_abs_det_one_add_smul {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    HasDerivAt (fun t : ℝ ↦ |(1 + t • A).det|) (Matrix.trace A) 0 := by
  have hd := hasDerivAt_det_one_add_smul A
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < (1 + t • A).det :=
    hd.continuousAt.eventually (lt_mem_nhds (by simp : (0 : ℝ) < (1 + (0 : ℝ) • A).det))
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [hpos] with t ht
  exact abs_of_pos ht

end JacobianDeterminantDeriv

section ReynoldsTransport

/-- **Reynolds transport / volume-functional shape derivative** ([sokolowski1992], §2.11;
[delfour2011], §9.4):
given a measurable set `Ω ⊆ ℝ^d`, a velocity field `V : ℝ^d → ℝ^d` with Jacobian matrix field
`DV`, and a family of integrands `f : ℝ → ℝ^d → ℝ` differentiable in `(t, x)` along the flow,
under a uniform integrable majorant `B` on the derivative near `t = 0`:
`(d/dt)|₀ ∫_Ω f(t, x + t V(x)) |det(I + t DV(x))| dx
  = ∫_Ω (ft x + fxV x + f 0 x * trace (DV x)) dx`. -/
@[main_result, cite sokolowski1992 "Section 2.11, Material derivative of volume functionals"]
theorem reynolds_transport_shape_deriv {d : ℕ}
    {Ω : Set (Fin d → ℝ)} (hΩ_meas : MeasurableSet Ω)
    (V : (Fin d → ℝ) → (Fin d → ℝ))
    (DV : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    (f : ℝ → (Fin d → ℝ) → ℝ)
    (ft fxV : (Fin d → ℝ) → ℝ)
    {ε : ℝ} (hε : 0 < ε)
    {B : (Fin d → ℝ) → ℝ}
    (hB_int : IntegrableOn B Ω volume)
    (hF_meas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable
        (fun x ↦ f t (perturbMap V t x) * |(1 + t • DV x).det|) (volume.restrict Ω))
    (hF0_int : IntegrableOn (fun x ↦ f 0 x) Ω volume)
    (hF'_meas : AEStronglyMeasurable
      (fun x ↦ ft x + fxV x + f 0 x * Matrix.trace (DV x)) (volume.restrict Ω))
    (hdiff : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s ↦ f s (perturbMap V s x))
        (if t = 0 then ft x + fxV x else deriv (fun s ↦ f s (perturbMap V s x)) t) t)
    (hdet_pos : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      0 < (1 + t • DV x).det)
    (hbound : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖(if t = 0 then ft x + fxV x else deriv (fun s ↦ f s (perturbMap V s x)) t) *
          (1 + t • DV x).det +
        f t (perturbMap V t x) * deriv (fun s ↦ (1 + s • DV x).det) t‖ ≤ B x) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Ω, f t (perturbMap V t x) * |(1 + t • DV x).det|)
      (∫ x in Ω, (ft x + fxV x + f 0 x * Matrix.trace (DV x)))
      0 := by
  let F : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦ f t (perturbMap V t x) * |(1 + t • DV x).det|
  let F' : ℝ → (Fin d → ℝ) → ℝ := fun t x ↦
    (if t = 0 then ft x + fxV x else deriv (fun s ↦ f s (perturbMap V s x)) t) *
      (1 + t • DV x).det +
    f t (perturbMap V t x) * deriv (fun s ↦ (1 + s • DV x).det) t
  have hF0_eq : Integrable (F 0) (volume.restrict Ω) :=
    hF0_int.congr_fun (fun x _ ↦ by simp [F, perturbMap]) hΩ_meas
  have hF'0_eq : F' 0 = fun x ↦ ft x + fxV x + f 0 x * Matrix.trace (DV x) := by
    ext x
    simp [F', perturbMap, (hasDerivAt_det_one_add_smul (DV x)).deriv]
  have hF'_deriv_all : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s ↦ F s x) (F' t x) t := by
    filter_upwards [hdiff, hdet_pos] with x hdx hpos t ht
    have hpoly_diff : HasDerivAt (fun s : ℝ ↦ (1 + s • DV x).det)
        (deriv (fun s : ℝ ↦ (1 + s • DV x).det) t) t :=
      (hasDerivAt_det_one_add_smul_at (DV x) t).differentiableAt.hasDerivAt
    have habs_deriv : HasDerivAt (fun s : ℝ ↦ |(1 + s • DV x).det|)
        (deriv (fun s : ℝ ↦ (1 + s • DV x).det) t) t := by
      refine hpoly_diff.congr_of_eventuallyEq ?_
      filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
      exact abs_of_pos (hpos s hs)
    have hmul := (hdx t ht).mul habs_deriv
    have htabs : |(1 + t • DV x).det| = (1 + t • DV x).det := abs_of_pos (hpos t ht)
    rwa [htabs] at hmul
  have hF'0_meas : AEStronglyMeasurable (F' 0) (volume.restrict Ω) :=
    hF'0_eq.symm ▸ hF'_meas
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε)
    hF_meas hF0_eq hF'0_meas hbound hB_int hF'_deriv_all
  refine hmain.2.congr_deriv ?_
  change (∫ x in Ω, F' 0 x) = _
  rw [hF'0_eq]

/-- **Shape derivative of Lebesgue volume** ([sokolowski1992], §2.11):
`(d / dt)|₀ ∫_Ω |det (I + t DV(x))| dx = ∫_Ω trace (DV x) dx`. -/
@[main_result, cite sokolowski1992 "Section 2.11, Shape derivative of volume"]
theorem shape_deriv_volume {d : ℕ}
    {Ω : Set (Fin d → ℝ)} (hΩ_fin : volume Ω < ⊤)
    (DV : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ)
    {M : ℝ} (hM : 0 ≤ M)
    (hDV_meas : AEStronglyMeasurable DV (volume.restrict Ω))
    (hDV_bnd : ∀ᵐ x ∂(volume.restrict Ω), ∀ i j : Fin d, |DV x i j| ≤ M) :
    HasDerivAt
      (fun t : ℝ ↦ ∫ x in Ω, |(1 + t • DV x).det|)
      (∫ x in Ω, Matrix.trace (DV x))
      0 := by
  have : IsFiniteMeasure (volume.restrict Ω) := ⟨by rwa [Measure.restrict_apply_univ]⟩
  let B0 : ℝ := ∑ _σ : Equiv.Perm (Fin d), (d : ℝ) * (1 + M) ^ d
  have hB_int : Integrable (fun _ : Fin d → ℝ ↦ B0) (volume.restrict Ω) :=
    integrable_const B0
  have hF_meas : ∀ᶠ t : ℝ in 𝓝 0,
      AEStronglyMeasurable (fun x ↦ |(1 + t • DV x).det|) (volume.restrict Ω) := by
    refine Eventually.of_forall fun t ↦ ?_
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ |(1 + t • A).det|) :=
      ((continuous_const.add (continuous_id.const_smul t)).matrix_det).abs
    exact hcont.comp_aestronglyMeasurable hDV_meas
  have hF0_int : Integrable (fun x : Fin d → ℝ ↦ |(1 + (0 : ℝ) • DV x).det|)
      (volume.restrict Ω) := by
    simp
  have hF'_meas : AEStronglyMeasurable
      (fun x ↦ deriv (fun s : ℝ ↦ (1 + s • DV x).det) 0) (volume.restrict Ω) := by
    have htrace_eq : (fun x ↦ deriv (fun s : ℝ ↦ (1 + s • DV x).det) 0) =
        fun x ↦ Matrix.trace (DV x) :=
      funext fun x ↦ (hasDerivAt_det_one_add_smul (DV x)).deriv
    rw [htrace_eq]
    have hcont : Continuous (fun A : Matrix (Fin d) (Fin d) ℝ ↦ Matrix.trace A) :=
      continuous_finsetSum _ fun i _ ↦ (continuous_apply i).comp (continuous_apply i)
    exact hcont.comp_aestronglyMeasurable hDV_meas
  have prod_abs_le_pow_card : ∀ {m : ℕ} (s : Finset (Fin m)) (f : Fin m → ℝ) {B : ℝ},
      0 ≤ B → (∀ i ∈ s, |f i| ≤ B) → ∏ i ∈ s, |f i| ≤ B ^ s.card := by
    intro m s f B hB hf
    induction s using Finset.induction with
    | empty => simp
    | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, pow_succ']
      exact mul_le_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) hB
  let ε : ℝ := min 1 (1 / (2 * ((Nat.factorial d : ℝ) * (1 + M) ^ d + 1)))
  have hε : 0 < ε := lt_min one_pos (by positivity)
  have hdet_pos : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      0 < (1 + t • DV x).det := by
    filter_upwards [hDV_bnd] with x hx t ht
    have ht_lt : |t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht1 : |t| ≤ 1 := ht_lt.le.trans (min_le_left _ _)
    have ht2 : |t| < 1 / (2 * ((Nat.factorial d : ℝ) * (1 + M) ^ d + 1)) :=
      ht_lt.trans_le (min_le_right _ _)
    have hsmall : |t| * ((Nat.factorial d : ℝ) * (1 + M) ^ d) < 1 := by
      have hden_pos : 0 < 2 * ((Nat.factorial d : ℝ) * (1 + M) ^ d + 1) := by positivity
      have hmul := (lt_div_iff₀ hden_pos).mp ht2
      have hfac_nn : 0 ≤ (Nat.factorial d : ℝ) * (1 + M) ^ d := by positivity
      nlinarith [abs_nonneg t]
    have hdiff_le : |(1 + t • DV x).det - 1| ≤ |t| * ((Nat.factorial d : ℝ) * (1 + M) ^ d) := by
      rw [Matrix.det_apply]
      have h1_split : (1 : ℝ) = ∑ σ : Equiv.Perm (Fin d), if σ = 1 then (1 : ℝ) else 0 := by simp
      have hcast : (∑ σ : Equiv.Perm (Fin d),
            Equiv.Perm.sign σ • ∏ i : Fin d, (1 + t • DV x) (σ i) i) =
          ∑ σ : Equiv.Perm (Fin d),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + t • DV x) (σ i) i := by
        refine Finset.sum_congr rfl fun σ _ ↦ ?_
        rw [Units.smul_def, zsmul_eq_mul]
      rw [hcast, show (∑ σ : Equiv.Perm (Fin d),
            (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + t • DV x) (σ i) i) - 1 =
          ∑ σ : Equiv.Perm (Fin d),
            ((Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + t • DV x) (σ i) i -
              if σ = 1 then 1 else 0) by rw [Finset.sum_sub_distrib, ← h1_split]]
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      have hterm : ∀ σ : Equiv.Perm (Fin d),
          |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + t • DV x) (σ i) i -
            if σ = 1 then 1 else 0| ≤ |t| * (1 + M) ^ d := by
        intro σ
        by_cases hσ : σ = 1
        · subst hσ
          simp only [Equiv.Perm.sign_one, Units.val_one, Int.cast_one, one_mul, ↓reduceIte,
            Equiv.Perm.coe_one, id_eq]
          have htprod : ∀ k : ℕ, ∀ g : Fin k → ℝ,
              (∀ i, |g i| ≤ M) →
              |(∏ i : Fin k, (1 + t * g i)) - 1| ≤ |t| * (1 + M) ^ k := by
            intro k
            induction k with
            | zero => intro _ _; simp
            | succ k ih =>
              intro g hg
              rw [Fin.prod_univ_succ]
              have hrest := ih (fun i ↦ g i.succ) (fun i ↦ hg i.succ)
              have hbound_rest : |∏ i : Fin k, (1 + t * g i.succ)| ≤ (1 + M) ^ k := by
                rw [Finset.abs_prod]
                have := prod_abs_le_pow_card Finset.univ
                  (fun i : Fin k ↦ 1 + t * g i.succ) (B := 1 + M) (by linarith)
                  fun i _ ↦ (abs_add_le _ _).trans (by
                    rw [abs_one, abs_mul]
                    nlinarith [hg i.succ, abs_nonneg (g i.succ), abs_nonneg t, ht1, hM])
                simpa using this
              have hsplit : (1 + t * g 0) * ∏ i : Fin k, (1 + t * g i.succ) - 1 =
                  t * g 0 * ∏ i : Fin k, (1 + t * g i.succ) +
                    ((∏ i : Fin k, (1 + t * g i.succ)) - 1) := by ring
              rw [hsplit]
              calc |t * g 0 * ∏ i : Fin k, (1 + t * g i.succ) +
                      ((∏ i : Fin k, (1 + t * g i.succ)) - 1)|
                  ≤ |t * g 0 * ∏ i : Fin k, (1 + t * g i.succ)| +
                      |(∏ i : Fin k, (1 + t * g i.succ)) - 1| := abs_add_le _ _
                _ = |t| * |g 0| * |∏ i : Fin k, (1 + t * g i.succ)| +
                      |(∏ i : Fin k, (1 + t * g i.succ)) - 1| := by rw [abs_mul, abs_mul]
                _ ≤ |t| * M * (1 + M) ^ k + |t| * (1 + M) ^ k := by gcongr; exact hg 0
                _ = |t| * (1 + M) ^ (k + 1) := by rw [pow_succ]; ring
          simpa [Matrix.add_apply, Matrix.smul_apply] using
            htprod d (fun i ↦ DV x i i) (fun i ↦ hx i i)
        · simp only [hσ, ↓reduceIte, sub_zero, abs_mul]
          have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          rw [hsign, one_mul, Finset.abs_prod]
          have hex : ∃ j : Fin d, σ j ≠ j := by
            by_contra hall; push Not at hall; exact hσ (Equiv.ext hall)
          obtain ⟨j₀, hj₀⟩ := hex
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j₀)]
          have hj₀_le : |(1 + t • DV x) (σ j₀) j₀| ≤ |t| * M := by
            simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hj₀, zero_add,
              smul_eq_mul, abs_mul]
            exact mul_le_mul_of_nonneg_left (hx _ _) (abs_nonneg t)
          have hrest_le : ∏ j ∈ Finset.univ.erase j₀, |(1 + t • DV x) (σ j) j| ≤
              (1 + M) ^ (d - 1) := by
            have := prod_abs_le_pow_card (Finset.univ.erase j₀)
              (fun j : Fin d ↦ (1 + t • DV x) (σ j) j) (B := 1 + M) (by linarith)
              fun j _ ↦ by
                simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
                refine (abs_add_le _ _).trans ?_
                have h1 : |(1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j| ≤ 1 := by
                  by_cases hjj : σ j = j <;> simp [Matrix.one_apply, hjj]
                rw [abs_mul]
                nlinarith [hx (σ j) j, abs_nonneg (DV x (σ j) j), abs_nonneg t, ht1, hM]
            simpa [Finset.card_erase_of_mem] using this
          calc |(1 + t • DV x) (σ j₀) j₀| *
                  ∏ j ∈ Finset.univ.erase j₀, |(1 + t • DV x) (σ j) j|
              ≤ (|t| * M) * (1 + M) ^ (d - 1) :=
                mul_le_mul hj₀_le hrest_le
                  (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) (by positivity)
            _ ≤ |t| * (1 + M) ^ d := by
                have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
                  subst h0; exact Fin.elim0 j₀)
                have hpow : (1 + M) ^ d = (1 + M) * (1 + M) ^ (d - 1) := by
                  rw [← pow_succ', Nat.sub_add_cancel hd_pos]
                rw [hpow]
                nlinarith [abs_nonneg t, pow_nonneg (by linarith : 0 ≤ 1 + M) (d - 1)]
      calc ∑ σ : Equiv.Perm (Fin d),
              |(Equiv.Perm.sign σ : ℝ) * ∏ i : Fin d, (1 + t • DV x) (σ i) i -
                if σ = 1 then 1 else 0|
          ≤ ∑ _σ : Equiv.Perm (Fin d), (|t| * (1 + M) ^ d) := Finset.sum_le_sum fun σ _ ↦ hterm σ
        _ = |t| * ((Nat.factorial d : ℝ) * (1 + M) ^ d) := by
            simp [Fintype.card_perm]; ring
    linarith [(abs_le.mp hdiff_le).1]
  have hderiv_le : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      ‖deriv (fun s : ℝ ↦ (1 + s • DV x).det) t‖ ≤ B0 := by
    filter_upwards [hDV_bnd] with x hx t ht
    have ht_lt : |t| < ε := by simpa [Metric.mem_ball, Real.dist_eq] using ht
    have ht1 : |t| ≤ 1 := ht_lt.le.trans (min_le_left _ _)
    rw [(hasDerivAt_det_one_add_smul_at (DV x) t).deriv, Real.norm_eq_abs]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun σ _ ↦ ?_
    rw [abs_mul]
    have hsign : |(Equiv.Perm.sign σ : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [hsign, one_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ i : Fin d,
            |(∏ j ∈ Finset.univ.erase i,
              ((1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * DV x (σ j) j)) * DV x (σ i) i|
        ≤ ∑ _i : Fin d, (1 + M) ^ d := Finset.sum_le_sum fun i _ ↦ by
          rw [abs_mul, Finset.abs_prod]
          have h1 : ∏ j ∈ Finset.univ.erase i,
              |(1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * DV x (σ j) j| ≤
              (1 + M) ^ (d - 1) := by
            have := prod_abs_le_pow_card (Finset.univ.erase i)
              (fun j : Fin d ↦ (1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * DV x (σ j) j)
              (B := 1 + M) (by linarith) fun j _ ↦ (abs_add_le _ _).trans (by
                have h1' : |(1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j| ≤ 1 := by
                  by_cases hjj : σ j = j <;> simp [Matrix.one_apply, hjj]
                rw [abs_mul]
                nlinarith [hx (σ j) j, abs_nonneg (DV x (σ j) j), abs_nonneg t, ht1, hM])
            simpa [Finset.card_erase_of_mem] using this
          have h2 : |DV x (σ i) i| ≤ 1 + M := by linarith [hx (σ i) i]
          have hd_pos : 1 ≤ d := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by
            subst h0; exact Fin.elim0 i)
          calc (∏ j ∈ Finset.univ.erase i,
                  |(1 : Matrix (Fin d) (Fin d) ℝ) (σ j) j + t * DV x (σ j) j|) * |DV x (σ i) i|
              ≤ (1 + M) ^ (d - 1) * (1 + M) :=
                mul_le_mul h1 h2 (abs_nonneg _) (pow_nonneg (by linarith) _)
            _ = (1 + M) ^ d := by rw [← pow_succ, Nat.sub_add_cancel hd_pos]
      _ = (d : ℝ) * (1 + M) ^ d := by simp
  have hF'_deriv_all : ∀ᵐ x ∂(volume.restrict Ω), ∀ t ∈ Metric.ball (0 : ℝ) ε,
      HasDerivAt (fun s : ℝ ↦ |(1 + s • DV x).det|)
        (deriv (fun s : ℝ ↦ (1 + s • DV x).det) t) t := by
    filter_upwards [hdet_pos] with x hpos t ht
    have hd := (hasDerivAt_det_one_add_smul_at (DV x) t).differentiableAt.hasDerivAt
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
    exact abs_of_pos (hpos s hs)
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (s := Metric.ball (0 : ℝ) ε) (Metric.ball_mem_nhds 0 hε)
    hF_meas hF0_int hF'_meas hderiv_le hB_int hF'_deriv_all
  refine hmain.2.congr_deriv ?_
  refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
  exact (hasDerivAt_det_one_add_smul (DV x)).deriv

end ReynoldsTransport

section TopologicalDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [ProperSpace E] [FiniteDimensional ℝ E]

/-- **Topological derivative** of a shape functional `J` at an interior point `x₀ ∈ Ω`
(Sokołowski–Żochowski 1999):
`D_T J(Ω; x₀) = lim_{ε → 0⁺} (J(Ω \ B̄_ε(x₀)) - J(Ω)) / |B̄_ε(x₀)|`. -/
def HasTopologicalDerivative (μ : Measure E) (J : Set E → ℝ) (Ω : Set E) (x₀ : E) (DJ : ℝ) :
    Prop :=
  Tendsto
    (fun ε : ℝ ↦ (J (Ω \ Metric.closedBall x₀ ε) - J Ω) / μ.real (Metric.closedBall x₀ ε))
    (𝓝[>] 0) (𝓝 DJ)

omit [NormedSpace ℝ E] [ProperSpace E] [FiniteDimensional ℝ E] in
/-- **Topological derivative of a volume integral** (Sokołowski–Żochowski 1999):
for an open set `Ω` with `x₀ ∈ Ω` and an integrable function `g : E → ℝ` continuous at `x₀`,
the functional `J(S) = ∫ x in S, g x ∂μ` has topological derivative `-g x₀` at `x₀`
whenever every small closed ball `B̄_ε(x₀)` has positive finite `μ`-measure.
Ref: [sokolowski1992]. -/
@[main_result, cite sokolowski1992 "Topological derivative of volume integrals"]
theorem topological_derivative_volume_integral
    (μ : Measure E) {Ω : Set E} (hΩ : IsOpen Ω) {x₀ : E} (hx₀ : x₀ ∈ Ω)
    {g : E → ℝ} (hg_int : IntegrableOn g Ω μ) (hg_cont : ContinuousAt g x₀)
    (hball_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < μ.real (Metric.closedBall x₀ ε)) :
    HasTopologicalDerivative μ (fun S ↦ ∫ x in S, g x ∂μ) Ω x₀ (-g x₀) := by
  rw [HasTopologicalDerivative, Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ₁, hδ₁, hsub_ball⟩ := Metric.isOpen_iff.mp hΩ x₀ hx₀
  obtain ⟨δ₂, hδ₂, hcont_ball⟩ := Metric.continuousAt_iff.mp hg_cont (η / 2) (half_pos hη)
  let δ : ℝ := min δ₁ δ₂
  have hδ : 0 < δ := lt_min hδ₁ hδ₂
  filter_upwards [Ioo_mem_nhdsGT hδ, hball_pos] with ε hε hμ_pos
  have hsub : Metric.closedBall x₀ ε ⊆ Ω := fun x hx ↦
    hsub_ball (lt_of_le_of_lt hx (hε.2.trans_le (min_le_left _ _)))
  have hg_close : ∀ x ∈ Metric.closedBall x₀ ε, |g x - g x₀| ≤ η / 2 := fun x hx ↦
    le_of_lt (by
      have := hcont_ball (lt_of_le_of_lt hx (hε.2.trans_le (min_le_right _ _)))
      simpa [Real.dist_eq] using this)
  have hdiff_eq : (∫ x in Ω \ Metric.closedBall x₀ ε, g x ∂μ) - (∫ x in Ω, g x ∂μ) =
      -(∫ x in Metric.closedBall x₀ ε, g x ∂μ) := by
    have hunion : Ω = (Ω \ Metric.closedBall x₀ ε) ∪ Metric.closedBall x₀ ε :=
      (sdiff_union_of_subset hsub).symm
    have hdisj : Disjoint (Ω \ Metric.closedBall x₀ ε) (Metric.closedBall x₀ ε) :=
      disjoint_sdiff_self_left
    have hadd := setIntegral_union hdisj measurableSet_closedBall
      (hg_int.mono_set sdiff_subset) (hg_int.mono_set hsub)
    rw [← hunion] at hadd
    linarith
  have hfin : μ (Metric.closedBall x₀ ε) ≠ ⊤ := by
    intro htop
    rw [Measure.real, htop, ENNReal.toReal_top] at hμ_pos
    exact lt_irrefl 0 hμ_pos
  have hconst_int : IntegrableOn (fun _ : E ↦ g x₀) (Metric.closedBall x₀ ε) μ :=
    integrableOn_const hfin
  have hsub_int : (∫ x in Metric.closedBall x₀ ε, (g x - g x₀) ∂μ) =
      (∫ x in Metric.closedBall x₀ ε, g x ∂μ) - μ.real (Metric.closedBall x₀ ε) * g x₀ := by
    rw [integral_sub (hg_int.mono_set hsub) hconst_int, setIntegral_const, smul_eq_mul]
  have hnum :
      |(-(∫ x in Metric.closedBall x₀ ε, g x ∂μ)) / μ.real (Metric.closedBall x₀ ε) - (-g x₀)| =
      |∫ x in Metric.closedBall x₀ ε, (g x - g x₀) ∂μ| / μ.real (Metric.closedBall x₀ ε) := by
    rw [hsub_int]
    rw [show -(∫ x in Metric.closedBall x₀ ε, g x ∂μ) / μ.real (Metric.closedBall x₀ ε) - (-g x₀) =
        -((∫ x in Metric.closedBall x₀ ε, g x ∂μ) - μ.real (Metric.closedBall x₀ ε) * g x₀) /
          μ.real (Metric.closedBall x₀ ε) by field_simp [hμ_pos.ne']; ring]
    rw [abs_div, abs_neg, abs_of_pos hμ_pos]
  have hint_bnd : |∫ x in Metric.closedBall x₀ ε, (g x - g x₀) ∂μ| ≤
      (η / 2) * μ.real (Metric.closedBall x₀ ε) := by
    have hnorm := norm_integral_le_integral_norm
      (f := fun x ↦ g x - g x₀) (μ := μ.restrict (Metric.closedBall x₀ ε))
    have h1 : |∫ x in Metric.closedBall x₀ ε, (g x - g x₀) ∂μ| ≤
        ∫ x in Metric.closedBall x₀ ε, |g x - g x₀| ∂μ := by
      simpa only [Real.norm_eq_abs] using hnorm
    refine h1.trans ?_
    calc ∫ x in Metric.closedBall x₀ ε, |g x - g x₀| ∂μ
        ≤ ∫ _x in Metric.closedBall x₀ ε, (η / 2) ∂μ :=
          setIntegral_mono_on ((hg_int.mono_set hsub).sub hconst_int).norm
            (integrableOn_const hfin) measurableSet_closedBall hg_close
      _ = (η / 2) * μ.real (Metric.closedBall x₀ ε) := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]
  rw [Real.dist_eq, hdiff_eq, hnum]
  have hle : |∫ x in Metric.closedBall x₀ ε, (g x - g x₀) ∂μ| / μ.real (Metric.closedBall x₀ ε) ≤
      η / 2 := (div_le_iff₀ hμ_pos).mpr hint_bnd
  linarith

omit [NormedSpace ℝ E] [BorelSpace E] [ProperSpace E] [FiniteDimensional ℝ E] in
/-- **First-order necessary topological optimality condition**:
if `Ω` minimizes `J` against all small ball exclusions `Ω \ B̄_ε(x₀)` and `J` has topological
derivative `DJ` at `x₀`, then `0 ≤ DJ`. -/
theorem topological_derivative_nonneg_of_min
    (μ : Measure E) {J : Set E → ℝ} {Ω : Set E} {x₀ : E} {DJ : ℝ}
    (hDT : HasTopologicalDerivative μ J Ω x₀ DJ)
    (hmin : ∀ᶠ ε : ℝ in 𝓝[>] 0, J Ω ≤ J (Ω \ Metric.closedBall x₀ ε)) :
    0 ≤ DJ := by
  refine ge_of_tendsto hDT ?_
  filter_upwards [hmin] with ε hε
  exact div_nonneg (sub_nonneg.mpr hε) ENNReal.toReal_nonneg

end TopologicalDerivative

attribute [nolint defsWithUnderscore] perturbMap_homeomorph

end OptimizationDynamics.OptimalControl.HadamardShape
