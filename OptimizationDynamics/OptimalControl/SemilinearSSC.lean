/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.SobolevElliptic
public import OptimizationDynamics.PDE.Elliptic.Semilinear
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Meta.Provenance

/-! # Second-order sufficient conditions and reduced Hessian for semilinear PDE control

This module extends `OptimizationDynamics.PDE.Elliptic.Semilinear` and
`OptimizationDynamics.OptimalControl.SobolevElliptic` from first-order (`C¹`) to second-order
(`C²`) optimality theory for semilinear elliptic optimal control:

1. **Fréchet derivative of the Lax–Milgram inverse** (`hasFDerivAt_solutionOperatorOf`):
   around any coercive bilinear form `L₀ : V →L[ℝ] V →L[ℝ] ℝ`, the inverse map
   `L ↦ solutionOperator L _` is Fréchet differentiable with derivative
   `H ↦ -L₀⁻¹ ∘ H ∘ L₀⁻¹`.
2. **Second derivative of abstract semilinear PDE solution maps**
   (`hasFDerivAt_semilinearSolution_deriv`): whenever `N : V → StrongDual ℝ V` is `C²` near
   `y₀ = S ℓ₀` with positive semidefinite linearization `0 ≤ DN y h h`, the derivative map
   `ℓ ↦ fderiv ℝ S ℓ` is Fréchet differentiable at `ℓ₀` with second derivative
   `D²S(ℓ₀)(h₁, h₂) = -L₀ (D2N (L₀ h₁) (L₀ h₂))`.
3. **Reduced Hessian and quadratic growth (SSC)** (`hasFDerivAt_semilinearReducedGrad`,
   `quadratic_growth_of_ssc_full`): exact adjoint representation of the reduced Hessian
   `H(u)(h₁, h₂) = ⟪C (S' h₁), C (S' h₂)⟫ - (D2N (S' h₁) (S' h₂)) p(u) + reg ⟪h₁, h₂⟫`,
   and second-order Taylor quadratic growth `J u - J u* ≥ (δ / 4) ‖u - u*‖²` on any convex
   admissible set `K` via the 1D mean value theorem.
4. **Concrete 1D `C²` semilinear elliptic optimal control** (`nemytskii1DFDeriv2`,
   `hasFDerivAt_nemytskii1DFDeriv`, `semilinear1DReducedHessian`,
   `semilinear1D_ssc_quadratic_growth_vi`): instantiates the abstract theory for
   `-κ_c y'' + c₀ y + φ(y) = f₀ + B u` on `BoxH1Zero1D α₀ β₀` for any `φ ∈ C²(ℝ)` with `φ' ≥ 0`,
   using the Sobolev embedding `H¹₀(α₀, β₀) ↪ L^∞` (`contRep1D_abs_le`).

## References

* [casasm1986]
* [bonnans2000]
* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SobolevElliptic
open scoped ENNReal NNReal

namespace OptimizationDynamics.OptimalControl.SemilinearSSC

section SolutionOperatorDerivative

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Totalized Lax–Milgram solution operator mapping non-coercive forms to `0`, used to state
Fréchet differentiability of `L ↦ solutionOperator L _` on the open set of coercive forms. -/
def solutionOperatorOf (L : V →L[ℝ] V →L[ℝ] ℝ) : StrongDual ℝ V →L[ℝ] V :=
  by
    classical
    exact if h : IsCoercive L then solutionOperator L h else 0

lemma solutionOperatorOf_eq {L : V →L[ℝ] V →L[ℝ] ℝ} (hL : IsCoercive L) :
    solutionOperatorOf L = solutionOperator L hL := by
  classical
  simp [solutionOperatorOf, hL]

omit [CompleteSpace V] in
/-- A bounded perturbation of norm strictly less than `c / 2` preserves coercivity with
constant `c / 2`. -/
lemma isCoercive_of_norm_sub_lt {L₀ L : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ L₀ v v) (hdist : ‖L - L₀‖ < c / 2) :
    IsCoercive L ∧ ∀ v : V, (c / 2) * ‖v‖ * ‖v‖ ≤ L v v := by
  have hco : ∀ v : V, (c / 2) * ‖v‖ * ‖v‖ ≤ L v v := fun v ↦ by
    have hdiff : |(L - L₀) v v| ≤ ‖L - L₀‖ * ‖v‖ * ‖v‖ := by
      calc |(L - L₀) v v|
          ≤ ‖(L - L₀) v‖ * ‖v‖ := by
            simpa only [Real.norm_eq_abs] using ((L - L₀) v).le_opNorm v
        _ ≤ (‖L - L₀‖ * ‖v‖) * ‖v‖ :=
            mul_le_mul_of_nonneg_right ((L - L₀).le_opNorm v) (norm_nonneg v)
        _ = ‖L - L₀‖ * ‖v‖ * ‖v‖ := by ring
    have hlow : -(‖L - L₀‖ * ‖v‖ * ‖v‖) ≤ L v v - L₀ v v := by
      have := (abs_le.mp hdiff).1
      simpa only [sub_apply] using this
    have hmul : ‖L - L₀‖ * ‖v‖ * ‖v‖ ≤ (c / 2) * ‖v‖ * ‖v‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hdist.le (norm_nonneg v)) (norm_nonneg v)
    linarith [hco₀ v]
  exact ⟨⟨c / 2, half_pos hc, hco⟩, hco⟩

/-- Resolvent identity for two coercive bilinear forms:
`S_L ℓ - S_{L₀} ℓ = -S_L ((L - L₀) (S_{L₀} ℓ))`. -/
lemma solutionOperator_sub_eq {L₀ L : V →L[ℝ] V →L[ℝ] ℝ} (hL₀ : IsCoercive L₀)
    (hL : IsCoercive L) (ℓ : StrongDual ℝ V) :
    solutionOperator L hL ℓ - solutionOperator L₀ hL₀ ℓ =
      -solutionOperator L hL ((L - L₀) (solutionOperator L₀ hL₀ ℓ)) := by
  have heq : solutionOperator L hL ℓ - solutionOperator L₀ hL₀ ℓ =
      solutionOperator L hL (-((L - L₀) (solutionOperator L₀ hL₀ ℓ))) := by
    refine solutionOperator_unique L hL fun v ↦ ?_
    rw [map_sub, sub_apply, solutionOperator_spec L hL ℓ v, neg_apply, sub_apply, sub_apply]
    have h0 := solutionOperator_spec L₀ hL₀ ℓ v
    linarith
  rw [heq, map_neg]

/-- Operator-norm Lipschitz bound for the Lax–Milgram inverse near a coercive form `L₀`. -/
lemma solutionOperator_opNorm_sub_le {L₀ L : V →L[ℝ] V →L[ℝ] ℝ} {c : ℝ} (hc : 0 < c)
    (hco₀ : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ L₀ v v) (hdist : ‖L - L₀‖ < c / 2) :
    ‖solutionOperatorOf L - solutionOperatorOf L₀‖ ≤ (2 / c ^ 2) * ‖L - L₀‖ := by
  have hL₀ : IsCoercive L₀ := ⟨c, hc, hco₀⟩
  obtain ⟨hL, hcoL⟩ := isCoercive_of_norm_sub_lt hc hco₀ hdist
  rw [solutionOperatorOf_eq hL, solutionOperatorOf_eq hL₀]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ℓ ↦ ?_
  rw [sub_apply, solutionOperator_sub_eq hL₀ hL ℓ, norm_neg]
  have h1 := solutionOperator_norm_le L hL (half_pos hc) hcoL
    ((L - L₀) (solutionOperator L₀ hL₀ ℓ))
  have h2 : ‖(L - L₀) (solutionOperator L₀ hL₀ ℓ)‖ ≤ ‖L - L₀‖ * ‖solutionOperator L₀ hL₀ ℓ‖ :=
    (L - L₀).le_opNorm _
  have h3 := solutionOperator_norm_le L₀ hL₀ hc hco₀ ℓ
  calc ‖solutionOperator L hL ((L - L₀) (solutionOperator L₀ hL₀ ℓ))‖
      ≤ ‖(L - L₀) (solutionOperator L₀ hL₀ ℓ)‖ / (c / 2) := h1
    _ ≤ (‖L - L₀‖ * (‖ℓ‖ / c)) / (c / 2) :=
        div_le_div_of_nonneg_right
          (h2.trans (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))) (half_pos hc).le
    _ = (2 / c ^ 2) * ‖L - L₀‖ * ‖ℓ‖ := by field_simp [hc.ne']

/-- Bounded linear Fréchet derivative of `L ↦ solutionOperatorOf L` at a coercive form `L₀`:
`H ↦ -(L₀⁻¹ ∘ H ∘ L₀⁻¹)`. -/
def solutionOperatorFDeriv (L₀ : V →L[ℝ] V →L[ℝ] ℝ) (hL₀ : IsCoercive L₀) :
    (V →L[ℝ] V →L[ℝ] ℝ) →L[ℝ] (StrongDual ℝ V →L[ℝ] V) :=
  let S₀ := solutionOperator L₀ hL₀
  LinearMap.mkContinuous
    { toFun := fun H ↦ -(S₀.comp (H.comp S₀))
      map_add' := fun H₁ H₂ ↦ by ext ℓ; simp [add_apply]; abel
      map_smul' := fun r H ↦ by ext ℓ; simp [smul_apply] }
    (‖S₀‖ ^ 2)
    (fun H ↦ by
      change ‖-(S₀.comp (H.comp S₀))‖ ≤ ‖S₀‖ ^ 2 * ‖H‖
      rw [norm_neg]
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ℓ ↦ ?_
      simp only [ContinuousLinearMap.comp_apply]
      calc ‖S₀ (H (S₀ ℓ))‖
          ≤ ‖S₀‖ * ‖H (S₀ ℓ)‖ := S₀.le_opNorm _
        _ ≤ ‖S₀‖ * (‖H‖ * ‖S₀ ℓ‖) := mul_le_mul_of_nonneg_left (H.le_opNorm _) (norm_nonneg S₀)
        _ ≤ ‖S₀‖ * (‖H‖ * (‖S₀‖ * ‖ℓ‖)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (S₀.le_opNorm ℓ) (norm_nonneg H)) (norm_nonneg S₀)
        _ = ‖S₀‖ ^ 2 * ‖H‖ * ‖ℓ‖ := by ring)

/-- **Fréchet differentiability of the Lax–Milgram solution operator** with respect to the
bilinear form `L` around any coercive form `L₀`. -/
@[main_result, folklore]
theorem hasFDerivAt_solutionOperatorOf (L₀ : V →L[ℝ] V →L[ℝ] ℝ) (hL₀ : IsCoercive L₀) :
    HasFDerivAt solutionOperatorOf (solutionOperatorFDeriv L₀ hL₀) L₀ := by
  set c := coerciveConst L₀ hL₀
  have hc : 0 < c := coerciveConst_pos L₀ hL₀
  have hco₀ : ∀ v : V, c * ‖v‖ * ‖v‖ ≤ L₀ v v := coerciveConst_spec L₀ hL₀
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let K : ℝ := 2 / c ^ 3 + 1
  have hK : 0 < K := by positivity
  let δ : ℝ := min (c / 2) (ε / K)
  have hδ : 0 < δ := lt_min (half_pos hc) (div_pos hε hK)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ, fun H hH ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hH
  have hH_c : ‖(L₀ + H) - L₀‖ < c / 2 := by
    rw [add_sub_cancel_left]; exact hH.trans_le (min_le_left _ _)
  obtain ⟨hL, _⟩ := isCoercive_of_norm_sub_lt hc hco₀ hH_c
  change ‖solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀ -
    solutionOperatorFDeriv L₀ hL₀ H‖ ≤ ε * ‖H‖
  have hsub_op : ‖solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀‖ ≤ (2 / c ^ 2) * ‖H‖ := by
    simpa only [add_sub_cancel_left] using solutionOperator_opNorm_sub_le hc hco₀ hH_c
  have hS₀_norm : ‖solutionOperator L₀ hL₀‖ ≤ c⁻¹ := by
    refine ContinuousLinearMap.opNorm_le_bound _ (inv_nonneg.mpr hc.le) fun ℓ ↦ ?_
    simpa only [div_eq_inv_mul] using solutionOperator_norm_le L₀ hL₀ hc hco₀ ℓ
  have hrem_op : ‖solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀ -
      solutionOperatorFDeriv L₀ hL₀ H‖ ≤ (2 / c ^ 3) * ‖H‖ ^ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun ℓ ↦ ?_
    have heq_apply :
        (solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀ -
          solutionOperatorFDeriv L₀ hL₀ H) ℓ =
        -(solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀)
          (H (solutionOperator L₀ hL₀ ℓ)) := by
      simp only [sub_apply, solutionOperatorFDeriv, LinearMap.mkContinuous_apply,
        LinearMap.coe_mk, AddHom.coe_mk, neg_apply, ContinuousLinearMap.comp_apply,
        solutionOperatorOf_eq hL, solutionOperatorOf_eq hL₀]
      have hres := solutionOperator_sub_eq hL₀ hL ℓ
      rw [add_sub_cancel_left] at hres
      rw [hres]
      abel
    rw [heq_apply, norm_neg]
    calc ‖(solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀)
            (H (solutionOperator L₀ hL₀ ℓ))‖
        ≤ ‖solutionOperatorOf (L₀ + H) - solutionOperatorOf L₀‖ *
            ‖H (solutionOperator L₀ hL₀ ℓ)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ((2 / c ^ 2) * ‖H‖) * (‖H‖ * ‖solutionOperator L₀ hL₀ ℓ‖) :=
          mul_le_mul hsub_op (H.le_opNorm _) (norm_nonneg _) (by positivity)
      _ ≤ ((2 / c ^ 2) * ‖H‖) * (‖H‖ * (c⁻¹ * ‖ℓ‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left
              (by simpa only [div_eq_inv_mul] using solutionOperator_norm_le L₀ hL₀ hc hco₀ ℓ)
              (norm_nonneg H)) (by positivity)
      _ = (2 / c ^ 3) * ‖H‖ ^ 2 * ‖ℓ‖ := by field_simp [hc.ne']
  have hle : (2 / c ^ 3) * ‖H‖ ^ 2 ≤ ε * ‖H‖ := by
    have hH_le : ‖H‖ ≤ ε / K := (hH.trans_le (min_le_right _ _)).le
    have h1 : (2 / c ^ 3) * ‖H‖ ≤ K * ‖H‖ := by
      dsimp only [K]; nlinarith [norm_nonneg H]
    have h2 : K * ‖H‖ ≤ ε := (le_div_iff₀' hK).mp hH_le
    calc (2 / c ^ 3) * ‖H‖ ^ 2 = ((2 / c ^ 3) * ‖H‖) * ‖H‖ := by ring
      _ ≤ ε * ‖H‖ := mul_le_mul_of_nonneg_right (h1.trans h2) (norm_nonneg H)
  exact hrem_op.trans hle

end SolutionOperatorDerivative

section AbstractC2Semilinear

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Second Fréchet derivative of the abstract semilinear solution map `S(ℓ)` at `ℓ₀`:
`δℓ₁ ↦ (δℓ₂ ↦ -L₀ (D2N (L₀ δℓ₁) (L₀ δℓ₂)))`, where `L₀ = (a + DN (S ℓ₀))⁻¹`. -/
def semilinearSecondFDeriv (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ₀ : StrongDual ℝ V) (DN : V → V →L[ℝ] StrongDual ℝ V)
    (D2N : V →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h) :
    StrongDual ℝ V →L[ℝ] (StrongDual ℝ V →L[ℝ] V) :=
  let y₀ := semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀
  have ha_lin : IsCoercive (a + DN y₀) := ⟨c, hc, fun v ↦ by
    change c * ‖v‖ * ‖v‖ ≤ a v v + DN y₀ v v
    linarith [hco v, hDN_pos y₀ v]⟩
  let L₀ := solutionOperator (a + DN y₀) ha_lin
  ((solutionOperatorFDeriv (a + DN y₀) ha_lin).comp D2N).comp L₀

lemma semilinearSecondFDeriv_apply (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ₀ : StrongDual ℝ V) (DN : V → V →L[ℝ] StrongDual ℝ V)
    (D2N : V →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h) (δℓ₁ δℓ₂ : StrongDual ℝ V) :
    let y₀ := semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀
    let ha_lin : IsCoercive (a + DN y₀) := ⟨c, hc, fun v ↦ by
      change c * ‖v‖ * ‖v‖ ≤ a v v + DN y₀ v v
      linarith [hco v, hDN_pos y₀ v]⟩
    let L₀ := solutionOperator (a + DN y₀) ha_lin
    semilinearSecondFDeriv a hc hco N hN_mono hN_hemi ℓ₀ DN D2N hDN_pos δℓ₁ δℓ₂ =
      -L₀ (D2N (L₀ δℓ₁) (L₀ δℓ₂)) := rfl

/-- **Second-order Fréchet differentiability of strongly monotone semilinear PDE solution maps**:
if `N` has derivative `DN` in a neighborhood of `y₀ = S ℓ₀` with positive semidefinite
linearization `0 ≤ DN y h h`, and `DN` is Fréchet differentiable at `y₀` with derivative `D2N`,
then `ℓ ↦ fderiv ℝ S ℓ` is Fréchet differentiable at `ℓ₀` with derivative
`semilinearSecondFDeriv`. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinearSolution_deriv (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (ℓ₀ : StrongDual ℝ V) (DN : V → V →L[ℝ] StrongDual ℝ V)
    (D2N : V →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h)
    (hN_d1 : ∀ᶠ y in 𝓝 (semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀),
      HasFDerivAt N (DN y) y)
    (hN_d2 : HasFDerivAt DN D2N (semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀)) :
    HasFDerivAt (fun ℓ ↦ fderiv ℝ (semilinearSolution a hc hco N hN_mono hN_hemi) ℓ)
      (semilinearSecondFDeriv a hc hco N hN_mono hN_hemi ℓ₀ DN D2N hDN_pos) ℓ₀ := by
  set S := semilinearSolution a hc hco N hN_mono hN_hemi
  set y₀ := S ℓ₀
  have ha_lin : IsCoercive (a + DN y₀) := ⟨c, hc, fun v ↦ by
    change c * ‖v‖ * ‖v‖ ≤ a v v + DN y₀ v v
    linarith [hco v, hDN_pos y₀ v]⟩
  have hS_cont : ContinuousAt S ℓ₀ := by
    have hlip : LipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ S :=
      LipschitzWith.of_dist_le_mul fun ℓ₁ ℓ₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact semilinearSolution_lipschitz a hc hco N hN_mono hN_hemi ℓ₁ ℓ₂
    exact hlip.continuous.continuousAt
  have hev_eq : (fun ℓ ↦ fderiv ℝ S ℓ) =ᶠ[𝓝 ℓ₀] fun ℓ ↦ solutionOperatorOf (a + DN (S ℓ)) := by
    filter_upwards [hS_cont.tendsto.eventually hN_d1] with ℓ hN_ℓ
    have hco_ℓ : IsCoercive (a + DN (S ℓ)) := ⟨c, hc, fun v ↦ by
      change c * ‖v‖ * ‖v‖ ≤ a v v + DN (S ℓ) v v
      linarith [hco v, hDN_pos (S ℓ) v]⟩
    have hf := hasFDerivAt_semilinearSolution a hc hco N hN_mono hN_hemi ℓ (DN (S ℓ))
      (hDN_pos (S ℓ)) hN_ℓ
    rw [hf.fderiv, solutionOperatorOf_eq hco_ℓ]
  have hS_d1 := hasFDerivAt_semilinearSolution a hc hco N hN_mono hN_hemi ℓ₀ (DN y₀)
    (hDN_pos y₀) hN_d1.self_of_nhds
  have hcomp_form : HasFDerivAt (fun ℓ ↦ a + DN (S ℓ))
      (D2N.comp (solutionOperator (a + DN y₀) ha_lin)) ℓ₀ :=
    (hN_d2.comp ℓ₀ hS_d1).const_add a
  have hchain := (hasFDerivAt_solutionOperatorOf (a + DN y₀) ha_lin).comp ℓ₀ hcomp_form
  exact (hchain.congr_of_eventuallyEq hev_eq).congr_fderiv rfl

end AbstractC2Semilinear

section AbstractSSC

variable {U V H : Type*}
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace U] in
/-- **Abstract Second-Order Sufficient Condition (SSC) implies local quadratic growth**:
if `u* ∈ K` satisfies the first-order VI `DJ(u*)(v - u*) ≥ 0` on convex `K`, `fderiv ℝ J` is
Fréchet differentiable at `u*` with derivative `Hess`, and `Hess (v - u*) (v - u*) ≥ δ ‖v - u*‖²`
for all `v ∈ K`, then `J u - J u* ≥ (δ / 4) ‖u - u*‖²` for all `u ∈ K` close to `u*`. -/
@[main_result, folklore]
theorem quadratic_growth_of_ssc_full {J : U → ℝ} {Hess : U →L[ℝ] StrongDual ℝ U}
    {K : Set U} (_hK : Convex ℝ K) {uStar : U} (_huStar : uStar ∈ K)
    (hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u)
    (hvi : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar))
    (hgrad : HasFDerivAt (fun u ↦ fderiv ℝ J u) Hess uStar)
    {δ : ℝ} (hδ : 0 < δ)
    (hssc : ∀ v ∈ K, δ * ‖v - uStar‖ ^ 2 ≤ Hess (v - uStar) (v - uStar)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤ J u - J uStar := by
  have hrem_ev := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO_nhds_zero.mp hgrad)
    (c := δ / 4) (by positivity)
  obtain ⟨ρ₁, hρ₁, hball₁⟩ := Metric.mem_nhds_iff.mp hrem_ev
  obtain ⟨ρ₂, hρ₂, hball₂⟩ := Metric.mem_nhds_iff.mp hJ_diff
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun u hu hdist ↦ ?_⟩
  set d : U := u - uStar
  let g : ℝ → ℝ := fun t ↦
    J (uStar + t • d) - J uStar - t * fderiv ℝ J uStar d - (t ^ 2 / 2) * Hess d d
  have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt g ((fderiv ℝ J (uStar + t • d) - fderiv ℝ J uStar - Hess (t • d)) d) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ uStar + s • d) d t := by
      simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const d).const_add uStar
    have hmem_diff : uStar + t • d ∈ Metric.ball uStar ρ₂ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt
        (hdist.trans_le (min_le_right _ _))
    have hJ_t : HasDerivAt (fun s : ℝ ↦ J (uStar + s • d))
        (fderiv ℝ J (uStar + t • d) d) t :=
      (hball₂ hmem_diff).hasFDerivAt.comp_hasDerivAt t hline
    have hlin_t : HasDerivAt (fun s : ℝ ↦ s * fderiv ℝ J uStar d) (fderiv ℝ J uStar d) t := by
      simpa only [one_mul, id_eq] using (hasDerivAt_id t).mul_const (fderiv ℝ J uStar d)
    have hquad_t : HasDerivAt (fun s : ℝ ↦ (s ^ 2 / 2) * Hess d d) (t * Hess d d) t := by
      have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
        convert ((hasDerivAt_pow 2 t).div_const 2) using 1; ring
      exact hp.mul_const (Hess d d)
    have htot := ((hJ_t.sub_const (J uStar)).sub hlin_t).sub hquad_t
    refine htot.congr_deriv ?_
    simp only [sub_apply, map_smul, smul_apply, smul_eq_mul]
  have hg_bnd : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(fderiv ℝ J (uStar + t • d) - fderiv ℝ J uStar - Hess (t • d)) d‖ ≤
        (δ / 4) * ‖d‖ ^ 2 := by
    intro t ht
    have htd_ball : t • d ∈ Metric.ball (0 : U) ρ₁ := by
      rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg d) ht.2).trans_lt (hdist.trans_le (min_le_left _ _))
    have hrem := hball₁ htd_ball
    rw [Set.mem_ofPred_eq] at hrem
    calc ‖(fderiv ℝ J (uStar + t • d) - fderiv ℝ J uStar - Hess (t • d)) d‖
        ≤ ‖fderiv ℝ J (uStar + t • d) - fderiv ℝ J uStar - Hess (t • d)‖ * ‖d‖ :=
          ContinuousLinearMap.le_opNorm _ d
      _ ≤ ((δ / 4) * ‖t • d‖) * ‖d‖ := mul_le_mul_of_nonneg_right hrem (norm_nonneg d)
      _ = (δ / 4) * (t * ‖d‖) * ‖d‖ := by rw [norm_smul, Real.norm_of_nonneg ht.1]
      _ ≤ (δ / 4) * (1 * ‖d‖) * ‖d‖ := by gcongr; exact ht.2
      _ = (δ / 4) * ‖d‖ ^ 2 := by ring
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 1)
    (fun t ht ↦ (hg_deriv t ht).hasDerivWithinAt) hg_bnd (convex_Icc 0 1)
    (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
  have hg0 : g 0 = 0 := by simp [g]
  have hg1 : g 1 = J u - J uStar - fderiv ℝ J uStar d - (1 / 2 : ℝ) * Hess d d := by
    simp [g, d, add_sub_cancel]
  rw [hg1, hg0, sub_zero, Real.norm_eq_abs, show ‖(1 : ℝ) - 0‖ = 1 by norm_num, mul_one] at hmvt
  have hlow := (abs_le.mp hmvt).1
  linarith [hvi u hu, hssc u hu]

/-- Reduced quadratic tracking objective for the abstract semilinear PDE state map
`u ↦ semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)`. -/
def semilinearReducedObj (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (B : U →L[ℝ] StrongDual ℝ V) (f₀ : StrongDual ℝ V)
    (C : V →L[ℝ] H) (yd : H) (reg : ℝ) (u : U) : ℝ :=
  (1 / 2 : ℝ) * ‖C (semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)) - yd‖ ^ 2 +
    (reg / 2) * ‖u‖ ^ 2

/-- Adjoint state `p(u)` solving the transposed linearized semilinear equation
`(a + DN(y(u))) v p(u) = ⟪C (y(u)) - yd, C v⟫_ℝ`. -/
def semilinearReducedAdjoint (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (B : U →L[ℝ] StrongDual ℝ V) (f₀ : StrongDual ℝ V)
    (C : V →L[ℝ] H) (yd : H) (DN : V → V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h) (u : U) : V :=
  let y := semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)
  have ha_lin : IsCoercive (a + DN y) := ⟨c, hc, fun v ↦ by
    change c * ‖v‖ * ‖v‖ ≤ a v v + DN y v v
    linarith [hco v, hDN_pos y v]⟩
  adjointSolutionOperator (a + DN y) ha_lin ((innerSL ℝ (C y - yd)).comp C)

/-- The `ℝ`-linear Riesz map `u ↦ ⟪u, ·⟫_ℝ` as a bounded linear map `E →L[ℝ] StrongDual ℝ E`. -/
def innerDualCLM (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    E →L[ℝ] StrongDual ℝ E :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ innerSL ℝ u
      map_add' := fun u v ↦ by ext w; exact inner_add_left u v w
      map_smul' := fun r u ↦ by
        ext w; simp [innerSL_apply_apply] }
    1
    (fun u ↦ by
      rw [one_mul]
      refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg u) fun w ↦ ?_
      change |⟪u, w⟫_ℝ| ≤ ‖u‖ * ‖w‖
      exact abs_real_inner_le_norm u w)

@[simp]
lemma innerDualCLM_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u w : E) : innerDualCLM E u w = ⟪u, w⟫_ℝ := by
  simp only [innerDualCLM, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk,
    innerSL_apply_apply]

/-- Exact reduced Hessian bilinear operator for semilinear elliptic tracking control:
`H(u)(h₁, h₂) = ⟪C (S'_u h₁), C (S'_u h₂)⟫_H - (D2N (S'_u h₁) (S'_u h₂)) (p u) + reg ⟪h₁, h₂⟫_U`. -/
def semilinearReducedHessian (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (B : U →L[ℝ] StrongDual ℝ V) (f₀ : StrongDual ℝ V)
    (C : V →L[ℝ] H) (yd : H) (reg : ℝ)
    (DN : V → V →L[ℝ] StrongDual ℝ V) (D2N : V →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h) (u : U) : U →L[ℝ] StrongDual ℝ U :=
  let y := semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)
  have ha_lin : IsCoercive (a + DN y) := ⟨c, hc, fun v ↦ by
    change c * ‖v‖ * ‖v‖ ≤ a v v + DN y v v
    linarith [hco v, hDN_pos y v]⟩
  let Su : U →L[ℝ] V := (solutionOperator (a + DN y) ha_lin).comp B
  let p := semilinearReducedAdjoint a hc hco N hN_mono hN_hemi B f₀ C yd DN hDN_pos u
  let t1 : U →L[ℝ] StrongDual ℝ U :=
    LinearMap.mkContinuous₂
      { toFun := fun h₁ ↦
          { toFun := fun h₂ ↦ ⟪C (Su h₁), C (Su h₂)⟫_ℝ
            map_add' := fun x y ↦ by rw [map_add, map_add, inner_add_right]
            map_smul' := fun r x ↦ by
              rw [RingHom.id_apply, map_smul, map_smul, real_inner_smul_right, smul_eq_mul] }
        map_add' := fun x y ↦ by ext z; simp [map_add, inner_add_left]
        map_smul' := fun r x ↦ by ext z; simp [map_smul, real_inner_smul_left] }
      (‖C.comp Su‖ ^ 2)
      (fun h₁ h₂ ↦ by
        calc |⟪C (Su h₁), C (Su h₂)⟫_ℝ|
            ≤ ‖(C.comp Su) h₁‖ * ‖(C.comp Su) h₂‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖C.comp Su‖ * ‖h₁‖) * (‖C.comp Su‖ * ‖h₂‖) :=
              mul_le_mul ((C.comp Su).le_opNorm h₁) ((C.comp Su).le_opNorm h₂)
                (norm_nonneg _) (by positivity)
          _ = ‖C.comp Su‖ ^ 2 * ‖h₁‖ * ‖h₂‖ := by ring)
  let t2 : U →L[ℝ] StrongDual ℝ U :=
    LinearMap.mkContinuous₂
      { toFun := fun h₁ ↦
          { toFun := fun h₂ ↦ (D2N (Su h₁) (Su h₂)) p
            map_add' := fun x y ↦ by rw [map_add, map_add, add_apply]
            map_smul' := fun r x ↦ by rw [RingHom.id_apply, map_smul, map_smul, smul_apply] }
        map_add' := fun x y ↦ by ext z; simp [map_add, add_apply]
        map_smul' := fun r x ↦ by ext z; simp [map_smul, smul_apply] }
      (‖D2N‖ * ‖Su‖ ^ 2 * ‖p‖)
      (fun h₁ h₂ ↦ by
        calc |(D2N (Su h₁) (Su h₂)) p|
            ≤ ‖D2N (Su h₁) (Su h₂)‖ * ‖p‖ := by
              simpa only [Real.norm_eq_abs] using (D2N (Su h₁) (Su h₂)).le_opNorm p
          _ ≤ (‖D2N (Su h₁)‖ * ‖Su h₂‖) * ‖p‖ :=
              mul_le_mul_of_nonneg_right ((D2N (Su h₁)).le_opNorm _) (norm_nonneg p)
          _ ≤ ((‖D2N‖ * ‖Su h₁‖) * ‖Su h₂‖) * ‖p‖ :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (D2N.le_opNorm _) (norm_nonneg _)) (norm_nonneg p)
          _ ≤ ((‖D2N‖ * (‖Su‖ * ‖h₁‖)) * (‖Su‖ * ‖h₂‖)) * ‖p‖ := by
              have h1 := Su.le_opNorm h₁
              have h2 := Su.le_opNorm h₂
              gcongr
          _ = ‖D2N‖ * ‖Su‖ ^ 2 * ‖p‖ * ‖h₁‖ * ‖h₂‖ := by ring)
  t1 - t2 + reg • innerDualCLM U

omit [CompleteSpace U] [CompleteSpace H] in
/-- **First-order Fréchet derivative of `semilinearReducedObj`** via the linearized state
derivative `S'`. -/
theorem hasFDerivAt_semilinearReducedObj (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (B : U →L[ℝ] StrongDual ℝ V) (f₀ : StrongDual ℝ V)
    (C : V →L[ℝ] H) (yd : H) (reg : ℝ)
    (DN : V → V →L[ℝ] StrongDual ℝ V) (hDN_pos : ∀ y h : V, 0 ≤ DN y h h)
    {u : U}
    (hN_d1 : HasFDerivAt N (DN (semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)))
      (semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀))) :
    let y := semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀)
    let ha_lin : IsCoercive (a + DN y) := ⟨c, hc, fun v ↦ by
      change c * ‖v‖ * ‖v‖ ≤ a v v + DN y v v
      linarith [hco v, hDN_pos y v]⟩
    HasFDerivAt (semilinearReducedObj a hc hco N hN_mono hN_hemi B f₀ C yd reg)
      ((innerSL ℝ (C y - yd)).comp (C.comp ((solutionOperator (a + DN y) ha_lin).comp B)) +
        reg • innerSL ℝ u) u := by
  intro y ha_lin
  have hS := hasFDerivAt_semilinearSolution a hc hco N hN_mono hN_hemi (B u + f₀) (DN y)
    (hDN_pos y) hN_d1
  dsimp only at hS
  have hSu : HasFDerivAt (fun z ↦ semilinearSolution a hc hco N hN_mono hN_hemi (B z + f₀))
      ((solutionOperator (a + DN y) ha_lin).comp B) u :=
    HasFDerivAt.comp (g := semilinearSolution a hc hco N hN_mono hN_hemi)
      u hS (B.hasFDerivAt.add_const f₀)
  have hobs : HasFDerivAt
      (fun z ↦ C (semilinearSolution a hc hco N hN_mono hN_hemi (B z + f₀)) - yd)
      (C.comp ((solutionOperator (a + DN y) ha_lin).comp B)) u :=
    (C.hasFDerivAt.comp u hSu).sub_const yd
  have htot := (hobs.norm_sq.const_mul (1 / 2 : ℝ)).add
    ((hasFDerivAt_id u).norm_sq.const_mul (reg / 2))
  refine htot.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    ContinuousLinearMap.id_apply, smul_eq_mul, nsmul_eq_mul]
  norm_num; ring

omit [CompleteSpace U] [CompleteSpace H] in
/-- **Fréchet derivative of the reduced gradient equals the adjoint reduced Hessian**
`semilinearReducedHessian`. -/
@[main_result, folklore]
theorem hasFDerivAt_semilinearReducedGrad (a : V →L[ℝ] V →L[ℝ] ℝ) {c : ℝ} (hc : 0 < c)
    (hco : ∀ v, c * ‖v‖ * ‖v‖ ≤ a v v) (N : V → StrongDual ℝ V)
    (hN_mono : IsMonotoneOn N univ) (hN_hemi : VI.IsHemicontinuousOn N univ)
    (B : U →L[ℝ] StrongDual ℝ V) (f₀ : StrongDual ℝ V)
    (C : V →L[ℝ] H) (yd : H) (reg : ℝ)
    (DN : V → V →L[ℝ] StrongDual ℝ V) (D2N : V →L[ℝ] V →L[ℝ] StrongDual ℝ V)
    (hDN_pos : ∀ y h : V, 0 ≤ DN y h h) (uStar : U)
    (hN_d1 : ∀ᶠ y in 𝓝 (semilinearSolution a hc hco N hN_mono hN_hemi (B uStar + f₀)),
      HasFDerivAt N (DN y) y)
    (hN_d2 : HasFDerivAt DN D2N (semilinearSolution a hc hco N hN_mono hN_hemi (B uStar + f₀))) :
    HasFDerivAt
      (fun u ↦ fderiv ℝ (semilinearReducedObj a hc hco N hN_mono hN_hemi B f₀ C yd reg) u)
      (semilinearReducedHessian a hc hco N hN_mono hN_hemi B f₀ C yd reg DN D2N hDN_pos uStar)
      uStar := by
  set S := semilinearSolution a hc hco N hN_mono hN_hemi
  set Su_fun : U → V := fun u ↦ S (B u + f₀)
  set yStar := Su_fun uStar
  have ha_lin : IsCoercive (a + DN yStar) := ⟨c, hc, fun v ↦ by
    change c * ‖v‖ * ‖v‖ ≤ a v v + DN yStar v v
    linarith [hco v, hDN_pos yStar v]⟩
  let L₀ : StrongDual ℝ V →L[ℝ] V := solutionOperator (a + DN yStar) ha_lin
  let S' : U →L[ℝ] V := L₀.comp B
  have hSu_cont : ContinuousAt Su_fun uStar := by
    have hlip : LipschitzWith ⟨c⁻¹, inv_nonneg.mpr hc.le⟩ S :=
      LipschitzWith.of_dist_le_mul fun ℓ₁ ℓ₂ ↦ by
        rw [dist_eq_norm, dist_eq_norm]
        exact semilinearSolution_lipschitz a hc hco N hN_mono hN_hemi ℓ₁ ℓ₂
    exact (hlip.continuous.comp (B.continuous.add continuous_const)).continuousAt
  have hev_grad :
      (fun u ↦ fderiv ℝ (semilinearReducedObj a hc hco N hN_mono hN_hemi B f₀ C yd reg) u)
        =ᶠ[𝓝 uStar]
      fun u ↦ ((innerDualCLM H (C (Su_fun u) - yd)).comp
        (C.comp ((solutionOperatorOf (a + DN (Su_fun u))).comp B)) +
          reg • innerDualCLM U u) := by
    filter_upwards [hSu_cont.tendsto.eventually hN_d1] with u hN_u
    have hco_u : IsCoercive (a + DN (Su_fun u)) := ⟨c, hc, fun v ↦ by
      change c * ‖v‖ * ‖v‖ ≤ a v v + DN (Su_fun u) v v
      linarith [hco v, hDN_pos (Su_fun u) v]⟩
    have hf := hasFDerivAt_semilinearReducedObj a hc hco N hN_mono hN_hemi B f₀ C yd reg
      DN hDN_pos hN_u
    rw [hf.fderiv, solutionOperatorOf_eq hco_u]
    rfl
  have hSu_d1 : HasFDerivAt Su_fun S' uStar := by
    have hS := hasFDerivAt_semilinearSolution a hc hco N hN_mono hN_hemi (B uStar + f₀) (DN yStar)
      (hDN_pos yStar) hN_d1.self_of_nhds
    dsimp only at hS
    exact HasFDerivAt.comp uStar hS (B.hasFDerivAt.add_const f₀)
  have h_res_d : HasFDerivAt (fun u ↦ innerDualCLM H (C (Su_fun u) - yd))
      ((innerDualCLM H).comp (C.comp S')) uStar :=
    (innerDualCLM H).hasFDerivAt.comp uStar ((C.hasFDerivAt.comp uStar hSu_d1).sub_const yd)
  have h_form_d : HasFDerivAt (fun u ↦ a + DN (Su_fun u)) (D2N.comp S') uStar :=
    (hN_d2.comp uStar hSu_d1).const_add a
  have h_inv_d : HasFDerivAt (fun u ↦ solutionOperatorOf (a + DN (Su_fun u)))
      ((solutionOperatorFDeriv (a + DN yStar) ha_lin).comp (D2N.comp S')) uStar :=
    HasFDerivAt.comp (g := solutionOperatorOf) uStar
      (hasFDerivAt_solutionOperatorOf (a + DN yStar) ha_lin) h_form_d
  let preB : (StrongDual ℝ V →L[ℝ] V) →L[ℝ] (U →L[ℝ] V) :=
    ContinuousLinearMap.compL ℝ U (StrongDual ℝ V) V |>.flip B
  let postC : (U →L[ℝ] V) →L[ℝ] (U →L[ℝ] H) :=
    ContinuousLinearMap.compL ℝ U V H C
  have h_lin_d : HasFDerivAt
      (fun u ↦ C.comp ((solutionOperatorOf (a + DN (Su_fun u))).comp B))
      (postC.comp (preB.comp ((solutionOperatorFDeriv (a + DN yStar) ha_lin).comp (D2N.comp S'))))
      uStar :=
    (postC.comp preB).hasFDerivAt.comp uStar h_inv_d
  have h_prod := (h_res_d.clm_comp h_lin_d).add
    (((innerDualCLM U).hasFDerivAt (x := uStar)).const_smul reg)
  refine (h_prod.congr_of_eventuallyEq hev_grad).congr_fderiv ?_
  ext h₁ h₂
  have h_adj :
      ⟪C yStar - yd, C (-L₀ (D2N (S' h₁) (S' h₂)))⟫_ℝ =
        -(D2N (S' h₁) (S' h₂))
          (semilinearReducedAdjoint a hc hco N hN_mono hN_hemi B f₀ C yd DN hDN_pos uStar) := by
    rw [map_neg, inner_neg_right]
    congr 1
    have hpair := solutionOperator_adjoint_pairing (a + DN yStar) ha_lin
      (D2N (S' h₁) (S' h₂)) ((innerSL ℝ (C yStar - yd)).comp C)
    simpa only [ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      semilinearReducedAdjoint, L₀] using hpair.symm
  simp only [add_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    smul_eq_mul, semilinearReducedHessian, LinearMap.mkContinuous₂_apply,
    LinearMap.coe_mk, AddHom.coe_mk,
    preB, postC, ContinuousLinearMap.compL_apply, ContinuousLinearMap.flip_apply,
    solutionOperatorFDeriv, LinearMap.mkContinuous_apply, neg_apply,
    innerDualCLM_apply]
  have hsol_eq : solutionOperatorOf (a + DN (Su_fun uStar)) =
      solutionOperator (a + DN yStar) ha_lin := solutionOperatorOf_eq ha_lin
  rw [hsol_eq]
  change ⟪C yStar - yd, C (-L₀ (D2N (S' h₁) (S' h₂)))⟫_ℝ +
      ⟪C (S' h₁), C (S' h₂)⟫_ℝ + reg * ⟪h₁, h₂⟫_ℝ =
    ⟪C (S' h₁), C (S' h₂)⟫_ℝ -
      (D2N (S' h₁) (S' h₂))
        (semilinearReducedAdjoint a hc hco N hN_mono hN_hemi B f₀ C yd DN hDN_pos uStar) +
      reg * ⟪h₁, h₂⟫_ℝ
  rw [h_adj]; ring

end AbstractSSC

section OneDimC2Semilinear

private lemma h1ZeroDeriv1D_norm_le' (α β : ℝ) (u : BoxH1Zero1D α β) :
    ‖h1ZeroDeriv1D α β u‖ ≤ ‖u‖ := by
  rw [h1ZeroDeriv1D_norm]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by
    rw [boxH1Zero_norm_sq, Fin.sum_univ_one]; exact le_add_of_nonneg_left (sq_nonneg _))

private lemma contRep1D_sup_le (α β : ℝ) (hαβ : α < β) (u : BoxH1Zero1D α β)
    {t : ℝ} (ht : t ∈ Icc α β) :
    |contRep1D α β u t| ≤ √(β - α) * ‖u‖ :=
  (contRep1D_abs_le α β hαβ.le u ht).trans
    (mul_le_mul_of_nonneg_left (h1ZeroDeriv1D_norm_le' α β u) (Real.sqrt_nonneg _))

private lemma l2_abs_mul_integral_le' {μ : Measure ℝ} (f g : Lp ℝ 2 μ) :
    ∫ t, |(f : ℝ → ℝ) t| * |(g : ℝ → ℝ) t| ∂μ ≤ ‖f‖ * ‖g‖ := by
  let fA : Lp ℝ 2 μ := (Lp.memLp f).norm.toLp (fun t ↦ ‖(f : ℝ → ℝ) t‖)
  let gA : Lp ℝ 2 μ := (Lp.memLp g).norm.toLp (fun t ↦ ‖(g : ℝ → ℝ) t‖)
  have hfA : ‖fA‖ = ‖f‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp] with t ht
    dsimp only [fA]; rw [ht]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
    rw [← sq, ← sq, sq_abs]
  have hgA : ‖gA‖ = ‖g‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp g).norm.coeFn_toLp] with t ht
    dsimp only [gA]; rw [ht]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs]
    rw [← sq, ← sq, sq_abs]
  have hin : ∫ t, |(f : ℝ → ℝ) t| * |(g : ℝ → ℝ) t| ∂μ = ⟪fA, gA⟫_ℝ := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(Lp.memLp f).norm.coeFn_toLp, (Lp.memLp g).norm.coeFn_toLp] with t htf htg
    dsimp only [fA, gA]; rw [htf, htg]
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, Real.norm_eq_abs, mul_comm]
  rw [hin, ← hfA, ← hgA]
  exact real_inner_le_norm fA gA

private lemma integrable_cont_mul_l2_l2 {α β : ℝ} {w : ℝ → ℝ}
    (hw_cont : Continuous w) {B : ℝ}
    (hw_bnd : ∀ t ∈ Ioo α β, |w t| ≤ B)
    (f g : Lp ℝ 2 (intervalMeasure α β)) :
    Integrable (fun t ↦ w t * (f : ℝ → ℝ) t * (g : ℝ → ℝ) t) (intervalMeasure α β) := by
  have hdom : Integrable (fun t ↦ B * |(f : ℝ → ℝ) t| * |(g : ℝ → ℝ) t|) (intervalMeasure α β) :=
    (((Lp.memLp f).norm.const_mul B).integrable_mul (Lp.memLp g).norm).congr
      (Eventually.of_forall fun t ↦ by simp only [Pi.mul_apply, Real.norm_eq_abs])
  have hmeas : AEStronglyMeasurable (fun t ↦ w t * (f : ℝ → ℝ) t * (g : ℝ → ℝ) t)
      (intervalMeasure α β) :=
    (hw_cont.aestronglyMeasurable.mul (Lp.aestronglyMeasurable f)).mul (Lp.aestronglyMeasurable g)
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hw_bnd t ht) (abs_nonneg _)) (abs_nonneg _)

lemma contDiff2_to1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ∞) φ) :
    ContDiff ℝ (1 : ℕ∞) φ :=
  hφ.of_le (WithTop.coe_le_coe.mpr (by decide : (1 : ℕ∞) ≤ 2))

lemma contDiff2_deriv_contDiff1 {φ : ℝ → ℝ} (hφ : ContDiff ℝ (2 : ℕ∞) φ) :
    ContDiff ℝ (1 : ℕ∞) (deriv φ) :=
  (contDiff_succ_iff_deriv.mp (hφ.of_le le_rfl)).2.2

private lemma dual_lpMulOp_apply (α β : ℝ) (w : ℝ → ℝ)
    (hw_meas : AEStronglyMeasurable w (intervalMeasure α β)) {M : ℝ} (hM : 0 ≤ M)
    (hw_bnd : ∀ᵐ x ∂intervalMeasure α β, |w x| ≤ M) (h₂ v : BoxH1Zero1D α β) :
    (((h1ZeroL2Dual (const1 α) (const1 β)).comp
        (boxToIntervalL2 α β).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
        ((lpMulOp (intervalMeasure α β) w hw_meas hM hw_bnd).comp (h1ZeroVal1D α β)))
        h₂ v =
      ∫ t in Ioo α β, w t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t := by
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h1ZeroL2Dual_apply,
    ← boxToIntervalL2_inner α β, ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv,
    (boxToIntervalL2 α β).apply_symm_apply]
  exact inner_lpMulOp_eq_integral (intervalMeasure α β) w hw_meas hM hw_bnd
    (h1ZeroVal1D α β h₂) (h1ZeroVal1D α β v)

private lemma integrable_cont_comp_l2_l2 {α β : ℝ} (hαβ : α < β) {g : ℝ → ℝ}
    (hg : Continuous g) (w h₂ v : BoxH1Zero1D α β) :
    Integrable (fun t ↦ g (contRep1D α β w t) *
      (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t) (intervalMeasure α β) := by
  let ww : ℝ → ℝ := fun t ↦ g ((h1ZeroToBCF α β hαβ.le w) (projIcc α β hαβ.le t))
  have hww_c : Continuous ww :=
    hg.comp ((h1ZeroToBCF α β hαβ.le w).continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hg.comp (h1ZeroToBCF α β hαβ.le w).continuous).continuousOn (s := univ))
  have hww_b : ∀ t ∈ Ioo α β, |ww t| ≤ max C 0 := fun t ht ↦ by
    have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
    change |g ((h1ZeroToBCF α β hαβ.le w) (projIcc α β hαβ.le t))| ≤ max C 0
    rw [hpr]
    exact (Real.norm_eq_abs _ ▸ hC ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)).trans (le_max_left C 0)
  refine (integrable_cont_mul_l2_l2 hww_c hww_b (h1ZeroVal1D α β h₂) (h1ZeroVal1D α β v)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  change g ((h1ZeroToBCF α β hαβ.le w) (projIcc α β hαβ.le t)) * _ * _ = _
  rw [hpr]; rfl

private lemma integrable_cont_comp_mul_rep_l2_l2 {α β : ℝ} (hαβ : α < β) {g : ℝ → ℝ}
    (hg : Continuous g) (y h h₂ v : BoxH1Zero1D α β) :
    Integrable (fun t ↦ g (contRep1D α β y t) * contRep1D α β h t *
      (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t) (intervalMeasure α β) := by
  let ww : ℝ → ℝ := fun t ↦
    g ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
      (h1ZeroToBCF α β hαβ.le h) (projIcc α β hαβ.le t)
  have hww_c : Continuous ww :=
    (hg.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp continuous_projIcc)).mul
      ((h1ZeroToBCF α β hαβ.le h).continuous.comp continuous_projIcc)
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    ((hg.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ))
  have hww_b : ∀ t ∈ Ioo α β, |ww t| ≤ max C 0 * √(β - α) * ‖h‖ := fun t ht ↦ by
    have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
    dsimp only [ww]; rw [abs_mul, hpr]
    have h1 : |g (contRep1D α β y t)| ≤ max C 0 :=
      (Real.norm_eq_abs _ ▸ hC ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)).trans (le_max_left C 0)
    exact (mul_le_mul h1 (contRep1D_sup_le α β hαβ h (Ioo_subset_Icc_self ht))
      (abs_nonneg _) (le_max_right C 0)).trans_eq (by ring)
  refine (integrable_cont_mul_l2_l2 hww_c hww_b (h1ZeroVal1D α β h₂) (h1ZeroVal1D α β v)).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  change g ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
      ((h1ZeroToBCF α β hαβ.le h) (projIcc α β hαβ.le t)) * _ * _ = _
  rw [hpr]; rfl

/-- Continuous bilinear second derivative of `nemytskii1DDual` for `φ ∈ C²(ℝ)`:
`(h₁, h₂, v) ↦ ∫_{Ioo α β} φ''(y(t)) h₁(t) h₂(t) v(t) dt`. -/
def nemytskii1DFDeriv2 (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ) (hφ : ContDiff ℝ (2 : ℕ∞) φ)
    (y : BoxH1Zero1D α β) :
    BoxH1Zero1D α β →L[ℝ] BoxH1Zero1D α β →L[ℝ] StrongDual ℝ (BoxH1Zero1D α β) :=
  let hdrv2_cont := (contDiff1_diff_and_contDeriv (contDiff2_deriv_contDiff1 hφ)).2
  let wy : ℝ → ℝ := fun t ↦ deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t))
  let hwy_cont : Continuous wy :=
    hdrv2_cont.comp ((h1ZeroToBCF α β hαβ.le y).continuous.comp continuous_projIcc)
  let M : ℝ := Classical.choose
    (isCompact_univ.exists_bound_of_continuousOn
      ((hdrv2_cont.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ)))
  let M_nn : ℝ := max M 0
  have hM_nn : 0 ≤ M_nn := le_max_right M 0
  have hM_bnd : ∀ t ∈ Ioo α β, |wy t| ≤ M_nn := fun t ht ↦ by
    have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
    have hbd := Classical.choose_spec
      (isCompact_univ.exists_bound_of_continuousOn
        ((hdrv2_cont.comp (h1ZeroToBCF α β hαβ.le y).continuous).continuousOn (s := univ)))
      ⟨t, Ioo_subset_Icc_self ht⟩ (mem_univ _)
    change |deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t))| ≤ M_nn
    rw [hpr]
    exact (Real.norm_eq_abs _ ▸ hbd).trans (le_max_left M 0)
  let hmulOp : BoxH1Zero1D α β → BoxH1Zero1D α β →L[ℝ] StrongDual ℝ (BoxH1Zero1D α β) := fun h₁ ↦
    let wh : ℝ → ℝ := fun t ↦ wy t * (h1ZeroToBCF α β hαβ.le h₁) (projIcc α β hαβ.le t)
    have hwh_cont : Continuous wh :=
      hwy_cont.mul ((h1ZeroToBCF α β hαβ.le h₁).continuous.comp continuous_projIcc)
    have hwh_bnd : ∀ᵐ t ∂intervalMeasure α β, |wh t| ≤ M_nn * √(β - α) * ‖h₁‖ := by
      rw [ae_restrict_iff' measurableSet_Ioo]
      refine Eventually.of_forall fun t ht ↦ ?_
      have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
        projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
      dsimp only [wh]
      rw [abs_mul, hpr]
      calc |wy t| * |contRep1D α β h₁ t|
          ≤ M_nn * (√(β - α) * ‖h₁‖) :=
            mul_le_mul (hM_bnd t ht) (contRep1D_sup_le α β hαβ h₁ (Ioo_subset_Icc_self ht))
              (abs_nonneg _) hM_nn
        _ = M_nn * √(β - α) * ‖h₁‖ := by ring
    let mulOp := lpMulOp (intervalMeasure α β) wh hwh_cont.aestronglyMeasurable
      (by positivity) hwh_bnd
    ((h1ZeroL2Dual (const1 α) (const1 β)).comp
      (boxToIntervalL2 α β).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp
      (mulOp.comp (h1ZeroVal1D α β))
  have hmulOp_apply : ∀ h₁ h₂ v : BoxH1Zero1D α β,
      hmulOp h₁ h₂ v =
        ∫ t in Ioo α β, deriv (deriv φ) (contRep1D α β y t) *
          contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
          (h1ZeroVal1D α β v : ℝ → ℝ) t := fun h₁ h₂ v ↦ by
    refine (dual_lpMulOp_apply α β _ _ _ _ h₂ v).trans ?_
    refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
    have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
      projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
    change deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
        ((h1ZeroToBCF α β hαβ.le h₁) (projIcc α β hαβ.le t)) *
        (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t = _
    rw [hpr]; rfl
  LinearMap.mkContinuous
    { toFun := hmulOp
      map_add' := fun h₁ h₂ ↦ by
        ext h₃ v
        simp only [add_apply, hmulOp_apply]
        have hcon : ∀ t : ℝ,
            deriv (deriv φ) (contRep1D α β y t) * contRep1D α β (h₁ + h₂) t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t =
            deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h₁ t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t +
            deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h₂ t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t := fun t ↦ by
          rw [contRep1D_add α β h₁ h₂ t]; ring
        have hint : ∀ w : BoxH1Zero1D α β,
            Integrable (fun t ↦ deriv (deriv φ) (contRep1D α β y t) * contRep1D α β w t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t)
              (intervalMeasure α β) := fun w ↦ by
          let ww : ℝ → ℝ := fun t ↦ wy t * (h1ZeroToBCF α β hαβ.le w) (projIcc α β hαβ.le t)
          have hww_c : Continuous ww :=
            hwy_cont.mul ((h1ZeroToBCF α β hαβ.le w).continuous.comp continuous_projIcc)
          have hww_b : ∀ t ∈ Ioo α β, |ww t| ≤ M_nn * √(β - α) * ‖w‖ := fun t ht ↦ by
            have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
              projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
            dsimp only [ww]; rw [abs_mul, hpr]
            exact (mul_le_mul (hM_bnd t ht)
              (contRep1D_sup_le α β hαβ w (Ioo_subset_Icc_self ht))
              (abs_nonneg _) hM_nn).trans_eq (by ring)
          refine (integrable_cont_mul_l2_l2 hww_c hww_b
            (h1ZeroVal1D α β h₃) (h1ZeroVal1D α β v)).congr ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
            projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
          change wy t * (h1ZeroToBCF α β hαβ.le w) (projIcc α β hαβ.le t) * _ * _ = _
          dsimp only [wy]; rw [hpr]; rfl
        simp_rw [hcon]
        exact integral_add (hint h₁) (hint h₂)
      map_smul' := fun r h₁ ↦ by
        ext h₃ v
        simp only [RingHom.id_apply, smul_apply, smul_eq_mul, hmulOp_apply]
        have hcon : ∀ t : ℝ,
            deriv (deriv φ) (contRep1D α β y t) * contRep1D α β (r • h₁) t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t =
            r * (deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h₁ t *
              (h1ZeroVal1D α β h₃ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t) := fun t ↦ by
          rw [contRep1D_smul α β r h₁ t]; ring
        simp_rw [hcon]
        exact integral_const_mul r _ }
    (M_nn * √(β - α))
    (fun h₁ ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h₂ ↦ ?_
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
      change ‖hmulOp h₁ h₂ v‖ ≤ M_nn * √(β - α) * ‖h₁‖ * ‖h₂‖ * ‖v‖
      rw [hmulOp_apply, Real.norm_eq_abs]
      let ww : ℝ → ℝ := fun t ↦ wy t * (h1ZeroToBCF α β hαβ.le h₁) (projIcc α β hαβ.le t)
      have hww_c : Continuous ww :=
        hwy_cont.mul ((h1ZeroToBCF α β hαβ.le h₁).continuous.comp continuous_projIcc)
      have hww_b : ∀ t ∈ Ioo α β, |ww t| ≤ M_nn * √(β - α) * ‖h₁‖ := fun t ht ↦ by
        have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
        dsimp only [ww]; rw [abs_mul, hpr]
        exact (mul_le_mul (hM_bnd t ht)
          (contRep1D_sup_le α β hαβ h₁ (Ioo_subset_Icc_self ht))
          (abs_nonneg _) hM_nn).trans_eq (by ring)
      have hint_lhs : Integrable (fun t ↦ |deriv (deriv φ) (contRep1D α β y t) *
            contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
            (h1ZeroVal1D α β v : ℝ → ℝ) t|) (intervalMeasure α β) := by
        refine ((integrable_cont_mul_l2_l2 hww_c hww_b
          (h1ZeroVal1D α β h₂) (h1ZeroVal1D α β v)).congr ?_).abs
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
          projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
        change wy t * (h1ZeroToBCF α β hαβ.le h₁) (projIcc α β hαβ.le t) * _ * _ = _
        dsimp only [wy]; rw [hpr]; rfl
      have hint_rhs : Integrable (fun t ↦ (M_nn * √(β - α) * ‖h₁‖) *
            |(h1ZeroVal1D α β h₂ : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t|)
            (intervalMeasure α β) :=
        (((Lp.memLp (h1ZeroVal1D α β h₂)).norm.const_mul (M_nn * √(β - α) * ‖h₁‖)).integrable_mul
          (Lp.memLp (h1ZeroVal1D α β v)).norm).congr (Eventually.of_forall fun t ↦ by
            simp only [Pi.mul_apply, Real.norm_eq_abs])
      have hni : |∫ t, deriv (deriv φ) (contRep1D α β y t) *
            contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
            (h1ZeroVal1D α β v : ℝ → ℝ) t ∂intervalMeasure α β| ≤
          ∫ t, |deriv (deriv φ) (contRep1D α β y t) *
            contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
            (h1ZeroVal1D α β v : ℝ → ℝ) t| ∂intervalMeasure α β := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := intervalMeasure α β)
          (fun t ↦ deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h₁ t *
            (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t)
      have hmono : ∫ t in Ioo α β, |deriv (deriv φ) (contRep1D α β y t) *
            contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
            (h1ZeroVal1D α β v : ℝ → ℝ) t| ≤
          (M_nn * √(β - α) * ‖h₁‖) *
            ∫ t in Ioo α β, |(h1ZeroVal1D α β h₂ : ℝ → ℝ) t| *
              |(h1ZeroVal1D α β v : ℝ → ℝ) t| := by
        calc _ ≤ ∫ t in Ioo α β, (M_nn * √(β - α) * ‖h₁‖) *
                |(h1ZeroVal1D α β h₂ : ℝ → ℝ) t| * |(h1ZeroVal1D α β v : ℝ → ℝ) t| := by
              refine integral_mono_ae hint_lhs hint_rhs ?_
              filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
              have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
                projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
              have hwy_t : |deriv (deriv φ) (contRep1D α β y t)| ≤ M_nn := by
                have := hM_bnd t ht; dsimp only [wy] at this; rwa [hpr] at this
              have hh1_t := contRep1D_sup_le α β hαβ h₁ (Ioo_subset_Icc_self ht)
              simp only [abs_mul]
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right
                  ((mul_le_mul hwy_t hh1_t (abs_nonneg _) hM_nn).trans_eq (by ring))
                  (abs_nonneg _)) (abs_nonneg _)
          _ = _ := by
              rw [← integral_const_mul (μ := intervalMeasure α β)]
              exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
      have hh2_le : ‖h1ZeroVal1D α β h₂‖ ≤ ‖h₂‖ := by
        rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) h₂
      have hv_le : ‖h1ZeroVal1D α β v‖ ≤ ‖v‖ := by
        rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) v
      calc _ ≤ (M_nn * √(β - α) * ‖h₁‖) * (‖h1ZeroVal1D α β h₂‖ * ‖h1ZeroVal1D α β v‖) :=
            hni.trans (hmono.trans (mul_le_mul_of_nonneg_left (l2_abs_mul_integral_le' _ _)
              (by positivity)))
        _ ≤ (M_nn * √(β - α) * ‖h₁‖) * (‖h₂‖ * ‖v‖) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul hh2_le hv_le (norm_nonneg _) (norm_nonneg _)) (by positivity)
        _ = M_nn * √(β - α) * ‖h₁‖ * ‖h₂‖ * ‖v‖ := by ring)

lemma nemytskii1DFDeriv2_apply (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (2 : ℕ∞) φ) (y h₁ h₂ v : BoxH1Zero1D α β) :
    nemytskii1DFDeriv2 α β hαβ φ hφ y h₁ h₂ v =
      ∫ t in Ioo α β, deriv (deriv φ) (contRep1D α β y t) *
        contRep1D α β h₁ t * (h1ZeroVal1D α β h₂ : ℝ → ℝ) t *
        (h1ZeroVal1D α β v : ℝ → ℝ) t := by
  dsimp only [nemytskii1DFDeriv2, LinearMap.mkContinuous_apply, LinearMap.coe_mk, AddHom.coe_mk]
  refine (dual_lpMulOp_apply α β _ _ _ _ h₂ v).trans ?_
  refine setIntegral_congr_ae measurableSet_Ioo (Eventually.of_forall fun t ht ↦ ?_)
  have hpr : projIcc α β hαβ.le t = ⟨t, Ioo_subset_Icc_self ht⟩ :=
    projIcc_of_mem hαβ.le (Ioo_subset_Icc_self ht)
  change deriv (deriv φ) ((h1ZeroToBCF α β hαβ.le y) (projIcc α β hαβ.le t)) *
      ((h1ZeroToBCF α β hαβ.le h₁) (projIcc α β hαβ.le t)) *
      (h1ZeroVal1D α β h₂ : ℝ → ℝ) t * (h1ZeroVal1D α β v : ℝ → ℝ) t = _
  rw [hpr]; rfl

set_option maxHeartbeats 800000 in
-- Unfolding the 1D Sobolev embedding, continuous representative, and L² integral bounds
-- in the second-derivative Fréchet remainder estimate exceeds the default 200k limit.
/-- **Concrete 1D `C²` Nemytskii second Fréchet differentiability**: for any `φ ∈ C²(ℝ)`,
`nemytskii1DFDeriv : H¹₀(α, β) → L(H¹₀, H⁻¹)` is Fréchet differentiable everywhere with
derivative `nemytskii1DFDeriv2`. -/
@[main_result, folklore]
theorem hasFDerivAt_nemytskii1DFDeriv (α β : ℝ) (hαβ : α < β) (φ : ℝ → ℝ)
    (hφ : ContDiff ℝ (2 : ℕ∞) φ) (y : BoxH1Zero1D α β) :
    HasFDerivAt (nemytskii1DFDeriv α β hαβ φ (contDiff2_to1 hφ))
      (nemytskii1DFDeriv2 α β hαβ φ hφ y) y := by
  have hφ1 := contDiff2_deriv_contDiff1 hφ
  have hdiff1 := (contDiff1_diff_and_contDeriv hφ1).1
  have hdrv2_cont := (contDiff1_diff_and_contDeriv hφ1).2
  have hdrv_cont := (contDiff1_diff_and_contDeriv (contDiff2_to1 hφ)).2
  have hL : 0 < β - α := sub_pos.mpr hαβ
  have hsL : 0 < √(β - α) := Real.sqrt_pos.mpr hL
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro ε hε
  let B : ℝ := √(β - α) * ‖y‖
  let R : ℝ := B + 1
  have hunif := isCompact_Icc.uniformContinuousOn_of_continuous
    (hdrv2_cont.continuousOn (s := Icc (-R) R))
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hunif (ε / √(β - α)) (div_pos hε hsL)
  let δ : ℝ := min (1 / √(β - α)) (δ₀ / √(β - α))
  have hδ_pos : 0 < δ := lt_min (div_pos one_pos hsL) (div_pos hδ₀_pos hsL)
  refine Metric.mem_nhds_iff.mpr ⟨δ, hδ_pos, fun h hh ↦ ?_⟩
  rw [Metric.mem_ball, dist_zero_right] at hh
  have hh_linf : ∀ t ∈ Icc α β, |contRep1D α β h t| < min 1 δ₀ := fun t ht ↦ by
    have h1 := contRep1D_sup_le α β hαβ h ht
    have h2 : √(β - α) * ‖h‖ < min 1 δ₀ := by
      rw [lt_min_iff]
      exact ⟨(lt_div_iff₀' hsL).mp (hh.trans_le (min_le_left _ _)),
        (lt_div_iff₀' hsL).mp (hh.trans_le (min_le_right _ _))⟩
    exact h1.trans_lt h2
  have hy_linf : ∀ t ∈ Icc α β, |contRep1D α β y t| ≤ B := fun t ht ↦
    contRep1D_sup_le α β hαβ y ht
  have hpt_rem : ∀ t ∈ Ioo α β,
      |deriv φ (contRep1D α β (y + h) t) - deriv φ (contRep1D α β y t) -
          deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h t| ≤
        (ε / √(β - α)) * |contRep1D α β h t| := fun t ht ↦ by
    have ht_icc := Ioo_subset_Icc_self ht
    set a := contRep1D α β y t
    set d := contRep1D α β h t
    rw [contRep1D_add α β y h t]
    let g : ℝ → ℝ := fun s ↦ deriv φ (a + s * d) - deriv (deriv φ) a * (s * d)
    have hg_d : ∀ s ∈ Icc (0 : ℝ) 1,
        HasDerivAt g ((deriv (deriv φ) (a + s * d) - deriv (deriv φ) a) * d) s := fun s _ ↦ by
      have hlin : HasDerivAt (fun r : ℝ ↦ a + r * d) d s := by
        simpa only [one_mul, id_eq] using ((hasDerivAt_id s).mul_const d).const_add a
      have h1 : HasDerivAt (fun r : ℝ ↦ deriv φ (a + r * d))
          (deriv (deriv φ) (a + s * d) * d) s :=
        HasDerivAt.comp (h₂ := deriv φ) s (hdiff1 (a + s * d)).hasDerivAt hlin
      have h2 : HasDerivAt (fun r : ℝ ↦ deriv (deriv φ) a * (r * d))
          (deriv (deriv φ) a * d) s := by
        simpa only [one_mul, id_eq] using
          ((hasDerivAt_id s).mul_const d).const_mul (deriv (deriv φ) a)
      exact (h1.sub h2).congr_deriv (by ring)
    have hg_b : ∀ s ∈ Icc (0 : ℝ) 1,
        ‖(deriv (deriv φ) (a + s * d) - deriv (deriv φ) a) * d‖ ≤
          (ε / √(β - α)) * |d| := fun s hs ↦ by
      rw [Real.norm_eq_abs, abs_mul]
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg d)
      have hd_lt := hh_linf t ht_icc
      have ha_le := hy_linf t ht_icc
      have h_in1 : a ∈ Icc (-R) R := abs_le.mp (ha_le.trans (le_add_of_nonneg_right zero_le_one))
      have h_in2 : a + s * d ∈ Icc (-R) R := by
        have hsd : |s * d| ≤ 1 := by
          rw [abs_mul, abs_of_nonneg hs.1]
          exact (mul_le_of_le_one_left (abs_nonneg d) hs.2).trans (hd_lt.le.trans (min_le_left _ _))
        exact ⟨by linarith [(abs_le.mp ha_le).1, (abs_le.mp hsd).1],
          by linarith [(abs_le.mp ha_le).2, (abs_le.mp hsd).2]⟩
      refine (hδ₀ _ h_in2 _ h_in1 ?_).le
      rw [Real.dist_eq, add_sub_cancel_left, abs_mul, abs_of_nonneg hs.1]
      exact (mul_le_of_le_one_left (abs_nonneg d) hs.2).trans_lt (hd_lt.trans_le (min_le_right _ _))
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := g) (s := Icc 0 1)
      (fun s hs ↦ (hg_d s hs).hasDerivWithinAt) hg_b (convex_Icc 0 1)
      (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one)
    have hmvt' : |deriv φ (a + d) - deriv (deriv φ) a * d - deriv φ a| ≤
        (ε / √(β - α)) * |d| := by
      simpa only [g, one_mul, zero_mul, add_zero, mul_zero, sub_zero, Real.norm_eq_abs,
        abs_one, mul_one] using hmvt
    rw [show deriv φ (a + d) - deriv φ a - deriv (deriv φ) a * d =
      deriv φ (a + d) - deriv (deriv φ) a * d - deriv φ a by ring]
    exact hmvt'
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg hε.le (norm_nonneg h)) fun h₂ ↦ ?_
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  simp only [sub_apply, nemytskii1DFDeriv_apply, nemytskii1DFDeriv2_apply]
  set fh₂ : ℝ → ℝ := (h1ZeroVal1D α β h₂ : ℝ → ℝ)
  set fv : ℝ → ℝ := (h1ZeroVal1D α β v : ℝ → ℝ)
  let c₁ : ℝ → ℝ := fun t ↦ deriv φ (contRep1D α β (y + h) t)
  let c₂ : ℝ → ℝ := fun t ↦ deriv φ (contRep1D α β y t)
  let c₃ : ℝ → ℝ := fun t ↦ deriv (deriv φ) (contRep1D α β y t) * contRep1D α β h t
  have hint_1 : Integrable (fun t ↦ c₁ t * fh₂ t * fv t) (intervalMeasure α β) :=
    integrable_cont_comp_l2_l2 hαβ hdrv_cont (y + h) h₂ v
  have hint_0 : Integrable (fun t ↦ c₂ t * fh₂ t * fv t) (intervalMeasure α β) :=
    integrable_cont_comp_l2_l2 hαβ hdrv_cont y h₂ v
  have hint_2 : Integrable (fun t ↦ c₃ t * fh₂ t * fv t) (intervalMeasure α β) :=
    integrable_cont_comp_mul_rep_l2_l2 hαβ hdrv2_cont y h h₂ v
  have hcombine :
      (∫ t, c₁ t * fh₂ t * fv t ∂intervalMeasure α β) -
      (∫ t, c₂ t * fh₂ t * fv t ∂intervalMeasure α β) -
      (∫ t, c₃ t * fh₂ t * fv t ∂intervalMeasure α β) =
      ∫ t, (c₁ t - c₂ t - c₃ t) * fh₂ t * fv t ∂intervalMeasure α β := by
    have h10 : Integrable (fun t ↦ c₁ t * fh₂ t * fv t - c₂ t * fh₂ t * fv t)
        (intervalMeasure α β) := hint_1.sub hint_0
    rw [← integral_sub hint_1 hint_0, ← integral_sub h10 hint_2]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  change ‖(∫ t, c₁ t * fh₂ t * fv t ∂intervalMeasure α β) -
      (∫ t, c₂ t * fh₂ t * fv t ∂intervalMeasure α β) -
      (∫ t, c₃ t * fh₂ t * fv t ∂intervalMeasure α β)‖ ≤ ε * ‖h‖ * ‖h₂‖ * ‖v‖
  rw [hcombine, Real.norm_eq_abs]
  have hint_abs : Integrable (fun t ↦ |(c₁ t - c₂ t - c₃ t) * fh₂ t * fv t|)
      (intervalMeasure α β) :=
    (((hint_1.sub hint_0).sub hint_2).congr
      (Eventually.of_forall fun t ↦ by dsimp only [Pi.sub_apply]; ring)).abs
  have hint_bnd : Integrable (fun t ↦ (ε * ‖h‖) * |fh₂ t| * |fv t|) (intervalMeasure α β) :=
    (((Lp.memLp (h1ZeroVal1D α β h₂)).norm.const_mul (ε * ‖h‖)).integrable_mul
      (Lp.memLp (h1ZeroVal1D α β v)).norm).congr (Eventually.of_forall fun t ↦ by
        simp only [Pi.mul_apply, Real.norm_eq_abs]; rfl)
  have hni : |∫ t, (c₁ t - c₂ t - c₃ t) * fh₂ t * fv t ∂intervalMeasure α β| ≤
      ∫ t, |(c₁ t - c₂ t - c₃ t) * fh₂ t * fv t| ∂intervalMeasure α β := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (μ := intervalMeasure α β) (fun t ↦ (c₁ t - c₂ t - c₃ t) * fh₂ t * fv t)
  have hmono : ∫ t, |(c₁ t - c₂ t - c₃ t) * fh₂ t * fv t| ∂intervalMeasure α β ≤
      (ε * ‖h‖) * ∫ t, |fh₂ t| * |fv t| ∂intervalMeasure α β := by
    calc _ ≤ ∫ t, (ε * ‖h‖) * |fh₂ t| * |fv t| ∂intervalMeasure α β := by
          refine integral_mono_ae hint_abs hint_bnd ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
          have hpr_bound : (ε / √(β - α)) * |contRep1D α β h t| ≤ ε * ‖h‖ := by
            calc (ε / √(β - α)) * |contRep1D α β h t|
                ≤ (ε / √(β - α)) * (√(β - α) * ‖h‖) :=
                  mul_le_mul_of_nonneg_left
                    (contRep1D_sup_le α β hαβ h (Ioo_subset_Icc_self ht)) (by positivity)
              _ = ε * ‖h‖ := by field_simp [hsL.ne']
          simp only [abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right ((hpt_rem t ht).trans hpr_bound) (abs_nonneg _))
            (abs_nonneg _)
      _ = _ := by
          rw [← integral_const_mul (μ := intervalMeasure α β)]
          exact integral_congr_ae (Eventually.of_forall fun t ↦ by ring)
  have hh2_le : ‖h1ZeroVal1D α β h₂‖ ≤ ‖h₂‖ := by
    rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) h₂
  have hv_le : ‖h1ZeroVal1D α β v‖ ≤ ‖v‖ := by
    rw [h1ZeroVal1D_norm]; exact h1ZeroVal_norm_le (const1 α) (const1 β) v
  calc _ ≤ (ε * ‖h‖) * (‖h1ZeroVal1D α β h₂‖ * ‖h1ZeroVal1D α β v‖) :=
        hni.trans (hmono.trans (mul_le_mul_of_nonneg_left (l2_abs_mul_integral_le' _ _)
          (by positivity)))
    _ ≤ (ε * ‖h‖) * (‖h₂‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul hh2_le hv_le (norm_nonneg _) (norm_nonneg _)) (by positivity)
    _ = ε * ‖h‖ * ‖h₂‖ * ‖v‖ := by ring

variable {U : Type*} [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]

/-- Concrete 1D semilinear elliptic reduced Hessian operator:
`H(u)(h₁, h₂) = ⟪y_{h₁}, y_{h₂}⟫_{L²} - ∫ φ''(y(u)) y_{h₁} y_{h₂} p(u) + reg ⟪h₁, h₂⟫_U`. -/
def semilinear1DReducedHessian (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (2 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ) (u : U) :
    U →L[ℝ] StrongDual ℝ U :=
  let hφ1 := contDiff2_to1 hφ
  let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let hco := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  semilinearReducedHessian a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
    (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
    (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
    (h1ZeroVal1D α₀ β₀) yd reg
    (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
    (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ
      (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ u))
    (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) u

omit [CompleteSpace U] in
/-- **Concrete 1D semilinear elliptic SSC implies local quadratic growth**:
for any `φ ∈ C²(ℝ)` with `φ' ≥ 0`, any convex admissible control set `K ⊆ U`, and any
`u* ∈ K` satisfying the first-order adjoint VI and second-order coercivity
`δ ‖v - u*‖² ≤ semilinear1DReducedHessian ... u* (v - u*) (v - u*)` on `K`, there exists
`ρ > 0` such that `J(u) - J(u*) ≥ (δ / 4) ‖u - u*‖²` for all `u ∈ K` with `‖u - u*‖ < ρ`. -/
@[main_result, folklore]
theorem semilinear1D_ssc_quadratic_growth_vi
    (α₀ β₀ κ_c c₀ : ℝ) (hαβ : α₀ < β₀) (hκ : 0 < κ_c) (hc₀ : 0 ≤ c₀)
    (φ : ℝ → ℝ) (hφ : ContDiff ℝ (2 : ℕ∞) φ) (hφ'_nn : ∀ t, 0 ≤ deriv φ t)
    (B : U →L[ℝ] Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (f₀ : Lp ℝ 2 (boxMeasure (const1 α₀) (const1 β₀)))
    (yd : Lp ℝ 2 (intervalMeasure α₀ β₀)) (reg : ℝ)
    {K : Set U} (hK : Convex ℝ K) {uStar : U} (huStar : uStar ∈ K)
    (hvi : ∀ v ∈ K, 0 ≤ ⟪B (v - uStar), h1ZeroVal (const1 α₀) (const1 β₀)
      (semilinear1DAdjoint α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
        (contDiff2_to1 hφ) hφ'_nn B f₀ yd uStar)⟫_ℝ +
      reg * ⟪uStar, v - uStar⟫_ℝ)
    {δ : ℝ} (hδ : 0 < δ)
    (hssc : ∀ v ∈ K, δ * ‖v - uStar‖ ^ 2 ≤
      semilinear1DReducedHessian α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg
        uStar (v - uStar) (v - uStar)) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ u ∈ K, ‖u - uStar‖ < ρ →
      (δ / 4) * ‖u - uStar‖ ^ 2 ≤
        semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
            (contDiff2_to1 hφ) hφ'_nn B f₀ yd reg u -
          semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ
            (contDiff2_to1 hφ) hφ'_nn B f₀ yd reg uStar := by
  let hφ1 := contDiff2_to1 hφ
  let a := ellipticDirichletForm (const1 α₀) (const1 β₀) (fun _ _ ↦ κ_c) (fun _ ↦ c₀)
    (fun _ ↦ aestronglyMeasurable_const) aestronglyMeasurable_const hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let hco := ellipticDirichletForm_isCoercive (const1 α₀) (const1 β₀) (fun _ ↦ hαβ)
    (fun _ _ ↦ κ_c) (fun _ ↦ c₀) (fun _ ↦ aestronglyMeasurable_const)
    aestronglyMeasurable_const hκ hκ.le hc₀
    (fun _ ↦ Eventually.of_forall fun _ ↦ le_rfl)
    (fun _ ↦ Eventually.of_forall fun _ ↦ by rw [abs_of_pos hκ])
    (Eventually.of_forall fun _ ↦ hc₀)
    (Eventually.of_forall fun _ ↦ by rw [abs_of_nonneg hc₀])
  let J := semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ yd reg
  let S := semilinearSolution a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
    (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
    (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
  have hload_eq : ∀ u : U,
      (h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
        h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀ =
        h1ZeroL2Dual (const1 α₀) (const1 β₀) (f₀ + B u) := fun u ↦ by
    rw [ContinuousLinearMap.comp_apply,
      ← map_add (h1ZeroL2Dual (const1 α₀) (const1 β₀)) (B u) f₀]
    exact congrArg (h1ZeroL2Dual (const1 α₀) (const1 β₀)) (add_comm (B u) f₀)
  have hJ_eq : J = semilinearReducedObj a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
      (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
      (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
      (ContinuousOn.isHemicontinuousOn convex_univ
        (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
      ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
      (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
      (h1ZeroVal1D α₀ β₀) yd reg := by
    ext u
    have hst : semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ u =
        S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
          h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀) :=
      congrArg S (hload_eq u).symm
    change (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
        (semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ u) - yd‖ ^ 2 +
        (reg / 2) * ‖u‖ ^ 2 =
      (1 / 2 : ℝ) * ‖h1ZeroVal1D α₀ β₀
        (S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B u +
          h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)) - yd‖ ^ 2 +
        (reg / 2) * ‖u‖ ^ 2
    rw [hst]
  let yStar := S ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B uStar +
    h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
  have hy_eq : yStar = semilinear1DState α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn B f₀ uStar :=
    congrArg S (hload_eq uStar)
  have hgrad := hasFDerivAt_semilinearReducedGrad a (coerciveConst_pos a hco)
    (coerciveConst_spec a hco)
    (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
    (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
    (ContinuousOn.isHemicontinuousOn convex_univ
      (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
    ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
    (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
    (h1ZeroVal1D α₀ β₀) yd reg
    (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
    (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar)
    (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar
    (Eventually.of_forall fun y ↦ hasFDerivAt_nemytskii1DDual α₀ β₀ hαβ φ hφ1 y)
    (hasFDerivAt_nemytskii1DFDeriv α₀ β₀ hαβ φ hφ yStar)
  rw [← hJ_eq] at hgrad
  have hgrad' : HasFDerivAt (fun u ↦ fderiv ℝ J u)
      (semilinear1DReducedHessian α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg uStar)
      uStar := by
    have hH_eq :
        semilinearReducedHessian a (coerciveConst_pos a hco) (coerciveConst_spec a hco)
          (nemytskii1DDual α₀ β₀ hαβ φ (contDiff1_cont hφ1))
          (nemytskii1DDual_monotone α₀ β₀ hαβ φ (contDiff1_cont hφ1) (contDiff1_mono hφ1 hφ'_nn))
          (ContinuousOn.isHemicontinuousOn convex_univ
            (nemytskii1DDual_continuous α₀ β₀ hαβ φ (contDiff1_cont hφ1)).continuousOn)
          ((h1ZeroL2Dual (const1 α₀) (const1 β₀)).comp B)
          (h1ZeroL2Dual (const1 α₀) (const1 β₀) f₀)
          (h1ZeroVal1D α₀ β₀) yd reg
          (nemytskii1DFDeriv α₀ β₀ hαβ φ hφ1)
          (nemytskii1DFDeriv2 α₀ β₀ hαβ φ hφ yStar)
          (nemytskii1DFDeriv_nonneg α₀ β₀ hαβ φ hφ1 hφ'_nn) uStar =
        semilinear1DReducedHessian α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ hφ'_nn B f₀ yd reg uStar := by
      dsimp only [semilinear1DReducedHessian]
      rw [hy_eq]
    rwa [← hH_eq]
  have hJ_diff : ∀ᶠ u in 𝓝 uStar, DifferentiableAt ℝ J u :=
    Eventually.of_forall fun u ↦
      (hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn
        B f₀ yd reg u).differentiableAt
  have hvi_fderiv : ∀ v ∈ K, 0 ≤ fderiv ℝ J uStar (v - uStar) := fun v hv ↦ by
    have hf := (hasFDerivAt_semilinear1DObjective α₀ β₀ κ_c c₀ hαβ hκ hc₀ φ hφ1 hφ'_nn
      B f₀ yd reg uStar).fderiv
    rw [hf]
    simpa only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul, real_inner_comm (h1ZeroVal (const1 α₀) (const1 β₀) _) (B (v - uStar))]
      using hvi v hv
  exact quadratic_growth_of_ssc_full hK huStar hJ_diff hvi_fderiv hgrad' hδ hssc

end OneDimC2Semilinear

end OptimizationDynamics.OptimalControl.SemilinearSSC
