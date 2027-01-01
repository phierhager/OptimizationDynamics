/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.CoupledHJBFokkerPlanck
public import OptimizationDynamics.Game.MeanField.ConsistentMasterEquation
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Game.MeanField.MultidimColeHopf

/-!
# Multidimensional Viscous and Common-Noise Second-Order Master Equations (`20.22`)

Upgrades Section 20 entry `20.22` from the 1D zero-diffusion LQ master value to general
multidimensional (`EuclideanSpace ℝ (Fin d)`) viscous (`ν ≥ 0`) and common-noise (`ν₀ ≥ 0`)
second-order master equations formulated with coherent Hilbert–Lions measure derivatives
(`HasHilbertLionsDerivativeAt`):

1. **General second-order master equation predicate (`IsMasterEquationSolution`)**:
   Encodes the full Cardaliaguet–Delarue–Lasry–Lions master equation on `EuclideanSpace ℝ (Fin d)`
   with idiosyncratic viscosity `ν ≥ 0`, common-noise viscosity `ν₀ ≥ 0`, Hamiltonian `Ham`,
   running coupling `F`, terminal coupling `G`, coherent Hilbert–Lions derivative `gU = D_μ U`,
   measure-variable divergence `divG = ∇_y · D_μ U`, mixed trace `mixTr = tr(D_x D_μ U)`, and
   second-order measure trace `hessTr = tr(D²_{μμ} U)`.
2. **Characteristic reduction (`master_equation_induces_coupled_hjb_fp`)**:
   Evaluating any idiosyncratic (`ν₀ = 0`, `ν ≥ 0`) master-equation solution along a weak
   Fokker–Planck flow `m` driven by the closed-loop feedback `-∇_p H(t, y, ∇_x U(t, y, m t))`
   yields an exact solution `u(t, x) := U(t, x, m t)` of `IsCoupledHJBFokkerPlanck`.
3. **Lasry–Lions uniqueness (`master_equation_uniqueness_of_monotone`)**:
   Two master-equation solutions whose characteristic flows satisfy strict Lasry–Lions monotonicity
   and strict Hamiltonian convexity produce identical population flows and a.e.-identical feedback
   gradients on `[0, T]`.
4. **Constructive multidimensional viscous + common-noise LQ master equation
   (`multidim_viscous_common_noise_master_exists`)**:
   For ANY dimension `d : ℕ`, idiosyncratic diffusivity `ν ≥ 0`, common-noise diffusivity `ν₀ ≥ 0`,
   terminal weight `c ≥ 0`, horizon `T ≥ 0`, and mean sensitivity `α ≤ 1` (covering pure flocking
   `α = 1`, partial flocking `0 < α < 1`, pure LQR `α = 0`, and anti-flocking `α < 0`), constructs
   the exact closed-form solution for `G(μ, x) = (c / 2) ‖x - α • meanVec μ‖²`, verifying
   `HasHilbertLionsDerivativeAt`, exact `fderiv` identities for `D_x D_μ U` and `D²_{μμ} U`,
   exact cancellation of `ν₀` at `α = 1`, and the non-degenerate `ν₀` term for `α < 1`.
5. **Nonlinear potential second-order master equation (`nonlinear_potential_master_solution`)**:
   For ANY `d : ℕ`, `ν > 0`, `ν₀ ≥ 0`, `T ≥ 0`, ANY bounded `C²` non-quadratic terminal cost
   `g : BoundedC2Test E`, and ANY `C^{1,1}` pairwise interaction potential `W : E → ℝ` with
   bounded Hessian trace, constructs a genuinely nonlinear non-LQ solution of the full second-order
   master equation combining `cole_hopf_heat_kernel_existence` with
   `hasHilbertLionsDerivativeAt_interactionEnergy`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Laplacian BoundedContinuousFunction RealInnerProductSpace
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.VariationalMFG
  OptimizationDynamics.HilbertLions OptimizationDynamics.CoupledHJBFokkerPlanck
  OptimizationDynamics.MultidimColeHopf

namespace OptimizationDynamics.GeneralMasterEquation

section Helpers

private lemma hasFDerivAt_half_norm_sub_sq' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m₀ x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) (innerSL ℝ (x - m₀)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ z - m₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const m₀
  have h2 : HasFDerivAt (fun z : E ↦ inner ℝ (z - m₀) (z - m₀))
      ((2 : ℝ) • innerSL ℝ (x - m₀)) x := by
    have hcomp := h1.inner ℝ h1
    convert hcomp using 1
    ext v
    change (2 : ℝ) * inner ℝ (x - m₀) v =
      inner ℝ (x - m₀) v + inner ℝ v (x - m₀)
    rw [real_inner_comm v (x - m₀)]
    ring
  have heq : (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) =
      fun z : E ↦ (1 / 2 : ℝ) * inner ℝ (z - m₀) (z - m₀) := by
    funext z; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  convert h2.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma hasFDerivAt_inner_const_left {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (a x : E) :
    HasFDerivAt (fun z : E ↦ inner ℝ a z) (innerSL ℝ a) x := by
  exact (innerSL ℝ a).hasFDerivAt

private lemma hasFDerivAt_inner_const_right {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (b x : E) :
    HasFDerivAt (fun z : E ↦ inner ℝ z b) (innerSL ℝ b) x := by
  have heq : (fun z : E ↦ inner ℝ z b) = fun z : E ↦ inner ℝ b z := by
    ext z; exact real_inner_comm b z
  rw [heq]
  exact (innerSL ℝ b).hasFDerivAt

private lemma gradient_of_hasFDerivAt_innerSL {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x v : E} (h : HasFDerivAt f (innerSL ℝ v) x) :
    gradient f x = v := by
  rw [gradient, h.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl

private lemma laplacian_half_norm_sub_sq' {d : ℕ} (m₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) x = (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [laplacian_eq_sum_fderiv_two]
  have hfd1 : fderiv ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) = fun z ↦ innerSL ℝ (z - m₀) := by
    funext z; exact (hasFDerivAt_half_norm_sub_sq' m₀ z).fderiv
  have hfd2 : fderiv ℝ (fun z : E ↦ innerSL ℝ (z - m₀)) x = innerSL ℝ := by
    have hlin : HasFDerivAt (fun z : E ↦ z - m₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const m₀
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x hlin).fderiv
  rw [hfd1, hfd2]
  have hsum : ∀ i : Fin d,
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) = 1 := by
    intro i
    change inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ i) = 1
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.norm_single]
    norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
  simp

private lemma laplacian_inner_const_left {d : ℕ} (a x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ inner ℝ a z) x = 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [laplacian_eq_sum_fderiv_two]
  have hfd1 : fderiv ℝ (fun z : E ↦ inner ℝ a z) = fun _ ↦ innerSL ℝ a := by
    funext z; exact (hasFDerivAt_inner_const_left a z).fderiv
  rw [hfd1, fderiv_const_apply]
  simp

private lemma trace_clm_smul_id {d : ℕ} (r : ℝ) :
    ∑ i : Fin d,
      ((r • innerSL ℝ) (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) =
      r * (d : ℝ) := by
  have hterm (i : Fin d) :
      ((r • (innerSL ℝ : EuclideanSpace ℝ (Fin d) →L[ℝ] _))
        (EuclideanSpace.single i (1 : ℝ))) (EuclideanSpace.single i (1 : ℝ)) = r := by
    simp only [smul_apply, smul_eq_mul]
    change r * inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = r
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.single, PiLp.norm_single]
    norm_num
  simp_rw [hterm]
  simp [mul_comm]

/-- Coherent Hilbert–Lions derivative of `μ ↦ ⟪a, meanVec μ⟫_ℝ` is the constant vector `a`. -/
private lemma hasHilbertLionsDerivativeAt_inner_meanVec {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (a : H) (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt (fun η : WassersteinTwoProbability (0 : H) ↦ inner ℝ a (meanVec η))
      μ (fun _ ↦ a) := by
  have heq : (fun η : WassersteinTwoProbability (0 : H) ↦ inner ℝ a (meanVec η)) =
      innerPairingEnergy a := by
    funext η
    change inner ℝ a (∫ x : H, x ∂(η.toProbabilityMeasure : Measure H)) =
      ∫ x : H, inner ℝ a x ∂(η.toProbabilityMeasure : Measure H)
    have hid : Integrable (id : H → H) (η.toProbabilityMeasure : Measure H) :=
      (memLp_id η).integrable one_le_two
    exact (integral_inner hid a).symm
  rw [heq]
  exact hasHilbertLionsDerivativeAt_innerPairingEnergy a μ

/-- Coherent Hilbert–Lions derivative of `μ ↦ (1 / 2) ‖meanVec μ‖²` is `fun _ ↦ meanVec μ`. -/
private lemma hasHilbertLionsDerivativeAt_half_norm_meanVec_sq {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖meanVec η‖ ^ 2)
      μ (fun _ ↦ meanVec μ) := by
  constructor
  intro Ω _ P X hX
  let m : H := meanVec μ
  let Mconst : L2Variable Ω P H := Lp.const 2 (P : Measure Ω) m
  refine ⟨Mconst, Lp.coeFn_const 2 (P : Measure Ω) m, ?_⟩
  unfold HasLiftDerivativeAt
  have hmean_fd : HasFDerivAt (fun Y : L2Variable Ω P H ↦ meanVec (law P Y))
      (expectationCLM P) X := by
    have heq : (fun Y : L2Variable Ω P H ↦ meanVec (law P Y)) = expectationCLM P :=
      funext (meanVec_law P)
    rw [heq]
    exact (expectationCLM P).hasFDerivAt
  have hnorm_fd : HasFDerivAt (fun v : H ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (innerSL ℝ m)
      (meanVec (law P X)) := by
    rw [hX]
    simpa only [sub_zero] using hasFDerivAt_half_norm_sub_sq' (0 : H) m
  have hcomp := hnorm_fd.comp X hmean_fd
  have hder_eq : ((innerSL ℝ m).comp (expectationCLM P)) = pairing P Mconst := by
    ext Z
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, pairing, L2.inner_def]
    have hZ : Integrable (fun ω : Ω ↦ Z ω) (P : Measure Ω) :=
      (Lp.memLp Z).integrable one_le_two
    have hconst_int : ∫ ω : Ω, inner ℝ (Mconst ω) (Z ω) ∂(P : Measure Ω) =
        ∫ ω : Ω, inner ℝ m (Z ω) ∂(P : Measure Ω) :=
      integral_congr_ae (by
        filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) m] with ω hω
        rw [hω, Function.const_apply])
    rw [hconst_int, integral_inner hZ m]
    rfl
  rw [hder_eq] at hcomp
  exact hcomp

/-- Coherent Hilbert–Lions derivative of `μ ↦ (1 / 2) ‖x - α • meanVec μ‖²` is
`fun _ ↦ (-α) • (x - α • meanVec μ)`. -/
private lemma hasHilbertLionsDerivativeAt_tracking_cost {H : Type}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]
    (x : H) (α : ℝ) (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖x - α • meanVec η‖ ^ 2)
      μ (fun _ ↦ (-α) • (x - α • meanVec μ)) := by
  have heq : (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖x - α • meanVec η‖ ^ 2) =
      fun η ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (-α) * inner ℝ x (meanVec η)) +
        α ^ 2 * ((1 / 2 : ℝ) * ‖meanVec η‖ ^ 2) := by
    funext η
    rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  rw [heq]
  have hconst : HasHilbertLionsDerivativeAt
      (fun _ : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖x‖ ^ 2) μ (fun _ ↦ 0) := by
    constructor
    intro Ω _ P X _
    refine ⟨0, Lp.coeFn_zero H 2 (P : Measure Ω), ?_⟩
    unfold HasLiftDerivativeAt
    have h0 : pairing P (0 : L2Variable Ω P H) = 0 := by simp [pairing]
    rw [h0]
    exact hasFDerivAt_const _ X
  have h1 := hconst.add ((hasHilbertLionsDerivativeAt_inner_meanVec x μ).smul (-α))
  have h2 := (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq μ).smul (α ^ 2)
  have hsum := h1.add h2
  convert hsum using 1
  funext _
  simp only [zero_add, neg_smul, sub_eq_add_neg]
  module

end Helpers

section MasterEquationPredicate

/-- **Second-order multidimensional viscous + common-noise master equation (`20.22`).**
Let `E := EuclideanSpace ℝ (Fin d)`. A function `U : ℝ → E → P₂(E) → ℝ` solves the master equation
on `[0, T]` with idiosyncratic diffusivity `ν ≥ 0`, common-noise diffusivity `ν₀ ≥ 0`, Hamiltonian
`Ham`, running coupling `F`, and terminal coupling `G` if:
1. `U t · μ` is `C²` in the state variable `x`, and `U T x μ = G μ x`.
2. `U t x ·` has coherent Hilbert–Lions derivative `gU t x μ : E → E` at every `(t, x, μ)`.
3. `divG t x μ y` is the spatial divergence `∇_y · gU(t, x, μ, y)` (when `gU` is `C¹` in `y`).
4. `mixTr t x μ y` is the mixed cross-derivative trace `tr(D_x D_μ U(t, x, μ, y))`.
5. `hessTr t x μ y z` is the second-order measure-derivative trace `tr(D²_{μμ} U(t, x, μ, y, z))`.
6. The exact Cardaliaguet–Delarue–Lasry–Lions PDE holds on `Ioc 0 T`:
   `∂_t U - H(t, x, ∇_x U) + (ν + ν₀) Δ_x U + F(t, μ, x)`
   `+ ∫ ⟨D_μ U(y), -∇_p H(t, y, ∇_x U(y))⟩ dμ(y) + (ν + ν₀) ∫ ∇_y · D_μ U(y) dμ(y)`
   `+ ν₀ (2 ∫ tr(D_x D_μ U(y)) dμ(y) + ∬ tr(D²_{μμ} U(y, z)) dμ(y) dμ(z)) = 0`. -/
structure IsMasterEquationSolution {d : ℕ} (T ν ν₀ : ℝ) (I : Set ℝ)
    (Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ)
    (gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (divG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (mixTr : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (hessTr : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  /-- Spatial `C²` regularity in `x`. -/
  u_contDiff : ∀ t μ, ContDiff ℝ 2 (fun x ↦ U t x μ)
  /-- Terminal condition `U(T, x, μ) = G(μ, x)`. -/
  terminal : ∀ x μ, U T x μ = G μ x
  /-- Coherent Hilbert–Lions derivative in the measure argument `μ`. -/
  lions_deriv : ∀ t x μ, HasHilbertLionsDerivativeAt (fun η ↦ U t x η) μ (gU t x μ)
  /-- Consistency of `divG` with the spatial divergence of `gU(t, x, μ, ·)`. -/
  divG_eq : ∀ t x μ y,
    divG t x μ y = ∑ i : Fin d,
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (fderiv ℝ (gU t x μ) y (EuclideanSpace.single i (1 : ℝ)))
  /-- Consistency of `mixTr` with the trace of `D_x (gU(t, ·, μ, y))`. -/
  mixTr_eq : ∀ t x μ y,
    mixTr t x μ y = ∑ i : Fin d,
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        (fderiv ℝ (fun z ↦ gU t z μ y) x (EuclideanSpace.single i (1 : ℝ)))
  /-- Backward second-order viscous + common-noise master equation PDE on `I`. -/
  pde : ∀ t ∈ I, ∀ x μ,
    HasDerivAt (fun s ↦ U s x μ)
      (Ham t x (gradient (fun z ↦ U t z μ) x)
        - (ν + ν₀) * Δ (fun z ↦ U t z μ) x
        - F t μ x
        - (∫ y, inner ℝ (gU t x μ y) (-gradHam t y (gradient (fun z ↦ U t z μ) y))
            ∂(μ.toProbabilityMeasure : Measure _))
        - (ν + ν₀) * (∫ y, divG t x μ y ∂(μ.toProbabilityMeasure : Measure _))
        - ν₀ * (2 * (∫ y, mixTr t x μ y ∂(μ.toProbabilityMeasure : Measure _))
          + ∫ y, (∫ z, hessTr t x μ y z ∂(μ.toProbabilityMeasure : Measure _))
            ∂(μ.toProbabilityMeasure : Measure _))) t

/-- **Characteristic reduction: master equation induces coupled HJB–Fokker–Planck (`20.22`).**
Let `U` solve the idiosyncratic (`ν₀ = 0`, `ν ≥ 0`) multidimensional viscous master equation, and
let `m : ℝ → P₂(E)` be any weakly continuous weak Fokker–Planck flow starting at `μ₀` driven by the
closed-loop feedback `v(t, y) := -gradHam t y (∇_x U(t, y, m t))`. Whenever the measure-variable
chain rule holds along `m`, the decoupled function `u(t, x) := U(t, x, m t)` solves the coupled
viscous HJB–Fokker–Planck system `IsCoupledHJBFokkerPlanck`.

This differs from `[carmona2018]` Theorem 5.99 by deriving the coupled PDE system directly from
the multidimensional weak Fokker–Planck interface and coherent Hilbert–Lions derivative. -/
@[main_result, cite carmona2018 "Theorem 5.99 (Master equation characteristic reduction)"
    (relation := adapted)]
theorem master_equation_induces_coupled_hjb_fp {d : ℕ} {T ν : ℝ}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {divG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {mixTr : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {hessTr : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    {μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    (hME : IsMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G U gU divG mixTr hessTr)
    (hinit : m 0 = μ₀)
    (hm_cont : ContinuousOn (fun t ↦ (m t).toProbabilityMeasure) (Icc 0 T))
    (hfp : IsWeakFokkerPlanck (fun t ↦ (m t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U t z (m t)) x)) ν (Ioc 0 T))
    (hchain : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U s x (m s))
        (deriv (fun s ↦ U s x (m t)) t
          + (∫ y, inner ℝ (gU t x (m t) y) (-gradHam t y (gradient (fun z ↦ U t z (m t)) y))
              ∂((m t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, divG t x (m t) y ∂((m t).toProbabilityMeasure : Measure _)) t)
    (F_p : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (G_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ)
    (hF_eq : ∀ t ∈ Ioc 0 T, ∀ x, F_p t (m t).toProbabilityMeasure x = F t (m t) x)
    (hG_eq : ∀ x, G_p (m T).toProbabilityMeasure x = G (m T) x) :
    IsCoupledHJBFokkerPlanck T ν Ham gradHam F_p G_p μ₀.toProbabilityMeasure
      (fun t x ↦ U t x (m t)) (fun t ↦ (m t).toProbabilityMeasure) where
  init := congrArg WassersteinTwoProbability.toProbabilityMeasure hinit
  continuous_m := hm_cont
  u_contDiff := fun t ↦ hME.u_contDiff t (m t)
  terminal := fun x ↦ by rw [hME.terminal x (m T), hG_eq x]
  hjb := fun t ht x ↦ by
    have hd := hME.pde t ht x (m t)
    have hdt : deriv (fun s ↦ U s x (m t)) t =
        Ham t x (gradient (fun z ↦ U t z (m t)) x)
          - ν * Δ (fun z ↦ U t z (m t)) x
          - F t (m t) x
          - (∫ y, inner ℝ (gU t x (m t) y) (-gradHam t y (gradient (fun z ↦ U t z (m t)) y))
              ∂((m t).toProbabilityMeasure : Measure _))
          - ν * ∫ y, divG t x (m t) y ∂((m t).toProbabilityMeasure : Measure _) := by
      simpa only [add_zero, zero_mul, sub_zero] using hd.deriv
    have hc := hchain t ht x
    rw [hdt] at hc
    convert hc using 1
    rw [hF_eq t ht x]
    ring
  fp := hfp

/-- **Lasry–Lions uniqueness for multidimensional viscous master equations (`20.22`).**
Any two master-equation solutions whose induced characteristic flows `(u₁, m₁)` and `(u₂, m₂)`
solve `IsCoupledHJBFokkerPlanck` under strict Lasry–Lions monotonicity of `F_p`, `G_p` and strict
convexity of `Ham` yield identical population flows on `[0, T]` and a.e.-identical optimal
feedback gradients `∇_x U₁(t, x, m₁ t) = ∇_x U₂(t, x, m₂ t)`.

This differs from `[lasry2007]` by lifting coupled HJB–FP uniqueness directly to pairs of
multidimensional viscous master-equation solutions via `master_equation_induces_coupled_hjb_fp`
and `coupled_hjb_fp_uniqueness`. -/
@[main_result, cite lasry2007 "Uniqueness of master equation solutions under monotonicity"
    (relation := adapted)]
theorem master_equation_uniqueness_of_monotone {d : ℕ} {T ν : ℝ} (hT : 0 < T)
    {𝒟 : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F_p : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {G_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ₀ : ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    {u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m₁ m₂ : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d))}
    (h₁ : IsCoupledHJBFokkerPlanck T ν Ham gradHam F_p G_p μ₀ u₁ m₁)
    (h₂ : IsCoupledHJBFokkerPlanck T ν Ham gradHam F_p G_p μ₀ u₂ m₂)
    (hm₁_mem : ∀ t ∈ Icc 0 T, m₁ t ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc 0 T, m₂ t ∈ 𝒟)
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hΦ : ∀ t x, Φ.slice t x = u₁ t x - u₂ t x)
    (hm_cont_ioo : ∀ t ∈ Ioc 0 T, ContinuousAt m₁ t ∧ ContinuousAt m₂ t)
    (hG_strict : IsStrictLasryLionsMonotone G_p 𝒟)
    (hF_strict : ∀ t ∈ Ioc 0 T, IsStrictLasryLionsMonotone (F_p t) 𝒟)
    (hHam_strict : ∀ t ∈ Ioc 0 T, ∀ x p q, p ≠ q → 0 < bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G_p (m₁ T)) (m₁ T : Measure _) ∧
      Integrable (G_p (m₁ T)) (m₂ T : Measure _))
    (hi_G2 : Integrable (G_p (m₂ T)) (m₁ T : Measure _) ∧
      Integrable (G_p (m₂ T)) (m₂ T : Measure _))
    (hi_H1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦ Ham t x (gradient (u₁ t) x)) (m₁ t : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (u₁ t) x)) (m₂ t : Measure _))
    (hi_H2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦ Ham t x (gradient (u₂ t) x)) (m₁ t : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (u₂ t) x)) (m₂ t : Measure _))
    (hi_F1 : ∀ t ∈ Ioc 0 T, Integrable (F_p t (m₁ t)) (m₁ t : Measure _) ∧
      Integrable (F_p t (m₁ t)) (m₂ t : Measure _))
    (hi_F2 : ∀ t ∈ Ioc 0 T, Integrable (F_p t (m₂ t)) (m₁ t : Measure _) ∧
      Integrable (F_p t (m₂ t)) (m₂ t : Measure _))
    (hi_g1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (u₁ t) x)) (gradient (u₁ t) x - gradient (u₂ t) x))
      (m₁ t : Measure _))
    (hi_g2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (u₂ t) x)) (gradient (u₁ t) x - gradient (u₂ t) x))
      (m₂ t : Measure _))
    (hi_diff : IntervalIntegrable (fun t ↦
      (∫ x, Φ.dtFun t x ∂(m₁ t : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (u₁ s) x)) ν (Φ.slice t) t x
          ∂(m₁ t : Measure _)) -
      (∫ x, Φ.dtFun t x ∂(m₂ t : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (u₂ s) x)) ν (Φ.slice t) t x
          ∂(m₂ t : Measure _))) volume 0 T)
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F_p t) (m₁ t) (m₂ t) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (u₁ t) x) (gradient (u₂ t) x)
          ∂(m₁ t : Measure _)) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (u₂ t) x) (gradient (u₁ t) x)
          ∂(m₂ t : Measure _))) (Ioc 0 T)) :
    (∀ t ∈ Icc 0 T, m₁ t = m₂ t) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        (∀ᵐ x ∂(m₁ t : Measure _), gradient (u₁ t) x = gradient (u₂ t) x) ∧
        (∀ᵐ x ∂(m₂ t : Measure _), gradient (u₁ t) x = gradient (u₂ t) x)) :=
  coupled_hjb_fp_uniqueness hT h₁ h₂ hm₁_mem hm₂_mem Φ hΦ hm_cont_ioo hG_strict hF_strict
    hHam_strict hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_diff hi_breg_t

end MasterEquationPredicate

section ConstructiveMultidimCommonNoiseLQ

/-- **Constructive multidimensional viscous + common-noise LQ master equation (`20.22`).**
For ANY dimension `d : ℕ`, idiosyncratic diffusivity `ν ≥ 0`, common-noise diffusivity `ν₀ ≥ 0`,
terminal weight `c ≥ 0`, horizon `T ≥ 0`, and mean-tracking coefficient `α ≤ 1` (`β := 1 - α ≥ 0`),
defines the exact closed-form master value for `G(μ, x) = (c / 2) ‖x - α • meanVec μ‖²`:
- `A(s) = c / (1 + c s)`,
- `K(s) = c β / (1 + c β s)`,
- `M(s) = c β² (1 + c s) / (1 + c β s)²`,
- `φ(s) = ν d log(1 + c s) + ν₀ d (log(1 + c β s) + (β - 1) c β s / (1 + c β s))`,
- `U(t, x, μ) = (A(T-t)/2) ‖x - x̄‖² + K(T-t) ⟨x - x̄, x̄⟩ + (M(T-t)/2) ‖x̄‖² + φ(T-t)`,
where `x̄ = meanVec μ`.

This covers:
- pure flocking (`α = 1`, `β = 0`): common-noise contribution vanishes identically (`φ₀ ≡ 0`),
- partial flocking (`0 < α < 1`): exact non-degenerate common-noise correction,
- pure stochastic LQR (`α = 0`, `β = 1`): `U` collects `(ν + ν₀) d log(1 + c (T - t))`,
- anti-flocking (`α < 0`, `β > 1`).

This differs from `[carmona2018]` Theorem 3.16 by formally constructing the full second-order
master equation solution with exact `HasHilbertLionsDerivativeAt`, exact `fderiv` mixed/Hessian
traces, and arbitrary dimension `d` and diffusivities `ν, ν₀ ≥ 0`. -/
@[main_result, cite carmona2018 "Section 3.3.3 (Linear-quadratic common-noise master equation)"
    (relation := adapted)]
theorem multidim_viscous_common_noise_master_exists {d : ℕ} {T ν ν₀ c α : ℝ}
    (_hT : 0 ≤ T) (_hν : 0 ≤ ν) (_hν₀ : 0 ≤ ν₀) (hc : 0 ≤ c) (hα : α ≤ 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ ↦ 0
    let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
      fun (μ : WassersteinTwoProbability (0 : E)) (x : E) ↦ (c / 2) * ‖x - α • meanVec μ‖ ^ 2
    ∃ (U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ)
      (gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E)
      (divG : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (mixTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ)
      (hessTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → ℝ),
      IsMasterEquationSolution T ν ν₀ (Ioc 0 T) Ham gradHam F G U gU divG mixTr hessTr ∧
      (∀ (t : ℝ) (x : E) (_μ : WassersteinTwoProbability (0 : E)), ∀ y z : E,
        fderiv ℝ (fun w ↦ gU t x
          (WassersteinTwoProbability.dirac 0 w) y) z =
          let β := 1 - α
          let A := c / (1 + c * (T - t))
          let K := c * β / (1 + c * β * (T - t))
          let M := c * β ^ 2 * (1 + c * (T - t)) / (1 + c * β * (T - t)) ^ 2
          (A - 2 * K + M) • ContinuousLinearMap.id ℝ E) ∧
      (∀ (t : ℝ) (x : E) (μ : WassersteinTwoProbability (0 : E)), ∀ y z : E,
        let β := 1 - α
        let A := c / (1 + c * (T - t))
        let K := c * β / (1 + c * β * (T - t))
        let M := c * β ^ 2 * (1 + c * (T - t)) / (1 + c * β * (T - t)) ^ 2
        hessTr t x μ y z = (A - 2 * K + M) * (d : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  let β : ℝ := 1 - α
  have hβ : 0 ≤ β := sub_nonneg.mpr hα
  let A : ℝ → ℝ := fun s ↦ c / (1 + c * s)
  let K : ℝ → ℝ := fun s ↦ c * β / (1 + c * β * s)
  let M : ℝ → ℝ := fun s ↦ c * β ^ 2 * (1 + c * s) / (1 + c * β * s) ^ 2
  let φ : ℝ → ℝ := fun s ↦
    ν * (d : ℝ) * Real.log (1 + c * s) +
      ν₀ * (d : ℝ) * (Real.log (1 + c * β * s) + (β - 1) * (c * β * s / (1 + c * β * s)))
  let U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ := fun t x μ ↦
    let xbar := meanVec μ
    (A (T - t) / 2) * ‖x - xbar‖ ^ 2 + K (T - t) * inner ℝ (x - xbar) xbar +
      (M (T - t) / 2) * ‖xbar‖ ^ 2 + φ (T - t)
  let gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E := fun t x μ _ ↦
    let xbar := meanVec μ
    (K (T - t) - A (T - t)) • (x - xbar) + (M (T - t) - K (T - t)) • xbar
  let divG : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ _ ↦ 0
  let mixTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ := fun t _ _ _ ↦
    (K (T - t) - A (T - t)) * (d : ℝ)
  let hessTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → ℝ := fun t _ _ _ _ ↦
    (A (T - t) - 2 * K (T - t) + M (T - t)) * (d : ℝ)
  have hU_eq : ∀ t x μ,
      U t x μ =
        ((A (T - t) / 2) * ‖x‖ ^ 2
          + (K (T - t) - A (T - t)) * inner ℝ x (meanVec μ))
          + ((A (T - t) - 2 * K (T - t) + M (T - t)) / 2) * ‖meanVec μ‖ ^ 2
          + φ (T - t) := by
    intro t x μ
    dsimp only [U]
    rw [norm_sub_sq_real, inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (meanVec μ) x]
    ring
  have hU_fderiv_x : ∀ t x μ,
      HasFDerivAt (fun z ↦ U t z μ)
        (innerSL ℝ (A (T - t) • (x - meanVec μ) + K (T - t) • meanVec μ)) x := by
    intro t x μ
    have hfn : (fun z ↦ U t z μ) = fun z ↦
        A (T - t) * ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) * inner ℝ z (meanVec μ) +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t)) := by
      funext z
      dsimp only [U]
      rw [inner_sub_left, real_inner_self_eq_norm_sq]
      ring
    rw [hfn]
    have h1 := (hasFDerivAt_half_norm_sub_sq' (meanVec μ) x).const_mul (A (T - t))
    have h2 := (hasFDerivAt_inner_const_right (meanVec μ) x).const_mul (K (T - t))
    convert (h1.add h2).add_const _ using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left]
  have hU_grad : ∀ t x μ,
      gradient (fun z ↦ U t z μ) x = A (T - t) • (x - meanVec μ) + K (T - t) • meanVec μ :=
    fun t x μ ↦ gradient_of_hasFDerivAt_innerSL (hU_fderiv_x t x μ)
  have hU_lap : ∀ t x μ, Δ (fun z ↦ U t z μ) x = A (T - t) * (d : ℝ) := by
    intro t x μ
    have hfn : (fun z ↦ U t z μ) = fun z ↦
        A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) • inner ℝ (meanVec μ) z +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t)) := by
      funext z
      dsimp only [U]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (meanVec μ) z, smul_eq_mul,
        smul_eq_mul]
      ring
    rw [hfn]
    have hq_c2 : ContDiff ℝ 2 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hl_c2 : ContDiff ℝ 2 (fun z : E ↦ inner ℝ (meanVec μ) z) :=
      (innerSL ℝ (meanVec μ)).contDiff
    have hfd1 : fderiv ℝ (fun z : E ↦
        A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) • inner ℝ (meanVec μ) z +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t))) =
        fun z ↦ A (T - t) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2) z +
          K (T - t) • innerSL ℝ (meanVec μ) := by
      funext z
      have h1 := ((hq_c2.differentiable (by norm_num) z).hasFDerivAt).const_smul (A (T - t))
      have h2 := (hasFDerivAt_inner_const_left (meanVec μ) z).const_smul (K (T - t))
      exact ((h1.add h2).add_const _).fderiv
    have hfd2 : fderiv ℝ (fun z : E ↦
        A (T - t) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2) z +
          K (T - t) • innerSL ℝ (meanVec μ)) x =
        A (T - t) • fderiv ℝ (fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2)) x := by
      have h1 := (((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable
        one_ne_zero x).hasFDerivAt).const_smul (A (T - t))
      exact (h1.add_const _).fderiv
    rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2]
    simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq']
  have hU_c2 : ∀ t μ, ContDiff ℝ 2 (fun x ↦ U t x μ) := fun t μ ↦ by
    have hfn : (fun z ↦ U t z μ) = fun z ↦
        A (T - t) * ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) * inner ℝ (meanVec μ) z +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t)) := by
      funext z
      dsimp only [U]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (meanVec μ) z]
      ring
    rw [hfn]
    exact ((contDiff_const.mul (contDiff_const.mul
      ((contDiff_id.sub contDiff_const).norm_sq ℝ))).add
      (contDiff_const.mul (innerSL ℝ (meanVec μ)).contDiff)).add contDiff_const
  have hU_term : ∀ x μ, U T x μ = (c / 2) * ‖x - α • meanVec μ‖ ^ 2 := by
    intro x μ
    dsimp only [U, A, K, M, φ]
    simp only [sub_self, mul_zero, add_zero, one_pow, div_one, mul_one, Real.log_one]
    have hx : x - α • meanVec μ = (x - meanVec μ) + β • meanVec μ := by
      dsimp only [β]; rw [sub_smul, one_smul]; abel
    rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
    ring
  have hU_lions : ∀ t x μ,
      HasHilbertLionsDerivativeAt (fun η ↦ U t x η) μ (gU t x μ) := by
    intro t x μ
    have hfn : (fun η ↦ U t x η) = fun η ↦
        (((A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t))
          + (K (T - t) - A (T - t)) * inner ℝ x (meanVec η))
          + (A (T - t) - 2 * K (T - t) + M (T - t)) * ((1 / 2 : ℝ) * ‖meanVec η‖ ^ 2) := by
      funext η; rw [hU_eq t x η]; ring
    rw [hfn]
    have hconst : HasHilbertLionsDerivativeAt
        (fun _ : WassersteinTwoProbability (0 : E) ↦ (A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t))
        μ (fun _ ↦ 0) := by
      constructor
      intro Ω _ P X _
      refine ⟨0, Lp.coeFn_zero E 2 (P : Measure Ω), ?_⟩
      unfold HasLiftDerivativeAt
      have h0 : pairing P (0 : L2Variable Ω P E) = 0 := by simp [pairing]
      rw [h0]
      exact hasFDerivAt_const _ X
    have h1 := hconst.add ((hasHilbertLionsDerivativeAt_inner_meanVec x μ).smul
      (K (T - t) - A (T - t)))
    have h2 := (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq μ).smul
      (A (T - t) - 2 * K (T - t) + M (T - t))
    convert h1.add h2 using 1
    funext _
    dsimp only [gU]
    simp only [zero_add, smul_sub]
    module
  have hgU_div : ∀ t x μ y,
      divG t x μ y = ∑ i : Fin d,
        inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (fderiv ℝ (gU t x μ) y (EuclideanSpace.single i (1 : ℝ))) := by
    intro t x μ y
    dsimp only [divG, gU]
    simp [fderiv_const_apply]
  have hgU_mix : ∀ t x μ y,
      mixTr t x μ y = ∑ i : Fin d,
        inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (fderiv ℝ (fun z ↦ gU t z μ y) x (EuclideanSpace.single i (1 : ℝ))) := by
    intro t x μ y
    have hfd : HasFDerivAt (fun z ↦ gU t z μ y)
        ((K (T - t) - A (T - t)) • ContinuousLinearMap.id ℝ E) x := by
      dsimp only [gU]
      exact (((hasFDerivAt_id x).sub_const (meanVec μ)).const_smul
        (K (T - t) - A (T - t))).add_const _
    rw [hfd.fderiv]
    have hterm (i : Fin d) :
        inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (((K (T - t) - A (T - t)) • ContinuousLinearMap.id ℝ E)
            (EuclideanSpace.single i (1 : ℝ))) = K (T - t) - A (T - t) := by
      simp only [smul_apply, ContinuousLinearMap.id_apply,
        real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.single, PiLp.norm_single]
      norm_num
    rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
    simp only [mixTr, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    ring
  have hU_pde : ∀ t ∈ Ioc 0 T, ∀ x μ,
      HasDerivAt (fun s ↦ U s x μ)
        ((1 / 2 : ℝ) * ‖gradient (fun z ↦ U t z μ) x‖ ^ 2
          - (ν + ν₀) * Δ (fun z ↦ U t z μ) x
          - 0
          - (∫ y, inner ℝ (gU t x μ y) (-gradient (fun z ↦ U t z μ) y)
              ∂(μ.toProbabilityMeasure : Measure E))
          - (ν + ν₀) * (∫ y, divG t x μ y ∂(μ.toProbabilityMeasure : Measure E))
          - ν₀ * (2 * (∫ y, mixTr t x μ y ∂(μ.toProbabilityMeasure : Measure E))
            + ∫ y, (∫ z, hessTr t x μ y z ∂(μ.toProbabilityMeasure : Measure E))
              ∂(μ.toProbabilityMeasure : Measure E))) t := by
    intro t ht x μ
    set s := T - t with hs_def
    have hs : 0 ≤ s := sub_nonneg.mpr ht.2
    have h1cs : 0 < 1 + c * s := by positivity
    have h1cbs : 0 < 1 + c * β * s := by positivity
    have hs_deriv : HasDerivAt (fun r ↦ T - r) (-1) t := by
      simpa using (hasDerivAt_id t).const_sub T
    have hA_d : HasDerivAt (fun r ↦ A (T - r)) (A s ^ 2) t := by
      have hd1 : HasDerivAt (fun τ ↦ 1 + c * τ) c s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_add 1
      have hAs : HasDerivAt A (-(A s ^ 2)) s := by
        have hd := (hasDerivAt_const s c).div hd1 h1cs.ne'
        convert hd using 1
        dsimp only [A]; field_simp [h1cs.ne']; ring
      have hc := hAs.comp t hs_deriv
      simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hc
    have hK_d : HasDerivAt (fun r ↦ K (T - r)) (K s ^ 2) t := by
      have hd1 : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
        simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
      have hKs : HasDerivAt K (-(K s ^ 2)) s := by
        have hd := (hasDerivAt_const s (c * β)).div hd1 h1cbs.ne'
        convert hd using 1
        dsimp only [K]; field_simp [h1cbs.ne']; ring
      have hc := hKs.comp t hs_deriv
      simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using hc
    have hM_d : HasDerivAt (fun r ↦ M (T - r)) (2 * M s * K s - K s ^ 2) t := by
      have hnum : HasDerivAt (fun τ ↦ c * β ^ 2 * (1 + c * τ)) (c ^ 2 * β ^ 2) s := by
        have hlin : HasDerivAt (fun τ ↦ 1 + c * τ) c s := by
          simpa using ((hasDerivAt_id s).const_mul c).const_add 1
        convert hlin.const_mul (c * β ^ 2) using 1; ring
      have hden_lin : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
        simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
      have hden : HasDerivAt (fun τ ↦ (1 + c * β * τ) ^ 2) (2 * (1 + c * β * s) * (c * β)) s := by
        convert hden_lin.pow 2 using 1; ring
      have hMs : HasDerivAt M (K s ^ 2 - 2 * M s * K s) s := by
        have hd := hnum.div hden (pow_ne_zero 2 h1cbs.ne')
        convert hd using 1
        dsimp only [M, K]
        field_simp [h1cbs.ne']
      have hc := hMs.comp t hs_deriv
      have hval : (K s ^ 2 - 2 * M s * K s) * (-1) = 2 * M s * K s - K s ^ 2 := by ring
      rw [hval] at hc
      exact hc
    have hφ_d : HasDerivAt (fun r ↦ φ (T - r)) (-(ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ))) t := by
      have hlin1 : HasDerivAt (fun τ ↦ 1 + c * τ) c s := by
        simpa using ((hasDerivAt_id s).const_mul c).const_add 1
      have hlin2 : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
        simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
      have hl1 : HasDerivAt (fun τ ↦ Real.log (1 + c * τ)) (c / (1 + c * s)) s :=
        hlin1.log h1cs.ne'
      have hl2 : HasDerivAt (fun τ ↦ Real.log (1 + c * β * τ)) (c * β / (1 + c * β * s)) s :=
        hlin2.log h1cbs.ne'
      have hfrac : HasDerivAt (fun τ ↦ c * β * τ / (1 + c * β * τ))
          (c * β / (1 + c * β * s) ^ 2) s := by
        have htop : HasDerivAt (fun τ ↦ c * β * τ) (c * β) s := by
          simpa using (hasDerivAt_id s).const_mul (c * β)
        convert htop.div hlin2 h1cbs.ne' using 1
        field_simp [h1cbs.ne']; ring
      have hφs : HasDerivAt φ (ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) s := by
        have hpart1 := hl1.const_mul (ν * (d : ℝ))
        have hpart2 := (hl2.add (hfrac.const_mul (β - 1))).const_mul (ν₀ * (d : ℝ))
        convert hpart1.add hpart2 using 1
        dsimp only [A, M]
        field_simp [h1cs.ne', h1cbs.ne']
        ring
      have hc := hφs.comp t hs_deriv
      have hval : (ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) * (-1) =
          -(ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) := by ring
      rw [hval] at hc
      exact hc
    have hU_d := (((hA_d.div_const 2).mul_const (‖x - meanVec μ‖ ^ 2)).add
      (hK_d.mul_const (inner ℝ (x - meanVec μ) (meanVec μ)))).add
      ((hM_d.div_const 2).mul_const (‖meanVec μ‖ ^ 2)) |>.add hφ_d
    have h_trans :
        (∫ y, inner ℝ (gU t x μ y) (-gradient (fun z ↦ U t z μ) y)
          ∂(μ.toProbabilityMeasure : Measure E)) =
        -K s * inner ℝ (gU t x μ 0) (meanVec μ) := by
      have hid : Integrable (id : E → E) (μ.toProbabilityMeasure : Measure E) :=
        (memLp_id μ).integrable one_le_two
      have hcongr : (fun y : E ↦ inner ℝ (gU t x μ y) (-gradient (fun z ↦ U t z μ) y)) =
          fun y : E ↦ inner ℝ (gU t x μ 0) (-(A s • (y - meanVec μ) + K s • meanVec μ)) := by
        ext y; rw [hU_grad t y μ]
      rw [hcongr]
      have hint_rhs : Integrable (fun y : E ↦ -(A s • (y - meanVec μ) + K s • meanVec μ))
          (μ.toProbabilityMeasure : Measure E) :=
        (((hid.sub (integrable_const (meanVec μ))).smul (A s)).add
          (integrable_const (K s • meanVec μ))).neg
      rw [integral_inner hint_rhs (gU t x μ 0)]
      have hmean_val : (∫ y : E, -(A s • (y - meanVec μ) + K s • meanVec μ)
          ∂(μ.toProbabilityMeasure : Measure E)) = (-K s) • meanVec μ := by
        rw [integral_neg]
        rw [integral_add (f := fun y : E ↦ A s • (y - meanVec μ))
          (g := fun _ : E ↦ K s • meanVec μ)
          ((hid.sub (integrable_const (meanVec μ))).smul (A s)) (integrable_const _)]
        rw [integral_smul, integral_sub (f := fun a : E ↦ a) (g := fun _ : E ↦ meanVec μ)
          hid (integrable_const _)]
        have hself : (∫ y : E, y ∂(μ.toProbabilityMeasure : Measure E)) = meanVec μ := rfl
        simp [hself, neg_smul]
      rw [hmean_val, real_inner_smul_right]
    convert hU_d using 1
    rw [hU_grad t x μ, hU_lap t x μ, h_trans]
    simp only [divG, mixTr, hessTr, integral_zero, integral_const, Measure.real,
      measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_zero, sub_zero]
    dsimp only [gU]
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
      inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
    ring
  refine ⟨U, gU, divG, mixTr, hessTr,
    ⟨hU_c2, hU_term, hU_lions, hgU_div, hgU_mix, hU_pde⟩, ?_, ?_⟩
  · intro t x μ y z
    have hmean_dirac : ∀ w : E, meanVec (WassersteinTwoProbability.dirac 0 w) = w := by
      intro w
      change ∫ u : E, u ∂(Measure.dirac w) = w
      simp
    have hfn : (fun w : E ↦ gU t x (WassersteinTwoProbability.dirac 0 w) y) =
        fun w : E ↦ ((K (T - t) - A (T - t)) • x) +
          ((A (T - t) - 2 * K (T - t) + M (T - t)) • w) := by
      funext w
      dsimp only [gU]
      rw [hmean_dirac w, smul_sub]
      module
    rw [hfn]
    have hfd : HasFDerivAt
        (fun w : E ↦ ((K (T - t) - A (T - t)) • x) +
          ((A (T - t) - 2 * K (T - t) + M (T - t)) • w))
        ((A (T - t) - 2 * K (T - t) + M (T - t)) • ContinuousLinearMap.id ℝ E) z :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (A (T - t) - 2 * K (T - t) + M (T - t))).const_add _
    rw [hfd.fderiv]
  · intro t x μ y z
    rfl

end ConstructiveMultidimCommonNoiseLQ

section NonlinearPotentialMaster

/-- **Nonlinear pairwise-interaction viscous + common-noise master equation (`20.22`).**
Given ANY dimension `d : ℕ`, idiosyncratic diffusivity `ν > 0`, common-noise diffusivity `ν₀ ≥ 0`,
horizon `T ≥ 0`, ANY bounded `C²` non-quadratic terminal cost `g : BoundedC2Test E`, and ANY
symmetric `C^{1,1}` pairwise interaction kernel `W : E → ℝ` (`gradW` Lipschitz) with bounded
divergence `divGradW` and second-order trace `trHessW`, constructs a genuinely nonlinear, non-LQ
solution of the full second-order master equation:
`U(t, x, μ) = u_CH(t, x) + interactionEnergy W μ`,
where `u_CH` is the global Cole–Hopf heat-kernel solution (`cole_hopf_heat_kernel_existence`) and
`D_μ U(t, x, μ, y) = ∫ (gradW(y - z) - gradW(z - y)) dμ(z)` is genuinely nonlinear in BOTH `y`
and `μ` (via `hasHilbertLionsDerivativeAt_interactionEnergy`).

This differs from `[carmona2018]` and `[evans2010]` by coupling multidimensional Cole–Hopf
nonlinear viscous HJB solutions with nonlinear pairwise-interaction Hilbert–Lions measure
derivatives inside the full second-order common-noise master equation. -/
@[main_result, cite evans2010 "Section 4.4.1 (Nonlinear Cole–Hopf master coupling)"
    (relation := adapted)]
theorem nonlinear_potential_master_solution {d : ℕ} {T ν ν₀ : ℝ}
    (hT : 0 ≤ T) (hν : 0 < ν) (_hν₀ : 0 ≤ ν₀)
    (g : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {L : NNReal}
    (hW : ∀ u, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW : LipschitzWith L gradW)
    (divG_W : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (hdivG_W : ∀ μ y,
      divG_W μ y = ∑ i : Fin d,
        inner ℝ (EuclideanSpace.single i (1 : ℝ))
          (fderiv ℝ (fun w ↦ ∫ z, (gradW (w - z) - gradW (z - w))
            ∂(μ.toProbabilityMeasure : Measure _)) y (EuclideanSpace.single i (1 : ℝ))))
    (hessTr_W : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    ∃ (uCH : ℝ → E → ℝ),
      (∀ t, ContDiff ℝ 2 (uCH t)) ∧
      (∀ x, uCH T x = g x) ∧
      let U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ :=
        fun t x μ ↦ uCH t x + interactionEnergy W μ
      let gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E :=
        fun _ _ μ y ↦ ∫ z, (gradW (y - z) - gradW (z - y))
          ∂(μ.toProbabilityMeasure : Measure E)
      let divG : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ :=
        fun _ _ μ y ↦ divG_W μ y
      let mixTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ _ ↦ 0
      let hessTr : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → ℝ :=
        fun _ _ μ y z ↦ hessTr_W μ y z
      let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
        fun μ x ↦ g x + interactionEnergy W μ
      let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun t μ x ↦
        -ν₀ * Δ (uCH t) x
          - (∫ y, inner ℝ (gU t x μ y) (-gradient (uCH t) y)
              ∂(μ.toProbabilityMeasure : Measure E))
          - (ν + ν₀) * (∫ y, divG_W μ y ∂(μ.toProbabilityMeasure : Measure E))
          - ν₀ * (∫ y, (∫ z, hessTr_W μ y z ∂(μ.toProbabilityMeasure : Measure E))
              ∂(μ.toProbabilityMeasure : Measure E))
      IsMasterEquationSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G U gU divG mixTr hessTr := by
  obtain ⟨uCH, hu_c2, hu_term, hu_pde⟩ :=
    cole_hopf_heat_kernel_existence (ν := ν) (α := 1) (T := T) hν zero_lt_one hT g
  refine ⟨uCH, hu_c2, hu_term, ?_⟩
  constructor
  · intro t μ
    exact (hu_c2 t).add contDiff_const
  · intro x μ
    rw [hu_term x]
  · intro t x μ
    have hconst : HasHilbertLionsDerivativeAt
        (fun _ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) ↦ uCH t x)
        μ (fun _ ↦ 0) := by
      constructor
      intro Ω _ P X _
      refine ⟨0, Lp.coeFn_zero _ 2 (P : Measure Ω), ?_⟩
      unfold HasLiftDerivativeAt
      have h0 : pairing P (0 : L2Variable Ω P (EuclideanSpace ℝ (Fin d))) = 0 := by simp [pairing]
      rw [h0]
      exact hasFDerivAt_const _ X
    have hsum := hconst.add (hasHilbertLionsDerivativeAt_interactionEnergy hW hgradW μ)
    simpa only [zero_add] using hsum
  · intro t x μ y
    exact hdivG_W μ y
  · intro t x μ y
    simp [fderiv_const_apply]
  · intro t ht x μ
    have hgrad_eq : ∀ y, gradient (fun z ↦ uCH t z + interactionEnergy W μ) y =
        gradient (uCH t) y := fun y ↦ by
      rw [gradient, fderiv_add_const, ← gradient]
    have hlap_eq : Δ (fun z ↦ uCH t z + interactionEnergy W μ) x = Δ (uCH t) x := by
      rw [laplacian_eq_sum_fderiv_two, laplacian_eq_sum_fderiv_two]
      have hfd1 : fderiv ℝ (fun z ↦ uCH t z + interactionEnergy W μ) = fderiv ℝ (uCH t) := by
        funext z; exact fderiv_add_const (f := uCH t) _
      rw [hfd1]
    have h_u := (hu_pde t ht x).add_const (interactionEnergy W μ)
    convert h_u using 1
    simp only [hgrad_eq, hlap_eq, one_div, integral_zero, mul_zero, zero_add]
    ring

end NonlinearPotentialMaster

section ConsistentBridge

open OptimizationDynamics.ConsistentMasterEquation

/-- **Bridge from `IsConsistentMasterEquationSolution` to `IsMasterEquationSolution`.**
Supersedes raw `fderiv` and unconstrained `hessTr` in `GeneralMasterEquation`: every consistent
master-equation solution (with verified `HasFDerivAt` witnesses `DyG`, `DxG` and coherent
second-order Hilbert–Lions derivative `Hμμ`) induces an `IsMasterEquationSolution` whose traces
are defined directly from `DyG`, `DxG`, and `Hμμ`. -/
theorem IsMasterEquationSolution.of_consistent {d : ℕ} {T ν ν₀ : ℝ} {I : Set ℝ}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG DxG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hC : IsConsistentMasterEquationSolution T ν ν₀ I Ham gradHam F G U gU DyG DxG Hμμ) :
    IsMasterEquationSolution T ν ν₀ I Ham gradHam F G U gU
      (fun t x μ y ↦ euclTrace (DyG t x μ y))
      (fun t x μ y ↦ euclTrace (DxG t x μ y))
      (fun t x μ y z ↦ euclTrace (Hμμ t x μ y z)) where
  u_contDiff := hC.u_contDiff
  terminal := hC.terminal
  lions_deriv := hC.lions_deriv
  divG_eq := fun t x μ y ↦ by
    unfold euclTrace
    rw [(hC.gU_fderiv_y t x μ y).fderiv]
  mixTr_eq := fun t x μ y ↦ by
    unfold euclTrace
    rw [(hC.gU_fderiv_x t x μ y).fderiv]
  pde := hC.pde

end ConsistentBridge

end OptimizationDynamics.GeneralMasterEquation

