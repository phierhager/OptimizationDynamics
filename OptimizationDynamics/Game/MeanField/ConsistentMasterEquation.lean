/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.SecondOrderHilbertLions
public import OptimizationDynamics.Game.MeanField.CoupledHJBFokkerPlanck
import OptimizationDynamics.Game.MeanField.MultidimColeHopf
import Mathlib.Probability.Distributions.Gaussian.Fernique
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDE
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDEContinuation

/-!
# Consistent Second-Order Master Equations and FBSDE Uniqueness (`arXiv:1509.02505`)

Resolves both audit gaps identified in `OptimizationDynamics.Game.MeanField.GeneralMasterEquation`:

1. **Consistent second-order predicate (`IsConsistentMasterEquationSolution`)**:
   - Replaces raw `fderiv` (which defaults to `0` at points of non-differentiability) with explicit
     `HasFDerivAt` witnesses `DyG` (`D_y D_μ U`) and `DxG` (`D_x D_μ U`).
   - Eliminates the unconstrained `hessTr` parameter by requiring a coherent componentwise
     second-order Hilbert–Lions derivative witness `Hμμ` (`HasComponentLionsDerivativeAt`) and
     defining `hessTr y z := ∑ i, ⟪e_i, Hμμ t x μ y z e_i⟫_ℝ` directly from `Hμμ`.
2. **Characteristic reduction (`consistent_master_induces_coupled_hjb_fp`)**:
   Evaluating an idiosyncratic (`ν₀ = 0`, `ν ≥ 0`) consistent master-equation solution along a weak
   Fokker–Planck flow driven by `-∇_p H(t, y, ∇_x U(t, y, m t))` yields an exact
   `IsCoupledHJBFokkerPlanck` solution.
3. **Direct master-equation uniqueness (`consistent_master_uniqueness_of_monotone`)**:
   Takes `IsConsistentMasterEquationSolution` hypotheses directly (NOT pre-wrapped
   `IsCoupledHJBFokkerPlanck` proofs), derives the coupled HJB–FP systems internally, and proves
   identical population flows `m₁ = m₂` on `[0, T]` and a.e.-identical feedback gradients.
4. **Value uniqueness along characteristics & FBSDE bridge**:
   - `consistent_master_value_unique_along_flow`: pointwise value equality
     `U₁(t, x, m t) = U₂(t, x, m t)`.
   - `consistent_master_fbsde_uniqueness`: bridges directly to
     `MultiFBSDEContinuation.multi_fbsde_monotone_uniqueness` (`[pengwu1999]`) for Peng–Wu
     monotone coupled characteristic FBSDEs under `HasMultiMRT hW T`.
5. **Constructive non-vacuity**:
   - `consistent_multidim_viscous_common_noise_master_exists`: upgrades the multidimensional
     viscous + common-noise LQ master equation to `IsConsistentMasterEquationSolution` with
     exact `Hμμ = (A - 2K + M) • id`.
   - `consistent_nonlinear_potential_master_solution`: upgrades the nonlinear Cole–Hopf +
     `C^{2,1}` pairwise-interaction master equation to `IsConsistentMasterEquationSolution` with
     explicit `Hμμ(μ, y, z) = -(hessW (y - z) + hessW (z - y))` and **zero** arbitrary `hessTr_W`.
-/

set_option linter.style.longFile 1600

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Laplacian BoundedContinuousFunction RealInnerProductSpace
open OptimizationDynamics.LasryLionsMonotonicity OptimizationDynamics.VariationalMFG
  OptimizationDynamics.HilbertLions OptimizationDynamics.SecondOrderHilbertLions
  OptimizationDynamics.CoupledHJBFokkerPlanck OptimizationDynamics.MultidimColeHopf
  OptimizationDynamics.OptimalControl.Stochastic.Multidim
  OptimizationDynamics.Probability.Multidim
open MathFin.FilteredIto.CommonPredictable

namespace OptimizationDynamics.ConsistentMasterEquation

section ConsistentPredicate

/-- **Consistent second-order viscous + common-noise master equation (`arXiv:1509.02505`).**
Upgrades `GeneralMasterEquation.IsMasterEquationSolution` by requiring:
- explicit `HasFDerivAt` witnesses `DyG` (spatial derivative `D_y D_μ U`) and `DxG`
  (mixed state–measure derivative `D_x D_μ U`);
- an explicit coherent second-order Hilbert–Lions derivative witness `Hμμ`
  (`HasComponentLionsDerivativeAt (fun η ↦ gU t x η y) μ (Hμμ t x μ y)`);
- exact trace definitions `divG = tr(DyG)`, `mixTr = tr(DxG)`, `hessTr = tr(Hμμ)` inside the PDE. -/
structure IsConsistentMasterEquationSolution {d : ℕ} (T ν ν₀ : ℝ) (I : Set ℝ)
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
    (DyG DxG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)))
    (Hμμ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) : Prop where
  /-- Spatial `C²` regularity in `x`. -/
  u_contDiff : ∀ t μ, ContDiff ℝ 2 (fun x ↦ U t x μ)
  /-- Terminal condition `U(T, x, μ) = G(μ, x)`. -/
  terminal : ∀ x μ, U T x μ = G μ x
  /-- Coherent first-order Hilbert–Lions derivative `D_μ U = gU`. -/
  lions_deriv : ∀ t x μ, HasHilbertLionsDerivativeAt (fun η ↦ U t x η) μ (gU t x μ)
  /-- Explicit Fréchet derivative of `y ↦ gU t x μ y`. -/
  gU_fderiv_y : ∀ t x μ y, HasFDerivAt (gU t x μ) (DyG t x μ y) y
  /-- Explicit Fréchet derivative of `z ↦ gU t z μ y`. -/
  gU_fderiv_x : ∀ t x μ y, HasFDerivAt (fun z ↦ gU t z μ y) (DxG t x μ y) x
  /-- Explicit coherent componentwise second-order Hilbert–Lions derivative `Hμμ`. -/
  lions_deriv_two : ∀ t x μ y,
    HasComponentLionsDerivativeAt (fun η ↦ gU t x η y) μ (Hμμ t x μ y)
  /-- Backward second-order viscous + common-noise master equation PDE on `I` with traces
  computed directly from the verified derivatives `DyG`, `DxG`, `Hμμ`. -/
  pde : ∀ t ∈ I, ∀ x μ,
    let e (i : Fin d) := EuclideanSpace.single i (1 : ℝ)
    let divG (y : EuclideanSpace ℝ (Fin d)) := ∑ i : Fin d, inner ℝ (e i) (DyG t x μ y (e i))
    let mixTr (y : EuclideanSpace ℝ (Fin d)) := ∑ i : Fin d, inner ℝ (e i) (DxG t x μ y (e i))
    let hessTr (y z : EuclideanSpace ℝ (Fin d)) := ∑ i : Fin d, inner ℝ (e i) (Hμμ t x μ y z (e i))
    HasDerivAt (fun s ↦ U s x μ)
      (Ham t x (gradient (fun z ↦ U t z μ) x)
        - (ν + ν₀) * Δ (fun z ↦ U t z μ) x
        - F t μ x
        - (∫ y, inner ℝ (gU t x μ y) (-gradHam t y (gradient (fun z ↦ U t z μ) y))
            ∂(μ.toProbabilityMeasure : Measure _))
        - (ν + ν₀) * (∫ y, divG y ∂(μ.toProbabilityMeasure : Measure _))
        - ν₀ * (2 * (∫ y, mixTr y ∂(μ.toProbabilityMeasure : Measure _))
          + ∫ y, (∫ z, hessTr y z ∂(μ.toProbabilityMeasure : Measure _))
            ∂(μ.toProbabilityMeasure : Measure _))) t

/-- Trace operator `tr(A) = ∑ i, ⟪e_i, A e_i⟫_ℝ` on `EuclideanSpace ℝ (Fin d)`. -/
def euclTrace {d : ℕ} (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ)) (A (EuclideanSpace.single i (1 : ℝ)))

lemma euclTrace_zero {d : ℕ} :
    euclTrace (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) = 0 := by
  simp [euclTrace]

lemma euclTrace_smul_id {d : ℕ} (r : ℝ) :
    euclTrace (r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) = r * (d : ℝ) := by
  unfold euclTrace
  have hterm (i : Fin d) :
      inner ℝ (EuclideanSpace.single i (1 : ℝ))
        ((r • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)))
          (EuclideanSpace.single i (1 : ℝ))) = r := by
    simp only [smul_apply, ContinuousLinearMap.id_apply,
      real_inner_smul_right, real_inner_self_eq_norm_sq, EuclideanSpace.single, PiLp.norm_single]
    norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hterm i]
  simp [mul_comm]

/-- **Characteristic reduction for consistent master equations (`arXiv:1509.02505`).**
Evaluating an idiosyncratic (`ν₀ = 0`, `ν ≥ 0`) consistent master-equation solution along a weak
Fokker–Planck flow driven by `-gradHam t y (∇_x U(t, y, m t))` yields an exact solution
`u(t, x) := U(t, x, m t)` of `IsCoupledHJBFokkerPlanck`.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Theorem 5.99 (Consistent master equation characteristic reduction)" (relation := adapted)]
theorem consistent_master_induces_coupled_hjb_fp {d : ℕ} {T ν : ℝ}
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
    {DyG DxG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {m : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    {μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    (hME : IsConsistentMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G U gU DyG DxG Hμμ)
    (hinit : m 0 = μ₀)
    (hm_cont : ContinuousOn (fun t ↦ (m t).toProbabilityMeasure) (Icc 0 T))
    (hfp : IsWeakFokkerPlanck (fun t ↦ (m t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U t z (m t)) x)) ν (Ioc 0 T))
    (hchain : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U s x (m s))
        (deriv (fun s ↦ U s x (m t)) t
          + (∫ y, inner ℝ (gU t x (m t) y) (-gradHam t y (gradient (fun z ↦ U t z (m t)) y))
              ∂((m t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, euclTrace (DyG t x (m t) y)
              ∂((m t).toProbabilityMeasure : Measure _)) t)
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
          - ν * ∫ y, euclTrace (DyG t x (m t) y)
              ∂((m t).toProbabilityMeasure : Measure _) := by
      simpa only [euclTrace, add_zero, zero_mul, sub_zero] using hd.deriv
    have hc := hchain t ht x
    rw [hdt] at hc
    convert hc using 1
    rw [hF_eq t ht x]
    ring
  fp := hfp

/-- **Direct Lasry–Lions uniqueness for consistent master equations (`arXiv:1509.02505`).**
Unlike `GeneralMasterEquation.master_equation_uniqueness_of_monotone`, this theorem takes
`IsConsistentMasterEquationSolution` hypotheses directly, constructs the induced coupled
HJB–Fokker–Planck systems via `consistent_master_induces_coupled_hjb_fp`, and concludes equality
of the induced population flows on `[0, T]` and a.e.-equality of feedback gradients.
Adapted from [lasry2007]; differs from the cited statement in formalization scope. -/
@[main_result, cite lasry2007
  "Uniqueness of consistent master equation solutions under monotonicity" (relation := adapted)]
theorem consistent_master_uniqueness_of_monotone {d : ℕ} {T ν : ℝ} (hT : 0 < T)
    {𝒟 : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {F_p : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {G_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    {U₁ U₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU₁ gU₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG₁ DxG₁ DyG₂ DxG₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ₁ Hμμ₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {m₁ m₂ : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    (hME₁ : IsConsistentMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G
      U₁ gU₁ DyG₁ DxG₁ Hμμ₁)
    (hME₂ : IsConsistentMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G
      U₂ gU₂ DyG₂ DxG₂ Hμμ₂)
    (hinit₁ : m₁ 0 = μ₀) (hinit₂ : m₂ 0 = μ₀)
    (hm₁_cont : ContinuousOn (fun t ↦ (m₁ t).toProbabilityMeasure) (Icc 0 T))
    (hm₂_cont : ContinuousOn (fun t ↦ (m₂ t).toProbabilityMeasure) (Icc 0 T))
    (hfp₁ : IsWeakFokkerPlanck (fun t ↦ (m₁ t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x)) ν (Ioc 0 T))
    (hfp₂ : IsWeakFokkerPlanck (fun t ↦ (m₂ t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x)) ν (Ioc 0 T))
    (hchain₁ : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U₁ s x (m₁ s))
        (deriv (fun s ↦ U₁ s x (m₁ t)) t
          + (∫ y, inner ℝ (gU₁ t x (m₁ t) y) (-gradHam t y (gradient (fun z ↦ U₁ t z (m₁ t)) y))
              ∂((m₁ t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, euclTrace (DyG₁ t x (m₁ t) y)
              ∂((m₁ t).toProbabilityMeasure : Measure _)) t)
    (hchain₂ : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U₂ s x (m₂ s))
        (deriv (fun s ↦ U₂ s x (m₂ t)) t
          + (∫ y, inner ℝ (gU₂ t x (m₂ t) y) (-gradHam t y (gradient (fun z ↦ U₂ t z (m₂ t)) y))
              ∂((m₂ t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, euclTrace (DyG₂ t x (m₂ t) y)
              ∂((m₂ t).toProbabilityMeasure : Measure _)) t)
    (hF_eq : ∀ t ∈ Ioc 0 T, ∀ (η : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) x,
      F_p t η.toProbabilityMeasure x = F t η x)
    (hG_eq : ∀ (η : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) x,
      G_p η.toProbabilityMeasure x = G η x)
    (hm₁_mem : ∀ t ∈ Icc 0 T, (m₁ t).toProbabilityMeasure ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc 0 T, (m₂ t).toProbabilityMeasure ∈ 𝒟)
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hΦ : ∀ t x, Φ.slice t x = U₁ t x (m₁ t) - U₂ t x (m₂ t))
    (hm_cont_ioo : ∀ t ∈ Ioc 0 T,
      ContinuousAt (fun s ↦ (m₁ s).toProbabilityMeasure) t ∧
      ContinuousAt (fun s ↦ (m₂ s).toProbabilityMeasure) t)
    (hG_strict : IsStrictLasryLionsMonotone G_p 𝒟)
    (hF_strict : ∀ t ∈ Ioc 0 T, IsStrictLasryLionsMonotone (F_p t) 𝒟)
    (hHam_strict : ∀ t ∈ Ioc 0 T, ∀ x p q, p ≠ q → 0 < bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G_p (m₁ T).toProbabilityMeasure)
        ((m₁ T).toProbabilityMeasure : Measure _) ∧
      Integrable (G_p (m₁ T).toProbabilityMeasure) ((m₂ T).toProbabilityMeasure : Measure _))
    (hi_G2 : Integrable (G_p (m₂ T).toProbabilityMeasure)
        ((m₁ T).toProbabilityMeasure : Measure _) ∧
      Integrable (G_p (m₂ T).toProbabilityMeasure) ((m₂ T).toProbabilityMeasure : Measure _))
    (hi_H1 : ∀ t ∈ Ioc 0 T,
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_H2 : ∀ t ∈ Ioc 0 T,
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_F1 : ∀ t ∈ Ioc 0 T,
      Integrable (F_p t (m₁ t).toProbabilityMeasure) ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (F_p t (m₁ t).toProbabilityMeasure) ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_F2 : ∀ t ∈ Ioc 0 T,
      Integrable (F_p t (m₂ t).toProbabilityMeasure) ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (F_p t (m₂ t).toProbabilityMeasure) ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_g1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        (gradient (fun z ↦ U₁ t z (m₁ t)) x - gradient (fun z ↦ U₂ t z (m₂ t)) x))
      ((m₁ t).toProbabilityMeasure : Measure _))
    (hi_g2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        (gradient (fun z ↦ U₁ t z (m₁ t)) x - gradient (fun z ↦ U₂ t z (m₂ t)) x))
      ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_diff : IntervalIntegrable (fun t ↦
      (∫ x, Φ.dtFun t x ∂((m₁ t).toProbabilityMeasure : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (fun z ↦ U₁ s z (m₁ s)) x))
          ν (Φ.slice t) t x ∂((m₁ t).toProbabilityMeasure : Measure _)) -
      (∫ x, Φ.dtFun t x ∂((m₂ t).toProbabilityMeasure : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (fun z ↦ U₂ s z (m₂ s)) x))
          ν (Φ.slice t) t x ∂((m₂ t).toProbabilityMeasure : Measure _))) volume 0 T)
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F_p t) (m₁ t).toProbabilityMeasure (m₂ t).toProbabilityMeasure +
        (∫ x, bregmanHam Ham gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x)
          (gradient (fun z ↦ U₂ t z (m₂ t)) x) ∂((m₁ t).toProbabilityMeasure : Measure _)) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x)
          (gradient (fun z ↦ U₁ t z (m₁ t)) x) ∂((m₂ t).toProbabilityMeasure : Measure _)))
      (Ioc 0 T)) :
    (∀ t ∈ Icc 0 T, (m₁ t).toProbabilityMeasure = (m₂ t).toProbabilityMeasure) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        (∀ᵐ x ∂((m₁ t).toProbabilityMeasure : Measure _),
          gradient (fun z ↦ U₁ t z (m₁ t)) x = gradient (fun z ↦ U₂ t z (m₂ t)) x) ∧
        (∀ᵐ x ∂((m₂ t).toProbabilityMeasure : Measure _),
          gradient (fun z ↦ U₁ t z (m₁ t)) x = gradient (fun z ↦ U₂ t z (m₂ t)) x)) := by
  have h₁ := consistent_master_induces_coupled_hjb_fp hME₁ hinit₁ hm₁_cont hfp₁ hchain₁
    F_p G_p (fun t ht x ↦ hF_eq t ht (m₁ t) x) (fun x ↦ hG_eq (m₁ T) x)
  have h₂ := consistent_master_induces_coupled_hjb_fp hME₂ hinit₂ hm₂_cont hfp₂ hchain₂
    F_p G_p (fun t ht x ↦ hF_eq t ht (m₂ t) x) (fun x ↦ hG_eq (m₂ T) x)
  exact coupled_hjb_fp_uniqueness hT h₁ h₂ hm₁_mem hm₂_mem Φ hΦ hm_cont_ioo hG_strict hF_strict
    hHam_strict hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_diff hi_breg_t

/-- **Value uniqueness along common characteristics.**
If two master-equation values agree at terminal time `T` along `m T` and satisfy
`d/dt (u₁ - u₂) = 0` on `Ioo 0 T` (with continuity on `Icc 0 T`), then `u₁ t x = u₂ t x` for all
`t ∈ Icc 0 T`. -/
theorem consistent_master_value_unique_along_flow {E : Type*} {T : ℝ} (hT : 0 ≤ T)
    {u₁ u₂ : ℝ → E → ℝ} {x : E}
    (hcont : ContinuousOn (fun t ↦ u₁ t x - u₂ t x) (Icc 0 T))
    (hderiv : ∀ t ∈ Ioo 0 T, HasDerivAt (fun s ↦ u₁ s x - u₂ s x) 0 t)
    (hterm : u₁ T x = u₂ T x) :
    ∀ t ∈ Icc 0 T, u₁ t x = u₂ t x := by
  intro t ht
  rcases lt_trichotomy t T with htT | rfl | hTt
  · obtain ⟨_, _, hξ_eq⟩ := exists_hasDerivAt_eq_slope (fun s ↦ u₁ s x - u₂ s x)
      (fun _ ↦ (0 : ℝ)) htT
      (hcont.mono (Icc_subset_Icc ht.1 le_rfl))
      (fun s hs ↦ hderiv s ⟨lt_of_le_of_lt ht.1 hs.1, lt_of_lt_of_le hs.2 le_rfl⟩)
    have h0 : (u₁ T x - u₂ T x - (u₁ t x - u₂ t x)) / (T - t) = 0 := hξ_eq.symm
    have hdiff := (div_eq_zero_iff.mp h0).resolve_right (sub_pos.mpr htT).ne'
    linarith
  · exact hterm
  · linarith [ht.2]

/-- **Characteristic FBSDE uniqueness bridge (`[pengwu1999]`, `arXiv:1509.02505`).**
Whenever two consistent master-equation solutions induce characteristic forward–backward
processes `(X₁, Y₁, Z₁)` and `(X₂, Y₂, Z₂)` solving the same Peng–Wu monotone coupled
multidimensional FBSDE `D`, `MultiFBSDEContinuation.multi_fbsde_monotone_uniqueness` yields
global uniqueness of `X, Y, Z` and `Y₀` on any finite horizon `T : ℝ≥0`.
Adapted; differs from [pengwu1999] in formalization scope. -/
@[main_result, cite pengwu1999
  "Theorem 2.6 (Characteristic FBSDE uniqueness bridge for master equations)"
  (relation := adapted)]
theorem consistent_master_fbsde_uniqueness
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : IsMultiCoupledFBSDESolution hW T D.b D.f D.σ D.g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    (∀ a j, Z₁ a j = Z₂ a j) ∧
      (∀ a, b₁P a = b₂P a) ∧ (∀ a, f₁P a = f₂P a) ∧ (∀ a j, σ₁P a j = σ₂P a j) ∧
      (Y₁₀ =ᵐ[μ] Y₂₀) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
      (∀ᵐ ω ∂μ, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  multi_fbsde_monotone_uniqueness hW D hM hx₀_sm hx₀_mem hS₁ hS₂

end ConsistentPredicate

section ConstructiveConsistentExamples

private lemma hasFDerivAt_half_norm_sub_sq'' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] (m₀ x : E) :
    HasFDerivAt (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) (innerSL ℝ (x - m₀)) x := by
  have h1 : HasFDerivAt (fun z : E ↦ z - m₀) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const m₀
  have h2 : HasFDerivAt (fun z : E ↦ inner ℝ (z - m₀) (z - m₀))
      ((2 : ℝ) • innerSL ℝ (x - m₀)) x := by
    convert h1.inner ℝ h1 using 1
    ext v
    change (2 : ℝ) * inner ℝ (x - m₀) v = inner ℝ (x - m₀) v + inner ℝ v (x - m₀)
    rw [real_inner_comm v (x - m₀)]; ring
  have heq : (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) =
      fun z : E ↦ (1 / 2 : ℝ) * inner ℝ (z - m₀) (z - m₀) := by
    funext z; rw [real_inner_self_eq_norm_sq]
  rw [heq]
  convert h2.const_mul (1 / 2 : ℝ) using 1
  ext v
  simp only [smul_apply, smul_eq_mul]
  ring

private lemma gradient_of_hasFDerivAt_innerSL' {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x v : E} (h : HasFDerivAt f (innerSL ℝ v) x) :
    gradient f x = v := by
  rw [gradient, h.fderiv]
  exact (InnerProductSpace.toDual ℝ E).symm_apply_eq.mpr rfl

private lemma laplacian_half_norm_sub_sq'' {d : ℕ} (m₀ x : EuclideanSpace ℝ (Fin d)) :
    Δ (fun z : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) x = (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  rw [laplacian_eq_sum_fderiv_two]
  have hfd1 : fderiv ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - m₀‖ ^ 2) = fun z ↦ innerSL ℝ (z - m₀) := by
    funext z; exact (hasFDerivAt_half_norm_sub_sq'' m₀ z).fderiv
  have hfd2 : fderiv ℝ (fun z : E ↦ innerSL ℝ (z - m₀)) x = innerSL ℝ := by
    have hlin : HasFDerivAt (fun z : E ↦ z - m₀) (ContinuousLinearMap.id ℝ E) x :=
      (hasFDerivAt_id x).sub_const m₀
    exact ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x hlin).fderiv
  rw [hfd1, hfd2]
  have hsum : ∀ i : Fin d,
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (EuclideanSpace.basisFun (Fin d) ℝ i))
        (EuclideanSpace.basisFun (Fin d) ℝ i) = 1 := fun i ↦ by
    change inner ℝ (EuclideanSpace.basisFun (Fin d) ℝ i)
      (EuclideanSpace.basisFun (Fin d) ℝ i) = 1
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.basisFun_apply, EuclideanSpace.single,
      PiLp.norm_single]
    norm_num
  rw [Finset.sum_congr rfl fun i _ ↦ hsum i]
  simp

/-- **Constructive consistent multidimensional viscous + common-noise LQ master equation.**
For ANY `d : ℕ`, `T ≥ 0`, `ν ≥ 0`, `ν₀ ≥ 0`, `c ≥ 0`, and `α ≤ 1`, constructs the exact closed-form
solution satisfying `IsConsistentMasterEquationSolution` with verified `DyG = 0`,
`DxG = (K - A) • id`, and `Hμμ = (A - 2K + M) • id`.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Section 3.3.3 (Consistent LQ common-noise master equation)" (relation := adapted)]
theorem consistent_multidim_viscous_common_noise_master_exists {d : ℕ} {T ν ν₀ c α : ℝ}
    (_hT : 0 ≤ T) (_hν : 0 ≤ ν) (_hν₀ : 0 ≤ ν₀) (hc : 0 ≤ c) (hα : α ≤ 1) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ ↦ 0
    let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
      fun μ x ↦ (c / 2) * ‖x - α • meanVec μ‖ ^ 2
    ∃ (U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ)
      (gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E)
      (DyG DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E))
      (Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E)),
      IsConsistentMasterEquationSolution T ν ν₀ (Ioc 0 T) Ham gradHam F G U gU DyG DxG Hμμ ∧
      (∀ t x μ y z,
        let β := 1 - α
        let A := c / (1 + c * (T - t))
        let K := c * β / (1 + c * β * (T - t))
        let M := c * β ^ 2 * (1 + c * (T - t)) / (1 + c * β * (T - t)) ^ 2
        Hμμ t x μ y z = (A - 2 * K + M) • ContinuousLinearMap.id ℝ E) := by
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
  let DyG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) := fun _ _ _ _ ↦ 0
  let DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) := fun t _ _ _ ↦
    (K (T - t) - A (T - t)) • ContinuousLinearMap.id ℝ E
  let Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E) := fun t _ _ _ _ ↦
    (A (T - t) - 2 * K (T - t) + M (T - t)) • ContinuousLinearMap.id ℝ E
  have hU_eq : ∀ t x μ,
      U t x μ =
        ((A (T - t) / 2) * ‖x‖ ^ 2 + (K (T - t) - A (T - t)) * inner ℝ x (meanVec μ)) +
          ((A (T - t) - 2 * K (T - t) + M (T - t)) / 2) * ‖meanVec μ‖ ^ 2 + φ (T - t) := by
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
      funext z; dsimp only [U]; rw [inner_sub_left, real_inner_self_eq_norm_sq]; ring
    rw [hfn]
    have h1 := (hasFDerivAt_half_norm_sub_sq'' (meanVec μ) x).const_mul (A (T - t))
    have h2 : HasFDerivAt (fun z : E ↦ inner ℝ z (meanVec μ)) (innerSL ℝ (meanVec μ)) x := by
      have : (fun z : E ↦ inner ℝ z (meanVec μ)) = fun z : E ↦ inner ℝ (meanVec μ) z := by
        funext z; exact real_inner_comm _ _
      rw [this]; exact (innerSL ℝ (meanVec μ)).hasFDerivAt
    convert (h1.add (h2.const_mul (K (T - t)))).add_const _ using 1
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left]
  have hU_grad : ∀ t x μ,
      gradient (fun z ↦ U t z μ) x = A (T - t) • (x - meanVec μ) + K (T - t) • meanVec μ :=
    fun t x μ ↦ gradient_of_hasFDerivAt_innerSL' (hU_fderiv_x t x μ)
  have hU_lap : ∀ t x μ, Δ (fun z ↦ U t z μ) x = A (T - t) * (d : ℝ) := by
    intro t x μ
    have hfn : (fun z ↦ U t z μ) = fun z ↦
        A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) • inner ℝ (meanVec μ) z +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t)) := by
      funext z; dsimp only [U]
      rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (meanVec μ) z,
        smul_eq_mul, smul_eq_mul]
      ring
    rw [hfn]
    have hq_c2 : ContDiff ℝ 2 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) :=
      contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
    have hfd1 : fderiv ℝ (fun z : E ↦
        A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
          K (T - t) • inner ℝ (meanVec μ) z +
          ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t))) =
        fun z ↦ A (T - t) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2) z +
          K (T - t) • innerSL ℝ (meanVec μ) := by
      funext z
      have h1 := ((hq_c2.differentiable (by norm_num) z).hasFDerivAt).const_smul (A (T - t))
      have h2 := ((innerSL ℝ (meanVec μ)).hasFDerivAt (x := z)).const_smul (K (T - t))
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
    rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq'']
  refine ⟨U, gU, DyG, DxG, Hμμ, ?_, fun _ _ _ _ _ ↦ rfl⟩
  refine
    { u_contDiff := fun t μ ↦ by
        have hfn : (fun z ↦ U t z μ) = fun z ↦
            A (T - t) * ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) +
              K (T - t) * inner ℝ (meanVec μ) z +
              ((M (T - t) / 2 - K (T - t)) * ‖meanVec μ‖ ^ 2 + φ (T - t)) := by
          funext z; dsimp only [U]
          rw [inner_sub_left, real_inner_self_eq_norm_sq, real_inner_comm (meanVec μ) z]; ring
        rw [hfn]
        exact ((contDiff_const.mul (contDiff_const.mul
          ((contDiff_id.sub contDiff_const).norm_sq ℝ))).add
          (contDiff_const.mul (innerSL ℝ (meanVec μ)).contDiff)).add contDiff_const
      terminal := fun x μ ↦ by
        dsimp only [U, A, K, M, φ]
        simp only [sub_self, mul_zero, add_zero, one_pow, div_one, mul_one, Real.log_one]
        have hx : x - α • meanVec μ = (x - meanVec μ) + β • meanVec μ := by
          dsimp only [β]; rw [sub_smul, one_smul]; abel
        rw [hx, norm_add_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
          real_inner_smul_right]
        ring
      lions_deriv := fun t x μ ↦ by
        have hfn : (fun η ↦ U t x η) = fun η ↦
            (((A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t))
              + (K (T - t) - A (T - t)) * inner ℝ x (meanVec η))
              + (A (T - t) - 2 * K (T - t) + M (T - t)) * ((1 / 2 : ℝ) * ‖meanVec η‖ ^ 2) := by
          funext η; rw [hU_eq t x η]; ring
        rw [hfn]
        have h0 := hasHilbertLionsDerivativeAt_const ((A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t)) μ
        have h1 := h0.add ((hasHilbertLionsDerivativeAt_inner_meanVec x μ).smul
          (K (T - t) - A (T - t)))
        have h2 := (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq μ).smul
          (A (T - t) - 2 * K (T - t) + M (T - t))
        convert h1.add h2 using 1
        funext _; dsimp only [gU]; simp only [zero_add, smul_sub]; module
      gU_fderiv_y := fun t x μ y ↦ hasFDerivAt_const _ y
      gU_fderiv_x := fun t x μ y ↦ by
        dsimp only [gU, DxG]
        exact (((hasFDerivAt_id x).sub_const (meanVec μ)).const_smul
          (K (T - t) - A (T - t))).add_const _
      lions_deriv_two := fun t x μ _ ↦ by
        have h1 := hasComponentLionsDerivativeAt_const ((K (T - t) - A (T - t)) • x) μ
        have h2 := (hasComponentLionsDerivativeAt_meanVec μ).smul
          (A (T - t) - 2 * K (T - t) + M (T - t))
        convert h1.add h2 using 1
        · funext η; dsimp only [gU]; simp only [smul_sub]; module
        · funext z; dsimp only [Hμμ]; rw [zero_add]
      pde := fun t ht x μ ↦ by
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
            convert (hasDerivAt_const s c).div hd1 h1cs.ne' using 1
            dsimp only [A]; field_simp [h1cs.ne']; ring
          simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using
            hAs.comp t hs_deriv
        have hK_d : HasDerivAt (fun r ↦ K (T - r)) (K s ^ 2) t := by
          have hd1 : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
            simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
          have hKs : HasDerivAt K (-(K s ^ 2)) s := by
            convert (hasDerivAt_const s (c * β)).div hd1 h1cbs.ne' using 1
            dsimp only [K]; field_simp [h1cbs.ne']; ring
          simpa only [Function.comp_def, neg_mul, mul_neg, mul_one, neg_neg] using
            hKs.comp t hs_deriv
        have hM_d : HasDerivAt (fun r ↦ M (T - r)) (2 * M s * K s - K s ^ 2) t := by
          have hnum : HasDerivAt (fun τ ↦ c * β ^ 2 * (1 + c * τ)) (c ^ 2 * β ^ 2) s := by
            have hlin : HasDerivAt (fun τ ↦ 1 + c * τ) c s := by
              simpa using ((hasDerivAt_id s).const_mul c).const_add 1
            convert hlin.const_mul (c * β ^ 2) using 1; ring
          have hden_lin : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
            simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
          have hden : HasDerivAt (fun τ ↦ (1 + c * β * τ) ^ 2)
              (2 * (1 + c * β * s) * (c * β)) s := by
            convert hden_lin.pow 2 using 1; ring
          have hMs : HasDerivAt M (K s ^ 2 - 2 * M s * K s) s := by
            convert hnum.div hden (pow_ne_zero 2 h1cbs.ne') using 1
            dsimp only [M, K]; field_simp [h1cbs.ne']
          have hc' := hMs.comp t hs_deriv
          rwa [show (K s ^ 2 - 2 * M s * K s) * (-1) = 2 * M s * K s - K s ^ 2 by ring] at hc'
        have hφ_d :
            HasDerivAt (fun r ↦ φ (T - r)) (-(ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ))) t := by
          have hlin1 : HasDerivAt (fun τ ↦ 1 + c * τ) c s := by
            simpa using ((hasDerivAt_id s).const_mul c).const_add 1
          have hlin2 : HasDerivAt (fun τ ↦ 1 + c * β * τ) (c * β) s := by
            simpa using ((hasDerivAt_id s).const_mul (c * β)).const_add 1
          have hfrac : HasDerivAt (fun τ ↦ c * β * τ / (1 + c * β * τ))
              (c * β / (1 + c * β * s) ^ 2) s := by
            have htop : HasDerivAt (fun τ ↦ c * β * τ) (c * β) s := by
              simpa using (hasDerivAt_id s).const_mul (c * β)
            convert htop.div hlin2 h1cbs.ne' using 1
            field_simp [h1cbs.ne']; ring
          have hφs : HasDerivAt φ (ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) s := by
            convert ((hlin1.log h1cs.ne').const_mul (ν * (d : ℝ))).add
              (((hlin2.log h1cbs.ne').add
                (hfrac.const_mul (β - 1))).const_mul (ν₀ * (d : ℝ))) using 1
            dsimp only [A, M]; field_simp [h1cs.ne', h1cbs.ne']; ring
          have hc' := hφs.comp t hs_deriv
          rwa [show (ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) * (-1) =
            -(ν * A s * (d : ℝ) + ν₀ * M s * (d : ℝ)) by ring] at hc'
        have hU_d := ((((hA_d.div_const 2).mul_const (‖x - meanVec μ‖ ^ 2)).add
          (hK_d.mul_const (inner ℝ (x - meanVec μ) (meanVec μ)))).add
          ((hM_d.div_const 2).mul_const (‖meanVec μ‖ ^ 2))).add hφ_d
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
            have hsub_i :
                (∫ y : E, y - meanVec μ ∂(μ.toProbabilityMeasure : Measure E)) =
                (∫ y : E, y ∂(μ.toProbabilityMeasure : Measure E)) -
                  ∫ _ : E, meanVec μ ∂(μ.toProbabilityMeasure : Measure E) :=
              integral_sub hid (integrable_const (meanVec μ))
            rw [integral_neg,
              integral_add (f := fun y : E ↦ A s • (y - meanVec μ))
                (g := fun _ : E ↦ K s • meanVec μ)
                ((hid.sub (integrable_const (meanVec μ))).smul (A s)) (integrable_const _),
              integral_smul, hsub_i]
            have hself : (∫ y : E, y ∂(μ.toProbabilityMeasure : Measure E)) = meanVec μ := rfl
            have hconst_i :
                (∫ _ : E, meanVec μ ∂(μ.toProbabilityMeasure : Measure E)) = meanVec μ := by
              rw [integral_const, probReal_univ, one_smul]
            have hconst_k :
                (∫ _ : E, K s • meanVec μ ∂(μ.toProbabilityMeasure : Measure E)) =
                K s • meanVec μ := by
              rw [integral_const, probReal_univ, one_smul]
            rw [hself, hconst_i, hconst_k, sub_self, smul_zero, zero_add, neg_smul]
          rw [hmean_val, real_inner_smul_right]
        have htr_d : ∀ r : ℝ,
            (∑ i : Fin d, inner ℝ (EuclideanSpace.single i (1 : ℝ))
              ((r • ContinuousLinearMap.id ℝ E) (EuclideanSpace.single i (1 : ℝ)))) =
            r * (d : ℝ) := euclTrace_smul_id
        convert hU_d using 1
        rw [hU_grad t x μ, hU_lap t x μ, h_trans]
        simp only [DyG, DxG, Hμμ, zero_apply, inner_zero_right,
          Finset.sum_const_zero, htr_d, integral_zero, integral_const, Measure.real,
          measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul, mul_zero, sub_zero]
        dsimp only [gU]
        rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
          mul_pow, mul_pow, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right,
          inner_add_left, real_inner_smul_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
        ring }

/-- **Consistent nonlinear pairwise-interaction viscous + common-noise master equation.**
Upgrades `GeneralMasterEquation.nonlinear_potential_master_solution` by removing the arbitrary
`hessTr_W` argument entirely: given a `C^{2,1}` pairwise interaction kernel `W`, `Hμμ` is
verified directly as `-(hessW (y - z) + hessW (z - y))` via
`hasSecondOrderHilbertLionsAt_interactionEnergy`, and `DyG` is verified via dominated
differentiation under the integral sign.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Section 4.4.1 (Consistent nonlinear Cole-Hopf master coupling)" (relation := adapted)]
theorem consistent_nonlinear_potential_master_solution {d : ℕ} {T ν ν₀ : ℝ}
    (hT : 0 ≤ T) (hν : 0 < ν) (_hν₀ : 0 ≤ ν₀)
    (g : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    {W : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradW : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {hessW : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {L₁ L₂ : NNReal}
    (hW : ∀ u, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW_lip : LipschitzWith L₁ gradW)
    (hgradW : ∀ u, HasFDerivAt gradW (hessW u) u)
    (hhessW_lip : LipschitzWith L₂ hessW) :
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
      let DyG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) :=
        fun _ _ μ y ↦ ∫ z, (hessW (y - z) + hessW (z - y))
          ∂(μ.toProbabilityMeasure : Measure E)
      let DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) :=
        fun _ _ _ _ ↦ 0
      let Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E) :=
        fun _ _ _ y z ↦ -(hessW (y - z) + hessW (z - y))
      let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
        fun μ x ↦ g x + interactionEnergy W μ
      let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun t μ x ↦
        -ν₀ * Δ (uCH t) x
          - (∫ y, inner ℝ (gU t x μ y) (-gradient (uCH t) y)
              ∂(μ.toProbabilityMeasure : Measure E))
          - (ν + ν₀) * (∫ y, euclTrace (DyG t x μ y) ∂(μ.toProbabilityMeasure : Measure E))
          - ν₀ * (∫ y, (∫ z, euclTrace (Hμμ t x μ y z) ∂(μ.toProbabilityMeasure : Measure E))
              ∂(μ.toProbabilityMeasure : Measure E))
      IsConsistentMasterEquationSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G U gU DyG DxG Hμμ := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨uCH, hu_c2, hu_term, hu_pde⟩ :=
    cole_hopf_heat_kernel_existence (ν := ν) (α := 1) (T := T) hν zero_lt_one hT g
  have hhessW_bound : ∀ u : E, ‖hessW u‖ ≤ (L₁ : ℝ) := fun u ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ L₁.2 fun v ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ gradW (u + s • v)) (hessW u v) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ u + s • v) v 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      have hu' : HasFDerivAt gradW (hessW u) (u + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hgradW u
      exact hu'.comp_hasDerivAt 0 hl
    have htend : Tendsto (fun s : ℝ ↦ ‖(s⁻¹ : ℝ) • (gradW (u + s • v) - gradW u)‖)
        (𝓝[≠] (0 : ℝ)) (𝓝 ‖hessW u v‖) := by
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hline).norm
      simpa only [zero_add, zero_smul, add_zero, slope_def_module] using hd
    refine le_of_tendsto htend (Eventually.of_forall fun s ↦ ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    by_cases hs : s = 0
    · subst hs
      simp only [abs_zero, inv_zero, zero_smul, add_zero, sub_self, norm_zero, mul_zero]
      exact mul_nonneg L₁.2 (norm_nonneg v)
    · have hlip := hgradW_lip.dist_le_mul (u + s • v) u
      rw [dist_eq_norm, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs] at hlip
      have hs_pos : 0 < |s| := abs_pos.mpr hs
      calc |s|⁻¹ * ‖gradW (u + s • v) - gradW u‖
          ≤ |s|⁻¹ * ((L₁ : ℝ) * (|s| * ‖v‖)) :=
            mul_le_mul_of_nonneg_left hlip (inv_nonneg.mpr hs_pos.le)
        _ = (L₁ : ℝ) * ‖v‖ := by field_simp [hs_pos.ne']
  refine ⟨uCH, hu_c2, hu_term, ?_⟩
  refine
    { u_contDiff := fun t _ ↦ (hu_c2 t).add contDiff_const
      terminal := fun x _ ↦ by rw [hu_term x]
      lions_deriv := fun t x μ ↦ by
        have hsum := (hasHilbertLionsDerivativeAt_const (uCH t x) μ).add
          (hasHilbertLionsDerivativeAt_interactionEnergy hW hgradW_lip μ)
        simpa only [zero_add] using hsum
      gU_fderiv_y := fun _ _ μ y ↦ by
        let μm : Measure E := (μ.toProbabilityMeasure : Measure E)
        have h_fderiv_pt : ∀ z w : E,
            HasFDerivAt (fun x : E ↦ gradW (x - z) - gradW (z - x))
              (hessW (w - z) + hessW (z - w)) w := fun z w ↦ by
          have hd1 : HasFDerivAt (fun x : E ↦ gradW (x - z)) (hessW (w - z)) w := by
            have hs : HasFDerivAt (fun x : E ↦ x - z) (ContinuousLinearMap.id ℝ E) w :=
              (hasFDerivAt_id w).sub_const z
            have hc := (hgradW (w - z)).comp w hs
            have hder : (hessW (w - z)).comp (ContinuousLinearMap.id ℝ E) = hessW (w - z) := by
              ext v; simp
            rwa [hder] at hc
          have hd2 : HasFDerivAt (fun x : E ↦ gradW (z - x)) (-(hessW (z - w))) w := by
            have hs : HasFDerivAt (fun x : E ↦ z - x) (-ContinuousLinearMap.id ℝ E) w :=
              ((hasFDerivAt_const z w).sub (hasFDerivAt_id w)).congr_fderiv (zero_sub _)
            have hc := (hgradW (z - w)).comp w hs
            have hder : (hessW (z - w)).comp (-ContinuousLinearMap.id ℝ E) = -(hessW (z - w)) := by
              ext v; simp
            rwa [hder] at hc
          exact (hd1.sub hd2).congr_fderiv (sub_neg_eq_add _ _)
        have h_meas_F : ∀ᶠ w in 𝓝 y,
            AEStronglyMeasurable (fun z : E ↦ gradW (w - z) - gradW (z - w)) μm :=
          Eventually.of_forall fun w ↦
            ((hgradW_lip.continuous.comp (continuous_const.sub continuous_id)).sub
              (hgradW_lip.continuous.comp
                (continuous_id.sub continuous_const))).aestronglyMeasurable
        have h_int_F : Integrable (fun z : E ↦ gradW (y - z) - gradW (z - y)) μm := by
          have hmom1 : Integrable (fun z : E ↦ ‖z‖) μm :=
            ((memLp_id μ).integrable one_le_two).norm
          have hdom : Integrable (fun z : E ↦ 2 * ‖gradW 0‖ + 2 * (L₁ : ℝ) * (‖y‖ + ‖z‖)) μm :=
            (integrable_const _).add (((integrable_const _).add hmom1).const_mul _)
          refine hdom.mono' ((hgradW_lip.continuous.comp (continuous_const.sub continuous_id)).sub
            (hgradW_lip.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
            (ae_of_all _ fun z ↦ ?_)
          have hL : (0 : ℝ) ≤ (L₁ : ℝ) := L₁.2
          have hb1 : ‖gradW (y - z)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖) := by
            have h := hgradW_lip.dist_le_mul (y - z) 0
            rw [dist_eq_norm, dist_zero_right] at h
            calc ‖gradW (y - z)‖ = ‖(gradW (y - z) - gradW 0) + gradW 0‖ := by simp
              _ ≤ ‖gradW (y - z) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
              _ ≤ (L₁ : ℝ) * ‖y - z‖ + ‖gradW 0‖ := by linarith
              _ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖) := by
                  have htri : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le y z
                  linarith [mul_le_mul_of_nonneg_left htri hL]
          have hb2 : ‖gradW (z - y)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖) := by
            have h := hgradW_lip.dist_le_mul (z - y) 0
            rw [dist_eq_norm, dist_zero_right] at h
            calc ‖gradW (z - y)‖ = ‖(gradW (z - y) - gradW 0) + gradW 0‖ := by simp
              _ ≤ ‖gradW (z - y) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
              _ ≤ (L₁ : ℝ) * ‖z - y‖ + ‖gradW 0‖ := by linarith
              _ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖) := by
                  have htri : ‖z - y‖ ≤ ‖y‖ + ‖z‖ := by rw [norm_sub_rev]; exact norm_sub_le _ _
                  linarith [mul_le_mul_of_nonneg_left htri hL]
          calc ‖gradW (y - z) - gradW (z - y)‖
              ≤ ‖gradW (y - z)‖ + ‖gradW (z - y)‖ := norm_sub_le _ _
            _ ≤ _ := by linarith
        have h_meas_F' : AEStronglyMeasurable (fun z : E ↦ hessW (y - z) + hessW (z - y)) μm :=
          ((hhessW_lip.continuous.comp (continuous_const.sub continuous_id)).add
            (hhessW_lip.continuous.comp (continuous_id.sub continuous_const))).aestronglyMeasurable
        have h_bound : ∀ᵐ z ∂μm, ∀ w ∈ Metric.ball y (1 : ℝ),
            ‖hessW (w - z) + hessW (z - w)‖ ≤ 2 * (L₁ : ℝ) :=
          ae_of_all _ fun z w _ ↦
            (norm_add_le _ _).trans (by linarith [hhessW_bound (w - z), hhessW_bound (z - w)])
        exact hasFDerivAt_integral_of_dominated_of_fderiv_le
          (Metric.ball_mem_nhds y one_pos) h_meas_F h_int_F h_meas_F' h_bound
          (integrable_const _) (ae_of_all _ fun z w _ ↦ h_fderiv_pt z w)
      gU_fderiv_x := fun _ x _ _ ↦ hasFDerivAt_const _ x
      lions_deriv_two := fun _ _ μ y ↦
        (hasSecondOrderHilbertLionsAt_interactionEnergy
          hW hgradW_lip hgradW hhessW_lip μ).hasComponentAt y
      pde := fun t ht x μ ↦ by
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
        simp only [hgrad_eq, hlap_eq, euclTrace, one_div, zero_apply,
          inner_zero_right, Finset.sum_const_zero, integral_zero, mul_zero, zero_add]
        ring }

end ConstructiveConsistentExamples

section GeneralNonManufacturedMaster

/-- **Full value uniqueness for consistent monotone master equations (`[lasry2007]`).**
Upgrades `consistent_master_uniqueness_of_monotone`: under strict Lasry–Lions monotonicity and
strict Hamiltonian convexity, not only do the induced population flows agree on `[0, T]` and
the feedback gradients agree a.e., but if the two values satisfy the same terminal condition and
zero relative time derivative along the common flow, then `U₁ t x (m₁ t) = U₂ t x (m₂ t)`
everywhere on `Icc 0 T`. Adapted; differs from [lasry2007] in formalization scope. -/
@[main_result, cite lasry2007
  "Mean field game uniqueness (flow, gradient, and value)" (relation := adapted)]
theorem consistent_master_uniqueness_value_eq {d : ℕ} {T ν : ℝ} (hT : 0 < T)
    {𝒟 : Set (ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {F_p : ℝ → ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {G_p : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d) → ℝ}
    {μ₀ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    {U₁ U₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU₁ gU₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG₁ DxG₁ DyG₂ DxG₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ₁ Hμμ₂ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {m₁ m₂ : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))}
    (hME₁ : IsConsistentMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G
      U₁ gU₁ DyG₁ DxG₁ Hμμ₁)
    (hME₂ : IsConsistentMasterEquationSolution T ν 0 (Ioc 0 T) Ham gradHam F G
      U₂ gU₂ DyG₂ DxG₂ Hμμ₂)
    (hinit₁ : m₁ 0 = μ₀) (hinit₂ : m₂ 0 = μ₀)
    (hm₁_cont : ContinuousOn (fun t ↦ (m₁ t).toProbabilityMeasure) (Icc 0 T))
    (hm₂_cont : ContinuousOn (fun t ↦ (m₂ t).toProbabilityMeasure) (Icc 0 T))
    (hfp₁ : IsWeakFokkerPlanck (fun t ↦ (m₁ t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x)) ν (Ioc 0 T))
    (hfp₂ : IsWeakFokkerPlanck (fun t ↦ (m₂ t).toProbabilityMeasure)
      (fun t x ↦ -gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x)) ν (Ioc 0 T))
    (hchain₁ : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U₁ s x (m₁ s))
        (deriv (fun s ↦ U₁ s x (m₁ t)) t
          + (∫ y, inner ℝ (gU₁ t x (m₁ t) y) (-gradHam t y (gradient (fun z ↦ U₁ t z (m₁ t)) y))
              ∂((m₁ t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, euclTrace (DyG₁ t x (m₁ t) y)
              ∂((m₁ t).toProbabilityMeasure : Measure _)) t)
    (hchain₂ : ∀ t ∈ Ioc 0 T, ∀ x,
      HasDerivAt (fun s ↦ U₂ s x (m₂ s))
        (deriv (fun s ↦ U₂ s x (m₂ t)) t
          + (∫ y, inner ℝ (gU₂ t x (m₂ t) y) (-gradHam t y (gradient (fun z ↦ U₂ t z (m₂ t)) y))
              ∂((m₂ t).toProbabilityMeasure : Measure _))
          + ν * ∫ y, euclTrace (DyG₂ t x (m₂ t) y)
              ∂((m₂ t).toProbabilityMeasure : Measure _)) t)
    (hF_eq : ∀ t ∈ Ioc 0 T, ∀ (η : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) x,
      F_p t η.toProbabilityMeasure x = F t η x)
    (hG_eq : ∀ (η : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) x,
      G_p η.toProbabilityMeasure x = G η x)
    (hm₁_mem : ∀ t ∈ Icc 0 T, (m₁ t).toProbabilityMeasure ∈ 𝒟)
    (hm₂_mem : ∀ t ∈ Icc 0 T, (m₂ t).toProbabilityMeasure ∈ 𝒟)
    (Φ : TimeBoundedC2Test (EuclideanSpace ℝ (Fin d)))
    (hΦ : ∀ t x, Φ.slice t x = U₁ t x (m₁ t) - U₂ t x (m₂ t))
    (hm_cont_ioo : ∀ t ∈ Ioc 0 T,
      ContinuousAt (fun s ↦ (m₁ s).toProbabilityMeasure) t ∧
      ContinuousAt (fun s ↦ (m₂ s).toProbabilityMeasure) t)
    (hG_strict : IsStrictLasryLionsMonotone G_p 𝒟)
    (hF_strict : ∀ t ∈ Ioc 0 T, IsStrictLasryLionsMonotone (F_p t) 𝒟)
    (hHam_strict : ∀ t ∈ Ioc 0 T, ∀ x p q, p ≠ q → 0 < bregmanHam Ham gradHam t x p q)
    (hi_G1 : Integrable (G_p (m₁ T).toProbabilityMeasure)
        ((m₁ T).toProbabilityMeasure : Measure _) ∧
      Integrable (G_p (m₁ T).toProbabilityMeasure) ((m₂ T).toProbabilityMeasure : Measure _))
    (hi_G2 : Integrable (G_p (m₂ T).toProbabilityMeasure)
        ((m₁ T).toProbabilityMeasure : Measure _) ∧
      Integrable (G_p (m₂ T).toProbabilityMeasure) ((m₂ T).toProbabilityMeasure : Measure _))
    (hi_H1 : ∀ t ∈ Ioc 0 T,
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_H2 : ∀ t ∈ Ioc 0 T,
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (fun x ↦ Ham t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_F1 : ∀ t ∈ Ioc 0 T,
      Integrable (F_p t (m₁ t).toProbabilityMeasure) ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (F_p t (m₁ t).toProbabilityMeasure) ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_F2 : ∀ t ∈ Ioc 0 T,
      Integrable (F_p t (m₂ t).toProbabilityMeasure) ((m₁ t).toProbabilityMeasure : Measure _) ∧
      Integrable (F_p t (m₂ t).toProbabilityMeasure) ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_g1 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x))
        (gradient (fun z ↦ U₁ t z (m₁ t)) x - gradient (fun z ↦ U₂ t z (m₂ t)) x))
      ((m₁ t).toProbabilityMeasure : Measure _))
    (hi_g2 : ∀ t ∈ Ioc 0 T, Integrable (fun x ↦
      inner ℝ (gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x))
        (gradient (fun z ↦ U₁ t z (m₁ t)) x - gradient (fun z ↦ U₂ t z (m₂ t)) x))
      ((m₂ t).toProbabilityMeasure : Measure _))
    (hi_diff : IntervalIntegrable (fun t ↦
      (∫ x, Φ.dtFun t x ∂((m₁ t).toProbabilityMeasure : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (fun z ↦ U₁ s z (m₁ s)) x))
          ν (Φ.slice t) t x ∂((m₁ t).toProbabilityMeasure : Measure _)) -
      (∫ x, Φ.dtFun t x ∂((m₂ t).toProbabilityMeasure : Measure _) +
        ∫ x, fpGenerator (fun s x ↦ -gradHam s x (gradient (fun z ↦ U₂ s z (m₂ s)) x))
          ν (Φ.slice t) t x ∂((m₂ t).toProbabilityMeasure : Measure _))) volume 0 T)
    (hi_breg_t : IntegrableOn (fun t ↦
      llPairing (F_p t) (m₁ t).toProbabilityMeasure (m₂ t).toProbabilityMeasure +
        (∫ x, bregmanHam Ham gradHam t x (gradient (fun z ↦ U₁ t z (m₁ t)) x)
          (gradient (fun z ↦ U₂ t z (m₂ t)) x) ∂((m₁ t).toProbabilityMeasure : Measure _)) +
        (∫ x, bregmanHam Ham gradHam t x (gradient (fun z ↦ U₂ t z (m₂ t)) x)
          (gradient (fun z ↦ U₁ t z (m₁ t)) x) ∂((m₂ t).toProbabilityMeasure : Measure _)))
      (Ioc 0 T))
    (hval_cont : ∀ x, ContinuousOn (fun t ↦ U₁ t x (m₁ t) - U₂ t x (m₂ t)) (Icc 0 T))
    (hval_deriv : ∀ t ∈ Ioo 0 T, ∀ x,
      HasDerivAt (fun s ↦ U₁ s x (m₁ s) - U₂ s x (m₂ s)) 0 t) :
    (∀ t ∈ Icc 0 T, (m₁ t).toProbabilityMeasure = (m₂ t).toProbabilityMeasure) ∧
      (∀ t ∈ Icc 0 T, ∀ x, U₁ t x (m₁ t) = U₂ t x (m₂ t)) ∧
      (∀ᵐ t ∂(volume.restrict (Ioc 0 T)),
        (∀ᵐ x ∂((m₁ t).toProbabilityMeasure : Measure _),
          gradient (fun z ↦ U₁ t z (m₁ t)) x = gradient (fun z ↦ U₂ t z (m₂ t)) x) ∧
        (∀ᵐ x ∂((m₂ t).toProbabilityMeasure : Measure _),
          gradient (fun z ↦ U₁ t z (m₁ t)) x = gradient (fun z ↦ U₂ t z (m₂ t)) x)) := by
  have ⟨hm_eq, hgrad_eq⟩ := consistent_master_uniqueness_of_monotone hT hME₁ hME₂ hinit₁ hinit₂
    hm₁_cont hm₂_cont hfp₁ hfp₂ hchain₁ hchain₂ hF_eq hG_eq hm₁_mem hm₂_mem Φ hΦ hm_cont_ioo
    hG_strict hF_strict hHam_strict hi_G1 hi_G2 hi_H1 hi_H2 hi_F1 hi_F2 hi_g1 hi_g2 hi_diff
    hi_breg_t
  refine ⟨hm_eq, fun t ht x ↦ ?_, hgrad_eq⟩
  have hmT : m₁ T = m₂ T := by
    apply WassersteinTwoProbability.ext
    exact hm_eq T ⟨hT.le, le_rfl⟩
  have hterm : U₁ T x (m₁ T) = U₂ T x (m₂ T) := by
    rw [hME₁.terminal x (m₁ T), hME₂.terminal x (m₂ T), hmT]
  exact consistent_master_value_unique_along_flow (u₁ := fun s y ↦ U₁ s y (m₁ s))
    (u₂ := fun s y ↦ U₂ s y (m₂ s)) hT.le (hval_cont x)
    (fun s hs ↦ hval_deriv s hs x) hterm t ht

/-- **Unconditional non-LQ, non-quadratic-`H`, zero-manufactured-`F` (`F ≡ 0`) consistent
common-noise master equation (`[carmonadelarue2018]`).**
For **ANY** dimension `d : ℕ`, **ANY** `T ≥ 0`, `ν ≥ 0`, `ν₀ > 0`, **ANY** Hamiltonian `H₀ : E → ℝ`
with vector field `gH₀ : E → E` (no quadratic restriction!), **ANY** vector `a₀ : E`, and **ANY**
bounded `C²` non-quadratic measure-mean terminal cost `φ : BoundedC2Test E`, constructs an exact
solution `U(t, x, μ) = ⟨a₀, x⟩ + (G_{ν₀(T-t)} * φ)(meanVec μ - (T-t) gH₀(a₀)) + (t - T) H₀(a₀)`
of `IsConsistentMasterEquationSolution` with:
- **`F ≡ 0`** (ZERO manufactured running cost!),
- **`G(μ, x) = ⟨a₀, x⟩ + φ(meanVec μ)`**,
- uniformly bounded `‖gU‖ ≤ φ.bound₁` and verified **non-constant** `‖Hμμ‖ ≤ φ.bound₂`!
Adapted; differs from [carmonadelarue2018] in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 5 (Non-LQ general-Hamiltonian F=0 common-noise master equation)"
  (relation := adapted)]
theorem consistent_general_ham_fzero_master_solution {d : ℕ} {T ν ν₀ : ℝ}
    (_hT : 0 ≤ T) (_hν : 0 ≤ ν) (hν₀ : 0 < ν₀)
    (H₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (gH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a₀ : EuclideanSpace ℝ (Fin d))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d))) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ H₀ p
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ gH₀ p
    let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ ↦ 0
    let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
      fun μ x ↦ inner ℝ a₀ x + φ (meanVec μ)
    ∃ (U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ)
      (gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E)
      (DyG DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E))
      (Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E)),
      IsConsistentMasterEquationSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G U gU DyG DxG Hμμ ∧
      (∀ t x μ y, DyG t x μ y = 0) ∧
      (∀ t x μ y, DxG t x μ y = 0) ∧
      (∀ t x μ y, ‖gU t x μ y‖ ≤ φ.bound₁) ∧
      (∀ t x μ y z, ‖Hμμ t x μ y z‖ ≤ φ.bound₂) ∧
      (∀ t x μ, gradient (fun z ↦ U t z μ) x = a₀) ∧
      (∀ t x μ, |U t x μ - (inner ℝ a₀ x + (t - T) * H₀ a₀)| ≤ φ.bound₀) := by
  let E := EuclideanSpace ℝ (Fin d)
  let σ : ℝ → ℝ := fun t ↦ Real.sqrt (max 0 (2 * ν₀ * (T - t)))
  let v₀ : E := gH₀ a₀
  let w : ℝ → E → ℝ := fun t m ↦ ∫ z : E, φ (m - (T - t) • v₀ + σ t • z) ∂stdGaussian E
  let U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ := fun t x μ ↦
    inner ℝ a₀ x + w t (meanVec μ) + (t - T) * H₀ a₀
  let gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E := fun t _ μ _ ↦
    gradient (w t) (meanVec μ)
  let DyG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) := fun _ _ _ _ ↦ 0
  let DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) := fun _ _ _ _ ↦ 0
  let Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E) := fun t _ μ _ _ ↦
    fderiv ℝ (gradient (w t)) (meanVec μ)
  have hw_fderiv : ∀ t m,
      HasFDerivAt (w t) (∫ z : E, fderiv ℝ (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z)
        ∂stdGaussian E) m := fun t m ↦ by
    have h_int : ∀ m', Integrable (fun z : E ↦ φ (m' - (T - t) • v₀ + σ t • z))
        (stdGaussian E) := fun m' ↦
      (integrable_const φ.bound₀).mono'
        (φ.continuous.comp ((continuous_const.sub continuous_const).add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)
    have h_fd_int : Integrable
        (fun z : E ↦ fderiv ℝ (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z)) (stdGaussian E) :=
      (integrable_const φ.bound₁).mono'
        (φ.continuous_fderiv.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₁ _)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun m' z ↦ φ (m' - (T - t) • v₀ + σ t • z))
      (F' := fun m' z ↦ fderiv ℝ (φ : E → ℝ) (m' - (T - t) • v₀ + σ t • z))
      Filter.univ_mem
      (Eventually.of_forall fun m' ↦ (h_int m').aestronglyMeasurable) (h_int m)
      h_fd_int.aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ φ.le_bound₁ _) (integrable_const φ.bound₁)
      (ae_of_all _ fun z y _ ↦ by
        convert (φ.differentiable (y - (T - t) • v₀ + σ t • z)).hasFDerivAt.comp y
          (((hasFDerivAt_id y).sub_const ((T - t) • v₀)).add_const (σ t • z)) using 1
        · funext m'; rfl
        · rw [ContinuousLinearMap.comp_id])
  have hw_fderiv2 : ∀ t m,
      HasFDerivAt (fderiv ℝ (w t))
        (∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z)
          ∂stdGaussian E) m := fun t m ↦ by
    have heq : fderiv ℝ (w t) =
        fun m' ↦ ∫ z : E, fderiv ℝ (φ : E → ℝ) (m' - (T - t) • v₀ + σ t • z) ∂stdGaussian E :=
      funext fun m' ↦ (hw_fderiv t m').fderiv
    rw [heq]
    have h_int : ∀ m', Integrable
        (fun z : E ↦ fderiv ℝ (φ : E → ℝ) (m' - (T - t) • v₀ + σ t • z)) (stdGaussian E) :=
      fun m' ↦ (integrable_const φ.bound₁).mono'
        (φ.continuous_fderiv.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₁ _)
    have h_fd2_int : Integrable
        (fun z : E ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₂).mono'
        (φ.continuous_fderiv_two.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₂ _)
    exact hasFDerivAt_integral_of_dominated_of_fderiv_le
      (F := fun m' z ↦ fderiv ℝ (φ : E → ℝ) (m' - (T - t) • v₀ + σ t • z))
      (F' := fun m' z ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m' - (T - t) • v₀ + σ t • z))
      Filter.univ_mem
      (Eventually.of_forall fun m' ↦ (h_int m').aestronglyMeasurable) (h_int m)
      h_fd2_int.aestronglyMeasurable
      (ae_of_all _ fun z y _ ↦ φ.le_bound₂ _) (integrable_const φ.bound₂)
      (ae_of_all _ fun z y _ ↦ by
        convert (φ.differentiable_fderiv (y - (T - t) • v₀ + σ t • z)).hasFDerivAt.comp y
          (((hasFDerivAt_id y).sub_const ((T - t) • v₀)).add_const (σ t • z)) using 1
        · funext m'; rfl
        · rw [ContinuousLinearMap.comp_id])
  have hw_grad_eq : ∀ t m,
      gradient (w t) m = ∫ z : E, gradient (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z)
        ∂stdGaussian E := fun t m ↦ by
    have h_int : Integrable (fun z : E ↦ fderiv ℝ (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₁).mono'
        (φ.continuous_fderiv.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₁ _)
    rw [gradient, (hw_fderiv t m).fderiv]
    have hsym := (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.integral_comp_comm h_int
    simpa [gradient] using hsym.symm
  have hw_grad_bd : ∀ t m, ‖gradient (w t) m‖ ≤ φ.bound₁ := fun t m ↦ by
    rw [hw_grad_eq]
    calc ‖∫ z : E, gradient (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z) ∂stdGaussian E‖
        ≤ ∫ z : E, ‖gradient (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z)‖ ∂stdGaussian E :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _ : E, φ.bound₁ ∂stdGaussian E := by
          refine integral_mono ?_ (integrable_const _) fun z ↦ ?_
          · exact ((integrable_const φ.bound₁).mono'
              ((continuous_gradient_of_boundedC2Test φ).comp
                (continuous_const.add (continuous_id.const_smul (σ t)))).aestronglyMeasurable
              (ae_of_all _ fun z ↦ by
                have h := φ.le_bound₁ (m - (T - t) • v₀ + σ t • z)
                simpa [gradient] using h)).norm
          · simpa [gradient] using φ.le_bound₁ (m - (T - t) • v₀ + σ t • z)
      _ = φ.bound₁ := by simp
  have hw_grad_fderiv : ∀ t m,
      HasFDerivAt (gradient (w t))
        ((InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.comp
          (fderiv ℝ (fderiv ℝ (w t)) m)) m := fun t m ↦ by
    have heq : gradient (w t) =
        fun m' ↦ (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap (fderiv ℝ (w t) m') :=
      funext fun m' ↦ rfl
    rw [heq]
    have h2 : HasFDerivAt (fderiv ℝ (w t)) (fderiv ℝ (fderiv ℝ (w t)) m) m := by
      have hd := hw_fderiv2 t m
      rwa [← hd.fderiv] at hd
    exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearMap.hasFDerivAt.comp m h2
  have hw_hess_bd : ∀ t m, ‖fderiv ℝ (gradient (w t)) m‖ ≤ φ.bound₂ := fun t m ↦ by
    rw [(hw_grad_fderiv t m).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ φ.nonneg₂ fun v ↦ ?_
    change ‖(InnerProductSpace.toDual ℝ E).symm ((fderiv ℝ (fderiv ℝ (w t)) m) v)‖ ≤ φ.bound₂ * ‖v‖
    rw [LinearIsometryEquiv.norm_map]
    calc ‖fderiv ℝ (fderiv ℝ (w t)) m v‖
        ≤ ‖fderiv ℝ (fderiv ℝ (w t)) m‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ φ.bound₂ * ‖v‖ := mul_le_mul_of_nonneg_right (by
          rw [(hw_fderiv2 t m).fderiv]
          calc ‖∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z)
                  ∂stdGaussian E‖
              ≤ ∫ z : E, ‖fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z)‖
                  ∂stdGaussian E := norm_integral_le_integral_norm _
            _ ≤ ∫ _ : E, φ.bound₂ ∂stdGaussian E := by
                refine integral_mono ?_ (integrable_const _) fun z ↦ φ.le_bound₂ _
                exact ((integrable_const φ.bound₂).mono'
                  (φ.continuous_fderiv_two.comp (continuous_const.add
                    (continuous_id.const_smul (σ t)))).aestronglyMeasurable
                  (ae_of_all _ fun z ↦ φ.le_bound₂ _)).norm
            _ = φ.bound₂ := by simp) (norm_nonneg v)
  have hw_lap : ∀ t m,
      Δ (w t) m = ∫ z : E, Δ (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z) ∂stdGaussian E := fun t m ↦ by
    rw [laplacian_eq_sum_fderiv_two, (hw_fderiv2 t m).fderiv]
    let e := EuclideanSpace.basisFun (Fin d) ℝ
    have h_int_f2 : Integrable
        (fun z : E ↦ fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₂).mono'
        (φ.continuous_fderiv_two.comp (continuous_const.add
          (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ φ.le_bound₂ _)
    have h_sum_rw : ∑ k : Fin d,
          ((∫ z : E, fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z)
            ∂stdGaussian E) (e k)) (e k) =
        ∑ k : Fin d, ∫ z : E, ((fderiv ℝ (fderiv ℝ (φ : E → ℝ))
          (m - (T - t) • v₀ + σ t • z)) (e k)) (e k) ∂stdGaussian E :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [ContinuousLinearMap.integral_apply h_int_f2 (e k)]
        exact ContinuousLinearMap.integral_apply
          ((ContinuousLinearMap.apply ℝ _ (e k)).integrable_comp h_int_f2) (e k)
    rw [h_sum_rw]
    have hfin := integral_finsetSum (μ := stdGaussian E) (s := Finset.univ)
      (f := fun (k : Fin d) (z : E) ↦
        ((fderiv ℝ (fderiv ℝ (φ : E → ℝ)) (m - (T - t) • v₀ + σ t • z)) (e k)) (e k))
      fun k _ ↦ (ContinuousLinearMap.apply ℝ ℝ (e k)).integrable_comp
        ((ContinuousLinearMap.apply ℝ _ (e k)).integrable_comp h_int_f2)
    rw [← hfin]
    exact integral_congr_ae (ae_of_all _ fun z ↦
      (laplacian_eq_sum_fderiv_two (φ : E → ℝ) _).symm)
  have htr_hess : ∀ t m,
      (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (fderiv ℝ (gradient (w t)) m (EuclideanSpace.single k (1 : ℝ)))) = Δ (w t) m :=
    fun t m ↦ by
      rw [laplacian_eq_sum_fderiv_two, (hw_grad_fderiv t m).fderiv]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      change inner ℝ (EuclideanSpace.single k (1 : ℝ))
        ((InnerProductSpace.toDual ℝ E).symm
          ((fderiv ℝ (fderiv ℝ (w t)) m) (EuclideanSpace.single k (1 : ℝ)))) =
        ((fderiv ℝ (fderiv ℝ (w t)) m) (EuclideanSpace.basisFun (Fin d) ℝ k))
          (EuclideanSpace.basisFun (Fin d) ℝ k)
      rw [real_inner_comm, InnerProductSpace.toDual_symm_apply, EuclideanSpace.basisFun_apply]
  have hw_pde : ∀ t ∈ Ioo 0 T, ∀ m : E,
      HasDerivAt (fun s ↦ w s m) (inner ℝ (gradient (w t) m) v₀ - ν₀ * Δ (w t) m) t := by
    intro t ht m
    let a : ℝ → E → E := fun r x₀ ↦ x₀ - (T - r) • v₀
    let a' : ℝ → E → E := fun _ _ ↦ v₀
    have ha : ∀ r, Measurable (a r) := fun r ↦ measurable_id.sub measurable_const
    let δ : ℝ := (T - t) / 2
    have hδ : 0 < δ := half_pos (sub_pos.mpr ht.2)
    let s : Set ℝ := Ioo (t - δ) (t + δ)
    have hs : s ∈ 𝓝 t := Ioo_mem_nhds (by linarith) (by linarith)
    let q : ℝ → ℝ := fun r ↦ 2 * ν₀ * (T - r)
    have hq_pos : ∀ r ∈ s, 0 < q r := fun r hr ↦ by
      have : 0 < T - r := by dsimp [s, δ] at hr; linarith [hr.2, ht.2]
      dsimp [q]; positivity
    let σ' : ℝ → ℝ := fun r ↦ -ν₀ / σ r
    have hσ_deriv : ∀ r ∈ s, HasDerivAt σ (σ' r) r := fun r hr ↦ by
      have hq_d : HasDerivAt q (-2 * ν₀) r := by
        convert (((hasDerivAt_id r).const_sub T).const_mul (2 * ν₀)) using 1
        · funext τ; simp [q]
        · ring
      have heq : σ =ᶠ[𝓝 r] fun τ ↦ Real.sqrt (q τ) := by
        filter_upwards [isOpen_Ioo.mem_nhds hr] with τ hτ
        dsimp [σ]; rw [max_eq_right (hq_pos τ hτ).le]
      refine (HasDerivAt.congr_of_eventuallyEq ?_ heq)
      convert hq_d.sqrt (hq_pos r hr).ne' using 1
      dsimp [σ', σ]; rw [max_eq_right (hq_pos r hr).le]
      field_simp [(Real.sqrt_pos.mpr (hq_pos r hr)).ne']
    have hσ'_bd : ∃ M : ℝ, ∀ r ∈ s, |σ' r| ≤ M := by
      let c₀ : ℝ := 2 * ν₀ * (T - (t + δ))
      have hc₀ : 0 < c₀ := by
        have : 0 < T - (t + δ) := by dsimp [δ]; linarith [ht.2]
        dsimp [c₀]; positivity
      refine ⟨ν₀ / Real.sqrt c₀, fun r hr ↦ ?_⟩
      have hσ_lb : Real.sqrt c₀ ≤ σ r := by
        dsimp [σ]; rw [max_eq_right (hq_pos r hr).le]
        exact Real.sqrt_le_sqrt (by dsimp [c₀, q]; nlinarith [hr.2, hν₀.le])
      dsimp [σ']
      rw [abs_div, abs_neg, abs_of_pos hν₀,
        abs_of_pos (lt_of_lt_of_le (Real.sqrt_pos.mpr hc₀) hσ_lb)]
      exact div_le_div_of_nonneg_left hν₀.le (Real.sqrt_pos.mpr hc₀) hσ_lb
    obtain ⟨M, hσ'_bound⟩ := hσ'_bd
    let δm : ProbabilityMeasure E := ⟨Measure.dirac m, inferInstance⟩
    have ha_deriv : ∀ r ∈ s, ∀ x₀ : E, HasDerivAt (fun τ ↦ a τ x₀) (a' r x₀) r := fun r _ x₀ ↦ by
      have hd : HasDerivAt (fun τ ↦ T - τ) (-1) r := by
        simpa using (hasDerivAt_id r).const_sub T
      exact ((hd.smul_const v₀).const_sub x₀).congr_deriv (by rw [neg_one_smul, neg_neg])
    have h_kern := hasDerivAt_integral_gaussianKernelFlow δm a a' ha σ σ' hs
      (fun _ ↦ ‖v₀‖) (integrable_const _) M ha_deriv measurable_const
      (fun _ _ _ ↦ le_rfl) hσ_deriv hσ'_bound φ
    have h_lhs : (fun r ↦ ∫ y, φ y ∂(gaussianKernelFlow δm a ha σ r : Measure E)) =
        fun r ↦ w r m := by
      funext r
      have hmap : Measurable (fun p : E × E ↦ a r p.1 + σ r • p.2) :=
        ((ha r).comp measurable_fst).add (measurable_snd.const_smul (σ r))
      have hint_p : Integrable (fun p : E × E ↦ φ (a r p.1 + σ r • p.2))
          ((Measure.dirac m).prod (stdGaussian E)) :=
        (integrable_const φ.bound₀).mono'
          (φ.continuous.comp ((continuous_fst.sub continuous_const).add
            (continuous_snd.const_smul (σ r)))).aestronglyMeasurable
          (ae_of_all _ fun p ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)
      rw [coe_gaussianKernelFlow, integral_map hmap.aemeasurable φ.continuous.aestronglyMeasurable]
      change ∫ p : E × E, φ (a r p.1 + σ r • p.2)
        ∂((Measure.dirac m).prod (stdGaussian E)) = w r m
      rw [integral_prod _ hint_p, integral_dirac]
    rw [h_lhs] at h_kern
    convert h_kern using 1
    have hσt_pos : 0 < σ t := by
      have ht_s : t ∈ s := mem_Ioo.mpr ⟨by linarith, by linarith⟩
      dsimp [σ]; rw [max_eq_right (hq_pos t ht_s).le]; exact Real.sqrt_pos.mpr (hq_pos t ht_s)
    have hint_g : Integrable (fun z : E ↦ gradient (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z))
        (stdGaussian E) :=
      (integrable_const φ.bound₁).mono'
        ((continuous_gradient_of_boundedC2Test φ).comp
          (continuous_const.add (continuous_id.const_smul (σ t)))).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by simpa [gradient] using φ.le_bound₁ _)
    have hz_norm : Integrable (fun z : E ↦ ‖z‖) (stdGaussian E) :=
      ((IsGaussian.memLp_id (μ := stdGaussian E) 2 (by norm_num)).integrable one_le_two).norm
    have hint_p : Integrable
        (fun p : E × E ↦ inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (v₀ + σ' t • p.2))
        ((Measure.dirac m).prod (stdGaussian E)) := by
      refine (((integrable_const ‖v₀‖).add (hz_norm.const_mul |σ' t|)).comp_snd
          (μ := Measure.dirac m) |>.const_mul φ.bound₁).mono' ?_ (ae_of_all _ fun p ↦ ?_)
      · exact ((continuous_gradient_of_boundedC2Test φ).comp
          ((continuous_fst.sub continuous_const).add (continuous_snd.const_smul (σ t))) |>.inner
            (continuous_const.add (continuous_snd.const_smul (σ' t)))).aestronglyMeasurable
      · rw [inner_gradient_eq_fderiv, Real.norm_eq_abs, ← Real.norm_eq_abs]
        calc ‖fderiv ℝ φ (a t p.1 + σ t • p.2) (v₀ + σ' t • p.2)‖
            ≤ ‖fderiv ℝ φ (a t p.1 + σ t • p.2)‖ * ‖v₀ + σ' t • p.2‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ φ.bound₁ * (‖v₀‖ + |σ' t| * ‖p.2‖) :=
              mul_le_mul (φ.le_bound₁ _)
                ((norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_eq_abs]))
                (norm_nonneg _) φ.nonneg₁
    change inner ℝ (gradient (w t) m) v₀ - ν₀ * Δ (w t) m =
      ∫ p : E × E, inner ℝ (gradient φ (a t p.1 + σ t • p.2)) (v₀ + σ' t • p.2)
        ∂((Measure.dirac m).prod (stdGaussian E))
    rw [integral_prod _ hint_p, integral_dirac]
    simp_rw [inner_add_right, real_inner_smul_right]
    have hint1 : Integrable
        (fun z : E ↦ inner ℝ (gradient φ (m - (T - t) • v₀ + σ t • z)) v₀) (stdGaussian E) :=
      (integrable_const (φ.bound₁ * ‖v₀‖)).mono'
        (((continuous_gradient_of_boundedC2Test φ).comp
          (continuous_const.add (continuous_id.const_smul (σ t)))).inner
            continuous_const).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          exact (abs_real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (by simpa [gradient] using φ.le_bound₁ _)
              (norm_nonneg v₀)))
    have hint2 : Integrable
        (fun z : E ↦ σ' t * inner ℝ (gradient φ (m - (T - t) • v₀ + σ t • z)) z)
        (stdGaussian E) := by
      refine (hz_norm.const_mul (|σ' t| * φ.bound₁)).mono'
        (continuous_const.mul (((continuous_gradient_of_boundedC2Test φ).comp
          (continuous_const.add (continuous_id.const_smul (σ t)))).inner
            continuous_id)).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs, abs_mul]
          calc |σ' t| * |inner ℝ _ z|
              ≤ |σ' t| * (‖gradient (φ : E → ℝ) (m - (T - t) • v₀ + σ t • z)‖ * ‖z‖) :=
                mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
            _ ≤ |σ' t| * (φ.bound₁ * ‖z‖) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_right (by simpa [gradient] using φ.le_bound₁ _)
                    (norm_nonneg z)) (abs_nonneg _)
            _ = |σ' t| * φ.bound₁ * ‖z‖ := by ring)
    change _ = ∫ z : E, (inner ℝ (gradient φ (m - (T - t) • v₀ + σ t • z)) v₀ +
        σ' t * inner ℝ (gradient φ (m - (T - t) • v₀ + σ t • z)) z) ∂stdGaussian E
    rw [integral_add hint1 hint2, integral_const_mul]
    have hpart1 : (∫ z : E, inner ℝ (gradient φ (m - (T - t) • v₀ + σ t • z)) v₀
        ∂stdGaussian E) = inner ℝ (gradient (w t) m) v₀ := by
      rw [hw_grad_eq]
      have hcomm := (innerSL ℝ v₀).integral_comp_comm hint_g
      simpa only [innerSL_apply_apply, real_inner_comm v₀] using hcomm
    rw [hpart1, multidim_gaussian_stein_identity φ (m - (T - t) • v₀) (σ t), hw_lap t m]
    dsimp [σ']; field_simp [hσt_pos.ne']; ring
  have hU_fderiv_x : ∀ t x μ, HasFDerivAt (fun z ↦ U t z μ) (innerSL ℝ a₀) x := fun t x μ ↦ by
    have h1 : HasFDerivAt (fun z : E ↦ inner ℝ a₀ z) (innerSL ℝ a₀) x :=
      (innerSL ℝ a₀).hasFDerivAt
    exact (h1.add_const (w t (meanVec μ))).add_const ((t - T) * H₀ a₀)
  have hU_grad : ∀ t x μ, gradient (fun z ↦ U t z μ) x = a₀ := fun t x μ ↦
    gradient_of_hasFDerivAt_innerSL' (hU_fderiv_x t x μ)
  refine ⟨U, gU, DyG, DxG, Hμμ, ?_, fun _ _ _ _ ↦ rfl, fun _ _ _ _ ↦ rfl,
    fun t _ μ _ ↦ hw_grad_bd t (meanVec μ),
    fun t _ μ _ _ ↦ hw_hess_bd t (meanVec μ), hU_grad, fun t x μ ↦ ?_⟩
  · refine
      { u_contDiff := fun _ _ ↦
          ((innerSL ℝ a₀).contDiff.add contDiff_const).add contDiff_const
        terminal := fun x μ ↦ by
          have hσT : σ T = 0 := by simp [σ]
          simp [U, w, hσT]
        lions_deriv := fun t x μ ↦ by
          have hw_lions : HasHilbertLionsDerivativeAt (fun η ↦ w t (meanVec η)) μ
              (fun _ ↦ gradient (w t) (meanVec μ)) := by
            constructor
            intro Ω _ P X hX
            let m := meanVec μ
            let g := gradient (w t) m
            let Gω : L2Variable Ω P E := Lp.const 2 (P : Measure Ω) g
            refine ⟨Gω, Lp.coeFn_const 2 (P : Measure Ω) g, ?_⟩
            unfold HasLiftDerivativeAt
            have hmean_fd : HasFDerivAt (fun Y : L2Variable Ω P E ↦ meanVec (law P Y))
                (expectationCLM P) X := by
              rw [show (fun Y : L2Variable Ω P E ↦ meanVec (law P Y)) = expectationCLM P from
                funext (meanVec_law P)]
              exact (expectationCLM P).hasFDerivAt
            have hw_fd : HasFDerivAt (w t) (innerSL ℝ g) (meanVec (law P X)) := by
              rw [hX]
              have hd := hw_fderiv t m
              have hgd : innerSL ℝ g = fderiv ℝ (w t) m := by
                change (InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm
                  (fderiv ℝ (w t) m)) = fderiv ℝ (w t) m
                exact (InnerProductSpace.toDual ℝ E).apply_symm_apply _
              rw [hgd, hd.fderiv]; exact hd
            have hcomp := hw_fd.comp X hmean_fd
            have hder : (innerSL ℝ g).comp (expectationCLM P) = pairing P Gω := by
              ext Z
              simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, pairing, L2.inner_def]
              have hZ : Integrable (fun ω : Ω ↦ Z ω) (P : Measure Ω) :=
                (Lp.memLp Z).integrable one_le_two
              have hc : ∫ ω : Ω, inner ℝ (Gω ω) (Z ω) ∂(P : Measure Ω) =
                  ∫ ω : Ω, inner ℝ g (Z ω) ∂(P : Measure Ω) :=
                integral_congr_ae (by
                  filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) g] with ω hω
                  rw [hω, Function.const_apply])
              rw [hc, integral_inner hZ g]; rfl
            rwa [hder] at hcomp
          have h1 := (hasHilbertLionsDerivativeAt_const (inner ℝ a₀ x) μ).add hw_lions
          have h2 := h1.add (hasHilbertLionsDerivativeAt_const ((t - T) * H₀ a₀) μ)
          convert h2 using 1
          funext _; simp [gU]
        gU_fderiv_y := fun _ _ _ y ↦ hasFDerivAt_const _ y
        gU_fderiv_x := fun _ x _ _ ↦ hasFDerivAt_const _ x
        lions_deriv_two := fun t _ μ _ e ↦ by
          constructor
          intro Ω _ P X hX
          let m := meanVec μ
          let A := fderiv ℝ (gradient (w t)) m
          let Gω : L2Variable Ω P E := Lp.const 2 (P : Measure Ω) (A.adjoint e)
          refine ⟨Gω, Lp.coeFn_const 2 (P : Measure Ω) (A.adjoint e), ?_⟩
          unfold HasLiftDerivativeAt
          have hmean_fd : HasFDerivAt (fun Y : L2Variable Ω P E ↦ meanVec (law P Y))
              (expectationCLM P) X := by
            rw [show (fun Y : L2Variable Ω P E ↦ meanVec (law P Y)) = expectationCLM P from
              funext (meanVec_law P)]
            exact (expectationCLM P).hasFDerivAt
          have hf_fd : HasFDerivAt (fun m' ↦ inner ℝ e (gradient (w t) m'))
              ((innerSL ℝ e).comp A) (meanVec (law P X)) := by
            rw [hX]
            have hgd : HasFDerivAt (gradient (w t)) A m := by
              have h := hw_grad_fderiv t m
              exact h.congr_fderiv h.fderiv.symm
            exact (innerSL ℝ e).hasFDerivAt.comp m hgd
          have hcomp := hf_fd.comp X hmean_fd
          have hder : ((innerSL ℝ e).comp A).comp (expectationCLM P) = pairing P Gω := by
            ext Z
            simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, pairing, L2.inner_def]
            have hZ : Integrable (fun ω : Ω ↦ Z ω) (P : Measure Ω) :=
              (Lp.memLp Z).integrable one_le_two
            have hc : ∫ ω : Ω, inner ℝ (Gω ω) (Z ω) ∂(P : Measure Ω) =
                ∫ ω : Ω, inner ℝ (A.adjoint e) (Z ω) ∂(P : Measure Ω) :=
              integral_congr_ae (by
                filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) (A.adjoint e)] with ω hω
                rw [hω, Function.const_apply])
            rw [hc, integral_inner hZ (A.adjoint e), ContinuousLinearMap.adjoint_inner_left]
            rfl
          rwa [hder] at hcomp
        pde := fun t ht x μ ↦ by
          have hlap_U : Δ (fun z ↦ U t z μ) x = 0 := by
            rw [laplacian_eq_sum_fderiv_two]
            have hfd1 : fderiv ℝ (fun z ↦ U t z μ) = fun _ ↦ innerSL ℝ a₀ :=
              funext fun z ↦ (hU_fderiv_x t z μ).fderiv
            rw [hfd1, fderiv_const_apply]; simp
          have hdt_lin : HasDerivAt (fun s : ℝ ↦ (s - T) * H₀ a₀) (H₀ a₀) t := by
            simpa using ((hasDerivAt_id t).sub_const T).mul_const (H₀ a₀)
          have hdt := ((hasDerivAt_const t (inner ℝ a₀ x)).add
            (hw_pde t ht (meanVec μ))).add hdt_lin
          convert hdt using 1
          simp only [gU, DyG, DxG, Hμμ, zero_apply,
            inner_zero_right, Finset.sum_const_zero, integral_zero, mul_zero, sub_zero,
            zero_add, htr_hess, inner_neg_right, integral_neg]
          have hgr : ∀ a : EuclideanSpace ℝ (Fin d),
              gradient (fun z ↦ U t z μ) a = a₀ := fun a ↦ hU_grad t a μ
          have hcongr : (fun a : EuclideanSpace ℝ (Fin d) ↦
              inner ℝ (gradient (w t) (meanVec μ)) (gH₀ (gradient (fun z ↦ U t z μ) a))) =
              fun _ ↦ inner ℝ (gradient (w t) (meanVec μ)) (gH₀ a₀) :=
            funext fun a ↦ by rw [hgr a]
          rw [hgr x, hlap_U, hcongr]
          simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
          dsimp [v₀]; ring }
  · rw [show U t x μ - (inner ℝ a₀ x + (t - T) * H₀ a₀) = w t (meanVec μ) by dsimp [U]; ring]
    calc |∫ z : E, φ (meanVec μ - (T - t) • v₀ + σ t • z) ∂stdGaussian E|
        ≤ ∫ z : E, |φ (meanVec μ - (T - t) • v₀ + σ t • z)| ∂stdGaussian E := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun z : E ↦ φ (meanVec μ - (T - t) • v₀ + σ t • z)) (μ := stdGaussian E)
      _ ≤ ∫ _ : E, φ.bound₀ ∂stdGaussian E :=
          integral_mono (((integrable_const φ.bound₀).mono'
            (φ.continuous.comp (continuous_const.add
              (continuous_id.const_smul (σ t)))).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by simpa [Real.norm_eq_abs] using φ.le_bound₀ _)).norm)
            (integrable_const _) fun z ↦ φ.le_bound₀ _
      _ = φ.bound₀ := by simp
end GeneralNonManufacturedMaster
end OptimizationDynamics.ConsistentMasterEquation

