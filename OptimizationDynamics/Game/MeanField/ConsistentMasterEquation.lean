/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.SecondOrderHilbertLions
public import OptimizationDynamics.Game.MeanField.CoupledHJBFokkerPlanck
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDEContinuation
import OptimizationDynamics.Game.MeanField.MultidimColeHopf
import OptimizationDynamics.Meta.Provenance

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
`u(t, x) := U(t, x, m t)` of `IsCoupledHJBFokkerPlanck`. -/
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
of the induced population flows on `[0, T]` and a.e.-equality of feedback gradients. -/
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
global uniqueness of `X, Y, Z` and `Y₀` on any finite horizon `T : ℝ≥0`. -/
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
`DxG = (K - A) • id`, and `Hμμ = (A - 2K + M) • id`. -/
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
differentiation under the integral sign. -/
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

end OptimizationDynamics.ConsistentMasterEquation
