/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.Calculus.Deriv.Mul
import OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf
import OptimizationDynamics.Meta.Provenance

/-! # Tests for `H₀¹(Ω)` 2D Ladyzhenskaya inequality and Leray–Hopf weak solution limit -/

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.Ladyzhenskaya2DLerayHopf

example :
    (1 : ℝ) ^ 2 ≤
      2 * Real.sqrt ((∫ s in (0 : ℝ)..1, s ^ 2) * (∫ _s in (0 : ℝ)..1, (1 : ℝ) ^ 2)) :=
  sup_sq_le_two_l2_deriv_1d (a := 0) (b := 1) (by norm_num)
    (fun s _ ↦ hasDerivAt_id s) continuousOn_const rfl 1 ⟨by norm_num, le_rfl⟩

example :
    ∫ y in (0 : ℝ)..1, (∫ x in (0 : ℝ)..1, (x * y) ^ 4) ≤
      2 * (∫ y in (0 : ℝ)..1, ∫ x in (0 : ℝ)..1, (x * y) ^ 2) *
        ((∫ y in (0 : ℝ)..1, ∫ _x in (0 : ℝ)..1, y ^ 2) +
         (∫ x in (0 : ℝ)..1, ∫ _y in (0 : ℝ)..1, x ^ 2)) :=
  ladyzhenskaya_2d_dirichlet_box (a₁ := 0) (b₁ := 1) (a₂ := 0) (b₂ := 1)
    (by norm_num) (by norm_num)
    (fun y _ x _ ↦ ((hasDerivAt_id x).mul_const y).congr_deriv (by ring))
    (fun x _ y _ ↦ ((hasDerivAt_id y).const_mul x).congr_deriv (by ring))
    (continuous_fst.mul continuous_snd).continuousOn
    continuous_snd.continuousOn
    continuous_fst.continuousOn
    (fun _ _ ↦ by ring)
    (fun _ _ ↦ by ring)

/-- Statement pin for the 1D `W^{1,2}` Agmon inequality. -/
example {a b : ℝ} (hab : a ≤ b) {g : ℝ → ℝ} (hg : MemLp g 2 (volume.restrict (Icc a b)))
    {x : ℝ} (hx : x ∈ Icc a b) :
    (∫ s in a..x, g s) ^ 2 ≤
      2 * Real.sqrt ((∫ s in a..b, (∫ r in a..s, g r) ^ 2) * (∫ s in a..b, g s ^ 2)) :=
  sup_sq_le_two_l2_deriv_1d_w12 hab hg x hx

/-- Statement pin for the `BoxH1Zero` (`H₀¹(Ω)`) 2D Ladyzhenskaya inequality. -/
example {a b : Fin 2 → ℝ} (hab : ∀ j, a j ≤ b j) (u : BoxH1Zero a b) :
    MemLp (h1ZeroVal a b u) 4 (boxMeasure a b) ∧
    ∫ x in boxDomain a b, h1ZeroVal a b u x ^ 4 ≤
      2 * ‖h1ZeroVal a b u‖ ^ 2 *
        (‖h1ZeroGrad a b 0 u‖ ^ 2 + ‖h1ZeroGrad a b 1 u‖ ^ 2) :=
  ladyzhenskaya_2d_boxH1Zero hab u

/-- Statement pin for the universal `H₀¹(Ω)` 2D Ladyzhenskaya inequality on arbitrary open sets. -/
example (Ω : Set (BoxSpace 1)) (u : OpenH1Zero2D Ω) :
    MemLp (openH1ZeroVal Ω u) 4 (openMeasure2D Ω) ∧
    ∫ x in Ω, openH1ZeroVal Ω u x ^ 4 ≤
      2 * ‖openH1ZeroVal Ω u‖ ^ 2 *
        (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2) :=
  ladyzhenskaya_2d_H1Zero_open Ω u

/-- Statement pin for the 2D trilinear convection estimate on arbitrary open `Ω ⊆ ℝ²`. -/
example (Ω : Set (BoxSpace 1)) (u w : OpenH1Zero2D Ω) (gv : Lp ℝ 2 (openMeasure2D Ω)) :
    ∫ x in Ω, |openH1ZeroVal Ω u x * gv x * openH1ZeroVal Ω w x| ≤
      Real.sqrt 2 *
        Real.sqrt (‖openH1ZeroVal Ω u‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 u‖ ^ 2 + ‖openH1ZeroGrad Ω 1 u‖ ^ 2)) *
        ‖gv‖ *
        Real.sqrt (‖openH1ZeroVal Ω w‖ *
          Real.sqrt (‖openH1ZeroGrad Ω 0 w‖ ^ 2 + ‖openH1ZeroGrad Ω 1 w‖ ^ 2)) :=
  ladyzhenskaya_2d_convection_bound_open Ω u w gv

/-- Statement pin for weak 2D Navier–Stokes solution identification from Galerkin compactness. -/
example {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : EvolutionTriple V H) (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T R₀ Rf C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hR₀ : 0 ≤ R₀) (hRf : 0 ≤ Rf) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    {u₀ : H} {f : ℕ → ℝ → StrongDual ℝ V}
    {fLim : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {u u' : ℕ → ℝ → V}
    (hsol : ∀ n, IsNSEvolutionCurve B E.ι ν T (f n) (u n) (u' n))
    (hinit_bd : ∀ n, ‖E.ι (u n 0)‖ ^ 2 ≤ R₀ ^ 2)
    (hinit_lim : Tendsto (fun n ↦ E.ι (u n 0)) atTop (𝓝 u₀))
    (hforce_bd : ∀ n, ∫ s in (0 : ℝ)..T, ‖f n s‖ ^ 2 ≤ Rf ^ 2)
    (hforce_lim : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T,
      ‖(InnerProductSpace.toDual ℝ V).symm (f n s) - fLim s‖ ^ 2) atTop (𝓝 0)) :
    let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    let E_bd : ℝ := R₀ ^ 2 + (1 / ν) * Rf ^ 2
    ∃ (φ : ℕ → ℕ) (uLim g : Lp V 2 μT),
      StrictMono φ ∧
      Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖E.ι (u (φ n) s - uLim s)‖ ^ 2) atTop (𝓝 0) ∧
      (∀ᵐ s ∂μT, ‖E.ι (uLim s)‖ ^ 2 ≤ E_bd) ∧
      (∫ s in (0 : ℝ)..T, ‖uLim s‖ ^ 2 ≤ E_bd / ν) ∧
      (∀ (v : V) (ψ : ℝ → ℝ),
        ContinuousOn ψ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt ψ (deriv ψ s) s) →
        ContinuousOn (deriv ψ) (Icc 0 T) →
        ψ T = 0 →
        -(∫ s in (0 : ℝ)..T, inner ℝ (E.ι (uLim s)) (E.ι v) * deriv ψ s) +
          ν * (∫ s in (0 : ℝ)..T, inner ℝ (uLim s) v * ψ s) +
          (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * ψ s) =
          ψ 0 * inner ℝ u₀ (E.ι v) + ∫ s in (0 : ℝ)..T, inner ℝ (fLim s) v * ψ s) ∧
      (∀ᵐ s ∂μT, ∀ v : V,
        inner ℝ (g s) v =
          inner ℝ (fLim s) v - ν * inner ℝ (uLim s) v - B.form (uLim s) (uLim s) v) :=
  ns_2d_leray_hopf_weak_sol_of_galerkin E B hi hν hT hR₀ hRf hCL hLady hsol
    hinit_bd hinit_lim hforce_bd hforce_lim
