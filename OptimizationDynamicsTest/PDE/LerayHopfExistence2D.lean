/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D
import OptimizationDynamics.Meta.Provenance

/-! # Tests for infinite-dimensional 2D Leray–Hopf weak solution existence -/

open MeasureTheory Set Filter Topology
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
open OptimizationDynamics.PDE.Parabolic.LerayHopfExistence2D

example (u : EuclideanSpace ℝ (Fin 3)) :
    inner ℝ (fourierTriadB u u) u = 0 :=
  fourierTriadB_skew u

example (y₀ : EuclideanSpace ℝ (Fin 3)) :
    ∃ y : ℝ → EuclideanSpace ℝ (Fin 3),
      y 0 = y₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        HasDerivAt y ((WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin t, Real.cos t, 0] -
          y t - fourierTriadB (y t) (y t)) t) ∧
      (∀ t ∈ Icc (0 : ℝ) 10,
        ‖y t‖ ^ 2 + (∫ s in (0 : ℝ)..t, ‖y s‖ ^ 2) ≤
          ‖y₀‖ ^ 2 + (∫ s in (0 : ℝ)..t,
            ‖(WithLp.equiv 2 (Fin 3 → ℝ)).symm ![Real.sin s, Real.cos s, 0]‖ ^ 2)) :=
  fourier_triad_global_exists y₀

example (x y : EuclideanSpace ℝ (Fin 3)) :
    dist (radialRetract 2 x) (radialRetract 2 y) ≤ 1 * dist x y :=
  (radialRetract_lipschitz (by norm_num)).dist_le_mul x y

/-- Statement pin for the infinite-dimensional 2D Leray–Hopf weak solution theorem. -/
example {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : EvolutionTriple V H) (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    (u₀ : H) (f : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) :
    ∃ (u : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))) (u_tilde : ℝ → H)
      (g : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))),
      Is2DLerayHopfWeakSol E B ν T u₀ f u u_tilde g :=
  leray_hopf_2d_exists E B hi hν hT hCL hLady u₀ f

/-- Statement pin for the `L²(0, T; V*)` dual-forcing corollary. -/
example {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [TopologicalSpace.SeparableSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (E : EvolutionTriple V H) (B : NavierStokesConvection V) (hi : IsCompactOperator E.ι)
    {ν T C_L : ℝ} (hν : 0 < ν) (hT : 0 < T) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖E.ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖E.ι w‖ * ‖w‖))
    (u₀ : H) (f : Lp (StrongDual ℝ V) 2 (volume.restrict (Icc (0 : ℝ) T))) :
    let μT : Measure ℝ := volume.restrict (Icc (0 : ℝ) T)
    ∃ (u : Lp V 2 μT) (u_tilde : ℝ → H) (g : Lp (StrongDual ℝ V) 2 μT),
      (∀ h : H, ContinuousOn (fun t ↦ inner ℝ (u_tilde t) h) (Icc 0 T)) ∧
      u_tilde 0 = u₀ ∧
      (∀ᵐ t ∂μT, u_tilde t = E.ι (u t)) ∧
      (∀ t ∈ Icc (0 : ℝ) T, ‖u_tilde t‖ ^ 2 ≤ ‖u₀‖ ^ 2 + ν⁻¹ * ∫ s in (0 : ℝ)..T, ‖f s‖ ^ 2) ∧
      (∀ (v : V) (φ : ℝ → ℝ),
        ContinuousOn φ (Icc 0 T) →
        (∀ s ∈ Icc 0 T, HasDerivAt φ (deriv φ s) s) →
        ContinuousOn (deriv φ) (Icc 0 T) →
        φ T = 0 →
        -(∫ s in (0 : ℝ)..T, inner ℝ (E.ι (u s)) (E.ι v) * deriv φ s) +
          ν * (∫ s in (0 : ℝ)..T, inner ℝ (u s) v * φ s) +
          (∫ s in (0 : ℝ)..T, B.form (u s) (u s) v * φ s) =
          φ 0 * inner ℝ u₀ (E.ι v) + ∫ s in (0 : ℝ)..T, f s v * φ s) ∧
      (∀ᵐ s ∂μT, ∀ v : V, g s v = f s v - ν * inner ℝ (u s) v - B.form (u s) (u s) v) ∧
      (∀ t ∈ Icc (0 : ℝ) T,
        (1 / 2 : ℝ) * ‖u_tilde t‖ ^ 2 + ν * (∫ s in (0 : ℝ)..t, ‖u s‖ ^ 2) ≤
          (1 / 2 : ℝ) * ‖u₀‖ ^ 2 + ∫ s in (0 : ℝ)..t, f s (u s)) :=
  leray_hopf_2d_exists_strongDual E B hi hν hT hCL hLady u₀ f

/-- Statement pin for the `L²(0, T; V)` convection limit passage. -/
example {V H : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (B : NavierStokesConvection V) (ι : V →L[ℝ] H)
    {T M C_L : ℝ} (hT : 0 ≤ T) (hM : 0 ≤ M) (hCL : 0 ≤ C_L)
    (hLady : ∀ u v w : V,
      |B.form u v w| ≤ C_L * Real.sqrt (‖ι u‖ * ‖u‖) * ‖v‖ * Real.sqrt (‖ι w‖ * ‖w‖))
    {u : ℕ → Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    {uLim : Lp V 2 (volume.restrict (Icc (0 : ℝ) T))}
    (hV_un : ∀ n, ‖u n‖ ≤ M) (hV_lim : ‖uLim‖ ≤ M)
    (hstrong : Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, ‖ι (u n s - uLim s)‖ ^ 2) atTop (𝓝 0))
    (v : V) {φ : ℝ → ℝ} (hφ : ContinuousOn φ (Icc 0 T)) :
    Tendsto (fun n ↦ ∫ s in (0 : ℝ)..T, B.form (u n s) (u n s) v * φ s) atTop
      (𝓝 (∫ s in (0 : ℝ)..T, B.form (uLim s) (uLim s) v * φ s)) :=
  ns_convection_limit_L2 B ι hT hM hCL hLady hV_un hV_lim hstrong v hφ
