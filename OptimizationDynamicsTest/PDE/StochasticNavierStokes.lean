/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.StochasticNavierStokes

/-! # Tests for 2D Stochastic Navier–Stokes Equations

Constructs a genuinely nonlinear 3-mode 2D Galerkin Navier–Stokes triad on `ℝ³` with Stokes
eigenvalues `(1, 1, 2)`, nonzero skew-symmetric quadratic convection `B(u, v)` (`B(u, u) ≠ 0`),
and nonzero trace-class Brownian noise `σ = (1, 1, 0)` (`Tr(Q) = 2`), verifying:
- exact pathwise OU stochastic convolution integral identity (`ouModeReal_integral_eq`),
- global existence & uniqueness of shifted 2D Galerkin NS
  (`galerkin_shifted_ns_global_exists_unique`),
- strong existence and pathwise uniqueness on `wienerMeasure` (`snsSol_integral_eq_ae`,
  `snsSol_pathwise_unique_ae`),
- exact trace-class Itô energy dissipation balance (`sns_ito_energy_balance`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Real OptimizationDynamics
open scoped InnerProductSpace NNReal
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.PDE.Parabolic.StochasticNavierStokes
open OptimizationDynamics.OptimalControl.Stochastic
open MathFin.FilteredIto.CommonPredictable

namespace OptimizationDynamicsTest.PDE.StochasticNavierStokes

/-- Genuinely nonlinear 3-mode 2D Navier–Stokes triad convection form on `ℝ³`:
`b(u, v, w) = u₀ (v₁ w₂ - v₂ w₁) + 2 u₁ (v₂ w₀ - v₀ w₂)`. -/
def triadForm :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun u ↦ LinearMap.toContinuousLinearMap
        { toFun := fun v ↦ LinearMap.toContinuousLinearMap
            { toFun := fun w ↦
                u.ofLp 0 * (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) +
                  2 * u.ofLp 1 * (v.ofLp 2 * w.ofLp 0 - v.ofLp 0 * w.ofLp 2)
              map_add' := fun w₁ w₂ ↦ by simp only [PiLp.add_apply]; ring
              map_smul' := fun c w ↦ by
                simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
          map_add' := fun v₁ v₂ ↦ by ext w; simp only [LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_add, Pi.add_apply, PiLp.add_apply]; ring
          map_smul' := fun c v ↦ by ext w; simp only [LinearMap.coe_toContinuousLinearMap',
            LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply,
            smul_eq_mul, RingHom.id_apply]; ring }
      map_add' := fun u₁ u₂ ↦ by ext v w; simp only [LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_add, Pi.add_apply, PiLp.add_apply]; ring
      map_smul' := fun c u ↦ by ext v w; simp only [LinearMap.coe_toContinuousLinearMap',
        LinearMap.coe_mk, AddHom.coe_mk, FunLike.coe_smul, Pi.smul_apply, PiLp.smul_apply,
        smul_eq_mul, RingHom.id_apply]; ring }

/-- Skew-symmetric `NavierStokesConvection` for the 3-mode 2D triad. -/
def triadConvection : NavierStokesConvection (EuclideanSpace ℝ (Fin 3)) where
  form := triadForm
  skew := fun u v w ↦ by
    change u.ofLp 0 * (v.ofLp 1 * w.ofLp 2 - v.ofLp 2 * w.ofLp 1) +
        2 * u.ofLp 1 * (v.ofLp 2 * w.ofLp 0 - v.ofLp 0 * w.ofLp 2) =
      -(u.ofLp 0 * (w.ofLp 1 * v.ofLp 2 - w.ofLp 2 * v.ofLp 1) +
        2 * u.ofLp 1 * (w.ofLp 2 * v.ofLp 0 - w.ofLp 0 * v.ofLp 2))
    ring

/-- Verify the triad convection is genuinely nonlinear: `B(u, u) ≠ 0` at `u = (1, 1, 1)`. -/
theorem triadConvection_nonzero :
    triadConvection.form (WithLp.toLp 2 ![1, 1, 1]) (WithLp.toLp 2 ![1, 1, 1])
      (WithLp.toLp 2 ![1, 0, 0]) = 2 := by
  change (1 : ℝ) * (1 * 0 - 1 * 0) + 2 * 1 * (1 * 1 - 1 * 0) = 2
  norm_num

/-- Concrete 3-mode 2D Galerkin Navier–Stokes data with `ν = 1`, eigenvalues `(1, 1, 2)`,
and nonzero skew-symmetric quadratic triad convection. -/
def triadNSData : GalerkinNSData 3 where
  ν := 1
  hν := one_pos
  eig := ![1, 1, 2]
  heig := fun k ↦ by fin_cases k <;> norm_num
  B := triadConvection

/-- Additive trace-class noise amplitudes `σ = (1, 1, 0)` with `Tr(Q) = ∑ σ_k² = 2`. -/
def triadNoise : Fin 3 → ℝ := ![1, 1, 0]

lemma triadNoise_trace : ∑ k : Fin 3, (triadNoise k) ^ 2 = 2 := by
  simp [Fin.sum_univ_three, triadNoise]; norm_num

/-- Exact pathwise Ornstein–Uhlenbeck stochastic convolution identity for mode 2 (`λ = 2`). -/
theorem triad_ou_integral_check (t : ℝ) (ω : C(ℝ≥0, ℝ)) :
    ouModeReal 1 2 1 t ω + 2 * ∫ s in (0 : ℝ)..t, ouModeReal 1 2 1 s ω = ω t.toNNReal := by
  simpa using ouModeReal_integral_eq 1 2 1 t ω

/-- Global shifted 2D Galerkin NS existence & uniqueness on the nonlinear triad for `[0, 1]`. -/
theorem triad_galerkin_global_sol (u₀ : EuclideanSpace ℝ (Fin 3))
    (z : ℝ → EuclideanSpace ℝ (Fin 3)) (hz : Continuous z) :
    ∃ v : ℝ → EuclideanSpace ℝ (Fin 3),
      Continuous v ∧ v 0 = u₀ ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt v (0 - triadNSData.ν • triadNSData.Aop (v t) -
          triadNSData.Bop (v t + z t) (v t + z t)) t) := by
  obtain ⟨v, hvc, hv0, hvode, _⟩ :=
    triadNSData.galerkin_shifted_ns_global_exists_unique u₀ continuous_const hz zero_le_one
  exact ⟨v, hvc, hv0, hvode⟩

/-- Strong pathwise-unique 2D Stochastic Navier–Stokes solution on `wienerMeasure` with
nonzero noise `σ = (1, 1, 0)` (`Tr(Q) = 2`) and nonzero nonlinear triad convection `B(u, u)`. -/
theorem triad_sns_strong_sol_and_unique (u₀ : EuclideanSpace ℝ (Fin 3)) :
    ∀ᵐ ω : C(ℝ≥0, ℝ) ∂wienerMeasure,
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 3,
        (snsSol triadNSData u₀ (fun _ ↦ 0) continuous_const triadNoise zero_le_one ω t).ofLp k +
          ∫ s in (0 : ℝ)..t,
            (triadNSData.ν * triadNSData.eig k *
                (snsSol triadNSData u₀ (fun _ ↦ 0) continuous_const
                  triadNoise zero_le_one ω s).ofLp k +
              (triadNSData.Bop
                (snsSol triadNSData u₀ (fun _ ↦ 0) continuous_const triadNoise zero_le_one ω s)
                (snsSol triadNSData u₀ (fun _ ↦ 0) continuous_const
                  triadNoise zero_le_one ω s)).ofLp k) =
          u₀.ofLp k + triadNoise k * ω t.toNNReal) ∧
      (∀ u : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn u (Icc 0 1) →
        (∀ t ∈ Icc (0 : ℝ) 1, ∀ k : Fin 3,
          (u t).ofLp k +
            ∫ s in (0 : ℝ)..t,
              (triadNSData.ν * triadNSData.eig k * (u s).ofLp k +
                (triadNSData.Bop (u s) (u s)).ofLp k) =
            u₀.ofLp k + triadNoise k * ω t.toNNReal) →
        ∀ t ∈ Icc (0 : ℝ) 1,
          u t = snsSol triadNSData u₀ (fun _ ↦ 0) continuous_const triadNoise zero_le_one ω t) := by
  filter_upwards [snsSol_integral_eq_ae triadNSData u₀ (fun _ ↦ 0) continuous_const triadNoise
      zero_le_one,
    snsSol_pathwise_unique_ae triadNSData u₀ (fun _ ↦ 0) continuous_const triadNoise
      zero_le_one] with ω hsol huniq
  refine ⟨fun t ht k ↦ by simpa using hsol t ht k,
    fun u huc hint t ht ↦ huniq u huc (fun s hs k ↦ by simpa using hint s hs k) t ht⟩

/-- Exact trace-class Itô energy dissipation balance on the 3-mode nonlinear 2D triad with
`Tr(Q) = 2` (`f = 0`). -/
theorem triad_sns_ito_energy_balance {T t : ℝ≥0} (htT : t ≤ T)
    (u₀ : EuclideanSpace ℝ (Fin 3))
    (β : Fin 3 → PredictableL2 wienerMeasure wienerFiltration T)
    (hdrift : ∀ k : Fin 3,
      ⇑(β k) =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
        fun z ↦
          let u : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 fun j ↦
            u₀.ofLp j + wienerDriftProcess T (β j) z.1 z.2 +
              wienerItoIntegralProcess T (triadNoise j • wienerOnePred T) z.1 z.2
          0 - triadNSData.ν * triadNSData.eig k * u.ofLp k - (triadNSData.Bop u u).ofLp k) :
    let u : ℝ≥0 → C(ℝ≥0, ℝ) → EuclideanSpace ℝ (Fin 3) := fun s ω ↦
      WithLp.toLp 2 fun k ↦
        u₀.ofLp k + wienerDriftProcess T (β k) s ω +
          wienerItoIntegralProcess T (triadNoise k • wienerOnePred T) s ω
    (∫ ω, ‖u t ω‖ ^ 2 ∂wienerMeasure) +
      2 * ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ ω, ∑ k : Fin 3, triadNSData.eig k * ((u s ω).ofLp k) ^ 2 ∂wienerMeasure)
        ∂brownianTimeMeasure =
      ‖u₀‖ ^ 2 + 2 * (t : ℝ) := by
  intro u
  have hbal := sns_ito_energy_balance triadNSData htT u₀ (fun _ ↦ 0) continuous_const
    triadNoise β hdrift
  simpa [triadNSData, triadNoise_trace, u, mul_comm] using hbal

end OptimizationDynamicsTest.PDE.StochasticNavierStokes
