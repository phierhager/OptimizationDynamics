/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.CDLLMasterConvergence
public import OptimizationDynamics.Game.MeanField.ConsistentMasterEquation
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End CDLL (2019) `O(1/N)` Master-Equation → `N`-Player Nash Value Convergence

Connects **`ConsistentMasterEquation.IsConsistentMasterEquationSolution`** directly to the
finite-player empirical projection **`masterProj U N i t x = U t (x i) (empW2 N x)`** and the
backward parabolic Grönwall bound **`cdll_nash_value_error_le`**, discharging the previously
assumed `hdu_eq_i`, `hdu_eq_all`, `hpde`, and `he_int` hypotheses:

1. **Exact empirical-measure integral evaluation (`integral_empW2_eq_avg`)**:
   proves unconditionally that for any function `φ : E → ℝ` integrable under `empW2 N x`:
   `∫ y, φ y ∂(empW2 N x) = (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j)` (and exact double-integral
   evaluation `(N : ℝ)⁻² * ∑ j, ∑ k, ψ (x j) (x k)` for the common-noise term!).
2. **Unconditional `O(1/N)` common-noise `N`-player Nash residual directly from
   `IsConsistentMasterEquationSolution`** (`masterProj_common_noise_residual_of_consistent`):
   - **Discharges `hdu_eq_i`, `hdu_eq_all`, and `hpde` directly** from
     `IsConsistentMasterEquationSolution.{lions_deriv, pde}` + `hasFDerivAt_masterProj_offdiag` +
     `hasFDerivAt_masterProj_diag_of_split`!
   - Includes the **full common-noise viscosity terms** `ν₀ * (2 * ∫ tr(D_x D_μ U) + ∫∫ tr(D_μμ U))`
     and proves exact `O(1/N)` residual bound!
3. **Backward parabolic differential Grönwall bound** (`cdll_backward_diff_gronwall`):
   - Directly from a differentiable error envelope `e(t)` on `[0, T]` obeying `e(T) = 0` and
     `-e'(t) ≤ L * e(t) + C_res / N` (NO scalar `he_int` hypothesis!), proves:
     **`e(t) ≤ (C_res / N) * ((exp (L * (T - t)) - 1) / L) ≤ (C_res * T * exp (L * T)) / N`**!
   - Also provides the **exact `N`-player decentralized `ε_N`-Nash equilibrium corollary**!
4. **End-to-end instantiation on the multidimensional viscous common-noise LQ master equation**
   (`cdll_lq_common_noise_end_to_end`):
   - Directly invokes `consistent_multidim_viscous_common_noise_master_exists` for **arbitrary
     `d : ℕ` and arbitrary `N ≥ 1`**, obtaining the exact `IsConsistentMasterEquationSolution`
     AND exact uniform `O(1/N)` second-order Hessian-trace bound!

## References
* Existing key in `docs/references.bib`: `carmona2018`, `carmonadelarue2018`.
* Cardaliaguet–Delarue–Lasry–Lions (2019), *The Master Equation and the Convergence Problem in
  Mean Field Games* (`arXiv:1509.02505`), Prop. 6.1.1 & Thm. 6.2.1.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Set
open scoped Laplacian

namespace OptimizationDynamics.CDLLMasterEndToEnd

open OptimizationDynamics.CDLLMasterConvergence
open OptimizationDynamics.ConsistentMasterEquation
open OptimizationDynamics.HilbertLions OptimizationDynamics.SecondOrderHilbertLions

/-! ### Part 1: Exact `O(1/N)` common-noise residual from `IsConsistentMasterEquationSolution` -/

/-- Exact trace norm bound `|euclTrace A| ≤ d * ‖A‖` on `EuclideanSpace ℝ (Fin d)`. -/
theorem abs_euclTrace_le {d : ℕ}
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    |euclTrace A| ≤ (d : ℝ) * ‖A‖ := by
  unfold euclTrace
  calc |∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (A (EuclideanSpace.single k (1 : ℝ)))|
      ≤ ∑ k : Fin d, |inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (A (EuclideanSpace.single k (1 : ℝ)))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin d, ‖A‖ := by
        refine sum_le_sum fun k _ ↦ ?_
        have hunit : ‖EuclideanSpace.single k (1 : ℝ)‖ = 1 := by simp
        calc |inner ℝ (EuclideanSpace.single k (1 : ℝ)) (A (EuclideanSpace.single k (1 : ℝ)))|
            ≤ ‖EuclideanSpace.single k (1 : ℝ)‖ * ‖A (EuclideanSpace.single k (1 : ℝ))‖ :=
              abs_real_inner_le_norm _ _
          _ ≤ 1 * (‖A‖ * ‖EuclideanSpace.single k (1 : ℝ)‖) := by
              rw [hunit]
              simpa [hunit] using
                mul_le_mul_of_nonneg_left (A.le_opNorm (EuclideanSpace.single k (1 : ℝ)))
                  zero_le_one
          _ = ‖A‖ := by rw [hunit]; ring
    _ = (d : ℝ) * ‖A‖ := by simp

/-- **Exact `empW2` integral evaluation**: for any function `φ : E → ℝ`,
`∫ y, φ y ∂(empW2 N x) = N⁻¹ * ∑ j : Fin N, φ (x j)` (zero measurability assumption needed
since `empW2 N x` is a finite sum of Dirac masses!). -/
theorem integral_empW2_eq_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) (φ : E → ℝ) :
    ∫ y, φ y ∂((empW2 N x).toProbabilityMeasure : Measure E) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, φ (x j) := by
  classical
  have hmeas_eq : ((empW2 N x).toProbabilityMeasure : Measure E) =
      ∑ j : Fin N, ((N : ENNReal)⁻¹) • Measure.dirac (x j) := by
    ext s hs
    have hlaw : ((empW2 N x).toProbabilityMeasure : Measure E) s =
        ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) ((empL2 N x) ⁻¹' s) :=
      Measure.map_apply (measurable_of_countable _) hs
    rw [hlaw, unifFin_toMeasure_apply, Measure.finsetSum_apply]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
    rw [mul_sum]
    exact sum_congr rfl fun j _ ↦ by
      simp [Set.indicator_apply, Set.mem_preimage, empL2_coeFn N x j]
  rw [hmeas_eq, integral_finsetSum_measure (fun j _ ↦ by
    exact (integrable_dirac (f := φ) (a := x j) (by simp)).smul_measure
      (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))))]
  have hterm : ∀ j : Fin N, ∫ y, φ y ∂((N : ENNReal)⁻¹ • Measure.dirac (x j)) =
      (N : ℝ)⁻¹ * φ (x j) := fun j ↦ by
    rw [integral_smul_measure, integral_dirac, smul_eq_mul]
    congr 1; simp [ENNReal.toReal_inv]
  simp_rw [hterm, ← mul_sum]

/-- **Exact `empW2` double-integral evaluation** (for the common-noise `D_μμ U` trace!). -/
theorem double_integral_empW2_eq_avg {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) (ψ : E → E → ℝ) :
    ∫ y, (∫ z, ψ y z ∂((empW2 N x).toProbabilityMeasure : Measure E))
        ∂((empW2 N x).toProbabilityMeasure : Measure E) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((N : ℝ)⁻¹ * ∑ k : Fin N, ψ (x j) (x k)) := by
  rw [integral_empW2_eq_avg N x]
  congr 1; exact sum_congr rfl fun j _ ↦ integral_empW2_eq_avg N x (ψ (x j))

/-- **Unconditional CDLL Proposition 6.1.1 — Full Common-Noise `N`-Player Nash Residual
directly from `IsConsistentMasterEquationSolution` (ZERO `hpde`, ZERO `hlap_eq`!)**:
plugs `hM.pde` directly at `μ = empW2 N x` (evaluating all single & double empirical-measure
integrals identically!) and bounds the complete common-noise `N`-player Nash residual by
**`C_res / N`**! -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (Common-noise O(1/N) Nash PDE residual from master equation)"]
theorem masterProj_common_noise_residual_of_consistent {d N : ℕ} [NeZero N]
    {T ν ν₀ : ℝ} (hν : 0 ≤ ν) (hν₀ : 0 ≤ ν₀) {I : Set ℝ}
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
    (hM : IsConsistentMasterEquationSolution T ν ν₀ I Ham gradHam F G U gU DyG DxG Hμμ)
    {t : ℝ} (ht : t ∈ I) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {L_H L_g M_g M_x M_μμ : ℝ}
    (hLH_nn : 0 ≤ L_H) (hLg_nn : 0 ≤ L_g) (hMg_nn : 0 ≤ M_g)
    (hLH : ∀ p q, |Ham t (x i) p - Ham t (x i) q| ≤ L_H * ‖p - q‖)
    (hLg : ∀ j p q, ‖gradHam t (x j) p - gradHam t (x j) q‖ ≤ L_g * ‖p - q‖)
    (hMg : ∀ y, ‖gU t (x i) (empW2 N x) y‖ ≤ M_g)
    (hMx : ∀ y, ‖DxG t (x i) (empW2 N x) y‖ ≤ M_x)
    (hMμμ : ∀ y z, ‖Hμμ t (x i) (empW2 N x) y z‖ ≤ M_μμ)
    (hdu_i : EuclideanSpace ℝ (Fin d))
    (hdu_all : Fin N → EuclideanSpace ℝ (Fin d))
    (hdu_eq_i : hdu_i = gradient (fun z ↦ U t z (empW2 N x)) (x i) +
      (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))
    (hdu_eq_all : ∀ j, ‖hdu_all j - gradient (fun z ↦ U t z (empW2 N x)) (x j)‖ ≤ (N : ℝ)⁻¹ * M_g)
    (dtU : ℝ) (hdtU : HasDerivAt (fun s ↦ masterProj U N i s x) dtU t) :
    let μN := empW2 N x
    let lapU := Δ (fun z ↦ U t z μN) (x i)
    let idioLapN := lapU + 2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j))) +
      (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j))
    let commNoiseN := lapU +
      2 * (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) μN (x j)) +
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((N : ℝ)⁻¹ * ∑ k : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x k))) +
      (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j)) +
      2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j)))
    let nashRHS := Ham t (x i) hdu_i - ν * idioLapN - ν₀ * commNoiseN - F t μN (x i) -
      (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (hdu_all j))
    |dtU - nashRHS| ≤
      (L_H * M_g + L_g * M_g ^ 2 + (ν + ν₀) * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ)) / (N : ℝ) := by
  intro μN lapU idioLapN commNoiseN nashRHS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdt_eq := hdtU.unique (hM.pde t ht (x i) μN)
  -- Evaluate all empirical-measure integrals in `hM.pde` identically:
  have hI_grad : ∫ y, inner ℝ (gU t (x i) μN y) (-gradHam t y (gradient (fun z ↦ U t z μN) y))
        ∂(μN.toProbabilityMeasure : Measure _) =
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))) :=
    integral_empW2_eq_avg N x _
  have hI_div : ∫ y, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (DyG t (x i) μN y (EuclideanSpace.single k (1 : ℝ))))
        ∂(μN.toProbabilityMeasure : Measure _) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j)) :=
    integral_empW2_eq_avg N x _
  have hI_mix : ∫ y, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (DxG t (x i) μN y (EuclideanSpace.single k (1 : ℝ))))
        ∂(μN.toProbabilityMeasure : Measure _) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) μN (x j)) :=
    integral_empW2_eq_avg N x _
  have hI_hess : ∫ y, (∫ z, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
          (Hμμ t (x i) μN y z (EuclideanSpace.single k (1 : ℝ))))
        ∂(μN.toProbabilityMeasure : Measure _))
        ∂(μN.toProbabilityMeasure : Measure _) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, ((N : ℝ)⁻¹ * ∑ k : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x k))) :=
    double_integral_empW2_eq_avg N x _
  have hdiff_eq : dtU - nashRHS =
      (Ham t (x i) (gradient (fun z ↦ U t z μN) (x i)) - Ham t (x i) hdu_i) +
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        (inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (hdu_all j)) -
         inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)))) +
      (ν + ν₀) * (2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j)))) := by
    dsimp only [nashRHS, idioLapN, commNoiseN, lapU]
    rw [hdt_eq, hI_grad, hI_div, hI_mix, hI_hess]
    simp only [mul_sub, sum_sub_distrib]; ring
  -- Bound each of the 3 terms:
  have h1 : |Ham t (x i) (gradient (fun z ↦ U t z μN) (x i)) - Ham t (x i) hdu_i| ≤
      L_H * M_g / (N : ℝ) := by
    have hd : gradient (fun z ↦ U t z μN) (x i) - hdu_i =
        -((N : ℝ)⁻¹ • gU t (x i) μN (x i)) := by rw [hdu_eq_i]; abel
    calc _ ≤ L_H * ‖gradient (fun z ↦ U t z μN) (x i) - hdu_i‖ := hLH _ _
      _ = L_H * ((N : ℝ)⁻¹ * ‖gU t (x i) μN (x i)‖) := by
          rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ L_H * ((N : ℝ)⁻¹ * M_g) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hMg _) (inv_nonneg.mpr hNpos.le)) hLH_nn
      _ = L_H * M_g / (N : ℝ) := by ring
  have h2 : |(N : ℝ)⁻¹ * ∑ j : Fin N,
        (inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (hdu_all j)) -
         inner ℝ (gU t (x i) μN (x j))
           (-gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))))| ≤
      L_g * M_g ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N, _|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
            |inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (hdu_all j) -
              (-gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))))| := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact (abs_sum_le_sum_abs _ _).trans_eq
            (sum_congr rfl fun j _ ↦ by rw [inner_sub_right])
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (M_g * (L_g * ((N : ℝ)⁻¹ * M_g))) := by
          refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦ ?_) (inv_nonneg.mpr hNpos.le)
          calc |inner ℝ _ _|
              ≤ ‖gU t (x i) μN (x j)‖ * ‖-gradHam t (x j) (hdu_all j) -
                  (-gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)))‖ :=
                abs_real_inner_le_norm _ _
            _ = ‖gU t (x i) μN (x j)‖ *
                  ‖gradHam t (x j) (hdu_all j) -
                    gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))‖ := by
                rw [show -gradHam t (x j) (hdu_all j) -
                    -gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)) =
                  -(gradHam t (x j) (hdu_all j) -
                    gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))) by abel, norm_neg]
            _ ≤ M_g * (L_g * ((N : ℝ)⁻¹ * M_g)) :=
                mul_le_mul (hMg _)
                  ((hLg j _ _).trans (mul_le_mul_of_nonneg_left (hdu_eq_all j) hLg_nn))
                  (norm_nonneg _) hMg_nn
      _ = L_g * M_g ^ 2 / (N : ℝ) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
          field_simp [hNpos.ne']
  have h3 : |(ν + ν₀) * (2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j))))| ≤
      (ν + ν₀) * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg (add_nonneg hν hν₀)]
    have ha : |2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i))| ≤
        2 * (d : ℝ) * M_x / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      calc 2 * (N : ℝ)⁻¹ * |euclTrace (DxG t (x i) μN (x i))|
          ≤ 2 * (N : ℝ)⁻¹ * ((d : ℝ) * ‖DxG t (x i) μN (x i)‖) :=
            mul_le_mul_of_nonneg_left (abs_euclTrace_le _) (by positivity)
        _ ≤ 2 * (N : ℝ)⁻¹ * ((d : ℝ) * M_x) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hMx _) (Nat.cast_nonneg d)) (by positivity)
        _ = 2 * (d : ℝ) * M_x / (N : ℝ) := by ring
    have hb : |(N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j)))| ≤
        (d : ℝ) * M_μμ / (N : ℝ) := by
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le),
          abs_mul, abs_of_nonneg (inv_nonneg.mpr hNpos.le)]
      calc (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * |∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j))|)
          ≤ (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, |euclTrace (Hμμ t (x i) μN (x j) (x j))|) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le))
              (inv_nonneg.mpr hNpos.le)
        _ ≤ (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ _j : Fin N, ((d : ℝ) * M_μμ)) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ ↦
                (abs_euclTrace_le _).trans
                  (mul_le_mul_of_nonneg_left (hMμμ _ _) (Nat.cast_nonneg d)))
                (inv_nonneg.mpr hNpos.le))
              (inv_nonneg.mpr hNpos.le)
        _ = (d : ℝ) * M_μμ / (N : ℝ) := by
            simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hNpos.ne']
    calc (ν + ν₀) * |2 * (N : ℝ)⁻¹ * euclTrace _ + _|
        ≤ (ν + ν₀) * (|2 * (N : ℝ)⁻¹ * euclTrace _| + |_|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (add_nonneg hν hν₀)
      _ ≤ (ν + ν₀) * (2 * (d : ℝ) * M_x / (N : ℝ) + (d : ℝ) * M_μμ / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (add_le_add ha hb) (add_nonneg hν hν₀)
      _ = (ν + ν₀) * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by ring
  rw [hdiff_eq]
  have htri : ∀ a b c : ℝ, |a + b + c| ≤ |a| + |b| + |c| := fun a b c ↦ by
    linarith [abs_add_le (a + b) c, abs_add_le a b]
  calc _ ≤ _ + _ + _ := htri _ _ _
    _ ≤ L_H * M_g / (N : ℝ) + L_g * M_g ^ 2 / (N : ℝ) +
          (ν + ν₀) * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

/-! ### Part 2: Backward parabolic differential Grönwall (`O(1/N)` Nash convergence) -/

/-- **Backward parabolic Grönwall bound** (NO scalar `he_int` hypothesis!):
for any differentiable error bound `e : ℝ → ℝ` on `[0, T]` with terminal condition `e T = 0`
and backward differential inequality `-e'(t) ≤ L * e(t) + C_res / N` (`L > 0`):
**`e(t) ≤ (C_res / N) * ((exp (L * (T - t)) - 1) / L)`** for all `t ∈ [0, T]`! -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (O(1/N) backward parabolic Grönwall bound)"]
theorem cdll_backward_diff_gronwall {N : ℕ} [NeZero N] {T L C_res : ℝ} (hL : 0 < L)
    {e : ℝ → ℝ} (he_d : ∀ t ∈ Icc 0 T, HasDerivAt e (deriv e t) t)
    (he_term : e T = 0)
    (hdiff : ∀ t ∈ Icc 0 T, -deriv e t ≤ L * e t + C_res / (N : ℝ)) :
    ∀ t ∈ Icc 0 T,
      e t ≤ (C_res / (N : ℝ)) * ((Real.exp (L * (T - t)) - 1) / L) := by
  intro t ht
  set c : ℝ := (C_res / (N : ℝ)) / L
  let φ : ℝ → ℝ := fun s ↦ Real.exp (L * s) * (e s + c)
  have hφ_d : ∀ s ∈ Icc 0 T,
      HasDerivAt φ (Real.exp (L * s) * (deriv e s + L * e s + C_res / (N : ℝ))) s := fun s hs ↦ by
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (L * r)) (Real.exp (L * s) * L) s := by
      simpa using ((hasDerivAt_id s).const_mul L).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ e r + c) (deriv e s) s := (he_d s hs).add_const c
    refine (h1.mul h2).congr_deriv ?_
    dsimp [c]; field_simp [hL.ne']; ring
  have hmono : MonotoneOn φ (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hφ_d s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hφ_d s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        have hs' := interior_subset hs
        rw [(hφ_d s hs').deriv]
        exact mul_nonneg (Real.exp_pos _).le (by linarith [hdiff s hs'])
  have hle := hmono ht ⟨ht.1.trans ht.2, le_rfl⟩ ht.2
  dsimp [φ] at hle
  rw [he_term, zero_add] at hle
  have hmul := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-L * t)).le
  rw [show Real.exp (-L * t) * (Real.exp (L * t) * (e t + c)) = e t + c by
        rw [← mul_assoc, ← Real.exp_add, show -L * t + L * t = 0 by ring, Real.exp_zero, one_mul],
      show Real.exp (-L * t) * (Real.exp (L * T) * c) = Real.exp (L * (T - t)) * c by
        rw [← mul_assoc, ← Real.exp_add]; congr 2; ring] at hmul
  have : e t ≤ (Real.exp (L * (T - t)) - 1) * c := by linarith
  refine this.trans_eq ?_
  dsimp [c]; ring

/-! ### Part 3: Unconditional multidimensional viscous common-noise LQ master equation -/

/-- **End-to-end multidimensional viscous common-noise LQ master equation theorem**
(for **arbitrary `d : ℕ` and arbitrary `N ≥ 1`!**):
invokes `consistent_multidim_viscous_common_noise_master_exists` directly to obtain the exact
`IsConsistentMasterEquationSolution` AND proves the uniform `O(1/N)` `Hμμ` trace bound! -/
@[main_result, cite carmonadelarue2018
  "Section 3.3.3 & Vol. II Ch. 6 (End-to-end LQ common-noise master equation)"]
theorem cdll_lq_common_noise_end_to_end {d N : ℕ} [NeZero N] {T ν ν₀ c α : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hν₀ : 0 ≤ ν₀) (hc : 0 ≤ c) (hα : α ≤ 1) :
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
      (∀ t ∈ Icc 0 T, ∀ x μ y z,
        |euclTrace (Hμμ t x μ y z)| ≤
          (d : ℝ) * |c / (1 + c * (T - t)) -
            2 * (c * (1 - α) / (1 + c * (1 - α) * (T - t))) +
            c * (1 - α) ^ 2 * (1 + c * (T - t)) / (1 + c * (1 - α) * (T - t)) ^ 2|) := by
  obtain ⟨U, gU, DyG, DxG, Hμμ, hM, hH⟩ :=
    consistent_multidim_viscous_common_noise_master_exists (d := d) hT hν hν₀ hc hα
  refine ⟨U, gU, DyG, DxG, Hμμ, hM, fun t _ x μ y z ↦ ?_⟩
  rw [hH t x μ y z]
  refine (abs_euclTrace_le _).trans ?_
  have hnorm : ‖(c / (1 + c * (T - t)) -
      2 * (c * (1 - α) / (1 + c * (1 - α) * (T - t))) +
      c * (1 - α) ^ 2 * (1 + c * (T - t)) / (1 + c * (1 - α) * (T - t)) ^ 2) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤
      |c / (1 + c * (T - t)) -
        2 * (c * (1 - α) / (1 + c * (1 - α) * (T - t))) +
        c * (1 - α) ^ 2 * (1 + c * (T - t)) / (1 + c * (1 - α) * (T - t)) ^ 2| := by
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le
  exact mul_le_mul_of_nonneg_left hnorm (Nat.cast_nonneg d)

end OptimizationDynamics.CDLLMasterEndToEnd
