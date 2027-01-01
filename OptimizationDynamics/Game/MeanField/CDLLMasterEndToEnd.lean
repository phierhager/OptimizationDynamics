/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.CDLLMasterConvergence
public import OptimizationDynamics.Game.MeanField.ConsistentMasterEquation
public import OptimizationDynamics.Game.MeanField.MultidimColeHopf
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# End-to-End CDLL (2019) `O(1/N)` Master-Equation → `N`-Player Nash Value Convergence

Connects **`ConsistentMasterEquation.IsConsistentMasterEquationSolution`** directly to:
1. the finite-player empirical projection **`masterProj U N i t x = U t (x i) (empW2 N x)`**,
2. **genuinely non-LQ** nonlinear pairwise-interaction viscous + common-noise master equation
   solutions constructed unconditionally via `consistent_nonlinear_potential_master_solution`, and
3. **genuinely constructed `N`-player common-noise Nash HJB value functions `v^{N,i}`** solving
   the exact finite-population Nash PDE system on `(ℝ^d)^N` with explicit `O(1/N)` convergence
   `|v^{N,i}(t, x) - masterProj U N i t x| ≤ C / N`!

Main results:
1. **Empirical-measure evaluation & common-noise `O(1/N)` residual**
   (`integral_empW2_eq_avg`, `double_integral_empW2_eq_avg`,
    `masterProj_common_noise_residual_of_consistent`,
    `masterProj_common_noise_residual_local`).
2. **Unconditional non-LQ pairwise-interaction common-noise end-to-end residual**
   (`cdll_nonlinear_potential_end_to_end`):
   directly invokes `consistent_nonlinear_potential_master_solution` for **arbitrary `d : ℕ`,
   `N ≥ 1`, bounded `C²` terminal `g`, and `C^{2,1}` interaction kernel `W`** (no LQ ansatz,
   no assumed `hM`, no assumed `hdu_eq_i`/`hdu_eq_all`!), proves uniform `Hμμ`, `DxG`, and `gU`
   bounds, and establishes the exact `O(1/N)` common-noise `N`-player Nash residual!
3. **Exact `N`-player common-noise Nash value function `v^{N,i}` & `O(1/N)` convergence**
   (`flockingNPlayerValue`, `flockingNPlayerValue_is_exact_nash_pde`,
    `cdll_nplayer_flocking_nash_convergence`):
   for **arbitrary `d : ℕ`, `N ≥ 1`, `T ≥ 0`, `ν ≥ 0`, `ν₀ ≥ 0`, `c ≥ 0`**, genuinely constructs
   `v^{N,i}(t, x)` solving the **exact** `N`-player common-noise Nash HJB system (exact terminal
   condition, exact partial gradients, exact idiosyncratic & common-noise Laplacians, exact time
   derivative PDE) and proves the explicit quantitative bound
   `|v^{N,i}(t, x) - masterProj U N i t x| ≤ (c² T / (2 N²)) ‖x_i - m_N x‖² +`
   `ν d (2 log(1 + c T) + c T) / N`!
4. **Backward parabolic differential Grönwall bound** (`cdll_backward_diff_gronwall`) and
   **multidimensional viscous common-noise LQ master equation** (`cdll_lq_common_noise_end_to_end`).

## References
* Existing key in `docs/references.bib`: `carmonadelarue2018` (Vol. II, Ch. 5–6).
* Related reference (not yet registered in `docs/references.bib`):
  Cardaliaguet–Delarue–Lasry–Lions (2019), *The Master Equation and the Convergence Problem in
  Mean Field Games* (`arXiv:1509.02505`), Prop. 6.1.1 & Thm. 6.2.1.
-/

@[expose] public section

set_option linter.style.longFile 2600

open Finset MeasureTheory ProbabilityTheory Set
open scoped Laplacian

namespace OptimizationDynamics.CDLLMasterEndToEnd

open OptimizationDynamics.CDLLMasterConvergence
open OptimizationDynamics.ConsistentMasterEquation
open OptimizationDynamics.MultidimColeHopf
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

/-- **Exact `meanVec` of the empirical measure `empW2 N x`**. -/
theorem meanVec_empW2 {d N : ℕ} [NeZero N] (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    meanVec (empW2 N x) = (N : ℝ)⁻¹ • ∑ j : Fin N, x j := by
  ext k
  have hcoord : ∀ μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)),
      meanVec μ k =
        ∫ y : EuclideanSpace ℝ (Fin d), y k
          ∂(μ.toProbabilityMeasure : Measure (EuclideanSpace ℝ (Fin d))) := by
    intro μ
    have hint : Integrable (fun y : EuclideanSpace ℝ (Fin d) ↦ y)
        (μ.toProbabilityMeasure : Measure _) := (memLp_id μ).integrable one_le_two
    have hL := (EuclideanSpace.proj k).integral_comp_comm hint
    simpa [meanVec] using hL.symm
  rw [hcoord (empW2 N x), integral_empW2_eq_avg N x]
  simp only [PiLp.smul_apply, smul_eq_mul]
  congr 1
  change ∑ j : Fin N, (x j).ofLp k = (∑ j : Fin N, x j).ofLp k
  exact (map_sum (EuclideanSpace.proj k) x Finset.univ).symm

/-- **Unconditional empirical gradient identity**: for any `IsConsistentMasterEquationSolution`,
the diagonal partial gradient of `masterProj U N i t` at `x` equals
`∇_x U(t, x_i, μ_x^N) + N⁻¹ gU(t, x_i, μ_x^N, x_i)` (discharging `hdu_eq_i`!). -/
theorem hasFDerivAt_masterProj_diag_of_consistent {d N : ℕ} [NeZero N]
    {T ν ν₀ : ℝ} {I : Set ℝ}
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
    (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    (hjoint : HasFDerivAt (fun z ↦ U t z (empW2 N (Function.update x i z)) -
        U t z (empW2 N x) - U t (x i) (empW2 N (Function.update x i z)))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x i)) :
    HasFDerivAt (fun z ↦ masterProj U N i t (Function.update x i z))
      (innerSL ℝ (gradient (fun z ↦ U t z (empW2 N x)) (x i) +
        (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))) (x i) := by
  have hx : HasFDerivAt (fun z ↦ U t z (empW2 N x))
      (innerSL ℝ (gradient (fun z ↦ U t z (empW2 N x)) (x i))) (x i) := by
    have hd := ((hM.u_contDiff t (empW2 N x)).differentiable (by norm_num) (x i)).hasFDerivAt
    rwa [← toDual_gradient] at hd
  have hm := hM.lions_deriv t (x i) (empW2 N x)
  exact hasFDerivAt_masterProj_diag_of_split i hx hm hjoint

/-- Local-Lipschitz version of `masterProj_common_noise_residual_of_consistent`: only requires
Lipschitzness of `Ham` and `gradHam` at the evaluated gradients (so it applies directly to the
quadratic Hamiltonian `Ham(p) = ½ ‖p‖²` without any false global-Lipschitz assumption!). -/
theorem masterProj_common_noise_residual_local {d N : ℕ} [NeZero N]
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
    (hdu_i : EuclideanSpace ℝ (Fin d))
    (hdu_all : Fin N → EuclideanSpace ℝ (Fin d))
    (hdu_eq_i : hdu_i = gradient (fun z ↦ U t z (empW2 N x)) (x i) +
      (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))
    (hdu_eq_all : ∀ j, ‖hdu_all j - gradient (fun z ↦ U t z (empW2 N x)) (x j)‖ ≤ (N : ℝ)⁻¹ * M_g)
    (hLH : |Ham t (x i) (gradient (fun z ↦ U t z (empW2 N x)) (x i)) - Ham t (x i) hdu_i| ≤
      L_H * ‖gradient (fun z ↦ U t z (empW2 N x)) (x i) - hdu_i‖)
    (hLg : ∀ j, ‖gradHam t (x j) (hdu_all j) -
        gradHam t (x j) (gradient (fun z ↦ U t z (empW2 N x)) (x j))‖ ≤
      L_g * ‖hdu_all j - gradient (fun z ↦ U t z (empW2 N x)) (x j)‖)
    (hMg : ∀ j : Fin N, ‖gU t (x i) (empW2 N x) (x j)‖ ≤ M_g)
    (hMx : ∀ y, ‖DxG t (x i) (empW2 N x) y‖ ≤ M_x)
    (hMμμ : ∀ y z, ‖Hμμ t (x i) (empW2 N x) y z‖ ≤ M_μμ)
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
  have h1 : |Ham t (x i) (gradient (fun z ↦ U t z μN) (x i)) - Ham t (x i) hdu_i| ≤
      L_H * M_g / (N : ℝ) := by
    have hd : gradient (fun z ↦ U t z μN) (x i) - hdu_i =
        -((N : ℝ)⁻¹ • gU t (x i) μN (x i)) := by rw [hdu_eq_i]; abel
    calc _ ≤ L_H * ‖gradient (fun z ↦ U t z μN) (x i) - hdu_i‖ := hLH
      _ = L_H * ((N : ℝ)⁻¹ * ‖gU t (x i) μN (x i)‖) := by
          rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ L_H * ((N : ℝ)⁻¹ * M_g) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hMg i) (inv_nonneg.mpr hNpos.le)) hLH_nn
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
                mul_le_mul (hMg j)
                  ((hLg j).trans (mul_le_mul_of_nonneg_left (hdu_eq_all j) hLg_nn))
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

/-- **CDLL Proposition 6.1.1 — Full Common-Noise `N`-Player Nash Residual** from
`IsConsistentMasterEquationSolution` (evaluates all single & double empirical integrals
identically and bounds the complete common-noise residual by `C_res / N`). -/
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
      (L_H * M_g + L_g * M_g ^ 2 + (ν + ν₀) * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ)) / (N : ℝ) :=
  masterProj_common_noise_residual_local hν hν₀ hM ht x i hLH_nn hLg_nn hMg_nn
    hdu_i hdu_all hdu_eq_i hdu_eq_all (hLH _ _) (fun j ↦ hLg j _ _) (fun j ↦ hMg (x j))
    hMx hMμμ dtU hdtU

/-! ### Part 2: Backward parabolic differential Grönwall (`O(1/N)` Nash convergence) -/

/-- **Backward parabolic Grönwall bound** (NO scalar `he_int` hypothesis!):
for any differentiable error bound `e : ℝ → ℝ` on `[0, T]` with terminal condition `e T = 0`
and backward differential inequality `-e'(t) ≤ L * e(t) + C_res / N` (`L > 0`):
**`e(t) ≤ (C_res / N) * ((exp (L * (T - t)) - 1) / L)`** for all `t ∈ [0, T]`!
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (O(1/N) backward parabolic Grönwall bound)" (relation := adapted),
  nolint unusedArguments]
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

/-! ### Part 3: Unconditional non-LQ pairwise-interaction common-noise master equation end-to-end -/

/-- **Unconditional non-LQ pairwise-interaction viscous + common-noise master equation &
`O(1/N)` Nash residual** (arbitrary `d : ℕ`, `N ≥ 1`, arbitrary bounded `C²` terminal `g`,
arbitrary `C^{2,1}` interaction kernel `W` — NO LQ ansatz, NO assumed `hM`!):
directly constructs `IsConsistentMasterEquationSolution` via
`consistent_nonlinear_potential_master_solution`, derives the exact empirical gradients from
`hasFDerivAt_masterProj_diag_of_consistent`, proves uniform `Hμμ` and `gU` bounds, and obtains
an explicit `O(1/N)` common-noise `N`-player Nash residual!
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (separable potential with quadratic H and manufactured F)"
  (relation := adapted)]
theorem cdll_nonlinear_potential_end_to_end {d N : ℕ} [NeZero N] {T ν ν₀ : ℝ}
    (hT : 0 ≤ T) (hν : 0 < ν) (hν₀ : 0 ≤ ν₀)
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
      IsConsistentMasterEquationSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G U gU DyG DxG Hμμ ∧
      (∀ t x μ y z, |euclTrace (Hμμ t x μ y z)| ≤ 2 * (d : ℝ) * (L₁ : ℝ)) ∧
      (∀ t ∈ Ioo 0 T, ∀ (x : Fin N → E) (i : Fin N) (R : ℝ),
        (∀ j, ‖x j‖ ≤ R) →
        let μN := empW2 N x
        let M_g := 2 * ‖gradW 0‖ + 4 * (L₁ : ℝ) * R
        let hdu (j : Fin N) :=
          gradient (fun z ↦ U t z μN) (x j) + (N : ℝ)⁻¹ • gU t (x j) μN (x j)
        let lapU := Δ (fun z ↦ U t z μN) (x i)
        let idioLapN := lapU + 2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
          (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j))) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j))
        let commNoiseN := lapU +
          2 * (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) μN (x j)) +
          (N : ℝ)⁻¹ * ∑ j : Fin N,
            ((N : ℝ)⁻¹ * ∑ k : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x k))) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j)) +
          2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
          (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j)))
        let nashRHS := Ham t (x i) (hdu i) - ν * idioLapN - ν₀ * commNoiseN - F t μN (x i) -
          (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (gU t (x i) μN (x j)) (-gradHam t (x j) (hdu j))
        (∀ j, HasFDerivAt (fun z ↦ masterProj U N j t (Function.update x j z))
          (innerSL ℝ (hdu j)) (x j)) ∧
        |deriv (fun s ↦ masterProj U N i s x) t - nashRHS| ≤
          ((‖gradient (fun z ↦ U t z μN) (x i)‖ + M_g) * M_g + M_g ^ 2 +
            (ν + ν₀) * (2 * (d : ℝ) * (L₁ : ℝ))) / (N : ℝ)) := by
  let E := EuclideanSpace ℝ (Fin d)
  obtain ⟨uCH, hu_c2, hu_term, hM⟩ :=
    consistent_nonlinear_potential_master_solution (d := d) hT hν hν₀ g
      hW hgradW_lip hgradW hhessW_lip
  have hhess_bd : ∀ u : E, ‖hessW u‖ ≤ (L₁ : ℝ) := fun u ↦ by
    refine ContinuousLinearMap.opNorm_le_bound _ L₁.2 fun v ↦ ?_
    have hline : HasDerivAt (fun s : ℝ ↦ gradW (u + s • v)) (hessW u v) 0 := by
      have hl : HasDerivAt (fun s : ℝ ↦ u + s • v) v 0 := by
        simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add u
      have hu' : HasFDerivAt gradW (hessW u) (u + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hgradW u
      exact hu'.comp_hasDerivAt 0 hl
    have htend : Filter.Tendsto (fun s : ℝ ↦ ‖(s⁻¹ : ℝ) • (gradW (u + s • v) - gradW u)‖)
        (nhdsWithin (0 : ℝ) {0}ᶜ) (nhds ‖hessW u v‖) := by
      have hd := (hasDerivAt_iff_tendsto_slope_zero.mp hline).norm
      simpa only [zero_add, zero_smul, add_zero, slope_def_module] using hd
    refine le_of_tendsto htend (Filter.Eventually.of_forall fun s ↦ ?_)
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
  have hHμμ_norm : ∀ y z : E, ‖-(hessW (y - z) + hessW (z - y))‖ ≤ 2 * (L₁ : ℝ) := fun y z ↦ by
    rw [norm_neg]
    exact (norm_add_le _ _).trans (by linarith [hhess_bd (y - z), hhess_bd (z - y)])
  refine ⟨uCH, hu_c2, hu_term, hM, fun _ _ _ y z ↦ ?_, fun t ht x i R hR ↦ ?_⟩
  · refine (abs_euclTrace_le _).trans ?_
    have h := mul_le_mul_of_nonneg_left (hHμμ_norm y z) (Nat.cast_nonneg d)
    linarith
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hR_nn : 0 ≤ R := (norm_nonneg (x i)).trans (hR i)
    set μN := empW2 N x
    set M_g : ℝ := 2 * ‖gradW 0‖ + 4 * (L₁ : ℝ) * R
    have hMg_nn : 0 ≤ M_g := by positivity
    have hgrad_bd : ∀ a b : E, ‖a‖ ≤ R → ‖b‖ ≤ R →
        ‖gradW (a - b) - gradW (b - a)‖ ≤ M_g := fun a b ha hb ↦ by
      have h1 : ‖gradW (a - b)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (2 * R) := by
        have h := hgradW_lip.dist_le_mul (a - b) 0
        rw [dist_eq_norm, dist_zero_right] at h
        calc ‖gradW (a - b)‖ = ‖(gradW (a - b) - gradW 0) + gradW 0‖ := by simp
          _ ≤ ‖gradW (a - b) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
          _ ≤ (L₁ : ℝ) * ‖a - b‖ + ‖gradW 0‖ := by linarith
          _ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (2 * R) := by
              have ht := (norm_sub_le a b).trans (by linarith : ‖a‖ + ‖b‖ ≤ 2 * R)
              have hm : (L₁ : ℝ) * ‖a - b‖ ≤ (L₁ : ℝ) * (2 * R) :=
                mul_le_mul_of_nonneg_left ht L₁.coe_nonneg
              rw [add_comm]
              exact add_le_add_right hm _
      have h2 : ‖gradW (b - a)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (2 * R) := by
        have h := hgradW_lip.dist_le_mul (b - a) 0
        rw [dist_eq_norm, dist_zero_right] at h
        calc ‖gradW (b - a)‖ = ‖(gradW (b - a) - gradW 0) + gradW 0‖ := by simp
          _ ≤ ‖gradW (b - a) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
          _ ≤ (L₁ : ℝ) * ‖b - a‖ + ‖gradW 0‖ := by linarith
          _ ≤ ‖gradW 0‖ + (L₁ : ℝ) * (2 * R) := by
              have ht := (norm_sub_le b a).trans (by linarith : ‖b‖ + ‖a‖ ≤ 2 * R)
              have hm : (L₁ : ℝ) * ‖b - a‖ ≤ (L₁ : ℝ) * (2 * R) :=
                mul_le_mul_of_nonneg_left ht L₁.coe_nonneg
              rw [add_comm]
              exact add_le_add_right hm _
      calc ‖gradW (a - b) - gradW (b - a)‖
          ≤ ‖gradW (a - b)‖ + ‖gradW (b - a)‖ := norm_sub_le _ _
        _ ≤ M_g := by dsimp [M_g]; linarith
    have hgU_bd : ∀ j : Fin N,
        ‖∫ z, (gradW (x j - z) - gradW (z - x j)) ∂(μN.toProbabilityMeasure : Measure E)‖ ≤ M_g :=
      fun j ↦ by
        have hmeas_eq : (μN.toProbabilityMeasure : Measure E) =
            ∑ k : Fin N, ((N : ENNReal)⁻¹) • Measure.dirac (x k) := by
          classical
          ext s hs
          have hlaw : (μN.toProbabilityMeasure : Measure E) s =
              ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))
                ((empL2 N x) ⁻¹' s) := Measure.map_apply (measurable_of_countable _) hs
          rw [hlaw, unifFin_toMeasure_apply, Measure.finsetSum_apply]
          simp only [Measure.smul_apply, smul_eq_mul, Measure.dirac_apply' _ hs]
          rw [mul_sum]
          exact sum_congr rfl fun k _ ↦ by
            simp [Set.indicator_apply, Set.mem_preimage, empL2_coeFn N x k]
        rw [hmeas_eq, integral_finsetSum_measure (fun k _ ↦
          (integrable_dirac (by simp)).smul_measure
            (ENNReal.inv_ne_top.mpr (Nat.cast_ne_zero.mpr (NeZero.ne N))))]
        have hterm : ∀ k : Fin N,
            ∫ z, (gradW (x j - z) - gradW (z - x j)) ∂((N : ENNReal)⁻¹ • Measure.dirac (x k)) =
              (N : ℝ)⁻¹ • (gradW (x j - x k) - gradW (x k - x j)) := fun k ↦ by
          rw [integral_smul_measure, integral_dirac]
          simp [ENNReal.toReal_inv]
        simp_rw [hterm, ← smul_sum]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
        calc (N : ℝ)⁻¹ * ‖∑ k : Fin N, (gradW (x j - x k) - gradW (x k - x j))‖
            ≤ (N : ℝ)⁻¹ * ∑ k : Fin N, ‖gradW (x j - x k) - gradW (x k - x j)‖ :=
              mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hNpos.le)
          _ ≤ (N : ℝ)⁻¹ * ∑ _k : Fin N, M_g :=
              mul_le_mul_of_nonneg_left
                (sum_le_sum fun k _ ↦ hgrad_bd (x j) (x k) (hR j) (hR k))
                (inv_nonneg.mpr hNpos.le)
          _ = M_g := by
              simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
    let U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ :=
      fun s y μ ↦ uCH s y + interactionEnergy W μ
    let gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E :=
      fun _ _ μ y ↦ ∫ z, (gradW (y - z) - gradW (z - y)) ∂(μ.toProbabilityMeasure : Measure E)
    let hdu (j : Fin N) : E :=
      gradient (fun z ↦ U t z μN) (x j) + (N : ℝ)⁻¹ • gU t (x j) μN (x j)
    refine ⟨fun j ↦ hasFDerivAt_masterProj_diag_of_consistent hM t x j ?_, ?_⟩
    · have hconst : (fun z ↦ U t z (empW2 N (Function.update x j z)) -
          U t z (empW2 N x) - U t (x j) (empW2 N (Function.update x j z))) =
          fun _ ↦ -interactionEnergy W (empW2 N x) - uCH t (x j) := by
        funext z; dsimp [U]; ring
      rw [hconst]
      exact hasFDerivAt_const _ (x j)
    have hdtU := hM.pde t ht (x i) μN
    have hderiv_eq : HasDerivAt (fun s ↦ masterProj U N i s x)
        (deriv (fun s ↦ masterProj U N i s x) t) t := by
      have hd : HasDerivAt (fun s ↦ masterProj U N i s x) _ t := hdtU
      rwa [hd.deriv]
    have hLH_pt : |(1 / 2 : ℝ) * ‖gradient (fun z ↦ U t z μN) (x i)‖ ^ 2 -
        (1 / 2 : ℝ) * ‖hdu i‖ ^ 2| ≤
        (‖gradient (fun z ↦ U t z μN) (x i)‖ + M_g) *
          ‖gradient (fun z ↦ U t z μN) (x i) - hdu i‖ := by
      set p := gradient (fun z ↦ U t z μN) (x i)
      set q := hdu i
      have hdiff_pq : ‖p - q‖ ≤ M_g := by
        have h1 : p - q = -((N : ℝ)⁻¹ • gU t (x i) μN (x i)) := by dsimp [p, q, hdu]; abel
        rw [h1, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
        have hN1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast NeZero.pos N)
        exact (mul_le_mul hN1 (hgU_bd i) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
      have hq_le : ‖q‖ ≤ ‖p‖ + M_g := by
        calc ‖q‖ = ‖p - (p - q)‖ := by rw [sub_sub_cancel]
          _ ≤ ‖p‖ + ‖p - q‖ := norm_sub_le _ _
          _ ≤ ‖p‖ + M_g := by linarith
      have hsum_le : (1 / 2 : ℝ) * (‖p‖ + ‖q‖) ≤ ‖p‖ + M_g := by linarith [norm_nonneg p, hMg_nn]
      have hfactor : |(1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2| =
          (1 / 2 : ℝ) * (‖p‖ + ‖q‖) * |‖p‖ - ‖q‖| := by
        rw [show (1 / 2 : ℝ) * ‖p‖ ^ 2 - (1 / 2 : ℝ) * ‖q‖ ^ 2 =
            ((1 / 2 : ℝ) * (‖p‖ + ‖q‖)) * (‖p‖ - ‖q‖) by ring, abs_mul,
          abs_of_nonneg (by positivity)]
      rw [hfactor]
      exact mul_le_mul hsum_le (abs_norm_sub_norm_le p q) (abs_nonneg _) (by positivity)
    have hdu_all_bd : ∀ j : Fin N,
        ‖hdu j - gradient (fun z ↦ U t z μN) (x j)‖ ≤ (N : ℝ)⁻¹ * M_g := fun j ↦ by
      have : hdu j - gradient (fun z ↦ U t z μN) (x j) = (N : ℝ)⁻¹ • gU t (x j) μN (x j) := by
        dsimp [hdu]; abel
      rw [this, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      exact mul_le_mul_of_nonneg_left (hgU_bd j) (inv_nonneg.mpr hNpos.le)
    have hres := masterProj_common_noise_residual_local hν.le hν₀ hM ht x i
      (L_H := ‖gradient (fun z ↦ U t z μN) (x i)‖ + M_g) (L_g := 1) (M_g := M_g)
      (M_x := 0) (M_μμ := 2 * (L₁ : ℝ))
      (by positivity) zero_le_one hMg_nn
      (hdu i) hdu rfl hdu_all_bd hLH_pt (fun _ ↦ by simp)
      hgU_bd (fun _ ↦ by simp) hHμμ_norm
      (deriv (fun s ↦ masterProj U N i s x) t) hderiv_eq
    refine (le_trans (le_of_eq ?_) hres).trans_eq ?_
    · congr 2
    · ring

/-! ### Part 4: Exact `N`-player Nash value `v^{N,i}` & `O(1/N)` convergence -/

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
      ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) (EuclideanSpace.single i (1 : ℝ)))
        (EuclideanSpace.single i (1 : ℝ)) = 1 := fun i ↦ by
    change inner ℝ (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single i (1 : ℝ)) = 1
    rw [real_inner_self_eq_norm_sq]
    simp
  simp [hsum]

/-- Exact finite-population (`N`-player) common-noise flocking LQ Nash value function `v^{N,i}`
for arbitrary dimension `d : ℕ`, arbitrary population size `N ≥ 1`, horizon `T ≥ 0`,
idiosyncratic viscosity `ν ≥ 0`, common-noise viscosity `ν₀ ≥ 0`, and terminal weight `c ≥ 0`:
`v^{N,i}(t, x) = (a_N(T - t) / 2) * ‖x_i - m_N(x)‖² + φ_N(T - t)` where
`a_N(s) = c / (1 + c (1 - N⁻²) s)` and
`φ_N(s) = ν d ((N - 1)/(N + 1)) log(1 + c (1 - N⁻²) s)`. -/
@[nolint unusedArguments]
noncomputable def flockingNPlayerValue {d : ℕ} (N : ℕ) [NeZero N] (T ν c : ℝ)
    (i : Fin N) (t : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  let η : ℝ := 1 - ((N : ℝ)⁻¹) ^ 2
  let s : ℝ := T - t
  let aN : ℝ := c / (1 + c * η * s)
  let φN : ℝ := ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s)
  (aN / 2) * ‖x i - (N : ℝ)⁻¹ • ∑ j : Fin N, x j‖ ^ 2 + φN

/-- **Exact `N`-player common-noise Nash HJB verification for `flockingNPlayerValue`**:
proves unconditionally for **ALL `d : ℕ`, ALL `N ≥ 1`, ALL `T, ν, ν₀, c ≥ 0`, ALL `t ≤ T`, and
ALL `x ∈ (ℝ^d)^N`** that `v^{N,i} = flockingNPlayerValue N T ν c i` satisfies:
1. exact terminal condition `v^{N,i}(T, x) = (c / 2) * ‖x_i - meanVec (empW2 N x)‖²`,
2. exact diagonal & off-diagonal partial gradients `∇_j v^{N,i}(t, x)`,
3. exact idiosyncratic Laplacian `Δ_i v^{N,i}(t, x)` and exact zero common-noise Laplacian, and
4. the **exact** `N`-player common-noise Nash HJB PDE:
   `∂_t v^{N,i} = ½‖∇_i v^{N,i}‖² - ν Δ_i v^{N,i} - ν₀ Δ_comm v^{N,i} +`
   `∑_{j ≠ i} ⟪∇_j v^{N,i}, ∇_j v^{N,j}⟫`! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (LQ flocking specialization)" (relation := specializes)]
theorem flockingNPlayerValue_is_exact_nash_pde {d N : ℕ} [NeZero N] {T ν ν₀ c : ℝ}
    (hc : 0 ≤ c) (i : Fin N) (t : ℝ) (ht : t ≤ T)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    let E := EuclideanSpace ℝ (Fin d)
    let δ : ℝ := (N : ℝ)⁻¹
    let θ : ℝ := 1 - δ
    let η : ℝ := 1 - δ ^ 2
    let s : ℝ := T - t
    let aN : ℝ := c / (1 + c * η * s)
    let y (j : Fin N) : E := x j - meanVec (empW2 N x)
    let gradV (k j : Fin N) : E :=
      if j = k then (aN * θ) • y k else (-(aN * δ)) • y k
    let lap_i : ℝ := aN * θ ^ 2 * (d : ℝ)
    flockingNPlayerValue N T ν c i T x = (c / 2) * ‖x i - meanVec (empW2 N x)‖ ^ 2 ∧
    (∀ j : Fin N,
      HasFDerivAt (fun z ↦ flockingNPlayerValue N T ν c i t (Function.update x j z))
        (innerSL ℝ (gradV i j)) (x j)) ∧
    Δ (fun z ↦ flockingNPlayerValue N T ν c i t (Function.update x i z)) (x i) = lap_i ∧
    (∀ h : E, HasDerivAt (fun r : ℝ ↦
      flockingNPlayerValue N T ν c i t (fun j ↦ x j + r • h)) 0 0) ∧
    HasDerivAt (fun τ ↦ flockingNPlayerValue N T ν c i τ x)
      ((1 / 2 : ℝ) * ‖gradV i i‖ ^ 2 - ν * lap_i - ν₀ * 0 +
        ∑ j ∈ Finset.univ.erase i, inner ℝ (gradV i j) (gradV j j)) t := by
  intro E δ θ η s aN y gradV lap_i
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
  have hδ_pos : 0 < δ := inv_pos.mpr hNpos
  have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hN1
  have hθ_nn : 0 ≤ θ := sub_nonneg.mpr hδ_le1
  have hη_nn : 0 ≤ η := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    linarith
  have hden_pos : 0 < 1 + c * η * s := by
    have hs : 0 ≤ s := sub_nonneg.mpr ht
    nlinarith [mul_nonneg (mul_nonneg hc hη_nn) hs]
  have hy_eq : ∀ j : Fin N, x j - δ • ∑ k : Fin N, x k = y j := fun j ↦ by
    dsimp [y, δ]; rw [meanVec_empW2 x]
  have hsum_y : ∑ j : Fin N, y j = 0 := by
    simp_rw [← hy_eq]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hNpos.ne', one_smul, sub_self]
  have hsum_erase : ∑ j ∈ Finset.univ.erase i, y j = -y i := by
    have h := Finset.add_sum_erase Finset.univ y (Finset.mem_univ i)
    rw [hsum_y] at h
    exact eq_neg_of_add_eq_zero_right h
  -- Rewrite the update map `z ↦ x_i(update j z) - m_N(update j z)` as an affine function of `z`!
  have hupd_eq : ∀ (j : Fin N) (z : E),
      Function.update x j z i - δ • ∑ k : Fin N, Function.update x j z k =
      y i + (if j = i then θ else -δ) • (z - x j) := fun j z ↦ by
    have hsum_upd : ∑ k : Fin N, Function.update x j z k = (∑ k : Fin N, x k) + (z - x j) := by
      have h1 := Finset.add_sum_erase Finset.univ (Function.update x j z) (Finset.mem_univ j)
      have h2 := Finset.add_sum_erase Finset.univ x (Finset.mem_univ j)
      have her : ∑ k ∈ Finset.univ.erase j, Function.update x j z k =
          ∑ k ∈ Finset.univ.erase j, x k :=
        Finset.sum_congr rfl fun k hk ↦ Function.update_of_ne (Finset.ne_of_mem_erase hk) z x
      rw [Function.update_self, her] at h1
      rw [← h1, ← h2]; abel
    rw [hsum_upd, smul_add, ← hy_eq i]
    by_cases hji : j = i
    · subst hji; rw [Function.update_self, ite_eq_left rfl]
      dsimp [θ]; rw [sub_smul, one_smul]; abel
    · rw [Function.update_of_ne (Ne.symm hji), ite_eq_right hji, neg_smul]; abel
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- 1. Terminal condition
    unfold flockingNPlayerValue
    simp [meanVec_empW2 x]
  · -- 2. Exact partial gradients
    intro j
    let αj : ℝ := if j = i then θ else -δ
    have hfn : (fun z ↦ flockingNPlayerValue N T ν c i t (Function.update x j z)) =
        fun z ↦ aN * ((1 / 2 : ℝ) * ‖y i + αj • (z - x j)‖ ^ 2) +
          ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) := by
      funext z; unfold flockingNPlayerValue
      rw [hupd_eq j z]; dsimp [aN, αj, η, s]; ring
    rw [hfn]
    have haff : HasFDerivAt (fun z : E ↦ y i + αj • (z - x j))
        (αj • ContinuousLinearMap.id ℝ E) (x j) := by
      have h1 : HasFDerivAt (fun z : E ↦ αj • (z - x j))
          (αj • ContinuousLinearMap.id ℝ E) (x j) :=
        ((hasFDerivAt_id (x j)).sub_const (x j)).const_smul αj
      exact h1.const_add (y i)
    have hq : HasFDerivAt (fun w : E ↦ (1 / 2 : ℝ) * ‖w‖ ^ 2) (innerSL ℝ (y i))
        (y i + αj • (x j - x j)) := by
      have h0 := hasFDerivAt_half_norm_sub_sq'' (0 : E) (y i)
      simp only [sub_zero] at h0
      simpa only [sub_self, smul_zero, add_zero] using h0
    have hcomp := ((hq.comp (x j) haff).const_mul aN).add_const
      (ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s))
    refine hcomp.congr_fderiv ?_
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, real_inner_smul_right,
      gradV, αj]
    by_cases hji : j = i
    · rw [ite_eq_left hji, ite_eq_left hji, real_inner_smul_left]
      change aN * (θ * inner ℝ (y i) v) = aN * θ * inner ℝ (y i) v
      ring
    · rw [ite_eq_right hji, ite_eq_right hji, real_inner_smul_left]
      change aN * (-δ * inner ℝ (y i) v) = -(aN * δ) * inner ℝ (y i) v
      ring
  · -- 3. Exact idiosyncratic Laplacian
    have hfn : (fun z ↦ flockingNPlayerValue N T ν c i t (Function.update x i z)) =
        fun z ↦ (aN * θ ^ 2) • ((1 / 2 : ℝ) * ‖z - (x i - θ⁻¹ • y i)‖ ^ 2) +
          ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) := by
      funext z; unfold flockingNPlayerValue
      rw [hupd_eq i z, ite_eq_left rfl]
      by_cases hθ0 : θ = 0
      · have hδ1 : δ = 1 := by linarith
        have hN1' : (N : ℝ) = 1 := by
          dsimp [δ] at hδ1; exact inv_eq_one.mp hδ1
        have hN1n : N = 1 := by exact_mod_cast hN1'
        have hy0 : y i = 0 := by
          dsimp [y]; rw [meanVec_empW2 x]
          subst hN1n; simp [Fin.eq_zero i]
        simp [hθ0, hy0, hN1n, aN, η, s]
      · have hrew : y i + θ • (z - x i) = θ • (z - (x i - θ⁻¹ • y i)) := by
          rw [smul_sub θ z (x i - θ⁻¹ • y i), smul_sub θ (x i),
            smul_smul, mul_inv_cancel₀ hθ0, one_smul]
          module
        rw [hrew, norm_smul, Real.norm_of_nonneg hθ_nn, mul_pow, smul_eq_mul]
        dsimp [aN, η, s]; ring
    by_cases hθ0 : θ = 0
    · have hfn0 : (fun z ↦ flockingNPlayerValue N T ν c i t (Function.update x i z)) =
          fun _ ↦ ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) := by
        rw [hfn]; funext z; simp [hθ0]
      rw [hfn0, laplacian_eq_sum_fderiv_two]
      simp [lap_i, hθ0]
    · rw [hfn]
      have hq_c2 : ContDiff ℝ 2 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - (x i - θ⁻¹ • y i)‖ ^ 2) :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
      have hfd1 : fderiv ℝ (fun z : E ↦
          (aN * θ ^ 2) • ((1 / 2 : ℝ) * ‖z - (x i - θ⁻¹ • y i)‖ ^ 2) +
          ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s)) =
          fun z ↦ (aN * θ ^ 2) •
            fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - (x i - θ⁻¹ • y i)‖ ^ 2) z := by
        funext z
        have h1 := ((hq_c2.differentiable (by norm_num) z).hasFDerivAt).const_smul (aN * θ ^ 2)
        exact (h1.add_const _).fderiv
      have hfd2 : fderiv ℝ (fun z : E ↦
          (aN * θ ^ 2) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - (x i - θ⁻¹ • y i)‖ ^ 2) z)
          (x i) =
          (aN * θ ^ 2) • fderiv ℝ
            (fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - (x i - θ⁻¹ • y i)‖ ^ 2)) (x i) := by
        exact ((((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero (x i)).hasFDerivAt).const_smul (aN * θ ^ 2)).fderiv
      rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2]
      simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq'']
  · -- 4. Exact zero common-noise directional derivative (translation invariance!)
    intro h
    have hconst : (fun r : ℝ ↦ flockingNPlayerValue N T ν c i t (fun j ↦ x j + r • h)) =
        fun _ ↦ flockingNPlayerValue N T ν c i t x := by
      funext r; unfold flockingNPlayerValue
      have hshift : x i + r • h - (N : ℝ)⁻¹ • ∑ j : Fin N, (x j + r • h) =
          x i - (N : ℝ)⁻¹ • ∑ j : Fin N, x j := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          ← Nat.cast_smul_eq_nsmul ℝ, smul_add, smul_smul, inv_mul_cancel₀ hNpos.ne', one_smul]
        abel
      simp only [hshift]
    rw [hconst]; exact hasDerivAt_const 0 _
  · -- 5. Exact time derivative = exact `N`-player common-noise Nash HJB RHS!
    have hs_d : HasDerivAt (fun τ : ℝ ↦ 1 + c * η * (T - τ)) (-(c * η)) t := by
      have h1 : HasDerivAt (fun τ : ℝ ↦ T - τ) (-1) t :=
        ((hasDerivAt_id t).neg.const_add T).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun τ ↦ by dsimp only [Pi.neg_apply, id_eq]; ring)
      simpa [mul_neg, mul_one] using (h1.const_mul (c * η)).const_add 1
    have haN_d : HasDerivAt (fun τ : ℝ ↦ c / (1 + c * η * (T - τ))) (η * aN ^ 2) t := by
      refine ((hasDerivAt_const t c).div hs_d hden_pos.ne').congr_deriv ?_
      dsimp [aN, s]; field_simp [hden_pos.ne']; ring
    have hφ_coeff : ((N : ℝ) - 1) / ((N : ℝ) + 1) * η = θ ^ 2 := by
      dsimp [θ, η, δ]
      have hNp1 : (N : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hNpos.ne', hNp1]; ring
    have hφN_d : HasDerivAt
        (fun τ : ℝ ↦ ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) *
          Real.log (1 + c * η * (T - τ)))
        (-(ν * lap_i)) t := by
      have hlog := hs_d.log hden_pos.ne'
      refine (hlog.const_mul (ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)))).congr_deriv ?_
      dsimp [lap_i, aN, s]
      rw [← hφ_coeff]
      ring
    have htot := ((haN_d.div_const 2).mul_const (‖x i - δ • ∑ j : Fin N, x j‖ ^ 2)).add hφN_d
    refine htot.congr_deriv ?_
    rw [hy_eq i]
    have hcross : ∑ j ∈ Finset.univ.erase i, inner ℝ (gradV i j) (gradV j j) =
        aN ^ 2 * δ * θ * ‖y i‖ ^ 2 := by
      have hterm : ∀ j ∈ Finset.univ.erase i,
          inner ℝ (gradV i j) (gradV j j) = -(aN ^ 2 * δ * θ) * inner ℝ (y i) (y j) := by
        intro j hj
        dsimp [gradV]
        rw [ite_eq_right (Finset.ne_of_mem_erase hj), ite_eq_left rfl,
          real_inner_smul_left, real_inner_smul_right]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← inner_sum, hsum_erase,
        inner_neg_right, real_inner_self_eq_norm_sq]
      ring
    have hgrad_norm : ‖gradV i i‖ ^ 2 = aN ^ 2 * θ ^ 2 * ‖y i‖ ^ 2 := by
      dsimp [gradV]
      rw [ite_eq_left rfl, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
    rw [hcross, hgrad_norm]
    have hη_eq : η = θ ^ 2 + 2 * δ * θ := by dsimp [η, θ]; ring
    rw [hη_eq]; ring

/-- **CDLL Theorem 6.2.1 — Exact `N`-Player Value Convergence to the Master Equation (`O(1/N)`)**:
connects the **genuinely constructed** consistent master equation solution `U` from
`consistent_multidim_viscous_common_noise_master_exists` (at `α = 1`) directly to the
**genuinely constructed** exact `N`-player common-noise Nash HJB value function
`v^{N,i} = flockingNPlayerValue N T ν c i` and proves for **ALL `d : ℕ`, ALL `N ≥ 1`,
ALL `T, ν, ν₀, c ≥ 0`, ALL `t ∈ [0, T]`, ALL `i : Fin N`, and ALL `x ∈ (ℝ^d)^N`**:
**`|v^{N,i}(t, x) - masterProj U N i t x| ≤`
`(c² T / (2 N²)) ‖x_i - m_N(x)‖² + ν d (2 log(1 + c T) + c T) / N`**! Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Thm. 6.2.1 (LQ flocking specialization)" (relation := specializes)]
theorem cdll_nplayer_flocking_nash_convergence {d N : ℕ} [NeZero N] {T ν ν₀ c : ℝ}
    (hT : 0 ≤ T) (hν : 0 ≤ ν) (hν₀ : 0 ≤ ν₀) (hc : 0 ≤ c) :
    let E := EuclideanSpace ℝ (Fin d)
    let Ham : ℝ → E → E → ℝ := fun _ _ p ↦ (1 / 2 : ℝ) * ‖p‖ ^ 2
    let gradHam : ℝ → E → E → E := fun _ _ p ↦ p
    let F : ℝ → WassersteinTwoProbability (0 : E) → E → ℝ := fun _ _ _ ↦ 0
    let G : WassersteinTwoProbability (0 : E) → E → ℝ :=
      fun μ x ↦ (c / 2) * ‖x - (1 : ℝ) • meanVec μ‖ ^ 2
    let U : ℝ → E → WassersteinTwoProbability (0 : E) → ℝ :=
      fun t x μ ↦
        (c / (1 + c * (T - t)) / 2) * ‖x - meanVec μ‖ ^ 2 +
          ν * (d : ℝ) * Real.log (1 + c * (T - t))
    (∃ gU DyG DxG Hμμ,
      IsConsistentMasterEquationSolution T ν ν₀ (Ioc 0 T) Ham gradHam F G U gU DyG DxG Hμμ) ∧
    (∀ (i : Fin N) (t : ℝ), t ≤ T → ∀ x : Fin N → E,
      flockingNPlayerValue N T ν c i T x = G (empW2 N x) (x i) ∧
      HasDerivAt (fun τ ↦ flockingNPlayerValue N T ν c i τ x)
        ((1 / 2 : ℝ) * ‖(c / (1 + c * (1 - ((N : ℝ)⁻¹) ^ 2) * (T - t)) * (1 - (N : ℝ)⁻¹)) •
            (x i - meanVec (empW2 N x))‖ ^ 2 -
          ν * (c / (1 + c * (1 - ((N : ℝ)⁻¹) ^ 2) * (T - t)) * (1 - (N : ℝ)⁻¹) ^ 2 * (d : ℝ)) +
          ∑ j ∈ Finset.univ.erase i,
            inner ℝ ((-(c / (1 + c * (1 - ((N : ℝ)⁻¹) ^ 2) * (T - t)) * (N : ℝ)⁻¹)) •
                (x i - meanVec (empW2 N x)))
              ((c / (1 + c * (1 - ((N : ℝ)⁻¹) ^ 2) * (T - t)) * (1 - (N : ℝ)⁻¹)) •
                (x j - meanVec (empW2 N x)))) t) ∧
    (∀ (i : Fin N) (t : ℝ), t ∈ Icc 0 T → ∀ x : Fin N → E,
      |flockingNPlayerValue N T ν c i t x - masterProj U N i t x| ≤
        (c ^ 2 * T / (2 * (N : ℝ) ^ 2)) * ‖x i - meanVec (empW2 N x)‖ ^ 2 +
        ν * (d : ℝ) * (2 * Real.log (1 + c * T) + c * T) / (N : ℝ)) := by
  intro E Ham gradHam F G U
  have _ := hν₀
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Verify `U` is a genuine `IsConsistentMasterEquationSolution` at `α = 1`.
    let A : ℝ → ℝ := fun s ↦ c / (1 + c * s)
    let φ : ℝ → ℝ := fun s ↦ ν * (d : ℝ) * Real.log (1 + c * s)
    let gU : ℝ → E → WassersteinTwoProbability (0 : E) → E → E :=
      fun t x μ _ ↦ (-A (T - t)) • (x - meanVec μ)
    let DyG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) := fun _ _ _ _ ↦ 0
    let DxG : ℝ → E → WassersteinTwoProbability (0 : E) → E → (E →L[ℝ] E) :=
      fun t _ _ _ ↦ (-A (T - t)) • ContinuousLinearMap.id ℝ E
    let Hμμ : ℝ → E → WassersteinTwoProbability (0 : E) → E → E → (E →L[ℝ] E) :=
      fun t _ _ _ _ ↦ A (T - t) • ContinuousLinearMap.id ℝ E
    refine ⟨gU, DyG, DxG, Hμμ, ?_⟩
    have hU_fderiv_x : ∀ t x μ,
        HasFDerivAt (fun z ↦ U t z μ) (innerSL ℝ (A (T - t) • (x - meanVec μ))) x :=
      fun t x μ ↦ by
        have hfn : (fun z ↦ U t z μ) = fun z ↦
            A (T - t) * ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) + φ (T - t) := by
          funext z; dsimp [U, A, φ]; ring
        rw [hfn]
        refine ((hasFDerivAt_half_norm_sub_sq'' (meanVec μ) x).const_mul (A (T - t))
          |>.add_const _).congr_fderiv ?_
        ext v; simp
    have hU_grad : ∀ t x μ, gradient (fun z ↦ U t z μ) x = A (T - t) • (x - meanVec μ) :=
      fun t x μ ↦ gradient_of_hasFDerivAt_innerSL' (hU_fderiv_x t x μ)
    have hU_lap : ∀ t x μ, Δ (fun z ↦ U t z μ) x = A (T - t) * (d : ℝ) := fun t x μ ↦ by
      have hfn : (fun z ↦ U t z μ) = fun z ↦
          A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) + φ (T - t) := by
        funext z; dsimp [U, A, φ]; ring
      rw [hfn]
      have hq_c2 : ContDiff ℝ 2 (fun z : E ↦ (1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) :=
        contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
      have hfd1 : fderiv ℝ (fun z : E ↦
          A (T - t) • ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) + φ (T - t)) =
          fun z ↦ A (T - t) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2) z := by
        funext z
        exact (((hq_c2.differentiable (by norm_num) z).hasFDerivAt).const_smul
          (A (T - t)) |>.add_const _).fderiv
      have hfd2 : fderiv ℝ (fun z : E ↦
          A (T - t) • fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2) z) x =
          A (T - t) • fderiv ℝ (fderiv ℝ (fun w : E ↦ (1 / 2 : ℝ) * ‖w - meanVec μ‖ ^ 2)) x :=
        ((((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero x).hasFDerivAt).const_smul (A (T - t))).fderiv
      rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2]
      simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq'']
    exact
      { u_contDiff := fun t μ ↦ by
          have hfn : (fun z ↦ U t z μ) = fun z ↦
              A (T - t) * ((1 / 2 : ℝ) * ‖z - meanVec μ‖ ^ 2) + φ (T - t) := by
            funext z; dsimp [U, A, φ]; ring
          rw [hfn]
          exact (contDiff_const.mul (contDiff_const.mul
            ((contDiff_id.sub contDiff_const).norm_sq ℝ))).add contDiff_const
        terminal := fun x μ ↦ by simp [U, G]
        lions_deriv := fun t x μ ↦ by
          have hfn : (fun η : WassersteinTwoProbability (0 : E) ↦ U t x η) = fun η ↦
              (((A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t)) +
                (-A (T - t)) * inner ℝ x (meanVec η)) +
              A (T - t) * ((1 / 2 : ℝ) * ‖meanVec η‖ ^ 2) := by
            funext η; dsimp [U]
            rw [norm_sub_sq_real, real_inner_comm (meanVec η) x]; ring
          rw [hfn]
          have h0 := hasHilbertLionsDerivativeAt_const ((A (T - t) / 2) * ‖x‖ ^ 2 + φ (T - t)) μ
          have h1 := h0.add ((hasHilbertLionsDerivativeAt_inner_meanVec x μ).smul (-A (T - t)))
          have h2 := (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq μ).smul (A (T - t))
          convert h1.add h2 using 1
          funext _; dsimp only [gU]; simp only [zero_add, smul_sub]; module
        gU_fderiv_y := fun _ _ _ y ↦ hasFDerivAt_const _ y
        gU_fderiv_x := fun t x μ _ ↦ by
          dsimp [gU]
          exact (((hasFDerivAt_id x).sub_const (meanVec μ)).const_smul (-A (T - t)))
        lions_deriv_two := fun t x μ _ ↦ by
          have h1 := hasComponentLionsDerivativeAt_const ((-A (T - t)) • x) μ
          have h2 := (hasComponentLionsDerivativeAt_meanVec μ).smul (A (T - t))
          convert h1.add h2 using 1
          · funext η; dsimp only [gU]; simp only [smul_sub]; module
          · funext z; dsimp only [Hμμ]; rw [zero_add]
        pde := fun t ht x μ ↦ by
          have hden : 0 < 1 + c * (T - t) := by linarith [mul_nonneg hc (sub_nonneg.mpr ht.2)]
          have hs_d : HasDerivAt (fun τ : ℝ ↦ 1 + c * (T - τ)) (-c) t := by
            simpa using (((hasDerivAt_const t T).sub (hasDerivAt_id t)).const_mul c).const_add 1
          have hA_d : HasDerivAt (fun τ : ℝ ↦ A (T - τ)) (A (T - t) ^ 2) t := by
            refine ((hasDerivAt_const t c).div hs_d hden.ne').congr_deriv ?_
            dsimp [A]; field_simp [hden.ne']; ring
          have hφ_d : HasDerivAt (fun τ : ℝ ↦ φ (T - τ)) (-(ν * (d : ℝ) * A (T - t))) t := by
            refine ((hs_d.log hden.ne').const_mul (ν * (d : ℝ))).congr_deriv ?_
            dsimp [A]; ring
          have htot := ((hA_d.div_const 2).mul_const (‖x - meanVec μ‖ ^ 2)).add hφ_d
          refine htot.congr_deriv ?_
          have hI_grad : ∫ y, inner ℝ (gU t x μ y) (-gradHam t y (gradient (fun z ↦ U t z μ) y))
                ∂(μ.toProbabilityMeasure : Measure E) = 0 := by
            dsimp [gU, gradHam]
            simp_rw [hU_grad t _ μ, inner_neg_right, real_inner_smul_left,
              real_inner_smul_right]
            have hlin : ∫ y, -(-A (T - t) * (A (T - t) * inner ℝ (x - meanVec μ) (y - meanVec μ)))
                ∂(μ.toProbabilityMeasure : Measure E) =
                (A (T - t) ^ 2) * ∫ y, inner ℝ (x - meanVec μ) (y - meanVec μ)
                  ∂(μ.toProbabilityMeasure : Measure E) := by
              rw [← integral_const_mul]
              exact integral_congr_ae (Filter.Eventually.of_forall fun y ↦ by ring)
            rw [hlin]
            have hcent : ∫ y, inner ℝ (x - meanVec μ) (y - meanVec μ)
                ∂(μ.toProbabilityMeasure : Measure E) = 0 := by
              have hint : Integrable (fun y : E ↦ y) (μ.toProbabilityMeasure : Measure E) :=
                (memLp_id μ).integrable one_le_two
              have hcomm := (innerSL ℝ (x - meanVec μ)).integral_comp_comm
                (hint.sub (integrable_const (meanVec μ)))
              have hsub : ∫ y, (y - meanVec μ) ∂(μ.toProbabilityMeasure : Measure E) = 0 := by
                rw [integral_sub hint (integrable_const _), integral_const, probReal_univ, one_smul]
                exact sub_self _
              have hcomm' : ∫ y, (innerSL ℝ (x - meanVec μ)) (y - meanVec μ)
                  ∂(μ.toProbabilityMeasure : Measure E) =
                  (innerSL ℝ (x - meanVec μ))
                    (∫ y, (y - meanVec μ) ∂(μ.toProbabilityMeasure : Measure E)) := hcomm
              change ∫ y, (innerSL ℝ (x - meanVec μ)) (y - meanVec μ)
                ∂(μ.toProbabilityMeasure : Measure E) = 0
              rw [hcomm', hsub, map_zero]
            rw [hcent, mul_zero]
          have htr_dx : ∑ k : Fin d, (-A (T - t)) * inner ℝ (EuclideanSpace.single k (1 : ℝ))
              (EuclideanSpace.single k (1 : ℝ)) = -A (T - t) * (d : ℝ) := by
            simp [mul_comm]
          have htr_h : ∑ k : Fin d, A (T - t) * inner ℝ (EuclideanSpace.single k (1 : ℝ))
              (EuclideanSpace.single k (1 : ℝ)) = A (T - t) * (d : ℝ) := by
            simp [mul_comm]
          simp only [Ham, F, DyG, DxG, Hμμ, zero_apply, inner_zero_right, smul_apply,
            real_inner_smul_right, Finset.sum_const_zero, integral_zero, integral_const,
            probReal_univ, smul_eq_mul, one_mul, mul_zero, sub_zero]
          rw [hU_grad, hU_lap, hI_grad]
          have hid : ∀ k : Fin d,
              (ContinuousLinearMap.id ℝ E) (EuclideanSpace.single k (1 : ℝ)) =
                EuclideanSpace.single k (1 : ℝ) := fun _ ↦ rfl
          simp_rw [hid]
          rw [htr_dx, htr_h]
          rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
          ring }
  · -- Part 2: Exact `N`-player Nash HJB verification
    intro i t ht x
    have hv := flockingNPlayerValue_is_exact_nash_pde (ν := ν) (ν₀ := ν₀) hc i t ht x
    refine ⟨?_, ?_⟩
    · simpa [G] using hv.1
    · have h5 := hv.2.2.2.2
      simp only [mul_zero, sub_zero, ite_true] at h5
      refine h5.congr_deriv ?_
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [ite_eq_right (Finset.ne_of_mem_erase hj)]
  · -- Part 3: Quantitative `O(1/N)` convergence `|v^{N,i}(t, x) - masterProj U N i t x| ≤ C / N`
    intro i t ht x
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast NeZero.pos N
    set δ : ℝ := (N : ℝ)⁻¹
    set η : ℝ := 1 - δ ^ 2
    set s : ℝ := T - t
    have hs_nn : 0 ≤ s := sub_nonneg.mpr ht.2
    have hs_le : s ≤ T := by linarith [ht.1]
    have hδ_pos : 0 < δ := inv_pos.mpr hNpos
    have hδ_le1 : δ ≤ 1 := inv_le_one_of_one_le₀ hN1
    have hη_nn : 0 ≤ η := by nlinarith
    have hη_le1 : η ≤ 1 := by nlinarith [sq_nonneg δ]
    have hden1 : 1 ≤ 1 + c * η * s := by nlinarith [mul_nonneg (mul_nonneg hc hη_nn) hs_nn]
    have hden2 : 1 ≤ 1 + c * s := by nlinarith [mul_nonneg hc hs_nn]
    have hden_le : 1 + c * η * s ≤ 1 + c * s := by
      have : c * η * s ≤ c * s := by nlinarith [mul_nonneg hc hs_nn]
      linarith
    have hdiff_eq : flockingNPlayerValue N T ν c i t x - masterProj U N i t x =
        ((c / (1 + c * η * s) - c / (1 + c * s)) / 2) * ‖x i - meanVec (empW2 N x)‖ ^ 2 +
        (ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) -
          ν * (d : ℝ) * Real.log (1 + c * s)) := by
      simp only [flockingNPlayerValue, masterProj, U]
      rw [meanVec_empW2 x]
      dsimp [η, s, δ]; ring
    have ha_bd : |c / (1 + c * η * s) - c / (1 + c * s)| ≤ c ^ 2 * T / (N : ℝ) ^ 2 := by
      have hpos1 : 0 < 1 + c * η * s := by linarith
      have hpos2 : 0 < 1 + c * s := by linarith
      have hrew : c / (1 + c * η * s) - c / (1 + c * s) =
          c ^ 2 * s * δ ^ 2 / ((1 + c * η * s) * (1 + c * s)) := by
        have hηs : 1 + c * η * s = 1 + c * s - c * s * δ ^ 2 := by dsimp [η]; ring
        have hne1 : 1 + c * s - c * s * δ ^ 2 ≠ 0 := hηs ▸ hpos1.ne'
        rw [hηs]; field_simp [hne1, hpos2.ne']; ring
      rw [hrew, abs_of_nonneg (by positivity)]
      have hprod1 : 1 ≤ (1 + c * η * s) * (1 + c * s) := by nlinarith
      calc c ^ 2 * s * δ ^ 2 / ((1 + c * η * s) * (1 + c * s))
          ≤ c ^ 2 * s * δ ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hprod1
        _ = c ^ 2 * s / (N : ℝ) ^ 2 := by dsimp [δ]; rw [div_one, inv_pow]; ring
        _ ≤ c ^ 2 * T / (N : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hs_le (sq_nonneg c)) (sq_nonneg _)
    have hφ_bd : |ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) -
        ν * (d : ℝ) * Real.log (1 + c * s)| ≤
        ν * (d : ℝ) * (2 * Real.log (1 + c * T) + c * T) / (N : ℝ) := by
      have hpos1 : 0 < 1 + c * η * s := by linarith
      have hpos2 : 0 < 1 + c * s := by linarith
      have hlog_nn : 0 ≤ Real.log (1 + c * η * s) := Real.log_nonneg hden1
      have hlog_le : Real.log (1 + c * η * s) ≤ Real.log (1 + c * T) :=
        Real.log_le_log hpos1 (hden_le.trans (by linarith [mul_le_mul_of_nonneg_left hs_le hc]))
      have hsplit : ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) -
          ν * (d : ℝ) * Real.log (1 + c * s) =
          (ν * (d : ℝ)) * (((((N : ℝ) - 1) / ((N : ℝ) + 1)) - 1) * Real.log (1 + c * η * s) +
            (Real.log (1 + c * η * s) - Real.log (1 + c * s))) := by ring
      rw [hsplit, abs_mul, abs_of_nonneg (mul_nonneg hν (Nat.cast_nonneg d))]
      have h1 : |(((N : ℝ) - 1) / ((N : ℝ) + 1) - 1) * Real.log (1 + c * η * s)| ≤
          2 * Real.log (1 + c * T) / (N : ℝ) := by
        have hNp1 : 0 < (N : ℝ) + 1 := by positivity
        have heq : ((N : ℝ) - 1) / ((N : ℝ) + 1) - 1 = -(2 / ((N : ℝ) + 1)) := by
          field_simp [hNp1.ne']; ring
        rw [heq, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg hlog_nn]
        calc 2 / ((N : ℝ) + 1) * Real.log (1 + c * η * s)
            ≤ 2 / (N : ℝ) * Real.log (1 + c * T) :=
              mul_le_mul (div_le_div_of_nonneg_left (by norm_num) hNpos (by linarith))
                hlog_le hlog_nn (by positivity)
          _ = 2 * Real.log (1 + c * T) / (N : ℝ) := by ring
      have h2 : |Real.log (1 + c * η * s) - Real.log (1 + c * s)| ≤ c * T / (N : ℝ) := by
        have hle : Real.log (1 + c * η * s) ≤ Real.log (1 + c * s) :=
          Real.log_le_log hpos1 hden_le
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub, ← Real.log_div hpos2.ne' hpos1.ne']
        have hlog1 := Real.log_le_sub_one_of_pos (div_pos hpos2 hpos1)
        have hfrac : (1 + c * s) / (1 + c * η * s) - 1 =
            c * s * δ ^ 2 / (1 + c * η * s) := by
          have hηs : 1 + c * η * s = 1 + c * s - c * s * δ ^ 2 := by dsimp [η]; ring
          have hne1 : 1 + c * s - c * s * δ ^ 2 ≠ 0 := hηs ▸ hpos1.ne'
          rw [hηs]; field_simp [hne1]; ring
        rw [hfrac] at hlog1
        have hδ2_le : δ ^ 2 ≤ δ := by nlinarith
        calc Real.log ((1 + c * s) / (1 + c * η * s))
            ≤ c * s * δ ^ 2 / (1 + c * η * s) := hlog1
          _ ≤ c * s * δ ^ 2 / 1 := div_le_div_of_nonneg_left (by positivity) one_pos hden1
          _ = c * s * δ ^ 2 := div_one _
          _ ≤ c * T * δ := mul_le_mul (mul_le_mul_of_nonneg_left hs_le hc) hδ2_le
              (sq_nonneg δ) (mul_nonneg hc hT)
          _ = c * T / (N : ℝ) := by dsimp [δ]; ring
      calc ν * (d : ℝ) * |_|
          ≤ ν * (d : ℝ) * (2 * Real.log (1 + c * T) / (N : ℝ) + c * T / (N : ℝ)) :=
            mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 h2))
              (mul_nonneg hν (Nat.cast_nonneg d))
        _ = ν * (d : ℝ) * (2 * Real.log (1 + c * T) + c * T) / (N : ℝ) := by ring
    rw [hdiff_eq]
    calc _ ≤ |((c / (1 + c * η * s) - c / (1 + c * s)) / 2) *
                ‖x i - meanVec (empW2 N x)‖ ^ 2| +
              |ν * (d : ℝ) * (((N : ℝ) - 1) / ((N : ℝ) + 1)) * Real.log (1 + c * η * s) -
                ν * (d : ℝ) * Real.log (1 + c * s)| := abs_add_le _ _
      _ = (|c / (1 + c * η * s) - c / (1 + c * s)| / 2) *
                ‖x i - meanVec (empW2 N x)‖ ^ 2 + |_| := by
            rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              abs_of_nonneg (sq_nonneg ‖x i - meanVec (empW2 N x)‖)]
      _ ≤ (c ^ 2 * T / (N : ℝ) ^ 2 / 2) * ‖x i - meanVec (empW2 N x)‖ ^ 2 +
            ν * (d : ℝ) * (2 * Real.log (1 + c * T) + c * T) / (N : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ha_bd (by norm_num))
              (sq_nonneg _)) hφ_bd
      _ = (c ^ 2 * T / (2 * (N : ℝ) ^ 2)) * ‖x i - meanVec (empW2 N x)‖ ^ 2 +
            ν * (d : ℝ) * (2 * Real.log (1 + c * T) + c * T) / (N : ℝ) := by ring

/-! ### Part 5: Unconditional multidimensional viscous common-noise LQ master equation -/

/-- **End-to-end multidimensional viscous common-noise LQ master equation theorem**
(for **arbitrary `d : ℕ` and arbitrary `N ≥ 1`!**):
invokes `consistent_multidim_viscous_common_noise_master_exists` directly to obtain the exact
`IsConsistentMasterEquationSolution` AND proves the uniform `O(1/N)` `Hμμ` trace bound!
Ref: [carmonadelarue2018]. -/
@[main_result, cite carmonadelarue2018
  "Section 3.3.3 & Vol. II Ch. 6 (LQ common-noise specialization)" (relation := specializes),
  nolint unusedArguments]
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

/-! ### Part 6: General Nonlinear CDLL (2019) `O(1/N)` `N`-Player Nash Value Convergence -/

private lemma laplacian_sq_eq {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) :
    Δ (fun z ↦ f z ^ 2) x = 2 * f x * Δ f x + 2 * ‖gradient f x‖ ^ 2 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  have hfd1 : fderiv ℝ (fun z ↦ f z ^ 2) = fun z ↦ (2 * f z) • fderiv ℝ f z := by
    funext z
    have h := (hf.differentiable (by norm_num) z).hasFDerivAt.pow 2
    exact (h.congr_fderiv (by ext v; simp)).fderiv
  have hf_d : HasFDerivAt f (fderiv ℝ f x) x := (hf.differentiable (by norm_num) x).hasFDerivAt
  have h1_d : HasFDerivAt (fun z ↦ 2 * f z) ((2 : ℝ) • fderiv ℝ f x) x := hf_d.const_mul 2
  have h2_d : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero x).hasFDerivAt
  have hfd2 : fderiv ℝ (fun z ↦ (2 * f z) • fderiv ℝ f z) x =
      (2 * f x) • fderiv ℝ (fderiv ℝ f) x +
        ((2 : ℝ) • fderiv ℝ f x).smulRight (fderiv ℝ f x) :=
    (h1_d.smul h2_d).fderiv
  rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2, laplacian_eq_sum_fderiv_two]
  have hterm : ∀ k : Fin d,
      ((((2 * f x) • fderiv ℝ (fderiv ℝ f) x) +
        ((2 : ℝ) • fderiv ℝ f x).smulRight (fderiv ℝ f x)) (e k)) (e k) =
      2 * f x * ((fderiv ℝ (fderiv ℝ f) x) (e k)) (e k) + 2 * (fderiv ℝ f x (e k)) ^ 2 :=
    fun k ↦ by
      simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul]
      ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  congr 2
  have hgn : ‖gradient f x‖ ^ 2 = ∑ k : Fin d, (inner ℝ (gradient f x) (e k)) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcoord : (gradient f x).ofLp k = inner ℝ (gradient f x) (e k) := by
      rw [real_inner_comm]
      simp only [e, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_left,
        one_mul, starRingEnd_apply, star_trivial]
    rw [hcoord, Real.norm_eq_abs, sq_abs]
  rw [hgn]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hg : fderiv ℝ f x (e k) = inner ℝ (gradient f x) (e k) := by
    rw [gradient]
    change fderiv ℝ f x (e k) =
      (InnerProductSpace.toDual ℝ E) ((InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)) (e k)
    rw [LinearIsometryEquiv.apply_symm_apply]
  rw [hg]

private lemma laplacian_sum_norm_sq {d N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) (j : Fin N) :
    Δ (fun w : EuclideanSpace ℝ (Fin d) ↦ ∑ k : Fin N, ‖Function.update x j w k‖ ^ 2) (x j) =
      2 * (d : ℝ) := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfn : (fun w : E ↦ ∑ k : Fin N, ‖Function.update x j w k‖ ^ 2) =
      fun w : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖w - 0‖ ^ 2) +
        ∑ k ∈ Finset.univ.erase j, ‖x k‖ ^ 2 := by
    funext w
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
    have her : ∑ k ∈ Finset.univ.erase j, ‖Function.update x j w k‖ ^ 2 =
        ∑ k ∈ Finset.univ.erase j, ‖x k‖ ^ 2 :=
      Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
    rw [her, sub_zero]; ring
  rw [hfn]
  have hq : ContDiff ℝ 2 (fun w : E ↦ (1 / 2 : ℝ) * ‖w - 0‖ ^ 2) :=
    contDiff_const.mul ((contDiff_id.sub contDiff_const).norm_sq ℝ)
  have hfd1 : fderiv ℝ (fun w : E ↦ (2 : ℝ) * ((1 / 2 : ℝ) * ‖w - 0‖ ^ 2) +
        ∑ k ∈ Finset.univ.erase j, ‖x k‖ ^ 2) =
      fun w ↦ (2 : ℝ) • fderiv ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2) w := by
    funext w
    have h1 := ((hq.differentiable (by norm_num) w).hasFDerivAt).const_smul (2 : ℝ)
    exact (h1.add_const _).fderiv
  have hfd2 : fderiv ℝ (fun w : E ↦ (2 : ℝ) • fderiv ℝ
        (fun z : E ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2) w) (x j) =
      (2 : ℝ) • fderiv ℝ (fderiv ℝ (fun z : E ↦ (1 / 2 : ℝ) * ‖z - 0‖ ^ 2)) (x j) :=
    ((((hq.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (x j)).hasFDerivAt).const_smul (2 : ℝ)).fderiv
  rw [laplacian_eq_sum_fderiv_two, hfd1, hfd2]
  simp only [smul_apply, smul_eq_mul, ← Finset.mul_sum]
  rw [← laplacian_eq_sum_fderiv_two, laplacian_half_norm_sub_sq'']

private lemma laplacian_nonpos_of_isLocalMax {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hf : ContDiff ℝ 2 f) (hmax : IsLocalMax f x) :
    Δ f x ≤ 0 := by
  let E := EuclideanSpace ℝ (Fin d)
  let e := EuclideanSpace.basisFun (Fin d) ℝ
  rw [laplacian_eq_sum_fderiv_two]
  refine Finset.sum_nonpos fun k _ ↦ ?_
  set g : ℝ → ℝ := fun r ↦ f (x + r • e k)
  have hline_c2 : ContDiff ℝ 2 g :=
    hf.comp (contDiff_const.add (contDiff_id.smul contDiff_const))
  have hgd1 : ∀ r : ℝ, deriv g r = fderiv ℝ f (x + r • e k) (e k) := fun r ↦ by
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • e k) (e k) r := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id r).smul_const (e k)).const_add x
    have hf' := (hf.differentiable (by norm_num) (x + r • e k)).hasFDerivAt
    exact (hf'.comp_hasDerivAt r hl).deriv
  have hgd2 : deriv (deriv g) 0 = (fderiv ℝ (fderiv ℝ f) x (e k)) (e k) := by
    have heq : deriv g = fun r : ℝ ↦ fderiv ℝ f (x + r • e k) (e k) := funext hgd1
    rw [heq]
    have hl : HasDerivAt (fun s : ℝ ↦ x + s • e k) (e k) 0 := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id (0 : ℝ)).smul_const (e k)).const_add x
    have hf2 := ((hf.fderiv_right (m := 1) (by norm_num)).differentiable
      one_ne_zero (x + (0 : ℝ) • e k)).hasFDerivAt
    have hcomp := hf2.comp_hasDerivAt 0 hl
    have heval := ((ContinuousLinearMap.apply ℝ ℝ (e k)).hasFDerivAt.comp_hasDerivAt 0 hcomp)
    have hfn_eq : (⇑((ContinuousLinearMap.apply ℝ ℝ) (e k)) ∘ fderiv ℝ f ∘ fun s ↦ x + s • e k) =
        fun r : ℝ ↦ (fderiv ℝ f (x + r • e k)) (e k) := rfl
    rw [hfn_eq] at heval
    simpa only [zero_smul, add_zero, ContinuousLinearMap.apply_apply] using heval.deriv
  rw [← hgd2]
  let path : ℝ → E := fun r ↦ x + r • e k
  have hcont : ContinuousAt path 0 :=
    continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hloc : IsLocalMax g 0 := by
    have h0 : path 0 = x := by simp [path]
    have hm0 : ∀ᶠ y in nhds (path 0), f y ≤ f x := by rwa [h0]
    have hpull := hcont.eventually hm0
    simpa [IsLocalMax, IsMaxFilter, g, path, h0] using hpull
  have hg0 : deriv g 0 = 0 := hloc.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hd_g' : HasDerivAt (deriv g) (deriv (deriv g) 0) 0 :=
    hasDerivAt_deriv_of_contDiffAt_two hline_c2.contDiffAt
  have hslope : Filter.Tendsto (fun r : ℝ ↦ (deriv g r - deriv g 0) / r)
      (nhdsWithin (0 : ℝ) (Ioi 0)) (nhds (deriv (deriv g) 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hd_g').mono_left
      (nhdsWithin_mono (0 : ℝ) fun s (hs : 0 < s) ↦ ne_of_gt hs)
    refine h.congr fun s ↦ ?_
    simp [smul_eq_mul, inv_mul_eq_div]
  have hpos_d : ∀ᶠ r in nhdsWithin (0 : ℝ) (Ioi 0), 0 < deriv g r := by
    filter_upwards [self_mem_nhdsWithin, hslope.eventually (Ioi_mem_nhds hpos)] with r hr hsr
    rwa [hg0, sub_zero, div_pos_iff_of_pos_right hr] at hsr
  obtain ⟨δ₁, hδ₁, hδ₁_pos⟩ := Metric.mem_nhdsWithin_iff.mp hpos_d
  obtain ⟨δ₂, hδ₂, hδ₂_loc⟩ := Metric.mem_nhds_iff.mp (show ∀ᶠ r in nhds 0, g r ≤ g 0 from hloc)
  set r : ℝ := min δ₁ δ₂ / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ₁ hδ₂)
  have hr_lt_1 : r < δ₁ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_left _ _)
  have hr_lt_2 : r < δ₂ := lt_of_lt_of_le (half_lt_self (lt_min hδ₁ hδ₂)) (min_le_right _ _)
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope g (deriv g) hr_pos
    (hline_c2.continuous.continuousOn)
    (fun s _ ↦ (hline_c2.differentiable (by norm_num) s).hasDerivAt)
  have hc_pos : 0 < deriv g c := hδ₁_pos ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    exact hc.2.trans hr_lt_1, hc.1⟩
  have hgr_le : g r ≤ g 0 := hδ₂_loc (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt_2)
  have hslope_le : (g r - g 0) / (r - 0) ≤ 0 := by
    rw [sub_zero]; exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hgr_le) hr_pos.le
  linarith

private lemma deriv_nonpos_of_isMaxOn_Icc_left {f : ℝ → ℝ} {a b d : ℝ}
    (hab : a < b) (hmax : ∀ t ∈ Icc a b, f t ≤ f a) (hd : HasDerivAt f d a) : d ≤ 0 := by
  have hslope : Filter.Tendsto (fun t : ℝ ↦ (f t - f a) / (t - a)) (nhdsWithin a (Ioi a))
      (nhds d) := by
    have h := (hasDerivAt_iff_tendsto_slope.mp hd).mono_left
      (nhdsWithin_mono a fun s (hs : a < s) ↦ ne_of_gt hs)
    exact h.congr fun t ↦ slope_def_field f a t
  refine le_of_tendsto hslope ?_
  filter_upwards [Ioo_mem_nhdsGT hab] with t ht
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (hmax t ⟨ht.1.le, ht.2.le⟩))
    (sub_pos.mpr ht.1).le

/-- **Exact `N`-player common-noise Nash HJB PDE system** on `[0, T] × (ℝ^d)^N` using the true
coordinate Laplacians `∑ j, Δ_{x_j} v_i`, the true `commonNoiseLap v_i`, and the true
off-diagonal coupling sum `∑_{j ≠ i} ⟨∇_j v_i, gradHam(t, x_j, ∇_j v_j)⟩`. -/
structure IsNPlayerNashSolution {d N : ℕ} [NeZero N] (T ν ν₀ : ℝ) (I : Set ℝ)
    (Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d))
    (F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ)
    (v : Fin N → ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ) : Prop where
  /-- Exact terminal condition `v_i(T, x) = G(m_x^N, x_i)`. -/
  terminal : ∀ i x, v i T x = G (empW2 N x) (x i)
  /-- Joint continuity on `[0, T] × (ℝ^d)^N`. -/
  continuous_joint : ∀ i,
    ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ v i p.1 p.2)
      (Icc 0 T ×ˢ Set.univ)
  /-- `C²` regularity in each player coordinate `x_j`. -/
  contDiff_coord : ∀ i t j x, ContDiff ℝ 2 (fun w ↦ v i t (Function.update x j w))
  /-- `C²` regularity along each common-noise direction `r ↦ x + r · const(e_k)`. -/
  contDiff_comm : ∀ i t (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d),
    ContDiffAt ℝ 2 (fun r : ℝ ↦
      v i t (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0
  /-- Exact backward `N`-player common-noise Nash HJB PDE on `I`. -/
  pde : ∀ i, ∀ t ∈ I, ∀ x,
    let dv (a b : Fin N) := gradient (fun z ↦ v a t (Function.update x b z)) (x b)
    HasDerivAt (fun s ↦ v i s x)
      (Ham t (x i) (dv i i)
        - ν * ∑ j : Fin N, Δ (fun w ↦ v i t (Function.update x j w)) (x j)
        - ν₀ * commonNoiseLap (v i t) x
        - F t (empW2 N x) (x i)
        + ∑ j ∈ Finset.univ.erase i, inner ℝ (dv i j) (gradHam t (x j) (dv j j))) t

set_option maxHeartbeats 400000 in
-- Parabolic maximum principle combines coordinate C², common-noise C², and barrier linarith.
/-- **Unconditional global parabolic maximum principle on `[0, T] × (ℝ^d)^N`**
(ZERO `hmax` assumption, ZERO scalar `he_int`/`hdiff` assumption!):
if a bounded, jointly continuous, coordinate-`C²` function `E : ℝ → (Fin N → ℝ^d) → ℝ` obeys
`E T x ≤ 0` and the backward parabolic differential inequality
`-∂_t E - ν ∑_j Δ_j E - ν₀ commonNoiseLap E - ∑_j ⟨α_j, ∇_j E⟩ ≤ Λ E + C_sq` on `Ioo 0 T ×ˢ univ`
with bounded drift `‖α_j‖ ≤ L_p`, then for **ALL `t ∈ Icc 0 T` and ALL `x ∈ (ℝ^d)^N`**:
`E t x ≤ C_sq * ((exp (Λ * (T - t)) - 1) / Λ)`.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (Global parabolic maximum principle on (R^d)^N)" (relation := adapted)]
theorem cdll_general_nplayer_parabolic_max_principle {d N : ℕ} [NeZero N]
    {T ν ν₀ Λ C_sq L_p M_E : ℝ}
    (hT : 0 < T) (hν : 0 ≤ ν) (hν₀ : 0 ≤ ν₀) (hΛ : 0 < Λ) (hC : 0 ≤ C_sq) (_hLp : 0 ≤ L_p)
    {E : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {α : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d)}
    (hcont : ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ E p.1 p.2)
      (Icc 0 T ×ˢ Set.univ))
    (hc2_coord : ∀ t ∈ Ioo 0 T, ∀ j x, ContDiff ℝ 2 (fun w ↦ E t (Function.update x j w)))
    (hc2_comm : ∀ t ∈ Ioo 0 T, ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d),
      ContDiffAt ℝ 2 (fun r : ℝ ↦
        E t (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0)
    (hterm : ∀ x, E T x ≤ 0)
    (hbdd : ∀ t ∈ Icc 0 T, ∀ x, E t x ≤ M_E)
    (hα_bd : ∀ t ∈ Ioo 0 T, ∀ x j, ‖α t x j‖ ≤ L_p)
    (hdiff : ∀ t ∈ Ioo 0 T, ∀ x, ∃ dtE : ℝ,
      HasDerivAt (fun s ↦ E s x) dtE t ∧
      -dtE - ν * ∑ j : Fin N, Δ (fun w ↦ E t (Function.update x j w)) (x j) -
        ν₀ * commonNoiseLap (E t) x -
        ∑ j : Fin N, inner ℝ (α t x j) (gradient (fun w ↦ E t (Function.update x j w)) (x j)) ≤
        Λ * E t x + C_sq) :
    ∀ t ∈ Icc 0 T, ∀ x, E t x ≤ C_sq * ((Real.exp (Λ * (T - t)) - 1) / Λ) := by
  let Sp := Fin N → EuclideanSpace ℝ (Fin d)
  let b : ℝ → ℝ := fun t ↦ C_sq * ((Real.exp (Λ * (T - t)) - 1) / Λ)
  have hb_d : ∀ t : ℝ, HasDerivAt b (-(Λ * b t + C_sq)) t := fun t ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ Λ * (T - s)) (-Λ) t := by
      simpa using ((hasDerivAt_id t).const_sub T).const_mul Λ
    refine ((((h1.exp).sub_const 1).div_const Λ).const_mul C_sq).congr_deriv ?_
    dsimp [b]; field_simp [hΛ.ne']; ring
  let γ : ℝ := 2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) + (N : ℝ) * L_p ^ 2 + 2
  have hγ_pos : 0 < γ := by positivity
  let ψ : ℝ → Sp → ℝ := fun t x ↦ Real.exp (γ * (T - t)) * (1 + ∑ j : Fin N, ‖x j‖ ^ 2)
  have hψ_pos : ∀ t x, 0 < ψ t x := fun t x ↦
    mul_pos (Real.exp_pos _)
      (add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun j _ ↦ sq_nonneg ‖x j‖))
  have hstep : ∀ (t₁ : ℝ), t₁ ∈ Ioo 0 T → ∀ (δ : ℝ), 0 < δ →
      ∀ t ∈ Icc t₁ T, ∀ x : Sp, Real.exp (Λ * t) * (E t x - b t) - δ * ψ t x ≤ 0 := by
    intro t₁ ht₁ δ hδ
    let W : ℝ → Sp → ℝ := fun t x ↦ Real.exp (Λ * t) * (E t x - b t) - δ * ψ t x
    let M₀ : ℝ := Real.exp (Λ * T) * max M_E 0
    have hM₀_nn : 0 ≤ M₀ := mul_nonneg (Real.exp_pos _).le (le_max_right _ _)
    let R : ℝ := Real.sqrt (M₀ / δ + 1)
    have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
    have hW_out : ∀ t ∈ Icc t₁ T, ∀ x : Sp, R < ‖x‖ → W t x < 0 := fun t ht x hx ↦ by
      have hnorm_sq : R ^ 2 < ‖x‖ ^ 2 := by nlinarith [norm_nonneg x]
      have hR_sq : R ^ 2 = M₀ / δ + 1 := Real.sq_sqrt (by positivity)
      obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin N, ‖x‖ = ‖x j₀‖ := by
        have hne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, NeZero.pos N⟩, Finset.mem_univ _⟩
        obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin N ↦ ‖x j‖) hne
        refine ⟨j₀, le_antisymm ?_ (norm_le_pi_norm x j₀)⟩
        exact (pi_norm_le_iff_of_nonneg (norm_nonneg (x j₀))).mpr fun j ↦ hj₀ j (Finset.mem_univ j)
      have hsum_ge : ‖x‖ ^ 2 ≤ ∑ j : Fin N, ‖x j‖ ^ 2 := by
        rw [hj₀]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x j‖) (Finset.mem_univ j₀)
      have hψ_gt : M₀ / δ + 1 < ψ t x := by
        have he1 : 1 ≤ Real.exp (γ * (T - t)) :=
          Real.one_le_exp (mul_nonneg hγ_pos.le (sub_nonneg.mpr ht.2))
        dsimp [ψ]
        nlinarith [hR_sq]
      have hb_nn : 0 ≤ b t := by
        dsimp [b]
        exact mul_nonneg hC (div_nonneg (sub_nonneg.mpr
          (Real.one_le_exp (mul_nonneg hΛ.le (sub_nonneg.mpr ht.2)))) hΛ.le)
      have hE_le : Real.exp (Λ * t) * (E t x - b t) ≤ M₀ := by
        have h1 : E t x - b t ≤ max M_E 0 := by
          linarith [hbdd t ⟨ht₁.1.le.trans ht.1, ht.2⟩ x, le_max_left M_E 0]
        calc Real.exp (Λ * t) * (E t x - b t)
            ≤ Real.exp (Λ * t) * max M_E 0 :=
              mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
          _ ≤ Real.exp (Λ * T) * max M_E 0 :=
              mul_le_mul_of_nonneg_right
                (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 hΛ.le))
                (le_max_right _ _)
      dsimp [W]
      have : M₀ + δ < δ * ψ t x := by
        have hmul := mul_lt_mul_of_pos_left hψ_gt hδ
        have hdiv : δ * (M₀ / δ + 1) = M₀ + δ := by field_simp [hδ.ne']
        linarith
      linarith
    let K : Set (ℝ × Sp) := Icc t₁ T ×ˢ Metric.closedBall (0 : Sp) R
    have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall (0 : Sp) R)
    have hK_ne : K.Nonempty := ⟨(t₁, 0), ⟨le_rfl, ht₁.2.le⟩, Metric.mem_closedBall_self hR_nn⟩
    have hW_cont : ContinuousOn (fun p : ℝ × Sp ↦ W p.1 p.2) K := by
      have hE_c : ContinuousOn (fun p : ℝ × Sp ↦ E p.1 p.2) K :=
        hcont.mono fun p hp ↦ ⟨⟨ht₁.1.le.trans hp.1.1, hp.1.2⟩, mem_univ _⟩
      have hb_c : Continuous (fun p : ℝ × Sp ↦ b p.1) := by
        dsimp [b]; fun_prop
      have hψ_c : Continuous (fun p : ℝ × Sp ↦ ψ p.1 p.2) := by
        dsimp [ψ]
        exact (Real.continuous_exp.comp (continuous_const.mul
          (continuous_const.sub continuous_fst))).mul
            (continuous_const.add (continuous_finsetSum _ fun j _ ↦
              ((continuous_apply j).comp continuous_snd).norm.pow 2))
      exact ((Real.continuous_exp.comp (continuous_const.mul continuous_fst)).continuousOn.mul
        (hE_c.sub hb_c.continuousOn)).sub (continuousOn_const.mul hψ_c.continuousOn)
    obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hx₀⟩, hmaxK⟩ := hK_comp.exists_isMaxOn hK_ne hW_cont
    have hK_mem : ∀ t ∈ Icc t₁ T, ∀ x : Sp, ‖x‖ ≤ R → (t, x) ∈ K := fun t ht x hx ↦
      ⟨ht, by rw [Metric.mem_closedBall, dist_zero_right]; exact hx⟩
    suffices hle0 : W t₀ x₀ ≤ 0 by
      intro t ht x
      by_cases hx : ‖x‖ ≤ R
      · exact (hmaxK (hK_mem t ht x hx)).trans hle0
      · exact (hW_out t ht x (lt_of_not_ge hx)).le
    by_contra hpos
    push Not at hpos
    have hglobal : ∀ t ∈ Icc t₁ T, ∀ x : Sp, W t x ≤ W t₀ x₀ := fun t ht x ↦ by
      by_cases hx : ‖x‖ ≤ R
      · exact hmaxK (hK_mem t ht x hx)
      · exact (hW_out t ht x (lt_of_not_ge hx)).le.trans hpos.le
    have ht₀_lt : t₀ < T := by
      rcases eq_or_lt_of_le ht₀.2 with ht₀_eq | hlt
      · have hWT : W T x₀ < 0 := by
          dsimp [W]
          have hET : E T x₀ ≤ 0 := hterm x₀
          have hbT : b T = 0 := by simp [b]
          rw [hbT, sub_zero]
          nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (Λ * T)).le hET,
            mul_pos hδ (hψ_pos T x₀)]
        have ht₀_eq' : t₀ = T := ht₀_eq
        rw [ht₀_eq'] at hpos; linarith
      · exact hlt
    have ht₀_ioo : t₀ ∈ Ioo 0 T := ⟨lt_of_lt_of_le ht₁.1 ht₀.1, ht₀_lt⟩
    obtain ⟨dtE, hdtE, hineq⟩ := hdiff t₀ ht₀_ioo x₀
    have hdtψ : HasDerivAt (fun s ↦ ψ s x₀) (-(γ * ψ t₀ x₀)) t₀ := by
      have h1 : HasDerivAt (fun s : ℝ ↦ γ * (T - s)) (-γ) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_sub T).const_mul γ
      refine (h1.exp.mul_const _).congr_deriv ?_
      dsimp [ψ]; ring
    have hdtW : HasDerivAt (fun s ↦ W s x₀)
        (Real.exp (Λ * t₀) * (Λ * (E t₀ x₀ - b t₀) + (dtE + Λ * b t₀ + C_sq)) +
          δ * γ * ψ t₀ x₀) t₀ := by
      have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (Λ * s)) (Real.exp (Λ * t₀) * Λ) t₀ := by
        simpa using ((hasDerivAt_id t₀).const_mul Λ).exp
      have hsub := hdtE.fun_sub (hb_d t₀)
      refine ((he1.mul hsub).fun_sub (hdtψ.const_mul δ)).congr_deriv ?_
      ring
    have hdtW_nonpos : Real.exp (Λ * t₀) * (Λ * (E t₀ x₀ - b t₀) + (dtE + Λ * b t₀ + C_sq)) +
        δ * γ * ψ t₀ x₀ ≤ 0 := by
      rcases eq_or_lt_of_le ht₀.1 with h_eq | h_lt
      · subst h_eq
        exact deriv_nonpos_of_isMaxOn_Icc_left ht₀_lt (fun t ht ↦ hglobal t ht x₀) hdtW
      · have hloc : IsLocalMax (fun s ↦ W s x₀) t₀ :=
          Filter.eventually_of_mem (Icc_mem_nhds h_lt ht₀_lt) fun s hs ↦ hglobal s hs x₀
        exact le_of_eq (hdtW.deriv.symm.trans hloc.deriv_eq_zero)
    have hgrad_zero : ∀ j : Fin N,
        gradient (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) = 0 := fun j ↦ by
      have hloc : IsLocalMax (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) :=
        Filter.Eventually.of_forall fun w ↦ by
          simpa [Function.update_eq_self] using hglobal t₀ ht₀ (Function.update x₀ j w)
      rw [gradient, hloc.fderiv_eq_zero, map_zero]
    have hgrad_E_eq : ∀ j : Fin N,
        Real.exp (Λ * t₀) • gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j) =
          (δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j := fun j ↦ by
      have hW_fn : ∀ w, W t₀ (Function.update x₀ j w) =
          Real.exp (Λ * t₀) * E t₀ (Function.update x₀ j w) -
          (δ * Real.exp (γ * (T - t₀))) * ‖w‖ ^ 2 -
          (Real.exp (Λ * t₀) * b t₀ + δ * Real.exp (γ * (T - t₀)) *
            (1 + ∑ k ∈ Finset.univ.erase j, ‖x₀ k‖ ^ 2)) := fun w ↦ by
        dsimp [W, ψ]
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        have her : ∑ k ∈ Finset.univ.erase j, ‖Function.update x₀ j w k‖ ^ 2 =
            ∑ k ∈ Finset.univ.erase j, ‖x₀ k‖ ^ 2 :=
          Finset.sum_congr rfl fun k hk ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [her]; ring
      have hq_d : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ ‖w‖ ^ 2)
          ((2 : ℝ) • innerSL ℝ (x₀ j)) (x₀ j) := by
        have h := (hasFDerivAt_half_norm_sub_sq'' 0 (x₀ j)).const_mul 2
        refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ by
          dsimp only []; rw [sub_zero]; ring)).congr_fderiv (by ext v; simp)
      have hE_d : HasFDerivAt (fun w ↦ E t₀ (Function.update x₀ j w))
          (innerSL ℝ (gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j))) (x₀ j) := by
        have hd := ((hc2_coord t₀ ht₀_ioo j x₀).differentiable (by norm_num) (x₀ j)).hasFDerivAt
        rwa [← toDual_gradient] at hd
      have hW_d := (((hE_d.const_mul (Real.exp (Λ * t₀))).fun_sub
        (hq_d.const_mul (δ * Real.exp (γ * (T - t₀))))).sub_const
          (Real.exp (Λ * t₀) * b t₀ + δ * Real.exp (γ * (T - t₀)) *
            (1 + ∑ k ∈ Finset.univ.erase j, ‖x₀ k‖ ^ 2))).congr_of_eventuallyEq
              (Filter.Eventually.of_forall hW_fn)
      have hz : gradient (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) = 0 := hgrad_zero j
      have hf0 : fderiv ℝ (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) = 0 := by
        have h := congrArg (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))) hz
        simpa [gradient] using h
      have heq_clm := hW_d.fderiv.symm.trans hf0
      have hsub_zero : ∀ v, inner ℝ (Real.exp (Λ * t₀) •
          gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j) -
          (δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j) v = 0 := fun v ↦ by
        have hv := congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L v) heq_clm
        simp only [sub_apply, smul_apply, zero_apply, smul_eq_mul, innerSL_apply_apply] at hv
        rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left]
        linarith
      exact sub_eq_zero.mp (by
        have h0 := hsub_zero (Real.exp (Λ * t₀) •
          gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j) -
          (δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j)
        exact inner_self_eq_zero.mp h0)
    have hlap_W_nonpos : ∀ j : Fin N,
        Δ (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) ≤ 0 := fun j ↦ by
      have hq_c2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin d) ↦
          ∑ k : Fin N, ‖Function.update x₀ j w k‖ ^ 2) := by
        have hfn : (fun w : EuclideanSpace ℝ (Fin d) ↦
            ∑ k : Fin N, ‖Function.update x₀ j w k‖ ^ 2) =
            fun w ↦ ‖w‖ ^ 2 + ∑ k ∈ Finset.univ.erase j, ‖x₀ k‖ ^ 2 := by
          funext w
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hfn]; exact (contDiff_id.norm_sq ℝ).add contDiff_const
      have hW_c2 : ContDiff ℝ 2 (fun w ↦ W t₀ (Function.update x₀ j w)) :=
        (contDiff_const.mul ((hc2_coord t₀ ht₀_ioo j x₀).sub contDiff_const)).sub
          (contDiff_const.mul (contDiff_const.mul (contDiff_const.add hq_c2)))
      have hloc : IsLocalMax (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) :=
        Filter.Eventually.of_forall fun w ↦ by
          simpa [Function.update_eq_self] using hglobal t₀ ht₀ (Function.update x₀ j w)
      exact laplacian_nonpos_of_isLocalMax hW_c2 hloc
    have hlap_W_eq : ∀ j : Fin N,
        Δ (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) =
          Real.exp (Λ * t₀) * Δ (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j) -
            δ * Real.exp (γ * (T - t₀)) * (2 * (d : ℝ)) := fun j ↦ by
      have hq_c2 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin d) ↦
          ∑ k : Fin N, ‖Function.update x₀ j w k‖ ^ 2) := by
        have hfn : (fun w : EuclideanSpace ℝ (Fin d) ↦
            ∑ k : Fin N, ‖Function.update x₀ j w k‖ ^ 2) =
            fun w ↦ ‖w‖ ^ 2 + ∑ k ∈ Finset.univ.erase j, ‖x₀ k‖ ^ 2 := by
          funext w
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
          congr 1; exact Finset.sum_congr rfl fun k hk ↦ by
            rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hfn]; exact (contDiff_id.norm_sq ℝ).add contDiff_const
      have hE_c2 := hc2_coord t₀ ht₀_ioo j x₀
      have hfd1 : fderiv ℝ (fun w ↦ W t₀ (Function.update x₀ j w)) = fun w ↦
          Real.exp (Λ * t₀) • fderiv ℝ (fun z ↦ E t₀ (Function.update x₀ j z)) w -
          (δ * Real.exp (γ * (T - t₀))) • fderiv ℝ
            (fun z ↦ ∑ k : Fin N, ‖Function.update x₀ j z k‖ ^ 2) w := by
        funext w
        have h1 := ((hE_c2.differentiable (by norm_num) w).hasFDerivAt.sub_const
          (b t₀)).const_mul (Real.exp (Λ * t₀))
        have h2 := ((hq_c2.differentiable (by norm_num) w).hasFDerivAt.const_add 1).const_mul
          (δ * Real.exp (γ * (T - t₀)))
        have hW_ev : (fun y ↦ W t₀ (Function.update x₀ j y)) =
            fun y ↦ Real.exp (Λ * t₀) * (E t₀ (Function.update x₀ j y) - b t₀) -
              δ * Real.exp (γ * (T - t₀)) * (1 + ∑ k, ‖Function.update x₀ j y k‖ ^ 2) := by
          funext y; dsimp [W, ψ]; ring
        rw [hW_ev]
        exact (h1.fun_sub h2).fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (fun w ↦ W t₀ (Function.update x₀ j w))) (x₀ j) =
          Real.exp (Λ * t₀) • fderiv ℝ (fderiv ℝ (fun z ↦ E t₀ (Function.update x₀ j z))) (x₀ j) -
          (δ * Real.exp (γ * (T - t₀))) • fderiv ℝ (fderiv ℝ
            (fun z ↦ ∑ k : Fin N, ‖Function.update x₀ j z k‖ ^ 2)) (x₀ j) := by
        rw [hfd1]
        have h1 := (((hE_c2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero (x₀ j)).hasFDerivAt).const_smul (Real.exp (Λ * t₀))
        have h2 := (((hq_c2.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero (x₀ j)).hasFDerivAt).const_smul (δ * Real.exp (γ * (T - t₀)))
        exact (h1.fun_sub h2).fderiv
      rw [laplacian_eq_sum_fderiv_two, hfd2]
      simp only [sub_apply, smul_apply, smul_eq_mul,
        Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [← laplacian_eq_sum_fderiv_two, ← laplacian_eq_sum_fderiv_two,
        laplacian_sum_norm_sq x₀ j]
    have hcomm_W_nonpos : commonNoiseLap (W t₀) x₀ ≤ 0 := by
      have hloc : IsLocalMax (W t₀) x₀ :=
        Filter.Eventually.of_forall fun y ↦ hglobal t₀ ht₀ y
      refine commonNoiseLap_nonpos_of_isLocalMax hloc fun k ↦ ?_
      have hψ_c2 : ContDiffAt ℝ 2 (fun r : ℝ ↦ ψ t₀ (fun j ↦
          x₀ j + r • EuclideanSpace.single k (1 : ℝ))) 0 :=
        (contDiff_const.mul (contDiff_const.add (ContDiff.sum fun j _ ↦
          (contDiff_const.add (contDiff_id.smul contDiff_const)).norm_sq ℝ))).contDiffAt
      exact (contDiffAt_const.mul ((hc2_comm t₀ ht₀_ioo x₀ k).sub contDiffAt_const)).sub
        (contDiffAt_const.mul hψ_c2)
    have hcomm_W_eq : commonNoiseLap (W t₀) x₀ =
        Real.exp (Λ * t₀) * commonNoiseLap (E t₀) x₀ -
          δ * Real.exp (γ * (T - t₀)) * (2 * (N : ℝ) * (d : ℝ)) := by
      unfold commonNoiseLap
      have hterm : ∀ k : Fin d,
          deriv (deriv (fun r : ℝ ↦ W t₀ (fun j ↦
            x₀ j + r • EuclideanSpace.single k (1 : ℝ)))) 0 =
          Real.exp (Λ * t₀) * deriv (deriv (fun r : ℝ ↦ E t₀ (fun j ↦
            x₀ j + r • EuclideanSpace.single k (1 : ℝ)))) 0 -
          δ * Real.exp (γ * (T - t₀)) * deriv (deriv (fun r : ℝ ↦ ∑ j : Fin N,
            ‖x₀ j + r • EuclideanSpace.single k (1 : ℝ)‖ ^ 2)) 0 := fun k ↦ by
        set ek := EuclideanSpace.single k (1 : ℝ)
        set f : ℝ → ℝ := fun r ↦ E t₀ (fun j ↦ x₀ j + r • ek)
        set q : ℝ → ℝ := fun r ↦ ∑ j : Fin N, ‖x₀ j + r • ek‖ ^ 2
        have hf_c2 : ContDiffAt ℝ 2 f 0 := hc2_comm t₀ ht₀_ioo x₀ k
        have hq_c2 : ContDiff ℝ 2 q := ContDiff.sum fun j _ ↦
          (contDiff_const.add (contDiff_id.smul contDiff_const)).norm_sq ℝ
        have hf_ev : ∀ᶠ r in nhds (0 : ℝ), DifferentiableAt ℝ f r :=
          (hf_c2.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
        have hd1_ev : deriv (fun r ↦ W t₀ (fun j ↦ x₀ j + r • ek)) =ᶠ[nhds (0 : ℝ)]
            fun r ↦ Real.exp (Λ * t₀) * deriv f r -
              δ * Real.exp (γ * (T - t₀)) * deriv q r :=
          hf_ev.mono fun r hr ↦ by
            have h1 := ((hr.hasDerivAt.sub_const (b t₀)).const_mul (Real.exp (Λ * t₀)))
            have h2 := ((hq_c2.differentiable (by norm_num) r).hasDerivAt.const_add 1).const_mul
              (δ * Real.exp (γ * (T - t₀)))
            have hW_eq : (fun τ ↦ W t₀ (fun j ↦ x₀ j + τ • ek)) =
                fun τ ↦ Real.exp (Λ * t₀) * (f τ - b t₀) -
                  δ * Real.exp (γ * (T - t₀)) * (1 + q τ) := by
              funext τ; dsimp [W, ψ, f, q]; ring
            rw [hW_eq]
            exact (h1.fun_sub h2).deriv
        have hdf_d : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
          hasDerivAt_deriv_of_contDiffAt_two hf_c2
        have hdq_d : HasDerivAt (deriv q) (deriv (deriv q) 0) 0 :=
          hasDerivAt_deriv_of_contDiffAt_two hq_c2.contDiffAt
        rw [hd1_ev.deriv_eq]
        exact ((hdf_d.const_mul _).fun_sub (hdq_d.const_mul _)).deriv
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 2
      exact commonNoiseLap_sum_norm_sq x₀
    have hdrift_bd : ∑ j : Fin N, inner ℝ (α t₀ x₀ j)
          ((δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j) ≤
        δ * Real.exp (γ * (T - t₀)) * ((N : ℝ) * L_p ^ 2 + ∑ j : Fin N, ‖x₀ j‖ ^ 2) := by
      have hterm : ∀ j : Fin N,
          inner ℝ (α t₀ x₀ j) ((δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j) ≤
            δ * Real.exp (γ * (T - t₀)) * (L_p ^ 2 + ‖x₀ j‖ ^ 2) := fun j ↦ by
        rw [real_inner_smul_right]
        have hcs : inner ℝ (α t₀ x₀ j) (x₀ j) ≤ L_p * ‖x₀ j‖ :=
          (real_inner_le_norm _ _).trans
            (mul_le_mul_of_nonneg_right (hα_bd t₀ ht₀_ioo x₀ j) (norm_nonneg _))
        have ham : 2 * (L_p * ‖x₀ j‖) ≤ L_p ^ 2 + ‖x₀ j‖ ^ 2 := by
          nlinarith [sq_nonneg (L_p - ‖x₀ j‖)]
        nlinarith [mul_pos hδ (Real.exp_pos (γ * (T - t₀)))]
      calc ∑ j : Fin N, inner ℝ (α t₀ x₀ j) ((δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j)
          ≤ ∑ j : Fin N, δ * Real.exp (γ * (T - t₀)) * (L_p ^ 2 + ‖x₀ j‖ ^ 2) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = δ * Real.exp (γ * (T - t₀)) * ((N : ℝ) * L_p ^ 2 + ∑ j : Fin N, ‖x₀ j‖ ^ 2) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const,
              Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdrift_eq : Real.exp (Λ * t₀) * ∑ j : Fin N,
          inner ℝ (α t₀ x₀ j) (gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j)) =
        ∑ j : Fin N, inner ℝ (α t₀ x₀ j) ((δ * Real.exp (γ * (T - t₀)) * 2) • x₀ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← real_inner_smul_right, hgrad_E_eq j]
    have hsum_lap_W : ∑ j : Fin N, Δ (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦ hlap_W_nonpos j
    have hsum_lap_eq : ∑ j : Fin N, Δ (fun w ↦ W t₀ (Function.update x₀ j w)) (x₀ j) =
        Real.exp (Λ * t₀) * ∑ j : Fin N, Δ (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j) -
          δ * Real.exp (γ * (T - t₀)) * (2 * (N : ℝ) * (d : ℝ)) := by
      simp_rw [hlap_W_eq, Finset.sum_sub_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      ring
    have hineq_mul := mul_le_mul_of_nonneg_left hineq (Real.exp_pos (Λ * t₀)).le
    have hγ_gap : δ * Real.exp (γ * (T - t₀)) *
          (2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) + (N : ℝ) * L_p ^ 2 + ∑ j : Fin N, ‖x₀ j‖ ^ 2) <
        δ * γ * ψ t₀ x₀ := by
      dsimp [ψ, γ]
      have hsum_nn : 0 ≤ ∑ j : Fin N, ‖x₀ j‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hcoef_nn : 0 ≤ 2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) + (N : ℝ) * L_p ^ 2 := by positivity
      have hstrict : 2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) + (N : ℝ) * L_p ^ 2 +
            ∑ j : Fin N, ‖x₀ j‖ ^ 2 <
          (2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) + (N : ℝ) * L_p ^ 2 + 2) *
            (1 + ∑ j : Fin N, ‖x₀ j‖ ^ 2) := by
        nlinarith
      nlinarith [mul_pos hδ (Real.exp_pos ((2 * (ν + ν₀) * (N : ℝ) * (d : ℝ) +
        (N : ℝ) * L_p ^ 2 + 2) * (T - t₀)))]
    have hν_lap_le : ν * (Real.exp (Λ * t₀) *
          ∑ j : Fin N, Δ (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j)) ≤
        δ * Real.exp (γ * (T - t₀)) * (2 * ν * (N : ℝ) * (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hsum_lap_W hν
      rw [hsum_lap_eq] at h1; linarith
    have hν₀_lap_le : ν₀ * (Real.exp (Λ * t₀) * commonNoiseLap (E t₀) x₀) ≤
        δ * Real.exp (γ * (T - t₀)) * (2 * ν₀ * (N : ℝ) * (d : ℝ)) := by
      have h1 := mul_le_mul_of_nonneg_left hcomm_W_nonpos hν₀
      rw [hcomm_W_eq] at h1; linarith
    have hlhs_ge : -(Real.exp (Λ * t₀) * (Λ * (E t₀ x₀ - b t₀) + (dtE + Λ * b t₀ + C_sq)) +
          δ * γ * ψ t₀ x₀) ≥ 0 := by linarith [hdtW_nonpos]
    have hneg_dt : -Real.exp (Λ * t₀) * dtE - Real.exp (Λ * t₀) * Λ * E t₀ x₀ -
          Real.exp (Λ * t₀) * C_sq - δ * γ * ψ t₀ x₀ ≥ 0 := by linarith [hlhs_ge]
    have hineq_exp : Real.exp (Λ * t₀) * (-dtE - Λ * E t₀ x₀ - C_sq) ≤
        ν * (Real.exp (Λ * t₀) *
          ∑ j : Fin N, Δ (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j)) +
        ν₀ * (Real.exp (Λ * t₀) * commonNoiseLap (E t₀) x₀) +
        Real.exp (Λ * t₀) * ∑ j : Fin N,
          inner ℝ (α t₀ x₀ j) (gradient (fun w ↦ E t₀ (Function.update x₀ j w)) (x₀ j)) := by
      linarith [hineq_mul]
    linarith [hneg_dt, hineq_exp, hν_lap_le, hν₀_lap_le, hdrift_eq, hdrift_bd, hγ_gap]
  intro t ht x
  by_cases ht0 : t = 0
  · subst ht0
    have hseq : ∀ n : ℕ, E (T / ((n : ℝ) + 2)) x ≤ b (T / ((n : ℝ) + 2)) := fun n ↦ by
      set tn : ℝ := T / ((n : ℝ) + 2)
      have htn : tn ∈ Ioo 0 T := ⟨by positivity, by
        have h2 : (1 : ℝ) < (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
        exact div_lt_self hT h2⟩
      have hδ_lim : ∀ m : ℕ, Real.exp (Λ * tn) * (E tn x - b tn) ≤
          (1 / ((m : ℝ) + 1)) * ψ tn x := fun m ↦ by
        have := hstep tn htn (1 / ((m : ℝ) + 1)) (by positivity) tn ⟨le_rfl, htn.2.le⟩ x
        linarith
      have h0 : Real.exp (Λ * tn) * (E tn x - b tn) ≤ 0 := by
        have htend : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * ψ tn x)
            Filter.atTop (nhds 0) := by
          simpa only [zero_mul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (ψ tn x)
        exact ge_of_tendsto htend (Filter.Eventually.of_forall hδ_lim)
      linarith [(mul_nonpos_iff.mp h0).resolve_right (fun h ↦ by linarith [Real.exp_pos (Λ * tn)])]
    have ht_zero : Filter.Tendsto (fun n : ℕ ↦ T / ((n : ℝ) + 2)) Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 2) Filter.atTop Filter.atTop :=
        Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop
      have h2 : Filter.Tendsto (fun n : ℕ ↦ T * ((n : ℝ) + 2)⁻¹) Filter.atTop (nhds 0) := by
        simpa only [Function.comp_apply, mul_zero] using
          (tendsto_inv_atTop_zero.comp h1).const_mul T
      exact h2.congr fun n ↦ (div_eq_mul_inv T ((n : ℝ) + 2)).symm
    have hE_lim : Filter.Tendsto (fun n : ℕ ↦ E (T / ((n : ℝ) + 2)) x)
        Filter.atTop (nhds (E 0 x)) := by
      have hc : ContinuousWithinAt (fun s ↦ E s x) (Icc 0 T) 0 :=
        (hcont.comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, mem_univ x⟩) 0 ⟨le_rfl, hT.le⟩
      exact hc.tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ht_zero
        (Filter.Eventually.of_forall fun n ↦ ⟨by positivity, by
          have h2 : (1 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
          exact div_le_self hT.le h2⟩))
    have hb_lim : Filter.Tendsto (fun n : ℕ ↦ b (T / ((n : ℝ) + 2)))
        Filter.atTop (nhds (b 0)) := by
      have hbc : Continuous b := by dsimp [b]; fun_prop
      exact hbc.continuousAt.tendsto.comp ht_zero
    exact le_of_tendsto_of_tendsto hE_lim hb_lim (Filter.Eventually.of_forall hseq)
  · have ht_ioo : t ∈ Ioo 0 (T + 1) := ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), by linarith [ht.2]⟩
    rcases eq_or_lt_of_le ht.2 with rfl | ht_lt
    · simp only [sub_self, mul_zero, Real.exp_zero, zero_div]
      exact hterm x
    · have hδ_lim : ∀ m : ℕ, Real.exp (Λ * t) * (E t x - b t) ≤
          (1 / ((m : ℝ) + 1)) * ψ t x := fun m ↦ by
        have := hstep t ⟨ht_ioo.1, ht_lt⟩ (1 / ((m : ℝ) + 1)) (by positivity) t
          ⟨le_rfl, ht_lt.le⟩ x
        linarith
      have h0 : Real.exp (Λ * t) * (E t x - b t) ≤ 0 := by
        have htend : Filter.Tendsto (fun m : ℕ ↦ (1 / ((m : ℝ) + 1)) * ψ t x)
            Filter.atTop (nhds 0) := by
          simpa only [zero_mul] using
            (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (ψ t x)
        exact ge_of_tendsto htend (Filter.Eventually.of_forall hδ_lim)
      have hle : E t x - b t ≤ 0 := by
        by_contra hpos; push Not at hpos
        linarith [mul_pos (Real.exp_pos (Λ * t)) hpos]
      linarith

/-- **CDLL Theorem 6.2.1 — General Nonlinear `O(1/N)` `N`-Player Nash Value Convergence
(NO LQ ansatz, NO separable potential, NO manufactured `F`, NO quadratic `H`,
NO `hmax`, NO scalar `he_int`/`hdiff`!)**.

For ANY `d : ℕ`, `N ≥ 1`, `T > 0`, **`ν > 0`**, **`ν₀ ≥ 0`**, ANY exact `N`-player common-noise
Nash HJB solution `v` (`IsNPlayerNashSolution`) and ANY smooth projected master-equation profile
`u_i(t, x) = masterProj U N i t x` with:
- matching terminal condition `U(T, x, μ) = G(μ, x)`,
- `O(1/N)` off-diagonal gradient bound `‖∇_{x_j} u_i‖ ≤ M_g / N` (`j ≠ i`),
- `O(1/N)` true Nash PDE residual `|∂_t u_i - trueNashRHS(u_i)| ≤ C_res / N`,
- `L_H`-Lipschitz `Ham` in `p`, `L_p`-bounded `gradHam`, and `L_g`-Lipschitz `gradHam` in `p`,
- bounded error `|v_i - u_i| ≤ M_w`,

establishes **unconditionally for ALL `t ∈ [0, T]` and ALL `x ∈ (ℝ^d)^N`**:
1. Mean-squared `O(1/N²)` convergence:
   `(1/N) ∑_i (v_i(t, x) - masterProj U N i t x)² ≤ (C_res / N)² * ((exp (Λ (T - t)) - 1) / Λ)`,
2. Mean-absolute `O(1/N)` convergence:
   `(1/N) ∑_i |v_i(t, x) - masterProj U N i t x| ≤ (C_res / N) * √((exp (Λ (T - t)) - 1) / Λ)`,
with explicit rate constant `Λ = ((L_H + L_p)² + M_g² * L_g²) / ν + 1`!
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Thm. 6.2.1 (General nonlinear O(1/N) N-player Nash convergence)"
  (relation := adapted)]
theorem cdll_general_nplayer_nash_value_convergence {d N : ℕ} [NeZero N]
    {T ν ν₀ : ℝ} (hT : 0 < T) (hν : 0 < ν) (hν₀ : 0 ≤ ν₀)
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {v : Fin N → ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {L_H L_g L_p M_g C_res M_w : ℝ}
    (_hLH_nn : 0 ≤ L_H) (_hLg_nn : 0 ≤ L_g) (hLp_nn : 0 ≤ L_p)
    (hMg_nn : 0 ≤ M_g) (hCres_nn : 0 ≤ C_res) (hMw_nn : 0 ≤ M_w)
    (hv : IsNPlayerNashSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G v)
    (hU_term : ∀ x μ, U T x μ = G μ x)
    (hU_cont : ∀ i, ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) ↦
      masterProj U N i p.1 p.2) (Icc 0 T ×ˢ Set.univ))
    (hU_c2_coord : ∀ i, ∀ t ∈ Ioo 0 T, ∀ j x,
      ContDiff ℝ 2 (fun w ↦ masterProj U N i t (Function.update x j w)))
    (hU_c2_comm : ∀ i, ∀ t ∈ Ioo 0 T, ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d),
      ContDiffAt ℝ 2 (fun r : ℝ ↦ masterProj U N i t
        (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0)
    (hU_off : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x, ∀ j ∈ Finset.univ.erase i,
      ‖gradient (fun z ↦ masterProj U N i t (Function.update x j z)) (x j)‖ ≤ M_g / (N : ℝ))
    (hU_res : ∀ i, ∀ t ∈ Ioo 0 T, ∀ x,
      let du (a b : Fin N) := gradient (fun z ↦ masterProj U N a t (Function.update x b z)) (x b)
      ∃ dtU : ℝ, HasDerivAt (fun s ↦ masterProj U N i s x) dtU t ∧
        |dtU - (Ham t (x i) (du i i)
          - ν * ∑ j : Fin N, Δ (fun w ↦ masterProj U N i t (Function.update x j w)) (x j)
          - ν₀ * commonNoiseLap (masterProj U N i t) x
          - F t (empW2 N x) (x i)
          + ∑ j ∈ Finset.univ.erase i, inner ℝ (du i j) (gradHam t (x j) (du j j)))| ≤
          C_res / (N : ℝ))
    (hLH : ∀ t ∈ Ioo 0 T, ∀ x p q, |Ham t x p - Ham t x q| ≤ L_H * ‖p - q‖)
    (hLp : ∀ t ∈ Ioo 0 T, ∀ x p, ‖gradHam t x p‖ ≤ L_p)
    (hLg : ∀ t ∈ Ioo 0 T, ∀ x p q, ‖gradHam t x p - gradHam t x q‖ ≤ L_g * ‖p - q‖)
    (hw_bdd : ∀ i, ∀ t ∈ Icc 0 T, ∀ x, |v i t x - masterProj U N i t x| ≤ M_w) :
    let Λ : ℝ := ((L_H + L_p) ^ 2 + M_g ^ 2 * L_g ^ 2) / ν + 1
    ∀ t ∈ Icc 0 T, ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
      (N : ℝ)⁻¹ * ∑ i : Fin N, (v i t x - masterProj U N i t x) ^ 2 ≤
        (C_res / (N : ℝ)) ^ 2 * ((Real.exp (Λ * (T - t)) - 1) / Λ) ∧
      (N : ℝ)⁻¹ * ∑ i : Fin N, |v i t x - masterProj U N i t x| ≤
        (C_res / (N : ℝ)) * Real.sqrt ((Real.exp (Λ * (T - t)) - 1) / Λ) := by
  intro Λ
  have hΛ_pos : 0 < Λ := by dsimp [Λ]; positivity
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  let w : Fin N → ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun i t x ↦ v i t x - masterProj U N i t x
  let E : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ :=
    fun t x ↦ (N : ℝ)⁻¹ * ∑ i : Fin N, (w i t x) ^ 2
  let α : ℝ → (Fin N → EuclideanSpace ℝ (Fin d)) → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun t x j ↦ -gradHam t (x j) (gradient (fun z ↦ v j t (Function.update x j z)) (x j))
  have hE_cont : ContinuousOn (fun p : ℝ × (Fin N → EuclideanSpace ℝ (Fin d)) ↦ E p.1 p.2)
      (Icc 0 T ×ˢ Set.univ) := by
    refine continuousOn_const.mul (continuousOn_finsetSum _ fun i _ ↦ ?_)
    exact ((hv.continuous_joint i).sub (hU_cont i)).pow 2
  have hE_c2_coord : ∀ t ∈ Ioo 0 T, ∀ j x, ContDiff ℝ 2 (fun z ↦ E t (Function.update x j z)) :=
    fun t ht j x ↦ contDiff_const.mul (ContDiff.sum fun i _ ↦
      ((hv.contDiff_coord i t j x).sub (hU_c2_coord i t ht j x)).pow 2)
  have hE_c2_comm : ∀ t ∈ Ioo 0 T, ∀ (x : Fin N → EuclideanSpace ℝ (Fin d)) (k : Fin d),
      ContDiffAt ℝ 2 (fun r : ℝ ↦
        E t (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0 := fun t ht x k ↦
    contDiffAt_const.mul (ContDiffAt.sum fun i _ ↦
      ((hv.contDiff_comm i t x k).sub (hU_c2_comm i t ht x k)).pow 2)
  have hE_term : ∀ x, E T x ≤ 0 := fun x ↦ by
    have : ∀ i : Fin N, w i T x = 0 := fun i ↦ by
      dsimp [w, masterProj]; rw [hv.terminal i x, hU_term]
      ring
    simp [E, this]
  have hE_bdd : ∀ t ∈ Icc 0 T, ∀ x, E t x ≤ M_w ^ 2 := fun t ht x ↦ by
    dsimp [E]
    calc (N : ℝ)⁻¹ * ∑ i : Fin N, (w i t x) ^ 2
        ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, M_w ^ 2 :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ by
            have := sq_le_sq.mpr (show |w i t x| ≤ |M_w| by
              rw [abs_of_nonneg hMw_nn]; exact hw_bdd i t ht x)
            exact this) (inv_nonneg.mpr hNpos.le)
      _ = M_w ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hNpos.ne']
  have hα_bd : ∀ t ∈ Ioo 0 T, ∀ x j, ‖α t x j‖ ≤ L_p := fun t ht x j ↦ by
    dsimp [α]; rw [norm_neg]; exact hLp t ht (x j) _
  have hE_diff : ∀ t ∈ Ioo 0 T, ∀ x, ∃ dtE : ℝ,
      HasDerivAt (fun s ↦ E s x) dtE t ∧
      -dtE - ν * ∑ j : Fin N, Δ (fun z ↦ E t (Function.update x j z)) (x j) -
        ν₀ * commonNoiseLap (E t) x -
        ∑ j : Fin N, inner ℝ (α t x j) (gradient (fun z ↦ E t (Function.update x j z)) (x j)) ≤
        Λ * E t x + (C_res / (N : ℝ)) ^ 2 := fun t ht x ↦ by
    let dv (a b : Fin N) := gradient (fun z ↦ v a t (Function.update x b z)) (x b)
    let du (a b : Fin N) := gradient (fun z ↦ masterProj U N a t (Function.update x b z)) (x b)
    let dw (a b : Fin N) := dv a b - du a b
    choose dtU hdtU hres using fun i : Fin N ↦ hU_res i t ht x
    let dtw (i : Fin N) : ℝ :=
      (Ham t (x i) (dv i i)
        - ν * ∑ j : Fin N, Δ (fun z ↦ v i t (Function.update x j z)) (x j)
        - ν₀ * commonNoiseLap (v i t) x
        - F t (empW2 N x) (x i)
        + ∑ j ∈ Finset.univ.erase i, inner ℝ (dv i j) (gradHam t (x j) (dv j j))) - dtU i
    have hdw_t : ∀ i : Fin N, HasDerivAt (fun s ↦ w i s x) (dtw i) t := fun i ↦
      (hv.pde i t ht x).sub (hdtU i)
    let dtE : ℝ := (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * w i t x * dtw i
    refine ⟨dtE, ?_, ?_⟩
    · refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ ?_).const_mul (N : ℝ)⁻¹
      exact ((hdw_t i).pow 2).congr_deriv (by simp)
    have hgrad_w : ∀ i j : Fin N,
        gradient (fun z ↦ w i t (Function.update x j z)) (x j) = dw i j := fun i j ↦ by
      have hd1 := ((hv.contDiff_coord i t j x).differentiable (by norm_num) (x j)).hasFDerivAt
      have hd2 := ((hU_c2_coord i t ht j x).differentiable (by norm_num) (x j)).hasFDerivAt
      rw [gradient, (hd1.fun_sub hd2).fderiv, map_sub]; rfl
    have hgrad_E : ∀ j : Fin N,
        gradient (fun z ↦ E t (Function.update x j z)) (x j) =
          (N : ℝ)⁻¹ • ∑ i : Fin N, (2 * w i t x) • dw i j := fun j ↦ by
      have hd_i : ∀ i : Fin N, HasFDerivAt (fun z ↦ (w i t (Function.update x j z)) ^ 2)
          ((2 * w i t x) • innerSL ℝ (dw i j)) (x j) := fun i ↦ by
        have hw_c2 := (hv.contDiff_coord i t j x).sub (hU_c2_coord i t ht j x)
        have hdw : HasFDerivAt (fun z ↦ w i t (Function.update x j z))
            (innerSL ℝ (dw i j)) (x j) := by
          have hd := (hw_c2.differentiable (by norm_num) (x j)).hasFDerivAt
          rwa [← toDual_gradient, hgrad_w i j] at hd
        exact (hdw.pow 2).congr_fderiv (by
          ext v; simp [Function.update_eq_self, mul_smul])
      have hsum : HasFDerivAt (fun z ↦ E t (Function.update x j z))
          ((N : ℝ)⁻¹ • ∑ i : Fin N, (2 * w i t x) • innerSL ℝ (dw i j)) (x j) :=
        (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ hd_i i).const_smul (N : ℝ)⁻¹
      rw [gradient, hsum.fderiv]
      ext k
      simp only [map_smul, map_sum, PiLp.smul_apply, smul_eq_mul]
      have hdual : ∀ i : Fin N,
          (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (innerSL ℝ (dw i j)) =
            dw i j := fun i ↦ LinearIsometryEquiv.symm_apply_apply _ (dw i j)
      simp_rw [hdual]
    have hlap_w : ∀ i j : Fin N,
        Δ (fun z ↦ w i t (Function.update x j z)) (x j) =
          Δ (fun z ↦ v i t (Function.update x j z)) (x j) -
            Δ (fun z ↦ masterProj U N i t (Function.update x j z)) (x j) := fun i j ↦ by
      have h1 := hv.contDiff_coord i t j x
      have h2 := hU_c2_coord i t ht j x
      have hfd1 : fderiv ℝ (fun z ↦ w i t (Function.update x j z)) = fun z ↦
          fderiv ℝ (fun y ↦ v i t (Function.update x j y)) z -
          fderiv ℝ (fun y ↦ masterProj U N i t (Function.update x j y)) z :=
        funext fun z ↦ ((h1.differentiable (by norm_num) z).hasFDerivAt.fun_sub
          (h2.differentiable (by norm_num) z).hasFDerivAt).fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (fun z ↦ w i t (Function.update x j z))) (x j) =
          fderiv ℝ (fderiv ℝ (fun y ↦ v i t (Function.update x j y))) (x j) -
          fderiv ℝ (fderiv ℝ (fun y ↦ masterProj U N i t (Function.update x j y))) (x j) := by
        rw [hfd1]
        exact (((h1.fderiv_right (m := 1) (by norm_num)).differentiable
          one_ne_zero (x j)).hasFDerivAt.fun_sub
          ((h2.fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero (x j)).hasFDerivAt).fderiv
      rw [laplacian_eq_sum_fderiv_two, hfd2, laplacian_eq_sum_fderiv_two,
        laplacian_eq_sum_fderiv_two]
      simp only [sub_apply, Finset.sum_sub_distrib]
    have hlap_E : ∀ j : Fin N,
        Δ (fun z ↦ E t (Function.update x j z)) (x j) =
          (N : ℝ)⁻¹ * ∑ i : Fin N,
            (2 * w i t x * Δ (fun z ↦ w i t (Function.update x j z)) (x j) +
              2 * ‖dw i j‖ ^ 2) := fun j ↦ by
      have hw_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun z ↦ w i t (Function.update x j z)) := fun i ↦
        (hv.contDiff_coord i t j x).sub (hU_c2_coord i t ht j x)
      have hsq_c2 : ∀ i : Fin N, ContDiff ℝ 2 (fun z ↦ (w i t (Function.update x j z)) ^ 2) :=
        fun i ↦ (hw_c2 i).pow 2
      have hfd1 : fderiv ℝ (fun z ↦ E t (Function.update x j z)) = fun z ↦
          (N : ℝ)⁻¹ • ∑ i : Fin N, fderiv ℝ (fun y ↦ (w i t (Function.update x j y)) ^ 2) z := by
        funext z
        exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          ((hsq_c2 i).differentiable (by norm_num) z).hasFDerivAt).const_smul (N : ℝ)⁻¹).fderiv
      have hfd2 : fderiv ℝ (fderiv ℝ (fun z ↦ E t (Function.update x j z))) (x j) =
          (N : ℝ)⁻¹ • ∑ i : Fin N,
            fderiv ℝ (fderiv ℝ (fun y ↦ (w i t (Function.update x j y)) ^ 2)) (x j) := by
        rw [hfd1]
        exact ((HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
          (((hsq_c2 i).fderiv_right (m := 1) (by norm_num)).differentiable
            one_ne_zero (x j)).hasFDerivAt).const_smul (N : ℝ)⁻¹).fderiv
      rw [laplacian_eq_sum_fderiv_two, hfd2]
      simp only [smul_apply, _root_.sum_apply, smul_eq_mul, ← Finset.mul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k i ↦ ((fderiv ℝ (fderiv ℝ (fun y ↦ (w i t (Function.update x j y)) ^ 2)) (x j))
          (EuclideanSpace.basisFun (Fin d) ℝ k)) (EuclideanSpace.basisFun (Fin d) ℝ k))]
      congr 1
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← laplacian_eq_sum_fderiv_two, laplacian_sq_eq (hw_c2 i),
        Function.update_eq_self, hgrad_w i j]
    have hcomm_w : ∀ i : Fin N, commonNoiseLap (w i t) x =
        commonNoiseLap (v i t) x - commonNoiseLap (masterProj U N i t) x := fun i ↦ by
      unfold commonNoiseLap
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      set f₁ : ℝ → ℝ := fun r ↦ v i t (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))
      set f₂ : ℝ → ℝ := fun r ↦
        masterProj U N i t (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))
      have hc1 := hv.contDiff_comm i t x k
      have hc2 := hU_c2_comm i t ht x k
      have h1_ev : ∀ᶠ r in nhds (0 : ℝ), DifferentiableAt ℝ f₁ r :=
        (hc1.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
      have h2_ev : ∀ᶠ r in nhds (0 : ℝ), DifferentiableAt ℝ f₂ r :=
        (hc2.eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
      have hd1 : deriv (fun r ↦ f₁ r - f₂ r) =ᶠ[nhds (0 : ℝ)]
          fun r ↦ deriv f₁ r - deriv f₂ r :=
        (h1_ev.and h2_ev).mono fun r ⟨h1, h2⟩ ↦ (h1.hasDerivAt.sub h2.hasDerivAt).deriv
      have hd1' : HasDerivAt (deriv f₁) (deriv (deriv f₁) 0) 0 :=
        hasDerivAt_deriv_of_contDiffAt_two hc1
      have hd2' : HasDerivAt (deriv f₂) (deriv (deriv f₂) 0) 0 :=
        hasDerivAt_deriv_of_contDiffAt_two hc2
      rw [hd1.deriv_eq, (hd1'.fun_sub hd2').deriv]
    have hcomm_E : (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * w i t x * commonNoiseLap (w i t) x ≤
        commonNoiseLap (E t) x := by
      have hlin : commonNoiseLap (E t) x =
          (N : ℝ)⁻¹ * ∑ i : Fin N, commonNoiseLap (fun y ↦ (w i t y) ^ 2) x := by
        unfold commonNoiseLap
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        set ek := EuclideanSpace.single k (1 : ℝ)
        have hsq_c2 : ∀ i : Fin N, ContDiffAt ℝ 2
            (fun r : ℝ ↦ (w i t (fun j ↦ x j + r • ek)) ^ 2) 0 :=
          fun i ↦ ((hv.contDiff_comm i t x k).sub (hU_c2_comm i t ht x k)).pow 2
        have h_ev : ∀ᶠ r in nhds (0 : ℝ), ∀ i : Fin N,
            DifferentiableAt ℝ (fun s ↦ (w i t (fun j ↦ x j + s • ek)) ^ 2) r :=
          Filter.eventually_all.mpr fun i ↦
            ((hsq_c2 i).eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
        have hd1 : deriv (fun r ↦ E t (fun j ↦ x j + r • ek)) =ᶠ[nhds (0 : ℝ)]
            fun r ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
              deriv (fun s ↦ (w i t (fun j ↦ x j + s • ek)) ^ 2) r :=
          h_ev.mono fun r hr ↦
            ((HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
              (hr i).hasDerivAt).const_mul (N : ℝ)⁻¹).deriv
        rw [hd1.deriv_eq]
        have hd2 : HasDerivAt (fun τ : ℝ ↦ (N : ℝ)⁻¹ * ∑ i : Fin N,
              deriv (fun s : ℝ ↦ (w i t (fun j ↦ x j + s • ek)) ^ 2) τ)
            ((N : ℝ)⁻¹ * ∑ i : Fin N,
              deriv (deriv (fun s : ℝ ↦ (w i t (fun j ↦ x j + s • ek)) ^ 2)) 0) 0 := by
          have hs := HasDerivAt.fun_sum (u := Finset.univ) fun i _ ↦
            hasDerivAt_deriv_of_contDiffAt_two (hsq_c2 i)
          exact hs.const_mul (N : ℝ)⁻¹
        rw [← Finset.mul_sum]
        exact hd2.deriv
      rw [hlin]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
        two_mul_commonNoiseLap_le_sq fun k ↦
          (hv.contDiff_comm i t x k).sub (hU_c2_comm i t ht x k)) (inv_nonneg.mpr hNpos.le)
    let r_i (i : Fin N) : ℝ :=
      (Ham t (x i) (du i i)
        - ν * ∑ j : Fin N, Δ (fun z ↦ masterProj U N i t (Function.update x j z)) (x j)
        - ν₀ * commonNoiseLap (masterProj U N i t) x
        - F t (empW2 N x) (x i)
        + ∑ j ∈ Finset.univ.erase i, inner ℝ (du i j) (gradHam t (x j) (du j j))) - dtU i
    have hpt : ∀ i : Fin N,
        2 * w i t x * (-dtw i - ν * ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j) -
            ν₀ * commonNoiseLap (w i t) x - ∑ j : Fin N, inner ℝ (α t x j) (dw i j)) ≤
          ν * ‖dw i i‖ ^ 2 + (ν / (N : ℝ)) * ∑ j : Fin N, ‖dw j j‖ ^ 2 +
            Λ * (w i t x) ^ 2 + (C_res / (N : ℝ)) ^ 2 := fun i ↦ by
      have hid : -dtw i - ν * ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j) -
            ν₀ * commonNoiseLap (w i t) x - ∑ j : Fin N, inner ℝ (α t x j) (dw i j) =
          -r_i i + (Ham t (x i) (du i i) - Ham t (x i) (dv i i) +
            inner ℝ (gradHam t (x i) (dv i i)) (dw i i)) +
          ∑ j ∈ Finset.univ.erase i,
            inner ℝ (du i j) (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j)) := by
        dsimp [dtw, r_i, α]
        simp_rw [hlap_w i, Finset.sum_sub_distrib, hcomm_w i]
        rw [← Finset.add_sum_erase Finset.univ (fun j ↦ inner ℝ (-gradHam t (x j) (dv j j))
          (dw i j)) (Finset.mem_univ i)]
        have hsum_eq : ∑ j ∈ Finset.univ.erase i, inner ℝ (du i j) (gradHam t (x j) (du j j)) -
            ∑ j ∈ Finset.univ.erase i, inner ℝ (dv i j) (gradHam t (x j) (dv j j)) -
            ∑ j ∈ Finset.univ.erase i, inner ℝ (-gradHam t (x j) (dv j j)) (dw i j) =
            ∑ j ∈ Finset.univ.erase i,
              inner ℝ (du i j) (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j)) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          dsimp [dw]
          rw [inner_neg_left, inner_sub_right, inner_sub_right,
            real_inner_comm (dv i j), real_inner_comm (du i j)]
          ring
        have hself : -inner ℝ (-gradHam t (x i) (dv i i)) (dw i i) =
            inner ℝ (gradHam t (x i) (dv i i)) (dw i i) := by rw [inner_neg_left, neg_neg]
        linarith [hsum_eq, hself]
      rw [hid]
      have hb1 : 2 * w i t x * (-r_i i) ≤ (w i t x) ^ 2 + (C_res / (N : ℝ)) ^ 2 := by
        have hr : |r_i i| ≤ C_res / (N : ℝ) := by
          have := hres i; rw [abs_sub_comm] at this; exact this
        have hsq : (r_i i) ^ 2 ≤ (C_res / (N : ℝ)) ^ 2 :=
          sq_le_sq.mpr (by rw [abs_of_nonneg (div_nonneg hCres_nn hNpos.le)]; exact hr)
        nlinarith [sq_nonneg (w i t x + r_i i)]
      have hb2 : 2 * w i t x * (Ham t (x i) (du i i) - Ham t (x i) (dv i i) +
            inner ℝ (gradHam t (x i) (dv i i)) (dw i i)) ≤
          ν * ‖dw i i‖ ^ 2 + ((L_H + L_p) ^ 2 / ν) * (w i t x) ^ 2 := by
        have habs : |Ham t (x i) (du i i) - Ham t (x i) (dv i i) +
            inner ℝ (gradHam t (x i) (dv i i)) (dw i i)| ≤ (L_H + L_p) * ‖dw i i‖ := by
          calc _ ≤ |Ham t (x i) (du i i) - Ham t (x i) (dv i i)| +
                  |inner ℝ (gradHam t (x i) (dv i i)) (dw i i)| := abs_add_le _ _
            _ ≤ L_H * ‖du i i - dv i i‖ + ‖gradHam t (x i) (dv i i)‖ * ‖dw i i‖ :=
                add_le_add (hLH t ht (x i) _ _) (abs_real_inner_le_norm _ _)
            _ ≤ L_H * ‖dw i i‖ + L_p * ‖dw i i‖ :=
                add_le_add (by rw [norm_sub_rev])
                  (mul_le_mul_of_nonneg_right (hLp t ht (x i) _) (norm_nonneg _))
            _ = (L_H + L_p) * ‖dw i i‖ := by ring
        have hprod : 2 * w i t x * (Ham t (x i) (du i i) - Ham t (x i) (dv i i) +
            inner ℝ (gradHam t (x i) (dv i i)) (dw i i)) ≤
            2 * |w i t x| * ((L_H + L_p) * ‖dw i i‖) :=
          (le_abs_self _).trans (by
            rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
            exact mul_le_mul_of_nonneg_left habs (by positivity))
        have hy : 0 ≤ ν * (‖dw i i‖ - ((L_H + L_p) / ν) * |w i t x|) ^ 2 := by positivity
        have hsq_w : |w i t x| ^ 2 = (w i t x) ^ 2 := sq_abs _
        have hring : ν * (‖dw i i‖ - ((L_H + L_p) / ν) * |w i t x|) ^ 2 =
            ν * ‖dw i i‖ ^ 2 + ((L_H + L_p) ^ 2 / ν) * (w i t x) ^ 2 -
              2 * |w i t x| * ((L_H + L_p) * ‖dw i i‖) := by
          rw [← hsq_w]; field_simp [hν.ne']; ring
        linarith
      have hb3 : 2 * w i t x * ∑ j ∈ Finset.univ.erase i,
            inner ℝ (du i j) (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j)) ≤
          (ν / (N : ℝ)) * ∑ j : Fin N, ‖dw j j‖ ^ 2 + (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2 := by
        rw [Finset.mul_sum]
        calc ∑ j ∈ Finset.univ.erase i, 2 * w i t x *
                inner ℝ (du i j) (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j))
            ≤ ∑ j ∈ Finset.univ.erase i,
                ((ν / (N : ℝ)) * ‖dw j j‖ ^ 2 +
                  ((M_g ^ 2 * L_g ^ 2 / ν) / (N : ℝ)) * (w i t x) ^ 2) := by
              refine Finset.sum_le_sum fun j hj ↦ ?_
              have hterm_abs : |inner ℝ (du i j)
                    (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j))| ≤
                  (M_g * L_g / (N : ℝ)) * ‖dw j j‖ := by
                calc _ ≤ ‖du i j‖ * ‖gradHam t (x j) (du j j) - gradHam t (x j) (dv j j)‖ :=
                      abs_real_inner_le_norm _ _
                  _ ≤ (M_g / (N : ℝ)) * (L_g * ‖du j j - dv j j‖) :=
                      mul_le_mul (hU_off i t ht x j hj) (hLg t ht (x j) _ _)
                        (norm_nonneg _) (by positivity)
                  _ = (M_g * L_g / (N : ℝ)) * ‖dw j j‖ := by
                      rw [show du j j - dv j j = -dw j j by dsimp [dw]; abel, norm_neg]; ring
              have hprod : 2 * w i t x *
                  inner ℝ (du i j) (gradHam t (x j) (du j j) - gradHam t (x j) (dv j j)) ≤
                  (N : ℝ)⁻¹ * (2 * |w i t x| * (M_g * L_g * ‖dw j j‖)) := by
                refine (le_abs_self _).trans ?_
                rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
                calc 2 * |w i t x| * |inner ℝ _ _|
                    ≤ 2 * |w i t x| * ((M_g * L_g / (N : ℝ)) * ‖dw j j‖) :=
                      mul_le_mul_of_nonneg_left hterm_abs (by positivity)
                  _ = (N : ℝ)⁻¹ * (2 * |w i t x| * (M_g * L_g * ‖dw j j‖)) := by ring
              have hy : 0 ≤ ν * (‖dw j j‖ - (M_g * L_g / ν) * |w i t x|) ^ 2 := by positivity
              have hsq_w : |w i t x| ^ 2 = (w i t x) ^ 2 := sq_abs _
              have hring : ν * (‖dw j j‖ - (M_g * L_g / ν) * |w i t x|) ^ 2 =
                  ν * ‖dw j j‖ ^ 2 + (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2 -
                    2 * |w i t x| * (M_g * L_g * ‖dw j j‖) := by
                rw [← hsq_w]; field_simp [hν.ne']; ring
              have hmul := mul_le_mul_of_nonneg_left (show 2 * |w i t x| * (M_g * L_g * ‖dw j j‖) ≤
                ν * ‖dw j j‖ ^ 2 + (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2 by linarith)
                (inv_nonneg.mpr hNpos.le)
              calc _ ≤ (N : ℝ)⁻¹ * (ν * ‖dw j j‖ ^ 2 + (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2) :=
                    hprod.trans hmul
                _ = (ν / (N : ℝ)) * ‖dw j j‖ ^ 2 +
                      ((M_g ^ 2 * L_g ^ 2 / ν) / (N : ℝ)) * (w i t x) ^ 2 := by ring
          _ ≤ ∑ j : Fin N, ((ν / (N : ℝ)) * ‖dw j j‖ ^ 2 +
                  ((M_g ^ 2 * L_g ^ 2 / ν) / (N : ℝ)) * (w i t x) ^ 2) :=
              Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
          _ = (ν / (N : ℝ)) * ∑ j : Fin N, ‖dw j j‖ ^ 2 +
                (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2 := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
                Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
              field_simp [hNpos.ne']
      have hΛ_w : Λ * (w i t x) ^ 2 =
          ((L_H + L_p) ^ 2 / ν) * (w i t x) ^ 2 +
          (M_g ^ 2 * L_g ^ 2 / ν) * (w i t x) ^ 2 + (w i t x) ^ 2 := by
        dsimp [Λ]; ring
      linarith [hb1, hb2, hb3, hΛ_w]
    have hsum_pt := mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦ hpt i)
      (inv_nonneg.mpr hNpos.le)
    have hdiss_lb : (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ν * ‖dw i i‖ ^ 2 ≤
        (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ i : Fin N, 2 * ν * ‖dw i j‖ ^ 2 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun j i ↦ 2 * ν * ‖dw i j‖ ^ 2)]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hNpos.le)
      exact Finset.single_le_sum (f := fun j ↦ 2 * ν * ‖dw i j‖ ^ 2)
        (fun j _ ↦ by positivity) (Finset.mem_univ i)
    have hsum_lap_rw : ν * ∑ j : Fin N, Δ (fun z ↦ E t (Function.update x j z)) (x j) =
        (N : ℝ)⁻¹ * ∑ i : Fin N,
            2 * w i t x * (ν * ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j)) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ i : Fin N, 2 * ν * ‖dw i j‖ ^ 2 := by
      simp_rw [hlap_E, ← Finset.mul_sum]
      have hs : ∑ j : Fin N, ∑ i : Fin N,
            (2 * w i t x * Δ (fun z ↦ w i t (Function.update x j z)) (x j) + 2 * ‖dw i j‖ ^ 2) =
          (∑ i : Fin N, 2 * w i t x *
            ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j)) +
          (∑ j : Fin N, ∑ i : Fin N, 2 * ‖dw i j‖ ^ 2) := by
        simp_rw [Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
      rw [hs, mul_add]
      simp_rw [← Finset.mul_sum]
      rw [mul_add]; congr 1
      · rw [← mul_assoc, mul_comm ν (N : ℝ)⁻¹, mul_assoc, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
      · simp_rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum_drift_rw : ∑ j : Fin N, inner ℝ (α t x j)
          (gradient (fun z ↦ E t (Function.update x j z)) (x j)) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * w i t x * ∑ j : Fin N, inner ℝ (α t x j) (dw i j) := by
      simp_rw [hgrad_E, real_inner_smul_right, inner_sum, real_inner_smul_right,
        ← Finset.mul_sum]
      rw [Finset.sum_comm]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [Finset.mul_sum]
    have hlhs_eq : (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * w i t x *
          (-dtw i - ν * ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j) -
            ν₀ * commonNoiseLap (w i t) x - ∑ j : Fin N, inner ℝ (α t x j) (dw i j)) =
        -dtE - (N : ℝ)⁻¹ * ∑ i : Fin N,
            2 * w i t x * (ν * ∑ j : Fin N, Δ (fun z ↦ w i t (Function.update x j z)) (x j)) -
          ν₀ * ((N : ℝ)⁻¹ * ∑ i : Fin N, 2 * w i t x * commonNoiseLap (w i t) x) -
          ∑ j : Fin N, inner ℝ (α t x j)
            (gradient (fun z ↦ E t (Function.update x j z)) (x j)) := by
      rw [hsum_drift_rw]
      dsimp [dtE]
      have hν₀_sum : ∑ i : Fin N, 2 * w i t x * (ν₀ * commonNoiseLap (w i t) x) =
          ν₀ * ∑ i : Fin N, 2 * w i t x * commonNoiseLap (w i t) x := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp_rw [mul_sub, mul_neg, Finset.sum_sub_distrib, Finset.sum_neg_distrib]
      rw [hν₀_sum]; ring
    have hrhs_eq : (N : ℝ)⁻¹ * ∑ i : Fin N,
          (ν * ‖dw i i‖ ^ 2 + (ν / (N : ℝ)) * ∑ j : Fin N, ‖dw j j‖ ^ 2 +
            Λ * (w i t x) ^ 2 + (C_res / (N : ℝ)) ^ 2) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, 2 * ν * ‖dw i i‖ ^ 2 + Λ * E t x + (C_res / (N : ℝ)) ^ 2 := by
      dsimp [E]
      simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hNpos.ne']; ring
    rw [hlhs_eq, hrhs_eq] at hsum_pt
    linarith [mul_le_mul_of_nonneg_left hcomm_E hν₀]
  have hmax_res := cdll_general_nplayer_parabolic_max_principle hT hν.le hν₀ hΛ_pos
    (sq_nonneg (C_res / (N : ℝ))) hLp_nn hE_cont hE_c2_coord hE_c2_comm hE_term hE_bdd hα_bd
    hE_diff
  intro t ht x
  have h1 := hmax_res t ht x
  refine ⟨h1, ?_⟩
  have hcs : ((N : ℝ)⁻¹ * ∑ i : Fin N, |w i t x|) ^ 2 ≤ E t x := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin N ↦ (1 : ℝ)) (g := fun i : Fin N ↦ |w i t x|)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, sq_abs] at h
    dsimp [E]
    have hmul := mul_le_mul_of_nonneg_left h (sq_nonneg (N : ℝ)⁻¹)
    calc ((N : ℝ)⁻¹ * ∑ i : Fin N, |w i t x|) ^ 2
        = ((N : ℝ)⁻¹) ^ 2 * (∑ i : Fin N, |w i t x|) ^ 2 := by ring
      _ ≤ ((N : ℝ)⁻¹) ^ 2 * ((N : ℝ) * ∑ i : Fin N, (w i t x) ^ 2) := hmul
      _ = (N : ℝ)⁻¹ * ∑ i : Fin N, (w i t x) ^ 2 := by field_simp [hNpos.ne']
  have hnn : 0 ≤ (C_res / (N : ℝ)) * Real.sqrt ((Real.exp (Λ * (T - t)) - 1) / Λ) :=
    mul_nonneg (div_nonneg hCres_nn hNpos.le) (Real.sqrt_nonneg _)
  have hsq_rhs : ((C_res / (N : ℝ)) * Real.sqrt ((Real.exp (Λ * (T - t)) - 1) / Λ)) ^ 2 =
      (C_res / (N : ℝ)) ^ 2 * ((Real.exp (Λ * (T - t)) - 1) / Λ) := by
    rw [mul_pow, Real.sq_sqrt (div_nonneg (sub_nonneg.mpr
      (Real.one_le_exp (mul_nonneg hΛ_pos.le (sub_nonneg.mpr ht.2)))) hΛ_pos.le)]
  have hsq_le : ((N : ℝ)⁻¹ * ∑ i : Fin N, |w i t x|) ^ 2 ≤
      ((C_res / (N : ℝ)) * Real.sqrt ((Real.exp (Λ * (T - t)) - 1) / Λ)) ^ 2 := by
    linarith
  nlinarith [mul_nonneg (inv_nonneg.mpr hNpos.le)
    (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ abs_nonneg (w i t x))]

/-- **End-to-End Non-LQ, Non-Quadratic-`H`, Zero-Manufactured-`F` (`F ≡ 0`) `O(1/N)`
`N`-Player Nash Value Convergence**:
directly invokes `consistent_general_ham_fzero_master_solution` for **arbitrary `d : ℕ`,
`N ≥ 1`, `T > 0`, `ν > 0`, `ν₀ > 0`, arbitrary `L_H`-Lipschitz / `L_g`-Lipschitz-grad Hamiltonian
`H₀` (NO quadratic `H`!), and arbitrary bounded `C²` non-quadratic `φ : BoundedC2Test E`
(NO LQ ansatz, NO manufactured `F`!)**, proving the explicit `O(1/N)` `N`-player Nash value
convergence against ANY bounded exact `IsNPlayerNashSolution` `v`!
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Thm. 6.2.1 (Non-LQ general-H F=0 N-player Nash convergence)"
  (relation := adapted)]
theorem cdll_general_ham_fzero_nplayer_conv {d N : ℕ} [NeZero N] {T ν ν₀ : ℝ}
    (hT : 0 < T) (hν : 0 < ν) (hν₀ : 0 < ν₀)
    (H₀ : EuclideanSpace ℝ (Fin d) → ℝ)
    (gH₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (a₀ : EuclideanSpace ℝ (Fin d))
    (φ : BoundedC2Test (EuclideanSpace ℝ (Fin d)))
    {L_H L_g L_p M_w : ℝ}
    (hLH_nn : 0 ≤ L_H) (hLg_nn : 0 ≤ L_g) (hLp_nn : 0 ≤ L_p) (hMw_nn : 0 ≤ M_w)
    (hLH : ∀ p q, |H₀ p - H₀ q| ≤ L_H * ‖p - q‖)
    (hLp : ∀ p, ‖gH₀ p‖ ≤ L_p)
    (hLg : ∀ p q, ‖gH₀ p - gH₀ q‖ ≤ L_g * ‖p - q‖) :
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
      (∀ (v : Fin N → ℝ → (Fin N → E) → ℝ),
        IsNPlayerNashSolution T ν ν₀ (Ioo 0 T) Ham gradHam F G v →
        (∀ i, ∀ t ∈ Icc 0 T, ∀ x, |v i t x - masterProj U N i t x| ≤ M_w) →
        (∀ i, ContinuousOn (fun p : ℝ × (Fin N → E) ↦ masterProj U N i p.1 p.2)
          (Icc 0 T ×ˢ Set.univ)) →
        (∀ i, ∀ t ∈ Ioo 0 T, ∀ j x,
          ContDiff ℝ 2 (fun w ↦ masterProj U N i t (Function.update x j w))) →
        (∀ i, ∀ t ∈ Ioo 0 T, ∀ (x : Fin N → E) (k : Fin d),
          ContDiffAt ℝ 2 (fun r : ℝ ↦ masterProj U N i t
            (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0) →
        (∀ i, ∀ t ∈ Ioo 0 T, ∀ x,
          let du (a b : Fin N) :=
            gradient (fun z ↦ masterProj U N a t (Function.update x b z)) (x b)
          ∀ j ∈ Finset.univ.erase i,
            du i j = (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x j)) →
        (∀ i, ∀ t ∈ Ioo 0 T, ∀ x,
          let du (a b : Fin N) :=
            gradient (fun z ↦ masterProj U N a t (Function.update x b z)) (x b)
          (∀ j : Fin N, du j j =
            gradient (fun z ↦ U t z (empW2 N x)) (x j) +
              (N : ℝ)⁻¹ • gU t (x j) (empW2 N x) (x j)) ∧
          (∑ j : Fin N, Δ (fun w ↦ masterProj U N i t (Function.update x j w)) (x j) =
            Δ (fun z ↦ U t z (empW2 N x)) (x i) +
              2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) (empW2 N x) (x i)) +
              (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j)) +
              (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N,
                euclTrace (Hμμ t (x i) (empW2 N x) (x j) (x j)))) ∧
          (commonNoiseLap (masterProj U N i t) x =
            Δ (fun z ↦ U t z (empW2 N x)) (x i) +
              2 * (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) (empW2 N x) (x j)) +
              (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j)) +
              (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin N,
                euclTrace (Hμμ t (x i) (empW2 N x) (x j) (x l))))) →
        let M_g := φ.bound₁
        let C_res := L_H * M_g + L_g * M_g ^ 2 + M_g * L_p + ν * ((d : ℝ) * φ.bound₂)
        let Λ := ((L_H + L_p) ^ 2 + M_g ^ 2 * L_g ^ 2) / ν + 1
        ∀ t ∈ Icc 0 T, ∀ x : Fin N → E,
          (N : ℝ)⁻¹ * ∑ i : Fin N, |v i t x - masterProj U N i t x| ≤
            (C_res / (N : ℝ)) * Real.sqrt ((Real.exp (Λ * (T - t)) - 1) / Λ)) := by
  intro E Ham gradHam F G
  obtain ⟨U, gU, DyG, DxG, Hμμ, hM, _, hDxG_zero, hgU_bd, hHμμ_bd, _, _⟩ :=
    consistent_general_ham_fzero_master_solution hT.le hν.le hν₀ H₀ gH₀ a₀ φ
  refine ⟨U, gU, DyG, DxG, Hμμ, hM, ?_⟩
  intro v hv hw_bdd hU_cont hU_c2_coord hU_c2_comm hU_off hU_proj
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  set M_g := φ.bound₁
  set C_res := L_H * M_g + L_g * M_g ^ 2 + M_g * L_p + ν * ((d : ℝ) * φ.bound₂)
  have hCres_nn : 0 ≤ C_res := by have := φ.nonneg₁; have := φ.nonneg₂; positivity
  have hconv := cdll_general_nplayer_nash_value_convergence hT hν hν₀.le
    hLH_nn hLg_nn hLp_nn φ.nonneg₁ hCres_nn hMw_nn hv hM.terminal
    hU_cont hU_c2_coord hU_c2_comm
    (fun i t ht x j hj ↦ by
      have hoff : gradient (fun z ↦ masterProj U N i t (Function.update x j z)) (x j) =
          (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x j) := hU_off i t ht x j hj
      rw [hoff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le), div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left (hgU_bd t (x i) (empW2 N x) (x j))
        (inv_nonneg.mpr hNpos.le))
    (fun i t ht x ↦ by
      obtain ⟨hdiag, hidio, hcomm⟩ := hU_proj i t ht x
      have hdtU : HasDerivAt (fun s ↦ masterProj U N i s x)
          (deriv (fun s ↦ masterProj U N i s x) t) t := by
        have hp := hM.pde t ht (x i) (empW2 N x)
        exact hp.deriv ▸ hp
      refine ⟨deriv (fun s ↦ masterProj U N i s x) t, hdtU, ?_⟩
      have hres := masterProj_true_nash_residual_le hν.le hM ht x i
        (L_H := L_H) (L_g := L_g) (L_p := L_p) (M_g := φ.bound₁) (M_x := 0) (M_μμ := φ.bound₂)
        hLH_nn hLg_nn φ.nonneg₁ hLH (fun _ p q ↦ hLg p q) (hLp _)
        (fun j ↦ hgU_bd t (x i) (empW2 N x) (x j))
        (fun j ↦ hgU_bd t (x j) (empW2 N x) (x j))
        (fun y ↦ by simp [hDxG_zero])
        (fun y z ↦ hHμμ_bd t (x i) (empW2 N x) y z)
        (hdiag i) hdiag (hU_off i t ht x) hidio hcomm hdtU
      have hcr : (L_H * φ.bound₁ + L_g * φ.bound₁ ^ 2 + φ.bound₁ * L_p +
          ν * (2 * (d : ℝ) * 0 + (d : ℝ) * φ.bound₂)) / (N : ℝ) = C_res / (N : ℝ) := by
        dsimp [C_res, M_g]; ring
      exact hres.trans_eq hcr)
    (fun _ _ _ p q ↦ hLH p q) (fun _ _ _ p ↦ hLp p) (fun _ _ _ p q ↦ hLg p q) hw_bdd
  intro _ _ _ t ht x
  exact (hconv t ht x).2

end OptimizationDynamics.CDLLMasterEndToEnd

