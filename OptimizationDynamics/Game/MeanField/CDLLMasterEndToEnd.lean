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
**`e(t) ≤ (C_res / N) * ((exp (L * (T - t)) - 1) / L)`** for all `t ∈ [0, T]`! -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (O(1/N) backward parabolic Grönwall bound)" (relation := adapted)]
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
an explicit `O(1/N)` common-noise `N`-player Nash residual! -/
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
   `∑_{j ≠ i} ⟪∇_j v^{N,i}, ∇_j v^{N,j}⟫`! -/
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
`(c² T / (2 N²)) ‖x_i - m_N(x)‖² + ν d (2 log(1 + c T) + c T) / N`**! -/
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
`IsConsistentMasterEquationSolution` AND proves the uniform `O(1/N)` `Hμμ` trace bound! -/
@[main_result, cite carmonadelarue2018
  "Section 3.3.3 & Vol. II Ch. 6 (LQ common-noise specialization)" (relation := specializes)]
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
