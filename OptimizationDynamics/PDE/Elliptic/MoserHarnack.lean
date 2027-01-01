/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
public import OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd
public import OptimizationDynamics.PDE.Viscosity.KrylovSafonovRegularity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import OptimizationDynamics.Meta.Provenance

/-! # Full De Giorgi–Nash–Moser Harnack inequality and interior `C^{0,α}` decay

Completes the De Giorgi–Nash–Moser regularity package (Gilbarg–Trudinger Theorems 8.18, 8.20,
and 8.22) by chaining `DeGiorgiMoserIteration`, `PoincareWirtingerInd`, and
`KrylovSafonovRegularity`:

1. **Logarithmic Caccioppoli & uniform scale-invariant BMO bound (`log_caccioppoli`,
   `log_supersol_bmo_l2_box`)**:
   for ALL `d : ℕ`, ALL measurable (possibly discontinuous and non-symmetric!) uniformly elliptic
   matrices `A`, and ANY strictly positive `C¹` weak supersolution `u` of `-div(A ∇u) ≥ 0`:
   - `∫⁻ ζ² ‖∇(log u)‖₂² ≤ ofReal (4 (Λ / λ)²) * ∫⁻ ‖∇ζ‖₂²`;
   - Chained with `PoincareWirtingerInd.poincare_wirtinger_box_l2`, yields the scale-invariant
     `L²` BMO estimate `(L^d)⁻¹ ∫_Q (log u - (log u)_Q)² ≤ (18 / d) (4 √d)^d (Λ / λ)²`.
2. **Negative-exponent Caccioppoli & Moser infimum bound (`caccioppoli_inv_power_weighted`,
   `moser_inf_bound_ball`)**:
   for ALL `β > 0` (even sharper factor `(2 β / (2 β + 1))² ≤ 1`!), ALL `d = n + 3 ≥ 3`, and
   **ALL `p₀ > 0`**, chaining into `DeGiorgiMoserIteration.moser_iteration_essSup` proves:
   `∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))), ofReal (u x)⁻¹ ≤
     ofReal (C_inv^(d / (2 p₀)) * 4^(d (d - 2) / (4 p₀)) * R^(-d / p₀)) *
       (∫⁻_{B_R(x₀)} (ofReal (u y)⁻¹)^{p₀})^(1 / p₀)`.
3. **Exponential-BMO crossover, full Moser Harnack inequality, and `C^{0,α}` decay
   (`exp_bmo_crossover`, `moser_full_harnack_ball`, `harnack_oscillation_shrink`,
   `moser_holder_decay_from_harnack`)**:
   - Arbitrary measure-space exponential-BMO crossover;
   - Scale-invariant pointwise Harnack `u x ≤ C_H * u y` on `euclBall x₀ (R / 2)`;
   - Exact oscillation shrink `osc_{B_{R/2}} u ≤ ((C_H - 1) / (C_H + 1)) * osc_{B_R} u`;
   - Chained into `KrylovSafonovRegularity.holder_osc_continuous_decay` for interior `C^{0,α}`
     Hölder oscillation decay!

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Matrix
open scoped Topology ENNReal NNReal BigOperators Matrix
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
open OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerBox
open OptimizationDynamics.PDE.Elliptic.PoincareWirtingerInd

namespace OptimizationDynamics.PDE.Elliptic.MoserHarnack

section Helpers

lemma matrix_entry_abs_le {d : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    (x : Fin d → ℝ) (i j : Fin d) : |A x i j| ≤ Lam := by
  have h := hA_bd x (Pi.single j 1)
  have hsingle : euclNormSq (Pi.single j (1 : ℝ)) = 1 := by
    unfold euclNormSq
    rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
      (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
    simp
  have hle : (A x i j) ^ 2 ≤ euclNormSq (A x *ᵥ Pi.single j 1) := by
    have : (A x *ᵥ Pi.single j 1) i = A x i j := by simp [Matrix.mulVec]
    rw [← this]
    exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((A x *ᵥ Pi.single j 1) k))
      (Finset.mem_univ i)
  rw [hsingle, mul_one] at h
  nlinarith [hle.trans h, sq_abs (A x i j), abs_nonneg (A x i j)]

lemma matrix_dot_abs_le {d : ℕ} {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ}
    (hLam : 0 ≤ Lam) (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    (x ξ η : Fin d → ℝ) :
    |dotProduct (A x *ᵥ ξ) η| ≤
      Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A x *ᵥ ξ) η
  have h1 : (dotProduct (A x *ᵥ ξ) η) ^ 2 ≤
      (Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η)) ^ 2 := by
    calc (dotProduct (A x *ᵥ ξ) η) ^ 2
        ≤ euclNormSq (A x *ᵥ ξ) * euclNormSq η := hcs
      _ ≤ (Lam ^ 2 * euclNormSq ξ) * euclNormSq η :=
          mul_le_mul_of_nonneg_right (hA_bd x ξ) (euclNormSq_nonneg η)
      _ = (Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (euclNormSq_nonneg ξ),
            Real.sq_sqrt (euclNormSq_nonneg η)]
  have hr_nn : 0 ≤ Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η) := by positivity
  exact (sq_le_sq₀ (abs_nonneg _) hr_nn).mp (by rwa [sq_abs])

lemma integrable_matrix_dot_grad {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {Lam : ℝ} (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u φ : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hφ : ContDiff ℝ 1 φ)
    (hφ_cs : HasCompactSupport φ) :
    Integrable (fun x : Fin d → ℝ ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) volume := by
  have hmeas : AEStronglyMeasurable
      (fun x ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) volume := by
    refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
    have h1 : Measurable (fun x ↦ (A x *ᵥ gradVec u x) i) :=
      Finset.measurable_sum Finset.univ fun j _ ↦
        (hA_meas i j).mul (continuous_partialDeriv hu j).measurable
    exact h1.mul (continuous_partialDeriv hφ i).measurable
  let dom : (Fin d → ℝ) → ℝ := fun x ↦
    ∑ i : Fin d, ∑ j : Fin d, Lam * |partialDeriv u j x| * |partialDeriv φ i x|
  have hdom_c : Continuous dom :=
    continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
      (continuous_const.mul (continuous_partialDeriv hu j).abs).mul
        (continuous_partialDeriv hφ i).abs
  have hdom_cs : HasCompactSupport dom := by
    refine HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ ?_
    by_contra hnot
    have h0 : ∀ i, partialDeriv φ i x = 0 := fun i ↦ by
      have hf0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
        hnot (tsupport_fderiv_subset ℝ hm)
      unfold partialDeriv; rw [hf0]; simp
    exact hx (by simp [dom, h0])
  refine (hdom_c.integrable_of_hasCompactSupport hdom_cs).mono' hmeas
    (Eventually.of_forall fun x ↦ ?_)
  calc ‖dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)‖
      = |∑ i, ∑ j, A x i j * partialDeriv u j x * partialDeriv φ i x| := by
        rw [Real.norm_eq_abs]; unfold dotProduct Matrix.mulVec gradVec
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
    _ ≤ ∑ i, |∑ j, A x i j * partialDeriv u j x * partialDeriv φ i x| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i, ∑ j, |A x i j * partialDeriv u j x * partialDeriv φ i x| :=
        Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
    _ ≤ dom x := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
        rw [abs_mul, abs_mul]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (matrix_entry_abs_le hLam hA_bd x i j) (abs_nonneg _))
          (abs_nonneg _)

lemma contDiff_pos_rpow {d : ℕ} (γ : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x) :
    ContDiff ℝ 1 (fun x ↦ (u x) ^ γ) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((Real.contDiffAt_rpow_const (Or.inl (hu_pos x).ne')).comp x hu.contDiffAt)

lemma partialDeriv_pos_rpow {d : ℕ} (γ : ℝ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y ↦ (u y) ^ γ) i x = γ * (u x) ^ (γ - 1) * partialDeriv u i x := by
  have hdu := (hu.differentiable (by decide) x).hasFDerivAt
  have hr : HasDerivAt (fun r : ℝ ↦ r ^ γ) (γ * (u x) ^ (γ - 1)) (u x) :=
    Real.hasDerivAt_rpow_const (Or.inl (hu_pos x).ne')
  have hd := hr.comp_hasFDerivAt x hdu
  unfold partialDeriv
  change fderiv ℝ ((fun r : ℝ ↦ r ^ γ) ∘ u) x (Pi.single i 1) = _
  rw [hd.fderiv]
  simp

lemma contDiff_pos_log {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x) :
    ContDiff ℝ 1 (fun x ↦ Real.log (u x)) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact (Real.contDiffAt_log.mpr (hu_pos x).ne').comp x hu.contDiffAt

lemma partialDeriv_pos_log {d : ℕ} {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y ↦ Real.log (u y)) i x = (u x)⁻¹ * partialDeriv u i x := by
  have hdu := (hu.differentiable (by decide) x).hasFDerivAt
  have hd := (Real.hasDerivAt_log (hu_pos x).ne').comp_hasFDerivAt x hdu
  unfold partialDeriv
  change fderiv ℝ (Real.log ∘ u) x (Pi.single i 1) = _
  rw [hd.fderiv]
  simp

end Helpers

section LogCaccioppoliAndBMO

/-- **Unconditional `d`-D logarithmic Caccioppoli inequality** (ALL `d : ℕ`, measurable
discontinuous non-symmetric uniformly elliptic `A`, strictly positive `C¹` weak supersolution `u`
of `-div(A ∇u) ≥ 0`, any `C¹_c` cutoff `ζ`):
`∫⁻ ζ² ‖∇(log u)‖₂² ≤ ofReal (4 (Λ / λ)²) * ∫⁻ ‖∇ζ‖₂²`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem log_caccioppoli {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hsuper : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    ∫⁻ x : Fin d → ℝ,
        ENNReal.ofReal (ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) ≤
      ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x)) := by
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * (u x) ^ (-1 : ℝ)
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_pos_rpow (-1) hu hu_pos)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
  have htest := hsuper φ hφ_c1 hφ_cs hφ_nn
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x)
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      2 * ζ x * (u x)⁻¹ * partialDeriv ζ i x -
      ζ x ^ 2 * (u x)⁻¹ ^ 2 * partialDeriv u i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_pos_rpow (-1) hu hu_pos) i x,
      partialDeriv_pos_rpow (-1) hu hu_pos i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    have hu1 : (u x) ^ (-1 : ℝ) = (u x)⁻¹ := Real.rpow_neg_one (u x)
    have hu2 : (u x) ^ ((-1 : ℝ) - 1) = (u x)⁻¹ ^ 2 := by
      rw [show (-1 : ℝ) - 1 = -2 by norm_num, Real.rpow_neg (hu_pos x).le, inv_pow]
      norm_cast
    rw [hz2, hu1, hu2]; ring
  have hpt : ∀ x,
      dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
        (2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x := fun x ↦ by
    have hlog_sq : euclNormSq (gradVec (fun y ↦ Real.log (u y)) x) =
        (u x)⁻¹ ^ 2 * euclNormSq (gradVec u x) := by
      unfold euclNormSq gradVec
      simp_rw [partialDeriv_pos_log hu hu_pos _ x, mul_pow]
      rw [← Finset.mul_sum]
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) -
        ζ x ^ 2 * (u x)⁻¹ ^ 2 * dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : lam * Xf x ≤
        ζ x ^ 2 * (u x)⁻¹ ^ 2 * dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ ζ x ^ 2 * (u x)⁻¹ ^ 2 := by positivity
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; rw [hlog_sq]; linarith
    have h2 : 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
        (lam / 2) * Xf x + (2 * Lam ^ 2 / lam) * Yf x := by
      set P : ℝ := |ζ x| * (u x)⁻¹ * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x))
      have hbd1 : 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
          2 * Lam * P * Q := by
        have hdot_bd := matrix_dot_abs_le hLam hA_bd x (gradVec u x) (gradVec ζ x)
        have hc : 0 ≤ 2 * |ζ x| * (u x)⁻¹ := by
          exact mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _))
            (inv_nonneg.mpr (hu_pos x).le)
        calc 2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)
            ≤ |2 * ζ x * (u x)⁻¹ * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := le_abs_self _
          _ = 2 * |ζ x| * (u x)⁻¹ * |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_pos (inv_pos.mpr (hu_pos x))]
          _ ≤ 2 * |ζ x| * (u x)⁻¹ *
                (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
              mul_le_mul_of_nonneg_left hdot_bd hc
          _ = 2 * Lam * P * Q := by dsimp only [P, Q]; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]; rw [hlog_sq, mul_pow, mul_pow, sq_abs,
          Real.sq_sqrt (euclNormSq_nonneg _)]
        ring
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]; rw [Real.sq_sqrt (euclNormSq_nonneg _)]
      have hyoung : 2 * Lam * P * Q ≤ (lam / 2) * P ^ 2 + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
        have hnn : 0 ≤ ((lam / 2) * P - Lam * Q) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hnn (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
        have heq : (lam / 2)⁻¹ * ((lam / 2) * P - Lam * Q) ^ 2 =
            (lam / 2) * P ^ 2 - 2 * Lam * P * Q + (2 * Lam ^ 2 / lam) * Q ^ 2 := by
          field_simp [hlam.ne']; ring
        linarith
      rw [hP2, hQ2] at hyoung
      linarith
    rw [hdot_split]; linarith
  have hXf_c : Continuous Xf :=
    (hζ.continuous.pow 2).mul
      (continuous_finsetSum Finset.univ fun i _ ↦
        (continuous_partialDeriv (contDiff_pos_log hu hu_pos) i).pow 2)
  have hXf_cs : HasCompactSupport Xf := hζ2_cs.mul_right
  have hXf_i : Integrable Xf volume := hXf_c.integrable_of_hasCompactSupport hXf_cs
  have hYf_c : Continuous Yf :=
    continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2
  have hYf_cs : HasCompactSupport Yf := by
    simpa only [mul_one] using hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hζ_cs
  have hYf_i : Integrable Yf volume := hYf_c.integrable_of_hasCompactSupport hYf_cs
  have hdot_i := integrable_matrix_dot_grad hLam hA_meas hA_bd hu hφ_c1 hφ_cs
  have hI1 : Integrable (fun x ↦ (2 * Lam ^ 2 / lam) * Yf x) volume := hYf_i.const_mul _
  have hI2 : Integrable (fun x ↦ (lam / 2) * Xf x) volume := hXf_i.const_mul _
  have hmono : ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
      ∫ x, ((2 * Lam ^ 2 / lam) * Yf x - (lam / 2) * Xf x) :=
    integral_mono hdot_i (hI1.sub hI2) hpt
  rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
  have hint : ∫ x, Xf x ≤ 4 * (Lam / lam) ^ 2 * ∫ x, Yf x := by
    have h1 : (lam / 2) * ∫ x, Xf x ≤ (2 * Lam ^ 2 / lam) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr (by linarith : 0 ≤ lam / 2))
    have hl : (lam / 2)⁻¹ * ((lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by field_simp [hlam.ne']
    have hr : (lam / 2)⁻¹ * ((2 * Lam ^ 2 / lam) * ∫ x, Yf x) =
        4 * (Lam / lam) ^ 2 * ∫ x, Yf x := by field_simp [hlam.ne']; ring
    linarith
  rw [← ofReal_integral_eq_lintegral_ofReal hXf_i (Eventually.of_forall fun _ ↦
        mul_nonneg (sq_nonneg _) (euclNormSq_nonneg _)),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hint

/-- **Uniform scale-invariant `L²` BMO estimate for `log u`** on any coordinate cube
`Q = pwBox (x₀ - L/2) (x₀ + L/2) ⊂ ℝ^d` (`d ≥ 1`, side length `L > 0`):
chaining `log_caccioppoli` with `PoincareWirtingerInd.poincare_wirtinger_box_l2` gives
`(L^d)⁻¹ ∫_Q (log u - (log u)_Q)² ≤ (18 / d) * (4 √d)^d * (Λ / λ)²`,
completely independent of `u`, `x₀`, and `L`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem log_supersol_bmo_l2_box {d : ℕ} (hd : 0 < d) (x₀ : Fin d → ℝ) {L : ℝ} (hL : 0 < L)
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsuper : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    let a : Fin d → ℝ := fun i ↦ x₀ i - L / 2
    let b : Fin d → ℝ := fun i ↦ x₀ i + L / 2
    let Q := pwBox a b
    let avgLog := (L ^ d)⁻¹ * ∫ x in Q, Real.log (u x)
    (L ^ d)⁻¹ * ∫ x in Q, (Real.log (u x) - avgLog) ^ 2 ≤
      (18 / (d : ℝ)) * (4 * Real.sqrt (d : ℝ)) ^ d * (Lam / lam) ^ 2 := by
  intro a b Q avgLog
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hab : ∀ i : Fin d, a i < b i := fun i ↦ by dsimp [a, b]; linarith
  have hba : ∀ i : Fin d, b i - a i = L := fun i ↦ by dsimp [a, b]; ring
  have hprod_eq : ∏ i : Fin d, (b i - a i) = L ^ d := by
    simp_rw [hba]; simp [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlog_c1 : ContDiff ℝ 1 (fun x ↦ Real.log (u x)) := contDiff_pos_log hu hu_pos
  have hpw := poincare_wirtinger_box_l2 (d := d) (a := a) (b := b) (M := L)
    hab (fun i ↦ (hba i).le) hL.le
    hlog_c1.continuous.continuousOn
    (fun i ↦ (continuous_partialDeriv hlog_c1 i).continuousOn)
    (fun i x _ ↦ by
      have hf := (hlog_c1.differentiable (by decide) x).hasFDerivAt
      have hupd : HasDerivAt (fun s : ℝ ↦ Function.update x i s) (Pi.single i 1) (x i) := by
        refine hasDerivAt_pi.mpr fun j ↦ ?_
        by_cases hj : j = i
        · subst hj; simpa [Function.update_self] using hasDerivAt_id' (x j)
        · have heq : (fun s : ℝ ↦ Function.update x i s j) = fun _ ↦ x j :=
            funext fun s ↦ Function.update_of_ne hj s x
          rw [heq]; simpa [Pi.single_eq_of_ne hj] using hasDerivAt_const (x i) (x j)
      have hf_upd : HasFDerivAt (fun y ↦ Real.log (u y)) (fderiv ℝ (fun y ↦ Real.log (u y)) x)
          (Function.update x i (x i)) := by simpa only [Function.update_eq_self] using hf
      exact (hf_upd.comp_hasDerivAt (x i) hupd).hasDerivWithinAt)
  dsimp only at hpw
  rw [hprod_eq] at hpw
  -- Place a radial `ballCutoff` equal to `1` on `Q`, supported in `euclBall x₀ (2 R₁)`.
  let R₁ : ℝ := Real.sqrt (d : ℝ) * L
  have hR₁_pos : 0 < R₁ := by positivity
  let ζ := ballCutoff x₀ R₁ (2 * R₁)
  have hQ_sub : Q ⊆ euclBall x₀ R₁ := fun x hx ↦ by
    have hcoord : ∀ i : Fin d, (x i - x₀ i) ^ 2 ≤ (L / 2) ^ 2 := fun i ↦ by
      have hi : a i < x i ∧ x i ≤ b i := hx i trivial
      have habs : |x i - x₀ i| ≤ L / 2 := abs_le.mpr
        ⟨by dsimp [a] at hi; linarith [hi.1], by dsimp [b] at hi; linarith [hi.2]⟩
      nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
    have hsum : euclNormSq (x - x₀) ≤ (d : ℝ) * (L / 2) ^ 2 := by
      calc euclNormSq (x - x₀) ≤ ∑ _i : Fin d, (L / 2) ^ 2 :=
            Finset.sum_le_sum fun i _ ↦ hcoord i
        _ = (d : ℝ) * (L / 2) ^ 2 := by simp [nsmul_eq_mul]
    have hR1_sq : R₁ ^ 2 = (d : ℝ) * L ^ 2 := by
      dsimp [R₁]; rw [mul_pow, Real.sq_sqrt hd_pos.le]
    change euclNormSq (x - x₀) < R₁ ^ 2
    nlinarith
  have hlog_cac := log_caccioppoli hlam hLam hA_meas hA_ell hA_bd hu hu_pos
    (ballCutoff_contDiff x₀ R₁ (2 * R₁))
    (ballCutoff_hasCompactSupport hR₁_pos.le (by linarith)) hsuper
  have hgrad_Q : ∫⁻ x in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) ≤
      ENNReal.ofReal (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ d) := by
    have hL_le : ∫⁻ x in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) ≤
        ∫⁻ x, ENNReal.ofReal (ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) := by
      calc ∫⁻ x in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (u y)) x))
          = ∫⁻ x in Q,
              ENNReal.ofReal (ζ x ^ 2 * euclNormSq (gradVec (fun y ↦ Real.log (u y)) x)) :=
            setLIntegral_congr_fun (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc) fun x hx ↦ by
              dsimp only [ζ]; rw [ballCutoff_eq_one hR₁_pos.le (by linarith) (hQ_sub hx)]; simp
        _ ≤ _ := setLIntegral_le_lintegral _ _
    have hR_le : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x)) ≤
        ENNReal.ofReal ((3 / R₁) ^ 2) * volume (Metric.closedBall x₀ (2 * R₁)) := by
      have hsub_cb : euclBall x₀ (2 * R₁) ⊆ Metric.closedBall x₀ (2 * R₁) := fun x hx ↦ by
        rw [Metric.mem_closedBall, dist_pi_le_iff (by positivity)]
        intro i
        have hsq : (x i - x₀ i) ^ 2 ≤ (2 * R₁) ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)).trans hx.le
        rw [Real.dist_eq]; nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
      calc ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x))
          = ∫⁻ x in euclBall x₀ (2 * R₁), ENNReal.ofReal (euclNormSq (gradVec ζ x)) := by
            rw [← lintegral_indicator (isOpen_euclBall x₀ (2 * R₁)).measurableSet]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ euclBall x₀ (2 * R₁)
            · simp [hx]
            · simp only [indicator_of_notMem hx]; dsimp only [ζ]
              rw [ballCutoff_grad_eq_zero hR₁_pos.le (by linarith) hx, ENNReal.ofReal_zero]
        _ ≤ ∫⁻ _x in euclBall x₀ (2 * R₁), ENNReal.ofReal ((3 / R₁) ^ 2) :=
            lintegral_mono fun x ↦ ENNReal.ofReal_le_ofReal (by
              have := ballCutoff_grad_sq_le (x₀ := x₀) hR₁_pos.le (by linarith : R₁ < 2 * R₁) x
              simpa only [show 2 * R₁ - R₁ = R₁ by ring] using this)
        _ = ENNReal.ofReal ((3 / R₁) ^ 2) * volume (euclBall x₀ (2 * R₁)) := by
            rw [setLIntegral_const]
        _ ≤ ENNReal.ofReal ((3 / R₁) ^ 2) * volume (Metric.closedBall x₀ (2 * R₁)) := by
            gcongr
    have hvol_cb : volume (Metric.closedBall x₀ (2 * R₁)) = ENNReal.ofReal ((4 * R₁) ^ d) := by
      have hcb_eq : Metric.closedBall x₀ (2 * R₁) =
          Set.univ.pi fun i : Fin d ↦ Icc (x₀ i - 2 * R₁) (x₀ i + 2 * R₁) := by
        ext x; simp only [Metric.mem_closedBall, dist_pi_le_iff (by positivity : 0 ≤ 2 * R₁),
          Real.dist_eq, Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
        refine forall_congr' fun i ↦ ?_
        constructor
        · intro h; exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
        · intro h; exact abs_le.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
      rw [hcb_eq, show (volume : Measure (Fin d → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
        Measure.pi_pi]
      simp_rw [Real.volume_Icc, show ∀ i : Fin d, x₀ i + 2 * R₁ - (x₀ i - 2 * R₁) = 4 * R₁ from
        fun _ ↦ by ring]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        ENNReal.ofReal_pow (by positivity)]
    calc ∫⁻ x in Q, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ Real.log (u y)) x))
        ≤ ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x)) := hL_le.trans hlog_cac
      _ ≤ ENNReal.ofReal (4 * (Lam / lam) ^ 2) *
            (ENNReal.ofReal ((3 / R₁) ^ 2) * ENNReal.ofReal ((4 * R₁) ^ d)) := by
          rw [← hvol_cb]; gcongr
      _ = ENNReal.ofReal (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ d) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
  have hgrad_int_Q : IntegrableOn
      (fun x ↦ ∑ i : Fin d, partialDeriv (fun y ↦ Real.log (u y)) i x ^ 2) Q volume :=
    ((continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv hlog_c1 i).pow 2).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
      (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
  have hgrad_real : ∫ x in Q, ∑ i : Fin d, partialDeriv (fun y ↦ Real.log (u y)) i x ^ 2 ≤
      4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ d := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity)]
    rw [ofReal_integral_eq_lintegral_ofReal hgrad_int_Q
      (Eventually.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact hgrad_Q
  have hscale : (L ^ d)⁻¹ * ((L ^ 2 / 2) *
        (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ d)) =
      (18 / (d : ℝ)) * (4 * Real.sqrt (d : ℝ)) ^ d * (Lam / lam) ^ 2 := by
    have hR1_sq : R₁ ^ 2 = (d : ℝ) * L ^ 2 := by
      dsimp [R₁]; rw [mul_pow, Real.sq_sqrt hd_pos.le]
    have h4R1 : (4 * R₁) ^ d = (4 * Real.sqrt (d : ℝ)) ^ d * L ^ d := by
      rw [← mul_pow]; congr 1; dsimp [R₁]; ring
    rw [div_pow (3 : ℝ) R₁, hR1_sq, h4R1]
    field_simp [hL.ne', hd_pos.ne']
    ring
  calc (L ^ d)⁻¹ * ∫ x in Q, (Real.log (u x) - avgLog) ^ 2
      ≤ (L ^ d)⁻¹ * ((L ^ 2 / 2) *
          ∫ x in Q, ∑ i : Fin d, partialDeriv (fun y ↦ Real.log (u y)) i x ^ 2) :=
        mul_le_mul_of_nonneg_left hpw (by positivity)
    _ ≤ (L ^ d)⁻¹ * ((L ^ 2 / 2) * (4 * (Lam / lam) ^ 2 * (3 / R₁) ^ 2 * (4 * R₁) ^ d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hgrad_real (by positivity))
          (by positivity)
    _ = (18 / (d : ℝ)) * (4 * Real.sqrt (d : ℝ)) ^ d * (Lam / lam) ^ 2 := hscale

end LogCaccioppoliAndBMO

section NegativeExponentMoser

/-- **Unconditional negative-exponent Caccioppoli inequality** (ALL `d : ℕ`, measurable
discontinuous non-symmetric uniformly elliptic `A`, **ALL `β > 0`**!):
testing `-div(A ∇u) ≥ 0` against `ζ² u^{-(2β + 1)}` yields the sharper `β`-independent bound
`∫⁻ ‖∇(ζ u^{-β})‖₂² ≤ ofReal (2 (1 + (Λ / λ)²)) * ∫⁻ ‖∇ζ‖₂² u^{-2β}`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem caccioppoli_inv_power_weighted {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 0 < β)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hsuper : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-β)) x)) ≤
      ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))) := by
  have h2β1_pos : 0 < 2 * β + 1 := by linarith
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (-(2 * β + 1))
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_pos_rpow (-(2 * β + 1)) hu hu_pos)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
  have htest := hsuper φ hφ_c1 hφ_cs hφ_nn
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      2 * ζ x * u x ^ (-(2 * β + 1)) * partialDeriv ζ i x -
      (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_pos_rpow (-(2 * β + 1)) hu hu_pos) i x,
      partialDeriv_pos_rpow (-(2 * β + 1)) hu hu_pos i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    rw [hz2, show -(2 * β + 1) - 1 = -(2 * β + 2) by ring]; ring
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (-(2 * β + 2)) * euclNormSq (gradVec u x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))
  have hpt : ∀ x,
      dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
        (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x - ((2 * β + 1) * lam / 2) * Xf x := fun x ↦ by
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) -
        (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (2 * β + 1) * lam * Xf x ≤
        (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ (2 * β + 1) * ζ x ^ 2 * u x ^ (-(2 * β + 2)) :=
        mul_nonneg (mul_nonneg h2β1_pos.le (sq_nonneg _)) (Real.rpow_nonneg (hu_pos x).le _)
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; linarith
    have h2 : 2 * ζ x * u x ^ (-(2 * β + 1)) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
        ((2 * β + 1) * lam / 2) * Xf x +
          (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x := by
      have hfact : u x ^ (-(2 * β + 1)) = u x ^ (-(β + 1)) * u x ^ (-β) := by
        rw [← Real.rpow_add (hu_pos x)]; congr 1; ring
      have hsq1 : (u x ^ (-(β + 1))) ^ 2 = u x ^ (-(2 * β + 2)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
      have hsq2 : (u x ^ (-β)) ^ 2 = u x ^ (-(2 * β)) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
      set P : ℝ := |ζ x| * u x ^ (-(β + 1)) * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * u x ^ (-β)
      have hbd1 : 2 * ζ x * u x ^ (-(2 * β + 1)) *
            dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤ 2 * Lam * P * Q := by
        have hdot_bd := matrix_dot_abs_le hLam hA_bd x (gradVec u x) (gradVec ζ x)
        have hc : 0 ≤ 2 * |ζ x| * u x ^ (-(2 * β + 1)) :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg (hu_pos x).le _)
        calc 2 * ζ x * u x ^ (-(2 * β + 1)) * dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)
            ≤ |2 * ζ x * u x ^ (-(2 * β + 1)) *
                dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := le_abs_self _
          _ = 2 * |ζ x| * u x ^ (-(2 * β + 1)) *
                |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (Real.rpow_nonneg (hu_pos x).le _)]
          _ ≤ 2 * |ζ x| * u x ^ (-(2 * β + 1)) *
                (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
                  Real.sqrt (euclNormSq (gradVec ζ x))) :=
              mul_le_mul_of_nonneg_left hdot_bd hc
          _ = 2 * Lam * P * Q := by rw [hfact]; dsimp only [P, Q]; ring
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]; rw [mul_pow, mul_pow, sq_abs, hsq1, Real.sq_sqrt (euclNormSq_nonneg _)]
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]; rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), hsq2]
      set a : ℝ := (2 * β + 1) * lam / 2
      have ha_pos : 0 < a := by positivity
      have hyoung : 2 * Lam * P * Q ≤ a * P ^ 2 + (Lam ^ 2 / a) * Q ^ 2 := by
        have hnn : 0 ≤ (a * P - Lam * Q) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hnn (inv_nonneg.mpr ha_pos.le)
        have heq : a⁻¹ * (a * P - Lam * Q) ^ 2 =
            a * P ^ 2 - 2 * Lam * P * Q + (Lam ^ 2 / a) * Q ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
      have ha_eq : Lam ^ 2 / a = 2 * Lam ^ 2 / ((2 * β + 1) * lam) := by
        dsimp only [a]; field_simp [h2β1_pos.ne', hlam.ne']
      rw [hP2, hQ2, ha_eq] at hyoung
      linarith
    rw [hdot_split]; linarith
  have hXf_c : Continuous Xf :=
    ((hζ.continuous.pow 2).mul (contDiff_pos_rpow (-(2 * β + 2)) hu hu_pos).continuous).mul
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hu i).pow 2)
  have hXf_i : Integrable Xf volume :=
    hXf_c.integrable_of_hasCompactSupport (hζ2_cs.mul_right.mul_right)
  have hYf_c : Continuous Yf :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).mul
      (contDiff_pos_rpow (-(2 * β)) hu hu_pos).continuous
  have hYf_i : Integrable Yf volume :=
    hYf_c.integrable_of_hasCompactSupport (hasCompactSupport_grad_sq_mul hζ_cs)
  have hdot_i := integrable_matrix_dot_grad hLam hA_meas hA_bd hu hφ_c1 hφ_cs
  have hcac_int : ∫ x, Xf x ≤ (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by
    have hI1 : Integrable (fun x ↦ (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x) volume :=
      hYf_i.const_mul _
    have hI2 : Integrable (fun x ↦ ((2 * β + 1) * lam / 2) * Xf x) volume := hXf_i.const_mul _
    have hmono : ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤
        ∫ x, ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) * Yf x - ((2 * β + 1) * lam / 2) * Xf x) :=
      integral_mono hdot_i (hI1.sub hI2) hpt
    rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
    have h1 : ((2 * β + 1) * lam / 2) * ∫ x, Xf x ≤
        (2 * Lam ^ 2 / ((2 * β + 1) * lam)) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (inv_nonneg.mpr (by positivity : 0 ≤ (2 * β + 1) * lam / 2))
    have hl : ((2 * β + 1) * lam / 2)⁻¹ * (((2 * β + 1) * lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by
      field_simp [h2β1_pos.ne', hlam.ne']
    have hr : ((2 * β + 1) * lam / 2)⁻¹ * ((2 * Lam ^ 2 / ((2 * β + 1) * lam)) * ∫ x, Yf x) =
        (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by
      field_simp [h2β1_pos.ne', hlam.ne']; ring
    linarith
  let Wf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec (fun y ↦ ζ y * u y ^ (-β)) x)
  have hW_le : ∀ x, Wf x ≤ 2 * Yf x + 2 * β ^ 2 * Xf x := fun x ↦ by
    have hsq1 : (u x ^ (-(β + 1))) ^ 2 = u x ^ (-(2 * β + 2)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
    have hsq2 : (u x ^ (-β)) ^ 2 = u x ^ (-(2 * β)) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_pos x).le]; congr 1; push_cast; ring
    have hcoord : ∀ i : Fin d, partialDeriv (fun y ↦ ζ y * u y ^ (-β)) i x ^ 2 ≤
        2 * (partialDeriv ζ i x ^ 2 * u x ^ (-(2 * β))) +
        2 * β ^ 2 * (ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x ^ 2) := fun i ↦ by
      rw [partialDeriv_mul hζ (contDiff_pos_rpow (-β) hu hu_pos) i x,
        partialDeriv_pos_rpow (-β) hu hu_pos i x, show -β - 1 = -(β + 1) by ring]
      have hab : ∀ s t : ℝ, (s + t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := fun s t ↦ by
        nlinarith [sq_nonneg (s - t)]
      calc (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x) +
              u x ^ (-β) * partialDeriv ζ i x) ^ 2
          ≤ 2 * (u x ^ (-β) * partialDeriv ζ i x) ^ 2 +
              2 * (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x)) ^ 2 := by
            linarith [hab (u x ^ (-β) * partialDeriv ζ i x)
              (ζ x * (-β * u x ^ (-(β + 1)) * partialDeriv u i x))]
        _ = _ := by rw [mul_pow, hsq2, mul_pow, mul_pow, mul_pow, hsq1]; ring
    calc Wf x = ∑ i, partialDeriv (fun y ↦ ζ y * u y ^ (-β)) i x ^ 2 := rfl
      _ ≤ ∑ i, (2 * (partialDeriv ζ i x ^ 2 * u x ^ (-(2 * β))) +
            2 * β ^ 2 * (ζ x ^ 2 * u x ^ (-(2 * β + 2)) * partialDeriv u i x ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * Yf x + 2 * β ^ 2 * Xf x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [Yf, Xf, euclNormSq, gradVec]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW_c : Continuous Wf :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv (hζ.mul (contDiff_pos_rpow (-β) hu hu_pos)) i).pow 2
  have hW_cs : HasCompactSupport Wf := by
    have hp : HasCompactSupport (fun y ↦ ζ y * u y ^ (-β)) := hζ_cs.mul_right
    simpa only [mul_one] using hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hp
  have hW_i : Integrable Wf volume := hW_c.integrable_of_hasCompactSupport hW_cs
  have hW_int_le : ∫ x, Wf x ≤ 2 * (1 + (Lam / lam) ^ 2) * ∫ x, Yf x := by
    have hI_y : Integrable (fun x ↦ 2 * Yf x) volume := hYf_i.const_mul 2
    have hI_x : Integrable (fun x ↦ 2 * β ^ 2 * Xf x) volume := hXf_i.const_mul _
    have hmono : ∫ x, Wf x ≤ ∫ x, (2 * Yf x + 2 * β ^ 2 * Xf x) :=
      integral_mono hW_i (hI_y.add hI_x) hW_le
    rw [integral_add hI_y hI_x, integral_const_mul, integral_const_mul] at hmono
    have hβ_rat : (2 * β / (2 * β + 1)) ^ 2 ≤ 1 := by
      have h1 : 2 * β / (2 * β + 1) ≤ 1 := (div_le_one h2β1_pos).mpr (by linarith)
      have h2 : 0 ≤ 2 * β / (2 * β + 1) := by positivity
      nlinarith
    have hcoeff : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) ≤
        2 * (Lam / lam) ^ 2 := by
      have heq : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) =
          2 * (2 * β / (2 * β + 1)) ^ 2 * (Lam / lam) ^ 2 := by
        field_simp [h2β1_pos.ne']; ring
      rw [heq]; nlinarith [sq_nonneg (Lam / lam)]
    have hYf_nn : 0 ≤ ∫ x, Yf x := integral_nonneg fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)
    have h1 := mul_le_mul_of_nonneg_left hcac_int (by positivity : 0 ≤ 2 * β ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hcoeff hYf_nn
    have h3 : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2 * ∫ x, Yf x) =
        2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β + 1) ^ 2) * ∫ x, Yf x := by ring
    linarith [hmono, h1, h2, h3]
  rw [← ofReal_integral_eq_lintegral_ofReal hW_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_pos x).le _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_int_le

/-- **Moser infimum bound / negative-exponent `L^{p₀} → L^∞` estimate (Gilbarg–Trudinger
Theorem 8.18)** for ALL `d = n + 3 ≥ 3`, ALL `x₀ : Fin d → ℝ`, ALL `R > 0`, **ALL `p₀ > 0`**,
and ALL measurable discontinuous non-symmetric uniformly elliptic `A`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_inf_bound_ball {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam p₀ R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hp₀ : 0 < p₀) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsuper : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      0 ≤ ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) :
    let d : ℝ := (n + 3 : ℕ)
    let C₁ : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x)⁻¹ ≤
        ENNReal.ofReal (C₁ ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀)) *
            R ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y)⁻¹ ^ p₀) ^ p₀⁻¹ := by
  intro d C₁
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  let χ : ℝ := d / (d - 2)
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2_pos).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let r : ℕ → ℝ := fun k ↦ R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
  let Ω : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (r k)
  have hΩ_meas : ∀ k, MeasurableSet (Ω k) := fun k ↦ (isOpen_euclBall x₀ (r k)).measurableSet
  have hr0 : r 0 = R := by dsimp [r]; ring
  have hΩ0 : Ω 0 = euclBall x₀ R := by dsimp [Ω]; rw [hr0]
  have hsub_half : euclBall x₀ (R / 2) ⊆ ⋂ k, Ω k := fun x hx ↦
    mem_iInter.mpr fun k ↦ lt_of_lt_of_le hx (by
      have hge : R / 2 ≤ r k := by
        dsimp [r]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
      exact pow_le_pow_left₀ (by positivity) hge 2)
  have hstep : ∀ k : ℕ,
      (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal ((C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (p₀ * χ ^ k)⁻¹) *
          (∫⁻ x in Ω k, ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k)) ^ (p₀ * χ ^ k)⁻¹ := fun k ↦ by
    let β : ℝ := (p₀ / 2) * χ ^ k
    have hβ_pos : 0 < β := by positivity
    have h2β : 2 * β = p₀ * χ ^ k := by dsimp [β]; ring
    have hr1_nn : 0 ≤ r (k + 1) := by dsimp [r]; positivity
    have hgap : r k - r (k + 1) = R * (1 / 2 : ℝ) ^ (k + 2) := by dsimp [r]; ring
    have hr_lt : r (k + 1) < r k := by
      have : 0 < R * (1 / 2 : ℝ) ^ (k + 2) := by positivity
      linarith
    let ζ := ballCutoff x₀ (r (k + 1)) (r k)
    let w : (Fin (n + 3) → ℝ) → ℝ := fun y ↦ ζ y * u y ^ (-β)
    have hw_c1 : ContDiff ℝ 1 w :=
      (ballCutoff_contDiff x₀ (r (k + 1)) (r k)).mul (contDiff_pos_rpow (-β) hu hu_pos)
    have hw_cs : HasCompactSupport w := (ballCutoff_hasCompactSupport hr1_nn hr_lt).mul_right
    have hgns := gns_lp_lintegral (n := n + 1) (p := 2) (by norm_num)
      (by push_cast; linarith) hw_c1 hw_cs
    have hpS : sobolevConj (n + 3) 2 = 2 * χ := by dsimp [sobolevConj, χ, d]; ring
    have hγ : gnsGamma (n + 3) 2 = 2 * (d - 1) / (d - 2) := by dsimp [gnsGamma, d]
    have hgns' : (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ (2 * χ)⁻¹ ≤
        ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) *
          ∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
      simpa only [hpS] using hgns
    have hsq_lhs := ENNReal.rpow_le_rpow hgns' (by norm_num : (0 : ℝ) ≤ 2)
    rw [← ENNReal.rpow_mul, show (2 * χ)⁻¹ * 2 = χ⁻¹ by field_simp [hχ_pos.ne'],
      ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsq_lhs
    let cGNS : ℝ := ((d - 1) / (d - 2)) ^ 2 / d
    have hsum_sq : (∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^
          (2 : ℝ) ≤
        ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
      let a : Fin (n + 3) → ℝ≥0∞ := fun i ↦ (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
      have hcs_enn : (∑ i : Fin (n + 3), a i) ^ (2 : ℝ) ≤
          ((n + 3 : ℕ) : ℝ≥0∞) * ∑ i : Fin (n + 3), a i ^ (2 : ℝ) := by
        have hfin_cs : ∀ (f : Fin (n + 3) → ℝ),
            (∑ i, f i) ^ 2 ≤ ((n + 3 : ℕ) : ℝ) * ∑ i, f i ^ 2 := fun f ↦ by
          have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n + 3) ↦ (1 : ℝ)) f
          simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] using this
        by_cases htop : ∃ i, a i = ⊤
        · obtain ⟨i₀, hi₀⟩ := htop
          have ha2_top : a i₀ ^ (2 : ℝ) = ⊤ := by simp [hi₀]
          have hsum_top : ∑ i, a i ^ (2 : ℝ) = ⊤ :=
            eq_top_iff.mpr (calc (⊤ : ℝ≥0∞) = a i₀ ^ (2 : ℝ) := ha2_top.symm
              _ ≤ ∑ i, a i ^ (2 : ℝ) :=
                Finset.single_le_sum (f := fun i ↦ a i ^ (2 : ℝ))
                  (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
          rw [hsum_top, ENNReal.mul_top (by norm_cast)]
          exact le_top
        · push Not at htop
          have hrew_l : ∑ i, a i = ENNReal.ofReal (∑ i, (a i).toReal) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
            exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (htop i)).symm
          have hrew_r : ∑ i, a i ^ (2 : ℝ) = ENNReal.ofReal (∑ i, (a i).toReal ^ 2) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            conv_lhs => rw [← ENNReal.ofReal_toReal (htop i)]
            rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
              Real.rpow_two]
          rw [hrew_l, hrew_r, ENNReal.ofReal_rpow_of_nonneg
              (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, ← ENNReal.ofReal_natCast (n + 3),
            ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hfin_cs fun i ↦ (a i).toReal)
      have hsum_eq : ∑ i : Fin (n + 3), a i ^ (2 : ℝ) =
          ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
        have ha2 : ∀ i, a i ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (partialDeriv w i x ^ 2) := fun i ↦ by
          dsimp only [a]
          rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
          refine lintegral_congr fun x ↦ ?_
          rw [Real.enorm_eq_ofReal_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two, sq_abs]
        simp_rw [ha2]
        rw [← lintegral_finsetSum (f := fun i x ↦ ENNReal.ofReal (partialDeriv w i x ^ 2)) _
          fun i _ ↦ ENNReal.continuous_ofReal.measurable.comp
            ((continuous_partialDeriv hw_c1 i).measurable.pow_const 2)]
        refine lintegral_congr fun x ↦ ?_
        rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
        rfl
      rw [hsum_eq] at hcs_enn
      convert hcs_enn using 2
      dsimp [d]
      rw [show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; rfl,
        ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num), ENNReal.ofReal_natCast]
      norm_num
    have hconst_eq : (ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d))) ^ (2 : ℝ) *
        ENNReal.ofReal d = ENNReal.ofReal cGNS := by
      have hgp : 0 ≤ gnsGamma (n + 3) 2 / (2 * d) := by rw [hγ]; positivity
      rw [ENNReal.ofReal_rpow_of_nonneg hgp (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
        ← ENNReal.ofReal_mul (sq_nonneg _)]
      congr 1; rw [hγ]; dsimp [cGNS]; field_simp [hd_pos.ne', hdm2_pos.ne']
    have hcac := caccioppoli_inv_power_weighted hlam hLam hβ_pos hA_meas hA_ell hA_bd hu hu_pos
      (ballCutoff_contDiff x₀ (r (k + 1)) (r k))
      (ballCutoff_hasCompactSupport hr1_nn hr_lt) hsuper
    have hL_le : ∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ (k + 1)) ≤
        ∫⁻ x, ‖w x‖ₑ ^ (2 * χ) := by
      calc ∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ (k + 1))
          = ∫⁻ x in Ω (k + 1), ENNReal.ofReal (w x) ^ (2 * χ) :=
            setLIntegral_congr_fun (hΩ_meas (k + 1)) fun x hx ↦ by
              dsimp only [w, ζ]
              rw [ballCutoff_eq_one hr1_nn hr_lt hx, one_mul,
                show u x ^ (-β) = (u x)⁻¹ ^ β by rw [Real.rpow_neg (hu_pos x).le,
                  Real.inv_rpow (hu_pos x).le],
                ← ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos x).le) hβ_pos.le,
                ← ENNReal.rpow_mul]
              congr 1; dsimp [β]; ring
        _ ≤ ∫⁻ x, ENNReal.ofReal (w x) ^ (2 * χ) := setLIntegral_le_lintegral _ _
        _ ≤ ∫⁻ x, ‖w x‖ₑ ^ (2 * χ) := lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
            (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
            (by linarith)
    have hR_le : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))) ≤
        ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
          ∫⁻ x in Ω k, ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β)))
          = ∫⁻ x in Ω k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β))) := by
            rw [← lintegral_indicator (hΩ_meas k)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ Ω k
            · simp [hx]
            · simp only [indicator_of_notMem hx]; dsimp only [ζ]
              rw [ballCutoff_grad_eq_zero hr1_nn hr_lt hx, zero_mul, ENNReal.ofReal_zero]
        _ ≤ ∫⁻ x in Ω k, ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
              ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k) :=
            lintegral_mono fun x ↦ by
              rw [show u x ^ (-(2 * β)) = (u x)⁻¹ ^ (2 * β) by
                  rw [Real.rpow_neg (hu_pos x).le, Real.inv_rpow (hu_pos x).le],
                ← h2β, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos x).le)
                  (by linarith),
                ← ENNReal.ofReal_mul (sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (ballCutoff_grad_sq_le hr1_nn hr_lt x)
                (Real.rpow_nonneg (inv_nonneg.mpr (hu_pos x).le) _))
    have hgrad_c : (3 / (r k - r (k + 1))) ^ 2 = 144 * R ^ (-2 : ℝ) * (4 : ℝ) ^ k := by
      rw [hgap]
      have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by rw [Real.rpow_neg hR.le]; norm_cast
      have h4k : (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
          inv_pow, inv_inv]
      rw [hpow, hR2, div_pow, mul_pow, mul_pow]
      have hne1 : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      calc (3 : ℝ) ^ 2 / (R ^ 2 * ((1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2))
          = (3 : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 2)⁻¹ * (R ^ 2)⁻¹ * (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ := by
            field_simp [hR.ne', hne1]
        _ = 144 * (R ^ 2)⁻¹ * (4 : ℝ) ^ k := by rw [h4k]; norm_num
    have hcomb : (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹ ≤
        ENNReal.ofReal (C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
          ∫⁻ x in Ω k, ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k) := by
      calc (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹
          ≤ (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ χ⁻¹ :=
            ENNReal.rpow_le_rpow hL_le (inv_nonneg.mpr hχ_pos.le)
        _ ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
              (∑ i, (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := hsq_lhs
        _ ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
              (ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x))) := by gcongr
        _ = ENNReal.ofReal cGNS * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
            rw [← mul_assoc, hconst_eq]
        _ ≤ ENNReal.ofReal cGNS * (ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
              ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (-(2 * β)))) := by gcongr
        _ ≤ ENNReal.ofReal cGNS * (ENNReal.ofReal (2 * (1 + (Lam / lam) ^ 2)) *
              (ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
                ∫⁻ x in Ω k, ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k))) := by gcongr
        _ = ENNReal.ofReal (C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
              ∫⁻ x in Ω k, ENNReal.ofReal (u x)⁻¹ ^ (p₀ * χ ^ k) := by
            rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [cGNS]; positivity),
              ← ENNReal.ofReal_mul (by dsimp [cGNS]; positivity), hgrad_c]
            congr 2; dsimp [C₁, cGNS]; ring
    have hraise := ENNReal.rpow_le_rpow hcomb (by positivity : 0 ≤ (p₀ * χ ^ k)⁻¹)
    rw [← ENNReal.rpow_mul, show χ⁻¹ * (p₀ * χ ^ k)⁻¹ = (p₀ * χ ^ (k + 1))⁻¹ by
        rw [← mul_inv]; congr 1; ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hraise
    exact hraise
  have hu_inv_m : AEMeasurable (fun x ↦ ENNReal.ofReal (u x)⁻¹) :=
    (ENNReal.continuous_ofReal.comp (hu.continuous.inv₀ fun x ↦ (hu_pos x).ne')).measurable
      |>.aemeasurable
  have hmoser := moser_iteration_essSup (Ω := Ω) (u := fun x ↦ ENNReal.ofReal (u x)⁻¹)
    hu_inv_m.restrict hu_inv_m.restrict
    hp₀ hχ_gt1 (mul_pos hC₁_pos (Real.rpow_pos_of_pos hR (-2)))
    (by norm_num : (1 : ℝ) ≤ 4) hstep
  have hchi1 : χ / (p₀ * (χ - 1)) = d / (2 * p₀) := by
    dsimp [χ]; field_simp [hp₀.ne', hdm2_pos.ne']; ring
  have hchi2 : χ / (p₀ * (χ - 1) ^ 2) = d * (d - 2) / (4 * p₀) := by
    dsimp [χ]; field_simp [hp₀.ne', hdm2_pos.ne']; ring
  have hconst_simp : (C₁ * R ^ (-2 : ℝ)) ^ (χ / (p₀ * (χ - 1))) *
        (4 : ℝ) ^ (χ / (p₀ * (χ - 1) ^ 2)) =
      C₁ ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀)) * R ^ (-d / p₀) := by
    rw [hchi1, hchi2, Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hR.le (-2)),
      ← Real.rpow_mul hR.le,
      show (-2 : ℝ) * (d / (2 * p₀)) = -d / p₀ by field_simp [hp₀.ne']]
    ring
  rw [hΩ0, hconst_simp] at hmoser
  exact ae_mono (Measure.restrict_mono hsub_half le_rfl) hmoser

end NegativeExponentMoser

section HarnackAndHolder

/-- **Exponential-BMO crossover inequality** on an arbitrary measure space `(X, μ)`:
if `∫⁻_s exp(p₀ |g - c|) ≤ M * μ s`, then
`(avg_s exp(p₀ g))^{1/p₀} * (avg_s exp(-p₀ g))^{1/p₀} ≤ M^{2 / p₀}` (independent of `c`!).
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem exp_bmo_crossover {X : Type*} [MeasurableSpace X] {μ : Measure X} {s : Set X}
    {g : X → ℝ} {p₀ c : ℝ} {M : ℝ≥0∞} (hp₀ : 0 < p₀)
    (hs0 : μ s ≠ 0) (hst : μ s ≠ ⊤)
    (hbmo : ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) ∂μ ≤ M * μ s) :
    ((μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * g x)) ∂μ) ^ p₀⁻¹ *
      ((μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-p₀ * g x)) ∂μ) ^ p₀⁻¹ ≤
      M ^ (2 * p₀⁻¹) := by
  have hpos_bd : (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * g x)) ∂μ ≤
      ENNReal.ofReal (Real.exp (p₀ * c)) * M := by
    have hpt : ∀ x, ENNReal.ofReal (Real.exp (p₀ * g x)) ≤
        ENNReal.ofReal (Real.exp (p₀ * c)) * ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) :=
      fun x ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by nlinarith [le_abs_self (g x - c)]))
    calc (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * g x)) ∂μ
        ≤ (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * c)) *
            ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) ∂μ := by gcongr; exact hpt _
      _ = (μ s)⁻¹ * (ENNReal.ofReal (Real.exp (p₀ * c)) *
            ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (μ s)⁻¹ * (ENNReal.ofReal (Real.exp (p₀ * c)) * (M * μ s)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (p₀ * c)) * M * ((μ s)⁻¹ * μ s) := by ring
      _ = ENNReal.ofReal (Real.exp (p₀ * c)) * M := by
          rw [ENNReal.inv_mul_cancel hs0 hst, mul_one]
  have hneg_bd : (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-p₀ * g x)) ∂μ ≤
      ENNReal.ofReal (Real.exp (-(p₀ * c))) * M := by
    have hpt : ∀ x, ENNReal.ofReal (Real.exp (-p₀ * g x)) ≤
        ENNReal.ofReal (Real.exp (-(p₀ * c))) * ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) :=
      fun x ↦ by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
          (by nlinarith [neg_le_abs (g x - c)]))
    calc (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-p₀ * g x)) ∂μ
        ≤ (μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-(p₀ * c))) *
            ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) ∂μ := by gcongr; exact hpt _
      _ = (μ s)⁻¹ * (ENNReal.ofReal (Real.exp (-(p₀ * c))) *
            ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * |g x - c|)) ∂μ) := by
          rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ (μ s)⁻¹ * (ENNReal.ofReal (Real.exp (-(p₀ * c))) * (M * μ s)) := by gcongr
      _ = ENNReal.ofReal (Real.exp (-(p₀ * c))) * M * ((μ s)⁻¹ * μ s) := by ring
      _ = ENNReal.ofReal (Real.exp (-(p₀ * c))) * M := by
          rw [ENNReal.inv_mul_cancel hs0 hst, mul_one]
  calc ((μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (p₀ * g x)) ∂μ) ^ p₀⁻¹ *
        ((μ s)⁻¹ * ∫⁻ x in s, ENNReal.ofReal (Real.exp (-p₀ * g x)) ∂μ) ^ p₀⁻¹
      ≤ (ENNReal.ofReal (Real.exp (p₀ * c)) * M) ^ p₀⁻¹ *
          (ENNReal.ofReal (Real.exp (-(p₀ * c))) * M) ^ p₀⁻¹ := by gcongr
    _ = ((ENNReal.ofReal (Real.exp (p₀ * c)) * M) *
          (ENNReal.ofReal (Real.exp (-(p₀ * c))) * M)) ^ p₀⁻¹ := by
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀.le)]
    _ = ((ENNReal.ofReal (Real.exp (p₀ * c)) * ENNReal.ofReal (Real.exp (-(p₀ * c)))) *
          (M * M)) ^ p₀⁻¹ := by congr 1; ring
    _ = (M ^ (2 : ℝ)) ^ p₀⁻¹ := by
        rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, add_neg_cancel,
          Real.exp_zero, ENNReal.ofReal_one, one_mul, ← sq, ← ENNReal.rpow_two]
    _ = M ^ (2 * p₀⁻¹) := by rw [← ENNReal.rpow_mul]

/-- **Full Moser Harnack inequality (Gilbarg–Trudinger Theorem 8.20)** for strictly positive
`C¹` weak solutions `u` of `-div(A ∇u) = 0` on `ℝ^d` (`d = n + 3 ≥ 3`, measurable discontinuous
non-symmetric uniformly elliptic `A`):
combines `moser_local_boundedness_ball`, `moser_inf_bound_ball`, and `exp_bmo_crossover` to obtain
the scale-invariant pointwise Harnack inequality `∀ x ∈ B_{R/2}, ∀ y ∈ B_{R/2}, u x ≤ C_H * u y`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_full_harnack_ball {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam p₀ R c M : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hp₀ : 2 ≤ p₀) (hR : 0 < R) (hM : 0 < M)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_pos : ∀ x, 0 < u x)
    (hsol : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) = 0)
    (hbmo : ∫⁻ x in euclBall x₀ R, ENNReal.ofReal (Real.exp (p₀ * |Real.log (u x) - c|)) ≤
      ENNReal.ofReal M * volume (euclBall x₀ R)) :
    let d : ℝ := (n + 3 : ℕ)
    let cS : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    let cI : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + (Lam / lam) ^ 2)) * 144
    let C_sup : ℝ := cS ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
    let C_inf : ℝ := cI ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀))
    let C_H : ℝ := C_sup * C_inf * ((2 : ℝ) ^ d * M) ^ (2 / p₀)
    ∀ x ∈ euclBall x₀ (R / 2), ∀ y ∈ euclBall x₀ (R / 2), u x ≤ C_H * u y := by
  intro d cS cI C_sup C_inf C_H
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  have hC_sup_pos : 0 < C_sup := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    dsimp [C_sup, cS]; positivity
  have hC_inf_pos : 0 < C_inf := by
    have : 0 < d - 1 := by linarith
    have : 0 < d - 2 := by linarith
    dsimp [C_inf, cI]; positivity
  have hC_H_pos : 0 < C_H := by dsimp [C_H]; positivity
  have hsup_ae := moser_local_boundedness_ball x₀ hlam hLam hp₀ hR hA_meas hA_ell hA_bd hu
    (fun x ↦ (hu_pos x).le) (fun φ h1 h2 h3 ↦ (hsol φ h1 h2 h3).le)
  have hinf_ae := moser_inf_bound_ball x₀ hlam hLam hp₀_pos hR hA_meas hA_ell hA_bd hu hu_pos
    (fun φ h1 h2 h3 ↦ (hsol φ h1 h2 h3).ge)
  -- Volume bounds on `euclBall x₀ R`: `0 < vol(B_R) ≤ (2 R)^d < ⊤`.
  have hvol_pos : volume (euclBall x₀ R) ≠ 0 :=
    ((isOpen_euclBall x₀ R).measure_pos volume ⟨x₀, by
      change euclNormSq (x₀ - x₀) < R ^ 2
      simp only [sub_self, euclNormSq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, Finset.sum_const_zero]
      exact sq_pos_of_pos hR⟩).ne'
  have hvol_le : volume (euclBall x₀ R) ≤ ENNReal.ofReal ((2 * R) ^ d) := by
    have hsub : euclBall x₀ R ⊆ Set.univ.pi fun i : Fin (n + 3) ↦ Icc (x₀ i - R) (x₀ i + R) :=
      fun x hx i _ ↦ by
        have hsq : (x i - x₀ i) ^ 2 ≤ R ^ 2 :=
          (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)).trans hx.le
        have : |x i - x₀ i| ≤ R := by nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]
        exact ⟨by linarith [(abs_le.mp this).1], by linarith [(abs_le.mp this).2]⟩
    calc volume (euclBall x₀ R)
        ≤ volume (Set.univ.pi fun i : Fin (n + 3) ↦ Icc (x₀ i - R) (x₀ i + R)) :=
          measure_mono hsub
      _ = ENNReal.ofReal ((2 * R) ^ d) := by
          rw [show (volume : Measure (Fin (n + 3) → ℝ)) = Measure.pi fun _ ↦ volume from rfl,
            Measure.pi_pi]
          simp_rw [Real.volume_Icc, show ∀ i : Fin (n + 3), x₀ i + R - (x₀ i - R) = 2 * R from
            fun _ ↦ by ring]
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
            ← ENNReal.ofReal_pow (by positivity)]
          congr 1; dsimp [d]; rw [Real.rpow_natCast]
  have hvol_top : volume (euclBall x₀ R) ≠ ⊤ :=
    (lt_of_le_of_lt hvol_le ENNReal.ofReal_lt_top).ne
  -- Exponential-BMO crossover for `g = log ∘ u`.
  have hcross := exp_bmo_crossover hp₀_pos hvol_pos hvol_top hbmo
  have hexp_pos : ∀ x, ENNReal.ofReal (Real.exp (p₀ * Real.log (u x))) =
      ENNReal.ofReal (u x) ^ p₀ := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (hu_pos x).le hp₀_pos.le,
      mul_comm p₀, ← Real.rpow_def_of_pos (hu_pos x)]
  have hexp_neg : ∀ x, ENNReal.ofReal (Real.exp (-p₀ * Real.log (u x))) =
      ENNReal.ofReal (u x)⁻¹ ^ p₀ := fun x ↦ by
    rw [ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.mpr (hu_pos x).le) hp₀_pos.le,
      Real.inv_rpow (hu_pos x).le, ← Real.rpow_neg (hu_pos x).le,
      mul_comm (-p₀), ← Real.rpow_def_of_pos (hu_pos x)]
  simp_rw [hexp_pos, hexp_neg] at hcross
  -- Un-average `hcross` using `vol(B_R) ≤ (2 R)^d` and cancel `R^(-2 d / p₀)`.
  have hprod_Lp : (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x) ^ p₀) ^ p₀⁻¹ *
      (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x)⁻¹ ^ p₀) ^ p₀⁻¹ ≤
      ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ (2 / p₀) * R ^ (2 * d / p₀)) := by
    have hmul := mul_le_mul_of_nonneg_left hcross
      (show 0 ≤ (volume (euclBall x₀ R)) ^ (2 * p₀⁻¹) from zero_le)
    have hcancel_l : (volume (euclBall x₀ R)) ^ (2 * p₀⁻¹) *
        (((volume (euclBall x₀ R))⁻¹ * ∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x) ^ p₀) ^ p₀⁻¹ *
         ((volume (euclBall x₀ R))⁻¹ *
           ∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x)⁻¹ ^ p₀) ^ p₀⁻¹) =
        (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x) ^ p₀) ^ p₀⁻¹ *
        (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x)⁻¹ ^ p₀) ^ p₀⁻¹ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
        show (2 : ℝ) * p₀⁻¹ = p₀⁻¹ + p₀⁻¹ by ring,
        ENNReal.rpow_add _ _ hvol_pos hvol_top]
      let Vp : ℝ≥0∞ := volume (euclBall x₀ R) ^ p₀⁻¹
      let Vi : ℝ≥0∞ := (volume (euclBall x₀ R))⁻¹ ^ p₀⁻¹
      let Ip : ℝ≥0∞ := (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x) ^ p₀) ^ p₀⁻¹
      let Im : ℝ≥0∞ := (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x)⁻¹ ^ p₀) ^ p₀⁻¹
      have hc1 : Vp * Vi = 1 := by
        dsimp [Vp, Vi]
        rw [← ENNReal.mul_rpow_of_nonneg _ _ (inv_nonneg.mpr hp₀_pos.le),
          ENNReal.mul_inv_cancel hvol_pos hvol_top, ENNReal.one_rpow]
      change (Vp * Vp) * ((Vi * Ip) * (Vi * Im)) = Ip * Im
      calc (Vp * Vp) * ((Vi * Ip) * (Vi * Im))
          = (Vp * Vi) * (Vp * Vi) * (Ip * Im) := by ring
        _ = Ip * Im := by rw [hc1, one_mul, one_mul]
    rw [hcancel_l] at hmul
    calc (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x) ^ p₀) ^ p₀⁻¹ *
          (∫⁻ x in euclBall x₀ R, ENNReal.ofReal (u x)⁻¹ ^ p₀) ^ p₀⁻¹
        ≤ (volume (euclBall x₀ R)) ^ (2 * p₀⁻¹) * ENNReal.ofReal M ^ (2 * p₀⁻¹) := hmul
      _ ≤ (ENNReal.ofReal ((2 * R) ^ d)) ^ (2 * p₀⁻¹) * ENNReal.ofReal M ^ (2 * p₀⁻¹) := by gcongr
      _ = ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ (2 / p₀) * R ^ (2 * d / p₀)) := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
            ← ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]
          congr 1
          rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hR.le,
            show (2 : ℝ) ^ d * R ^ d * M = ((2 : ℝ) ^ d * M) * R ^ d by ring,
            Real.mul_rpow (by positivity) (by positivity),
            ← Real.rpow_mul hR.le,
            show (2 : ℝ) * p₀⁻¹ = 2 / p₀ by ring,
            show d * (2 / p₀) = 2 * d / p₀ by ring]
  -- Deduce `u x ≤ C_H * u y` a.e. in `x` and a.e. in `y`, then upgrade to everywhere by continuity!
  have hae_xy : ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ∀ᵐ y ∂(volume.restrict (euclBall x₀ (R / 2))), u x ≤ C_H * u y := by
    filter_upwards [hsup_ae] with x hx
    filter_upwards [hinf_ae] with y hy
    have hmul : ENNReal.ofReal (u x * (u y)⁻¹) ≤ ENNReal.ofReal C_H := by
      rw [ENNReal.ofReal_mul (hu_pos x).le]
      calc ENNReal.ofReal (u x) * ENNReal.ofReal (u y)⁻¹
          ≤ (ENNReal.ofReal (C_sup * R ^ (-d / p₀)) *
              (∫⁻ z in euclBall x₀ R, ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹) *
            (ENNReal.ofReal (C_inf * R ^ (-d / p₀)) *
              (∫⁻ z in euclBall x₀ R, ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹) := by gcongr
        _ = (ENNReal.ofReal (C_sup * R ^ (-d / p₀)) * ENNReal.ofReal (C_inf * R ^ (-d / p₀))) *
            ((∫⁻ z in euclBall x₀ R, ENNReal.ofReal (u z) ^ p₀) ^ p₀⁻¹ *
              (∫⁻ z in euclBall x₀ R, ENNReal.ofReal (u z)⁻¹ ^ p₀) ^ p₀⁻¹) := by ring
        _ ≤ ENNReal.ofReal ((C_sup * R ^ (-d / p₀)) * (C_inf * R ^ (-d / p₀))) *
            ENNReal.ofReal (((2 : ℝ) ^ d * M) ^ (2 / p₀) * R ^ (2 * d / p₀)) := by
            rw [← ENNReal.ofReal_mul (by positivity)]; gcongr
        _ = ENNReal.ofReal C_H := by
            rw [← ENNReal.ofReal_mul (by positivity)]
            congr 1
            have hR_cancel : R ^ (-d / p₀) * R ^ (-d / p₀) * R ^ (2 * d / p₀) = 1 := by
              rw [← Real.rpow_add hR, ← Real.rpow_add hR,
                show -d / p₀ + -d / p₀ + 2 * d / p₀ = 0 by ring, Real.rpow_zero]
            dsimp [C_H]
            calc (C_sup * R ^ (-d / p₀)) * (C_inf * R ^ (-d / p₀)) *
                  (((2 : ℝ) ^ d * M) ^ (2 / p₀) * R ^ (2 * d / p₀))
                = C_sup * C_inf * ((2 : ℝ) ^ d * M) ^ (2 / p₀) *
                    (R ^ (-d / p₀) * R ^ (-d / p₀) * R ^ (2 * d / p₀)) := by ring
              _ = C_sup * C_inf * ((2 : ℝ) ^ d * M) ^ (2 / p₀) := by rw [hR_cancel, mul_one]
    have hreal : u x * (u y)⁻¹ ≤ C_H := (ENNReal.ofReal_le_ofReal_iff hC_H_pos.le).mp hmul
    calc u x = u x * (u y)⁻¹ * u y := by field_simp [(hu_pos y).ne']
      _ ≤ C_H * u y := mul_le_mul_of_nonneg_right hreal (hu_pos y).le
  -- Upgrade a.e. to pointwise on the open ball `euclBall x₀ (R / 2)` by continuity of `u`.
  intro x hx y hy
  by_contra hlt; push Not at hlt
  have hopen_x : IsOpen {z | C_H * u y < u z ∧ z ∈ euclBall x₀ (R / 2)} :=
    (isOpen_lt continuous_const hu.continuous).inter (isOpen_euclBall x₀ (R / 2))
  have hx_mem : x ∈ {z | C_H * u y < u z ∧ z ∈ euclBall x₀ (R / 2)} := ⟨hlt, hx⟩
  have hpx : 0 < volume {z | C_H * u y < u z ∧ z ∈ euclBall x₀ (R / 2)} :=
    hopen_x.measure_pos volume ⟨x, hx_mem⟩
  have hzero_x : volume {z | C_H * u y < u z ∧ z ∈ euclBall x₀ (R / 2)} = 0 := by
    have hgood : ∀ z ∈ {z | C_H * u y < u z ∧ z ∈ euclBall x₀ (R / 2)},
        ¬ ∀ᵐ w ∂(volume.restrict (euclBall x₀ (R / 2))), u z ≤ C_H * u w := fun z hz hzw ↦ by
      have hopen_y : IsOpen {w | C_H * u w < u z ∧ w ∈ euclBall x₀ (R / 2)} :=
        (isOpen_lt (continuous_const.mul hu.continuous) continuous_const).inter
          (isOpen_euclBall x₀ (R / 2))
      have hpy : 0 < volume {w | C_H * u w < u z ∧ w ∈ euclBall x₀ (R / 2)} :=
        hopen_y.measure_pos volume ⟨y, ⟨hz.1, hy⟩⟩
      have hnull_y : volume.restrict (euclBall x₀ (R / 2)) {w | ¬ u z ≤ C_H * u w} = 0 :=
        ae_iff.mp hzw
      rw [Measure.restrict_apply' (isOpen_euclBall x₀ (R / 2)).measurableSet] at hnull_y
      have heq_set : {w | C_H * u w < u z ∧ w ∈ euclBall x₀ (R / 2)} =
          {w | ¬ u z ≤ C_H * u w} ∩ euclBall x₀ (R / 2) := by ext w; simp [not_le]
      rw [heq_set] at hpy; exact hpy.ne' hnull_y
    have hnull_x : volume.restrict (euclBall x₀ (R / 2))
        {z | ¬ ∀ᵐ w ∂(volume.restrict (euclBall x₀ (R / 2))), u z ≤ C_H * u w} = 0 :=
      ae_iff.mp hae_xy
    rw [Measure.restrict_apply' (isOpen_euclBall x₀ (R / 2)).measurableSet] at hnull_x
    refine measure_mono_null (fun z hz ↦ ?_) hnull_x
    exact ⟨hgood z hz, hz.2⟩
  exact hpx.ne' hzero_x

/-- **Exact Harnack oscillation shrink (Gilbarg–Trudinger Theorem 8.22)**:
if `u - m_R` and `M_R - u` both satisfy `sup_{B_{R/2}} v ≤ C_H * inf_{B_{R/2}} v` (`C_H ≥ 1`),
then `M_{R/2} - m_{R/2} ≤ ((C_H - 1) / (C_H + 1)) * (M_R - m_R)`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem harnack_oscillation_shrink {C_H m_R M_R m_half M_half : ℝ} (hCH : 1 ≤ C_H)
    (h_lo : M_half - m_R ≤ C_H * (m_half - m_R))
    (h_hi : M_R - m_half ≤ C_H * (M_R - M_half)) :
    M_half - m_half ≤ ((C_H - 1) / (C_H + 1)) * (M_R - m_R) := by
  have hden : 0 < C_H + 1 := by linarith
  have hsum : (C_H + 1) * (M_half - m_half) ≤ (C_H - 1) * (M_R - m_R) := by linarith
  have hdiv := (le_div_iff₀' hden).mpr hsum
  have heq : (C_H - 1) * (M_R - m_R) / (C_H + 1) = ((C_H - 1) / (C_H + 1)) * (M_R - m_R) := by ring
  linarith

/-- **Interior `C^{0,α}` Hölder oscillation decay from Harnack inequality**:
chains `harnack_oscillation_shrink` directly into
`KrylovSafonovRegularity.holder_osc_continuous_decay` for any `0 < α < 1` with
`(C_H - 1) / (C_H + 1) < 2^(-α)`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_holder_decay_from_harnack {C_H α R : ℝ} {ω : ℝ → ℝ}
    (hCH : 1 < C_H) (hα0 : 0 < α) (hα1 : α < 1)
    (hgap : (C_H - 1) / (C_H + 1) < (2 : ℝ) ^ (-α)) (hR : 0 < R)
    (hmono : MonotoneOn ω (Ioc 0 R)) (hω_nn : 0 ≤ ω R)
    (hshrink : ∀ r ∈ Ioc 0 R, ω (r / 2) ≤ ((C_H - 1) / (C_H + 1)) * ω r) :
    ∀ r ∈ Ioc 0 R, ω r ≤ ((2 : ℝ) ^ α * ω R) * (r / R) ^ α := by
  let θ : ℝ := 2 / (C_H + 1)
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have hθ1 : θ < 1 := by dsimp [θ]; rw [div_lt_one (by linarith)]; linarith
  have h1θ : 1 - θ = (C_H - 1) / (C_H + 1) := by
    dsimp [θ]; field_simp [(by linarith : C_H + 1 ≠ 0)]; ring
  have h := OptimizationDynamics.PDE.Viscosity.holder_osc_continuous_decay
    (θ := θ) (α := α) (R := R) (Cf := 0) (ω := ω)
    hθ0 hθ1 hα0 hα1 (by rwa [h1θ]) hR le_rfl hmono
    (fun r hr ↦ by rw [h1θ, zero_mul, add_zero]; exact hshrink r hr)
  dsimp only at h
  simp only [zero_mul, zero_div] at h
  intro r hr
  have hmax : max (ω R) 0 = ω R := max_eq_left hω_nn
  simpa only [hmax] using h r hr

end HarnackAndHolder

end OptimizationDynamics.PDE.Elliptic.MoserHarnack
