/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/AcceleratedDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026w]).
Changes: actual PiLp coordinates, shared block-gradient decrease and supporting-hyperplane
calculus, explicit finite sums, existing sampling laws, and rational extrapolation.
-/

module

public import OptimizationDynamics.Dynamics.AcceleratedBlockGradient
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
import OptimizationDynamics.Convergence.BlockCoordinate.Gradient
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Lyapunov estimates for actual accelerated sampled block-gradient states -/

@[expose] public section

open Set
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

private lemma weighted_square_sub_single (L : ι → ℝ) (x : PiLp 2 E) (i : ι) (h : E i) :
    (∑ j, L j * ‖(x - PiLp.single 2 i h) j‖ ^ 2) =
      (∑ j, L j * ‖x j‖ ^ 2) - 2 * L i * ⟪x i, h⟫_ℝ + L i * ‖h‖ ^ 2 := by
  have hdiff : (∑ j, L j * ‖(x - PiLp.single 2 i h) j‖ ^ 2) -
      (∑ j, L j * ‖x j‖ ^ 2) = L i * (‖x i - h‖ ^ 2 - ‖x i‖ ^ 2) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · simp only [PiLp.sub_apply, PiLp.single_eq_same]
      ring
    · intro j _ hji
      change L j * ‖x j - Pi.single i h j‖ ^ 2 - L j * ‖x j‖ ^ 2 = 0
      rw [Pi.single_eq_of_ne hji, sub_zero, sub_self]
    · simp
  rw [norm_sub_sq_real] at hdiff
  linarith only [hdiff]

/-- Uniform averaging of the actual accelerated update gives the coordinate Lyapunov
decrease. This differs from [paperlib2026w] by using the existing coordinate-gradient
step, ordinary finite product injections, and explicit finite sums in place of parallel
block-family and weighted-space objects. -/
@[main_result, cite paperlib2026w (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Actual one-step uniformly averaged accelerated coordinate Lyapunov decrease")]
theorem acceleratedBlockGradientStep_averaged_energy_le
    [Nonempty ι] {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (y z xStar : PiLp 2 E) :
    let M : ℝ := Fintype.card ι
    let avgF := M⁻¹ * ∑ i, f (acceleratedBlockGradientStep L g θ i (y, z)).1
    let avgW := M⁻¹ * ∑ i, ∑ j,
      L j * ‖((acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar) j‖ ^ 2
    (avgF - f xStar) / θ ^ 2 + M ^ 2 / 2 * avgW ≤
      (1 - θ) / θ ^ 2 * (f y - f xStar) + M ^ 2 / 2 * ∑ i, L i * ‖(z - xStar) i‖ ^ 2 := by
  intro M avgF avgW
  let v := (1 - θ) • y + θ • z
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hFstep (i : ι) : f (acceleratedBlockGradientStep L g θ i (y, z)).1 ≤
      f v - (2 * L i)⁻¹ * ‖g v i‖ ^ 2 :=
    blockGradientStep_objective_le hF hL hLip i v
  have hAvgF : avgF ≤ f v - (2 * M)⁻¹ * ∑ i, (L i)⁻¹ * ‖g v i‖ ^ 2 := by
    calc
      _ ≤ M⁻¹ * ∑ i, (f v - (2 * L i)⁻¹ * ‖g v i‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hFstep i) (inv_nonneg.mpr hM.le)
      _ = f v - (2 * M)⁻¹ * ∑ i, (L i)⁻¹ * ‖g v i‖ ^ 2 := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        change M⁻¹ * (M * f v - _) = _
        rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul,
          Finset.mul_sum, Finset.mul_sum]
        congr 1
        apply Finset.sum_congr rfl
        intro i _
        ring
  have hWstep (i : ι) :
      (∑ j, L j * ‖((acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar) j‖ ^ 2) =
        (∑ j, L j * ‖(z - xStar) j‖ ^ 2) -
          2 * (M * θ)⁻¹ * ⟪(z - xStar) i, g v i⟫_ℝ +
          (M ^ 2 * θ ^ 2 * L i)⁻¹ * ‖g v i‖ ^ 2 := by
    have heq : (acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar =
        (z - xStar) - PiLp.single 2 i ((M * θ * L i)⁻¹ • g v i) := by
      dsimp only [acceleratedBlockGradientStep, v, M]
      abel
    rw [heq, weighted_square_sub_single]
    simp only [real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_nonneg (mul_nonneg hM.le hθ.le) (hL i).le)),
      mul_pow]
    field_simp [(hL i).ne', hM.ne', hθ.ne']
  have hAvgW : avgW = (∑ j, L j * ‖(z - xStar) j‖ ^ 2) -
      2 * (M ^ 2 * θ)⁻¹ * ⟪z - xStar, g v⟫_ℝ +
      (M ^ 3 * θ ^ 2)⁻¹ * ∑ i, (L i)⁻¹ * ‖g v i‖ ^ 2 := by
    dsimp only [avgW]
    simp only [hWstep, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← PiLp.inner_apply]
    change M⁻¹ * (M * _ - _ + _) = _
    rw [mul_add, mul_sub, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
    congr 1
    · ring
    · rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
  have hsy := hf.fderiv_apply_sub_le (mem_univ v) (mem_univ y) (hF v)
  have hss := hf.fderiv_apply_sub_le (mem_univ v) (mem_univ xStar) (hF v)
  rw [innerSL_apply_apply] at hsy hss
  have hv : (1 - θ) • (y - v) + θ • (xStar - v) = -(θ • (z - xStar)) := by
    dsimp only [v]
    module
  have hin : (1 - θ) * ⟪g v, y - v⟫_ℝ + θ * ⟪g v, xStar - v⟫_ℝ =
      -(θ * ⟪z - xStar, g v⟫_ℝ) := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right,
      hv, inner_neg_right, real_inner_smul_right, real_inner_comm]
  have hconv : f v - θ * ⟪z - xStar, g v⟫_ℝ ≤ (1 - θ) * f y + θ * f xStar := by
    have h₁ := mul_le_mul_of_nonneg_left hsy (sub_nonneg.mpr hθ₁)
    have h₂ := mul_le_mul_of_nonneg_left hss hθ.le
    nlinarith only [h₁, h₂, hin]
  have hconvScaled : (f v - f xStar) / θ ^ 2 - θ⁻¹ * ⟪z - xStar, g v⟫_ℝ ≤
      (1 - θ) / θ ^ 2 * (f y - f xStar) := by
    have hh := mul_le_mul_of_nonneg_left hconv (by positivity : 0 ≤ (θ ^ 2)⁻¹)
    have hid (a b c : ℝ) : (θ ^ 2)⁻¹ * (a - θ * c) - (θ ^ 2)⁻¹ * b =
        (a - b) / θ ^ 2 - θ⁻¹ * c := by field_simp; ring
    have hid' : (θ ^ 2)⁻¹ * ((1 - θ) * f y + θ * f xStar) - (θ ^ 2)⁻¹ * f xStar =
        (1 - θ) / θ ^ 2 * (f y - f xStar) := by ring
    have hh' := sub_le_sub_right hh ((θ ^ 2)⁻¹ * f xStar)
    rw [hid, hid'] at hh'
    exact hh'
  have hFscaled := mul_le_mul_of_nonneg_left (sub_le_sub_right hAvgF (f xStar))
    (by positivity : 0 ≤ (θ ^ 2)⁻¹)
  have hcancel : (θ ^ 2)⁻¹ * ((2 * M)⁻¹ * ∑ i, (L i)⁻¹ * ‖g v i‖ ^ 2) =
      M ^ 2 / 2 * ((M ^ 3 * θ ^ 2)⁻¹ * ∑ i, (L i)⁻¹ * ‖g v i‖ ^ 2) := by
    field_simp
  have hinner : M ^ 2 / 2 * (2 * (M ^ 2 * θ)⁻¹ * ⟪z - xStar, g v⟫_ℝ) =
      θ⁻¹ * ⟪z - xStar, g v⟫_ℝ := by field_simp
  rw [hAvgW]
  rw [div_eq_mul_inv, mul_comm (avgF - f xStar)]
  rw [mul_add]
  simp only [mul_sub]
  rw [hinner]
  simp only [div_eq_mul_inv, mul_sub, sub_mul]
    at hFscaled hconvScaled hcancel ⊢
  linarith only [hFscaled, hconvScaled, hcancel]

private noncomputable def acceleratedPrefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) : (n : ℕ) → (Fin n → ι) → PiLp 2 E × PiLp 2 E
  | 0, _ => p₀
  | n + 1, u => acceleratedBlockGradientStep L g
      (blockAccelerationParameter (Fintype.card ι) n) (u (Fin.last n))
      (acceleratedPrefix L g p₀ n (Fin.init u))

private lemma accelerated_eq_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) (ω : ℕ → ι) (n : ℕ) :
    acceleratedBlockGradient L g p₀ ω n = acceleratedPrefix L g p₀ n (ω ∘ Fin.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [acceleratedBlockGradient_succ, acceleratedPrefix, ih]
    rfl

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]

private lemma integrable_accelerated (p : PMF ι) (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (p₀ : PiLp 2 E × PiLp 2 E) (n : ℕ) (ψ : (PiLp 2 E × PiLp 2 E) → ℝ) :
    Integrable (fun ω ↦ ψ (acceleratedBlockGradient L g p₀ ω n))
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) := by
  simp_rw [accelerated_eq_prefix]
  exact integrable_infinitePi_finPrefix (fun _ ↦ p) n
    (fun u ↦ ψ (acceleratedPrefix L g p₀ n u))

private lemma integral_accelerated_step (p : PMF ι) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (p₀ : PiLp 2 E × PiLp 2 E) (n : ℕ)
    (ψ : (PiLp 2 E × PiLp 2 E) → ℝ) :
    ∫ ω, ψ (acceleratedBlockGradient L g p₀ ω (n + 1))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) =
      ∫ ω, (∑ i, (p i).toReal * ψ (acceleratedBlockGradientStep L g
        (blockAccelerationParameter (Fintype.card ι) n) i (acceleratedBlockGradient L g p₀ ω n)))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
  have hh := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) n (fun u i ↦
    ψ (acceleratedBlockGradientStep L g (blockAccelerationParameter (Fintype.card ι) n) i
      (acceleratedPrefix L g p₀ n u)))
  simpa only [smul_eq_mul, acceleratedBlockGradient_succ, accelerated_eq_prefix] using hh

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma accelerated_average_energy [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) {θ : ℝ} (hθ : 0 < θ) (hθ₁ : θ ≤ 1)
    (y z xStar : PiLp 2 E) :
    let M : ℝ := Fintype.card ι
    let W : PiLp 2 E → ℝ := fun x ↦ ∑ i, L i * ‖x i‖ ^ 2
    ∑ i, ((PMF.uniformOfFintype ι) i).toReal *
      ((θ ^ 2)⁻¹ * (f (acceleratedBlockGradientStep L g θ i (y, z)).1 - f xStar) +
        M ^ 2 / 2 * W ((acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar)) ≤
      (1 - θ) / θ ^ 2 * (f y - f xStar) + M ^ 2 / 2 * W (z - xStar) := by
  intro M W
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hweights (i : ι) : ((PMF.uniformOfFintype ι) i).toReal = M⁻¹ := by simp [M]
  simp_rw [hweights]
  have hcost : M⁻¹ * (∑ i, (f (acceleratedBlockGradientStep L g θ i (y, z)).1 - f xStar)) =
      M⁻¹ * (∑ i, f (acceleratedBlockGradientStep L g θ i (y, z)).1) - f xStar := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    change M⁻¹ * (_ - M * f xStar) = _
    rw [mul_sub, ← mul_assoc, inv_mul_cancel₀ hM.ne', one_mul]
  have hsplit : (∑ i, M⁻¹ *
      ((θ ^ 2)⁻¹ * (f (acceleratedBlockGradientStep L g θ i (y, z)).1 - f xStar) +
        M ^ 2 / 2 * W ((acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar))) =
      (θ ^ 2)⁻¹ * (M⁻¹ * (∑ i, (f (acceleratedBlockGradientStep L g θ i (y, z)).1 - f xStar))) +
        M ^ 2 / 2 * (M⁻¹ * ∑ i, W ((acceleratedBlockGradientStep L g θ i (y, z)).2 - xStar)) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    ring
  rw [hsplit, hcost]
  simpa only [div_eq_mul_inv, mul_comm] using!
    acceleratedBlockGradientStep_averaged_energy_le hF hL hLip hf hθ hθ₁ y z xStar

/-- The actual uniformly sampled accelerated coordinate path has inverse-quadratic
expected objective decay from the initial objective and weighted squared distance.
This differs from [paperlib2026w] by using the rational extrapolation schedule, existing
finite product coordinates and product sampling law, and derived finite-history
integrability. The reference global minimum makes the one-sided scalar recurrence
sufficient; no radius bound, finite-dimensionality, or ambient completeness is required. -/
@[main_result, cite paperlib2026w (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Actual accelerated sampled objective gap O(M²/(n+2M)²) at iteration n+1")]
theorem acceleratedBlockGradient_expected_objective_le [Nonempty ι]
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ univ f) (x₀ xStar : PiLp 2 E) (hmin : IsMinOn f univ xStar) (n : ℕ) :
    let M : ℝ := Fintype.card ι
    let ν := Measure.infinitePi (fun _ : ℕ ↦ (PMF.uniformOfFintype ι).toMeasure)
    0 ≤ (∫ ω, (f (acceleratedBlockGradient L g (x₀, x₀) ω (n + 1)).1 - f xStar) ∂ν) ∧
      (∫ ω, (f (acceleratedBlockGradient L g (x₀, x₀) ω (n + 1)).1 - f xStar) ∂ν) ≤
        4 * M ^ 2 / ((n : ℝ) + 2 * M) ^ 2 *
          ((1 - M⁻¹) * (f x₀ - f xStar) +
            (1 / 2 : ℝ) * ∑ i, L i * ‖(x₀ - xStar) i‖ ^ 2) := by
  intro M ν
  let p := PMF.uniformOfFintype ι
  let θ := blockAccelerationParameter (Fintype.card ι)
  let W : PiLp 2 E → ℝ := fun x ↦ ∑ i, L i * ‖x i‖ ^ 2
  let S (k : ℕ) (ω : ℕ → ι) := acceleratedBlockGradient L g (x₀, x₀) ω k
  let H (t : ℝ) (s : PiLp 2 E × PiLp 2 E) :=
    (t ^ 2)⁻¹ * (f s.1 - f xStar) + M ^ 2 / 2 * W (s.2 - xStar)
  let R (t : ℝ) (s : PiLp 2 E × PiLp 2 E) :=
    (1 - t) / t ^ 2 * (f s.1 - f xStar) + M ^ 2 / 2 * W (s.2 - xStar)
  have hM : 0 < M := Nat.cast_pos.mpr Fintype.card_pos
  have hcard : 0 < Fintype.card ι := Fintype.card_pos
  have hθ (k : ℕ) : 0 < θ k := blockAccelerationParameter_pos hcard k
  have hθ₁ (k : ℕ) : θ k ≤ 1 := blockAccelerationParameter_le_one hcard k
  have hW (x : PiLp 2 E) : 0 ≤ W x :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hL i).le (sq_nonneg _)
  have hgap (s : PiLp 2 E × PiLp 2 E) : 0 ≤ f s.1 - f xStar :=
    sub_nonneg.mpr (hmin (mem_univ s.1))
  have hi (k : ℕ) (ψ : (PiLp 2 E × PiLp 2 E) → ℝ) :
      Integrable (fun ω ↦ ψ (S k ω)) ν := integrable_accelerated p L g (x₀, x₀) k ψ
  have htrans (k : ℕ) : (∫ ω, H (θ k) (S (k + 1) ω) ∂ν) ≤
      ∫ ω, R (θ k) (S k ω) ∂ν := by
    change (∫ ω, H (θ k) (acceleratedBlockGradient L g (x₀, x₀) ω (k + 1)) ∂ν) ≤ _
    rw [integral_accelerated_step p L g (x₀, x₀) k (H (θ k))]
    exact integral_mono
      (hi k (fun s ↦ ∑ i, (p i).toReal * H (θ k) (acceleratedBlockGradientStep L g (θ k) i s)))
      (hi k (R (θ k))) (fun ω ↦ accelerated_average_energy hF hL hLip hf
        (hθ k) (hθ₁ k) (S k ω).1 (S k ω).2 xStar)
  have hRle (k : ℕ) (s : PiLp 2 E × PiLp 2 E) : R (θ (k + 1)) s ≤ H (θ k) s := by
    have hr := blockAccelerationParameter_recurrence hcard k
    change (1 - θ (k + 1)) / θ (k + 1) ^ 2 = 1 / θ k ^ 2 - 1 / 4 at hr
    have hc : (1 - θ (k + 1)) / θ (k + 1) ^ 2 ≤ (θ k ^ 2)⁻¹ := by
      rw [hr, one_div]
      linarith
    exact add_le_add (mul_le_mul_of_nonneg_right hc (hgap s)) le_rfl
  let K (k : ℕ) := ∫ ω, H (θ k) (S (k + 1) ω) ∂ν
  have hKstep (k : ℕ) : K (k + 1) ≤ K k := (htrans (k + 1)).trans
    (integral_mono (hi (k + 1) (R (θ (k + 1)))) (hi (k + 1) (H (θ k)))
      (fun ω ↦ hRle k (S (k + 1) ω)))
  have hK₀ : K 0 ≤ R (θ 0) (x₀, x₀) := by
    have hh := htrans 0
    simpa only [S, acceleratedBlockGradient_zero, integral_const, probReal_univ, one_smul]
      using hh
  have hKn : K n ≤ R (θ 0) (x₀, x₀) :=
    ((antitone_nat_of_succ_le hKstep) (Nat.zero_le n)).trans hK₀
  have hdrop : (θ n ^ 2)⁻¹ * (∫ ω, (f (S (n + 1) ω).1 - f xStar) ∂ν) ≤ K n := by
    rw [← integral_const_mul]
    exact integral_mono
      (hi (n + 1) (fun s ↦ (θ n ^ 2)⁻¹ * (f s.1 - f xStar))) (hi (n + 1) (H (θ n)))
      (fun ω ↦ le_add_of_nonneg_right (mul_nonneg (by positivity) (hW _)))
  have hh := mul_le_mul_of_nonneg_left (hdrop.trans hKn) (sq_nonneg (θ n))
  have hcancel : θ n ^ 2 * ((θ n ^ 2)⁻¹ *
      (∫ ω, (f (S (n + 1) ω).1 - f xStar) ∂ν)) =
        ∫ ω, (f (S (n + 1) ω).1 - f xStar) ∂ν := by field_simp [(hθ n).ne']
  rw [hcancel] at hh
  refine ⟨integral_nonneg fun ω ↦ hgap (S (n + 1) ω), hh.trans_eq ?_⟩
  dsimp only [R, θ, blockAccelerationParameter, Prod.fst, Prod.snd]
  norm_num only [Nat.cast_zero, zero_add]
  field_simp
  ring

end OptimizationDynamics
