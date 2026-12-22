/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/CoordinateDescent/BlockDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026v]).
Changes: actual PiLp coordinates, arbitrary fixed sampling, existing product laws,
shared PL and scalar recurrence objects, and the existing integral Jensen theorem.
-/

module

public import OptimizationDynamics.Dynamics.BlockGradient
public import OptimizationDynamics.Dynamics.GradientDescent
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.ProbabilityMassFunction.Basic
import OptimizationDynamics.Convergence.BlockCoordinate.Gradient
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Sequences.Recurrence
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-! # Expected rates for actual sampled finite-block gradient paths -/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

namespace OptimizationDynamics

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
  [MeasurableSpace ι] [MeasurableSingletonClass ι]

private noncomputable def blockGradientPrefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (x₀ : PiLp 2 E) : (n : ℕ) → (Fin n → ι) → PiLp 2 E
  | 0, _ => x₀
  | n + 1, u => blockGradientStep L g (u (Fin.last n))
      (blockGradientPrefix L g x₀ n (Fin.init u))

omit [Fintype ι] [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private lemma blockGradient_eq_prefix (L : ι → ℝ) (g : PiLp 2 E → PiLp 2 E)
    (x₀ : PiLp 2 E) (ω : ℕ → ι) (n : ℕ) :
    blockGradient L g x₀ ω n = blockGradientPrefix L g x₀ n (ω ∘ Fin.val) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [blockGradient_succ, blockGradientPrefix, ih]
    rfl

omit [Fintype ι] in
private lemma integrable_blockGradient [Finite ι] (p : PMF ι) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E) (n : ℕ) (ψ : PiLp 2 E → ℝ) :
    Integrable (fun ω ↦ ψ (blockGradient L g x₀ ω n))
      (Measure.infinitePi fun _ : ℕ ↦ p.toMeasure) := by
  simp_rw [blockGradient_eq_prefix]
  exact integrable_infinitePi_finPrefix (fun _ ↦ p) n (fun u ↦ ψ (blockGradientPrefix L g x₀ n u))

private lemma integral_blockGradient_step (p : PMF ι) (L : ι → ℝ)
    (g : PiLp 2 E → PiLp 2 E) (x₀ : PiLp 2 E) (n : ℕ) (ψ : PiLp 2 E → ℝ) :
    ∫ ω, ψ (blockGradient L g x₀ ω (n + 1))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) =
      ∫ ω, (∑ i, (p i).toReal * ψ (blockGradientStep L g i (blockGradient L g x₀ ω n)))
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
  have hh := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) n
    (fun u i ↦ ψ (blockGradientStep L g i (blockGradientPrefix L g x₀ n u)))
  simpa only [smul_eq_mul, blockGradient_succ, blockGradient_eq_prefix] using hh

private lemma weighted_block_decrease {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C : ℝ} (hC : 0 < C) (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (x : PiLp 2 E) (fmin : ℝ) :
    ∑ i, (p i).toReal * (f (blockGradientStep L g i x) - fmin) ≤
      (f x - fmin) - (2 * C)⁻¹ * ‖g x‖ ^ 2 := by
  have hp : ∑ i, (p i).toReal = 1 := by
    simpa using (PMF.integral_eq_sum p (fun _ ↦ (1 : ℝ))).symm
  have hcoef (i : ι) : (2 * C)⁻¹ ≤ (p i).toReal * (2 * L i)⁻¹ := by
    have hh : 1 / (2 * C) ≤ (p i).toReal / (2 * L i) :=
      (div_le_div_iff₀ (mul_pos zero_lt_two hC) (mul_pos zero_lt_two (hL i))).mpr
        (by nlinarith only [hweight i])
    simpa only [one_div, div_eq_mul_inv, one_mul] using! hh
  have hbound : (2 * C)⁻¹ * ‖g x‖ ^ 2 ≤
      ∑ i, (p i).toReal * ((2 * L i)⁻¹ * ‖g x i‖ ^ 2) := by
    rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦ by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hcoef i) (sq_nonneg ‖g x i‖)
  calc
    _ ≤ ∑ i, (p i).toReal * ((f x - fmin) - (2 * L i)⁻¹ * ‖g x i‖ ^ 2) :=
      Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left
        (by linarith only [blockGradientStep_objective_le hF hL hLip i x]) ENNReal.toReal_nonneg
    _ = (f x - fmin) - ∑ i, (p i).toReal * ((2 * L i)⁻¹ * ‖g x i‖ ^ 2) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    _ ≤ _ := sub_le_sub_left hbound _

private lemma expected_block_decrease {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {L : ι → ℝ} (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C : ℝ} (hC : 0 < C) (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (x₀ : PiLp 2 E) (fmin : ℝ) (n : ℕ) :
    ∫ ω, (f (blockGradient L g x₀ ω (n + 1)) - fmin)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
      (∫ ω, (f (blockGradient L g x₀ ω n) - fmin)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) -
      (2 * C)⁻¹ * ∫ ω, ‖g (blockGradient L g x₀ ω n)‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
  rw [integral_blockGradient_step p L g x₀ n (fun x ↦ f x - fmin)]
  have hi₀ := integrable_blockGradient p L g x₀ n (fun x ↦ f x - fmin)
  have hi₁ := integrable_blockGradient p L g x₀ n (fun x ↦ ‖g x‖ ^ 2)
  have hiL := integrable_blockGradient p L g x₀ n
    (fun x ↦ ∑ i, (p i).toReal * (f (blockGradientStep L g i x) - fmin))
  have hiR := hi₀.sub (hi₁.const_mul (2 * C)⁻¹)
  have hh := integral_mono hiL hiR fun ω ↦
    weighted_block_decrease hF hL hLip p hC hweight (blockGradient L g x₀ ω n) fmin
  change (∫ ω, (∑ i, (p i).toReal *
    (f (blockGradientStep L g i (blockGradient L g x₀ ω n)) - fmin))
    ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) ≤
      ∫ ω, ((f (blockGradient L g x₀ ω n) - fmin) -
        (2 * C)⁻¹ * ‖g (blockGradient L g x₀ ω n)‖ ^ 2)
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) at hh
  rw [integral_sub hi₀ (hi₁.const_mul _), integral_const_mul] at hh
  exact hh

/-- Actual independently sampled coordinate-gradient paths have summable expected full
gradient squares under blockwise smoothness and a global objective lower bound. This
differs from [paperlib2026v] by using the existing product law, actual `PiLp` coordinates,
and arbitrary fixed sampling satisfying `Lᵢ ≤ C pᵢ`, without assumed expected descent. -/
@[main_result, cite paperlib2026v (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Summable expected full-gradient squares for actual sampled paths")]
theorem blockGradient_expected_gradient_sq_summable
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C fmin : ℝ} (hC : 0 < C) (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : PiLp 2 E) :
    Summable (fun n ↦ ∫ ω, ‖g (blockGradient L g x₀ ω n)‖ ^ 2
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) :=
  summable_of_le_sub_mul (V := fun n ↦ ∫ ω, (f (blockGradient L g x₀ ω n) - fmin)
    ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) (by positivity)
    (fun _ ↦ integral_nonneg fun _ ↦ sub_nonneg.mpr (hlower _))
    (fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    (expected_block_decrease hF hL hLip p hC hweight x₀ fmin)

/-- A deterministic iteration before `T` has expected full-gradient square bounded by
`2C` times the initial objective gap divided by `T`. This differs from [paperlib2026v]
by deriving the expected residual bound for actual `PiLp` block-gradient paths with
arbitrary fixed sampling, using the shared finite-horizon descent telescope. -/
@[main_result, cite paperlib2026v (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Best expected full-gradient square before T at most 2C times initial gap over T")]
theorem blockGradient_best_expected_gradient_sq_le
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C fmin : ℝ} (hC : 0 < C) (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hlower : ∀ x, fmin ≤ f x) (x₀ : PiLp 2 E) {T : ℕ} (hT : 0 < T) :
    ∃ k < T, (∫ ω, ‖g (blockGradient L g x₀ ω k)‖ ^ 2
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) ≤ 2 * C * (f x₀ - fmin) / T := by
  obtain ⟨k, hk, hb⟩ := exists_lt_le_div_of_le_sub_mul (by positivity : 0 < (2 * C)⁻¹)
    (fun n ↦ integral_nonneg fun ω ↦ sub_nonneg.mpr (hlower (blockGradient L g x₀ ω n)))
    (expected_block_decrease hF hL hLip p hC hweight x₀ fmin) hT
  refine ⟨k, hk, hb.trans_eq ?_⟩
  simp only [blockGradient_zero, integral_const, probReal_univ, one_smul]
  field_simp

/-- The actual independently sampled block-gradient path has geometric expected objective
decay under the existing PL inequality. This differs from [paperlib2026v] by allowing
arbitrary fixed sampling with `Lᵢ ≤ C pᵢ`, using actual finite product coordinates, and
deriving all finite-history integrability and conditional decrease without supplied rates. -/
@[main_result, cite paperlib2026v (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Expected objective gap at most (1-μ/C)^n times initial gap under PL")]
theorem blockGradient_expected_objective_le_of_polyak_lojasiewicz
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (p : PMF ι) {C μ fmin : ℝ} (hweight : ∀ i, L i ≤ C * (p i).toReal)
    (hμ : 0 < μ) (hμC : μ ≤ C) (hPL : IsPolyakLojasiewicz μ f g fmin)
    (hlower : ∀ x, fmin ≤ f x)
    (x₀ : PiLp 2 E) (n : ℕ) :
    0 ≤ (∫ ω, (f (blockGradient L g x₀ ω n) - fmin)
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)) ∧
    ∫ ω, (f (blockGradient L g x₀ ω n) - fmin)
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤
        (1 - μ / C) ^ n * (f x₀ - fmin) := by
  refine ⟨integral_nonneg (fun _ ↦ sub_nonneg.mpr (hlower _)), ?_⟩
  have hC : 0 < C := hμ.trans_le hμC
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (blockGradient L g x₀ ω k) - fmin)
    ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
  have hstep (k : ℕ) : Δ (k + 1) ≤ (1 - μ / C) * Δ k := by
    have hd := expected_block_decrease hF hL hLip p hC hweight x₀ fmin k
    have hplint : 2 * μ * Δ k ≤ ∫ ω, ‖g (blockGradient L g x₀ ω k)‖ ^ 2
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
      dsimp only [Δ]
      rw [← integral_const_mul]
      exact integral_mono
        ((integrable_blockGradient p L g x₀ k (fun x ↦ f x - fmin)).const_mul _)
        (integrable_blockGradient p L g x₀ k (fun x ↦ ‖g x‖ ^ 2)) (fun ω ↦ hPL _)
    have hscaled := mul_le_mul_of_nonneg_left hplint (by positivity : 0 ≤ (2 * C)⁻¹)
    have hid : (2 * C)⁻¹ * (2 * μ * Δ k) = μ / C * Δ k := by field_simp
    change Δ (k + 1) ≤ Δ k - _ at hd
    rw [hid] at hscaled
    linarith only [hd, hscaled]
  have hρ : 0 ≤ 1 - μ / C := sub_nonneg.mpr ((div_le_one hC).mpr hμC)
  have hh := le_pow_mul_of_le_mul hρ hstep n
  simpa only [Δ, blockGradient_zero, integral_const, probReal_univ, smul_eq_mul,
    one_mul] using! hh

/-- The actual sampled coordinate-gradient path has inverse-linear expected objective
decay for a convex objective with a bounded initial sublevel. This differs from
[paperlib2026v] by using arbitrary fixed sampling satisfying `Lᵢ ≤ C pᵢ`, the ordinary
finite ℓ² product, and the existing Jensen and quadratic-descent lemmas. Integrability,
pathwise sublevel containment, and expected descent are derived from the actual updates. -/
@[main_result, cite paperlib2026v (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := blockCoordinate) (mode := inExpectation)
    (rate := "Expected convex objective gap at most 2CR²/n on bounded initial sublevels")]
theorem blockGradient_expected_objective_le_of_convex
    {f : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E} {L : ι → ℝ}
    (hF : ∀ x, HasFDerivAt f (innerSL ℝ (g x)) x) (hL : ∀ i, 0 < L i)
    (hLip : ∀ i x h, ‖g (x + PiLp.single 2 i h) i - g x i‖ ≤ L i * ‖h‖)
    (hf : ConvexOn ℝ Set.univ f) (p : PMF ι) {C R : ℝ} (hC : 0 < C)
    (hweight : ∀ i, L i ≤ C * (p i).toReal) (hR : 0 < R)
    (x₀ xStar : PiLp 2 E) (hmin : IsMinOn f Set.univ xStar)
    (hlevel : ∀ x, f x ≤ f x₀ → ‖x - xStar‖ ≤ R) {n : ℕ} (hn : 0 < n) :
    ∫ ω, (f (blockGradient L g x₀ ω n) - f xStar)
      ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) ≤ 2 * C * R ^ 2 / n := by
  let Δ : ℕ → ℝ := fun k ↦ ∫ ω, (f (blockGradient L g x₀ ω k) - f xStar)
    ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
  have hgap : ∀ x, 0 ≤ f x - f xStar := fun x ↦ sub_nonneg.mpr (hmin (Set.mem_univ x))
  have hmem (ω : ℕ → ι) (k : ℕ) : f (blockGradient L g x₀ ω k) ≤ f x₀ := by
    have hanti : Antitone (fun j ↦ f (blockGradient L g x₀ ω j)) := by
      apply antitone_nat_of_succ_le
      intro j
      rw [blockGradient_succ]
      exact (blockGradientStep_objective_le hF hL hLip _ _).trans
        (sub_le_self _ (mul_nonneg
          (inv_nonneg.mpr (mul_nonneg zero_le_two (hL _).le)) (sq_nonneg _)))
    simpa only [blockGradient_zero] using hanti (Nat.zero_le k)
  have hpoint (x : PiLp 2 E) (hx : f x ≤ f x₀) :
      (f x - f xStar) ^ 2 ≤ R ^ 2 * ‖g x‖ ^ 2 := by
    have hs := hf.fderiv_apply_sub_le (Set.mem_univ x) (Set.mem_univ xStar) (hF x)
    have hlin : f x - f xStar ≤ ⟪g x, x - xStar⟫_ℝ := by
      rw [innerSL_apply_apply, show xStar - x = -(x - xStar) by abel, inner_neg_right] at hs
      linarith only [hs]
    have hh : f x - f xStar ≤ ‖g x‖ * R := hlin.trans
      ((real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hlevel x hx) (norm_nonneg _)))
    simpa only [mul_pow, mul_comm] using pow_le_pow_left₀ (hgap x) hh 2
  let γ : ℝ := (2 * C * R ^ 2)⁻¹
  have hquad (k : ℕ) : Δ (k + 1) ≤ Δ k - γ * (Δ k) ^ 2 := by
    have hi₀ := integrable_blockGradient p L g x₀ k (fun x ↦ f x - f xStar)
    have hi₂ := integrable_blockGradient p L g x₀ k (fun x ↦ (f x - f xStar) ^ 2)
    have hJ : (Δ k) ^ 2 ≤ ∫ ω, (f (blockGradient L g x₀ ω k) - f xStar) ^ 2
        ∂Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure) := by
      exact (Even.convexOn_pow (𝕜 := ℝ) (show Even 2 by decide)).map_integral_le
        (by fun_prop) isClosed_univ (Filter.Eventually.of_forall fun _ ↦ Set.mem_univ _) hi₀ hi₂
    have hInt := integral_mono hi₂
      ((integrable_blockGradient p L g x₀ k (fun x ↦ ‖g x‖ ^ 2)).const_mul (R ^ 2))
      (fun ω ↦ hpoint _ (hmem ω k))
    rw [integral_const_mul] at hInt
    have hscaled := mul_le_mul_of_nonneg_left (hJ.trans hInt) (by positivity : 0 ≤ γ)
    have hid (t : ℝ) : γ * (R ^ 2 * t) = (2 * C)⁻¹ * t := by
      dsimp only [γ]
      field_simp
    rw [hid] at hscaled
    have hd := expected_block_decrease hF hL hLip p hC hweight x₀ (f xStar) k
    change Δ (k + 1) ≤ Δ k - _ at hd
    linarith only [hd, hscaled]
  have hh := le_inv_mul_of_le_sub_sq (V := Δ)
    (fun _ ↦ integral_nonneg fun _ ↦ hgap _) (by positivity : 0 < γ) hquad hn
  refine hh.trans_eq ?_
  dsimp only [γ]
  field_simp

end OptimizationDynamics
