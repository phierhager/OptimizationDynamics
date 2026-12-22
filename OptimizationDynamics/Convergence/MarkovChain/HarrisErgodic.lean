/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Probability.Martingale.StrongLaw
import OptimizationDynamics.Foundations.Probability.Process.Filtration
import Mathlib.Analysis.PSeries
public import Mathlib.Probability.Kernel.Invariance
public import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Probability.StrongMarkov
import OptimizationDynamics.Convergence.MarkovChain.HarrisMixing
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Probability.MarkovMarginal
import OptimizationDynamics.Probability.NonFellerDrift
import OptimizationDynamics.Probability.PoissonMartingale

/-! # Unbounded `V`-weighted Poisson equations and Harris ergodic theorems

This module extends Markov chain ergodic theory from finite chains and bounded Poisson solutions
to general measurable and standard-Borel state spaces with unbounded observables satisfying
`|f x| ≤ M * (1 + V x)`:

1. **Unbounded `V`-weighted Poisson equation** (`harris_unbounded_poisson_solution`):
   From `V`-uniform geometric convergence `|P^n f x - ∫ f dπ| ≤ C M (1 + V x) ρ^n`, the Green
   series `g x = ∑' n, (P^n f x - ∫ f dπ)` converges absolutely, satisfies the `V`-norm bound
   `|g x| ≤ (C M / (1 - ρ)) (1 + V x)`, solves `g x - P g x = f x - ∫ f dπ` pointwise, is
   centered (`∫ g dπ = 0`), and is unique up to additive constants in the `V`-weighted class.

2. **Expected ergodic-average `O(1 / N)` rates** (`harris_expected_ergodic_average_le`,
   `harris_expected_ergodic_average_convergence`):
   For all measurable `f` with `|f x| ≤ M (1 + V x)`,
   `|(∑_{n<N} P^n f x) / N - ∫ f dπ| ≤ C M (1 + V x) / ((1 - ρ) N)`.

3. **Unbounded `L¹` conditional transition identity and Harris strong law**
   (`markovTrajectoryMeasure_condExp_succ_of_integrable`,
   `markovChain_unbounded_poisson_strong_law`,
   `harris_sampled_unbounded_ergodic_strong_law`):
   On actual Ionescu–Tulcea trajectories `markovTrajectoryMeasure K μ`, a `V`-weighted Poisson
   solution together with uniformly bounded second `V`-moments along the chain yields a
   martingale-difference sequence with uniformly bounded variance and `g(X_n) / n → 0` a.s.
   (via Borel–Cantelli), proving almost-sure empirical-average convergence for unbounded
   observables `|f x| ≤ M (1 + V x)`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Finset Set Topology
open scoped ENNReal NNReal

namespace OptimizationDynamics.MarkovChain

variable {S : Type*} [MeasurableSpace S]

/-! ### Part 1: Unbounded `V`-weighted Poisson equation and expected averages -/

/-- Strong measurability of `x ↦ ∫ y, f y ∂(K ^ n) x` for any strongly measurable `f`. -/
@[folklore, nolint taxonomy]
lemma stronglyMeasurable_markov_pow_integral (K : Kernel S S)
    {f : S → ℝ} (hf : StronglyMeasurable f) (n : ℕ) :
    StronglyMeasurable (fun x ↦ ∫ y, f y ∂(K ^ n) x) :=
  hf.integral_kernel

/-- **Unbounded `V`-weighted Poisson equation.** Under `V`-uniform geometric convergence
`|P^n f x - π(f)| ≤ C * M * (1 + V x) * ρ^n` (`ρ < 1`) and `V`-drift `P V ≤ γ V + K_d` with
`∫⁻ V dπ < ∞`, the Green potential `g x = ∑' n, (P^n f x - π(f))` converges absolutely,
satisfies `|g x| ≤ (C * M / (1 - ρ)) * (1 + V x)`, solves `g x - P g x = f x - π(f)`, and is
centered (`∫ g dπ = 0`). This differs from [meyntweedie2009], Theorem 17.4.2, by assuming the
explicit `V`-uniform geometric convergence rate directly on an arbitrary measurable space. -/
@[main_result, cite meyntweedie2009 "Theorem 17.4.2" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := inExpectation) (rate := "V-weighted Poisson solution from geometric ergodicity")]
theorem harris_unbounded_poisson_solution {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d : ℝ≥0}
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d)
    {π : Measure S} [IsProbabilityMeasure π] (hπ_inv : K.Invariant π)
    (hπV : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞)
    {C ρ M : ℝ≥0} (hρ : ρ < 1)
    {f : S → ℝ} (hf : Measurable f) (hM : ∀ y, |f y| ≤ (M : ℝ) * (1 + (V y : ℝ)))
    (hrate : ∀ (x : S) (n : ℕ),
      |∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π| ≤
        (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n) :
    ∃ g : S → ℝ, Measurable g ∧
      (∀ x, |g x| ≤ ((C * M / (1 - ρ) : ℝ≥0) : ℝ) * (1 + (V x : ℝ))) ∧
      (∀ x, g x - markovOperator K g x = f x - ∫ y, f y ∂π) ∧
      ∫ x, g x ∂π = 0 := by
  let c : ℝ := ∫ y, f y ∂π
  let u : ℕ → S → ℝ := fun n x ↦ ∫ y, f y ∂(K ^ n) x - c
  let g : S → ℝ := fun x ↦ ∑' n, u n x
  have hpos_ρ : (0 : ℝ) < 1 - (ρ : ℝ) := by
    have : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    linarith
  have hu_meas (n : ℕ) : Measurable (u n) :=
    (hf.stronglyMeasurable.integral_kernel.measurable).sub measurable_const
  have hg_meas : Measurable g := Measurable.tsum hu_meas
  have hsum_geom (x : S) : Summable (fun n : ℕ ↦
      (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n) :=
    (summable_geometric_of_lt_one ρ.coe_nonneg (by exact_mod_cast hρ)).mul_left _
  have hu_summ (x : S) : Summable (fun n ↦ ‖u n x‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ by simpa [u, c, Real.norm_eq_abs] using hrate x n) (hsum_geom x)
  have hg_bound (x : S) : |g x| ≤ ((C * M / (1 - ρ) : ℝ≥0) : ℝ) * (1 + (V x : ℝ)) := by
    calc |g x| = ‖∑' n, u n x‖ := rfl
      _ ≤ ∑' n, ‖u n x‖ := norm_tsum_le_tsum_norm (hu_summ x)
      _ ≤ ∑' n, (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n :=
          (hu_summ x).tsum_le_tsum (fun n ↦ by simpa [u, c, Real.norm_eq_abs] using hrate x n)
            (hsum_geom x)
      _ = (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (1 - (ρ : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one ρ.coe_nonneg (by exact_mod_cast hρ)]
      _ = ((C * M / (1 - ρ) : ℝ≥0) : ℝ) * (1 + (V x : ℝ)) := by
          rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hρ.le, NNReal.coe_one]
          ring
  let B : ℝ≥0 := C * M / (1 - ρ)
  have h1V_int (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ y, (V y : ℝ≥0∞) ∂μ ≠ ∞) :
      Integrable (fun y ↦ (1 : ℝ) + (V y : ℝ)) μ :=
    (integrable_const (1 : ℝ)).add
      (integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable hμ)
  have hf_int_of_V (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ y, (V y : ℝ≥0∞) ∂μ ≠ ∞) :
      Integrable f μ :=
    ((h1V_int μ hμ).const_mul (M : ℝ)).mono' hf.aestronglyMeasurable
      (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hM y)
  have hVK_fin (x : S) : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (hD x)
  have hVKn_fin (x : S) (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (Kernel.pow_lintegral_drift hV hD n x)
  have hpoiss (x : S) : g x - markovOperator K g x = f x - c := by
    have hshift_sum : ∫ y, (∑' n, u n y) ∂K x = ∑' n, ∫ y, u n y ∂K x := by
      refine integral_tsum (fun n ↦ (hu_meas n).aestronglyMeasurable) ?_
      have hts : (∑' n, ∫⁻ y, ‖u n y‖ₑ ∂K x) ≤
          (B : ℝ≥0∞) * ∫⁻ y, (1 + (V y : ℝ≥0∞)) ∂K x := by
        calc ∑' n, ∫⁻ y, ‖u n y‖ₑ ∂K x
            = ∫⁻ y, ∑' n, ‖u n y‖ₑ ∂K x :=
              (lintegral_tsum fun n ↦ (hu_meas n).enorm.aemeasurable).symm
          _ ≤ ∫⁻ y, (B : ℝ≥0∞) * (1 + (V y : ℝ≥0∞)) ∂K x := by
              refine lintegral_mono fun y ↦ ?_
              have hbound_y : ∑' n, ‖u n y‖ ≤ (B : ℝ) * (1 + (V y : ℝ)) := by
                calc ∑' n, ‖u n y‖
                    ≤ ∑' n, (C : ℝ) * (M : ℝ) * (1 + (V y : ℝ)) * (ρ : ℝ) ^ n :=
                      (hu_summ y).tsum_le_tsum
                        (fun n ↦ by simpa [u, c, Real.norm_eq_abs] using hrate y n) (hsum_geom y)
                  _ = (B : ℝ) * (1 + (V y : ℝ)) := by
                      rw [tsum_mul_left, tsum_geometric_of_lt_one ρ.coe_nonneg
                        (by exact_mod_cast hρ)]
                      dsimp only [B]
                      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hρ.le, NNReal.coe_one]
                      ring
              calc ∑' n, ‖u n y‖ₑ
                  = ∑' n, ENNReal.ofReal ‖u n y‖ := by congr 1; funext n; exact (ofReal_norm _).symm
                _ = ENNReal.ofReal (∑' n, ‖u n y‖) :=
                    (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) (hu_summ y)).symm
                _ ≤ ENNReal.ofReal ((B : ℝ) * (1 + (V y : ℝ))) := ENNReal.ofReal_le_ofReal hbound_y
                _ = (B : ℝ≥0∞) * (1 + (V y : ℝ≥0∞)) := by
                    simp [ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_add zero_le_one
                      (V y).coe_nonneg, ENNReal.ofReal_coe_nnreal]
          _ = (B : ℝ≥0∞) * ∫⁻ y, (1 + (V y : ℝ≥0∞)) ∂K x :=
              lintegral_const_mul _ (measurable_const.add hV.coe_nnreal_ennreal)
      refine (lt_of_le_of_lt hts ?_).ne
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, (hVK_fin x).lt_top⟩
    have hstep (n : ℕ) : ∫ y, u n y ∂K x = u (n + 1) x := by
      have hf_int_n : Integrable f ((K ^ (n + 1)) x) := hf_int_of_V _ (hVKn_fin x (n + 1))
      have h1 : ∫ y, ∫ z, f z ∂(K ^ n) y ∂K x = ∫ z, f z ∂(K ^ (n + 1)) x := by
        have hcomp : (K ^ (n + 1)) x = ((K ^ n) ∘ₘ K x) := by
          rw [pow_succ, Kernel.mul_eq_comp, Kernel.comp_apply]
        rw [hcomp]
        exact (Kernel.integral_comp (κ := Kernel.const Unit (K x)) (η := K ^ n) (a := ())
          (by change Integrable f ((K ^ n : Kernel S S) ∘ₘ K x); rwa [← hcomp])).symm
      dsimp only [u]
      rw [integral_sub (by
        have hdom_n : Integrable (fun y ↦ |c| + (C : ℝ) * (M : ℝ) * (1 + (V y : ℝ)) * (ρ : ℝ) ^ n)
            (K x) :=
          (integrable_const _).add (((h1V_int (K x) (hVK_fin x)).const_mul _).mul_const _)
        refine hdom_n.mono' (hf.stronglyMeasurable.integral_kernel.aestronglyMeasurable)
          (.of_forall fun y ↦ ?_)
        rw [Real.norm_eq_abs]
        have := hrate y n
        calc |∫ z, f z ∂(K ^ n) y|
            ≤ |c| + |∫ z, f z ∂(K ^ n) y - c| := by
              have := abs_add_le c (∫ z, f z ∂(K ^ n) y - c); simpa using this
          _ ≤ |c| + (C : ℝ) * (M : ℝ) * (1 + (V y : ℝ)) * (ρ : ℝ) ^ n := by gcongr)
        (integrable_const c), integral_const, measureReal_def, measure_univ,
        ENNReal.toReal_one, one_smul, h1]
    have hsplit : g x = u 0 x + ∑' n, u (n + 1) x :=
      ((hu_summ x).of_norm).tsum_eq_zero_add
    have hu0 : u 0 x = f x - c := by
      dsimp only [u]
      have h0 : (K ^ 0) x = Measure.dirac x := by rw [pow_zero]; rfl
      rw [h0, integral_dirac' f x hf.stronglyMeasurable]
    change g x - ∫ y, g y ∂K x = f x - c
    rw [show (∫ y, g y ∂K x) = ∑' n, ∫ y, u n y ∂K x from hshift_sum]
    simp_rw [hstep]
    rw [hsplit, hu0]
    ring
  have hg_center : ∫ x, g x ∂π = 0 := by
    have hts : ∫ x, (∑' n, u n x) ∂π = ∑' n, ∫ x, u n x ∂π := by
      refine integral_tsum (fun n ↦ (hu_meas n).aestronglyMeasurable) ?_
      have hle : (∑' n, ∫⁻ x, ‖u n x‖ₑ ∂π) ≤ (B : ℝ≥0∞) * ∫⁻ x, (1 + (V x : ℝ≥0∞)) ∂π := by
        calc ∑' n, ∫⁻ x, ‖u n x‖ₑ ∂π
            = ∫⁻ x, ∑' n, ‖u n x‖ₑ ∂π :=
              (lintegral_tsum fun n ↦ (hu_meas n).enorm.aemeasurable).symm
          _ ≤ ∫⁻ x, (B : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) ∂π := by
              refine lintegral_mono fun x ↦ ?_
              have hbx : ∑' n, ‖u n x‖ ≤ (B : ℝ) * (1 + (V x : ℝ)) := by
                calc ∑' n, ‖u n x‖
                    ≤ ∑' n, (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n :=
                      (hu_summ x).tsum_le_tsum
                        (fun n ↦ by simpa [u, c, Real.norm_eq_abs] using hrate x n) (hsum_geom x)
                  _ = (B : ℝ) * (1 + (V x : ℝ)) := by
                      rw [tsum_mul_left, tsum_geometric_of_lt_one ρ.coe_nonneg
                        (by exact_mod_cast hρ)]
                      dsimp only [B]
                      rw [NNReal.coe_div, NNReal.coe_mul, NNReal.coe_sub hρ.le, NNReal.coe_one]
                      ring
              calc ∑' n, ‖u n x‖ₑ
                  = ∑' n, ENNReal.ofReal ‖u n x‖ := by congr 1; funext n; exact (ofReal_norm _).symm
                _ = ENNReal.ofReal (∑' n, ‖u n x‖) :=
                    (ENNReal.ofReal_tsum_of_nonneg (fun n ↦ norm_nonneg _) (hu_summ x)).symm
                _ ≤ ENNReal.ofReal ((B : ℝ) * (1 + (V x : ℝ))) := ENNReal.ofReal_le_ofReal hbx
                _ = (B : ℝ≥0∞) * (1 + (V x : ℝ≥0∞)) := by
                    simp [ENNReal.ofReal_mul B.coe_nonneg, ENNReal.ofReal_add zero_le_one
                      (V x).coe_nonneg, ENNReal.ofReal_coe_nnreal]
          _ = (B : ℝ≥0∞) * ∫⁻ x, (1 + (V x : ℝ≥0∞)) ∂π :=
              lintegral_const_mul _ (measurable_const.add hV.coe_nnreal_ennreal)
      refine (lt_of_le_of_lt hle ?_).ne
      refine ENNReal.mul_lt_top ENNReal.coe_lt_top ?_
      rw [lintegral_add_left measurable_const, MeasureTheory.lintegral_const, measure_univ, mul_one]
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, hπV.lt_top⟩
    rw [show g = fun x ↦ ∑' n, u n x from rfl, hts]
    have hzero (n : ℕ) : ∫ x, u n x ∂π = 0 := by
      have hinv := Kernel.pow_invariant_of_invariant hπ_inv n
      have hfi : Integrable f π := hf_int_of_V π hπV
      have hcomp_eq : ∫ x, ∫ y, f y ∂(K ^ n : Kernel S S) x ∂π = ∫ y, f y ∂π := by
        have hcomp_i := Kernel.integral_comp (κ := Kernel.const Unit π)
          (η := (K ^ n : Kernel S S)) (a := ())
          (by change Integrable f ((K ^ n : Kernel S S) ∘ₘ π); rwa [hinv])
        have h1 : ∫ x, ∫ y, f y ∂(K ^ n : Kernel S S) x ∂π =
            ∫ z, f z ∂(((K ^ n : Kernel S S) ∘ₖ Kernel.const Unit π) ()) := by
          simpa [Kernel.const_apply] using hcomp_i.symm
        rw [h1]
        change ∫ y, f y ∂((K ^ n : Kernel S S) ∘ₘ π) = ∫ y, f y ∂π
        rw [hinv]
      dsimp only [u]
      have hfi_comp : Integrable f (((K ^ n : Kernel S S) ∘ₖ Kernel.const Unit π) ()) := by
        change Integrable f ((K ^ n : Kernel S S) ∘ₘ π); rwa [hinv]
      have hfi_int : Integrable (fun x ↦ ∫ y, f y ∂(K ^ n : Kernel S S) x) π := by
        simpa [Kernel.const_apply] using hfi_comp.integral_comp
      rw [integral_sub hfi_int (integrable_const c), hcomp_eq, integral_const]
      simp [c, measureReal_def, measure_univ]
    simp [hzero]
  exact ⟨g, hg_meas, hg_bound, hpoiss, hg_center⟩

/-- **Expected ergodic-average `O(1 / N)` bound for unbounded observables.** Under `V`-uniform
geometric convergence `|P^n f x - π(f)| ≤ C * M * (1 + V x) * ρ^n` (`ρ < 1`), the expected
empirical averages converge at rate `O(1 / N)` for every starting state `x : S`. This differs from
[meyntweedie2009], Theorem 17.0.1, by stating the nonasymptotic expected-average error bound
directly from the `V`-uniform geometric rate. -/
@[main_result, cite meyntweedie2009 "Theorem 17.0.1" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := inExpectation) (rate := "O((1 + V x) / N) for unbounded V-dominated observables")]
theorem harris_expected_ergodic_average_le {K : Kernel S S}
    {V : S → ℝ≥0} {π : Measure S} {C ρ M : ℝ≥0} (hρ : ρ < 1)
    {f : S → ℝ}
    (hrate : ∀ (x : S) (n : ℕ),
      |∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π| ≤
        (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n)
    (x : S) {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ range N, ∫ y, f y ∂(K ^ n) x) / (N : ℝ) - ∫ y, f y ∂π| ≤
      (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) / ((1 - (ρ : ℝ)) * (N : ℝ)) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have h1ρ : (0 : ℝ) < 1 - (ρ : ℝ) := by
    have : (ρ : ℝ) < 1 := by exact_mod_cast hρ
    linarith
  have heq : (∑ n ∈ range N, ∫ y, f y ∂(K ^ n) x) / (N : ℝ) - ∫ y, f y ∂π =
      (∑ n ∈ range N, (∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π)) / (N : ℝ) := by
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  rw [heq, abs_div, abs_of_pos hN']
  calc |∑ n ∈ range N, (∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π)| / (N : ℝ)
      ≤ (∑ n ∈ range N, |∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π|) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) hN'.le
    _ ≤ (∑ n ∈ range N, (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n) / (N : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ hrate x n) hN'.le
    _ = ((C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * ∑ n ∈ range N, (ρ : ℝ) ^ n) / (N : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ ((C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (1 / (1 - (ρ : ℝ)))) / (N : ℝ) := by
        gcongr
        rw [geom_sum_eq (by exact_mod_cast hρ.ne)]
        have h : ((ρ : ℝ) ^ N - 1) / ((ρ : ℝ) - 1) = (1 - (ρ : ℝ) ^ N) / (1 - (ρ : ℝ)) := by
          have h1 : (ρ : ℝ) - 1 ≠ 0 := by linarith
          have h2 : 1 - (ρ : ℝ) ≠ 0 := by linarith
          field_simp
          ring
        rw [h]
        exact (div_le_div_of_nonneg_right (by linarith [pow_nonneg ρ.coe_nonneg N]) h1ρ.le)
    _ = (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) / ((1 - (ρ : ℝ)) * (N : ℝ)) := by
        have h2 : 1 - (ρ : ℝ) ≠ 0 := h1ρ.ne'
        field_simp

/-! ### Part 2: Unbounded conditional expectation & almost-sure Harris ergodic theorem -/

/-- Unbounded `L¹` extension of `markovTrajectoryMeasure_condExp_succ`: only integrability of
`ω ↦ g (ω (n + 1))` is required (no uniform bound on `g`). -/
@[folklore, nolint taxonomy]
theorem markovTrajectoryMeasure_condExp_succ_of_integrable [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g : S → ℝ} (hg : StronglyMeasurable g) (n : ℕ)
    (hi : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) (markovTrajectoryMeasure K μ)) :
    (markovTrajectoryMeasure K μ)[fun ω ↦ g (ω (n + 1)) | Filtration.piLE n]
      =ᵐ[markovTrajectoryMeasure K μ] fun ω ↦ markovOperator K g (ω n) := by
  have hc := Kernel.condDistrib_trajMeasure (X := fun _ : ℕ ↦ S)
    (μ₀ := μ) (κ := markovHistoryKernel K) (a := n)
  have hcomp := ae_of_ae_map (Preorder.measurable_frestrictLe n).aemeasurable hc
  have hce := condExp_ae_eq_integral_condDistrib (μ := markovTrajectoryMeasure K μ)
    (Preorder.measurable_frestrictLe n) (measurable_pi_apply (n + 1)).aemeasurable hg hi
  rw [Filtration.piLE_eq_comap_frestrictLe]
  filter_upwards [hce, hcomp] with ω hω hκ
  have hκ' : condDistrib (fun x : ℕ → S ↦ x (n + 1)) (Preorder.frestrictLe n)
      (markovTrajectoryMeasure K μ) (Preorder.frestrictLe n ω) =
        markovHistoryKernel K n (Preorder.frestrictLe n ω) := hκ
  rw [hω, hκ']
  rfl

/-- Almost-sure decay `Y n / n → 0` whenever `sup_n E[(Y n)²] < ∞` (by Borel–Cantelli). -/
@[folklore, nolint taxonomy]
lemma ae_tendsto_div_nat_zero_of_sq_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsFiniteMeasure μ] {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Measurable (Y n)) (hY2 : ∀ n, MemLp (Y n) 2 μ) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ n, ∫ ω, (Y n ω) ^ 2 ∂μ ≤ M) :
    ∀ᵐ ω ∂μ, Tendsto (fun n : ℕ ↦ Y n ω / (n : ℝ)) atTop (𝓝 0) := by
  have hbc (k : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |Y n ω| < (1 / ((k : ℝ) + 1)) * (n : ℝ) := by
    let ε : ℝ := 1 / ((k : ℝ) + 1)
    have hε : 0 < ε := by positivity
    have hsum : ∑' n : ℕ, μ {ω | ε * (n : ℝ) ≤ |Y n ω|} ≠ ∞ := by
      have hterm (n : ℕ) : μ {ω | ε * (n : ℝ) ≤ |Y n ω|} ≤
          ENNReal.ofReal (if n = 0 then μ.real Set.univ else M / (ε ^ 2 * (n : ℝ) ^ 2)) := by
        by_cases hn : n = 0
        · simp only [hn, ↓reduceIte, Nat.cast_zero, mul_zero]
          calc μ {ω | 0 ≤ |Y 0 ω|} ≤ μ Set.univ := measure_mono (subset_univ _)
            _ = ENNReal.ofReal (μ.real Set.univ) := by
                rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _)]
        · simp only [hn, ↓reduceIte]
          have hpos : 0 < ε ^ 2 * (n : ℝ) ^ 2 := by
            have hn' : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
            positivity
          have hsub : {ω | ε * (n : ℝ) ≤ |Y n ω|} ⊆ {ω | ε ^ 2 * (n : ℝ) ^ 2 ≤ (Y n ω) ^ 2} :=
            fun ω hω ↦ by
              have h0 : 0 ≤ ε * (n : ℝ) := by positivity
              have hmul : (ε * (n : ℝ)) ^ 2 ≤ |Y n ω| ^ 2 := pow_le_pow_left₀ h0 hω 2
              rw [mul_pow, sq_abs] at hmul
              exact hmul
          have hmk : μ {ω | ε ^ 2 * (n : ℝ) ^ 2 ≤ (Y n ω) ^ 2} ≤
              ENNReal.ofReal ((∫ ω, (Y n ω) ^ 2 ∂μ) / (ε ^ 2 * (n : ℝ) ^ 2)) := by
            have hi := (hY2 n).integrable_sq
            have h1 := meas_ge_le_lintegral_div (μ := μ)
              (f := fun ω ↦ ENNReal.ofReal ((Y n ω) ^ 2))
              (((hY n).pow_const 2).ennreal_ofReal.aemeasurable)
              (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
            have hset : {ω | ε ^ 2 * (n : ℝ) ^ 2 ≤ (Y n ω) ^ 2} =
                {ω | ENNReal.ofReal (ε ^ 2 * (n : ℝ) ^ 2) ≤ ENNReal.ofReal ((Y n ω) ^ 2)} := by
              ext ω; exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).symm
            rw [hset]
            refine h1.trans_eq ?_
            have hfin : ∫⁻ (a : Ω), ENNReal.ofReal (Y n a ^ 2) ∂μ ≠ ∞ := by
              simpa [Real.enorm_eq_ofReal (sq_nonneg _)] using hi.hasFiniteIntegral.ne
            rw [ENNReal.ofReal_div_of_pos hpos,
              integral_eq_lintegral_of_nonneg_ae (f := fun ω ↦ Y n ω ^ 2)
                (.of_forall fun ω ↦ sq_nonneg _)
                ((hY n).pow_const 2).aestronglyMeasurable,
              ENNReal.ofReal_toReal hfin]
          exact (measure_mono hsub).trans (hmk.trans
            (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (hb n) hpos.le)))
      have hsumm : Summable (fun n : ℕ ↦
          if n = 0 then μ.real Set.univ else M / (ε ^ 2 * (n : ℝ) ^ 2)) := by
        have hp : Summable (fun n : ℕ ↦ (M / ε ^ 2) * (1 / (n : ℝ) ^ 2)) :=
          (Real.summable_one_div_nat_pow.mpr (by norm_num)).mul_left _
        refine hp.congr_cofinite ?_
        rw [Nat.cofinite_eq_atTop]
        filter_upwards [Filter.eventually_ne_atTop 0] with n hn
        simp [hn]; ring
      refine (lt_of_le_of_lt (ENNReal.tsum_le_tsum hterm) ?_).ne
      rw [← ENNReal.ofReal_tsum_of_nonneg
        (fun n ↦ by split_ifs <;> positivity) hsumm]
      exact ENNReal.ofReal_lt_top
    refine ae_iff.mpr (measure_mono_null (fun ω hω ↦ ?_) (measure_limsup_atTop_eq_zero hsum))
    simp only [Set.mem_ofPred_eq, not_eventually, not_lt] at hω
    have hω' : ∃ᶠ b : ℕ in atTop, ε * (b : ℝ) ≤ |Y b ω| := hω
    simpa [Filter.limsup_eq_iInf_iSup_of_nat, frequently_atTop] using hω'
  filter_upwards [ae_all_iff.mpr hbc] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hε : 1 / ((k : ℝ) + 1) < δ := by
    have : 1 / δ < (k : ℝ) + 1 := by linarith
    exact (div_lt_iff₀ (by positivity)).mpr (by
      have := (div_lt_iff₀ hδ).mp this; linarith)
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hω k)
  refine ⟨max N 1, fun n hn ↦ ?_⟩
  have hn_pos : (0 : ℝ) < n := by
    exact_mod_cast (lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) hn))
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn_pos]
  calc |Y n ω| / (n : ℝ)
      < ((1 / ((k : ℝ) + 1)) * (n : ℝ)) / (n : ℝ) :=
        div_lt_div_of_pos_right (hN n (le_trans (le_max_left _ _) hn)) hn_pos
    _ = 1 / ((k : ℝ) + 1) := mul_div_cancel_right₀ _ hn_pos.ne'
    _ < δ := hε

/-- **Unbounded Poisson strong law on actual Markov trajectories.** A measurable Poisson solution
`g - P g = f - c` with uniformly bounded second moments along the trajectory implies almost-sure
convergence of the empirical averages `(∑_{k<n} f(ω k)) / n → c`. This differs from
[meyntweedie2009], Theorem 17.0.1, by deducing the pathwise limit directly from a uniform
second-moment bound on the Poisson solution via a martingale-difference strong law. -/
@[main_result, cite meyntweedie2009 "Theorem 17.0.1" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "almost-sure empirical averages for unbounded observables")]
theorem markovChain_unbounded_poisson_strong_law [StandardBorelSpace S] [Nonempty S]
    (K : Kernel S S) [IsMarkovKernel K] (μ : Measure S) [IsProbabilityMeasure μ]
    {g f : S → ℝ} (hg : StronglyMeasurable g) (c : ℝ)
    (hP : ∀ x, g x - markovOperator K g x = f x - c)
    (hg2 : ∀ n, MemLp (fun ω : ℕ → S ↦ g (ω n)) 2 (markovTrajectoryMeasure K μ))
    {M₂ : ℝ} (hM₂ : 0 ≤ M₂)
    (hbound2 : ∀ n, ∫ ω, (g (ω n)) ^ 2 ∂markovTrajectoryMeasure K μ ≤ M₂) :
    ∀ᵐ ω ∂markovTrajectoryMeasure K μ,
      Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 c) := by
  let ν := markovTrajectoryMeasure K μ
  let ℱ : Filtration ℕ (inferInstance : MeasurableSpace (ℕ → S)) := Filtration.piLE
  let d := poissonDifference K g
  have hKg_sm : StronglyMeasurable (markovOperator K g) := hg.integral_kernel
  have hKg_le (n : ℕ) : MemLp (fun ω : ℕ → S ↦ markovOperator K g (ω n)) 2 ν ∧
      ∫ ω, (markovOperator K g (ω n)) ^ 2 ∂ν ≤ M₂ := by
    have hg_int : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) ν :=
      (hg2 (n + 1)).integrable one_le_two
    have hce := markovTrajectoryMeasure_condExp_succ_of_integrable K μ hg n hg_int
    have hsq_le : ∀ᵐ ω ∂ν, (markovOperator K g (ω n)) ^ 2 ≤
        ν[fun ω : ℕ → S ↦ (g (ω (n + 1))) ^ 2 | ℱ n] ω := by
      let Y : (ℕ → S) → ℝ := fun ω ↦ markovOperator K g (ω n)
      have hY_sm : StronglyMeasurable[ℱ n] Y :=
        hKg_sm.comp_measurable (Filtration.measurable_eval_piLE le_rfl)
      have htrunc (k : ℕ) : ∀ᵐ ω ∂ν,
          2 * max (-(k : ℝ)) (min (k : ℝ) (Y ω)) * Y ω -
            (max (-(k : ℝ)) (min (k : ℝ) (Y ω))) ^ 2 ≤
            ν[fun ω : ℕ → S ↦ (g (ω (n + 1))) ^ 2 | ℱ n] ω := by
        let H : (ℕ → S) → ℝ := fun ω ↦ max (-(k : ℝ)) (min (k : ℝ) (Y ω))
        have hH_sm : StronglyMeasurable[ℱ n] H :=
          (measurable_const.max (measurable_const.min hY_sm.measurable)).stronglyMeasurable
        have hH_bd (ω : ℕ → S) : |H ω| ≤ (k : ℝ) := by
          dsimp only [H]
          exact abs_le.mpr ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
        have hHg_int : Integrable (fun ω ↦ 2 * H ω * g (ω (n + 1))) ν := by
          refine (hg_int.abs.const_mul (2 * (k : ℝ))).mono'
            ((hH_sm.mono (ℱ.le n)).const_mul 2 |>.mul
              (hg.comp_measurable (measurable_pi_apply (n + 1)))).aestronglyMeasurable
            (.of_forall fun ω ↦ ?_)
          rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (hH_bd ω) (by norm_num)) (abs_nonneg _)
        have hH2_int : Integrable (fun ω ↦ (H ω) ^ 2) ν :=
          Integrable.of_bound ((hH_sm.mono (ℱ.le n)).pow 2).aestronglyMeasurable ((k : ℝ) ^ 2)
            (.of_forall fun ω ↦ by
              rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (H ω)]
              exact pow_le_pow_left₀ (abs_nonneg _) (hH_bd ω) 2)
        have hmono := condExp_mono (m := ℱ n) (μ := ν)
          (hHg_int.sub hH2_int) (hg2 (n + 1)).integrable_sq
          (.of_forall fun ω ↦ by
            change 2 * H ω * g (ω (n + 1)) - (H ω) ^ 2 ≤ (g (ω (n + 1))) ^ 2
            nlinarith [sq_nonneg (g (ω (n + 1)) - H ω)])
        have hsub := condExp_sub hHg_int hH2_int (ℱ n)
        have hpull : ν[fun ω ↦ 2 * H ω * g (ω (n + 1)) | ℱ n] =ᵐ[ν]
            fun ω ↦ 2 * H ω * ν[fun ω ↦ g (ω (n + 1)) | ℱ n] ω := by
          have := condExp_mul_of_stronglyMeasurable_left (hH_sm.const_mul 2) hHg_int hg_int
          exact this
        have hown : ν[fun ω ↦ (H ω) ^ 2 | ℱ n] = fun ω ↦ (H ω) ^ 2 :=
          condExp_of_stronglyMeasurable (ℱ.le n) (hH_sm.pow 2) hH2_int
        filter_upwards [hmono, hsub, hpull, hce] with ω hm hs hp hceω
        rw [hs, hown] at hm
        change ν[fun ω ↦ 2 * H ω * g (ω (n + 1)) | ℱ n] ω - (H ω) ^ 2 ≤ _ at hm
        rw [hp, hceω] at hm
        exact hm
      filter_upwards [ae_all_iff.mpr htrunc] with ω hω
      obtain ⟨k, hk⟩ := exists_nat_gt |Y ω|
      have hmin_eq : max (-(k : ℝ)) (min (k : ℝ) (Y ω)) = Y ω := by
        have h1 : -(k : ℝ) ≤ Y ω := by linarith [(abs_lt.mp hk).1]
        have h2 : Y ω ≤ (k : ℝ) := by linarith [(abs_lt.mp hk).2]
        rw [min_eq_right h2, max_eq_right h1]
      have h := hω k
      rw [hmin_eq] at h
      linarith
    have hmem : MemLp (fun ω : ℕ → S ↦ markovOperator K g (ω n)) 2 ν := by
      have hsm_n : AEStronglyMeasurable (fun ω : ℕ → S ↦ markovOperator K g (ω n)) ν :=
        (hKg_sm.comp_measurable (measurable_pi_apply n)).aestronglyMeasurable
      have hsq_int : Integrable (fun ω : ℕ → S ↦ (markovOperator K g (ω n)) ^ 2) ν := by
        refine (integrable_condExp (μ := ν) (m := ℱ n)
          (f := fun ω : ℕ → S ↦ (g (ω (n + 1))) ^ 2)).mono' (hsm_n.pow 2) ?_
        filter_upwards [hsq_le] with ω hω
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact hω
      exact memLp_two_iff_integrable_sq hsm_n |>.mpr hsq_int
    refine ⟨hmem, ?_⟩
    calc ∫ ω, (markovOperator K g (ω n)) ^ 2 ∂ν
        ≤ ∫ ω, ν[fun ω : ℕ → S ↦ (g (ω (n + 1))) ^ 2 | ℱ n] ω ∂ν :=
          integral_mono_ae hmem.integrable_sq integrable_condExp hsq_le
      _ = ∫ ω, (g (ω (n + 1))) ^ 2 ∂ν := integral_condExp (ℱ.le n)
      _ ≤ M₂ := hbound2 (n + 1)
  have hd_sm (n : ℕ) : StronglyMeasurable[ℱ (n + 1)] (d n) :=
    poissonDifference_stronglyMeasurable K hg n
  have hd2 (n : ℕ) : MemLp (d n) 2 ν := (hg2 (n + 1)).sub (hKg_le n).1
  have hdc (n : ℕ) : ν[d n | ℱ n] =ᵐ[ν] 0 := by
    have hi1 : Integrable (fun ω : ℕ → S ↦ g (ω (n + 1))) ν :=
      (hg2 (n + 1)).integrable one_le_two
    have hi2 : Integrable (fun ω : ℕ → S ↦ markovOperator K g (ω n)) ν :=
      (hKg_le n).1.integrable one_le_two
    have hsub := condExp_sub hi1 hi2 (ℱ n)
    have hnext := markovTrajectoryMeasure_condExp_succ_of_integrable K μ hg n hi1
    have hown : ν[fun ω : ℕ → S ↦ markovOperator K g (ω n) | ℱ n] =
        fun ω ↦ markovOperator K g (ω n) :=
      condExp_of_stronglyMeasurable (ℱ.le n)
        (hKg_sm.comp_measurable (Filtration.measurable_eval_piLE le_rfl)) hi2
    rw [hown] at hsub
    filter_upwards [hsub, hnext] with ω h1 h2
    change ν[d n | ℱ n] ω = _ at h1
    change ν[d n | ℱ n] ω = 0
    rw [h1]
    change ν[fun ω ↦ g (ω (n + 1)) | ℱ n] ω - markovOperator K g (ω n) = 0
    rw [h2, sub_self]
  have hd_var (n : ℕ) : ∫ ω, (d n ω) ^ 2 ∂ν ≤ 4 * M₂ := by
    have hpt (ω : ℕ → S) :
        (d n ω) ^ 2 ≤ 2 * (g (ω (n + 1))) ^ 2 + 2 * (markovOperator K g (ω n)) ^ 2 := by
      dsimp only [d, poissonDifference]
      nlinarith [sq_nonneg (g (ω (n + 1)) + markovOperator K g (ω n))]
    have hi1 : Integrable (fun ω : ℕ → S ↦ 2 * (g (ω (n + 1))) ^ 2) ν :=
      (hg2 (n + 1)).integrable_sq.const_mul 2
    have hi2 : Integrable (fun ω : ℕ → S ↦ 2 * (markovOperator K g (ω n)) ^ 2) ν :=
      (hKg_le n).1.integrable_sq.const_mul 2
    have hi12 : Integrable
        (fun ω : ℕ → S ↦ 2 * (g (ω (n + 1))) ^ 2 + 2 * (markovOperator K g (ω n)) ^ 2) ν :=
      hi1.add hi2
    calc ∫ ω, (d n ω) ^ 2 ∂ν
        ≤ ∫ ω, (2 * (g (ω (n + 1))) ^ 2 + 2 * (markovOperator K g (ω n)) ^ 2) ∂ν :=
          integral_mono (hd2 n).integrable_sq hi12 hpt
      _ = 2 * ∫ ω, (g (ω (n + 1))) ^ 2 ∂ν + 2 * ∫ ω, (markovOperator K g (ω n)) ^ 2 ∂ν := by
          rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
      _ ≤ 2 * M₂ + 2 * M₂ := add_le_add (mul_le_mul_of_nonneg_left (hbound2 (n + 1)) (by norm_num))
          (mul_le_mul_of_nonneg_left (hKg_le n).2 (by norm_num))
      _ = 4 * M₂ := by ring
  have hSL := martingale_difference_strong_law_of_variance_bound hd_sm hd2 hdc (4 * M₂) hd_var
  have hEnd := ae_tendsto_div_nat_zero_of_sq_integral_le (μ := ν)
    (Y := fun n ω ↦ g (ω n)) (fun n ↦ hg.measurable.comp (measurable_pi_apply n))
    hg2 hM₂ hbound2
  filter_upwards [hSL, hEnd] with ω hω hgn
  have htel (n : ℕ) : (∑ k ∈ range n, (f (ω k) - c)) =
      g (ω 0) - g (ω n) + ∑ k ∈ range n, d k ω :=
    poissonDifference_telescope K g f c hP ω n
  have h0 : Tendsto (fun n : ℕ ↦ g (ω 0) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hlim : Tendsto (fun n : ℕ ↦
      g (ω 0) / (n : ℝ) - g (ω n) / (n : ℝ) + (∑ k ∈ range n, d k ω) / (n : ℝ) + c)
      atTop (𝓝 c) := by
    simpa using ((h0.sub hgn).add hω).add_const c
  refine hlim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have he := htel n
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at he
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  linarith

/-- **Uniqueness up to additive constants for `V`-weighted Poisson solutions.** Under `V`-uniform
convergence `|P^n h x - ∫ h dπ| → 0`, any two measurable `V`-bounded solutions of
`h - P h = f - c` differ by a constant. -/
@[folklore, nolint taxonomy]
theorem harris_unbounded_poisson_unique {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d : ℝ≥0}
    (hD : ∀ x, ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤ γ * (V x : ℝ≥0∞) + K_d)
    {π : Measure S}
    {h₁ h₂ : S → ℝ} (hh₁ : Measurable h₁) (hh₂ : Measurable h₂)
    {B : ℝ≥0} (hb₁ : ∀ x, |h₁ x| ≤ (B : ℝ) * (1 + (V x : ℝ)))
    (hb₂ : ∀ x, |h₂ x| ≤ (B : ℝ) * (1 + (V x : ℝ)))
    {f : S → ℝ} {c : ℝ}
    (hP₁ : ∀ x, h₁ x - markovOperator K h₁ x = f x - c)
    (hP₂ : ∀ x, h₂ x - markovOperator K h₂ x = f x - c)
    (hconv : ∀ x, Tendsto (fun n ↦ ∫ y, (h₁ y - h₂ y) ∂(K ^ n) x)
      atTop (𝓝 (∫ y, (h₁ y - h₂ y) ∂π))) :
    ∀ x, h₁ x - h₂ x = ∫ y, (h₁ y - h₂ y) ∂π := by
  let h := h₁ - h₂
  have hh_meas : Measurable h := hh₁.sub hh₂
  have h1V_int (μ : Measure S) [IsProbabilityMeasure μ] (hμ : ∫⁻ y, (V y : ℝ≥0∞) ∂μ ≠ ∞) :
      Integrable (fun y ↦ (1 : ℝ) + (V y : ℝ)) μ :=
    (integrable_const (1 : ℝ)).add
      (integrable_toReal_of_lintegral_ne_top hV.coe_nnreal_ennreal.aemeasurable hμ)
  have hVKn_fin (x : S) (n : ℕ) : ∫⁻ y, (V y : ℝ≥0∞) ∂(K ^ n) x ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
      ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (Kernel.pow_lintegral_drift hV hD n x)
  have hharm (x : S) : ∫ y, h y ∂K x = h x := by
    have hVK : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (hD x)
    have hi1 : Integrable h₁ (K x) :=
      ((h1V_int (K x) hVK).const_mul B).mono' hh₁.aestronglyMeasurable
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hb₁ y)
    have hi2 : Integrable h₂ (K x) :=
      ((h1V_int (K x) hVK).const_mul B).mono' hh₂.aestronglyMeasurable
        (.of_forall fun y ↦ by simpa [Real.norm_eq_abs] using hb₂ y)
    have heq := integral_sub hi1 hi2
    have h1 := hP₁ x; have h2 := hP₂ x
    dsimp only [markovOperator] at h1 h2
    have hh_eq : h x = h₁ x - h₂ x := rfl
    have hih_eq : ∫ y, h y ∂K x = ∫ y, (h₁ y - h₂ y) ∂K x := rfl
    linarith
  have hiter (n : ℕ) (x : S) : ∫ y, h y ∂(K ^ n) x = h x := by
    induction n generalizing x with
    | zero =>
      rw [pow_zero]; exact integral_dirac' h x hh_meas.stronglyMeasurable
    | succ n ih =>
      have hcomp : (K ^ (n + 1)) x = (K ^ n) ∘ₘ K x := by
        rw [pow_succ, Kernel.mul_eq_comp, Kernel.comp_apply]
      have hih_int : Integrable h ((K ^ (n + 1)) x) :=
        ((h1V_int _ (hVKn_fin x (n + 1))).const_mul (2 * (B : ℝ))).mono'
          hh_meas.aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_eq_abs]
            exact (abs_sub (h₁ y) (h₂ y)).trans (by linarith [hb₁ y, hb₂ y]))
      rw [hcomp]
      have hc := Kernel.integral_comp (κ := Kernel.const Unit (K x)) (η := (K ^ n : Kernel S S))
        (a := ()) (by change Integrable h ((K ^ n : Kernel S S) ∘ₘ K x); rwa [← hcomp])
      change ∫ y, h y ∂(((K ^ n : Kernel S S) ∘ₖ Kernel.const Unit (K x)) ()) = h x
      rw [hc]
      simp_rw [Kernel.const_apply, ih]
      exact hharm x
  intro x
  have hc := hconv x
  simp_rw [show ∀ n, ∫ y, (h₁ y - h₂ y) ∂(K ^ n) x = h₁ x - h₂ x from fun n ↦ hiter n x] at hc
  exact tendsto_nhds_unique tendsto_const_nhds hc

/-- **Harris almost-sure ergodic theorem for unbounded observables.** On a standard-Borel space,
if `K` satisfies a `V²`-drift inequality `∫⁻ (V y)² d(K x) ≤ γ (V x)² + K_d` (`γ < 1`) and
minorization `α • ν ≤ K x` on `{x | V x ≤ R}` with `2 √K_d < (1 - √γ) R` and `0 < α ≤ 1`,
then `K` admits a unique finite-`V`-moment invariant probability `π`, and for EVERY measurable
(possibly unbounded) observable `f : S → ℝ` with `|f x| ≤ M * (1 + V x)` and EVERY initial law
`μ` with `∫⁻ (V x)² dμ < ∞`, the sampled empirical averages converge almost surely to `∫ f dπ`.
This differs from [meyntweedie2009], Theorem 17.0.1, by combining a `V²`-drift criterion with
Hairer–Mattingly sublevel minorization on a standard-Borel space without `ψ`-irreducibility. -/
@[main_result, cite meyntweedie2009 "Theorem 17.0.1" (relation := adapted),
  convergence (problem := markovChain) (algorithm := markovTransition)
    (mode := almostSure) (rate := "almost-sure Harris ergodic theorem for unbounded observables")]
theorem harris_sampled_unbounded_ergodic_strong_law [StandardBorelSpace S] [Nonempty S]
    {K : Kernel S S} [IsMarkovKernel K]
    {V : S → ℝ≥0} (hV : Measurable V) {γ K_d R α : ℝ≥0}
    (hγ : γ < 1) (hα : 0 < α) (hα1 : α ≤ 1)
    (hR : 2 * NNReal.sqrt K_d < (1 - NNReal.sqrt γ) * R)
    {ν : Measure S} [IsProbabilityMeasure ν]
    (hmin : ∀ x, V x ≤ R → (α : ℝ≥0∞) • ν ≤ K x)
    (hD2 : ∀ x, ∫⁻ y, ((V y) ^ 2 : ℝ≥0∞) ∂K x ≤ (γ : ℝ≥0∞) * ((V x) ^ 2 : ℝ≥0∞) + K_d) :
    ∃ π : Measure S, IsProbabilityMeasure π ∧ K.Invariant π ∧
      ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ ∧
      ∀ (f : S → ℝ) (M : ℝ≥0), Measurable f → (∀ x, |f x| ≤ (M : ℝ) * (1 + (V x : ℝ))) →
      ∀ (μ : Measure S), IsProbabilityMeasure μ → ∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ ≠ ∞ →
        ∀ᵐ ω ∂markovTrajectoryMeasure K μ,
          Tendsto (fun n ↦ (∑ k ∈ range n, f (ω k)) / (n : ℝ)) atTop (𝓝 (∫ y, f y ∂π)) := by
  -- Deduce `V`-drift from `V²`-drift via Cauchy–Schwarz: `P V ≤ √γ * V + √K_d`.
  have hsqrt_γ : NNReal.sqrt γ < 1 := by
    rw [← NNReal.sqrt_one]; exact NNReal.sqrt_lt_sqrt.mpr hγ
  have hD1 (x : S) : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≤
      (NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0) := by
    have hV2_fin : ∫⁻ y, ((V y) ^ 2 : ℝ≥0∞) ∂K x ≠ ∞ :=
      ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        (ENNReal.pow_ne_top ENNReal.coe_ne_top), ENNReal.coe_ne_top⟩) (hD2 x)
    have hsq : (∫⁻ y, (V y : ℝ≥0∞) ∂K x) ^ 2 ≤ ∫⁻ y, ((V y) ^ 2 : ℝ≥0∞) ∂K x := by
      have hV2_int : Integrable (fun y ↦ (V y : ℝ) ^ 2) (K x) := by
        refine (integrable_toReal_of_lintegral_ne_top
          (f := fun y ↦ ENNReal.ofReal ((V y : ℝ) ^ 2)) ?_ ?_).congr
          (.of_forall fun y ↦ ENNReal.toReal_ofReal (sq_nonneg _))
        · exact ((NNReal.continuous_coe.measurable.comp hV).pow_const 2).aemeasurable.ennreal_ofReal
        · simpa [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal] using hV2_fin
      have hV_int : Integrable (fun y ↦ (V y : ℝ)) (K x) :=
        ((integrable_const (1 : ℝ)).add hV2_int).mono'
          (NNReal.continuous_coe.measurable.comp hV).aestronglyMeasurable
          (.of_forall fun y ↦ by
            rw [Real.norm_of_nonneg (V y).coe_nonneg]
            change (V y : ℝ) ≤ 1 + (V y : ℝ) ^ 2
            nlinarith [sq_nonneg ((V y : ℝ) - 1)])
      have hcs : (∫ y, (V y : ℝ) ∂K x) ^ 2 ≤ ∫ y, (V y : ℝ) ^ 2 ∂K x := by
        set m := ∫ y, (V y : ℝ) ∂K x
        have hnn : 0 ≤ ∫ y, ((V y : ℝ) - m) ^ 2 ∂K x := integral_nonneg fun _ ↦ sq_nonneg _
        have hexp : (fun y ↦ ((V y : ℝ) - m) ^ 2) =
            fun y ↦ (V y : ℝ) ^ 2 - 2 * m * (V y : ℝ) + m ^ 2 := by funext y; ring
        have hsub_i : Integrable (fun y ↦ (V y : ℝ) ^ 2 - 2 * m * (V y : ℝ)) (K x) :=
          hV2_int.sub (hV_int.const_mul (2 * m))
        rw [hexp, integral_add hsub_i (integrable_const (m ^ 2)),
          integral_sub hV2_int (hV_int.const_mul (2 * m)),
          integral_const_mul, integral_const] at hnn
        simp only [smul_eq_mul, measureReal_def, measure_univ, ENNReal.toReal_one, one_mul] at hnn
        nlinarith
      have h1 : ∫⁻ y, (V y : ℝ≥0∞) ∂K x = ENNReal.ofReal (∫ y, (V y : ℝ) ∂K x) := by
        rw [integral_eq_lintegral_of_nonneg_ae (.of_forall fun y ↦ (V y).coe_nonneg)
          (NNReal.continuous_coe.measurable.comp hV).aestronglyMeasurable,
          ENNReal.ofReal_toReal (by
            simpa [ENNReal.ofReal_coe_nnreal] using hV_int.hasFiniteIntegral.ne)]
        simp [ENNReal.ofReal_coe_nnreal]
      have h2 : ∫⁻ y, ((V y) ^ 2 : ℝ≥0∞) ∂K x = ENNReal.ofReal (∫ y, (V y : ℝ) ^ 2 ∂K x) := by
        rw [integral_eq_lintegral_of_nonneg_ae (f := fun y ↦ (V y : ℝ) ^ 2)
          (.of_forall fun y ↦ sq_nonneg _)
          ((NNReal.continuous_coe.measurable.comp hV).pow_const 2).aestronglyMeasurable,
          ENNReal.ofReal_toReal (by
            simpa [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal] using
              hV2_int.hasFiniteIntegral.ne)]
        simp [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal]
      rw [h1, h2, ← ENNReal.ofReal_pow (integral_nonneg fun y ↦ (V y).coe_nonneg)]
      exact ENNReal.ofReal_le_ofReal hcs
    have hrhs : (γ : ℝ≥0∞) * ((V x) ^ 2 : ℝ≥0∞) + K_d ≤
        ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) ^ 2 := by
      have h1 : (NNReal.sqrt γ : ℝ≥0∞) ^ 2 = (γ : ℝ≥0∞) := by
        rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
      have h2 : (NNReal.sqrt K_d : ℝ≥0∞) ^ 2 = (K_d : ℝ≥0∞) := by
        rw [← ENNReal.coe_pow, NNReal.sq_sqrt]
      calc (γ : ℝ≥0∞) * ((V x) ^ 2 : ℝ≥0∞) + K_d
          = ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞)) ^ 2 + ((NNReal.sqrt K_d : ℝ≥0) : ℝ≥0∞) ^ 2 := by
            rw [mul_pow, h1, h2]
        _ ≤ ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) ^ 2 := by
            rw [add_sq, add_assoc]
            exact add_le_add_right le_add_self _
    have hpow2 : (∫⁻ y, (V y : ℝ≥0∞) ∂K x) ^ 2 ≤
        ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) ^ 2 := hsq.trans
      ((hD2 x).trans hrhs)
    by_contra hlt; push Not at hlt
    have hrhs_ne : ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) ≠ ∞ :=
      ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ENNReal.coe_ne_top,
        ENNReal.coe_ne_top⟩
    have hlhs_ne : ∫⁻ y, (V y : ℝ≥0∞) ∂K x ≠ ∞ := by
      have hsq_ne : (∫⁻ y, (V y : ℝ≥0∞) ∂K x) ^ 2 ≠ ∞ :=
        ne_top_of_le_ne_top (ENNReal.pow_ne_top hrhs_ne) hpow2
      intro htop; rw [htop, ENNReal.top_pow (by norm_num)] at hsq_ne; exact hsq_ne rfl
    have hstrict : ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) ^ 2 <
        (∫⁻ y, (V y : ℝ≥0∞) ∂K x) ^ 2 := by
      have ha : (∫⁻ y, (V y : ℝ≥0∞) ∂K x) = ((∫⁻ y, (V y : ℝ≥0∞) ∂K x).toNNReal : ℝ≥0∞) :=
        (ENNReal.coe_toNNReal hlhs_ne).symm
      have hb : ((NNReal.sqrt γ : ℝ≥0) * (V x : ℝ≥0∞) + (NNReal.sqrt K_d : ℝ≥0)) =
          ((NNReal.sqrt γ * V x + NNReal.sqrt K_d : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
      rw [ha, hb] at hlt ⊢
      rw [← ENNReal.coe_pow, ← ENNReal.coe_pow]
      exact ENNReal.coe_lt_coe.mpr
        (pow_lt_pow_left₀ (ENNReal.coe_lt_coe.mp hlt) zero_le (by norm_num))
    exact (not_lt.mpr hpow2) hstrict
  -- Apply Hairer–Mattingly to `V` to obtain `π` and `V`-uniform geometric ergodicity.
  obtain ⟨π, hπ_prob, hπ_inv, hπ_V, _, hrate_V, _, _⟩ :=
    harris_geometric_ergodicity hV hsqrt_γ hα hα1 hR hmin hD1
  let _ := hπ_prob
  have hπV_fin : ∫⁻ x, (V x : ℝ≥0∞) ∂π ≠ ∞ := ne_top_of_le_ne_top ENNReal.coe_ne_top hπ_V
  let β := hmBeta α (NNReal.sqrt K_d)
  let ρ := hmRate (NNReal.sqrt γ) (NNReal.sqrt K_d) R α
  let C : ℝ≥0 := (max 1 β) / (min 1 β) * (2 + β * (NNReal.sqrt K_d / (1 - NNReal.sqrt γ)))
  have hρ_lt : ρ < 1 := hmRate_lt_one hsqrt_γ hα hR
  refine ⟨π, hπ_prob, hπ_inv, hπV_fin, fun f M hf hM μ hμ hμV2 ↦ ?_⟩
  let _ := hμ
  have hrate_f (x : S) (n : ℕ) :
      |∫ y, f y ∂(K ^ n) x - ∫ y, f y ∂π| ≤
        (C : ℝ) * (M : ℝ) * (1 + (V x : ℝ)) * (ρ : ℝ) ^ n :=
    observable_error_le_of_weightedTV hV hπV_fin
      (ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top
        ENNReal.coe_ne_top, ENNReal.coe_ne_top⟩) (Kernel.pow_lintegral_drift hV hD1 n x))
      (hrate_V x n) hf hM
  obtain ⟨g, hg_meas, hg_bound, hg_poiss, _⟩ :=
    harris_unbounded_poisson_solution hV hD1 hπ_inv hπV_fin hρ_lt hf hM hrate_f
  let B : ℝ≥0 := C * M / (1 - ρ)
  -- Uniform `V²`-moment bound along the actual Markov trajectory.
  let M_V2 : ℝ≥0 := (∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ).toNNReal + K_d / (1 - γ)
  have hM_V2_eq : (∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ) ≤ (M_V2 : ℝ≥0∞) := by
    have heq : (∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ) = ((∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ).toNNReal : ℝ≥0∞) :=
      (ENNReal.coe_toNNReal hμV2).symm
    rw [heq]; exact_mod_cast le_self_add
  have htraj_V2 (n : ℕ) :
      ∫⁻ ω, ((V (ω n)) ^ 2 : ℝ≥0∞) ∂markovTrajectoryMeasure K μ ≤ (M_V2 : ℝ≥0∞) := by
    have hm : Measurable (fun x : S ↦ (V x) ^ 2) := hV.pow_const 2
    have hmap := markovTrajectoryMeasure_marginal_iterate K μ.toProbabilityMeasure n
    have hchange : ∫⁻ ω, ((V (ω n)) ^ 2 : ℝ≥0∞) ∂markovTrajectoryMeasure K μ =
        ∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂((K ^ n : Kernel S S) ∘ₘ μ) := by
      have h1 := lintegral_map (μ := markovTrajectoryMeasure K μ)
        (f := fun x : S ↦ ((V x : ℝ≥0∞) ^ 2)) (hV.coe_nnreal_ennreal.pow_const 2)
        (measurable_pi_apply n)
      have hpush (k : ℕ) : (((Kernel.probabilityPush K)^[k] μ.toProbabilityMeasure) : Measure S) =
          (K ^ k : Kernel S S) ∘ₘ μ := by
        induction k with
        | zero =>
          simp only [Function.iterate_zero, id_eq, pow_zero]
          change μ = (1 : Kernel S S) ∘ₘ μ
          exact Measure.id_comp.symm
        | succ k ih =>
          rw [Function.iterate_succ_apply', pow_succ', Kernel.mul_eq_comp, ← Measure.comp_assoc,
            ← ih]
          rfl
      have heq_m : (markovTrajectoryMeasure K μ).map (fun ω ↦ ω n) =
          (K ^ n : Kernel S S) ∘ₘ μ := by
        have := hmap
        change (markovTrajectoryMeasure K μ).map (fun ω ↦ ω n) = _ at this
        rw [this, hpush n]
      rw [← heq_m]
      exact h1.symm
    rw [hchange]
    have hV2_coe : (fun x : S ↦ (V x : ℝ≥0∞) ^ 2) = fun x ↦ ((V x ^ 2 : ℝ≥0) : ℝ≥0∞) := by
      funext x; rw [ENNReal.coe_pow]
    rw [hV2_coe, Measure.lintegral_bind (K ^ n).aemeasurable hm.coe_nnreal_ennreal.aemeasurable]
    have hstep_n := Kernel.pow_lintegral_drift (V := fun x ↦ (V x) ^ 2) hm
      (fun x ↦ by simpa [ENNReal.coe_pow] using hD2 x) n
    refine (lintegral_mono hstep_n).trans ?_
    rw [lintegral_add_right _ measurable_const, lintegral_const_mul _ hm.coe_nnreal_ennreal,
      MeasureTheory.lintegral_const, measure_univ, mul_one, ← hV2_coe]
    have hγn : (γ ^ n : ℝ≥0) ≤ 1 := pow_le_one₀ zero_le hγ.le
    have hgeom : (∑ j ∈ range n, γ ^ j * K_d : ℝ≥0) ≤ K_d / (1 - γ) := by
      apply NNReal.coe_le_coe.mp; push_cast
      rw [← Finset.sum_mul, geom_sum_eq (by exact_mod_cast hγ.ne),
        NNReal.coe_sub hγ.le, NNReal.coe_one]
      have hpos : (0 : ℝ) < 1 - γ := by
        have : (γ : ℝ) < 1 := by exact_mod_cast hγ
        linarith
      calc ((γ : ℝ) ^ n - 1) / ((γ : ℝ) - 1) * K_d
          = (1 - (γ : ℝ) ^ n) / (1 - γ) * K_d := by
              have h1 : (γ : ℝ) - 1 ≠ 0 := by linarith
              have h2 : 1 - (γ : ℝ) ≠ 0 := by linarith
              field_simp; ring
        _ ≤ 1 / (1 - γ) * K_d := mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right (by linarith [pow_nonneg γ.coe_nonneg n]) hpos.le)
            K_d.coe_nonneg
        _ = (K_d : ℝ) / (1 - γ) := by ring
    calc ((γ ^ n : ℝ≥0) : ℝ≥0∞) * ∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ +
            ((∑ j ∈ range n, γ ^ j * K_d : ℝ≥0) : ℝ≥0∞)
        ≤ 1 * ((∫⁻ x, ((V x) ^ 2 : ℝ≥0∞) ∂μ).toNNReal : ℝ≥0∞) +
            ((K_d / (1 - γ) : ℝ≥0) : ℝ≥0∞) := by
          refine add_le_add ?_ (by exact_mod_cast hgeom)
          rw [ENNReal.coe_toNNReal hμV2]
          exact mul_le_mul_left (by exact_mod_cast hγn : ((γ ^ n : ℝ≥0) : ℝ≥0∞) ≤ 1) _
      _ = (M_V2 : ℝ≥0∞) := by rw [one_mul]; push_cast [M_V2]; rfl
  -- Bound `∫ (g (ω n))²` uniformly using `(1 + V)² ≤ 2 (1 + V²)`.
  have hg2_mem (n : ℕ) : MemLp (fun ω : ℕ → S ↦ g (ω n)) 2 (markovTrajectoryMeasure K μ) := by
    have hsm_gn : AEStronglyMeasurable (fun ω : ℕ → S ↦ g (ω n))
        (markovTrajectoryMeasure K μ) :=
      (hg_meas.comp (measurable_pi_apply n)).aestronglyMeasurable
    refine memLp_two_iff_integrable_sq hsm_gn |>.mpr ?_
    have hV2_int : Integrable (fun ω : ℕ → S ↦ (V (ω n) : ℝ) ^ 2)
        (markovTrajectoryMeasure K μ) := by
      refine (integrable_toReal_of_lintegral_ne_top
        (f := fun ω : ℕ → S ↦ ENNReal.ofReal ((V (ω n) : ℝ) ^ 2)) ?_ ?_).congr
        (.of_forall fun ω ↦ ENNReal.toReal_ofReal (sq_nonneg _))
      · exact ((NNReal.continuous_coe.measurable.comp (hV.comp (measurable_pi_apply n))).pow_const 2
          ).aemeasurable.ennreal_ofReal
      · refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M_V2)) ?_
        simpa [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal] using htraj_V2 n
    have hdom_int : Integrable (fun ω : ℕ → S ↦ 2 * (B : ℝ) ^ 2 * (1 + (V (ω n) : ℝ) ^ 2))
        (markovTrajectoryMeasure K μ) :=
      ((integrable_const (1 : ℝ)).add hV2_int).const_mul (2 * (B : ℝ) ^ 2)
    refine hdom_int.mono' (hsm_gn.pow 2) (.of_forall fun ω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := hg_bound (ω n)
        have hsq : (g (ω n)) ^ 2 ≤ ((B : ℝ) * (1 + (V (ω n) : ℝ))) ^ 2 := by
          nlinarith [sq_abs (g (ω n)), abs_nonneg (g (ω n)), B.coe_nonneg, (V (ω n)).coe_nonneg]
        nlinarith [sq_nonneg ((V (ω n) : ℝ) - 1), B.coe_nonneg])
  have hg2_bd (n : ℕ) :
      ∫ ω, (g (ω n)) ^ 2 ∂markovTrajectoryMeasure K μ ≤ 2 * (B : ℝ) ^ 2 * (1 + (M_V2 : ℝ)) := by
    have hV2_int : Integrable (fun ω : ℕ → S ↦ (V (ω n) : ℝ) ^ 2)
        (markovTrajectoryMeasure K μ) := by
      refine (integrable_toReal_of_lintegral_ne_top
        (f := fun ω : ℕ → S ↦ ENNReal.ofReal ((V (ω n) : ℝ) ^ 2)) ?_ ?_).congr
        (.of_forall fun ω ↦ ENNReal.toReal_ofReal (sq_nonneg _))
      · exact ((NNReal.continuous_coe.measurable.comp (hV.comp (measurable_pi_apply n))).pow_const 2
          ).aemeasurable.ennreal_ofReal
      · refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := M_V2)) ?_
        simpa [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal] using htraj_V2 n
    have hdom_int : Integrable (fun ω : ℕ → S ↦ 2 * (B : ℝ) ^ 2 * (1 + (V (ω n) : ℝ) ^ 2))
        (markovTrajectoryMeasure K μ) :=
      ((integrable_const (1 : ℝ)).add hV2_int).const_mul (2 * (B : ℝ) ^ 2)
    calc ∫ ω, (g (ω n)) ^ 2 ∂markovTrajectoryMeasure K μ
        ≤ ∫ ω, 2 * (B : ℝ) ^ 2 * (1 + (V (ω n) : ℝ) ^ 2) ∂markovTrajectoryMeasure K μ :=
          integral_mono (hg2_mem n).integrable_sq hdom_int fun ω ↦ by
              have hb := hg_bound (ω n)
              have hsq : (g (ω n)) ^ 2 ≤ ((B : ℝ) * (1 + (V (ω n) : ℝ))) ^ 2 := by
                nlinarith [sq_abs (g (ω n)), abs_nonneg (g (ω n)), B.coe_nonneg,
                  (V (ω n)).coe_nonneg]
              nlinarith [sq_nonneg ((V (ω n) : ℝ) - 1), B.coe_nonneg]
      _ = 2 * (B : ℝ) ^ 2 * (1 + ∫ ω, (V (ω n) : ℝ) ^ 2 ∂markovTrajectoryMeasure K μ) := by
          rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hV2_int, integral_const]
          simp [measureReal_def, measure_univ]
      _ ≤ 2 * (B : ℝ) ^ 2 * (1 + (M_V2 : ℝ)) := by
          gcongr
          have h := ENNReal.toReal_mono ENNReal.coe_ne_top (htraj_V2 n)
          rw [integral_eq_lintegral_of_nonneg_ae (f := fun ω : ℕ → S ↦ (V (ω n) : ℝ) ^ 2)
            (.of_forall fun ω ↦ sq_nonneg _)
            ((NNReal.continuous_coe.measurable.comp (hV.comp (measurable_pi_apply n))).pow_const 2
              ).aestronglyMeasurable]
          simpa [ENNReal.ofReal_pow (V _).coe_nonneg, ENNReal.ofReal_coe_nnreal] using h
  exact markovChain_unbounded_poisson_strong_law K μ hg_meas.stronglyMeasurable (∫ y, f y ∂π)
    hg_poiss hg2_mem (by positivity) hg2_bd

end OptimizationDynamics.MarkovChain
