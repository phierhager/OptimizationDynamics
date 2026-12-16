/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteKernel
public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-! # Original finite stochastic matrices and native kernel powers

The existing finite probability rows are exactly native row-stochastic matrices.
Native matrix multiplication and native kernel Chapman–Kolmogorov identify every
original matrix power with the actual kernel power, including singleton masses.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Function
open scoped ENNReal

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S] [DecidableEq S]

/-- Original finite stochastic rows are precisely native row-stochastic matrices. -/
theorem matrix_rows_stochastic_iff {K : Matrix S S ℝ} :
    K ∈ Matrix.rowStochastic ℝ S ↔ ∀ s, K s ∈ simplex S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  exact ⟨fun h s ↦ ⟨h.1 s, h.2 s⟩, fun h ↦ ⟨fun s t ↦ (h s).1 t, fun s ↦ (h s).2⟩⟩

/-- Every original stochastic matrix power again has probability rows. -/
theorem matrix_power_rows_stochastic {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (n : ℕ) :
    ∀ s, (K ^ n) s ∈ simplex S :=
  matrix_rows_stochastic_iff.mp
    ((Matrix.rowStochastic ℝ S).pow_mem (matrix_rows_stochastic_iff.mpr hK) n)

omit [DecidableEq S] in
/-- Finite probability composition agrees with native row-vector multiplication. -/
theorem mix_matrix_mul (p : S → ℝ) (K L : Matrix S S ℝ) :
    mix p (K * L) = mix (mix p K) L := by
  change Matrix.vecMul p (K * L) = Matrix.vecMul (Matrix.vecMul p K) L
  exact (Matrix.vecMul_vecMul p K L).symm

/-- Iterating the original probability update is multiplication by the native matrix power. -/
theorem iterate_mix_matrix_power (K : Matrix S S ℝ) (p : S → ℝ) (n : ℕ) :
    (fun q ↦ mix q K)^[n] p = mix p (K ^ n) := by
  induction n with
  | zero =>
    change p = Matrix.vecMul p (1 : Matrix S S ℝ)
    exact (Matrix.vecMul_one p).symm
  | succ n ih => rw [iterate_succ_apply', ih, pow_succ, mix_matrix_mul]

variable [MeasurableSpace S] [MeasurableSingletonClass S]

omit [DecidableEq S] in
/-- The existing finite-kernel Markov instance also resolves for native matrices
without unfolding `Matrix` during typeclass search. -/
instance matrix_toKernel_isMarkovKernel {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) :
    IsMarkovKernel (toKernel hK) :=
  inferInstanceAs (IsMarkovKernel (toKernel (K := fun s t ↦ K s t) hK))

omit [DecidableEq S] in
/-- The original finite row entry is the actual native kernel's singleton mass. -/
theorem toKernel_singleton {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (s t : S) :
    toKernel hK s {t} = ENNReal.ofReal (K s t) := by
  change (toPMF (hK s)).toMeasure {t} = _
  simpa only [toPMF_apply] using
    (toPMF (hK s)).toMeasure_apply_singleton t (measurableSet_singleton t)

/-- Native Chapman–Kolmogorov gives the actual singleton transition mass at every horizon. -/
theorem kernel_power_singleton {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S)
    (n : ℕ) (s t : S) :
    ((toKernel hK) ^ n) s {t} = ENNReal.ofReal ((K ^ n) s t) := by
  induction n generalizing s t with
  | zero =>
    change Measure.dirac s {t} = ENNReal.ofReal ((1 : Matrix S S ℝ) s t)
    by_cases hst : s = t <;> simp [Matrix.one_apply, hst]
  | succ n ih =>
    rw [Kernel.pow_succ_apply_eq_lintegral _ _ _ (measurableSet_singleton t), lintegral_fintype]
    simp only [toKernel_singleton, ih, pow_succ, Matrix.mul_apply]
    rw [ENNReal.ofReal_sum_of_nonneg (fun u _ ↦ mul_nonneg
      ((matrix_power_rows_stochastic hK n s).1 u) ((hK u).1 t))]
    apply sum_congr rfl
    intro u _
    rw [← ENNReal.ofReal_mul ((hK u).1 t)]
    congr 1
    ring

/-- Original stochastic matrix powers define exactly the native kernel powers. -/
theorem toKernel_matrix_power {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) (n : ℕ) :
    toKernel (matrix_power_rows_stochastic hK n) = (toKernel hK) ^ n := by
  ext1 s
  apply Measure.ext_of_singleton
  intro t
  rw [toKernel_singleton, kernel_power_singleton]

end OptimizationDynamics.FiniteProbability
