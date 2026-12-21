/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.Probability.Kernel.Irreducible
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.FiniteKernel
import OptimizationDynamics.Probability.FiniteKernelMatrix

/-! # Native graph and kernel irreducibility of original finite chains

The native matrix power/path criterion and the actual kernel power singleton
masses connect the two existing irreducibility notions. Stochasticity supplies
positive return paths, even though the native kernel definition permits time zero.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Original graph-irreducible stochastic rows give native kernel irreducibility
with respect to every measure on the finite state space. -/
theorem kernel_irreducible_of_matrix_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Matrix.IsIrreducible K) (φ : Measure S) :
    Kernel.IsIrreducible φ (toKernel hK) where
  irreducible A _hA hφ s := by
    classical
    obtain ⟨t, ht⟩ := nonempty_of_measure_ne_zero hφ.ne'
    obtain ⟨n, _hn, hpos⟩ :=
      (Matrix.isIrreducible_iff_exists_pow_pos hI.nonneg).mp hI s t
    refine ⟨n, (show 0 < ((toKernel hK) ^ n) s {t} from ?_).trans_le
      (measure_mono (Set.singleton_subset_iff.mpr ht))⟩
    rw [kernel_power_singleton]
    exact ENNReal.ofReal_pos.mpr hpos

/-- Native counting-measure kernel irreducibility gives graph irreducibility of
the original stochastic matrix, including positive return paths at every state. -/
theorem matrix_irreducible_of_kernel_irreducible {K : Matrix S S ℝ}
    (hK : ∀ s, K s ∈ simplex S) (hI : Kernel.IsIrreducible Measure.count (toKernel hK)) :
    Matrix.IsIrreducible K := by
  classical
  let := hI
  have hreach (s t : S) : ∃ n : ℕ, 0 < (K ^ n) s t := by
    obtain ⟨n, hn⟩ := Kernel.IsIrreducible.irreducible (φ := Measure.count) (κ := toKernel hK)
      (measurableSet_singleton t) (by simp) s
    rw [kernel_power_singleton] at hn
    exact ⟨n, ENNReal.ofReal_pos.mp hn⟩
  apply (Matrix.isIrreducible_iff_exists_pow_pos (fun s t ↦ (hK s).1 t)).2
  intro s t
  by_cases hst : s = t
  · subst t
    have hsum : 0 < ∑ u, K s u := by rw [(hK s).2]; norm_num
    obtain ⟨u, _hu, hu⟩ := (sum_pos_iff_of_nonneg (fun u _ ↦ (hK s).1 u)).mp hsum
    obtain ⟨n, hn⟩ := hreach u s
    refine ⟨n + 1, Nat.succ_pos _, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact (mul_pos hu hn).trans_le (single_le_sum (fun v _ ↦ mul_nonneg
      ((hK s).1 v) ((matrix_power_rows_stochastic hK n v).1 s)) (mem_univ u))
  · obtain ⟨n, hn⟩ := hreach s t
    refine ⟨n, Nat.pos_iff_ne_zero.mpr ?_, hn⟩
    intro hz
    subst n
    simp [hst] at hn

/-- **The native irreducibility interfaces agree for original finite chains.**
Graph irreducibility of the original stochastic matrix is equivalent to native
counting-measure irreducibility of its actual Markov kernel. -/
@[main_result, folklore]
theorem matrix_irreducible_iff_kernel_count {K : Matrix S S ℝ} (hK : ∀ s, K s ∈ simplex S) :
    Matrix.IsIrreducible K ↔ Kernel.IsIrreducible Measure.count (toKernel hK) :=
  ⟨fun hI ↦ kernel_irreducible_of_matrix_irreducible hK hI Measure.count,
    matrix_irreducible_of_kernel_irreducible hK⟩

end OptimizationDynamics.FiniteProbability
