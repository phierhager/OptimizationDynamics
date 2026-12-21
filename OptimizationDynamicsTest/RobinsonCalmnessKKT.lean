/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.CalmnessAndErrorBounds
import OptimizationDynamics.Prox.InfiniteLagrangeMultipliers
import OptimizationDynamics.Prox.RobinsonUrsescu

/-!
# Regression tests for Robinson–Ursescu (`2.01`), calmness/Hoffman (`2.16`), and KKT (`2.20`)

Exercises `robinson_ursescu_open_mapping`, `robinson_ursescu_metric_regularity`,
`robinson_generalized_equation_stability`, `hasMetricRegularityAt_iff_hasAubinPropertyAt_inv`,
`hasMetricSubregularityAt_iff_isCalmAt_inv`, `hoffman_linear_inequality_error_bound`,
`zowe_kurcyusz_lagrange_multipliers`, and `zowe_kurcyusz_hilbert_adjoint_kkt`.
-/

open OptimizationDynamics OptimizationDynamics.ConvexAnalysis Filter Set Topology
open scoped InnerProductSpace

section RobinsonUrsescuTests

private lemma halfspace_graph_closed :
    IsClosed {p : ℝ × ℝ | p.2 ∈ Set.Iic p.1} :=
  isClosed_le continuous_snd continuous_fst

private lemma halfspace_graph_convex :
    Convex ℝ {p : ℝ × ℝ | p.2 ∈ Set.Iic p.1} := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb _
  change a * p₁.2 + b * p₂.2 ≤ a * p₁.1 + b * p₂.1
  nlinarith [show p₁.2 ≤ p₁.1 from hp₁, show p₂.2 ≤ p₂.1 from hp₂]

/-- Concrete Robinson–Ursescu open mapping and metric regularity on `F x = (-∞, x]`. -/
example :
    ∃ r > 0, ∀ (x y' y : ℝ), y' ≤ x → y ∈ Metric.closedBall (0 : ℝ) (r / 2) →
      ∃ x' : ℝ, y ≤ x' ∧ ‖x - x'‖ ≤ (2 * (‖x‖ + 1) / r) * ‖y - y'‖ := by
  have hcore : IsAlgebraicInterior (⋃ x : ℝ, Set.Iic x) 0 := by
    refine ⟨mem_iUnion.mpr ⟨0, (by simp : (0 : ℝ) ∈ Set.Iic 0)⟩,
      fun d ↦ ⟨1, one_pos, mem_iUnion.mpr ⟨d, by simp⟩⟩⟩
  simpa using robinson_ursescu_metric_regularity halfspace_graph_closed halfspace_graph_convex
    (x₀ := 0) (y₀ := 0) (by simp : (0 : ℝ) ∈ Set.Iic 0) hcore one_pos

/-- Concrete nonlinear generalized-equation stability and metric regularity (`2.01` + `2.16`)
for `p - (x + x ^ 2) ∈ {0}` around `x₀ = 0`. -/
example :
    ∃ κ > 0,
      HasMetricRegularityAt (fun x : ℝ ↦ {y : ℝ | y - (x + x ^ 2) ∈ ({0} : Set ℝ)}) 0 0 κ ∧
      HasAubinPropertyAt
        (setInv (fun x : ℝ ↦ {y : ℝ | y - (x + x ^ 2) ∈ ({0} : Set ℝ)})) 0 0 κ := by
  let f : ℝ → ℝ := fun x ↦ x + x ^ 2
  let Df : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let G : ℝ → Set ℝ := fun _ ↦ ({0} : Set ℝ)
  have hGclosed : IsClosed {p : ℝ × ℝ | p.2 ∈ G p.1} := isClosed_singleton.preimage continuous_snd
  have hGconv : Convex ℝ {p : ℝ × ℝ | p.2 ∈ G p.1} := by
    intro p₁ hp₁ p₂ hp₂ a b _ _ _
    simp only [Set.mem_ofPred_eq, mem_singleton_iff, G] at hp₁ hp₂ ⊢
    simp [hp₁, hp₂]
  have hf : HasStrictFDerivAt f Df 0 := by
    rw [hasStrictFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    rw [Metric.eventually_nhds_iff]
    refine ⟨c / 2, half_pos hc, fun p hp ↦ ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, sub_zero, sub_zero, max_lt_iff] at hp
    have hdiff : f p.1 - f p.2 - Df (p.1 - p.2) = (p.1 + p.2) * (p.1 - p.2) := by
      dsimp [f, Df]
      ring
    rw [hdiff, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    have hsum : |p.1 + p.2| ≤ c := by
      calc |p.1 + p.2| ≤ |p.1| + |p.2| := abs_add_le _ _
        _ ≤ c / 2 + c / 2 := add_le_add hp.1.le hp.2.le
        _ = c := by ring
    exact mul_le_mul_of_nonneg_right hsum (abs_nonneg _)
  have hcore : IsAlgebraicInterior (⋃ x : ℝ, {y : ℝ | y - (f 0 + Df (x - 0)) ∈ G x}) 0 := by
    refine ⟨mem_iUnion.mpr ⟨0, by simp [f, Df, G]⟩, fun d ↦ ?_⟩
    exact ⟨1, one_pos, mem_iUnion.mpr ⟨d, by simp [f, Df, G]⟩⟩
  obtain ⟨κ, hκ_pos, hreg⟩ :=
    robinson_generalized_equation_hasMetricRegularityAt hGclosed hGconv
      (by simp [f, G]) hf hcore
  have h0_mem : (0 : ℝ) ∈ (fun x : ℝ ↦ {y : ℝ | y - f x ∈ G x}) 0 := by simp [f, G]
  exact ⟨κ, hκ_pos, hreg,
    (hasMetricRegularityAt_iff_hasAubinPropertyAt_inv
      (F := fun x : ℝ ↦ {y : ℝ | y - f x ∈ G x}) h0_mem hκ_pos).mp hreg⟩

end RobinsonUrsescuTests

section CalmnessAndHoffmanTests

/-- Equivalence of metric subregularity and calmness for concrete `κ = 1` on `F x = {x}`. -/
example :
    HasMetricSubregularityAt (fun x : ℝ ↦ ({x} : Set ℝ)) 0 0 1 ↔
      IsCalmAt (setInv (fun x : ℝ ↦ ({x} : Set ℝ))) 0 0 1 :=
  hasMetricSubregularityAt_iff_isCalmAt_inv (by simp) one_pos

/-- Concrete Hoffman global error bound on the interval `[-1, 1] = {x : ℝ | x ≤ 1 ∧ -x ≤ 1}`. -/
example :
    ∃ κ > 0, ∀ x : ℝ, ∃ x' : ℝ, (x' ≤ 1 ∧ -x' ≤ 1) ∧
      ‖x - x'‖ ≤ κ * (max 0 (x - 1) + max 0 (-x - 1)) := by
  let a : Fin 2 → StrongDual ℝ ℝ :=
    ![ContinuousLinearMap.id ℝ ℝ, -ContinuousLinearMap.id ℝ ℝ]
  let b : Fin 2 → ℝ := ![1, 1]
  have hne : {x : ℝ | ∀ i, a i x ≤ b i}.Nonempty :=
    ⟨0, fun i ↦ by fin_cases i <;> norm_num [a, b]⟩
  obtain ⟨κ, hκ_pos, hbound⟩ := hoffman_linear_inequality_error_bound a b hne
  refine ⟨κ, hκ_pos, fun x ↦ ?_⟩
  obtain ⟨x', hx'P, hx'dist⟩ := hbound x
  refine ⟨x', ⟨hx'P 0, ?_⟩, ?_⟩
  · simpa [a, b] using hx'P 1
  · simpa [a, b, Fin.sum_univ_two] using hx'dist

end CalmnessAndHoffmanTests

section ZoweKurcyuszKKTTests

/-- Concrete Zowe–Kurcyusz / Hilbert-adjoint KKT verification on minimizing `f x = x` over
`C = univ` subject to `g x = x - 2 ∈ [0, ∞)` at `xStar = 2`: yields multiplier `v = 1 ≥ 0`. -/
example :
    ∃ v : ℝ, 0 ≤ v ∧ v * (2 - 2) = 0 ∧ ∀ x : ℝ, 0 ≤ (1 - v) * (x - 2) := by
  let f : ℝ → ℝ := fun x ↦ x
  let g : ℝ → ℝ := fun x ↦ x - 2
  let Dg : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ
  let K : Set ℝ := Set.Ici 0
  have hmin : IsLocalMinOn f {x ∈ (univ : Set ℝ) | g x ∈ K} 2 := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff]
    refine Filter.Eventually.of_forall fun x hx ↦ ?_
    have hk : 0 ≤ x - 2 := hx.2
    change (2 : ℝ) ≤ x
    linarith
  have hf : HasGradientAt f (1 : ℝ) 2 := by
    rw [HasGradientAt, HasGradientAtFilter]
    exact (hasFDerivAt_id (2 : ℝ)).congr_fderiv (by
      ext
      simp [InnerProductSpace.toDual_apply_apply])
  have hg : HasStrictFDerivAt g Dg 2 := by
    rw [hasStrictFDerivAt_iff_isLittleO]
    have hzero : (fun p : ℝ × ℝ ↦ g p.1 - g p.2 - Dg (p.1 - p.2)) = fun _ ↦ 0 := by
      ext p; dsimp [g, Dg]; ring
    rw [hzero]
    exact Asymptotics.isLittleO_zero _ _
  have hcore : IsAlgebraicInterior
      (⋃ x ∈ (univ : Set ℝ), ⋃ k ∈ K, {g 2 + Dg (x - 2) - k}) 0 := by
    refine ⟨mem_iUnion₂.mpr ⟨2, mem_univ _,
        mem_iUnion₂.mpr ⟨0, (by simp [K] : (0 : ℝ) ∈ K), by simp [g, Dg]⟩⟩,
      fun d ↦ ⟨1, one_pos, mem_iUnion₂.mpr ⟨2 + d, mem_univ _,
        mem_iUnion₂.mpr ⟨0, (by simp [K] : (0 : ℝ) ∈ K), by simp [g, Dg]⟩⟩⟩⟩
  obtain ⟨v, hvK, _, hvstat⟩ :=
    zowe_kurcyusz_hilbert_adjoint_kkt isClosed_univ convex_univ isClosed_Ici (convex_Ici (0 : ℝ))
      (fun k hk t ht ↦ mul_nonneg ht hk) (mem_univ _) (by simp [g]) hmin hf hg hcore
  refine ⟨v, ?_, ?_, fun x ↦ ?_⟩
  · have hv1 := hvK 1 (by norm_num [K])
    simpa [RCLike.inner_apply, conj_trivial] using hv1
  · simp
  · have hs := hvstat x (mem_univ _)
    simpa [RCLike.inner_apply, conj_trivial, Dg, ContinuousLinearMap.adjoint_id, mul_comm] using hs

end ZoweKurcyuszKKTTests
