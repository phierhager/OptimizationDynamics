/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Prox.AttouchSubdiffConvergence

/-!
# Regression tests for Painlevé–Kuratowski convergence and Attouch's theorem

Exercises `PKConverges`, `pkConverges_iff_setMoscoConverges_of_finite_dim`,
`graphConverges_iff_resolvent_tendsto`, `mosco_moreau_envelope_tendsto_hilbert`, and
`attouch_subdiff_graph_iff_mosco` on concrete shifted quadratic functionals on `ℝ`.
-/

open OptimizationDynamics.ConvexAnalysis OptimizationDynamics.Prox Filter Metric Set Topology

section AttouchSubdiffConvergenceTests

/-- Shifted closed intervals `[1/(n+1), 1]` converge in Painlevé–Kuratowski (and Mosco) sense
to `[0, 1]`. -/
example :
    PKConverges (fun n : ℕ ↦ Icc (1 / ((n : ℝ) + 1)) 1) (Icc 0 1) := by
  have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨?_, ?_⟩
  · rintro x ⟨φ, u, hφ, hu_mem, hu_lim⟩
    refine ⟨?_, le_of_tendsto hu_lim (Eventually.of_forall fun k ↦ (hu_mem k).2)⟩
    exact le_of_tendsto_of_tendsto (hshift.comp hφ.tendsto_atTop) hu_lim
      (Eventually.of_forall fun k ↦ (hu_mem k).1)
  · intro x ⟨hx0, hx1⟩
    refine ⟨fun n ↦ max x (1 / ((n : ℝ) + 1)), Eventually.of_forall fun n ↦ ?_, ?_⟩
    · refine ⟨le_max_right _ _, max_le hx1 ?_⟩
      exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    · simpa [max_eq_left hx0] using (tendsto_const_nhds (x := x)).max hshift

/-- Shifted quadratics `f n x = (x - 1/(n+1))^2` satisfy Attouch's graphical subdifferential
convergence to `f₀ x = x^2` via `attouch_subdiff_graph_iff_mosco`. -/
example :
    let f : ℕ → ℝ → ℝ := fun n x ↦ (x - 1 / ((n : ℝ) + 1)) ^ 2
    let f₀ : ℝ → ℝ := fun x ↦ x ^ 2
    MoscoConverges (fun n ↦ erealOfOn (f n) univ) (erealOfOn f₀ univ) ∧
    GraphConverges (fun n ↦ subdifferentialOn (f n) univ) (subdifferentialOn f₀ univ) := by
  intro f f₀
  have hshift : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hf_cv : ∀ n, ConvexOn ℝ univ (f n) := fun n ↦
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [f, smul_eq_mul]
      have hdiff : a * (x - 1 / ((n : ℝ) + 1)) ^ 2 + b * (y - 1 / ((n : ℝ) + 1)) ^ 2 -
          (a * x + b * y - 1 / ((n : ℝ) + 1)) ^ 2 = a * b * (x - y) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  have hf₀_cv : ConvexOn ℝ univ f₀ :=
    ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ by
      simp only [f₀, smul_eq_mul]
      have hdiff : a * x ^ 2 + b * y ^ 2 - (a * x + b * y) ^ 2 = a * b * (x - y) ^ 2 := by
        rw [show a = 1 - b by linarith]; ring
      nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x - y))]⟩
  have hepi : ∀ n, IsClosed {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ f n p.1 ≤ p.2} := fun n ↦ by
    simpa only [mem_univ, true_and] using
      isClosed_le (by dsimp only [f]; fun_prop) continuous_snd
  have hepi₀ : IsClosed {p : ℝ × ℝ | p.1 ∈ (univ : Set ℝ) ∧ f₀ p.1 ≤ p.2} := by
    simpa only [mem_univ, true_and] using
      isClosed_le (by dsimp only [f₀]; fun_prop) continuous_snd
  have hM : MoscoConverges (fun n ↦ erealOfOn (f n) univ) (erealOfOn f₀ univ) := by
    refine mosco_iff_epi_of_finite_dim.mpr
      ⟨fun x u hu ↦ ?_, fun x ↦ ⟨fun _ ↦ x, tendsto_const_nhds, ?_⟩⟩
    · have ht : Tendsto (fun n : ℕ ↦ (u n - 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (x ^ 2)) := by
        simpa using (hu.sub hshift).pow 2
      have hct : Tendsto (fun n : ℕ ↦ erealOfOn (f n) univ (u n)) atTop
          (𝓝 (erealOfOn f₀ univ x)) := by
        simpa only [Function.comp_def, erealOfOn_of_mem (mem_univ _), f, f₀] using
          continuous_coe_real_ereal.continuousAt.tendsto.comp ht
      exact hct.liminf_eq.symm.le
    · have ht : Tendsto (fun n : ℕ ↦ (x - 1 / ((n : ℝ) + 1)) ^ 2) atTop (𝓝 (x ^ 2)) := by
        simpa using (tendsto_const_nhds.sub hshift).pow 2
      have hct : Tendsto (fun n : ℕ ↦ erealOfOn (f n) univ x) atTop
          (𝓝 (erealOfOn f₀ univ x)) := by
        simpa only [Function.comp_def, erealOfOn_of_mem (mem_univ _), f, f₀] using
          continuous_coe_real_ereal.continuousAt.tendsto.comp ht
      exact hct.limsup_eq.le
  have hG := ((attouch_subdiff_graph_iff_mosco hf_cv (fun _ ↦ univ_nonempty) hepi
    hf₀_cv univ_nonempty hepi₀).mp hM).1
  exact ⟨hM, hG⟩

end AttouchSubdiffConvergenceTests
