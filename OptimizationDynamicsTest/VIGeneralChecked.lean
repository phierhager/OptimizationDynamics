/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.VI.BrezisPseudomonotone
import OptimizationDynamics.VI.ErrorBounds
import OptimizationDynamics.VI.Perturbation

/-!
# Regression tests for general VI existence, perturbation, and error bounds

Exercises the headline theorems from `VI.BrezisPseudomonotone` (`7.02`, `7.03`),
`VI.Perturbation` (`7.13`), and `VI.ErrorBounds` (`7.14`), and verifies standard axioms.
-/

open Filter Metric Set Topology OptimizationDynamics
open scoped InnerProductSpace NNReal

namespace OptimizationDynamicsTest.VIGeneralChecked

/-! ### `7.02` & `7.03`: Brézis pseudomonotone existence (including monotone + compact) -/

-- A coercive rank-1 compact perturbation of the identity on any real Hilbert space.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (e : H) (he : ‖e‖ = 1) :
    ∃ x : H, VI.IsVISolution
      (fun u ↦
        innerSL ℝ u + (-(1 / 2 : ℝ) • ((innerSL ℝ e).smulRight (innerSL ℝ e))) u) univ x := by
  let K : H →L[ℝ] StrongDual ℝ H :=
    -(1 / 2 : ℝ) • ((innerSL ℝ e).smulRight (innerSL ℝ e))
  have hM : IsMonotoneOn (fun u : H ↦ innerSL ℝ u) univ := by
    intro x _ y _
    simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left, real_inner_self_nonneg]
  have hd : VI.IsDemicontinuousOn (fun u : H ↦ innerSL ℝ u) univ :=
    ((innerSL ℝ (E := H)).continuous.continuousOn).isDemicontinuousOn
  have hMb :
      ∀ R > 0, ∃ C, ∀ x ∈ (univ : Set H) ∩ closedBall 0 R, ‖innerSL ℝ x‖ ≤ C := by
    intro R _
    exact ⟨R, fun x hx ↦ by
      simpa only [innerSL_apply_norm, mem_closedBall, dist_zero_right] using hx.2⟩
  have hK : IsCompactOperator K := by
    let C : Set (StrongDual ℝ H) :=
      (fun t : ℝ ↦ t • innerSL ℝ e) '' Icc (-(1 / 2 : ℝ)) (1 / 2)
    have hC : IsCompact C := (isCompact_Icc (a := -(1 / 2 : ℝ)) (b := 1 / 2)).image
      (continuous_id.smul continuous_const)
    refine ⟨C, hC, ?_⟩
    refine Filter.mem_of_superset (Metric.closedBall_mem_nhds (0 : H) one_pos) ?_
    intro x hx
    have hxnorm : ‖x‖ ≤ 1 := by simpa only [mem_closedBall, dist_zero_right] using hx
    have hinner : |⟪e, x⟫_ℝ| ≤ 1 := by
      calc |⟪e, x⟫_ℝ| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
        _ ≤ 1 * 1 := by rw [he]; gcongr
        _ = 1 := one_mul 1
    refine ⟨-(1 / 2 * ⟪e, x⟫_ℝ),
      ⟨by linarith [(abs_le.mp hinner).2], by linarith [(abs_le.mp hinner).1]⟩, ?_⟩
    ext v
    simp [K, smul_eq_mul, innerSL_apply_apply]
    ring
  have hco : VI.IsPairingCoerciveOn (fun x ↦ innerSL ℝ x + K x) univ (0 : H) := by
    intro c
    refine ⟨max 1 (2 * c), fun x _ hx ↦ ?_⟩
    rw [dist_zero_right] at hx
    have hpos : 0 < ‖x‖ := lt_of_lt_of_le zero_lt_one ((le_max_left _ _).trans hx)
    have hbig : 2 * c ≤ ‖x‖ := (le_max_right _ _).trans hx
    rw [sub_zero, dist_zero_right, le_div_iff₀ hpos]
    have he_inner : ⟪e, x⟫_ℝ ^ 2 ≤ ‖x‖ ^ 2 := by
      have h1 : |⟪e, x⟫_ℝ| ≤ ‖x‖ := by
        calc |⟪e, x⟫_ℝ| ≤ ‖e‖ * ‖x‖ := abs_real_inner_le_norm e x
          _ = ‖x‖ := by rw [he, one_mul]
      rw [← sq_abs ⟪e, x⟫_ℝ]
      exact pow_le_pow_left₀ (abs_nonneg _) h1 2
    have hval : (innerSL ℝ x + K x) x = ⟪x, x⟫_ℝ - (1 / 2) * ⟪e, x⟫_ℝ ^ 2 := by
      simp [K, innerSL_apply_apply]; ring
    rw [hval, real_inner_self_eq_norm_sq]
    nlinarith
  exact VI.exists_isVISolution_of_monotone_add_compact_coercive
    convex_univ isClosed_univ (mem_univ (0 : H)) hM hd hMb hK hco

-- Scalar non-monotone Brézis pseudomonotone VI on a bounded interval using the separable theorem.
example : ∃ x : ℝ, VI.IsVISolution
    (fun u : ℝ ↦ (u ^ 3 - u) • ContinuousLinearMap.id ℝ ℝ) (Icc (-2) 2) x := by
  let T : ℝ → StrongDual ℝ ℝ := fun u ↦ (u ^ 3 - u) • ContinuousLinearMap.id ℝ ℝ
  have hcont : Continuous T := by unfold T; fun_prop
  have hp : VI.IsBrezisPseudomonotoneOn T (Icc (-2) 2) := by
    refine (VI.IsCompletelyContinuousOn.isBrezisPseudomonotoneOn ?_)
    intro x a _ _ hw
    have hx : Tendsto x atTop (𝓝 a) := tendsto_toWeakSpace_iff_of_finiteDimensional.mp hw
    exact (hcont.tendsto a).comp hx
  exact VI.exists_isVISolution_of_brezis_bounded_separable
    (convex_Icc (-2) 2) ⟨0, by norm_num⟩ isClosed_Icc (isBounded_Icc (-2) 2)
    (TopologicalSpace.IsSeparable.of_separableSpace _) hp hcont.continuousOn.isDemicontinuousOn
    ⟨10, fun u hu ↦ by
      have habs : |u| ≤ 2 := abs_le.mpr hu
      change ‖(u ^ 3 - u) • ContinuousLinearMap.id ℝ ℝ‖ ≤ 10
      rw [norm_smul, Real.norm_eq_abs]
      have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hval : |u ^ 3 - u| ≤ 10 := by
        rw [abs_le]
        constructor <;> nlinarith [hu.1, hu.2, sq_nonneg u]
      nlinarith [norm_nonneg (ContinuousLinearMap.id ℝ ℝ)]⟩

/-! ### `7.13`: Operator, translation, Mosco, and Robinson strong regularity sensitivity -/

-- Translation sensitivity on `[0, 1]` with `F(x) = 2x`.
example : ‖(0 : ℝ) - 3‖ ≤ (1 + (2 : ℝ) / 2) * ‖(3 : ℝ)‖ := by
  let F : ℝ → StrongDual ℝ ℝ := fun u ↦ (2 * u) • ContinuousLinearMap.id ℝ ℝ
  have hx : VI.IsVISolution F (Icc 0 1) 0 := ⟨by norm_num, fun y _ ↦ by simp [F]⟩
  have hy : VI.IsVISolution F ((· + (3 : ℝ)) '' Icc 0 1) 3 :=
    ⟨⟨0, by norm_num, by norm_num⟩, by
      rintro _ ⟨u, hu, rfl⟩
      change 0 ≤ (2 * 3) * (u + 3 - 3)
      linarith [hu.1]⟩
  have hF : IsStronglyMonotoneOn 2 F (Icc 0 1) := by
    intro u _ v _
    change 2 * ‖u - v‖ ^ 2 ≤ (2 * u) * (u - v) - (2 * v) * (u - v)
    rw [Real.norm_eq_abs, sq_abs]
    linarith
  have hL : LipschitzWith 2 F := LipschitzWith.of_dist_le_mul fun u v ↦ by
    rw [dist_eq_norm, dist_eq_norm]
    have : F u - F v = (2 * (u - v)) • ContinuousLinearMap.id ℝ ℝ := by
      ext; simp [F]; ring
    rw [this, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    rw [NNReal.coe_ofNat, Real.norm_eq_abs]
    nlinarith [abs_nonneg (u - v)]
  exact hx.norm_sub_le_translation hy (by norm_num) hF hL

-- Robinson strong regularity on a nonlinear scalar VI `f p x = (p + 2) * x + x ^ 2` on `[0, ∞)`.
example :
    ∃ δ > 0, ∃ ρ > 0, ∃ x : ℝ → ℝ, x 0 = 0 ∧
      (∀ p ∈ closedBall (0 : ℝ) δ,
        VI.IsVISolution (fun u ↦ ((p + 2) * u + u ^ 2) • ContinuousLinearMap.id ℝ ℝ)
          (Ici 0) (x p) ∧ x p ∈ closedBall (0 : ℝ) ρ) ∧
      (∀ p ∈ closedBall (0 : ℝ) δ, ∀ u ∈ closedBall (0 : ℝ) ρ,
        VI.IsVISolution (fun v ↦ ((p + 2) * v + v ^ 2) • ContinuousLinearMap.id ℝ ℝ)
          (Ici 0) u → u = x p) ∧
      (∀ p ∈ closedBall (0 : ℝ) δ, ∀ q ∈ closedBall (0 : ℝ) δ,
        ‖x p - x q‖ ≤ ((1 / 2 : ℝ) / (1 - (1 / 2) * (1 / 2))) * (1 / 4) * dist p q) := by
  let f : ℝ → ℝ → StrongDual ℝ ℝ :=
    fun p u ↦ ((p + 2) * u + u ^ 2) • ContinuousLinearMap.id ℝ ℝ
  let DF : ℝ →L[ℝ] StrongDual ℝ ℝ :=
    (2 : ℝ) • ContinuousLinearMap.id ℝ (StrongDual ℝ ℝ) |>.comp
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (ContinuousLinearMap.id ℝ ℝ))
  have hDF (u : ℝ) : DF u = (2 * u) • ContinuousLinearMap.id ℝ ℝ := by
    ext; simp [DF]
  have hreg : VI.IsStronglyRegularVIAt (f 0) DF (Ici 0) 0 (1 / 2) := by
    let invF : StrongDual ℝ ℝ → ℝ := fun p ↦ max 0 (p 1 / 2)
    refine ⟨by norm_num, 1, by norm_num, 1, by norm_num, invF, by simp [invF], ?_, ?_, ?_, ?_⟩
    · intro p _
      refine ⟨show (0 : ℝ) ≤ invF p from le_max_left _ _, fun y hy ↦ ?_⟩
      have hp : p (y - max 0 (p 1 / 2)) = p 1 * (y - max 0 (p 1 / 2)) := by
        simpa [smul_eq_mul, mul_comm] using p.map_smul (y - max 0 (p 1 / 2)) 1
      dsimp only [invF]
      rw [sub_zero, hDF, sub_apply, add_apply]
      simp only [f, mul_zero, zero_pow two_ne_zero, add_zero, zero_smul,
        zero_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hp]
      by_cases hpos : 0 ≤ p 1 / 2
      · rw [max_eq_right hpos]; ring_nf; exact le_rfl
      · push Not at hpos
        rw [max_eq_left hpos.le]
        nlinarith [mem_Ici.mp hy]
    · intro p hp
      rw [mem_closedBall, dist_zero_right] at hp ⊢
      have hp1 : |p 1| ≤ 1 := by
        have := p.le_opNorm 1
        simp only [Real.norm_eq_abs, abs_one, mul_one] at this
        exact this.trans hp
      rw [Real.norm_eq_abs]
      exact abs_le.mpr ⟨by linarith [le_max_left (0 : ℝ) (p 1 / 2)],
        max_le (by norm_num) (by linarith [(abs_le.mp hp1).2])⟩
    · intro p _ u _ hu
      have hsol :
          ∀ v : ℝ, 0 ≤ v → (∀ y : ℝ, 0 ≤ y → 0 ≤ (2 * v - p 1) * (y - v)) → v = invF p := by
        intro v hv hvi
        dsimp only [invF]
        by_cases hpos : 0 ≤ p 1 / 2
        · rw [max_eq_right hpos]
          have h1 := hvi (p 1 / 2) hpos
          nlinarith [sq_nonneg (v - p 1 / 2)]
        · push Not at hpos
          rw [max_eq_left hpos.le]
          have h1 := hvi 0 le_rfl
          nlinarith
      refine hsol u hu.1 fun y hy ↦ ?_
      have h := hu.2 hy
      have hp : p (y - u) = p 1 * (y - u) := by
        simpa [smul_eq_mul, mul_comm] using p.map_smul (y - u) 1
      have h' : 0 ≤ (f 0 0 + DF (u - 0) - p) (y - u) := h
      rw [sub_zero, hDF, sub_apply, add_apply] at h'
      simp only [f, mul_zero, zero_pow two_ne_zero, add_zero, zero_smul,
        zero_apply, smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul, hp] at h'
      linarith
    · intro p _ q _
      dsimp only [invF]
      rw [Real.norm_eq_abs]
      have hmax : |max 0 (p 1 / 2) - max 0 (q 1 / 2)| ≤ |p 1 / 2 - q 1 / 2| := by
        have := abs_max_sub_max_le_abs (p 1 / 2) (q 1 / 2) 0
        simpa only [max_comm] using this
      calc |max 0 (p 1 / 2) - max 0 (q 1 / 2)|
          ≤ |p 1 / 2 - q 1 / 2| := hmax
        _ = (1 / 2) * |(p - q) 1| := by
            rw [show p 1 / 2 - q 1 / 2 = (1 / 2) * (p 1 - q 1) by ring, abs_mul,
              abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]; rfl
        _ ≤ (1 / 2) * ‖p - q‖ := by
            gcongr
            simpa only [Real.norm_eq_abs, abs_one, mul_one] using (p - q).le_opNorm 1
  exact VI.robinson_strong_regularity_vi hreg (ε := 1 / 2) (L_p := 1 / 4) (r_lin := 1 / 8)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (fun p hp u hu v hv ↦ by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hp hu hv
      have heq : (f p u - f p v) - DF (u - v) =
          ((p + (u + v)) * (u - v)) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp [f, hDF]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_mul]
      have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      have hcoef : |p + (u + v)| ≤ 1 / 2 := abs_le.mpr
        ⟨by linarith [(abs_le.mp hp).1, (abs_le.mp hu).1, (abs_le.mp hv).1],
         by linarith [(abs_le.mp hp).2, (abs_le.mp hu).2, (abs_le.mp hv).2]⟩
      calc |p + (u + v)| * |u - v| * ‖ContinuousLinearMap.id ℝ ℝ‖
          ≤ (1 / 2) * |u - v| * 1 := by gcongr
        _ = (1 / 2) * ‖u - v‖ := by rw [Real.norm_eq_abs, mul_one])
    (fun p _ q _ u hu ↦ by
      rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hu
      have heq : f p u - f q u = ((p - q) * u) • ContinuousLinearMap.id ℝ ℝ := by
        ext; simp [f]; ring
      rw [heq, norm_smul, Real.norm_eq_abs, abs_mul, Real.dist_eq]
      have hid : ‖ContinuousLinearMap.id ℝ ℝ‖ ≤ 1 := ContinuousLinearMap.norm_id_le
      calc |p - q| * |u| * ‖ContinuousLinearMap.id ℝ ℝ‖
          ≤ |p - q| * (1 / 8) * 1 := by gcongr
        _ ≤ (1 / 4) * |p - q| := by linarith [abs_nonneg (p - q)])

/-! ### `7.14`: Weak-sharp, Hölder growth, and Luo–Tseng polyhedral error bounds -/

-- Weak-sharp linear gap error bound on `[0, 1]` for constant operator `F(x) = 1`.
example : ∀ x ∈ Icc (0 : ℝ) 1, ∀ r : ℝ,
    VI.GapLE (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) x r →
    infDist x {0} ≤ (r / 1) ^ (1 : ℝ)⁻¹ := by
  have hg : VI.HasGapGrowthOn (fun _ ↦ ContinuousLinearMap.id ℝ ℝ) (Icc 0 1) {0} 1 1 :=
    VI.hasGapGrowthOn_of_weakSharp ⟨0, mem_singleton 0⟩ (singleton_subset_iff.mpr (by norm_num))
      (fun x _ y _ ↦ by simp)
      (fun z hz x hx ↦ by
        rw [mem_singleton_iff.mp hz, infDist_singleton, Real.dist_eq, sub_zero,
          abs_of_nonneg hx.1]
        simp)
  exact fun x hx r hr ↦ hg.infDist_le_rpow one_pos one_pos hx hr

-- Degenerate Luo–Tseng polyhedral VI on `ℝ²` (`T(x₁, x₂) = (x₁, 0)` on `[0, 1]²`).
example :
    let E : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
      (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single 0 1)
    let G : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := id
    let a : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
      ![EuclideanSpace.single 0 (-1), EuclideanSpace.single 0 1,
        EuclideanSpace.single 1 (-1), EuclideanSpace.single 1 1]
    let b : Fin 4 → ℝ := ![0, 1, 0, 1]
    {x | VI.IsVISolution (fun u ↦ innerSL ℝ (VI.luoTsengOp E G 0 u)) (VI.polyhedronSet a b) x} =
      {x | (∀ i : Fin 4, ⟪a i, x⟫_ℝ ≤ b i) ∧ E x = 0 ∧
        ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ ≤ 0} := by
  intro E G a b
  have hz0 :
      VI.IsVISolution (fun u ↦ innerSL ℝ (VI.luoTsengOp E G 0 u)) (VI.polyhedronSet a b) 0 := by
    refine ⟨fun i ↦ by fin_cases i <;> simp [a, b], fun y _ ↦ ?_⟩
    simp [VI.luoTsengOp, E, G]
  have hG : IsStronglyMonotoneOn 1 (fun w ↦ innerSL ℝ (G w)) univ := by
    intro u _ v _
    simp [G, sub_apply, innerSL_apply_apply, ← inner_sub_left]
  have hres := (VI.luoTseng_solutionSet_eq_polyhedron a b E G 0 one_pos hG hz0).2
  simpa [VI.luoTsengOp, E, G] using hres

/-! ### Axiom checks -/

#print axioms VI.IsBrezisPseudomonotoneOn.add
#print axioms VI.IsNetBrezisPseudomonotoneOn.of_isMonotoneOn_of_isHemicontinuousOn
#print axioms OptimizationDynamics.VI.exists_isVISolution_of_netBrezis_bounded
#print axioms OptimizationDynamics.VI.exists_isVISolution_of_netBrezis_coercive
#print axioms OptimizationDynamics.VI.exists_isVISolution_of_monotone_add_compact_coercive
#print axioms OptimizationDynamics.VI.exists_isVISolution_of_brezis_bounded_separable
#print axioms OptimizationDynamics.VI.exists_isVISolution_of_brezis_coercive_separable
#print axioms OptimizationDynamics.VI.IsVISolution.norm_sub_le_operator_perturbation
#print axioms OptimizationDynamics.VI.IsVISolution.norm_sub_le_hausdorffDist
#print axioms OptimizationDynamics.VI.IsVISolution.norm_sub_le_translation
#print axioms OptimizationDynamics.VI.IsVISolution.norm_sub_le_projection_perturbation
#print axioms OptimizationDynamics.VI.isMoscoConvergent_of_tendsto_hausdorffDist
#print axioms OptimizationDynamics.VI.mosco_vi_solution_weak_limit
#print axioms OptimizationDynamics.VI.mosco_vi_strong_convergence_of_stronglyMonotone
#print axioms OptimizationDynamics.VI.robinson_strong_regularity_vi
#print axioms OptimizationDynamics.VI.robinson_vi_metric_regularity_of_convex_graph
#print axioms OptimizationDynamics.VI.IsVISolution.norm_sub_le_naturalResidual_of_stronglyMonotone
#print axioms OptimizationDynamics.VI.HasGapGrowthOn.infDist_le_rpow
#print axioms OptimizationDynamics.VI.hasGapGrowthOn_of_weakSharp
#print axioms OptimizationDynamics.VI.infDist_le_naturalResidual_rpow_of_hasGapGrowthOn
#print axioms OptimizationDynamics.VI.luoTseng_solutionSet_eq_polyhedron
#print axioms OptimizationDynamics.VI.luoTseng_polyhedral_error_bound_local
#print axioms OptimizationDynamics.VI.luoTseng_polyhedral_error_bound_global_of_bounded

end OptimizationDynamicsTest.VIGeneralChecked
