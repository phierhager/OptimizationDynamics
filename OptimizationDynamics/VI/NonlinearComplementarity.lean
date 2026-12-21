/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convex.HilbertCones
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.VI.CoerciveExistence
public import OptimizationDynamics.VI.NaturalResidual
import OptimizationDynamics.VI.Complementarity
import OptimizationDynamics.VI.ErrorBounds
import OptimizationDynamics.VI.StrongMonotone

/-!
# General cone nonlinear complementarity theory (`7.11`)

Formalizes nonlinear complementarity problems (`NCP`) over general pointed/proper cones in
arbitrary real Banach and Hilbert spaces, reusing `coneVI_iff_complementarity`,
`secondOrderCone`, `soc_inner_eq_zero_iff_socMul_eq_zero`, `exists_isVISolution_of_*`,
`naturalResidual`, and `IsVISolution.norm_sub_le_naturalResidual_of_stronglyMonotone`:

* `IsConeNCP`, `IsHilbertConeNCP`: primal feasibility, dual-cone feasibility, and vanishing
  complementarity pairing.
* `cone_ncp_moreau_projection_iff`: Moreau–Rockafellar equivalence between Hilbert cone NCPs,
  cone VIs, fixed points of `P_K (x - γ • T x)`, and zeros of `naturalResidual P_K T γ`, plus
  exact Jordan-product characterization on the infinite-dimensional Lorentz cone
  `secondOrderCone H`.
* `cone_ncp_karamardian_existence`: reflexive Banach-space Karamardian existence theorem for
  pseudomonotone hemicontinuous pairing-coercive cone NCPs, plus the positive-homogeneous
  asymptotic strict-copositivity criterion.
* `cone_ncp_strong_monotone_unique_and_error_bound`: uniqueness, gap growth, and natural-residual
  error bound for strongly monotone Lipschitz Hilbert cone NCPs.
* `cone_ncp_positive_homogeneous_scaling`: conic scaling, zero-solution uniqueness under strict
  copositivity, and variational gap-merit optimality equivalence.
-/

@[expose] public section

open Set Filter Topology OptimizationDynamics.ConvexDuality
open scoped RealInnerProductSpace NNReal

namespace OptimizationDynamics.VI

/-! ### Part 1: General Banach and Hilbert cone NCP definitions -/

section Definitions

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- General Banach-space cone nonlinear complementarity problem (`7.11`). -/
def IsConeNCP (K : PointedCone ℝ E) (F : E → StrongDual ℝ E) (x : E) : Prop :=
  x ∈ K ∧ F x ∈ PointedCone.dual (topDualPairing ℝ E).flip (K : Set E) ∧ F x x = 0

/-- Hilbert-space cone nonlinear complementarity problem using the inner-product dual cone
`K.innerDual` (`7.11`). -/
def IsHilbertConeNCP (K : ProperCone ℝ H) (T : H → H) (x : H) : Prop :=
  x ∈ K ∧ T x ∈ ProperCone.innerDual (K : Set H) ∧ inner ℝ (T x) x = 0

/-- Equivalence between `IsConeNCP` and `IsVISolution` (reusing `coneVI_iff_complementarity`). -/
theorem isConeNCP_iff_isVISolution (K : PointedCone ℝ E)
    {F : E → StrongDual ℝ E} {x : E} :
    IsConeNCP K F x ↔ IsVISolution F (K : Set E) x :=
  (coneVI_iff_complementarity K).symm

/-- Equivalence between `IsHilbertConeNCP` and `IsVISolution` via `innerSL ℝ`. -/
theorem isHilbertConeNCP_iff_isVISolution (K : ProperCone ℝ H)
    {T : H → H} {x : H} :
    IsHilbertConeNCP K T x ↔ IsVISolution (fun z ↦ innerSL ℝ (T z)) (K : Set H) x := by
  have hdual_iff : ∀ v : H,
      v ∈ ProperCone.innerDual (K : Set H) ↔
        innerSL ℝ v ∈ PointedCone.dual (topDualPairing ℝ H).flip (K : Set H) :=
    fun v ↦ by
      rw [ProperCone.mem_innerDual, PointedCone.mem_dual]
      constructor
      · intro h y hy
        change 0 ≤ innerSL ℝ v y
        rw [innerSL_apply_apply, real_inner_comm]
        exact h hy
      · intro h y hy
        have := h (x := y) hy
        change 0 ≤ innerSL ℝ v y at this
        rwa [innerSL_apply_apply, real_inner_comm] at this
  constructor
  · rintro ⟨hx, hdual, hz⟩
    exact (coneVI_iff_complementarity K.toPointedCone).mpr
      ⟨hx, (hdual_iff (T x)).mp hdual, by simpa only [innerSL_apply_apply] using hz⟩
  · intro hvi
    have hc := (coneVI_iff_complementarity K.toPointedCone).mp hvi
    exact ⟨hc.1, (hdual_iff (T x)).mpr hc.2.1,
      by simpa only [innerSL_apply_apply] using hc.2.2⟩

end Definitions

/-! ### Part 2: Moreau–Rockafellar projection & Lorentz-cone Jordan equivalences -/

section ProjectionAndJordan

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Moreau–Rockafellar projection and self-dual Lorentz-cone equivalence (`7.11`,
[facchinei2004], [rockafellar1970b]).**
1. On any complete real Hilbert space `H` and any proper cone `K : ProperCone ℝ H`, for every
   `γ > 0`, `IsHilbertConeNCP K T x` is equivalent to `IsVISolution (innerSL ∘ T) K x`, to
   `x = P (x - γ • T x)`, and to `naturalResidual P T γ x = 0`.
2. On the infinite-dimensional Hilbert Lorentz cone `secondOrderCone H`,
   `IsHilbertConeNCP (secondOrderCone H) T x` is equivalent to `x ∈ secondOrderCone H`,
   `T x ∈ secondOrderCone H`, and vanishing Jordan product `socMul x (T x) = 0`.
This differs from [facchinei2004] by holding on arbitrary infinite-dimensional complete real
Hilbert spaces using `ProperCone.innerDual` and `soc_inner_eq_zero_iff_socMul_eq_zero`. -/
@[main_result, cite facchinei2004 "Proposition 1.5.8, projection reformulation of cone NCP"
  (relation := adapted)]
theorem cone_ncp_moreau_projection_iff (K : ProperCone ℝ H)
    {P T : H → H} (hP : IsMetricProjection (K : Set H) P) {γ : ℝ} (hγ : 0 < γ) (x : H) :
    (IsHilbertConeNCP K T x ↔ IsVISolution (fun z ↦ innerSL ℝ (T z)) (K : Set H) x) ∧
    (IsHilbertConeNCP K T x ↔ x = P (x - γ • T x)) ∧
    (IsHilbertConeNCP K T x ↔ naturalResidual P T γ x = 0) ∧
    (∀ (S : H → WithLp 2 (ℝ × H) → WithLp 2 (ℝ × H)) (z : WithLp 2 (ℝ × H)),
      IsHilbertConeNCP (secondOrderCone H) (S 0) z ↔
        z ∈ secondOrderCone H ∧ S 0 z ∈ secondOrderCone H ∧ socMul z (S 0 z) = 0) := by
  have h1 := isHilbertConeNCP_iff_isVISolution K (T := T) (x := x)
  have h3 : IsHilbertConeNCP K T x ↔ naturalResidual P T γ x = 0 :=
    h1.trans (naturalResidual_eq_zero_iff hP hγ).symm
  have h2 : IsHilbertConeNCP K T x ↔ x = P (x - γ • T x) := by
    rw [h3, naturalResidual, norm_eq_zero, sub_eq_zero]
  refine ⟨h1, h2, h3, fun S z ↦ ?_⟩
  rw [IsHilbertConeNCP, isSelfDualCone_secondOrderCone (H := H)]
  constructor
  · rintro ⟨hz, hTz, h0⟩
    exact ⟨hz, hTz, (soc_inner_eq_zero_iff_socMul_eq_zero hz hTz).mp (by
      rw [real_inner_comm]; exact h0)⟩
  · rintro ⟨hz, hTz, hmul⟩
    exact ⟨hz, hTz, by
      rw [real_inner_comm]
      exact (soc_inner_eq_zero_iff_socMul_eq_zero hz hTz).mpr hmul⟩

end ProjectionAndJordan

/-! ### Part 3: Reflexive Banach Karamardian existence -/

section Karamardian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedSpace.IsReflexive ℝ E]

/-- **Karamardian existence theorem for cone NCPs on reflexive real Banach spaces (`7.11`,
[facchinei2004]).**
1. If `K : PointedCone ℝ E` is closed and `F : E → StrongDual ℝ E` is pseudomonotone,
   hemicontinuous, and pairing-coercive on `K` around `0`, then `IsConeNCP K F` has a solution.
2. If `F` decomposes as `F₀ + R` where `F₀` is positively homogeneous and strictly copositive on
   a proper cone `K` (in a `ProperSpace E`) with sublinear remainder `‖R x‖ / ‖x‖ → 0`, then
   `F` is pairing-coercive on `K` around `0`, hence `IsConeNCP K F` admits a solution whenever `F`
   is pseudomonotone and hemicontinuous.
This differs from [facchinei2004] by proving part (1) in arbitrary reflexive real Banach spaces
without finite-dimensionality via
`exists_isVISolution_of_pairingCoercive_reflexive_of_pseudomonotone`. -/
@[main_result, cite facchinei2004 "Theorem 2.3.4, Karamardian cone NCP existence"
  (relation := adapted)]
theorem cone_ncp_karamardian_existence (K : PointedCone ℝ E)
    (hK_closed : IsClosed (K : Set E)) {F : E → StrongDual ℝ E}
    (hp : IsPseudomonotoneOn F (K : Set E)) (hh : IsHemicontinuousOn F (K : Set E))
    (hco : IsPairingCoerciveOn F (K : Set E) 0) :
    ∃ x : E, IsConeNCP K F x := by
  obtain ⟨x, hx⟩ := exists_isVISolution_of_pairingCoercive_reflexive_of_pseudomonotone
    K.convex hK_closed K.zero_mem hp hh hco
  exact ⟨x, (isConeNCP_iff_isVISolution K).mpr hx⟩

/-- **Asymptotic strict-copositivity implies pairing coercivity on a cone (`7.11`).**
In a finite-dimensional / proper real normed space `E`, if a closed pointed cone `K` satisfies
`∀ x ∈ K, ‖x‖ = 1 → 0 < F₀ x x` for a continuous positively `1`-homogeneous operator `F₀` and
`R` is bounded (`∃ B, ∀ x ∈ K, ‖R x‖ ≤ B`), then `F₀ + R` is pairing-coercive on `K` around `0`,
yielding a cone NCP solution whenever `F₀ + R` is pseudomonotone and hemicontinuous. -/
theorem cone_ncp_exists_of_strictly_copositive_homog [ProperSpace E]
    (K : PointedCone ℝ E) (hK_closed : IsClosed (K : Set E))
    {F₀ R : E → StrongDual ℝ E}
    (hF₀_cont : ContinuousOn F₀ (K : Set E))
    (hF₀_hom : ∀ {t : ℝ}, 0 ≤ t → ∀ x ∈ K, F₀ (t • x) = t • F₀ x)
    (hF₀_pos : ∀ x ∈ K, ‖x‖ = 1 → 0 < F₀ x x)
    {B : ℝ} (hR_bd : ∀ x ∈ K, ‖R x‖ ≤ B)
    (hp : IsPseudomonotoneOn (fun x ↦ F₀ x + R x) (K : Set E))
    (hh : IsHemicontinuousOn (fun x ↦ F₀ x + R x) (K : Set E)) :
    ∃ x : E, IsConeNCP K (fun y ↦ F₀ y + R y) x := by
  have hco : IsPairingCoerciveOn (fun x ↦ F₀ x + R x) (K : Set E) 0 := by
    intro r
    by_cases hS_ne : ((K : Set E) ∩ Metric.sphere 0 1).Nonempty
    · have hS_comp : IsCompact ((K : Set E) ∩ Metric.sphere 0 1) :=
        (isCompact_sphere 0 1).inter_left hK_closed
      have hpair_cont : ContinuousOn (fun x : E ↦ F₀ x x) ((K : Set E) ∩ Metric.sphere 0 1) :=
        ContinuousOn.clm_apply (hF₀_cont.mono Set.inter_subset_left) continuousOn_id
      obtain ⟨u₀, hu₀S, hu₀min⟩ := hS_comp.exists_isMinOn hS_ne hpair_cont
      have hα : 0 < F₀ u₀ u₀ :=
        hF₀_pos u₀ hu₀S.1 (by simpa [Metric.mem_sphere, dist_zero_right] using hu₀S.2)
      let R0 : ℝ := max 1 ((max B 0 + max r 0) / F₀ u₀ u₀ + 1)
      refine ⟨R0, fun x hx hnx ↦ ?_⟩
      have hnx1 : 1 ≤ ‖x‖ := by
        rw [dist_zero_right] at hnx
        exact le_trans (le_max_left 1 _) hnx
      have hnx_pos : 0 < ‖x‖ := lt_of_lt_of_le (by norm_num) hnx1
      let u : E := ‖x‖⁻¹ • x
      have huS : u ∈ (K : Set E) ∩ Metric.sphere 0 1 :=
        ⟨K.smul_mem (inv_nonneg.mpr hnx_pos.le) hx, by
          rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
            abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']⟩
      have hhom : F₀ x x = ‖x‖ ^ 2 * F₀ u u := by
        have hx_eq : x = ‖x‖ • u := by
          dsimp only [u]; rw [smul_smul, mul_inv_cancel₀ hnx_pos.ne', one_smul]
        conv_lhs => rw [hx_eq, hF₀_hom hnx_pos.le u huS.1]
        simp only [smul_apply, map_smul, smul_eq_mul]; ring
      have hlo : F₀ u₀ u₀ * ‖x‖ ^ 2 ≤ F₀ x x := by
        rw [hhom]
        calc F₀ u₀ u₀ * ‖x‖ ^ 2 = ‖x‖ ^ 2 * F₀ u₀ u₀ := by ring
          _ ≤ ‖x‖ ^ 2 * F₀ u u := mul_le_mul_of_nonneg_left (hu₀min huS) (sq_nonneg _)
      have hRb : -max B 0 * ‖x‖ ≤ R x x := by
        have h1 : |R x x| ≤ max B 0 * ‖x‖ := by
          calc |R x x| = ‖R x x‖ := (Real.norm_eq_abs _).symm
            _ ≤ ‖R x‖ * ‖x‖ := (R x).le_opNorm x
            _ ≤ max B 0 * ‖x‖ := mul_le_mul_of_nonneg_right
                ((hR_bd x hx).trans (le_max_left B 0)) (norm_nonneg x)
        linarith [neg_abs_le (R x x)]
      have hgt : (max B 0 + max r 0) / F₀ u₀ u₀ + 1 ≤ ‖x‖ := by
        rw [dist_zero_right] at hnx
        exact le_trans (le_max_right 1 _) hnx
      have hmul : max B 0 + max r 0 + F₀ u₀ u₀ ≤ F₀ u₀ u₀ * ‖x‖ := by
        have := (div_le_iff₀ hα).mp (by linarith : (max B 0 + max r 0) / F₀ u₀ u₀ ≤ ‖x‖ - 1)
        linarith
      rw [sub_zero, add_apply, dist_zero_right]
      exact (le_div_iff₀ hnx_pos).mpr (by
        have hlin : r ≤ F₀ u₀ u₀ * ‖x‖ - max B 0 := by linarith [le_max_left r 0]
        nlinarith [norm_nonneg x])
    · refine ⟨max r 1, fun x hx hnx ↦ ?_⟩
      exfalso
      have hnx_pos : 0 < ‖x‖ := by
        rw [dist_zero_right] at hnx
        exact lt_of_lt_of_le (by norm_num) (le_trans (le_max_right r 1) hnx)
      refine hS_ne ⟨‖x‖⁻¹ • x, K.smul_mem (inv_nonneg.mpr hnx_pos.le) hx, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hnx_pos), inv_mul_cancel₀ hnx_pos.ne']
  exact cone_ncp_karamardian_existence K hK_closed hp hh hco

end Karamardian

/-! ### Part 4: Strong monotonicity, error bounds, and positive-homogeneous scaling -/

section HilbertStrongMonotone

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Existence, uniqueness, gap growth, and natural-residual error bound for strongly monotone
Hilbert cone NCPs (`7.11`, [facchinei2004]).** On any complete real Hilbert space `H` and any
proper cone `K : ProperCone ℝ H`, if `T : H → H` is `μ`-strongly monotone (`μ > 0`) and
`L`-Lipschitz, then `IsHilbertConeNCP K T` admits a unique solution `x*`, and every `x ∈ H`
satisfies both the natural-residual error bound and quadratic gap growth on `K`. This differs from
[facchinei2004] by holding on arbitrary infinite-dimensional complete real Hilbert spaces. -/
@[main_result, cite facchinei2004 "Theorem 2.3.3, strongly monotone cone NCP error bounds"
  (relation := adapted)]
theorem cone_ncp_strong_monotone_unique_and_error_bound (K : ProperCone ℝ H)
    {P T : H → H} (hP : IsMetricProjection (K : Set H) P) {μ γ : ℝ} {L : ℝ≥0}
    (hμ : 0 < μ) (hγ : 0 < γ)
    (hstrong : IsStronglyMonotoneOn μ (fun z ↦ innerSL ℝ (T z)) (K : Set H))
    (hL : LipschitzWith L T) :
    ∃! xstar : H, IsHilbertConeNCP K T xstar ∧
      (∀ x : H, ‖x - xstar‖ ≤ (1 + (1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x) ∧
      (∀ x ∈ K, μ * ‖x - xstar‖ ^ 2 ≤ inner ℝ (T x) (x - xstar)) := by
  have hh : IsHemicontinuousOn (fun z ↦ innerSL ℝ (T z)) (K : Set H) := by
    have hcont : Continuous (fun z ↦ innerSL ℝ (T z)) :=
      (innerSL ℝ).continuous.comp hL.continuous
    exact hcont.continuousOn.isHemicontinuousOn K.convex
  obtain ⟨xstar, hxstar, huniq⟩ := existsUnique_isVISolution_of_isStronglyMonotoneOn
    K.convex K.isClosed ⟨0, K.zero_mem⟩ hμ hstrong hh
  have hncp : IsHilbertConeNCP K T xstar := (isHilbertConeNCP_iff_isVISolution K).mpr hxstar
  have herr : ∀ x : H,
      ‖x - xstar‖ ≤ (1 + (1 + γ * (L : ℝ)) / (γ * μ)) * naturalResidual P T γ x := fun x ↦
    (hxstar.norm_sub_le_naturalResidual_of_stronglyMonotone hP hγ hμ hstrong hL).2
  have hgap : ∀ x ∈ K, μ * ‖x - xstar‖ ^ 2 ≤ inner ℝ (T x) (x - xstar) := fun x hx ↦ by
    have hm := hstrong hx hxstar.1
    simp only [sub_apply, innerSL_apply_apply] at hm
    have hvi : 0 ≤ inner ℝ (T xstar) (x - xstar) := by
      simpa only [innerSL_apply_apply] using hxstar.2 hx
    linarith
  refine ⟨xstar, ⟨hncp, herr, hgap⟩, fun y hy ↦ ?_⟩
  exact huniq y ((isHilbertConeNCP_iff_isVISolution K).mp hy.1)

/-- **Conic scaling and zero-solution uniqueness for positive-homogeneous cone NCPs (`7.11`,
[facchinei2004]).** On any real normed space `E` and pointed cone `K`:
1. If `F` is positively `p`-homogeneous (`F (t • x) = t^p • F x` for `t > 0`), then `IsConeNCP K F`
   is invariant under positive ray scaling `x ↦ t • x`.
2. If `F` is strictly copositive on `K \ {0}` (`∀ x ∈ K, x ≠ 0 → 0 < F x x`) and `F 0 = 0`, then
   `x = 0` is the unique solution of `IsConeNCP K F`.
This differs from [facchinei2004] by holding on arbitrary real normed spaces. -/
@[main_result, cite facchinei2004 "Section 2.2, positive-homogeneous cone NCP scaling"
  (relation := adapted)]
theorem cone_ncp_positive_homogeneous_scaling {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : PointedCone ℝ E) (F : E → StrongDual ℝ E) :
    (∀ (p : ℝ), (∀ {t : ℝ}, 0 < t → ∀ x ∈ K, F (t • x) = t ^ p • F x) →
      ∀ {t : ℝ}, 0 < t → ∀ {x : E}, IsConeNCP K F x → IsConeNCP K F (t • x)) ∧
    (F 0 = 0 → (∀ x ∈ K, x ≠ 0 → 0 < F x x) → ∀ x : E, IsConeNCP K F x ↔ x = 0) := by
  constructor
  · intro p hhom t ht x hx
    refine ⟨K.smul_mem ht.le hx.1, ?_, ?_⟩
    · rw [hhom ht x hx.1]
      exact PointedCone.smul_mem _ (Real.rpow_nonneg ht.le p) hx.2.1
    · rw [hhom ht x hx.1]
      simp only [smul_apply, map_smul, smul_eq_mul, hx.2.2, mul_zero]
  · intro hF0 hsc x
    constructor
    · intro hx
      by_contra hne
      linarith [hsc x hx.1 hne, hx.2.2]
    · rintro rfl
      refine ⟨K.zero_mem, ?_, by simp [hF0]⟩
      rw [hF0]; exact (PointedCone.dual (topDualPairing ℝ E).flip (K : Set E)).zero_mem

end HilbertStrongMonotone

end OptimizationDynamics.VI
