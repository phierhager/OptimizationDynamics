/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Order.SaddlePoint
public import OptimizationDynamics.Convex.ConicDuality
import OptimizationDynamics.Meta.Provenance

/-!
# Linear programming duality, Farkas' lemma, and complementary slackness

This module formalizes finite-dimensional linear programming duality without Slater assumptions:

* **Closedness of finitely generated cones** (`isClosed_conicSpan`) via conical Carathéodory
  reduction to linearly independent subsets and finite-dimensional coercivity on the unit sphere.
* **Farkas' lemma** in equality form (`farkas_lemma_eq`) and inequality form (`farkas_lemma_le`),
  derived via `ProperCone.hyperplane_separation'` on the finitely generated cone.
* **Strong LP duality and simultaneous primal-dual attainment** (`lp_strong_duality_attained`),
  plus bounded-below primal / bounded-above dual attainment corollaries, complementary slackness
  (`lp_complementary_slackness_iff`), inequality-form LP duality, bridge to `ConicDuality`, and
  Lagrangian saddle-point characterization (`lp_saddlePoint_iff_optimal`).
-/

@[expose] public section

open Filter Finset Matrix Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

section FinitelyGeneratedCone

variable {E J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The conic hull (nonnegative linear span) of a finite family of vectors `v : J → E`. -/
def conicSpan [Fintype J] (v : J → E) : Set E :=
  {x | ∃ c : J → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j, c j • v j = x}

private theorem exists_linearIndependent_sub_conicSpan [Fintype J] (v : J → E) {x : E}
    (hx : x ∈ conicSpan v) :
    ∃ (S : Finset J), LinearIndependent ℝ (fun j : S ↦ v j) ∧
      ∃ c : S → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j : S, c j • v j = x := by
  classical
  have hgen : ∀ (n : ℕ) (S : Finset J), S.card = n →
      (∃ c : S → ℝ, (∀ j, 0 ≤ c j) ∧ ∑ j : S, c j • v j = x) →
      ∃ (T : Finset J), LinearIndependent ℝ (fun j : T ↦ v j) ∧
        ∃ d : T → ℝ, (∀ j, 0 ≤ d j) ∧ ∑ j : T, d j • v j = x := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rintro S rfl ⟨c, hc0, hcsum⟩
      by_cases hli : LinearIndependent ℝ (fun j : S ↦ v j)
      · exact ⟨S, hli, c, hc0, hcsum⟩
      · rw [Fintype.linearIndependent_iff] at hli
        push Not at hli
        obtain ⟨α₀, hα₀sum, j₀, hj₀ne⟩ := hli
        let α : S → ℝ := if 0 < α₀ j₀ then α₀ else -α₀
        have hαsum : ∑ j : S, α j • v j = 0 := by
          by_cases hpos : 0 < α₀ j₀
          · have hEq : α = α₀ := by ext j; simp [α, hpos]
            rw [hEq, hα₀sum]
          · have hEq : α = -α₀ := by ext j; simp [α, hpos]
            rw [hEq]
            simpa [neg_smul, Finset.sum_neg_distrib] using congrArg Neg.neg hα₀sum
        have hj₀pos : 0 < α j₀ := by
          dsimp [α]
          split_ifs with h
          · exact h
          · exact neg_pos.mpr (lt_of_le_of_ne (not_lt.mp h) hj₀ne)
        let P : Finset S := univ.filter (fun j : S ↦ 0 < α j)
        have hPne : P.Nonempty := ⟨j₀, mem_filter.mpr ⟨mem_univ _, hj₀pos⟩⟩
        obtain ⟨jmin, hjmin_mem, hjmin_le⟩ :=
          P.exists_min_image (fun j : S ↦ c j / α j) hPne
        have hjmin_pos : 0 < α jmin := (mem_filter.mp hjmin_mem).2
        let t : ℝ := c jmin / α jmin
        have ht0 : 0 ≤ t := div_nonneg (hc0 jmin) hjmin_pos.le
        let c' : S → ℝ := fun j ↦ c j - t * α j
        have hc'0 (j : S) : 0 ≤ c' j := by
          dsimp [c']
          by_cases hj : 0 < α j
          · have hle := hjmin_le j (mem_filter.mpr ⟨mem_univ _, hj⟩)
            have hmul : t * α j ≤ c j := (le_div_iff₀ hj).mp hle
            linarith
          · have hle : α j ≤ 0 := not_lt.mp hj
            have hneg : 0 ≤ -(t * α j) := neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ht0 hle)
            linarith [hc0 j]
        have hc'min : c' jmin = 0 := by
          dsimp [c', t]
          rw [div_mul_cancel₀ _ hjmin_pos.ne']
          ring
        have hc'sum : ∑ j : S, c' j • v j = x := by
          calc ∑ j : S, (c j - t * α j) • v j
              = ∑ j : S, (c j • v j - t • (α j • v j)) := by
                  refine sum_congr rfl fun j _ ↦ ?_
                  rw [sub_smul, smul_smul]
            _ = (∑ j : S, c j • v j) - t • ∑ j : S, α j • v j := by
                  rw [sum_sub_distrib, smul_sum]
            _ = x := by rw [hcsum, hαsum, smul_zero, sub_zero]
        let S' : Finset J := S.erase jmin.1
        have hcard : S'.card < S.card := card_erase_lt_of_mem jmin.2
        have hsub : ∀ j : S', j.1 ∈ S := fun j ↦ mem_of_mem_erase j.2
        let d : S' → ℝ := fun j ↦ c' ⟨j.1, hsub j⟩
        have hd0 : ∀ j : S', 0 ≤ d j := fun j ↦ hc'0 ⟨j.1, hsub j⟩
        have hdsum : ∑ j : S', d j • v j = x := by
          rw [← hc'sum]
          have hsplit : ∑ j : S, c' j • v j =
              c' jmin • v jmin + ∑ j ∈ (univ : Finset S).erase jmin, c' j • v j :=
            (add_sum_erase univ (fun j : S ↦ c' j • v j) (mem_univ jmin)).symm
          rw [hsplit, hc'min, zero_smul, zero_add]
          refine Finset.sum_bij (fun (j : S') _ ↦ (⟨j.1, hsub j⟩ : S)) ?_ ?_ ?_ ?_
          · intro j _
            rw [mem_erase]
            exact ⟨fun h ↦ (mem_erase.mp j.2).1 (congrArg Subtype.val h), mem_univ _⟩
          · intro j₁ _ j₂ _ h
            exact Subtype.ext (congrArg (fun (x : S) ↦ x.1) h)
          · intro j hj
            rw [mem_erase] at hj
            exact ⟨⟨j.1, mem_erase.mpr ⟨fun h ↦ hj.1 (Subtype.ext h), j.2⟩⟩, mem_univ _, rfl⟩
          · intro j _
            rfl
        exact ih S'.card hcard S' rfl ⟨d, hd0, hdsum⟩
  obtain ⟨c, hc0, hcsum⟩ := hx
  exact hgen Finset.univ.card Finset.univ rfl ⟨fun j ↦ c j.1, fun j ↦ hc0 j.1, by
    simpa only [Finset.univ_eq_attach] using
      (Finset.sum_coe_sort univ fun j ↦ c j • v j).trans hcsum⟩

private theorem isClosed_conicSpan_of_linearIndependent {ι : Type*} [Fintype ι] (w : ι → E)
    (hw : LinearIndependent ℝ w) :
    IsClosed (conicSpan w) := by
  classical
  let L : (ι → ℝ) →ₗ[ℝ] E :=
    { toFun := fun c ↦ ∑ i, c i • w i
      map_add' := fun a b ↦ by simp only [Pi.add_apply, add_smul, sum_add_distrib]
      map_smul' := fun r a ↦ by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        smul_sum, smul_smul] }
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro c hc
    rw [LinearMap.mem_ker] at hc
    ext i
    exact (Fintype.linearIndependent_iff.mp hw) c hc i
  by_cases hι : IsEmpty ι
  · have hsingle : conicSpan w = {0} := by
      ext x
      simp only [conicSpan, mem_ofPred_eq, mem_singleton_iff, univ_eq_empty, sum_empty]
      exact ⟨fun ⟨_, _, h⟩ ↦ h.symm, fun h ↦ ⟨0, fun _ ↦ le_rfl, h.symm⟩⟩
    rw [hsingle]
    exact isClosed_singleton
  have hne : Nonempty ι := not_isEmpty_iff.mp hι
  have hS_ne : (Metric.sphere (0 : ι → ℝ) 1).Nonempty := by
    obtain ⟨i₀⟩ := hne
    refine ⟨Pi.single i₀ 1, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, Pi.norm_single, norm_one]
  have hLcont : Continuous L := LinearMap.continuous_of_finiteDimensional L
  obtain ⟨c₀, hc₀_mem, hc₀_min⟩ :=
    (isCompact_sphere (0 : ι → ℝ) 1).exists_isMinOn hS_ne (hLcont.norm.continuousOn)
  let δ : ℝ := ‖L c₀‖
  have hδpos : 0 < δ := by
    dsimp [δ]
    rw [norm_pos_iff]
    intro hc₀_zero
    have hc₀_eq : c₀ = 0 := hLinj (hc₀_zero.trans (map_zero L).symm)
    rw [Metric.mem_sphere, dist_zero_right, hc₀_eq, norm_zero] at hc₀_mem
    norm_num at hc₀_mem
  have hcoercive (c : ι → ℝ) : δ * ‖c‖ ≤ ‖L c‖ := by
    by_cases hc0 : c = 0
    · simp [hc0]
    · have hnorm : 0 < ‖c‖ := norm_pos_iff.mpr hc0
      have hmem : (‖c‖⁻¹ • c) ∈ Metric.sphere (0 : ι → ℝ) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm.ne']
      have hmin := hc₀_min hmem
      change δ ≤ ‖L (‖c‖⁻¹ • c)‖ at hmin
      rw [map_smul, norm_smul, norm_inv, norm_norm, inv_mul_eq_div, le_div_iff₀ hnorm] at hmin
      exact hmin
  rw [← isSeqClosed_iff_isClosed]
  intro y x hy hlim
  choose c hc0 hcsum using hy
  obtain ⟨R, hR⟩ := (hlim.cauchySeq.isBounded_range).exists_norm_le
  have hc_ball (n : ℕ) : c n ∈ Metric.closedBall (0 : ι → ℝ) (R / δ) := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 := hcoercive (c n)
    have h2 : ‖L (c n)‖ ≤ R := by
      change ‖∑ i, c n i • w i‖ ≤ R
      rw [hcsum n]
      exact hR (y n) (mem_range_self n)
    exact (le_div_iff₀ hδpos).mpr (by linarith)
  obtain ⟨c_lim, _, φ, hφ, hclim⟩ :=
    (isCompact_closedBall (0 : ι → ℝ) (R / δ)).isSeqCompact hc_ball
  refine ⟨c_lim, fun i ↦ ge_of_tendsto' ((continuous_apply i).continuousAt.tendsto.comp hclim)
    (fun n ↦ hc0 (φ n) i), ?_⟩
  have hLlim : Tendsto (fun n ↦ L (c (φ n))) atTop (𝓝 (L c_lim)) :=
    hLcont.continuousAt.tendsto.comp hclim
  have hy_sub : Tendsto (fun n ↦ y (φ n)) atTop (𝓝 x) := hlim.comp hφ.tendsto_atTop
  have hEq : (fun n ↦ L (c (φ n))) = (fun n ↦ y (φ n)) := funext fun n ↦ hcsum (φ n)
  rw [hEq] at hLlim
  exact tendsto_nhds_unique hLlim hy_sub

/-- **Closedness of finitely generated cones.** Every finitely generated pointed cone in a
finite-dimensional real normed space is closed. -/
@[main_result, folklore]
theorem isClosed_conicSpan [Fintype J] (v : J → E) : IsClosed (conicSpan v) := by
  classical
  let K : Finset (Finset J) :=
    univ.filter (fun S : Finset J ↦ LinearIndependent ℝ (fun j : S ↦ v j))
  have hunion : conicSpan v = ⋃ S ∈ K, conicSpan (fun j : S ↦ v j) := by
    ext x
    constructor
    · intro hx
      obtain ⟨S, hli, c, hc0, hcsum⟩ := exists_linearIndependent_sub_conicSpan v hx
      exact mem_biUnion (mem_filter.mpr ⟨mem_univ _, hli⟩) ⟨c, hc0, hcsum⟩
    · intro hx
      rw [mem_iUnion₂] at hx
      obtain ⟨S, _, c, hc0, hcsum⟩ := hx
      refine ⟨fun j ↦ if hj : j ∈ S then c ⟨j, hj⟩ else 0, fun j ↦ ?_, ?_⟩
      · by_cases hj : j ∈ S <;> simp [hj, hc0]
      · rw [← hcsum]
        rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [hj])]
        rw [← Finset.sum_attach S (fun j ↦ (if hj : j ∈ S then c ⟨j, hj⟩ else 0) • v j)]
        refine sum_congr rfl fun j _ ↦ ?_
        simp [j.2]
  rw [hunion]
  exact K.finite_toSet.isClosed_biUnion fun S hS ↦
    isClosed_conicSpan_of_linearIndependent _ (mem_filter.mp hS).2

end FinitelyGeneratedCone

section Farkas

variable {I J : Type*} [Fintype I] [Fintype J]

private def conicSpanProperCone (v : J → EuclideanSpace ℝ I) :
    ProperCone ℝ (EuclideanSpace ℝ I) where
  carrier := conicSpan v
  zero_mem' := ⟨0, fun _ ↦ le_rfl, by simp⟩
  add_mem' := by
    rintro _ _ ⟨c₁, hc₁, rfl⟩ ⟨c₂, hc₂, rfl⟩
    refine ⟨c₁ + c₂, fun j ↦ add_nonneg (hc₁ j) (hc₂ j), ?_⟩
    simp only [Pi.add_apply, add_smul, sum_add_distrib]
  smul_mem' r _ := by
    rintro ⟨c, hc, rfl⟩
    refine ⟨fun j ↦ (r : ℝ) * c j, fun j ↦ mul_nonneg r.2 (hc j), ?_⟩
    rw [smul_sum]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [← smul_smul]
    rfl
  isClosed' := isClosed_conicSpan v

private theorem dotProduct_mulVec_comm (A : Matrix I J ℝ) (x : J → ℝ) (y : I → ℝ) :
    (A *ᵥ x) ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
  simp only [dotProduct, mulVec, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Farkas' lemma (equality form).** A linear system `A x = b, x ≥ 0` is feasible if and only
if every `y` with `Aᵀ y ≥ 0` satisfies `b ⬝ᵥ y ≥ 0` ([farkas1902]). -/
@[main_result, cite farkas1902 "Theorem of Farkas / linear inequalities" (relation := exact)]
theorem farkas_lemma_eq (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b) ↔
      ∀ y : I → ℝ, (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ b ⬝ᵥ y := by
  classical
  constructor
  · rintro ⟨x, hx0, rfl⟩ y hy
    rw [dotProduct_mulVec_comm]
    exact Finset.sum_nonneg fun j _ ↦ mul_nonneg (hy j) (hx0 j)
  · intro hdual
    let v : J → EuclideanSpace ℝ I := fun j ↦ WithLp.toLp 2 (fun i ↦ A i j)
    let C := conicSpanProperCone v
    let b' : EuclideanSpace ℝ I := WithLp.toLp 2 b
    by_contra! hnot
    have hb_not : b' ∉ C := by
      rintro ⟨x, hx0, hxsum⟩
      apply hnot x hx0
      ext i
      have hi := congrArg (fun z : EuclideanSpace ℝ I ↦ z i) hxsum
      simpa [b', v, mulVec, dotProduct, mul_comm] using hi
    obtain ⟨y', hC, hyb⟩ := C.hyperplane_separation' hb_not
    let y : I → ℝ := WithLp.ofLp y'
    have hAy (j : J) : 0 ≤ (Aᵀ *ᵥ y) j := by
      have hvj : v j ∈ (C : Set (EuclideanSpace ℝ I)) := by
        change v j ∈ conicSpan v
        refine ⟨(Pi.single j (1 : ℝ) : J → ℝ), fun k ↦ ?_, by simp [v]⟩
        simp only [Pi.single_apply]
        split_ifs <;> norm_num
      have h := hC (v j) hvj
      simpa [PiLp.inner_apply, v, y, mulVec, dotProduct, mul_comm] using h
    have hby : b ⬝ᵥ y < 0 := by
      simpa [PiLp.inner_apply, b', y, dotProduct, mul_comm] using hyb
    linarith [hdual y hAy]

/-- **Farkas' lemma (inequality form).** A linear inequality system `A x ≤ b, x ≥ 0` is feasible
if and only if every `y ≥ 0` with `Aᵀ y ≥ 0` satisfies `b ⬝ᵥ y ≥ 0`.

This statement differs from [farkas1902] by phrasing the system in one-sided inequality form
`A x ≤ b` with nonnegative dual multipliers `y ≥ 0`. -/
@[main_result, cite farkas1902 "Inequality variant of Farkas' lemma" (relation := adapted)]
theorem farkas_lemma_le (A : Matrix I J ℝ) (b : I → ℝ) :
    (∃ x : J → ℝ, (∀ j, 0 ≤ x j) ∧ A *ᵥ x ≤ b) ↔
      ∀ y : I → ℝ, (∀ i, 0 ≤ y i) → (∀ j, 0 ≤ (Aᵀ *ᵥ y) j) → 0 ≤ b ⬝ᵥ y := by
  classical
  let M : Matrix I (J ⊕ I) ℝ := Matrix.of fun i k ↦ Sum.elim (A i) ((1 : Matrix I I ℝ) i) k
  have hM_mul (z : J ⊕ I → ℝ) :
      M *ᵥ z = A *ᵥ (z ∘ Sum.inl) + (z ∘ Sum.inr) := by
    ext i
    simp [M, mulVec, dotProduct, Fintype.sum_sum_type, one_apply]
  have hMT_mul (y : I → ℝ) :
      Mᵀ *ᵥ y = Sum.elim (Aᵀ *ᵥ y) y := by
    ext k
    rcases k with j | i
    · simp [M, mulVec, dotProduct]
    · simp [M, mulVec, dotProduct, one_apply]
  constructor
  · rintro ⟨x, hx0, hxle⟩ y hy0 hAy
    have hfeas : ∃ z : J ⊕ I → ℝ, (∀ k, 0 ≤ z k) ∧ M *ᵥ z = b := by
      refine ⟨Sum.elim x (b - A *ᵥ x), ?_, ?_⟩
      · rintro (j | i)
        · exact hx0 j
        · exact sub_nonneg.mpr (hxle i)
      · rw [hM_mul]
        ext i
        simp
    have h := (farkas_lemma_eq M b).mp hfeas y (by
      rw [hMT_mul]
      rintro (j | i)
      · exact hAy j
      · exact hy0 i)
    exact h
  · intro hdual
    have hMdual : ∀ y : I → ℝ, (∀ k, 0 ≤ (Mᵀ *ᵥ y) k) → 0 ≤ b ⬝ᵥ y := by
      intro y hy
      rw [hMT_mul] at hy
      exact hdual y (fun i ↦ hy (Sum.inr i)) (fun j ↦ hy (Sum.inl j))
    obtain ⟨z, hz0, hzM⟩ := (farkas_lemma_eq M b).mpr hMdual
    refine ⟨z ∘ Sum.inl, fun j ↦ hz0 (Sum.inl j), fun i ↦ ?_⟩
    have hi := congrFun hzM i
    rw [hM_mul] at hi
    have hs : 0 ≤ z (Sum.inr i) := hz0 (Sum.inr i)
    simp only [Pi.add_apply, Function.comp_apply] at hi
    linarith

end Farkas

section LinearProgram

variable {I J : Type*} [Fintype I] [Fintype J]

/-- Primal feasibility for the standard-form LP `min { c ⬝ᵥ x | x ≥ 0, A *ᵥ x = b }`. -/
def IsLPPrimalFeasible (A : Matrix I J ℝ) (b : I → ℝ) (x : J → ℝ) : Prop :=
  (∀ j, 0 ≤ x j) ∧ A *ᵥ x = b

/-- Dual feasibility for the standard-form LP dual `max { b ⬝ᵥ y | Aᵀ *ᵥ y ≤ c }`. -/
def IsLPDualFeasible (A : Matrix I J ℝ) (c : J → ℝ) (y : I → ℝ) : Prop :=
  ∀ j, (Aᵀ *ᵥ y) j ≤ c j

/-- Primal optimality for the standard-form LP. -/
def IsLPPrimalOptimal (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (x : J → ℝ) : Prop :=
  IsLPPrimalFeasible A b x ∧ ∀ x', IsLPPrimalFeasible A b x' → c ⬝ᵥ x ≤ c ⬝ᵥ x'

/-- Dual optimality for the standard-form LP. -/
def IsLPDualOptimal (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ) (y : I → ℝ) : Prop :=
  IsLPDualFeasible A c y ∧ ∀ y', IsLPDualFeasible A c y' → b ⬝ᵥ y' ≤ b ⬝ᵥ y

/-- **LP weak duality.** Every dual-feasible objective bounds every primal-feasible objective from
below. -/
@[main_result, folklore]
theorem lp_weak_duality {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ} {x : J → ℝ} {y : I → ℝ}
    (hx : IsLPPrimalFeasible A b x) (hy : IsLPDualFeasible A c y) :
    b ⬝ᵥ y ≤ c ⬝ᵥ x := by
  calc b ⬝ᵥ y = (A *ᵥ x) ⬝ᵥ y := by rw [hx.2]
    _ = (Aᵀ *ᵥ y) ⬝ᵥ x := dotProduct_mulVec_comm A x y
    _ ≤ c ⬝ᵥ x := Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy j) (hx.1 j)

/-- **LP complementary slackness.** For a primal-dual feasible pair `(x, y)`, zero duality gap is
equivalent to coordinatewise complementary slackness `x j * (c j - (Aᵀ *ᵥ y) j) = 0`
([dantzig1963], Chapter 6). -/
@[main_result, cite dantzig1963 "Chapter 6, complementary slackness theorem" (relation := exact)]
theorem lp_complementary_slackness_iff {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    {x : J → ℝ} {y : I → ℝ}
    (hx : IsLPPrimalFeasible A b x) (hy : IsLPDualFeasible A c y) :
    c ⬝ᵥ x = b ⬝ᵥ y ↔ ∀ j, x j * (c j - (Aᵀ *ᵥ y) j) = 0 := by
  have hdiff : c ⬝ᵥ x - b ⬝ᵥ y = ∑ j, x j * (c j - (Aᵀ *ᵥ y) j) := by
    have hby : b ⬝ᵥ y = (Aᵀ *ᵥ y) ⬝ᵥ x := by
      rw [← hx.2]
      exact dotProduct_mulVec_comm A x y
    rw [hby]
    simp only [dotProduct, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ ↦ by ring
  have hnonneg : ∀ j ∈ (univ : Finset J), 0 ≤ x j * (c j - (Aᵀ *ᵥ y) j) := fun j _ ↦
    mul_nonneg (hx.1 j) (sub_nonneg.mpr (hy j))
  rw [← sub_eq_zero, hdiff, Finset.sum_eq_zero_iff_of_nonneg hnonneg]
  simp

/-- **Strong LP duality and simultaneous primal-dual attainment** ([gale1951]).
If both the primal and dual linear programs are feasible, then BOTH attain their optima with
equal objective values `c ⬝ᵥ x* = b ⬝ᵥ y*` and complementary slackness. -/
@[main_result, cite gale1951 "Linear programming strong duality theorem" (relation := exact)]
theorem lp_strong_duality_attained {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hx₀ : ∃ x₀, IsLPPrimalFeasible A b x₀) (hy₀ : ∃ y₀, IsLPDualFeasible A c y₀) :
    ∃ (x : J → ℝ) (y : I → ℝ),
      IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c y ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧ ∀ j, x j * (c j - (Aᵀ *ᵥ y) j) = 0 := by
  classical
  let R := I ⊕ J ⊕ Unit
  let C := J ⊕ I ⊕ I ⊕ J ⊕ Unit
  let rowI (i : I) : C → ℝ := Sum.elim (A i) (fun _ ↦ 0)
  let rowJ (j : J) : C → ℝ :=
    Sum.elim (fun _ ↦ 0) (Sum.elim (fun i ↦ A i j)
      (Sum.elim (fun i ↦ -A i j) (Sum.elim (Pi.single j (1 : ℝ)) (fun _ ↦ 0))))
  let rowU : C → ℝ :=
    Sum.elim c (Sum.elim (-b) (Sum.elim b (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))))
  let M : Matrix R C ℝ := Matrix.of (Sum.elim rowI (Sum.elim rowJ (fun _ ↦ rowU)))
  let rhs : R → ℝ := Sum.elim b (Sum.elim c (fun _ ↦ 0))
  have hM_mul (z : C → ℝ) :
      M *ᵥ z =
        let x : J → ℝ := fun j ↦ z (Sum.inl j)
        let yp : I → ℝ := fun i ↦ z (Sum.inr (Sum.inl i))
        let ym : I → ℝ := fun i ↦ z (Sum.inr (Sum.inr (Sum.inl i)))
        let s : J → ℝ := fun j ↦ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
        let t : ℝ := z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
        Sum.elim (A *ᵥ x)
          (Sum.elim (Aᵀ *ᵥ (yp - ym) + s) (fun _ ↦ c ⬝ᵥ x - b ⬝ᵥ (yp - ym) + t)) := by
    dsimp only [R, C]
    ext r
    rcases r with i | j | ⟨⟩
    · dsimp only [M, rowI]
      simp [mulVec, dotProduct, Fintype.sum_sum_type]
    · dsimp only [M, rowJ]
      simp only [mulVec, dotProduct, of_apply, Sum.elim_inr, Sum.elim_inl,
        Fintype.sum_sum_type, zero_mul, sum_const_zero, zero_add, add_zero,
        Pi.add_apply, Pi.sub_apply, transpose_apply, Pi.single_apply,
        ite_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
        mul_sub, neg_mul, sum_neg_distrib, sum_sub_distrib]
      ring
    · dsimp only [M, rowU]
      simp only [mulVec, dotProduct, of_apply, Sum.elim_inr, Fintype.sum_sum_type,
        Fintype.sum_unique, Sum.elim_inl, zero_mul, sum_const_zero,
        Pi.neg_apply, Pi.sub_apply, neg_mul, mul_sub, sum_neg_distrib, sum_sub_distrib]
      ring
  have hMT_mul (w : R → ℝ) :
      Mᵀ *ᵥ w =
        let u : I → ℝ := fun i ↦ w (Sum.inl i)
        let v : J → ℝ := fun j ↦ w (Sum.inr (Sum.inl j))
        let α : ℝ := w (Sum.inr (Sum.inr ()))
        Sum.elim (Aᵀ *ᵥ u + α • c)
          (Sum.elim (A *ᵥ v - α • b)
            (Sum.elim (-A *ᵥ v + α • b) (Sum.elim v (fun _ ↦ α)))) := by
    dsimp only [R, C]
    ext k
    rcases k with j | i | i | j | ⟨⟩
    · dsimp only [M, rowI, rowJ, rowU]
      simp only [mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        zero_mul, sum_const_zero, zero_add, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    · dsimp only [M, rowI, rowJ, rowU]
      simp only [mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        zero_mul, sum_const_zero, zero_add, Pi.add_apply, Pi.neg_apply, Pi.smul_apply,
        smul_eq_mul, neg_mul, mul_comm, sub_eq_add_neg]
    · dsimp only [M, rowI, rowJ, rowU]
      simp only [mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        zero_mul, sum_const_zero, zero_add, neg_mul, sum_neg_distrib, Matrix.neg_apply,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    · dsimp only [M, rowI, rowJ, rowU]
      simp only [mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, sum_const_zero, zero_add,
        add_zero, Pi.single_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte]
    · dsimp only [M, rowI, rowJ, rowU]
      simp only [mulVec, dotProduct, transpose_apply, of_apply,
        Fintype.sum_sum_type, Fintype.sum_unique, Sum.elim_inl, Sum.elim_inr,
        zero_mul, sum_const_zero, zero_add, one_mul]
  have hfeas : ∃ z : C → ℝ, (∀ k, 0 ≤ z k) ∧ M *ᵥ z = rhs := by
    rw [farkas_lemma_eq]
    intro w hw
    rw [hMT_mul] at hw
    let u : I → ℝ := fun i ↦ w (Sum.inl i)
    let v : J → ℝ := fun j ↦ w (Sum.inr (Sum.inl j))
    let α : ℝ := w (Sum.inr (Sum.inr ()))
    have h1 (j : J) : 0 ≤ (Aᵀ *ᵥ u) j + α * c j := by
      simpa [u, v, α, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hw (Sum.inl j)
    have h2 (i : I) : 0 ≤ (A *ᵥ v) i - α * b i := by
      simpa [u, v, α, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] using hw (Sum.inr (Sum.inl i))
    have h3 (i : I) : 0 ≤ -(A *ᵥ v) i + α * b i := by
      simpa [u, v, α, Pi.add_apply, neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul] using
        hw (Sum.inr (Sum.inr (Sum.inl i)))
    have hAv : A *ᵥ v = α • b := by
      ext i
      rw [Pi.smul_apply, smul_eq_mul]
      linarith [h2 i, h3 i]
    have hv : ∀ j, 0 ≤ v j := fun j ↦ hw (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    have hα : 0 ≤ α := hw (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    have htarget : rhs ⬝ᵥ w = b ⬝ᵥ u + c ⬝ᵥ v := by
      dsimp only [rhs, R]
      simp [dotProduct, Fintype.sum_sum_type, u, v]
    rw [htarget]
    rcases hα.eq_or_lt with hα0 | hαpos
    · have hα' : α = 0 := hα0.symm
      rw [hα', zero_smul] at hAv
      obtain ⟨x₀, hx₀p⟩ := hx₀
      obtain ⟨y₀, hy₀d⟩ := hy₀
      have hbu : 0 ≤ b ⬝ᵥ u := by
        have h : 0 ≤ ∑ j : J, (Aᵀ *ᵥ u) j * x₀ j :=
          Finset.sum_nonneg fun j _ ↦ mul_nonneg (by simpa [hα'] using h1 j) (hx₀p.1 j)
        have hdot : (Aᵀ *ᵥ u) ⬝ᵥ x₀ = b ⬝ᵥ u := by
          rw [← hx₀p.2]
          exact (dotProduct_mulVec_comm A x₀ u).symm
        change 0 ≤ (Aᵀ *ᵥ u) ⬝ᵥ x₀ at h
        rwa [hdot] at h
      have hcv : 0 ≤ c ⬝ᵥ v := by
        have h : (Aᵀ *ᵥ y₀) ⬝ᵥ v ≤ c ⬝ᵥ v :=
          Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_right (hy₀d j) (hv j)
        have hdot : (Aᵀ *ᵥ y₀) ⬝ᵥ v = 0 := by
          rw [← dotProduct_mulVec_comm A v y₀, hAv]
          simp
        linarith
      linarith
    · let x' : J → ℝ := α⁻¹ • v
      let y' : I → ℝ := -(α⁻¹ • u)
      have hx' : IsLPPrimalFeasible A b x' := by
        refine ⟨fun j ↦ mul_nonneg (inv_nonneg.mpr hαpos.le) (hv j), ?_⟩
        rw [mulVec_smul, hAv, smul_smul, inv_mul_cancel₀ hαpos.ne', one_smul]
      have hy' : IsLPDualFeasible A c y' := fun j ↦ by
        have h : (Aᵀ *ᵥ y') j = -(α⁻¹ * (Aᵀ *ᵥ u) j) := by
          simp [y', mulVec_neg, mulVec_smul]
        rw [h]
        have hdiv : 0 ≤ α⁻¹ * ((Aᵀ *ᵥ u) j + α * c j) :=
          mul_nonneg (inv_nonneg.mpr hαpos.le) (h1 j)
        have hmul : α⁻¹ * (α * c j) = c j := by
          rw [← mul_assoc, inv_mul_cancel₀ hαpos.ne', one_mul]
        linarith
      have hweak := lp_weak_duality hx' hy'
      have hby' : b ⬝ᵥ y' = -(α⁻¹ * (b ⬝ᵥ u)) := by
        simp [y', dotProduct_neg, dotProduct_smul, smul_eq_mul]
      have hcx' : c ⬝ᵥ x' = α⁻¹ * (c ⬝ᵥ v) := by
        simp [x', dotProduct_smul, smul_eq_mul]
      rw [hby', hcx'] at hweak
      have hsum : 0 ≤ α⁻¹ * (b ⬝ᵥ u + c ⬝ᵥ v) := by linarith
      exact nonneg_of_mul_nonneg_right hsum (inv_pos.mpr hαpos)
  obtain ⟨z, hz0, hzM⟩ := hfeas
  rw [hM_mul] at hzM
  let x : J → ℝ := fun j ↦ z (Sum.inl j)
  let y : I → ℝ := fun i ↦ z (Sum.inr (Sum.inl i)) - z (Sum.inr (Sum.inr (Sum.inl i)))
  have hx_feas : IsLPPrimalFeasible A b x := by
    refine ⟨fun j ↦ hz0 (Sum.inl j), ?_⟩
    ext i
    simpa [rhs, x] using congrFun hzM (Sum.inl i)
  have hy_feas : IsLPDualFeasible A c y := fun j ↦ by
    have hj := congrFun hzM (Sum.inr (Sum.inl j))
    have hs : 0 ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) :=
      hz0 (Sum.inr (Sum.inr (Sum.inr (Sum.inl j))))
    simp only [Sum.elim_inr, Sum.elim_inl, Pi.add_apply, rhs] at hj
    change (Aᵀ *ᵥ y) j + z (Sum.inr (Sum.inr (Sum.inr (Sum.inl j)))) = c j at hj
    linarith
  have hgap : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
    have h0 := congrFun hzM (Sum.inr (Sum.inr ()))
    have ht : 0 ≤ z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) :=
      hz0 (Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    simp only [Sum.elim_inr, rhs] at h0
    change c ⬝ᵥ x - b ⬝ᵥ y + z (Sum.inr (Sum.inr (Sum.inr (Sum.inr ())))) = 0 at h0
    linarith
  have heq : c ⬝ᵥ x = b ⬝ᵥ y := le_antisymm hgap (lp_weak_duality hx_feas hy_feas)
  refine ⟨x, y, ⟨hx_feas, fun x' hx' ↦ heq ▸ lp_weak_duality hx' hy_feas⟩,
    ⟨hy_feas, fun y' hy' ↦ heq ▸ lp_weak_duality hx_feas hy'⟩,
    heq, (lp_complementary_slackness_iff hx_feas hy_feas).mp heq⟩

/-- **Primal-bounded LP strong duality** ([gale1951]). If the primal LP is feasible and bounded
below, then the dual LP is feasible and both optima are attained with equal objective values. -/
@[main_result, cite gale1951 "LP attainment for bounded feasible programs" (relation := exact)]
theorem lp_strong_duality_of_primal_boundedBelow {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hx₀ : ∃ x₀, IsLPPrimalFeasible A b x₀)
    (hbd : ∃ M : ℝ, ∀ x, IsLPPrimalFeasible A b x → M ≤ c ⬝ᵥ x) :
    ∃ (x : J → ℝ) (y : I → ℝ),
      IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  classical
  have hy₀ : ∃ y₀, IsLPDualFeasible A c y₀ := by
    let N : Matrix J (I ⊕ I ⊕ J) ℝ := Matrix.of fun j ↦
      Sum.elim (fun i ↦ A i j) (Sum.elim (fun i ↦ -A i j) (Pi.single j (1 : ℝ)))
    have hN_mul (z : I ⊕ I ⊕ J → ℝ) :
        N *ᵥ z = Aᵀ *ᵥ ((z ∘ Sum.inl) - (z ∘ Sum.inr ∘ Sum.inl)) + (z ∘ Sum.inr ∘ Sum.inr) := by
      ext j
      simp only [N, mulVec, dotProduct, transpose_apply, of_apply, Pi.add_apply, Pi.sub_apply,
        Function.comp_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
        Pi.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte, neg_mul, mul_sub, Finset.sum_neg_distrib, Finset.sum_sub_distrib]
      ring
    have hNT_mul (d : J → ℝ) : Nᵀ *ᵥ d = Sum.elim (A *ᵥ d) (Sum.elim (-A *ᵥ d) d) := by
      ext k
      rcases k with i | i | j
      · simp [N, mulVec, dotProduct]
      · simp [N, mulVec, dotProduct, mul_comm]
      · simp [N, mulVec, dotProduct, Pi.single_apply]
    suffices h : ∃ z : I ⊕ I ⊕ J → ℝ, (∀ k, 0 ≤ z k) ∧ N *ᵥ z = c by
      obtain ⟨z, hz0, hzc⟩ := h
      rw [hN_mul] at hzc
      refine ⟨(z ∘ Sum.inl) - (z ∘ Sum.inr ∘ Sum.inl), fun j ↦ ?_⟩
      have hj := congrFun hzc j
      have hs : 0 ≤ z (Sum.inr (Sum.inr j)) := hz0 (Sum.inr (Sum.inr j))
      simp only [Pi.add_apply, Function.comp_apply] at hj
      linarith
    rw [farkas_lemma_eq]
    intro d hd
    rw [hNT_mul] at hd
    have hAd0 : A *ᵥ d = 0 := by
      ext i
      have h1 : 0 ≤ (A *ᵥ d) i := hd (Sum.inl i)
      have h2 : 0 ≤ (-A *ᵥ d) i := hd (Sum.inr (Sum.inl i))
      rw [neg_mulVec, Pi.neg_apply] at h2
      exact le_antisymm (neg_nonneg.mp h2) h1
    have hd0 : ∀ j, 0 ≤ d j := fun j ↦ hd (Sum.inr (Sum.inr j))
    by_contra! hcd
    obtain ⟨x₀, hx₀p⟩ := hx₀
    obtain ⟨M, hM⟩ := hbd
    let t : ℝ := (|c ⬝ᵥ x₀ - M| + 1) / (-(c ⬝ᵥ d))
    have ht : 0 ≤ t := by
      have : 0 < -(c ⬝ᵥ d) := by linarith
      positivity
    have hx_ray : IsLPPrimalFeasible A b (x₀ + t • d) := by
      refine ⟨fun j ↦ add_nonneg (hx₀p.1 j) (mul_nonneg ht (hd0 j)), ?_⟩
      rw [mulVec_add, mulVec_smul, hAd0, smul_zero, add_zero, hx₀p.2]
    have hbd_ray := hM (x₀ + t • d) hx_ray
    rw [dotProduct_add, dotProduct_smul, smul_eq_mul] at hbd_ray
    have htd : t * (c ⬝ᵥ d) = -(|c ⬝ᵥ x₀ - M| + 1) := by
      dsimp [t]
      field_simp [hcd.ne]
    linarith [le_abs_self (c ⬝ᵥ x₀ - M)]
  obtain ⟨x, y, hx, hy, heq, _⟩ := lp_strong_duality_attained hx₀ hy₀
  exact ⟨x, y, hx, hy, heq⟩

/-- **Dual-bounded LP strong duality** ([gale1951]). If the dual LP is feasible and bounded
above, then the primal LP is feasible and both optima are attained with equal objective values. -/
@[main_result, cite gale1951 "LP attainment for bounded dual programs" (relation := exact)]
theorem lp_strong_duality_of_dual_boundedAbove {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hy₀ : ∃ y₀, IsLPDualFeasible A c y₀)
    (hbd : ∃ M : ℝ, ∀ y, IsLPDualFeasible A c y → b ⬝ᵥ y ≤ M) :
    ∃ (x : J → ℝ) (y : I → ℝ),
      IsLPPrimalOptimal A b c x ∧ IsLPDualOptimal A b c y ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  have hx₀ : ∃ x₀, IsLPPrimalFeasible A b x₀ := by
    simp only [IsLPPrimalFeasible]
    rw [farkas_lemma_eq]
    intro d hd
    by_contra! hbd_lt
    obtain ⟨y₀, hy₀d⟩ := hy₀
    obtain ⟨M, hM⟩ := hbd
    let t : ℝ := (|M - b ⬝ᵥ y₀| + 1) / (-(b ⬝ᵥ d))
    have ht : 0 ≤ t := by
      have : 0 < -(b ⬝ᵥ d) := by linarith
      positivity
    have hy_ray : IsLPDualFeasible A c (y₀ - t • d) := fun j ↦ by
      rw [mulVec_sub, mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      linarith [hy₀d j, mul_nonneg ht (hd j)]
    have hbd_ray := hM (y₀ - t • d) hy_ray
    rw [dotProduct_sub, dotProduct_smul, smul_eq_mul] at hbd_ray
    have htd : t * (b ⬝ᵥ d) = -(|M - b ⬝ᵥ y₀| + 1) := by
      dsimp [t]
      field_simp [hbd_lt.ne]
    linarith [le_abs_self (M - b ⬝ᵥ y₀)]
  obtain ⟨x, y, hx, hy, heq, _⟩ := lp_strong_duality_attained hx₀ hy₀
  exact ⟨x, y, hx, hy, heq⟩

/-- **Inequality-form LP strong duality** ([dantzig1963], Chapter 6). For
`min { c ⬝ᵥ x | x ≥ 0, A *ᵥ x ≥ b }` and dual `max { b ⬝ᵥ y | y ≥ 0, Aᵀ *ᵥ y ≤ c }`, mutual
feasibility implies attained optima with zero duality gap and both primal and dual complementary
slackness. -/
@[main_result, cite dantzig1963 "Chapter 6, symmetric inequality LP duality" (relation := exact)]
theorem lpIneq_strong_duality_attained {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hx₀ : ∃ x₀ : J → ℝ, (∀ j, 0 ≤ x₀ j) ∧ ∀ i, b i ≤ (A *ᵥ x₀) i)
    (hy₀ : ∃ y₀ : I → ℝ, (∀ i, 0 ≤ y₀ i) ∧ ∀ j, (Aᵀ *ᵥ y₀) j ≤ c j) :
    ∃ (x : J → ℝ) (y : I → ℝ),
      ((∀ j, 0 ≤ x j) ∧ ∀ i, b i ≤ (A *ᵥ x) i) ∧
      ((∀ i, 0 ≤ y i) ∧ ∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧
      c ⬝ᵥ x = b ⬝ᵥ y ∧
      (∀ j, x j * (c j - (Aᵀ *ᵥ y) j) = 0) ∧
      (∀ i, y i * ((A *ᵥ x) i - b i) = 0) := by
  classical
  let A' : Matrix I (J ⊕ I) ℝ := Matrix.of fun i k ↦ Sum.elim (A i) (-(1 : Matrix I I ℝ) i) k
  let c' : J ⊕ I → ℝ := Sum.elim c (fun _ ↦ 0)
  have hA'_mul (z : J ⊕ I → ℝ) : A' *ᵥ z = A *ᵥ (z ∘ Sum.inl) - (z ∘ Sum.inr) := by
    ext i
    simp [A', mulVec, dotProduct, Fintype.sum_sum_type, one_apply, sub_eq_add_neg]
  have hA'T_mul (y : I → ℝ) : A'ᵀ *ᵥ y = Sum.elim (Aᵀ *ᵥ y) (-y) := by
    ext k
    rcases k with j | i
    · simp [A', mulVec, dotProduct]
    · simp [A', mulVec, dotProduct, one_apply]
  have hx₀' : ∃ z₀, IsLPPrimalFeasible A' b z₀ := by
    obtain ⟨x₀, hx₀0, hx₀ge⟩ := hx₀
    refine ⟨Sum.elim x₀ (A *ᵥ x₀ - b), ?_, ?_⟩
    · rintro (j | i)
      · exact hx₀0 j
      · exact sub_nonneg.mpr (hx₀ge i)
    · rw [hA'_mul]
      ext i
      simp
  have hy₀' : ∃ y₀', IsLPDualFeasible A' c' y₀' := by
    obtain ⟨y₀, hy₀0, hy₀le⟩ := hy₀
    refine ⟨y₀, ?_⟩
    dsimp only [IsLPDualFeasible]
    rw [hA'T_mul]
    rintro (j | i)
    · exact hy₀le j
    · simp [c', hy₀0 i]
  obtain ⟨z, y, hz_opt, hy_opt, heq, hcs⟩ := lp_strong_duality_attained hx₀' hy₀'
  let x : J → ℝ := z ∘ Sum.inl
  let s : I → ℝ := z ∘ Sum.inr
  have hx0 : ∀ j, 0 ≤ x j := fun j ↦ hz_opt.1.1 (Sum.inl j)
  have hs0 : ∀ i, 0 ≤ s i := fun i ↦ hz_opt.1.1 (Sum.inr i)
  have hAx : A *ᵥ x - s = b := by simpa [hA'_mul, x, s] using hz_opt.1.2
  have hAx_ge : ∀ i, b i ≤ (A *ᵥ x) i := fun i ↦ by
    have := congrFun hAx i
    simp only [Pi.sub_apply] at this
    linarith [hs0 i]
  have hy_feas : (∀ i, 0 ≤ y i) ∧ ∀ j, (Aᵀ *ᵥ y) j ≤ c j := by
    have h := hy_opt.1
    dsimp only [IsLPDualFeasible] at h
    rw [hA'T_mul] at h
    exact ⟨fun i ↦ by simpa [c'] using h (Sum.inr i), fun j ↦ h (Sum.inl j)⟩
  have hcx_eq : c' ⬝ᵥ z = c ⬝ᵥ x := by
    simp [c', x, dotProduct, Fintype.sum_sum_type]
  rw [hcx_eq] at heq
  refine ⟨x, y, ⟨hx0, hAx_ge⟩, hy_feas, heq,
    fun j ↦ by simpa [c', x, hA'T_mul] using hcs (Sum.inl j),
    fun i ↦ ?_⟩
  have hs_eq : s i = (A *ᵥ x) i - b i := by
    have := congrFun hAx i
    simp only [Pi.sub_apply] at this
    linarith
  have hcsi := hcs (Sum.inr i)
  rw [hA'T_mul] at hcsi
  change s i * (0 - (-y i)) = 0 at hcsi
  rw [hs_eq] at hcsi
  simpa [mul_comm] using hcsi

/-- **Bridge from standard-form LP to conic duality** on `EuclideanSpace ℝ J` and
`EuclideanSpace ℝ I`. -/
theorem lp_to_conic_strong_duality {A : Matrix I J ℝ} {b : I → ℝ} {c : J → ℝ}
    (hx₀ : ∃ x₀, IsLPPrimalFeasible A b x₀) (hy₀ : ∃ y₀, IsLPDualFeasible A c y₀) :
    let AL : EuclideanSpace ℝ J →L[ℝ] EuclideanSpace ℝ I :=
      LinearMap.toContinuousLinearMap
        { toFun := fun x ↦ WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)
          map_add' := fun u v ↦ by ext i; simp [mulVec_add]
          map_smul' := fun r u ↦ by ext i; simp [mulVec_smul] }
    ∃ (x : EuclideanSpace ℝ J) (y : EuclideanSpace ℝ I),
      IsConicPrimalOptimal (nonnegOrthantCone J) AL (WithLp.toLp 2 b) (WithLp.toLp 2 c) x ∧
      IsConicDualOptimal (nonnegOrthantCone J) AL (WithLp.toLp 2 b) (WithLp.toLp 2 c) y ∧
      ⟪WithLp.toLp 2 c, x⟫_ℝ = ⟪WithLp.toLp 2 b, y⟫_ℝ := by
  intro AL
  obtain ⟨x, y, hx_opt, hy_opt, heq, _⟩ := lp_strong_duality_attained hx₀ hy₀
  let x' : EuclideanSpace ℝ J := WithLp.toLp 2 x
  let y' : EuclideanSpace ℝ I := WithLp.toLp 2 y
  have hAL_adj (v : EuclideanSpace ℝ I) :
      AL.adjoint v = WithLp.toLp 2 (Aᵀ *ᵥ WithLp.ofLp v) := by
    apply ext_inner_left ℝ
    intro u
    rw [AL.adjoint_inner_right]
    simp only [AL, PiLp.inner_apply, RCLike.inner_apply, conj_trivial,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
    change ∑ i, v i * (A *ᵥ WithLp.ofLp u) i = ∑ j, (Aᵀ *ᵥ WithLp.ofLp v) j * u j
    have hdot : (A *ᵥ WithLp.ofLp u) ⬝ᵥ WithLp.ofLp v =
        WithLp.ofLp u ⬝ᵥ (Aᵀ *ᵥ WithLp.ofLp v) := by
      rw [dotProduct_mulVec_comm, dotProduct_comm]
    simpa [dotProduct, mul_comm] using hdot
  have hx'_feas : IsConicPrimalFeasible (nonnegOrthantCone J) AL (WithLp.toLp 2 b) x' :=
    ⟨hx_opt.1.1, by ext i; simpa [AL, x'] using congrFun hx_opt.1.2 i⟩
  have hy'_feas : IsConicDualFeasible (nonnegOrthantCone J) AL (WithLp.toLp 2 c) y' := by
    rw [IsConicDualFeasible, isSelfDualCone_nonnegOrthantCone J, mem_nonnegOrthantCone, hAL_adj]
    intro j
    change 0 ≤ c j - (Aᵀ *ᵥ y) j
    exact sub_nonneg.mpr (hy_opt.1 j)
  have hinner : ⟪WithLp.toLp 2 c, x'⟫_ℝ = ⟪WithLp.toLp 2 b, y'⟫_ℝ := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm, x', y'] using heq
  have hcs : ⟪x', WithLp.toLp 2 c - AL.adjoint y'⟫_ℝ = 0 :=
    (conic_complementary_slackness hx'_feas hy'_feas).mp hinner
  obtain ⟨hpo, hdo⟩ := conic_optimal_of_complementary_slackness hx'_feas hy'_feas hcs
  exact ⟨x', y', hpo, hdo, hinner⟩

/-- **Lagrangian saddle-point characterization for LP.** A nonnegative pair `(x, y)` is a saddle
point of `c ⬝ᵥ x + y ⬝ᵥ (b - A *ᵥ x)` on `{x | 0 ≤ x} × {y | 0 ≤ y}` (inequality LP) if and
only if it solves the symmetric primal-dual inequality LP pair. -/
@[main_result, folklore]
theorem lp_saddlePoint_iff_optimal (A : Matrix I J ℝ) (b : I → ℝ) (c : J → ℝ)
    (x : J → ℝ) (y : I → ℝ) (hx0 : ∀ j, 0 ≤ x j) (hy0 : ∀ i, 0 ≤ y i) :
    IsSaddlePointOn {u | ∀ j, 0 ≤ u j} {v | ∀ i, 0 ≤ v i}
        (fun u v ↦ c ⬝ᵥ u + v ⬝ᵥ (b - A *ᵥ u)) x y ↔
      (∀ i, b i ≤ (A *ᵥ x) i) ∧ (∀ j, (Aᵀ *ᵥ y) j ≤ c j) ∧ c ⬝ᵥ x = b ⬝ᵥ y := by
  classical
  have hL (u : J → ℝ) (v : I → ℝ) :
      c ⬝ᵥ u + v ⬝ᵥ (b - A *ᵥ u) = b ⬝ᵥ v + (c - Aᵀ *ᵥ v) ⬝ᵥ u := by
    have h1 : v ⬝ᵥ (A *ᵥ u) = (Aᵀ *ᵥ v) ⬝ᵥ u := by
      rw [dotProduct_comm, dotProduct_mulVec_comm]
    simp only [dotProduct_sub, sub_dotProduct, h1, dotProduct_comm v b]
    ring
  constructor
  · intro hsad
    have hpr : ∀ i, b i ≤ (A *ᵥ x) i := by
      intro i
      by_contra! hlt
      have h := hsad x hx0 (y + Pi.single i 1) (fun k ↦ by
        by_cases hk : k = i
        · subst hk; simp; linarith [hy0 k]
        · simp [hk, hy0 k])
      dsimp only at h
      simp only [add_dotProduct] at h
      have hs : (Pi.single i (1 : ℝ)) ⬝ᵥ (b - A *ᵥ x) = b i - (A *ᵥ x) i := by
        simp [dotProduct, Pi.single_apply]
      linarith
    have hdu : ∀ j, (Aᵀ *ᵥ y) j ≤ c j := by
      intro j
      by_contra! hlt
      have h := hsad (x + Pi.single j 1) (fun k ↦ by
        by_cases hk : k = j
        · subst hk; simp; linarith [hx0 k]
        · simp [hk, hx0 k]) y hy0
      dsimp only at h
      rw [hL, hL] at h
      have hs : (c - Aᵀ *ᵥ y) ⬝ᵥ (Pi.single j (1 : ℝ)) = c j - (Aᵀ *ᵥ y) j := by
        simp [dotProduct, Pi.single_apply]
      rw [dotProduct_add, hs] at h
      linarith
    have hgap1 : c ⬝ᵥ x ≤ b ⬝ᵥ y := by
      have h := hsad x hx0 0 (fun _ ↦ le_rfl)
      dsimp only at h
      simp only [zero_dotProduct, add_zero] at h
      have h0x := hsad 0 (fun _ ↦ le_rfl) y hy0
      dsimp only at h0x
      rw [hL, hL] at h0x
      simp only [dotProduct_zero, add_zero] at h0x
      linarith [hL x y]
    have hgap2 : b ⬝ᵥ y ≤ c ⬝ᵥ x := by
      have hx_nonneg : 0 ≤ (c - Aᵀ *ᵥ y) ⬝ᵥ x :=
        Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hdu j)) (hx0 j)
      have hy_nonpos : y ⬝ᵥ (b - A *ᵥ x) ≤ 0 :=
        Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hy0 i) (sub_nonpos.mpr (hpr i))
      linarith [hL x y]
    exact ⟨hpr, hdu, le_antisymm hgap1 hgap2⟩
  · rintro ⟨hpr, hdu, heq⟩ u hu v hv
    have h1 : v ⬝ᵥ (b - A *ᵥ x) ≤ 0 :=
      Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hv i) (sub_nonpos.mpr (hpr i))
    have h2 : 0 ≤ (c - Aᵀ *ᵥ y) ⬝ᵥ u :=
      Finset.sum_nonneg fun j _ ↦ mul_nonneg (sub_nonneg.mpr (hdu j)) (hu j)
    dsimp only
    rw [hL u y]
    linarith

end LinearProgram

end OptimizationDynamics.ConvexDuality
