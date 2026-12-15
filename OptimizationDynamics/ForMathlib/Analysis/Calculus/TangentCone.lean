/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/TangentConeCalculus.lean in
Google DeepMind formal-papers, commit 6fbdced1be1cb1154052f19f5ca64052e32dc819
(see [paperlib2026k]); project license Apache-2.0.
The distance approximation proof is selected from InnerTangentCone.lean at the same
revision (see [paperlib2026l]); its explicit copyright notice is retained above.
Changes: reuse pinned mathlib's existing `posTangentConeAt` abbreviation for
`tangentConeAt ℝ≥0`, direct product proof without TauCeti, selected calculus,
Lean/mathlib v4.34.1 and provenance. No tangent-cone definition is introduced.
-/

module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Calculus.TangentCone.Seq
import Mathlib.Analysis.Calculus.TangentCone.Real
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import OptimizationDynamics.Meta.Provenance

/-!
# Calculus for the existing nonnegative-real contingent cone

Closedness, positive-step sequences, finite unions and products, linear transports,
intervals and finite boxes, radial closure formulas for convex sets, and qualified
intersection with closed subspaces. The cone is exactly mathlib's existing
`tangentConeAt ℝ≥0` (also abbreviated there as `posTangentConeAt`).
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace OptimizationDynamics.VariationalAnalysis

/-! ### Sequential positive-step characterizations and cone structure -/

section ConeStructure

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]

/-- The positive tangent cone `posTangentConeAt S x` is always closed. -/
theorem isClosed_posTangentConeAt (S : Set E) (x : E) : IsClosed (posTangentConeAt S x) := by
  rw [posTangentConeAt, tangentConeAt_eq_biInter_closure]
  exact isClosed_biInter fun _ _ ↦ isClosed_closure

/-- The positive tangent cone is invariant under simultaneous translation of the set and base
point. -/
theorem posTangentConeAt_translate (S : Set E) (x a : E) :
    posTangentConeAt ((· + a) '' S) (x + a) = posTangentConeAt S x := by
  have hpre : (x + a + ·) ⁻¹' ((· + a) '' S) = (x + ·) ⁻¹' S := by
    ext d
    simp only [mem_preimage, mem_image]
    constructor
    · rintro ⟨y, hy, hya⟩
      have : y = x + d := by
        have h1 : y + a = (x + d) + a := by rw [hya]; abel
        exact add_right_cancel h1
      rwa [← this]
    · intro hd
      exact ⟨x + d, hd, by abel⟩
  simp only [posTangentConeAt, tangentConeAt_eq_biInter_closure, hpre]

/-- Translating a set `S` by `x` shifts its positive tangent cone at `0` to `x`. -/
theorem posTangentConeAt_add_left (S : Set E) (x : E) :
    posTangentConeAt ((x + ·) '' S) x = posTangentConeAt S 0 := by
  have hfun : (fun y : E ↦ x + y) = (· + x) := funext fun y ↦ add_comm x y
  simpa only [hfun, zero_add] using posTangentConeAt_translate S 0 x

/-- The positive tangent cone is positively homogeneous: scaling a tangent vector by any
nonnegative real preserves membership. -/
theorem smul_mem_posTangentConeAt [ContinuousConstSMul ℝ E] {S : Set E} {x v : E}
    (hv : v ∈ posTangentConeAt S x) {c : ℝ} (hc : 0 ≤ c) :
    c • v ∈ posTangentConeAt S x := by
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, r, d, hd₀, hds, hrd⟩
  let c' : ℝ≥0 := ⟨c, hc⟩
  refine mem_tangentConeAt_of_seq l (fun n ↦ c' * r n) d hd₀ hds ?_
  have hlim : Tendsto (fun n ↦ c • (r n • d n)) l (𝓝 (c • v)) :=
    (continuous_const_smul c).tendsto v |>.comp hrd
  refine hlim.congr fun n ↦ ?_
  rw [NNReal.smul_def, NNReal.smul_def, NNReal.coe_mul, mul_smul]
  rfl

/-- Every point of `S` has `0` in its positive tangent cone. -/
theorem zero_mem_posTangentConeAt_of_mem [ContinuousAdd E] {S : Set E} {x : E} (hx : x ∈ S) :
    (0 : E) ∈ posTangentConeAt S x :=
  zero_mem_tangentConeAt (subset_closure hx)

/-- If a curve `ξ : ℝ → E` stays in `S` for small positive times and its right-hand secant
`t⁻¹ • (ξ t - x)` tends to `v` along `𝓝[>] 0`, then `v ∈ posTangentConeAt S x`. -/
theorem mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi [ContinuousSMul ℝ E]
    {S : Set E} {x v : E} {ξ : ℝ → E}
    (hS : ∀ᶠ t in 𝓝[>] (0 : ℝ), ξ t ∈ S)
    (hv : Tendsto (fun t : ℝ ↦ t⁻¹ • (ξ t - x)) (𝓝[>] 0) (𝓝 v)) :
    v ∈ posTangentConeAt S x := by
  refine mem_tangentConeAt_of_seq (𝓝[>] (0 : ℝ))
    (fun t ↦ Real.toNNReal t⁻¹) (fun t ↦ ξ t - x) ?_ ?_ ?_
  · have ht0 : Tendsto (fun t : ℝ ↦ t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    have hmul :
        Tendsto (fun t : ℝ ↦ t • (t⁻¹ • (ξ t - x))) (𝓝[>] 0) (𝓝 (0 : E)) := by
      simpa only [zero_smul] using ht0.smul hv
    refine hmul.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  · filter_upwards [hS] with t ht
    simpa only [add_sub_cancel] using ht
  · refine hv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp [NNReal.smul_def, Real.coe_toNNReal _ (inv_nonneg.mpr ht.le)]

/-- The positive tangent cone at `x` to a translated closed positively homogeneous cone
`(x + ·) '' C` equals `C`. -/
theorem posTangentConeAt_cone_eq [ContinuousSMul ℝ E] {C : Set E} (hC : IsClosed C)
    (hcone : ∀ c : ℝ, 0 ≤ c → ∀ v ∈ C, c • v ∈ C) (x : E) :
    posTangentConeAt ((x + ·) '' C) x = C := by
  rw [posTangentConeAt_add_left]
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, r, d, -, hdC, hrd⟩
    refine hC.mem_of_tendsto hrd (hdC.mono fun n hn ↦ ?_)
    rw [zero_add] at hn
    simpa only [NNReal.smul_def] using hcone (r n : ℝ) (r n).coe_nonneg (d n) hn
  · refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ≥0)) (c := id)
      (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) (Eventually.of_forall fun t ↦ ?_)
    rw [zero_add, NNReal.smul_def]
    exact hcone (t : ℝ) t.coe_nonneg v hv

end ConeStructure

section Sequential

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Sequential positive-step characterization of `posTangentConeAt S x` in a real seminormed
space: `v ∈ posTangentConeAt S x` iff there exist `h_n > 0` with `h_n → 0` and `w_n → v` such
that `x + h_n • w_n ∈ S` eventually. -/
theorem mem_posTangentConeAt_iff_exists_seq_pos_eventually {S : Set E} {x v : E} :
    v ∈ posTangentConeAt S x ↔
      ∃ (h : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 v) ∧ (∀ᶠ n in atTop, x + h n • w n ∈ S) := by
  constructor
  · intro hv
    by_cases hv0 : ‖v‖ = 0
    · have hx : x ∈ closure S := mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩
      have hex : ∀ n : ℕ, ∃ y ∈ S, ‖y - x‖ < (1 / ((n : ℝ) + 1)) ^ 2 := fun n ↦ by
        rcases Metric.mem_closure_iff.mp hx ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity) with
          ⟨y, hyS, hy⟩
        exact ⟨y, hyS, by simpa [dist_eq_norm'] using hy⟩
      choose y hyS hy using hex
      let h : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
      let w : ℕ → E := fun n ↦ ((n : ℝ) + 1) • (y n - x)
      refine ⟨h, w, fun n ↦ by positivity, tendsto_one_div_add_atTop_nhds_zero_nat, ?_, ?_⟩
      · have hw0 : Tendsto w atTop (𝓝 (0 : E)) := by
          rw [tendsto_zero_iff_norm_tendsto_zero]
          refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
            tendsto_one_div_add_atTop_nhds_zero_nat
          have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
          calc
            ‖w n‖ = ((n : ℝ) + 1) * ‖y n - x‖ := by
              simp [w, norm_smul, Real.norm_of_nonneg hn.le]
            _ ≤ ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) ^ 2 := by
              gcongr; exact (hy n).le
            _ = 1 / ((n : ℝ) + 1) := by field_simp
        rw [tendsto_iff_norm_sub_tendsto_zero]
        refine squeeze_zero (fun n ↦ norm_nonneg _) (fun n ↦ ?_)
          (tendsto_zero_iff_norm_tendsto_zero.mp hw0)
        calc
          ‖w n - v‖ ≤ ‖w n‖ + ‖v‖ := norm_sub_le _ _
          _ = ‖w n‖ := by rw [hv0, add_zero]
      · refine Eventually.of_forall fun n ↦ ?_
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        have hhw : h n • w n = y n - x := by
          simp only [h, w, smul_smul, one_div, inv_mul_cancel₀ hn, one_smul]
        simpa [hhw] using hyS n
    · have hvpos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv0)
      rcases mem_tangentConeAt_iff_exists_seq.mp hv with ⟨c, d, hd₀, hds, hcd⟩
      have hcd_norm : Tendsto (fun n ↦ (c n : ℝ) * ‖d n‖) atTop (𝓝 ‖v‖) := by
        simpa [NNReal.smul_def, norm_smul, Real.norm_of_nonneg (c _).coe_nonneg] using hcd.norm
      have hc_pos : ∀ᶠ n in atTop, 0 < c n := by
        filter_upwards [hcd_norm.eventually (Ioi_mem_nhds hvpos)] with n hn
        by_contra hle
        have hcz : (c n : ℝ) = 0 := by
          have : c n = 0 := le_antisymm (le_of_not_gt hle) bot_le
          simp [this]
        rw [hcz, zero_mul] at hn
        exact lt_irrefl 0 hn
      have hinv : Tendsto (fun n ↦ ((c n : ℝ))⁻¹) atTop (𝓝 (0 : ℝ)) := by
        have hdiv :
            Tendsto (fun n ↦ ‖d n‖ / ((c n : ℝ) * ‖d n‖)) atTop (𝓝 (0 / ‖v‖)) :=
          (tendsto_zero_iff_norm_tendsto_zero.mp hd₀).div hcd_norm hv0
        rw [zero_div] at hdiv
        refine hdiv.congr' ?_
        filter_upwards [hcd_norm.eventually (Ioi_mem_nhds hvpos)] with n hn
        have hdne : ‖d n‖ ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at hn
          exact lt_irrefl 0 hn
        field_simp [hdne]
      classical
      let h : ℕ → ℝ := fun n ↦ if 0 < c n then ((c n : ℝ))⁻¹ else 1 / ((n : ℝ) + 1)
      let w : ℕ → E := fun n ↦ (h n)⁻¹ • d n
      have hhpos : ∀ n, 0 < h n := fun n ↦ by
        dsimp only [h]
        split_ifs with hcn
        · exact inv_pos.mpr (NNReal.coe_pos.mpr hcn)
        · positivity
      refine ⟨h, w, hhpos, ?_, ?_, ?_⟩
      · refine hinv.congr' ?_
        filter_upwards [hc_pos] with n hcn
        simp [h, hcn]
      · refine hcd.congr' ?_
        filter_upwards [hc_pos] with n hcn
        simp [w, h, hcn, NNReal.smul_def]
      · filter_upwards [hds] with n hn
        have hhw : h n • w n = d n := by
          simp only [w, smul_smul, mul_inv_cancel₀ (hhpos n).ne', one_smul]
        simpa [hhw] using hn
  · rintro ⟨h, w, hhpos, hh₀, hw, hS⟩
    refine mem_tangentConeAt_of_seq atTop
      (fun n ↦ (⟨(h n)⁻¹, inv_nonneg.mpr (hhpos n).le⟩ : ℝ≥0))
      (fun n ↦ h n • w n) ?_ hS ?_
    · simpa only [zero_smul] using hh₀.smul hw
    · refine hw.congr fun n ↦ ?_
      change w n = ((h n)⁻¹ : ℝ) • (h n • w n)
      rw [smul_smul, inv_mul_cancel₀ (hhpos n).ne', one_smul]

/-- Sequential positive-step characterization of `posTangentConeAt S x` with membership
`x + h n • w n ∈ S` holding for every `n : ℕ`.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem mem_posTangentConeAt_iff_exists_seq_pos {S : Set E} {x v : E} :
    v ∈ posTangentConeAt S x ↔
      ∃ (h : ℕ → ℝ) (w : ℕ → E), (∀ n, 0 < h n) ∧ Tendsto h atTop (𝓝 0) ∧
        Tendsto w atTop (𝓝 v) ∧ (∀ n, x + h n • w n ∈ S) := by
  rw [mem_posTangentConeAt_iff_exists_seq_pos_eventually]
  constructor
  · rintro ⟨h, w, hhpos, hh₀, hw, hS⟩
    rcases eventually_atTop.mp hS with ⟨N, hN⟩
    exact ⟨fun n ↦ h (n + N), fun n ↦ w (n + N), fun n ↦ hhpos (n + N),
      hh₀.comp (tendsto_add_atTop_nat N), hw.comp (tendsto_add_atTop_nat N),
      fun n ↦ hN (n + N) (Nat.le_add_left N n)⟩
  · rintro ⟨h, w, hhpos, hh₀, hw, hS⟩
    exact ⟨h, w, hhpos, hh₀, hw, Eventually.of_forall hS⟩

end Sequential

/-! ### Set-operation calculus for `posTangentConeAt` -/

section SetOperations

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F]

/-- The positive tangent cone of a binary union is the union of the positive tangent cones.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_union (A B : Set E) (x : E) :
    posTangentConeAt (A ∪ B) x = posTangentConeAt A x ∪ posTangentConeAt B x := by
  refine Subset.antisymm (fun v hv ↦ ?_)
    (union_subset (tangentConeAt_mono subset_union_left)
      (tangentConeAt_mono subset_union_right))
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, c, d, hd₀, hds, hcd⟩
  rcases frequently_or_distrib.mp hds.frequently with hA | hB
  · exact Or.inl (mem_tangentConeAt_of_frequently l c d hd₀ hA hcd)
  · exact Or.inr (mem_tangentConeAt_of_frequently l c d hd₀ hB hcd)

/-- If `x ∉ closure S`, then `posTangentConeAt S x` is empty. -/
theorem posTangentConeAt_of_notMem_closure [ContinuousAdd E] {S : Set E} {x : E}
    (hx : x ∉ closure S) : posTangentConeAt S x = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  exact fun v hv ↦ hx (mem_closure_of_nonempty_tangentConeAt ⟨v, hv⟩)

/-- A set `B` whose closure misses `x` does not affect the positive tangent cone of `A ∪ B` at
`x`. -/
theorem posTangentConeAt_union_eq_left [ContinuousAdd E] {A B : Set E} {x : E}
    (hx : x ∉ closure B) : posTangentConeAt (A ∪ B) x = posTangentConeAt A x := by
  rw [posTangentConeAt_union, posTangentConeAt_of_notMem_closure hx, union_empty]

/-- A set `A` whose closure misses `x` does not affect the positive tangent cone of `A ∪ B` at
`x`. -/
theorem posTangentConeAt_union_eq_right [ContinuousAdd E] {A B : Set E} {x : E}
    (hx : x ∉ closure A) : posTangentConeAt (A ∪ B) x = posTangentConeAt B x := by
  rw [posTangentConeAt_union, posTangentConeAt_of_notMem_closure hx, empty_union]

/-- The positive tangent cone of an intersection is contained in the intersection of the positive
tangent cones. -/
theorem posTangentConeAt_inter_subset (A B : Set E) (x : E) :
    posTangentConeAt (A ∩ B) x ⊆ posTangentConeAt A x ∩ posTangentConeAt B x :=
  subset_inter (tangentConeAt_mono inter_subset_left)
    (tangentConeAt_mono inter_subset_right)

/-- The positive tangent cone of a Cartesian product is contained in the product of the positive
tangent cones. -/
theorem posTangentConeAt_prod_subset (A : Set E) (B : Set F) (x : E) (y : F) :
    posTangentConeAt (A ×ˢ B) (x, y) ⊆ posTangentConeAt A x ×ˢ posTangentConeAt B y :=
by
  intro v hv
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, c, d, hd₀, hds, hcd⟩
  constructor
  · refine mem_tangentConeAt_of_seq l c (fun n ↦ (d n).1)
      ((continuous_fst.tendsto (0 : E × F)).comp hd₀) (hds.mono fun _ h ↦ h.1) ?_
    exact (continuous_fst.tendsto v).comp hcd
  · refine mem_tangentConeAt_of_seq l c (fun n ↦ (d n).2)
      ((continuous_snd.tendsto (0 : E × F)).comp hd₀) (hds.mono fun _ h ↦ h.2) ?_
    exact (continuous_snd.tendsto v).comp hcd

/-- A continuous linear map sends the positive tangent cone of `S` at `x` into the positive tangent
cone of `L '' S` at `L x`. -/
theorem image_posTangentConeAt_subset (L : E →L[ℝ] F) (S : Set E) (x : E) :
    L '' posTangentConeAt S x ⊆ posTangentConeAt (L '' S) (L x) := by
  rintro _ ⟨v, hv, rfl⟩
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, c, d, hd₀, hds, hcd⟩
  refine mem_tangentConeAt_of_seq l c (fun n ↦ L (d n)) ?_ ?_ ?_
  · simpa only [Function.comp_def, map_zero] using (L.continuous.tendsto 0).comp hd₀
  · exact hds.mono fun n hn ↦ ⟨x + d n, hn, L.map_add x (d n)⟩
  · have hlim : Tendsto (fun n ↦ L (c n • d n)) l (𝓝 (L v)) :=
      (L.continuous.tendsto v).comp hcd
    refine hlim.congr fun n ↦ ?_
    simp only [NNReal.smul_def, L.map_smul]

/-- Continuous linear equivalences preserve positive tangent cones under preimage.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_preimage_continuousLinearEquiv (e : E ≃L[ℝ] F) (S : Set F) (x : E) :
    posTangentConeAt (e ⁻¹' S) x = e ⁻¹' posTangentConeAt S (e x) := by
  refine Subset.antisymm (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · have h1 : e v ∈ posTangentConeAt ((e : E →L[ℝ] F) '' (e ⁻¹' S)) (e x) :=
      image_posTangentConeAt_subset (e : E →L[ℝ] F) (e ⁻¹' S) x (mem_image_of_mem _ hv)
    exact tangentConeAt_mono (image_preimage_subset e S) h1
  · have h1 : e.symm (e v) ∈ posTangentConeAt ((e.symm : F →L[ℝ] E) '' S) (e.symm (e x)) :=
      image_posTangentConeAt_subset (e.symm : F →L[ℝ] E) S (e x) (mem_image_of_mem _ hv)
    have himg : (e.symm : F →L[ℝ] E) '' S = e ⁻¹' S :=
      congr_fun (Set.image_eq_preimage_of_inverse e.apply_symm_apply e.symm_apply_apply) S
    rw [ContinuousLinearEquiv.symm_apply_apply, ContinuousLinearEquiv.symm_apply_apply, himg] at h1
    exact h1

/-- The positive tangent cone to a closed real submodule at any of its points is the submodule
itself. -/
theorem posTangentConeAt_submodule_of_isClosed [ContinuousSMul ℝ E]
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) {x : E} (hx : x ∈ M) :
    posTangentConeAt (M : Set E) x = M := by
  have htr : (x + ·) '' (M : Set E) = (M : Set E) := by
    ext y
    constructor
    · rintro ⟨m, hm, rfl⟩
      exact M.add_mem hx hm
    · intro hy
      exact ⟨y - x, M.sub_mem hy hx, add_sub_cancel x y⟩
  conv_lhs => rw [← htr]
  exact posTangentConeAt_cone_eq hM (fun c _ v hv ↦ M.smul_mem c hv) x

end SetOperations

/-! ### Closed intervals and finite product boxes -/

section IntervalAndBox

private lemma mem_posTangentConeAt_of_exists_Icc_add_smul {E : Type*} [AddCommGroup E]
    [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E] {S : Set E} {x v : E}
    (h : ∃ ε > (0 : ℝ), ∀ t ∈ Set.Icc (0 : ℝ) ε, x + t • v ∈ S) :
    v ∈ posTangentConeAt S x := by
  rcases h with ⟨ε, hε, hmem⟩
  refine mem_tangentConeAt_of_add_smul_mem (l := 𝓝[>] (0 : ℝ≥0)) (c := id)
    (tendsto_id'.mpr (nhdsGT_le_nhdsNE 0)) ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ≥0) < ⟨ε, hε.le⟩ from hε)] with t ht
  exact hmem (t : ℝ) ⟨t.coe_nonneg, ht.2.le⟩

private lemma exists_pos_forall_Icc_add_smul_mem_Icc {a b x v : ℝ} (hx : x ∈ Set.Icc a b)
    (hlo : x = a → 0 ≤ v) (hhi : x = b → v ≤ 0) :
    ∃ ε > (0 : ℝ), ∀ h ∈ Set.Icc (0 : ℝ) ε, x + h • v ∈ Set.Icc a b := by
  have h1 : ∃ ε₁ > (0 : ℝ), ∀ h ∈ Set.Icc (0 : ℝ) ε₁, a ≤ x + h * v := by
    by_cases hv : 0 ≤ v
    · exact ⟨1, one_pos, fun h hh ↦ by nlinarith [hx.1, hh.1]⟩
    · push Not at hv
      have hxa : a < x := lt_of_le_of_ne hx.1 fun heq ↦ not_lt_of_ge (hlo heq.symm) hv
      refine ⟨(x - a) / (-v), div_pos (sub_pos.mpr hxa) (neg_pos.mpr hv), fun h hh ↦ ?_⟩
      have hmul : h * (-v) ≤ x - a := (le_div_iff₀ (neg_pos.mpr hv)).mp hh.2
      linarith
  have h2 : ∃ ε₂ > (0 : ℝ), ∀ h ∈ Set.Icc (0 : ℝ) ε₂, x + h * v ≤ b := by
    by_cases hv : v ≤ 0
    · exact ⟨1, one_pos, fun h hh ↦ by nlinarith [hx.2, hh.1]⟩
    · push Not at hv
      have hxb : x < b := lt_of_le_of_ne hx.2 fun heq ↦ not_lt_of_ge (hhi heq) hv
      refine ⟨(b - x) / v, div_pos (sub_pos.mpr hxb) hv, fun h hh ↦ ?_⟩
      have hmul : h * v ≤ b - x := (le_div_iff₀ hv).mp hh.2
      linarith
  rcases h1 with ⟨ε₁, hε₁, hlo'⟩
  rcases h2 with ⟨ε₂, hε₂, hhi'⟩
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun h hh ↦ ?_⟩
  exact ⟨hlo' h ⟨hh.1, hh.2.trans (min_le_left _ _)⟩,
    hhi' h ⟨hh.1, hh.2.trans (min_le_right _ _)⟩⟩

/-- Exact characterization of the positive tangent cone to a closed real interval `Set.Icc a b` at
a point `x ∈ Set.Icc a b`.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem mem_posTangentConeAt_Icc_iff {a b x v : ℝ} (hx : x ∈ Set.Icc a b) :
    v ∈ posTangentConeAt (Set.Icc a b) x ↔ (x = a → 0 ≤ v) ∧ (x = b → v ≤ 0) := by
  constructor
  · intro hv
    rcases mem_posTangentConeAt_iff_exists_seq_pos.mp hv with ⟨h, w, hhpos, -, hw, hmem⟩
    refine ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩
    · refine isClosed_Ici.mem_of_tendsto hw (Eventually.of_forall fun n ↦ ?_)
      have h1 : a ≤ a + h n * w n := by simpa [hxa] using (hmem n).1
      exact nonneg_of_mul_nonneg_right (by linarith) (hhpos n)
    · refine isClosed_Iic.mem_of_tendsto hw (Eventually.of_forall fun n ↦ ?_)
      have h2 : b + h n * w n ≤ b := by simpa [hxb] using (hmem n).2
      exact nonpos_of_mul_nonpos_right (by linarith) (hhpos n)
  · rintro ⟨hlo, hhi⟩
    exact mem_posTangentConeAt_of_exists_Icc_add_smul
      (exists_pos_forall_Icc_add_smul_mem_Icc hx hlo hhi)

/-- At an interior point of `Set.Icc a b`, the positive tangent cone is all of `ℝ`. -/
theorem posTangentConeAt_Icc_of_mem_Ioo {a b x : ℝ} (hx : x ∈ Set.Ioo a b) :
    posTangentConeAt (Set.Icc a b) x = Set.univ := by
  ext v
  simp [mem_posTangentConeAt_Icc_iff (Ioo_subset_Icc_self hx), hx.1.ne', hx.2.ne]

/-- At the left endpoint of a nondegenerate interval `Set.Icc a b` (`a < b`), the positive tangent
cone is `Set.Ici 0`. -/
theorem posTangentConeAt_Icc_left {a b : ℝ} (hab : a < b) :
    posTangentConeAt (Set.Icc a b) a = Set.Ici 0 := by
  ext v
  simp [mem_posTangentConeAt_Icc_iff (left_mem_Icc.mpr hab.le), hab.ne]

/-- At the right endpoint of a nondegenerate interval `Set.Icc a b` (`a < b`), the positive tangent
cone is `Set.Iic 0`. -/
theorem posTangentConeAt_Icc_right {a b : ℝ} (hab : a < b) :
    posTangentConeAt (Set.Icc a b) b = Set.Iic 0 := by
  ext v
  simp [mem_posTangentConeAt_Icc_iff (right_mem_Icc.mpr hab.le), hab.ne']

/-- At a degenerate interval `Set.Icc a b` with `a = b`, the positive tangent cone is `{0}`. -/
theorem posTangentConeAt_Icc_singleton {a b : ℝ} (hab : a = b) :
    posTangentConeAt (Set.Icc a b) a = {0} := by
  subst hab
  ext v
  rw [mem_posTangentConeAt_Icc_iff (left_mem_Icc.mpr le_rfl)]
  simp only [true_imp_iff, mem_singleton_iff, le_antisymm_iff]
  exact and_comm

variable {ι : Type*} [Finite ι]

private lemma exists_pos_forall_Icc_add_smul_mem_pi_Icc {a b x v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
    (hv : ∀ i, (x i = a i → 0 ≤ v i) ∧ (x i = b i → v i ≤ 0)) :
    ∃ ε > (0 : ℝ), ∀ h ∈ Set.Icc (0 : ℝ) ε,
      x + h • v ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
  have := Fintype.ofFinite ι
  have hcoord : ∀ i, ∃ ε > (0 : ℝ),
      ∀ h ∈ Set.Icc (0 : ℝ) ε, x i + h • v i ∈ Set.Icc (a i) (b i) :=
    fun i ↦ exists_pos_forall_Icc_add_smul_mem_Icc (hx i (mem_univ i)) (hv i).1 (hv i).2
  choose ε hε_pos hε using hcoord
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' hne ε, (Finset.lt_inf'_iff hne).mpr fun i _ ↦ hε_pos i,
      fun h hh i _ ↦ ?_⟩
    exact hε i h ⟨hh.1, hh.2.trans (Finset.inf'_le ε (Finset.mem_univ i))⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun h _ i _ ↦ ?_⟩
    exact absurd (Finset.mem_univ i) (by simp [hne])

/-- The positive tangent cone to a finite product box `Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))`
splits as the product of the coordinatewise positive tangent cones.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_pi_Icc {a b x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :
    posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x =
      Set.univ.pi fun i ↦ posTangentConeAt (Set.Icc (a i) (b i)) (x i) := by
  ext v
  constructor
  · intro hv i _
    have hproj : v i ∈ posTangentConeAt
        ((ContinuousLinearMap.proj (R := ℝ) i) ''
          (Set.univ.pi fun j ↦ Set.Icc (a j) (b j))) (x i) :=
      image_posTangentConeAt_subset (ContinuousLinearMap.proj (R := ℝ) i) _ x
        (mem_image_of_mem _ hv)
    refine tangentConeAt_mono ?_ hproj
    rintro _ ⟨y, hy, rfl⟩
    exact hy i (mem_univ i)
  · intro hv
    have hcoord : ∀ i, (x i = a i → 0 ≤ v i) ∧ (x i = b i → v i ≤ 0) :=
      fun i ↦ (mem_posTangentConeAt_Icc_iff (hx i (mem_univ i))).mp (hv i (mem_univ i))
    exact mem_posTangentConeAt_of_exists_Icc_add_smul
      (exists_pos_forall_Icc_add_smul_mem_pi_Icc hx hcoord)

/-- Coordinatewise sign characterization of the positive tangent cone to a finite product box. -/
theorem mem_posTangentConeAt_pi_Icc_iff {a b x v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :
    v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x ↔
      ∀ i, (x i = a i → 0 ≤ v i) ∧ (x i = b i → v i ≤ 0) := by
  rw [posTangentConeAt_pi_Icc hx, mem_univ_pi]
  exact forall_congr' fun i ↦ mem_posTangentConeAt_Icc_iff (hx i (mem_univ i))

/-- For a finite product box, tangent directions coincide with feasible straight-line directions
staying inside the box on some nondegenerate interval `[0, ε]`. -/
theorem mem_posTangentConeAt_pi_Icc_iff_eventually_add_smul_mem {a b x v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :
    v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x ↔
      ∃ ε > (0 : ℝ), ∀ h ∈ Set.Icc (0 : ℝ) ε,
        x + h • v ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i) := by
  constructor
  · intro hv
    exact exists_pos_forall_Icc_add_smul_mem_pi_Icc hx
      ((mem_posTangentConeAt_pi_Icc_iff hx).mp hv)
  · exact mem_posTangentConeAt_of_exists_Icc_add_smul

/-- The positive tangent cone to a finite product box is closed under componentwise infimum `⊓`.
-/
theorem inf_mem_posTangentConeAt_pi_Icc {a b x u v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
    (hu : u ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x)
    (hv : v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x) :
    u ⊓ v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x := by
  rw [mem_posTangentConeAt_pi_Icc_iff hx] at hu hv ⊢
  intro i
  exact ⟨fun hxa ↦ le_min ((hu i).1 hxa) ((hv i).1 hxa),
    fun hxb ↦ min_le_of_left_le ((hu i).2 hxb)⟩

/-- The positive tangent cone to a finite product box is closed under componentwise supremum `⊔`.
-/
theorem sup_mem_posTangentConeAt_pi_Icc {a b x u v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
    (hu : u ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x)
    (hv : v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x) :
    u ⊔ v ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x := by
  rw [mem_posTangentConeAt_pi_Icc_iff hx] at hu hv ⊢
  intro i
  exact ⟨fun hxa ↦ le_max_of_le_left ((hu i).1 hxa),
    fun hxb ↦ max_le ((hu i).2 hxb) ((hv i).2 hxb)⟩

/-- Interior characterization for a finite product box
`Set.univ.pi (fun i ↦ Set.Icc (a i) (b i))`. -/
theorem mem_interior_pi_Icc_iff {a b x : ι → ℝ} :
    x ∈ interior (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) ↔
      ∀ i, a i < x i ∧ x i < b i := by
  rw [interior_pi_set Set.finite_univ, mem_univ_pi]
  simp only [interior_Icc, mem_Ioo]

/-- Interior characterization for the positive tangent cone to a finite product box. -/
theorem mem_interior_posTangentConeAt_pi_Icc_iff {a b x v : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :
    v ∈ interior (posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x) ↔
      ∀ i, (x i = a i → 0 < v i) ∧ (x i = b i → v i < 0) := by
  rw [posTangentConeAt_pi_Icc hx, interior_pi_set Set.finite_univ, mem_univ_pi]
  refine forall_congr' fun i ↦ ?_
  have hxi : x i ∈ Set.Icc (a i) (b i) := hx i (mem_univ i)
  rcases eq_or_lt_of_le (hxi.1.trans hxi.2) with hab | hab
  · have hxa : x i = a i := le_antisymm (hab ▸ hxi.2) hxi.1
    rw [hxa, posTangentConeAt_Icc_singleton hab, interior_singleton, mem_empty_iff_false, false_iff]
    rintro ⟨h1, h2⟩
    exact lt_asymm (h1 rfl) (h2 hab)
  · by_cases hxa : x i = a i
    · rw [hxa, posTangentConeAt_Icc_left hab, interior_Ici]
      simp [hab.ne]
    · by_cases hxb : x i = b i
      · rw [hxb, posTangentConeAt_Icc_right hab, interior_Iic]
        simp [hab.ne']
      · have hoo : x i ∈ Set.Ioo (a i) (b i) :=
          ⟨lt_of_le_of_ne hxi.1 (Ne.symm hxa), lt_of_le_of_ne hxi.2 hxb⟩
        rw [posTangentConeAt_Icc_of_mem_Ioo hoo, interior_univ]
        simp [hxa, hxb]

/-- The positive tangent cone to a finite product box equals `Set.univ` iff `x` lies in the
interior of the box. -/
theorem posTangentConeAt_pi_Icc_eq_univ_iff {a b x : ι → ℝ}
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) :
    posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x = Set.univ ↔
      x ∈ interior (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) := by
  rw [eq_univ_iff_forall, mem_interior_pi_Icc_iff]
  simp_rw [mem_posTangentConeAt_pi_Icc_iff hx]
  constructor
  · intro hall i
    have hxi := hx i (mem_univ i)
    refine ⟨lt_of_le_of_ne hxi.1 fun hax ↦ ?_, lt_of_le_of_ne hxi.2 fun hxb ↦ ?_⟩
    · have h := (hall (fun _ ↦ -1) i).1 hax.symm
      linarith
    · have h := (hall (fun _ ↦ 1) i).2 hxb
      linarith
  · intro hint v i
    exact ⟨fun hxa ↦ absurd hxa (hint i).1.ne', fun hxb ↦ absurd hxb (hint i).2.ne⟩

/-- Lower-boundary clipping preserves box tangent cone membership and sandwiches the clipped
vector between `v` and an upper tangent vector `u`. -/
theorem mem_posTangentConeAt_pi_Icc_clip_lower {a b x u v : ι → ℝ}
    [∀ i, Decidable (x i = a i)]
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
    (hu : u ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x) (hvu : v ≤ u) :
    (fun i ↦ if x i = a i then max 0 (v i) else v i) ∈
        posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x ∧
      v ≤ (fun i ↦ if x i = a i then max 0 (v i) else v i) ∧
      (fun i ↦ if x i = a i then max 0 (v i) else v i) ≤ u := by
  rw [mem_posTangentConeAt_pi_Icc_iff hx] at hu
  have hle_u : (fun i ↦ if x i = a i then max 0 (v i) else v i) ≤ u := fun i ↦ by
    dsimp only
    split_ifs with hxa
    · exact max_le ((hu i).1 hxa) (hvu i)
    · exact hvu i
  refine ⟨(mem_posTangentConeAt_pi_Icc_iff hx).mpr fun i ↦ ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩,
    fun i ↦ ?_, hle_u⟩
  · simp [hxa]
  · exact (hle_u i).trans ((hu i).2 hxb)
  · dsimp only
    split_ifs
    · exact le_max_right 0 (v i)
    · exact le_rfl

/-- Upper-boundary clipping preserves box tangent cone membership and sandwiches the clipped
vector between a lower tangent vector `u` and `v`. -/
theorem mem_posTangentConeAt_pi_Icc_clip_upper {a b x u v : ι → ℝ}
    [∀ i, Decidable (x i = b i)]
    (hx : x ∈ Set.univ.pi fun i ↦ Set.Icc (a i) (b i))
    (hu : u ∈ posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x) (huv : u ≤ v) :
    (fun i ↦ if x i = b i then min 0 (v i) else v i) ∈
        posTangentConeAt (Set.univ.pi fun i ↦ Set.Icc (a i) (b i)) x ∧
      u ≤ (fun i ↦ if x i = b i then min 0 (v i) else v i) ∧
      (fun i ↦ if x i = b i then min 0 (v i) else v i) ≤ v := by
  rw [mem_posTangentConeAt_pi_Icc_iff hx] at hu
  have hu_le : u ≤ (fun i ↦ if x i = b i then min 0 (v i) else v i) := fun i ↦ by
    dsimp only
    split_ifs with hxb
    · exact le_min ((hu i).2 hxb) (huv i)
    · exact huv i
  refine ⟨(mem_posTangentConeAt_pi_Icc_iff hx).mpr fun i ↦ ⟨fun hxa ↦ ?_, fun hxb ↦ ?_⟩,
    hu_le, fun i ↦ ?_⟩
  · exact ((hu i).1 hxa).trans (hu_le i)
  · simp [hxb]
  · dsimp only
    split_ifs
    · exact min_le_right 0 (v i)
    · exact le_rfl

end IntervalAndBox

/-! ### Convex tangent cone calculus -/

section ConvexCalculus

variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
  [AddCommGroup F] [Module ℝ F] [TopologicalSpace F] [ContinuousSMul ℝ F]

/-- Every chord `y - x` between two points of a convex set lies in its positive tangent cone at
`x`. -/
theorem sub_mem_posTangentConeAt_of_convex {S : Set E} (hS : Convex ℝ S)
    {x y : E} (hx : x ∈ S) (hy : y ∈ S) : y - x ∈ posTangentConeAt S x :=
  sub_mem_posTangentConeAt_of_openSegment_subset (hS.openSegment_subset hx hy)

/-- For a convex set `S` and `x ∈ S`, `posTangentConeAt S x` equals the closure of the radial cone
`{t • (y - x) | t ≥ 0, y ∈ S}`.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_eq_closure_cone_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) :
    posTangentConeAt S x =
      closure {v | ∃ t : ℝ, 0 ≤ t ∧ ∃ y ∈ S, v = t • (y - x)} := by
  refine Subset.antisymm (fun v hv ↦ ?_) (closure_minimal ?_ (isClosed_posTangentConeAt S x))
  · rcases exists_fun_of_mem_tangentConeAt hv with ⟨_, l, hl, c, d, -, hds, hcd⟩
    refine mem_closure_of_tendsto hcd (hds.mono fun n hn ↦ ?_)
    exact ⟨(c n : ℝ), (c n).coe_nonneg, x + d n, hn, by simp [NNReal.smul_def]⟩
  · rintro _ ⟨t, ht, y, hy, rfl⟩
    exact smul_mem_posTangentConeAt (sub_mem_posTangentConeAt_of_convex hS hx hy) ht

/-- For a convex set `S` with `x ∈ S` and a continuous linear map `L`, the positive tangent cone
of `L '' S` at `L x` equals the closure of `L '' posTangentConeAt S x`.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_image_linear_of_convex {S : Set E} (hS : Convex ℝ S)
    {x : E} (hx : x ∈ S) (L : E →L[ℝ] F) :
    posTangentConeAt (L '' S) (L x) = closure (L '' posTangentConeAt S x) := by
  refine Subset.antisymm ?_
    (closure_minimal (image_posTangentConeAt_subset L S x) (isClosed_posTangentConeAt (L '' S) _))
  have hconv : Convex ℝ (L '' S) := hS.linear_image L.toLinearMap
  rw [posTangentConeAt_eq_closure_cone_of_convex hconv (mem_image_of_mem L hx)]
  refine closure_mono ?_
  rintro _ ⟨t, ht, _, ⟨y, hy, rfl⟩, rfl⟩
  refine ⟨t • (y - x),
    smul_mem_posTangentConeAt (sub_mem_posTangentConeAt_of_convex hS hx hy) ht, ?_⟩
  simp [L.map_smul, L.map_sub]

end ConvexCalculus

section ConvexSubmoduleInter

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- If `S` is convex, `M` is a closed linear subspace with `x ∈ M`, and `interior S ∩ M` is
nonempty, then `posTangentConeAt (S ∩ M) x = posTangentConeAt S x ∩ M`.

This port differs from [paperlib2026k] in pinned Lean/mathlib v4.34.1 imports and
provenance integration; the cone remains mathlib's existing `tangentConeAt ℝ≥0`.
-/
@[main_result, cite paperlib2026k (relation := adapted)]
theorem posTangentConeAt_inter_submodule_of_convex {S : Set E} (hS : Convex ℝ S)
    (M : Submodule ℝ E) (hM : IsClosed (M : Set E)) {x : E} (hxM : x ∈ M)
    (hint : (interior S ∩ (M : Set E)).Nonempty) :
    posTangentConeAt (S ∩ (M : Set E)) x = posTangentConeAt S x ∩ (M : Set E) := by
  refine Subset.antisymm ?_ fun v ⟨hvS, hvM⟩ ↦ ?_
  · calc
      posTangentConeAt (S ∩ (M : Set E)) x
        ⊆ posTangentConeAt S x ∩ posTangentConeAt (M : Set E) x :=
          posTangentConeAt_inter_subset S (M : Set E) x
      _ = posTangentConeAt S x ∩ (M : Set E) := by
          rw [posTangentConeAt_submodule_of_isClosed M hM hxM]
  · rcases hint with ⟨z₀, hz₀_int, hz₀M⟩
    rcases Metric.isOpen_iff.mp isOpen_interior z₀ hz₀_int with ⟨r, hr, hball⟩
    have hballS : Metric.ball z₀ r ⊆ S := hball.trans interior_subset
    rcases mem_posTangentConeAt_iff_exists_seq_pos_eventually.mp hvS with
      ⟨h, w, hhpos, hh₀, hw, hmemS⟩
    have hpert : ∀ ε : ℝ, 0 < ε →
        v + ε • (z₀ - x) ∈ posTangentConeAt (S ∩ (M : Set E)) x := by
      intro ε hε
      let τ : ℕ → ℝ := fun n ↦ h n / (1 + h n * ε)
      have hτ_pos : ∀ n, 0 < τ n := fun n ↦ by
        have h1 : 0 < h n := hhpos n
        positivity
      have hτ₀ : Tendsto τ atTop (𝓝 (0 : ℝ)) := by
        have hden : Tendsto (fun n ↦ 1 + h n * ε) atTop (𝓝 (1 + 0 * ε)) :=
          tendsto_const_nhds.add (hh₀.mul tendsto_const_nhds)
        have hdiv : Tendsto (fun n ↦ h n / (1 + h n * ε)) atTop (𝓝 (0 / (1 + 0 * ε))) :=
          hh₀.div hden (by norm_num)
        rw [zero_mul, add_zero, zero_div] at hdiv
        exact hdiv
      refine (mem_posTangentConeAt_iff_exists_seq_pos_eventually).mpr
        ⟨τ, fun _ ↦ v + ε • (z₀ - x), hτ_pos, hτ₀, tendsto_const_nhds, ?_⟩
      have hclose : ∀ᶠ n in atTop, ‖v - w n‖ < ε * r := by
        have hdist : Tendsto (fun n ↦ ‖v - w n‖) atTop (𝓝 (0 : ℝ)) := by
          have := tendsto_iff_norm_sub_tendsto_zero.mp hw
          exact this.congr fun n ↦ norm_sub_rev (w n) v
        exact hdist.eventually (Iio_mem_nhds (mul_pos hε hr))
      filter_upwards [hmemS, hclose] with n hnS hnclose
      have hden_pos : 0 < 1 + h n * ε := by
        have h1 : 0 < h n := hhpos n
        positivity
      let a : ℝ := 1 / (1 + h n * ε)
      let b : ℝ := (h n * ε) / (1 + h n * ε)
      have ha : 0 ≤ a := by positivity
      have hb : 0 ≤ b := by
        have h1 : 0 < h n := hhpos n
        positivity
      have hab : a + b = 1 := by
        dsimp only [a, b]
        field_simp [hden_pos.ne']
      have hzS : z₀ + ε⁻¹ • (v - w n) ∈ S := by
        apply hballS
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr hε.le), inv_mul_lt_iff₀ hε]
        exact hnclose
      have hcomb : a • (x + h n • w n) + b • (z₀ + ε⁻¹ • (v - w n)) =
          x + τ n • (v + ε • (z₀ - x)) := by
        have ha_h : a * h n = τ n := by
          dsimp only [a, τ]
          ring
        have hb_inv : b * ε⁻¹ = τ n := by
          dsimp only [b, τ]
          field_simp [hε.ne', hden_pos.ne']
        have hb_eq : b = τ n * ε := by
          dsimp only [b, τ]
          ring
        calc
          a • (x + h n • w n) + b • (z₀ + ε⁻¹ • (v - w n))
            = a • x + (a * h n) • w n + b • z₀ + (b * ε⁻¹) • (v - w n) := by
              simp only [smul_add, smul_smul]; abel
          _ = a • x + τ n • w n + (τ n * ε) • z₀ + τ n • (v - w n) := by
              rw [ha_h, hb_inv, hb_eq]
          _ = (a + b) • x + τ n • v + (τ n * ε) • (z₀ - x) := by
              rw [hb_eq, add_smul, smul_sub, smul_sub]
              abel
          _ = x + τ n • (v + ε • (z₀ - x)) := by
              rw [hab, one_smul, smul_add, smul_smul, add_assoc]
      refine ⟨hcomb ▸ hS hnS hzS ha hb hab, ?_⟩
      exact M.add_mem hxM (M.smul_mem _ (M.add_mem hvM (M.smul_mem _ (M.sub_mem hz₀M hxM))))
    have hlim :
        Tendsto (fun k : ℕ ↦ v + (1 / ((k : ℝ) + 1)) • (z₀ - x)) atTop (𝓝 v) := by
      have hadd := (tendsto_const_nhds (x := v)).add
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).smul
          (tendsto_const_nhds (x := z₀ - x)))
      rw [zero_smul, add_zero] at hadd
      exact hadd
    exact (isClosed_posTangentConeAt (S ∩ (M : Set E)) x).mem_of_tendsto hlim
      (Eventually.of_forall fun k ↦ hpert (1 / ((k : ℝ) + 1)) (by positivity))

end ConvexSubmoduleInter

section DistanceApproximation

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- Distance-ratio convergence constructs an actual contingent tangent witness in the
existing mathlib cone. The closure guard excludes the empty-set totalization.

This differs from [paperlib2026l] by using distance-ratio convergence directly,
without defining another adjacent tangent cone.
-/
@[main_result, cite paperlib2026l (relation := adapted)]
theorem mem_posTangentConeAt_of_tendsto_infDist_div {S : Set E} {x h : E}
    (hx : x ∈ closure S)
    (hlim : Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ))) : h ∈ posTangentConeAt S x := by
  have hS_ne : S.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    simp [hne] at hx
  have hex : ∀ t : ℝ, 0 < t →
      ∃ y ∈ S, dist (x + t • h) y < Metric.infDist (x + t • h) S + t ^ 2 := fun t ht ↦ by
    rw [← Metric.infDist_lt_iff hS_ne]
    linarith [sq_pos_of_pos ht]
  classical
  let γ : ℝ → E := fun t ↦ if ht : 0 < t then Classical.choose (hex t ht) else x
  have hγ_mem : ∀ᶠ t in 𝓝[>] (0 : ℝ), γ t ∈ S := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have hγ_eq : γ t = Classical.choose (hex t ht) := by dsimp [γ]; split_ifs; rfl
    rw [hγ_eq]
    exact (Classical.choose_spec (hex t ht)).1
  refine mem_posTangentConeAt_of_tendsto_nhdsWithin_Ioi hγ_mem ?_
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hrhs : Tendsto (fun t : ℝ ↦ Metric.infDist (x + t • h) S / t + t)
      (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) := by
    simpa using hlim.add ((tendsto_id (α := ℝ)).mono_left nhdsWithin_le_nhds)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hrhs
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hdist := (Classical.choose_spec (hex t ht)).2
  have hnorm_eq : ‖t⁻¹ • (γ t - x) - h‖ = dist (x + t • h) (γ t) / t := by
    have heq : t⁻¹ • (γ t - x) - h = t⁻¹ • (γ t - (x + t • h)) := by
      rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]
      abel
    rw [heq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), inv_mul_eq_div,
      dist_eq_norm']
  have hγ_eq : γ t = Classical.choose (hex t ht) := by dsimp [γ]; split_ifs; rfl
  rw [hnorm_eq, hγ_eq]
  calc
    dist (x + t • h) (Classical.choose (hex t ht)) / t
      ≤ (Metric.infDist (x + t • h) S + t ^ 2) / t :=
        div_le_div_of_nonneg_right hdist.le ht.le
    _ = Metric.infDist (x + t • h) S / t + t := by field_simp [ht.ne']

end DistanceApproximation

end OptimizationDynamics.VariationalAnalysis
