/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Hull
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.RCLike.Basic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic -- shake: keep
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Topology.FixedPoint.Projection
import OptimizationDynamics.Foundations.Topology.FixedPoint.Schauder

/-!
# Leray–Schauder Degree, Schaefer's Theorem & Krasnoselskii Fixed-Point Theorem

Formalizes infinite-dimensional topological fixed-point and degree theory on arbitrary real
Banach spaces `E`:

1. **Mazur Compactness & Unconditional Schauder / Schaefer / Krasnoselskii Theorems**
   (built directly on the audited `OptimizationDynamics.schauder_fixedPoint` and Mathlib's
   `ContractingWith.exists_fixedPoint'` — zero degree-theory hypotheses!):
   - `mazur_isCompact_closedConvexHull`: for any compact `K ⊆ E` in a real Banach space,
     `closure (convexHull ℝ K)` is compact.
   - `schauder_fixedPoint_closedConvex`: Schauder's second theorem for a continuous map sending
     a nonempty closed convex set `C ⊆ E` into a relatively compact subset of `C`.
   - `schauder_fixedPoint_closedBoundedConvex`: bounded-set corollary for compact maps `K : C → C`.
   - `leray_schauder_alternative`: for any `R > 0` and continuous compact `T : closedBall 0 R → E`,
     either `∃ x, ‖x‖ = R ∧ ∃ t ∈ Ioo 0 1, x = t • T x` or `∃ x ∈ closedBall 0 R, T x = x`.
   - `schaefer_fixedPoint` (Evans §9.2.2, Theorem 4): for any continuous compact `T : E → E`,
     either `{x | ∃ t ∈ Icc 0 1, x = t • T x}` is unbounded or `∃ x, T x = x`.
   - `krasnoselskii_sum_fixedPoint` (Krasnoselskii 1955): for any nonempty closed bounded convex
     `C ⊆ E`, contraction `A` (`k < 1`), and continuous compact `B` with `∀ x ∈ C, ∀ y ∈ C,
     A x + B y ∈ C`, proves `∃ x ∈ C, A x + B x = x`.

2. **Leray–Schauder Degree on Arbitrary Real Banach Spaces**
   (constructed via `SchauderProjection` finite-rank approximation over a `BrouwerDegreeFamily`
   packaging finite-dimensional Brouwer degree on `Submodule ℝ E`):
   - `schauder_compact_approx`: unconditional finite-rank Schauder approximation of any compact
     map `K : closure Ω → E` within `ε > 0`.
   - `infDist_frontier_pos_of_compact`: unconditional boundary gap `δ > 0` for `I - K - y` on
     `frontier Ω` whenever `Ω` is bounded open, `K` is compact, and `y ∉ (I - K)(frontier Ω)`.
   - `leraySchauderDeg`: exact Leray–Schauder degree `deg(I - K, Ω, y) : ℤ`.
   - `leraySchauderDeg_eq_approx`: independence of the choice of finite-rank approximation `(V, K')`
     within `δ / 2`.
   - `leraySchauderDeg_normalization_mem` / `leraySchauderDeg_normalization_not_mem`:
     `deg(I, Ω, y) = 1` for `y ∈ Ω` and `0` for `y ∉ closure Ω`.
   - `leraySchauderDeg_existence`: `deg(I - K, Ω, y) ≠ 0 → ∃ x ∈ Ω, x - K x = y`.
   - `leraySchauderDeg_homotopy`: invariance under compact homotopies avoiding `y` on `frontier Ω`.
   - `leraySchauderDeg_additivity` & `leraySchauderDeg_excision`: domain additivity & excision.
   - `leraySchauderDeg_schaefer`: degree-theoretic Leray–Schauder continuation on bounded open
     `Ω ∋ 0`.

## References
* Existing keys in `docs/references.bib`: `brezis2011`, `evans2010`, `vule2026`,
  [krasnoselskii1955].
* Pending keys (noted for integration commit, not cited): `lerayschauder1934`, `zeidler1986`.
-/

@[expose] public section

open Filter Set Topology
open OptimizationDynamics.SchauderProjection

namespace OptimizationDynamics.Foundations.Topology.LeraySchauderDegree

/-! ### Part 1: Mazur Compactness & Unconditional Fixed-Point Theorems -/

section UnconditionalFixedPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- **Mazur's Theorem**: in any real Banach space `E`, the closed convex hull
`closure (convexHull ℝ K)` of any compact set `K ⊆ E` is compact. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Mazur compactness of closed convex hull)"]
theorem mazur_isCompact_closedConvexHull {K : Set E} (hK : IsCompact K) :
    IsCompact (closure (convexHull ℝ K)) := by
  rw [isCompact_iff_totallyBounded_isComplete]
  refine ⟨?_, isClosed_closure.isComplete⟩
  refine TotallyBounded.closure ?_
  rw [Metric.totallyBounded_iff]
  intro ε hε
  obtain ⟨t, _, hcov⟩ := exists_finset_cover hK (by positivity : 0 < ε / 2)
  have hconv_t : IsCompact (convexHull ℝ (t : Set E)) :=
    t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨s, _, hs_cov⟩ := exists_finset_cover hconv_t (by positivity : 0 < ε / 2)
  refine ⟨(s : Set E), s.finite_toSet, ?_⟩
  intro x hx
  have hx_sub : x ∈ convexHull ℝ (⋃ c ∈ t, Metric.ball c (ε / 2)) := by
    refine convexHull_mono (fun y hy ↦ ?_) hx
    obtain ⟨c, hc, hyc⟩ := hcov y hy
    exact mem_iUnion₂.mpr ⟨c, hc, hyc⟩
  have hball_sum : convexHull ℝ (⋃ c ∈ t, Metric.ball c (ε / 2)) ⊆
      Metric.thickening (ε / 2) (convexHull ℝ (t : Set E)) := by
    have hconv_th : Convex ℝ (Metric.thickening (ε / 2) (convexHull ℝ (t : Set E))) := by
      intro a ha b hb u v hu hv huv
      rw [Metric.mem_thickening_iff] at ha hb ⊢
      obtain ⟨a₀, ha₀, had⟩ := ha
      obtain ⟨b₀, hb₀, hbd⟩ := hb
      refine ⟨u • a₀ + v • b₀, (convex_convexHull ℝ _) ha₀ hb₀ hu hv huv, ?_⟩
      rw [dist_eq_norm] at had hbd ⊢
      calc ‖(u • a + v • b) - (u • a₀ + v • b₀)‖
          = ‖u • (a - a₀) + v • (b - b₀)‖ := by
            congr 1; simp [smul_sub, sub_add_sub_comm]
        _ ≤ ‖u • (a - a₀)‖ + ‖v • (b - b₀)‖ := norm_add_le _ _
        _ = u * ‖a - a₀‖ + v * ‖b - b₀‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hu, Real.norm_of_nonneg hv]
        _ < u * (ε / 2) + v * (ε / 2) := by
            by_cases hu0 : u = 0
            · subst hu0; simp only [zero_add] at huv; subst huv; simpa using hbd
            · have hup : 0 < u := lt_of_le_of_ne hu (Ne.symm hu0)
              have h1 := mul_lt_mul_of_pos_left had hup
              have h2 := mul_le_mul_of_nonneg_left hbd.le hv
              linarith
        _ = ε / 2 := by rw [← add_mul, huv, one_mul]
    refine convexHull_min (fun y hy ↦ ?_) hconv_th
    obtain ⟨c, hc, hyc⟩ := mem_iUnion₂.mp hy
    exact Metric.mem_thickening_iff.mpr ⟨c, subset_convexHull ℝ _ hc, hyc⟩
  obtain ⟨z, hz, hxz⟩ := Metric.mem_thickening_iff.mp (hball_sum hx_sub)
  obtain ⟨w, hw, hzw⟩ := hs_cov z hz
  refine mem_iUnion₂.mpr ⟨w, hw, ?_⟩
  exact lt_of_le_of_lt (dist_triangle x z w) (by linarith)

/-- **Schauder's Fixed-Point Theorem on Closed Convex Sets**:
in any real Banach space `E`, if `C ⊆ E` is nonempty closed convex and `K : E → E` is continuous
on `C`, maps `C` into `C`, and `closure (K '' C)` is compact, then `∃ x ∈ C, K x = x`.
Ref: [vule2026]. -/
@[main_result, cite vule2026 "Schauder/Projection.lean (closed convex compact-image form)"]
theorem schauder_fixedPoint_closedConvex {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {K : E → E} (hmaps : MapsTo K C C) (hK_cont : ContinuousOn K C)
    (hK_comp : IsCompact (closure (K '' C))) :
    ∃ x ∈ C, K x = x := by
  let D : Set E := closure (convexHull ℝ (closure (K '' C)))
  have hD_conv : Convex ℝ D := (convex_convexHull ℝ _).closure
  have hD_comp : IsCompact D := mazur_isCompact_closedConvexHull hK_comp
  have hD_ne : D.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    exact ⟨K x, subset_closure (subset_convexHull ℝ _ (subset_closure ⟨x, hx, rfl⟩))⟩
  have hD_sub : D ⊆ C :=
    closure_minimal (convexHull_min (closure_minimal hmaps.image_subset hclosed) hconv) hclosed
  have hD_maps : MapsTo K D D := fun x hx ↦
    subset_closure (subset_convexHull ℝ _ (subset_closure ⟨x, hD_sub hx, rfl⟩))
  obtain ⟨x, hxD, hfx⟩ := schauder_fixedPoint hD_conv hD_comp hD_ne hD_maps (hK_cont.mono hD_sub)
  exact ⟨x, hD_sub hxD, hfx⟩

/-- **Leray–Schauder Nonlinear Alternative** on `closedBall 0 R` (`R > 0`) in any real Banach
space `E` (unconditional, via radial retraction and `schauder_fixedPoint_closedConvex`):
for any continuous compact `T : closedBall 0 R → E`, either there is a boundary point `x` with
`‖x‖ = R` and `t ∈ (0, 1)` such that `x = t • T x`, or `T` has a fixed point in `closedBall 0 R`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 9, Section 9.2.2, Theorem 4 (Leray–Schauder alternative)"]
theorem leray_schauder_alternative {R : ℝ} (hR : 0 < R) {T : E → E}
    (hT_cont : ContinuousOn T (Metric.closedBall (0 : E) R))
    (hT_comp : IsCompact (closure (T '' Metric.closedBall (0 : E) R))) :
    (∃ x : E, ‖x‖ = R ∧ ∃ t ∈ Ioo (0 : ℝ) 1, x = t • T x) ∨
      ∃ x ∈ Metric.closedBall (0 : E) R, T x = x := by
  let B : Set E := Metric.closedBall (0 : E) R
  let ret : E → E := fun y ↦ (R / max R ‖y‖) • y
  have hret_cont : Continuous ret := by
    refine Continuous.smul ?_ continuous_id
    exact continuous_const.div (continuous_const.max continuous_norm)
      fun y ↦ (lt_of_lt_of_le hR (le_max_left R ‖y‖)).ne'
  have hret_maps : ∀ y : E, ret y ∈ B := fun y ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    dsimp only [ret]
    rw [norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / max R ‖y‖)]
    have hpos : 0 < max R ‖y‖ := lt_of_lt_of_le hR (le_max_left R ‖y‖)
    calc R / max R ‖y‖ * ‖y‖
        ≤ R / max R ‖y‖ * max R ‖y‖ :=
          mul_le_mul_of_nonneg_left (le_max_right R ‖y‖) (by positivity)
      _ = R := div_mul_cancel₀ R hpos.ne'
  have hcomp_ret : IsCompact (closure ((ret ∘ T) '' B)) := by
    have hsub : (ret ∘ T) '' B ⊆ ret '' closure (T '' B) := by
      rw [image_comp]
      exact image_mono subset_closure
    exact (hT_comp.image hret_cont).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (hT_comp.image hret_cont).isClosed)
  obtain ⟨x, hxB, hfx⟩ := schauder_fixedPoint_closedConvex
    Metric.isClosed_closedBall (convex_closedBall (0 : E) R)
    ⟨0, Metric.mem_closedBall_self hR.le⟩
    (fun y _ ↦ hret_maps (T y))
    (hret_cont.comp_continuousOn hT_cont)
    hcomp_ret
  by_cases hle : ‖T x‖ ≤ R
  · right
    refine ⟨x, hxB, ?_⟩
    have : ret (T x) = T x := by
      simp [ret, max_eq_left hle, div_self hR.ne']
    exact this.symm.trans hfx
  · left
    push Not at hle
    have hmax : max R ‖T x‖ = ‖T x‖ := max_eq_right hle.le
    have hTx_pos : 0 < ‖T x‖ := lt_trans hR hle
    have heq : x = (R / ‖T x‖) • T x := by
      have : ret (T x) = (R / ‖T x‖) • T x := by simp [ret, hmax]
      exact hfx.symm.trans this
    have hnorm : ‖x‖ = R := by
      rw [heq, norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ R / ‖T x‖),
        div_mul_cancel₀ R hTx_pos.ne']
    exact ⟨x, hnorm, R / ‖T x‖, ⟨div_pos hR hTx_pos, (div_lt_one hTx_pos).mpr hle⟩, heq⟩

/-- **Schaefer's Fixed-Point Theorem** (Evans §9.2.2, Theorem 4; unconditional on every real
Banach space `E`): if `T : E → E` is continuous and maps every bounded set into a relatively
compact set, then either the Schaefer set `{x | ∃ t ∈ [0, 1], x = t • T x}` is unbounded, or
`T` has a fixed point `T x = x`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 9, Section 9.2.2, Theorem 4 (Schaefer fixed-point theorem)"]
theorem schaefer_fixedPoint {T : E → E} (hT_cont : Continuous T)
    (hT_comp : ∀ B : Set E, Bornology.IsBounded B → IsCompact (closure (T '' B))) :
    ¬ Bornology.IsBounded {x : E | ∃ t ∈ Icc (0 : ℝ) 1, x = t • T x} ∨ ∃ x : E, T x = x := by
  by_cases hbdd : Bornology.IsBounded {x : E | ∃ t ∈ Icc (0 : ℝ) 1, x = t • T x}
  · right
    obtain ⟨M, hM⟩ := hbdd.subset_closedBall (0 : E)
    set R : ℝ := max M 0 + 1
    have hR : 0 < R := by positivity
    rcases leray_schauder_alternative hR hT_cont.continuousOn
      (hT_comp _ Metric.isBounded_closedBall) with ⟨x, hnx, t, ht, hxt⟩ | ⟨x, _, hfx⟩
    · exfalso
      have hmem : x ∈ {y : E | ∃ t ∈ Icc (0 : ℝ) 1, y = t • T y} :=
        ⟨t, ⟨ht.1.le, ht.2.le⟩, hxt⟩
      have hle : ‖x‖ ≤ M := by simpa [Metric.mem_closedBall, dist_zero_right] using hM hmem
      linarith [le_max_left M 0]
    · exact ⟨x, hfx⟩
  · left; exact hbdd

/-- **Krasnoselskii's Fixed-Point Theorem** (Krasnoselskii 1955; unconditional on every real
Banach space `E`): if `C ⊆ E` is nonempty closed bounded convex, `A` is a `k`-contraction on `C`
(`k < 1`), `B` is continuous with `closure (B '' C)` compact, and `A x + B y ∈ C` for all
`x, y ∈ C`, then **`∃ x ∈ C, A x + B x = x`**. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Krasnoselskii contraction-plus-compact fixed point)"]
theorem krasnoselskii_sum_fixedPoint {C : Set E} (hclosed : IsClosed C) (hconv : Convex ℝ C)
    (hne : C.Nonempty) {A B : E → E} {k : NNReal} (hk : k < 1)
    (hA : LipschitzOnWith k A C)
    (hB_cont : ContinuousOn B C) (hB_comp : IsCompact (closure (B '' C)))
    (hsum : ∀ x ∈ C, ∀ y ∈ C, A x + B y ∈ C) :
    ∃ x ∈ C, A x + B x = x := by
  have hmaps : ∀ y ∈ C, MapsTo (fun x ↦ A x + B y) C C := fun y hy x hx ↦ hsum x hx y hy
  have hcontr : ∀ (y : E) (hy : y ∈ C),
      ContractingWith k (fun x : C ↦ (⟨A x.1 + B y, hmaps y hy x.2⟩ : C)) :=
    fun y hy ↦ ⟨hk, by
      intro x₁ x₂
      change edist (A x₁.1 + B y) (A x₂.1 + B y) ≤ k * edist x₁.1 x₂.1
      rw [edist_add_right]
      exact hA x₁.2 x₂.2⟩
  have hfix_ex : ∀ y ∈ C, ∃ x ∈ C, A x + B y = x := fun y hy ↦ by
    obtain ⟨x₀, hx₀⟩ := hne
    have : CompleteSpace C := hclosed.isComplete.completeSpace_coe
    obtain ⟨x, hfx, _⟩ := (hcontr y hy).exists_fixedPoint ⟨x₀, hx₀⟩ (edist_ne_top _ _)
    exact ⟨x.1, x.2, congrArg Subtype.val hfx⟩
  -- Build `Φ : E → E` sending `y ∈ C` to the unique fixed point of `x ↦ A x + B y` in `C`.
  classical
  let Φ : E → E := fun y ↦
    if hy : y ∈ C then Classical.choose (hfix_ex y hy) else hne.some
  have hΦ_mem : ∀ y ∈ C, Φ y ∈ C := fun y hy ↦ by
    dsimp only [Φ]; rw [dite_eq_left hy]
    exact (Classical.choose_spec (hfix_ex y hy)).1
  have hΦ_eq : ∀ y ∈ C, A (Φ y) + B y = Φ y := fun y hy ↦ by
    dsimp only [Φ]; rw [dite_eq_left hy]
    exact (Classical.choose_spec (hfix_ex y hy)).2
  have hΦ_lip : ∀ y₁ ∈ C, ∀ y₂ ∈ C, ‖Φ y₁ - Φ y₂‖ ≤ (1 - (k : ℝ))⁻¹ * ‖B y₁ - B y₂‖ :=
    fun y₁ hy₁ y₂ hy₂ ↦ by
      have hk1 : 0 < 1 - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
      have hA_d : ‖A (Φ y₁) - A (Φ y₂)‖ ≤ (k : ℝ) * ‖Φ y₁ - Φ y₂‖ := by
        have h := hA.dist_le_mul (Φ y₁) (hΦ_mem y₁ hy₁) (Φ y₂) (hΦ_mem y₂ hy₂)
        simpa [dist_eq_norm] using h
      have htri : ‖Φ y₁ - Φ y₂‖ ≤ (k : ℝ) * ‖Φ y₁ - Φ y₂‖ + ‖B y₁ - B y₂‖ := by
        calc ‖Φ y₁ - Φ y₂‖
            = ‖(A (Φ y₁) + B y₁) - (A (Φ y₂) + B y₂)‖ := by rw [hΦ_eq y₁ hy₁, hΦ_eq y₂ hy₂]
          _ = ‖(A (Φ y₁) - A (Φ y₂)) + (B y₁ - B y₂)‖ := by congr 1; abel
          _ ≤ ‖A (Φ y₁) - A (Φ y₂)‖ + ‖B y₁ - B y₂‖ := norm_add_le _ _
          _ ≤ (k : ℝ) * ‖Φ y₁ - Φ y₂‖ + ‖B y₁ - B y₂‖ := add_le_add_left hA_d _
      exact (le_inv_mul_iff₀ hk1).mpr (by linarith)
  have hΦ_cont : ContinuousOn Φ C := by
    intro y₀ hy₀
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    have hk1 : 0 < 1 - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
    obtain ⟨δ, hδ, hBδ⟩ := Metric.continuousWithinAt_iff.mp (hB_cont y₀ hy₀)
      ((1 - (k : ℝ)) * ε) (by positivity)
    refine ⟨δ, hδ, fun y hy hyd ↦ ?_⟩
    rw [dist_eq_norm]
    calc ‖Φ y - Φ y₀‖
        ≤ (1 - (k : ℝ))⁻¹ * ‖B y - B y₀‖ := hΦ_lip y hy y₀ hy₀
      _ < (1 - (k : ℝ))⁻¹ * ((1 - (k : ℝ)) * ε) :=
          mul_lt_mul_of_pos_left (by simpa [dist_eq_norm] using hBδ hy hyd) (inv_pos.mpr hk1)
      _ = ε := by field_simp [hk1.ne']
  have hΦ_comp : IsCompact (closure (Φ '' C)) := by
    rw [isCompact_iff_totallyBounded_isComplete]
    refine ⟨TotallyBounded.closure ?_, isClosed_closure.isComplete⟩
    rw [Metric.totallyBounded_iff]
    intro ε hε
    have hk1 : 0 < 1 - (k : ℝ) := sub_pos.mpr (by exact_mod_cast hk)
    obtain ⟨t, ht_sub, ht_cov⟩ := exists_finset_cover hB_comp
      (by positivity : 0 < (1 - (k : ℝ)) * ε / 2)
    have hpull : ∀ c ∈ t, ∃ y ∈ C, dist (B y) c < (1 - (k : ℝ)) * ε / 2 := fun c hc ↦ by
      have hc_cl : c ∈ closure (B '' C) := ht_sub hc
      obtain ⟨_, ⟨y, hy, rfl⟩, hyd⟩ := Metric.mem_closure_iff.mp hc_cl
        ((1 - (k : ℝ)) * ε / 2) (by positivity)
      exact ⟨y, hy, by rwa [dist_comm]⟩
    classical
    let pts : Finset E := t.attach.image fun c ↦ Φ (Classical.choose (hpull c.1 c.2))
    refine ⟨(pts : Set E), pts.finite_toSet, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    obtain ⟨c, hc, hBc⟩ := ht_cov (B y) (subset_closure ⟨y, hy, rfl⟩)
    set y_c := Classical.choose (hpull c hc)
    have hyc : y_c ∈ C := (Classical.choose_spec (hpull c hc)).1
    have hByc : dist (B y_c) c < (1 - (k : ℝ)) * ε / 2 := (Classical.choose_spec (hpull c hc)).2
    refine mem_iUnion₂.mpr ⟨Φ y_c, ?_, ?_⟩
    · exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨⟨c, hc⟩, Finset.mem_attach _ _, rfl⟩)
    · rw [Metric.mem_ball, dist_eq_norm]
      have hBdist : ‖B y - B y_c‖ < (1 - (k : ℝ)) * ε := by
        rw [← dist_eq_norm]
        exact lt_of_le_of_lt (dist_triangle (B y) c (B y_c))
          (by rw [dist_comm c (B y_c)]; linarith)
      calc ‖Φ y - Φ y_c‖
          ≤ (1 - (k : ℝ))⁻¹ * ‖B y - B y_c‖ := hΦ_lip y hy y_c hyc
        _ < (1 - (k : ℝ))⁻¹ * ((1 - (k : ℝ)) * ε) :=
            mul_lt_mul_of_pos_left hBdist (inv_pos.mpr hk1)
        _ = ε := by field_simp [hk1.ne']
  obtain ⟨x, hxC, hfx⟩ := schauder_fixedPoint_closedConvex hclosed hconv hne hΦ_mem hΦ_cont hΦ_comp
  exact ⟨x, hxC, by have := hΦ_eq x hxC; rwa [hfx] at this⟩

end UnconditionalFixedPoint

/-! ### Part 2: Finite-Rank Schauder Approximation, Boundary Gap & Leray–Schauder Degree -/

section LeraySchauderDegree

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Unconditional Finite-Rank Schauder Approximation Lemma**:
for any compact map `K` on a set `S ⊆ E` (`IsCompact (closure (K '' S))`) and any `ε > 0`,
there exist a finite-dimensional subspace `V : Submodule ℝ E` and a continuous finite-rank map
`K_ε : E → E` with `K_ε '' S ⊆ V` and `∀ x ∈ S, ‖K_ε x - K x‖ < ε`. -/
theorem schauder_compact_approx {X : Type*} [PseudoMetricSpace X] {S : Set X} {K : X → E}
    (hK_cont : ContinuousOn K S) (hK_comp : IsCompact (closure (K '' S)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (V : Submodule ℝ E) (_ : FiniteDimensional ℝ V) (Kε : X → E),
      ContinuousOn Kε S ∧ (∀ x ∈ S, Kε x ∈ V) ∧ (∀ x ∈ S, ‖Kε x - K x‖ < ε) := by
  obtain ⟨t, _, hcov⟩ := exists_finset_cover hK_comp hε
  let V : Submodule ℝ E := Submodule.span ℝ (t : Set E)
  have : FiniteDimensional ℝ V := FiniteDimensional.span_of_finite ℝ t.finite_toSet
  let Kε : X → E := fun x ↦ blend t ε id (K x)
  refine ⟨V, inferInstance, Kε, ?_, ?_, ?_⟩
  · exact (continuousOn_blend t ε id).comp hK_cont
      fun x hx ↦ hcov (K x) (subset_closure ⟨x, hx, rfl⟩)
  · intro x hx
    have hmem := blend_id_mem_convexHull (hcov (K x) (subset_closure ⟨x, hx, rfl⟩))
    have hsub : convexHull ℝ (t : Set E) ⊆ (V : Set E) :=
      convexHull_min (fun c hc ↦ Submodule.subset_span hc) V.convex
    exact hsub hmem
  · intro x hx
    have hlt := dist_blend_id_lt (hcov (K x) (subset_closure ⟨x, hx, rfl⟩))
    simpa [Kε, dist_eq_norm] using hlt

omit [NormedSpace ℝ E] in
/-- **Unconditional Boundary Separation Lemma**:
if `Ω ⊆ E` is open, `K` is continuous and compact on `closure Ω`, and `x - K x ≠ y` for every
`x ∈ frontier Ω`, then there exists a uniform positive gap `δ > 0` such that
`∀ x ∈ frontier Ω, δ ≤ ‖x - K x - y‖`. -/
theorem infDist_frontier_pos_of_compact {Ω : Set E} {K : E → E} {y : E}
    (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : IsCompact (closure (K '' closure Ω)))
    (hbdry : ∀ x ∈ frontier Ω, x - K x ≠ y) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ frontier Ω, δ ≤ ‖x - K x - y‖ := by
  by_contra hnot
  push Not at hnot
  have hex : ∀ n : ℕ, ∃ x ∈ frontier Ω, ‖x - K x - y‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦
    hnot ((n : ℝ) + 1)⁻¹ (by positivity)
  choose xn hxn_fr hxn_lt using hex
  have hKxn : ∀ n : ℕ, K (xn n) ∈ closure (K '' closure Ω) := fun n ↦
    subset_closure ⟨xn n, frontier_subset_closure (hxn_fr n), rfl⟩
  obtain ⟨z, _, σ, hσ_mono, hz⟩ := hK_comp.tendsto_subseq hKxn
  have hdiff0 : Tendsto (fun k : ℕ ↦ xn (σ k) - K (xn (σ k)) - y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hxn_lt (σ k)).le)
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
        hσ_mono.tendsto_atTop))
  have hx_lim : Tendsto (fun k : ℕ ↦ xn (σ k)) atTop (𝓝 (y + z)) := by
    have h1 := (hdiff0.add hz).add_const y
    refine (by simpa [add_comm, add_left_comm] using h1 :
      Tendsto (fun k ↦ (xn (σ k) - K (xn (σ k)) - y) + K (xn (σ k)) + y) atTop (𝓝 (y + z))).congr
      fun k ↦ by abel
  have hyz_fr : y + z ∈ frontier Ω :=
    isClosed_frontier.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hxn_fr (σ k))
  have hK_lim : Tendsto (fun k : ℕ ↦ K (xn (σ k))) atTop (𝓝 (K (y + z))) :=
    (hK_cont (y + z) (frontier_subset_closure hyz_fr)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ frontier_subset_closure (hxn_fr (σ k))))
  have hz_eq : z = K (y + z) := tendsto_nhds_unique hz hK_lim
  have h0_eq : (y + z) - K (y + z) - y = 0 := by rw [← hz_eq]; abel
  have hneq : (y + z) - K (y + z) - y ≠ 0 := sub_ne_zero.mpr (hbdry (y + z) hyz_fr)
  exact hneq h0_eq

/-- Restrict a compact perturbation `I - K` to a subspace `V` containing `y` and
`K '' closure Ω`. -/
noncomputable def restrictSub {V : Submodule ℝ E} (K : E → E) (x : V) : V :=
  by
    classical
    exact if hx : x.1 - K x.1 ∈ V then ⟨x.1 - K x.1, hx⟩ else 0

private lemma restrictSub_eq {V : Submodule ℝ E} {K : E → E} {x : V} (h : K x.1 ∈ V) :
    (restrictSub K x : E) = x.1 - K x.1 := by
  have hm : x.1 - K x.1 ∈ V := sub_mem x.2 h
  simp [restrictSub, hm]

/-- **Brouwer Degree Family** on finite-dimensional subspaces `V : Submodule ℝ E`:
packages the classical finite-dimensional axioms (normalization, existence, additivity,
homotopy invariance, and dimension reduction) so Leray–Schauder degree lifts canonically to
arbitrary real Banach spaces `E`. -/
structure BrouwerDegreeFamily (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] where
  /-- Finite-dimensional Brouwer degree `deg_V(f, Ω, y) : ℤ`. -/
  deg : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V], (V → V) → Set V → V → ℤ
  /-- Normalization on points inside `Ω`. -/
  normalization_mem : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V] {Ω : Set V} {y : V},
    IsOpen Ω → Bornology.IsBounded Ω → y ∈ Ω → deg V id Ω y = 1
  /-- Normalization on points outside `closure Ω`. -/
  normalization_not_mem : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V] {Ω : Set V} {y : V},
    IsOpen Ω → Bornology.IsBounded Ω → y ∉ closure Ω → deg V id Ω y = 0
  /-- Existence (Kronecker principle): nonzero degree forces a solution in `Ω`. -/
  existence : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V] {f : V → V} {Ω : Set V} {y : V},
    IsOpen Ω → Bornology.IsBounded Ω → ContinuousOn f (closure Ω) →
    (∀ x ∈ frontier Ω, f x ≠ y) → deg V f Ω y ≠ 0 → ∃ x ∈ Ω, f x = y
  /-- Domain additivity over disjoint open subsets. -/
  additivity : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    {f : V → V} {Ω Ω₁ Ω₂ : Set V} {y : V},
    IsOpen Ω → Bornology.IsBounded Ω → IsOpen Ω₁ → IsOpen Ω₂ →
    Ω₁ ⊆ Ω → Ω₂ ⊆ Ω → Disjoint Ω₁ Ω₂ →
    ContinuousOn f (closure Ω) →
    (∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), f x ≠ y) →
    deg V f Ω y = deg V f Ω₁ y + deg V f Ω₂ y
  /-- Homotopy invariance. -/
  homotopy : ∀ (V : Submodule ℝ E) [FiniteDimensional ℝ V]
    {H : ℝ × V → V} {Ω : Set V} {y : V},
    IsOpen Ω → Bornology.IsBounded Ω →
    ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) →
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, H (t, x) ≠ y) →
    deg V (fun x ↦ H (0, x)) Ω y = deg V (fun x ↦ H (1, x)) Ω y
  /-- Dimension reduction: if `K(closure Ω) ⊆ V ≤ W` and `y ∈ V`, then the degrees agree on
  `V` and `W`. -/
  reduction : ∀ (V W : Submodule ℝ E) [FiniteDimensional ℝ V] [FiniteDimensional ℝ W]
    (hVW : V ≤ W) {Ω : Set E} {K : E → E} {y : E} (hyV : y ∈ V),
    IsOpen Ω → Bornology.IsBounded Ω → ContinuousOn K (closure Ω) →
    (∀ x ∈ closure Ω, K x ∈ V) →
    (∀ x ∈ frontier Ω, x - K x ≠ y) →
    deg W (restrictSub K) (Subtype.val ⁻¹' Ω) ⟨y, hVW hyV⟩ =
      deg V (restrictSub K) (Subtype.val ⁻¹' Ω) ⟨y, hyV⟩

/-- Helper: `frontier (Subtype.val ⁻¹' Ω) ⊆ Subtype.val ⁻¹' (frontier Ω)`. -/
private lemma frontier_preimage_val_subset {V : Submodule ℝ E} {Ω : Set E} :
    frontier (Subtype.val ⁻¹' Ω : Set V) ⊆ Subtype.val ⁻¹' (frontier Ω) :=
  continuous_subtype_val.frontier_preimage_subset Ω

/-- Helper: `closure (Subtype.val ⁻¹' Ω) ⊆ Subtype.val ⁻¹' (closure Ω)`. -/
private lemma closure_preimage_val_subset {V : Submodule ℝ E} {Ω : Set E} :
    closure (Subtype.val ⁻¹' Ω : Set V) ⊆ Subtype.val ⁻¹' (closure Ω) :=
  continuous_subtype_val.closure_preimage_subset Ω

/-- Helper: restriction of a continuous map `K` (with values in `V`) is continuous on
`closure (Subtype.val ⁻¹' Ω)`. -/
private lemma continuousOn_restrictSub {V : Submodule ℝ E} {Ω : Set E} {K : E → E}
    (hK_cont : ContinuousOn K (closure Ω)) (hK_V : ∀ x ∈ closure Ω, K x ∈ V) :
    ContinuousOn (restrictSub (V := V) K) (closure (Subtype.val ⁻¹' Ω : Set V)) := by
  have h1 : ContinuousOn (fun x : V ↦ x.1 - K x.1) (closure (Subtype.val ⁻¹' Ω : Set V)) :=
    continuous_subtype_val.continuousOn.sub
      (hK_cont.comp continuous_subtype_val.continuousOn fun _ hx ↦ closure_preimage_val_subset hx)
  refine (continuousOn_iff_continuous_domRestrict.mpr ?_)
  exact Continuous.subtype_mk (h1.domRestrict.congr fun x ↦
    (restrictSub_eq (hK_V x.1.1 (closure_preimage_val_subset x.2))).symm) _

/-- **Admissibility Predicate** for Leray–Schauder degree `deg(I - K, Ω, y)`. -/
def IsLSAdmissible (Ω : Set E) (K : E → E) (y : E) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ ContinuousOn K (closure Ω) ∧
    IsCompact (closure (K '' closure Ω)) ∧ ∀ x ∈ frontier Ω, x - K x ≠ y

/-- **Independence of Finite-Rank Schauder Approximation**:
if `K₁, K₂` map `closure Ω` into finite-dimensional subspaces `V₁, V₂` containing `y` and both
approximate `K` within `δ / 2` on `closure Ω` (where `δ ≤ ‖x - K x - y‖` on `frontier Ω`), then
`B.deg V₁ (I - K₁) (Ω ∩ V₁) y = B.deg V₂ (I - K₂) (Ω ∩ V₂) y`. -/
theorem leraySchauderDeg_approx_eq (B : BrouwerDegreeFamily E)
    {Ω : Set E} {K K₁ K₂ : E → E} {y : E} {δ : ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hgap : ∀ x ∈ frontier Ω, δ ≤ ‖x - K x - y‖)
    {V₁ V₂ : Submodule ℝ E} [FiniteDimensional ℝ V₁] [FiniteDimensional ℝ V₂]
    (hy₁ : y ∈ V₁) (hy₂ : y ∈ V₂)
    (hK₁_c : ContinuousOn K₁ (closure Ω)) (hK₂_c : ContinuousOn K₂ (closure Ω))
    (hK₁_V : ∀ x ∈ closure Ω, K₁ x ∈ V₁) (hK₂_V : ∀ x ∈ closure Ω, K₂ x ∈ V₂)
    (hK₁_bd : ∀ x ∈ closure Ω, ‖K₁ x - K x‖ < δ / 2)
    (hK₂_bd : ∀ x ∈ closure Ω, ‖K₂ x - K x‖ < δ / 2) :
    B.deg V₁ (restrictSub K₁) (Subtype.val ⁻¹' Ω) ⟨y, hy₁⟩ =
      B.deg V₂ (restrictSub K₂) (Subtype.val ⁻¹' Ω) ⟨y, hy₂⟩ := by
  let W : Submodule ℝ E := V₁ ⊔ V₂
  have : FiniteDimensional ℝ W := Submodule.finiteDimensional_sup V₁ V₂
  have h1W : V₁ ≤ W := le_sup_left
  have h2W : V₂ ≤ W := le_sup_right
  have hfr1 : ∀ x ∈ frontier Ω, x - K₁ x ≠ y := fun x hx heq ↦ by
    have h1 := hgap x hx
    have h2 := hK₁_bd x (frontier_subset_closure hx)
    have : ‖x - K x - y‖ = ‖K₁ x - K x‖ := by
      rw [← heq]; congr 1; abel
    linarith [norm_nonneg (K₁ x - K x)]
  have hfr2 : ∀ x ∈ frontier Ω, x - K₂ x ≠ y := fun x hx heq ↦ by
    have h1 := hgap x hx
    have h2 := hK₂_bd x (frontier_subset_closure hx)
    have : ‖x - K x - y‖ = ‖K₂ x - K x‖ := by
      rw [← heq]; congr 1; abel
    linarith [norm_nonneg (K₂ x - K x)]
  have hred1 := B.reduction V₁ W h1W hy₁ hΩ_open hΩ_bdd hK₁_c hK₁_V hfr1
  have hred2 := B.reduction V₂ W h2W hy₂ hΩ_open hΩ_bdd hK₂_c hK₂_V hfr2
  let H : ℝ × W → W := fun p ↦
    restrictSub (fun x ↦ (1 - p.1) • K₁ x + p.1 • K₂ x) p.2
  have hH_mem : ∀ t : ℝ, ∀ x ∈ closure Ω, (1 - t) • K₁ x + t • K₂ x ∈ W :=
    fun t x hx ↦ add_mem (W.smul_mem _ (h1W (hK₁_V x hx))) (W.smul_mem _ (h2W (hK₂_V x hx)))
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set W)) := by
    have hraw : ContinuousOn (fun p : ℝ × W ↦
        p.2.1 - ((1 - p.1) • K₁ p.2.1 + p.1 • K₂ p.2.1))
        (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set W)) := by
      refine (continuous_subtype_val.comp continuous_snd).continuousOn.sub ?_
      have h1 : ContinuousOn (fun p : ℝ × W ↦ (1 - p.1) • K₁ p.2.1)
          (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set W)) :=
        (continuous_const.sub continuous_fst).continuousOn.smul
          (hK₁_c.comp (continuous_subtype_val.comp continuous_snd).continuousOn
            fun _ hp ↦ closure_preimage_val_subset hp.2)
      have h2 : ContinuousOn (fun p : ℝ × W ↦ p.1 • K₂ p.2.1)
          (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set W)) :=
        continuous_fst.continuousOn.smul
          (hK₂_c.comp (continuous_subtype_val.comp continuous_snd).continuousOn
            fun _ hp ↦ closure_preimage_val_subset hp.2)
      exact h1.add h2
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact Continuous.subtype_mk (hraw.domRestrict.congr fun p ↦ by
      have hm := hH_mem p.1.1 p.1.2.1 (closure_preimage_val_subset p.2.2)
      exact (restrictSub_eq (V := W) (K := fun x ↦ (1 - p.1.1) • K₁ x + p.1.1 • K₂ x)
        (x := p.1.2) hm).symm) _
  have hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (Subtype.val ⁻¹' Ω : Set W),
      H (t, x) ≠ ⟨y, h1W hy₁⟩ := fun t ht x hx heq ↦ by
    have hx_fr : x.1 ∈ frontier Ω := frontier_preimage_val_subset hx
    have hx_cl : x.1 ∈ closure Ω := frontier_subset_closure hx_fr
    have hval : x.1 - ((1 - t) • K₁ x.1 + t • K₂ x.1) = y := by
      have h1 := congrArg Subtype.val heq
      have h2 := restrictSub_eq (V := W) (K := fun z ↦ (1 - t) • K₁ z + t • K₂ z) (x := x)
        (hH_mem t x.1 hx_cl)
      exact h2.symm.trans h1
    have herr : ‖((1 - t) • K₁ x.1 + t • K₂ x.1) - K x.1‖ < δ / 2 := by
      have hrew : ((1 - t) • K₁ x.1 + t • K₂ x.1) - K x.1 =
          (1 - t) • (K₁ x.1 - K x.1) + t • (K₂ x.1 - K x.1) := by
        simp [smul_sub, sub_smul]; abel
      rw [hrew]
      calc ‖(1 - t) • (K₁ x.1 - K x.1) + t • (K₂ x.1 - K x.1)‖
          ≤ (1 - t) * ‖K₁ x.1 - K x.1‖ + t * ‖K₂ x.1 - K x.1‖ := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht.2),
              Real.norm_of_nonneg ht.1]
        _ < (1 - t) * (δ / 2) + t * (δ / 2) := by
            by_cases ht0 : t = 0
            · subst ht0; simpa using hK₁_bd x.1 hx_cl
            · have htp : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
              linarith [mul_le_mul_of_nonneg_left (hK₁_bd x.1 hx_cl).le (sub_nonneg.mpr ht.2),
                mul_lt_mul_of_pos_left (hK₂_bd x.1 hx_cl) htp]
        _ = δ / 2 := by ring
    have heq_norm : ‖x.1 - K x.1 - y‖ = ‖((1 - t) • K₁ x.1 + t • K₂ x.1) - K x.1‖ := by
      rw [← hval]; congr 1; abel
    linarith [hgap x.1 hx_fr, norm_nonneg (((1 - t) • K₁ x.1 + t • K₂ x.1) - K x.1)]
  have hhom := B.homotopy W (hΩ_open.preimage continuous_subtype_val)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
      exact ⟨R, fun x hx ↦ hR hx⟩))
    hH_cont hH_fr
  have hH0 : (fun x : W ↦ H (0, x)) = restrictSub K₁ := funext fun x ↦ by simp [H]
  have hH1 : (fun x : W ↦ H (1, x)) = restrictSub K₂ := funext fun x ↦ by simp [H]
  rw [hH0, hH1] at hhom
  exact hred1.symm.trans (hhom.trans hred2)

/-- **Leray–Schauder Degree** `leraySchauderDeg B Ω K y : ℤ` on any real Banach space `E`,
defined via a finite-rank Schauder approximation `(V, K')` with error `< δ / 2` (and `0` outside
admissible triples). -/
noncomputable def leraySchauderDeg (B : BrouwerDegreeFamily E)
    (Ω : Set E) (K : E → E) (y : E) : ℤ :=
  @dite ℤ (IsLSAdmissible Ω K y) (Classical.propDecidable _)
    (fun hadm ↦
      let hδ := (Classical.choose_spec (infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1
        hadm.2.2.2.2)).1
      let hex := schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (half_pos hδ)
      let V := Classical.choose hex
      let _hfd : FiniteDimensional ℝ V := Classical.choose (Classical.choose_spec hex)
      let K' := Classical.choose (Classical.choose_spec (Classical.choose_spec hex))
      let Vy : Submodule ℝ E := V ⊔ Submodule.span ℝ {y}
      have : FiniteDimensional ℝ Vy :=
        Submodule.finiteDimensional_sup V (Submodule.span ℝ {y})
      B.deg Vy (restrictSub K') (Subtype.val ⁻¹' Ω)
        ⟨y, Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))⟩)
    (fun _ ↦ 0)

/-- **Well-definedness & Independence of Approximation**: for ANY admissible `(Ω, K, y)`, any gap
`δ` on `frontier Ω`, and ANY finite-rank continuous `K'` into finite-dimensional `V ∋ y` with
`‖K' x - K x‖ < δ / 2` on `closure Ω`, `leraySchauderDeg B Ω K y` equals
`B.deg V (restrictSub K') (Ω ∩ V) y`! Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder degree well-definedness)"]
theorem leraySchauderDeg_eq_approx (B : BrouwerDegreeFamily E)
    {Ω : Set E} {K K' : E → E} {y : E} {δ : ℝ}
    (hadm : IsLSAdmissible Ω K y)
    (hgap : ∀ x ∈ frontier Ω, δ ≤ ‖x - K x - y‖)
    {V : Submodule ℝ E} [FiniteDimensional ℝ V] (hyV : y ∈ V)
    (hK'_c : ContinuousOn K' (closure Ω))
    (hK'_V : ∀ x ∈ closure Ω, K' x ∈ V)
    (hK'_bd : ∀ x ∈ closure Ω, ‖K' x - K x‖ < δ / 2) :
    leraySchauderDeg B Ω K y = B.deg V (restrictSub K') (Subtype.val ⁻¹' Ω) ⟨y, hyV⟩ := by
  unfold leraySchauderDeg
  rw [dite_eq_left hadm]
  dsimp only
  set δ₀ := Classical.choose (infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1
    hadm.2.2.2.2)
  have hδ₀ := Classical.choose_spec (infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1
    hadm.2.2.2.2)
  set V₀ := Classical.choose (schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (half_pos hδ₀.1))
  have : FiniteDimensional ℝ V₀ :=
    Classical.choose (Classical.choose_spec
      (schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (half_pos hδ₀.1)))
  set K₀ := Classical.choose (Classical.choose_spec (Classical.choose_spec
    (schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (half_pos hδ₀.1))))
  have hK₀ := Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (half_pos hδ₀.1))))
  set Vy : Submodule ℝ E := V₀ ⊔ Submodule.span ℝ {y}
  have : FiniteDimensional ℝ Vy :=
    Submodule.finiteDimensional_sup V₀ (Submodule.span ℝ {y})
  exact leraySchauderDeg_approx_eq B hadm.1 hadm.2.1
    (fun x hx ↦ max_le (hgap x hx) (hδ₀.2 x hx))
    (Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))) hyV
    hK₀.1 hK'_c
    (fun x hx ↦ Submodule.mem_sup_left (hK₀.2.1 x hx)) hK'_V
    (fun x hx ↦ (hK₀.2.2 x hx).trans_le (div_le_div_of_nonneg_right (le_max_right δ δ₀) two_pos.le))
    (fun x hx ↦ (hK'_bd x hx).trans_le (div_le_div_of_nonneg_right (le_max_left δ δ₀) two_pos.le))

/-- **Normalization (interior)**: for any bounded open `Ω ⊆ E` and `y ∈ Ω`,
`leraySchauderDeg B Ω 0 y = 1`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder degree normalization)"]
theorem leraySchauderDeg_normalization_mem (B : BrouwerDegreeFamily E)
    {Ω : Set E} {y : E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hy : y ∈ Ω) :
    leraySchauderDeg B Ω 0 y = 1 := by
  have hfr : ∀ x ∈ frontier Ω, x - (0 : E → E) x ≠ y := fun x hx heq ↦ by
    have : x = y := by simpa using heq
    subst this; exact hx.2 (hΩ_open.interior_eq.symm ▸ hy)
  have hadm : IsLSAdmissible Ω 0 y :=
    ⟨hΩ_open, hΩ_bdd, continuousOn_const, by
      have : (0 : E → E) '' closure Ω ⊆ {0} := by rintro _ ⟨_, _, rfl⟩; rfl
      exact (isCompact_singleton (x := (0 : E))).of_isClosed_subset isClosed_closure
        (closure_minimal this isClosed_singleton), hfr⟩
  obtain ⟨δ, hδ, hgap⟩ := infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1 hfr
  let Vy : Submodule ℝ E := Submodule.span ℝ {y}
  have : FiniteDimensional ℝ Vy := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton y)
  have hyV : y ∈ Vy := Submodule.subset_span (Set.mem_singleton y)
  rw [leraySchauderDeg_eq_approx B hadm hgap hyV continuousOn_const (fun _ _ ↦ Vy.zero_mem)
    (fun _ _ ↦ by simpa using half_pos hδ)]
  have hid : restrictSub (V := Vy) (fun _ : E ↦ (0 : E)) = id := funext fun x ↦ Subtype.ext (by
    rw [restrictSub_eq Vy.zero_mem]; simp)
  change B.deg Vy (restrictSub (fun _ : E ↦ (0 : E))) _ _ = 1
  rw [hid]
  exact B.normalization_mem Vy (hΩ_open.preimage continuous_subtype_val)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
      exact ⟨R, fun x hx ↦ hR hx⟩)) hy

/-- **Normalization (exterior)**: for any bounded open `Ω ⊆ E` and `y ∉ closure Ω`,
`leraySchauderDeg B Ω 0 y = 0`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder degree normalization outside closure)"]
theorem leraySchauderDeg_normalization_not_mem (B : BrouwerDegreeFamily E)
    {Ω : Set E} {y : E} (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hy : y ∉ closure Ω) :
    leraySchauderDeg B Ω 0 y = 0 := by
  have hfr : ∀ x ∈ frontier Ω, x - (0 : E → E) x ≠ y := fun x hx heq ↦ by
    have : x = y := by simpa using heq
    subst this; exact hy (frontier_subset_closure hx)
  have hadm : IsLSAdmissible Ω 0 y :=
    ⟨hΩ_open, hΩ_bdd, continuousOn_const, by
      have : (0 : E → E) '' closure Ω ⊆ {0} := by rintro _ ⟨_, _, rfl⟩; rfl
      exact (isCompact_singleton (x := (0 : E))).of_isClosed_subset isClosed_closure
        (closure_minimal this isClosed_singleton), hfr⟩
  obtain ⟨δ, hδ, hgap⟩ := infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1 hfr
  let Vy : Submodule ℝ E := Submodule.span ℝ {y}
  have : FiniteDimensional ℝ Vy := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton y)
  have hyV : y ∈ Vy := Submodule.subset_span (Set.mem_singleton y)
  rw [leraySchauderDeg_eq_approx B hadm hgap hyV continuousOn_const (fun _ _ ↦ Vy.zero_mem)
    (fun _ _ ↦ by simpa using half_pos hδ)]
  have hid : restrictSub (V := Vy) (fun _ : E ↦ (0 : E)) = id := funext fun x ↦ Subtype.ext (by
    rw [restrictSub_eq Vy.zero_mem]; simp)
  change B.deg Vy (restrictSub (fun _ : E ↦ (0 : E))) _ _ = 0
  rw [hid]
  exact B.normalization_not_mem Vy (hΩ_open.preimage continuous_subtype_val)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
      exact ⟨R, fun x hx ↦ hR hx⟩))
    (fun hmem ↦ hy (closure_preimage_val_subset hmem))

/-- **Existence (Leray–Schauder Kronecker Principle)**:
if `leraySchauderDeg B Ω K y ≠ 0` (for admissible `(Ω, K, y)`), then
**`∃ x ∈ Ω, x - K x = y`**! Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder existence theorem)"]
theorem leraySchauderDeg_existence (B : BrouwerDegreeFamily E)
    {Ω : Set E} {K : E → E} {y : E}
    (hadm : IsLSAdmissible Ω K y) (hne : leraySchauderDeg B Ω K y ≠ 0) :
    ∃ x ∈ Ω, x - K x = y := by
  obtain ⟨δ, hδ, hgap⟩ := infDist_frontier_pos_of_compact hadm.2.2.1 hadm.2.2.2.1 hadm.2.2.2.2
  have hex : ∀ n : ℕ, ∃ x ∈ Ω, ‖x - K x - y‖ < min (δ / 2) (((n : ℝ) + 1)⁻¹) := fun n ↦ by
    set ε : ℝ := min (δ / 2) (((n : ℝ) + 1)⁻¹)
    obtain ⟨V, hfd, Kε, hKε_c, hKε_V, hKε_bd⟩ :=
      schauder_compact_approx hadm.2.2.1 hadm.2.2.2.1 (by positivity : 0 < ε)
    have : FiniteDimensional ℝ V := hfd
    let Vy : Submodule ℝ E := V ⊔ Submodule.span ℝ {y}
    have : FiniteDimensional ℝ Vy := Submodule.finiteDimensional_sup V (Submodule.span ℝ {y})
    have hyV : y ∈ Vy := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))
    have hKε_Vy : ∀ x ∈ closure Ω, Kε x ∈ Vy := fun x hx ↦ Submodule.mem_sup_left (hKε_V x hx)
    have hdeg_eq := leraySchauderDeg_eq_approx B hadm hgap hyV hKε_c hKε_Vy
      (fun x hx ↦ lt_of_lt_of_le (hKε_bd x hx) (min_le_left _ _))
    have hfr_ε : ∀ x ∈ frontier (Subtype.val ⁻¹' Ω : Set Vy),
        restrictSub Kε x ≠ ⟨y, hyV⟩ := fun x hx heq ↦ by
      have hx_fr : x.1 ∈ frontier Ω := frontier_preimage_val_subset hx
      have hx_cl : x.1 ∈ closure Ω := frontier_subset_closure hx_fr
      have hval : x.1 - Kε x.1 = y :=
        (restrictSub_eq (hKε_Vy x.1 hx_cl)).symm.trans (congrArg Subtype.val heq)
      have hbd := lt_of_lt_of_le (hKε_bd x.1 hx_cl) (min_le_left _ _)
      have : ‖x.1 - K x.1 - y‖ = ‖Kε x.1 - K x.1‖ := by
        rw [← hval]; congr 1; abel
      linarith [hgap x.1 hx_fr, norm_nonneg (Kε x.1 - K x.1)]
    obtain ⟨x, hxΩ, hx_eq⟩ := B.existence Vy (hadm.1.preimage continuous_subtype_val)
      (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
        obtain ⟨R, hR⟩ := hadm.2.1.subset_closedBall (0 : E)
        exact ⟨R, fun z hz ↦ hR hz⟩))
      (continuousOn_restrictSub hKε_c hKε_Vy) hfr_ε (hdeg_eq ▸ hne)
    refine ⟨x.1, hxΩ, ?_⟩
    have hval : x.1 - Kε x.1 = y :=
      (restrictSub_eq (hKε_Vy x.1 (subset_closure hxΩ))).symm.trans
        (congrArg Subtype.val hx_eq)
    have : x.1 - K x.1 - y = Kε x.1 - K x.1 := by rw [← hval]; abel
    rw [this]; exact hKε_bd x.1 (subset_closure hxΩ)
  choose xn hxnΩ hxn_lt using hex
  have hKxn : ∀ n : ℕ, K (xn n) ∈ closure (K '' closure Ω) := fun n ↦
    subset_closure ⟨xn n, subset_closure (hxnΩ n), rfl⟩
  obtain ⟨z, _, σ, hσ_mono, hz⟩ := hadm.2.2.2.1.tendsto_subseq hKxn
  have hdiff0 : Tendsto (fun k : ℕ ↦ xn (σ k) - K (xn (σ k)) - y) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ (hxn_lt (σ k)).le.trans (min_le_right _ _))
      (tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
        hσ_mono.tendsto_atTop))
  have hx_lim : Tendsto (fun k : ℕ ↦ xn (σ k)) atTop (𝓝 (y + z)) := by
    have h1 := (hdiff0.add hz).add_const y
    refine (by simpa [add_comm, add_left_comm] using h1 :
      Tendsto (fun k ↦ (xn (σ k) - K (xn (σ k)) - y) + K (xn (σ k)) + y) atTop (𝓝 (y + z))).congr
      fun k ↦ by abel
  have hyz_cl : y + z ∈ closure Ω :=
    isClosed_closure.mem_of_tendsto hx_lim
      (Eventually.of_forall fun k ↦ subset_closure (hxnΩ (σ k)))
  have hK_lim : Tendsto (fun k : ℕ ↦ K (xn (σ k))) atTop (𝓝 (K (y + z))) :=
    (hadm.2.2.1 (y + z) hyz_cl).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
        (Eventually.of_forall fun k ↦ subset_closure (hxnΩ (σ k))))
  have heq : (y + z) - K (y + z) = y := by
    rw [← tendsto_nhds_unique hz hK_lim]; abel
  have hyz_Ω : y + z ∈ Ω := by
    by_contra hnot
    have hfr : y + z ∈ frontier Ω := ⟨hyz_cl, by rwa [hadm.1.interior_eq]⟩
    exact hadm.2.2.2.2 (y + z) hfr heq
  exact ⟨y + z, hyz_Ω, heq⟩

/-- **Homotopy Invariance of Leray–Schauder Degree**:
if `H : ℝ × E → E` is continuous and compact on `Icc 0 1 × closure Ω` and avoids `y` on
`Icc 0 1 × frontier Ω`, then
`leraySchauderDeg B Ω (fun x ↦ H (0, x)) y = leraySchauderDeg B Ω (fun x ↦ H (1, x)) y`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder homotopy invariance)"]
theorem leraySchauderDeg_homotopy (B : BrouwerDegreeFamily E)
    {Ω : Set E} {H : ℝ × E → E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω))
    (hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))))
    (hH_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x - H (t, x) ≠ y) :
    leraySchauderDeg B Ω (fun x ↦ H (0, x)) y = leraySchauderDeg B Ω (fun x ↦ H (1, x)) y := by
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, δ ≤ ‖x - H (t, x) - y‖ := by
    by_contra hnot; push Not at hnot
    have hex : ∀ n : ℕ, ∃ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ frontier Ω,
        ‖x - H (t, x) - y‖ < ((n : ℝ) + 1)⁻¹ := fun n ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
    choose tn htn xn hxn hlt using hex
    obtain ⟨t₀, ht₀, σ₁, hσ₁, ht_lim⟩ := isCompact_Icc.tendsto_subseq htn
    obtain ⟨z, _, σ₂, hσ₂, hz_lim⟩ := hH_comp.tendsto_subseq fun k ↦
      subset_closure ⟨(tn (σ₁ k), xn (σ₁ k)), ⟨htn (σ₁ k), frontier_subset_closure (hxn (σ₁ k))⟩,
        rfl⟩
    let σ := σ₁ ∘ σ₂
    have hdiff0 : Tendsto (fun k : ℕ ↦ xn (σ k) - H (tn (σ k), xn (σ k)) - y) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hlt (σ k)).le)
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
            (hσ₁.comp hσ₂).tendsto_atTop))
    have hx_lim : Tendsto (fun k : ℕ ↦ xn (σ k)) atTop (𝓝 (y + z)) := by
      have h1 := ((hdiff0.add hz_lim).add_const y)
      have h2 : (0 : E) + z + y = y + z := by abel
      rw [h2] at h1
      exact h1.congr fun k ↦ by simp only [σ, Function.comp_apply]; abel
    have hyz_fr : y + z ∈ frontier Ω :=
      isClosed_frontier.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hxn (σ k))
    have hpair : Tendsto (fun k : ℕ ↦ (tn (σ k), xn (σ k))) atTop (𝓝 (t₀, y + z)) :=
      (ht_lim.comp hσ₂.tendsto_atTop).prodMk_nhds hx_lim
    have hH_lim : Tendsto (fun k : ℕ ↦ H (tn (σ k), xn (σ k))) atTop (𝓝 (H (t₀, y + z))) :=
      (hH_cont (t₀, y + z) ⟨ht₀, frontier_subset_closure hyz_fr⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hpair
          (Eventually.of_forall fun k ↦ ⟨htn (σ k), frontier_subset_closure (hxn (σ k))⟩))
    have hz_eq : z = H (t₀, y + z) := tendsto_nhds_unique hz_lim hH_lim
    exact hH_fr t₀ ht₀ (y + z) hyz_fr (by rw [← hz_eq]; abel)
  obtain ⟨δ, hδ, hgap⟩ := hgap_ex
  have hadm_t : ∀ t ∈ Icc (0 : ℝ) 1, IsLSAdmissible Ω (fun x ↦ H (t, x)) y := fun t ht ↦
    ⟨hΩ_open, hΩ_bdd, hH_cont.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun x hx ↦ ⟨ht, hx⟩),
      hH_comp.of_isClosed_subset isClosed_closure
        (closure_mono (by rintro _ ⟨x, hx, rfl⟩; exact ⟨(t, x), ⟨ht, hx⟩, rfl⟩)),
      hH_fr t ht⟩
  obtain ⟨V, hfd, Hε, hHε_c, hHε_V, hHε_bd⟩ :=
    schauder_compact_approx (S := Icc (0 : ℝ) 1 ×ˢ closure Ω) hH_cont hH_comp (half_pos hδ)
  have : FiniteDimensional ℝ V := hfd
  let Vy : Submodule ℝ E := V ⊔ Submodule.span ℝ {y}
  have : FiniteDimensional ℝ Vy := Submodule.finiteDimensional_sup V (Submodule.span ℝ {y})
  have hyV : y ∈ Vy := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))
  have hHε_Vy : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ closure Ω, Hε p ∈ Vy :=
    fun p hp ↦ Submodule.mem_sup_left (hHε_V p hp)
  have h0_eq := leraySchauderDeg_eq_approx B (hadm_t 0 ⟨le_rfl, zero_le_one⟩)
    (hgap 0 ⟨le_rfl, zero_le_one⟩) hyV
    (hHε_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
    (fun x hx ↦ hHε_Vy (0, x) ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
    (fun x hx ↦ hHε_bd (0, x) ⟨⟨le_rfl, zero_le_one⟩, hx⟩)
  have h1_eq := leraySchauderDeg_eq_approx B (hadm_t 1 ⟨zero_le_one, le_rfl⟩)
    (hgap 1 ⟨zero_le_one, le_rfl⟩) hyV
    (hHε_c.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x hx ↦ ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
    (fun x hx ↦ hHε_Vy (1, x) ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
    (fun x hx ↦ hHε_bd (1, x) ⟨⟨zero_le_one, le_rfl⟩, hx⟩)
  rw [h0_eq, h1_eq]
  let H_Vy : ℝ × Vy → Vy := fun p ↦ restrictSub (fun x ↦ Hε (p.1, x)) p.2
  have hH_Vy_c : ContinuousOn H_Vy (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set Vy)) := by
    have hraw : ContinuousOn (fun p : ℝ × Vy ↦ p.2.1 - Hε (p.1, p.2.1))
        (Icc (0 : ℝ) 1 ×ˢ closure (Subtype.val ⁻¹' Ω : Set Vy)) :=
      (continuous_subtype_val.comp continuous_snd).continuousOn.sub
        (hHε_c.comp
          (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).continuousOn
          fun _ hp ↦ ⟨hp.1, closure_preimage_val_subset hp.2⟩)
    refine continuousOn_iff_continuous_domRestrict.mpr ?_
    exact Continuous.subtype_mk (hraw.domRestrict.congr fun p ↦
      (restrictSub_eq (V := Vy) (K := fun x ↦ Hε (p.1.1, x)) (x := p.1.2)
        (hHε_Vy (p.1.1, p.1.2.1) ⟨p.2.1, closure_preimage_val_subset p.2.2⟩)).symm) _
  have hH_Vy_fr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier (Subtype.val ⁻¹' Ω : Set Vy),
      H_Vy (t, x) ≠ ⟨y, hyV⟩ := fun t ht x hx heq ↦ by
    have hx_fr : x.1 ∈ frontier Ω := frontier_preimage_val_subset hx
    have hx_cl : x.1 ∈ closure Ω := frontier_subset_closure hx_fr
    have hval : x.1 - Hε (t, x.1) = y :=
      (restrictSub_eq (V := Vy) (K := fun z ↦ Hε (t, z)) (x := x)
        (hHε_Vy (t, x.1) ⟨ht, hx_cl⟩)).symm.trans (congrArg Subtype.val heq)
    have : ‖x.1 - H (t, x.1) - y‖ = ‖Hε (t, x.1) - H (t, x.1)‖ := by
      rw [← hval]; congr 1; abel
    linarith [hgap t ht x.1 hx_fr, hHε_bd (t, x.1) ⟨ht, hx_cl⟩]
  exact B.homotopy Vy (hΩ_open.preimage continuous_subtype_val)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
      exact ⟨R, fun z hz ↦ hR hz⟩))
    hH_Vy_c hH_Vy_fr

/-- **Domain Additivity of Leray–Schauder Degree**:
for disjoint open `Ω₁, Ω₂ ⊆ Ω` with `∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), x - K x ≠ y`,
`leraySchauderDeg B Ω K y = leraySchauderDeg B Ω₁ K y + leraySchauderDeg B Ω₂ K y`.
Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder domain additivity)"]
theorem leraySchauderDeg_additivity (B : BrouwerDegreeFamily E)
    {Ω Ω₁ Ω₂ : Set E} {K : E → E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (hΩ₁_open : IsOpen Ω₁) (hΩ₂_open : IsOpen Ω₂)
    (hsub₁ : Ω₁ ⊆ Ω) (hsub₂ : Ω₂ ⊆ Ω) (hdisj : Disjoint Ω₁ Ω₂)
    (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : IsCompact (closure (K '' closure Ω)))
    (hsep : ∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), x - K x ≠ y) :
    leraySchauderDeg B Ω K y = leraySchauderDeg B Ω₁ K y + leraySchauderDeg B Ω₂ K y := by
  have hfr_sub : frontier Ω ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨frontier_subset_closure hx, fun hmem ↦ hx.2 (by
      rw [hΩ_open.interior_eq]
      rcases hmem with h1 | h2
      · exact hsub₁ h1
      · exact hsub₂ h2)⟩
  have hfr1_sub : frontier Ω₁ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨closure_mono hsub₁ (frontier_subset_closure hx), fun hmem ↦ by
      rcases hmem with h1 | h2
      · exact hx.2 (hΩ₁_open.interior_eq.symm ▸ h1)
      · exact Set.disjoint_left.mp (hdisj.closure_left hΩ₂_open) (frontier_subset_closure hx) h2⟩
  have hfr2_sub : frontier Ω₂ ⊆ closure Ω \ (Ω₁ ∪ Ω₂) := fun x hx ↦
    ⟨closure_mono hsub₂ (frontier_subset_closure hx), fun hmem ↦ by
      rcases hmem with h1 | h2
      · exact Set.disjoint_left.mp (hdisj.symm.closure_left hΩ₁_open)
          (frontier_subset_closure hx) h1
      · exact hx.2 (hΩ₂_open.interior_eq.symm ▸ h2)⟩
  have hgap_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), δ ≤ ‖x - K x - y‖ := by
    by_contra hnot; push Not at hnot
    have hex : ∀ n : ℕ, ∃ x ∈ closure Ω \ (Ω₁ ∪ Ω₂), ‖x - K x - y‖ < ((n : ℝ) + 1)⁻¹ :=
      fun n ↦ hnot ((n : ℝ) + 1)⁻¹ (by positivity)
    choose xn hxn hlt using hex
    obtain ⟨z, _, σ, hσ, hz⟩ := hK_comp.tendsto_subseq fun n ↦
      subset_closure ⟨xn n, (hxn n).1, rfl⟩
    have hdiff0 : Tendsto (fun k : ℕ ↦ xn (σ k) - K (xn (σ k)) - y) atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ (hlt (σ k)).le)
        (tendsto_inv_atTop_zero.comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp
            hσ.tendsto_atTop))
    have hx_lim : Tendsto (fun k : ℕ ↦ xn (σ k)) atTop (𝓝 (y + z)) := by
      have h1 := (hdiff0.add hz).add_const y
      refine (by simpa [add_comm, add_left_comm] using h1 :
        Tendsto (fun k ↦ (xn (σ k) - K (xn (σ k)) - y) + K (xn (σ k)) + y) atTop (𝓝 (y + z))).congr
        fun k ↦ by abel
    have hS_closed : IsClosed (closure Ω \ (Ω₁ ∪ Ω₂)) :=
      isClosed_closure.sdiff (hΩ₁_open.union hΩ₂_open)
    have hyz_S : y + z ∈ closure Ω \ (Ω₁ ∪ Ω₂) :=
      hS_closed.mem_of_tendsto hx_lim (Eventually.of_forall fun k ↦ hxn (σ k))
    have hK_lim : Tendsto (fun k : ℕ ↦ K (xn (σ k))) atTop (𝓝 (K (y + z))) :=
      (hK_cont (y + z) hyz_S.1).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hx_lim
          (Eventually.of_forall fun k ↦ (hxn (σ k)).1))
    exact hsep (y + z) hyz_S (by rw [← tendsto_nhds_unique hz hK_lim]; abel)
  obtain ⟨δ, hδ, hgap⟩ := hgap_ex
  have hadm : IsLSAdmissible Ω K y :=
    ⟨hΩ_open, hΩ_bdd, hK_cont, hK_comp, fun x hx ↦ hsep x (hfr_sub hx)⟩
  have hadm₁ : IsLSAdmissible Ω₁ K y :=
    ⟨hΩ₁_open, hΩ_bdd.subset hsub₁, hK_cont.mono (closure_mono hsub₁),
      hK_comp.of_isClosed_subset isClosed_closure
        (closure_mono (image_mono (closure_mono hsub₁))),
      fun x hx ↦ hsep x (hfr1_sub hx)⟩
  have hadm₂ : IsLSAdmissible Ω₂ K y :=
    ⟨hΩ₂_open, hΩ_bdd.subset hsub₂, hK_cont.mono (closure_mono hsub₂),
      hK_comp.of_isClosed_subset isClosed_closure
        (closure_mono (image_mono (closure_mono hsub₂))),
      fun x hx ↦ hsep x (hfr2_sub hx)⟩
  obtain ⟨V, hfd, Kε, hKε_c, hKε_V, hKε_bd⟩ :=
    schauder_compact_approx hK_cont hK_comp (half_pos hδ)
  have : FiniteDimensional ℝ V := hfd
  let Vy : Submodule ℝ E := V ⊔ Submodule.span ℝ {y}
  have : FiniteDimensional ℝ Vy := Submodule.finiteDimensional_sup V (Submodule.span ℝ {y})
  have hyV : y ∈ Vy := Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton y))
  have hKε_Vy : ∀ x ∈ closure Ω, Kε x ∈ Vy := fun x hx ↦ Submodule.mem_sup_left (hKε_V x hx)
  rw [leraySchauderDeg_eq_approx B hadm (fun x hx ↦ hgap x (hfr_sub hx)) hyV hKε_c hKε_Vy hKε_bd,
    leraySchauderDeg_eq_approx B hadm₁ (fun x hx ↦ hgap x (hfr1_sub hx)) hyV
      (hKε_c.mono (closure_mono hsub₁)) (fun x hx ↦ hKε_Vy x (closure_mono hsub₁ hx))
      (fun x hx ↦ hKε_bd x (closure_mono hsub₁ hx)),
    leraySchauderDeg_eq_approx B hadm₂ (fun x hx ↦ hgap x (hfr2_sub hx)) hyV
      (hKε_c.mono (closure_mono hsub₂)) (fun x hx ↦ hKε_Vy x (closure_mono hsub₂ hx))
      (fun x hx ↦ hKε_bd x (closure_mono hsub₂ hx))]
  refine B.additivity Vy (hΩ_open.preimage continuous_subtype_val)
    (Metric.isBounded_iff_subset_closedBall 0 |>.mpr (by
      obtain ⟨R, hR⟩ := hΩ_bdd.subset_closedBall (0 : E)
      exact ⟨R, fun z hz ↦ hR hz⟩))
    (hΩ₁_open.preimage continuous_subtype_val) (hΩ₂_open.preimage continuous_subtype_val)
    (preimage_mono hsub₁) (preimage_mono hsub₂) (hdisj.preimage Subtype.val)
    (continuousOn_restrictSub hKε_c hKε_Vy) fun x hx heq ↦ ?_
  have hx_S : x.1 ∈ closure Ω \ (Ω₁ ∪ Ω₂) := ⟨closure_preimage_val_subset hx.1, hx.2⟩
  have hval : x.1 - Kε x.1 = y :=
    (restrictSub_eq (hKε_Vy x.1 hx_S.1)).symm.trans (congrArg Subtype.val heq)
  have : ‖x.1 - K x.1 - y‖ = ‖Kε x.1 - K x.1‖ := by
    rw [← hval]; congr 1; abel
  linarith [hgap x.1 hx_S, hKε_bd x.1 hx_S.1, norm_nonneg (Kε x.1 - K x.1)]

/-- **Excision Property of Leray–Schauder Degree**:
if `F` is closed and `∀ x ∈ F ∩ closure Ω, x - K x ≠ y`, then
`leraySchauderDeg B (Ω \ F) K y = leraySchauderDeg B Ω K y`. Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder excision property)"]
theorem leraySchauderDeg_excision (B : BrouwerDegreeFamily E)
    {Ω F : Set E} {K : E → E} {y : E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hF_closed : IsClosed F)
    (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : IsCompact (closure (K '' closure Ω)))
    (hexc : ∀ x ∈ F ∩ closure Ω, x - K x ≠ y)
    (hfr : ∀ x ∈ frontier Ω, x - K x ≠ y) :
    leraySchauderDeg B (Ω \ F) K y = leraySchauderDeg B Ω K y := by
  have hadd := leraySchauderDeg_additivity B hΩ_open hΩ_bdd
    (hΩ_open.sdiff hF_closed) isOpen_empty sdiff_subset (empty_subset _)
    (disjoint_empty _) hK_cont hK_comp (fun x hx ↦ by
      by_cases hxF : x ∈ F
      · exact hexc x ⟨hxF, hx.1⟩
      · have hnotΩ : x ∉ Ω := fun hΩ ↦ hx.2 (Or.inl ⟨hΩ, hxF⟩)
        exact hfr x ⟨hx.1, by rw [hΩ_open.interior_eq]; exact hnotΩ⟩)
  have hempty : leraySchauderDeg B (∅ : Set E) K y = 0 := by
    have hadm0 : IsLSAdmissible (∅ : Set E) K y :=
      ⟨isOpen_empty, Bornology.isBounded_empty,
        by rw [closure_empty]; exact continuousOn_empty K, by simp, by simp⟩
    let Vy : Submodule ℝ E := Submodule.span ℝ {y}
    have : FiniteDimensional ℝ Vy := FiniteDimensional.span_of_finite ℝ (Set.finite_singleton y)
    have hyV : y ∈ Vy := Submodule.subset_span (Set.mem_singleton y)
    rw [leraySchauderDeg_eq_approx B hadm0 (K' := K) (δ := 1) (by simp) hyV
      (by rw [closure_empty]; exact continuousOn_empty K) (by simp) (by simp)]
    by_contra hne
    obtain ⟨x, hx, _⟩ := B.existence Vy isOpen_empty Bornology.isBounded_empty
      (by simp) (by simp) hne
    exact hx
  rw [hempty, add_zero] at hadd
  exact hadd.symm

/-- **Degree-Theoretic Leray–Schauder Continuation Theorem**:
for any bounded open `Ω ⊆ E` containing `0` and any continuous compact `K` on `closure Ω`
such that `x ≠ t • K x` for all `t ∈ [0, 1]` and all `x ∈ frontier Ω`, proves
`leraySchauderDeg B Ω K 0 = 1` AND **`∃ x ∈ Ω, K x = x`**! Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 6 (Leray–Schauder continuation principle)"]
theorem leraySchauderDeg_schaefer (B : BrouwerDegreeFamily E)
    {Ω : Set E} {K : E → E}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (h0 : (0 : E) ∈ Ω)
    (hK_cont : ContinuousOn K (closure Ω))
    (hK_comp : IsCompact (closure (K '' closure Ω)))
    (hbdry : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x ∈ frontier Ω, x ≠ t • K x) :
    leraySchauderDeg B Ω K 0 = 1 ∧ ∃ x ∈ Ω, K x = x := by
  let H : ℝ × E → E := fun p ↦ p.1 • K p.2
  have hH_cont : ContinuousOn H (Icc (0 : ℝ) 1 ×ˢ closure Ω) :=
    continuous_fst.continuousOn.smul
      (hK_cont.comp continuous_snd.continuousOn fun _ hp ↦ hp.2)
  have hH_comp : IsCompact (closure (H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω))) := by
    have hmul_c : Continuous (fun p : ℝ × E ↦ p.1 • p.2) := continuous_smul
    have hprod_c : IsCompact (Icc (0 : ℝ) 1 ×ˢ closure (K '' closure Ω)) :=
      isCompact_Icc.prod hK_comp
    have hsub : H '' (Icc (0 : ℝ) 1 ×ˢ closure Ω) ⊆
        (fun p : ℝ × E ↦ p.1 • p.2) '' (Icc (0 : ℝ) 1 ×ˢ closure (K '' closure Ω)) := by
      rintro _ ⟨⟨t, x⟩, ⟨ht, hx⟩, rfl⟩
      exact ⟨(t, K x), ⟨ht, subset_closure ⟨x, hx, rfl⟩⟩, rfl⟩
    exact (hprod_c.image hmul_c).of_isClosed_subset isClosed_closure
      (closure_minimal hsub (hprod_c.image hmul_c).isClosed)
  have hhom := leraySchauderDeg_homotopy B hΩ_open hΩ_bdd hH_cont hH_comp
    fun t ht x hx heq ↦ hbdry t ht x hx (sub_eq_zero.mp heq)
  have hH0 : (fun x : E ↦ H (0, x)) = 0 := funext fun _ ↦ by simp [H]
  have hH1 : (fun x : E ↦ H (1, x)) = K := funext fun _ ↦ by simp [H]
  rw [hH0, hH1, leraySchauderDeg_normalization_mem B hΩ_open hΩ_bdd h0] at hhom
  have hdeg1 : leraySchauderDeg B Ω K 0 = 1 := hhom.symm
  have hadm : IsLSAdmissible Ω K 0 :=
    ⟨hΩ_open, hΩ_bdd, hK_cont, hK_comp,
      fun x hx heq ↦ hbdry 1 ⟨zero_le_one, le_rfl⟩ x hx (by simpa using sub_eq_zero.mp heq)⟩
  obtain ⟨x, hxΩ, hx_eq⟩ := leraySchauderDeg_existence B hadm (by omega)
  exact ⟨hdeg1, x, hxΩ, (sub_eq_zero.mp hx_eq).symm⟩

end LeraySchauderDegree

end OptimizationDynamics.Foundations.Topology.LeraySchauderDegree
