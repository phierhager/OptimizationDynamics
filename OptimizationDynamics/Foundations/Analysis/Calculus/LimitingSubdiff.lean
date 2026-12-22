/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from PaperLib/Optimization/VariationalAnalysis/LimitingSubdiff.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026f]).
Changes: selected core calculus, shared regular subdifferentials and normal cones,
standard Set.indicator rather than a second characteristic-indicator definition,
Lean/mathlib v4.34.1 imports, namespace, provenance, and statement pins.
The upstream KL predicates and uniformization are not included here.
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.VariationalGeometry
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Calculus.ContDiff.Comp
import OptimizationDynamics.Meta.Provenance

/-!
# Norm-limiting subdifferentials

Limiting subgradients are actual norm limits of regular subgradients at nearby points,
with convergence of finite function values. The graph is closed under this energy
convergence. Fermat, separable product, continuous linear equivalence, indicator-normal,
and C¹ smooth perturbation rules reuse the existing regular subdifferential and normal cones.

For a set `S`, its zero/positive-infinity indicator is represented by the existing
`Sᶜ.indicator (fun _ ↦ (⊤ : EReal))`. Identification with limiting normals at every point
requires closedness of `S`; at feasible points no closedness is needed.

This norm-sequential construction does not assert an equivalence with weak-star limiting
subdifferentials in arbitrary infinite-dimensional Banach spaces.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace OptimizationDynamics.VariationalAnalysis

private lemma tendsto_of_dist_lt_one_div {α : Type*} [PseudoMetricSpace α]
    {a b : ℕ → α} {c : α}
    (hab : ∀ k, dist (a k) (b k) < (1 : ℝ) / (k + 1)) (hbc : Tendsto b atTop (𝓝 c)) :
    Tendsto a atTop (𝓝 c) := by
  rw [Metric.tendsto_atTop] at hbc ⊢
  intro ε hε
  obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
  obtain ⟨K₂, hK₂⟩ := hbc (ε / 2) (half_pos hε)
  refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
  have h1 : dist (a k) (b k) < ε / 2 := by
    have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
    refine (hab k).trans_le (le_trans ?_ hK₁.le); gcongr
  have h2 : dist (b k) c < ε / 2 := hK₂ k ((le_max_right _ _).trans hk)
  calc dist (a k) c ≤ dist (a k) (b k) + dist (b k) c := dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

private lemma ereal_coe_finset_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : EReal) = ∑ i ∈ s, (f i : EReal) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, EReal.coe_add, ih, Finset.sum_insert ha]

private lemma tendsto_finset_sum_nhds {ι α : Type*} [AddCommMonoid α] [TopologicalSpace α]
    [ContinuousAdd α] (s : Finset ι) {f : ι → ℕ → α} {a : ι → α}
    (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (a i))) :
    Tendsto (fun n ↦ ∑ i ∈ s, f i n) atTop (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    have h1 := hf i (Finset.mem_insert_self i s)
    have h2 := ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    simpa [Finset.sum_insert hi] using h1.add h2

/-! ### Limiting Subdifferential and Graph Closedness -/

section LimitingSubdiffBasic

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The norm-limiting subdifferential of `φ : E → EReal` at `x : E`, empty when
`φ x = ⊥` or `φ x = ⊤`, and otherwise consisting of all norm limits `η n → ξ` of Fréchet
subgradients `η n ∈ frechetSubdiff φ (u n)` along `u n → x` with `(φ (u n)).toReal → (φ x).toReal`.
-/
def limitingSubdiff (φ : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
    ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧
        Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
        Tendsto η atTop (𝓝 ξ)}

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.limitingSubdiff`. -/
theorem limitingSubdiff_def (φ : E → EReal) (x : E) :
    limitingSubdiff φ x =
      {ξ | φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
          (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
            Tendsto η atTop (𝓝 ξ)} := rfl

/-- Membership characterization for `OptimizationDynamics.VariationalAnalysis.limitingSubdiff`. -/
@[simp, grind =]
theorem mem_limitingSubdiff_iff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingSubdiff φ x ↔
      φ x ≠ ⊥ ∧ φ x ≠ ⊤ ∧
        ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
          (∀ n, η n ∈ frechetSubdiff φ (u n)) ∧
            Tendsto u atTop (𝓝 x) ∧
            Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal) ∧
            Tendsto η atTop (𝓝 ξ) := Iff.rfl

/-- Every Fréchet subgradient of `φ` at `x` belongs to `limitingSubdiff φ x`. -/
theorem frechetSubdiff_subset_limitingSubdiff (φ : E → EReal) (x : E) :
    frechetSubdiff φ x ⊆ limitingSubdiff φ x :=
  fun ξ hξ ↦ ⟨hξ.1, hξ.2.1, fun _ ↦ x, fun _ ↦ ξ, fun _ ↦ hξ,
    tendsto_const_nhds, tendsto_const_nhds, tendsto_const_nhds⟩

/-- Where `φ x = ⊥`, `limitingSubdiff φ x` is empty. -/
theorem limitingSubdiff_eq_empty_of_eq_bot {φ : E → EReal} {x : E} (hx : φ x = ⊥) :
    limitingSubdiff φ x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `φ x = ⊤`, `limitingSubdiff φ x` is empty. -/
theorem limitingSubdiff_eq_empty_of_eq_top {φ : E → EReal} {x : E} (hx : φ x = ⊤) :
    limitingSubdiff φ x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- Any point admitting a limiting subgradient satisfies `φ x ≠ ⊥`. -/
theorem ne_bot_of_mem_limitingSubdiff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff φ x) : φ x ≠ ⊥ := hξ.1

/-- Any point admitting a limiting subgradient satisfies `φ x ≠ ⊤`. -/
theorem ne_top_of_mem_limitingSubdiff {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hξ : ξ ∈ limitingSubdiff φ x) : φ x ≠ ⊤ := hξ.2.1

/-- **Sequential graph closure (robustness) of `limitingSubdiff`**: if `φ x` is finite,
`u n → x`, `(φ (u n)).toReal → (φ x).toReal`, `η n ∈ limitingSubdiff φ (u n)`, and `η n → ξ`,
then `ξ ∈ limitingSubdiff φ x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_of_tendsto {φ : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    {u : ℕ → E} {η : ℕ → E →L[ℝ] ℝ}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤)
    (hmem : ∀ n, η n ∈ limitingSubdiff φ (u n))
    (hu : Tendsto u atTop (𝓝 x))
    (hval : Tendsto (fun n ↦ (φ (u n)).toReal) atTop (𝓝 (φ x).toReal))
    (hη : Tendsto η atTop (𝓝 ξ)) :
    ξ ∈ limitingSubdiff φ x := by
  have hex (k : ℕ) : ∃ y ζ, ζ ∈ frechetSubdiff φ y ∧
      dist y (u k) < (1 : ℝ) / (k + 1) ∧
      dist (φ y).toReal (φ (u k)).toReal < (1 : ℝ) / (k + 1) ∧
      dist ζ (η k) < (1 : ℝ) / (k + 1) := by
    rcases hmem k with ⟨_, _, v, ζ, hvζ, hv, hφv, hζ⟩
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hv (1 / (k + 1)) hk
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hφv (1 / (k + 1)) hk
    obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hζ (1 / (k + 1)) hk
    let N : ℕ := max N₁ (max N₂ N₃)
    exact ⟨v N, ζ N, hvζ N,
      hN₁ N (le_max_left _ _),
      hN₂ N ((le_max_left _ _).trans (le_max_right _ _)),
      hN₃ N ((le_max_right _ _).trans (le_max_right _ _))⟩
  choose v ζ hmem' hv hφv hζ using hex
  exact ⟨hbot, htop, v, ζ, hmem',
    tendsto_of_dist_lt_one_div hv hu,
    tendsto_of_dist_lt_one_div hφv hval,
    tendsto_of_dist_lt_one_div hζ hη⟩

/-- At every point `x : E`, `limitingSubdiff φ x` is closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_limitingSubdiff (φ : E → EReal) (x : E) : IsClosed (limitingSubdiff φ x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro η ξ hη hlim
  exact mem_limitingSubdiff_of_tendsto (hη 0).1 (hη 0).2.1 hη
    tendsto_const_nhds tendsto_const_nhds hlim

/-! ### Fermat Optimality Rules -/

/-- Unconstrained local Fermat rule for the limiting subdifferential: at any local minimizer `x`
where `φ x` is finite, `0 ∈ limitingSubdiff φ x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem zero_mem_limitingSubdiff_of_isLocalMin {φ : E → EReal} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hmin : IsLocalMin φ x) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
  frechetSubdiff_subset_limitingSubdiff φ x
    (zero_mem_frechetSubdiff_of_isLocalMin hbot htop hmin)

/-- Fermat rule on a neighborhood: if `x` minimizes `φ` on `S ∈ 𝓝 x` and `φ x` is finite, then
`0 ∈ limitingSubdiff φ x`. -/
theorem zero_mem_limitingSubdiff_of_isMinOn {φ : E → EReal} {S : Set E} {x : E}
    (hbot : φ x ≠ ⊥) (htop : φ x ≠ ⊤) (hS : S ∈ 𝓝 x) (hmin : IsMinOn φ S x) :
    (0 : E →L[ℝ] ℝ) ∈ limitingSubdiff φ x :=
  zero_mem_limitingSubdiff_of_isLocalMin hbot htop (hmin.isLocalMin hS)

/-! ### Block-Separable Product Rules, Linear Pullback, and Characteristic Indicators -/

/-- Binary separable product rule for `frechetSubdiff`: if `ξ₁ ∈ frechetSubdiff φ₁ x₁` and
`ξ₂ ∈ frechetSubdiff φ₂ x₂`, then `ξ₁ ∘ fst + ξ₂ ∘ snd ∈ frechetSubdiff (φ₁ ⊕ φ₂) (x₁, x₂)`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_frechetSubdiff_add_prod {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {φ₂ : E₂ → EReal} {x₁ : E₁} {x₂ : E₂}
    {ξ₁ : E₁ →L[ℝ] ℝ} {ξ₂ : E₂ →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ frechetSubdiff φ₁ x₁) (h₂ : ξ₂ ∈ frechetSubdiff φ₂ x₂) :
    ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂) ∈
      frechetSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1 + φ₂ p.2) (x₁, x₂) := by
  have hsum_eq : φ₁ x₁ + φ₂ x₂ = (((φ₁ x₁).toReal + (φ₂ x₂).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal h₁.2.1 h₁.1, EReal.coe_toReal h₂.2.1 h₂.1]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  have hf₁ : ∀ᶠ p : E₁ × E₂ in 𝓝 (x₁, x₂),
      (((φ₁ x₁).toReal + ξ₁ (p.1 - x₁) - (ε / 2) * ‖p.1 - x₁‖ : ℝ) : EReal) ≤ φ₁ p.1 :=
    (continuous_fst.continuousAt (x := (x₁, x₂))).eventually (h₁.2.2 (ε / 2) hε2)
  have hf₂ : ∀ᶠ p : E₁ × E₂ in 𝓝 (x₁, x₂),
      (((φ₂ x₂).toReal + ξ₂ (p.2 - x₂) - (ε / 2) * ‖p.2 - x₂‖ : ℝ) : EReal) ≤ φ₂ p.2 :=
    (continuous_snd.continuousAt (x := (x₁, x₂))).eventually (h₂.2.2 (ε / 2) hε2)
  filter_upwards [hf₁, hf₂] with p hp₁ hp₂
  rw [hsum_eq, EReal.toReal_coe]
  have hle₁ : ‖p.1 - x₁‖ ≤ ‖p - (x₁, x₂)‖ := norm_fst_le (p - (x₁, x₂))
  have hle₂ : ‖p.2 - x₂‖ ≤ ‖p - (x₁, x₂)‖ := norm_snd_le (p - (x₁, x₂))
  have hreal : (φ₁ x₁).toReal + (φ₂ x₂).toReal +
      (ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂)) (p - (x₁, x₂)) - ε * ‖p - (x₁, x₂)‖ ≤
      ((φ₁ x₁).toReal + ξ₁ (p.1 - x₁) - (ε / 2) * ‖p.1 - x₁‖) +
      ((φ₂ x₂).toReal + ξ₂ (p.2 - x₂) - (ε / 2) * ‖p.2 - x₂‖) := by
    change (φ₁ x₁).toReal + (φ₂ x₂).toReal + (ξ₁ (p.1 - x₁) + ξ₂ (p.2 - x₂)) -
        ε * ‖p - (x₁, x₂)‖ ≤ _
    nlinarith
  exact (EReal.coe_le_coe_iff.2 hreal).trans (by rw [EReal.coe_add]; exact add_le_add hp₁ hp₂)

/-- Binary separable product rule for `limitingSubdiff`: if `ξ₁ ∈ limitingSubdiff φ₁ x₁` and
`ξ₂ ∈ limitingSubdiff φ₂ x₂`, then `ξ₁ ∘ fst + ξ₂ ∘ snd ∈ limitingSubdiff (φ₁ ⊕ φ₂) (x₁, x₂)`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_add_prod {E₁ E₂ : Type*}
    [SeminormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [SeminormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    {φ₁ : E₁ → EReal} {φ₂ : E₂ → EReal} {x₁ : E₁} {x₂ : E₂}
    {ξ₁ : E₁ →L[ℝ] ℝ} {ξ₂ : E₂ →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ limitingSubdiff φ₁ x₁) (h₂ : ξ₂ ∈ limitingSubdiff φ₂ x₂) :
    ξ₁.comp (.fst ℝ E₁ E₂) + ξ₂.comp (.snd ℝ E₁ E₂) ∈
      limitingSubdiff (fun p : E₁ × E₂ ↦ φ₁ p.1 + φ₂ p.2) (x₁, x₂) := by
  rcases h₁ with ⟨hb₁, ht₁, u₁, η₁, hmem₁, hu₁, hval₁, hη₁⟩
  rcases h₂ with ⟨hb₂, ht₂, u₂, η₂, hmem₂, hu₂, hval₂, hη₂⟩
  have hsum_eq : φ₁ x₁ + φ₂ x₂ = (((φ₁ x₁).toReal + (φ₂ x₂).toReal : ℝ) : EReal) := by
    rw [EReal.coe_add, EReal.coe_toReal ht₁ hb₁, EReal.coe_toReal ht₂ hb₂]
  have hsum_n : ∀ n, (φ₁ (u₁ n) + φ₂ (u₂ n)).toReal = (φ₁ (u₁ n)).toReal + (φ₂ (u₂ n)).toReal := by
    intro n
    conv_lhs =>
      rw [← EReal.coe_toReal (hmem₁ n).2.1 (hmem₁ n).1,
        ← EReal.coe_toReal (hmem₂ n).2.1 (hmem₂ n).1, ← EReal.coe_add, EReal.toReal_coe]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _,
    fun n ↦ (u₁ n, u₂ n),
    fun n ↦ (η₁ n).comp (.fst ℝ E₁ E₂) + (η₂ n).comp (.snd ℝ E₁ E₂),
    fun n ↦ mem_frechetSubdiff_add_prod (hmem₁ n) (hmem₂ n),
    hu₁.prodMk_nhds hu₂, ?_, ?_⟩
  · dsimp only
    rw [hsum_eq, EReal.toReal_coe]
    exact (hval₁.add hval₂).congr fun n ↦ (hsum_n n).symm
  · have hc₁ : Continuous (fun ζ : E₁ →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.fst ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₁ ℝ).flip (.fst ℝ E₁ E₂)).continuous
    have hc₂ : Continuous (fun ζ : E₂ →L[ℝ] ℝ ↦ ζ.comp (ContinuousLinearMap.snd ℝ E₁ E₂)) :=
      ((ContinuousLinearMap.compL ℝ (E₁ × E₂) E₂ ℝ).flip (.snd ℝ E₁ E₂)).continuous
    exact ((hc₁.tendsto ξ₁).comp hη₁).add ((hc₂.tendsto ξ₂).comp hη₂)

/-- Finite `Pi` separable sum rule for `frechetSubdiff`: if `ξ i ∈ frechetSubdiff (φ i) (x i)`
for all `i : ι`, then `∑ i, (ξ i).comp (.proj i) ∈ frechetSubdiff (fun y ↦ ∑ i, φ i (y i)) x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_frechetSubdiff_sum_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i} {ξ : ∀ i, F i →L[ℝ] ℝ}
    (h : ∀ i, ξ i ∈ frechetSubdiff (φ i) (x i)) :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      frechetSubdiff (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x := by
  have hsum_eq : (∑ i : ι, φ i (x i)) = (((∑ i : ι, (φ i (x i)).toReal : ℝ) : EReal)) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (h i).2.1 (h i).1).symm
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · have hcard_pos : (0 : ℝ) < (Fintype.card ι : ℝ) :=
      Nat.cast_pos.2 (Finset.card_pos.2 hne)
    have hε' : 0 < ε / (Fintype.card ι : ℝ) := div_pos hε hcard_pos
    have hfi : ∀ i ∈ (Finset.univ : Finset ι),
        ∀ᶠ y : ∀ j, F j in 𝓝 x,
          (((φ i (x i)).toReal + ξ i (y i - x i) -
            (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ : ℝ) : EReal) ≤ φ i (y i) := fun i _ ↦
      ((continuous_apply i).continuousAt (x := x)).eventually ((h i).2.2 _ hε')
    filter_upwards [(Filter.eventually_all_finset Finset.univ).2 hfi] with y hy
    rw [hsum_eq, EReal.toReal_coe]
    have hbound : ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖ ≤ ε * ‖y - x‖ := by
      calc ∑ i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖
          ≤ ∑ _i : ι, (ε / (Fintype.card ι : ℝ)) * ‖y - x‖ :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (norm_le_pi_norm (y - x) i) hε'.le
        _ = (Fintype.card ι : ℝ) * ((ε / (Fintype.card ι : ℝ)) * ‖y - x‖) := by
            simp [nsmul_eq_mul]
        _ = ε * ‖y - x‖ := by field_simp [hcard_pos.ne']
    have hreal : (∑ i : ι, (φ i (x i)).toReal) +
        (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) (y - x) -
        ε * ‖y - x‖ ≤
        ∑ i : ι, ((φ i (x i)).toReal + ξ i (y i - x i) -
          (ε / (Fintype.card ι : ℝ)) * ‖y i - x i‖) := by
      rw [sum_apply, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hproj : ∑ i : ι, ((ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) (y - x) =
          ∑ i : ι, ξ i (y i - x i) := Finset.sum_congr rfl fun _ _ ↦ rfl
      rw [hproj]
      linarith
    exact (EReal.coe_le_coe_iff.2 hreal).trans
      (by rw [ereal_coe_finset_sum]; exact Finset.sum_le_sum fun i hi ↦ hy i hi)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    filter_upwards with y
    rw [hsum_eq, EReal.toReal_coe, hne]
    simp only [Finset.sum_empty, zero_apply, add_zero, zero_sub]
    rw [← EReal.coe_zero, EReal.coe_le_coe_iff]
    linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- Finite `Pi` separable sum rule for `limitingSubdiff`: if `ξ i ∈ limitingSubdiff (φ i) (x i)`
for all `i : ι`, then `∑ i, (ξ i).comp (.proj i) ∈ limitingSubdiff (fun y ↦ ∑ i, φ i (y i)) x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_sum_pi {ι : Type*} [Fintype ι] {F : ι → Type*}
    [∀ i, SeminormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    {φ : ∀ i, F i → EReal} {x : ∀ i, F i} {ξ : ∀ i, F i →L[ℝ] ℝ}
    (h : ∀ i, ξ i ∈ limitingSubdiff (φ i) (x i)) :
    (∑ i : ι, (ξ i).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) ∈
      limitingSubdiff (fun y : ∀ i, F i ↦ ∑ i : ι, φ i (y i)) x := by
  have hex : ∀ i : ι, ∃ (u : ℕ → F i) (η : ℕ → F i →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetSubdiff (φ i) (u n)) ∧
      Tendsto u atTop (𝓝 (x i)) ∧
      Tendsto (fun n ↦ (φ i (u n)).toReal) atTop (𝓝 (φ i (x i)).toReal) ∧
      Tendsto η atTop (𝓝 (ξ i)) := fun i ↦ (h i).2.2
  choose u η hmem hu hval hη using hex
  have hsum_eq : (∑ i : ι, φ i (x i)) = (((∑ i : ι, (φ i (x i)).toReal : ℝ) : EReal)) := by
    rw [ereal_coe_finset_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (h i).2.1 (h i).1).symm
  have hsum_n : ∀ n, (∑ i : ι, φ i (u i n)).toReal = ∑ i : ι, (φ i (u i n)).toReal := fun n ↦ by
    have hfn : (∑ i : ι, φ i (u i n)) = (((∑ i : ι, (φ i (u i n)).toReal : ℝ) : EReal)) := by
      rw [ereal_coe_finset_sum]
      exact Finset.sum_congr rfl fun i _ ↦ (EReal.coe_toReal (hmem i n).2.1 (hmem i n).1).symm
    rw [hfn, EReal.toReal_coe]
  refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _,
    fun n i ↦ u i n,
    fun n ↦ ∑ i : ι, (η i n).comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i),
    fun n ↦ mem_frechetSubdiff_sum_pi fun i ↦ hmem i n,
    tendsto_pi_nhds.2 hu, ?_, ?_⟩
  · dsimp only
    rw [hsum_eq, EReal.toReal_coe]
    exact (tendsto_finset_sum_nhds Finset.univ fun i _ ↦ hval i).congr fun n ↦ (hsum_n n).symm
  · refine tendsto_finset_sum_nhds Finset.univ fun i _ ↦ ?_
    have hc : Continuous (fun ζ : F i →L[ℝ] ℝ ↦
        ζ.comp (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)) :=
      ((ContinuousLinearMap.compL ℝ (∀ j, F j) (F i) ℝ).flip
        (ContinuousLinearMap.proj (R := ℝ) (φ := F) i)).continuous
    exact (hc.tendsto (ξ i)).comp (hη i)

private lemma mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {ζ : B →L[ℝ] ℝ}
    (hζ : ζ ∈ frechetSubdiff ψ (f a)) :
    ζ.comp (f : A →L[ℝ] B) ∈ frechetSubdiff (ψ ∘ f) a := by
  refine ⟨hζ.1, hζ.2.1, fun ε hε ↦ ?_⟩
  let C : ℝ := ‖(f : A →L[ℝ] B)‖ + 1
  have hC : 0 < C := by positivity
  have hev := (f.continuous.continuousAt (x := a)).eventually (hζ.2.2 (ε / C) (div_pos hε hC))
  filter_upwards [hev] with y hy
  refine le_trans ?_ hy
  dsimp only [Function.comp_apply]
  rw [EReal.coe_le_coe_iff]
  have hlin : (ζ.comp (f : A →L[ℝ] B)) (y - a) = ζ (f y - f a) := by
    change ζ (f (y - a)) = _; rw [map_sub]
  have hnorm : (ε / C) * ‖f y - f a‖ ≤ ε * ‖y - a‖ := by
    have h1 : ‖f y - f a‖ ≤ C * ‖y - a‖ := by
      rw [← map_sub]
      calc ‖f (y - a)‖ ≤ ‖(f : A →L[ℝ] B)‖ * ‖y - a‖ := (f : A →L[ℝ] B).le_opNorm _
        _ ≤ C * ‖y - a‖ := by dsimp [C]; gcongr; linarith
    calc (ε / C) * ‖f y - f a‖ ≤ (ε / C) * (C * ‖y - a‖) :=
          mul_le_mul_of_nonneg_left h1 (div_pos hε hC).le
      _ = ε * ‖y - a‖ := by field_simp [hC.ne']
  rw [hlin]
  linarith

/-- Exact pullback of `frechetSubdiff` under a continuous linear equivalence `e : E ≃L[ℝ] F`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_frechetSubdiff_comp_continuousLinearEquiv {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {ξ : F →L[ℝ] ℝ} :
    ξ.comp (e : E →L[ℝ] F) ∈ frechetSubdiff (φ ∘ e) x ↔ ξ ∈ frechetSubdiff φ (e x) := by
  refine ⟨fun h ↦ ?_, mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem e⟩
  have hback := mem_frechetSubdiff_comp_continuousLinearEquiv_of_mem (ψ := φ ∘ e) e.symm (a := e x)
    (ζ := ξ.comp (e : E →L[ℝ] F)) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  have hlin_eq : (ξ.comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = ξ := by ext y; simp
  rwa [hcomp_eq, hlin_eq] at hback

private lemma mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem {A B : Type*}
    [SeminormedAddCommGroup A] [NormedSpace ℝ A]
    [SeminormedAddCommGroup B] [NormedSpace ℝ B]
    {ψ : B → EReal} (f : A ≃L[ℝ] B) {a : A} {ζ : B →L[ℝ] ℝ}
    (hζ : ζ ∈ limitingSubdiff ψ (f a)) :
    ζ.comp (f : A →L[ℝ] B) ∈ limitingSubdiff (ψ ∘ f) a := by
  rcases hζ with ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  have hc : Continuous (fun ω : B →L[ℝ] ℝ ↦ ω.comp (f : A →L[ℝ] B)) :=
    ((ContinuousLinearMap.compL ℝ A B ℝ).flip (f : A →L[ℝ] B)).continuous
  have huf : Tendsto (fun n ↦ f.symm (u n)) atTop (𝓝 a) := by
    simpa [Function.comp_def] using (f.symm.continuous.tendsto (f a)).comp hu
  refine ⟨hbot, htop, fun n ↦ f.symm (u n), fun n ↦ (η n).comp (f : A →L[ℝ] B),
    fun n ↦ (mem_frechetSubdiff_comp_continuousLinearEquiv f).2 (by simpa using hmem n),
    huf,
    by simpa only [Function.comp_apply, ContinuousLinearEquiv.apply_symm_apply] using hval,
    (hc.tendsto ζ).comp hη⟩

/-- Exact pullback of `limitingSubdiff` under a continuous linear equivalence `e : E ≃L[ℝ] F`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_comp_continuousLinearEquiv {F : Type*}
    [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    {φ : F → EReal} (e : E ≃L[ℝ] F) {x : E} {ξ : F →L[ℝ] ℝ} :
    ξ.comp (e : E →L[ℝ] F) ∈ limitingSubdiff (φ ∘ e) x ↔ ξ ∈ limitingSubdiff φ (e x) := by
  refine ⟨fun h ↦ ?_, mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem e⟩
  have hback := mem_limitingSubdiff_comp_continuousLinearEquiv_of_mem (ψ := φ ∘ e) e.symm (a := e x)
    (ζ := ξ.comp (e : E →L[ℝ] F)) (by rwa [ContinuousLinearEquiv.symm_apply_apply])
  have hcomp_eq : (φ ∘ e) ∘ e.symm = φ := by ext y; simp
  have hlin_eq : (ξ.comp (e : E →L[ℝ] F)).comp (e.symm : F →L[ℝ] E) = ξ := by ext y; simp
  rwa [hcomp_eq, hlin_eq] at hback

omit [SeminormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma indicator_compl_top_of_mem {S : Set E} {x : E} (hx : x ∈ S) :
    Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x = 0 := by
  classical
  simp [hx]

omit [SeminormedAddCommGroup E] [NormedSpace ℝ E] in
private lemma indicator_compl_top_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) x = ⊤ := by
  classical
  simp [hx]

/-- The regular subdifferential of the zero/infinity indicator equals `frechetNormalCone S`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (Sᶜ.indicator (fun _ ↦ (⊤ : EReal))) x ↔ ξ ∈ frechetNormalCone S x := by
  by_cases hx : x ∈ S
  · rw [mem_frechetSubdiff_iff, mem_frechetNormalCone_iff]
    simp only [indicator_compl_top_of_mem hx, hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
      EReal.zero_ne_top, EReal.toReal_zero, zero_add, true_and]
    refine forall₂_congr fun ε _ ↦ ?_
    rw [eventually_nhdsWithin_iff]
    refine Filter.eventually_congr (Eventually.of_forall fun y ↦ ?_)
    by_cases hy : y ∈ S
    · simp only [indicator_compl_top_of_mem hy, hy, true_implies]
      rw [← EReal.coe_zero, EReal.coe_le_coe_iff, sub_nonpos]
    · simp [hy]
  · simp [frechetSubdiff_of_eq_top (indicator_compl_top_of_notMem hx),
      frechetNormalCone_of_notMem hx]

/-- At a feasible point, the limiting subdifferential of the zero/infinity indicator equals
`limitingNormalCone S x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} (hx : x ∈ S) :
    ξ ∈ limitingSubdiff (Sᶜ.indicator (fun _ ↦ (⊤ : EReal))) x ↔ ξ ∈ limitingNormalCone S x := by
  rw [mem_limitingSubdiff_iff, mem_limitingNormalCone_iff]
  simp only [indicator_compl_top_of_mem hx, ne_eq, EReal.zero_ne_bot, not_false_eq_true,
    EReal.zero_ne_top, EReal.toReal_zero, true_and]
  refine exists₂_congr fun u η ↦ ?_
  constructor
  · rintro ⟨hmem, hu, _, hη⟩
    exact ⟨fun n ↦ (mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone).1 (hmem n),
      hu, hη⟩
  · rintro ⟨hmem, hu, hη⟩
    refine ⟨fun n ↦ (mem_frechetSubdiff_indicator_compl_top_iff_mem_frechetNormalCone).2 (hmem n),
      hu, ?_, hη⟩
    exact tendsto_const_nhds.congr fun n ↦ by simp [indicator_compl_top_of_mem (hmem n).1]

/-- For a closed set `S`, `limitingSubdiff (Sᶜ.indicator (fun _ ↦ (⊤ : EReal))) x` agrees with
`limitingNormalCone S x` at every `x : E` (both being empty outside `S`).
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone_of_isClosed
    {S : Set E} {x : E}
    {ξ : E →L[ℝ] ℝ} (hS : IsClosed S) :
    ξ ∈ limitingSubdiff (Sᶜ.indicator (fun _ ↦ (⊤ : EReal))) x ↔ ξ ∈ limitingNormalCone S x := by
  by_cases hx : x ∈ S
  · exact mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone hx
  · refine ⟨fun h ↦ False.elim (h.2.1 (indicator_compl_top_of_notMem hx)), fun h ↦
      False.elim (hx (mem_of_isClosed_of_nonempty_limitingNormalCone hS ⟨ξ, h⟩))⟩

end LimitingSubdiffBasic

/-! ### Smooth Perturbation Rules and Smooth Singleton Collapse -/

section SmoothRules

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma ereal_add_coe_add_neg (a : EReal) (r : ℝ) :
    a + (r : EReal) + ((-r : ℝ) : EReal) = a := by
  induction a with
  | bot => simp
  | top => simp
  | coe s => rw [← EReal.coe_add, ← EReal.coe_add]; congr 1; ring

private lemma mem_limitingSubdiff_of_add_coe {φ : E → EReal} {g : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x)
    (h : ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x) :
    ξ - fderiv ℝ g x ∈ limitingSubdiff φ x := by
  rcases h with ⟨hbot_sum, htop_sum, u, η, hmem, hu, hval, hη⟩
  have hbot : φ x ≠ ⊥ := fun hx ↦ hbot_sum (by simp [hx])
  have htop : φ x ≠ ⊤ := fun hx ↦ htop_sum (by simp [hx])
  have hg_cont : ContinuousAt g x := hdiff.self_of_nhds.continuousAt
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hu.eventually hdiff)
  have hu' : Tendsto (fun n ↦ u (n + N)) atTop (𝓝 x) :=
    hu.comp (tendsto_add_atTop_nat N)
  have hη' : Tendsto (fun n ↦ η (n + N)) atTop (𝓝 ξ) :=
    hη.comp (tendsto_add_atTop_nat N)
  have hval' : Tendsto (fun n ↦ (φ (u (n + N)) + (g (u (n + N)) : EReal)).toReal)
      atTop (𝓝 (φ x + (g x : EReal)).toReal) :=
    hval.comp (tendsto_add_atTop_nat N)
  have hmem' : ∀ n, η (n + N) - fderiv ℝ g (u (n + N)) ∈ frechetSubdiff φ (u (n + N)) := fun n ↦
    (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt
      (hN (n + N) (Nat.le_add_left N n)).hasFDerivAt).1 (hmem (n + N))
  have htoReal_x : (φ x + (g x : EReal)).toReal = (φ x).toReal + g x := by
    conv_lhs => rw [← EReal.coe_toReal htop hbot, ← EReal.coe_add, EReal.toReal_coe]
  have htoReal_n : ∀ n, (φ (u (n + N)) + (g (u (n + N)) : EReal)).toReal =
      (φ (u (n + N))).toReal + g (u (n + N)) := fun n ↦ by
    have hbn := (hmem' n).1
    have htn := (hmem' n).2.1
    conv_lhs => rw [← EReal.coe_toReal htn hbn, ← EReal.coe_add, EReal.toReal_coe]
  have hφ_lim : Tendsto (fun n ↦ (φ (u (n + N))).toReal) atTop (𝓝 (φ x).toReal) := by
    have hsub := hval'.sub (hg_cont.tendsto.comp hu')
    rw [htoReal_x, add_sub_cancel_right] at hsub
    exact hsub.congr fun n ↦ by
      dsimp only [Function.comp_apply]
      rw [htoReal_n n, add_sub_cancel_right]
  refine ⟨hbot, htop, fun n ↦ u (n + N), fun n ↦ η (n + N) - fderiv ℝ g (u (n + N)),
    hmem', hu', hφ_lim, hη'.sub (hcont.tendsto.comp hu')⟩

/-- Exact smooth perturbation invariance of `limitingSubdiff` under local differentiability and
continuity of `fderiv ℝ g` at `x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv {φ : E → EReal} {g : E → ℝ} {x : E}
    {ξ : E →L[ℝ] ℝ} (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔
      ξ - fderiv ℝ g x ∈ limitingSubdiff φ x := by
  refine ⟨mem_limitingSubdiff_of_add_coe hdiff hcont, fun h ↦ ?_⟩
  have hneg_diff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ (fun z ↦ -g z) y :=
    hdiff.mono fun y hy ↦ hy.neg
  have hneg_fderiv : fderiv ℝ (fun z ↦ -g z) = fun z ↦ -fderiv ℝ g z := by
    ext z v; exact congrArg (· v) (fderiv_fun_neg (𝕜 := ℝ) (f := g) (x := z))
  have hneg_cont : ContinuousAt (fderiv ℝ (fun z ↦ -g z)) x := by
    rw [hneg_fderiv]; exact hcont.neg
  have hfun : (fun y ↦ (φ y + (g y : EReal)) + ((-g y : ℝ) : EReal)) = φ := by
    ext y; exact ereal_add_coe_add_neg (φ y) (g y)
  have hsub : (ξ - fderiv ℝ g x) - fderiv ℝ (fun z ↦ -g z) x = ξ := by
    rw [hneg_fderiv, sub_neg_eq_add, sub_add_cancel]
  have h' : ξ - fderiv ℝ g x ∈
      limitingSubdiff (fun y ↦ (fun z ↦ φ z + (g z : EReal)) y + ((-g y : ℝ) : EReal)) x := by
    rwa [hfun]
  have hres := mem_limitingSubdiff_of_add_coe hneg_diff hneg_cont h'
  rwa [hsub] at hres

/-- Exact smooth perturbation invariance of `limitingSubdiff` with an explicit Fréchet derivative
`HasFDerivAt g g' x`. -/
theorem mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt {φ : E → EReal} {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (hg : HasFDerivAt g g' x)
    (hdiff : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g y)
    (hcont : ContinuousAt (fderiv ℝ g) x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔ ξ - g' ∈ limitingSubdiff φ x := by
  rw [← hg.fderiv]
  exact mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv hdiff hcont

/-- Exact smooth perturbation invariance of `limitingSubdiff` for a `C¹` function `g` at `x`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem mem_limitingSubdiff_add_coe_iff_of_contDiffAt {φ : E → EReal} {g : E → ℝ} {x : E}
    {ξ : E →L[ℝ] ℝ} (hg : ContDiffAt ℝ 1 g x) :
    ξ ∈ limitingSubdiff (fun y ↦ φ y + (g y : EReal)) x ↔
      ξ - fderiv ℝ g x ∈ limitingSubdiff φ x :=
  mem_limitingSubdiff_add_coe_iff_of_continuousAt_fderiv
    (hg.eventually (by decide) |>.mono fun _ hy ↦ hy.differentiableAt one_ne_zero)
    (hg.continuousAt_fderiv one_ne_zero)

/-- Smooth singleton collapse: if `g : E → ℝ` is `C¹` at `x`, then
`limitingSubdiff (fun y ↦ (g y : EReal)) x = {fderiv ℝ g x}`.
This differs from [paperlib2026f] by using the shared norm-limiting geometry and
standard set indicators on the pinned Lean/mathlib version. -/
@[main_result, cite paperlib2026f (relation := adapted)]
theorem limitingSubdiff_coe_eq_singleton_of_contDiffAt {g : E → ℝ} {x : E}
    (hg : ContDiffAt ℝ 1 g x) :
    limitingSubdiff (fun y ↦ (g y : EReal)) x = {fderiv ℝ g x} := by
  ext ξ
  have hfun : (fun y ↦ (g y : EReal)) =
      fun y ↦ ((Set.univ : Set E)ᶜ.indicator (fun _ ↦ (⊤ : EReal))) y + (g y : EReal) := by
    ext y; simp
  rw [hfun, mem_limitingSubdiff_add_coe_iff_of_contDiffAt hg,
    mem_limitingSubdiff_indicator_compl_top_iff_mem_limitingNormalCone (Set.mem_univ x),
    limitingNormalCone_eq_singleton_zero_of_isOpen isOpen_univ (Set.mem_univ x),
    Set.mem_singleton_iff, Set.mem_singleton_iff, sub_eq_zero]

end SmoothRules

/-! ### Convex epigraph agreement -/

section Convex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Convex limiting–regular agreement.** A convex real epigraph makes the norm-limiting
subdifferential equal the regular subdifferential. Energy convergence passes the global
supporting inequalities to the limit; no lower semicontinuity or completeness is needed. -/
@[main_result, folklore]
theorem limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph {f : E → EReal} {x : E}
    (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    limitingSubdiff f x = frechetSubdiff f x := by
  apply Set.Subset.antisymm ?_ (frechetSubdiff_subset_limitingSubdiff f x)
  rintro ξ ⟨hbot, htop, u, η, hmem, hu, hval, hη⟩
  rw [mem_frechetSubdiff_iff_of_convex_epigraph hf]
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  have heval : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 (ξ (y - x))) :=
    (isBoundedBilinearMap_apply.continuous.tendsto (ξ, y - x)).comp
      (hη.prodMk_nhds (tendsto_const_nhds.sub hu))
  have hlim : Tendsto (fun n ↦ (((f (u n)).toReal + η n (y - u n) : ℝ) : EReal))
      atTop (𝓝 (((f x).toReal + ξ (y - x) : ℝ) : EReal)) :=
    EReal.tendsto_coe.mpr (hval.add heval)
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦
    (mem_frechetSubdiff_iff_of_convex_epigraph hf).mp (hmem n) |>.2.2 y)

end Convex

end OptimizationDynamics.VariationalAnalysis
