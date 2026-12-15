/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/Optimization/VariationalAnalysis/NormalCone.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026e]).
The upstream project is distributed under Apache 2.0.
Changes: selected regular and norm-limiting normal geometry, extended-real Frechet
subdifferential calculus, epigraph characterization, and nonconvex coordinate-axes witness;
no alternate convex subdifferential or evaluation pairing; Lean/mathlib v4.34.1 imports,
namespace, provenance, and statement pins.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.TangentCone.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
import OptimizationDynamics.Meta.Provenance

/-!
# Regular normals, norm-limiting normals, and Frechet subgradients

Regular normals use relative neighborhood inequalities and are empty outside their set.
Norm-limiting normals are constructed from norm-convergent sequences of regular normals.
The latter need not be convex. Extended-real Frechet subgradients retain finiteness of the
base value and admit Fermat, sum, smooth perturbation, and epigraph-normal characterizations.
Convex cases agree with global dual inequalities, allowing bridges to existing library
normal cones and subdifferentials without redefining those objects.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal

namespace OptimizationDynamics.VariationalAnalysis

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Fréchet (regular) normal cone to `S : Set E` at `x : E`, empty when `x ∉ S`, and otherwise
consisting of all `ξ : E →L[ℝ] ℝ` with `ξ (y - x) ≤ ε * ‖y - x‖` eventually in `𝓝[S] x` for all
`ε > 0`. -/
def frechetNormalCone (S : Set E) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ ε * ‖y - x‖}

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.frechetNormalCone`. -/
theorem frechetNormalCone_def (S : Set E) (x : E) :
    frechetNormalCone S x =
      {ξ | x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ ε * ‖y - x‖} := rfl

/-- Membership characterization for
`OptimizationDynamics.VariationalAnalysis.frechetNormalCone`. -/
@[simp, grind =]
theorem mem_frechetNormalCone_iff {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone S x ↔
      x ∈ S ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝[S] x, ξ (y - x) ≤ ε * ‖y - x‖ := Iff.rfl

/-- Metric `ε`-`δ` characterization of
`OptimizationDynamics.VariationalAnalysis.frechetNormalCone`. -/
theorem mem_frechetNormalCone_iff_exists_pos {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetNormalCone S x ↔
      x ∈ S ∧ ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ),
        ∀ y ∈ S, ‖y - x‖ < δ → ξ (y - x) ≤ ε * ‖y - x‖ := by
  rw [mem_frechetNormalCone_iff]
  refine and_congr_right' (forall₂_congr fun ε _ ↦ ?_)
  rw [Metric.nhdsWithin_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right' ?_
  exact ⟨fun h y hyS hd ↦ h ⟨by simpa [dist_eq_norm] using hd, hyS⟩,
    fun h _ ⟨hd, hyS⟩ ↦ h _ hyS (by simpa [dist_eq_norm] using hd)⟩

/-- Outside `S`, the Fréchet normal cone `frechetNormalCone S x` is empty. -/
theorem frechetNormalCone_of_notMem {S : Set E} {x : E} (hx : x ∉ S) :
    frechetNormalCone S x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hx hξ.1

/-- The norm-limiting normal cone to `S : Set E` at `x : E`, consisting of norm limits `η n → ξ` of
regular normals `η n ∈ frechetNormalCone S (u n)` along `u n → x`. -/
def limitingNormalCone (S : Set E) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
    (∀ n, η n ∈ frechetNormalCone S (u n)) ∧
      Tendsto u atTop (𝓝 x) ∧ Tendsto η atTop (𝓝 ξ)}

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.limitingNormalCone`. -/
theorem limitingNormalCone_def (S : Set E) (x : E) :
    limitingNormalCone S x = {ξ | ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetNormalCone S (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto η atTop (𝓝 ξ)} := rfl

/-- Membership characterization for
`OptimizationDynamics.VariationalAnalysis.limitingNormalCone`. -/
@[simp, grind =]
theorem mem_limitingNormalCone_iff {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone S x ↔ ∃ (u : ℕ → E) (η : ℕ → E →L[ℝ] ℝ),
      (∀ n, η n ∈ frechetNormalCone S (u n)) ∧
        Tendsto u atTop (𝓝 x) ∧ Tendsto η atTop (𝓝 ξ) := Iff.rfl

/-- A subset `S : Set E` is normally regular at `x : E` if `x ∈ S` and
`limitingNormalCone S x = frechetNormalCone S x`. -/
def IsNormallyRegularAt (S : Set E) (x : E) : Prop :=
  x ∈ S ∧ limitingNormalCone S x = frechetNormalCone S x

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.IsNormallyRegularAt`. -/
theorem isNormallyRegularAt_def (S : Set E) (x : E) :
    IsNormallyRegularAt S x ↔ x ∈ S ∧ limitingNormalCone S x = frechetNormalCone S x := Iff.rfl

/-- Logical characterization of
`OptimizationDynamics.VariationalAnalysis.IsNormallyRegularAt`. -/
@[simp, grind =]
theorem isNormallyRegularAt_iff {S : Set E} {x : E} :
    IsNormallyRegularAt S x ↔ x ∈ S ∧ limitingNormalCone S x = frechetNormalCone S x := Iff.rfl

/-- The Fréchet (regular) subdifferential of `f : E → EReal` at `x : E`, empty when `f x = ⊥` or
`f x = ⊤`, and otherwise consisting of all `ξ : E →L[ℝ] ℝ` with
`(f x).toReal + ξ (y - x) - ε * ‖y - x‖ ≤ f y` eventually near `x` for all `ε > 0`. -/
def frechetSubdiff (f : E → EReal) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
    ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ξ (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y}

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.frechetSubdiff`. -/
theorem frechetSubdiff_def (f : E → EReal) (x : E) :
    frechetSubdiff f x = {ξ | f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ξ (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y} := rfl

/-- Membership characterization for
`OptimizationDynamics.VariationalAnalysis.frechetSubdiff`. -/
@[simp, grind =]
theorem mem_frechetSubdiff_iff {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧ ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x,
      (((f x).toReal + ξ (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := Iff.rfl

/-- Metric `ε`-`δ` characterization of
`OptimizationDynamics.VariationalAnalysis.frechetSubdiff`. -/
theorem mem_frechetSubdiff_iff_exists_pos {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff f x ↔
      f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
        ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ y, ‖y - x‖ < δ →
          (((f x).toReal + ξ (y - x) - ε * ‖y - x‖ : ℝ) : EReal) ≤ f y := by
  rw [mem_frechetSubdiff_iff]
  refine and_congr_right' (and_congr_right' (forall₂_congr fun ε _ ↦ ?_))
  rw [Metric.nhds_basis_ball.eventually_iff]
  refine exists_congr fun δ ↦ and_congr_right' ?_
  exact ⟨fun h y hd ↦ h (by simpa [dist_eq_norm] using hd),
    fun h y hd ↦ h y (by simpa [dist_eq_norm] using hd)⟩

/-- Characterization of `OptimizationDynamics.VariationalAnalysis.frechetSubdiff`
for a coerced real function. -/
theorem mem_frechetSubdiff_coe_iff {g : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ frechetSubdiff (fun z ↦ (g z : EReal)) x ↔
      ∀ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, g x + ξ (y - x) - ε * ‖y - x‖ ≤ g y := by
  simp only [mem_frechetSubdiff_iff, ne_eq, EReal.coe_ne_bot, EReal.coe_ne_top,
    not_false_eq_true, true_and, EReal.toReal_coe, EReal.coe_le_coe_iff]

/-- Where `f x = ⊥`, `frechetSubdiff f x` is empty. -/
theorem frechetSubdiff_of_eq_bot {f : E → EReal} {x : E} (hx : f x = ⊥) :
    frechetSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.1 hx

/-- Where `f x = ⊤`, `frechetSubdiff f x` is empty. -/
theorem frechetSubdiff_of_eq_top {f : E → EReal} {x : E} (hx : f x = ⊤) :
    frechetSubdiff f x = ∅ :=
  eq_empty_of_forall_notMem fun _ hξ ↦ hξ.2.1 hx

/-- The zero functional belongs to `frechetNormalCone S x` if and only if `x ∈ S`. -/
@[grind =]
theorem zero_mem_frechetNormalCone_iff {S : Set E} {x : E} :
    (0 : E →L[ℝ] ℝ) ∈ frechetNormalCone S x ↔ x ∈ S := by
  refine ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩⟩
  change 0 ≤ ε * ‖y - x‖; positivity

/-- The Fréchet normal cone is closed under addition. -/
theorem add_mem_frechetNormalCone {S : Set E} {x : E} {ξ₁ ξ₂ : E →L[ℝ] ℝ}
    (h₁ : ξ₁ ∈ frechetNormalCone S x) (h₂ : ξ₂ ∈ frechetNormalCone S x) :
    ξ₁ + ξ₂ ∈ frechetNormalCone S x := by
  refine ⟨h₁.1, fun ε hε ↦ ?_⟩
  filter_upwards [h₁.2 (ε / 2) (half_pos hε), h₂.2 (ε / 2) (half_pos hε)] with y hy₁ hy₂
  change ξ₁ (y - x) + ξ₂ (y - x) ≤ ε * ‖y - x‖; linarith

/-- The Fréchet normal cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_frechetNormalCone {S : Set E} {x : E} {c : ℝ} {ξ : E →L[ℝ] ℝ}
    (hc : 0 ≤ c) (hξ : ξ ∈ frechetNormalCone S x) :
    c • ξ ∈ frechetNormalCone S x := by
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · rw [zero_smul]; exact zero_mem_frechetNormalCone_iff.2 hξ.1
  · refine ⟨hξ.1, fun ε hε ↦ ?_⟩
    filter_upwards [hξ.2 (ε / c) (div_pos hε hc_pos)] with y hy
    change c * ξ (y - x) ≤ ε * ‖y - x‖
    have hmul := mul_le_mul_of_nonneg_left hy hc_pos.le
    rwa [← mul_assoc, mul_div_cancel₀ ε hc_pos.ne'] at hmul

/-- At every point `x : E`, `frechetNormalCone S x` is convex. -/
theorem convex_frechetNormalCone (S : Set E) (x : E) : Convex ℝ (frechetNormalCone S x) :=
  fun _ h₁ _ h₂ _ _ ha hb _ ↦
    add_mem_frechetNormalCone (smul_mem_frechetNormalCone ha h₁) (smul_mem_frechetNormalCone hb h₂)

/-- At every point `x : E`, `frechetNormalCone S x` is closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_frechetNormalCone (S : Set E) (x : E) : IsClosed (frechetNormalCone S x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro η ξ hη hlim
  refine ⟨(hη 0).1, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) hε2
  have hnorm : ‖ξ - η N‖ ≤ ε / 2 := by
    have hdist := hN N le_rfl; rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le
  filter_upwards [(hη N).2 (ε / 2) hε2] with y hy
  have hdiff : ξ (y - x) - η N (y - x) ≤ (ε / 2) * ‖y - x‖ :=
    ((Real.le_norm_self _).trans ((ξ - η N).le_opNorm (y - x))).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  linarith

/-- Every Fréchet normal at `x` belongs to the norm-limiting normal cone at `x`. -/
theorem frechetNormalCone_subset_limitingNormalCone (S : Set E) (x : E) :
    frechetNormalCone S x ⊆ limitingNormalCone S x :=
  fun ξ hξ ↦ ⟨fun _ ↦ x, fun _ ↦ ξ, fun _ ↦ hξ, tendsto_const_nhds, tendsto_const_nhds⟩

/-- The norm-limiting normal cone is closed under nonnegative scalar multiplication. -/
theorem smul_mem_limitingNormalCone {S : Set E} {x : E} {c : ℝ} {ξ : E →L[ℝ] ℝ}
    (hc : 0 ≤ c) (hξ : ξ ∈ limitingNormalCone S x) :
    c • ξ ∈ limitingNormalCone S x := by
  rcases hξ with ⟨u, η, hmem, hu, hη⟩
  exact ⟨u, fun n ↦ c • η n, fun n ↦ smul_mem_frechetNormalCone hc (hmem n),
    hu, hη.const_smul c⟩

/-- If `limitingNormalCone S x` is nonempty, then `x ∈ closure S`. -/
theorem mem_closure_of_nonempty_limitingNormalCone {S : Set E} {x : E}
    (hne : (limitingNormalCone S x).Nonempty) :
    x ∈ closure S := by
  rcases hne with ⟨_, u, _, hmem, hu, _⟩
  exact mem_closure_of_tendsto hu (Eventually.of_forall fun n ↦ (hmem n).1)

/-- If `S` is closed and `limitingNormalCone S x` is nonempty, then `x ∈ S`. -/
theorem mem_of_isClosed_of_nonempty_limitingNormalCone {S : Set E} {x : E}
    (hS : IsClosed S) (hne : (limitingNormalCone S x).Nonempty) :
    x ∈ S :=
  hS.closure_eq ▸ mem_closure_of_nonempty_limitingNormalCone hne

/-- Contingent polarity: every `ξ ∈ frechetNormalCone S x` has nonpositive pairing with every
Bouligand contingent vector `v ∈ tangentConeAt ℝ≥0 S x`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem apply_nonpos_of_mem_frechetNormalCone_of_mem_tangentConeAt {S : Set E} {x v : E}
    {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ frechetNormalCone S x)
    (hv : v ∈ tangentConeAt ℝ≥0 S x) :
    ξ v ≤ 0 := by
  rcases exists_fun_of_mem_tangentConeAt hv with ⟨α, l, hl, c, d, hd₀, hds, hcd⟩
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  let ε : ℝ := δ / (‖v‖ + 1)
  have hε : 0 < ε := div_pos hδ (by positivity)
  have hxd : Tendsto (fun i ↦ x + d i) l (𝓝[S] x) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using tendsto_const_nhds.add hd₀, hds⟩
  have hev : ∀ᶠ i in l, ξ (d i) ≤ ε * ‖d i‖ := by
    filter_upwards [hxd.eventually (hξ.2 ε hε)] with i hi; simpa using hi
  have hsc : ∀ᶠ i in l, ξ ((c i : ℝ) • d i) ≤ ε * ‖(c i : ℝ) • d i‖ := by
    filter_upwards [hev] with i hi
    have hc : 0 ≤ (c i : ℝ) := (c i).coe_nonneg
    rw [ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg hc, ← mul_assoc,
      mul_comm ε (c i : ℝ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hi hc
  have hcd' : Tendsto (fun i ↦ (c i : ℝ) • d i) l (𝓝 v) := hcd
  have hle : ξ v ≤ ε * ‖v‖ :=
    le_of_tendsto_of_tendsto (ξ.continuous.tendsto v |>.comp hcd')
      (tendsto_const_nhds.mul (continuous_norm.tendsto v |>.comp hcd')) hsc
  have hbound : ε * ‖v‖ ≤ δ := by
    dsimp [ε]; rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith [norm_nonneg v]
  linarith

/-- At every point `x : E`, `frechetSubdiff f x` is convex. -/
theorem convex_frechetSubdiff (f : E → EReal) (x : E) : Convex ℝ (frechetSubdiff f x) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab
  refine ⟨hξ₁.1, hξ₁.2.1, fun ε hε ↦ ?_⟩
  rcases eq_or_lt_of_le ha with rfl | ha_pos
  · rw [zero_add] at hab; subst hab; simpa using hξ₂.2.2 ε hε
  rcases eq_or_lt_of_le hb with rfl | hb_pos
  · rw [add_zero] at hab; subst hab; simpa using hξ₁.2.2 ε hε
  filter_upwards [hξ₁.2.2 ε hε, hξ₂.2.2 ε hε] with y hy₁ hy₂
  generalize f y = z at hy₁ hy₂ ⊢
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hy₁))
  | top => exact le_top
  | coe s =>
    rw [EReal.coe_le_coe_iff] at hy₁ hy₂ ⊢
    change (f x).toReal + (a * ξ₁ (y - x) + b * ξ₂ (y - x)) - ε * ‖y - x‖ ≤ s
    have hsplit (t : ℝ) : t = a * t + b * t := by rw [← add_mul, hab, one_mul]
    nlinarith [hsplit (f x).toReal, hsplit (ε * ‖y - x‖), hsplit s,
      mul_le_mul_of_nonneg_left hy₁ ha, mul_le_mul_of_nonneg_left hy₂ hb]

/-- At every point `x : E`, `frechetSubdiff f x` is closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_frechetSubdiff (f : E → EReal) (x : E) : IsClosed (frechetSubdiff f x) := by
  rw [← isSeqClosed_iff_isClosed]
  intro η ξ hη hlim
  refine ⟨(hη 0).1, (hη 0).2.1, fun ε hε ↦ ?_⟩
  have hε2 : 0 < ε / 2 := half_pos hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) hε2
  have hnorm : ‖ξ - η N‖ ≤ ε / 2 := by
    have hdist := hN N le_rfl; rw [dist_comm, dist_eq_norm] at hdist; exact hdist.le
  filter_upwards [(hη N).2.2 (ε / 2) hε2] with y hy
  have hdiff : ξ (y - x) - η N (y - x) ≤ (ε / 2) * ‖y - x‖ :=
    ((Real.le_norm_self _).trans ((ξ - η N).le_opNorm (y - x))).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _))
  refine le_trans ?_ hy
  rw [EReal.coe_le_coe_iff]; linarith

/-- Unconstrained Fermat optimality rule: at any local minimizer `x` where `f x` is finite,
`0 ∈ frechetSubdiff f x`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem zero_mem_frechetSubdiff_of_isLocalMin {f : E → EReal} {x : E}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤) (hmin : IsLocalMin f x) :
    (0 : E →L[ℝ] ℝ) ∈ frechetSubdiff f x := by
  refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
  filter_upwards [hmin] with y hy
  refine le_trans ?_ hy
  conv_rhs => rw [← EReal.coe_toReal htop hbot]
  rw [EReal.coe_le_coe_iff]
  change (f x).toReal + 0 - ε * ‖y - x‖ ≤ (f x).toReal
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

/-- Smooth constrained Fermat optimality rule: if `f : E → ℝ` has Fréchet derivative `f'` at
`x ∈ S` and `x` is a local minimizer of `f` on `S`, then `-f' ∈ frechetNormalCone S x`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem neg_mem_frechetNormalCone_of_isLocalMinOn_hasFDerivAt {S : Set E} {f : E → ℝ}
    {f' : E →L[ℝ] ℝ} {x : E} (hx : x ∈ S) (hmin : IsLocalMinOn f S x)
    (hf : HasFDerivAt f f' x) :
    -f' ∈ frechetNormalCone S x := by
  refine ⟨hx, fun ε hε ↦ ?_⟩
  filter_upwards [hmin, (hf.isLittleO.bound hε).filter_mono nhdsWithin_le_nhds] with y hy hbound
  have h1 : f y - f x - f' (y - x) ≤ ‖f y - f x - f' (y - x)‖ := Real.le_norm_self _
  have h2 : f x ≤ f y := hy
  change -(f' (y - x)) ≤ ε * ‖y - x‖; linarith

/-- Superadditivity of `frechetSubdiff` for extended-real functions never taking `⊥`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem add_mem_frechetSubdiff {f g : E → EReal} {x : E} {ξ₁ ξ₂ : E →L[ℝ] ℝ}
    (hf : ∀ z, f z ≠ ⊥) (hg : ∀ z, g z ≠ ⊥)
    (h₁ : ξ₁ ∈ frechetSubdiff f x) (h₂ : ξ₂ ∈ frechetSubdiff g x) :
    ξ₁ + ξ₂ ∈ frechetSubdiff (f + g) x := by
  have hsum_eq : (f + g) x = (((f x).toReal + (g x).toReal : ℝ) : EReal) := by
    change f x + g x = _
    rw [EReal.coe_add, EReal.coe_toReal h₁.2.1 (hf x), EReal.coe_toReal h₂.2.1 (hg x)]
  refine ⟨by rw [hsum_eq]; exact EReal.coe_ne_bot _,
    by rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
  filter_upwards [h₁.2.2 (ε / 2) (half_pos hε), h₂.2.2 (ε / 2) (half_pos hε)] with y hy₁ hy₂
  have htoReal : ((f + g) x).toReal = (f x).toReal + (g x).toReal := by
    rw [hsum_eq, EReal.toReal_coe]
  rw [htoReal]
  have hlin : (f x).toReal + (g x).toReal + (ξ₁ + ξ₂) (y - x) - ε * ‖y - x‖ =
      ((f x).toReal + ξ₁ (y - x) - (ε / 2) * ‖y - x‖) +
        ((g x).toReal + ξ₂ (y - x) - (ε / 2) * ‖y - x‖) := by
    change (f x).toReal + (g x).toReal + (ξ₁ (y - x) + ξ₂ (y - x)) - ε * ‖y - x‖ = _; ring
  rw [hlin, EReal.coe_add]; exact add_le_add hy₁ hy₂

/-- Exact smooth perturbation invariance of `frechetSubdiff`: if `g : E → ℝ` has Fréchet derivative
`g'` at `x`, then `ξ ∈ frechetSubdiff (fun y ↦ f y + g y) x` iff `ξ - g' ∈ frechetSubdiff f x`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt {f : E → EReal} {g : E → ℝ}
    {g' : E →L[ℝ] ℝ} {x : E} {ξ : E →L[ℝ] ℝ} (hg : HasFDerivAt g g' x) :
    ξ ∈ frechetSubdiff (fun y ↦ f y + (g y : EReal)) x ↔ ξ - g' ∈ frechetSubdiff f x := by
  constructor
  · intro h
    have hbot : f x ≠ ⊥ := fun hx ↦ h.1 (by simp [hx])
    have htop : f x ≠ ⊤ := fun hx ↦ h.2.1 (by simp [hx])
    have hsum_eq : f x + (g x : EReal) = (((f x).toReal + g x : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal htop hbot]
      exact (EReal.coe_add _ _).symm
    refine ⟨hbot, htop, fun ε hε ↦ ?_⟩
    filter_upwards [h.2.2 (ε / 2) (half_pos hε), hg.isLittleO.bound (half_pos hε)] with y hy hgo
    have h2 : g y ≤ g x + g' (y - x) + (ε / 2) * ‖y - x‖ := by
      linarith [Real.le_norm_self (g y - g x - g' (y - x))]
    rw [hsum_eq, EReal.toReal_coe] at hy
    generalize f y = z at hy ⊢
    induction z with
    | bot => rw [EReal.bot_add] at hy; exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hy))
    | top => exact le_top
    | coe s =>
      rw [← EReal.coe_add, EReal.coe_le_coe_iff] at hy
      rw [EReal.coe_le_coe_iff]
      change (f x).toReal + (ξ (y - x) - g' (y - x)) - ε * ‖y - x‖ ≤ s
      have hy' : (f x).toReal + g x + ξ (y - x) - (ε / 2) * ‖y - x‖ ≤ s + g y := hy
      linarith
  · intro h
    have hsum_eq : f x + (g x : EReal) = (((f x).toReal + g x : ℝ) : EReal) := by
      conv_lhs => rw [← EReal.coe_toReal h.2.1 h.1]
      exact (EReal.coe_add _ _).symm
    refine ⟨by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_bot _,
      by dsimp only; rw [hsum_eq]; exact EReal.coe_ne_top _, fun ε hε ↦ ?_⟩
    filter_upwards [h.2.2 (ε / 2) (half_pos hε), hg.isLittleO.bound (half_pos hε)] with y hy hgo
    have h1 : -(g y - g x - g' (y - x)) ≤ ‖g y - g x - g' (y - x)‖ :=
      (neg_le_abs _).trans_eq (Real.norm_eq_abs _).symm
    have h2 : g x + g' (y - x) - (ε / 2) * ‖y - x‖ ≤ g y := by linarith
    rw [hsum_eq, EReal.toReal_coe]
    generalize f y = z at hy ⊢
    induction z with
    | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 hy))
    | top => rw [EReal.top_add_coe]; exact le_top
    | coe s =>
      rw [EReal.coe_le_coe_iff] at hy
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]
      have hy' : (f x).toReal + (ξ (y - x) - g' (y - x)) - (ε / 2) * ‖y - x‖ ≤ s := hy
      linarith

/-- The epigraphical continuous linear functional `(u, t) ↦ ξ u - t` on `E × ℝ`. -/
def epigraphLinear (ξ : E →L[ℝ] ℝ) : (E × ℝ) →L[ℝ] ℝ :=
  ξ.comp (.fst ℝ E ℝ) - .snd ℝ E ℝ

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.epigraphLinear`. -/
theorem epigraphLinear_def (ξ : E →L[ℝ] ℝ) :
    epigraphLinear ξ = ξ.comp (.fst ℝ E ℝ) - .snd ℝ E ℝ := rfl

/-- Evaluating `OptimizationDynamics.VariationalAnalysis.epigraphLinear` at `p : E × ℝ`
yields `ξ p.1 - p.2`. -/
@[simp, grind =]
theorem epigraphLinear_apply (ξ : E →L[ℝ] ℝ) (p : E × ℝ) :
    epigraphLinear ξ p = ξ p.1 - p.2 := rfl

/-- A finite base value and a global supporting dual inequality give a regular subgradient,
without assuming convexity or continuity. -/
theorem mem_frechetSubdiff_of_subgradient {f : E → EReal} {x : E} {ξ : E →L[ℝ] ℝ}
    (hbot : f x ≠ ⊥) (htop : f x ≠ ⊤)
    (h : ∀ y, (((f x).toReal + ξ (y - x) : ℝ) : EReal) ≤ f y) :
    ξ ∈ frechetSubdiff f x := by
  refine ⟨hbot, htop, fun ε hε ↦ Eventually.of_forall fun y ↦ ?_⟩
  refine le_trans ?_ (h y)
  rw [EReal.coe_le_coe_iff]
  linarith [mul_nonneg hε.le (norm_nonneg (y - x))]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- In a real normed space `E`, `limitingNormalCone S x` is closed in `E →L[ℝ] ℝ`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem isClosed_limitingNormalCone (S : Set E) (x : E) : IsClosed (limitingNormalCone S x) := by
  rw [← isSeqClosed_iff_isClosed]; intro ζ ξ hζ hlim
  have hex (k : ℕ) : ∃ y η, η ∈ frechetNormalCone S y ∧
      ‖y - x‖ < (1 : ℝ) / (k + 1) ∧ ‖η - ζ k‖ < (1 : ℝ) / (k + 1) := by
    rcases hζ k with ⟨u, η, hmem, hu, hη⟩
    have hk : (0 : ℝ) < 1 / (k + 1) := by positivity
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu (1 / (k + 1)) hk
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hη (1 / (k + 1)) hk
    exact ⟨u (max N₁ N₂), η (max N₁ N₂), hmem _,
      by simpa [dist_eq_norm] using hN₁ _ (le_max_left _ _),
      by simpa [dist_eq_norm] using hN₂ _ (le_max_right _ _)⟩
  choose u η hmem hu hη using hex
  refine ⟨u, η, hmem, Metric.tendsto_atTop.2 fun ε hε ↦ ?_, Metric.tendsto_atTop.2 fun ε hε ↦ ?_⟩
  · obtain ⟨K, hK⟩ := exists_nat_one_div_lt hε
    exact ⟨K, fun k hk ↦ by rw [dist_eq_norm]; refine (hu k).trans_le (le_trans ?_ hK.le); gcongr⟩
  · obtain ⟨K₁, hK₁⟩ := exists_nat_one_div_lt (half_pos hε)
    obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
    have h1 : ‖η k - ζ k‖ < ε / 2 := by
      have hk₁ : K₁ ≤ k := (le_max_left _ _).trans hk
      refine (hη k).trans_le (le_trans ?_ hK₁.le); gcongr
    have h2 : ‖ζ k - ξ‖ < ε / 2 := by simpa [dist_eq_norm] using hK₂ k ((le_max_right _ _).trans hk)
    rw [dist_eq_norm]
    calc ‖η k - ξ‖ ≤ ‖η k - ζ k‖ + ‖ζ k - ξ‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε

/-- Interior vanishing: if `S ∈ 𝓝 x`, then `frechetNormalCone S x = {0}`. -/
theorem frechetNormalCone_eq_singleton_zero_of_mem_nhds {S : Set E} {x : E} (hS : S ∈ 𝓝 x) :
    frechetNormalCone S x = {0} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_)
    (singleton_subset_iff.2 (zero_mem_frechetNormalCone_iff.2 (mem_of_mem_nhds hS)))
  rw [mem_singleton_iff]; ext v; change ξ v = 0
  have hle : ∀ w : E, ξ w ≤ 0 := by
    intro w
    by_cases hw : w = 0
    · simp [hw]
    · have hw_pos : 0 < ‖w‖ := norm_pos_iff.2 hw
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      obtain ⟨r₁, hr₁, hball₁⟩ := Metric.mem_nhds_iff.1 hS
      obtain ⟨r₂, hr₂, hball₂⟩ :=
        (mem_frechetNormalCone_iff_exists_pos.1 hξ).2 _ (div_pos hδ hw_pos)
      let t : ℝ := min r₁ r₂ / (2 * ‖w‖)
      have ht_pos : 0 < t := div_pos (lt_min hr₁ hr₂) (by positivity)
      have htw : ‖t • w‖ < min r₁ r₂ := by
        rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
        calc (min r₁ r₂ / (2 * ‖w‖)) * ‖w‖ = min r₁ r₂ / 2 := by field_simp
          _ < min r₁ r₂ := half_lt_self (lt_min hr₁ hr₂)
      have hyS : x + t • w ∈ S := hball₁ (by
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact htw.trans_le (min_le_left _ _))
      have h_ineq := hball₂ (x + t • w) hyS (by
        rw [add_sub_cancel_left]; exact htw.trans_le (min_le_right _ _))
      rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul,
        Real.norm_of_nonneg ht_pos.le] at h_ineq
      have h_ineq' : t * ξ w ≤ t * ((δ / ‖w‖) * ‖w‖) := by linarith
      rw [div_mul_cancel₀ δ hw_pos.ne', mul_le_mul_iff_right₀ ht_pos] at h_ineq'
      linarith
  exact le_antisymm (hle v) (by have hneg := hle (-v); rw [ξ.map_neg] at hneg; linarith)

/-- At any point `x` of an open set `S`, `limitingNormalCone S x = {0}`. -/
theorem limitingNormalCone_eq_singleton_zero_of_isOpen {S : Set E} {x : E}
    (hS : IsOpen S) (hx : x ∈ S) :
    limitingNormalCone S x = {0} := by
  refine Subset.antisymm ?_ (singleton_subset_iff.2
    (frechetNormalCone_subset_limitingNormalCone S x (zero_mem_frechetNormalCone_iff.2 hx)))
  rintro ξ ⟨u, η, hmem, hu, hη⟩
  have hev : ∀ᶠ n in atTop, η n = 0 := by
    filter_upwards [hu.eventually (hS.mem_nhds hx)] with n hn
    exact mem_singleton_iff.1
      (frechetNormalCone_eq_singleton_zero_of_mem_nhds (hS.mem_nhds hn) ▸ hmem n)
  rw [mem_singleton_iff]
  exact tendsto_nhds_unique hη (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm))

/-- Every open set `S` in a real normed space is normally regular at every `x ∈ S`. -/
theorem _root_.IsOpen.isNormallyRegularAt {S : Set E} {x : E} (hS : IsOpen S) (hx : x ∈ S) :
    IsNormallyRegularAt S x :=
  ⟨hx, by rw [limitingNormalCone_eq_singleton_zero_of_isOpen hS hx,
    frechetNormalCone_eq_singleton_zero_of_mem_nhds (hS.mem_nhds hx)]⟩

/-- For a convex set `S` and `x ∈ S`, `frechetNormalCone S x` coincides with the global convex
normal cone `{ξ | ∀ y ∈ S, ξ (y - x) ≤ 0}`. -/
theorem mem_frechetNormalCone_iff_of_convex {S : Set E} {x : E} {ξ : E →L[ℝ] ℝ}
    (hS : Convex ℝ S) (hx : x ∈ S) :
    ξ ∈ frechetNormalCone S x ↔ ∀ y ∈ S, ξ (y - x) ≤ 0 := by
  rw [mem_frechetNormalCone_iff_exists_pos]
  refine ⟨fun ⟨_, h⟩ y hy ↦ ?_, fun h ↦
    ⟨hx, fun ε hε ↦ ⟨1, zero_lt_one, fun y hy _ ↦ (h y hy).trans (by positivity)⟩⟩⟩
  by_cases hyx : y = x
  · simp [hyx]
  · have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := h _ (div_pos hη hpos)
    let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
    have ht_pos : 0 < t := lt_min zero_lt_one (div_pos hδ (by positivity))
    have hyt_mem : (1 - t) • x + t • y ∈ S :=
      hS hx hy (sub_nonneg.2 (min_le_left _ _)) ht_pos.le (by ring)
    have hyt_sub : (1 - t) • x + t • y - x = t • (y - x) := by
      rw [sub_smul, one_smul, smul_sub]; abel
    have hyt_norm : ‖(1 - t) • x + t • y - x‖ < δ := by
      rw [hyt_sub, norm_smul, Real.norm_of_nonneg ht_pos.le]
      calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hpos.le
        _ = δ / 2 := by field_simp
        _ < δ := half_lt_self hδ
    have hineq := hball _ hyt_mem hyt_norm
    rw [hyt_sub, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht_pos.le] at hineq
    have hineq' : t * ξ (y - x) ≤ t * ((η / ‖y - x‖) * ‖y - x‖) := by linarith
    rw [div_mul_cancel₀ η hpos.ne', mul_le_mul_iff_right₀ ht_pos] at hineq'
    linarith

/-- For a convex set `S` and `x ∈ S`, `limitingNormalCone S x = frechetNormalCone S x`. -/
theorem limitingNormalCone_eq_frechetNormalCone_of_convex {S : Set E} {x : E}
    (hS : Convex ℝ S) (hx : x ∈ S) :
    limitingNormalCone S x = frechetNormalCone S x := by
  refine Subset.antisymm ?_ (frechetNormalCone_subset_limitingNormalCone S x)
  rintro ξ ⟨u, η, hmem, hu, hη⟩
  rw [mem_frechetNormalCone_iff_of_convex hS hx]
  intro y hy
  have hle : ∀ n, η n (y - u n) ≤ 0 := fun n ↦
    (mem_frechetNormalCone_iff_of_convex hS (hmem n).1).1 (hmem n) y hy
  have hlim : Tendsto (fun n ↦ η n (y - u n)) atTop (𝓝 (ξ (y - x))) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε3 : 0 < ε / 3 := by positivity
    let A : ℝ := ‖ξ‖ + 1
    have hA_pos : 0 < A := by positivity
    let B : ℝ := ‖y - x‖ + (ε / 3) / A + 1
    have hB_pos : 0 < B := by positivity
    have hεB : 0 < (ε / 3) / B := div_pos hε3 hB_pos
    obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hu ((ε / 3) / A) (div_pos hε3 hA_pos)
    obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hη ((ε / 3) / B) hεB
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hu_n : ‖u n - x‖ < (ε / 3) / A := by
      simpa [dist_eq_norm] using hN₁ n ((le_max_left _ _).trans hn)
    have hη_n : ‖η n - ξ‖ < (ε / 3) / B := by
      simpa [dist_eq_norm] using hN₂ n ((le_max_right _ _).trans hn)
    have hyu_n : ‖y - u n‖ ≤ B := by
      calc ‖y - u n‖ = ‖(y - x) - (u n - x)‖ := by abel_nf
        _ ≤ ‖y - x‖ + ‖u n - x‖ := norm_sub_le _ _
        _ ≤ B := by dsimp [B]; linarith
    have hterm1 : ‖(η n - ξ) (y - u n)‖ ≤ ε / 3 := by
      calc ‖(η n - ξ) (y - u n)‖
          ≤ ‖η n - ξ‖ * ‖y - u n‖ := (η n - ξ).le_opNorm _
        _ ≤ ((ε / 3) / B) * B := mul_le_mul hη_n.le hyu_n (norm_nonneg _) hεB.le
        _ = ε / 3 := div_mul_cancel₀ _ hB_pos.ne'
    have hterm2 : ‖ξ (x - u n)‖ ≤ ε / 3 := by
      calc ‖ξ (x - u n)‖ ≤ ‖ξ‖ * ‖x - u n‖ := ξ.le_opNorm _
        _ = ‖ξ‖ * ‖u n - x‖ := by rw [norm_sub_rev]
        _ ≤ A * ((ε / 3) / A) :=
            mul_le_mul (by dsimp [A]; linarith) hu_n.le (norm_nonneg _) hA_pos.le
        _ = ε / 3 := mul_div_cancel₀ _ hA_pos.ne'
    rw [dist_eq_norm]
    have hsplit : η n (y - u n) - ξ (y - x) = (η n - ξ) (y - u n) + ξ (x - u n) := by
      have hvec : y - u n - (y - x) = x - u n := by abel
      calc η n (y - u n) - ξ (y - x)
          = (η n (y - u n) - ξ (y - u n)) + (ξ (y - u n) - ξ (y - x)) := by ring
        _ = (η n - ξ) (y - u n) + ξ (x - u n) := by rw [← ξ.map_sub, hvec]; rfl
    calc ‖η n (y - u n) - ξ (y - x)‖
        = ‖(η n - ξ) (y - u n) + ξ (x - u n)‖ := by rw [hsplit]
      _ ≤ ‖(η n - ξ) (y - u n)‖ + ‖ξ (x - u n)‖ := norm_add_le _ _
      _ ≤ ε / 3 + ε / 3 := add_le_add hterm1 hterm2
      _ < ε := by linarith
  exact le_of_tendsto' hlim hle

/-- Every convex subset `S` of a real normed space is normally regular at every `x ∈ S`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem _root_.Convex.isNormallyRegularAt {S : Set E} {x : E} (hS : Convex ℝ S) (hx : x ∈ S) :
    IsNormallyRegularAt S x :=
  ⟨hx, limitingNormalCone_eq_frechetNormalCone_of_convex hS hx⟩

/-- Epigraphical normal-cone characterization of `frechetSubdiff`: when `f x = r` is real,
`ξ ∈ frechetSubdiff f x` iff `epigraphLinear ξ` belongs to the Fréchet normal cone to
`{p : E × ℝ | f p.1 ≤ p.2}` at `(x, r)`.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone {f : E → EReal} {x : E}
    {r : ℝ} {ξ : E →L[ℝ] ℝ} (hr : f x = (r : EReal)) :
    ξ ∈ frechetSubdiff f x ↔
      epigraphLinear ξ ∈ frechetNormalCone {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} (x, r) := by
  rw [mem_frechetSubdiff_iff_exists_pos, mem_frechetNormalCone_iff_exists_pos]
  have hmem_epi : (x, r) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} := by simp [hr]
  have hbot : f x ≠ ⊥ := by rw [hr]; exact EReal.coe_ne_bot r
  have htop : f x ≠ ⊤ := by rw [hr]; exact EReal.coe_ne_top r
  have htr : (f x).toReal = r := by rw [hr, EReal.toReal_coe]
  simp only [hbot, htop, htr, hmem_epi, ne_eq, not_false_eq_true, true_and]
  constructor
  · intro h ε hε
    obtain ⟨δ, hδ, hball⟩ := h ε hε
    refine ⟨δ, hδ, fun p hp hpnorm ↦ ?_⟩
    have hfst : ‖p.1 - x‖ ≤ ‖p - (x, r)‖ := norm_fst_le (p - (x, r))
    have hle : ((r + ξ (p.1 - x) - ε * ‖p.1 - x‖ : ℝ) : EReal) ≤ (p.2 : EReal) :=
      (hball p.1 (hfst.trans_lt hpnorm)).trans hp
    rw [EReal.coe_le_coe_iff] at hle
    have hphi : epigraphLinear ξ (p - (x, r)) = ξ (p.1 - x) - (p.2 - r) := rfl
    rw [hphi]; nlinarith [mul_le_mul_of_nonneg_left hfst hε.le]
  · intro h ε hε
    let M : ℝ := 1 + ‖ξ‖ + ε / 2
    have hM_pos : 0 < M := by positivity
    have hε' : 0 < ε / (4 * M) := div_pos hε (by positivity)
    obtain ⟨δ, hδ, hball⟩ := h (ε / (4 * M)) hε'
    refine ⟨δ / M, div_pos hδ hM_pos, fun y hy_norm ↦ ?_⟩
    by_cases hyx : y = x
    · subst hyx; simp [hr]
    · by_contra! hlt
      let s : ℝ := r + ξ (y - x) - (ε / 2) * ‖y - x‖
      have hs_epi : (y, s) ∈ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)} :=
        hlt.le.trans (EReal.coe_le_coe_iff.2
          (by dsimp [s]; linarith [mul_nonneg hε.le (norm_nonneg (y - x))]))
      have hsr_norm : ‖s - r‖ ≤ M * ‖y - x‖ := by
        have hs_sub : s - r = ξ (y - x) - (ε / 2) * ‖y - x‖ := by dsimp [s]; ring
        rw [hs_sub]
        calc ‖ξ (y - x) - (ε / 2) * ‖y - x‖‖
            ≤ ‖ξ (y - x)‖ + ‖(ε / 2) * ‖y - x‖‖ := norm_sub_le _ _
          _ ≤ ‖ξ‖ * ‖y - x‖ + (ε / 2) * ‖y - x‖ := by
              gcongr
              · exact ξ.le_opNorm (y - x)
              · rw [Real.norm_of_nonneg (by positivity)]
          _ ≤ M * ‖y - x‖ := by dsimp [M]; nlinarith [norm_nonneg (y - x)]
      have hprod_le : ‖(y, s) - (x, r)‖ ≤ M * ‖y - x‖ := by
        rw [Prod.norm_def]
        refine max_le ?_ hsr_norm
        change ‖y - x‖ ≤ M * ‖y - x‖
        have hM1 : 1 ≤ M := by dsimp [M]; linarith [norm_nonneg ξ]
        nlinarith [norm_nonneg (y - x)]
      have hprod_lt : ‖(y, s) - (x, r)‖ < δ :=
        hprod_le.trans_lt (by rwa [lt_div_iff₀ hM_pos, mul_comm] at hy_norm)
      have hineq := hball (y, s) hs_epi hprod_lt
      have hphi : epigraphLinear ξ ((y, s) - (x, r)) = (ε / 2) * ‖y - x‖ := by
        change ξ (y - x) - (s - r) = _; dsimp [s]; ring
      have hpos : 0 < ‖y - x‖ := norm_pos_iff.2 (sub_ne_zero.2 hyx)
      have hrhs : (ε / (4 * M)) * ‖(y, s) - (x, r)‖ ≤ (ε / 4) * ‖y - x‖ := by
        calc (ε / (4 * M)) * ‖(y, s) - (x, r)‖
            ≤ (ε / (4 * M)) * (M * ‖y - x‖) := mul_le_mul_of_nonneg_left hprod_le hε'.le
          _ = (ε / 4) * ‖y - x‖ := by field_simp
      rw [hphi] at hineq
      linarith [hineq.trans hrhs, mul_pos hε hpos]

/-- **Convex epigraph agreement.** Regular subgradient membership for an extended-real
function with convex real epigraph is exactly finiteness and the global dual inequality.
This differs from [paperlib2026e] by avoiding a second convex subdifferential definition. -/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem mem_frechetSubdiff_iff_of_convex_epigraph {f : E → EReal} {x : E}
    {ξ : E →L[ℝ] ℝ} (hf : Convex ℝ {p : E × ℝ | f p.1 ≤ (p.2 : EReal)}) :
    ξ ∈ frechetSubdiff f x ↔ f x ≠ ⊥ ∧ f x ≠ ⊤ ∧
      ∀ y, (((f x).toReal + ξ (y - x) : ℝ) : EReal) ≤ f y := by
  refine ⟨?_, fun ⟨hbot, htop, hle⟩ ↦ mem_frechetSubdiff_of_subgradient hbot htop hle⟩
  intro hξ
  have hbot := hξ.1
  have htop := hξ.2.1
  let r : ℝ := (f x).toReal
  have hr : f x = (r : EReal) := (EReal.coe_toReal htop hbot).symm
  have hepi := (mem_frechetSubdiff_iff_epigraphLinear_mem_frechetNormalCone hr).mp hξ
  have hglob := (mem_frechetNormalCone_iff_of_convex hf (by simp [hr])).mp hepi
  refine ⟨hbot, htop, fun y ↦ ?_⟩
  generalize hfy : f y = z
  induction z with
  | bot =>
    have hineq := hglob (y, r + ξ (y - x) - 1) (by simp [hfy])
    have hphi : epigraphLinear ξ ((y, r + ξ (y - x) - 1) - (x, r)) = 1 := by
      change ξ (y - x) - (r + ξ (y - x) - 1 - r) = 1
      ring
    rw [hphi] at hineq
    linarith
  | top => exact le_top
  | coe s =>
    have hineq := hglob (y, s) (by simp [hfy])
    have hphi : epigraphLinear ξ ((y, s) - (x, r)) = ξ (y - x) - (s - r) := rfl
    rw [hphi] at hineq
    rw [EReal.coe_le_coe_iff]
    change r + ξ (y - x) ≤ s
    linarith

end Normed

/-- The union of the two coordinate axes in `EuclideanSpace ℝ (Fin 2)`. -/
def coordAxesSet : Set (EuclideanSpace ℝ (Fin 2)) :=
  {u | u 0 = 0 ∨ u 1 = 0}

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.coordAxesSet`. -/
theorem coordAxesSet_def :
    coordAxesSet = {u : EuclideanSpace ℝ (Fin 2) | u 0 = 0 ∨ u 1 = 0} := rfl

/-- Membership characterization for
`OptimizationDynamics.VariationalAnalysis.coordAxesSet`. -/
@[simp, grind =]
theorem mem_coordAxesSet_iff {u : EuclideanSpace ℝ (Fin 2)} :
    u ∈ coordAxesSet ↔ u 0 = 0 ∨ u 1 = 0 := Iff.rfl

/-- The coordinate-axes union `coordAxesSet` is closed in `EuclideanSpace ℝ (Fin 2)`. -/
theorem isClosed_coordAxesSet : IsClosed coordAxesSet :=
  (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0) continuous_const).union
    (isClosed_eq (PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1) continuous_const)

/-- The origin belongs to `coordAxesSet`. -/
theorem zero_mem_coordAxesSet : (0 : EuclideanSpace ℝ (Fin 2)) ∈ coordAxesSet :=
  Or.inl rfl

private lemma eucl2_decomp (u : EuclideanSpace ℝ (Fin 2)) :
    u = u 0 • EuclideanSpace.single 0 1 + u 1 • EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp

private lemma apply_single_eq_zero_of_mem_frechetNormalCone_coordAxesSet
    {z : EuclideanSpace ℝ (Fin 2)} {ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ}
    (hξ : ξ ∈ frechetNormalCone coordAxesSet z) {i : Fin 2}
    (hi : ∀ t : ℝ, z + t • EuclideanSpace.single i 1 ∈ coordAxesSet) :
    ξ (EuclideanSpace.single i 1) = 0 := by
  have hle : ∀ s : ℝ, s = 1 ∨ s = -1 → s * ξ (EuclideanSpace.single i 1) ≤ 0 := by
    intro s hs
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨δ, hδ, hball⟩ := (mem_frechetNormalCone_iff_exists_pos.1 hξ).2 ε hε
    let t : ℝ := δ / 2
    have ht_pos : 0 < t := half_pos hδ
    have h_abs_s : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
    let e : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single i 1
    have hts_norm : ‖(t * s) • e‖ = t := by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos ht_pos, h_abs_s, mul_one,
        (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin 2)).1 i, mul_one]
    have hineq := hball (z + (t * s) • e) (hi (t * s))
      (by rw [add_sub_cancel_left, hts_norm]; exact half_lt_self hδ)
    rw [add_sub_cancel_left, hts_norm, ξ.map_smul, smul_eq_mul, mul_assoc, mul_comm ε t,
      mul_le_mul_iff_right₀ ht_pos] at hineq
    linarith
  linarith [hle 1 (Or.inl rfl), hle (-1) (Or.inr rfl)]

/-- At the origin, the Fréchet normal cone to `coordAxesSet` collapses to `{0}`. -/
theorem frechetNormalCone_coordAxesSet_zero :
    frechetNormalCone coordAxesSet 0 = {0} := by
  refine Subset.antisymm (fun ξ hξ ↦ ?_)
    (singleton_subset_iff.2 (zero_mem_frechetNormalCone_iff.2 zero_mem_coordAxesSet))
  rw [mem_singleton_iff]
  have h0 := apply_single_eq_zero_of_mem_frechetNormalCone_coordAxesSet hξ (i := 0)
    fun t ↦ Or.inr (by simp)
  have h1 := apply_single_eq_zero_of_mem_frechetNormalCone_coordAxesSet hξ (i := 1)
    fun t ↦ Or.inl (by simp)
  ext u; change ξ u = 0
  rw [eucl2_decomp u, ξ.map_add, ξ.map_smul, ξ.map_smul, h0, h1]; simp

private lemma mem_limitingNormalCone_coordAxesSet_of_apply_single_eq_zero
    {ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} (i j : Fin 2) (hij : i ≠ j)
    (hi : ξ (EuclideanSpace.single i 1) = 0) :
    ξ ∈ limitingNormalCone coordAxesSet 0 := by
  let u : ℕ → EuclideanSpace ℝ (Fin 2) := fun n ↦
    ((1 : ℝ) / ((n : ℝ) + 1)) • EuclideanSpace.single i 1
  refine ⟨u, fun _ ↦ ξ, fun n ↦ ?_, ?_, tendsto_const_nhds⟩
  · rw [mem_frechetNormalCone_iff_exists_pos]
    have hmem_u : u n ∈ coordAxesSet := by
      rcases Fin.exists_fin_two.1 ⟨j, rfl⟩ with rfl | rfl
      · exact Or.inl (by simp [u, hij.symm])
      · exact Or.inr (by simp [u, hij.symm])
    refine ⟨hmem_u, fun ε _ ↦
      ⟨1 / ((n : ℝ) + 1), by positivity, fun y hy hynorm ↦ ?_⟩⟩
    by_cases hyi : y i = 0
    · exfalso
      have hcoord : |y i - u n i| ≤ ‖y - u n‖ := by
        simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (p := 2) (y - u n) i
      have hui : u n i = 1 / ((n : ℝ) + 1) := by simp [u]
      rw [hyi, zero_sub, abs_neg, hui, abs_of_pos (by positivity)] at hcoord
      linarith
    · have hy_sub : y - u n = (y i - u n i) • EuclideanSpace.single i 1 := by
        rcases Fin.exists_fin_two.1 ⟨i, rfl⟩ with rfl | rfl
        · have h1 : (y - u n) 1 = 0 := by simp [hy.resolve_left hyi, u]
          rw [eucl2_decomp (y - u n), h1, zero_smul, add_zero]; rfl
        · have h0 : (y - u n) 0 = 0 := by simp [hy.resolve_right hyi, u]
          rw [eucl2_decomp (y - u n), h0, zero_smul, zero_add]; rfl
      rw [hy_sub, ξ.map_smul, hi, smul_zero]; positivity
  · have h_inv : Tendsto (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 (0 : ℝ)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim := h_inv.smul_const (EuclideanSpace.single i (1 : ℝ))
    rwa [zero_smul] at hlim

/-- Exact characterization of `limitingNormalCone coordAxesSet 0`: a functional belongs to it iff it
vanishes on `EuclideanSpace.single 0 1` or `EuclideanSpace.single 1 1`. -/
theorem mem_limitingNormalCone_coordAxesSet_zero_iff
    {ξ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ} :
    ξ ∈ limitingNormalCone coordAxesSet 0 ↔
      ξ (EuclideanSpace.single 0 1) = 0 ∨ ξ (EuclideanSpace.single 1 1) = 0 := by
  constructor
  · rintro ⟨u, η, hmem, _, hη⟩
    by_contra! hne
    rcases hne with ⟨hne0, hne1⟩
    let e0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let e1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    have hlim0 := (ContinuousLinearMap.apply ℝ ℝ e0).continuous.tendsto ξ |>.comp hη
    have hlim1 := (ContinuousLinearMap.apply ℝ ℝ e1).continuous.tendsto ξ |>.comp hη
    obtain ⟨n, hn0, hn1⟩ := ((hlim0.eventually_ne hne0).and (hlim1.eventually_ne hne1)).exists
    rcases (hmem n).1 with hu0 | hu1
    · exact hn1 (apply_single_eq_zero_of_mem_frechetNormalCone_coordAxesSet (hmem n) fun t ↦
        Or.inl (by simp [hu0]))
    · exact hn0 (apply_single_eq_zero_of_mem_frechetNormalCone_coordAxesSet (hmem n) fun t ↦
        Or.inr (by simp [hu1]))
  · rintro (h0 | h1)
    · exact mem_limitingNormalCone_coordAxesSet_of_apply_single_eq_zero 0 1 (by decide) h0
    · exact mem_limitingNormalCone_coordAxesSet_of_apply_single_eq_zero 1 0 (by decide) h1

/-- The closed set `coordAxesSet` is not normally regular at the origin `0`. -/
theorem not_isNormallyRegularAt_coordAxesSet_zero :
    ¬ IsNormallyRegularAt coordAxesSet 0 := by
  rintro ⟨_, heq⟩
  let ξ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  have hmem : ξ₀ ∈ limitingNormalCone coordAxesSet 0 :=
    mem_limitingNormalCone_coordAxesSet_zero_iff.2 (Or.inr (by simp [ξ₀]))
  rw [heq, frechetNormalCone_coordAxesSet_zero, mem_singleton_iff] at hmem
  have hval : ξ₀ (EuclideanSpace.single 0 1) = 1 := by simp [ξ₀]
  have hzero : ξ₀ (EuclideanSpace.single 0 1) = 0 := by rw [hmem]; rfl
  linarith

/-- Unlike the Fréchet normal cone, `limitingNormalCone coordAxesSet 0` is not convex.
This differs from [paperlib2026e] through selected geometry on pinned mathlib.
-/
@[main_result, cite paperlib2026e (relation := adapted)]
theorem not_convex_limitingNormalCone_coordAxesSet_zero :
    ¬ Convex ℝ (limitingNormalCone coordAxesSet 0) := by
  intro hconv
  let ξ₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let ξ₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  have h0 : ξ₀ ∈ limitingNormalCone coordAxesSet 0 :=
    mem_limitingNormalCone_coordAxesSet_zero_iff.2 (Or.inr (by simp [ξ₀]))
  have h1 : ξ₁ ∈ limitingNormalCone coordAxesSet 0 :=
    mem_limitingNormalCone_coordAxesSet_zero_iff.2 (Or.inl (by simp [ξ₁]))
  let μ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    (1 / 2 : ℝ) • ξ₀ + (1 / 2 : ℝ) • ξ₁
  have hmid : μ ∈ limitingNormalCone coordAxesSet 0 :=
    hconv h0 h1 (by norm_num) (by norm_num) (by norm_num)
  rcases mem_limitingNormalCone_coordAxesSet_zero_iff.1 hmid with hm0 | hm1
  · have hval : μ (EuclideanSpace.single 0 1) = 1 / 2 := by
      change (1 / 2 : ℝ) * ξ₀ (EuclideanSpace.single 0 1) +
        (1 / 2 : ℝ) * ξ₁ (EuclideanSpace.single 0 1) = 1 / 2
      simp [ξ₀, ξ₁]
    linarith
  · have hval : μ (EuclideanSpace.single 1 1) = 1 / 2 := by
      change (1 / 2 : ℝ) * ξ₀ (EuclideanSpace.single 1 1) +
        (1 / 2 : ℝ) * ξ₁ (EuclideanSpace.single 1 1) = 1 / 2
      simp [ξ₀, ξ₁]
    linarith

/-- Every closed Euclidean ball `Metric.closedBall 0 R` (`0 < R`) in `EuclideanSpace ℝ (Fin 2)` is
normally regular at every boundary and interior point `x ∈ Metric.closedBall 0 R`. -/
theorem isNormallyRegularAt_closedBall {R : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hR : 0 < R) (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :
    IsNormallyRegularAt (Metric.closedBall 0 R) x := by
  by_cases h0 : x = 0
  · subst h0
    have hnhds : Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) R ∈ 𝓝 0 :=
      Metric.closedBall_mem_nhds 0 hR
    refine ⟨Metric.mem_closedBall_self hR.le, Subset.antisymm ?_
      (frechetNormalCone_subset_limitingNormalCone _ _)⟩
    rw [frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds]
    rintro ξ ⟨u, η, hmem, hu, hη⟩
    have hev : ∀ᶠ n in atTop, η n = 0 := by
      filter_upwards [hu.eventually (Metric.ball_mem_nhds 0 hR)] with n hn
      have hnhds_n := Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hn)
        Metric.ball_subset_closedBall
      exact mem_singleton_iff.1 (frechetNormalCone_eq_singleton_zero_of_mem_nhds hnhds_n ▸ hmem n)
    exact mem_singleton_iff.2
      (tendsto_nhds_unique hη (tendsto_const_nhds.congr' (hev.mono fun _ hn ↦ hn.symm)))
  · exact (convex_closedBall (0 : EuclideanSpace ℝ (Fin 2)) R).isNormallyRegularAt hx

end OptimizationDynamics.VariationalAnalysis
