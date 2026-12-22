/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Adapted from PaperLib/Optimization/VariationalAnalysis/ClarkeCalculus.lean in formal-papers,
commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026d]).
The upstream project is distributed under Apache 2.0.
Changes: selected Clarke primitives, sublinear support construction, nonsmooth calculus,
strict derivative collapse, Lebourg mean value theorem, and norm/cusp witnesses; existing
mathlib local Lipschitz and dual-space APIs; no normal-cone or convex-subdifferential
replacement; Lean/mathlib v4.34.1 imports, namespace, provenance, and statement pins.
-/

module

import Mathlib.Analysis.Calculus.FDeriv.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Normed.Module.HahnBanach
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual
public import OptimizationDynamics.Foundations.Analysis.Calculus.VariationalGeometry
import Mathlib.Analysis.Normed.Module.WeakDual
import Mathlib.Tactic.Positivity.Finset

/-!
# Clarke generalized gradients and nonsmooth mean values

The generalized directional derivative is an extended-real upper limit of neighboring
positive difference quotients. Local Lipschitz continuity makes it finite and sublinear.
Hahn–Banach constructs an actual continuous dual supporting functional in every direction.
The generalized gradient is nonempty, closed, convex, and norm bounded; Fermat, exact scalar
and negation rules, strict derivative collapse, and Lebourg's mean value theorem follow.
No finite-dimensionality, completeness, supplied subgradient, or supplied mean-value point
is assumed.
-/

@[expose] public section

open Filter Set
open scoped Topology NNReal Pointwise

namespace OptimizationDynamics.VariationalAnalysis

private lemma limsup_comp_le_of_tendsto {α β : Type*} {l : Filter α} {l' : Filter β} {Φ : α → β}
    (hΦ : Tendsto Φ l l') (g : β → EReal) :
    Filter.limsup (fun x ↦ g (Φ x)) l ≤ Filter.limsup g l' := by
  rw [Filter.limsup_eq, Filter.limsup_eq]; exact sInf_le_sInf fun _ ha ↦ hΦ.eventually ha

private lemma ereal_le_limsup_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {a : EReal} (h : ∀ᶠ x in l, a ≤ u x) : a ≤ Filter.limsup u l := by
  refine le_of_eq_of_le (Filter.limsup_const (f := l) a).symm ?_
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hb ↦ (h.and hb).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

private lemma ereal_limsup_le_of_eventually_le {α : Type*} {l : Filter α} [l.NeBot]
    {u : α → EReal} {b : EReal} (h : ∀ᶠ x in l, u x ≤ b) : Filter.limsup u l ≤ b := by
  refine le_of_le_of_eq ?_ (Filter.limsup_const (f := l) b)
  rw [Filter.limsup_eq, Filter.limsup_eq]
  exact sInf_le_sInf fun _ hc ↦ (h.and hc).mono fun _ ⟨h₁, h₂⟩ ↦ h₁.trans h₂

/-! ### Pointwise Local Lipschitz Continuity -/

section LocallyLipschitzAt

variable {E : Type*} [SeminormedAddCommGroup E]

/-- Local `K`-Lipschitz continuity of `f : E → ℝ` at `x : E`: `0 ≤ K` and there exists `U ∈ 𝓝 x`
on which `|f y - f z| ≤ K * ‖y - z‖` for all `y, z ∈ U`. -/
def IsLocallyLipschitzWithAt (K : ℝ) (f : E → ℝ) (x : E) : Prop :=
  0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ K * ‖y - z‖

/-- Definitional unfolding of
`OptimizationDynamics.VariationalAnalysis.IsLocallyLipschitzWithAt`. -/
theorem isLocallyLipschitzWithAt_def (K : ℝ) (f : E → ℝ) (x : E) :
    IsLocallyLipschitzWithAt K f x ↔
      0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Logical characterization of
`OptimizationDynamics.VariationalAnalysis.IsLocallyLipschitzWithAt`. -/
@[simp, grind =] theorem isLocallyLipschitzWithAt_iff {K : ℝ} {f : E → ℝ} {x : E} :
    IsLocallyLipschitzWithAt K f x ↔
      0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, |f y - f z| ≤ K * ‖y - z‖ := Iff.rfl

/-- Any local Lipschitz constant `K` in `IsLocallyLipschitzWithAt K f x` is nonnegative. -/
theorem IsLocallyLipschitzWithAt.nonneg {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) : 0 ≤ K := hf.1

/-- Monotonicity of `IsLocallyLipschitzWithAt` in the Lipschitz constant `K`. -/
theorem IsLocallyLipschitzWithAt.mono {K K' : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (hKK' : K ≤ K') : IsLocallyLipschitzWithAt K' f x := by
  rcases hf with ⟨hK, U, hU, hlip⟩
  exact ⟨hK.trans hKK', U, hU, fun y hy z hz ↦
    (hlip y hy z hz).trans (mul_le_mul_of_nonneg_right hKK' (norm_nonneg _))⟩

/-- Equivalence between `IsLocallyLipschitzWithAt (K : ℝ) f x` (`K : ℝ≥0`) and existence of a
neighborhood `U ∈ 𝓝 x` satisfying `LipschitzOnWith K f U`. -/
theorem isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith {K : ℝ≥0} {f : E → ℝ} {x : E} :
    IsLocallyLipschitzWithAt (K : ℝ) f x ↔ ∃ U ∈ 𝓝 x, LipschitzOnWith K f U := by
  rw [isLocallyLipschitzWithAt_iff, and_iff_right K.coe_nonneg]
  refine exists_congr fun U ↦ and_congr_right fun _ ↦ ?_
  simp only [lipschitzOnWith_iff_dist_le_mul, dist_eq_norm, Real.norm_eq_abs]

/-- A function locally `K`-Lipschitz at `x` is continuous at `x`. -/
theorem IsLocallyLipschitzWithAt.continuousAt {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) : ContinuousAt f x := by
  have hcoe : IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f x := by
    rwa [Real.coe_toNNReal K hf.nonneg]
  obtain ⟨U, hU, hlip⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
  exact hlip.continuousOn.continuousAt hU

/-- Negation preserves `IsLocallyLipschitzWithAt K · x`. -/
theorem IsLocallyLipschitzWithAt.neg {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) : IsLocallyLipschitzWithAt K (-f) x := by
  rcases hf with ⟨hK, U, hU, hlip⟩
  refine ⟨hK, U, hU, fun y hy z hz ↦ ?_⟩
  rw [show |(-f) y - (-f) z| = |f y - f z| by
    change |-f y - -f z| = |f y - f z|; rw [← abs_neg]; ring_nf]
  exact hlip y hy z hz

/-- Addition of locally Lipschitz functions adds their Lipschitz constants at `x`. -/
theorem IsLocallyLipschitzWithAt.add {K₁ K₂ : ℝ} {f g : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K₁ f x) (hg : IsLocallyLipschitzWithAt K₂ g x) :
    IsLocallyLipschitzWithAt (K₁ + K₂) (f + g) x := by
  rcases hf with ⟨hK₁, U₁, hU₁, hlip₁⟩; rcases hg with ⟨hK₂, U₂, hU₂, hlip₂⟩
  refine ⟨add_nonneg hK₁ hK₂, U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun y hy z hz ↦ ?_⟩
  calc |(f + g) y - (f + g) z|
      = |(f y - f z) + (g y - g z)| := by change |f y + g y - (f z + g z)| = _; ring_nf
    _ ≤ |f y - f z| + |g y - g z| := abs_add_le _ _
    _ ≤ K₁ * ‖y - z‖ + K₂ * ‖y - z‖ := add_le_add (hlip₁ y hy.1 z hz.1) (hlip₂ y hy.2 z hz.2)
    _ = (K₁ + K₂) * ‖y - z‖ := (add_mul K₁ K₂ ‖y - z‖).symm

/-- Local Lipschitz continuity of `f : E → ℝ` at `x : E`: `IsLocallyLipschitzWithAt K f x` holds
for some constant `K : ℝ`. -/
def IsLocallyLipschitzAt (f : E → ℝ) (x : E) : Prop := ∃ K : ℝ, IsLocallyLipschitzWithAt K f x

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.IsLocallyLipschitzAt`. -/
theorem isLocallyLipschitzAt_def (f : E → ℝ) (x : E) :
    IsLocallyLipschitzAt f x ↔ ∃ K : ℝ, IsLocallyLipschitzWithAt K f x := Iff.rfl

/-- Logical characterization of `OptimizationDynamics.VariationalAnalysis.IsLocallyLipschitzAt`. -/
@[simp, grind =] theorem isLocallyLipschitzAt_iff {f : E → ℝ} {x : E} :
    IsLocallyLipschitzAt f x ↔ ∃ K : ℝ, IsLocallyLipschitzWithAt K f x := Iff.rfl

/-- `IsLocallyLipschitzWithAt K f x` implies `IsLocallyLipschitzAt f x`. -/
theorem IsLocallyLipschitzWithAt.isLocallyLipschitzAt {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) : IsLocallyLipschitzAt f x := ⟨K, hf⟩

/-- A function locally Lipschitz at `x` is continuous at `x`. -/
theorem IsLocallyLipschitzAt.continuousAt {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) : ContinuousAt f x := let ⟨_, hK⟩ := hf; hK.continuousAt

/-- Negation preserves `IsLocallyLipschitzAt · x`. -/
theorem IsLocallyLipschitzAt.neg {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) :
    IsLocallyLipschitzAt (-f) x := let ⟨K, hK⟩ := hf; ⟨K, hK.neg⟩

/-- Addition preserves `IsLocallyLipschitzAt · x`. -/
theorem IsLocallyLipschitzAt.add {f g : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (hg : IsLocallyLipschitzAt g x) :
    IsLocallyLipschitzAt (f + g) x :=
  let ⟨K₁, hK₁⟩ := hf; let ⟨K₂, hK₂⟩ := hg; ⟨K₁ + K₂, hK₁.add hK₂⟩

/-- Global bridge: `LocallyLipschitz f` holds iff `f` is locally Lipschitz at every `x : E`. -/
theorem locallyLipschitz_iff_forall_isLocallyLipschitzAt {f : E → ℝ} :
    LocallyLipschitz f ↔ ∀ x, IsLocallyLipschitzAt f x := by
  refine ⟨fun hf x ↦ ?_, fun hf x ↦ ?_⟩
  · obtain ⟨K, U, hU, hlip⟩ := hf x
    exact ⟨(K : ℝ), isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.2 ⟨U, hU, hlip⟩⟩
  · obtain ⟨K, hK⟩ := hf x
    have hcoe : IsLocallyLipschitzWithAt ((Real.toNNReal K : ℝ≥0) : ℝ) f x := by
      rwa [Real.coe_toNNReal K hK.nonneg]
    obtain ⟨U, hU, hlip⟩ := isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.1 hcoe
    exact ⟨Real.toNNReal K, U, hU, hlip⟩

end LocallyLipschitzAt

/-! ### Clarke Directional Derivative, Generalized Gradient, and Seminormed Calculus -/

section Seminormed

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Clarke generalized directional derivative `f°(x; v) ∈ EReal` of `f : E → ℝ` at `x : E` in
direction `v : E`, defined as the upper limit of `(f (y + t • v) - f y) / t` along
`𝓝 x ×ˢ 𝓝[>] (0 : ℝ)`. -/
noncomputable def clarkeDirDeriv (f : E → ℝ) (x v : E) : EReal :=
  Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
    (𝓝 x ×ˢ 𝓝[>] (0 : ℝ))

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.clarkeDirDeriv`. -/
theorem clarkeDirDeriv_def (f : E → ℝ) (x v : E) :
    clarkeDirDeriv f x v =
      Filter.limsup (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := rfl

/-- The Clarke generalized gradient (Clarke subdifferential) `∂_C f(x)` of `f : E → ℝ` at `x : E`,
consisting of all `ξ : E →L[ℝ] ℝ` dominated by `clarkeDirDeriv f x` in every direction `v : E`. -/
def clarkeSubdiff (f : E → ℝ) (x : E) : Set (E →L[ℝ] ℝ) :=
  {ξ | ∀ v : E, (ξ v : EReal) ≤ clarkeDirDeriv f x v}

/-- Definitional unfolding of `OptimizationDynamics.VariationalAnalysis.clarkeSubdiff`. -/
theorem clarkeSubdiff_def (f : E → ℝ) (x : E) :
    clarkeSubdiff f x = {ξ | ∀ v : E, (ξ v : EReal) ≤ clarkeDirDeriv f x v} := rfl

/-- Membership characterization for `OptimizationDynamics.VariationalAnalysis.clarkeSubdiff`. -/
@[simp, grind =] theorem mem_clarkeSubdiff_iff {f : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ} :
    ξ ∈ clarkeSubdiff f x ↔ ∀ v : E, (ξ v : EReal) ≤ clarkeDirDeriv f x v := Iff.rfl

private lemma tendsto_line_nhdsGT {F : Type*} [SeminormedAddCommGroup F] [NormedSpace ℝ F]
    (x v : F) : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have h0 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
    simpa using hcont.tendsto (0 : ℝ)
  exact h0.mono_left nhdsWithin_le_nhds

private lemma tendsto_clarke_shear (x v : E) :
    Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.2))
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
  refine Tendsto.prodMk ?_ tendsto_snd
  have hcont : Continuous (fun p : E × ℝ ↦ p.1 + p.2 • v) :=
    continuous_fst.add (continuous_snd.smul continuous_const)
  have hlim : Tendsto (fun p : E × ℝ ↦ p.1 + p.2 • v) (𝓝 (x, (0 : ℝ))) (𝓝 x) := by
    simpa using hcont.tendsto (x, (0 : ℝ))
  exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)

private lemma limsup_slice_le_clarkeDirDeriv (f : E → ℝ) (x v : E) :
    Filter.limsup (fun t : ℝ ↦ (((f (x + t • v) - f x) / t : ℝ) : EReal)) (𝓝[>] (0 : ℝ)) ≤
      clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def]
  exact limsup_comp_le_of_tendsto (tendsto_const_nhds.prodMk tendsto_id)
    (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))

/-- At direction `0`, the Clarke generalized directional derivative vanishes. -/
@[simp] theorem clarkeDirDeriv_zero_right (f : E → ℝ) (x : E) : clarkeDirDeriv f x 0 = 0 := by
  simp [clarkeDirDeriv_def]

/-- The Clarke generalized directional derivative of the zero function vanishes everywhere. -/
@[simp] theorem clarkeDirDeriv_zero_left (x v : E) : clarkeDirDeriv (0 : E → ℝ) x v = 0 := by
  simp [clarkeDirDeriv_def]

/-- Reflection symmetry of Clarke directional derivatives: `(-f)°(x; v) = f°(x; -v)`. -/
theorem clarkeDirDeriv_neg_left (f : E → ℝ) (x v : E) :
    clarkeDirDeriv (-f) x v = clarkeDirDeriv f x (-v) := by
  have hle : ∀ (g : E → ℝ) (w : E), clarkeDirDeriv (-g) x w ≤ clarkeDirDeriv g x (-w) := by
    intro g w
    have hcomp := limsup_comp_le_of_tendsto (tendsto_clarke_shear x w)
      (fun p : E × ℝ ↦ (((g (p.1 + p.2 • (-w)) - g p.1) / p.2 : ℝ) : EReal))
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]; refine le_of_eq_of_le ?_ hcomp
    congr 1; ext p; dsimp only
    rw [show p.1 + p.2 • w + p.2 • (-w) = p.1 by rw [smul_neg, add_neg_cancel_right]]
    change (((-g (p.1 + p.2 • w) - -g p.1) / p.2 : ℝ) : EReal) = _; congr 1; ring
  exact le_antisymm (hle f v) (by simpa using hle (-f) (-v))

/-- Pointwise-negation form of `clarkeDirDeriv_neg_left`. -/
theorem clarkeDirDeriv_neg_fun (f : E → ℝ) (x v : E) :
    clarkeDirDeriv (fun y ↦ -f y) x v = clarkeDirDeriv f x (-v) := clarkeDirDeriv_neg_left f x v

/-- Positive scalar homogeneity in the function argument: `(c • f)°(x; v) = c * f°(x; v)` for
`0 < c`. -/
theorem clarkeDirDeriv_smul_left_of_pos {f : E → ℝ} {c : ℝ} (hc : 0 < c) (x v : E) :
    clarkeDirDeriv (c • f) x v = (c : EReal) * clarkeDirDeriv f x v := by
  rw [clarkeDirDeriv_def, clarkeDirDeriv_def,
    ← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 hc.le) (EReal.coe_ne_top c)]
  congr 1; ext p; rw [← EReal.coe_mul]
  change (((c * f (p.1 + p.2 • v) - c * f p.1) / p.2 : ℝ) : EReal) = _; congr 1; ring

private lemma ereal_coe_pos_mul_inv_cancel {c : ℝ} (hc : 0 < c) (z : EReal) :
    (c : EReal) * (((c⁻¹ : ℝ) : EReal) * z) = z := by
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 (inv_pos.2 hc)),
      EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]
  | coe r => rw [← EReal.coe_mul, ← EReal.coe_mul, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]

/-- Positive homogeneity in the direction argument: `f°(x; c • v) = c * f°(x; v)` for `0 < c`. -/
theorem clarkeDirDeriv_smul_right_of_pos (f : E → ℝ) (x v : E) {c : ℝ} (hc : 0 < c) :
    clarkeDirDeriv f x (c • v) = (c : EReal) * clarkeDirDeriv f x v := by
  have hle : ∀ (w : E) {a : ℝ}, 0 < a →
      clarkeDirDeriv f x (a • w) ≤ (a : EReal) * clarkeDirDeriv f x w := fun w {a} ha ↦ by
    have hscale : Tendsto (fun p : E × ℝ ↦ (p.1, a * p.2))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) := by
      refine tendsto_fst.prodMk (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
      · have hcont : Continuous (fun p : E × ℝ ↦ a * p.2) := continuous_const.mul continuous_snd
        have hlim : Tendsto (fun p : E × ℝ ↦ a * p.2) (𝓝 (x, (0 : ℝ))) (𝓝 0) := by
          simpa using hcont.tendsto (x, (0 : ℝ))
        exact hlim.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
      · filter_upwards [prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))]
          with p hp; exact mul_pos ha hp.2
    have hcomp := limsup_comp_le_of_tendsto hscale
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal))
    rw [clarkeDirDeriv_def, clarkeDirDeriv_def]
    refine le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_left hcomp (EReal.coe_nonneg.2 ha.le))
    rw [← EReal.limsup_const_mul_of_nonneg_of_ne_top (EReal.coe_nonneg.2 ha.le)
      (EReal.coe_ne_top a)]
    congr 1; ext p
    rw [← EReal.coe_mul, smul_smul, mul_comm p.2 a, mul_div_assoc', mul_div_mul_left _ _ ha.ne']
  refine le_antisymm (hle v hc) ?_
  have hinv := hle (c • v) (inv_pos.2 hc); rw [inv_smul_smul₀ hc.ne'] at hinv
  exact (mul_le_mul_of_nonneg_left hinv (EReal.coe_nonneg.2 hc.le)).trans_eq
    (ereal_coe_pos_mul_inv_cancel hc _)

private lemma eventually_abs_diff_quotient_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    ∀ᶠ p : E × ℝ in 𝓝 x ×ˢ 𝓝[>] (0 : ℝ),
      |(f (p.1 + p.2 • v) - f p.1) / p.2| ≤ K * ‖v‖ := by
  rcases hf with ⟨_, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  filter_upwards [prod_mem_prod (Metric.ball_mem_nhds x (half_pos hr))
    (Ioo_mem_nhdsGT (div_pos hr (by positivity : 0 < 2 * (‖v‖ + 1))))] with p ⟨hy, ht₀, ht₁⟩
  have hy_mem : p.1 ∈ U := hball (Metric.ball_subset_ball (half_le_self hr.le) hy)
  have hyt_mem : p.1 + p.2 • v ∈ U := hball <| Metric.mem_ball.2 <| by
    rw [dist_eq_norm, show p.1 + p.2 • v - x = p.2 • v + (p.1 - x) by abel]
    have hy' : ‖p.1 - x‖ < r / 2 := by simpa [Metric.mem_ball, dist_eq_norm] using hy
    have htv : ‖p.2 • v‖ < r / 2 := by
      rw [norm_smul, Real.norm_of_nonneg ht₀.le]
      calc p.2 * ‖v‖ ≤ p.2 * (‖v‖ + 1) := mul_le_mul_of_nonneg_left (by linarith) ht₀.le
        _ < (r / (2 * (‖v‖ + 1))) * (‖v‖ + 1) := mul_lt_mul_of_pos_right ht₁ (by positivity)
        _ = r / 2 := by field_simp
    exact (norm_add_le _ _).trans_lt ((add_lt_add htv hy').trans_eq (add_halves r))
  rw [abs_div, abs_of_pos ht₀, div_le_iff₀ ht₀]
  calc |f (p.1 + p.2 • v) - f p.1|
      ≤ K * ‖p.1 + p.2 • v - p.1‖ := hlip _ hyt_mem _ hy_mem
    _ = K * ‖v‖ * p.2 := by rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht₀.le]; ring

/-- Lower Lipschitz bound `-(K * ‖v‖) ≤ f°(x; v)` under `IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.neg_mul_norm_le_clarkeDirDeriv {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    ((-(K * ‖v‖) : ℝ) : EReal) ≤ clarkeDirDeriv f x v :=
  ereal_le_limsup_of_eventually_le <|
    (eventually_abs_diff_quotient_le hf v).mono fun _ hp ↦ EReal.coe_le_coe_iff.2 (abs_le.1 hp).1

/-- Upper Lipschitz bound `f°(x; v) ≤ K * ‖v‖` under `IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_le_mul_norm {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    clarkeDirDeriv f x v ≤ ((K * ‖v‖ : ℝ) : EReal) :=
  ereal_limsup_le_of_eventually_le <|
    (eventually_abs_diff_quotient_le hf v).mono fun _ hp ↦ EReal.coe_le_coe_iff.2 (abs_le.1 hp).2

/-- Under `IsLocallyLipschitzWithAt K f x`, `clarkeDirDeriv f x v ≠ ⊥`. -/
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_ne_bot {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) : clarkeDirDeriv f x v ≠ ⊥ :=
  ne_bot_of_le_ne_bot (EReal.coe_ne_bot _) (hf.neg_mul_norm_le_clarkeDirDeriv v)

/-- Under `IsLocallyLipschitzWithAt K f x`, `clarkeDirDeriv f x v ≠ ⊤`. -/
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_ne_top {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) : clarkeDirDeriv f x v ≠ ⊤ :=
  ne_top_of_le_ne_top (EReal.coe_ne_top _) (hf.clarkeDirDeriv_le_mul_norm v)

/-- Under `IsLocallyLipschitzWithAt K f x`, `((f°(x; v)).toReal : EReal) = f°(x; v)`. -/
theorem IsLocallyLipschitzWithAt.coe_toReal_clarkeDirDeriv {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    ((clarkeDirDeriv f x v).toReal : EReal) = clarkeDirDeriv f x v :=
  EReal.coe_toReal (hf.clarkeDirDeriv_ne_top v) (hf.clarkeDirDeriv_ne_bot v)

/-- Real norm bound `|(clarkeDirDeriv f x v).toReal| ≤ K * ‖v‖` under
`IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.abs_toReal_clarkeDirDeriv_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    |(clarkeDirDeriv f x v).toReal| ≤ K * ‖v‖ :=
  abs_le.2 ⟨EReal.coe_le_coe_iff.1
      ((hf.neg_mul_norm_le_clarkeDirDeriv v).trans_eq (hf.coe_toReal_clarkeDirDeriv v).symm),
    EReal.coe_le_coe_iff.1
      ((hf.coe_toReal_clarkeDirDeriv v).trans_le (hf.clarkeDirDeriv_le_mul_norm v))⟩

/-- Directional subadditivity of `clarkeDirDeriv` under `IsLocallyLipschitzWithAt K f x`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_add_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v w : E) :
    clarkeDirDeriv f x (v + w) ≤ clarkeDirDeriv f x v + clarkeDirDeriv f x w := by
  let u₁ : E × ℝ → EReal := fun p ↦
    (((f ((p.1 + p.2 • w) + p.2 • v) - f (p.1 + p.2 • w)) / p.2 : ℝ) : EReal)
  let u₂ : E × ℝ → EReal := fun p ↦ (((f (p.1 + p.2 • w) - f p.1) / p.2 : ℝ) : EReal)
  have hdecomp : (fun p : E × ℝ ↦ (((f (p.1 + p.2 • (v + w)) - f p.1) / p.2 : ℝ) : EReal)) =
      u₁ + u₂ := by
    ext p; change _ = u₁ p + u₂ p; dsimp only [u₁, u₂]
    rw [← EReal.coe_add, smul_add, ← add_assoc, add_right_comm p.1 (p.2 • v) (p.2 • w)]
    congr 1; ring
  have hu₁ : Filter.limsup u₁ (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) ≤ clarkeDirDeriv f x v := by
    rw [clarkeDirDeriv_def]
    exact limsup_comp_le_of_tendsto (tendsto_clarke_shear x w)
      (fun p : E × ℝ ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal))
  rw [clarkeDirDeriv_def, hdecomp]
  exact (EReal.limsup_add_le (.inr (hf.clarkeDirDeriv_ne_top w))
    (.inr (hf.clarkeDirDeriv_ne_bot w))).trans (add_le_add hu₁ le_rfl)

/-- Real-valued directional subadditivity of `(clarkeDirDeriv f x ·).toReal` under
`IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.toReal_clarkeDirDeriv_add_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v w : E) :
    (clarkeDirDeriv f x (v + w)).toReal ≤
      (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv f x w).toReal := by
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, hf.coe_toReal_clarkeDirDeriv,
    hf.coe_toReal_clarkeDirDeriv, hf.coe_toReal_clarkeDirDeriv]
  exact hf.clarkeDirDeriv_add_le v w

private lemma toReal_clarkeDirDeriv_smul_of_pos {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) {c : ℝ} (hc : 0 < c) (v : E) :
    (clarkeDirDeriv f x (c • v)).toReal = c * (clarkeDirDeriv f x v).toReal := by
  conv_lhs =>
    rw [clarkeDirDeriv_smul_right_of_pos f x v hc, ← hf.coe_toReal_clarkeDirDeriv v,
      ← EReal.coe_mul, EReal.toReal_coe]

/-- Directional `K`-Lipschitz continuity of `(clarkeDirDeriv f x ·).toReal` under
`IsLocallyLipschitzWithAt K f x`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem IsLocallyLipschitzWithAt.abs_toReal_clarkeDirDeriv_sub_le {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v w : E) :
    |(clarkeDirDeriv f x v).toReal - (clarkeDirDeriv f x w).toReal| ≤ K * ‖v - w‖ := by
  have hone : ∀ a b : E,
      (clarkeDirDeriv f x a).toReal - (clarkeDirDeriv f x b).toReal ≤ K * ‖a - b‖ := fun a b ↦ by
    have hadd := hf.toReal_clarkeDirDeriv_add_le (a - b) b; rw [sub_add_cancel] at hadd
    linarith [(le_abs_self _).trans (hf.abs_toReal_clarkeDirDeriv_le (a - b))]
  exact abs_sub_le_iff.2 ⟨hone v w, norm_sub_rev v w ▸ hone w v⟩

/-- Sum subadditivity of `clarkeDirDeriv` in `EReal` whenever `f` or `g` is locally Lipschitz at
`x`. -/
theorem clarkeDirDeriv_add_le {f g : E → ℝ} {x : E}
    (hfg : IsLocallyLipschitzAt f x ∨ IsLocallyLipschitzAt g x) (v : E) :
    clarkeDirDeriv (f + g) x v ≤ clarkeDirDeriv f x v + clarkeDirDeriv g x v := by
  let u₁ : E × ℝ → EReal := fun p ↦ (((f (p.1 + p.2 • v) - f p.1) / p.2 : ℝ) : EReal)
  let u₂ : E × ℝ → EReal := fun p ↦ (((g (p.1 + p.2 • v) - g p.1) / p.2 : ℝ) : EReal)
  have hdecomp :
      (fun p : E × ℝ ↦ ((((f + g) (p.1 + p.2 • v) - (f + g) p.1) / p.2 : ℝ) : EReal)) =
        u₁ + u₂ := by
    ext p
    change (((f (p.1 + p.2 • v) + g (p.1 + p.2 • v) - (f p.1 + g p.1)) / p.2 : ℝ) : EReal) =
      u₁ p + u₂ p
    dsimp only [u₁, u₂]; rw [← EReal.coe_add]; congr 1; ring
  rw [clarkeDirDeriv_def, hdecomp]
  rcases hfg with ⟨Kf, hKf⟩ | ⟨Kg, hKg⟩
  · exact EReal.limsup_add_le (.inl (hKf.clarkeDirDeriv_ne_bot v))
      (.inl (hKf.clarkeDirDeriv_ne_top v))
  · exact EReal.limsup_add_le (.inr (hKg.clarkeDirDeriv_ne_top v))
      (.inr (hKg.clarkeDirDeriv_ne_bot v))

/-- Real-valued sum subadditivity of `clarkeDirDeriv` when `f` and `g` are locally Lipschitz at
`x`. -/
theorem toReal_clarkeDirDeriv_add_le_add {f g : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) (hg : IsLocallyLipschitzAt g x) (v : E) :
    (clarkeDirDeriv (f + g) x v).toReal ≤
      (clarkeDirDeriv f x v).toReal + (clarkeDirDeriv g x v).toReal := by
  rcases hf with ⟨Kf, hKf⟩; rcases hg with ⟨Kg, hKg⟩
  rw [← EReal.coe_le_coe_iff, EReal.coe_add, (hKf.add hKg).coe_toReal_clarkeDirDeriv,
    hKf.coe_toReal_clarkeDirDeriv, hKg.coe_toReal_clarkeDirDeriv]
  exact clarkeDirDeriv_add_le (.inl ⟨Kf, hKf⟩) v

/-! ### Clarke–Hahn–Banach Duality and Nonsmooth Calculus -/
/-- At every point `x : E`, `clarkeSubdiff f x` is norm-closed in `E →L[ℝ] ℝ`. -/
theorem isClosed_clarkeSubdiff (f : E → ℝ) (x : E) : IsClosed (clarkeSubdiff f x) := by
  rw [show clarkeSubdiff f x =
    ⋂ v : E, {ξ : E →L[ℝ] ℝ | (ξ v : EReal) ≤ clarkeDirDeriv f x v} by ext ξ; simp]
  exact isClosed_iInter fun v ↦
    isClosed_le (continuous_coe_real_ereal.comp (ContinuousLinearMap.apply ℝ ℝ v).continuous)
      continuous_const

/-- At every point `x : E`, `clarkeSubdiff f x` is convex. -/
theorem convex_clarkeSubdiff (f : E → ℝ) (x : E) : Convex ℝ (clarkeSubdiff f x) := by
  intro ξ₁ hξ₁ ξ₂ hξ₂ a b ha hb hab v
  have h₁ := hξ₁ v; have h₂ := hξ₂ v
  generalize clarkeDirDeriv f x v = z at h₁ h₂ ⊢
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.1 h₁))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff] at h₁ h₂ ⊢; change a * ξ₁ v + b * ξ₂ v ≤ r
    have hr : r = a * r + b * r := by rw [← add_mul, hab, one_mul]
    nlinarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]

/-- Dual-norm bound: `IsLocallyLipschitzWithAt K f x` implies `‖ξ‖ ≤ K` for all
`ξ ∈ clarkeSubdiff f x`. -/
theorem IsLocallyLipschitzWithAt.norm_le_of_mem_clarkeSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) {ξ : E →L[ℝ] ℝ} (hξ : ξ ∈ clarkeSubdiff f x) :
    ‖ξ‖ ≤ K := by
  refine ξ.opNorm_le_bound hf.nonneg fun v ↦ ?_
  rw [Real.norm_eq_abs, abs_le]
  have hpos := EReal.coe_le_coe_iff.1 ((hξ v).trans (hf.clarkeDirDeriv_le_mul_norm v))
  have hneg := EReal.coe_le_coe_iff.1 ((hξ (-v)).trans (hf.clarkeDirDeriv_le_mul_norm (-v)))
  rw [ξ.map_neg, norm_neg] at hneg; exact ⟨by linarith, hpos⟩

private lemma mul_le_toReal_clarkeDirDeriv_smul {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) {v : E} {s : ℝ}
    (hpos : s ≤ (clarkeDirDeriv f x v).toReal) (hneg : -s ≤ (clarkeDirDeriv f x (-v)).toReal)
    (c : ℝ) : c * s ≤ (clarkeDirDeriv f x (c • v)).toReal := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos_c : 0 < -c := neg_pos.2 hc
    calc c * s = (-c) * (-s) := by ring
      _ ≤ (-c) * (clarkeDirDeriv f x (-v)).toReal := mul_le_mul_of_nonneg_left hneg hpos_c.le
      _ = (clarkeDirDeriv f x ((-c) • (-v))).toReal :=
        (toReal_clarkeDirDeriv_smul_of_pos hf hpos_c (-v)).symm
      _ = (clarkeDirDeriv f x (c • v)).toReal := by rw [smul_neg, neg_smul, neg_neg]
  · simp
  · exact (mul_le_mul_of_nonneg_left hpos hc.le).trans_eq
      (toReal_clarkeDirDeriv_smul_of_pos hf hc v).symm

private lemma exists_clarkeSubdiff_of_linearPMap {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (f₀ : E →ₗ.[ℝ] ℝ)
    (hf₀ : ∀ u : f₀.domain, f₀ u ≤ (clarkeDirDeriv f x u).toReal) :
    ∃ ξ ∈ clarkeSubdiff f x, ∀ u : f₀.domain, ξ u = f₀ u := by
  let p : E → ℝ := fun v ↦ (clarkeDirDeriv f x v).toReal
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f₀ p
    (fun c hc v ↦ toReal_clarkeDirDeriv_smul_of_pos hf hc v)
    (fun v w ↦ hf.toReal_clarkeDirDeriv_add_le v w) hf₀
  let ξ : E →L[ℝ] ℝ := g.mkContinuous K fun v ↦ by
    rw [Real.norm_eq_abs, abs_le]
    have hbd : ∀ w : E, g w ≤ K * ‖w‖ := fun w ↦
      (hg_le w).trans ((le_abs_self _).trans (hf.abs_toReal_clarkeDirDeriv_le w))
    have hneg := hbd (-v); rw [map_neg, norm_neg] at hneg; exact ⟨by linarith, hbd v⟩
  refine ⟨ξ, fun v ↦ ?_, fun u ↦ hg_ext u⟩
  rw [← hf.coe_toReal_clarkeDirDeriv v, EReal.coe_le_coe_iff]; exact hg_le v

/-- Attained Hahn–Banach directional support witness: under `IsLocallyLipschitzWithAt K f x`, every
direction `v : E` admits `ξ ∈ clarkeSubdiff f x` with `ξ v = f°(x; v)`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem IsLocallyLipschitzWithAt.exists_mem_clarkeSubdiff_apply_eq {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    ∃ ξ ∈ clarkeSubdiff f x, (ξ v : EReal) = clarkeDirDeriv f x v := by
  let p : E → ℝ := fun w ↦ (clarkeDirDeriv f x w).toReal
  have hp_neg : -p v ≤ p (-v) := by
    have h0 := hf.toReal_clarkeDirDeriv_add_le v (-v)
    rw [add_neg_cancel, clarkeDirDeriv_zero_right, EReal.toReal_zero] at h0
    dsimp only [p]; linarith
  have hwell : ∀ c : ℝ, c • v = 0 → RingHom.id ℝ c • p v = 0 := fun c hcv ↦ by
    have h1 := mul_le_toReal_clarkeDirDeriv_smul hf le_rfl hp_neg c
    have h2 := mul_le_toReal_clarkeDirDeriv_smul hf le_rfl hp_neg (-c)
    rw [hcv, clarkeDirDeriv_zero_right] at h1
    rw [neg_smul, hcv, neg_zero, clarkeDirDeriv_zero_right] at h2
    change c * p v = 0; simp only [EReal.toReal_zero] at h1 h2; linarith
  let f₀ : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton' v (p v) hwell
  have hf₀ : ∀ u : f₀.domain, f₀ u ≤ p u := by
    rintro ⟨u, hu⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [show f₀ ⟨c • v, hu⟩ = c * p v by
      simpa [f₀, smul_eq_mul] using LinearPMap.mkSpanSingleton'_apply v (p v) hwell c hu]
    exact mul_le_toReal_clarkeDirDeriv_smul hf le_rfl hp_neg c
  obtain ⟨ξ, hξ, hext⟩ := exists_clarkeSubdiff_of_linearPMap hf f₀ hf₀
  refine ⟨ξ, hξ, ?_⟩
  rw [(hext ⟨v, Submodule.mem_span_singleton_self v⟩).trans
    (LinearPMap.mkSpanSingleton'_apply_self v (p v) hwell _)]
  exact hf.coe_toReal_clarkeDirDeriv v

/-- Under `IsLocallyLipschitzWithAt K f x`, `clarkeSubdiff f x` is nonempty. -/
theorem IsLocallyLipschitzWithAt.nonempty_clarkeSubdiff {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) : (clarkeSubdiff f x).Nonempty :=
  let ⟨ξ, hξ, _⟩ := hf.exists_mem_clarkeSubdiff_apply_eq 0; ⟨ξ, hξ⟩

/-- Under `IsLocallyLipschitzAt f x`, `clarkeSubdiff f x` is nonempty.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem IsLocallyLipschitzAt.nonempty_clarkeSubdiff {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzAt f x) : (clarkeSubdiff f x).Nonempty :=
  let ⟨_, hK⟩ := hf; hK.nonempty_clarkeSubdiff

/-- Clarke–Hahn–Banach support formula in `EReal` under `IsLocallyLipschitzWithAt K f x`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem IsLocallyLipschitzWithAt.clarkeDirDeriv_eq_iSup {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    clarkeDirDeriv f x v = ⨆ ξ ∈ clarkeSubdiff f x, (ξ v : EReal) := by
  refine le_antisymm ?_ (iSup₂_le fun ξ hξ ↦ hξ v)
  obtain ⟨ξ₀, hξ₀, heq⟩ := hf.exists_mem_clarkeSubdiff_apply_eq v
  exact heq ▸ le_biSup (fun ξ : E →L[ℝ] ℝ ↦ (ξ v : EReal)) hξ₀

/-- Real-valued Clarke–Hahn–Banach `sSup` support formula under `IsLocallyLipschitzWithAt K f x`. -/
theorem IsLocallyLipschitzWithAt.toReal_clarkeDirDeriv_eq_sSup {K : ℝ} {f : E → ℝ} {x : E}
    (hf : IsLocallyLipschitzWithAt K f x) (v : E) :
    (clarkeDirDeriv f x v).toReal = sSup ((fun ξ : E →L[ℝ] ℝ ↦ ξ v) '' clarkeSubdiff f x) := by
  symm; refine IsGreatest.csSup_eq ⟨?_, fun _ ⟨ξ, hξ, h⟩ ↦ h ▸
    EReal.coe_le_coe_iff.1 ((hξ v).trans_eq (hf.coe_toReal_clarkeDirDeriv v).symm)⟩
  obtain ⟨ξ₀, hξ₀, heq⟩ := hf.exists_mem_clarkeSubdiff_apply_eq v
  exact ⟨ξ₀, hξ₀, by rw [← heq, EReal.toReal_coe]⟩

/-- Clarke Fermat rule at a local minimizer: `IsLocalMin f x → 0 ∈ clarkeSubdiff f x`. -/
theorem zero_mem_clarkeSubdiff_of_isLocalMin {f : E → ℝ} {x : E} (hmin : IsLocalMin f x) :
    (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff f x := fun v ↦
  (ereal_le_limsup_of_eventually_le <| by
    filter_upwards [(tendsto_line_nhdsGT x v).eventually hmin,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht_pos
    exact EReal.coe_le_coe_iff.2 (div_nonneg (sub_nonneg.2 ht) ht_pos.le)).trans
    (limsup_slice_le_clarkeDirDeriv f x v)

/-- Symmetric negation rule: `clarkeSubdiff (-f) x = -clarkeSubdiff f x`. -/
theorem clarkeSubdiff_neg (f : E → ℝ) (x : E) : clarkeSubdiff (-f) x = -clarkeSubdiff f x := by
  ext ξ; rw [Set.mem_neg, mem_clarkeSubdiff_iff, mem_clarkeSubdiff_iff]
  refine ⟨fun h v ↦ ?_, fun h v ↦ ?_⟩
  · have hv := h (-v); rwa [clarkeDirDeriv_neg_left, neg_neg, ξ.map_neg] at hv
  · rw [clarkeDirDeriv_neg_left]; simpa [neg_apply, ξ.map_neg] using h (-v)

/-- Clarke Fermat rule at a local maximizer: `IsLocalMax f x → 0 ∈ clarkeSubdiff f x`. -/
theorem zero_mem_clarkeSubdiff_of_isLocalMax {f : E → ℝ} {x : E} (hmax : IsLocalMax f x) :
    (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff f x := by
  have h0 : (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff (-f) x := zero_mem_clarkeSubdiff_of_isLocalMin hmax.neg
  rwa [clarkeSubdiff_neg, Set.mem_neg, neg_zero] at h0

/-- Clarke Fermat rule at any local extremum: `IsLocalExtr f x → 0 ∈ clarkeSubdiff f x`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem zero_mem_clarkeSubdiff_of_isLocalExtr {f : E → ℝ} {x : E} (hextr : IsLocalExtr f x) :
    (0 : E →L[ℝ] ℝ) ∈ clarkeSubdiff f x :=
  hextr.elim zero_mem_clarkeSubdiff_of_isLocalMin zero_mem_clarkeSubdiff_of_isLocalMax

private lemma eq_zero_of_forall_apply_nonpos {η : E →L[ℝ] ℝ} (h : ∀ v : E, η v ≤ 0) : η = 0 := by
  ext v; change η v = 0; have hneg := h (-v); rw [η.map_neg] at hneg; linarith [h v]

/-- The Clarke generalized gradient of the zero function is `{0}`. -/
@[simp] theorem clarkeSubdiff_zero (x : E) : clarkeSubdiff (0 : E → ℝ) x = {0} := by
  ext ξ
  simp only [mem_clarkeSubdiff_iff, clarkeDirDeriv_zero_left, EReal.coe_nonpos, mem_singleton_iff]
  exact ⟨eq_zero_of_forall_apply_nonpos, fun h v ↦ by simp [h]⟩

private lemma clarkeSubdiff_smul_of_pos (f : E → ℝ) (x : E) {c : ℝ} (hc : 0 < c) :
    clarkeSubdiff (c • f) x = c • clarkeSubdiff f x := by
  ext ξ
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne', mem_clarkeSubdiff_iff, mem_clarkeSubdiff_iff]
  refine forall_congr' fun v ↦ ?_
  rw [clarkeDirDeriv_smul_left_of_pos hc x v, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  generalize clarkeDirDeriv f x v = z
  induction z with
  | bot => rw [EReal.mul_bot_of_pos (EReal.coe_pos.2 hc)]; simp only [le_bot_iff, EReal.coe_ne_bot]
  | top => rw [EReal.mul_top_of_pos (EReal.coe_pos.2 hc)]; simp only [le_top]
  | coe r =>
    rw [← EReal.coe_mul, EReal.coe_le_coe_iff, EReal.coe_le_coe_iff]
    exact ⟨fun h ↦ (mul_le_mul_of_nonneg_left h (inv_pos.2 hc).le).trans_eq
        (inv_mul_cancel_left₀ hc.ne' r),
      fun h ↦ (mul_inv_cancel_left₀ hc.ne' (ξ v)).symm.trans_le
        (mul_le_mul_of_nonneg_left h hc.le)⟩

/-- Exact scalar rule for Clarke generalized gradients: if `f` is locally Lipschitz at `x`, then
`∂_C (c • f)(x) = c • ∂_C f(x)` for every `c : ℝ`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem clarkeSubdiff_smul {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzAt f x) (c : ℝ) :
    clarkeSubdiff (c • f) x = c • clarkeSubdiff f x := by
  rcases lt_trichotomy c 0 with hc | rfl | hc
  · have hpos : 0 < -c := neg_pos.2 hc
    rw [show c • f = -((-c) • f) by rw [neg_smul, neg_neg], clarkeSubdiff_neg,
      clarkeSubdiff_smul_of_pos f x hpos]
    ext ξ; rw [Set.mem_neg, Set.mem_smul_set_iff_inv_smul_mem₀ hpos.ne',
      Set.mem_smul_set_iff_inv_smul_mem₀ hc.ne,
      show (-c)⁻¹ • (-ξ) = c⁻¹ • ξ by rw [smul_neg, inv_neg, neg_smul, neg_neg]]
  · rw [zero_smul, clarkeSubdiff_zero, Set.zero_smul_set hf.nonempty_clarkeSubdiff]; rfl
  · exact clarkeSubdiff_smul_of_pos f x hc

/-- A strict real derivative supplies the shared pointwise local Lipschitz predicate. -/
theorem _root_.HasStrictFDerivAt.isLocallyLipschitzAt {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {f : F → ℝ} {f' : F →L[ℝ] ℝ} {x : F}
    (hf : HasStrictFDerivAt f f' x) : IsLocallyLipschitzAt f x := by
  obtain ⟨K, U, hU, hLip⟩ := hf.exists_lipschitzOnWith
  exact ⟨K, isLocallyLipschitzWithAt_coe_iff_exists_lipschitzOnWith.mpr ⟨U, hU, hLip⟩⟩

/-- If `f` has strict Fréchet derivative `f'` at `x`, then `f°(x; v) = f' v` for all `v : E`. -/
theorem _root_.HasStrictFDerivAt.clarkeDirDeriv_eq {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) (v : E) : clarkeDirDeriv f x v = (f' v : EReal) := by
  have hlim_real : Tendsto (fun p : E × ℝ ↦ (f (p.1 + p.2 • v) - f p.1) / p.2)
      (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (f' v)) := Metric.tendsto_nhds.2 fun δ hδ ↦ by
    let ε : ℝ := δ / (2 * (‖v‖ + 1))
    have hε : 0 < ε := div_pos hδ (by positivity)
    have hψ : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1))
        (𝓝 x ×ˢ 𝓝[>] (0 : ℝ)) (𝓝 (x, x)) := by
      have hcont : Continuous (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) :=
        (continuous_fst.add (continuous_snd.smul continuous_const)).prodMk continuous_fst
      have h0 : Tendsto (fun p : E × ℝ ↦ (p.1 + p.2 • v, p.1)) (𝓝 (x, (0 : ℝ))) (𝓝 (x, x)) := by
        simpa using hcont.tendsto (x, (0 : ℝ))
      exact h0.mono_left (by rw [nhds_prod_eq]; exact prod_mono_right _ nhdsWithin_le_nhds)
    filter_upwards [hψ.eventually (hf.isLittleO.bound hε),
      prod_mem_prod univ_mem (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))] with p hbd hp_pos
    have ht_pos : 0 < p.2 := hp_pos.2
    change ‖f (p.1 + p.2 • v) - f p.1 - f' (p.1 + p.2 • v - p.1)‖ ≤
      ε * ‖p.1 + p.2 • v - p.1‖ at hbd
    rw [add_sub_cancel_left, f'.map_smul, smul_eq_mul, Real.norm_eq_abs,
      norm_smul, Real.norm_of_nonneg ht_pos.le] at hbd
    rw [Real.dist_eq, show (f (p.1 + p.2 • v) - f p.1) / p.2 - f' v =
      (f (p.1 + p.2 • v) - f p.1 - p.2 * f' v) / p.2 by field_simp, abs_div, abs_of_pos ht_pos]
    exact ((div_le_div_of_nonneg_right hbd ht_pos.le).trans_eq (by field_simp)).trans_lt
      ((mul_le_mul_of_nonneg_left (by linarith : ‖v‖ ≤ ‖v‖ + 1) hε.le).trans_lt
        (by dsimp [ε]; rw [div_mul_eq_mul_div, mul_div_mul_right _ _ (by positivity)]
            exact half_lt_self hδ))
  exact ((continuous_coe_real_ereal.tendsto (f' v)).comp hlim_real).limsup_eq

/-- If `f` has strict Fréchet derivative `f'` at `x`, then `clarkeSubdiff f x = {f'}`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem _root_.HasStrictFDerivAt.clarkeSubdiff_eq_singleton {f : E → ℝ} {f' : E →L[ℝ] ℝ} {x : E}
    (hf : HasStrictFDerivAt f f' x) : clarkeSubdiff f x = {f'} := by
  ext ξ
  simp only [mem_clarkeSubdiff_iff, hf.clarkeDirDeriv_eq, EReal.coe_le_coe_iff, mem_singleton_iff]
  exact ⟨fun h ↦ sub_eq_zero.1 (eq_zero_of_forall_apply_nonpos fun v ↦ sub_nonpos.2 (h v)),
    fun h v ↦ by simp [h]⟩

/-- A global dual subgradient inequality implies Clarke membership, without convexity,
continuity, or a local Lipschitz hypothesis. -/
theorem mem_clarkeSubdiff_of_subgradient {f : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (h : ∀ y, f x + ξ (y - x) ≤ f y) : ξ ∈ clarkeSubdiff f x := by
  intro v
  apply le_trans ?_ (limsup_slice_le_clarkeDirDeriv f x v)
  apply ereal_le_limsup_of_eventually_le
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [EReal.coe_le_coe_iff, le_div_iff₀ ht]
  have hline := h (x + t • v)
  rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul] at hline
  linarith

/-- **Weak-star compact Clarke generalized gradients.** Local Lipschitz continuity gives a
compact set in the existing weak dual, on arbitrary real seminormed spaces. No completeness,
finite-dimensionality, or supplied subgradient is required. -/
@[main_result, folklore]
theorem IsLocallyLipschitzWithAt.isCompact_weakDual_clarkeSubdiff
    {K : ℝ} {f : E → ℝ} {x : E} (hf : IsLocallyLipschitzWithAt K f x) :
    IsCompact (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x : Set (WeakDual ℝ E)) := by
  have hc : IsClosed (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x : Set (WeakDual ℝ E)) := by
    have heq : (WeakDual.toStrongDual ⁻¹' clarkeSubdiff f x : Set (WeakDual ℝ E)) =
        ⋂ v : E, {ξ : WeakDual ℝ E | (ξ v : EReal) ≤ clarkeDirDeriv f x v} := by
      ext ξ
      simp only [mem_preimage, mem_clarkeSubdiff_iff, WeakDual.toStrongDual_apply,
        mem_iInter, mem_ofPred_eq]
    rw [heq]
    exact isClosed_iInter fun v ↦ isClosed_le
      (continuous_coe_real_ereal.comp (WeakDual.eval_continuous v)) continuous_const
  apply (WeakDual.isCompact_closedBall (0 : StrongDual ℝ E) K).of_isClosed_subset hc
  intro ξ hξ
  exact mem_closedBall_zero_iff.mpr (hf.norm_le_of_mem_clarkeSubdiff hξ)

/-- **Regular subgradients are Clarke subgradients.** Every regular subgradient of a
real-valued function belongs to its Clarke generalized gradient, without a local Lipschitz
assumption. This differs from [paperlib2026d] by using the shared local regular gradient. -/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem frechetSubdiff_coe_subset_clarkeSubdiff (f : E → ℝ) (x : E) :
    frechetSubdiff (fun z ↦ (f z : EReal)) x ⊆ clarkeSubdiff f x := by
  intro ξ hξ v
  have hreg := mem_frechetSubdiff_coe_iff.mp hξ
  have hle : ∀ δ > (0 : ℝ), ((ξ v - δ : ℝ) : EReal) ≤ clarkeDirDeriv f x v := fun δ hδ ↦ by
    let ε : ℝ := δ / (‖v‖ + 1)
    refine (ereal_le_limsup_of_eventually_le ?_).trans (limsup_slice_le_clarkeDirDeriv f x v)
    filter_upwards [(tendsto_line_nhdsGT x v).eventually (hreg ε (div_pos hδ (by positivity))),
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht ht_pos
    have ht0 : 0 < t := ht_pos
    rw [add_sub_cancel_left, ξ.map_smul, smul_eq_mul, norm_smul, Real.norm_of_nonneg ht0.le] at ht
    rw [EReal.coe_le_coe_iff, le_div_iff₀ ht0]
    have hbd : ε * ‖v‖ ≤ δ := by
      dsimp [ε]
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [norm_nonneg v]
    linarith [mul_le_mul_of_nonneg_left hbd ht0.le]
  generalize clarkeDirDeriv f x v = z at hle ⊢
  induction z with
  | bot => exact False.elim (EReal.coe_ne_bot _ (le_bot_iff.mp (hle 1 zero_lt_one)))
  | top => exact le_top
  | coe r =>
    rw [EReal.coe_le_coe_iff]
    exact le_of_forall_pos_le_add fun δ hδ ↦ by linarith [EReal.coe_le_coe_iff.mp (hle δ hδ)]

end Seminormed

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma locallyLipschitz_of_convexOn_of_continuousAt {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) : LocallyLipschitz f := by
  have hlipOn : LocallyLipschitzOn Set.univ f := by
    refine ((hf.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 3 1).mp ?_
    exact ⟨x, mem_univ x, hcont⟩
  exact locallyLipschitzOn_univ.1 hlipOn

/-- A convex function `f : E → ℝ` continuous at `x : E` is locally Lipschitz at `x`. -/
theorem isLocallyLipschitzAt_of_convexOn_of_continuousAt {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) : IsLocallyLipschitzAt f x :=
  locallyLipschitz_iff_forall_isLocallyLipschitzAt.1
    (locallyLipschitz_of_convexOn_of_continuousAt hf hcont) x

/-- **Convex agreement in the continuous dual.** For a convex real function continuous at
the base point, Clarke membership is exactly its global dual subgradient inequality.
This differs from [paperlib2026d] by using the inequality directly and no new subdifferential. -/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem mem_clarkeSubdiff_iff_of_convexOn {f : E → ℝ} {x : E} {ξ : E →L[ℝ] ℝ}
    (hf : ConvexOn ℝ Set.univ f) (hcont : ContinuousAt f x) :
    ξ ∈ clarkeSubdiff f x ↔ ∀ y, f x + ξ (y - x) ≤ f y := by
  refine ⟨?_, mem_clarkeSubdiff_of_subgradient⟩
  have hf_cont : Continuous f := (locallyLipschitz_of_convexOn_of_continuousAt hf hcont).continuous
  intro hξ z
  suffices hsub : ξ (z - x) ≤ f z - f x by linarith
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hdiff_cont : Continuous (fun y : E ↦ f (y + (z - x)) - f y) :=
    (hf_cont.comp (continuous_id.add continuous_const)).sub hf_cont
  have hnhds : ∀ᶠ y in 𝓝 x, f (y + (z - x)) - f y < f z - f x + ε := by
    have hval : f (x + (z - x)) - f x = f z - f x := by rw [add_sub_cancel]
    exact (hdiff_cont.tendsto x).eventually (gt_mem_nhds (by linarith))
  have hdir : clarkeDirDeriv f x (z - x) ≤ ((f z - f x + ε : ℝ) : EReal) := by
    refine ereal_limsup_le_of_eventually_le ?_
    filter_upwards [prod_mem_prod hnhds (Ioo_mem_nhdsGT zero_lt_one)] with p ⟨hy, ht₀, ht₁⟩
    change f (p.1 + (z - x)) - f p.1 < f z - f x + ε at hy
    rw [EReal.coe_le_coe_iff, div_le_iff₀ ht₀]
    have hcomb : p.1 + p.2 • (z - x) = (1 - p.2) • p.1 + p.2 • (p.1 + (z - x)) := by
      rw [sub_smul, one_smul, smul_add]
      abel
    have hcvx := hf.2 (mem_univ p.1) (mem_univ (p.1 + (z - x)))
      (sub_nonneg.2 ht₁.le) ht₀.le (sub_add_cancel 1 p.2)
    rw [← hcomb, smul_eq_mul, smul_eq_mul] at hcvx
    linarith [mul_lt_mul_of_pos_left hy ht₀]
  exact EReal.coe_le_coe_iff.1 ((hξ (z - x)).trans hdir)

private lemma exists_clarkeSubdiff_of_isLocalMin_line {f : E → ℝ} {x y : E} (hxy : x ≠ y)
    {t₀ : ℝ} (hmin : IsLocalMin (fun t : ℝ ↦ f (x + t • (y - x)) - t * (f y - f x)) t₀)
    (hf : IsLocallyLipschitzAt f (x + t₀ • (y - x))) :
    ∃ ξ ∈ clarkeSubdiff f (x + t₀ • (y - x)), f y - f x = ξ (y - x) := by
  set z : E := x + t₀ • (y - x)
  rcases hf with ⟨K, hK⟩
  have hdir : ∀ s : ℝ, s = 1 ∨ s = -1 →
      s * (f y - f x) ≤ (clarkeDirDeriv f z (s • (y - x))).toReal := fun s _ ↦ by
    rw [← EReal.coe_le_coe_iff, hK.coe_toReal_clarkeDirDeriv]
    refine (ereal_le_limsup_of_eventually_le ?_).trans (limsup_slice_le_clarkeDirDeriv f z _)
    filter_upwards [(tendsto_line_nhdsGT t₀ s).eventually hmin,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with h hh hh_pos
    have hh0 : 0 < h := hh_pos
    have hh' : f z - t₀ * (f y - f x) ≤
      f (x + (t₀ + h * s) • (y - x)) - (t₀ + h * s) * (f y - f x) := hh
    rw [show x + (t₀ + h * s) • (y - x) = z + h • (s • (y - x)) by
      dsimp [z]; rw [add_smul, mul_smul, add_assoc]] at hh'
    rw [EReal.coe_le_coe_iff, le_div_iff₀ hh0]; nlinarith
  have hne : y - x ≠ 0 := sub_ne_zero.2 hxy.symm
  let f₀ : E →ₗ.[ℝ] ℝ := LinearPMap.mkSpanSingleton (y - x) (f y - f x) hne
  have hf₀ : ∀ u : f₀.domain, f₀ u ≤ (clarkeDirDeriv f z u).toReal := by
    rintro ⟨u, hu⟩; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hu
    rw [show f₀ ⟨c • (y - x), hu⟩ = c * (f y - f x) by
      simpa [f₀, smul_eq_mul] using LinearPMap.mkSpanSingleton'_apply (y - x) (f y - f x) _ c hu]
    exact mul_le_toReal_clarkeDirDeriv_smul hK (by simpa using hdir 1 (Or.inl rfl))
      (by simpa using hdir (-1) (Or.inr rfl)) c
  obtain ⟨ξ, hξ, hext⟩ := exists_clarkeSubdiff_of_linearPMap hK f₀ hf₀
  exact ⟨ξ, hξ, ((hext ⟨y - x, Submodule.mem_span_singleton_self _⟩).trans
    (LinearPMap.mkSpanSingleton_apply ℝ ℝ hne (f y - f x))).symm⟩

/-- **Lebourg's nonsmooth mean value theorem**: if `x ≠ y` in a real normed space `E` and
`f : E → ℝ` is locally Lipschitz at every point of `segment ℝ x y`, then there exist
`z ∈ openSegment ℝ x y` and `ξ ∈ clarkeSubdiff f z` such that `f y - f x = ξ (y - x)`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem exists_mem_openSegment_clarkeSubdiff_eq {f : E → ℝ} {x y : E} (hxy : x ≠ y)
    (hf : ∀ z ∈ segment ℝ x y, IsLocallyLipschitzAt f z) :
    ∃ z ∈ openSegment ℝ x y, ∃ ξ ∈ clarkeSubdiff f z, f y - f x = ξ (y - x) := by
  let γ : ℝ → E := fun t ↦ x + t • (y - x)
  let ψ : ℝ → ℝ := fun t ↦ f (γ t) - t * (f y - f x)
  have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ segment ℝ x y := fun t ht ↦ by
    rw [segment_eq_image']; exact ⟨t, ht, rfl⟩
  have hψ_cont : ContinuousOn ψ (Icc (0 : ℝ) 1) := by
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    refine ContinuousOn.sub (fun t ht ↦ ?_) (continuous_id.mul continuous_const).continuousOn
    exact ((hf (γ t) (hγ_mem t ht)).continuousAt.comp hγ_cont.continuousAt).continuousWithinAt
  have hψ01 : ψ 0 = ψ 1 := by simp [ψ, γ]
  obtain ⟨t₁, ht₁, hmin₁⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 zero_le_one) hψ_cont
  obtain ⟨t₂, ht₂, hmax₂⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hψ_cont
  have hextr : ∃ t₀ ∈ Ioo (0 : ℝ) 1, IsLocalMin ψ t₀ ∨ IsLocalMax ψ t₀ := by
    by_cases h₁ : t₁ ∈ Ioo (0 : ℝ) 1
    · exact ⟨t₁, h₁, Or.inl (hmin₁.isLocalMin (Icc_mem_nhds h₁.1 h₁.2))⟩
    by_cases h₂ : t₂ ∈ Ioo (0 : ℝ) 1
    · exact ⟨t₂, h₂, Or.inr (hmax₂.isLocalMax (Icc_mem_nhds h₂.1 h₂.2))⟩
    have hval₁ : ψ t₁ = ψ 0 := by
      rcases eq_or_lt_of_le ht₁.1 with rfl | ht₁_pos
      · rfl
      · rw [le_antisymm ht₁.2 (not_lt.1 fun hlt ↦ h₁ ⟨ht₁_pos, hlt⟩), hψ01]
    have hval₂ : ψ t₂ = ψ 0 := by
      rcases eq_or_lt_of_le ht₂.1 with rfl | ht₂_pos
      · rfl
      · rw [le_antisymm ht₂.2 (not_lt.1 fun hlt ↦ h₂ ⟨ht₂_pos, hlt⟩), hψ01]
    refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, Or.inl ?_⟩
    filter_upwards [Icc_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)] with t ht
    exact (hval₂ ▸ hmax₂ ⟨by norm_num, by norm_num⟩).trans (hval₁ ▸ hmin₁ ht)
  obtain ⟨t₀, ht₀, hloc⟩ := hextr
  have hz_open : γ t₀ ∈ openSegment ℝ x y := by rw [openSegment_eq_image']; exact ⟨t₀, ht₀, rfl⟩
  have hz_lip : IsLocallyLipschitzAt f (γ t₀) := hf (γ t₀) (hγ_mem t₀ ⟨ht₀.1.le, ht₀.2.le⟩)
  rcases hloc with hmin | hmax
  · obtain ⟨ξ, hξ, heq⟩ := exists_clarkeSubdiff_of_isLocalMin_line hxy hmin hz_lip
    exact ⟨γ t₀, hz_open, ξ, hξ, heq⟩
  · have hmin_neg : IsLocalMin (fun t : ℝ ↦ (-f) (γ t) - t * ((-f) y - (-f) x)) t₀ := by
      filter_upwards [hmax] with t (ht : ψ t ≤ ψ t₀)
      change -f (γ t₀) - t₀ * (-f y - -f x) ≤ -f (γ t) - t * (-f y - -f x)
      dsimp only [ψ] at ht; linarith
    obtain ⟨ξ', hξ', heq'⟩ := exists_clarkeSubdiff_of_isLocalMin_line hxy hmin_neg hz_lip.neg
    rw [clarkeSubdiff_neg, Set.mem_neg] at hξ'
    refine ⟨γ t₀, hz_open, -ξ', hξ', ?_⟩
    change f y - f x = -(ξ' (y - x)); change -f y - -f x = ξ' (y - x) at heq'; linarith

end Normed

section Witnesses

theorem isLocallyLipschitzWithAt_norm {E : Type*} [SeminormedAddCommGroup E] (x : E) :
    IsLocallyLipschitzWithAt 1 (fun z : E ↦ ‖z‖) x :=
  ⟨zero_le_one, Set.univ, univ_mem, fun y _ z _ ↦ by
    simpa [one_mul] using abs_norm_sub_norm_le y z⟩

/-- At `0`, the Clarke directional derivative of `x ↦ ‖x‖` in direction `v` is `‖v‖`. -/
theorem clarkeDirDeriv_norm_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (v : E) : clarkeDirDeriv (fun x : E ↦ ‖x‖) 0 v = (‖v‖ : EReal) := by
  refine le_antisymm
    (by simpa [one_mul] using (isLocallyLipschitzWithAt_norm (0 : E)).clarkeDirDeriv_le_mul_norm v)
    ((ereal_le_limsup_of_eventually_le ?_).trans
      (limsup_slice_le_clarkeDirDeriv (fun x : E ↦ ‖x‖) 0 v))
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
  rw [zero_add, norm_zero, sub_zero, norm_smul, Real.norm_of_nonneg ht.le,
    mul_div_cancel_left₀ ‖v‖ ht.ne']

/-- At `0`, `clarkeSubdiff (fun x : E ↦ ‖x‖) 0 = {ξ : E →L[ℝ] ℝ | ‖ξ‖ ≤ 1}`.
This differs from [paperlib2026d] through the existing dual API and pinned mathlib.
-/
@[main_result, cite paperlib2026d (relation := adapted)]
theorem clarkeSubdiff_norm_zero {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] :
    clarkeSubdiff (fun x : E ↦ ‖x‖) 0 = {ξ : E →L[ℝ] ℝ | ‖ξ‖ ≤ 1} := by
  ext ξ
  refine ⟨fun hξ ↦ (isLocallyLipschitzWithAt_norm (0 : E)).norm_le_of_mem_clarkeSubdiff hξ,
    fun hξ v ↦ ?_⟩
  rw [clarkeDirDeriv_norm_zero, EReal.coe_le_coe_iff]
  exact ((Real.le_norm_self _).trans (ξ.le_opNorm v)).trans
    ((mul_le_mul_of_nonneg_right hξ (norm_nonneg v)).trans_eq (one_mul ‖v‖))

/-- Metric closed-ball form of `clarkeSubdiff_norm_zero`. -/
theorem clarkeSubdiff_norm_zero_eq_closedBall {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] : clarkeSubdiff (fun x : E ↦ ‖x‖) 0 = Metric.closedBall 0 1 := by
  ext ξ; simp [clarkeSubdiff_norm_zero, Metric.mem_closedBall, dist_zero_right]

/-- On any nontrivial real normed space `E`, `clarkeSubdiff (fun x : E ↦ ‖x‖) 0` is nontrivial. -/
theorem nontrivial_clarkeSubdiff_norm_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Nontrivial E] : (clarkeSubdiff (fun x : E ↦ ‖x‖) 0).Nontrivial := by
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : E)
  obtain ⟨ξ, hnorm, hval⟩ := exists_dual_vector ℝ x₀ (norm_ne_zero_iff.2 hx₀)
  have hval' : ξ x₀ = ‖x₀‖ := by simpa using hval
  refine ⟨ξ, ?_, -ξ, ?_, fun heq ↦ ?_⟩
  · rw [clarkeSubdiff_norm_zero, Set.mem_ofPred_eq]; exact hnorm.le
  · rw [clarkeSubdiff_norm_zero, Set.mem_ofPred_eq, norm_neg]; exact hnorm.le
  · have hpos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
    have hneg : ξ x₀ = -ξ x₀ := by simpa [neg_apply] using DFunLike.congr_fun heq x₀
    linarith


theorem clarkeDirDeriv_neg_abs_zero (v : ℝ) :
    clarkeDirDeriv (fun t : ℝ ↦ -|t|) 0 v = ((|v| : ℝ) : EReal) := by
  change clarkeDirDeriv (-(fun t : ℝ ↦ ‖t‖)) 0 v = _
  rw [clarkeDirDeriv_neg_left, clarkeDirDeriv_norm_zero (-v), norm_neg, Real.norm_eq_abs]

/-- For `t ↦ -|t|` on `ℝ` at `0`, `clarkeSubdiff (fun t ↦ -|t|) 0` equals
`{ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-1) 1}`. -/
theorem clarkeSubdiff_neg_abs_zero :
    clarkeSubdiff (fun t : ℝ ↦ -|t|) 0 = {ξ : ℝ →L[ℝ] ℝ | ξ 1 ∈ Set.Icc (-1) 1} := by
  ext ξ; rw [mem_clarkeSubdiff_iff, Set.mem_ofPred_eq, mem_Icc,
    show (∀ v : ℝ, (ξ v : EReal) ≤ clarkeDirDeriv (fun t : ℝ ↦ -|t|) 0 v) ↔ ∀ v : ℝ, ξ v ≤ |v| from
      forall_congr' fun v ↦ by rw [clarkeDirDeriv_neg_abs_zero, EReal.coe_le_coe_iff]]
  refine ⟨fun h ↦ ?_, fun ⟨hlo, hhi⟩ v ↦ ?_⟩
  · have h1 := h 1; have hm1 := h (-1)
    rw [ξ.map_neg, abs_neg, abs_one] at hm1; rw [abs_one] at h1; exact ⟨by linarith, h1⟩
  · rw [show ξ v = v * ξ 1 by simpa [smul_eq_mul] using ξ.map_smul v (1 : ℝ)]
    rcases le_or_gt 0 v with hv | hv
    · rw [abs_of_nonneg hv]; nlinarith
    · rw [abs_of_neg hv]; nlinarith

/-- The concave cusp has no regular subgradient at zero, despite its nonempty Clarke gradient. -/
theorem frechetSubdiff_neg_abs_zero :
    frechetSubdiff (fun t : ℝ ↦ ((-|t| : ℝ) : EReal)) 0 = ∅ := by
  refine eq_empty_of_forall_notMem fun ξ hξ ↦ ?_
  obtain ⟨δ, hδ, hball⟩ :=
    Metric.eventually_nhds_iff.mp ((mem_frechetSubdiff_coe_iff.mp hξ) (1 / 2) (by norm_num))
  let h : ℝ := δ / 2
  have hh_pos : 0 < h := half_pos hδ
  have h1 := hball (y := h) (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hh_pos]
    exact half_lt_self hδ)
  have h2 := hball (y := -h) (by
    rw [Real.dist_eq, sub_zero, abs_neg, abs_of_pos hh_pos]
    exact half_lt_self hδ)
  have hξ_pos : ξ (h - 0) = h * ξ 1 := by
    rw [sub_zero]
    simpa [smul_eq_mul] using ξ.map_smul h (1 : ℝ)
  have hξ_neg : ξ (-h - 0) = -h * ξ 1 := by
    rw [sub_zero]
    simpa [smul_eq_mul] using ξ.map_smul (-h) (1 : ℝ)
  rw [abs_zero, neg_zero, zero_add, hξ_pos, sub_zero, Real.norm_eq_abs, abs_of_pos hh_pos] at h1
  rw [abs_zero, neg_zero, zero_add, hξ_neg, sub_zero, Real.norm_eq_abs, abs_neg,
    abs_of_pos hh_pos] at h2
  nlinarith

/-- On any nontrivial real normed space `E`, `x ↦ √‖x‖` is not locally Lipschitz at `0`. -/
theorem not_isLocallyLipschitzAt_sqrt_norm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ¬ IsLocallyLipschitzAt (fun x : E ↦ Real.sqrt ‖x‖) 0 := by
  rintro ⟨K, hK0, U, hU, hlip⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1 hU
  obtain ⟨u, hu_ne⟩ := exists_ne (0 : E)
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.2 hu_ne
  let M : ℝ := 2 * (K + 1) ^ 2
  have hM_pos : 0 < M := by positivity
  let t : ℝ := min (r / (2 * ‖u‖)) (1 / (M * ‖u‖))
  have ht_pos : 0 < t := lt_min (div_pos hr (by positivity)) (div_pos zero_lt_one (by positivity))
  let y : E := t • u
  have hy_norm : ‖y‖ = t * ‖u‖ := by rw [norm_smul, Real.norm_of_nonneg ht_pos.le]
  have hy_pos : 0 < ‖y‖ := by rw [hy_norm]; exact mul_pos ht_pos hu_pos
  have hyU : y ∈ U := hball <| by
    rw [Metric.mem_ball, dist_zero_right, hy_norm]
    exact ((mul_le_mul_of_nonneg_right (min_le_left _ _) hu_pos.le).trans_eq
      (by field_simp)).trans_lt (half_lt_self hr)
  have hineq : |Real.sqrt ‖y‖ - Real.sqrt ‖(0 : E)‖| ≤ K * ‖y - 0‖ :=
    hlip y hyU 0 (mem_of_mem_nhds hU)
  rw [norm_zero, Real.sqrt_zero, sub_zero, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)] at hineq
  have hsq : ‖y‖ ≤ (K + 1) ^ 2 * ‖y‖ ^ 2 := by
    have hle : Real.sqrt ‖y‖ ≤ (K + 1) * ‖y‖ := hineq.trans (by nlinarith)
    calc ‖y‖ = Real.sqrt ‖y‖ ^ 2 := (Real.sq_sqrt hy_pos.le).symm
      _ ≤ ((K + 1) * ‖y‖) ^ 2 := sq_le_sq' (by linarith [Real.sqrt_nonneg ‖y‖]) hle
      _ = (K + 1) ^ 2 * ‖y‖ ^ 2 := mul_pow _ _ 2
  have hsmall : ‖y‖ ≤ 1 / M := by
    rw [hy_norm]; exact (mul_le_mul_of_nonneg_right (min_le_right _ _) hu_pos.le).trans_eq
      (by field_simp)
  have h2 : (K + 1) ^ 2 * ‖y‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_left hsmall (sq_nonneg _)).trans_eq (by dsimp [M]; field_simp)
  nlinarith

/-- On any nontrivial real normed space `E`, `x ↦ √‖x‖` is not locally `K`-Lipschitz at `0` for
any constant `K : ℝ`. -/
theorem not_isLocallyLipschitzWithAt_sqrt_norm_zero {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] (K : ℝ) :
    ¬ IsLocallyLipschitzWithAt K (fun x : E ↦ Real.sqrt ‖x‖) 0 :=
  fun hK ↦ not_isLocallyLipschitzAt_sqrt_norm_zero ⟨K, hK⟩

/-- Nontrivial positive witness for `IsLocallyLipschitzWithAt` on any nontrivial real normed
space. -/
theorem exists_nontrivial_isLocallyLipschitzWithAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (K : ℝ) (f : E → ℝ) (x y : E),
      0 < K ∧ f x ≠ f y ∧ IsLocallyLipschitzWithAt K f x ∧ (clarkeSubdiff f x).Nontrivial := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact ⟨1, fun z ↦ ‖z‖, 0, y, zero_lt_one, by simpa using (norm_ne_zero_iff.2 hy).symm,
    isLocallyLipschitzWithAt_norm 0, nontrivial_clarkeSubdiff_norm_zero⟩

/-- Nontrivial negative witness for `IsLocallyLipschitzWithAt` on any nontrivial real normed
space: there exist a continuous function `f : E → ℝ` and `x : E` failing
`IsLocallyLipschitzWithAt K f x` for every `K : ℝ`. -/
theorem exists_nontrivial_not_isLocallyLipschitzWithAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x : E), Continuous f ∧ ∀ K : ℝ, ¬ IsLocallyLipschitzWithAt K f x :=
  ⟨fun z ↦ Real.sqrt ‖z‖, 0, Real.continuous_sqrt.comp continuous_norm,
    not_isLocallyLipschitzWithAt_sqrt_norm_zero⟩

/-- Nontrivial positive witness for `IsLocallyLipschitzAt` on any nontrivial real normed space. -/
theorem exists_nontrivial_isLocallyLipschitzAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x y : E),
      f x ≠ f y ∧ IsLocallyLipschitzAt f x ∧ (clarkeSubdiff f x).Nontrivial := by
  obtain ⟨y, hy⟩ := exists_ne (0 : E)
  exact ⟨fun z ↦ ‖z‖, 0, y, by simpa using (norm_ne_zero_iff.2 hy).symm,
    ⟨1, isLocallyLipschitzWithAt_norm 0⟩, nontrivial_clarkeSubdiff_norm_zero⟩

/-- Nontrivial negative witness for `IsLocallyLipschitzAt` on any nontrivial real normed space. -/
theorem exists_nontrivial_not_isLocallyLipschitzAt (E : Type*) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [Nontrivial E] :
    ∃ (f : E → ℝ) (x : E), Continuous f ∧ ¬ IsLocallyLipschitzAt f x :=
  ⟨fun z ↦ Real.sqrt ‖z‖, 0, Real.continuous_sqrt.comp continuous_norm,
    not_isLocallyLipschitzAt_sqrt_norm_zero⟩

end Witnesses

end OptimizationDynamics.VariationalAnalysis
