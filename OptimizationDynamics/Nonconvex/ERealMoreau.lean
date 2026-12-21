/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.LocallyConvex.Separation
import OptimizationDynamics.Meta.Provenance

/-!
# Extended-real weakly convex functions and Moreau envelopes on Hilbert spaces

Generalizes Moreau envelopes and proximal mappings (`6.12`, `[moreau1965]`, `[davis2019]`,
`[drusvyatskiy2019]`) to **extended-real `ρ`-weakly convex proper lower semicontinuous
functions** `f : H → EReal` on arbitrary complete real Hilbert spaces `H`:

* **Extended-real convexity & weak convexity**: `erealEffDom`, `IsProperEReal`,
  `IsConvexEReal`, `IsWeaklyConvexEReal`, `erealSubdiff`, `erealWeakSubdiff`,
  and calculus rules (addition, nonnegative scaling, arbitrary pointwise suprema, indicators
  of closed convex sets, smooth-Lipschitz-convex composition).
* **Continuous affine minorants** (`exists_affine_minorant_of_proper_lsc_convex`):
  Hahn–Banach separation on the closed convex epigraph plus Riesz representation on `H`.
* **Proximal attainment & uniqueness** (`existsUnique_prox_proper_lsc_convex`,
  `existsUnique_prox_proper_lsc_weaklyConvex`): norm-Cauchy parallelogram-law proof requiring
  no weak compactness or finite-dimensionality.
* **Lipschitz proximal map & `C¹` Lipschitz-gradient Moreau envelope** for `lam * ρ < 1`:
  - `lipschitz_erealProx_weaklyConvex`: `(1 - lam * ρ)⁻¹`-Lipschitz continuity of `prox_{lam f}`
  - `erealMoreauEnv_finite`: finiteness everywhere on `H`
  - `hasGradientAt_erealMoreauEnv_weaklyConvex`:
    `HasGradientAt (erealMoreauEnv lam f) (lam⁻¹ • (x - erealProx lam f x)) x`
  - `lipschitz_gradient_erealMoreauEnv_weaklyConvex`:
    exact constant `max lam⁻¹ (ρ / (1 - lam * ρ))`
  - `contDiff_erealMoreauEnv_weaklyConvex`: `ContDiff ℝ 1 (erealMoreauEnv lam f)`
  - `erealProx_near_stationary`: near-stationarity of `erealProx lam f x` in `erealWeakSubdiff`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section ERealConvexDefs

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Effective domain `{x | f x ≠ ⊤}` of an extended-real function `f : H → EReal`. -/
def erealEffDom (f : H → EReal) : Set H :=
  {x | f x ≠ ⊤}

/-- Properness of an extended-real function: never `⊥` and finite at some point. -/
def IsProperEReal (f : H → EReal) : Prop :=
  (∀ x, f x ≠ ⊥) ∧ ∃ x, f x ≠ ⊤

/-- Epigraph `{(x, t) : H × ℝ | f x ≤ t}` of an extended-real function. -/
def erealEpigraph (f : H → EReal) : Set (H × ℝ) :=
  {p | f p.1 ≤ (p.2 : EReal)}

/-- Convexity of an extended-real function via convexity of its epigraph. -/
def IsConvexEReal (f : H → EReal) : Prop :=
  Convex ℝ (erealEpigraph f)

/-- `f : H → EReal` is `ρ`-weakly convex when `x ↦ f x + (ρ / 2) * ‖x‖²` is convex. -/
def IsWeaklyConvexEReal (ρ : ℝ) (f : H → EReal) : Prop :=
  IsConvexEReal (fun x ↦ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal))

/-- Convex subdifferential of an extended-real function `f : H → EReal` at `x`. -/
def erealSubdiff (f : H → EReal) (x : H) : Set H :=
  {u | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧ ∀ y, f x + (⟪u, y - x⟫_ℝ : EReal) ≤ f y}

/-- `ρ`-weak subdifferential of an extended-real function `f : H → EReal` at `x`. -/
def erealWeakSubdiff (ρ : ℝ) (f : H → EReal) (x : H) : Set H :=
  {u | f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
    ∀ y, f x + ((⟪u, y - x⟫_ℝ - ρ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y}

/-- Indicator function of a set `C ⊆ H`, taking `0` on `C` and `⊤` outside `C`. -/
noncomputable def erealIndicator (C : Set H) (x : H) : EReal :=
  by classical exact if x ∈ C then 0 else ⊤

/-- Extended-real proximal objective `f y + (1 / (2 * lam)) * ‖y - x‖²`. -/
noncomputable def erealProxObj (lam : ℝ) (f : H → EReal) (x y : H) : EReal :=
  f y + ((lam⁻¹ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal)

/-- Extended-real Moreau envelope `M_{lam f}(x) = inf_y { f y + (1 / (2 * lam)) * ‖y - x‖² }`. -/
noncomputable def erealMoreauEnvEReal (lam : ℝ) (f : H → EReal) (x : H) : EReal :=
  ⨅ y : H, erealProxObj lam f x y

/-- Real-valued Moreau envelope `(erealMoreauEnvEReal lam f x).toReal`. -/
noncomputable def erealMoreauEnv (lam : ℝ) (f : H → EReal) (x : H) : ℝ :=
  (erealMoreauEnvEReal lam f x).toReal

/-- Set of proximal minimizers of `f` at center `x` with parameter `lam`. -/
def erealProxPoints (lam : ℝ) (f : H → EReal) (x : H) : Set H :=
  {p | f p ≠ ⊤ ∧ f p ≠ ⊥ ∧ ∀ y, erealProxObj lam f x p ≤ erealProxObj lam f x y}

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- Exact helper: for a proper `f : H → EReal` and `x`, `f x = (f x).toReal` when `f x ≠ ⊤`. -/
theorem ereal_coe_toReal_of_proper {f : H → EReal} (hp : IsProperEReal f) {x : H}
    (hx : f x ≠ ⊤) : ((f x).toReal : EReal) = f x :=
  EReal.coe_toReal hx (hp.1 x)

omit [InnerProductSpace ℝ H] in
/-- Lower semicontinuity of `f : H → EReal` is equivalent to closedness of `erealEpigraph f`. -/
theorem isClosed_erealEpigraph_of_lowerSemicontinuous {f : H → EReal}
    (hlsc : LowerSemicontinuous f) : IsClosed (erealEpigraph f) := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  rintro ⟨x, t⟩ hnot
  have hlt : (t : EReal) < f x := lt_of_not_ge hnot
  obtain ⟨s, hts, hsx⟩ := EReal.exists_between_coe_real hlt
  have hU : ∀ᶠ y in 𝓝 x, (s : EReal) < f y := hlsc x (s : EReal) hsx
  have hV : ∀ᶠ r in 𝓝 t, r < s := Iio_mem_nhds (EReal.coe_lt_coe_iff.mp hts)
  rw [nhds_prod_eq]
  filter_upwards [prod_mem_prod hU hV] with ⟨y, r⟩ ⟨hy, hr⟩
  change ¬ f y ≤ (r : EReal)
  exact not_le_of_gt ((EReal.coe_lt_coe_iff.mpr hr).trans hy)

omit [InnerProductSpace ℝ H] in
/-- Lower semicontinuity of `x ↦ f x + c x` when `f` is lsc and `c : H → ℝ` is continuous. -/
theorem lowerSemicontinuous_add_coe {f : H → EReal} {c : H → ℝ}
    (hf : LowerSemicontinuous f) (hc : Continuous c) :
    LowerSemicontinuous (fun x ↦ f x + (c x : EReal)) := by
  intro x a ha
  rcases eq_or_ne (f x) ⊤ with htop | hntop
  · have hlt : a - (c x : EReal) < ⊤ := by
      cases a using EReal.rec with
      | bot => simp
      | coe r =>
        have : ((r - c x : ℝ) : EReal) < ⊤ := EReal.coe_lt_top _
        simp [← EReal.coe_sub]
      | top => simp [htop] at ha
    obtain ⟨b, hab, hbf⟩ : ∃ b : ℝ, a < (b : EReal) + (c x : EReal) ∧ (b : EReal) < f x := by
      cases a using EReal.rec with
      | bot =>
        refine ⟨0, ?_, by rw [htop]; exact EReal.coe_lt_top 0⟩
        rw [← EReal.coe_add]
        exact EReal.bot_lt_coe _
      | coe r =>
        refine ⟨r - c x + 1, ?_, by rw [htop]; exact EReal.coe_lt_top _⟩
        rw [← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      | top => simp [htop] at ha
    have hε : ∃ δ > 0, (b : EReal) + ((c x - δ : ℝ) : EReal) > a := by
      cases a using EReal.rec with
      | bot =>
        refine ⟨1, one_pos, ?_⟩
        rw [← EReal.coe_add]
        exact EReal.bot_lt_coe _
      | coe r =>
        have hr : r < b + c x := by
          rw [← EReal.coe_add, EReal.coe_lt_coe_iff] at hab
          exact hab
        refine ⟨(b + c x - r) / 2, by linarith, ?_⟩
        rw [gt_iff_lt, ← EReal.coe_add, EReal.coe_lt_coe_iff]
        linarith
      | top => simp [htop] at ha
    obtain ⟨δ, hδ, hgt⟩ := hε
    filter_upwards [hf x b hbf, hc.continuousAt.eventually (Ioi_mem_nhds (sub_lt_self (c x) hδ))]
      with y hyf hyc
    calc a < (b : EReal) + ((c x - δ : ℝ) : EReal) := hgt
      _ < f y + (c y : EReal) :=
        EReal.add_lt_add hyf (EReal.coe_lt_coe_iff.mpr hyc)
  · have hbot_or_coe : f x = ⊥ ∨ ∃ v : ℝ, f x = (v : EReal) := by
      cases hfx : f x using EReal.rec with
      | bot => exact Or.inl rfl
      | coe v => exact Or.inr ⟨v, rfl⟩
      | top => exact absurd hfx hntop
    rcases hbot_or_coe with hbot | ⟨v, hv⟩
    · simp [hbot] at ha
    · cases a using EReal.rec with
      | bot =>
        have hbf : ((v - 1 : ℝ) : EReal) < f x := by rw [hv, EReal.coe_lt_coe_iff]; linarith
        filter_upwards [hf x ((v - 1 : ℝ) : EReal) hbf] with y hy
        calc (⊥ : EReal) < ((v - 1 : ℝ) : EReal) + (c y : EReal) := by
              rw [← EReal.coe_add]; exact EReal.bot_lt_coe _
          _ ≤ f y + (c y : EReal) := add_le_add hy.le le_rfl
      | coe r =>
        change (r : EReal) < f x + (c x : EReal) at ha
        rw [hv, ← EReal.coe_add, EReal.coe_lt_coe_iff] at ha
        set δ : ℝ := (v + c x - r) / 3
        have hδ : 0 < δ := by dsimp [δ]; linarith
        have hf_ev : ∀ᶠ y in 𝓝 x, ((v - δ : ℝ) : EReal) < f y :=
          hf x ((v - δ : ℝ) : EReal) (by
            change ((v - δ : ℝ) : EReal) < f x
            rw [hv, EReal.coe_lt_coe_iff]; linarith)
        have hc_ev : ∀ᶠ y in 𝓝 x, c x - δ < c y :=
          hc.continuousAt.eventually (Ioi_mem_nhds (by linarith))
        filter_upwards [hf_ev, hc_ev] with y hyf hyc
        calc (r : EReal) < ((v - δ + (c x - δ) : ℝ) : EReal) := by
              rw [EReal.coe_lt_coe_iff]; dsimp [δ]; linarith
          _ = ((v - δ : ℝ) : EReal) + ((c x - δ : ℝ) : EReal) := EReal.coe_add _ _
          _ < f y + (c y : EReal) :=
              EReal.add_lt_add hyf (EReal.coe_lt_coe_iff.mpr hyc)
      | top => simp at ha

/-- Jensen inequality for `IsConvexEReal`. -/
theorem IsConvexEReal.le_convex_comb {f : H → EReal} (hf : IsConvexEReal f)
    (hnbot : ∀ x, f x ≠ ⊥) {x y : H} {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    f (a • x + b • y) ≤ (a : EReal) * f x + (b : EReal) * f y := by
  by_cases ha0 : a = 0
  · have hb1 : b = 1 := by linarith
    simp [ha0, hb1]
  by_cases hb0 : b = 0
  · have ha1 : a = 1 := by linarith
    simp [ha1, hb0]
  have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  have hbp : 0 < b := lt_of_le_of_ne hb (Ne.symm hb0)
  by_cases hfx : f x = ⊤
  · rw [hfx, EReal.coe_mul_top_of_pos hap]
    cases hfy : f y using EReal.rec with
    | bot => exact absurd hfy (hnbot y)
    | coe v => rw [← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    | top => rw [EReal.coe_mul_top_of_pos hbp, EReal.top_add_top]; exact le_top
  by_cases hfy : f y = ⊤
  · rw [hfy, EReal.coe_mul_top_of_pos hbp]
    cases hfx' : f x using EReal.rec with
    | bot => exact absurd hfx' (hnbot x)
    | coe v => rw [← EReal.coe_mul, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]; exact le_top
    | top => exact absurd hfx' hfx
  have hmem := hf (show (x, (f x).toReal) ∈ erealEpigraph f by
      change f x ≤ ((f x).toReal : EReal)
      rw [EReal.coe_toReal hfx (hnbot x)])
    (show (y, (f y).toReal) ∈ erealEpigraph f by
      change f y ≤ ((f y).toReal : EReal)
      rw [EReal.coe_toReal hfy (hnbot y)]) ha hb hab
  change f (a • x + b • y) ≤ ((a * (f x).toReal + b * (f y).toReal : ℝ) : EReal) at hmem
  rw [EReal.coe_add, EReal.coe_mul, EReal.coe_mul,
    EReal.coe_toReal hfx (hnbot x), EReal.coe_toReal hfy (hnbot y)] at hmem
  exact hmem

/-- `IsWeaklyConvexEReal ρ f` implies `IsWeaklyConvexEReal ρ' f` for `ρ ≤ ρ'`. -/
theorem IsWeaklyConvexEReal.mono {ρ ρ' : ℝ} {f : H → EReal}
    (hf : IsWeaklyConvexEReal ρ f) (hρ : ρ ≤ ρ') :
    IsWeaklyConvexEReal ρ' f := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  have hq : IsConvexEReal (fun x : H ↦ (((ρ' - ρ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    intro q₁ hq₁ q₂ hq₂ c d hc hd hcd
    change ((((ρ' - ρ) / 2 * ‖c • q₁.1 + d • q₂.1‖ ^ 2 : ℝ) : EReal)) ≤
      ((c * q₁.2 + d * q₂.2 : ℝ) : EReal)
    rw [EReal.coe_le_coe_iff]
    change ((((ρ' - ρ) / 2 * ‖q₁.1‖ ^ 2 : ℝ) : EReal)) ≤ (q₁.2 : EReal) at hq₁
    change ((((ρ' - ρ) / 2 * ‖q₂.1‖ ^ 2 : ℝ) : EReal)) ≤ (q₂.2 : EReal) at hq₂
    rw [EReal.coe_le_coe_iff] at hq₁ hq₂
    have hnorm : ‖c • q₁.1 + d • q₂.1‖ ^ 2 ≤ c * ‖q₁.1‖ ^ 2 + d * ‖q₂.1‖ ^ 2 := by
      have h1 : ‖c • q₁.1 + d • q₂.1‖ ≤ c * ‖q₁.1‖ + d * ‖q₂.1‖ := by
        calc ‖c • q₁.1 + d • q₂.1‖ ≤ ‖c • q₁.1‖ + ‖d • q₂.1‖ := norm_add_le _ _
          _ = c * ‖q₁.1‖ + d * ‖q₂.1‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hc, Real.norm_of_nonneg hd]
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
      have hc_sq : (c * ‖q₁.1‖ + d * ‖q₂.1‖) ^ 2 ≤ c * ‖q₁.1‖ ^ 2 + d * ‖q₂.1‖ ^ 2 := by
        nlinarith [sq_nonneg (‖q₁.1‖ - ‖q₂.1‖), mul_nonneg hc hd]
      linarith
    have hdiff_nn : 0 ≤ (ρ' - ρ) / 2 := by linarith
    nlinarith
  have hsum : ∀ x, f x + ((ρ' / 2 * ‖x‖ ^ 2 : ℝ) : EReal) =
      (f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) +
        ((((ρ' - ρ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    intro x
    rw [add_assoc, ← EReal.coe_add]
    congr 2
    ring
  change f (a • p₁.1 + b • p₂.1) + ((ρ' / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  change f p₁.1 + ((ρ' / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤ (p₁.2 : EReal) at hp₁
  change f p₂.1 + ((ρ' / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤ (p₂.2 : EReal) at hp₂
  rw [hsum] at hp₁ hp₂ ⊢
  set t₁ : ℝ := (ρ' - ρ) / 2 * ‖p₁.1‖ ^ 2
  set t₂ : ℝ := (ρ' - ρ) / 2 * ‖p₂.1‖ ^ 2
  have hp₁' : (p₁.1, p₁.2 - t₁) ∈
      erealEpigraph (fun x ↦ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f p₁.1 + ((ρ / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤ ((p₁.2 - t₁ : ℝ) : EReal)
    cases hfp : f p₁.1 using EReal.rec with
    | bot => simp
    | top =>
      rw [hfp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp₁
      exact absurd (top_le_iff.mp hp₁) (EReal.coe_ne_top _)
    | coe v =>
      rw [hfp, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₁
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have hp₂' : (p₂.1, p₂.2 - t₂) ∈
      erealEpigraph (fun x ↦ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f p₂.1 + ((ρ / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤ ((p₂.2 - t₂ : ℝ) : EReal)
    cases hfp : f p₂.1 using EReal.rec with
    | bot => simp
    | top =>
      rw [hfp, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp₂
      exact absurd (top_le_iff.mp hp₂) (EReal.coe_ne_top _)
    | coe v =>
      rw [hfp, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hp₂
      rw [← EReal.coe_add, EReal.coe_le_coe_iff]; linarith
  have h1 := hf hp₁' hp₂' ha hb hab
  have h2 := hq (show (p₁.1, t₁) ∈
      erealEpigraph (fun x : H ↦ (((ρ' - ρ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
      by change (((ρ' - ρ) / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤ (t₁ : EReal); exact le_rfl)
    (show (p₂.1, t₂) ∈ erealEpigraph (fun x : H ↦ (((ρ' - ρ) / 2 * ‖x‖ ^ 2 : ℝ) : EReal))
      by change (((ρ' - ρ) / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤ (t₂ : EReal); exact le_rfl) ha hb hab
  calc (f (a • p₁.1 + b • p₂.1) + ((ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal)) +
        (((ρ' - ρ) / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal)
      ≤ ((a * (p₁.2 - t₁) + b * (p₂.2 - t₂) : ℝ) : EReal) +
          ((a * t₁ + b * t₂ : ℝ) : EReal) := add_le_add h1 h2
    _ = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring

/-- Sum rule for extended-real weakly convex functions: if `f₁` is `ρ₁`-weakly convex and `f₂`
is `ρ₂`-weakly convex, then `f₁ + f₂` is `(ρ₁ + ρ₂)`-weakly convex. -/
theorem IsWeaklyConvexEReal.add {ρ₁ ρ₂ : ℝ} {f₁ f₂ : H → EReal}
    (h1 : IsWeaklyConvexEReal ρ₁ f₁) (h2 : IsWeaklyConvexEReal ρ₂ f₂)
    (hb1 : ∀ x, f₁ x ≠ ⊥) (hb2 : ∀ x, f₂ x ≠ ⊥) :
    IsWeaklyConvexEReal (ρ₁ + ρ₂) (fun x ↦ f₁ x + f₂ x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change (f₁ p₁.1 + f₂ p₁.1) + (((ρ₁ + ρ₂) / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) ≤ (p₁.2 : EReal) at hp₁
  change (f₁ p₂.1 + f₂ p₂.1) + (((ρ₁ + ρ₂) / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) ≤ (p₂.2 : EReal) at hp₂
  have hf1_ntop : ∀ p : H × ℝ,
      (f₁ p.1 + f₂ p.1) + (((ρ₁ + ρ₂) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal) →
      f₁ p.1 ≠ ⊤ := by
    intro p hp htop
    rw [htop, EReal.top_add_of_ne_bot (hb2 p.1),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.mp hp)
  have hf2_ntop : ∀ p : H × ℝ,
      (f₁ p.1 + f₂ p.1) + (((ρ₁ + ρ₂) / 2 * ‖p.1‖ ^ 2 : ℝ) : EReal) ≤ (p.2 : EReal) →
      f₂ p.1 ≠ ⊤ := by
    intro p hp htop
    rw [htop, EReal.add_top_of_ne_bot (hb1 p.1),
      EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp
    exact EReal.coe_ne_top p.2 (top_le_iff.mp hp)
  set v1 : ℝ := (f₁ p₁.1).toReal + ρ₁ / 2 * ‖p₁.1‖ ^ 2
  set w1 : ℝ := (f₂ p₁.1).toReal + ρ₂ / 2 * ‖p₁.1‖ ^ 2
  set v2 : ℝ := (f₁ p₂.1).toReal + ρ₁ / 2 * ‖p₂.1‖ ^ 2
  set w2 : ℝ := (f₂ p₂.1).toReal + ρ₂ / 2 * ‖p₂.1‖ ^ 2
  have hv1 : (p₁.1, v1) ∈ erealEpigraph (fun x ↦ f₁ x + ((ρ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f₁ p₁.1 + _ ≤ (v1 : EReal)
    rw [← EReal.coe_toReal (hf1_ntop p₁ hp₁) (hb1 p₁.1), ← EReal.coe_add]
  have hw1 : (p₁.1, w1) ∈ erealEpigraph (fun x ↦ f₂ x + ((ρ₂ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f₂ p₁.1 + _ ≤ (w1 : EReal)
    rw [← EReal.coe_toReal (hf2_ntop p₁ hp₁) (hb2 p₁.1), ← EReal.coe_add]
  have hv2 : (p₂.1, v2) ∈ erealEpigraph (fun x ↦ f₁ x + ((ρ₁ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f₁ p₂.1 + _ ≤ (v2 : EReal)
    rw [← EReal.coe_toReal (hf1_ntop p₂ hp₂) (hb1 p₂.1), ← EReal.coe_add]
  have hw2 : (p₂.1, w2) ∈ erealEpigraph (fun x ↦ f₂ x + ((ρ₂ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
    change f₂ p₂.1 + _ ≤ (w2 : EReal)
    rw [← EReal.coe_toReal (hf2_ntop p₂ hp₂) (hb2 p₂.1), ← EReal.coe_add]
  have hsum1 : v1 + w1 ≤ p₁.2 := by
    have heq : (f₁ p₁.1 + f₂ p₁.1) + (((ρ₁ + ρ₂) / 2 * ‖p₁.1‖ ^ 2 : ℝ) : EReal) =
        ((v1 + w1 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (hf1_ntop p₁ hp₁) (hb1 p₁.1),
        ← EReal.coe_toReal (hf2_ntop p₁ hp₁) (hb2 p₁.1), ← EReal.coe_add, ← EReal.coe_add]
      congr 1; dsimp [v1, w1]; ring
    rw [heq, EReal.coe_le_coe_iff] at hp₁; exact hp₁
  have hsum2 : v2 + w2 ≤ p₂.2 := by
    have heq : (f₁ p₂.1 + f₂ p₂.1) + (((ρ₁ + ρ₂) / 2 * ‖p₂.1‖ ^ 2 : ℝ) : EReal) =
        ((v2 + w2 : ℝ) : EReal) := by
      rw [← EReal.coe_toReal (hf1_ntop p₂ hp₂) (hb1 p₂.1),
        ← EReal.coe_toReal (hf2_ntop p₂ hp₂) (hb2 p₂.1), ← EReal.coe_add, ← EReal.coe_add]
      congr 1; dsimp [v2, w2]; ring
    rw [heq, EReal.coe_le_coe_iff] at hp₂; exact hp₂
  have hc1 := h1 hv1 hv2 ha hb hab
  have hc2 := h2 hw1 hw2 ha hb hab
  have hrearr :
      (f₁ (a • p₁.1 + b • p₂.1) + f₂ (a • p₁.1 + b • p₂.1)) +
        (((ρ₁ + ρ₂) / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) =
      (f₁ (a • p₁.1 + b • p₂.1) + ((ρ₁ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal)) +
        (f₂ (a • p₁.1 + b • p₂.1) + ((ρ₂ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal)) := by
    have hsplit : (((ρ₁ + ρ₂) / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) =
        ((ρ₁ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) +
          ((ρ₂ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) := by
      rw [← EReal.coe_add]; congr 1; ring
    rw [hsplit]
    ac_rfl
  change (f₁ (a • p₁.1 + b • p₂.1) + f₂ (a • p₁.1 + b • p₂.1)) +
      (((ρ₁ + ρ₂) / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  rw [hrearr]
  calc _ ≤ ((a * v1 + b * v2 : ℝ) : EReal) + ((a * w1 + b * w2 : ℝ) : EReal) :=
        add_le_add hc1 hc2
    _ = ((a * (v1 + w1) + b * (v2 + w2) : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring
    _ ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
        rw [EReal.coe_le_coe_iff]; nlinarith

/-- Arbitrary pointwise supremum of `ρ`-weakly convex extended-real functions is `ρ`-weakly
convex. -/
theorem isWeaklyConvexEReal_iSup {ι : Type*} {ρ : ℝ} {f : ι → H → EReal}
    (hf : ∀ i, IsWeaklyConvexEReal ρ (f i)) :
    IsWeaklyConvexEReal ρ (fun x ↦ ⨆ i, f i x) := by
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change (⨆ i, f i (a • p₁.1 + b • p₂.1)) + ((ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
    ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  have hle_i (i : ι) :
      f i (a • p₁.1 + b • p₂.1) ≤
        ((a * p₁.2 + b * p₂.2 - ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) := by
    have h1 : (p₁.1, p₁.2) ∈ erealEpigraph (fun x ↦ f i x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
      change f i p₁.1 + _ ≤ (p₁.2 : EReal)
      exact (add_le_add (le_iSup (fun j ↦ f j p₁.1) i) le_rfl).trans hp₁
    have h2 : (p₂.1, p₂.2) ∈ erealEpigraph (fun x ↦ f i x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) := by
      change f i p₂.1 + _ ≤ (p₂.2 : EReal)
      exact (add_le_add (le_iSup (fun j ↦ f j p₂.1) i) le_rfl).trans hp₂
    have hc := hf i h1 h2 ha hb hab
    change f i (a • p₁.1 + b • p₂.1) + ((ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) ≤
      ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) at hc
    cases hfi : f i (a • p₁.1 + b • p₂.1) using EReal.rec with
    | bot => simp
    | top =>
      rw [hfi, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hc
      exact absurd (top_le_iff.mp hc) (EReal.coe_ne_top _)
    | coe v =>
      rw [hfi, ← EReal.coe_add, EReal.coe_le_coe_iff] at hc
      rw [EReal.coe_le_coe_iff]; linarith
  have hsup : ⨆ i, f i (a • p₁.1 + b • p₂.1) ≤
      ((a * p₁.2 + b * p₂.2 - ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) :=
    iSup_le hle_i
  calc (⨆ i, f i (a • p₁.1 + b • p₂.1)) + ((ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal)
      ≤ ((a * p₁.2 + b * p₂.2 - ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) +
          ((ρ / 2 * ‖a • p₁.1 + b • p₂.1‖ ^ 2 : ℝ) : EReal) := add_le_add hsup le_rfl
    _ = ((a * p₁.2 + b * p₂.2 : ℝ) : EReal) := by
        rw [← EReal.coe_add]; congr 1; ring

/-- The indicator function of a convex set is convex (`IsConvexEReal`). -/
theorem isConvexEReal_erealIndicator {C : Set H} (hC : Convex ℝ C) :
    IsConvexEReal (erealIndicator C) := by
  classical
  intro p₁ hp₁ p₂ hp₂ a b ha hb hab
  change erealIndicator C p₁.1 ≤ (p₁.2 : EReal) at hp₁
  change erealIndicator C p₂.1 ≤ (p₂.2 : EReal) at hp₂
  have hx₁ : p₁.1 ∈ C := by
    by_contra h; simp [erealIndicator, h] at hp₁
  have hx₂ : p₂.1 ∈ C := by
    by_contra h; simp [erealIndicator, h] at hp₂
  have ht₁ : 0 ≤ p₁.2 := by simpa [erealIndicator, hx₁] using hp₁
  have ht₂ : 0 ≤ p₂.2 := by simpa [erealIndicator, hx₂] using hp₂
  change erealIndicator C (a • p₁.1 + b • p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
  simp only [erealIndicator, hC hx₁ hx₂ ha hb hab, ite_true]
  exact_mod_cast add_nonneg (mul_nonneg ha ht₁) (mul_nonneg hb ht₂)

omit [InnerProductSpace ℝ H] in
/-- The indicator function of a closed set is lower semicontinuous. -/
theorem lowerSemicontinuous_erealIndicator {C : Set H} (hC : IsClosed C) :
    LowerSemicontinuous (erealIndicator C) := by
  classical
  intro x a ha
  by_cases hx : x ∈ C
  · simp only [erealIndicator, hx, ite_true] at ha
    refine Eventually.of_forall fun y ↦ ?_
    by_cases hy : y ∈ C
    · simpa [erealIndicator, hy] using ha
    · simp only [erealIndicator, hy, ite_false]; exact ha.trans_le le_top
  · have hopen : Cᶜ ∈ 𝓝 x := hC.isOpen_compl.mem_nhds hx
    filter_upwards [hopen] with y hy
    simp only [erealIndicator, show y ∉ C from hy, ite_false]
    simp only [erealIndicator, hx, ite_false, gt_iff_lt] at ha
    exact ha

omit [NormedAddCommGroup H] [InnerProductSpace ℝ H] in
/-- The indicator function of a nonempty set is proper. -/
theorem isProperEReal_erealIndicator {C : Set H} (hC : C.Nonempty) :
    IsProperEReal (erealIndicator C) := by
  classical
  refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx : x ∈ C <;> simp [erealIndicator, hx]
  · obtain ⟨x, hx⟩ := hC
    exact ⟨x, by simp [erealIndicator, hx]⟩

/-- Weak subgradients of `f : H → EReal` correspond bijectively via `u ↦ u + ρ • x` to convex
subgradients of `z ↦ f z + (ρ / 2) * ‖z‖²`. -/
theorem mem_erealWeakSubdiff_iff_mem_erealSubdiff {ρ : ℝ} {f : H → EReal} {x u : H} :
    u ∈ erealWeakSubdiff ρ f x ↔
      u + ρ • x ∈ erealSubdiff (fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) x := by
  change (f x ≠ ⊤ ∧ f x ≠ ⊥ ∧
      ∀ y, f x + ((⟪u, y - x⟫_ℝ - ρ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤ f y) ↔
    (f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊤ ∧
      f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ ∧
      ∀ y, (f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)) + (⟪u + ρ • x, y - x⟫_ℝ : EReal) ≤
        f y + ((ρ / 2 * ‖y‖ ^ 2 : ℝ) : EReal))
  have htop_iff : f x ≠ ⊤ ↔ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊤ := by
    constructor
    · intro h ht
      cases hf : f x using EReal.rec with
      | bot => rw [hf, EReal.bot_add] at ht; exact absurd ht (by simp)
      | coe v =>
        rw [hf, ← EReal.coe_add] at ht
        exact EReal.coe_ne_top _ ht
      | top => exact h hf
    · intro h ht; apply h; rw [ht, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
  have hbot_iff : f x ≠ ⊥ ↔ f x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) ≠ ⊥ := by
    constructor
    · intro h hb
      cases hf : f x using EReal.rec with
      | bot => exact h hf
      | coe v =>
        rw [hf, ← EReal.coe_add] at hb
        exact EReal.coe_ne_bot _ hb
      | top =>
        rw [hf, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hb
        simp at hb
    · intro h hb; apply h; rw [hb, EReal.bot_add]
  refine and_congr htop_iff (and_congr hbot_iff ?_)
  refine forall_congr' fun y ↦ ?_
  have hnorm : ρ / 2 * ‖x‖ ^ 2 + ⟪u + ρ • x, y - x⟫_ℝ =
      (⟪u, y - x⟫_ℝ - ρ / 2 * ‖y - x‖ ^ 2) + ρ / 2 * ‖y‖ ^ 2 := by
    have hsq := norm_add_sq_real x (y - x)
    rw [add_sub_cancel] at hsq
    rw [inner_add_left, real_inner_smul_left, hsq]
    ring
  cases hfy : f y using EReal.rec with
  | bot =>
    cases hfx : f x using EReal.rec with
    | bot => simp
    | coe v =>
      rw [← EReal.coe_add, EReal.bot_add]
      constructor
      · intro h; exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
      · intro h; rw [← EReal.coe_add, ← EReal.coe_add] at h
        exact absurd h (not_le_of_gt (EReal.bot_lt_coe _))
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), EReal.bot_add]
  | top =>
    rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    simp
  | coe w =>
    cases hfx : f x using EReal.rec with
    | bot => simp
    | top =>
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
      constructor
      · intro h; exact absurd (top_le_iff.mp h) (EReal.coe_ne_top _)
      · intro h; rw [← EReal.coe_add] at h
        exact absurd (top_le_iff.mp h) (EReal.coe_ne_top _)
    | coe v =>
      simp only [add_assoc, ← EReal.coe_add, EReal.coe_le_coe_iff]
      constructor <;> intro h <;> linarith

end ERealConvexDefs

section AffineMinorantAndProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Continuous affine minorant theorem** `[bauschke2017]`: every proper lower semicontinuous
convex extended-real function `h : H → EReal` on a real Hilbert space admits a continuous affine
minorant `c + ⟪u, x⟫_ℝ ≤ h x`. -/
@[main_result, cite bauschke2017 "Proposition 9.20, continuous affine minorant"
  (relation := exact)]
theorem exists_affine_minorant_of_proper_lsc_convex {h : H → EReal}
    (hp : IsProperEReal h) (hlsc : LowerSemicontinuous h) (hconv : IsConvexEReal h) :
    ∃ (u : H) (c : ℝ), ∀ x : H, ((c + ⟪u, x⟫_ℝ : ℝ) : EReal) ≤ h x := by
  obtain ⟨x₀, hx₀⟩ := hp.2
  have hval : ((h x₀).toReal : EReal) = h x₀ := EReal.coe_toReal hx₀ (hp.1 x₀)
  have hclosed : IsClosed (erealEpigraph h) := isClosed_erealEpigraph_of_lowerSemicontinuous hlsc
  have hnot_mem : (x₀, (h x₀).toReal - 1) ∉ erealEpigraph h := by
    change ¬ h x₀ ≤ (((h x₀).toReal - 1 : ℝ) : EReal)
    intro hle
    have := (hval ▸ hle : ((h x₀).toReal : EReal) ≤ (((h x₀).toReal - 1 : ℝ) : EReal))
    have hr := EReal.coe_le_coe_iff.mp this
    linarith
  obtain ⟨L, α, hsep_pt, hsep_epi⟩ :=
    geometric_hahn_banach_point_closed hconv hclosed hnot_mem
  let L₁ : StrongDual ℝ H := L.comp (ContinuousLinearMap.inl ℝ H ℝ)
  let s : ℝ := L (0, 1)
  have hL_eq (x : H) (t : ℝ) : L (x, t) = L₁ x + s * t := by
    have hsplit : (x, t) = (x, (0 : ℝ)) + t • ((0 : H), (1 : ℝ)) := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    simp [L₁, s, mul_comm]
  have hs_pos : 0 < s := by
    have hmem₀ : (x₀, (h x₀).toReal) ∈ erealEpigraph h := by
      change h x₀ ≤ ((h x₀).toReal : EReal); rw [hval]
    have h1 := hsep_epi (x₀, (h x₀).toReal) hmem₀
    rw [hL_eq] at hsep_pt h1
    linarith
  let u : H := -(s⁻¹ • (InnerProductSpace.toDual ℝ H).symm L₁)
  let c : ℝ := s⁻¹ * α
  refine ⟨u, c, fun x ↦ ?_⟩
  rcases eq_or_ne (h x) ⊤ with htop | hntop
  · simp [htop]
  have hmem_x : (x, (h x).toReal) ∈ erealEpigraph h := by
    change h x ≤ ((h x).toReal : EReal)
    rw [EReal.coe_toReal hntop (hp.1 x)]
  have hsep_x := hsep_epi (x, (h x).toReal) hmem_x
  rw [hL_eq] at hsep_x
  have hinner : ⟪u, x⟫_ℝ = -(s⁻¹ * L₁ x) := by
    simp [u, real_inner_smul_left, InnerProductSpace.toDual_symm_apply]
  rw [← EReal.coe_toReal hntop (hp.1 x), EReal.coe_le_coe_iff, hinner]
  have hdiv : s⁻¹ * α < s⁻¹ * (L₁ x + s * (h x).toReal) :=
    mul_lt_mul_of_pos_left hsep_x (inv_pos.mpr hs_pos)
  have hsimpl : s⁻¹ * (L₁ x + s * (h x).toReal) = s⁻¹ * L₁ x + (h x).toReal := by
    field_simp [hs_pos.ne']
  dsimp [c]
  linarith

/-- **Proximal attainment and uniqueness for proper lsc convex `EReal` functions** `[moreau1965]`
on any complete real Hilbert space `H`, proved via norm-Cauchy parallelogram estimates without weak
compactness. -/
@[main_result, cite moreau1965 "Existence and uniqueness of proximal points in Hilbert space"
  (relation := exact)]
theorem existsUnique_prox_proper_lsc_convex {h : H → EReal} {γ : ℝ}
    (hp : IsProperEReal h) (hlsc : LowerSemicontinuous h) (hconv : IsConvexEReal h)
    (hγ : 0 < γ) (x : H) :
    ∃! p : H, p ∈ erealProxPoints γ h x := by
  obtain ⟨u, c, hmin⟩ := exists_affine_minorant_of_proper_lsc_convex hp hlsc hconv
  obtain ⟨y₀, hy₀⟩ := hp.2
  have hquad_lb : ∀ y : H,
      ((c + ⟪u, x⟫_ℝ - γ * ‖u‖ ^ 2 + (1 / (4 * γ)) * ‖y - x‖ ^ 2 : ℝ) : EReal) ≤
        erealProxObj γ h x y := by
    intro y
    have h1 := hmin y
    have hcs : -‖u‖ * ‖y - x‖ ≤ ⟪u, y - x⟫_ℝ := by
      linarith [(abs_le.mp (abs_real_inner_le_norm u (y - x))).1]
    have hyoung : 0 ≤ γ * ‖u‖ ^ 2 - ‖u‖ * ‖y - x‖ + (1 / (4 * γ)) * ‖y - x‖ ^ 2 := by
      have hsq : 0 ≤ (2 * γ * ‖u‖ - ‖y - x‖) ^ 2 := sq_nonneg _
      have hmul : 4 * γ * (γ * ‖u‖ ^ 2 - ‖u‖ * ‖y - x‖ + 1 / (4 * γ) * ‖y - x‖ ^ 2) =
          (2 * γ * ‖u‖ - ‖y - x‖) ^ 2 := by
        field_simp [hγ.ne']; ring
      exact nonneg_of_mul_nonneg_right (by linarith) (by positivity : 0 < 4 * γ)
    have hsplit : c + ⟪u, y⟫_ℝ = c + ⟪u, x⟫_ℝ + ⟪u, y - x⟫_ℝ := by
      rw [inner_sub_right]; ring
    dsimp [erealProxObj]
    calc ((c + ⟪u, x⟫_ℝ - γ * ‖u‖ ^ 2 + 1 / (4 * γ) * ‖y - x‖ ^ 2 : ℝ) : EReal)
        ≤ ((c + ⟪u, y⟫_ℝ + γ⁻¹ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) := by
          rw [EReal.coe_le_coe_iff, hsplit]
          have : γ⁻¹ / 2 = 1 / (2 * γ) := by field_simp [hγ.ne']
          rw [this]
          have h2 : 1 / (4 * γ) * ‖y - x‖ ^ 2 + 1 / (4 * γ) * ‖y - x‖ ^ 2 =
              1 / (2 * γ) * ‖y - x‖ ^ 2 := by
            field_simp [hγ.ne']; ring
          linarith
      _ = ((c + ⟪u, y⟫_ℝ : ℝ) : EReal) + ((γ⁻¹ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) :=
          EReal.coe_add _ _
      _ ≤ h y + ((γ⁻¹ / 2 * ‖y - x‖ ^ 2 : ℝ) : EReal) := add_le_add h1 le_rfl
  set m : EReal := erealMoreauEnvEReal γ h x
  have hm_ne_top : m ≠ ⊤ := by
    have hle : m ≤ erealProxObj γ h x y₀ := iInf_le _ y₀
    intro htop
    rw [htop] at hle
    have hy₀_ne_top : erealProxObj γ h x y₀ ≠ ⊤ := by
      dsimp [erealProxObj]
      rw [← EReal.coe_toReal hy₀ (hp.1 y₀), ← EReal.coe_mul, ← EReal.coe_add]
      exact EReal.coe_ne_top _
    exact hy₀_ne_top (top_le_iff.mp hle)
  have hm_ne_bot : m ≠ ⊥ := by
    have hlb : ((c + ⟪u, x⟫_ℝ - γ * ‖u‖ ^ 2 : ℝ) : EReal) ≤ m :=
      le_iInf fun y ↦ (EReal.coe_le_coe_iff.mpr (by
        have : 0 ≤ 1 / (4 * γ) * ‖y - x‖ ^ 2 := by positivity
        linarith)).trans (hquad_lb y)
    intro hbot
    rw [hbot] at hlb
    exact EReal.coe_ne_bot _ (le_bot_iff.mp hlb)
  set mR : ℝ := m.toReal
  have hm_eq : (mR : EReal) = m := EReal.coe_toReal hm_ne_top hm_ne_bot
  -- Minimizing sequence with gap ≤ 1 / (n + 1).
  have hmin_seq (n : ℕ) :
      ∃ y : H, erealProxObj γ h x y ≤ ((mR + 1 / ((n : ℝ) + 1) : ℝ) : EReal) := by
    by_contra hno
    push Not at hno
    have hlb : ((mR + 1 / ((n : ℝ) + 1) : ℝ) : EReal) ≤ m :=
      le_iInf fun y ↦ (hno y).le
    rw [← hm_eq, EReal.coe_le_coe_iff] at hlb
    linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
  choose y hy using hmin_seq
  have hy_nbot (n : ℕ) : h (y n) ≠ ⊥ := hp.1 (y n)
  have hy_ntop (n : ℕ) : h (y n) ≠ ⊤ := by
    intro htop
    have h1 := hy n
    dsimp [erealProxObj] at h1
    rw [htop, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add] at h1
    exact EReal.coe_ne_top _ (top_le_iff.mp h1)
  -- Strong convexity (parallelogram law) inequality for any two points.
  have hpara (a b : H) (ha : h a ≠ ⊤) (hb : h b ≠ ⊤) :
      γ⁻¹ / 2 * (‖a - b‖ ^ 2 / 4) ≤
        ((erealProxObj γ h x a).toReal + (erealProxObj γ h x b).toReal) / 2 - mR := by
    have hjensen := hconv.le_convex_comb hp.1 (x := a) (y := b)
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    rw [← EReal.coe_toReal ha (hp.1 a), ← EReal.coe_toReal hb (hp.1 b),
      ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hjensen
    have hmid_lb : (mR : EReal) ≤ erealProxObj γ h x ((2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b) := by
      rw [hm_eq]; exact iInf_le _ _
    have hmid_ub : erealProxObj γ h x ((2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b) ≤
        (((2⁻¹ : ℝ) * (h a).toReal + (2⁻¹ : ℝ) * (h b).toReal +
          γ⁻¹ / 2 * ‖(2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b - x‖ ^ 2 : ℝ) : EReal) := by
      dsimp [erealProxObj]
      push_cast
      exact add_le_add hjensen le_rfl
    have hineq := hmid_lb.trans hmid_ub
    rw [EReal.coe_le_coe_iff] at hineq
    have hpl : ‖(2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b - x‖ ^ 2 =
        (‖a - x‖ ^ 2 + ‖b - x‖ ^ 2) / 2 - ‖a - b‖ ^ 2 / 4 := by
      have h1 : (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b - x = (2⁻¹ : ℝ) • ((a - x) + (b - x)) := by
        rw [smul_add, smul_sub, smul_sub]
        have hx2 : (2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x = x := by rw [← add_smul]; norm_num
        calc (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b - x
            = (2⁻¹ : ℝ) • a + (2⁻¹ : ℝ) • b - ((2⁻¹ : ℝ) • x + (2⁻¹ : ℝ) • x) := by rw [hx2]
          _ = (2⁻¹ : ℝ) • a - (2⁻¹ : ℝ) • x + ((2⁻¹ : ℝ) • b - (2⁻¹ : ℝ) • x) := by abel
      have hp' := parallelogram_law_with_norm ℝ (a - x) (b - x)
      have hsub : (a - x) - (b - x) = a - b := by abel
      rw [hsub] at hp'
      rw [h1, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2⁻¹), mul_pow]
      nlinarith [hp']
    have hobj_a : (erealProxObj γ h x a).toReal = (h a).toReal + γ⁻¹ / 2 * ‖a - x‖ ^ 2 := by
      dsimp [erealProxObj]
      rw [← EReal.coe_toReal ha (hp.1 a), ← EReal.coe_mul, ← EReal.coe_add]; rfl
    have hobj_b : (erealProxObj γ h x b).toReal = (h b).toReal + γ⁻¹ / 2 * ‖b - x‖ ^ 2 := by
      dsimp [erealProxObj]
      rw [← EReal.coe_toReal hb (hp.1 b), ← EReal.coe_mul, ← EReal.coe_add]; rfl
    rw [hobj_a, hobj_b]
    rw [hpl] at hineq
    linarith
  have hpara' (a b : H) (ha : h a ≠ ⊤) (hb : h b ≠ ⊤) :
      (1 / (8 * γ)) * ‖a - b‖ ^ 2 ≤
        ((erealProxObj γ h x a).toReal + (erealProxObj γ h x b).toReal) / 2 - mR := by
    have h := hpara a b ha hb
    have hc : 1 / (8 * γ) * ‖a - b‖ ^ 2 = γ⁻¹ / 2 * (‖a - b‖ ^ 2 / 4) := by
      field_simp [hγ.ne']; ring
    linarith
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := exists_nat_gt (8 * γ / ε ^ 2)
    refine ⟨N, fun n hn k hk ↦ ?_⟩
    have h1 := hpara' (y n) (y k) (hy_ntop n) (hy_ntop k)
    have hyn : (erealProxObj γ h x (y n)).toReal ≤ mR + 1 / ((n : ℝ) + 1) := by
      have h := hy n
      dsimp [erealProxObj] at h ⊢
      rw [← EReal.coe_toReal (hy_ntop n) (hy_nbot n), ← EReal.coe_mul, ← EReal.coe_add] at h ⊢
      rw [← EReal.coe_add] at h
      exact EReal.coe_le_coe_iff.mp h
    have hyk : (erealProxObj γ h x (y k)).toReal ≤ mR + 1 / ((k : ℝ) + 1) := by
      have h := hy k
      dsimp [erealProxObj] at h ⊢
      rw [← EReal.coe_toReal (hy_ntop k) (hy_nbot k), ← EReal.coe_mul, ← EReal.coe_add] at h ⊢
      rw [← EReal.coe_add] at h
      exact EReal.coe_le_coe_iff.mp h
    have hinv_n : 1 / ((n : ℝ) + 1) < ε ^ 2 / (8 * γ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hN
      nlinarith
    have hinv_k : 1 / ((k : ℝ) + 1) < ε ^ 2 / (8 * γ) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have h2 := (div_lt_iff₀ (by positivity : (0 : ℝ) < ε ^ 2)).mp hN
      nlinarith
    have hsq : ‖y n - y k‖ ^ 2 < ε ^ 2 := by
      have h2 : (1 / (8 * γ)) * ‖y n - y k‖ ^ 2 < ε ^ 2 / (8 * γ) := by linarith
      have h3 := mul_lt_mul_of_pos_left h2 (by positivity : (0 : ℝ) < 8 * γ)
      have h4 : 8 * γ * (1 / (8 * γ) * ‖y n - y k‖ ^ 2) = ‖y n - y k‖ ^ 2 := by field_simp [hγ.ne']
      have h5 : 8 * γ * (ε ^ 2 / (8 * γ)) = ε ^ 2 := by field_simp [hγ.ne']
      linarith
    rw [dist_eq_norm]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  obtain ⟨p, hp_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlsc_obj : LowerSemicontinuous (erealProxObj γ h x) :=
    lowerSemicontinuous_add_coe hlsc
      ((continuous_const.mul ((continuous_id.sub continuous_const).norm.pow 2)))
  have hp_le_m : erealProxObj γ h x p ≤ m := by
    rw [← hm_eq]
    by_contra hlt
    push Not at hlt
    obtain ⟨s, hms, hsp⟩ := EReal.exists_between_coe_real hlt
    have hev : ∀ᶠ n in atTop, (s : EReal) < erealProxObj γ h x (y n) :=
      hp_lim.eventually (hlsc_obj p s hsp)
    have hsm : mR < s := EReal.coe_lt_coe_iff.mp hms
    obtain ⟨n, hn_ev, hn_gap⟩ : ∃ n, (s : EReal) < erealProxObj γ h x (y n) ∧
        1 / ((n : ℝ) + 1) < s - mR := by
      have hgap : ∀ᶠ n : ℕ in atTop, 1 / ((n : ℝ) + 1) < s - mR :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually
          (Iio_mem_nhds (sub_pos.mpr hsm))
      exact (hev.and hgap).exists
    have hle := hn_ev.trans_le (hy n)
    rw [EReal.coe_lt_coe_iff] at hle
    linarith
  have hp_ntop : h p ≠ ⊤ := by
    intro htop
    dsimp [erealProxObj] at hp_le_m
    rw [htop, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hp_le_m
    exact hm_ne_top (top_le_iff.mp hp_le_m)
  have hp_mem : p ∈ erealProxPoints γ h x :=
    ⟨hp_ntop, hp.1 p, fun z ↦ hp_le_m.trans (iInf_le _ z)⟩
  refine ⟨p, hp_mem, fun q hq ↦ ?_⟩
  have h1 := hpara' q p hq.1 hp_ntop
  have hq_eq : (erealProxObj γ h x q).toReal = mR := by
    have : erealProxObj γ h x q = m := le_antisymm (le_iInf hq.2.2) (iInf_le _ q)
    simp [this, mR]
  have hp_eq : (erealProxObj γ h x p).toReal = mR := by
    have : erealProxObj γ h x p = m := le_antisymm (le_iInf hp_mem.2.2) (iInf_le _ p)
    simp [this, mR]
  rw [hq_eq, hp_eq] at h1
  have hnorm0 : ‖q - p‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right (h1.trans_eq (by ring)) (by positivity)
  have hzero : ‖q - p‖ = 0 := by nlinarith [norm_nonneg (q - p)]
  exact sub_eq_zero.mp (norm_eq_zero.mp hzero)

omit [CompleteSpace H] in
/-- Algebraic equivalence between the `ρ`-weakly convex proximal objective at `x` with parameter
`lam` and the convexified proximal objective of `h(z) = f z + (ρ / 2) * ‖z‖²` at
`(1 - lam * ρ)⁻¹ • x` with parameter `lam / (1 - lam * ρ)`. -/
theorem erealProxObj_weaklyConvex_eq {f : H → EReal} {ρ lam : ℝ}
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x y : H) :
    erealProxObj lam f x y =
      erealProxObj (lam / (1 - lam * ρ))
        (fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal))
        ((1 - lam * ρ)⁻¹ • x) y -
        ((ρ / (2 * (1 - lam * ρ)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  have hreal : lam⁻¹ / 2 * ‖y - x‖ ^ 2 =
      ρ / 2 * ‖y‖ ^ 2 +
        (lam / (1 - lam * ρ))⁻¹ / 2 * ‖y - (1 - lam * ρ)⁻¹ • x‖ ^ 2 -
        ρ / (2 * (1 - lam * ρ)) * ‖x‖ ^ 2 := by
    have hnorm1 : ‖y - x‖ ^ 2 = ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ + ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_comm y x]
    have hnorm2 : ‖y - (1 - lam * ρ)⁻¹ • x‖ ^ 2 =
        ‖y‖ ^ 2 - 2 * (1 - lam * ρ)⁻¹ * ⟪x, y⟫_ℝ + (1 - lam * ρ)⁻¹ ^ 2 * ‖x‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm x y, norm_smul,
        Real.norm_eq_abs, mul_pow, sq_abs]
      ring
    rw [hnorm1, hnorm2, inv_div]
    field_simp [hlam.ne', h1m.ne']
    ring
  dsimp [erealProxObj]
  cases hfy : f y using EReal.rec with
  | bot => simp
  | top =>
    simp only [← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
    rw [EReal.top_sub_coe]
  | coe v =>
    simp only [← EReal.coe_mul, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_eq_coe_iff]
    linarith

/-- **Proximal attainment and uniqueness for proper lsc `ρ`-weakly convex `EReal` functions**
`[davis2019]` on any complete real Hilbert space `H` for `0 < lam` and `lam * ρ < 1`. -/
@[main_result, cite davis2019 "Proximal point existence and uniqueness for weakly convex functions"
  (relation := exact)]
theorem existsUnique_prox_proper_lsc_weaklyConvex {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    ∃! p : H, p ∈ erealProxPoints lam f x := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  let h : H → EReal := fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  have hhp : IsProperEReal h := by
    refine ⟨fun z ↦ ?_, ?_⟩
    · cases hfz : f z using EReal.rec with
      | bot => exact absurd hfz (hp.1 z)
      | coe v => dsimp [h]; rw [hfz, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _
      | top =>
        dsimp [h]; rw [hfz, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
        simp
    · obtain ⟨z, hz⟩ := hp.2
      refine ⟨z, ?_⟩
      cases hfz : f z using EReal.rec with
      | bot => exact absurd hfz (hp.1 z)
      | coe v => dsimp [h]; rw [hfz, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
      | top => exact absurd hfz hz
  have hhlsc : LowerSemicontinuous h :=
    lowerSemicontinuous_add_coe hlsc (continuous_const.mul (continuous_norm.pow 2))
  have hiff (p : H) :
      p ∈ erealProxPoints lam f x ↔
        p ∈ erealProxPoints (lam / (1 - lam * ρ)) h ((1 - lam * ρ)⁻¹ • x) := by
    constructor
    · rintro ⟨hnt, hnb, hmin⟩
      refine ⟨by cases hfp : f p using EReal.rec with
          | bot => exact absurd hfp hnb
          | coe v => dsimp [h]; rw [hfp, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
          | top => exact absurd hfp hnt,
        hhp.1 p, fun y ↦ ?_⟩
      have hm := hmin y
      rw [erealProxObj_weaklyConvex_eq hlam hlam_ρ x p,
        erealProxObj_weaklyConvex_eq hlam hlam_ρ x y] at hm
      set c : ℝ := ρ / (2 * (1 - lam * ρ)) * ‖x‖ ^ 2
      have hsub_iff : ∀ u v : EReal, u - (c : EReal) ≤ v - (c : EReal) → u ≤ v := by
        intro u v huv
        cases u using EReal.rec <;> cases v using EReal.rec <;>
          simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add,
            EReal.coe_le_coe_iff, bot_le, le_top, top_le_iff, le_bot_iff,
            EReal.coe_ne_bot, EReal.coe_ne_top] at huv ⊢ <;>
          try linarith
        all_goals simp at huv
      exact hsub_iff _ _ hm
    · rintro ⟨hnt, hnb, hmin⟩
      refine ⟨fun ht ↦ by
        apply hnt; dsimp [h]
        rw [ht, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)],
        hp.1 p, fun y ↦ ?_⟩
      rw [erealProxObj_weaklyConvex_eq hlam hlam_ρ x p,
        erealProxObj_weaklyConvex_eq hlam hlam_ρ x y]
      set c : ℝ := ρ / (2 * (1 - lam * ρ)) * ‖x‖ ^ 2
      have hsub_le : ∀ u v : EReal, u ≤ v → u - (c : EReal) ≤ v - (c : EReal) := by
        intro u v huv
        cases u using EReal.rec <;> cases v using EReal.rec <;>
          simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add,
            EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add,
            EReal.coe_le_coe_iff, bot_le, le_top, top_le_iff, le_bot_iff,
            EReal.coe_ne_bot, EReal.coe_ne_top] at huv ⊢ <;>
          try linarith
        all_goals simp at huv
      exact hsub_le _ _ (hmin y)
  simpa only [hiff] using
    existsUnique_prox_proper_lsc_convex hhp hhlsc hf (div_pos hlam h1m) ((1 - lam * ρ)⁻¹ • x)

/-- Chosen unique proximal point `prox_{lam f}(x)` for `0 < lam`, `lam * ρ < 1`. -/
noncomputable def erealProx (lam : ℝ) (f : H → EReal) (x : H) : H :=
  by classical exact if h : ∃ p : H, p ∈ erealProxPoints lam f x then h.choose else x

/-- Membership of `erealProx lam f x` in `erealProxPoints lam f x`. -/
theorem erealProx_mem {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    erealProx lam f x ∈ erealProxPoints lam f x := by
  classical
  have hex := (existsUnique_prox_proper_lsc_weaklyConvex hp hlsc hf hlam hlam_ρ x).exists
  simpa [erealProx, hex] using hex.choose_spec

/-- First-order optimality condition for the proximal point:
`lam⁻¹ • (x - erealProx lam f x) ∈ erealWeakSubdiff ρ f (erealProx lam f x)`. -/
theorem erealProx_mem_weakSubdiff {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    lam⁻¹ • (x - erealProx lam f x) ∈ erealWeakSubdiff ρ f (erealProx lam f x) := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  set γ : ℝ := lam / (1 - lam * ρ)
  have hγ : 0 < γ := div_pos hlam h1m
  set h : H → EReal := fun z ↦ f z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)
  set p : H := erealProx lam f x
  have hp_mem : p ∈ erealProxPoints lam f x := erealProx_mem hp hlsc hf hlam hlam_ρ x
  have hshift : lam⁻¹ • (x - p) + ρ • p = γ⁻¹ • ((1 - lam * ρ)⁻¹ • x - p) := by
    dsimp [γ]
    rw [inv_div, smul_sub, smul_sub, smul_smul]
    have hc1 : (1 - lam * ρ) / lam * (1 - lam * ρ)⁻¹ = lam⁻¹ := by
      field_simp [h1m.ne', hlam.ne']
    have hsm : ((1 - lam * ρ) / lam) • p = (lam⁻¹ - ρ) • p := by
      congr 1; field_simp [hlam.ne']
    rw [hc1, hsm, sub_smul]
    abel
  rw [mem_erealWeakSubdiff_iff_mem_erealSubdiff, hshift]
  have hp_h_ntop : h p ≠ ⊤ := by
    cases hfp : f p using EReal.rec with
    | bot => exact absurd hfp hp_mem.2.1
    | coe v => dsimp [h]; rw [hfp, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_top _
    | top => exact absurd hfp hp_mem.1
  have hp_h_nbot : h p ≠ ⊥ := by
    cases hfp : f p using EReal.rec with
    | bot => exact absurd hfp hp_mem.2.1
    | coe v => dsimp [h]; rw [hfp, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    | top => exact absurd hfp hp_mem.1
  refine ⟨hp_h_ntop, hp_h_nbot, fun y ↦ ?_⟩
  rcases eq_or_ne (h y) ⊤ with htop | hy_ntop
  · change _ ≤ h y; rw [htop]; exact le_top
  have hy_nbot : h y ≠ ⊥ := by
    cases hfy : f y using EReal.rec with
    | bot => exact absurd hfy (hp.1 y)
    | coe v => dsimp [h]; rw [hfy, ← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _
    | top =>
      dsimp [h] at hy_ntop
      rw [hfy, ← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)] at hy_ntop
      exact absurd rfl hy_ntop
  set z : H := (1 - lam * ρ)⁻¹ • x
  have hmin_h (w : H) : erealProxObj γ h z p ≤ erealProxObj γ h z w := by
    have hm := hp_mem.2.2 w
    rw [erealProxObj_weaklyConvex_eq hlam hlam_ρ x p,
      erealProxObj_weaklyConvex_eq hlam hlam_ρ x w] at hm
    set c : ℝ := ρ / (2 * (1 - lam * ρ)) * ‖x‖ ^ 2
    have hsub_iff : ∀ u v : EReal, u - (c : EReal) ≤ v - (c : EReal) → u ≤ v := by
      intro u v huv
      cases u using EReal.rec <;> cases v using EReal.rec <;>
        simp only [sub_eq_add_neg, ← EReal.coe_neg, EReal.bot_add,
          EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), ← EReal.coe_add,
          EReal.coe_le_coe_iff, bot_le, le_top, top_le_iff, le_bot_iff,
          EReal.coe_ne_bot, EReal.coe_ne_top] at huv ⊢ <;>
        try linarith
      all_goals simp at huv
    exact hsub_iff _ _ hm
  have hlim : Tendsto (fun n : ℕ ↦
      (h y).toReal - (h p).toReal + γ⁻¹ * ⟪p - z, y - p⟫_ℝ +
        (γ⁻¹ * ‖y - p‖ ^ 2 / 2) * (1 / ((n : ℝ) + 1))) atTop
      (𝓝 ((h y).toReal - (h p).toReal + γ⁻¹ * ⟪p - z, y - p⟫_ℝ)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
        (γ⁻¹ * ‖y - p‖ ^ 2 / 2)).const_add ((h y).toReal - (h p).toReal + γ⁻¹ * ⟪p - z, y - p⟫_ℝ)
  have hineq : 0 ≤ (h y).toReal - (h p).toReal + γ⁻¹ * ⟪p - z, y - p⟫_ℝ := by
    refine ge_of_tendsto' hlim fun n ↦ ?_
    set a : ℝ := 1 / ((n : ℝ) + 1)
    have ha0 : 0 < a := by positivity
    have ha1 : a ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
    set w : H := (1 - a) • p + a • y
    have hconv_h' : h w ≤ (((1 - a) * (h p).toReal + a * (h y).toReal : ℝ) : EReal) := by
      have hh := hf.le_convex_comb (fun z ↦ by
          cases hfz : f z using EReal.rec with
          | bot => exact absurd hfz (hp.1 z)
          | coe v => dsimp [h]; rw [← EReal.coe_mul, ← EReal.coe_add]; exact EReal.coe_ne_bot _
          | top =>
            dsimp [h]; rw [← EReal.coe_mul, EReal.top_add_of_ne_bot (EReal.coe_ne_bot _)]
            simp)
        (x := p) (y := y) (sub_nonneg.mpr ha1) ha0.le (sub_add_cancel 1 a)
      change h w ≤ ((1 - a : ℝ) : EReal) * h p + (a : EReal) * h y at hh
      rw [← EReal.coe_toReal hp_h_ntop hp_h_nbot, ← EReal.coe_toReal hy_ntop hy_nbot,
        ← EReal.coe_mul, ← EReal.coe_mul, ← EReal.coe_add] at hh
      exact hh
    have hm := (hmin_h w).trans (add_le_add hconv_h' le_rfl)
    dsimp [erealProxObj] at hm
    rw [← EReal.coe_toReal hp_h_ntop hp_h_nbot] at hm
    simp only [EReal.toReal_coe] at hm
    have hm_r : (h p).toReal + γ⁻¹ / 2 * ‖p - z‖ ^ 2 ≤
        (1 - a) * (h p).toReal + a * (h y).toReal + γ⁻¹ / 2 * ‖w - z‖ ^ 2 := by
      exact_mod_cast hm
    have hq : ‖w - z‖ ^ 2 = ‖p - z‖ ^ 2 + 2 * a * ⟪p - z, y - p⟫_ℝ + a ^ 2 * ‖y - p‖ ^ 2 := by
      have hw : w - z = (p - z) + a • (y - p) := by dsimp [w]; module
      rw [hw, norm_add_sq_real, norm_smul, Real.norm_of_nonneg ha0.le, real_inner_smul_right]
      ring
    rw [hq] at hm_r
    exact nonneg_of_mul_nonneg_right (by nlinarith only [hm_r]) ha0
  change h p + (⟪γ⁻¹ • (z - p), y - p⟫_ℝ : EReal) ≤ h y
  rw [← EReal.coe_toReal hp_h_ntop hp_h_nbot, ← EReal.coe_toReal hy_ntop hy_nbot,
    ← EReal.coe_add, EReal.coe_le_coe_iff]
  have hinner : ⟪γ⁻¹ • (z - p), y - p⟫_ℝ = -γ⁻¹ * ⟪p - z, y - p⟫_ℝ := by
    rw [real_inner_smul_left, ← neg_sub p z, inner_neg_left, neg_mul, mul_neg]
  rw [hinner]
  linarith

/-- **Co-coercivity / monotonicity inequality for the weakly convex proximal map** `[davis2019]`:
`(1 - lam * ρ) * ‖p x - p y‖² ≤ ⟪x - y, p x - p y⟫_ℝ`, hence `p` is `(1 - lam * ρ)⁻¹`-Lipschitz.
This statement differs from `[davis2019]` by stating the sharp Hilbert-space monotonicity
inequality directly for extended-real proper lower semicontinuous functions. -/
@[main_result, cite davis2019 "Lipschitz continuity of weakly convex proximal map"
  (relation := adapted)]
theorem inner_erealProx_weaklyConvex_ge {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x y : H) :
    (1 - lam * ρ) * ‖erealProx lam f x - erealProx lam f y‖ ^ 2 ≤
      ⟪x - y, erealProx lam f x - erealProx lam f y⟫_ℝ := by
  set px := erealProx lam f x
  set py := erealProx lam f y
  have hx := erealProx_mem_weakSubdiff hp hlsc hf hlam hlam_ρ x
  have hy := erealProx_mem_weakSubdiff hp hlsc hf hlam hlam_ρ y
  have h1 := hx.2.2 py
  have h2 := hy.2.2 px
  rw [← EReal.coe_toReal hx.1 hx.2.1, ← EReal.coe_toReal hy.1 hy.2.1,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [show px - py = -(py - px) by abel, inner_neg_right, norm_neg] at h2
  have hsum : ⟪lam⁻¹ • (x - px) - lam⁻¹ • (y - py), px - py⟫_ℝ ≥ -ρ * ‖px - py‖ ^ 2 := by
    rw [inner_sub_left]
    have h1' : (f px).toReal + ⟪lam⁻¹ • (x - px), py - px⟫_ℝ -
        ρ / 2 * ‖py - px‖ ^ 2 ≤ (f py).toReal := by
      have := h1; dsimp [px, py] at this ⊢; linarith
    have h2' : (f py).toReal + -⟪lam⁻¹ • (y - py), py - px⟫_ℝ -
        ρ / 2 * ‖py - px‖ ^ 2 ≤ (f px).toReal := by
      have := h2; dsimp [px, py] at this ⊢; linarith
    have hflip : ⟪lam⁻¹ • (x - px), py - px⟫_ℝ = -⟪lam⁻¹ • (x - px), px - py⟫_ℝ := by
      rw [← neg_sub px py, inner_neg_right]
    have hflip2 : ⟪lam⁻¹ • (y - py), py - px⟫_ℝ = -⟪lam⁻¹ • (y - py), px - py⟫_ℝ := by
      rw [← neg_sub px py, inner_neg_right]
    rw [hflip, norm_sub_rev py px] at h1'
    rw [hflip2, norm_sub_rev py px] at h2'
    linarith
  have hlhs : ⟪lam⁻¹ • (x - px) - lam⁻¹ • (y - py), px - py⟫_ℝ =
      lam⁻¹ * (⟪x - y, px - py⟫_ℝ - ‖px - py‖ ^ 2) := by
    rw [← smul_sub, real_inner_smul_left, show (x - px) - (y - py) = (x - y) - (px - py) by abel,
      inner_sub_left, real_inner_self_eq_norm_sq]
  rw [hlhs] at hsum
  have hmul := mul_le_mul_of_nonneg_left hsum hlam.le
  have hsimp1 : lam * (lam⁻¹ * (⟪x - y, px - py⟫_ℝ - ‖px - py‖ ^ 2)) =
      ⟪x - y, px - py⟫_ℝ - ‖px - py‖ ^ 2 := by field_simp [hlam.ne']
  linarith

/-- `(1 - lam * ρ)⁻¹`-Lipschitz continuity of `erealProx lam f` on `H`. -/
theorem lipschitz_erealProx_weaklyConvex {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x y : H) :
    ‖erealProx lam f x - erealProx lam f y‖ ≤ (1 - lam * ρ)⁻¹ * ‖x - y‖ := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  have hmono := inner_erealProx_weaklyConvex_ge hp hlsc hf hlam hlam_ρ x y
  have hcs := real_inner_le_norm (x - y) (erealProx lam f x - erealProx lam f y)
  by_cases h0 : ‖erealProx lam f x - erealProx lam f y‖ = 0
  · rw [h0]; positivity
  · have hpos : 0 < ‖erealProx lam f x - erealProx lam f y‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hmul : (1 - lam * ρ) * ‖erealProx lam f x - erealProx lam f y‖ ≤ ‖x - y‖ :=
      le_of_mul_le_mul_right (by nlinarith) hpos
    exact (le_inv_mul_iff₀ h1m).mpr hmul

/-- Finiteness and attainment identity for `erealMoreauEnv lam f x`. -/
theorem erealMoreauEnv_eq_at_prox {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    erealMoreauEnvEReal lam f x = erealProxObj lam f x (erealProx lam f x) ∧
      erealMoreauEnv lam f x =
        (f (erealProx lam f x)).toReal + lam⁻¹ / 2 * ‖erealProx lam f x - x‖ ^ 2 := by
  have hmem := erealProx_mem hp hlsc hf hlam hlam_ρ x
  have heq : erealMoreauEnvEReal lam f x = erealProxObj lam f x (erealProx lam f x) :=
    le_antisymm (iInf_le _ _) (le_iInf hmem.2.2)
  refine ⟨heq, ?_⟩
  rw [erealMoreauEnv, heq]
  dsimp [erealProxObj]
  rw [← EReal.coe_toReal hmem.1 hmem.2.1, ← EReal.coe_mul, ← EReal.coe_add]
  rfl

/-- **`C¹` differentiability and exact gradient formula for the extended-real weakly convex
Moreau envelope** `[davis2019]` on arbitrary complete real Hilbert spaces `H`:
`HasGradientAt (erealMoreauEnv lam f) (lam⁻¹ • (x - erealProx lam f x)) x`. -/
@[main_result, cite davis2019 "Lemma 2.2, C¹ Moreau envelope for proper lsc weakly convex EReal"
  (relation := exact)]
theorem hasGradientAt_erealMoreauEnv_weaklyConvex {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    HasGradientAt (erealMoreauEnv lam f) (lam⁻¹ • (x - erealProx lam f x)) x := by
  set px := erealProx lam f x
  set g := lam⁻¹ • (x - px)
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  have hpx_mem := erealProx_mem hp hlsc hf hlam hlam_ρ x
  have hpx_sub := erealProx_mem_weakSubdiff hp hlsc hf hlam hlam_ρ x
  have hM_x := (erealMoreauEnv_eq_at_prox hp hlsc hf hlam hlam_ρ x).2
  -- Quadratic upper bound: M(y) - M(x) - ⟪g, y - x⟫ ≤ lam⁻¹ / 2 * ‖y - x‖².
  have hupper (y : H) :
      erealMoreauEnv lam f y - erealMoreauEnv lam f x - ⟪g, y - x⟫_ℝ ≤
        lam⁻¹ / 2 * ‖y - x‖ ^ 2 := by
    have hMy_le : erealMoreauEnv lam f y ≤
        (f px).toReal + lam⁻¹ / 2 * ‖px - y‖ ^ 2 := by
      have h1 := (erealMoreauEnv_eq_at_prox hp hlsc hf hlam hlam_ρ y).1
      have h2 := (erealProx_mem hp hlsc hf hlam hlam_ρ y).2.2 px
      have h3 : erealMoreauEnvEReal lam f y ≤
          (((f px).toReal + lam⁻¹ / 2 * ‖px - y‖ ^ 2 : ℝ) : EReal) := by
        rw [h1]
        refine h2.trans_eq ?_
        dsimp [erealProxObj]
        rw [← EReal.coe_toReal hpx_mem.1 hpx_mem.2.1]
        simp only [EReal.toReal_coe]
      have hnbot : erealMoreauEnvEReal lam f y ≠ ⊥ := by
        rw [h1]
        dsimp [erealProxObj]
        have hpy := erealProx_mem hp hlsc hf hlam hlam_ρ y
        rw [← EReal.coe_toReal hpy.1 hpy.2.1, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_bot _
      have hntop : erealMoreauEnvEReal lam f y ≠ ⊤ := by
        rw [h1]
        dsimp [erealProxObj]
        have hpy := erealProx_mem hp hlsc hf hlam hlam_ρ y
        rw [← EReal.coe_toReal hpy.1 hpy.2.1, ← EReal.coe_mul, ← EReal.coe_add]
        exact EReal.coe_ne_top _
      rw [erealMoreauEnv, ← EReal.coe_le_coe_iff, EReal.coe_toReal hntop hnbot]
      exact h3
    have hnorm : ‖px - y‖ ^ 2 = ‖px - x‖ ^ 2 - 2 * ⟪px - x, y - x⟫_ℝ + ‖y - x‖ ^ 2 := by
      rw [show px - y = (px - x) - (y - x) by abel, norm_sub_sq_real]
    have hg_eq : ⟪g, y - x⟫_ℝ = -lam⁻¹ * ⟪px - x, y - x⟫_ℝ := by
      dsimp [g]; rw [real_inner_smul_left, ← neg_sub px x, inner_neg_left]; ring
    rw [hM_x, hg_eq]
    rw [hnorm] at hMy_le
    linarith
  -- Quadratic lower bound using weak subgradient + Lipschitzness of prox:
  have hlower (y : H) :
      -(max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2) * ‖y - x‖ ^ 2 ≤
        erealMoreauEnv lam f y - erealMoreauEnv lam f x - ⟪g, y - x⟫_ℝ := by
    set py := erealProx lam f y
    have hpy_mem := erealProx_mem hp hlsc hf hlam hlam_ρ y
    have hM_y := (erealMoreauEnv_eq_at_prox hp hlsc hf hlam hlam_ρ y).2
    have hsg := hpx_sub.2.2 py
    rw [← EReal.coe_toReal hpx_mem.1 hpx_mem.2.1, ← EReal.coe_toReal hpy_mem.1 hpy_mem.2.1,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hsg
    have hg_eq : ⟪g, y - x⟫_ℝ = -lam⁻¹ * ⟪px - x, y - x⟫_ℝ := by
      dsimp [g]; rw [real_inner_smul_left, ← neg_sub px x, inner_neg_left]; ring
    have hg_py : ⟪g, py - px⟫_ℝ = -lam⁻¹ * ⟪px - x, py - px⟫_ℝ := by
      dsimp [g]; rw [real_inner_smul_left, ← neg_sub px x, inner_neg_left]; ring
    have hnorm : ‖py - y‖ ^ 2 =
        ‖px - x‖ ^ 2 + 2 * ⟪px - x, (py - px) - (y - x)⟫_ℝ + ‖(py - px) - (y - x)‖ ^ 2 := by
      rw [show py - y = (px - x) + ((py - px) - (y - x)) by abel, norm_add_sq_real]
    rw [inner_sub_right] at hnorm
    have hgap :
        -(ρ / 2) * ‖py - px‖ ^ 2 ≤
          erealMoreauEnv lam f y - erealMoreauEnv lam f x - ⟪g, y - x⟫_ℝ := by
      rw [hM_y, hM_x, hg_eq]
      rw [hg_py] at hsg
      have hsq_pos : 0 ≤ lam⁻¹ / 2 * ‖(py - px) - (y - x)‖ ^ 2 := by positivity
      rw [hnorm]
      linarith
    have hlip := lipschitz_erealProx_weaklyConvex hp hlsc hf hlam hlam_ρ y x
    have hlip_sq : ‖py - px‖ ^ 2 ≤ (1 - lam * ρ)⁻¹ ^ 2 * ‖y - x‖ ^ 2 := by
      have := pow_le_pow_left₀ (norm_nonneg _) hlip 2
      rwa [mul_pow] at this
    calc -(max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2) * ‖y - x‖ ^ 2
        = -max 0 (ρ / 2) * ((1 - lam * ρ)⁻¹ ^ 2 * ‖y - x‖ ^ 2) := by ring
      _ ≤ -max 0 (ρ / 2) * ‖py - px‖ ^ 2 := by
          have : 0 ≤ max 0 (ρ / 2) := le_max_left _ _
          nlinarith
      _ ≤ -(ρ / 2) * ‖py - px‖ ^ 2 := by
          have : ρ / 2 ≤ max 0 (ρ / 2) := le_max_right _ _
          nlinarith [sq_nonneg ‖py - px‖]
      _ ≤ erealMoreauEnv lam f y - erealMoreauEnv lam f x - ⟪g, y - x⟫_ℝ := hgap
  rw [hasGradientAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  set C : ℝ := max (lam⁻¹ / 2) (max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2)
  have hC_pos : 0 < C := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  filter_upwards [Metric.ball_mem_nhds x (div_pos hε hC_pos)] with y hy
  have hdist : ‖y - x‖ < ε / C := by simpa [dist_eq_norm] using Metric.mem_ball.mp hy
  rw [Real.norm_eq_abs, abs_le]
  constructor
  · have hlo := hlower y
    have hC2 : max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2 ≤ C := le_max_right _ _
    have hmul : C * ‖y - x‖ ≤ ε := by
      have := (lt_div_iff₀ hC_pos).mp hdist; linarith
    have h1 : (max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
      calc _ = ((max 0 (ρ / 2) * (1 - lam * ρ)⁻¹ ^ 2) * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ (C * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC2 (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    linarith
  · have hup := hupper y
    have hC1 : lam⁻¹ / 2 ≤ C := le_max_left _ _
    have hmul : C * ‖y - x‖ ≤ ε := by
      have := (lt_div_iff₀ hC_pos).mp hdist; linarith
    have h1 : (lam⁻¹ / 2) * ‖y - x‖ ^ 2 ≤ ε * ‖y - x‖ := by
      calc _ = ((lam⁻¹ / 2) * ‖y - x‖) * ‖y - x‖ := by ring
        _ ≤ (C * ‖y - x‖) * ‖y - x‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right hC1 (norm_nonneg _)) (norm_nonneg _)
        _ ≤ ε * ‖y - x‖ := mul_le_mul_of_nonneg_right hmul (norm_nonneg _)
    linarith

/-- **Exact Lipschitz constant of the Moreau envelope gradient** `[davis2019]`:
`‖∇M_{lam f}(x) - ∇M_{lam f}(y)‖ ≤ max lam⁻¹ (ρ / (1 - lam * ρ)) * ‖x - y‖`. -/
@[main_result,
  cite davis2019 "Lemma 2.2, gradient Lipschitz constant of weakly convex Moreau envelope"
  (relation := exact)]
theorem lipschitz_gradient_erealMoreauEnv_weaklyConvex {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x y : H) :
    ‖lam⁻¹ • (x - erealProx lam f x) - lam⁻¹ • (y - erealProx lam f y)‖ ≤
      max lam⁻¹ (ρ / (1 - lam * ρ)) * ‖x - y‖ := by
  have h1m : 0 < 1 - lam * ρ := sub_pos.mpr hlam_ρ
  set px := erealProx lam f x
  set py := erealProx lam f y
  have hmono := inner_erealProx_weaklyConvex_ge hp hlsc hf hlam hlam_ρ x y
  have hlip := lipschitz_erealProx_weaklyConvex hp hlsc hf hlam hlam_ρ x y
  have hsq : ‖(x - px) - (y - py)‖ ^ 2 ≤
      ‖x - y‖ ^ 2 + (2 * lam * ρ - 1) * ‖px - py‖ ^ 2 := by
    have heq : (x - px) - (y - py) = (x - y) - (px - py) := by abel
    rw [heq, norm_sub_sq_real]
    linarith
  have hnorm_sq :
      ‖(x - px) - (y - py)‖ ^ 2 ≤ (max 1 (lam * ρ / (1 - lam * ρ))) ^ 2 * ‖x - y‖ ^ 2 := by
    by_cases ht : 2 * lam * ρ ≤ 1
    · have h1 : (2 * lam * ρ - 1) * ‖px - py‖ ^ 2 ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
      have hmax : (1 : ℝ) ≤ (max 1 (lam * ρ / (1 - lam * ρ))) ^ 2 := by
        have := le_max_left (1 : ℝ) (lam * ρ / (1 - lam * ρ))
        nlinarith
      calc ‖(x - px) - (y - py)‖ ^ 2 ≤ 1 * ‖x - y‖ ^ 2 := by linarith
        _ ≤ (max 1 (lam * ρ / (1 - lam * ρ))) ^ 2 * ‖x - y‖ ^ 2 :=
            mul_le_mul_of_nonneg_right hmax (sq_nonneg _)
    · have hpos : 0 < 2 * lam * ρ - 1 := by linarith
      have hlip_sq : ‖px - py‖ ^ 2 ≤ (1 - lam * ρ)⁻¹ ^ 2 * ‖x - y‖ ^ 2 := by
        have := pow_le_pow_left₀ (norm_nonneg _) hlip 2
        rwa [mul_pow] at this
      have halg : 1 + (2 * lam * ρ - 1) * (1 - lam * ρ)⁻¹ ^ 2 =
          (lam * ρ / (1 - lam * ρ)) ^ 2 := by
        field_simp [h1m.ne']; ring
      have h2 : ‖(x - px) - (y - py)‖ ^ 2 ≤ (lam * ρ / (1 - lam * ρ)) ^ 2 * ‖x - y‖ ^ 2 := by
        calc ‖(x - px) - (y - py)‖ ^ 2
            ≤ ‖x - y‖ ^ 2 + (2 * lam * ρ - 1) * ((1 - lam * ρ)⁻¹ ^ 2 * ‖x - y‖ ^ 2) := by
              nlinarith
          _ = (1 + (2 * lam * ρ - 1) * (1 - lam * ρ)⁻¹ ^ 2) * ‖x - y‖ ^ 2 := by ring
          _ = (lam * ρ / (1 - lam * ρ)) ^ 2 * ‖x - y‖ ^ 2 := by rw [halg]
      have hmax : (lam * ρ / (1 - lam * ρ)) ^ 2 ≤ (max 1 (lam * ρ / (1 - lam * ρ))) ^ 2 :=
        pow_le_pow_left₀ (div_nonneg (by linarith) h1m.le) (le_max_right _ _) 2
      exact h2.trans (mul_le_mul_of_nonneg_right hmax (sq_nonneg _))
  have hbound : ‖(x - px) - (y - py)‖ ≤ max 1 (lam * ρ / (1 - lam * ρ)) * ‖x - y‖ := by
    have hmax_nn : 0 ≤ max 1 (lam * ρ / (1 - lam * ρ)) * ‖x - y‖ := by
      positivity
    rw [← mul_pow] at hnorm_sq
    exact le_of_pow_le_pow_left₀ two_ne_zero hmax_nn hnorm_sq
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le)]
  calc lam⁻¹ * ‖(x - px) - (y - py)‖
      ≤ lam⁻¹ * (max 1 (lam * ρ / (1 - lam * ρ)) * ‖x - y‖) :=
        mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hlam.le)
    _ = (lam⁻¹ * max 1 (lam * ρ / (1 - lam * ρ))) * ‖x - y‖ := by ring
    _ = max lam⁻¹ (ρ / (1 - lam * ρ)) * ‖x - y‖ := by
        rw [mul_max_of_nonneg _ _ (inv_nonneg.mpr hlam.le), mul_one]
        congr 2
        field_simp [hlam.ne', h1m.ne']

/-- **`C¹` regularity of the extended-real weakly convex Moreau envelope**. -/
theorem contDiff_erealMoreauEnv_weaklyConvex {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) :
    ContDiff ℝ 1 (erealMoreauEnv lam f) := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦
    (hasGradientAt_erealMoreauEnv_weaklyConvex hp hlsc hf hlam hlam_ρ x).differentiableAt, ?_⟩
  have hfderiv_eq : fderiv ℝ (erealMoreauEnv lam f) =
      fun x ↦ innerSL ℝ (lam⁻¹ • (x - erealProx lam f x)) :=
    funext fun x ↦
      (hasGradientAt_erealMoreauEnv_weaklyConvex hp hlsc hf hlam hlam_ρ x).hasFDerivAt.fderiv
  rw [hfderiv_eq]
  refine (LipschitzWith.continuous (K := Real.toNNReal (max lam⁻¹ (ρ / (1 - lam * ρ)))) ?_)
  intro x y
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.coe_toNNReal _ (le_trans (inv_nonneg.mpr hlam.le) (le_max_left _ _)),
    dist_eq_norm, dist_eq_norm, ← map_sub]
  calc ‖innerSL ℝ (lam⁻¹ • (x - erealProx lam f x) - lam⁻¹ • (y - erealProx lam f y))‖
      ≤ ‖lam⁻¹ • (x - erealProx lam f x) - lam⁻¹ • (y - erealProx lam f y)‖ := by
        simpa only [innerSL_apply_norm] using (le_refl _)
    _ ≤ max lam⁻¹ (ρ / (1 - lam * ρ)) * ‖x - y‖ :=
        lipschitz_gradient_erealMoreauEnv_weaklyConvex hp hlsc hf hlam hlam_ρ x y

/-- **Near-stationarity of the extended-real weakly convex proximal point** `[drusvyatskiy2019]`:
`p = erealProx lam f x` satisfies `‖p - x‖ = lam * ‖∇M_{lam f}(x)‖`,
`∇M_{lam f}(x) ∈ erealWeakSubdiff ρ f p`, and `f p ≤ f x`. -/
@[main_result, cite drusvyatskiy2019 "Near-stationarity of extended-real weakly convex prox"
  (relation := exact)]
theorem erealProx_near_stationary {f : H → EReal} {ρ lam : ℝ}
    (hp : IsProperEReal f) (hlsc : LowerSemicontinuous f) (hf : IsWeaklyConvexEReal ρ f)
    (hlam : 0 < lam) (hlam_ρ : lam * ρ < 1) (x : H) :
    let p := erealProx lam f x
    let g := lam⁻¹ • (x - p)
    g ∈ erealWeakSubdiff ρ f p ∧
      ‖p - x‖ = lam * ‖g‖ ∧
      f p + ((lam⁻¹ / 2 * ‖p - x‖ ^ 2 : ℝ) : EReal) ≤ f x := by
  refine ⟨erealProx_mem_weakSubdiff hp hlsc hf hlam hlam_ρ x, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hlam.le), norm_sub_rev]
    field_simp [hlam.ne']
  · have hm := (erealProx_mem hp hlsc hf hlam hlam_ρ x).2.2 x
    simpa [erealProxObj] using hm

end AffineMinorantAndProx

end OptimizationDynamics.Nonconvex
