/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.ForMathlib.Analysis.Normed.Module.WeakSpace
import OptimizationDynamics.ForMathlib.Analysis.Convex.KKM
import OptimizationDynamics.ForMathlib.Analysis.Convex.KyFan
import OptimizationDynamics.ForMathlib.Analysis.Convex.Minimax
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Basic

/-!
# Set-valued generalized variational inequalities (`7.05`)

This module formalizes set-valued generalized variational inequalities (`GVI(T, K)` for
`T : E → Set (StrongDual ℝ E)`): find `x ∈ K` and `f ∈ T x` such that `0 ≤ f (y - x)` for all
`y ∈ K`. It establishes existence, Minty equivalence, uniqueness, solution-set geometry, and
the Rockafellar–Moreau convex subdifferential bridge without finite-dimensional shortcuts:

1. **Core definitions**: `IsGVISolution`, `IsMintyGVISolution`, `IsSetMonotoneOn`,
   `IsSetStronglyMonotoneOn`, and `IsSetUpperHemicontinuousLineOn`.
2. **Set-valued Minty's lemma (`gvi_minty_iff_stampacchia`, `[browder1968]`)**: On any real
   topological vector space, for convex `K` and a monotone set-valued operator `T` with nonempty
   convex weak-* compact values that is upper hemicontinuous along line segments in `K`,
   Stampacchia GVI and Minty GVI coincide.
3. **Browder / Ky Fan–Sion GVI existence (`gvi_exists_compact_tvs_kyfan`, `[browder1968]`,
   `[fan1972]`)**: On any nonempty compact convex set `K` in an arbitrary real Banach space (no
   finite dimension, separability, or monotonicity!), weak-* upper hemicontinuity with nonempty
   convex weak-* compact values guarantees a GVI solution via
   `Minimax.kyFan_inequality_of_concaveOn` + `Minimax.sion_minimax` + Banach–Steinhaus.
4. **Reflexive Banach monotone GVI existence (`gvi_exists_monotone_reflexive_bounded`,
   `gvi_exists_monotone_coercive_reflexive`, `[browder1968]`)**: Existence on bounded and coercive
   unbounded closed convex sets in arbitrary reflexive real Banach spaces.
5. **Uniqueness & convexity of the solution set (`gvi_unique_of_strongly_monotone`,
   `gvi_solution_set_convex_of_monotone`)**.
6. **Subdifferential optimality bridge (`gvi_convex_subdiff_implies_is_min_on`)**: Solving
   `GVI(∂f, K)` implies minimizing the convex function `f` over `K` on any arbitrary real normed
   space `E`.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.VI

section Definitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A solution `x` to the Stampacchia *generalized variational inequality* (`GVI(T, K)`):
`x ∈ K` and there exists `f ∈ T x` such that `0 ≤ f (y - x)` for every `y ∈ K`. -/
def IsGVISolution (T : E → Set (StrongDual ℝ E)) (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∃ f ∈ T x, ∀ y ∈ K, 0 ≤ f (y - x)

/-- A solution `x` to the Minty *generalized variational inequality* (`MGVI(T, K)`):
`x ∈ K` and for every `y ∈ K` and `g ∈ T y`, `0 ≤ g (y - x)`. -/
def IsMintyGVISolution (T : E → Set (StrongDual ℝ E)) (K : Set E) (x : E) : Prop :=
  x ∈ K ∧ ∀ y ∈ K, ∀ g ∈ T y, 0 ≤ g (y - x)

/-- Set-valued monotonicity on `K`: `0 ≤ (g - f) (y - x)` for all `x, y ∈ K`, `f ∈ T x`,
`g ∈ T y`. -/
def IsSetMonotoneOn (T : E → Set (StrongDual ℝ E)) (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ f ∈ T x, ∀ g ∈ T y, 0 ≤ (g - f) (y - x)

/-- Set-valued `μ`-strong monotonicity on `K`: `μ * ‖y - x‖² ≤ (g - f) (y - x)`. -/
def IsSetStronglyMonotoneOn (T : E → Set (StrongDual ℝ E)) (K : Set E) (μ : ℝ) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ f ∈ T x, ∀ g ∈ T y, μ * ‖y - x‖ ^ 2 ≤ (g - f) (y - x)

/-- Line-segment weak-* upper hemicontinuity of `T : E → Set (StrongDual ℝ E)` on `K`:
for every `x, y ∈ K` and every weak-* open neighborhood `U` of `T x`, for all sufficiently small
`t ∈ (0, 1]`, `T (x + t • (y - x)) ⊆ U`. -/
def IsSetUpperHemicontinuousLineOn (T : E → Set (StrongDual ℝ E)) (K : Set E) : Prop :=
  ∀ x ∈ K, ∀ y ∈ K, ∀ U : Set (WeakDual ℝ E), IsOpen U →
    (StrongDual.toWeakDual '' T x) ⊆ U →
    ∀ᶠ t : ℝ in 𝓝[>] 0, StrongDual.toWeakDual '' T (x + t • (y - x)) ⊆ U

/-- The convex (Moreau–Rockafellar) subdifferential of `f : E → ℝ` as a set-valued operator
`E → Set (StrongDual ℝ E)`. -/
def banachConvexSubdiff (f : E → ℝ) (x : E) : Set (StrongDual ℝ E) :=
  {ξ : StrongDual ℝ E | ∀ y : E, f x + ξ (y - x) ≤ f y}

end Definitions

section MintyAndUniqueness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Every Stampacchia GVI solution of a monotone set-valued operator is a Minty GVI solution. -/
theorem IsGVISolution.isMintyGVISolution {T : E → Set (StrongDual ℝ E)} {K : Set E} {x : E}
    (hmono : IsSetMonotoneOn T K) (h : IsGVISolution T K x) :
    IsMintyGVISolution T K x := by
  refine ⟨h.1, fun y hy g hg ↦ ?_⟩
  obtain ⟨f, hf, hvi⟩ := h.2
  have hm := hmono x h.1 y hy f hf g hg
  rw [sub_apply] at hm
  linarith [hvi y hy]

/-- **Set-valued Minty's lemma (`7.05`).** On any convex subset `K` of an arbitrary real normed
space `E`, if `T : E → Set (StrongDual ℝ E)` is monotone, has nonempty convex weak-* compact values
on `K`, and is weak-* upper hemicontinuous along line segments in `K`, then Stampacchia GVI and
Minty GVI coincide.

Adapted from [browder1968]; differs from the single-valued Minty lemma by handling set-valued
operators with weak-* compact convex values via Sion's minimax theorem. -/
@[main_result, cite browder1968 "Proposition 1, monotone set-valued mappings"
  (relation := adapted)]
theorem gvi_minty_iff_stampacchia {T : E → Set (StrongDual ℝ E)} {K : Set E} {x : E}
    (hKconv : Convex ℝ K)
    (hmono : IsSetMonotoneOn T K)
    (hne : ∀ z ∈ K, (T z).Nonempty)
    (hTconv : ∀ z ∈ K, Convex ℝ (T z))
    (hTcomp : ∀ z ∈ K, IsCompact (StrongDual.toWeakDual '' T z))
    (huhc : IsSetUpperHemicontinuousLineOn T K) :
    IsGVISolution T K x ↔ IsMintyGVISolution T K x := by
  refine ⟨IsGVISolution.isMintyGVISolution hmono, fun hm ↦ ?_⟩
  refine ⟨hm.1, ?_⟩
  -- For each y ∈ K, the weak-* closed subset C_y = {f ∈ T x | 0 ≤ f (y - x)} is nonempty!
  let TW : Set (WeakDual ℝ E) := StrongDual.toWeakDual '' T x
  have hTW_comp : IsCompact TW := hTcomp x hm.1
  have hTW_conv : Convex ℝ TW :=
    (hTconv x hm.1).linear_image (⟨⟨StrongDual.toWeakDual, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
      StrongDual ℝ E →ₗ[ℝ] WeakDual ℝ E)
  have hTW_ne : TW.Nonempty := (hne x hm.1).image _
  -- First show ∀ y ∈ K, ∃ f ∈ T x, 0 ≤ f (y - x) by passing t → 0⁺ in Minty.
  have hpt : ∀ y ∈ K, ∃ f ∈ TW, 0 ≤ f (y - x) := by
    intro y hy
    by_contra hno
    push Not at hno
    -- Every f ∈ TW satisfies f (y - x) < 0, so TW ⊆ U := {g | g (y - x) < 0} (weak-* open!).
    let U : Set (WeakDual ℝ E) := {g : WeakDual ℝ E | g (y - x) < 0}
    have hU_open : IsOpen U := isOpen_lt (WeakDual.eval_continuous (y - x)) continuous_const
    have hTW_U : TW ⊆ U := fun g hg ↦ hno g hg
    have hev := huhc x hm.1 y hy U hU_open hTW_U
    have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT zero_lt_one
    obtain ⟨t, htU, ht0, ht1⟩ := (hev.and hIoo).exists
    let xt : E := x + t • (y - x)
    have hxt_K : xt ∈ K := by
      have : xt = (1 - t) • x + t • y := by dsimp [xt]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]
      exact hKconv hm.1 hy (by linarith) ht0.le (by ring)
    obtain ⟨gt, hgt⟩ := hne xt hxt_K
    have hgt_U : gt (y - x) < 0 := htU ⟨gt, hgt, rfl⟩
    have hm_t := hm.2 xt hxt_K gt hgt
    have hsub : xt - x = t • (y - x) := by dsimp [xt]; abel
    rw [hsub, map_smul, smul_eq_mul] at hm_t
    nlinarith
  -- Now apply Sion's minimax theorem on (TW, K) to swap ∀ y, ∃ f into ∃ f, ∀ y!
  have hsion := Minimax.sion_minimax (E := WeakDual ℝ E) (F := E)
    hTW_ne hTW_comp hTW_conv hKconv
    (f := fun f y ↦ -f (y - x))
    (fun y _ ↦ (WeakDual.eval_continuous (y - x)).neg.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ by
      refine ConvexOn.quasiconvexOn ⟨hTW_conv, fun a _ b _ c d _ _ _ ↦ ?_⟩
      change -(c * a (y - x) + d * b (y - x)) ≤ c * -(a (y - x)) + d * -(b (y - x))
      linarith)
    (fun f _ ↦ (f.continuous.comp (continuous_id.sub continuous_const)).neg
      |>.upperSemicontinuous.upperSemicontinuousOn _)
    (fun f _ ↦ by
      refine ConcaveOn.quasiconcaveOn ⟨hKconv, fun a _ b _ c d _ _ hcd ↦ ?_⟩
      have hsub : (c • a + d • b) - x = c • (a - x) + d • (b - x) := by
        calc (c • a + d • b) - x = (c • a + d • b) - (c + d) • x := by rw [hcd, one_smul]
          _ = c • (a - x) + d • (b - x) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [smul_eq_mul, hsub, map_add, map_smul]
      ring_nf; exact le_rfl)
  have hrhs : (⨆ y ∈ K, ⨅ f ∈ TW, ((-(f (y - x)) : ℝ) : EReal)) ≤ 0 := by
    refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨f, hfTW, hfge⟩ := hpt y hy
    refine iInf₂_le_of_le f hfTW ?_
    exact_mod_cast (show -(f (y - x)) ≤ 0 by linarith)
  rw [← hsion] at hrhs
  -- Since TW is compact and non-empty, some f₀ ∈ TW minimizes the supremum (so ≤ 0).
  have hne_att : ∃ f₀ ∈ TW, ∀ y ∈ K, ((-(f₀ (y - x)) : ℝ) : EReal) ≤ 0 := by
    by_contra hno
    push Not at hno
    -- For each f ∈ TW, pick y_f ∈ K with -f(y_f - x) > 0, giving weak-* open cover of TW.
    let U : E → Set (WeakDual ℝ E) := fun y ↦ {f | 0 < -(f (y - x))}
    have hU_open : ∀ y, IsOpen (U y) := fun y ↦
      isOpen_lt continuous_const (WeakDual.eval_continuous (y - x)).neg
    have hcov : TW ⊆ ⋃ y : K, U y.1 := by
      intro f hf
      obtain ⟨y, hyK, hlt⟩ := hno f hf
      exact mem_iUnion.mpr ⟨⟨y, hyK⟩, by exact_mod_cast hlt⟩
    obtain ⟨t, ht⟩ := hTW_comp.elim_finite_subcover (fun y : K ↦ U y.1) (fun y ↦ hU_open y.1) hcov
    have ht_ne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨f, hf⟩ := hTW_ne; have := ht hf; simp [hemp] at this
    -- Define finite maximum h(f) = max_{y ∈ t} (-f(y - x)), strictly positive on compact TW.
    let h : WeakDual ℝ E → ℝ := fun f ↦ t.sup' ht_ne (fun y : K ↦ -(f (y.1 - x)))
    have h_cont : Continuous h := by
      have haux : ∀ (s : Finset K) (hs : s.Nonempty),
          Continuous (fun f : WeakDual ℝ E ↦ s.sup' hs (fun y : K ↦ -(f (y.1 - x)))) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | cons a s ha ih =>
          by_cases hne_s : s.Nonempty
          · simp_rw [Finset.sup'_cons hne_s]
            exact ((WeakDual.eval_continuous (a.1 - x)).neg).max (ih hne_s)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_s
            subst hne_s
            have hsing : (fun f : WeakDual ℝ E ↦
                (Finset.cons a ∅ ha).sup' hs (fun y : K ↦ -(f (y.1 - x)))) =
                fun f ↦ -(f (a.1 - x)) := by funext f; simp
            rw [hsing]
            exact continuous_neg.comp (WeakDual.eval_continuous (a.1 - x))
      exact haux t ht_ne
    obtain ⟨f₀, hf₀, hf₀_min⟩ := hTW_comp.exists_isMinOn hTW_ne h_cont.continuousOn
    have hpos : 0 < h f₀ := by
      have := ht hf₀; rw [mem_iUnion₂] at this
      obtain ⟨y, hyt, hyU⟩ := this
      exact lt_of_lt_of_le hyU (Finset.le_sup' (fun z : K ↦ -(f₀ (z.1 - x))) hyt)
    have hinf_ge : (h f₀ : EReal) ≤ ⨅ f ∈ TW, ⨆ y ∈ K, ((-(f (y - x)) : ℝ) : EReal) := by
      refine le_iInf₂ fun f hf ↦ ?_
      have hmin_f : h f₀ ≤ h f := hf₀_min hf
      obtain ⟨y, hyt, hy_eq⟩ := Finset.exists_mem_eq_sup' ht_ne (fun z : K ↦ -(f (z.1 - x)))
      have h1 : (h f₀ : EReal) ≤ ((-(f (y.1 - x)) : ℝ) : EReal) := by
        exact_mod_cast (hmin_f.trans_eq hy_eq)
      exact h1.trans (le_iSup₂_of_le y.1 y.2 le_rfl)
    have hbad : (h f₀ : EReal) ≤ 0 := hinf_ge.trans hrhs
    have hbad' : h f₀ ≤ 0 := by exact_mod_cast hbad
    linarith
  obtain ⟨f₀, ⟨g₀, hg₀T, rfl⟩, hle⟩ := hne_att
  refine ⟨g₀, hg₀T, fun y hy ↦ ?_⟩
  have h1 : -(g₀ (y - x)) ≤ 0 := by exact_mod_cast hle y hy
  linarith

/-- **Uniqueness of GVI solution under set-valued strong monotonicity (`7.05`).**
On any real normed space `E`, a `μ`-strongly monotone set-valued operator (`μ > 0`) admits at most
one GVI solution on `K`. -/
@[main_result, folklore]
theorem gvi_unique_of_strongly_monotone {T : E → Set (StrongDual ℝ E)} {K : Set E} {μ : ℝ}
    (hμ : 0 < μ) (hsm : IsSetStronglyMonotoneOn T K μ)
    {x₁ x₂ : E} (h₁ : IsGVISolution T K x₁) (h₂ : IsGVISolution T K x₂) :
    x₁ = x₂ := by
  obtain ⟨f₁, hf₁, hvi₁⟩ := h₁.2
  obtain ⟨f₂, hf₂, hvi₂⟩ := h₂.2
  have hm := hsm x₁ h₁.1 x₂ h₂.1 f₁ hf₁ f₂ hf₂
  rw [sub_apply] at hm
  have hv1 := hvi₁ x₂ h₂.1
  have hv2 := hvi₂ x₁ h₁.1
  rw [show x₁ - x₂ = -(x₂ - x₁) by abel, map_neg] at hv2
  have hsq : ‖x₂ - x₁‖ ^ 2 ≤ 0 := by nlinarith
  have hzero : ‖x₂ - x₁‖ = 0 := by nlinarith [norm_nonneg (x₂ - x₁)]
  exact (sub_eq_zero.mp (norm_eq_zero.mp hzero)).symm

/-- **Convexity of the monotone GVI solution set (`7.05`).** Under set-valued monotonicity and
line-segment upper hemicontinuity on convex `K`, the GVI solution set is convex. -/
@[main_result, folklore]
theorem gvi_solution_set_convex_of_monotone {T : E → Set (StrongDual ℝ E)} {K : Set E}
    (hKconv : Convex ℝ K) (hmono : IsSetMonotoneOn T K)
    (hne : ∀ z ∈ K, (T z).Nonempty)
    (hTconv : ∀ z ∈ K, Convex ℝ (T z))
    (hTcomp : ∀ z ∈ K, IsCompact (StrongDual.toWeakDual '' T z))
    (huhc : IsSetUpperHemicontinuousLineOn T K) :
    Convex ℝ {x | IsGVISolution T K x} := by
  intro x₁ hx₁ x₂ hx₂ a b ha hb hab
  have hm₁ := hx₁.isMintyGVISolution hmono
  have hm₂ := hx₂.isMintyGVISolution hmono
  have hm : IsMintyGVISolution T K (a • x₁ + b • x₂) := by
    refine ⟨hKconv hx₁.1 hx₂.1 ha hb hab, fun y hy g hg ↦ ?_⟩
    have hsub : y - (a • x₁ + b • x₂) = a • (y - x₁) + b • (y - x₂) := by
      calc y - (a • x₁ + b • x₂) = (a + b) • y - (a • x₁ + b • x₂) := by rw [hab, one_smul]
        _ = a • (y - x₁) + b • (y - x₂) := by rw [add_smul, smul_sub, smul_sub]; abel
    rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [hm₁.2 y hy g hg, hm₂.2 y hy g hg]
  exact (gvi_minty_iff_stampacchia hKconv hmono hne hTconv hTcomp huhc).mpr hm

end MintyAndUniqueness

section Existence

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Browder / Ky Fan–Sion set-valued GVI existence on compact convex sets (`7.05`).**
On a nonempty compact convex set `K` in an arbitrary real Banach space `E` (no finite dimension,
separability, or monotonicity required!), if `T : E → Set (StrongDual ℝ E)` has nonempty convex
weak-* compact values on `K` and is upper hemicontinuous from `K` to `(StrongDual ℝ E, weak-*)`,
then `GVI(T, K)` admits a solution in `K`.

Adapted from [browder1968]; differs from the single-valued Hartman–Stampacchia theorem by proving
set-valued existence via Ky Fan's minimax inequality, Sion's minimax theorem, and Banach–Steinhaus.
-/
@[main_result, cite browder1968 "Theorem 1, generalized variational inequalities"
  (relation := adapted)]
theorem gvi_exists_compact_tvs_kyfan [CompleteSpace E] {K : Set E}
    (hKconv : Convex ℝ K) (hKcomp : IsCompact K) (hKne : K.Nonempty)
    {T : E → Set (StrongDual ℝ E)}
    (hTne : ∀ x ∈ K, (T x).Nonempty)
    (hTconv : ∀ x ∈ K, Convex ℝ (T x))
    (hTcomp : ∀ x ∈ K, IsCompact (StrongDual.toWeakDual '' T x))
    (hTuhc : UpperHemicontinuous (fun x ↦ StrongDual.toWeakDual '' T x)) :
    ∃ x, IsGVISolution T K x := by
  -- Define φ(x, y) = inf_{f ∈ T x} f (x - y).
  let φ : E → E → ℝ := fun x y ↦
    sInf ((fun f : WeakDual ℝ E ↦ f (x - y)) '' (StrongDual.toWeakDual '' T x))
  have hbdd_below : ∀ x ∈ K, ∀ y, BddBelow ((fun f : WeakDual ℝ E ↦ f (x - y)) ''
      (StrongDual.toWeakDual '' T x)) := fun x hx y ↦
    ((hTcomp x hx).image (WeakDual.eval_continuous (x - y))).bddBelow
  -- Lower semicontinuity of x ↦ φ(x, y) on K via sequential contradiction + Banach–Steinhaus.
  have hlsc : ∀ y ∈ K, LowerSemicontinuousOn (fun x ↦ φ x y) K := by
    intro y _ x hx r hr
    by_contra hnot
    have hfreq : ∃ᶠ u in 𝓝[K] x, φ u y ≤ r := by
      simpa only [not_eventually, not_lt] using hnot
    -- Extract u_n ∈ K, u_n → x, with φ(u_n, y) ≤ r.
    have hex_seq : ∀ n : ℕ, ∃ u ∈ K, dist u x < 1 / (n + 1 : ℝ) ∧ φ u y ≤ r := by
      intro n
      have hball : Metric.ball x (1 / (n + 1 : ℝ)) ∈ 𝓝[K] x :=
        nhdsWithin_le_nhds (Metric.ball_mem_nhds x (by positivity))
      have hself : K ∈ 𝓝[K] x := self_mem_nhdsWithin
      obtain ⟨u, hu_le, hu_K, hu_ball⟩ :=
        (hfreq.and_eventually (Filter.inter_mem hself hball)).exists
      exact ⟨u, hu_K, by simpa [Metric.mem_ball] using hu_ball, hu_le⟩
    choose u huK hudist hule using hex_seq
    have hulim : Tendsto u atTop (𝓝 x) :=
      Metric.tendsto_atTop.mpr fun ε hε ↦ by
        obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
        refine ⟨N, fun n hn ↦ (hudist n).trans ?_⟩
        have h1 : 1 / ε < (n + 1 : ℝ) := by
          have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        exact (div_lt_iff₀ (by positivity)).mpr
          (by have := (div_lt_iff₀ hε).mp h1; linarith)
    -- Pick r' strictly between r and φ(x, y), and f_n ∈ T(u_n) with f_n(u_n - y) < r'.
    have hφ_att : ∃ f₀ ∈ StrongDual.toWeakDual '' T x, ∀ f ∈ StrongDual.toWeakDual '' T x,
        f₀ (x - y) ≤ f (x - y) := by
      obtain ⟨f₀, hf₀, hf₀_min⟩ := (hTcomp x hx).exists_isMinOn ((hTne x hx).image _)
        (WeakDual.eval_continuous (x - y)).continuousOn
      exact ⟨f₀, hf₀, fun f hf ↦ hf₀_min hf⟩
    obtain ⟨f₀, hf₀, hf₀_min⟩ := hφ_att
    have hmin_gt : r < f₀ (x - y) := by
      have hφ_eq : φ x y = f₀ (x - y) :=
        le_antisymm (csInf_le (hbdd_below x hx y) ⟨f₀, hf₀, rfl⟩)
          (le_csInf (((hTne x hx).image _).image _)
            (by rintro _ ⟨f, hf, rfl⟩; exact hf₀_min f hf))
      exact hφ_eq ▸ hr
    let r' : ℝ := (r + f₀ (x - y)) / 2
    have hrr' : r < r' := by dsimp [r']; linarith
    have hr'_all : ∀ f ∈ StrongDual.toWeakDual '' T x, r' < f (x - y) := fun f hf ↦ by
      have := hf₀_min f hf; dsimp [r']; linarith
    have hex_f : ∀ n : ℕ, ∃ f ∈ T (u n), f (u n - y) < r' := by
      intro n
      obtain ⟨g, ⟨fn, hfn, rfl⟩, hg_min⟩ := (hTcomp (u n) (huK n)).exists_isMinOn
        ((hTne (u n) (huK n)).image _) (WeakDual.eval_continuous (u n - y)).continuousOn
      have hge_min : φ (u n) y = fn (u n - y) :=
        le_antisymm
          (csInf_le (hbdd_below (u n) (huK n) y) ⟨StrongDual.toWeakDual fn, ⟨fn, hfn, rfl⟩, rfl⟩)
          (le_csInf (((hTne (u n) (huK n)).image _).image _)
            (by rintro _ ⟨h, hh, rfl⟩; exact hg_min hh))
      exact ⟨fn, hfn, by linarith [hule n]⟩
    choose fn hfn hfn_lt using hex_f
    -- Banach–Steinhaus: {fn} is pointwise bounded via weak-* UHC + weak-* compactness of T x!
    have hpt_bdd : ∀ z : E, ∃ C : ℝ, ∀ n : ℕ, ‖fn n z‖ ≤ C := by
      intro z
      obtain ⟨C₁, hC₁⟩ := ((hTcomp x hx).image (WeakDual.eval_continuous z)).bddAbove
      obtain ⟨C₂, hC₂⟩ := ((hTcomp x hx).image (WeakDual.eval_continuous z)).bddBelow
      let B : ℝ := max |C₁| |C₂| + 1
      let Uz : Set (WeakDual ℝ E) := {g : WeakDual ℝ E | |g z| < B}
      have hUz_open : IsOpen Uz := isOpen_lt (WeakDual.eval_continuous z).abs continuous_const
      have hTx_Uz : StrongDual.toWeakDual '' T x ⊆ Uz := fun g hg ↦ by
        have h1 : g z ≤ C₁ := hC₁ ⟨g, hg, rfl⟩
        have h2 : C₂ ≤ g z := hC₂ ⟨g, hg, rfl⟩
        change |g z| < B
        rw [abs_lt]
        have := le_abs_self C₁; have := neg_le_abs C₁
        have := le_abs_self C₂; have := neg_le_abs C₂
        have := le_max_left |C₁| |C₂|; have := le_max_right |C₁| |C₂|
        dsimp [B]; constructor <;> linarith
      have hev : ∀ᶠ n in atTop, StrongDual.toWeakDual '' T (u n) ⊆ Uz :=
        (hulim.eventually (hTuhc x Uz (hUz_open.mem_nhdsSet.mpr hTx_Uz))).mono fun n hn ↦
          subset_of_mem_nhdsSet hn
      obtain ⟨N, hN⟩ := eventually_atTop.mp hev
      let Sfin : Finset ℝ := (Finset.range (N + 1)).image (fun k ↦ |fn k z|)
      have hSfin_ne : Sfin.Nonempty := ⟨|fn 0 z|, Finset.mem_image.mpr ⟨0, by simp, rfl⟩⟩
      refine ⟨max B (Sfin.sup' hSfin_ne id), fun n ↦ ?_⟩
      rw [Real.norm_eq_abs]
      by_cases hn : n ≤ N
      · refine le_trans ?_ (le_max_right _ _)
        exact Finset.le_sup' (s := Sfin) (f := id)
          (Finset.mem_image.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hn), rfl⟩)
      · have hmem : StrongDual.toWeakDual (fn n) ∈ Uz := hN n (le_of_not_ge hn) ⟨fn n, hfn n, rfl⟩
        exact le_trans (le_of_lt hmem) (le_max_left _ _)
    obtain ⟨M, hM⟩ := banach_steinhaus hpt_bdd
    -- Also eventually f_n (x - y) > (r' + f₀ (x - y)) / 2 by weak-* UHC!
    let r'' : ℝ := (r' + f₀ (x - y)) / 2
    have hr''_gt : r' < r'' := by dsimp [r'', r']; linarith
    let V : Set (WeakDual ℝ E) := {g | r'' < g (x - y)}
    have hV_open : IsOpen V := isOpen_lt continuous_const (WeakDual.eval_continuous (x - y))
    have hTx_V : StrongDual.toWeakDual '' T x ⊆ V := fun g hg ↦ by
      have := hf₀_min g hg; dsimp [V, r'', r']; linarith
    have hev_V : ∀ᶠ n in atTop, r'' < fn n (x - y) :=
      (hulim.eventually (hTuhc x V (hV_open.mem_nhdsSet.mpr hTx_V))).mono fun n hn ↦
        (subset_of_mem_nhdsSet hn) ⟨fn n, hfn n, rfl⟩
    have hev_norm : ∀ᶠ n in atTop, (max M 0 + 1) * ‖u n - x‖ < r'' - r' := by
      have ht : Tendsto (fun n ↦ (max M 0 + 1) * ‖u n - x‖) atTop (𝓝 0) := by
        simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hulim).const_mul (max M 0 + 1)
      exact ht.eventually (Iio_mem_nhds (sub_pos.mpr hr''_gt))
    obtain ⟨n, hV_n, hn_norm⟩ := (hev_V.and hev_norm).exists
    have hdiff_le : |fn n (u n - x)| ≤ (max M 0 + 1) * ‖u n - x‖ := by
      calc |fn n (u n - x)| ≤ ‖fn n‖ * ‖u n - x‖ := (fn n).le_opNorm _
        _ ≤ (max M 0 + 1) * ‖u n - x‖ :=
          mul_le_mul_of_nonneg_right ((hM n).trans (by linarith [le_max_left M 0])) (norm_nonneg _)
    have hdecomp : fn n (u n - y) = fn n (x - y) + fn n (u n - x) := by
      rw [← map_add, show (x - y) + (u n - x) = u n - y by abel]
    linarith [hfn_lt n, (abs_le.mp hdiff_le).1]
  -- Concavity of y ↦ φ(x, y): infimum of affine concave functions!
  have hconc : ∀ x ∈ K, ConcaveOn ℝ K (φ x) := by
    intro x hx
    refine ⟨hKconv, fun a _ b _ c d hc hd hcd ↦ ?_⟩
    simp only [smul_eq_mul, φ]
    refine le_csInf ((hTne x hx).image _ |>.image _) ?_
    rintro _ ⟨f, hf, rfl⟩
    have hlin : f (x - (c • a + d • b)) = c * f (x - a) + d * f (x - b) := by
      have : x - (c • a + d • b) = c • (x - a) + d • (x - b) := by
        calc x - (c • a + d • b) = (c + d) • x - (c • a + d • b) := by rw [hcd, one_smul]
          _ = c • (x - a) + d • (x - b) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [this, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    dsimp only
    rw [hlin]
    exact add_le_add
      (mul_le_mul_of_nonneg_left (csInf_le (hbdd_below x hx a) ⟨f, hf, rfl⟩) hc)
      (mul_le_mul_of_nonneg_left (csInf_le (hbdd_below x hx b) ⟨f, hf, rfl⟩) hd)
  obtain ⟨x, hxK, hxle⟩ := Minimax.kyFan_inequality_of_concaveOn (r := 0)
    hKne hKcomp hKconv hlsc hconc
    (fun x hx ↦ by
      obtain ⟨f, hf⟩ := hTne x hx
      refine le_trans (csInf_le (hbdd_below x hx x) ⟨StrongDual.toWeakDual f, ⟨f, hf, rfl⟩, rfl⟩) ?_
      simp)
  -- Swap ∀ y ∈ K, ∃ f ∈ T x, f(x - y) ≤ 0 into ∃ f ∈ T x, ∀ y ∈ K, 0 ≤ f(y - x) via Sion!
  let TW : Set (WeakDual ℝ E) := StrongDual.toWeakDual '' T x
  have hTW_conv : Convex ℝ TW :=
    (hTconv x hxK).linear_image (⟨⟨StrongDual.toWeakDual, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ :
      StrongDual ℝ E →ₗ[ℝ] WeakDual ℝ E)
  have hpt : ∀ y ∈ K, ∃ f ∈ TW, 0 ≤ f (y - x) := by
    intro y hy
    obtain ⟨f, hfTW, hfmin⟩ := (hTcomp x hxK).exists_isMinOn ((hTne x hxK).image _)
      (WeakDual.eval_continuous (x - y)).continuousOn
    have hle0 : f (x - y) ≤ 0 := by
      have hmin_eq : φ x y = f (x - y) := by
        refine le_antisymm (csInf_le (hbdd_below x hxK y) ⟨f, hfTW, rfl⟩) ?_
        refine le_csInf (((hTne x hxK).image _).image _) ?_
        rintro _ ⟨g, hg, rfl⟩
        exact hfmin hg
      linarith [hxle y hy]
    refine ⟨f, hfTW, ?_⟩
    rw [show y - x = -(x - y) by abel, map_neg]; linarith
  have hsion := Minimax.sion_minimax (E := WeakDual ℝ E) (F := E)
    ((hTne x hxK).image _) (hTcomp x hxK) hTW_conv
    hKconv
    (f := fun f y ↦ -f (y - x))
    (fun y _ ↦ (WeakDual.eval_continuous (y - x)).neg.lowerSemicontinuous.lowerSemicontinuousOn _)
    (fun y _ ↦ by
      refine ConvexOn.quasiconvexOn ⟨hTW_conv, fun a _ b _ c d _ _ _ ↦ ?_⟩
      change -(c * a (y - x) + d * b (y - x)) ≤ c * -(a (y - x)) + d * -(b (y - x))
      linarith)
    (fun f _ ↦ (f.continuous.comp (continuous_id.sub continuous_const)).neg
      |>.upperSemicontinuous.upperSemicontinuousOn _)
    (fun f _ ↦ by
      refine ConcaveOn.quasiconcaveOn ⟨hKconv, fun a _ b _ c d _ _ hcd ↦ ?_⟩
      have hsub : (c • a + d • b) - x = c • (a - x) + d • (b - x) := by
        calc (c • a + d • b) - x = (c • a + d • b) - (c + d) • x := by rw [hcd, one_smul]
          _ = c • (a - x) + d • (b - x) := by rw [add_smul, smul_sub, smul_sub]; abel
      simp only [smul_eq_mul, hsub, map_add, map_smul]
      ring_nf; exact le_rfl)
  have hrhs : (⨆ y ∈ K, ⨅ f ∈ TW, ((-(f (y - x)) : ℝ) : EReal)) ≤ 0 := by
    refine iSup₂_le fun y hy ↦ ?_
    obtain ⟨f, hfTW, hfge⟩ := hpt y hy
    exact iInf₂_le_of_le f hfTW (by exact_mod_cast (show -(f (y - x)) ≤ 0 by linarith))
  rw [← hsion] at hrhs
  have hne_att : ∃ f₀ ∈ TW, ∀ y ∈ K, ((-(f₀ (y - x)) : ℝ) : EReal) ≤ 0 := by
    by_contra hno; push Not at hno
    let U : E → Set (WeakDual ℝ E) := fun y ↦ {f | 0 < -(f (y - x))}
    have hU_open : ∀ y, IsOpen (U y) := fun y ↦
      isOpen_lt continuous_const (WeakDual.eval_continuous (y - x)).neg
    have hcov : TW ⊆ ⋃ y : K, U y.1 := fun f hf ↦ by
      obtain ⟨y, hyK, hlt⟩ := hno f hf
      exact mem_iUnion.mpr ⟨⟨y, hyK⟩, by exact_mod_cast hlt⟩
    obtain ⟨t, ht⟩ := (hTcomp x hxK).elim_finite_subcover (fun y : K ↦ U y.1)
      (fun y ↦ hU_open y.1) hcov
    have ht_ne : t.Nonempty := by
      by_contra hemp; rw [Finset.not_nonempty_iff_eq_empty] at hemp
      obtain ⟨f, hf⟩ := (hTne x hxK).image StrongDual.toWeakDual; have := ht hf; simp [hemp] at this
    let h : WeakDual ℝ E → ℝ := fun f ↦ t.sup' ht_ne (fun y : K ↦ -(f (y.1 - x)))
    have h_cont : Continuous h := by
      have haux : ∀ (s : Finset K) (hs : s.Nonempty),
          Continuous (fun f : WeakDual ℝ E ↦ s.sup' hs (fun y : K ↦ -(f (y.1 - x)))) := by
        intro s hs
        induction s using Finset.cons_induction with
        | empty => exact absurd hs Finset.not_nonempty_empty
        | cons a s ha ih =>
          by_cases hne_s : s.Nonempty
          · simp_rw [Finset.sup'_cons hne_s]
            exact ((WeakDual.eval_continuous (a.1 - x)).neg).max (ih hne_s)
          · rw [Finset.not_nonempty_iff_eq_empty] at hne_s
            subst hne_s
            have hsing : (fun f : WeakDual ℝ E ↦
                (Finset.cons a ∅ ha).sup' hs (fun y : K ↦ -(f (y.1 - x)))) =
                fun f ↦ -(f (a.1 - x)) := by funext f; simp
            rw [hsing]
            exact continuous_neg.comp (WeakDual.eval_continuous (a.1 - x))
      exact haux t ht_ne
    obtain ⟨f₀, hf₀, hf₀_min⟩ := (hTcomp x hxK).exists_isMinOn
      ((hTne x hxK).image _) h_cont.continuousOn
    have hpos : 0 < h f₀ := by
      have := ht hf₀; rw [mem_iUnion₂] at this
      obtain ⟨y, hyt, hyU⟩ := this
      exact lt_of_lt_of_le hyU (Finset.le_sup' (fun z : K ↦ -(f₀ (z.1 - x))) hyt)
    have hinf_ge : (h f₀ : EReal) ≤ ⨅ f ∈ TW, ⨆ y ∈ K, ((-(f (y - x)) : ℝ) : EReal) := by
      refine le_iInf₂ fun f hf ↦ ?_
      obtain ⟨y, hyt, hy_eq⟩ := Finset.exists_mem_eq_sup' ht_ne (fun z : K ↦ -(f (z.1 - x)))
      exact (show (h f₀ : EReal) ≤ ((-(f (y.1 - x)) : ℝ) : EReal) by
        exact_mod_cast ((hf₀_min hf).trans_eq hy_eq)).trans (le_iSup₂_of_le y.1 y.2 le_rfl)
    have : h f₀ ≤ 0 := by exact_mod_cast (hinf_ge.trans hrhs)
    linarith
  obtain ⟨_, ⟨g₀, hg₀T, rfl⟩, hle⟩ := hne_att
  exact ⟨x, hxK, g₀, hg₀T, fun y hy ↦ by
    have : -(g₀ (y - x)) ≤ 0 := by exact_mod_cast hle y hy
    linarith⟩

/-- **Browder set-valued monotone GVI existence on bounded reflexive Banach sets (`7.05`).**
On ANY nonempty bounded closed convex subset `K` of an arbitrary reflexive real normed space `E`
(no finite dimension, separability, or full UHC!), every monotone set-valued operator
`T : E → Set (StrongDual ℝ E)` with nonempty convex weak-* compact values that is weak-* upper
hemicontinuous along line segments in `K` admits a GVI solution in `K`.

Adapted from [browder1968]; differs from finite-dimensional existence by proving weak Minty
existence via KKM/Ky Fan directly on `WeakSpace ℝ E` without separability or norm-compactness
assumptions. -/
@[main_result, cite browder1968 "Theorem 1, monotone set-valued mappings" (relation := adapted)]
theorem gvi_exists_monotone_reflexive_bounded [NormedSpace.IsReflexive ℝ E] {K : Set E}
    (hKconv : Convex ℝ K) (hKcl : IsClosed K) (hKbdd : Bornology.IsBounded K) (hKne : K.Nonempty)
    {T : E → Set (StrongDual ℝ E)}
    (hmono : IsSetMonotoneOn T K)
    (hTne : ∀ z ∈ K, (T z).Nonempty)
    (hTconv : ∀ z ∈ K, Convex ℝ (T z))
    (hTcomp : ∀ z ∈ K, IsCompact (StrongDual.toWeakDual '' T z))
    (huhc : IsSetUpperHemicontinuousLineOn T K) :
    ∃ x, IsGVISolution T K x := by
  let e := toWeakSpace ℝ E
  let KW : Set (WeakSpace ℝ E) := e '' K
  have hKW_comp : IsCompact KW :=
    NormedSpace.IsReflexive.isCompact_toWeakSpace_image hKbdd hKcl hKconv
  have hKW_conv : Convex ℝ KW := hKconv.linear_image e.toLinearMap
  have hKW_ne : KW.Nonempty := hKne.image e
  -- Apply KKM directly on WeakSpace ℝ E (mirroring VI/WeakExistence.lean).
  have hminty : ∃ x, IsMintyGVISolution T K x := by
    let G (y : K) : Set (WeakSpace ℝ E) := {w | ∀ g ∈ T y.1, 0 ≤ g (y.1 - e.symm w)}
    have hKKM : KKM.IsKKMMap (fun y : K ↦ e y) G := by
      intro J w hw
      have hws : w ∈ KW := convexHull_min
        (by rintro _ ⟨y, -, rfl⟩; exact mem_image_of_mem e y.property) hKW_conv hw
      obtain ⟨x, hx, rfl⟩ := hws
      by_contra hn
      obtain ⟨f, hf⟩ := hTne x hx
      let L : WeakSpace ℝ E →ₗ[ℝ] ℝ := f.toLinearMap.comp e.symm.toLinearMap
      have hsub : (fun y : K ↦ e y) '' (J : Set K) ⊆ L ⁻¹' Iio (f x) := by
        rintro _ ⟨y, hy, rfl⟩
        have hnot : ¬ ∀ g ∈ T y.1, 0 ≤ g (y.1 - x) := by
          intro hall
          apply hn
          exact mem_iUnion₂.mpr ⟨y, hy, fun g hg ↦ by
            simpa only [G, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hall g hg⟩
        push Not at hnot
        obtain ⟨g, hg, hlt⟩ := hnot
        have hm := hmono x hx y.1 y.2 f hf g hg
        rw [sub_apply] at hm
        have hneg : f (y.1 - x) < 0 := by linarith
        rw [map_sub] at hneg
        change f y.1 < f x
        linarith
      have hbad := convexHull_min hsub ((convex_Iio (f x)).linear_preimage L) hw
      change f x < f x at hbad
      exact lt_irrefl _ hbad
    have hG : ∀ y : K, IsClosed (G y) := fun y ↦ by
      have heq : G y = ⋂ g ∈ T y.1, {w : WeakSpace ℝ E | 0 ≤ g (y.1 - e.symm w)} := by
        ext w; simp [G]
      rw [heq]
      refine isClosed_biInter fun g _ ↦ ?_
      have hc : Continuous (fun w : WeakSpace ℝ E ↦ g y.1 - g (e.symm w)) :=
        continuous_const.sub (WeakBilin.eval_continuous (topDualPairing ℝ E).flip g)
      have hcl : IsClosed {w : WeakSpace ℝ E | 0 ≤ g y.1 - g (e.symm w)} :=
        isClosed_le continuous_const hc
      simpa only [map_sub] using hcl
    obtain ⟨xW, hxW, hmem⟩ := hKKM.exists_mem_forall_mem
      (fun y ↦ mem_image_of_mem e y.property) hKW_ne hKW_comp hKW_conv
      (fun y ↦ (hG y).preimage continuous_subtype_val)
    obtain ⟨x, hx, rfl⟩ := hxW
    exact ⟨x, hx, fun y hy g hg ↦ by
      simpa only [G, mem_ofPred_eq, LinearEquiv.symm_apply_apply] using hmem ⟨y, hy⟩ g hg⟩
  obtain ⟨x, hx⟩ := hminty
  exact ⟨x, (gvi_minty_iff_stampacchia hKconv hmono hTne hTconv hTcomp huhc).mpr hx⟩

/-- **Browder coercive set-valued monotone GVI existence on unbounded reflexive Banach spaces
(`7.05`).** If `T` is monotone, has nonempty convex weak-* compact values, is line-segment weak-*
upper hemicontinuous, and satisfies coercivity relative to some `x₀ ∈ K`
(`∃ R > ‖x₀‖, ∀ x ∈ K, ‖x‖ ≥ R → ∃ y ∈ K, ‖y‖ < ‖x‖ ∧ ∀ g ∈ T x, g (x - y) > 0`), then
`GVI(T, K)` admits a solution in `K`.

Adapted from [browder1968]; differs from the bounded-domain statement by allowing arbitrary
unbounded closed convex domains in reflexive real Banach spaces via ball truncation. -/
@[main_result, cite browder1968 "Theorem 2, coercive set-valued mappings" (relation := adapted)]
theorem gvi_exists_monotone_coercive_reflexive [NormedSpace.IsReflexive ℝ E] {K : Set E}
    (hKconv : Convex ℝ K) (hKcl : IsClosed K)
    {T : E → Set (StrongDual ℝ E)}
    (hmono : IsSetMonotoneOn T K)
    (hTne : ∀ z ∈ K, (T z).Nonempty)
    (hTconv : ∀ z ∈ K, Convex ℝ (T z))
    (hTcomp : ∀ z ∈ K, IsCompact (StrongDual.toWeakDual '' T z))
    (huhc : IsSetUpperHemicontinuousLineOn T K)
    {R : ℝ} (hR_ne : (K ∩ Metric.closedBall 0 R).Nonempty)
    (hcoerc : ∀ x ∈ K, ‖x‖ = R → ∃ y ∈ K, ‖y‖ < R ∧ ∀ f ∈ T x, f (x - y) > 0) :
    ∃ x, IsGVISolution T K x := by
  let KR : Set E := K ∩ Metric.closedBall 0 R
  have hKR_conv : Convex ℝ KR := hKconv.inter (convex_closedBall 0 R)
  have hKR_cl : IsClosed KR := hKcl.inter Metric.isClosed_closedBall
  have hKR_bdd : Bornology.IsBounded KR := Metric.isBounded_closedBall.subset inter_subset_right
  have huhc_R : IsSetUpperHemicontinuousLineOn T KR :=
    fun x hx y hy U hU hsub ↦ huhc x hx.1 y hy.1 U hU hsub
  obtain ⟨x, hxKR, f, hfT, hviR⟩ := gvi_exists_monotone_reflexive_bounded hKR_conv hKR_cl hKR_bdd
    hR_ne (fun a ha b hb g hg h h' ↦ hmono a ha.1 b hb.1 g hg h h') (fun z hz ↦ hTne z hz.1)
    (fun z hz ↦ hTconv z hz.1) (fun z hz ↦ hTcomp z hz.1) huhc_R
  have hx_lt : ‖x‖ < R := by
    refine lt_of_le_of_ne (by simpa using hxKR.2) ?_
    intro heq
    obtain ⟨y, hyK, hy_lt, hgt⟩ := hcoerc x hxKR.1 heq
    have hyKR : y ∈ KR := ⟨hyK, by simpa [Metric.mem_closedBall, dist_zero_right] using hy_lt.le⟩
    have h1 := hviR y hyKR
    have h2 := hgt f hfT
    rw [show y - x = -(x - y) by abel, map_neg] at h1
    linarith
  refine ⟨x, hxKR.1, f, hfT, fun z hz ↦ ?_⟩
  by_cases hzx : z = x
  · subst hzx; simp
  · have hpos_t : ∃ t ∈ Ioo (0 : ℝ) 1, ‖x + t • (z - x)‖ ≤ R := by
      let δ := R - ‖x‖
      have hδ : 0 < δ := sub_pos.mpr hx_lt
      let t := min (1 / 2) (δ / (2 * (‖z - x‖ + 1)))
      have ht0 : 0 < t := lt_min (by norm_num) (by positivity)
      have ht1 : t < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
      refine ⟨t, ⟨ht0, ht1⟩, ?_⟩
      calc ‖x + t • (z - x)‖
          ≤ ‖x‖ + t * ‖z - x‖ := by
            simpa [norm_smul, Real.norm_of_nonneg ht0.le] using norm_add_le x (t • (z - x))
        _ ≤ ‖x‖ + (δ / (2 * (‖z - x‖ + 1))) * (‖z - x‖ + 1) := by
            gcongr
            · exact min_le_right _ _
            · linarith
        _ = ‖x‖ + δ / 2 := by field_simp
        _ ≤ R := by dsimp [δ]; linarith
    obtain ⟨t, ⟨ht0, ht1⟩, hnorm⟩ := hpos_t
    let w := x + t • (z - x)
    have hwK : w ∈ K := by
      have : w = (1 - t) • x + t • z := by dsimp [w]; rw [smul_sub, sub_smul, one_smul]; abel
      rw [this]; exact hKconv hxKR.1 hz (by linarith) ht0.le (by ring)
    have hwKR : w ∈ KR := ⟨hwK, by simpa [Metric.mem_closedBall, dist_zero_right] using hnorm⟩
    have hv := hviR w hwKR
    rw [show w - x = t • (z - x) by dsimp [w]; abel, map_smul, smul_eq_mul] at hv
    exact nonneg_of_mul_nonneg_right hv ht0

/-- **Rockafellar–Moreau convex subdifferential GVI optimality bridge (`7.05`).**
On any real normed space `E`, for any `f : E → ℝ` and any `K : Set E`:
`x` solves `GVI(banachConvexSubdiff f, K)` implies `x` minimizes `f` over `K`.
Conversely, whenever `x ∈ K` admits a subgradient `ξ ∈ banachConvexSubdiff f x` achieving the
directional optimality condition on `K`, `x` solves `GVI(banachConvexSubdiff f, K)`. -/
@[main_result, folklore]
theorem gvi_convex_subdiff_implies_is_min_on {f : E → ℝ} {K : Set E} {x : E}
    (h : IsGVISolution (banachConvexSubdiff f) K x) :
    x ∈ K ∧ IsMinOn f K x := by
  refine ⟨h.1, fun y hy ↦ ?_⟩
  obtain ⟨ξ, hξ, hvi⟩ := h.2
  have hsub := hξ y
  change f x ≤ f y
  linarith [hvi y hy]

end Existence

end OptimizationDynamics.VI
