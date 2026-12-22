/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.WeakStarLimitingCalculus
public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeConstraints
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Prox.ClarkeConvex

/-!
# Optimization and Nonconvex Subdifferential Inclusions Bridge (`26.01`)

Upgrades the `26.01` bridge (`OptimizationDynamics/Prox/Convex.lean` and
`SubdifferentialCalculus.lean`) from convex global Fermat/KKT inclusions to general nonconvex
regular, norm-limiting, weak-star limiting, and Clarke subdifferential inclusions across
arbitrary real normed, Banach, and separable Hilbert spaces (`[mordukhovich2006]`, `[clarke1990]`):

* **`nonconvex_constrained_fermat_inclusions`**: on an arbitrary real normed space `E`, a local
  minimizer of `φ : E → EReal` on `S ⊆ E` satisfies
  `0 ∈ ∂̂(φ + δ_S)(x₀) ⊆ ∂(φ + δ_S)(x₀) ⊆ ∂_w*(φ + δ_S)(x₀)`, with exact global equivalence for
  convex-epigraph objectives over convex constraint sets.
* **`nonconvex_constrained_inclusion_hilbert`**: on any separable real Hilbert space `H`, a local
  minimizer of a locally Lipschitz `f : H → ℝ` on a closed (possibly nonconvex) set `S ⊆ H`
  satisfies both `0 ∈ ∂_w* f(x₀) + N_w*(S; x₀)` and `0 ∈ ∂_C f(x₀) + N_C(S; x₀)`.
* **`nonconvex_clarke_kkt_inclusion_bridge`**: on any real normed space `E`, finite-family locally
  Lipschitz inequality constraints `g i x ≤ 0` over an arbitrary (possibly nonconvex, nonclosed)
  base set `Ω` yield exact Clarke KKT inclusions under Mangasarian–Fromovitz constraint
  qualification, and when `Ω` is convex all four normal cones (`N̂`, `N`, `N_w*`, `N_C`) coincide.
* **`convex_subdifferential_all_inclusions_iff`**: on any real Hilbert space `H` (without
  completeness or finite dimensionality), for globally convex `f : H → ℝ` continuous at `x`,
  `subdifferentialOn f univ x`, `frechetSubdiff`, `limitingSubdiff`, `weakStarLimitingSubdiff`,
  and `clarkeSubdiff` all agree via `innerSL ℝ`, yielding exact global-minimum iff equivalences.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace Pointwise
open OptimizationDynamics.VariationalAnalysis

namespace OptimizationDynamics.Prox

section NormedBridges

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma convex_epigraph_add_indicator {φ : E → EReal} {S : Set E}
    (hφ : Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)}) (hS : Convex ℝ S) :
    Convex ℝ {p : E × ℝ | φ p.1 + Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) p.1 ≤ (p.2 : EReal)} := by
  rintro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  have hmem_of : ∀ {z : E} {t : ℝ},
      φ z + Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) z ≤ (t : EReal) →
        φ z ≤ (t : EReal) ∧ (z ∈ S ∨ φ z = ⊥) := by
    intro z t hzt
    by_cases hz : z ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hz), add_zero] at hzt
      exact ⟨hzt, Or.inl hz⟩
    · simp only [Set.indicator_of_mem (Set.mem_compl hz)] at hzt
      by_cases hbot : φ z = ⊥
      · exact ⟨by simp [hbot], Or.inr hbot⟩
      · have htop : φ z + ⊤ = ⊤ := EReal.add_top_of_ne_bot hbot
        rw [htop] at hzt
        exact absurd (top_le_iff.mp hzt) (EReal.coe_ne_top t)
  obtain ⟨hx_le, hx_s⟩ := hmem_of hxr
  obtain ⟨hy_le, hy_s⟩ := hmem_of hys
  have hconv_le : φ (a • x + b • y) ≤ ((a * r + b * s : ℝ) : EReal) := by
    have := hφ hx_le hy_le ha hb hab
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
  change φ (a • x + b • y) + Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) (a • x + b • y) ≤
    ((a * r + b * s : ℝ) : EReal)
  by_cases hxy : a • x + b • y ∈ S
  · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxy), add_zero]; exact hconv_le
  · rcases hx_s with hxS | hxBot
    · rcases hy_s with hyS | hyBot
      · exact absurd (hS hxS hyS ha hb hab) hxy
      · rcases eq_or_lt_of_le hb with rfl | hbpos
        · have : a = 1 := by linarith
          subst this
          simp only [one_smul, zero_smul, add_zero] at hxy
          exact absurd hxS hxy
        · have hbot_ab : φ (a • x + b • y) = ⊥ := by
            by_contra hne
            have hle_t : ∀ t : ℝ, φ (a • x + b • y) ≤ ((a * r + b * t : ℝ) : EReal) := fun t ↦ by
              have ht : (y, t) ∈ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by simp [hyBot]
              have := hφ hx_le ht ha hb hab
              simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
            let c : ℝ := (φ (a • x + b • y)).toReal
            have htop_ne : φ (a • x + b • y) ≠ ⊤ := fun htop ↦ by
              have := hle_t 0; rw [htop] at this; exact EReal.coe_ne_top _ (top_le_iff.mp this)
            have hcoe : ((c : ℝ) : EReal) = φ (a • x + b • y) := EReal.coe_toReal htop_ne hne
            have hreal : ∀ t : ℝ, c ≤ a * r + b * t := fun t ↦ by
              have := hle_t t; rw [← hcoe, EReal.coe_le_coe_iff] at this; exact this
            have := hreal ((c - a * r - 1) / b)
            have hsimp : a * r + b * ((c - a * r - 1) / b) = c - 1 := by
              field_simp [hbpos.ne']; ring
            linarith
          simp [hbot_ab]
    · rcases eq_or_lt_of_le ha with rfl | hapos
      · have : b = 1 := by linarith
        subst this
        rcases hy_s with hyS | hyBot
        · simp only [zero_smul, one_smul, zero_add] at hxy
          exact absurd hyS hxy
        · simp [hyBot]
      · have hbot_ab : φ (a • x + b • y) = ⊥ := by
          by_contra hne
          have hle_t : ∀ t : ℝ, φ (a • x + b • y) ≤ ((a * t + b * s : ℝ) : EReal) := fun t ↦ by
            have ht : (x, t) ∈ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} := by simp [hxBot]
            have := hφ ht hy_le ha hb hab
            simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using this
          let c : ℝ := (φ (a • x + b • y)).toReal
          have htop_ne : φ (a • x + b • y) ≠ ⊤ := fun htop ↦ by
            have := hle_t 0; rw [htop] at this; exact EReal.coe_ne_top _ (top_le_iff.mp this)
          have hcoe : ((c : ℝ) : EReal) = φ (a • x + b • y) := EReal.coe_toReal htop_ne hne
          have hreal : ∀ t : ℝ, c ≤ a * t + b * s := fun t ↦ by
            have := hle_t t; rw [← hcoe, EReal.coe_le_coe_iff] at this; exact this
          have := hreal ((c - b * s - 1) / a)
          have hsimp : a * ((c - b * s - 1) / a) + b * s = c - 1 := by
            field_simp [hapos.ne']; ring
          linarith
        simp [hbot_ab]

/-- **Constrained nonconvex Fermat inclusions and convex equivalence (`26.01`,
`[mordukhovich2006]`).** On an arbitrary real normed space `E` (without completeness or finite
dimensionality):
1. Any finite-valued local minimizer `x₀ ∈ S` of `φ : E → EReal` on `S ⊆ E` satisfies
   `0 ∈ frechetSubdiff (φ + δ_S) x₀`, `0 ∈ limitingSubdiff (φ + δ_S) x₀`, and
   `0 ∈ weakStarLimitingSubdiff (φ + δ_S) x₀`.
2. When `φ` has a convex real epigraph and `S` is convex, global optimality `IsMinOn φ S x₀` is
   equivalent to each of the three inclusions.

This formalization differs from `[mordukhovich2006]` Proposition 1.114 by working with the
norm-limiting and sequential weak-star limiting subdifferentials over `Set.indicator` on
arbitrary real normed spaces. -/
@[main_result, cite mordukhovich2006 "Proposition 1.114, constrained Fermat rule"
  (relation := adapted)]
theorem nonconvex_constrained_fermat_inclusions {φ : E → EReal} {S : Set E} {x₀ : E}
    (hx₀ : x₀ ∈ S) (hφ_bot : ∀ y, φ y ≠ ⊥) (htop : φ x₀ ≠ ⊤) :
    let ψ : E → EReal := fun y ↦ φ y + Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) y
    (IsLocalMinOn φ S x₀ →
      (0 : StrongDual ℝ E) ∈ frechetSubdiff ψ x₀ ∧
      (0 : StrongDual ℝ E) ∈ limitingSubdiff ψ x₀ ∧
      (0 : StrongDual ℝ E) ∈ weakStarLimitingSubdiff ψ x₀) ∧
    (Convex ℝ {p : E × ℝ | φ p.1 ≤ (p.2 : EReal)} → Convex ℝ S →
      (IsMinOn φ S x₀ ↔ (0 : StrongDual ℝ E) ∈ frechetSubdiff ψ x₀) ∧
      (IsMinOn φ S x₀ ↔ (0 : StrongDual ℝ E) ∈ limitingSubdiff ψ x₀)) := by
  intro ψ
  have hbot : φ x₀ ≠ ⊥ := hφ_bot x₀
  have hψ_eq : ψ x₀ = φ x₀ := by
    simp [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀)]
  have hψ_bot : ψ x₀ ≠ ⊥ := hψ_eq ▸ hbot
  have hψ_top : ψ x₀ ≠ ⊤ := hψ_eq ▸ htop
  refine ⟨fun hmin ↦ ?_, fun hφ_conv hS_conv ↦ ?_⟩
  · have hloc : IsLocalMin ψ x₀ := by
      rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
      rw [IsLocalMin, IsMinFilter]
      filter_upwards [hmin] with y hy
      rw [hψ_eq]
      by_cases hyS : y ∈ S
      · simpa [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS)] using hy hyS
      · simp [ψ, Set.indicator_of_mem (Set.mem_compl hyS), EReal.add_top_of_ne_bot (hφ_bot y)]
    have hfr : (0 : StrongDual ℝ E) ∈ frechetSubdiff ψ x₀ :=
      zero_mem_frechetSubdiff_of_isLocalMin hψ_bot hψ_top hloc
    have hlim : (0 : StrongDual ℝ E) ∈ limitingSubdiff ψ x₀ :=
      frechetSubdiff_subset_limitingSubdiff ψ x₀ hfr
    exact ⟨hfr, hlim, limitingSubdiff_subset_weakStarLimitingSubdiff ψ x₀ hlim⟩
  · have hconv : Convex ℝ {p : E × ℝ | ψ p.1 ≤ (p.2 : EReal)} :=
      convex_epigraph_add_indicator hφ_conv hS_conv
    have hiff_fr : IsMinOn φ S x₀ ↔ (0 : StrongDual ℝ E) ∈ frechetSubdiff ψ x₀ := by
      rw [mem_frechetSubdiff_iff_of_convex_epigraph hconv]
      constructor
      · intro hmin
        refine ⟨hψ_bot, hψ_top, fun y ↦ ?_⟩
        simp only [zero_apply, add_zero, hψ_eq, EReal.coe_toReal htop hbot]
        by_cases hyS : y ∈ S
        · simpa [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS)] using hmin hyS
        · simp [ψ, Set.indicator_of_mem (Set.mem_compl hyS), EReal.add_top_of_ne_bot (hφ_bot y)]
      · rintro ⟨_, _, hle⟩ y hyS
        have := hle y
        simp only [zero_apply, add_zero, hψ_eq, EReal.coe_toReal htop hbot,
          ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS)] at this
        exact this
    have hlim_eq : limitingSubdiff ψ x₀ = frechetSubdiff ψ x₀ :=
      limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph hconv
    exact ⟨hiff_fr, by rwa [hlim_eq]⟩

/-- **Finite-family Clarke KKT inclusion bridge (`26.01`, `[clarke1990]`).**
On an arbitrary real normed space `E` (without completeness, convexity, or closedness of `Ω`),
at a feasible local minimizer `x₀ ∈ Ω ∩ {y | ∀ i ∈ s, g i y ≤ 0}` satisfying the Clarke
Mangasarian–Fromovitz constraint qualification (one common tangent direction in
`distClarkeTangentCone Ω x₀` strictly decreasing every active inequality), there exist
`ξ ∈ clarkeSubdiff f x₀`, `ν ∈ dualClarkeNormalCone Ω x₀`, multipliers `μ i ≥ 0`, and
`z i ∈ clarkeSubdiff (g i) x₀` with complementary slackness `μ i * g i x₀ = 0` and
`ξ + ν + ∑ i ∈ s, μ i • z i = 0`. Moreover, whenever `Ω` is convex, `ν` lies in all four
coinciding normal cones (`frechetNormalCone`, `limitingNormalCone`, `weakStarLimitingNormalCone`,
and `dualClarkeNormalCone`).

This formalization differs from `[clarke1990]` Theorem 6.1.1 by deriving the inclusion directly
from `exists_clarke_kkt_finset_of_isLocalMinOn` and uniting the four normal cones in the convex
case on arbitrary real normed spaces. -/
@[main_result, cite clarke1990 "Theorem 6.1.1, nonsmooth KKT multiplier rule"
  (relation := adapted)]
theorem nonconvex_clarke_kkt_inclusion_bridge {ι : Type*} (s : Finset ι)
    {Ω : Set E} {f : E → ℝ} {g : ι → E → ℝ} {x₀ : E}
    (hx₀ : x₀ ∈ Ω) (hxg : ∀ i ∈ s, g i x₀ ≤ 0) (hf : IsLocallyLipschitzAt f x₀)
    (hg : ∀ i ∈ s, IsLocallyLipschitzAt (g i) x₀)
    (hmin : IsLocalMinOn f (Ω ∩ {y : E | ∀ i ∈ s, g i y ≤ 0}) x₀)
    (hCQ : (∃ i ∈ s, g i x₀ = 0) → ∃ d ∈ distClarkeTangentCone Ω x₀,
      ∀ i ∈ s, g i x₀ = 0 → clarkeDirDeriv (g i) x₀ d < 0) :
    ∃ ξ ∈ clarkeSubdiff f x₀, ∃ ν ∈ dualClarkeNormalCone Ω x₀,
      ∃ (μ : ι → ℝ) (z : ι → StrongDual ℝ E),
        (∀ i ∈ s, z i ∈ clarkeSubdiff (g i) x₀) ∧
        (∀ i ∈ s, 0 ≤ μ i) ∧ (∀ i ∈ s, μ i * g i x₀ = 0) ∧
        ξ + ν + ∑ i ∈ s, μ i • z i = 0 ∧
        (Convex ℝ Ω →
          ν ∈ frechetNormalCone Ω x₀ ∧
          ν ∈ limitingNormalCone Ω x₀ ∧
          ν ∈ weakStarLimitingNormalCone Ω x₀) := by
  obtain ⟨ξ, hξ, ν, hν, μ, z, hz, hμ, hcomp, hstat⟩ :=
    exists_clarke_kkt_finset_of_isLocalMinOn s hx₀ hxg hf hg hmin hCQ
  refine ⟨ξ, hξ, ν, hν, μ, z, hz, hμ, hcomp, hstat, fun hΩ ↦ ?_⟩
  have hfr : ν ∈ frechetNormalCone Ω x₀ :=
    (mem_frechetNormalCone_iff_of_convex hΩ hx₀).mpr
      ((mem_dualClarkeNormalCone_iff_of_convex hΩ hx₀).mp hν)
  have hlim : ν ∈ limitingNormalCone Ω x₀ := frechetNormalCone_subset_limitingNormalCone Ω x₀ hfr
  exact ⟨hfr, hlim, limitingNormalCone_subset_weakStarLimitingNormalCone Ω x₀ hlim⟩

end NormedBridges

section HilbertBridges

/-- **Nonconvex constrained Mordukhovich and Clarke inclusions on separable Hilbert spaces
(`26.01`, `[mordukhovich2006]`, `[clarke1990]`).**
On any separable complete real Hilbert space `H` (without finite dimensionality), if `f : H → ℝ`
is locally Lipschitz at `x₀ ∈ S`, `S ⊆ H` is closed (possibly nonconvex), and `x₀` is a local
minimizer of `f` on `S`, then:
1. `0 ∈ weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x₀ + weakStarLimitingNormalCone S x₀`,
2. `0 ∈ clarkeSubdiff f x₀ + dualClarkeNormalCone S x₀`.

This formalization differs from `[mordukhovich2006]` Theorem 3.36 / Proposition 5.1 by combining
the sequential weak-star limiting sum rule with the exact-penalty Clarke normal inclusion on
separable complete real Hilbert spaces. -/
@[main_result, cite mordukhovich2006 "Theorem 3.36, constrained limiting inclusion"
  (relation := adapted)]
theorem nonconvex_constrained_inclusion_hilbert {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    {f : H → ℝ} {S : Set H} {x₀ : H}
    (hS : IsClosed S) (hx₀ : x₀ ∈ S) (hf : IsLocallyLipschitzAt f x₀)
    (hmin : IsLocalMinOn f S x₀) :
    (0 : StrongDual ℝ H) ∈
      weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x₀ + weakStarLimitingNormalCone S x₀ ∧
    (0 : StrongDual ℝ H) ∈ clarkeSubdiff f x₀ + dualClarkeNormalCone S x₀ := by
  let ψ : H → EReal := fun y ↦ (f y : EReal) + Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) y
  have hloc : IsLocalMin ψ x₀ := by
    rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
    rw [IsLocalMin, IsMinFilter]
    filter_upwards [hmin] with y hy
    simp only [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀), add_zero]
    by_cases hyS : y ∈ S
    · simp only [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS), add_zero]
      exact EReal.coe_le_coe_iff.mpr (hy hyS)
    · simp [Set.indicator_of_mem (Set.mem_compl hyS), EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  have hbot_x : ψ x₀ ≠ ⊥ := by
    simp [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀)]
  have htop_x : ψ x₀ ≠ ⊤ := by
    simp [ψ, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hx₀)]
  have h0_ws : (0 : StrongDual ℝ H) ∈ weakStarLimitingSubdiff ψ x₀ :=
    limitingSubdiff_subset_weakStarLimitingSubdiff ψ x₀
      (frechetSubdiff_subset_limitingSubdiff ψ x₀
        (zero_mem_frechetSubdiff_of_isLocalMin hbot_x htop_x hloc))
  have hφ_lsc : LowerSemicontinuous (Sᶜ.indicator fun _ ↦ (⊤ : EReal)) := by
    intro x a ha
    by_cases hxS : x ∈ S
    · have : (0 : EReal) > a := by
        simpa [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hxS)] using ha
      refine Eventually.of_forall fun y ↦ lt_of_lt_of_le this ?_
      by_cases hyS : y ∈ S
      · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS)]
      · simp [Set.indicator_of_mem (Set.mem_compl hyS)]
    · filter_upwards [hS.isOpen_compl.mem_nhds hxS] with y hy
      simpa [Set.indicator_of_mem hy, Set.indicator_of_mem (Set.mem_compl hxS)] using ha
  have hφ_bot : ∀ y : H, Sᶜ.indicator (fun _ ↦ (⊤ : EReal)) y ≠ ⊥ := fun y ↦ by
    by_cases hyS : y ∈ S
    · simp [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hyS)]
    · simp [Set.indicator_of_mem (Set.mem_compl hyS)]
  have hsum := weakStarLimitingSubdiff_add_subset hf hφ_lsc hφ_bot h0_ws
  obtain ⟨ξ, hξ, η, hη, hzero⟩ := hsum
  have hηN : η ∈ weakStarLimitingNormalCone S x₀ :=
    (mem_weakStarLimitingSubdiff_indicator_iff_of_isClosed hS).mp hη
  exact ⟨⟨ξ, hξ, η, hηN, hzero⟩,
    zero_mem_clarkeSubdiff_add_dualClarkeNormalCone_of_isLocalMinOn hx₀ hf hmin⟩

/-- **Complete convex subdifferential inclusion agreement bridge (`26.01`, `[clarke1990]`,
`[mordukhovich2006]`).**
On an arbitrary real Hilbert space `H` (no completeness or finite dimensionality), for any
globally convex function `f : H → ℝ` continuous at `x`, the library's Hilbert-space
subdifferential `subdifferentialOn f univ x` agrees via `innerSL ℝ` with all four generalized
subdifferentials (`frechetSubdiff`, `limitingSubdiff`, `weakStarLimitingSubdiff`, and
`clarkeSubdiff`), and global optimality `IsMinOn f univ x` is equivalent to `0` lying in any of
them.

This formalization differs from `[clarke1990]` Proposition 2.2.7 by linking the library's
`subdifferentialOn` simultaneously to the regular, norm-limiting, weak-star limiting, and
Clarke subdifferentials without completeness. -/
@[main_result, cite clarke1990 "Proposition 2.2.7, convex subdifferential coincidence"
  (relation := adapted)]
theorem convex_subdifferential_all_inclusions_iff {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {f : H → ℝ} {x v : H}
    (hf : ConvexOn ℝ univ f) (hcont : ContinuousAt f x) :
    ((v ∈ subdifferentialOn f univ x ↔
        innerSL ℝ v ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x) ∧
     (v ∈ subdifferentialOn f univ x ↔
        innerSL ℝ v ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x) ∧
     (v ∈ subdifferentialOn f univ x ↔
        innerSL ℝ v ∈ weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x) ∧
     (v ∈ subdifferentialOn f univ x ↔ innerSL ℝ v ∈ clarkeSubdiff f x)) ∧
    ((IsMinOn f univ x ↔ (0 : H) ∈ subdifferentialOn f univ x) ∧
     (IsMinOn f univ x ↔ (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x) ∧
     (IsMinOn f univ x ↔ (0 : StrongDual ℝ H) ∈ clarkeSubdiff f x)) := by
  have hepi : Convex ℝ {p : H × ℝ | (f p.1 : EReal) ≤ (p.2 : EReal)} := by
    rintro ⟨a, r⟩ har ⟨b, s⟩ hbs t u ht hu htu
    change (f (t • a + u • b) : EReal) ≤ ((t * r + u * s : ℝ) : EReal)
    have h1 : f (t • a + u • b) ≤ t * f a + u * f b := by
      simpa only [smul_eq_mul] using hf.2 (mem_univ a) (mem_univ b) ht hu htu
    have h2 : f a ≤ r := EReal.coe_le_coe_iff.mp har
    have h3 : f b ≤ s := EReal.coe_le_coe_iff.mp hbs
    exact EReal.coe_le_coe_iff.mpr (by nlinarith)
  have hcl : v ∈ subdifferentialOn f univ x ↔ innerSL ℝ v ∈ clarkeSubdiff f x :=
    mem_subdifferentialOn_univ_iff_mem_clarkeSubdiff hf hcont
  have hfr : v ∈ subdifferentialOn f univ x ↔
      innerSL ℝ v ∈ frechetSubdiff (fun y ↦ (f y : EReal)) x := by
    rw [mem_frechetSubdiff_iff_of_convex_epigraph hepi]
    simp only [subdifferentialOn, mem_ofPred_eq, mem_univ, true_and, forall_true_left,
      EReal.toReal_coe, EReal.coe_le_coe_iff, innerSL_apply_apply]
    exact ⟨fun h ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, h⟩, fun h ↦ h.2.2⟩
  have hlim : v ∈ subdifferentialOn f univ x ↔
      innerSL ℝ v ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x := by
    rw [limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph hepi]; exact hfr
  have hws : v ∈ subdifferentialOn f univ x ↔
      innerSL ℝ v ∈ weakStarLimitingSubdiff (fun y ↦ (f y : EReal)) x :=
    ⟨fun hv ↦ limitingSubdiff_subset_weakStarLimitingSubdiff _ _ (hlim.mp hv),
     fun hv ↦ hcl.mpr (weakStarLimitingSubdiff_subset_clarkeSubdiff f x hv)⟩
  have hmin0 : IsMinOn f univ x ↔ (0 : H) ∈ subdifferentialOn f univ x := by
    simp [IsMinOn, IsMinFilter, subdifferentialOn, inner_zero_left]
  have hmin_lim : IsMinOn f univ x ↔
      (0 : StrongDual ℝ H) ∈ limitingSubdiff (fun y ↦ (f y : EReal)) x := by
    rw [hmin0]
    have h0eq : (0 : StrongDual ℝ H) = innerSL ℝ (0 : H) := by simp
    rw [h0eq]
    rw [limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph hepi,
      mem_frechetSubdiff_iff_of_convex_epigraph hepi]
    simp only [subdifferentialOn, mem_ofPred_eq, mem_univ, true_and, forall_true_left,
      EReal.toReal_coe, EReal.coe_le_coe_iff, innerSL_apply_apply]
    exact ⟨fun h ↦ ⟨EReal.coe_ne_bot _, EReal.coe_ne_top _, h⟩, fun h ↦ h.2.2⟩
  have hmin_cl : IsMinOn f univ x ↔ (0 : StrongDual ℝ H) ∈ clarkeSubdiff f x := by
    rw [hmin0]
    have h0eq : (0 : StrongDual ℝ H) = innerSL ℝ (0 : H) := by simp
    rw [h0eq]
    exact mem_subdifferentialOn_univ_iff_mem_clarkeSubdiff hf hcont
  exact ⟨⟨hfr, hlim, hws, hcl⟩, ⟨hmin0, hmin_lim, hmin_cl⟩⟩

end HilbertBridges

end OptimizationDynamics.Prox
