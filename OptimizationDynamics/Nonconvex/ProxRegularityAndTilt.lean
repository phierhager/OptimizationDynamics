/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.MetricRegularityCoderivative
public import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Nonconvex.SecondOrderStationarity
import OptimizationDynamics.Prox.Existence
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.Calculus.LimitingSubdiff
import OptimizationDynamics.Prox.Nonconvex

/-!
# Prox-Regularity, Second-Order Subdifferentials, and Tilt Stability

Formalizes local prox-regularity (Poliquin–Rockafellar), Mordukhovich second-order
subdifferentials, uniform quadratic growth, and tilt stability (Drusvyatskiy–Lewis) on real
Hilbert spaces, reusing the repository's `limitingSubdiff`, `frechetCoderivative`,
`limitingCoderivative`, `IsWeaklyConvexOn`, `weakSubdifferentialOn`, `taylor_second_order_lower`,
`proximalPoints_nonempty`, and `CalmnessAndErrorBounds` APIs:

- `IsProxRegularAt` (`f`-attentive quadratic minorization of the limiting subdifferential).
- `isProxRegularAt_of_isWeaklyConvexOn`: exact bridge from global `ρ`-weak convexity.
- `isProxRegularAt_subdiff_hypomonotone`: local `ρ`-hypomonotonicity of the `f`-attentive
  subdifferential localization.
- `isProxRegularAt_prox_lipschitz`: local single-valuedness and `(1 - γ * ρ)⁻¹`-Lipschitz
  stability of proximal points for `γ * ρ < 1` (reusing
  `innerSL_mem_limitingSubdiff_of_mem_proximalPoints`).
- `subdiffMap`, `frechetSecondOrderSubdiff`, `secondOrderSubdiff`, and the coderivative
  regularity bound `norm_le_of_mem_secondOrderSubdiff_of_metricRegular` (reusing
  `mordukhovich_coderivative_necessary`).
- `IsTiltStableLocalMinAt`, `HasUniformQuadraticGrowthAt`, and the **Drusvyatskiy–Lewis
  equivalence** (`uniformQuadraticGrowth_implies_tiltStable` and
  `tiltStable_implies_uniformQuadraticGrowth`) with sharp inverse moduli `c⁻¹` / `κ⁻¹` on
  arbitrary real Hilbert spaces.
- `tiltStable_implies_subdiff_subregular_calm`: tilt stability implies strong metric
  subregularity and calmness of the localized subdifferential inverse at `(x₀, 0)` with
  modulus `κ`.
- `tiltStable_of_stronglyConvex_c2`: unconstrained `C²` positive-definite Hessian implies
  uniform quadratic growth (`m / 2`) and tilt stability (`2 / m`) on arbitrary complete real
  Hilbert spaces.
-/

@[expose] public section

open Filter Metric Set Topology OptimizationDynamics.ConvexAnalysis
  OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section ProxRegularity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The Hilbert-space representation `∂f(x) := {v ∈ H | innerSL ℝ v ∈ limitingSubdiff f x}` of
the limiting subdifferential. -/
def subdiffMap (f : H → EReal) (x : H) : Set H :=
  {v : H | innerSL ℝ v ∈ limitingSubdiff f x}

/-- *Prox-regularity* of `f : H → EReal` at `x₀` for `v₀ ∈ ∂f(x₀)` with parameters `ρ ≥ 0` and
`ε > 0` (Poliquin–Rockafellar): on the `f`-attentive `ε`-localization around `(x₀, v₀)`, every
limiting subgradient supports `f` up to the quadratic error `-(ρ / 2) * ‖x' - x‖ ^ 2`. -/
def IsProxRegularAt (f : H → EReal) (x₀ v₀ : H) (ρ ε : ℝ) : Prop :=
  0 ≤ ρ ∧ 0 < ε ∧ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
  v₀ ∈ subdiffMap f x₀ ∧
  ∀ x x' v : H, ‖x - x₀‖ < ε → ‖x' - x₀‖ < ε → ‖v - v₀‖ < ε →
    f x ≠ ⊥ → f x ≠ ⊤ → |(f x).toReal - (f x₀).toReal| < ε →
    v ∈ subdiffMap f x →
    f x + ((⟪v, x' - x⟫_ℝ - (ρ / 2) * ‖x' - x‖ ^ 2 : ℝ) : EReal) ≤ f x'

private lemma mem_subdifferentialOn_univ_of_mem_frechetSubdiff_convexOn
    {h : H → ℝ} {x u : H} (hh : ConvexOn ℝ univ h)
    (hu : innerSL ℝ u ∈ frechetSubdiff (fun z ↦ (h z : EReal)) x) :
    u ∈ subdifferentialOn h univ x := by
  refine ⟨mem_univ x, fun y _ ↦ ?_⟩
  by_contra hlt
  push Not at hlt
  let gap : ℝ := h x + ⟪u, y - x⟫_ℝ - h y
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hyx_pos : 0 < ‖y - x‖ := by
    by_contra h0
    have heq : y = x :=
      sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (not_lt.mp h0) (norm_nonneg _)))
    subst heq; simp [gap] at hgap
  let s : ℝ := gap / (2 * ‖y - x‖)
  have hs_pos : 0 < s := by positivity
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.eventually_nhds_iff.mp ((mem_frechetSubdiff_iff.mp hu).2.2 s hs_pos)
  let t : ℝ := min 1 (δ / (2 * ‖y - x‖))
  have ht_pos : 0 < t := lt_min zero_lt_one (by positivity)
  have ht_le1 : t ≤ 1 := min_le_left _ _
  let z : H := (1 - t) • x + t • y
  have hzx : z - x = t • (y - x) := by
    dsimp only [z]; rw [sub_smul, one_smul, smul_sub]; abel
  have hz_ball : dist z x < δ := by
    rw [dist_eq_norm, hzx, norm_smul, Real.norm_of_nonneg ht_pos.le]
    have ht_bd : t * ‖y - x‖ ≤ δ / 2 := by
      calc t * ‖y - x‖ ≤ (δ / (2 * ‖y - x‖)) * ‖y - x‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hyx_pos.le
        _ = δ / 2 := by field_simp [hyx_pos.ne']
    linarith
  have hfr := hδ hz_ball
  simp only [EReal.toReal_coe, innerSL_apply_apply, EReal.coe_le_coe_iff] at hfr
  rw [hzx, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ht_pos.le] at hfr
  have hconv : h z ≤ (1 - t) * h x + t * h y := by
    simpa only [smul_eq_mul] using hh.2 (mem_univ x) (mem_univ y)
      (sub_nonneg.mpr ht_le1) ht_pos.le (sub_add_cancel 1 t)
  have hmul : t * gap ≤ t * (s * ‖y - x‖) := by
    dsimp only [gap]; linarith
  have hle : gap ≤ s * ‖y - x‖ := le_of_mul_le_mul_left hmul ht_pos
  have hhalf : s * ‖y - x‖ = gap / 2 := by dsimp only [s]; field_simp [hyx_pos.ne']
  linarith

private lemma hasFDerivAt_quad_half (ρ : ℝ) (x : H) :
    HasFDerivAt (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) (innerSL ℝ (ρ • x)) x := by
  have hns := (hasStrictFDerivAt_norm_sq x).hasFDerivAt.const_mul (ρ / 2)
  have heq : innerSL ℝ (ρ • x) = (ρ / 2) • (2 • innerSL ℝ x) := by
    ext w
    simp only [smul_apply, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
      innerSL_apply_apply, real_inner_smul_left]
    ring
  rw [heq]
  exact hns

private lemma mem_limitingSubdiff_iff_mem_weakSubdifferentialOn
    {f : H → ℝ} {ρ : ℝ} {x v : H} (hwc : IsWeaklyConvexOn ρ univ f) :
    v ∈ subdiffMap (fun z ↦ (f z : EReal)) x ↔ v ∈ weakSubdifferentialOn ρ f univ x := by
  let h : H → ℝ := fun z ↦ f z + (ρ / 2) * ‖z‖ ^ 2
  have hh_conv : ConvexOn ℝ univ h := hwc
  have hh_eq : (fun z : H ↦ (h z : EReal)) =
      fun z : H ↦ (f z : EReal) + (((ρ / 2) * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; exact EReal.coe_add _ _
  have hshift_clm : innerSL ℝ (v + ρ • x) - innerSL ℝ (ρ • x) = innerSL ℝ v := by
    ext w; simp [innerSL_apply_apply]
  have hadd := mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
    (φ := fun z : H ↦ (f z : EReal)) (g := fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2)
    (g' := innerSL ℝ (ρ • x)) (x := x) (ξ := innerSL ℝ (v + ρ • x))
    (hasFDerivAt_quad_half ρ x)
    (Eventually.of_forall fun z ↦ (hasFDerivAt_quad_half ρ z).differentiableAt)
    (by
      have hfd_eq : fderiv ℝ (fun z : H ↦ (ρ / 2) * ‖z‖ ^ 2) =
          fun z : H ↦ innerSL ℝ (ρ • z) := funext fun z ↦ (hasFDerivAt_quad_half ρ z).fderiv
      rw [hfd_eq]
      have hc : Continuous (fun z : H ↦ innerSL ℝ (ρ • z)) := by fun_prop
      exact hc.continuousAt)
  rw [← hh_eq, hshift_clm] at hadd
  rw [weakSubdifferentialOn_iff_subdifferentialOn]
  change innerSL ℝ v ∈ limitingSubdiff (fun z ↦ (f z : EReal)) x ↔ _
  rw [← hadd]
  have heq_fr : limitingSubdiff (fun z ↦ (h z : EReal)) x =
      frechetSubdiff (fun z ↦ (h z : EReal)) x :=
    limitingSubdiff_eq_frechetSubdiff_of_convex_epigraph
      (by
        have hepi := hh_conv.convex_epigraph
        simpa only [EReal.toReal_coe, EReal.coe_ne_bot, EReal.coe_ne_top,
          not_false_eq_true, and_true, mem_univ, true_and, EReal.coe_le_coe_iff] using hepi)
  rw [heq_fr]
  constructor
  · exact mem_subdifferentialOn_univ_of_mem_frechetSubdiff_convexOn hh_conv
  · intro hsub
    refine mem_frechetSubdiff_of_subgradient (EReal.coe_ne_bot _) (EReal.coe_ne_top _) fun y ↦ ?_
    simp only [EReal.toReal_coe, innerSL_apply_apply, EReal.coe_le_coe_iff]
    exact hsub.2 y (mem_univ y)

/-- **Every globally `ρ`-weakly convex real function is prox-regular** at every point of its
weak subdifferential, for every `ε > 0`.
Adapted from [drusvyatskiy2019]; differs from the cited statement in formalization scope. -/
@[main_result, cite drusvyatskiy2019 "Section 2, weak convexity implies prox-regularity"
  (relation := adapted)]
theorem isProxRegularAt_of_isWeaklyConvexOn {f : H → ℝ} {ρ ε : ℝ} {x₀ v₀ : H}
    (hρ : 0 ≤ ρ) (hε : 0 < ε)
    (hwc : IsWeaklyConvexOn ρ univ f)
    (hv₀ : v₀ ∈ weakSubdifferentialOn ρ f univ x₀) :
    IsProxRegularAt (fun x ↦ (f x : EReal)) x₀ v₀ ρ ε := by
  refine ⟨hρ, hε, EReal.coe_ne_bot _, EReal.coe_ne_top _,
    (mem_limitingSubdiff_iff_mem_weakSubdifferentialOn hwc).mpr hv₀, ?_⟩
  intro x x' v _ _ _ _ _ _ hv
  have hw := (mem_limitingSubdiff_iff_mem_weakSubdifferentialOn hwc).mp hv
  rw [← EReal.coe_add, EReal.coe_le_coe_iff]
  linarith [hw.2 x' (mem_univ x')]

/-- **Local `ρ`-hypomonotonicity of the `f`-attentive subdifferential localization** of a
prox-regular function. -/
@[main_result, folklore]
theorem isProxRegularAt_subdiff_hypomonotone {f : H → EReal} {x₀ v₀ : H} {ρ ε : ℝ}
    (hpr : IsProxRegularAt f x₀ v₀ ρ ε)
    {x₁ x₂ v₁ v₂ : H}
    (hx₁ : ‖x₁ - x₀‖ < ε) (hx₂ : ‖x₂ - x₀‖ < ε)
    (hv₁ : ‖v₁ - v₀‖ < ε) (hv₂ : ‖v₂ - v₀‖ < ε)
    (hf₁_nb : f x₁ ≠ ⊥) (hf₁_nt : f x₁ ≠ ⊤) (hfa₁ : |(f x₁).toReal - (f x₀).toReal| < ε)
    (hf₂_nb : f x₂ ≠ ⊥) (hf₂_nt : f x₂ ≠ ⊤) (hfa₂ : |(f x₂).toReal - (f x₀).toReal| < ε)
    (hm₁ : v₁ ∈ subdiffMap f x₁) (hm₂ : v₂ ∈ subdiffMap f x₂) :
    -ρ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪v₁ - v₂, x₁ - x₂⟫_ℝ := by
  have h1 := hpr.2.2.2.2.2 x₁ x₂ v₁ hx₁ hx₂ hv₁ hf₁_nb hf₁_nt hfa₁ hm₁
  have h2 := hpr.2.2.2.2.2 x₂ x₁ v₂ hx₂ hx₁ hv₂ hf₂_nb hf₂_nt hfa₂ hm₂
  rw [← EReal.coe_toReal hf₁_nt hf₁_nb, ← EReal.coe_toReal hf₂_nt hf₂_nb,
    ← EReal.coe_add, EReal.coe_le_coe_iff] at h1 h2
  rw [norm_sub_rev x₂ x₁] at h1
  rw [show x₂ - x₁ = -(x₁ - x₂) by abel, inner_neg_right] at h1
  rw [inner_sub_left]
  linarith

/-- **Local Lipschitz continuity and single-valuedness of proximal points** of a prox-regular
function for `0 < γ` with `γ * ρ < 1` (Poliquin–Rockafellar), reusing
`Prox.innerSL_mem_limitingSubdiff_of_mem_proximalPoints` from `Prox/Nonconvex.lean`. -/
@[main_result, folklore]
theorem isProxRegularAt_prox_lipschitz {f : H → EReal} {x₀ v₀ : H} {ρ ε γ : ℝ}
    (hpr : IsProxRegularAt f x₀ v₀ ρ ε) (hγ : 0 < γ) (_hγρ : γ * ρ < 1)
    {z₁ z₂ p₁ p₂ : H}
    (hp₁ : p₁ ∈ proximalPoints γ (fun x ↦ (f x).toReal) {x | f x ≠ ⊤} z₁)
    (hp₂ : p₂ ∈ proximalPoints γ (fun x ↦ (f x).toReal) {x | f x ≠ ⊤} z₂)
    (hfb : ∀ x, f x ≠ ⊥)
    (hx₁ : ‖p₁ - x₀‖ < ε) (hx₂ : ‖p₂ - x₀‖ < ε)
    (hv₁ : ‖γ⁻¹ • (z₁ - p₁) - v₀‖ < ε) (hv₂ : ‖γ⁻¹ • (z₂ - p₂) - v₀‖ < ε)
    (hfa₁ : |(f p₁).toReal - (f x₀).toReal| < ε)
    (hfa₂ : |(f p₂).toReal - (f x₀).toReal| < ε) :
    (1 - γ * ρ) * ‖p₁ - p₂‖ ≤ ‖z₁ - z₂‖ := by
  have hm₁ : γ⁻¹ • (z₁ - p₁) ∈ subdiffMap f p₁ := by
    have h := Prox.innerSL_mem_limitingSubdiff_of_mem_proximalPoints (v := 0) hγ hfb
      (by simpa only [smul_zero, sub_zero] using hp₁)
    rw [sub_zero] at h
    exact h
  have hm₂ : γ⁻¹ • (z₂ - p₂) ∈ subdiffMap f p₂ := by
    have h := Prox.innerSL_mem_limitingSubdiff_of_mem_proximalPoints (v := 0) hγ hfb
      (by simpa only [smul_zero, sub_zero] using hp₂)
    rw [sub_zero] at h
    exact h
  have hhypo := isProxRegularAt_subdiff_hypomonotone hpr hx₁ hx₂ hv₁ hv₂
    (hfb p₁) hp₁.1 hfa₁ (hfb p₂) hp₂.1 hfa₂ hm₁ hm₂
  have hdiff : γ⁻¹ • (z₁ - p₁) - γ⁻¹ • (z₂ - p₂) = γ⁻¹ • ((z₁ - z₂) - (p₁ - p₂)) := by
    rw [← smul_sub]; congr 1; abel
  rw [hdiff, real_inner_smul_left, inner_sub_left, real_inner_self_eq_norm_sq] at hhypo
  have hmul : -γ * ρ * ‖p₁ - p₂‖ ^ 2 ≤ ⟪z₁ - z₂, p₁ - p₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2 := by
    have h := mul_le_mul_of_nonneg_left hhypo hγ.le
    have hc : γ * (γ⁻¹ * ⟪z₁ - z₂, p₁ - p₂⟫_ℝ - γ⁻¹ * ‖p₁ - p₂‖ ^ 2) =
        ⟪z₁ - z₂, p₁ - p₂⟫_ℝ - ‖p₁ - p₂‖ ^ 2 := by field_simp [hγ.ne']
    rw [mul_sub] at h
    linarith
  have hcs : ⟪z₁ - z₂, p₁ - p₂⟫_ℝ ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ :=
    (le_abs_self _).trans (abs_real_inner_le_norm _ _)
  have hsq : (1 - γ * ρ) * ‖p₁ - p₂‖ ^ 2 ≤ ‖z₁ - z₂‖ * ‖p₁ - p₂‖ := by linarith
  by_cases heq : p₁ = p₂
  · simp [heq]
  · have hpos : 0 < ‖p₁ - p₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
    exact le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hpos

end ProxRegularity

section SecondOrderSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Mordukhovich *Fréchet second-order subdifferential*
`∂̂²f(x₀, v₀)(y*) := D̂*(∂f)(x₀, v₀)(y*)`. -/
def frechetSecondOrderSubdiff (f : H → EReal) (x₀ v₀ : H)
    (yStar : StrongDual ℝ H) : Set (StrongDual ℝ H) :=
  frechetCoderivative (subdiffMap f) x₀ v₀ yStar

/-- Mordukhovich *limiting second-order subdifferential* `∂²f(x₀, v₀)(y*) := D*(∂f)(x₀, v₀)(y*)`
([mordukhovich2006]). -/
def secondOrderSubdiff (f : H → EReal) (x₀ v₀ : H)
    (yStar : StrongDual ℝ H) : Set (StrongDual ℝ H) :=
  limitingCoderivative (subdiffMap f) x₀ v₀ yStar

theorem frechetSecondOrderSubdiff_subset_secondOrderSubdiff
    (f : H → EReal) (x₀ v₀ : H) (yStar : StrongDual ℝ H) :
    frechetSecondOrderSubdiff f x₀ v₀ yStar ⊆ secondOrderSubdiff f x₀ v₀ yStar :=
  fun _ hx ↦ frechetNormalCone_subset_limitingNormalCone _ _ hx

/-- Coderivative regularity bound for the second-order subdifferential of a function whose
limiting subdifferential is metrically regular at `(x₀, v₀)` (reusing
`mordukhovich_coderivative_necessary` from `Prox/MetricRegularityCoderivative.lean`).
Ref: [mordukhovich2006]. -/
@[main_result, cite mordukhovich2006 "Theorem 1.54, coderivative criterion for ∂f"]
theorem norm_le_of_mem_secondOrderSubdiff_of_metricRegular
    {f : H → EReal} {x₀ v₀ : H} {κ : ℝ} (hκ : 0 < κ)
    (hreg : HasMetricRegularityAt (subdiffMap f) x₀ v₀ κ)
    {yStar xStar : StrongDual ℝ H}
    (hxStar : xStar ∈ secondOrderSubdiff f x₀ v₀ yStar) :
    ‖yStar‖ ≤ κ * ‖xStar‖ :=
  (mordukhovich_coderivative_necessary hκ hreg).2.1 yStar xStar hxStar

end SecondOrderSubdifferential

section TiltStability

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- *Tilt stability of a local minimum* `x₀` of `f : H → EReal` with modulus `κ > 0`
(Poliquin–Rockafellar / Drusvyatskiy–Lewis): on neighborhoods `ball 0 δv × ball x₀ δx`, the
tilted problem `min_{x ∈ ball x₀ δx} (f x - ⟪v, x⟫)` has a unique strict minimizer `M v`
depending `κ`-Lipschitz continuously on `v`, with `M 0 = x₀`. -/
def IsTiltStableLocalMinAt (f : H → EReal) (x₀ : H) (κ : ℝ) : Prop :=
  0 < κ ∧ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
  ∃ δv > 0, ∃ δx > 0, ∃ M : H → H, M 0 = x₀ ∧
    (∀ v ∈ ball (0 : H) δv, M v ∈ ball x₀ δx ∧ f (M v) ≠ ⊥ ∧ f (M v) ≠ ⊤) ∧
    (∀ v₁ ∈ ball (0 : H) δv, ∀ v₂ ∈ ball (0 : H) δv, ‖M v₁ - M v₂‖ ≤ κ * ‖v₁ - v₂‖) ∧
    ∀ v ∈ ball (0 : H) δv, ∀ x ∈ ball x₀ δx, x ≠ M v →
      f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) < f x - ((⟪v, x⟫_ℝ : ℝ) : EReal)

/-- *Uniform quadratic growth* of `f : H → EReal` around `x₀` with modulus `c > 0`
(Drusvyatskiy–Lewis): on neighborhoods `ball 0 δv × ball x₀ δx`, every tilt `v` admits a local
point `x_v ∈ ball x₀ δx` (with `x_0 = x₀`) satisfying
`f x_v - ⟪v, x_v⟫ + (c / 2) * ‖x - x_v‖ ^ 2 ≤ f x - ⟪v, x⟫` for all `x ∈ ball x₀ δx`. -/
def HasUniformQuadraticGrowthAt (f : H → EReal) (x₀ : H) (c : ℝ) : Prop :=
  0 < c ∧ f x₀ ≠ ⊥ ∧ f x₀ ≠ ⊤ ∧
  ∃ δv > 0, ∃ δx > 0, ∀ v ∈ ball (0 : H) δv, ∃ x_v ∈ ball x₀ δx,
    (v = 0 → x_v = x₀) ∧ f x_v ≠ ⊥ ∧ f x_v ≠ ⊤ ∧
    ∀ x ∈ ball x₀ δx,
      f x_v - ((⟪v, x_v⟫_ℝ : ℝ) : EReal) + (((c / 2) * ‖x - x_v‖ ^ 2 : ℝ) : EReal) ≤
        f x - ((⟪v, x⟫_ℝ : ℝ) : EReal)

/-- **Uniform quadratic growth implies tilt stability** with sharp modulus `c⁻¹` on any real
Hilbert space (Drusvyatskiy–Lewis). -/
@[main_result, folklore]
theorem uniformQuadraticGrowth_implies_tiltStable
    {f : H → EReal} {x₀ : H} {c : ℝ}
    (h : HasUniformQuadraticGrowthAt f x₀ c) :
    IsTiltStableLocalMinAt f x₀ c⁻¹ := by
  classical
  obtain ⟨hc, hnb, hnt, δv, hδv, δx, hδx, hqg⟩ := h
  let M : H → H := fun v ↦
    if hv : v ∈ ball (0 : H) δv then (hqg v hv).choose else x₀
  have hM_spec : ∀ v ∈ ball (0 : H) δv,
      M v ∈ ball x₀ δx ∧ (v = 0 → M v = x₀) ∧ f (M v) ≠ ⊥ ∧ f (M v) ≠ ⊤ ∧
      ∀ x ∈ ball x₀ δx,
        f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) + (((c / 2) * ‖x - M v‖ ^ 2 : ℝ) : EReal) ≤
          f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) := by
    intro v hv
    simpa only [M, dite_eq_left hv] using (hqg v hv).choose_spec
  refine ⟨inv_pos.mpr hc, hnb, hnt, δv, hδv, δx, hδx, M,
    (hM_spec 0 (mem_ball_self hδv)).2.1 rfl,
    fun v hv ↦ ⟨(hM_spec v hv).1, (hM_spec v hv).2.2.1, (hM_spec v hv).2.2.2.1⟩, ?_, ?_⟩
  · intro v₁ hv₁ v₂ hv₂
    have hs₁ := hM_spec v₁ hv₁
    have hs₂ := hM_spec v₂ hv₂
    have h1 := hs₁.2.2.2.2 (M v₂) hs₂.1
    have h2 := hs₂.2.2.2.2 (M v₁) hs₁.1
    rw [← EReal.coe_toReal hs₁.2.2.2.1 hs₁.2.2.1,
      ← EReal.coe_toReal hs₂.2.2.2.1 hs₂.2.2.1,
      ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at h1 h2
    rw [norm_sub_rev (M v₂) (M v₁)] at h1
    have hsum : c * ‖M v₁ - M v₂‖ ^ 2 ≤ ⟪v₁ - v₂, M v₁ - M v₂⟫_ℝ := by
      rw [inner_sub_left, inner_sub_right, inner_sub_right]
      linarith
    have hcs : ⟪v₁ - v₂, M v₁ - M v₂⟫_ℝ ≤ ‖v₁ - v₂‖ * ‖M v₁ - M v₂‖ :=
      (le_abs_self _).trans (abs_real_inner_le_norm _ _)
    by_cases heq : M v₁ = M v₂
    · rw [heq, sub_self, norm_zero]
      positivity
    · have hpos : 0 < ‖M v₁ - M v₂‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hle : c * ‖M v₁ - M v₂‖ ≤ ‖v₁ - v₂‖ :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsum.trans hcs) hpos
      have hinv := mul_le_mul_of_nonneg_left hle (inv_pos.mpr hc).le
      rwa [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul] at hinv
  · intro v hv x hx hne
    have hs := hM_spec v hv
    have hle := hs.2.2.2.2 x hx
    have hpos : 0 < (c / 2) * ‖x - M v‖ ^ 2 :=
      mul_pos (half_pos hc) (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)))
    have hlt : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) <
        f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) + (((c / 2) * ‖x - M v‖ ^ 2 : ℝ) : EReal) := by
      have h1 : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) =
          (((f (M v)).toReal - ⟪v, M v⟫_ℝ : ℝ) : EReal) := by
        rw [← EReal.coe_toReal hs.2.2.2.1 hs.2.2.1, ← EReal.coe_sub, EReal.toReal_coe]
      rw [h1, ← EReal.coe_add, EReal.coe_lt_coe_iff]
      linarith
    exact hlt.trans_le hle

/-- **Tilt stability implies uniform quadratic growth** with sharp modulus `κ⁻¹` on any real
Hilbert space (Drusvyatskiy–Lewis), via Fenchel-conjugate descent along
`w = v + κ⁻¹ • (x - M v)`. -/
@[main_result, folklore]
theorem tiltStable_implies_uniformQuadraticGrowth
    {f : H → EReal} {x₀ : H} {κ : ℝ}
    (h : IsTiltStableLocalMinAt f x₀ κ) :
    HasUniformQuadraticGrowthAt f x₀ κ⁻¹ := by
  obtain ⟨hκ, hnb, hnt, δv, hδv, δx, hδx, M, hM0, hM_fin, hM_lip, hM_min⟩ := h
  let φ : H → ℝ := fun w ↦ ⟪w, M w⟫_ℝ - (f (M w)).toReal
  have hφ_sub : ∀ v ∈ ball (0 : H) δv, ∀ w ∈ ball (0 : H) δv,
      ⟪w - v, M v⟫_ℝ ≤ φ w - φ v := by
    intro v hv w hw
    have hmin_w : f (M w) - ((⟪w, M w⟫_ℝ : ℝ) : EReal) ≤
        f (M v) - ((⟪w, M v⟫_ℝ : ℝ) : EReal) := by
      by_cases heq : M v = M w
      · rw [heq]
      · exact (hM_min w hw (M v) (hM_fin v hv).1 heq).le
    rw [← EReal.coe_toReal (hM_fin w hw).2.2 (hM_fin w hw).2.1,
      ← EReal.coe_toReal (hM_fin v hv).2.2 (hM_fin v hv).2.1,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_w
    dsimp only [φ]
    rw [inner_sub_left]
    linarith
  have hφ_upper : ∀ v ∈ ball (0 : H) δv, ∀ w ∈ ball (0 : H) δv,
      φ w ≤ φ v + ⟪w - v, M v⟫_ℝ + (κ / 2) * ‖w - v‖ ^ 2 := by
    intro v hv w hw
    let u : H := w - v
    let g : ℝ → ℝ := fun t ↦ φ (v + t • u) - φ v - t * ⟪u, M v⟫_ℝ - (κ / 2) * t ^ 2 * ‖u‖ ^ 2
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, v + t • u ∈ ball (0 : H) δv := by
      intro t ht
      have heq : v + t • u = (1 - t) • v + t • w := by
        dsimp only [u]; rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact (convex_ball (0 : H) δv) hv hw (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    have hφ_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ φ (v + s • u)) ⟪u, M (v + t • u)⟫_ℝ t := by
      intro t ht
      rw [hasDerivAt_iff_isLittleO_nhds_zero]
      refine Asymptotics.isLittleO_iff.mpr fun ε hε ↦ ?_
      have hopen : ∀ᶠ h : ℝ in 𝓝 0, v + (t + h) • u ∈ ball (0 : H) δv := by
        have hcont : Continuous (fun h : ℝ ↦ v + (t + h) • u) := by fun_prop
        have hmem0 : (fun h : ℝ ↦ v + (t + h) • u) 0 ∈ ball (0 : H) δv := by
          simpa using hseg t ht
        exact hcont.continuousAt.eventually (isOpen_ball.mem_nhds hmem0)
      have hsmall : ∀ᶠ h : ℝ in 𝓝 0, κ * ‖u‖ ^ 2 * |h| ≤ ε := by
        have hcont : Continuous (fun h : ℝ ↦ κ * ‖u‖ ^ 2 * |h|) := by fun_prop
        have hmem : Iic ε ∈ 𝓝 (κ * ‖u‖ ^ 2 * |(0 : ℝ)|) := by
          simpa using Iic_mem_nhds hε
        exact hcont.continuousAt.eventually hmem
      filter_upwards [hopen, hsmall] with h hh hs
      have hstep : (v + (t + h) • u) - (v + t • u) = h • u := by
        rw [add_smul]; abel
      have hlo := hφ_sub (v + t • u) (hseg t ht) (v + (t + h) • u) hh
      have hhi := hφ_sub (v + (t + h) • u) hh (v + t • u) (hseg t ht)
      rw [hstep, real_inner_smul_left] at hlo
      rw [show (v + t • u) - (v + (t + h) • u) = -(h • u) by rw [← neg_sub, hstep],
        inner_neg_left, real_inner_smul_left] at hhi
      have hlip : |⟪u, M (v + (t + h) • u) - M (v + t • u)⟫_ℝ| ≤ κ * ‖u‖ ^ 2 * |h| := by
        calc |⟪u, M (v + (t + h) • u) - M (v + t • u)⟫_ℝ|
            ≤ ‖u‖ * ‖M (v + (t + h) • u) - M (v + t • u)‖ := abs_real_inner_le_norm _ _
          _ ≤ ‖u‖ * (κ * ‖(v + (t + h) • u) - (v + t • u)‖) :=
              mul_le_mul_of_nonneg_left (hM_lip _ hh _ (hseg t ht)) (norm_nonneg _)
          _ = κ * ‖u‖ ^ 2 * |h| := by
              rw [hstep, norm_smul, Real.norm_eq_abs]; ring
      have hdiff_nn : 0 ≤ φ (v + (t + h) • u) - φ (v + t • u) - h * ⟪u, M (v + t • u)⟫_ℝ := by
        linarith
      have hdiff_le : φ (v + (t + h) • u) - φ (v + t • u) - h * ⟪u, M (v + t • u)⟫_ℝ ≤
          |h| * (κ * ‖u‖ ^ 2 * |h|) := by
        have h1 : φ (v + (t + h) • u) - φ (v + t • u) - h * ⟪u, M (v + t • u)⟫_ℝ ≤
            h * ⟪u, M (v + (t + h) • u) - M (v + t • u)⟫_ℝ := by
          rw [inner_sub_right]; linarith
        calc φ (v + (t + h) • u) - φ (v + t • u) - h * ⟪u, M (v + t • u)⟫_ℝ
            ≤ |h * ⟪u, M (v + (t + h) • u) - M (v + t • u)⟫_ℝ| := h1.trans (le_abs_self _)
          _ = |h| * |⟪u, M (v + (t + h) • u) - M (v + t • u)⟫_ℝ| := abs_mul _ _
          _ ≤ |h| * (κ * ‖u‖ ^ 2 * |h|) := mul_le_mul_of_nonneg_left hlip (abs_nonneg _)
      rw [Real.norm_eq_abs, Real.norm_eq_abs, smul_eq_mul, abs_of_nonneg hdiff_nn]
      exact hdiff_le.trans (by nlinarith [abs_nonneg h])
    have hg_deriv : ∀ t ∈ Icc (0 : ℝ) 1,
        HasDerivAt g (⟪u, M (v + t • u) - M v⟫_ℝ - κ * t * ‖u‖ ^ 2) t := by
      intro t ht
      have hlin : HasDerivAt (fun s : ℝ ↦ s * ⟪u, M v⟫_ℝ) ⟪u, M v⟫_ℝ t := by
        simpa using (hasDerivAt_id t).mul_const ⟪u, M v⟫_ℝ
      have hsq : HasDerivAt (fun s : ℝ ↦ (κ / 2) * s ^ 2 * ‖u‖ ^ 2) (κ * t * ‖u‖ ^ 2) t := by
        have h1 := ((hasDerivAt_pow 2 t).const_mul (κ / 2)).mul_const (‖u‖ ^ 2)
        refine h1.congr_deriv ?_; ring
      refine (((hφ_deriv t ht).sub (hasDerivAt_const t (φ v))).sub hlin).sub hsq |>.congr_deriv ?_
      rw [inner_sub_right]; ring
    have hg_anti : AntitoneOn g (Icc 0 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
        (fun t ht ↦ (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht ↦ (hg_deriv t (interior_subset ht)).hasDerivWithinAt)
        fun t ht ↦ ?_
      have ht' := interior_subset ht
      have h1 : ⟪u, M (v + t • u) - M v⟫_ℝ ≤ ‖u‖ * ‖M (v + t • u) - M v‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      have h2 : ‖M (v + t • u) - M v‖ ≤ κ * (t * ‖u‖) := by
        have := hM_lip (v + t • u) (hseg t ht') v hv
        simpa [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht'.1] using this
      nlinarith [norm_nonneg u]
    have hle := hg_anti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
    dsimp only [g] at hle
    simp only [zero_smul, add_zero, sub_self, zero_mul, zero_pow two_ne_zero, mul_zero,
      one_smul, one_mul, one_pow] at hle
    have hvw : v + u = w := by dsimp only [u]; abel
    rw [hvw] at hle
    linarith
  let δx' : ℝ := min δx (κ * δv / 4)
  have hδx'_pos : 0 < δx' := lt_min hδx (by positivity)
  let δv' : ℝ := min (δv / 2) (δx' / (κ + 1))
  have hδv'_pos : 0 < δv' := lt_min (half_pos hδv) (by positivity)
  have hδv'_le_δv : δv' ≤ δv := (min_le_left _ _).trans (by linarith)
  have hδx'_le_δx : δx' ≤ δx := min_le_left _ _
  refine ⟨inv_pos.mpr hκ, hnb, hnt, δv', hδv'_pos, δx', hδx'_pos, fun v hv ↦ ?_⟩
  have hv_δv : v ∈ ball (0 : H) δv := ball_subset_ball hδv'_le_δv hv
  have hv_n : ‖v‖ < δv' := by simpa [mem_ball, dist_zero_right] using hv
  have hMv_fin := hM_fin v hv_δv
  have hMv_dist : ‖M v - x₀‖ < δx' := by
    rw [← hM0]
    have h1 : ‖M v - M 0‖ ≤ κ * ‖v‖ := by
      simpa using hM_lip v hv_δv 0 (mem_ball_self hδv)
    have h2 : κ * δv' ≤ δx' := by
      have hsub : δv' ≤ δx' / (κ + 1) := min_le_right _ _
      calc κ * δv' ≤ κ * (δx' / (κ + 1)) := mul_le_mul_of_nonneg_left hsub hκ.le
        _ ≤ (κ + 1) * (δx' / (κ + 1)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ = δx' := by field_simp [show κ + 1 ≠ 0 by positivity]
    exact h1.trans_lt ((mul_lt_mul_of_pos_left hv_n hκ).trans_le h2)
  refine ⟨M v, mem_ball.mpr (by simpa [dist_eq_norm] using hMv_dist),
    fun hv0 ↦ by rw [hv0, hM0], hMv_fin.2.1, hMv_fin.2.2, ?_⟩
  intro x hx
  have hx_δx : x ∈ ball x₀ δx := ball_subset_ball hδx'_le_δx hx
  by_cases hx_top : f x = ⊤
  · rw [hx_top, EReal.top_sub_coe]; exact le_top
  have hx_nb : f x ≠ ⊥ := by
    intro hbot
    have hne : x ≠ M v := fun heq ↦ hMv_fin.2.1 (heq ▸ hbot)
    have hlt := hM_min v hv_δv x hx_δx hne
    rw [hbot, EReal.bot_sub] at hlt
    exact not_lt_bot hlt
  let w : H := v + κ⁻¹ • (x - M v)
  have hw_δv : w ∈ ball (0 : H) δv := by
    rw [mem_ball, dist_zero_right]
    have hx_n : ‖x - x₀‖ < δx' := by simpa [mem_ball, dist_eq_norm] using hx
    have hxM_n : ‖x - M v‖ < κ * δv / 2 := by
      have htri := norm_sub_le_norm_sub_add_norm_sub x x₀ (M v)
      rw [norm_sub_rev x₀ (M v)] at htri
      have : δx' ≤ κ * δv / 4 := min_le_right _ _
      linarith
    have hstep : κ⁻¹ * ‖x - M v‖ < δv / 2 := by
      have := mul_lt_mul_of_pos_left hxM_n (inv_pos.mpr hκ)
      rwa [show κ⁻¹ * (κ * δv / 2) = δv / 2 by field_simp [hκ.ne']] at this
    have hv_half : ‖v‖ < δv / 2 := hv_n.trans_le (min_le_left _ _)
    calc ‖w‖ ≤ ‖v‖ + ‖κ⁻¹ • (x - M v)‖ := norm_add_le _ _
      _ = ‖v‖ + κ⁻¹ * ‖x - M v‖ := by rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hκ).le]
      _ < δv / 2 + δv / 2 := add_lt_add hv_half hstep
      _ = δv := add_halves δv
  have hmw_le_x : -φ w ≤ (f x).toReal - ⟪w, x⟫_ℝ := by
    have hmin_w : f (M w) - ((⟪w, M w⟫_ℝ : ℝ) : EReal) ≤ f x - ((⟪w, x⟫_ℝ : ℝ) : EReal) := by
      by_cases heq : x = M w
      · rw [heq]
      · exact (hM_min w hw_δv x hx_δx heq).le
    rw [← EReal.coe_toReal (hM_fin w hw_δv).2.2 (hM_fin w hw_δv).2.1,
      ← EReal.coe_toReal hx_top hx_nb,
      ← EReal.coe_sub, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hmin_w
    dsimp only [φ]; linarith
  have hup := hφ_upper v hv_δv w hw_δv
  have hres : (κ⁻¹ / 2) * ‖x - M v‖ ^ 2 ≤
      (f x).toReal - ⟪v, x⟫_ℝ - ((f (M v)).toReal - ⟪v, M v⟫_ℝ) := by
    have hwu : w - v = κ⁻¹ • (x - M v) := by simp [w]
    have hnorm_w : (κ / 2) * ‖w - v‖ ^ 2 = (κ⁻¹ / 2) * ‖x - M v‖ ^ 2 := by
      rw [hwu, norm_smul, Real.norm_of_nonneg (inv_pos.mpr hκ).le, mul_pow]
      field_simp [hκ.ne']
    have hinner_w : ⟪w - v, x⟫_ℝ - ⟪w - v, M v⟫_ℝ = κ⁻¹ * ‖x - M v‖ ^ 2 := by
      rw [← inner_sub_right, hwu, real_inner_smul_left, real_inner_self_eq_norm_sq]
    rw [hnorm_w] at hup
    have hsplit : ⟪w, x⟫_ℝ - ⟪v, x⟫_ℝ = ⟪w - v, x⟫_ℝ := by rw [inner_sub_left]
    dsimp only [φ] at hup hmw_le_x
    linarith
  rw [← EReal.coe_toReal hMv_fin.2.2 hMv_fin.2.1, ← EReal.coe_toReal hx_top hx_nb,
    ← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
  linarith

/-- **Tilt stability implies strong metric subregularity and calmness** of the localized
subdifferential inverse at `(x₀, 0)` with modulus `κ`, reusing
`hasMetricSubregularityAt_iff_isCalmAt_inv` from `Prox/CalmnessAndErrorBounds.lean`. -/
@[main_result, folklore]
theorem tiltStable_implies_subdiff_subregular_calm
    {f : H → EReal} {x₀ : H} {κ : ℝ}
    (h : IsTiltStableLocalMinAt f x₀ κ) :
    ∃ (F : H → Set H),
      (∀ x v, v ∈ F x → v ∈ subdiffMap f x) ∧
      (0 : H) ∈ F x₀ ∧
      HasMetricSubregularityAt F x₀ 0 κ ∧
      IsCalmAt (setInv F) 0 x₀ κ := by
  obtain ⟨hκ, hnb, hnt, δv, hδv, δx, hδx, M, hM0, hM_fin, hM_lip, hM_min⟩ := h
  let F : H → Set H := fun x ↦
    {v | v ∈ ball (0 : H) δv ∧ x ∈ ball x₀ δx ∧
      ∀ y ∈ ball x₀ δx, f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) ≤ f y - ((⟪v, y⟫_ℝ : ℝ) : EReal)}
  have hF_sub : ∀ x v, v ∈ F x → v ∈ subdiffMap f x := by
    intro x v ⟨hv, hx, hmin⟩
    have h0_fr : (0 : StrongDual ℝ H) ∈
        frechetSubdiff (fun y ↦ f y + (((-⟪v, y⟫_ℝ : ℝ) : EReal))) x := by
      have hloc' : IsLocalMin (fun y ↦ f y + (((-⟪v, y⟫_ℝ : ℝ) : EReal))) x := by
        filter_upwards [isOpen_ball.mem_nhds hx] with y hy
        simpa [sub_eq_add_neg, EReal.coe_neg] using hmin y hy
      have hne_top : f x + (((-⟪v, x⟫_ℝ : ℝ) : EReal)) ≠ ⊤ := by
        have h1 : f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) ≤ f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) := by
          by_cases heq : x = M v
          · rw [heq]
          · exfalso
            exact not_lt_of_ge (hmin (M v) (hM_fin v hv).1) (hM_min v hv x hx heq)
        have h2 : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) ≠ ⊤ := by
          rw [← EReal.coe_toReal (hM_fin v hv).2.2 (hM_fin v hv).2.1, ← EReal.coe_sub]
          exact EReal.coe_ne_top _
        have h3 : f x + (((-⟪v, x⟫_ℝ : ℝ) : EReal)) = f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) := by
          simp [sub_eq_add_neg, EReal.coe_neg]
        rw [h3]
        intro ht; rw [ht] at h1; exact h2 (top_le_iff.mp h1)
      have hne_bot : f x + (((-⟪v, x⟫_ℝ : ℝ) : EReal)) ≠ ⊥ := by
        have h1 : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) ≤ f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) := by
          by_cases heq : x = M v
          · rw [heq]
          · exact (hM_min v hv x hx heq).le
        have h2 : f (M v) - ((⟪v, M v⟫_ℝ : ℝ) : EReal) ≠ ⊥ := by
          rw [← EReal.coe_toReal (hM_fin v hv).2.2 (hM_fin v hv).2.1, ← EReal.coe_sub]
          exact EReal.coe_ne_bot _
        have h3 : f x + (((-⟪v, x⟫_ℝ : ℝ) : EReal)) = f x - ((⟪v, x⟫_ℝ : ℝ) : EReal) := by
          simp [sub_eq_add_neg, EReal.coe_neg]
        rw [h3]
        intro hb; rw [hb] at h1; exact h2 (le_bot_iff.mp h1)
      exact zero_mem_frechetSubdiff_of_isLocalMin hne_bot hne_top hloc'
    have h0_lim : (0 : StrongDual ℝ H) ∈
        limitingSubdiff (fun y ↦ f y + (((-⟪v, y⟫_ℝ : ℝ) : EReal))) x :=
      frechetSubdiff_subset_limitingSubdiff _ _ h0_fr
    have hg : ∀ z : H, HasFDerivAt (fun y : H ↦ -⟪v, y⟫_ℝ) (innerSL ℝ (-v)) z := fun z ↦ by
      have heq : (fun y : H ↦ -⟪v, y⟫_ℝ) = (innerSL ℝ (-v) : H → ℝ) := by
        ext y; simp
      rw [heq]; exact (innerSL ℝ (-v)).hasFDerivAt
    have hiff := mem_limitingSubdiff_add_coe_iff_of_hasFDerivAt
      (φ := f) (g := fun y : H ↦ -⟪v, y⟫_ℝ) (g' := innerSL ℝ (-v))
      (x := x) (ξ := 0) (hg x)
      (Eventually.of_forall fun z ↦ (hg z).differentiableAt)
      (by
        have hfd : fderiv ℝ (fun y : H ↦ -⟪v, y⟫_ℝ) = fun _ ↦ innerSL ℝ (-v) :=
          funext fun z ↦ (hg z).fderiv
        rw [hfd]; exact continuousAt_const)
    have hsum : (0 : StrongDual ℝ H) - innerSL ℝ (-v) = innerSL ℝ v := by
      ext y; simp
    rw [hsum] at hiff
    exact hiff.mp h0_lim
  have h0_F : (0 : H) ∈ F x₀ := by
    refine ⟨mem_ball_self hδv, mem_ball_self hδx, fun y hy ↦ ?_⟩
    by_cases heq : y = x₀
    · rw [heq]
    · have := (hM_min 0 (mem_ball_self hδv) y hy (by rwa [hM0])).le
      rwa [hM0] at this
  have hM_eq : ∀ x v, v ∈ F x → x = M v := by
    intro x v ⟨hv, hx, hmin⟩
    by_contra hne
    have hlt := hM_min v hv x hx hne
    have hle := hmin (M v) (hM_fin v hv).1
    exact not_lt_of_ge hle hlt
  have hsubreg : HasMetricSubregularityAt F x₀ 0 κ := by
    refine ⟨hκ.le, δx, hδx, fun x _ v hv ↦ ?_⟩
    have hx_eq : x = M v := hM_eq x v hv
    have hinf : infDist x (setInv F 0) ≤ dist x x₀ := infDist_le_dist_of_mem h0_F
    have hdist : dist x x₀ ≤ κ * dist 0 v := by
      rw [hx_eq, ← hM0, dist_eq_norm, dist_eq_norm, zero_sub, norm_neg]
      simpa using hM_lip v hv.1 0 (mem_ball_self hδv)
    exact hinf.trans hdist
  exact ⟨F, hF_sub, h0_F, hsubreg, (hasMetricSubregularityAt_iff_isCalmAt_inv h0_F hκ).mp hsubreg⟩

/-- **Unconstrained `C²` positive-definite Hessian implies tilt stability** with modulus `2 / m`
on any complete real Hilbert space, reusing `taylor_second_order_lower` and
`Prox.proximalPoints_nonempty`. -/
@[main_result, folklore]
theorem tiltStable_of_stronglyConvex_c2 [CompleteSpace H]
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x₀ : H} {r m : ℝ} (hr : 0 < r) (hm : 0 < m) (hgrad : g x₀ = 0)
    (hf : ∀ y ∈ ball x₀ r, HasFDerivAt f (innerSL ℝ (g y)) y)
    (hg : ∀ y ∈ ball x₀ r, HasFDerivAt g (B y) y)
    (hB_cont : ContinuousAt B x₀)
    (hpos : ∀ d : H, m * ‖d‖ ^ 2 ≤ ⟪B x₀ d, d⟫_ℝ) :
    IsTiltStableLocalMinAt (fun x ↦ (f x : EReal)) x₀ (2 / m) := by
  have hm2 : 0 < m / 2 := half_pos hm
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hB_cont (m / 2) hm2
  let ρ : ℝ := min r δ₁ / 2
  have hρ_pos : 0 < ρ := half_pos (lt_min hr hδ₁_pos)
  have hclosed_sub : closedBall x₀ ρ ⊆ ball x₀ (min r δ₁) := by
    intro y hy
    rw [mem_ball]
    have := mem_closedBall.mp hy
    dsimp only [ρ] at this
    linarith [lt_min hr hδ₁_pos]
  have hcurv : ∀ y ∈ ball x₀ (min r δ₁), ∀ d : H, (m / 2) * ‖d‖ ^ 2 ≤ ⟪B y d, d⟫_ℝ := by
    intro y hy d
    have hdist : dist y x₀ < δ₁ := (mem_ball.mp hy).trans_le (min_le_right _ _)
    have hBn : ‖B x₀ - B y‖ < m / 2 := by
      rw [norm_sub_rev, ← dist_eq_norm]; exact hδ₁ hdist
    have hdiff : ⟪(B x₀ - B y) d, d⟫_ℝ ≤ (m / 2) * ‖d‖ ^ 2 := by
      calc ⟪(B x₀ - B y) d, d⟫_ℝ
          ≤ ‖(B x₀ - B y) d‖ * ‖d‖ := (le_abs_self _).trans (abs_real_inner_le_norm _ _)
        _ ≤ (‖B x₀ - B y‖ * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right ((B x₀ - B y).le_opNorm d) (norm_nonneg d)
        _ ≤ ((m / 2) * ‖d‖) * ‖d‖ :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBn.le (norm_nonneg d))
              (norm_nonneg d)
        _ = (m / 2) * ‖d‖ ^ 2 := by ring
    rw [_root_.sub_apply, inner_sub_left] at hdiff
    linarith [hpos d]
  have htaylor : ∀ x ∈ closedBall x₀ ρ, ∀ y ∈ closedBall x₀ ρ,
      f x + ⟪g x, y - x⟫_ℝ + (m / 4) * ‖y - x‖ ^ 2 ≤ f y := by
    intro x hx y hy
    have hseg : ∀ t ∈ Icc (0 : ℝ) 1, x + t • (y - x) ∈ ball x₀ (min r δ₁) := by
      intro t ht
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hclosed_sub ((convex_closedBall x₀ ρ) hx hy (sub_nonneg.mpr ht.2) ht.1
        (sub_add_cancel 1 t))
    have hlo := taylor_second_order_lower zero_le_one
      (fun t ht ↦ hf _ (ball_subset_ball (min_le_left _ _) (hseg t ht)))
      (fun t ht ↦ hg _ (ball_subset_ball (min_le_left _ _) (hseg t ht)))
      (fun t ht ↦ hcurv _ (hseg t ht) (y - x))
    simp only [one_smul, one_mul, one_pow, mul_one, add_sub_cancel] at hlo
    linarith
  -- `h(y) := f y - (m / 4) * ‖y‖ ^ 2` is convex and continuous on `closedBall x₀ ρ`.
  let h : H → ℝ := fun y ↦ f y - (m / 4) * ‖y‖ ^ 2
  have hh_conv : ConvexOn ℝ (closedBall x₀ ρ) h := by
    refine ⟨convex_closedBall x₀ ρ, fun x hx y hy a b ha hb hab ↦ ?_⟩
    set z : H := a • x + b • y
    have hz : z ∈ closedBall x₀ ρ := (convex_closedBall x₀ ρ) hx hy ha hb hab
    have h1 := htaylor z hz x hx
    have h2 := htaylor z hz y hy
    have hlin : a * ⟪g z, x - z⟫_ℝ + b * ⟪g z, y - z⟫_ℝ = 0 := by
      rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right]
      have hz0 : a • (x - z) + b • (y - z) = 0 := by
        dsimp only [z]
        calc a • (x - (a • x + b • y)) + b • (y - (a • x + b • y))
            = (a • x + b • y) - (a + b) • (a • x + b • y) := by
              rw [smul_sub, smul_sub, add_smul]; abel
          _ = 0 := by rw [hab, one_smul, sub_self]
      rw [hz0, inner_zero_right]
    have hquad : a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2 := by
      have ha_eq : a = 1 - b := by linarith
      have hxz : x - z = b • (x - y) := by
        dsimp only [z]; rw [ha_eq, sub_smul, one_smul]; module
      have hyz : y - z = -(1 - b) • (x - y) := by
        dsimp only [z]; rw [ha_eq, sub_smul, one_smul]; module
      have hnz : ‖z‖ ^ 2 = (1 - b) * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - b * (1 - b) * ‖x - y‖ ^ 2 := by
        have hz_eq : z = x - b • (x - y) := by
          dsimp only [z]; rw [ha_eq, sub_smul, one_smul]; module
        have hy_eq : ‖y‖ ^ 2 = ‖x‖ ^ 2 - 2 * ⟪x, x - y⟫_ℝ + ‖x - y‖ ^ 2 := by
          have : y = x - (x - y) := by abel
          conv_lhs => rw [this, norm_sub_sq_real]
        rw [hz_eq, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          mul_pow, sq_abs, hy_eq]
        ring
      rw [hxz, hyz, norm_smul, norm_smul, Real.norm_of_nonneg hb, norm_neg,
        Real.norm_of_nonneg (sub_nonneg.mpr (by linarith : b ≤ 1)), ha_eq, hnz]
      ring
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
    have hfz : a * f z + b * f z = f z := by rw [← add_mul, hab, one_mul]
    have hqm : m / 4 * (a * ‖x - z‖ ^ 2 + b * ‖y - z‖ ^ 2) =
        m / 4 * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - ‖z‖ ^ 2) := by rw [hquad]
    dsimp only [h]
    simp only [smul_eq_mul]
    linarith [hlin, hqm, hfz]
  have hh_cont : ContinuousOn h (closedBall x₀ ρ) := by
    have hf_cont : ContinuousOn f (closedBall x₀ ρ) := fun y hy ↦
      (hf y (ball_subset_ball (min_le_left _ _) (hclosed_sub hy))).continuousAt.continuousWithinAt
    exact hf_cont.sub (by fun_prop : Continuous (fun y : H ↦ (m / 4) * ‖y‖ ^ 2)).continuousOn
  have hh_epi : IsClosed {p : H × ℝ | p.1 ∈ closedBall x₀ ρ ∧ h p.1 ≤ p.2} := by
    rw [← isSeqClosed_iff_isClosed]
    intro p p₀ hp hlim
    have h1 := continuous_fst.continuousAt.tendsto.comp hlim
    have h2 := continuous_snd.continuousAt.tendsto.comp hlim
    have hm_cl : p₀.1 ∈ closedBall x₀ ρ :=
      isClosed_closedBall.mem_of_tendsto h1 (Eventually.of_forall fun n ↦ (hp n).1)
    refine ⟨hm_cl, ?_⟩
    have hg_lim : Tendsto (fun n ↦ h (p n).1) atTop (𝓝 (h p₀.1)) :=
      (hh_cont p₀.1 hm_cl).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        h1 (Eventually.of_forall fun n ↦ (hp n).1))
    exact le_of_tendsto_of_tendsto hg_lim h2 (Eventually.of_forall fun n ↦ (hp n).2)
  let δv : ℝ := (m / 8) * ρ
  have hδv_pos : 0 < δv := by positivity
  have hqg : HasUniformQuadraticGrowthAt (fun x ↦ (f x : EReal)) x₀ (m / 2) := by
    refine ⟨hm2, EReal.coe_ne_bot _, EReal.coe_ne_top _, δv, hδv_pos, ρ, hρ_pos, fun v hv ↦ ?_⟩
    have hv_n : ‖v‖ < δv := by simpa [mem_ball, dist_zero_right] using hv
    have hγ : 0 < 2 / m := by positivity
    obtain ⟨xv, hxv⟩ := Prox.proximalPoints_nonempty hh_conv ⟨x₀, mem_closedBall_self hρ_pos.le⟩
      hh_epi hγ (z := (2 / m) • v)
    have hxv_min : ∀ y ∈ closedBall x₀ ρ, f xv - ⟪v, xv⟫_ℝ ≤ f y - ⟪v, y⟫_ℝ := by
      intro y hy
      have hle : proximalObjective (2 / m) h ((2 / m) • v) xv ≤
          proximalObjective (2 / m) h ((2 / m) • v) y := hxv.2 hy
      dsimp only [proximalObjective, h] at hle
      have hinv : (2 / m)⁻¹ = m / 2 := by field_simp [hm.ne']
      rw [hinv] at hle
      have heq_obj : ∀ w : H,
          f w - m / 4 * ‖w‖ ^ 2 + m / 2 * ‖w - (2 / m) • v‖ ^ 2 / 2 =
            f w - ⟪v, w⟫_ℝ + (1 / m) * ‖v‖ ^ 2 := by
        intro w
        rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm w v, norm_smul,
          Real.norm_of_nonneg (by positivity : 0 ≤ 2 / m), mul_pow]
        field_simp [hm.ne']
        ring
      rw [heq_obj xv, heq_obj y] at hle
      linarith
    have hxv_int : xv ∈ ball x₀ ρ := by
      by_cases heq : xv = x₀
      · rw [heq]; exact mem_ball_self hρ_pos
      have hlo := htaylor x₀ (mem_closedBall_self hρ_pos.le) xv hxv.1
      rw [hgrad, inner_zero_left, add_zero] at hlo
      have hmin0 := hxv_min x₀ (mem_closedBall_self hρ_pos.le)
      have hcs : ⟪v, xv - x₀⟫_ℝ ≤ ‖v‖ * ‖xv - x₀‖ :=
        (le_abs_self _).trans (abs_real_inner_le_norm _ _)
      rw [inner_sub_right] at hcs
      have hpos_d : 0 < ‖xv - x₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr heq)
      have hsq : (m / 4) * ‖xv - x₀‖ ^ 2 ≤ ‖v‖ * ‖xv - x₀‖ := by linarith
      have hle_d : (m / 4) * ‖xv - x₀‖ ≤ ‖v‖ :=
        le_of_mul_le_mul_right (by simpa [sq, mul_assoc] using hsq) hpos_d
      rw [mem_ball, dist_eq_norm]
      dsimp only [δv] at hv_n
      nlinarith
    have hxv_grad : g xv = v := by
      have hloc : IsLocalMin (fun y ↦ f y - ⟪v, y⟫_ℝ) xv := by
        filter_upwards [isOpen_ball.mem_nhds hxv_int] with y hy
        exact hxv_min y (ball_subset_closedBall hy)
      have hfd : HasFDerivAt (fun y ↦ f y - ⟪v, y⟫_ℝ) (innerSL ℝ (g xv - v)) xv := by
        have h1 := hf xv
          (ball_subset_ball (min_le_left _ _) (hclosed_sub (ball_subset_closedBall hxv_int)))
        have h2 : HasFDerivAt (fun y : H ↦ ⟪v, y⟫_ℝ) (innerSL ℝ v) xv := (innerSL ℝ v).hasFDerivAt
        convert h1.sub h2 using 1
        ext w; simp [innerSL_apply_apply]
      have h0 : innerSL ℝ (g xv - v) = 0 := by rw [← hfd.fderiv]; exact hloc.fderiv_eq_zero
      have hin : ⟪g xv - v, g xv - v⟫_ℝ = 0 := by
        have := congrArg (fun ℓ : StrongDual ℝ H ↦ ℓ (g xv - v)) h0
        simpa only [innerSL_apply_apply, zero_apply] using this
      exact sub_eq_zero.mp (inner_self_eq_zero.mp hin)
    have hxv_zero : v = 0 → xv = x₀ := by
      intro hv0
      subst hv0
      have hlo := htaylor x₀ (mem_closedBall_self hρ_pos.le) xv hxv.1
      rw [hgrad, inner_zero_left, add_zero] at hlo
      have hmin0 := hxv_min x₀ (mem_closedBall_self hρ_pos.le)
      simp only [inner_zero_left, sub_zero] at hmin0
      have hsq : ‖xv - x₀‖ ^ 2 ≤ 0 := by nlinarith
      exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))))
    refine ⟨xv, hxv_int, hxv_zero, EReal.coe_ne_bot _, EReal.coe_ne_top _, fun y hy ↦ ?_⟩
    have hlo := htaylor xv hxv.1 y (ball_subset_closedBall hy)
    rw [hxv_grad, inner_sub_right] at hlo
    rw [← EReal.coe_sub, ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff]
    linarith
  have hts := uniformQuadraticGrowth_implies_tiltStable hqg
  have hinv : (m / 2)⁻¹ = 2 / m := by field_simp [hm.ne']
  rwa [hinv] at hts

end TiltStability

end OptimizationDynamics.Nonconvex
