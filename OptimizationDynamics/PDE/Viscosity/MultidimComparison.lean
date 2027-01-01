/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OptimizationDynamics.PDE.Viscosity.Multidim
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Multidimensional comparison and uniqueness for first-order Hamilton–Jacobi equations

This module generalizes the compact-domain doubling comparison principle from
`OptimizationDynamics.PDE.Viscosity.Comparison` to finite-dimensional real inner-product spaces
`H`, and proves a whole-space comparison and uniqueness theorem on `[0, T] × H` for
**unbounded** (linear-growth / Lipschitz) viscosity solutions of the initial-value equation
`∂ₜu + H(Du) = 0`.

## Main results

* `comparison_of_strict_subsolution`: doubling comparison on compact `Q ⊆ ℝ × H`.
* `comparison_of_bounded_range`: time-tilt comparison on compact `Q ⊆ ℝ × H` for bounded-range
  sub- and supersolutions.
* `comparison_cauchy_linear_growth`: whole-space comparison on `[0, T] × H` for possibly
  unbounded linear-growth viscosity sub- and supersolutions of `∂ₜu + H(Du) = 0` when `H` is
  globally Lipschitz on slopes (or when solutions are globally Lipschitz in space and `H` is
  locally Lipschitz / continuous).
* `uniqueness_cauchy_of_lipschitz`: uniqueness of spatially Lipschitz, linearly growing
  viscosity solutions of `∂ₜu + H(Du) = 0` with continuous Hamiltonian `H : H → ℝ` and
  initial datum `u(0, ·) = g`.

## References

* [crandallishii1992], Section 3 (doubling of variables).
* [bardi1997], Chapter II, Theorem 3.1 (comparison on `ℝ^d`).
* [evans2010], §10.2, Theorem 1 (uniqueness for `u_t + H(Du) = 0`).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity.Multidim

open Set Filter Topology
open scoped InnerProductSpace

section DoublingHelpers

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

omit [InnerProductSpace ℝ H] in
/-- Upper semicontinuity pulls back along the first projection of a product. -/
theorem usc_comp_fst {f : ℝ × H → ℝ} {Q : Set (ℝ × H)}
    (hf : UpperSemicontinuousOn f Q) :
    UpperSemicontinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦ f w.1) (Q ×ˢ Q) := by
  intro w hw y hy
  have h := hf w.1 hw.1 y hy
  have htend : Tendsto (fun z : (ℝ × H) × (ℝ × H) ↦ z.1) (𝓝[Q ×ˢ Q] w) (𝓝[Q] w.1) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_fst.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.1
  exact htend.eventually h

omit [InnerProductSpace ℝ H] in
/-- Upper semicontinuity pulls back along the second projection of a product. -/
theorem usc_comp_snd {f : ℝ × H → ℝ} {Q : Set (ℝ × H)}
    (hf : UpperSemicontinuousOn f Q) :
    UpperSemicontinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦ f w.2) (Q ×ˢ Q) := by
  intro w hw y hy
  have h := hf w.2 hw.2 y hy
  have htend : Tendsto (fun z : (ℝ × H) × (ℝ × H) ↦ z.2) (𝓝[Q ×ˢ Q] w) (𝓝[Q] w.2) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      continuous_snd.continuousWithinAt ?_
    filter_upwards [self_mem_nhdsWithin] with z hz using hz.2
  exact htend.eventually h

omit [InnerProductSpace ℝ H] in
/-- Along a sequence in `Q` converging to `A ∈ Q`, an upper semicontinuous function is
eventually strictly below any number strictly above `f A`. -/
theorem usc_eventually_lt {f : ℝ × H → ℝ} {Q : Set (ℝ × H)}
    (hf : UpperSemicontinuousOn f Q) {A : ℝ × H} (hA : A ∈ Q)
    {x : ℕ → ℝ × H} (hx : ∀ n, x n ∈ Q) (hxt : Tendsto x atTop (𝓝 A))
    {y : ℝ} (hy : f A < y) : ∀ᶠ n in atTop, f (x n) < y := by
  have h := hf A hA y hy
  have htend : Tendsto x atTop (𝓝[Q] A) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hxt
      (Filter.Eventually.of_forall hx)
  exact htend.eventually h

private theorem hasDerivAt_sq_sub (a s : ℝ) :
    HasDerivAt (fun σ : ℝ ↦ (σ - a) ^ 2) (2 * (s - a)) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ σ - a) 1 s := (hasDerivAt_id s).sub_const a
  exact (HasDerivAt.pow h0 2).congr_deriv (by simp)

private theorem hasFDerivAt_norm_sq_sub (b x : H) :
    HasFDerivAt (fun y : H ↦ ‖y - b‖ ^ 2) (innerSL ℝ ((2 : ℝ) • (x - b))) x := by
  have h1 : HasFDerivAt (fun y : H ↦ y - b) (ContinuousLinearMap.id ℝ H) x :=
    (hasFDerivAt_id x).sub_const b
  have h2 := HasFDerivAt.inner ℝ h1 h1
  refine (h2.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearMap.id_apply, innerSL_apply_apply,
      inner_smul_left, RCLike.conj_to_real, real_inner_comm (x - b) v]
    ring
  · exact (real_inner_self_eq_norm_sq (z - b)).symm

private theorem hasFDerivAt_norm_sq_const_sub (b x : H) :
    HasFDerivAt (fun y : H ↦ ‖b - y‖ ^ 2) (innerSL ℝ (-((2 : ℝ) • (b - x)))) x := by
  have h := hasFDerivAt_norm_sq_sub b x
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
  · ext v
    simp only [innerSL_apply_apply, inner_neg_left, inner_smul_left, RCLike.conj_to_real]
    have : ⟪x - b, v⟫_ℝ = -⟪b - x, v⟫_ℝ := by
      rw [← neg_sub b x, inner_neg_left]
    rw [this]
    ring
  · dsimp only
    rw [norm_sub_rev]

omit [InnerProductSpace ℝ H] in
private theorem hasDerivAt_quadPos (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasDerivAt (fun σ : ℝ ↦ C + ((σ - a) ^ 2 + ‖x - b‖ ^ 2) / (2 * ε)) ((s - a) / ε) s := by
  have h := ((hasDerivAt_sq_sub a s).add_const (‖x - b‖ ^ 2)).div_const (2 * ε)
  have hval : 2 * (s - a) / (2 * ε) = (s - a) / ε := by field_simp
  rw [hval] at h
  exact h.const_add C

private theorem hasFDerivAt_quadPos2 (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasFDerivAt (fun y : H ↦ C + ((s - a) ^ 2 + ‖y - b‖ ^ 2) / (2 * ε))
      (innerSL ℝ (ε⁻¹ • (x - b))) x := by
  have h := (((hasFDerivAt_norm_sq_sub b x).const_add ((s - a) ^ 2)).mul_const
    ((2 * ε)⁻¹)).const_add C
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [div_eq_mul_inv])
  ext v
  simp only [_root_.smul_apply, innerSL_apply_apply, inner_smul_left,
    RCLike.conj_to_real, smul_eq_mul]
  field_simp

omit [InnerProductSpace ℝ H] in
private theorem hasDerivAt_quadNeg (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasDerivAt (fun σ : ℝ ↦ C - ((a - σ) ^ 2 + ‖b - x‖ ^ 2) / (2 * ε)) ((a - s) / ε) s := by
  have h0 : HasDerivAt (fun σ : ℝ ↦ a - σ) (-1) s := by
    simpa using (hasDerivAt_id s).const_sub a
  have hsq : HasDerivAt (fun σ : ℝ ↦ (a - σ) ^ 2) (-(2 * (a - s))) s :=
    (HasDerivAt.pow h0 2).congr_deriv (by ring)
  have h := (hsq.add_const (‖b - x‖ ^ 2)).div_const (2 * ε)
  have hval : -(2 * (a - s)) / (2 * ε) = -((a - s) / ε) := by field_simp
  rw [hval] at h
  have h4 := h.const_sub C
  have hval2 : -(-((a - s) / ε)) = (a - s) / ε := by ring
  rwa [hval2] at h4

private theorem hasFDerivAt_quadNeg2 (a : ℝ) (b : H) (ε C s : ℝ) (hε : ε ≠ 0) (x : H) :
    HasFDerivAt (fun y : H ↦ C - ((a - s) ^ 2 + ‖b - y‖ ^ 2) / (2 * ε))
      (innerSL ℝ (ε⁻¹ • (b - x))) x := by
  have h := (((hasFDerivAt_norm_sq_const_sub b x).const_add ((a - s) ^ 2)).mul_const
    ((2 * ε)⁻¹)).const_sub C
  refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by
    simp [div_eq_mul_inv])
  ext v
  simp only [_root_.neg_apply, _root_.smul_apply, innerSL_apply_apply,
    inner_neg_left, inner_smul_left, RCLike.conj_to_real, smul_eq_mul]
  field_simp

end DoublingHelpers

section CompactComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- A strict viscosity subsolution of `∂ₜu + F(x, u, Du) = 0` with defect `θ`. -/
def IsStrictSubsolutionOn (F : H → ℝ → H → ℝ) (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H)
    (θ : ℝ) (u : ℝ → H → ℝ) : Prop :=
  ∀ (φ φt : ℝ → H → ℝ) (φx : ℝ → H → H) (t : ℝ) (x : H), t ∈ J → x ∈ X →
    (∀ s y, HasDerivAt (fun σ ↦ φ σ y) (φt s y) s) →
    (∀ s y, HasFDerivAt (fun z ↦ φ s z) (innerSL ℝ (φx s y)) y) →
    Continuous (Function.uncurry φt) →
    Continuous (Function.uncurry φx) →
    IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - φ q.1 q.2) Q (t, x) →
    φt t x + F x (u t x) (φx t x) ≤ -θ

/-- Tilting a subsolution in time (`u(t, x) - e * t`) makes it an `e`-strict subsolution when
`F` is nondecreasing in its value argument and `J ⊆ [0, ∞)`. -/
theorem sub_time_isStrictSubsolutionOn {F : H → ℝ → H → ℝ} {Q : Set (ℝ × H)}
    {J : Set ℝ} {X : Set H}
    (htime : ∀ t ∈ J, 0 ≤ t)
    (hmono : ∀ x ∈ X, ∀ z z' : ℝ, ∀ p : H, z' ≤ z → F x z' p ≤ F x z p)
    {u : ℝ → H → ℝ} (hsub : IsSubsolutionOn F Q J X u) {e : ℝ} (he : 0 < e) :
    IsStrictSubsolutionOn F Q J X e (fun t x ↦ u t x - e * t) := by
  intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  have hψt : ∀ s y, HasDerivAt (fun σ ↦ φ σ y + e * σ) (φt s y + e) s := fun s y ↦
    (hφt s y).add (by simpa using (hasDerivAt_id s).const_mul e)
  have hψx : ∀ s y, HasFDerivAt (fun z ↦ φ s z + e * s) (innerSL ℝ (φx s y)) y := fun s y ↦
    (hφx s y).add_const (e * s)
  have hmax' : IsMaxOn (fun q : ℝ × H ↦ u q.1 q.2 - (φ q.1 q.2 + e * q.1)) Q (t, x) := by
    intro q hq
    have h := hmax hq
    change u q.1 q.2 - e * q.1 - φ q.1 q.2 ≤ u t x - e * t - φ t x at h
    change u q.1 q.2 - (φ q.1 q.2 + e * q.1) ≤ u t x - (φ t x + e * t)
    linarith
  have h := hsub (fun s y ↦ φ s y + e * s) (fun s y ↦ φt s y + e) φx t x ht hx
    hψt hψx (hφtc.add continuous_const) hφxc hmax'
  have hlow : F x (u t x - e * t) (φx t x) ≤ F x (u t x) (φx t x) :=
    hmono x hx (u t x) (u t x - e * t) (φx t x) (by linarith [mul_nonneg he.le (htime t ht)])
  linarith

/-- Spatial equicontinuity near every point of `X`, uniform in slopes and in values
satisfying `P`. -/
def HasLocalSpatialModulus (F : H → ℝ → H → ℝ) (X : Set H) (P : ℝ → Prop) : Prop :=
  ∀ x ∈ X, ∀ η > 0, ∃ r > 0, ∀ c y, c ∈ X → y ∈ X → ‖c - x‖ < r → ‖y - x‖ < r →
    ∀ z : ℝ, ∀ p : H, P z → F c z p - F y z p ≤ η

/-- Admissible contact points are relatively open in the contact set `Q`. -/
def TestDomainIsRelativelyOpen (Q : Set (ℝ × H)) (J : Set ℝ) (X : Set H) : Prop :=
  ∀ q ∈ Q, q ∈ J ×ˢ X → J ×ˢ X ∈ 𝓝[Q] q

/-- **Multidimensional first-order comparison by doubling of variables** on a compact
contact set `Q ⊆ ℝ × H`. Generalizes `PDE.Viscosity.comparison_of_strict_subsolution` from
`ℝ` to an arbitrary real inner-product space `H`. Ref: [crandallishii1992]. -/
@[main_result, cite crandallishii1992 "Section 3, comparison via doubling of variables"
  (relation := specializes)]
theorem comparison_of_strict_subsolution (F : H → ℝ → H → ℝ) (θ C : ℝ)
    {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    (hQc : IsCompact Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hθ : 0 < θ)
    (hmono : ∀ x ∈ X, ∀ z z' : ℝ, ∀ p : H, z' ≤ z → F x z' p ≤ F x z p)
    (hmod : HasLocalSpatialModulus F X (fun _ ↦ True))
    (u v : ℝ → H → ℝ)
    (hu : UpperSemicontinuousOn (Function.uncurry u) Q)
    (hv : LowerSemicontinuousOn (Function.uncurry v) Q)
    (hubdd : ∀ q ∈ Q, |u q.1 q.2| ≤ C)
    (hsub : IsStrictSubsolutionOn F Q J X θ u) (hsuper : IsSupersolutionOn F Q J X v)
    (hboundary : ∀ q ∈ Q, q ∉ J ×ˢ X → u q.1 q.2 ≤ v q.1 q.2) :
    ∀ q ∈ Q, u q.1 q.2 ≤ v q.1 q.2 := by
  by_contra hcon
  simp only [not_forall, not_le] at hcon
  obtain ⟨q₀, hq₀, hlt⟩ := hcon
  have hvneg : UpperSemicontinuousOn (fun q : ℝ × H ↦ -v q.1 q.2) Q := hv.neg
  have huv : UpperSemicontinuousOn (fun q : ℝ × H ↦ u q.1 q.2 - v q.1 q.2) Q := by
    have h := hu.add hvneg
    intro q hq y hy
    exact h q hq y (by dsimp [Function.uncurry] at hy ⊢; linarith)
  obtain ⟨P, hPQ, hPmax⟩ := huv.exists_isMaxOn ⟨q₀, hq₀⟩ hQc
  set σ : ℝ := u P.1 P.2 - v P.1 P.2 with hσdef
  have hσ : 0 < σ := lt_of_lt_of_le (by linarith) (hPmax hq₀)
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ) with hεdef
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by rw [hεdef]; positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  set Φ : ℕ → (ℝ × H) × (ℝ × H) → ℝ := fun n w ↦
    u w.1.1 w.1.2 - v w.2.1 w.2.2
      - ((w.1.1 - w.2.1) ^ 2 + ‖w.1.2 - w.2.2‖ ^ 2) / (2 * ε n) with hΦdef
  have hΦusc : ∀ n, UpperSemicontinuousOn (Φ n) (Q ×ˢ Q) := by
    intro n
    have h1 : UpperSemicontinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦ u w.1.1 w.1.2) (Q ×ˢ Q) :=
      usc_comp_fst hu
    have h2 : UpperSemicontinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦ -v w.2.1 w.2.2) (Q ×ˢ Q) :=
      usc_comp_snd hvneg
    have h3 : ContinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦
        -(((w.1.1 - w.2.1) ^ 2 + ‖w.1.2 - w.2.2‖ ^ 2) / (2 * ε n))) (Q ×ˢ Q) := by fun_prop
    have h4 := (h1.add h2).add h3.upperSemicontinuousOn
    have hfun : Φ n = fun w : (ℝ × H) × (ℝ × H) ↦
        (u w.1.1 w.1.2 + -v w.2.1 w.2.2)
          + -(((w.1.1 - w.2.1) ^ 2 + ‖w.1.2 - w.2.2‖ ^ 2) / (2 * ε n)) := by
      funext w; simp only [hΦdef]; ring
    rw [hfun]
    exact h4
  have hprodc : IsCompact (Q ×ˢ Q) := hQc.prod hQc
  have hprodne : (Q ×ˢ Q).Nonempty := ⟨(q₀, q₀), ⟨hq₀, hq₀⟩⟩
  have hmaxex : ∀ n : ℕ, ∃ w ∈ Q ×ˢ Q, IsMaxOn (Φ n) (Q ×ˢ Q) w :=
    fun n ↦ (hΦusc n).exists_isMaxOn hprodne hprodc
  choose W hWQ hWmax using hmaxex
  have hWmax' : ∀ n, ∀ z ∈ Q ×ˢ Q, Φ n z ≤ Φ n (W n) := fun n z hz ↦ hWmax n hz
  have hpen : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2
      ≤ 4 * C * ε n := by
    intro n
    have h := hWmax' n ((W n).2, (W n).2) ⟨(hWQ n).2, (hWQ n).2⟩
    simp only [hΦdef] at h
    have hz : (((W n).2.1 - (W n).2.1) ^ 2 + ‖(W n).2.2 - (W n).2.2‖ ^ 2) / (2 * ε n) = 0 := by
      simp
    rw [hz] at h
    have h1 := abs_le.mp (hubdd (W n).1 (hWQ n).1)
    have h2 := abs_le.mp (hubdd (W n).2 (hWQ n).2)
    have hεn : 0 < 2 * ε n := by linarith [hεpos n]
    have hle : (((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2) / (2 * ε n)
        ≤ 2 * C := by linarith
    rw [div_le_iff₀ hεn] at hle
    linarith
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ by positivity) hpen ?_
    simpa using hεtend.const_mul (4 * C)
  obtain ⟨A, hAQ, ρ, hρmono, hρtend⟩ := hprodc.tendsto_subseq hWQ
  have hA1 : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 A.1) :=
    (continuous_fst.tendsto _).comp hρtend
  have hA2 : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.2) :=
    (continuous_snd.tendsto _).comp hρtend
  have hd0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
    hdtend.comp hρmono.tendsto_atTop
  have hAeq : A.1 = A.2 := by
    have h1 : A.1.1 = A.2.1 := by
      have hsq : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖]) hd0
      have habs : Tendsto (fun n ↦ |(W (ρ n)).1.1 - (W (ρ n)).2.1|) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.1 - (W (ρ n)).2.1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]; simpa using habs
      have hlim : Tendsto (fun n ↦ (W (ρ n)).1.1 - (W (ρ n)).2.1) atTop (𝓝 (A.1.1 - A.2.1)) :=
        ((continuous_fst.tendsto _).comp hA1).sub ((continuous_fst.tendsto _).comp hA2)
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
    have h2 : A.1.2 = A.2.2 := by
      have hsq : Tendsto (fun n ↦ ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ((W (ρ n)).1.1 - (W (ρ n)).2.1)]) hd0
      have hnrm : Tendsto (fun n ↦ ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖) atTop (𝓝 0) := by
        simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.2 - (W (ρ n)).2.2) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr hnrm
      have hlim : Tendsto (fun n ↦ (W (ρ n)).1.2 - (W (ρ n)).2.2) atTop (𝓝 (A.1.2 - A.2.2)) :=
        ((continuous_snd.tendsto _).comp hA1).sub ((continuous_snd.tendsto _).comp hA2)
      exact sub_eq_zero.mp (tendsto_nhds_unique hlim hzero)
    exact Prod.ext h1 h2
  have hgap : σ ≤ u A.1.1 A.1.2 - v A.1.1 A.1.2 := by
    by_contra hcon2
    push Not at hcon2
    set δ : ℝ := (σ - (u A.1.1 A.1.2 - v A.1.1 A.1.2)) / 2 with hδdef
    have hδ : 0 < δ := by rw [hδdef]; linarith
    have hev1 : ∀ᶠ n in atTop, u (W (ρ n)).1.1 (W (ρ n)).1.2 < u A.1.1 A.1.2 + δ :=
      usc_eventually_lt hu hAQ.1 (fun n ↦ (hWQ (ρ n)).1) hA1
        (y := u A.1.1 A.1.2 + δ) (by dsimp [Function.uncurry]; linarith)
    have hev2 : ∀ᶠ n in atTop, v A.1.1 A.1.2 - δ < v (W (ρ n)).2.1 (W (ρ n)).2.2 := by
      have h := usc_eventually_lt hvneg hAQ.1 (fun n ↦ (hWQ (ρ n)).2)
        (hAeq.symm ▸ hA2) (y := -v A.1.1 A.1.2 + δ) (by linarith)
      filter_upwards [h] with n hn
      linarith
    obtain ⟨n, hn1, hn2⟩ := (hev1.and hev2).exists
    have hM : σ ≤ Φ (ρ n) (W (ρ n)) := by
      have h := hWmax' (ρ n) (P, P) ⟨hPQ, hPQ⟩
      simp only [hΦdef] at h
      have hz : ((P.1 - P.1) ^ 2 + ‖P.2 - P.2‖ ^ 2) / (2 * ε (ρ n)) = 0 := by simp
      rw [hz] at h
      simp only [hσdef]
      linarith
    have hpn : 0 ≤ (((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
        + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) / (2 * ε (ρ n)) := by
      have := hεpos (ρ n); positivity
    simp only [hΦdef] at hM
    linarith
  have hAint : A.1 ∈ J ×ˢ X := by
    by_contra h
    linarith [hboundary A.1 hAQ.1 h]
  obtain ⟨r, hr, hmodr⟩ := hmod A.1.2 hAint.2 (θ / 2) (by linarith)
  have hA2' : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.1) := hAeq.symm ▸ hA2
  have hwithin₁ : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝[Q] A.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA1
      (Filter.Eventually.of_forall fun n ↦ (hWQ (ρ n)).1)
  have hwithin₂ : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝[Q] A.1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA2'
      (Filter.Eventually.of_forall fun n ↦ (hWQ (ρ n)).2)
  have hclose₁ : ∀ᶠ n in atTop, ‖(W (ρ n)).1.2 - A.1.2‖ < r := by
    have h := (((continuous_snd.tendsto _).comp hA1).sub_const A.1.2).norm
    rw [sub_self, norm_zero] at h
    exact h.eventually_lt_const hr
  have hclose₂ : ∀ᶠ n in atTop, ‖(W (ρ n)).2.2 - A.1.2‖ < r := by
    have h := (((continuous_snd.tendsto _).comp hA2').sub_const A.1.2).norm
    rw [sub_self, norm_zero] at h
    exact h.eventually_lt_const hr
  obtain ⟨n, hn₁, hn₂, hclose₁n, hclose₂n⟩ :=
    ((hwithin₁.eventually (hopen A.1 hAQ.1 hAint)).and
      ((hwithin₂.eventually (hopen A.1 hAQ.1 hAint)).and
        (hclose₁.and hclose₂))).exists
  obtain ⟨htbmem, hcbmem⟩ := hn₁
  obtain ⟨hsbmem, hxbmem⟩ := hn₂
  set m : ℕ := ρ n
  set tb : ℝ := (W m).1.1
  set cb : H := (W m).1.2
  set sb : ℝ := (W m).2.1
  set xb : H := (W m).2.2
  have hεm : ε m ≠ 0 := ne_of_gt (hεpos m)
  have hmaxpair : ∀ (a : ℝ) (b : H) (s : ℝ) (x : H),
      (a, b) ∈ Q → (s, x) ∈ Q →
      u a b - v s x - ((a - s) ^ 2 + ‖b - x‖ ^ 2) / (2 * ε m)
        ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m) := fun a b s x h1 h2 ↦
    hWmax' m ((a, b), (s, x)) ⟨h1, h2⟩
  have hsubineq : (tb - sb) / ε m + F cb (u tb cb) ((ε m)⁻¹ • (cb - xb)) ≤ -θ := by
    refine hsub (fun t c ↦ v sb xb + ((t - sb) ^ 2 + ‖c - xb‖ ^ 2) / (2 * ε m))
      (fun s _ ↦ (s - sb) / ε m) (fun _ x ↦ (ε m)⁻¹ • (x - xb)) tb cb htbmem hcbmem
      (fun s x ↦ hasDerivAt_quadPos sb xb (ε m) (v sb xb) s hεm x)
      (fun s x ↦ hasFDerivAt_quadPos2 sb xb (ε m) (v sb xb) s hεm x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair q.1 q.2 sb xb hq (hWQ m).2
    change u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + ‖q.2 - xb‖ ^ 2) / (2 * ε m))
      ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m))
    linarith
  have hsuperineq : 0 ≤ (tb - sb) / ε m + F xb (v sb xb) ((ε m)⁻¹ • (cb - xb)) := by
    refine hsuper (fun s x ↦ u tb cb - ((tb - s) ^ 2 + ‖cb - x‖ ^ 2) / (2 * ε m))
      (fun s _ ↦ (tb - s) / ε m) (fun _ x ↦ (ε m)⁻¹ • (cb - x)) sb xb hsbmem hxbmem
      (fun s x ↦ hasDerivAt_quadNeg tb cb (ε m) (u tb cb) s hεm x)
      (fun s x ↦ hasFDerivAt_quadNeg2 tb cb (ε m) (u tb cb) s hεm x)
      (by fun_prop) (by fun_prop) ?_
    intro q hq
    have h := hmaxpair tb cb q.1 q.2 (hWQ m).1 hq
    change v sb xb - (u tb cb - ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m))
      ≤ v q.1 q.2 - (u tb cb - ((tb - q.1) ^ 2 + ‖cb - q.2‖ ^ 2) / (2 * ε m))
    linarith
  have hMσ : σ ≤ u tb cb - v sb xb - ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m) := by
    have h := hmaxpair P.1 P.2 P.1 P.2 hPQ hPQ
    have hz : ((P.1 - P.1) ^ 2 + ‖P.2 - P.2‖ ^ 2) / (2 * ε m) = 0 := by simp
    rw [hz] at h
    simp only [hσdef]
    linarith
  have hpenpos : 0 ≤ ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m) := by
    have := hεpos m; positivity
  have hvalgap : σ ≤ u tb cb - v sb xb := by linarith
  have hmono' : F cb (v sb xb) ((ε m)⁻¹ • (cb - xb))
      ≤ F cb (u tb cb) ((ε m)⁻¹ • (cb - xb)) :=
    hmono cb hcbmem (u tb cb) (v sb xb) ((ε m)⁻¹ • (cb - xb)) (by linarith)
  have hmod' : F xb (v sb xb) ((ε m)⁻¹ • (cb - xb)) - F cb (v sb xb) ((ε m)⁻¹ • (cb - xb))
      ≤ θ / 2 :=
    hmodr xb cb hxbmem hcbmem hclose₂n hclose₁n (v sb xb) ((ε m)⁻¹ • (cb - xb)) trivial
  linarith

private noncomputable def valClamp (R z : ℝ) : ℝ := max (-R) (min R z)

private theorem valClamp_mem {R z : ℝ} (hR : 0 ≤ R) : |valClamp R z| ≤ R := by
  rw [abs_le, valClamp]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem valClamp_mono {R z z' : ℝ} (h : z' ≤ z) : valClamp R z' ≤ valClamp R z :=
  max_le_max le_rfl (min_le_min le_rfl h)

private theorem valClamp_eq_self {R z : ℝ} (hz : |z| ≤ R) : valClamp R z = z := by
  rw [abs_le] at hz
  unfold valClamp
  rw [min_eq_right hz.2, max_eq_right hz.1]

/-- **Multidimensional comparison for bounded-range solutions on a compact set `Q ⊆ ℝ × H`**,
passing the time tilt `e → 0⁺`. -/
theorem comparison_of_bounded_range (F : H → ℝ → H → ℝ) (T R : ℝ)
    {Q : Set (ℝ × H)} {J : Set ℝ} {X : Set H}
    (hQc : IsCompact Q) (hopen : TestDomainIsRelativelyOpen Q J X)
    (hQtime : ∀ q ∈ Q, q.1 ∈ Icc 0 T) (hJtime : ∀ t ∈ J, 0 ≤ t)
    (htest : J ×ˢ X ⊆ Q) (hR : 0 ≤ R)
    (hmono : ∀ x ∈ X, ∀ z z' : ℝ, ∀ p : H, |z| ≤ R → |z'| ≤ R → z' ≤ z → F x z' p ≤ F x z p)
    (hmod : HasLocalSpatialModulus F X (fun z ↦ |z| ≤ R))
    (u v : ℝ → H → ℝ)
    (hu : UpperSemicontinuousOn (Function.uncurry u) Q)
    (hv : LowerSemicontinuousOn (Function.uncurry v) Q)
    (hub : ∀ q ∈ Q, |u q.1 q.2| ≤ R) (hvb : ∀ q ∈ Q, |v q.1 q.2| ≤ R)
    (hsub : IsSubsolutionOn F Q J X u) (hsuper : IsSupersolutionOn F Q J X v)
    (hboundary : ∀ q ∈ Q, q ∉ J ×ˢ X → u q.1 q.2 ≤ v q.1 q.2) :
    ∀ q ∈ Q, u q.1 q.2 ≤ v q.1 q.2 := by
  set Ft : H → ℝ → H → ℝ := fun x z p ↦ F x (valClamp R z) p
  have hagree : ∀ (x : H) (z : ℝ) (p : H), |z| ≤ R → Ft x z p = F x z p := fun x z p hz ↦ by
    simp only [Ft, valClamp_eq_self hz]
  have hmono' : ∀ x ∈ X, ∀ z z' : ℝ, ∀ p : H, z' ≤ z → Ft x z' p ≤ Ft x z p :=
    fun x hx z z' p h ↦ hmono x hx (valClamp R z) (valClamp R z') p
      (valClamp_mem hR) (valClamp_mem hR) (valClamp_mono h)
  have hmod' : HasLocalSpatialModulus Ft X (fun _ ↦ True) := by
    intro x hx η hη
    obtain ⟨r, hr, h⟩ := hmod x hx η hη
    exact ⟨r, hr, fun c y hc hy hcx hyx z p _ ↦ h c y hc hy hcx hyx _ p (valClamp_mem hR)⟩
  have hsub' : IsSubsolutionOn Ft Q J X u := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
    rw [hagree x (u t x) (φx t x) (hub (t, x) (htest ⟨ht, hx⟩))]
    exact hsub φ φt φx t x ht hx hφt hφx hφtc hφxc hmax
  have hsuper' : IsSupersolutionOn Ft Q J X v := by
    intro φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
    rw [hagree x (v t x) (φx t x) (hvb (t, x) (htest ⟨ht, hx⟩))]
    exact hsuper φ φt φx t x ht hx hφt hφx hφtc hφxc hmin
  rintro ⟨t, x⟩ hq
  have ht : t ∈ Icc 0 T := hQtime (t, x) hq
  have key : ∀ e : ℝ, 0 < e → u t x - e * t ≤ v t x := by
    intro e he
    have hutilt : UpperSemicontinuousOn (fun q : ℝ × H ↦ u q.1 q.2 - e * q.1) Q := by
      have hcont : LowerSemicontinuousOn (fun q : ℝ × H ↦ e * q.1) Q :=
        (Continuous.continuousOn (by fun_prop)).lowerSemicontinuousOn
      have h := hu.add hcont.neg
      intro q hq y hy
      filter_upwards [h q hq y (by dsimp [Function.uncurry] at hy ⊢; linarith)] with z hz
      change u z.1 z.2 - e * z.1 < y
      dsimp [Function.uncurry] at hz
      linarith
    have hbtilt : ∀ q ∈ Q, |u q.1 q.2 - e * q.1| ≤ R + e * T := by
      intro q hq
      have h1 := abs_le.mp (hub q hq)
      have h2 : 0 ≤ e * q.1 := mul_nonneg he.le (hQtime q hq).1
      have h3 : e * q.1 ≤ e * T := mul_le_mul_of_nonneg_left (hQtime q hq).2 he.le
      rw [abs_le]
      exact ⟨by linarith, by linarith⟩
    have hstrict := sub_time_isStrictSubsolutionOn hJtime hmono' hsub' he
    exact comparison_of_strict_subsolution Ft e (R + e * T) hQc hopen he
      hmono' hmod' (fun s y ↦ u s y - e * s) v hutilt hv hbtilt hstrict hsuper'
      (fun z hz hzb ↦ (sub_le_self _ (mul_nonneg he.le (hQtime z hz).1)).trans
        (hboundary z hz hzb)) (t, x) hq
  by_contra hcon
  push Not at hcon
  rcases eq_or_lt_of_le ht.1 with h0 | h0
  · have h := key 1 one_pos
    have ht0 : t = 0 := h0.symm
    change v t x < u t x at hcon
    rw [ht0] at h hcon
    simp at h
    linarith
  · change v t x < u t x at hcon
    have hpos : 0 < u t x - v t x := by linarith
    have h := key ((u t x - v t x) / (2 * t)) (by positivity)
    have hrw : (u t x - v t x) / (2 * t) * t = (u t x - v t x) / 2 := by field_simp
    rw [hrw] at h
    linarith

end CompactComparison

section UnboundedCauchyComparison

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

/-- **Whole-space comparison for unbounded (linear-growth) solutions** of the forward
Hamilton–Jacobi equation `∂ₜu + H(Du) = 0` on `[0, T] × H` (`[FiniteDimensional ℝ H]`),
assuming `H` is globally Lipschitz on slopes (`|H(p) - H(q)| ≤ L_H ‖p - q‖`).

The quadratic barrier `δ e^{λ t} (1 + ‖x‖²)` with `λ = 2 L_H + 1` kills linear growth at
infinity while absorbing the gradient term `L_H ‖2 δ e^{λ t} x‖ ≤ L_H B(t, x)`, so no
boundedness of `u` or `v` is required.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Theorem 3.1" (relation := adapted)]
theorem comparison_cauchy_linear_growth (Ham : H → ℝ) (T L_H M : ℝ)
    (hT : 0 ≤ T) (hLH : 0 ≤ L_H) (hM : 0 ≤ M)
    (hHlip : ∀ p q : H, |Ham p - Ham q| ≤ L_H * ‖p - q‖)
    (u v : ℝ → H → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hugrowth : ∀ t ∈ Icc 0 T, ∀ x : H, u t x ≤ M * (1 + ‖x‖))
    (hvgrowth : ∀ t ∈ Icc 0 T, ∀ x : H, -M * (1 + ‖x‖) ≤ v t x)
    (hsub : IsLocalSubsolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ u)
    (hsuper : IsLocalSupersolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ v)
    (hinit : ∀ x : H, u 0 x ≤ v 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, u t x ≤ v t x := by
  set Q : Set (ℝ × H) := Icc 0 T ×ˢ univ
  by_contra hcon
  push Not at hcon
  obtain ⟨t₀, ht₀, x₀, hgt⟩ := hcon
  set σ₀ : ℝ := u t₀ x₀ - v t₀ x₀
  have hσ₀ : 0 < σ₀ := sub_pos.mpr hgt
  set η : ℝ := σ₀ / (8 * (T + 1))
  have hη : 0 < η := by positivity
  set lam : ℝ := 2 * L_H + 1
  have hlam : 0 < lam := by linarith
  set δ : ℝ := σ₀ / (8 * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2))
  have hδ : 0 < δ := by positivity
  let B : ℝ → H → ℝ := fun t x ↦ δ * Real.exp (lam * t) * (1 + ‖x‖ ^ 2)
  have hB_pos : ∀ t x, 0 < B t x := fun t x ↦ by dsimp [B]; positivity
  have hB_t : ∀ s y, HasDerivAt (fun σ ↦ B σ y) (lam * B s y) s := by
    intro s y
    have h1 : HasDerivAt (fun σ : ℝ ↦ lam * σ) lam s := by
      simpa using (hasDerivAt_id s).const_mul lam
    have h2 : HasDerivAt (fun σ : ℝ ↦ Real.exp (lam * σ)) (Real.exp (lam * s) * lam) s :=
      (Real.hasDerivAt_exp _).comp s h1
    exact ((h2.const_mul δ).mul_const (1 + ‖y‖ ^ 2)).congr_deriv (by dsimp [B]; ring)
  have hB_x : ∀ s y, HasFDerivAt (fun z ↦ B s z)
      (innerSL ℝ ((2 * δ * Real.exp (lam * s)) • y)) y := by
    intro s y
    have h0 := (hasFDerivAt_norm_sq_sub (0 : H) y).const_add 1
    have h := h0.const_mul (δ * Real.exp (lam * s))
    refine (h.congr_fderiv ?_).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      simp [B, sub_zero])
    ext w
    simp only [_root_.smul_apply, innerSL_apply_apply, inner_smul_left,
      RCLike.conj_to_real, smul_eq_mul, sub_zero]
    ring
  have hB_cont : Continuous (Function.uncurry B) := by
    dsimp [B]; fun_prop
  -- Gap at `(t₀, x₀)` for `u - v - B - η t` is at least `σ₀ / 2`.
  have hgap0 : σ₀ / 2 ≤ u t₀ x₀ - v t₀ x₀ - B t₀ x₀ - η * t₀ := by
    have h1 : B t₀ x₀ ≤ σ₀ / 8 := by
      dsimp [B]
      have hexp : Real.exp (lam * t₀) ≤ Real.exp (lam * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht₀.2 hlam.le)
      calc δ * Real.exp (lam * t₀) * (1 + ‖x₀‖ ^ 2)
          ≤ δ * Real.exp (lam * T) * (1 + ‖x₀‖ ^ 2) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp hδ.le) (by positivity)
        _ = σ₀ / 8 := by dsimp [δ]; field_simp
    have h2 : η * t₀ ≤ σ₀ / 8 := by
      dsimp [η]
      have : t₀ ≤ T + 1 := by linarith [ht₀.2]
      calc σ₀ / (8 * (T + 1)) * t₀
          ≤ σ₀ / (8 * (T + 1)) * (T + 1) := by gcongr
        _ = σ₀ / 8 := by field_simp
    linarith
  -- Coercivity radius `R` outside which `u t x - v t x - B t x - η t ≤ 0`.
  set R : ℝ := (4 * M + 1) / δ + 1
  have hR_pos : 0 < R := by positivity
  have houtside : ∀ t ∈ Icc 0 T, ∀ x : H, R < ‖x‖ →
      u t x - v t x - B t x - η * t ≤ 0 := by
    intro t ht x hx
    have h1 : u t x - v t x ≤ 2 * M * (1 + ‖x‖) := by linarith [hugrowth t ht x, hvgrowth t ht x]
    have h2 : δ * (1 + ‖x‖ ^ 2) ≤ B t x := by
      dsimp [B]
      have hexp : 1 ≤ Real.exp (lam * t) := Real.one_le_exp (mul_nonneg hlam.le ht.1)
      have hmul : δ * 1 ≤ δ * Real.exp (lam * t) := mul_le_mul_of_nonneg_left hexp hδ.le
      rw [mul_one] at hmul
      exact mul_le_mul_of_nonneg_right hmul (by positivity)
    have h3 : 2 * M * (1 + ‖x‖) ≤ δ * (1 + ‖x‖ ^ 2) := by
      have hRx : (4 * M + 1) / δ ≤ ‖x‖ := by dsimp [R] at hx; linarith
      have hdx : 4 * M + 1 ≤ δ * ‖x‖ := by
        have := (div_le_iff₀ hδ).mp hRx
        linarith
      have h1x : 1 ≤ ‖x‖ := by
        have : 1 ≤ R := by dsimp [R]; linarith [show 0 ≤ (4 * M + 1) / δ by positivity]
        linarith
      have hprod : (4 * M + 1) * ‖x‖ ≤ δ * ‖x‖ ^ 2 := by
        nlinarith [norm_nonneg x]
      have hlin : 2 * M * (1 + ‖x‖) ≤ (4 * M + 1) * ‖x‖ := by
        nlinarith
      nlinarith
    have h4 : 0 ≤ η * t := mul_nonneg hη.le ht.1
    linarith
  -- Restrict to compact cylinder `K = [0, T] × closedBall 0 (R + 1)`.
  set R₁ : ℝ := R + 1
  set K : Set (ℝ × H) := Icc 0 T ×ˢ Metric.closedBall (0 : H) R₁
  have hKc : IsCompact K := isCompact_Icc.prod (isCompact_closedBall 0 R₁)
  -- For a small `ε > 0`, maximize the doubled functional on `K × K`.
  let G : ℝ → ℝ → H → ℝ → H → ℝ := fun ε_val t x s y ↦
    u t x - v s y - ((t - s) ^ 2 + ‖x - y‖ ^ 2) / (2 * ε_val) - B t x - η * t
  -- Pick sequence `ε n = 1 / (n + 1)` and maximizers `(t_n, x_n, s_n, y_n) ∈ K × K`.
  set ε : ℕ → ℝ := fun n ↦ 1 / (n + 1 : ℝ)
  have hεpos : ∀ n, 0 < ε n := fun n ↦ by positivity
  have hεtend : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hx₀_in_K : (t₀, x₀) ∈ K := by
    refine ⟨ht₀, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_contra hlt
    push Not at hlt
    have := houtside t₀ ht₀ x₀ (by dsimp [R₁] at hlt; linarith)
    linarith
  have hKK_ne : (K ×ˢ K).Nonempty := ⟨((t₀, x₀), (t₀, x₀)), ⟨hx₀_in_K, hx₀_in_K⟩⟩
  have hmax_ex : ∀ n : ℕ, ∃ w ∈ K ×ˢ K,
      IsMaxOn (fun z : (ℝ × H) × (ℝ × H) ↦ G (ε n) z.1.1 z.1.2 z.2.1 z.2.2) (K ×ˢ K) w := by
    intro n
    have hcont : ContinuousOn
        (fun z : (ℝ × H) × (ℝ × H) ↦ G (ε n) z.1.1 z.1.2 z.2.1 z.2.2) (K ×ˢ K) := by
      have huK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ u z.1.1 z.1.2) (K ×ˢ K) :=
        (hu.mono (prod_mono_right (subset_univ _))).comp continuous_fst.continuousOn
          fun z hz ↦ hz.1
      have hvK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ v z.2.1 z.2.2) (K ×ˢ K) :=
        (hv.mono (prod_mono_right (subset_univ _))).comp continuous_snd.continuousOn
          fun z hz ↦ hz.2
      have hB1 : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ B z.1.1 z.1.2) (K ×ˢ K) :=
        (hB_cont.comp continuous_fst).continuousOn
      have hpen : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦
          ((z.1.1 - z.2.1) ^ 2 + ‖z.1.2 - z.2.2‖ ^ 2) / (2 * ε n)) (K ×ˢ K) := by fun_prop
      have hlin : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ η * z.1.1) (K ×ˢ K) := by fun_prop
      exact (((huK.sub hvK).sub hpen).sub hB1).sub hlin
    exact (hKc.prod hKc).exists_isMaxOn hKK_ne hcont
  choose W hWK hWmax using hmax_ex
  -- Uniform bound on `u - v` over `K × K` gives penalty collapse.
  have hCK2 : ∃ D : ℝ, 0 ≤ D ∧
      ∀ p ∈ K, ∀ q ∈ K, u p.1 p.2 - v q.1 q.2 - B p.1 p.2 - η * p.1 ≤ D := by
    have hcont : ContinuousOn (fun w : (ℝ × H) × (ℝ × H) ↦
        u w.1.1 w.1.2 - v w.2.1 w.2.2 - B w.1.1 w.1.2 - η * w.1.1) (K ×ˢ K) := by
      have huK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ u z.1.1 z.1.2) (K ×ˢ K) :=
        (hu.mono (prod_mono_right (subset_univ _))).comp continuous_fst.continuousOn
          fun z hz ↦ hz.1
      have hvK : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ v z.2.1 z.2.2) (K ×ˢ K) :=
        (hv.mono (prod_mono_right (subset_univ _))).comp continuous_snd.continuousOn
          fun z hz ↦ hz.2
      exact ((huK.sub hvK).sub (hB_cont.comp continuous_fst).continuousOn).sub
        (by fun_prop : ContinuousOn (fun z : (ℝ × H) × (ℝ × H) ↦ η * z.1.1) (K ×ˢ K))
    obtain ⟨w₀, _, hw₀⟩ := (hKc.prod hKc).exists_isMaxOn hKK_ne hcont
    refine ⟨max 0 (u w₀.1.1 w₀.1.2 - v w₀.2.1 w₀.2.2 - B w₀.1.1 w₀.1.2 - η * w₀.1.1),
      le_max_left _ _, fun p hp q hq ↦ ?_⟩
    have hm : u p.1 p.2 - v q.1 q.2 - B p.1 p.2 - η * p.1 ≤
        u w₀.1.1 w₀.1.2 - v w₀.2.1 w₀.2.2 - B w₀.1.1 w₀.1.2 - η * w₀.1.1 :=
      hw₀ (show (p, q) ∈ K ×ˢ K from ⟨hp, hq⟩)
    exact hm.trans (le_max_right _ _)
  obtain ⟨D, hDnn, hDbd⟩ := hCK2
  have hGge : ∀ n, σ₀ / 2 ≤ G (ε n) (W n).1.1 (W n).1.2 (W n).2.1 (W n).2.2 := fun n ↦ by
    have h := hWmax n (show ((t₀, x₀), (t₀, x₀)) ∈ K ×ˢ K from ⟨hx₀_in_K, hx₀_in_K⟩)
    have hdiag : G (ε n) t₀ x₀ t₀ x₀ = u t₀ x₀ - v t₀ x₀ - B t₀ x₀ - η * t₀ := by simp [G]
    exact hgap0.trans (hdiag ▸ h)
  have hpen : ∀ n, ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2 ≤ 2 * D * ε n := by
    intro n
    have hge := hGge n
    have hbd := hDbd (W n).1 (hWK n).1 (W n).2 (hWK n).2
    have hεn : 0 < 2 * ε n := by linarith [hεpos n]
    dsimp [G] at hge
    have hle : ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2 ≤ D * (2 * ε n) := by
      rw [← div_le_iff₀ hεn]; linarith
    linarith
  have hdtend : Tendsto
      (fun n ↦ ((W n).1.1 - (W n).2.1) ^ 2 + ‖(W n).1.2 - (W n).2.2‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ by positivity) hpen (by simpa using hεtend.const_mul (2 * D))
  obtain ⟨A, hAK, ρ, hρmono, hρtend⟩ := (hKc.prod hKc).tendsto_subseq hWK
  have hA1 : Tendsto (fun n ↦ (W (ρ n)).1) atTop (𝓝 A.1) :=
    (continuous_fst.tendsto _).comp hρtend
  have hA2 : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.2) :=
    (continuous_snd.tendsto _).comp hρtend
  have hd0 : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
      + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
    hdtend.comp hρmono.tendsto_atTop
  have hAeq : A.1 = A.2 := by
    have h1 : A.1.1 = A.2.1 := by
      have hsq : Tendsto (fun n ↦ ((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖]) hd0
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.1 - (W (ρ n)).2.1) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simpa [Real.sqrt_sq_eq_abs] using hsq.sqrt
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (((continuous_fst.tendsto _).comp hA1).sub ((continuous_fst.tendsto _).comp hA2)) hzero)
    have h2 : A.1.2 = A.2.2 := by
      have hsq : Tendsto (fun n ↦ ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) atTop (𝓝 0) :=
        squeeze_zero (fun _ ↦ sq_nonneg _)
          (fun n ↦ by linarith [sq_nonneg ((W (ρ n)).1.1 - (W (ρ n)).2.1)]) hd0
      have hzero : Tendsto (fun n ↦ (W (ρ n)).1.2 - (W (ρ n)).2.2) atTop (𝓝 0) :=
        tendsto_zero_iff_norm_tendsto_zero.mpr (by
          simpa [Real.sqrt_sq (norm_nonneg _)] using hsq.sqrt)
      exact sub_eq_zero.mp (tendsto_nhds_unique
        (((continuous_snd.tendsto _).comp hA1).sub ((continuous_snd.tendsto _).comp hA2)) hzero)
    exact Prod.ext h1 h2
  have hA_gap : σ₀ / 2 ≤ u A.1.1 A.1.2 - v A.1.1 A.1.2 - B A.1.1 A.1.2 - η * A.1.1 := by
    have hlim : Tendsto
        (fun n ↦ u (W (ρ n)).1.1 (W (ρ n)).1.2 - v (W (ρ n)).2.1 (W (ρ n)).2.2
          - B (W (ρ n)).1.1 (W (ρ n)).1.2 - η * (W (ρ n)).1.1)
        atTop (𝓝 (u A.1.1 A.1.2 - v A.1.1 A.1.2 - B A.1.1 A.1.2 - η * A.1.1)) := by
      have huA : Tendsto (fun n ↦ u (W (ρ n)).1.1 (W (ρ n)).1.2) atTop (𝓝 (u A.1.1 A.1.2)) :=
        (hu A.1 ⟨hAK.1.1, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hA1
            (Eventually.of_forall fun n ↦ ⟨(hWK (ρ n)).1.1, mem_univ _⟩))
      have hvA : Tendsto (fun n ↦ v (W (ρ n)).2.1 (W (ρ n)).2.2) atTop (𝓝 (v A.1.1 A.1.2)) :=
        (hv A.1 ⟨hAK.1.1, mem_univ _⟩).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ (hAeq.symm ▸ hA2)
            (Eventually.of_forall fun n ↦ ⟨(hWK (ρ n)).2.1, mem_univ _⟩))
      have hBA : Tendsto (fun n ↦ B (W (ρ n)).1.1 (W (ρ n)).1.2) atTop (𝓝 (B A.1.1 A.1.2)) :=
        (hB_cont.tendsto _).comp hA1
      have hlinA : Tendsto (fun n ↦ η * (W (ρ n)).1.1) atTop (𝓝 (η * A.1.1)) :=
        ((continuous_const.mul continuous_fst).tendsto _).comp hA1
      exact ((huA.sub hvA).sub hBA).sub hlinA
    refine ge_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
    have hge := hGge (ρ n)
    have hpn : 0 ≤ (((W (ρ n)).1.1 - (W (ρ n)).2.1) ^ 2
        + ‖(W (ρ n)).1.2 - (W (ρ n)).2.2‖ ^ 2) / (2 * ε (ρ n)) := by
      have := hεpos (ρ n); positivity
    dsimp [G] at hge
    linarith
  -- Limit point must satisfy `0 < A.1.1` (by initial ordering) and `‖A.1.2‖ ≤ R < R₁` (by barrier).
  have hAt_pos : 0 < A.1.1 := by
    rcases eq_or_lt_of_le hAK.1.1.1 with h0 | hpos
    · have hi := hinit A.1.2
      rw [← h0] at hA_gap
      have hB0 : 0 < B 0 A.1.2 := hB_pos 0 A.1.2
      linarith
    · exact hpos
  have hAx_lt : ‖A.1.2‖ < R₁ := by
    by_contra hge
    push Not at hge
    have hout := houtside A.1.1 hAK.1.1 A.1.2 (by dsimp [R₁] at hge; linarith)
    linarith
  -- Eventually both `(W (ρ n)).1` and `(W (ρ n)).2` lie in the interior `(0, T] × openBall 0 R₁`.
  have hA2' : Tendsto (fun n ↦ (W (ρ n)).2) atTop (𝓝 A.1) := hAeq.symm ▸ hA2
  have ht1 : ∀ᶠ n in atTop, 0 < (W (ρ n)).1.1 :=
    ((continuous_fst.tendsto _).comp hA1).eventually (Ioi_mem_nhds hAt_pos)
  have ht2 : ∀ᶠ n in atTop, 0 < (W (ρ n)).2.1 :=
    ((continuous_fst.tendsto _).comp hA2').eventually (Ioi_mem_nhds hAt_pos)
  have hx1 : ∀ᶠ n in atTop, ‖(W (ρ n)).1.2‖ < R₁ :=
    (((continuous_snd.tendsto _).comp hA1).norm).eventually (Iio_mem_nhds hAx_lt)
  have hx2 : ∀ᶠ n in atTop, ‖(W (ρ n)).2.2‖ < R₁ :=
    (((continuous_snd.tendsto _).comp hA2').norm).eventually (Iio_mem_nhds hAx_lt)
  obtain ⟨n, htn1, htn2, hxn1, hxn2⟩ := (ht1.and (ht2.and (hx1.and hx2))).exists
  set m : ℕ := ρ n
  set tb : ℝ := (W m).1.1
  set cb : H := (W m).1.2
  set sb : ℝ := (W m).2.1
  set xb : H := (W m).2.2
  have htb_mem : tb ∈ Ioc 0 T := ⟨htn1, (hWK m).1.1.2⟩
  have hsb_mem : sb ∈ Ioc 0 T := ⟨htn2, (hWK m).2.1.2⟩
  have hεm : ε m ≠ 0 := ne_of_gt (hεpos m)
  -- Local radius keeping perturbations inside `K`.
  set r₁ : ℝ := min (R₁ - ‖cb‖) (R₁ - ‖xb‖)
  have hr₁ : 0 < r₁ := lt_min (sub_pos.mpr hxn1) (sub_pos.mpr hxn2)
  have hball_sub_1 : ∀ q : ℝ × H, q ∈ Q ∩ Metric.ball (tb, cb) r₁ → q ∈ K := by
    rintro ⟨t, x⟩ ⟨hqQ, hqB⟩
    refine ⟨hqQ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖x - cb‖ < r₁ := by
      have hmem : dist (t, x) (tb, cb) < r₁ := Metric.mem_ball.mp hqB
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hmem
      exact lt_of_le_of_lt (le_max_right _ _) hmem
    have htri : ‖x‖ ≤ ‖cb‖ + ‖x - cb‖ := by
      simpa [add_comm] using norm_add_le (x - cb) cb
    linarith [min_le_left (R₁ - ‖cb‖) (R₁ - ‖xb‖)]
  have hball_sub_2 : ∀ q : ℝ × H, q ∈ Q ∩ Metric.ball (sb, xb) r₁ → q ∈ K := by
    rintro ⟨s, y⟩ ⟨hqQ, hqB⟩
    refine ⟨hqQ.1, ?_⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hd : ‖y - xb‖ < r₁ := by
      have hmem : dist (s, y) (sb, xb) < r₁ := Metric.mem_ball.mp hqB
      rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm] at hmem
      exact lt_of_le_of_lt (le_max_right _ _) hmem
    have htri : ‖y‖ ≤ ‖xb‖ + ‖y - xb‖ := by
      simpa [add_comm] using norm_add_le (y - xb) xb
    linarith [min_le_right (R₁ - ‖cb‖) (R₁ - ‖xb‖)]
  -- Test function for subsolution `u` at `(tb, cb)`.
  set p : H := (ε m)⁻¹ • (cb - xb)
  set gB : H := (2 * δ * Real.exp (lam * tb)) • cb
  have hsub_ineq : (tb - sb) / ε m + lam * B tb cb + η + Ham (p + gB) ≤ 0 := by
    refine hsub
      (fun t x ↦ v sb xb + ((t - sb) ^ 2 + ‖x - xb‖ ^ 2) / (2 * ε m) + B t x + η * t)
      (fun t x ↦ (t - sb) / ε m + lam * B t x + η)
      (fun t x ↦ (ε m)⁻¹ • (x - xb) + (2 * δ * Real.exp (lam * t)) • x)
      tb cb htb_mem (mem_univ cb) ?_ ?_ ?_ ?_ ⟨r₁, hr₁, ?_⟩
    · intro s y
      have h1 := hasDerivAt_quadPos sb xb (ε m) (v sb xb) s hεm y
      have h2 := hB_t s y
      have h3 : HasDerivAt (fun σ : ℝ ↦ η * σ) η s := by
        simpa using (hasDerivAt_id s).const_mul η
      exact (h1.add h2).add h3
    · intro s y
      have h1 := hasFDerivAt_quadPos2 sb xb (ε m) (v sb xb) s hεm y
      have h2 := hB_x s y
      have h3 := (h1.add h2).add_const (η * s)
      refine h3.congr_fderiv ?_
      ext w
      simp [innerSL_apply_apply]
    · dsimp [B]; fun_prop
    · fun_prop
    · intro q hq
      have hqK := hball_sub_1 q hq
      have hm := hWmax m (show (q, (W m).2) ∈ K ×ˢ K from ⟨hqK, (hWK m).2⟩)
      change G (ε m) q.1 q.2 sb xb ≤ G (ε m) tb cb sb xb at hm
      dsimp [G] at hm
      change u q.1 q.2 - (v sb xb + ((q.1 - sb) ^ 2 + ‖q.2 - xb‖ ^ 2) / (2 * ε m)
          + B q.1 q.2 + η * q.1)
        ≤ u tb cb - (v sb xb + ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m)
          + B tb cb + η * tb)
      linarith
  -- Test function for supersolution `v` at `(sb, xb)`.
  have hsuper_ineq : 0 ≤ (tb - sb) / ε m + Ham p := by
    refine hsuper
      (fun s y ↦ u tb cb - ((tb - s) ^ 2 + ‖cb - y‖ ^ 2) / (2 * ε m) - B tb cb - η * tb)
      (fun s _ ↦ (tb - s) / ε m)
      (fun _ y ↦ (ε m)⁻¹ • (cb - y))
      sb xb hsb_mem (mem_univ xb) ?_ ?_ (by fun_prop) (by fun_prop) ⟨r₁, hr₁, ?_⟩
    · intro s y
      have h1 := (hasDerivAt_quadNeg tb cb (ε m) (u tb cb) s hεm y).sub_const (B tb cb)
      exact h1.sub_const (η * tb)
    · intro s y
      have h1 := (hasFDerivAt_quadNeg2 tb cb (ε m) (u tb cb) s hεm y).sub_const (B tb cb)
      exact h1.sub_const (η * tb)
    · intro q hq
      have hqK := hball_sub_2 q hq
      have hm := hWmax m (show ((W m).1, q) ∈ K ×ˢ K from ⟨(hWK m).1, hqK⟩)
      change G (ε m) tb cb q.1 q.2 ≤ G (ε m) tb cb sb xb at hm
      dsimp [G] at hm
      change v sb xb - (u tb cb - ((tb - sb) ^ 2 + ‖cb - xb‖ ^ 2) / (2 * ε m)
          - B tb cb - η * tb)
        ≤ v q.1 q.2 - (u tb cb - ((tb - q.1) ^ 2 + ‖cb - q.2‖ ^ 2) / (2 * ε m)
          - B tb cb - η * tb)
      linarith
  -- Subtract and apply Lipschitz continuity of `Ham` + `lam = 2 * L_H + 1`.
  have hdiff_H : Ham p - Ham (p + gB) ≤ L_H * ‖gB‖ := by
    have h := hHlip p (p + gB)
    have hsubp : ‖p - (p + gB)‖ = ‖gB‖ := by simp
    rw [hsubp] at h
    exact (le_abs_self _).trans h
  have hgB_le : ‖gB‖ ≤ 2 * B tb cb := by
    dsimp [gB, B]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hquad : ‖cb‖ ≤ 1 + ‖cb‖ ^ 2 := by nlinarith [sq_nonneg (‖cb‖ - 1 / 2)]
    have hmul := mul_le_mul_of_nonneg_left hquad
      (show 0 ≤ 2 * δ * Real.exp (lam * tb) by positivity)
    linarith
  have hlamB : L_H * ‖gB‖ ≤ lam * B tb cb := by
    have hB0 : 0 ≤ B tb cb := (hB_pos tb cb).le
    dsimp [lam]
    nlinarith
  linarith

/-- **Uniqueness for the forward Hamilton–Jacobi Cauchy problem** `∂ₜu + H(Du) = 0` on
`[0, T] × H` for continuous linear-growth viscosity solutions with a globally Lipschitz
Hamiltonian `H`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Theorem 3.1" (relation := adapted)]
theorem uniqueness_cauchy_linear_growth (Ham : H → ℝ) (T L_H M : ℝ)
    (hT : 0 ≤ T) (hLH : 0 ≤ L_H) (hM : 0 ≤ M)
    (hHlip : ∀ p q : H, |Ham p - Ham q| ≤ L_H * ‖p - q‖)
    (u v : ℝ → H → ℝ)
    (hu : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ))
    (hv : ContinuousOn (Function.uncurry v) (Icc 0 T ×ˢ univ))
    (hugrowth : ∀ t ∈ Icc 0 T, ∀ x : H, |u t x| ≤ M * (1 + ‖x‖))
    (hvgrowth : ∀ t ∈ Icc 0 T, ∀ x : H, |v t x| ≤ M * (1 + ‖x‖))
    (hsub_u : IsLocalSubsolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ u)
    (hsup_u : IsLocalSupersolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ u)
    (hsub_v : IsLocalSubsolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ v)
    (hsup_v : IsLocalSupersolutionOn (fun _ _ p ↦ Ham p) (Icc 0 T ×ˢ univ) (Ioc 0 T) univ v)
    (hinit : ∀ x : H, u 0 x = v 0 x) :
    ∀ t ∈ Icc 0 T, ∀ x : H, u t x = v t x := fun t ht x ↦
  le_antisymm
    (comparison_cauchy_linear_growth Ham T L_H M hT hLH hM hHlip u v hu hv
      (fun s hs y ↦ (le_abs_self _).trans (hugrowth s hs y))
      (fun s hs y ↦ by linarith [(abs_le.mp (hvgrowth s hs y)).1])
      hsub_u hsup_v (fun y ↦ (hinit y).le) t ht x)
    (comparison_cauchy_linear_growth Ham T L_H M hT hLH hM hHlip v u hv hu
      (fun s hs y ↦ (le_abs_self _).trans (hvgrowth s hs y))
      (fun s hs y ↦ by linarith [(abs_le.mp (hugrowth s hs y)).1])
      hsub_v hsup_u (fun y ↦ (hinit y).ge) t ht x)

end UnboundedCauchyComparison

end OptimizationDynamics.PDE.Viscosity.Multidim
