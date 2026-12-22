/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanCalculus
public import OptimizationDynamics.Operator.Resolvent
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Bregman Resolvents and Legendre Proximal Operators on Banach Spaces (`7.15`)

Generalizes proximal operators and monotone-operator resolvents from Hilbert spaces to arbitrary
real Banach spaces `E` equipped with a set-relative Bregman regularizer
`ψ : BregmanRegularizerOn E s t` (`OptimizationDynamics/Geometry/BregmanOn.lean`) or a Legendre
potential `f : E → ℝ` (`[bregman1967]`, `[bauschke2017]`).

## Main definitions
* `BanachSetValued E`: set-valued operators `E → Set (StrongDual ℝ E)` with `IsMonotone`, `zeros`,
  and `ofFDeriv`.
* `IsLegendreOn U f`: open convex domain, strict convexity, Fréchet differentiability on `U`, and
  essential smoothness (`‖fderiv ℝ f (x n)‖ → ∞` toward `frontier U`).
* `bregmanResolvent A ψ γ`: the Bregman resolvent `(∇ψ + γ A)⁻¹ ∘ ∇ψ`.
* `bregmanProx g ψ γ`: Bregman proximal minimization `argmin_{y ∈ s} (g y + γ⁻¹ D_ψ(y, x))`.

## Main results
* `bregman_resolvent_firmly_nonexpansive`: `D`-firm nonexpansiveness of Bregman resolvents.
* `bregman_resolvent_single_valued_and_fixed_points`: single-valuedness for strictly convex `ψ`
  and exact equivalence `x ∈ bregmanResolvent A ψ γ x ↔ x ∈ A.zeros`.
* `bregman_prox_eq_subdiff_resolvent`: equivalence between Bregman prox optimality and the
  Bregman resolvent of `fderiv ℝ g`, plus the exact three-point descent inequality.
* `bregman_proximal_point_fejer_and_sublinear`: Banach-space Bregman Fejér monotonicity,
  `O(1 / ∑ γ_k)` proximal sublinear gap bound, and exact Hilbert-space reduction to
  `SetValuedOperator.resolvent`.
-/

@[expose] public section

open Set Filter
open scoped Topology InnerProductSpace

namespace OptimizationDynamics

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A set-valued operator from a real normed space `E` into its continuous dual `E*`. -/
abbrev BanachSetValued (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → Set (StrongDual ℝ E)

namespace BanachSetValued

/-- Monotonicity of a set-valued operator `A : E → 2^{E*}`. -/
def IsMonotone (A : BanachSetValued E) : Prop :=
  ∀ ⦃x y : E⦄ ⦃u v : StrongDual ℝ E⦄, u ∈ A x → v ∈ A y → 0 ≤ (u - v) (x - y)

/-- The zero set `{x | 0 ∈ A x}`. -/
def zeros (A : BanachSetValued E) : Set E := {x | (0 : StrongDual ℝ E) ∈ A x}

/-- Single-valued operator given by the Fréchet derivative of a scalar function `g : E → ℝ`. -/
noncomputable def ofFDeriv (g : E → ℝ) : BanachSetValued E := fun x ↦ {fderiv ℝ g x}

open scoped Classical in
/-- The Fréchet derivative of a differentiable convex function on `U` is monotone on `U`
(embedded as `{fderiv ℝ g x}` for `x ∈ U` and `∅` otherwise). -/
noncomputable def ofFDerivOn (U : Set E) (g : E → ℝ) : BanachSetValued E :=
  fun x ↦ if x ∈ U then {fderiv ℝ g x} else ∅

theorem isMonotone_ofFDerivOn {U : Set E} {g : E → ℝ} (hU : IsOpen U)
    (hg : ConvexOn ℝ U g) (hd : DifferentiableOn ℝ g U) :
    (ofFDerivOn U g).IsMonotone := by
  intro x y u v hu hv
  by_cases hx : x ∈ U
  · by_cases hy : y ∈ U
    · simp only [ofFDerivOn, ite_eq_left hx, ite_eq_left hy, mem_singleton_iff] at hu hv
      subst hu; subst hv
      have hdx := (hd x hx).differentiableAt (hU.mem_nhds hx)
      have hdy := (hd y hy).differentiableAt (hU.mem_nhds hy)
      have h1 : fderiv ℝ g x (y - x) ≤ g y - g x :=
        hg.fderiv_apply_sub_le hx hy hdx.hasFDerivAt
      have h2 : fderiv ℝ g y (x - y) ≤ g x - g y :=
        hg.fderiv_apply_sub_le hy hx hdy.hasFDerivAt
      change 0 ≤ fderiv ℝ g x (x - y) - fderiv ℝ g y (x - y)
      have hneg : fderiv ℝ g x (y - x) = -fderiv ℝ g x (x - y) := by
        rw [← map_neg, neg_sub]
      linarith
    · simp [ofFDerivOn, hy] at hv
  · simp [ofFDerivOn, hx] at hu

end BanachSetValued

/-- A Legendre-type potential on an open convex set `U ⊆ E`: nonempty open convex domain,
strictly convex, Fréchet differentiable on `U`, and essentially smooth (gradient norms blow up
along every sequence in `U` approaching `frontier U`). -/
structure IsLegendreOn (U : Set E) (f : E → ℝ) : Prop where
  /-- The domain `U` is nonempty. -/
  nonempty : U.Nonempty
  /-- The domain `U` is open. -/
  isOpen : IsOpen U
  /-- `f` is strictly convex on `U`. -/
  strictConvexOn : StrictConvexOn ℝ U f
  /-- `f` is Fréchet differentiable on `U`. -/
  differentiableOn : DifferentiableOn ℝ f U
  /-- Essential smoothness: `‖fderiv ℝ f (x n)‖ → ∞` as `x n ∈ U` approaches `frontier U`. -/
  essentiallySmooth : ∀ (x : ℕ → E) (x₀ : E),
    (∀ n, x n ∈ U) → x₀ ∈ frontier U → Tendsto x atTop (𝓝 x₀) →
    Tendsto (fun n ↦ ‖fderiv ℝ f (x n)‖) atTop atTop

/-- Every Legendre potential induces a set-relative Bregman regularizer on `(U, U)` whose
divergence is nonnegative and vanishes iff `x = y`. -/
theorem IsLegendreOn.divergence_nonneg_and_eq_zero {U : Set E} {f : E → ℝ}
    (hf : IsLegendreOn U f) {x y : E} (hx : x ∈ U) (hy : y ∈ U) :
    0 ≤ bregmanDivergence f x y ∧ (bregmanDivergence f x y = 0 ↔ x = y) :=
  bregman_nonneg_and_eq_zero hf.strictConvexOn hx hy
    ((hf.differentiableOn y hy).differentiableAt (hf.isOpen.mem_nhds hy))

/-- The **Bregman resolvent** `R_{γA}^ψ(x) = {y ∈ t | γ⁻¹ (∇ψ x - ∇ψ y) ∈ A y}` associated with
a set-valued operator `A : E → 2^{E*}` and a set-relative Bregman regularizer `ψ`. -/
def bregmanResolvent {s t : Set E} (A : BanachSetValued E) (ψ : BregmanRegularizerOn E s t)
    (γ : ℝ) (x : E) : Set E :=
  {y | y ∈ t ∧ γ⁻¹ • (ψ.gradient x - ψ.gradient y) ∈ A y}

/-- The **Bregman proximal set** `prox_γ^ψ g(x) = argmin_{y ∈ s} (g y + γ⁻¹ D_ψ(y, x))`. -/
def bregmanProx {s t : Set E} (g : E → ℝ) (ψ : BregmanRegularizerOn E s t)
    (γ : ℝ) (x : E) : Set E :=
  {y | y ∈ s ∧ IsMinOn (fun u ↦ g u + γ⁻¹ * ψ.divergence u x) s y}

/-- **Bregman firm nonexpansiveness of the Bregman resolvent (`7.15`, `[bregman1967]`).**
For any monotone set-valued operator `A : E → 2^{E*}`, any set-relative Bregman regularizer
`ψ : BregmanRegularizerOn E s t` on an arbitrary real normed space `E`, and any `γ > 0`, every
pair of resolvent points `u ∈ R_{γA}^ψ(x)`, `v ∈ R_{γA}^ψ(y)` satisfies the `D`-firm
nonexpansiveness inequality:
`D_ψ(u, v) + D_ψ(v, u) ≤ (ψ.gradient x - ψ.gradient y) (u - v)`.

This formalization differs from `[bregman1967]` by proving `D`-firmness for arbitrary monotone
set-valued dual operators `E → 2^{E*}` and set-relative Bregman regularizers on general real
normed spaces without finite-dimensionality or Legendre boundary assumptions. -/
@[main_result, cite bregman1967 "Bregman divergence and projection inequalities"
  (relation := adapted)]
theorem bregman_resolvent_firmly_nonexpansive {s t : Set E}
    {A : BanachSetValued E} (hA : A.IsMonotone) (ψ : BregmanRegularizerOn E s t)
    {γ : ℝ} (hγ : 0 < γ) {x y u v : E}
    (hu : u ∈ bregmanResolvent A ψ γ x) (hv : v ∈ bregmanResolvent A ψ γ y) :
    ψ.divergence u v + ψ.divergence v u ≤ (ψ.gradient x - ψ.gradient y) (u - v) := by
  have hmono : 0 ≤ (γ⁻¹ • (ψ.gradient x - ψ.gradient u) -
      γ⁻¹ • (ψ.gradient y - ψ.gradient v)) (u - v) := hA hu.2 hv.2
  have hmul : 0 ≤ γ * ((γ⁻¹ • (ψ.gradient x - ψ.gradient u) -
      γ⁻¹ • (ψ.gradient y - ψ.gradient v)) (u - v)) := mul_nonneg hγ.le hmono
  have hcancel : γ * ((γ⁻¹ • (ψ.gradient x - ψ.gradient u) -
      γ⁻¹ • (ψ.gradient y - ψ.gradient v)) (u - v)) =
      (ψ.gradient x - ψ.gradient y) (u - v) - (ψ.gradient u - ψ.gradient v) (u - v) := by
    simp only [sub_apply, smul_apply, smul_eq_mul]
    field_simp [hγ.ne']
    ring
  rw [hcancel, ← ψ.divergence_add_divergence_swap u v] at hmul
  linarith

/-- **Single-valuedness and fixed-point characterization of Bregman resolvents (`7.15`,
`[bregman1967]`).** On an arbitrary real normed space `E` with a Legendre potential `f` on `U`
(inducing `ψ = BregmanRegularizerOn.ofDifferentiableConvex`) and a monotone operator `A`:
1. for every `γ > 0` and `x ∈ E`, `bregmanResolvent A ψ γ x` is a subsingleton (at most one
   element);
2. for every `γ > 0` and `x ∈ U`, `x ∈ bregmanResolvent A ψ γ x ↔ x ∈ A.zeros`.

This formalization differs from `[bregman1967]` by stating single-valuedness and fixed-point
equivalence for general set-valued dual monotone operators on arbitrary real normed spaces. -/
@[main_result, cite bregman1967 "Bregman divergence strict positivity"
  (relation := adapted)]
theorem bregman_resolvent_single_valued_and_fixed_points {U : Set E} {f : E → ℝ}
    (hf : IsLegendreOn U f) {A : BanachSetValued E} (hA : A.IsMonotone)
    {γ : ℝ} (hγ : 0 < γ) :
    let ψ := BregmanRegularizerOn.ofDifferentiableConvex
      hf.isOpen hf.strictConvexOn.convexOn hf.differentiableOn
    (∀ x, (bregmanResolvent A ψ γ x).Subsingleton) ∧
    (∀ x ∈ U, x ∈ bregmanResolvent A ψ γ x ↔ x ∈ A.zeros) := by
  intro ψ
  constructor
  · intro x u hu v hv
    have hfirm := bregman_resolvent_firmly_nonexpansive hA ψ hγ hu hv
    simp only [sub_self, zero_apply] at hfirm
    have hdu := (hf.divergence_nonneg_and_eq_zero hu.1 hv.1).1
    have hdv := (hf.divergence_nonneg_and_eq_zero hv.1 hu.1).1
    have hsum : ψ.divergence u v = 0 := by
      change bregmanDivergence f u v = 0
      change bregmanDivergence f u v + bregmanDivergence f v u ≤ 0 at hfirm
      linarith
    exact (hf.divergence_nonneg_and_eq_zero hu.1 hv.1).2.mp hsum
  · intro x hx
    simp only [bregmanResolvent, mem_ofPred_eq, sub_self, smul_zero, BanachSetValued.zeros]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx, h⟩⟩

/-- **Bregman proximal operator ↔ Bregman resolvent equivalence and three-point descent (`7.15`,
`[bregman1967]`).** For a convex Fréchet-differentiable objective `g` on an open convex set `U`
containing `y ∈ U`, a Legendre potential `f` on `U`, and `γ > 0`:
1. `y ∈ bregmanProx g ψ γ x ↔ y ∈ bregmanResolvent (BanachSetValued.ofFDerivOn U g) ψ γ x`;
2. every `y ∈ bregmanProx g ψ γ x` satisfies the exact Bregman three-point descent inequality
   `γ * (g y - g u) ≤ D_ψ(u, x) - D_ψ(u, y) - D_ψ(y, x)` for all `u ∈ U`.

This formalization differs from `[bregman1967]` by giving the exact Banach-space equivalence
between Bregman proximal minimization and the Fréchet-subdifferential Bregman resolvent without
requiring finite-dimensionality or coercivity of `g`. -/
@[main_result, cite bregman1967 "Bregman proximal step and three-point inequality"
  (relation := adapted)]
theorem bregman_prox_eq_subdiff_resolvent {U : Set E} {f g : E → ℝ}
    (hf : IsLegendreOn U f) (hg : ConvexOn ℝ U g) (hgd : DifferentiableOn ℝ g U)
    {γ : ℝ} (hγ : 0 < γ) {x y : E} (hy : y ∈ U) :
    let ψ := BregmanRegularizerOn.ofDifferentiableConvex
      hf.isOpen hf.strictConvexOn.convexOn hf.differentiableOn
    (y ∈ bregmanProx g ψ γ x ↔
      y ∈ bregmanResolvent (BanachSetValued.ofFDerivOn U g) ψ γ x) ∧
    (y ∈ bregmanProx g ψ γ x →
      ∀ u ∈ U, γ * (g y - g u) ≤ ψ.divergence u x - ψ.divergence u y - ψ.divergence y x) := by
  intro ψ
  have hdy : DifferentiableAt ℝ g y := (hgd y hy).differentiableAt (hf.isOpen.mem_nhds hy)
  have hfy : DifferentiableAt ℝ f y :=
    (hf.differentiableOn y hy).differentiableAt (hf.isOpen.mem_nhds hy)
  have hgrad_eq : ∀ u : E, (fderiv ℝ (fun z ↦ g z + γ⁻¹ * ψ.divergence z x) y) u =
      (fderiv ℝ g y - γ⁻¹ • (ψ.gradient x - ψ.gradient y)) u := by
    intro u
    have hd_div : HasFDerivAt (fun z ↦ ψ.divergence z x) (ψ.gradient y - ψ.gradient x) y := by
      change HasFDerivAt (fun z ↦ f z - f x - fderiv ℝ f x (z - x))
        (fderiv ℝ f y - fderiv ℝ f x) y
      have h1 : HasFDerivAt (fun z ↦ f z - f x) (fderiv ℝ f y) y :=
        (hfy.hasFDerivAt.sub (hasFDerivAt_const (f x) y)).congr_fderiv (sub_zero _)
      have h2 : HasFDerivAt (fun z ↦ fderiv ℝ f x (z - x)) (fderiv ℝ f x) y :=
        ((fderiv ℝ f x).hasFDerivAt.comp y
          ((hasFDerivAt_id y).sub (hasFDerivAt_const x y))).congr_fderiv (by ext v; simp)
      exact h1.sub h2
    have htot : HasFDerivAt (fun z ↦ g z + γ⁻¹ * ψ.divergence z x)
        (fderiv ℝ g y + γ⁻¹ • (ψ.gradient y - ψ.gradient x)) y :=
      hdy.hasFDerivAt.add (hd_div.const_mul γ⁻¹)
    rw [htot.fderiv]
    simp only [add_apply, sub_apply, smul_apply, smul_eq_mul]
    ring
  have hiff : y ∈ bregmanProx g ψ γ x ↔
      y ∈ bregmanResolvent (BanachSetValued.ofFDerivOn U g) ψ γ x := by
    constructor
    · rintro ⟨_, hmin⟩
      refine ⟨hy, ?_⟩
      simp only [BanachSetValued.ofFDerivOn, ite_eq_left hy, mem_singleton_iff]
      have hloc : IsLocalMin (fun u ↦ g u + γ⁻¹ * ψ.divergence u x) y :=
        hmin.isLocalMin (hf.isOpen.mem_nhds hy)
      have hzero : fderiv ℝ (fun u ↦ g u + γ⁻¹ * ψ.divergence u x) y = 0 := hloc.fderiv_eq_zero
      ext u
      have hu := congrArg (fun L : StrongDual ℝ E ↦ L u) hzero
      rw [hgrad_eq u, zero_apply, sub_apply] at hu
      linarith
    · rintro ⟨_, hmem⟩
      simp only [BanachSetValued.ofFDerivOn, ite_eq_left hy, mem_singleton_iff] at hmem
      refine ⟨hy, fun u hu ↦ ?_⟩
      have hconv_g : fderiv ℝ g y (u - y) ≤ g u - g y :=
        hg.fderiv_apply_sub_le hy hu hdy.hasFDerivAt
      have h3 : (ψ.gradient y - ψ.gradient x) (u - y) =
          ψ.divergence u x - ψ.divergence u y - ψ.divergence y x := ψ.three_point u x y
      have hduy : 0 ≤ ψ.divergence u y := ψ.divergence_nonneg hu hy
      have hlin : fderiv ℝ g y (u - y) = γ⁻¹ * (ψ.gradient x - ψ.gradient y) (u - y) := by
        rw [← hmem]; simp [smul_eq_mul]
      have hmul : γ⁻¹ * (ψ.divergence u x - ψ.divergence u y - ψ.divergence y x) =
          -γ⁻¹ * (ψ.gradient x - ψ.gradient y) (u - y) := by
        rw [← h3]; simp only [sub_apply]; ring
      have hgoal_sub : 0 ≤ (g u - g y) + γ⁻¹ * (ψ.divergence u x - ψ.divergence y x) := by
        have : γ⁻¹ * ψ.divergence u y ≥ 0 := mul_nonneg (inv_nonneg.mpr hγ.le) hduy
        linarith [hconv_g, hlin, hmul]
      change g y + γ⁻¹ * ψ.divergence y x ≤ g u + γ⁻¹ * ψ.divergence u x
      linarith
  refine ⟨hiff, fun hprox u hu ↦ ?_⟩
  have hres := hiff.mp hprox
  simp only [bregmanResolvent, mem_ofPred_eq, BanachSetValued.ofFDerivOn, ite_eq_left hy,
    mem_singleton_iff] at hres
  have hconv_g : fderiv ℝ g y (u - y) ≤ g u - g y :=
    hg.fderiv_apply_sub_le hy hu hdy.hasFDerivAt
  have h3 : (ψ.gradient y - ψ.gradient x) (u - y) =
      ψ.divergence u x - ψ.divergence u y - ψ.divergence y x := ψ.three_point u x y
  have hmul : γ * fderiv ℝ g y (u - y) = (ψ.gradient x - ψ.gradient y) (u - y) := by
    rw [← hres.2, smul_apply, smul_eq_mul, ← mul_assoc,
      mul_inv_cancel₀ hγ.ne', one_mul]
  have hneg : (ψ.gradient x - ψ.gradient y) (u - y) = -(ψ.gradient y - ψ.gradient x) (u - y) := by
    simp only [sub_apply]; ring
  have hstep : γ * (g y - g u) ≤ -γ * fderiv ℝ g y (u - y) := by
    have := mul_le_mul_of_nonneg_left hconv_g hγ.le
    linarith
  linarith [hstep, hmul, hneg, h3]

/-- **Bregman proximal point Fejér monotonicity, `O(1 / ∑ γ_k)` rate, and Hilbert reduction
(`7.15`, `[bregman1967]`).** On an arbitrary real normed space `E`:
1. For any monotone `A : BanachSetValued E`, `ψ : BregmanRegularizerOn E s t`, step sizes
   `γ k > 0`, and iterates `x (k + 1) ∈ bregmanResolvent A ψ (γ k) (x k)` with `z ∈ A.zeros ∩ s`,
   the sequence is Bregman Fejér-monotone:
   `D_ψ(z, x (k + 1)) + D_ψ(x (k + 1), x k) ≤ D_ψ(z, x k)` (hence
   `∑ k ∈ Finset.range N, D_ψ(x (k + 1), x k) ≤ D_ψ(z, x 0)`).
2. For Bregman proximal minimization iterates `x (k + 1) ∈ bregmanProx g ψ (γ k) (x k)` of a
   convex differentiable `g` on open convex `U`, every `z ∈ U` and `N : ℕ` satisfies the weighted
   ergodic bound
   `∑ k ∈ Finset.range N, γ k * (g (x (k + 1)) - g z) ≤ D_ψ(z, x 0)`
   (yielding `g (x̄_N) - g z ≤ D_ψ(z, x 0) / ∑_{k<N} γ_k` by Jensen's inequality).
3. On any real Hilbert space `H`, for the Euclidean potential `ψ(x) = (1/2) ‖x‖²`, the Bregman
   resolvent coincides identically with `SetValuedOperator.resolvent`.

This formalization differs from `[bregman1967]` by unifying Banach-space Bregman proximal point
Fejér descent, `O(1 / ∑ γ_k)` proximal complexity, and exact Hilbert-space resolvent recovery. -/
@[main_result, cite bregman1967 "Bregman proximal point monotonicity"
  (relation := adapted)]
theorem bregman_proximal_point_fejer_and_sublinear {s t : Set E}
    {A : BanachSetValued E} (hA : A.IsMonotone) (ψ : BregmanRegularizerOn E s t)
    {γ : ℕ → ℝ} (hγ : ∀ k, 0 < γ k) {x : ℕ → E}
    (hx : ∀ k, x (k + 1) ∈ bregmanResolvent A ψ (γ k) (x k))
    {z : E} (hz : z ∈ A.zeros) :
    (∀ k, ψ.divergence z (x (k + 1)) + ψ.divergence (x (k + 1)) (x k) ≤
      ψ.divergence z (x k)) ∧
    (∀ N : ℕ, ∑ k ∈ Finset.range N, ψ.divergence (x (k + 1)) (x k) ≤
      ψ.divergence z (x 0) - ψ.divergence z (x N)) ∧
    (∀ {U : Set E} {f g : E → ℝ} (hf : IsLegendreOn U f) (_ : ConvexOn ℝ U g)
        (_ : DifferentiableOn ℝ g U) {y : ℕ → E},
        (∀ k, y (k + 1) ∈ bregmanProx g
          (BregmanRegularizerOn.ofDifferentiableConvex
            hf.isOpen hf.strictConvexOn.convexOn hf.differentiableOn) (γ k) (y k)) →
        y 0 ∈ U → ∀ {w : E}, w ∈ U → ∀ (N : ℕ),
      ∑ k ∈ Finset.range N, γ k * (g (y (k + 1)) - g w) ≤
        bregmanDivergence f w (y 0) - bregmanDivergence f w (y N)) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        (B : SetValuedOperator H) (μ : ℝ), μ ≠ 0 → ∀ (u v : H),
      let ψE : BregmanRegularizerOn H univ univ :=
        { potential := fun a ↦ (1 / 2 : ℝ) * ‖a‖ ^ 2
          gradient := fun a ↦ innerSL ℝ a
          divergence_nonneg' := fun a _ b _ ↦ by
            change 0 ≤ (1 / 2 : ℝ) * ‖a‖ ^ 2 - (1 / 2 : ℝ) * ‖b‖ ^ 2 - ⟪b, a - b⟫_ℝ
            have h : ‖a - b‖ ^ 2 = ‖a‖ ^ 2 - 2 * ⟪a, b⟫_ℝ + ‖b‖ ^ 2 := norm_sub_sq_real a b
            rw [inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm a b]
            nlinarith [sq_nonneg ‖a - b‖] }
      let BE : BanachSetValued H := fun a ↦ (innerSL ℝ) '' B a
      v ∈ bregmanResolvent BE ψE μ u ↔ v ∈ B.resolvent μ u) := by
  have hfejer : ∀ k, ψ.divergence z (x (k + 1)) + ψ.divergence (x (k + 1)) (x k) ≤
      ψ.divergence z (x k) := by
    intro k
    have hstep : 0 ≤ ((γ k)⁻¹ • (ψ.gradient (x k) - ψ.gradient (x (k + 1))) - 0)
        (x (k + 1) - z) := hA (hx k).2 hz
    rw [sub_zero, smul_apply, smul_eq_mul] at hstep
    have hpos : 0 ≤ (ψ.gradient (x k) - ψ.gradient (x (k + 1))) (x (k + 1) - z) :=
      nonneg_of_mul_nonneg_right hstep (inv_pos.mpr (hγ k))
    have h3 : (ψ.gradient (x (k + 1)) - ψ.gradient (x k)) (z - x (k + 1)) =
        ψ.divergence z (x k) - ψ.divergence z (x (k + 1)) - ψ.divergence (x (k + 1)) (x k) :=
      ψ.three_point z (x k) (x (k + 1))
    have heq : (ψ.gradient (x k) - ψ.gradient (x (k + 1))) (x (k + 1) - z) =
        (ψ.gradient (x (k + 1)) - ψ.gradient (x k)) (z - x (k + 1)) := by
      simp only [sub_apply, map_sub]; ring
    linarith [hpos, h3, heq]
  have hsum : ∀ N : ℕ, ∑ k ∈ Finset.range N, ψ.divergence (x (k + 1)) (x k) ≤
      ψ.divergence z (x 0) - ψ.divergence z (x N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [ih, hfejer N]
  refine ⟨hfejer, hsum, ?_, ?_⟩
  · intro U f g hf hg hgd y hy hy0 w hw N
    let ψU := BregmanRegularizerOn.ofDifferentiableConvex
      hf.isOpen hf.strictConvexOn.convexOn hf.differentiableOn
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hprox := hy N
      have hdesc := (bregman_prox_eq_subdiff_resolvent hf hg hgd (hγ N) hprox.1).2 hprox w hw
      have hN : y N ∈ U := by
        cases N with
        | zero => exact hy0
        | succ m => exact (hy m).1
      have hd_nn : 0 ≤ bregmanDivergence f (y (N + 1)) (y N) :=
        (hf.divergence_nonneg_and_eq_zero hprox.1 hN).1
      have hdesc' : γ N * (g (y (N + 1)) - g w) ≤
          bregmanDivergence f w (y N) - bregmanDivergence f w (y (N + 1)) -
            bregmanDivergence f (y (N + 1)) (y N) := hdesc
      linarith [ih, hdesc', hd_nn]
  · intro H _ _ B μ hμ u v ψE BE
    rw [SetValuedOperator.mem_resolvent_iff hμ]
    simp only [bregmanResolvent, mem_ofPred_eq, mem_univ, true_and, BE, mem_image, ψE]
    constructor
    · rintro ⟨w, hw, heq⟩
      have hweq : w = μ⁻¹ • (u - v) := by
        have happ := congrArg (fun L : StrongDual ℝ H ↦ L (w - μ⁻¹ • (u - v))) heq
        simp only [smul_apply, sub_apply, innerSL_apply_apply, smul_eq_mul] at happ
        have hzero : ⟪w - μ⁻¹ • (u - v), w - μ⁻¹ • (u - v)⟫_ℝ = 0 := by
          rw [inner_sub_left, real_inner_smul_left, inner_sub_left]
          linarith [happ]
        exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)
      exact hweq ▸ hw
    · intro hw
      refine ⟨μ⁻¹ • (u - v), hw, ?_⟩
      simp only [map_smul, map_sub]

end OptimizationDynamics
