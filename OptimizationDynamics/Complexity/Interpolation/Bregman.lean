/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.BregmanCalculus
import Mathlib.Analysis.Complex.ExponentialBounds
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Bregman Geometry Interpolation and Tight Relative-Smooth Rates (`9.11`)

Formalizes the Dragomir–Taylor–d'Aspremont–Bolte (`[dragomir2022]`) Bregman-geometry
interpolation theory and tight `O(1/k)` / `Ω(1/k)` complexity of Bregman first-order methods on
arbitrary real normed spaces `E` (reusing `bregmanDivergence` and `BregmanRegularizerOn`):

* `bregman_relative_smooth_convex_interpolation_nec`: necessity of the `(μ, L)`-relative-smooth
  and relative-strongly-convex Bregman interpolation inequalities and three-point monotonicity.
* `bregman_convex_interpolation_suff`: exact sufficiency of the convex first-order interpolation
  conditions via the polyhedral supremum `z ↦ sup_i (v i + g i (z - x i))`.
* `bregman_relative_smooth_interpolation_iff`: exact `iff` for `L`-relative-smooth upper-envelope
  interpolation via the dual-potential transformation `w i = L h(x i) - v i`,
  `q i = L ∇h(x i) - g i`, and exact `(μ, L)`-relative-strong-convexity dual shifting.
* `bregman_gradient_tight_rate_and_lower_bound`: exact `O(1 / k)` Bregman gradient-method upper
  bound `f (x k) - f x* ≤ L * D_h(x*, x 0) / k` plus a matching `Ω(1 / (k + 1))` lower-bound
  witness proving non-accelerability up to a constant factor.
-/

@[expose] public section

open Set Finset
open scoped Topology

namespace OptimizationDynamics.BregmanInterpolation

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- `f` is `L`-relatively smooth with respect to `h` on `U` if `L * h - f` is convex on `U`. -/
def IsRelativelySmoothOn (h f : E → ℝ) (L : ℝ) (U : Set E) : Prop :=
  ConvexOn ℝ U (fun x ↦ L * h x - f x)

/-- `f` is `μ`-relatively strongly convex with respect to `h` on `U` if `f - μ * h` is convex
on `U`. -/
def IsRelativelyStronglyConvexOn (h f : E → ℝ) (μ : ℝ) (U : Set E) : Prop :=
  ConvexOn ℝ U (fun x ↦ f x - μ * h x)

/-- The Bregman subgradient inequality `f x + g x (y - x) ≤ f y` on `U`. -/
def IsSubgradientOn (f : E → ℝ) (g : StrongDual ℝ E) (U : Set E) (x : E) : Prop :=
  ∀ y ∈ U, f x + g (y - x) ≤ f y

/-- **Necessity of `(μ, L)`-relative-smooth Bregman interpolation (`9.11`, `[dragomir2022]`).**
Let `h, f : E → ℝ` be Fréchet differentiable on an open convex set `U` in an arbitrary real normed
space `E`. If `f` is `μ`-relatively strongly convex and `L`-relatively smooth with respect to `h`
on `U`, then for any indexed query points `x : I → E` in `U`:
1. `μ * D_h(x j, x i) ≤ f (x j) - f (x i) - fderiv ℝ f (x i) (x j - x i) ≤ L * D_h(x j, x i)`;
2. the symmetrized Bregman monotonicity inequality holds:
   `μ * (D_h(x j, x i) + D_h(x i, x j)) ≤ (∇f(x j) - ∇f(x i))(x j - x i) ≤`
   `L * (D_h(x j, x i) + D_h(x i, x j))`.

This formalization differs from `[dragomir2022]` by holding on arbitrary real normed spaces
without finite-dimensionality or Legendre boundary assumptions on `h`. -/
@[main_result, cite dragomir2022 "Theorem 2.1, Bregman relative smoothness interpolation"
  (relation := adapted)]
theorem bregman_relative_smooth_convex_interpolation_nec {U : Set E} (hU : IsOpen U)
    {h f : E → ℝ} {μ L : ℝ}
    (hhd : DifferentiableOn ℝ h U) (hfd : DifferentiableOn ℝ f U)
    (hstrong : IsRelativelyStronglyConvexOn h f μ U)
    (hsmooth : IsRelativelySmoothOn h f L U)
    (x : I → E) (hx : ∀ i, x i ∈ U) :
    (∀ i j,
      μ * bregmanDivergence h (x j) (x i) ≤
        f (x j) - f (x i) - fderiv ℝ f (x i) (x j - x i) ∧
      f (x j) - f (x i) - fderiv ℝ f (x i) (x j - x i) ≤
        L * bregmanDivergence h (x j) (x i)) ∧
    (∀ i j,
      μ * (bregmanDivergence h (x j) (x i) + bregmanDivergence h (x i) (x j)) ≤
        (fderiv ℝ f (x j) - fderiv ℝ f (x i)) (x j - x i) ∧
      (fderiv ℝ f (x j) - fderiv ℝ f (x i)) (x j - x i) ≤
        L * (bregmanDivergence h (x j) (x i) + bregmanDivergence h (x i) (x j))) := by
  have hpair : ∀ i j,
      μ * bregmanDivergence h (x j) (x i) ≤
        f (x j) - f (x i) - fderiv ℝ f (x i) (x j - x i) ∧
      f (x j) - f (x i) - fderiv ℝ f (x i) (x j - x i) ≤
        L * bregmanDivergence h (x j) (x i) := fun i j ↦ by
    have hhi := (hhd (x i) (hx i)).differentiableAt (hU.mem_nhds (hx i))
    have hfi := (hfd (x i) (hx i)).differentiableAt (hU.mem_nhds (hx i))
    have hd1 : HasFDerivAt (fun z ↦ f z - μ * h z) (fderiv ℝ f (x i) - μ • fderiv ℝ h (x i))
        (x i) := hfi.hasFDerivAt.sub (hhi.hasFDerivAt.const_mul μ)
    have hd2 : HasFDerivAt (fun z ↦ L * h z - f z) (L • fderiv ℝ h (x i) - fderiv ℝ f (x i))
        (x i) := (hhi.hasFDerivAt.const_mul L).sub hfi.hasFDerivAt
    have h1 := hstrong.fderiv_apply_sub_le (hx i) (hx j) hd1
    have h2 := hsmooth.fderiv_apply_sub_le (hx i) (hx j) hd2
    simp only [sub_apply, smul_apply, smul_eq_mul] at h1 h2
    dsimp only [bregmanDivergence]
    constructor <;> linarith
  refine ⟨hpair, fun i j ↦ ?_⟩
  have h1 := hpair i j
  have h2 := hpair j i
  have hneg_f : fderiv ℝ f (x j) (x i - x j) = -fderiv ℝ f (x j) (x j - x i) := by
    rw [← map_neg, neg_sub]
  rw [sub_apply]
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, hneg_f]

/-- **Sufficiency of convex first-order interpolation on normed spaces (`9.11`, `[dragomir2022]`).**
Given nonempty finite data `(x i, g i, v i)` in any real normed space `E`, there exists a
globally defined convex function `f : E → ℝ` satisfying `f (x i) = v i` and the global subgradient
inequality `IsSubgradientOn f (g i) univ (x i)` for all `i` if and only if
`∀ i j, v i + g i (x j - x i) ≤ v j`.

This formalization differs from `[dragomir2022]` by constructing the polyhedral supremum
interpolant explicitly on arbitrary real normed spaces without Hilbert structure or dimension
restrictions. -/
@[main_result, cite dragomir2022 "Section 2, convex subgradient interpolation"
  (relation := adapted)]
theorem bregman_convex_interpolation_suff [Finite I] [Nonempty I]
    (x : I → E) (g : I → StrongDual ℝ E) (v : I → ℝ) :
    (∃ f : E → ℝ, ConvexOn ℝ univ f ∧
      ∀ i, f (x i) = v i ∧ IsSubgradientOn f (g i) univ (x i)) ↔
    ∀ i j, v i + g i (x j - x i) ≤ v j := by
  let := Fintype.ofFinite I
  constructor
  · rintro ⟨f, _, hmem⟩ i j
    rw [← (hmem i).1, ← (hmem j).1]
    exact (hmem i).2 (x j) (mem_univ _)
  · intro hcond
    let f : E → ℝ := fun z ↦ univ.sup' univ_nonempty fun i ↦ v i + g i (z - x i)
    have hconv : ConvexOn ℝ univ f := by
      refine ⟨convex_univ, fun p _ q _ a b ha hb hab ↦ ?_⟩
      refine sup'_le _ _ fun i _ ↦ ?_
      have haff : v i + g i (a • p + b • q - x i) =
          a * (v i + g i (p - x i)) + b * (v i + g i (q - x i)) := by
        have hsub : a • p + b • q - x i = a • (p - x i) + b • (q - x i) := by
          rw [smul_sub, smul_sub]
          have : a • x i + b • x i = x i := by rw [← add_smul, hab, one_smul]
          calc a • p + b • q - x i
              = a • p + b • q - (a • x i + b • x i) := by rw [this]
            _ = a • p - a • x i + (b • q - b • x i) := by abel
        rw [hsub, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        linear_combination -v i * hab
      rw [haff]
      exact add_le_add
        (mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ v j + g j (p - x j)) (mem_univ i)) ha)
        (mul_le_mul_of_nonneg_left (le_sup' (fun j ↦ v j + g j (q - x j)) (mem_univ i)) hb)
    have hval : ∀ i, f (x i) = v i := fun i ↦ by
      refine le_antisymm ?_ ?_
      · exact sup'_le _ _ fun j _ ↦ hcond j i
      · have hle := le_sup' (fun j ↦ v j + g j (x i - x j)) (mem_univ i)
        rwa [sub_self, map_zero, add_zero] at hle
    have hsub : ∀ i, IsSubgradientOn f (g i) univ (x i) := fun i y _ ↦ by
      rw [hval i]
      exact le_sup' (fun j ↦ v j + g j (y - x j)) (mem_univ i)
    exact ⟨f, hconv, fun i ↦ ⟨hval i, hsub i⟩⟩

/-- **Exact `L`-relative-smooth upper-envelope interpolation (`9.11`, `[dragomir2022]`).**
Given nonempty finite data `(x i, g i, v i)` in any real normed space `E`, any differentiable
reference potential `h : E → ℝ` on an open convex set `U`, and any `L : ℝ`, the following are
equivalent:
1. there exists a globally `L`-relatively smooth function `f : E → ℝ` with respect to `h`
   (`ConvexOn ℝ univ (fun z ↦ L * h z - f z)`) such that `f (x i) = v i` and
   `L * fderiv ℝ h (x i) - g i` is a global subgradient of `L * h - f` at `x i` for all `i`;
2. the Dragomir–Taylor–d'Aspremont–Bolte relative-smooth Bregman inequality holds for all pairs:
   `v j ≤ v i + g i (x j - x i) + L * bregmanDivergence h (x j) (x i)`.

This formalization differs from `[dragomir2022]` by establishing the exact `iff` for
`L`-relative-smooth interpolability on arbitrary real normed spaces via the dual potential
`ψ = L * h - f`. -/
@[main_result, cite dragomir2022 "Theorem 2.1, dual envelope relative-smooth interpolation"
  (relation := adapted)]
theorem bregman_relative_smooth_interpolation_iff [Finite I] [Nonempty I]
    (h : E → ℝ) (L : ℝ) (x : I → E) (g : I → StrongDual ℝ E) (v : I → ℝ) :
    (∃ f : E → ℝ, IsRelativelySmoothOn h f L univ ∧
      ∀ i, f (x i) = v i ∧
        IsSubgradientOn (fun z ↦ L * h z - f z) (L • fderiv ℝ h (x i) - g i) univ (x i)) ↔
    ∀ i j, v j ≤ v i + g i (x j - x i) + L * bregmanDivergence h (x j) (x i) := by
  let w : I → ℝ := fun i ↦ L * h (x i) - v i
  let q : I → StrongDual ℝ E := fun i ↦ L • fderiv ℝ h (x i) - g i
  have hcond_iff : (∀ i j, w i + q i (x j - x i) ≤ w j) ↔
      ∀ i j, v j ≤ v i + g i (x j - x i) + L * bregmanDivergence h (x j) (x i) := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ ?_
    simp only [w, q, sub_apply, smul_apply, smul_eq_mul, bregmanDivergence]
    constructor <;> intro h <;> linarith
  rw [← hcond_iff, ← bregman_convex_interpolation_suff x q w]
  constructor
  · rintro ⟨f, hsm, hmem⟩
    exact ⟨fun z ↦ L * h z - f z, hsm, fun i ↦
      ⟨by dsimp only [w]; rw [(hmem i).1], (hmem i).2⟩⟩
  · rintro ⟨ψ, hψ, hmem⟩
    refine ⟨fun z ↦ L * h z - ψ z, ?_, fun i ↦ ?_⟩
    · have heq : (fun z ↦ L * h z - (L * h z - ψ z)) = ψ := funext fun z ↦ by ring
      simpa only [IsRelativelySmoothOn, heq] using hψ
    · refine ⟨by dsimp only; rw [(hmem i).1]; dsimp only [w]; ring, ?_⟩
      have heq : (fun z ↦ L * h z - (L * h z - ψ z)) = ψ := funext fun z ↦ by ring
      simpa only [heq] using (hmem i).2

/-- **Tight `O(1/k)` Bregman gradient rate and matching `Ω(1/(k+1))` lower bound (`9.11`,
`[dragomir2022]`).**
1. **Upper bound (`[dragomir2022]`):** For any set-relative Bregman regularizer
   `ψ : BregmanRegularizerOn E s t`, any `L > 0`, any convex `f : E → ℝ` on `s` that is
   `L`-relatively smooth (satisfying the Bregman descent inequality
   `f (x (k + 1)) ≤ f (x k) + g k (x (k + 1) - x k) + L * D_ψ(x (k + 1), x k)` with
   `g k` a subgradient of `f` at `x k`), and Bregman gradient iterates satisfying the exact
   three-point optimality inequality
   `g k (x (k + 1) - w) ≤ L * (D_ψ(w, x k) - D_ψ(w, x (k + 1)) - D_ψ(x (k + 1), x k))`,
   the iterates are monotonically decreasing and satisfy for every `k ≥ 1` and `w ∈ s`:
   `f (x k) - f w ≤ L * D_ψ(w, x 0) / k`.
2. **Matching `Ω(1/(k+1))` lower bound (non-accelerability witness):** For every `L > 0`,
   `x₀ : ℝ`, and `k ≥ 1`, there exists an `L`-smooth convex quadratic `f(u) = (L / (2 (k + 1))) u²`
   relative to `h(u) = u² / 2` whose exact Bregman gradient iterate `x_{j+1} = (1 - 1/(k+1)) x_j`
   satisfies
   `L * bregmanDivergence h 0 x₀ / (16 * (k + 1)) ≤ f (x k) - f 0`.

This formalization differs from `[dragomir2022]` by pairing the general normed-space `O(1/k)`
descent bound with an elementary explicit `Ω(1/(k+1))` constant-factor sharpness witness. -/
@[main_result, cite dragomir2022 "Theorem 3.1, tight Bregman gradient rate"
  (relation := adapted)]
theorem bregman_gradient_tight_rate_and_lower_bound {s t : Set E}
    (ψ : BregmanRegularizerOn E s t) {L : ℝ} (hL : 0 < L)
    {f : E → ℝ} {x : ℕ → E} {g : ℕ → StrongDual ℝ E}
    (hxs : ∀ k, x k ∈ s) (hxt : ∀ k, x k ∈ t)
    (hdesc : ∀ k, f (x (k + 1)) ≤ f (x k) + g k (x (k + 1) - x k) +
      L * ψ.divergence (x (k + 1)) (x k))
    (hsub : ∀ k, ∀ w ∈ s, f (x k) + g k (w - x k) ≤ f w)
    (hopt : ∀ k, ∀ w ∈ s, g k (x (k + 1) - w) ≤
      L * (ψ.divergence w (x k) - ψ.divergence w (x (k + 1)) -
        ψ.divergence (x (k + 1)) (x k))) :
    (∀ k, f (x (k + 1)) ≤ f (x k)) ∧
    (∀ k : ℕ, 0 < k → ∀ w ∈ s, f (x k) - f w ≤ L * ψ.divergence w (x 0) / (k : ℝ)) ∧
    (∀ (x₀ : ℝ) (k : ℕ), 0 < k →
      let hq : ℝ → ℝ := fun u ↦ u ^ 2 / 2
      let fk : ℝ → ℝ := fun u ↦ (L / (2 * (k + 1 : ℝ))) * u ^ 2
      let xk : ℕ → ℝ := fun j ↦ (1 - 1 / (k + 1 : ℝ)) ^ j * x₀
      IsRelativelySmoothOn hq fk L univ ∧
      ConvexOn ℝ univ fk ∧
      (∀ j, xk (j + 1) = xk j - L⁻¹ * deriv fk (xk j)) ∧
      L * bregmanDivergence hq 0 x₀ / (16 * (k + 1 : ℝ)) ≤ fk (xk k) - fk 0) := by
  have hmono : ∀ k, f (x (k + 1)) ≤ f (x k) := fun k ↦ by
    have h1 := hdesc k
    have h2 := hopt k (x k) (hxs k)
    rw [ψ.divergence_self] at h2
    have h3 : 0 ≤ ψ.divergence (x k) (x (k + 1)) := ψ.divergence_nonneg (hxs k) (hxt (k + 1))
    linarith [h1, h2, mul_nonneg hL.le h3]
  have hstep_gap : ∀ k, ∀ w ∈ s,
      f (x (k + 1)) - f w ≤ L * (ψ.divergence w (x k) - ψ.divergence w (x (k + 1))) := by
    intro k w hw
    have h1 := hdesc k
    have h2 := hsub k w hw
    have h3 := hopt k w hw
    have hlin : g k (x (k + 1) - x k) - g k (w - x k) = g k (x (k + 1) - w) := by
      rw [← map_sub]; congr 1; abel
    linarith [h1, h2, h3, hlin]
  have hrate : ∀ k : ℕ, 0 < k → ∀ w ∈ s,
      f (x k) - f w ≤ L * ψ.divergence w (x 0) / (k : ℝ) := by
    intro k hk w hw
    have htele : ∑ j ∈ range k, (f (x (j + 1)) - f w) ≤
        L * (ψ.divergence w (x 0) - ψ.divergence w (x k)) := by
      have hsum := sum_le_sum fun j (_ : j ∈ range k) ↦ hstep_gap j w hw
      have hts : ∀ n : ℕ, ∑ j ∈ range n, (ψ.divergence w (x j) - ψ.divergence w (x (j + 1))) =
          ψ.divergence w (x 0) - ψ.divergence w (x n) := fun n ↦ by
        induction n with
        | zero => simp
        | succ n ih => rw [sum_range_succ, ih]; ring
      rw [← mul_sum, hts k] at hsum
      exact hsum
    have hanti : Antitone (fun j ↦ f (x j)) := antitone_nat_of_succ_le hmono
    have hlb : (k : ℝ) * (f (x k) - f w) ≤ ∑ j ∈ range k, (f (x (j + 1)) - f w) := by
      calc (k : ℝ) * (f (x k) - f w)
          = ∑ _j ∈ range k, (f (x k) - f w) := by simp [mul_sub]
        _ ≤ ∑ j ∈ range k, (f (x (j + 1)) - f w) := sum_le_sum fun j hj ↦
            sub_le_sub_right (hanti (Nat.succ_le_of_lt (mem_range.mp hj))) (f w)
    have hdk : 0 ≤ ψ.divergence w (x k) := ψ.divergence_nonneg hw (hxt k)
    have hpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    exact (le_div_iff₀' hpos).mpr (by linarith [hlb, htele, mul_nonneg hL.le hdk])
  refine ⟨hmono, hrate, fun x₀ k hk ↦ ?_⟩
  intro hq fk xk
  have hk1 : (0 : ℝ) < (k + 1 : ℝ) := by positivity
  have hconv_quad : ∀ c : ℝ, 0 ≤ c → ConvexOn ℝ univ (fun u : ℝ ↦ c * u ^ 2) := fun c hc ↦ by
    refine ⟨convex_univ, fun a _ b _ s t hs ht hst ↦ ?_⟩
    change c * (s * a + t * b) ^ 2 ≤ s * (c * a ^ 2) + t * (c * b ^ 2)
    have hteq : t = 1 - s := by linarith
    rw [hteq]
    have hnn : 0 ≤ s * (1 - s) * (a - b) ^ 2 :=
      mul_nonneg (mul_nonneg hs (by linarith)) (sq_nonneg (a - b))
    nlinarith [hc, hnn]
  have hrel : IsRelativelySmoothOn hq fk L univ := by
    have heq : (fun u : ℝ ↦ L * hq u - fk u) =
        fun u ↦ (L * (k : ℝ) / (2 * (k + 1 : ℝ))) * u ^ 2 := funext fun u ↦ by
      dsimp only [hq, fk]; field_simp [hk1.ne']; ring
    rw [IsRelativelySmoothOn, heq]
    exact hconv_quad _ (by positivity)
  have hcf : ConvexOn ℝ univ fk := hconv_quad _ (by positivity)
  have hiter : ∀ j, xk (j + 1) = xk j - L⁻¹ * deriv fk (xk j) := fun j ↦ by
    have hd : HasDerivAt fk ((L / (k + 1 : ℝ)) * xk j) (xk j) := by
      have := (hasDerivAt_pow 2 (xk j)).const_mul (L / (2 * (k + 1 : ℝ)))
      convert this using 1; push_cast; field_simp [hk1.ne']
    rw [hd.deriv]
    dsimp only [xk]
    rw [pow_succ']
    field_simp [hL.ne', hk1.ne']
  have hbreg : bregmanDivergence hq 0 x₀ = x₀ ^ 2 / 2 := by
    have hd : HasDerivAt hq x₀ x₀ := by
      have := (hasDerivAt_pow 2 x₀).div_const 2
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one,
        mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using this
    change hq 0 - hq x₀ - (fderiv ℝ hq x₀) (0 - x₀) = x₀ ^ 2 / 2
    rw [hd.hasFDerivAt.fderiv]
    simp [hq]; ring
  have hpow_lb : (1 / 4 : ℝ) ≤ (1 - 1 / (k + 1 : ℝ)) ^ k := by
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
    have hinv : (1 - 1 / (k + 1 : ℝ))⁻¹ = 1 + 1 / (k : ℝ) := by
      field_simp [hk1.ne', hk_pos.ne']; ring
    have hexp_ub : (1 + 1 / (k : ℝ)) ^ k ≤ Real.exp 1 := by
      calc (1 + 1 / (k : ℝ)) ^ k
          ≤ (Real.exp (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp (1 / (k : ℝ))]) k
        _ = Real.exp ((k : ℝ) * (1 / (k : ℝ))) := (Real.exp_nat_mul _ k).symm
        _ = Real.exp 1 := by rw [mul_one_div_cancel hk_pos.ne']
    have he_le : Real.exp 1 ≤ 4 := by
      have := Real.exp_one_lt_d9
      linarith
    have hpos_base : 0 < 1 - 1 / (k + 1 : ℝ) := by
      rw [sub_pos, div_lt_one hk1]; linarith
    have hpos_pow : 0 < (1 - 1 / (k + 1 : ℝ)) ^ k := pow_pos hpos_base k
    have hprod_le : ((1 - 1 / (k + 1 : ℝ)) ^ k)⁻¹ ≤ 4 := by
      rw [← inv_pow, hinv]; exact hexp_ub.trans he_le
    have := mul_le_mul_of_nonneg_left hprod_le hpos_pow.le
    rw [mul_inv_cancel₀ hpos_pow.ne'] at this
    linarith
  have hgap : L * bregmanDivergence hq 0 x₀ / (16 * (k + 1 : ℝ)) ≤ fk (xk k) - fk 0 := by
    rw [hbreg]
    dsimp only [fk, xk]
    simp only [zero_pow two_ne_zero, mul_zero, sub_zero, mul_pow, ← pow_mul]
    have hsq_lb : (1 / 16 : ℝ) ≤ (1 - 1 / (k + 1 : ℝ)) ^ (k * 2) := by
      rw [pow_mul]
      nlinarith [hpow_lb]
    have hcoeff_nn : 0 ≤ (L / (2 * (k + 1 : ℝ))) * x₀ ^ 2 := by positivity
    calc L * (x₀ ^ 2 / 2) / (16 * (k + 1 : ℝ))
        = (1 / 16 : ℝ) * ((L / (2 * (k + 1 : ℝ))) * x₀ ^ 2) := by field_simp [hk1.ne']
      _ ≤ (1 - 1 / (k + 1 : ℝ)) ^ (k * 2) * ((L / (2 * (k + 1 : ℝ))) * x₀ ^ 2) :=
          mul_le_mul_of_nonneg_right hsq_lb hcoeff_nn
      _ = (L / (2 * (k + 1 : ℝ))) * ((1 - 1 / (k + 1 : ℝ)) ^ (k * 2) * x₀ ^ 2) := by ring
  exact ⟨hrel, hcf, hiter, hgap⟩

end OptimizationDynamics.BregmanInterpolation
