/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.GeometricControl
public import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Chow–Rashevskii Connectivity Theorem

Formalizes the unconditional **Chow–Rashevskii orbit connectivity theorem** on open connected
subsets `Ω ⊆ ℝ^d` (Chow 1939; Rashevskii 1938; Sontag 1998, Ch. 4; Agrachev–Sachkov 2004,
Ch. 5; Montgomery 2002, Ch. 2), building on `OptimizationDynamics.Systems.GeometricControl`:

## Main results

* `lieBracket_contDiff_top`, `iteratedBrackets_contDiff_top`: smoothness of `iteratedBrackets`.
* `adIter`, `adIter_contDiff_top`: iterated adjoint brackets `ad_{X₁} ⋯ ad_{X_{k-1}}(X_k)`.
* `SmoothFlowFamily`: a family of `C^∞` vector fields on `Fin d → ℝ` equipped with `C²` flows
  satisfying identity, group, and ODE-generator laws.
* `smoothFlow_secondOrder_expansion`, `smoothFlow_bch_commutator`: unconditional second-order
  flow expansion and Baker–Campbell–Hausdorff commutator expansion
  `exp(-t W) ∘ exp(-t V) ∘ exp(t W) ∘ exp(t V)(x) = x + t² [V, W](x) + o(t²)`.
* `ReachableIn`, `orbit`: finite concatenations of horizontal flow segments staying in `Ω`,
  proved to form an equivalence relation on `Ω`.
* `multiFlow`, `MultiFlowIn`: recursive parametric multi-flow endpoint maps with openness and
  `C²` regularity.
* `lieBracket_tangent_of_defining_eq`: if `X, Y ∈ C¹` are tangent to a `C²` submanifold defined
  locally by `g(y) = 0`, then `[X, Y]` is tangent to it (via symmetry of `D²g`).
* `chow_rashevskii_orbit_isOpen`: under LARC everywhere on an open set `Ω ⊆ ℝ^d`, every orbit
  `orbit Ω S.flow ℱ x₀` is open in `ℝ^d` (via maximal-rank multi-flow + `C²` IFT + tangency
  of all iterated Lie brackets + LARC contradiction).
* `chow_rashevskii_connected`, `chow_rashevskii_global`: any two points in a connected open
  set `Ω ⊆ ℝ^d` (or all of `ℝ^d`) satisfying LARC can be joined by a finite concatenation of
  horizontal flow segments inside `Ω`.

## References

* [sontag1998], Chapter 4 (Chow–Rashevskii theorem and orbit controllability).
* Primary historical references (prose): Chow (1939), Rashevskii (1938), Agrachev–Sachkov (2004,
  Ch. 5), Montgomery (2002, Ch. 2).
-/

@[expose] public section

namespace OptimizationDynamics.Systems.ChowRashevskii

open Set Filter Topology VectorField OptimizationDynamics.Systems

section SmoothLieClosure

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Lie bracket of two `C^∞` vector fields on a real normed space `E` is `C^∞`. -/
lemma lieBracket_contDiff_top {X Y : E → E}
    (hX : ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (lieBracket ℝ X Y) := by
  have h1 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ Y x (X x)) :=
    (hY.fderiv_right (by simp)).clm_apply hX
  have h2 : ContDiff ℝ (⊤ : ℕ∞) (fun x ↦ fderiv ℝ X x (Y x)) :=
    (hX.fderiv_right (by simp)).clm_apply hY
  have heq : lieBracket ℝ X Y = fun x ↦ fderiv ℝ Y x (X x) - fderiv ℝ X x (Y x) :=
    lieBracket_eq
  rw [heq]; exact h1.sub h2

/-- Every finite-depth iterated Lie bracket of `C^∞` vector fields is `C^∞`. -/
lemma iteratedBrackets_contDiff_top {ℱ : Set (E → E)}
    (hℱ : ∀ X ∈ ℱ, ContDiff ℝ (⊤ : ℕ∞) X) :
    ∀ k : ℕ, ∀ Z ∈ iteratedBrackets ℱ k, ContDiff ℝ (⊤ : ℕ∞) Z := by
  intro k
  induction k with
  | zero => exact hℱ
  | succ k ih =>
    intro Z hZ
    rcases hZ with hZk | ⟨X, hX, Y, hY, rfl⟩
    · exact ih Z hZk
    · exact lieBracket_contDiff_top (ih X hX) (hℱ Y hY)

/-- Iterated adjoint Lie bracket `ad_{X₁} ⋯ ad_{X_{m}} (Y)`. -/
noncomputable def adIter : List (E → E) → (E → E) → (E → E)
  | [], Y => Y
  | X :: xs, Y => lieBracket ℝ X (adIter xs Y)

/-- `adIter xs Y` is `C^∞` whenever `Y` and all fields in `xs` are `C^∞`. -/
lemma adIter_contDiff_top {xs : List (E → E)} {Y : E → E}
    (hxs : ∀ X ∈ xs, ContDiff ℝ (⊤ : ℕ∞) X) (hY : ContDiff ℝ (⊤ : ℕ∞) Y) :
    ContDiff ℝ (⊤ : ℕ∞) (adIter xs Y) := by
  induction xs with
  | nil => exact hY
  | cons X rest ih =>
    exact lieBracket_contDiff_top (hxs X (by simp))
      (ih fun Z hZ ↦ hxs Z (List.mem_cons_of_mem X hZ))

/-- `adIter` evaluates inside `evalSpan (iteratedBrackets ℱ (xs.length)) x` (via skew-symmetry
`[X, Z] = -[Z, X]` so the sign matches `iteratedBrackets`'s right-bracket convention). -/
private lemma lieBracket_neg_left_eq {X Y : E → E} (x : E) :
    lieBracket ℝ (-X) Y x = -lieBracket ℝ X Y x := by
  simp only [lieBracket_eq, Pi.neg_apply, map_neg, fderiv_neg, neg_apply]
  abel

private lemma lieBracket_neg_right_eq {X Y : E → E} (x : E) :
    lieBracket ℝ X (-Y) x = -lieBracket ℝ X Y x := by
  rw [lieBracket_swap, lieBracket_neg_left_eq, lieBracket_swap, neg_neg]

private lemma adIter_eq_or_neg_mem_iteratedBrackets {ℱ : Set (E → E)} {xs : List (E → E)}
    {Y : E → E} (hxs : ∀ X ∈ xs, X ∈ ℱ) (hY : Y ∈ ℱ) :
    ∃ Z ∈ iteratedBrackets ℱ xs.length, adIter xs Y = Z ∨ adIter xs Y = -Z := by
  induction xs with
  | nil => exact ⟨Y, hY, Or.inl rfl⟩
  | cons X rest ih =>
    obtain ⟨W, hW, hcase⟩ := ih fun Z hZ ↦ hxs Z (List.mem_cons_of_mem X hZ)
    refine ⟨lieBracket ℝ W X, Or.inr ⟨W, hW, X, hxs X (by simp), rfl⟩, ?_⟩
    rcases hcase with h | h
    · right; funext x; dsimp [adIter]; rw [h, lieBracket_swap]
    · left; funext x; dsimp [adIter]; rw [h, lieBracket_neg_right_eq, lieBracket_swap, neg_neg]

lemma adIter_mem_evalSpan {ℱ : Set (E → E)} {xs : List (E → E)} {Y : E → E} {x : E}
    (hxs : ∀ X ∈ xs, X ∈ ℱ) (hY : Y ∈ ℱ) :
    adIter xs Y x ∈ evalSpan (iteratedBrackets ℱ xs.length) x := by
  obtain ⟨Z, hZ, hcase⟩ := adIter_eq_or_neg_mem_iteratedBrackets hxs hY
  have hmem : Z x ∈ evalSpan (iteratedBrackets ℱ xs.length) x :=
    Submodule.subset_span ⟨Z, hZ, rfl⟩
  rcases hcase with h | h
  · rw [h]; exact hmem
  · rw [h]; exact Submodule.neg_mem _ hmem

end SmoothLieClosure

section SmoothFlowsAndBCH

/-- A family of `C^∞` vector fields on `Fin d → ℝ` equipped with `C²` global flows satisfying
identity, group, and ODE-generator laws. -/
structure SmoothFlowFamily {d : ℕ} (ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))) where
  /-- Flow map `flow X t x = exp(t X)(x)`. -/
  flow : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ)
  /-- Every vector field in `ℱ` is `C^∞`. -/
  smooth_vf : ∀ X ∈ ℱ, ContDiff ℝ (⊤ : ℕ∞) X
  /-- Every flow map `(t, x) ↦ flow X t x` is `C²`. -/
  smooth_flow : ∀ X ∈ ℱ, ContDiff ℝ 2 (fun p : ℝ × (Fin d → ℝ) ↦ flow X p.1 p.2)
  /-- Identity at time `t = 0`. -/
  flow_zero : ∀ X ∈ ℱ, ∀ x, flow X 0 x = x
  /-- One-parameter group property. -/
  flow_add : ∀ X ∈ ℱ, ∀ s t x, flow X (s + t) x = flow X s (flow X t x)
  /-- ODE generator law `∂_t flow X t x = X (flow X t x)`. -/
  hasDerivAt_flow : ∀ X ∈ ℱ, ∀ t x,
    HasDerivAt (fun s ↦ flow X s x) (X (flow X t x)) t

variable {d : ℕ} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}

lemma SmoothFlowFamily.flow_neg_cancel (S : SmoothFlowFamily ℱ) {X : (Fin d → ℝ) → (Fin d → ℝ)}
    (hX : X ∈ ℱ) (t : ℝ) (x : Fin d → ℝ) :
    S.flow X (-t) (S.flow X t x) = x := by
  rw [← S.flow_add X hX (-t) t x, neg_add_cancel, S.flow_zero X hX x]

lemma SmoothFlowFamily.flow_continuous (S : SmoothFlowFamily ℱ) {X : (Fin d → ℝ) → (Fin d → ℝ)}
    (hX : X ∈ ℱ) :
    Continuous (fun p : ℝ × (Fin d → ℝ) ↦ S.flow X p.1 p.2) :=
  (S.smooth_flow X hX).continuous

/-- Second derivative along an integral curve equals `fderiv ℝ X (flow X t x) (X (flow X t x))`. -/
lemma SmoothFlowFamily.hasDerivAt_flow_second (S : SmoothFlowFamily ℱ)
    {X : (Fin d → ℝ) → (Fin d → ℝ)} (hX : X ∈ ℱ) (t : ℝ) (x : Fin d → ℝ) :
    HasDerivAt (fun s ↦ X (S.flow X s x))
      (fderiv ℝ X (S.flow X t x) (X (S.flow X t x))) t :=
  ((S.smooth_vf X hX).differentiable (by simp) (S.flow X t x)).hasFDerivAt.comp_hasDerivAt t
    (S.hasDerivAt_flow X hX t x)

/-- Uniform second-order Taylor remainder for a `C²` flow along any curve `p t → x` as `t → 0`. -/
lemma SmoothFlowFamily.second_order_flow_uniform (S : SmoothFlowFamily ℱ)
    {X : (Fin d → ℝ) → (Fin d → ℝ)} (hX : X ∈ ℱ) {x : Fin d → ℝ}
    {p : ℝ → (Fin d → ℝ)} (hp : Tendsto p (𝓝 (0 : ℝ)) (𝓝 x)) {a : ℝ} :
    (fun t : ℝ ↦ S.flow X (a * t) (p t) -
      (p t + (a * t) • X (p t) + ((a * t) ^ 2 / 2) • fderiv ℝ X x (X x)))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  let g : (Fin d → ℝ) → (Fin d → ℝ) := fun y ↦ fderiv ℝ X y (X y)
  have hg_c : Continuous g :=
    ((S.smooth_vf X hX).continuous_fderiv (by simp)).clm_apply (S.smooth_vf X hX).continuous
  have hf_c : Continuous (fun q : ℝ × (Fin d → ℝ) ↦ g (S.flow X q.1 q.2)) :=
    hg_c.comp (S.flow_continuous hX)
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  by_cases ha : a = 0
  · subst ha; filter_upwards with t
    simp only [zero_mul, zero_smul, add_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, zero_div, norm_pow, Real.norm_eq_abs, sq_abs, S.flow_zero X hX, sub_self,
      norm_zero]
    positivity
  have hε_pos : 0 < c / a ^ 2 := div_pos hc (sq_pos_of_ne_zero ha)
  have hnhd := Metric.continuousAt_iff.mp (hf_c.continuousAt (x := (0, x))) (c / a ^ 2) hε_pos
  obtain ⟨δ, hδ, hball⟩ := hnhd
  have hp_ev : ∀ᶠ t in 𝓝 (0 : ℝ), dist (p t) x < δ := by
    have := Metric.tendsto_nhds.mp hp δ hδ
    simpa only [Metric.mem_ball] using this
  have ht_ev : ∀ᶠ t in 𝓝 (0 : ℝ), |a * t| < δ := by
    have hlim : Tendsto (fun t : ℝ ↦ |a * t|) (𝓝 (0 : ℝ)) (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ ↦ a * t) (𝓝 (0 : ℝ)) (𝓝 0) := by
        have hc : Continuous (fun t : ℝ ↦ a * t) := continuous_const.mul continuous_id
        simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
      simpa using h1.abs
    exact hlim.eventually (gt_mem_nhds hδ)
  filter_upwards [hp_ev, ht_ev] with t hpt hat
  let φ : ℝ → (Fin d → ℝ) := fun s ↦
    S.flow X s (p t) - (p t + s • X (p t) + (s ^ 2 / 2) • g x)
  let φ' : ℝ → (Fin d → ℝ) := fun s ↦
    X (S.flow X s (p t)) - (X (p t) + s • g x)
  have hφ_d : ∀ s : ℝ, HasDerivAt φ (φ' s) s := fun s ↦ by
    have h1 := S.hasDerivAt_flow X hX s (p t)
    have h2 : HasDerivAt (fun r : ℝ ↦ p t + r • X (p t)) (X (p t)) s := by
      simpa using ((hasDerivAt_id s).smul_const (X (p t))).const_add (p t)
    have h3 : HasDerivAt (fun r : ℝ ↦ (r ^ 2 / 2) • g x) (s • g x) s := by
      have hs : HasDerivAt (fun r : ℝ ↦ r ^ 2 / 2) s s := by
        have := ((hasDerivAt_pow 2 s).div_const 2)
        convert this using 1; ring
      exact hs.smul_const (g x)
    exact (h1.sub (h2.add h3)).congr_deriv (by dsimp [φ'])
  have hφ'_d : ∀ s : ℝ, HasDerivAt φ' (g (S.flow X s (p t)) - g x) s := fun s ↦ by
    have h1 := S.hasDerivAt_flow_second hX s (p t)
    have h2 : HasDerivAt (fun r : ℝ ↦ X (p t) + r • g x) (g x) s := by
      simpa using ((hasDerivAt_id s).smul_const (g x)).const_add (X (p t))
    exact h1.sub h2
  have hφ'_bd : ∀ s : ℝ, |s| ≤ |a * t| → ‖φ' s‖ ≤ (c / a ^ 2) * |s| := fun s hs ↦ by
    have hbound : ∀ r ∈ uIcc (0 : ℝ) s, ‖g (S.flow X r (p t)) - g x‖ ≤ c / a ^ 2 := fun r hr ↦ by
      have hr_le : |r| ≤ |s| := by
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [uIcc_of_le hs0] at hr
          rw [abs_of_nonneg hr.1, abs_of_nonneg hs0]; exact hr.2
        · rw [uIcc_of_ge hs0.le] at hr
          rw [abs_of_nonpos hr.2, abs_of_neg hs0]; linarith [hr.1]
      have hd_p : dist (r, p t) (0, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        exact ⟨by rw [Real.dist_eq, sub_zero]; exact lt_of_le_of_lt (hr_le.trans hs) hat, hpt⟩
      have hdist : dist (g (S.flow X r (p t))) (g (S.flow X 0 x)) < c / a ^ 2 := hball hd_p
      rw [S.flow_zero X hX x, dist_eq_norm] at hdist
      exact hdist.le
    have hmv : ‖φ' s - φ' 0‖ ≤ (c / a ^ 2) * ‖s - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun r _ ↦ (hφ'_d r).hasDerivWithinAt)
        hbound
        (convex_uIcc (0 : ℝ) s) (left_mem_uIcc) (right_mem_uIcc)
    have h0 : φ' 0 = 0 := by simp [φ', S.flow_zero X hX]
    simpa only [h0, sub_zero, Real.norm_eq_abs] using hmv
  have hφ_bd : ‖φ (a * t)‖ ≤ (c / a ^ 2) * |a * t| ^ 2 := by
    have hbound : ∀ s ∈ uIcc (0 : ℝ) (a * t), ‖φ' s‖ ≤ (c / a ^ 2) * |a * t| := fun s hs ↦ by
      have hs_le : |s| ≤ |a * t| := by
        rcases le_or_gt 0 (a * t) with ht0 | ht0
        · rw [uIcc_of_le ht0] at hs
          rw [abs_of_nonneg hs.1, abs_of_nonneg ht0]; exact hs.2
        · rw [uIcc_of_ge ht0.le] at hs
          rw [abs_of_nonpos hs.2, abs_of_neg ht0]; linarith [hs.1]
      exact (hφ'_bd s hs_le).trans (mul_le_mul_of_nonneg_left hs_le hε_pos.le)
    have hmv : ‖φ (a * t) - φ 0‖ ≤ ((c / a ^ 2) * |a * t|) * ‖a * t - 0‖ :=
      Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
        (fun s _ ↦ (hφ_d s).hasDerivWithinAt)
        hbound (convex_uIcc (0 : ℝ) (a * t)) left_mem_uIcc right_mem_uIcc
    have h0 : φ 0 = 0 := by simp [φ, S.flow_zero X hX]
    simpa only [h0, sub_zero, Real.norm_eq_abs, mul_assoc, sq] using hmv
  calc ‖φ (a * t)‖ ≤ (c / a ^ 2) * |a * t| ^ 2 := hφ_bd
    _ = (c / a ^ 2) * (a ^ 2 * t ^ 2) := by rw [sq_abs, mul_pow]
    _ = c * ‖t ^ 2‖ := by
        rw [Real.norm_of_nonneg (sq_nonneg t)]; field_simp [pow_ne_zero 2 ha]

/-- **Unconditional second-order BCH commutator expansion for smooth flows:**
for any `V, W ∈ ℱ` in a `SmoothFlowFamily ℱ` and any `x : Fin d → ℝ`,
`flow W (-t) (flow V (-t) (flow W t (flow V t x))) = x + t² • [V, W](x) + o(t²)`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 4, BCH commutator flow expansion" (relation := adapted)]
theorem smoothFlow_bch_commutator (S : SmoothFlowFamily ℱ)
    {V W : (Fin d → ℝ) → (Fin d → ℝ)} (hV : V ∈ ℱ) (hW : W ∈ ℱ) (x : Fin d → ℝ) :
    (fun t : ℝ ↦ commLoop (S.flow V) (S.flow W) t x - (x + t ^ 2 • lieBracket ℝ V W x))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) := by
  have htend_of_lin : ∀ {p : ℝ → Fin d → ℝ} {v : Fin d → ℝ},
      (fun t : ℝ ↦ p t - (x + t • v)) =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t) →
      Tendsto p (𝓝 (0 : ℝ)) (𝓝 x) := fun {p v} hp ↦ by
    have h1 : Tendsto (fun t : ℝ ↦ p t - (x + t • v)) (𝓝 (0 : ℝ)) (𝓝 0) :=
      hp.isBigO.trans_tendsto tendsto_id
    have h2 : Tendsto (fun t : ℝ ↦ x + t • v) (𝓝 (0 : ℝ)) (𝓝 x) := by
      have hc : Continuous (fun t : ℝ ↦ x + t • v) :=
        continuous_const.add (continuous_id.smul continuous_const)
      simpa using hc.continuousAt.tendsto (x := (0 : ℝ))
    simpa only [sub_add_cancel, zero_add] using h1.add h2
  refine bch_commutator_expansion
    ((S.smooth_vf V hV).differentiable (by simp) x).hasFDerivAt
    ((S.smooth_vf W hW).differentiable (by simp) x).hasFDerivAt
    ?_ ?_ ?_ ?_
  · simpa only [one_mul] using
      S.second_order_flow_uniform hV (p := fun _ ↦ x) tendsto_const_nhds (a := 1)
  · intro p hp
    simpa only [one_mul] using
      S.second_order_flow_uniform hW (htend_of_lin hp) (a := 1)
  · intro q hq
    have h := S.second_order_flow_uniform hV (htend_of_lin hq) (a := -1)
    refine h.congr_left fun t ↦ ?_
    simp only [neg_one_mul, neg_smul, neg_sq]; abel
  · intro r hr
    have h := S.second_order_flow_uniform hW (htend_of_lin hr) (a := -1)
    refine h.congr_left fun t ↦ ?_
    simp only [neg_one_mul, neg_smul, neg_sq]; abel

end SmoothFlowsAndBCH

section OrbitsAndMultiFlow

variable {d : ℕ}

/-- Reachability inside an open set `Ω ⊆ ℝ^d` by finite concatenations of flow segments of
vector fields in `ℱ` whose trajectories remain inside `Ω`. -/
inductive ReachableIn (Ω : Set (Fin d → ℝ))
    (Φ : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))) :
    (Fin d → ℝ) → (Fin d → ℝ) → Prop where
  | refl {x : Fin d → ℝ} (hx : x ∈ Ω) : ReachableIn Ω Φ ℱ x x
  | step {x y : Fin d → ℝ} {X : (Fin d → ℝ) → (Fin d → ℝ)} {t : ℝ} (hX : X ∈ ℱ)
      (hstay : ∀ s ∈ Icc (min 0 t) (max 0 t), Φ X s x ∈ Ω)
      (hy : y = Φ X t x) :
      ReachableIn Ω Φ ℱ x y
  | trans {x y z : Fin d → ℝ} :
      ReachableIn Ω Φ ℱ x y → ReachableIn Ω Φ ℱ y z → ReachableIn Ω Φ ℱ x z

/-- The orbit (reachable set) of `x₀` inside `Ω` under `ℱ`. -/
def orbit (Ω : Set (Fin d → ℝ))
    (Φ : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ))
    (ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))) (x₀ : Fin d → ℝ) : Set (Fin d → ℝ) :=
  { y | ReachableIn Ω Φ ℱ x₀ y }

lemma ReachableIn.mem_left' {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) {x y : Fin d → ℝ}
    (h : ReachableIn Ω S.flow ℱ x y) : x ∈ Ω := by
  induction h with
  | refl hx => exact hx
  | step hX hstay _ =>
    have h0 := hstay 0 ⟨min_le_left _ _, le_max_left _ _⟩
    rwa [S.flow_zero _ hX] at h0
  | trans _ _ ih₁ _ => exact ih₁

lemma ReachableIn.mem_right' {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) {x y : Fin d → ℝ}
    (h : ReachableIn Ω S.flow ℱ x y) : y ∈ Ω := by
  induction h with
  | refl hx => exact hx
  | step _ hstay hy =>
    subst hy
    exact hstay _ ⟨min_le_right _ _, le_max_right _ _⟩
  | trans _ _ _ ih₂ => exact ih₂

lemma ReachableIn.symm' {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) {x y : Fin d → ℝ}
    (h : ReachableIn Ω S.flow ℱ x y) : ReachableIn Ω S.flow ℱ y x := by
  induction h with
  | refl hx => exact ReachableIn.refl hx
  | @step x y X t hX hstay hy =>
    subst hy
    refine ReachableIn.step hX (t := -t) (fun s hs ↦ ?_) (S.flow_neg_cancel hX t x).symm
    rw [S.flow_add X hX s t x |> fun heq ↦ heq.symm]
    refine hstay (s + t) ⟨?_, ?_⟩
    · rcases le_or_gt 0 t with ht | ht
      · rw [min_eq_left ht]
        rw [min_eq_right (by linarith : -t ≤ 0)] at hs
        linarith [hs.1]
      · rw [min_eq_right ht.le]
        rw [min_eq_left (by linarith : 0 ≤ -t)] at hs
        linarith [hs.1]
    · rcases le_or_gt 0 t with ht | ht
      · rw [max_eq_right ht]
        rw [max_eq_left (by linarith : -t ≤ 0)] at hs
        linarith [hs.2]
      · rw [max_eq_left ht.le]
        rw [max_eq_right (by linarith : 0 ≤ -t)] at hs
        linarith [hs.2]
  | trans _ _ ih₁ ih₂ => exact ih₂.trans ih₁

lemma orbit_subset {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) (x₀ : Fin d → ℝ) :
    orbit Ω S.flow ℱ x₀ ⊆ Ω := fun _ h ↦ h.mem_right' S

lemma orbit_eq_of_mem {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) {x₀ y : Fin d → ℝ} (hy : y ∈ orbit Ω S.flow ℱ x₀) :
    orbit Ω S.flow ℱ y = orbit Ω S.flow ℱ x₀ :=
  Set.ext fun _ ↦ ⟨fun h ↦ hy.trans h, fun h ↦ (hy.symm' S).trans h⟩

/-- Recursive parametric multi-flow endpoint map:
`multiFlow Φ xs ts x = Φ (xs 0) (ts 0) (Φ (xs 1) (ts 1) (⋯ Φ (xs (m-1)) (ts (m-1)) x))`. -/
def multiFlow (Φ : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ)) :
    ∀ {m : ℕ}, (Fin m → (Fin d → ℝ) → (Fin d → ℝ)) → (Fin m → ℝ) →
      (Fin d → ℝ) → (Fin d → ℝ)
  | 0, _, _, x => x
  | _ + 1, xs, ts, x => Φ (xs 0) (ts 0) (multiFlow Φ (Fin.tail xs) (Fin.tail ts) x)

/-- Predicate stating that every segment of the multi-flow trajectory remains inside `Ω`. -/
def MultiFlowIn (Ω : Set (Fin d → ℝ))
    (Φ : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ)) :
    ∀ {m : ℕ}, (Fin m → (Fin d → ℝ) → (Fin d → ℝ)) → (Fin m → ℝ) → (Fin d → ℝ) → Prop
  | 0, _, _, x => x ∈ Ω
  | _ + 1, xs, ts, x =>
      MultiFlowIn Ω Φ (Fin.tail xs) (Fin.tail ts) x ∧
      ∀ s ∈ Icc (min 0 (ts 0)) (max 0 (ts 0)),
        Φ (xs 0) s (multiFlow Φ (Fin.tail xs) (Fin.tail ts) x) ∈ Ω

lemma multiFlow_mem_orbit {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (Φ : ((Fin d → ℝ) → (Fin d → ℝ)) → ℝ → (Fin d → ℝ) → (Fin d → ℝ)) :
    ∀ {m : ℕ} {xs : Fin m → (Fin d → ℝ) → (Fin d → ℝ)} {ts : Fin m → ℝ} {x : Fin d → ℝ},
      (∀ i, xs i ∈ ℱ) → MultiFlowIn Ω Φ xs ts x →
      ReachableIn Ω Φ ℱ x (multiFlow Φ xs ts x)
  | 0, _, _, _, _, hx => ReachableIn.refl hx
  | _ + 1, _, _, _, hxs, ⟨hrest, hstay⟩ =>
      (multiFlow_mem_orbit Φ (fun i ↦ hxs i.succ) hrest).trans
        (ReachableIn.step (hxs 0) hstay rfl)

lemma multiFlow_contDiff {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))} (S : SmoothFlowFamily ℱ) :
    ∀ {m : ℕ} {xs : Fin m → (Fin d → ℝ) → (Fin d → ℝ)},
      (∀ i, xs i ∈ ℱ) →
      ContDiff ℝ 2 (fun p : (Fin m → ℝ) × (Fin d → ℝ) ↦ multiFlow S.flow xs p.1 p.2)
  | 0, _, _ => contDiff_snd
  | m + 1, xs, hxs => by
    have htail := multiFlow_contDiff S (xs := Fin.tail xs) (fun i ↦ hxs i.succ)
    have hts : ContDiff ℝ 2
        (fun p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦ (Fin.tail p.1, p.2)) :=
      (contDiff_pi.mpr fun i : Fin m ↦
        (contDiff_apply ℝ ℝ i.succ).comp contDiff_fst).prodMk contDiff_snd
    have ht0 : ContDiff ℝ 2
        (fun p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦ p.1 0) :=
      (contDiff_apply ℝ ℝ 0).comp contDiff_fst
    exact (S.smooth_flow (xs 0) (hxs 0)).comp (ht0.prodMk (htail.comp hts))

lemma multiFlow_stays_open {Ω : Set (Fin d → ℝ)} {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) (hΩ : IsOpen Ω) :
    ∀ {m : ℕ} {xs : Fin m → (Fin d → ℝ) → (Fin d → ℝ)},
      (∀ i, xs i ∈ ℱ) →
      IsOpen { p : (Fin m → ℝ) × (Fin d → ℝ) | MultiFlowIn Ω S.flow xs p.1 p.2 }
  | 0, _, _ => hΩ.preimage continuous_snd
  | m + 1, xs, hxs => by
    have htail_o := multiFlow_stays_open S hΩ (xs := Fin.tail xs) (fun i ↦ hxs i.succ)
    have hproj_c : Continuous
        (fun p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦ (Fin.tail p.1, p.2)) :=
      (continuous_pi fun i : Fin m ↦
        (continuous_apply i.succ).comp continuous_fst).prodMk continuous_snd
    have h1_o : IsOpen { p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) |
        MultiFlowIn Ω S.flow (Fin.tail xs) (Fin.tail p.1) p.2 } :=
      htail_o.preimage hproj_c
    have hmf_c : Continuous (fun p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦
        multiFlow S.flow (Fin.tail xs) (Fin.tail p.1) p.2) :=
      (multiFlow_contDiff S (xs := Fin.tail xs) (fun i ↦ hxs i.succ)).continuous.comp hproj_c
    have h2_o : IsOpen { p : (Fin (m + 1) → ℝ) × (Fin d → ℝ) |
        ∀ s ∈ Icc (min 0 (p.1 0)) (max 0 (p.1 0)),
          S.flow (xs 0) s (multiFlow S.flow (Fin.tail xs) (Fin.tail p.1) p.2) ∈ Ω } := by
      rw [isOpen_iff_mem_nhds]
      intro p hp
      let G : ℝ × ((Fin (m + 1) → ℝ) × (Fin d → ℝ)) → Fin d → ℝ :=
        fun q ↦ S.flow (xs 0) q.1 (multiFlow S.flow (Fin.tail xs) (Fin.tail q.2.1) q.2.2)
      have hG_c : Continuous G :=
        (S.flow_continuous (hxs 0)).comp (continuous_fst.prodMk (hmf_c.comp continuous_snd))
      have hK_c : IsCompact (Icc (min 0 (p.1 0)) (max 0 (p.1 0))) := isCompact_Icc
      have hopen_pre : IsOpen (G ⁻¹' Ω) := hΩ.preimage hG_c
      have hsub : Icc (min 0 (p.1 0)) (max 0 (p.1 0)) ×ˢ ({p} : Set _) ⊆ G ⁻¹' Ω := by
        rintro ⟨s, q⟩ ⟨hs, rfl⟩; exact hp s hs
      obtain ⟨U, V, hU_o, hV_o, hKU, hpV, hUV⟩ :=
        generalized_tube_lemma hK_c isCompact_singleton hopen_pre hsub
      have hV_nhd : V ∈ 𝓝 p := hV_o.mem_nhds (hpV rfl)
      have hmin_c : Continuous (fun q : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦ min 0 (q.1 0)) :=
        continuous_const.min ((continuous_apply 0).comp continuous_fst)
      have hmax_c : Continuous (fun q : (Fin (m + 1) → ℝ) × (Fin d → ℝ) ↦ max 0 (q.1 0)) :=
        continuous_const.max ((continuous_apply 0).comp continuous_fst)
      have hIcc_U : ∀ᶠ q in 𝓝 p, Icc (min 0 (q.1 0)) (max 0 (q.1 0)) ⊆ U := by
        -- Use a slightly enlarged closed interval inside the open set `U`!
        obtain ⟨δ, hδ, hδU⟩ : ∃ δ : ℝ, 0 < δ ∧
            Icc (min 0 (p.1 0) - δ) (max 0 (p.1 0) + δ) ⊆ U := by
          have h1 : ∃ δ₁ > 0, Ioo (min 0 (p.1 0) - δ₁) (min 0 (p.1 0) + δ₁) ⊆ U := by
            obtain ⟨r, hr, hsubr⟩ := Metric.isOpen_iff.mp hU_o _ (hKU ⟨le_rfl, min_le_max⟩)
            exact ⟨r, hr, fun s hs ↦ hsubr (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
          have h2 : ∃ δ₂ > 0, Ioo (max 0 (p.1 0) - δ₂) (max 0 (p.1 0) + δ₂) ⊆ U := by
            obtain ⟨r, hr, hsubr⟩ := Metric.isOpen_iff.mp hU_o _ (hKU ⟨min_le_max, le_rfl⟩)
            exact ⟨r, hr, fun s hs ↦ hsubr (by
              rw [Metric.mem_ball, Real.dist_eq, abs_lt]
              exact ⟨by linarith [hs.1], by linarith [hs.2]⟩)⟩
          obtain ⟨δ₁, hδ₁, hs₁⟩ := h1
          obtain ⟨δ₂, hδ₂, hs₂⟩ := h2
          refine ⟨min δ₁ δ₂ / 2, by positivity, fun s hs ↦ ?_⟩
          by_cases hlt : s < min 0 (p.1 0)
          · exact hs₁ ⟨by linarith [hs.1, min_le_left δ₁ δ₂], by linarith⟩
          · by_cases hgt : max 0 (p.1 0) < s
            · exact hs₂ ⟨by linarith, by linarith [hs.2, min_le_right δ₁ δ₂]⟩
            · exact hKU ⟨not_lt.mp hlt, not_lt.mp hgt⟩
        have h1_ev : ∀ᶠ q in 𝓝 p, min 0 (p.1 0) - δ ≤ min 0 (q.1 0) :=
          hmin_c.continuousAt.eventually (le_mem_nhds (by linarith))
        have h2_ev : ∀ᶠ q in 𝓝 p, max 0 (q.1 0) ≤ max 0 (p.1 0) + δ :=
          hmax_c.continuousAt.eventually (ge_mem_nhds (by linarith))
        filter_upwards [h1_ev, h2_ev] with q hq1 hq2 s hs
        exact hδU ⟨hq1.trans hs.1, hs.2.trans hq2⟩
      filter_upwards [hV_nhd, hIcc_U] with q hqV hqU s hs
      exact hUV (Set.mk_mem_prod (hqU hs) hqV)
    exact h1_o.inter h2_o

end OrbitsAndMultiFlow

section TangencyAndChowRashevskii

variable {d : ℕ}

/-- **Lie-bracket tangency lemma**: if `X, Y` are `C¹` vector fields tangent to a `C²` local
level set `{z | g z = 0}` along curves through `y` with velocities `X y` and `Y y`, then
`[X, Y](y) ∈ ker (fderiv ℝ g y)` (by symmetry of the second Fréchet derivative `D²g(y)`). -/
lemma lieBracket_tangent_of_defining_eq {r : ℕ}
    {g : (Fin d → ℝ) → (Fin r → ℝ)} {X Y : (Fin d → ℝ) → (Fin d → ℝ)} {y : Fin d → ℝ}
    (hg : ContDiffAt ℝ 2 g y) (hX : ContDiffAt ℝ 1 X y) (hY : ContDiffAt ℝ 1 Y y)
    {γX γY : ℝ → (Fin d → ℝ)}
    (hγX0 : γX 0 = y) (hγX_d : HasDerivAt γX (X y) 0)
    (hγY0 : γY 0 = y) (hγY_d : HasDerivAt γY (Y y) 0)
    (hY_tan : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ g (γX s) (Y (γX s)) = 0)
    (hX_tan : ∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ g (γY s) (X (γY s)) = 0) :
    fderiv ℝ g y (lieBracket ℝ X Y y) = 0 := by
  have hsym := hg.isSymmSndFDerivAt (by simp)
  have hfd_g : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hderiv_pair : ∀ {Z : (Fin d → ℝ) → (Fin d → ℝ)} {γ : ℝ → (Fin d → ℝ)} {v : Fin d → ℝ},
      ContDiffAt ℝ 1 Z y → γ 0 = y → HasDerivAt γ v 0 →
      (∀ᶠ s in 𝓝 (0 : ℝ), fderiv ℝ g (γ s) (Z (γ s)) = 0) →
      fderiv ℝ (fderiv ℝ g) y v (Z y) + fderiv ℝ g y (fderiv ℝ Z y v) = 0 := by
    intro Z γ v hZ hγ0 hγd htan
    have hfd_g0 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) (γ 0) := hγ0.symm ▸ hfd_g
    have hdg : HasDerivAt (fun s ↦ fderiv ℝ g (γ s)) (fderiv ℝ (fderiv ℝ g) y v) 0 :=
      hfd_g0.comp_hasDerivAt 0 hγd
    have hZ0 : HasFDerivAt Z (fderiv ℝ Z y) (γ 0) :=
      hγ0.symm ▸ (hZ.differentiableAt one_ne_zero).hasFDerivAt
    have hdZ : HasDerivAt (fun s ↦ Z (γ s)) (fderiv ℝ Z y v) 0 :=
      hZ0.comp_hasDerivAt 0 hγd
    have hclm := hdg.clm_apply hdZ
    have hzero : HasDerivAt (fun s ↦ fderiv ℝ g (γ s) (Z (γ s))) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (0 : Fin r → ℝ)).congr_of_eventuallyEq htan
    have heq := hclm.unique hzero
    simpa only [hγ0, add_comm] using heq
  have h1 := hderiv_pair hY hγX0 hγX_d hY_tan
  have h2 := hderiv_pair hX hγY0 hγY_d hX_tan
  have hsym_eq : fderiv ℝ (fderiv ℝ g) y (X y) (Y y) = fderiv ℝ (fderiv ℝ g) y (Y y) (X y) :=
    hsym.eq (X y) (Y y)
  rw [lieBracket_eq, map_sub]
  have hsub := congrArg₂ (· - ·) h1 h2
  rw [sub_self, hsym_eq] at hsub
  have hcancel :
      (fderiv ℝ (fderiv ℝ g) y (Y y) (X y) + fderiv ℝ g y (fderiv ℝ Y y (X y))) -
        (fderiv ℝ (fderiv ℝ g) y (Y y) (X y) + fderiv ℝ g y (fderiv ℝ X y (Y y))) =
      fderiv ℝ g y (fderiv ℝ Y y (X y)) - fderiv ℝ g y (fderiv ℝ X y (Y y)) := by abel
  rwa [hcancel] at hsub

/-- **Chow–Rashevskii orbit openness theorem** (Chow 1939; Rashevskii 1938; Sontag 1998, Ch. 4;
Agrachev–Sachkov 2004, Ch. 5): if `Ω ⊆ ℝ^d` is open and `ℱ` satisfies the Lie Algebra Rank
Condition (LARC) at every point of `Ω`, then every orbit `orbit Ω S.flow ℱ x₀` (`x₀ ∈ Ω`) is
an open subset of `ℝ^d`!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 4, Chow–Rashevskii theorem" (relation := adapted)]
theorem chow_rashevskii_orbit_isOpen {Ω : Set (Fin d → ℝ)}
    {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) (hΩ : IsOpen Ω)
    (hLARC : ∀ x ∈ Ω, SatisfiesLARC ℱ x)
    {x₀ : Fin d → ℝ} (_hx₀ : x₀ ∈ Ω) :
    IsOpen (orbit Ω S.flow ℱ x₀) := by
  -- It suffices to show that every point `y₀ ∈ orbit Ω S.flow ℱ x₀` has an open neighborhood
  -- inside `orbit Ω S.flow ℱ x₀` (since `orbit y₀ = orbit x₀`!).
  rw [isOpen_iff_mem_nhds]
  intro z₀ hz₀
  have hsub_z : orbit Ω S.flow ℱ z₀ = orbit Ω S.flow ℱ x₀ := orbit_eq_of_mem S hz₀
  rw [← hsub_z]
  have hz₀_Ω : z₀ ∈ Ω := hz₀.mem_right' S
  -- Valid multi-flow configurations starting at `z₀` staying in `Ω`.
  let ValidSeq : Type :=
    Σ m : ℕ, { p : (Fin m → (Fin d → ℝ) → (Fin d → ℝ)) × (Fin m → ℝ) //
      (∀ i, p.1 i ∈ ℱ) ∧ MultiFlowIn Ω S.flow p.1 p.2 z₀ }
  let seqRank (v : ValidSeq) : ℕ :=
    Module.finrank ℝ (LinearMap.range
      (fderiv ℝ (fun ts : Fin v.1 → ℝ ↦ multiFlow S.flow v.2.1.1 ts z₀) v.2.1.2).toLinearMap)
  have hrank_le : ∀ v : ValidSeq, seqRank v ≤ d := fun v ↦
    (Submodule.finrank_le _).trans_eq (Module.finrank_fin_fun ℝ)
  let ranks : Set ℕ := Set.range seqRank
  have hranks_ne : ranks.Nonempty :=
    ⟨seqRank ⟨0, (Fin.elim0, Fin.elim0), fun i ↦ Fin.elim0 i, hz₀_Ω⟩, _, rfl⟩
  have hranks_bdd : BddAbove ranks := ⟨d, by rintro _ ⟨v, rfl⟩; exact hrank_le v⟩
  let k : ℕ := sSup ranks
  have hk_mem : k ∈ ranks := Nat.sSup_mem hranks_ne hranks_bdd
  have hk_max : ∀ v : ValidSeq, seqRank v ≤ k := fun v ↦ le_csSup hranks_bdd ⟨v, rfl⟩
  have hk_le_d : k ≤ d := csSup_le hranks_ne (by rintro _ ⟨v, rfl⟩; exact hrank_le v)
  obtain ⟨v₀, hv₀_rk⟩ := hk_mem
  obtain ⟨m, ⟨xs, ts⟩, hxs, hstay₀⟩ := v₀
  let Ψ : (Fin m → ℝ) → (Fin d → ℝ) := fun s ↦ multiFlow S.flow xs s z₀
  let y₀ : Fin d → ℝ := Ψ ts
  have hy₀_orb : y₀ ∈ orbit Ω S.flow ℱ z₀ := multiFlow_mem_orbit S.flow hxs hstay₀
  have hy₀_Ω : y₀ ∈ Ω := hy₀_orb.mem_right' S
  have hΨ_c : ContDiff ℝ 2 Ψ :=
    (multiFlow_contDiff S hxs).comp (contDiff_id.prodMk contDiff_const)
  let L : (Fin m → ℝ) →L[ℝ] (Fin d → ℝ) := fderiv ℝ Ψ ts
  let W : Submodule ℝ (Fin d → ℝ) := LinearMap.range L.toLinearMap
  have hW_dim : Module.finrank ℝ W = k := hv₀_rk
  -- Pick `k` coordinates of `ts` whose partial derivatives span `W`!
  have hbasis_ex : ∃ idx : Fin k → Fin m,
      LinearIndependent ℝ (fun j : Fin k ↦ L (Pi.single (idx j) 1)) := by
    have hspan_eq : Submodule.span ℝ (Set.range fun i : Fin m ↦ L (Pi.single i 1)) = W := by
      refine le_antisymm ?_ ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨i, rfl⟩; exact ⟨Pi.single i 1, rfl⟩
      · rintro _ ⟨u, rfl⟩
        have hu : u = ∑ i : Fin m, u i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        rw [show L.toLinearMap u = L u from rfl, hu, map_sum]
        refine Submodule.sum_mem _ fun i _ ↦ ?_
        rw [map_smul]; exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    obtain ⟨B, hB_sub, hB_span, hB_li⟩ :=
      exists_linearIndependent ℝ (Set.range fun i : Fin m ↦ L (Pi.single i 1))
    rw [hspan_eq] at hB_span
    have hB_fin : B.Finite := (Set.finite_range _).subset hB_sub
    let sB : Finset (Fin d → ℝ) := hB_fin.toFinset
    have hsB_li : LinearIndependent ℝ (Subtype.val : sB → Fin d → ℝ) :=
      hB_li.comp (fun x : sB ↦ ⟨x.1, hB_fin.mem_toFinset.mp x.2⟩)
        (fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h))
    have hcard : sB.card = k := by
      have hr : Set.range (Subtype.val : sB → Fin d → ℝ) = (sB : Set (Fin d → ℝ)) :=
        Subtype.range_coe
      have h1 : Module.finrank ℝ (Submodule.span ℝ (sB : Set (Fin d → ℝ))) = sB.card := by
        rw [← hr, finrank_span_eq_card hsB_li, Fintype.card_coe]
      rw [hB_fin.coe_toFinset, hB_span, hW_dim] at h1
      exact h1.symm
    let eB : Fin k ≃ sB :=
      (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hcard)).symm
    have hpick : ∀ j : Fin k, ∃ i : Fin m, L (Pi.single i 1) = (eB j).1 := fun j ↦
      hB_sub (hB_fin.mem_toFinset.mp (eB j).2)
    choose idx hidx using hpick
    refine ⟨idx, ?_⟩
    have heq : (fun j : Fin k ↦ L (Pi.single (idx j) 1)) =
        (fun b : sB ↦ b.1) ∘ eB := funext fun j ↦ hidx j
    rw [heq]; exact hsB_li.comp eB eB.injective
  obtain ⟨idx, hidx_li⟩ := hbasis_ex
  -- Define the `k`-parameter slice `ψ : (Fin k → ℝ) → (Fin d → ℝ)` around `ts`.
  let emb : (Fin k → ℝ) →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦
      ∑ j : Fin k, if idx j = i then
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin k ↦ ℝ) j else 0
  have hemb_single : ∀ j : Fin k, emb (Pi.single j 1) = Pi.single (idx j) 1 := fun j ↦
    funext fun i ↦ by
      simp only [emb, ContinuousLinearMap.pi_apply, sum_apply]
      rw [Finset.sum_eq_single j]
      · by_cases h : idx j = i
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro j' _ hj'
        by_cases h : idx j' = i
        · simp [h, hj']
        · simp [h]
      · intro hm; exact absurd (Finset.mem_univ j) hm
  let ψ : (Fin k → ℝ) → (Fin d → ℝ) := fun u ↦ Ψ (ts + emb u)
  have hψ0 : ψ 0 = y₀ := by simp [ψ, y₀]
  have hψ_c : ContDiff ℝ 2 ψ :=
    hΨ_c.comp (contDiff_const.add emb.contDiff)
  have hψ_hd : ∀ u : Fin k → ℝ,
      HasFDerivAt ψ ((fderiv ℝ Ψ (ts + emb u)).comp emb) u := fun u ↦ by
    have h1 : HasFDerivAt Ψ (fderiv ℝ Ψ (ts + emb u)) (ts + emb u) :=
      (hΨ_c.differentiable (by norm_num) (ts + emb u)).hasFDerivAt
    have h2 : HasFDerivAt (fun v : Fin k → ℝ ↦ ts + emb v) emb u :=
      emb.hasFDerivAt.const_add ts
    exact h1.comp u h2
  have hL0_inj : Function.Injective (fderiv ℝ ψ 0) := by
    have hfd : fderiv ℝ ψ 0 = L.comp emb := by
      have := (hψ_hd 0).fderiv; simpa [L] using this
    rw [hfd]
    rw [injective_iff_map_eq_zero]
    intro u hu
    have hu_eq : u = ∑ j : Fin k, u j • Pi.single j (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    rw [hu_eq, map_sum] at hu
    have hsum : ∑ j : Fin k, u j • L (Pi.single (idx j) 1) = 0 := by
      refine (Finset.sum_congr rfl fun j _ ↦ ?_).symm.trans hu
      rw [ContinuousLinearMap.comp_apply, map_smul, map_smul, hemb_single j]
    have h0 := Fintype.linearIndependent_iff.mp hidx_li u hsum
    exact funext h0
  have hrange0 : LinearMap.range (fderiv ℝ ψ 0).toLinearMap = W := by
    have hfd : fderiv ℝ ψ 0 = L.comp emb := by
      have := (hψ_hd 0).fderiv; simpa [L] using this
    have hle : LinearMap.range (fderiv ℝ ψ 0).toLinearMap ≤ W := by
      rintro _ ⟨u, rfl⟩; rw [hfd]; exact ⟨emb u, rfl⟩
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    rw [hW_dim, LinearMap.finrank_range_of_inj hL0_inj, Module.finrank_fin_fun]
  -- Prove `k = d`! Otherwise `k < d`, construct local `C²` defining eq `g : ℝ^d → ℝ^(d-k)`!
  have hk_eq_d : k = d := by
    by_contra hne
    have hk_lt_d : k < d := lt_of_le_of_ne hk_le_d hne
    -- Choose complement `W'` of `W` with `finrank W' = d - k`.
    obtain ⟨W', hcompl⟩ := Submodule.exists_isCompl W
    have hW'_dim : Module.finrank ℝ W' = d - k := by
      have hsum := Submodule.finrank_sup_add_finrank_inf_eq W W'
      rw [hcompl.sup_eq_top, hcompl.inf_eq_bot, finrank_top, finrank_bot, add_zero,
        Module.finrank_fin_fun, hW_dim] at hsum
      omega
    let eW' : (Fin (d - k) → ℝ) ≃ₗ[ℝ] W' :=
      ((Module.finBasis ℝ W').reindex (Fintype.equivFinOfCardEq (by
        simp [hW'_dim]))).equivFun.symm
    let ιW' : (Fin (d - k) → ℝ) →L[ℝ] (Fin d → ℝ) :=
      (W'.subtype.comp eW'.toLinearMap).toContinuousLinearMap
    let ψExt : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) → (Fin d → ℝ) :=
      fun p ↦ ψ p.1 + ιW' p.2
    let eDom : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) ≃L[ℝ] (Fin d → ℝ) :=
      (LinearEquiv.ofBijective
        ({ toFun := fun p ↦ fderiv ℝ ψ 0 p.1 + ιW' p.2
           map_add' := fun p q ↦ by simp [map_add]; abel
           map_smul' := fun c p ↦ by simp [map_smul, smul_add] }
         : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) →ₗ[ℝ] (Fin d → ℝ))
        (by
          have hinj : Function.Injective
              (fun p : (Fin k → ℝ) × (Fin (d - k) → ℝ) ↦ fderiv ℝ ψ 0 p.1 + ιW' p.2) := by
            intro p q h
            have hsub : fderiv ℝ ψ 0 (p.1 - q.1) = ιW' (q.2 - p.2) := by
              rw [map_sub, map_sub]
              have h' : fderiv ℝ ψ 0 p.1 + ιW' p.2 = fderiv ℝ ψ 0 q.1 + ιW' q.2 := h
              exact eq_sub_of_add_eq (by
                calc fderiv ℝ ψ 0 p.1 - fderiv ℝ ψ 0 q.1 + ιW' p.2
                    = (fderiv ℝ ψ 0 p.1 + ιW' p.2) - fderiv ℝ ψ 0 q.1 := by abel
                  _ = (fderiv ℝ ψ 0 q.1 + ιW' q.2) - fderiv ℝ ψ 0 q.1 := by rw [h']
                  _ = ιW' q.2 := by abel)
            have hmemW : fderiv ℝ ψ 0 (p.1 - q.1) ∈ W := by
              rw [← hrange0]; exact ⟨p.1 - q.1, rfl⟩
            have hmemW' : ιW' (q.2 - p.2) ∈ W' := (eW' (q.2 - p.2)).2
            have hz : fderiv ℝ ψ 0 (p.1 - q.1) = 0 := by
              have hb : fderiv ℝ ψ 0 (p.1 - q.1) ∈ W ⊓ W' := ⟨hmemW, hsub ▸ hmemW'⟩
              rwa [hcompl.inf_eq_bot, Submodule.mem_bot] at hb
            have h1 : p.1 = q.1 := sub_eq_zero.mp (hL0_inj (by rw [hz, map_zero]))
            have hz2 : ιW' (q.2 - p.2) = 0 := by rw [← hsub, hz]
            have hz2' : (eW' (q.2 - p.2)).1 = (eW' 0).1 := by
              simpa [ιW', map_zero] using hz2
            have h2 : p.2 = q.2 := (sub_eq_zero.mp (eW'.injective (Subtype.ext hz2'))).symm
            exact Prod.ext h1 h2
          refine ⟨hinj, ?_⟩
          have hfin : Module.finrank ℝ ((Fin k → ℝ) × (Fin (d - k) → ℝ)) =
              Module.finrank ℝ (Fin d → ℝ) := by
            rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
              Module.finrank_fin_fun]; omega
          exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin).mp
            hinj)).toContinuousLinearEquiv
    have hψExt_c : ContDiff ℝ 2 ψExt :=
      (hψ_c.comp contDiff_fst).add (ιW'.contDiff.comp contDiff_snd)
    have hψExt_hd0 : HasFDerivAt ψExt eDom.toContinuousLinearMap
        ((0 : Fin k → ℝ), (0 : Fin (d - k) → ℝ)) :=
      ((hψ_c.differentiable (by norm_num) 0).hasFDerivAt.comp
        ((0 : Fin k → ℝ), (0 : Fin (d - k) → ℝ))
        (ContinuousLinearMap.fst ℝ (Fin k → ℝ) (Fin (d - k) → ℝ)).hasFDerivAt).add
        (ιW'.hasFDerivAt.comp ((0 : Fin k → ℝ), (0 : Fin (d - k) → ℝ))
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (d - k) → ℝ)).hasFDerivAt)
    let hφ := hψExt_c.contDiffAt.toOpenPartialHomeomorph ψExt hψExt_hd0 (by norm_num)
    let g : (Fin d → ℝ) → (Fin (d - k) → ℝ) := fun y ↦ (hφ.symm y).2
    have hsrc0 : ((0 : Fin k → ℝ), (0 : Fin (d - k) → ℝ)) ∈ hφ.source :=
      hψExt_c.contDiffAt.mem_toOpenPartialHomeomorph_source hψExt_hd0 (by norm_num)
    have htgt0 : y₀ ∈ hφ.target := by
      have : ψExt (0, 0) = y₀ := by simp [ψExt, hψ0]
      rw [← this]
      exact hψExt_c.contDiffAt.image_mem_toOpenPartialHomeomorph_target hψExt_hd0 (by norm_num)
    -- Open neighborhood `V₀` of `y₀` where `hφ.symm` is `C²` (hence `g` is `C²`).
    have hsym_c0 : ContDiffAt ℝ 2 hφ.symm y₀ := by
      have hcoe : (hφ : ((Fin k → ℝ) × (Fin (d - k) → ℝ)) → (Fin d → ℝ)) = ψExt :=
        (hψExt_c.contDiffAt.hasStrictFDerivAt' hψExt_hd0 (by norm_num)).toOpenPartialHomeomorph_coe
      have hsrc_sym : hφ.symm y₀ = ((0 : Fin k → ℝ), (0 : Fin (d - k) → ℝ)) := by
        have h : ψExt (0, 0) = y₀ := by simp [ψExt, hψ0]
        rw [← h, ← hcoe]
        exact hφ.left_inv hsrc0
      exact hφ.contDiffAt_symm htgt0 (by rw [hsrc_sym, hcoe]; exact hψExt_hd0)
        (by rw [hsrc_sym, hcoe]; exact hψExt_c.contDiffAt)
    obtain ⟨V₀', hV₀_c_raw, hV₀'_o, hy₀_V₀'⟩ := mem_nhds_iff.mp (hsym_c0.eventually (by simp))
    have hV₀_c : ∀ y ∈ V₀', ContDiffAt ℝ 2 hφ.symm y := fun _ hy ↦ hV₀_c_raw hy
    have hV₀'_sub : V₀' ⊆ V₀' := Subset.rfl
    -- Open nhd `U` of `0 : Fin k → ℝ` where `MultiFlowIn`, `hφ.source`, and `ψ u ∈ V₀'` hold.
    have hmf_open := multiFlow_stays_open S hΩ hxs
    have hcont_emb : Continuous (fun u : Fin k → ℝ ↦ (ts + emb u, z₀)) :=
      (continuous_const.add emb.continuous).prodMk continuous_const
    have hU_stay : IsOpen { u : Fin k → ℝ | MultiFlowIn Ω S.flow xs (ts + emb u) z₀ } :=
      hmf_open.preimage hcont_emb
    have hU_src : IsOpen { u : Fin k → ℝ | (u, (0 : Fin (d - k) → ℝ)) ∈ hφ.source } :=
      hφ.open_source.preimage (continuous_id.prodMk continuous_const)
    have hU_V : IsOpen (ψ ⁻¹' V₀') := hV₀'_o.preimage hψ_c.continuous
    let U : Set (Fin k → ℝ) :=
      { u | MultiFlowIn Ω S.flow xs (ts + emb u) z₀ } ∩
      { u | (u, (0 : Fin (d - k) → ℝ)) ∈ hφ.source } ∩ ψ ⁻¹' V₀'
    have hU_o : IsOpen U := (hU_stay.inter hU_src).inter hU_V
    have h0U : (0 : Fin k → ℝ) ∈ U :=
      ⟨⟨by simpa using hstay₀, hsrc0⟩, by change ψ 0 ∈ V₀'; rwa [hψ0]⟩
    -- For every `u ∈ U`, `g` is `C²` at `ψ u` and `ker (fderiv ℝ g (ψ u)) = range (fderiv ℝ ψ u)`.
    have hg_cu : ∀ u ∈ U, ContDiffAt ℝ 2 g (ψ u) := fun u hu ↦
      (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (d - k) → ℝ)).contDiff.contDiffAt.comp
        (ψ u) (hV₀_c _ (hV₀'_sub hu.2))
    have hker_eq : ∀ u ∈ U,
        LinearMap.ker (fderiv ℝ g (ψ u)).toLinearMap =
          LinearMap.range (fderiv ℝ ψ u).toLinearMap := fun u hu ↦ by
      have hsrc_u : (u, (0 : Fin (d - k) → ℝ)) ∈ hφ.source := hu.1.2
      have hψu_eq : ψExt (u, 0) = ψ u := by simp [ψExt]
      have hsym_d : HasFDerivAt hφ.symm (fderiv ℝ hφ.symm (ψ u)) (ψExt (u, 0)) := by
        rw [hψu_eq]
        exact ((hV₀_c _ (hV₀'_sub hu.2)).differentiableAt (by norm_num)).hasFDerivAt
      have hψE_d : HasFDerivAt ψExt (fderiv ℝ ψExt (u, 0)) (u, 0) :=
        (hψExt_c.differentiable (by norm_num) (u, 0)).hasFDerivAt
      have hev_id : (fun p ↦ hφ.symm (ψExt p)) =ᶠ[𝓝 (u, 0)] id :=
        Filter.eventually_of_mem (hφ.open_source.mem_nhds hsrc_u) fun p hp ↦ hφ.left_inv hp
      have hcomp_id : (fderiv ℝ hφ.symm (ψ u)).comp (fderiv ℝ ψExt (u, 0)) =
          ContinuousLinearMap.id ℝ ((Fin k → ℝ) × (Fin (d - k) → ℝ)) := by
        have h1 := hsym_d.comp (u, 0) hψE_d
        have h2 := (hasFDerivAt_id (𝕜 := ℝ) (u, 0)).congr_of_eventuallyEq hev_id
        exact h1.unique h2
      have hfin_eq : Module.finrank ℝ ((Fin k → ℝ) × (Fin (d - k) → ℝ)) =
          Module.finrank ℝ (Fin d → ℝ) := by
        rw [Module.finrank_prod, Module.finrank_fin_fun, Module.finrank_fin_fun,
          Module.finrank_fin_fun]; omega
      have hψE_inj : Function.Injective (fderiv ℝ ψExt (u, 0)).toLinearMap := fun p₁ p₂ hp ↦ by
        have h1 := congrArg (fderiv ℝ hφ.symm (ψ u)) hp
        have h2 := congrFun (congrArg DFunLike.coe hcomp_id)
        simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
          (h2 p₁).symm.trans (h1.trans (h2 p₂))
      have hψE_surj : Function.Surjective (fderiv ℝ ψExt (u, 0)).toLinearMap :=
        (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin_eq).mp hψE_inj
      have hinv_r : ∀ v : Fin d → ℝ,
          fderiv ℝ ψExt (u, 0) (fderiv ℝ hφ.symm (ψ u) v) = v := fun v ↦ by
        obtain ⟨p, hp⟩ := hψE_surj v
        rw [← hp]
        change fderiv ℝ ψExt (u, 0)
          (((fderiv ℝ hφ.symm (ψ u)).comp (fderiv ℝ ψExt (u, 0))) p) = _
        rw [hcomp_id]; rfl
      have hg_fd : fderiv ℝ g (ψ u) =
          (ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (d - k) → ℝ)).comp
            (fderiv ℝ hφ.symm (ψ u)) :=
        ((ContinuousLinearMap.snd ℝ (Fin k → ℝ) (Fin (d - k) → ℝ)).hasFDerivAt.comp (ψ u)
          ((hV₀_c _ (hV₀'_sub hu.2)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
      ext v
      simp only [LinearMap.mem_ker, LinearMap.mem_range, ContinuousLinearMap.coe_coe, hg_fd,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd']
      constructor
      · intro hv2
        refine ⟨(fderiv ℝ hφ.symm (ψ u) v).1, ?_⟩
        have hpair : fderiv ℝ hφ.symm (ψ u) v = ((fderiv ℝ hφ.symm (ψ u) v).1, 0) :=
          Prod.ext rfl hv2
        have hvr := hinv_r v
        rw [hpair] at hvr
        have hfst_d : fderiv ℝ ψExt (u, 0) ((fderiv ℝ hφ.symm (ψ u) v).1, 0) =
            fderiv ℝ ψ u (fderiv ℝ hφ.symm (ψ u) v).1 := by
          have hd_ext : HasFDerivAt ψExt
              ((fderiv ℝ ψ u).comp (ContinuousLinearMap.fst ℝ _ _) +
               ιW'.comp (ContinuousLinearMap.snd ℝ _ _)) (u, 0) :=
            ((hψ_c.differentiable (by norm_num) u).hasFDerivAt.comp (u, 0)
              (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).add
              (ιW'.hasFDerivAt.comp (u, 0) (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)
          rw [hd_ext.fderiv]; simp
        exact hfst_d.symm.trans hvr
      · rintro ⟨du, rfl⟩
        have hfst_d : fderiv ℝ ψExt (u, 0) (du, 0) = fderiv ℝ ψ u du := by
          have hd_ext : HasFDerivAt ψExt
              ((fderiv ℝ ψ u).comp (ContinuousLinearMap.fst ℝ _ _) +
               ιW'.comp (ContinuousLinearMap.snd ℝ _ _)) (u, 0) :=
            ((hψ_c.differentiable (by norm_num) u).hasFDerivAt.comp (u, 0)
              (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).add
              (ιW'.hasFDerivAt.comp (u, 0) (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)
          rw [hd_ext.fderiv]; simp
        rw [← hfst_d]
        change ((fderiv ℝ hφ.symm (ψ u)).comp (fderiv ℝ ψExt (u, 0)) (du, 0)).2 = 0
        rw [hcomp_id]; rfl
    -- By maximality of `k`, for every `Y ∈ ℱ` and `u ∈ U`, `Y (ψ u) ∈ range (fderiv ℝ ψ u)`.
    have htan_base : ∀ Y ∈ ℱ, ∀ u ∈ U,
        fderiv ℝ g (ψ u) (Y (ψ u)) = 0 := fun Y hY u hu ↦ by
      have hmem_r : Y (ψ u) ∈ LinearMap.range (fderiv ℝ ψ u).toLinearMap := by
        by_contra hnot
        let xs' : Fin (m + 1) → (Fin d → ℝ) → (Fin d → ℝ) := Fin.cons Y xs
        let ts' : Fin (m + 1) → ℝ := Fin.cons 0 (ts + emb u)
        have hxs' : ∀ i, xs' i ∈ ℱ := Fin.cases hY hxs
        have hstay' : MultiFlowIn Ω S.flow xs' ts' z₀ := by
          refine ⟨hu.1.1, fun s hs ↦ ?_⟩
          have hs0 : s = 0 := by
            simp only [ts', Fin.cons_zero, min_self, max_self, mem_Icc] at hs
            linarith [hs.1, hs.2]
          subst hs0
          change S.flow Y 0 (ψ u) ∈ Ω
          rw [S.flow_zero Y hY]
          exact (multiFlow_mem_orbit S.flow hxs hu.1.1).mem_right' S
        let v' : ValidSeq := ⟨m + 1, (xs', ts'), hxs', hstay'⟩
        have hrk_ge : k + 1 ≤ seqRank v' := by
          let L' := fderiv ℝ (fun s : Fin (m + 1) → ℝ ↦ multiFlow S.flow xs' s z₀) ts'
          have hL'_0 : L' (Pi.single 0 1) = Y (ψ u) := by
            have hg0 : HasDerivAt
                (fun τ : ℝ ↦ multiFlow S.flow xs' (Fin.cons τ (ts + emb u)) z₀)
                (Y (ψ u)) 0 := by
              have heq : (fun τ : ℝ ↦
                    multiFlow S.flow xs' (Fin.cons (α := fun _ ↦ ℝ) τ (ts + emb u)) z₀) =
                  fun τ ↦ S.flow Y τ (ψ u) := funext fun τ ↦ by simp [multiFlow, xs', ψ, Ψ]
              rw [heq]
              simpa [S.flow_zero Y hY] using S.hasDerivAt_flow Y hY 0 (ψ u)
            have hcomp_d : HasDerivAt (fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) τ (ts + emb u))
                (Pi.single 0 1) 0 := by
              rw [hasDerivAt_pi]
              intro i
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · simp only [Pi.single_eq_same]
                rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp
              · simpa [Pi.single_apply] using hasDerivAt_const (0 : ℝ) (ts j + emb u j)
            have hmf_d : HasFDerivAt (fun s : Fin (m + 1) → ℝ ↦ multiFlow S.flow xs' s z₀)
                L' ((fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) τ (ts + emb u)) 0) :=
              (((multiFlow_contDiff S hxs').comp
                (contDiff_id.prodMk (contDiff_const (c := z₀)))).differentiable
                (by norm_num) ts').hasFDerivAt
            have hc := hmf_d.comp_hasDerivAt 0 hcomp_d
            exact hc.unique hg0
          have hsub_rk : LinearMap.range (fderiv ℝ ψ u).toLinearMap ≤
              LinearMap.range L'.toLinearMap := by
            rintro _ ⟨du, rfl⟩
            refine ⟨Fin.cons (α := fun _ ↦ ℝ) 0 (emb du), ?_⟩
            have hg_d : HasDerivAt
                (fun τ : ℝ ↦
                  multiFlow S.flow xs' (Fin.cons (α := fun _ ↦ ℝ) 0 (ts + emb (u + τ • du))) z₀)
                (fderiv ℝ ψ u du) 0 := by
              have heq : (fun τ : ℝ ↦
                    multiFlow S.flow xs' (Fin.cons (α := fun _ ↦ ℝ) 0 (ts + emb (u + τ • du))) z₀) =
                  fun τ ↦ ψ (u + τ • du) := funext fun τ ↦ by
                simp [multiFlow, xs', S.flow_zero Y hY, ψ, Ψ]
              rw [heq]
              have hd_lin : HasDerivAt (fun τ : ℝ ↦ u + τ • du) du 0 := by
                rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp
              have hψ0_eq : (fun τ : ℝ ↦ u + τ • du) 0 = u := by simp
              have hψd0 : HasFDerivAt ψ (fderiv ℝ ψ u) ((fun τ : ℝ ↦ u + τ • du) 0) := by
                rw [hψ0_eq]
                exact (hψ_c.differentiable (by norm_num) u).hasFDerivAt
              exact hψd0.comp_hasDerivAt 0 hd_lin
            have hcomp_d : HasDerivAt
                (fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (ts + emb (u + τ • du)))
                (Fin.cons (α := fun _ ↦ ℝ) 0 (emb du)) 0 := by
              rw [hasDerivAt_pi]
              intro i
              refine Fin.cases ?_ (fun j ↦ ?_) i
              · exact hasDerivAt_const (0 : ℝ) (0 : ℝ)
              · simp only [Fin.cons_succ, Pi.add_apply, map_add, map_smul, Pi.smul_apply,
                  smul_eq_mul]
                rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp
            have h0_eq : (fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (ts + emb (u + τ • du))) 0 =
                ts' := by simp [ts']
            have hmf_d : HasFDerivAt (fun s : Fin (m + 1) → ℝ ↦ multiFlow S.flow xs' s z₀)
                L' ((fun τ : ℝ ↦ Fin.cons (α := fun _ ↦ ℝ) 0 (ts + emb (u + τ • du))) 0) := by
              rw [h0_eq]
              exact (((multiFlow_contDiff S hxs').comp
                (contDiff_id.prodMk (contDiff_const (c := z₀)))).differentiable
                (by norm_num) ts').hasFDerivAt
            have hc := hmf_d.comp_hasDerivAt 0 hcomp_d
            exact hc.unique hg_d
          have hlt : LinearMap.range (fderiv ℝ ψ u).toLinearMap <
              LinearMap.range L'.toLinearMap :=
            lt_of_le_of_ne hsub_rk fun heq ↦ hnot (heq ▸ ⟨Pi.single 0 1, hL'_0⟩)
          have hrk_u : k ≤
              Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ u).toLinearMap) := by
            -- `fderiv ℝ ψExt (u, 0)` is injective, hence `fderiv ℝ ψ u` is injective!
            have hsrc_u : (u, (0 : Fin (d - k) → ℝ)) ∈ hφ.source := hu.1.2
            have hψu_eq : ψExt (u, 0) = ψ u := by simp [ψExt]
            have hsym_d : HasFDerivAt hφ.symm (fderiv ℝ hφ.symm (ψ u)) (ψExt (u, 0)) := by
              rw [hψu_eq]
              exact ((hV₀_c _ (hV₀'_sub hu.2)).differentiableAt (by norm_num)).hasFDerivAt
            have hev_id : (fun p ↦ hφ.symm (ψExt p)) =ᶠ[𝓝 (u, 0)] id :=
              Filter.eventually_of_mem (hφ.open_source.mem_nhds hsrc_u) fun p hp ↦ hφ.left_inv hp
            have hcomp_id : (fderiv ℝ hφ.symm (ψ u)).comp (fderiv ℝ ψExt (u, 0)) =
                ContinuousLinearMap.id ℝ _ :=
              (hsym_d.comp (u, 0)
                (hψExt_c.differentiable (by norm_num) (u, 0)).hasFDerivAt).unique
                ((hasFDerivAt_id (𝕜 := ℝ) (u, 0)).congr_of_eventuallyEq hev_id)
            have hψu_inj : Function.Injective (fderiv ℝ ψ u).toLinearMap := by
              intro du₁ du₂ hdu
              have hd_ext : HasFDerivAt ψExt
                  ((fderiv ℝ ψ u).comp (ContinuousLinearMap.fst ℝ _ _) +
                   ιW'.comp (ContinuousLinearMap.snd ℝ _ _)) (u, 0) :=
                ((hψ_c.differentiable (by norm_num) u).hasFDerivAt.comp (u, 0)
                  (ContinuousLinearMap.fst ℝ _ _).hasFDerivAt).add
                  (ιW'.hasFDerivAt.comp (u, 0) (ContinuousLinearMap.snd ℝ _ _).hasFDerivAt)
              have heq_ext : fderiv ℝ ψExt (u, 0) (du₁, 0) = fderiv ℝ ψExt (u, 0) (du₂, 0) := by
                rw [hd_ext.fderiv]; simpa using hdu
              have h1 := congrArg (fderiv ℝ hφ.symm (ψ u)) heq_ext
              have h2 := congrFun (congrArg DFunLike.coe hcomp_id)
              exact congrArg Prod.fst ((h2 (du₁, 0)).symm.trans (h1.trans (h2 (du₂, 0))))
            rw [LinearMap.finrank_range_of_inj hψu_inj, Module.finrank_fin_fun]
          have hlt_rk : Module.finrank ℝ (LinearMap.range (fderiv ℝ ψ u).toLinearMap) <
              seqRank v' := Submodule.finrank_lt_finrank_of_lt hlt
          omega
        exact absurd (hk_max v') (by omega)
      have hmem_ker : Y (ψ u) ∈ LinearMap.ker (fderiv ℝ g (ψ u)).toLinearMap :=
        (SetLike.ext_iff.mp (hker_eq u hu) (Y (ψ u))).mpr hmem_r
      exact LinearMap.mem_ker.mp hmem_ker
    -- By induction on `r : ℕ`, EVERY iterated Lie bracket is tangent to `ψ '' U`!
    have htan_all : ∀ r : ℕ, ∀ Z ∈ iteratedBrackets ℱ r, ∀ u ∈ U,
        fderiv ℝ g (ψ u) (Z (ψ u)) = 0 := by
      intro r
      induction r with
      | zero => exact htan_base
      | succ r ih =>
        intro Z hZ u hu
        rcases hZ with hZr | ⟨X, hX, Y, hY, rfl⟩
        · exact ih Z hZr u hu
        · obtain ⟨duX, hduX⟩ :=
            (SetLike.ext_iff.mp (hker_eq u hu) (X (ψ u))).mp (ih X hX u hu)
          obtain ⟨duY, hduY⟩ :=
            (SetLike.ext_iff.mp (hker_eq u hu) (Y (ψ u))).mp (htan_base Y hY u hu)
          let γX : ℝ → (Fin d → ℝ) := fun s ↦ ψ (u + s • duX)
          let γY : ℝ → (Fin d → ℝ) := fun s ↦ ψ (u + s • duY)
          have hγX_c : Continuous (fun s : ℝ ↦ u + s • duX) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hγY_c : Continuous (fun s : ℝ ↦ u + s • duY) :=
            continuous_const.add (continuous_id.smul continuous_const)
          have hγX_ev : ∀ᶠ s in 𝓝 (0 : ℝ), u + s • duX ∈ U :=
            hγX_c.continuousAt.eventually (by simpa using hU_o.mem_nhds hu)
          have hγY_ev : ∀ᶠ s in 𝓝 (0 : ℝ), u + s • duY ∈ U :=
            hγY_c.continuousAt.eventually (by simpa using hU_o.mem_nhds hu)
          have hγX_d : HasDerivAt γX (X (ψ u)) 0 := by
            have hd_l : HasDerivAt (fun s : ℝ ↦ u + s • duX) duX 0 := by
              rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp
            have h0 : (fun s : ℝ ↦ u + s • duX) 0 = u := by simp
            have hψd0 : HasFDerivAt ψ (fderiv ℝ ψ u) ((fun s : ℝ ↦ u + s • duX) 0) := by
              rw [h0]; exact (hψ_c.differentiable (by norm_num) u).hasFDerivAt
            have hd := hψd0.comp_hasDerivAt 0 hd_l
            exact hd.congr_deriv hduX
          have hγY_d : HasDerivAt γY (Y (ψ u)) 0 := by
            have hd_l : HasDerivAt (fun s : ℝ ↦ u + s • duY) duY 0 := by
              rw [hasDerivAt_iff_isLittleO_nhds_zero]; simp
            have h0 : (fun s : ℝ ↦ u + s • duY) 0 = u := by simp
            have hψd0 : HasFDerivAt ψ (fderiv ℝ ψ u) ((fun s : ℝ ↦ u + s • duY) 0) := by
              rw [h0]; exact (hψ_c.differentiable (by norm_num) u).hasFDerivAt
            have hd := hψd0.comp_hasDerivAt 0 hd_l
            exact hd.congr_deriv hduY
          exact lieBracket_tangent_of_defining_eq (hg_cu u hu)
            ((iteratedBrackets_contDiff_top S.smooth_vf r X hX).of_le (by simp)).contDiffAt
            ((S.smooth_vf Y hY).of_le (by simp)).contDiffAt
            (by simp [γX]) hγX_d (by simp [γY]) hγY_d
            (hγX_ev.mono fun s hs ↦ htan_base Y hY (u + s • duX) hs)
            (hγY_ev.mono fun s hs ↦ ih X hX (u + s • duY) hs)
    -- Contradict LARC at `y₀ = ψ 0`!
    obtain ⟨r₀, hr₀⟩ := hLARC y₀ hy₀_Ω
    have hle_ker : evalSpan (iteratedBrackets ℱ r₀) y₀ ≤
        LinearMap.ker (fderiv ℝ g y₀).toLinearMap := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨Z, hZ, rfl⟩
      rw [← hψ0]
      exact htan_all r₀ Z hZ 0 h0U
    rw [hr₀, top_le_iff] at hle_ker
    have hW_top : W = ⊤ := by
      rw [← hrange0, ← hker_eq 0 h0U, hψ0, hle_ker]
    have hkd : k = d := by
      rw [← hW_dim, hW_top, finrank_top, Module.finrank_fin_fun]
    exact hne hkd
  -- When `k = d`, `fderiv ℝ ψ 0` is a linear equivalence `(Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)`!
  have hk_d_eq : Module.finrank ℝ (Fin k → ℝ) = Module.finrank ℝ (Fin d → ℝ) := by
    simp [hk_eq_d]
  let e : (Fin k → ℝ) ≃L[ℝ] (Fin d → ℝ) :=
    (LinearEquiv.ofBijective (fderiv ℝ ψ 0).toLinearMap
      ⟨hL0_inj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hk_d_eq).mp
        hL0_inj⟩).toContinuousLinearEquiv
  have hΨ_stay_o : IsOpen { u : Fin k → ℝ | MultiFlowIn Ω S.flow xs (ts + emb u) z₀ } :=
    (multiFlow_stays_open S hΩ hxs).preimage
      ((continuous_const.add emb.continuous).prodMk continuous_const)
  have hψ_strict : HasStrictFDerivAt ψ e.toContinuousLinearMap 0 :=
    (hψ_c.contDiffAt.hasStrictFDerivAt' (hψ_hd 0) (by norm_num)).congr_fderiv
      (hψ_hd 0).fderiv.symm
  -- Inverse function theorem gives an open neighborhood `V` of `y₀` inside `orbit Ω S.flow ℱ z₀`!
  let hφ := hψ_strict.toOpenPartialHomeomorph ψ
  have hV_mem : orbit Ω S.flow ℱ z₀ ∈ 𝓝 y₀ := by
    let U0 : Set (Fin k → ℝ) := { u | MultiFlowIn Ω S.flow xs (ts + emb u) z₀ }
    have hU0_src : U0 ∩ hφ.source ∈ 𝓝 (0 : Fin k → ℝ) :=
      (hΨ_stay_o.inter hφ.open_source).mem_nhds
        ⟨by simpa using hstay₀, hψ_strict.mem_toOpenPartialHomeomorph_source⟩
    have hsym_c : ContinuousAt hφ.symm y₀ := by
      have ht : y₀ ∈ hφ.target := by
        rw [← hψ0, ← hψ_strict.toOpenPartialHomeomorph_coe]
        exact hφ.map_source hψ_strict.mem_toOpenPartialHomeomorph_source
      exact (hφ.symm.continuousOn.continuousAt (hφ.open_target.mem_nhds ht))
    have hsym0 : hφ.symm y₀ = 0 := by
      rw [← hψ0, ← hψ_strict.toOpenPartialHomeomorph_coe]
      exact hφ.left_inv hψ_strict.mem_toOpenPartialHomeomorph_source
    have htarget : y₀ ∈ hφ.target := by
      rw [← hψ0, ← hψ_strict.toOpenPartialHomeomorph_coe]
      exact hφ.map_source hψ_strict.mem_toOpenPartialHomeomorph_source
    filter_upwards [hφ.open_target.mem_nhds htarget,
      hsym_c.eventually (hsym0.symm ▸ hU0_src)] with y hy_tgt hy_in
    have hψ_y : ψ (hφ.symm y) = y := by
      rw [← hψ_strict.toOpenPartialHomeomorph_coe]; exact hφ.right_inv hy_tgt
    rw [← hψ_y]
    exact multiFlow_mem_orbit S.flow hxs hy_in.1
  -- Pull back `hV_mem` from `y₀ = multiFlow S.flow xs ts z₀` to `z₀` along the forward map!
  have hmf_z_c : Continuous (fun z : Fin d → ℝ ↦ multiFlow S.flow xs ts z) :=
    (multiFlow_contDiff S hxs).continuous.comp (continuous_const.prodMk continuous_id)
  have hmf_stay_z : IsOpen { z : Fin d → ℝ | MultiFlowIn Ω S.flow xs ts z } :=
    (multiFlow_stays_open S hΩ hxs).preimage (continuous_const.prodMk continuous_id)
  filter_upwards [hmf_stay_z.mem_nhds hstay₀, hmf_z_c.continuousAt.eventually hV_mem]
    with z hz_stay hz_orb
  exact hz_orb.trans ((multiFlow_mem_orbit S.flow hxs hz_stay).symm' S)

/-- **Chow–Rashevskii Connectivity Theorem** (Chow 1939; Rashevskii 1938; Sontag 1998, Ch. 4;
Agrachev–Sachkov 2004, Ch. 5; Montgomery 2002, Ch. 2):
if `Ω ⊆ ℝ^d` is open and preconnected and `ℱ` satisfies LARC at every point of `Ω`, then **any**
two points `x, y ∈ Ω` can be joined by a finite concatenation of horizontal flow segments staying
inside `Ω`. Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 4, Chow–Rashevskii theorem" (relation := adapted)]
theorem chow_rashevskii_connected {Ω : Set (Fin d → ℝ)}
    {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) (hΩ_o : IsOpen Ω) (hΩ_c : IsPreconnected Ω)
    (hLARC : ∀ x ∈ Ω, SatisfiesLARC ℱ x)
    {x y : Fin d → ℝ} (hx : x ∈ Ω) (hy : y ∈ Ω) :
    ReachableIn Ω S.flow ℱ x y := by
  let U : Set (Fin d → ℝ) := orbit Ω S.flow ℱ x
  let V : Set (Fin d → ℝ) := ⋃ z ∈ Ω \ U, orbit Ω S.flow ℱ z
  have hU_o : IsOpen U := chow_rashevskii_orbit_isOpen S hΩ_o hLARC hx
  have hV_o : IsOpen V := isOpen_biUnion fun z hz ↦
    chow_rashevskii_orbit_isOpen S hΩ_o hLARC hz.1
  have hdisj : Disjoint U V := by
    rw [Set.disjoint_left]
    intro w hwU hwV
    obtain ⟨z, hz, hwz⟩ := mem_iUnion₂.mp hwV
    exact hz.2 (hwU.trans (hwz.symm' S))
  have hsub : Ω ⊆ U ∪ V := fun w hw ↦ by
    by_cases hwU : w ∈ U
    · exact Or.inl hwU
    · exact Or.inr (mem_iUnion₂.mpr ⟨w, ⟨hw, hwU⟩, ReachableIn.refl hw⟩)
  have hne : (Ω ∩ U).Nonempty := ⟨x, hx, ReachableIn.refl hx⟩
  exact hΩ_c.subset_left_of_subset_union hU_o hV_o hdisj hsub hne hy

/-- **Global Chow–Rashevskii Connectivity on `ℝ^d`**: if `ℱ` satisfies LARC at every point of
`ℝ^d`, then every pair `x, y : Fin d → ℝ` is connected by a finite concatenation of horizontal
flow segments.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 4, Chow–Rashevskii theorem" (relation := adapted)]
theorem chow_rashevskii_global {ℱ : Set ((Fin d → ℝ) → (Fin d → ℝ))}
    (S : SmoothFlowFamily ℱ) (hLARC : ∀ x : Fin d → ℝ, SatisfiesLARC ℱ x)
    (x y : Fin d → ℝ) :
    ReachableIn Set.univ S.flow ℱ x y :=
  chow_rashevskii_connected S isOpen_univ isPreconnected_univ
    (fun z _ ↦ hLARC z) (mem_univ x) (mem_univ y)

end TangencyAndChowRashevskii

end OptimizationDynamics.Systems.ChowRashevskii
