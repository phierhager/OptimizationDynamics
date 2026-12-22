/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FrankWolfe.ShortStep
public import OptimizationDynamics.VI.Gap
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProductMeasure
import Mathlib.Analysis.Calculus.FDeriv.Basic
import OptimizationDynamics.Dynamics.FrankWolfe.Smooth
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Foundations.Probability.FinitePrefix
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Sequences.ConditionalGradient

/-!
# Affine-invariant curvature and linear rates for Frank–Wolfe (`5.08`)

Deepens the Frank–Wolfe suite on arbitrary real normed spaces `E` (no completeness or finite
dimension required):

- **Jaggi's affine-invariant curvature constant `[jaggi2013]`**: `HasFWCurvature C f D Cf`
  yields `O(C_f / (n + 2))` primal error (`frankWolfe_curvature_objective_le`), dyadic-window
  VI gap certificates (`frankWolfe_curvature_exists_gap_le`), and objective convergence to a
  constructed minimizer (`frankWolfe_curvature_tendsto_min`) without assuming a global
  Lipschitz gradient. `hasFWCurvature_of_lipschitz` recovers `C_f = L diam(C)²`.
- **Strongly convex constraint sets `[garber2015]`**: `IsStronglyConvexSet C α` gives global
  linear convergence `h_k ≤ (1 - min (1/2) (α c_g / (8 L)))^k h_0` for `frankWolfeShortStep`
  when `c_g ≤ ‖D x‖` on `C` (using the exact dual norm, valid in any real normed space).
- **Interior optimum linear rate `[guelat1986]`**: if `closedBall x* r ⊆ C` with `r > 0` and
  `f` is `μ`-strongly convex, `frankWolfeShortStep` achieves global linear convergence
  `h_k ≤ (1 - min (1/2) (μ r² / (L diam(C)²)))^k h_0`.
- **Separable product / block-coordinate Frank–Wolfe `[jaggi2013]`**: deterministic cyclic
  block-coordinate Frank–Wolfe on a product of `M` compact convex sets preserves the exact
  `2 (∑ᵢ C_i) / (n + 2)` affine-invariant rate per sweep.
-/

@[expose] public section

open Filter Set Topology
open scoped BigOperators

namespace OptimizationDynamics

section AffineInvariantCurvature

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E}

/-- **Jaggi's affine-invariant curvature upper bound `[jaggi2013]`.**
`Cf ≥ 0` bounds the first-order Taylor remainder along every feasible line segment in `C`:
`f (x + γ • (s - x)) ≤ f x + γ * D x (s - x) + (γ² / 2) * Cf`. -/
def HasFWCurvature (C : Set E) (f : E → ℝ) (D : E → StrongDual ℝ E) (Cf : ℝ) : Prop :=
  0 ≤ Cf ∧ ∀ x ∈ C, ∀ s ∈ C, ∀ γ ∈ Icc (0 : ℝ) 1,
    f ((1 - γ) • x + γ • s) ≤ f x + γ * D x (s - x) + Cf / 2 * γ ^ 2

/-- Every `L`-smooth objective on a bounded convex set `C` satisfies `HasFWCurvature` with
`Cf = L * diam(C)²`. -/
@[original, nolint taxonomy]
theorem hasFWCurvature_of_lipschitz (hconv : Convex ℝ C) (hbdd : Bornology.IsBounded C)
    (hF : ∀ x ∈ C, HasFDerivAt f (D x) x) {L : NNReal} (hLip : LipschitzOnWith L D C) :
    HasFWCurvature C f D ((L : ℝ) * Metric.diam C ^ 2) := by
  refine ⟨by positivity, fun x hx s hs γ hγ ↦ ?_⟩
  set y : E := (1 - γ) • x + γ • s
  have hy : y ∈ C := hconv hx hs (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  have hdiff : y - x = γ • (s - x) := by dsimp [y]; rw [sub_smul, one_smul, smul_sub]; abel
  have hdesc := descentLemma_fderiv hconv hx hy hF hLip
  have hnorm : ‖y - x‖ ≤ γ * Metric.diam C := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.1]
    exact mul_le_mul_of_nonneg_left
      (by simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hbdd hs hx) hγ.1
  have hsq : ‖y - x‖ ^ 2 ≤ γ ^ 2 * Metric.diam C ^ 2 := by
    calc ‖y - x‖ ^ 2 ≤ (γ * Metric.diam C) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      _ = γ ^ 2 * Metric.diam C ^ 2 := mul_pow _ _ _
  have hlin : D x (y - x) = γ * D x (s - x) := by rw [hdiff, map_smul, smul_eq_mul]
  rw [hlin] at hdesc
  have hmul : (L : ℝ) * ‖y - x‖ ^ 2 / 2 ≤ (L : ℝ) * Metric.diam C ^ 2 / 2 * γ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hsq L.2
    calc (L : ℝ) * ‖y - x‖ ^ 2 / 2 ≤ (L : ℝ) * (γ ^ 2 * Metric.diam C ^ 2) / 2 :=
          div_le_div_of_nonneg_right h1 zero_le_two
      _ = (L : ℝ) * Metric.diam C ^ 2 / 2 * γ ^ 2 := by ring
  linarith

/-- **Affine-invariant `O(C_f / (n + 2))` Frank–Wolfe primal rate (`5.08`, `[jaggi2013]`).**
On any nonempty compact convex subset `C` of an arbitrary real normed space `E`, if `f` is
convex and differentiable on `C` with affine-invariant curvature constant `Cf`, then the
canonical Frank–Wolfe iterates satisfy `f(x_n) - f(z) ≤ 2 Cf / (n + 2)` for all `n ≥ 1` and
every feasible `z ∈ C`. This differs from `[jaggi2013]` by constructing every linear minimum
and iterate explicitly via `frankWolfe` on arbitrary (possibly incomplete or infinite-dimensional)
real normed spaces, with no Lipschitz-gradient assumption. -/
@[main_result, cite jaggi2013 "Theorem 1 (Affine-invariant primal convergence)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Affine-invariant objective error at most 2 C_f / (n + 2)")]
theorem frankWolfe_curvature_objective_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    {Cf : ℝ} (hcurv : HasFWCurvature C f D Cf) {x₀ z : E} (hx₀ : x₀ ∈ C) (hz : z ∈ C)
    {n : ℕ} (hn : 1 ≤ n) :
    f (frankWolfe hC hne D x₀ n) - f z ≤ 2 * Cf / ((n : ℝ) + 2) := by
  refine canonical_quadratic_recurrence_rate
    (u := fun k ↦ f (frankWolfe hC hne D x₀ k) - f z) (A := Cf) hcurv.1 (fun k ↦ ?_) hn
  have hx : frankWolfe hC hne D x₀ k ∈ C := frankWolfe_mem hC hne hf.1 D hx₀ k
  set s : E := frankWolfeAtom hC hne (D (frankWolfe hC hne D x₀ k))
  have hs : s ∈ C := frankWolfeAtom_mem hC hne _
  set γ : ℝ := frankWolfeStepSize k
  have hγ : γ ∈ Icc (0 : ℝ) 1 := ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
  have hstep : f (frankWolfe hC hne D x₀ (k + 1)) ≤
      f (frankWolfe hC hne D x₀ k) + γ * D (frankWolfe hC hne D x₀ k)
        (s - frankWolfe hC hne D x₀ k) + Cf / 2 * γ ^ 2 := by
    simpa only [frankWolfe_succ, frankWolfeStep, s, γ] using hcurv.2 _ hx s hs γ hγ
  have hmin : D (frankWolfe hC hne D x₀ k) s ≤ D (frankWolfe hC hne D x₀ k) z :=
    isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) z hz
  have hconv_z : f (frankWolfe hC hne D x₀ k) +
      D (frankWolfe hC hne D x₀ k) (z - frankWolfe hC hne D x₀ k) ≤ f z := by
    have := hf.fderiv_apply_sub_le hx hz (hF _ hx)
    linarith
  have hgap : D (frankWolfe hC hne D x₀ k) (s - frankWolfe hC hne D x₀ k) ≤
      -(f (frankWolfe hC hne D x₀ k) - f z) := by
    rw [map_sub] at hconv_z ⊢
    linarith
  have hmul : γ * D (frankWolfe hC hne D x₀ k) (s - frankWolfe hC hne D x₀ k) ≤
      -γ * (f (frankWolfe hC hne D x₀ k) - f z) := by
    nlinarith [hγ.1]
  have hγdef : γ = 2 / ((k : ℝ) + 2) := rfl
  rw [← hγdef]
  linarith

/-- **Affine-invariant dyadic-window VI gap certificate (`5.08`, `[jaggi2013]`).**
Under the curvature bound `HasFWCurvature C f D Cf` alone (no Lipschitz gradient assumption),
every dyadic window `[K, 2K]` (`K ≥ 1`) contains an actual Frank–Wolfe iterate with VI gap
at most `9 C_f / (2 (K + 1))`. This differs from `[jaggi2013]` by constructing an objective
minimum from compactness and certifying the existing `GapLE` predicate on the actual path. -/
@[main_result, cite jaggi2013 "Theorem 2 (Duality gap certificate in curvature)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := bestIterate)
    (rate := "Affine-invariant VI gap at most 9 C_f / (2(K+1)) in [K, 2K]")]
theorem frankWolfe_curvature_exists_gap_le (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    {Cf : ℝ} (hcurv : HasFWCurvature C f D Cf) {x₀ : E} (hx₀ : x₀ ∈ C)
    {K : ℕ} (hK : 1 ≤ K) :
    ∃ k ∈ Finset.Icc K (2 * K), GapLE D C (frankWolfe hC hne D x₀ k)
      (9 * Cf / (2 * ((K : ℝ) + 1))) := by
  let x := frankWolfe hC hne D x₀
  let g (k : ℕ) := D (x k) (x k - frankWolfeAtom hC hne (D (x k)))
  have hx (k : ℕ) : x k ∈ C := frankWolfe_mem hC hne hf.1 D hx₀ k
  obtain ⟨z, hz, hmin⟩ := hC.exists_isMinOn hne
    (show ContinuousOn f C from fun y hy ↦ (hF y hy).continuousAt.continuousWithinAt)
  have hgap_ge (k : ℕ) : f (x k) - f z ≤ g k := by
    have h1 : D (x k) (frankWolfeAtom hC hne (D (x k))) ≤ D (x k) z :=
      isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) z hz
    have h2 : f (x k) + D (x k) (z - x k) ≤ f z := by
      have := hf.fderiv_apply_sub_le (hx k) hz (hF _ (hx k))
      linarith
    dsimp [g]
    rw [map_sub] at h2 ⊢
    linarith
  have hstep (k : ℕ) : f (x (k + 1)) - f z ≤
      (f (x k) - f z) - (2 / ((k : ℝ) + 2)) * g k + Cf / 2 * (2 / ((k : ℝ) + 2)) ^ 2 := by
    have hh := hcurv.2 (x k) (hx k) (frankWolfeAtom hC hne (D (x k)))
      (frankWolfeAtom_mem hC hne _) (frankWolfeStepSize k)
      ⟨(frankWolfeStepSize_pos k).le, frankWolfeStepSize_le_one k⟩
    have heq : D (x k) (frankWolfeAtom hC hne (D (x k)) - x k) = -g k := by
      dsimp [g]; rw [map_sub, map_sub]; ring
    have hxk : x (k + 1) = (1 - frankWolfeStepSize k) • x k +
        frankWolfeStepSize k • frankWolfeAtom hC hne (D (x k)) := rfl
    rw [heq, ← hxk] at hh
    change f (x (k + 1)) ≤ f (x k) + (2 / ((k : ℝ) + 2)) * (-g k) +
      Cf / 2 * (2 / ((k : ℝ) + 2)) ^ 2 at hh
    linarith
  obtain ⟨k, hk, hg⟩ := canonical_quadratic_recurrence_gap_certificate
    (u := fun k ↦ f (x k) - f z) (g := g) (A := Cf) hcurv.1
    (fun k ↦ sub_nonneg.mpr (hmin (hx k))) hgap_ge hstep hK
  exact ⟨k, hk, (frankWolfeAtom_gap_le hC hne (x k)).mono_bound hg⟩

end AffineInvariantCurvature

section LinearRates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {C : Set E} {f : E → ℝ} {D : E → StrongDual ℝ E}

/-- **Strongly convex constraint set (Levitin–Polyak / Garber–Hazan `[garber2015]`).**
For every `x, y ∈ C`, `γ ∈ [0, 1]`, and unit vector `‖u‖ ≤ 1`, the perturbed convex
combination `(1 - γ) • x + γ • y + (α / 2) * γ * (1 - γ) * ‖x - y‖² • u` stays in `C`. -/
def IsStronglyConvexSet (C : Set E) (α : ℝ) : Prop :=
  0 < α ∧ ∀ x ∈ C, ∀ y ∈ C, ∀ γ ∈ Icc (0 : ℝ) 1, ∀ u : E, ‖u‖ ≤ 1 →
    (1 - γ) • x + γ • y + ((α / 2) * γ * (1 - γ) * ‖x - y‖ ^ 2) • u ∈ C

/-- Dual-norm lower bound yields the Garber–Hazan quadratic gap inequality
`α * c_g / 4 * ‖x - s‖² ≤ d (x - s)` for any linear minimizer `s` of `d` over an
`α`-strongly convex set `C`. -/
@[original, nolint taxonomy]
theorem stronglyConvexSet_linear_gap_ge {α c_g : ℝ} (hSC : IsStronglyConvexSet C α)
    {x s : E} (hx : x ∈ C) (hs : s ∈ C) {d : StrongDual ℝ E} (hmin : IsMinOn d C s)
    (hd : c_g ≤ ‖d‖) :
    α * c_g / 4 * ‖x - s‖ ^ 2 ≤ d (x - s) := by
  have hbound : ∀ t < c_g, α * t / 4 * ‖x - s‖ ^ 2 ≤ d (x - s) := by
    intro t ht
    have hlt : t < ‖d‖ := ht.trans_le hd
    by_cases ht0 : t ≤ 0
    · have hg0 : 0 ≤ d (x - s) := by
        rw [map_sub]; exact sub_nonneg.mpr (isMinOn_iff.mp hmin x hx)
      have hnonpos : α * t / 4 * ‖x - s‖ ^ 2 ≤ 0 := by
        have h1 : α * t / 4 ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hSC.1.le ht0) (by norm_num)
        exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
      exact hnonpos.trans hg0
    · push Not at ht0
      have hnorm_pos : 0 < ‖d‖ := ht0.trans hlt
      obtain ⟨v, hv_pos, hv_gt⟩ : ∃ v : E, 0 < ‖v‖ ∧ t * ‖v‖ ≤ d v := by
        by_contra hall
        push Not at hall
        have hle : ‖d‖ ≤ t := ContinuousLinearMap.opNorm_le_bound d ht0.le fun v ↦ by
          by_cases hv : v = 0
          · simp [hv]
          · have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
            have h1 := hall v hvp
            have h2 := hall (-v) (by simpa using hvp)
            rw [map_neg, norm_neg] at h2
            rw [Real.norm_eq_abs]
            exact abs_le.2 ⟨by linarith, h1.le⟩
        linarith
      let u : E := (-(‖v‖⁻¹)) • v
      have hu : ‖u‖ ≤ 1 := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (inv_pos.2 hv_pos),
          inv_mul_cancel₀ hv_pos.ne']
      have hw : (1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • s +
          ((α / 2) * (1 / 2) * (1 - 1 / 2) * ‖x - s‖ ^ 2) • u ∈ C :=
        hSC.2 x hx s hs (1 / 2) ⟨by norm_num, by norm_num⟩ u hu
      have hopt : d s ≤ d ((1 - (1 / 2 : ℝ)) • x + (1 / 2 : ℝ) • s +
          ((α / 2) * (1 / 2) * (1 - 1 / 2) * ‖x - s‖ ^ 2) • u) :=
        isMinOn_iff.mp hmin _ hw
      have hdu : d u ≤ -t := by
        simp only [u, map_smul, smul_eq_mul]
        have h1 : t ≤ (‖v‖⁻¹) * d v := by
          have := mul_le_mul_of_nonneg_left hv_gt (inv_nonneg.2 hv_pos.le)
          rwa [← mul_assoc, mul_comm (‖v‖⁻¹) t, mul_assoc, inv_mul_cancel₀ hv_pos.ne', mul_one]
            at this
        linarith
      rw [map_add, map_add, map_smul, map_smul, map_smul] at hopt
      simp only [smul_eq_mul] at hopt
      rw [map_sub]
      have hc0 : 0 ≤ (α / 2) * (1 / 2) * (1 - 1 / 2) * ‖x - s‖ ^ 2 := by
        have hα := hSC.1.le; positivity
      have hprod := mul_le_mul_of_nonneg_left hdu hc0
      linarith
  by_contra h
  push Not at h
  have hpos : 0 < α * ‖x - s‖ ^ 2 / 4 := by
    by_contra hz
    push Not at hz
    have hg0 : 0 ≤ d (x - s) := by
      rw [map_sub]; exact sub_nonneg.mpr (isMinOn_iff.mp hmin x hx)
    have h0 : α * ‖x - s‖ ^ 2 / 4 = 0 := le_antisymm hz (by have := hSC.1.le; positivity)
    have hmul0 : α * c_g / 4 * ‖x - s‖ ^ 2 = 0 := by
      calc α * c_g / 4 * ‖x - s‖ ^ 2 = (α * ‖x - s‖ ^ 2 / 4) * c_g := by ring
        _ = 0 := by rw [h0, zero_mul]
    linarith
  let t : ℝ := (d (x - s) / (α * ‖x - s‖ ^ 2 / 4) + c_g) / 2
  have ht_lt : t < c_g := by
    dsimp [t]
    have h1 : d (x - s) / (α * ‖x - s‖ ^ 2 / 4) < c_g :=
      (div_lt_iff₀ hpos).2 (by linarith)
    linarith
  have hres := hbound t ht_lt
  have h1 : d (x - s) < t * (α * ‖x - s‖ ^ 2 / 4) := by
    have hlt : d (x - s) / (α * ‖x - s‖ ^ 2 / 4) < t := by
      dsimp [t]
      have := (div_lt_iff₀ hpos).2 (by linarith : d (x - s) < c_g * (α * ‖x - s‖ ^ 2 / 4))
      linarith
    exact (div_lt_iff₀ hpos).1 hlt
  linarith

/-- One-step linear contraction of `frankWolfeShortStep` given a quadratic gap-norm bound
`κ * ‖x - s‖² ≤ D x (x - s)`. -/
private theorem shortStep_linear_step (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    {L : NNReal} (hL : 0 < (L : ℝ)) (hLip : LipschitzOnWith L D C)
    {κ : ℝ} (hκ : 0 < κ) {x : C} {z : E} (hz : z ∈ C) (hmin : IsMinOn f C z)
    (hgap_norm : κ * ‖(x : E) - frankWolfeAtom hC hne (D x)‖ ^ 2 ≤
      D x ((x : E) - frankWolfeAtom hC hne (D x))) :
    f (frankWolfeShortStep hC hne hf.1 L D x : E) - f z ≤
      (1 - min (1 / 2) (κ / (2 * (L : ℝ)))) * (f (x : E) - f z) := by
  set s : E := frankWolfeAtom hC hne (D x)
  have hs : s ∈ C := frankWolfeAtom_mem hC hne _
  set g : ℝ := D x ((x : E) - s)
  set h : ℝ := f (x : E) - f z
  have hg_ge_h : h ≤ g := by
    have h1 : D x s ≤ D x z := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) z hz
    have h2 : f (x : E) + D x (z - x) ≤ f z := by
      have := hf.fderiv_apply_sub_le x.2 hz (hF _ x.2); linarith
    dsimp [g, h]
    rw [map_sub] at h2 ⊢
    linarith
  have hg0 : 0 ≤ g := by
    dsimp [g]; rw [map_sub]; exact sub_nonneg.mpr (isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _)
      x x.2)
  set γ : ℝ := frankWolfeShortStepSize hC hne L D x
  have hγ : γ ∈ Icc (0 : ℝ) 1 := frankWolfeShortStepSize_mem hC hne L D x
  have hy_eq : (frankWolfeShortStep hC hne hf.1 L D x : E) = (1 - γ) • (x : E) + γ • s := rfl
  have hy_mem : (frankWolfeShortStep hC hne hf.1 L D x : E) ∈ C :=
    (frankWolfeShortStep hC hne hf.1 L D x).2
  have hdesc := descentLemma_fderiv hf.1 x.2 hy_mem hF hLip
  have hdiff : (frankWolfeShortStep hC hne hf.1 L D x : E) - (x : E) = γ • (s - (x : E)) := by
    rw [hy_eq, sub_smul, one_smul, smul_sub]; abel
  have hnorm_eq : ‖(frankWolfeShortStep hC hne hf.1 L D x : E) - (x : E)‖ = γ * ‖(x : E) - s‖ := by
    rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.1, norm_sub_rev]
  have hlin_eq : D x ((frankWolfeShortStep hC hne hf.1 L D x : E) - (x : E)) = -γ * g := by
    rw [hdiff, map_smul, smul_eq_mul, map_sub]
    dsimp [g]; rw [map_sub]; ring
  rw [hlin_eq, hnorm_eq, mul_pow] at hdesc
  set denom : ℝ := (L : ℝ) * ‖(x : E) - s‖ ^ 2
  have hstep_sub : f (frankWolfeShortStep hC hne hf.1 L D x : E) - f z ≤
      h - γ * g + denom / 2 * γ ^ 2 := by
    dsimp [h, denom]; linarith
  by_cases hdenom : denom = 0
  · have hxs : ‖(x : E) - s‖ = 0 := by
      have hsq : ‖(x : E) - s‖ ^ 2 = 0 := by
        dsimp [denom] at hdenom
        exact (mul_eq_zero.1 hdenom).resolve_left hL.ne'
      exact sq_eq_zero_iff.1 hsq
    have hsx : (x : E) = s := sub_eq_zero.1 (norm_eq_zero.1 hxs)
    have hg_zero : g = 0 := by dsimp [g]; rw [hsx, sub_self, map_zero]
    have hγ0 : γ = 0 := by
      change min 1 (g / denom) = 0
      simp [hdenom]
    have hh_le : h ≤ 0 := hg_zero ▸ hg_ge_h
    have hρ : min (1 / 2) (κ / (2 * (L : ℝ))) ≤ 1 / 2 := min_le_left _ _
    have h1 : f (frankWolfeShortStep hC hne hf.1 L D x : E) - f z ≤ h := by
      rw [hγ0, hdenom] at hstep_sub; linarith
    have h2 : 0 ≤ min (1 / 2) (κ / (2 * (L : ℝ))) := le_min (by norm_num) (by positivity)
    have hh_ge : 0 ≤ h := sub_nonneg.mpr (isMinOn_iff.mp hmin x x.2)
    have hh_eq : h = 0 := le_antisymm hh_le hh_ge
    rw [hh_eq] at h1 ⊢
    linarith
  · have hdp : 0 < denom := lt_of_le_of_ne (by positivity) (Ne.symm hdenom)
    have hγ_def : γ = min 1 (g / denom) := rfl
    by_cases hle : g / denom ≤ 1
    · have hγeq : γ = g / denom := by rw [hγ_def, min_eq_right hle]
      have hval : h - γ * g + denom / 2 * γ ^ 2 = h - g ^ 2 / (2 * denom) := by
        rw [hγeq]; field_simp; ring
      have hratio : κ / (2 * (L : ℝ)) * g ≤ g ^ 2 / (2 * denom) := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp [denom]
        have := mul_le_mul_of_nonneg_right hgap_norm hg0
        nlinarith [hL]
      have hρ_le : min (1 / 2) (κ / (2 * (L : ℝ))) ≤ κ / (2 * (L : ℝ)) := min_le_right _ _
      have hρ_nn : 0 ≤ min (1 / 2) (κ / (2 * (L : ℝ))) := le_min (by norm_num) (by positivity)
      rw [hval] at hstep_sub
      nlinarith
    · have hγeq : γ = 1 := by rw [hγ_def, min_eq_left (le_of_not_ge hle)]
      have hdg : denom ≤ g := (le_div_iff₀ hdp).1 (le_of_not_ge hle) |> fun h1 ↦ by linarith
      have hval : h - γ * g + denom / 2 * γ ^ 2 ≤ h - g / 2 := by rw [hγeq]; linarith
      have hρ_le : min (1 / 2) (κ / (2 * (L : ℝ))) ≤ 1 / 2 := min_le_left _ _
      have hρ_nn : 0 ≤ min (1 / 2) (κ / (2 * (L : ℝ))) := le_min (by norm_num) (by positivity)
      nlinarith

/-- **Global linear convergence of short-step Frank–Wolfe on strongly convex sets (`5.08`,
`[garber2015]`).** On any nonempty compact `α`-strongly convex set `C` in an arbitrary real
normed space `E`, if `f` is convex with `L`-Lipschitz derivative (`L > 0`) and dual-norm
gradient floor `c_g ≤ ‖D x‖` on `C` (`c_g > 0`), then `frankWolfeShortStep` iterates satisfy
`f(x_k) - f(z) ≤ (1 - min (1/2) (α c_g / (8 L)))^k * (f(x_0) - f(z))` for every `k` and
every minimizer `z ∈ C`. This differs from `[garber2015]` by working in arbitrary real normed
spaces using the exact operator dual norm without Euclidean or finite-dimensional structure. -/
@[main_result, cite garber2015 "Theorem 1 (Linear rate over strongly convex sets)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Global linear rate (1 - min(1/2, alpha * c_g / (8 * L)))^k")]
theorem frankWolfe_strongly_convex_set_linear_rate (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    {L : NNReal} (hL : 0 < (L : ℝ)) (hLip : LipschitzOnWith L D C)
    {α c_g : ℝ} (hSC : IsStronglyConvexSet C α) (hcg : 0 < c_g)
    (hgrad_lb : ∀ x ∈ C, c_g ≤ ‖D x‖) {z : E} (hz : z ∈ C) (hmin : IsMinOn f C z)
    (x₀ : C) (k : ℕ) :
    let T := frankWolfeShortStep hC hne hf.1 L D
    let ρ := min (1 / 2) (α * c_g / (8 * (L : ℝ)))
    f ((T^[k] x₀) : E) - f z ≤ (1 - ρ) ^ k * (f (x₀ : E) - f z) := by
  intro T ρ
  have h1ρ : 0 ≤ 1 - ρ := by
    have : ρ ≤ 1 / 2 := min_le_left _ _; linarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    set x := T^[k] x₀
    have hgap := stronglyConvexSet_linear_gap_ge hSC x.2 (frankWolfeAtom_mem hC hne (D x))
      (frankWolfeAtom_isMinOn hC hne (D x)) (hgrad_lb x x.2)
    have hstep := shortStep_linear_step hC hne hf hF hL hLip
      (κ := α * c_g / 4) (by have := hSC.1; positivity) hz hmin hgap
    have hρ_eq : min (1 / 2) ((α * c_g / 4) / (2 * (L : ℝ))) = ρ := by
      dsimp [ρ]; congr 1; ring
    rw [hρ_eq] at hstep
    exact hstep.trans ((mul_le_mul_of_nonneg_left ih h1ρ).trans_eq (by ring))

/-- **Global linear convergence of short-step Frank–Wolfe for interior optima (`5.08`,
`[guelat1986]`).** If `f` is `μ`-strongly convex (`μ > 0`) with `L`-Lipschitz derivative
(`L > 0`) on a compact convex set `C` containing `closedBall z r` (`r > 0`) around a minimizer
`z`, then `frankWolfeShortStep` iterates satisfy
`f(x_k) - f(z) ≤ (1 - min (1/2) (μ r² / (L diam(C)²)))^k * (f(x_0) - f(z))`.
This differs from `[guelat1986]` by working in arbitrary real normed spaces using the exact
dual norm and `frankWolfeShortStep`. -/
@[main_result, cite guelat1986 "Theorem 2 (Linear convergence for interior optimum)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := lastIterate)
    (rate := "Global linear rate (1 - min(1/2, mu * r^2 / (L * diam(C)^2)))^k")]
theorem frankWolfe_interior_optimum_linear_rate (hC : IsCompact C) (hne : C.Nonempty)
    (hf : ConvexOn ℝ C f) (hF : ∀ x ∈ C, HasFDerivAt f (D x) x)
    {L : NNReal} (hL : 0 < (L : ℝ)) (hLip : LipschitzOnWith L D C)
    {μ r : ℝ} (hμ : 0 < μ) (hr : 0 < r)
    (hstrong : ∀ x ∈ C, ∀ y ∈ C, f x + D x (y - x) + μ / 2 * ‖y - x‖ ^ 2 ≤ f y)
    {z : E} (hball : Metric.closedBall z r ⊆ C) (hmin : IsMinOn f C z) (x₀ : C) (k : ℕ) :
    let T := frankWolfeShortStep hC hne hf.1 L D
    let ρ := min (1 / 2) (μ * r ^ 2 / ((L : ℝ) * Metric.diam C ^ 2))
    f ((T^[k] x₀) : E) - f z ≤ (1 - ρ) ^ k * (f (x₀ : E) - f z) := by
  intro T ρ
  have hz : z ∈ C := hball (Metric.mem_closedBall_self hr.le)
  by_cases hsub : Subsingleton E
  · have hxeq : ((T^[k] x₀) : E) = z := Subsingleton.elim _ _
    have hx0eq : (x₀ : E) = z := Subsingleton.elim _ _
    simp [hxeq, hx0eq]
  have hnt : Nontrivial E := not_subsingleton_iff_nontrivial.1 hsub
  have hdiam_pos : 0 < Metric.diam C := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E)
    have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
    have hy : z + (r * ‖v‖⁻¹) • v ∈ C := hball (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hr (inv_pos.2 hvp)), mul_assoc, inv_mul_cancel₀ hvp.ne', mul_one])
    have hdist : dist (z + (r * ‖v‖⁻¹) • v) z = r := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (mul_pos hr (inv_pos.2 hvp)), mul_assoc, inv_mul_cancel₀ hvp.ne', mul_one]
    exact hr.trans_le (hdist ▸ Metric.dist_le_diam_of_mem hC.isBounded hy hz)
  have h1ρ : 0 ≤ 1 - ρ := by have : ρ ≤ 1 / 2 := min_le_left _ _; linarith
  have hρ_nn : 0 ≤ ρ := le_min (by norm_num) (by positivity)
  have hstep_all : ∀ x : C, f (T x : E) - f z ≤ (1 - ρ) * (f (x : E) - f z) := by
    intro x
    set s : E := frankWolfeAtom hC hne (D x)
    have hs : s ∈ C := frankWolfeAtom_mem hC hne _
    set g : ℝ := D x ((x : E) - s)
    set h : ℝ := f (x : E) - f z
    have hh0 : 0 ≤ h := sub_nonneg.mpr (isMinOn_iff.mp hmin x x.2)
    have hgap_lb : r * ‖D x‖ ≤ g := by
      have h1 : ∀ t < ‖D x‖, r * t ≤ g := by
        intro t ht
        by_cases ht0 : t ≤ 0
        · have hg0 : 0 ≤ g := by
            dsimp [g]; rw [map_sub]
            exact sub_nonneg.mpr (isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) x x.2)
          exact (mul_nonpos_of_nonneg_of_nonpos hr.le ht0).trans hg0
        · push Not at ht0
          obtain ⟨v, hv_pos, hv_gt⟩ : ∃ v : E, 0 < ‖v‖ ∧ t * ‖v‖ ≤ D x v := by
            by_contra hall
            push Not at hall
            have hle : ‖D x‖ ≤ t := ContinuousLinearMap.opNorm_le_bound (D x) ht0.le fun v ↦ by
              by_cases hv : v = 0
              · simp [hv]
              · have hvp : 0 < ‖v‖ := norm_pos_iff.2 hv
                have h1 := hall v hvp
                have h2 := hall (-v) (by simpa using hvp)
                rw [map_neg, norm_neg] at h2
                rw [Real.norm_eq_abs]
                exact abs_le.2 ⟨by linarith, h1.le⟩
            linarith
          let y : E := z - (r * ‖v‖⁻¹) • v
          have hy : y ∈ C := hball (by
            rw [Metric.mem_closedBall, dist_eq_norm]
            have : y - z = -(r * ‖v‖⁻¹) • v := by dsimp [y]; rw [neg_smul]; abel
            rw [this, norm_smul, Real.norm_eq_abs, abs_neg,
              abs_of_pos (mul_pos hr (inv_pos.2 hv_pos)), mul_assoc, inv_mul_cancel₀ hv_pos.ne',
              mul_one])
          have hs_opt : D x s ≤ D x y := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) y hy
          have hz_ge : 0 ≤ D x ((x : E) - z) := by
            have := hf.fderiv_apply_sub_le x.2 hz (hF _ x.2)
            rw [map_sub] at this ⊢; linarith
          have hdy : D x (z - y) = r * (‖v‖⁻¹ * D x v) := by
            have : z - y = (r * ‖v‖⁻¹) • v := by dsimp [y]; abel
            rw [this, map_smul, smul_eq_mul, mul_assoc]
          have h2 : r * t ≤ r * (‖v‖⁻¹ * D x v) := mul_le_mul_of_nonneg_left (by
            have := mul_le_mul_of_nonneg_left hv_gt (inv_nonneg.2 hv_pos.le)
            rwa [← mul_assoc, mul_comm (‖v‖⁻¹) t, mul_assoc, inv_mul_cancel₀ hv_pos.ne',
              mul_one] at this) hr.le
          dsimp [g]; rw [map_sub] at hz_ge ⊢; rw [map_sub] at hdy; linarith
      by_contra hlt
      push Not at hlt
      let t := (g / r + ‖D x‖) / 2
      have ht_lt : t < ‖D x‖ := by
        dsimp [t]; have := (div_lt_iff₀ hr).2 (by linarith : g < ‖D x‖ * r); linarith
      have ht_gt : g / r < t := by
        dsimp [t]; have := (div_lt_iff₀ hr).2 (by linarith : g < ‖D x‖ * r); linarith
      linarith [h1 t ht_lt, (div_lt_iff₀ hr).1 ht_gt]
    have hnorm_sc : 2 * μ * h ≤ ‖D x‖ ^ 2 := by
      have hsc := hstrong x x.2 z hz
      have hbd : D x (z - x) ≥ -‖D x‖ * ‖z - x‖ := by
        have := (D x).le_opNorm (z - x)
        have := (abs_le.1 (by rwa [Real.norm_eq_abs] at this)).1
        linarith
      have hquad : 0 ≤ (μ * ‖z - x‖ - ‖D x‖) ^ 2 := sq_nonneg _
      nlinarith [hμ]
    have hgsq : 2 * μ * r ^ 2 * h ≤ g ^ 2 := by
      calc 2 * μ * r ^ 2 * h = r ^ 2 * (2 * μ * h) := by ring
        _ ≤ r ^ 2 * ‖D x‖ ^ 2 := mul_le_mul_of_nonneg_left hnorm_sc (sq_nonneg r)
        _ = (r * ‖D x‖) ^ 2 := (mul_pow _ _ _).symm
        _ ≤ g ^ 2 := pow_le_pow_left₀ (by positivity) hgap_lb 2
    set γ : ℝ := frankWolfeShortStepSize hC hne L D x
    have hγ : γ ∈ Icc (0 : ℝ) 1 := frankWolfeShortStepSize_mem hC hne L D x
    have hdesc := descentLemma_fderiv hf.1 x.2 (T x).2 hF hLip
    have hdiff : (T x : E) - (x : E) = γ • (s - (x : E)) := by
      change ((1 - γ) • (x : E) + γ • s) - (x : E) = _; rw [sub_smul, one_smul, smul_sub]; abel
    have hnorm_eq : ‖(T x : E) - (x : E)‖ = γ * ‖(x : E) - s‖ := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg hγ.1, norm_sub_rev]
    have hlin_eq : D x ((T x : E) - (x : E)) = -γ * g := by
      rw [hdiff, map_smul, smul_eq_mul, map_sub]; dsimp [g]; rw [map_sub]; ring
    rw [hlin_eq, hnorm_eq, mul_pow] at hdesc
    set denom : ℝ := (L : ℝ) * ‖(x : E) - s‖ ^ 2
    have hdenom_le : denom ≤ (L : ℝ) * Metric.diam C ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
        (by simpa [dist_eq_norm] using Metric.dist_le_diam_of_mem hC.isBounded x.2 hs) 2) L.2
    have hstep_sub : f (T x : E) - f z ≤ h - γ * g + denom / 2 * γ ^ 2 := by
      dsimp [h, denom]; linarith
    by_cases hdenom : denom = 0
    · have hxs : (x : E) = s := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1
        ((mul_eq_zero.1 hdenom).resolve_left hL.ne')))
      have hg0 : g = 0 := by dsimp [g]; rw [hxs, sub_self, map_zero]
      have hh_eq : h = 0 := by
        have h1 : h ≤ g := by
          have h2 : f (x : E) + D x (z - x) ≤ f z := by
            have := hf.fderiv_apply_sub_le x.2 hz (hF _ x.2); linarith
          have h3 : D x s ≤ D x z := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) z hz
          dsimp [g, h]; rw [map_sub] at h2 ⊢; linarith
        linarith
      have hγ0 : γ = 0 := by change min 1 (g / denom) = 0; simp [hdenom]
      rw [hγ0, hdenom] at hstep_sub
      nlinarith
    · have hdp : 0 < denom := lt_of_le_of_ne (by positivity) (Ne.symm hdenom)
      by_cases hle : g / denom ≤ 1
      · have hγeq : γ = g / denom := min_eq_right hle
        have hval : h - γ * g + denom / 2 * γ ^ 2 = h - g ^ 2 / (2 * denom) := by
          rw [hγeq]; field_simp; ring
        have hratio : μ * r ^ 2 / ((L : ℝ) * Metric.diam C ^ 2) * h ≤ g ^ 2 / (2 * denom) := by
          have h1 : g ^ 2 / (2 * ((L : ℝ) * Metric.diam C ^ 2)) ≤ g ^ 2 / (2 * denom) :=
            div_le_div_of_nonneg_left (sq_nonneg g) (by positivity) (by linarith)
          have h2 : μ * r ^ 2 / ((L : ℝ) * Metric.diam C ^ 2) * h ≤
              g ^ 2 / (2 * ((L : ℝ) * Metric.diam C ^ 2)) := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
            nlinarith [hgsq, mul_pos hL (sq_pos_of_pos hdiam_pos)]
          exact h2.trans h1
        have hρ_le : ρ ≤ μ * r ^ 2 / ((L : ℝ) * Metric.diam C ^ 2) := min_le_right _ _
        rw [hval] at hstep_sub
        nlinarith
      · have hγeq : γ = 1 := min_eq_left (le_of_not_ge hle)
        have hdg : denom ≤ g := by
          have := (lt_div_iff₀ hdp).1 (lt_of_not_ge hle); linarith
        have hval : h - γ * g + denom / 2 * γ ^ 2 ≤ h - g / 2 := by rw [hγeq]; linarith
        have hg_ge_h : h ≤ g := by
          have h1 : D x s ≤ D x z := isMinOn_iff.mp (frankWolfeAtom_isMinOn hC hne _) z hz
          have h2 : f (x : E) + D x (z - x) ≤ f z := by
            have := hf.fderiv_apply_sub_le x.2 hz (hF _ x.2); linarith
          dsimp [g, h]; rw [map_sub] at h2 ⊢; linarith
        have hρ_le : ρ ≤ 1 / 2 := min_le_left _ _
        nlinarith
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', pow_succ']
    exact (hstep_all (T^[k] x₀)).trans ((mul_le_mul_of_nonneg_left ih h1ρ).trans_eq (by ring))

end LinearRates

section CoupledBlockCoordinateFW

open MeasureTheory ProbabilityTheory

variable {M : ℕ} {E : Fin (M + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]
  {C : ∀ i, Set (E i)}

/-- Block-coordinate update on `∀ i : Fin (M + 1), E i`: moves block `j` toward a
minimizer of the partial derivative `D x ∘ single j` over `C j` with step size `γ`. -/
noncomputable def blockFWStep (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (j : Fin (M + 1)) (γ : ℝ)
    (x : ∀ i, E i) : ∀ i, E i :=
  let s := frankWolfeAtom (hC j) (hne j) ((D x).comp (ContinuousLinearMap.single ℝ E j))
  Function.update x j ((1 - γ) • x j + γ • s)

@[original, nolint taxonomy]
theorem blockFWStep_mem (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (hconv : ∀ i, Convex ℝ (C i)) (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i))
    (j : Fin (M + 1)) {γ : ℝ} (hγ : γ ∈ Icc (0 : ℝ) 1) {x : ∀ i, E i}
    (hx : x ∈ Set.pi Set.univ C) :
    blockFWStep hC hne D j γ x ∈ Set.pi Set.univ C := by
  intro i _
  by_cases hij : i = j
  · subst hij
    simpa [blockFWStep] using hconv i (hx i (Set.mem_univ i))
      (frankWolfeAtom_mem (hC i) (hne i) _) (sub_nonneg.2 hγ.2) hγ.1 (sub_add_cancel 1 γ)
  · simpa [blockFWStep, hij] using hx i (Set.mem_univ i)

/-- Randomized block-coordinate Frank–Wolfe trajectory with step size
`γ_k = 2(M + 1) / (k + 2(M + 1))`. -/
noncomputable def blockFWPath (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (x₀ : ∀ i, E i)
    (ω : ℕ → Fin (M + 1)) (k : ℕ) : ∀ i, E i :=
  Nat.rec x₀ (fun n prev ↦
    blockFWStep hC hne D (ω n) (2 * ((M + 1 : ℕ) : ℝ) / ((n : ℝ) + 2 * ((M + 1 : ℕ) : ℝ)))
      prev) k

private lemma blockFWPath_zero (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (x₀ : ∀ i, E i) (ω : ℕ → Fin (M + 1)) :
    blockFWPath hC hne D x₀ ω 0 = x₀ := rfl

private lemma blockFWPath_succ (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (x₀ : ∀ i, E i) (ω : ℕ → Fin (M + 1)) (k : ℕ) :
    blockFWPath hC hne D x₀ ω (k + 1) =
      blockFWStep hC hne D (ω k) (2 * ((M + 1 : ℕ) : ℝ) / ((k : ℝ) + 2 * ((M + 1 : ℕ) : ℝ)))
        (blockFWPath hC hne D x₀ ω k) := rfl

private noncomputable def blockFWPrefix (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (x₀ : ∀ i, E i) :
    (k : ℕ) → (Fin k → Fin (M + 1)) → ∀ i, E i
  | 0, _ => x₀
  | k + 1, u =>
    blockFWStep hC hne D (u (Fin.last k))
      (2 * ((M + 1 : ℕ) : ℝ) / ((k : ℝ) + 2 * ((M + 1 : ℕ) : ℝ)))
      (blockFWPrefix hC hne D x₀ k (Fin.init u))

private lemma blockFWPath_eq_prefix (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    (D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)) (x₀ : ∀ i, E i)
    (ω : ℕ → Fin (M + 1)) (k : ℕ) :
    blockFWPath hC hne D x₀ ω k = blockFWPrefix hC hne D x₀ k (ω ∘ Fin.val) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [blockFWPath_succ, blockFWPrefix, ih]; rfl

/-- **Coupled randomized block-coordinate Frank–Wolfe rate (`5.08`, `[jaggi2013]`).**
On a finite product `∏_{i : Fin (M+1)} C i` of nonempty compact convex sets in arbitrary real
normed spaces `E i`, for any convex differentiable (possibly coupled) objective `f` with
per-block curvature constants `Cf i ≥ 0`, uniform block-coordinate Frank–Wolfe with step
`γ_k = 2(M + 1) / (k + 2(M + 1))` achieves the affine-invariant expected rate
`E[f(x_k) - f(z)] ≤ 2(M + 1) * max(f(x_0) - f(z), (M + 1) ∑ᵢ Cf i) / (k + 2(M + 1))`.
This differs from `[jaggi2013]` by establishing the coupled block-coordinate curvature rate on
arbitrary products of (possibly incomplete, infinite-dimensional) real normed spaces under
the constructed infinite product probability measure. -/
@[main_result, cite jaggi2013 "Section 4 (Block-coordinate Frank–Wolfe)"
    (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := frankWolfe) (mode := inExpectation)
    (rate := "Expected O((M+1)^2 (sum Cf_i) / (k + 2(M+1))) block-coordinate FW error")]
theorem blockCoordinateFW_expected_objective_le
    (hC : ∀ i, IsCompact (C i)) (hne : ∀ i, (C i).Nonempty)
    {f : (∀ i, E i) → ℝ} {D : (∀ i, E i) → StrongDual ℝ (∀ i, E i)}
    (hf : ConvexOn ℝ (Set.pi Set.univ C) f)
    (hF : ∀ x ∈ Set.pi Set.univ C, HasFDerivAt f (D x) x)
    {Cf : Fin (M + 1) → ℝ} (hCf : ∀ i, 0 ≤ Cf i)
    (hcurv : ∀ i, ∀ x ∈ Set.pi Set.univ C, ∀ s ∈ C i, ∀ γ ∈ Icc (0 : ℝ) 1,
      f (Function.update x i ((1 - γ) • x i + γ • s)) ≤
        f x + γ * (D x) (Pi.single i (s - x i)) + Cf i / 2 * γ ^ 2)
    {x₀ z : ∀ i, E i} (hx₀ : x₀ ∈ Set.pi Set.univ C) (hz : z ∈ Set.pi Set.univ C) (k : ℕ) :
    let m : ℝ := ((M + 1 : ℕ) : ℝ)
    let p : PMF (Fin (M + 1)) := PMF.uniformOfFintype (Fin (M + 1))
    let ν := Measure.infinitePi fun _ : ℕ ↦ p.toMeasure
    let A : ℝ := m * ∑ i : Fin (M + 1), Cf i
    ∫ ω, (f (blockFWPath hC hne D x₀ ω k) - f z) ∂ν ≤
      2 * m * max (f x₀ - f z) A / ((k : ℝ) + 2 * m) := by
  intro m p ν A
  have hm : 0 < m := by dsimp [m]; positivity
  have hconv : ∀ i, Convex ℝ (C i) := fun i x hx y hy a b ha hb hab ↦ by
    have hmem := hf.1 (x := Function.update z i x) (y := Function.update z i y)
      (fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa
        · simpa [Function.update_of_ne hj] using hz j (mem_univ j))
      (fun j _ ↦ by
        by_cases hj : j = i
        · subst hj; simpa
        · simpa [Function.update_of_ne hj] using hz j (mem_univ j))
      ha hb hab
    simpa [Function.update_self] using hmem i (Set.mem_univ i)
  have hmem : ∀ ω n, blockFWPath hC hne D x₀ ω n ∈ Set.pi Set.univ C := fun ω n ↦ by
    induction n with
    | zero => exact hx₀
    | succ n ih =>
      refine blockFWStep_mem hC hne hconv D (ω n) ⟨by positivity, ?_⟩ ih
      exact (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hpointwise : ∀ n : ℕ, ∀ x ∈ Set.pi Set.univ C,
      let γ : ℝ := 2 * m / ((n : ℝ) + 2 * m)
      ∑ i : Fin (M + 1), (p i).toReal * (f (blockFWStep hC hne D i γ x) - f z) ≤
        (1 - 2 / ((n : ℝ) + 2 * m)) * (f x - f z) + A / 2 * (2 / ((n : ℝ) + 2 * m)) ^ 2 := by
    intro n x hx γ
    have hγ : γ ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2 (by linarith [Nat.cast_nonneg (α := ℝ) n])⟩
    have hp_val : ∀ i : Fin (M + 1), (p i).toReal = m⁻¹ := fun i ↦ by
      simp [p, m, PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_add,
        ENNReal.toReal_natCast, ENNReal.toReal_one]
    have hsum_step : ∑ i : Fin (M + 1), m⁻¹ * (f (blockFWStep hC hne D i γ x) - f z) ≤
        (f x - f z) + γ * m⁻¹ * ∑ i : Fin (M + 1),
          (D x) (Pi.single i (frankWolfeAtom (hC i) (hne i)
            ((D x).comp (ContinuousLinearMap.single ℝ E i)) - x i)) +
          m⁻¹ * (∑ i : Fin (M + 1), Cf i) / 2 * γ ^ 2 := by
      have hcomp : ∀ i : Fin (M + 1), f (blockFWStep hC hne D i γ x) - f z ≤
          (f x - f z) + γ * (D x) (Pi.single i (frankWolfeAtom (hC i) (hne i)
            ((D x).comp (ContinuousLinearMap.single ℝ E i)) - x i)) + Cf i / 2 * γ ^ 2 := by
        intro i
        have := hcurv i x hx
          (frankWolfeAtom (hC i) (hne i) ((D x).comp (ContinuousLinearMap.single ℝ E i)))
          (frankWolfeAtom_mem (hC i) (hne i) ((D x).comp (ContinuousLinearMap.single ℝ E i)))
          γ hγ
        dsimp [blockFWStep]; linarith
      calc ∑ i : Fin (M + 1), m⁻¹ * (f (blockFWStep hC hne D i γ x) - f z)
          ≤ ∑ i : Fin (M + 1), m⁻¹ * ((f x - f z) + γ * (D x) (Pi.single i
              (frankWolfeAtom (hC i) (hne i) ((D x).comp (ContinuousLinearMap.single ℝ E i)) -
                x i)) + Cf i / 2 * γ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hcomp i) (inv_nonneg.2 hm.le)
        _ = (f x - f z) + γ * m⁻¹ * ∑ i : Fin (M + 1),
              (D x) (Pi.single i (frankWolfeAtom (hC i) (hne i)
                ((D x).comp (ContinuousLinearMap.single ℝ E i)) - x i)) +
              m⁻¹ * (∑ i : Fin (M + 1), Cf i) / 2 * γ ^ 2 := by
            simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
            have h1 : m⁻¹ * ∑ _ : Fin (M + 1), (f x - f z) = f x - f z := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
                inv_mul_cancel₀ hm.ne', one_mul]
            have h2 : ∑ i : Fin (M + 1), Cf i / 2 * γ ^ 2 = (∑ i, Cf i) / 2 * γ ^ 2 := by
              rw [← Finset.sum_mul, ← Finset.sum_div]
            rw [h1, h2]; ring
    have hsum_gap : ∑ i : Fin (M + 1),
          (D x) (Pi.single i (frankWolfeAtom (hC i) (hne i)
            ((D x).comp (ContinuousLinearMap.single ℝ E i)) - x i)) ≤ -(f x - f z) := by
      have hterm : ∀ i : Fin (M + 1),
          (D x) (Pi.single i (frankWolfeAtom (hC i) (hne i)
            ((D x).comp (ContinuousLinearMap.single ℝ E i)) - x i)) ≤
          (D x) (Pi.single i (z i - x i)) := fun i ↦ by
        have hmin := isMinOn_iff.mp (frankWolfeAtom_isMinOn (hC i) (hne i)
          ((D x).comp (ContinuousLinearMap.single ℝ E i))) (z i) (hz i (Set.mem_univ i))
        change (D x) (Pi.single i _) ≤ (D x) (Pi.single i _) at hmin
        have hsub : ∀ u : E i, (D x) (Pi.single i (u - x i)) =
            (D x) (Pi.single i u) - (D x) (Pi.single i (x i)) := fun u ↦ by
          rw [Pi.single_sub, map_sub]
        rw [hsub, hsub]
        linarith
      have htot : ∑ i : Fin (M + 1), (D x) (Pi.single i (z i - x i)) = (D x) (z - x) := by
        rw [← map_sum]
        congr 1
        ext j
        rw [Finset.sum_apply, Finset.sum_eq_single j]
        · simp
        · intro i _ hij; exact Pi.single_eq_of_ne hij.symm _
        · simp
      have hcv := hf.fderiv_apply_sub_le hx hz (hF _ hx)
      calc ∑ i : Fin (M + 1), _ ≤ ∑ i : Fin (M + 1), (D x) (Pi.single i (z i - x i)) :=
            Finset.sum_le_sum fun i _ ↦ hterm i
        _ = (D x) (z - x) := htot
        _ ≤ -(f x - f z) := by linarith
    simp_rw [hp_val]
    have hcoeff : γ * m⁻¹ = 2 / ((n : ℝ) + 2 * m) := by
      dsimp [γ]; field_simp
    have hcurv_eq : m⁻¹ * (∑ i : Fin (M + 1), Cf i) / 2 * γ ^ 2 =
        A / 2 * (2 / ((n : ℝ) + 2 * m)) ^ 2 := by
      dsimp [A, γ]; field_simp
    calc ∑ i : Fin (M + 1), m⁻¹ * (f (blockFWStep hC hne D i γ x) - f z)
        ≤ (f x - f z) + γ * m⁻¹ * (-(f x - f z)) +
            m⁻¹ * (∑ i : Fin (M + 1), Cf i) / 2 * γ ^ 2 :=
          hsum_step.trans (add_le_add (add_le_add le_rfl
            (mul_le_mul_of_nonneg_left hsum_gap (by positivity))) le_rfl)
      _ = (1 - 2 / ((n : ℝ) + 2 * m)) * (f x - f z) + A / 2 * (2 / ((n : ℝ) + 2 * m)) ^ 2 := by
          rw [hcoeff, hcurv_eq]; ring
  let B : ℝ := max (f x₀ - f z) A
  have hA_nn : 0 ≤ A := mul_nonneg hm.le (Finset.sum_nonneg fun i _ ↦ hCf i)
  have hB : 0 ≤ B := hA_nn.trans (le_max_right _ _)
  induction k with
  | zero =>
    have h0 : ∫ _, (f x₀ - f z) ∂ν = f x₀ - f z := by simp [ν]
    simp only [blockFWPath_zero, h0, Nat.cast_zero, zero_add]
    have heq : 2 * m * B / (2 * m) = B := by field_simp
    rw [heq]
    exact le_max_left _ _
  | succ k ih =>
    have hstep_int : ∫ ω, (f (blockFWPath hC hne D x₀ ω (k + 1)) - f z) ∂ν =
        ∫ ω, (∑ i : Fin (M + 1), (p i).toReal *
          (f (blockFWStep hC hne D i (2 * m / ((k : ℝ) + 2 * m))
            (blockFWPath hC hne D x₀ ω k)) - f z)) ∂ν := by
      have hh := integral_infinitePi_finPrefix_step (fun _ : ℕ ↦ p) k
        (fun u i ↦ f (blockFWStep hC hne D i (2 * m / ((k : ℝ) + 2 * m))
          (blockFWPrefix hC hne D x₀ k u)) - f z)
      simpa only [smul_eq_mul, blockFWPath_succ, blockFWPath_eq_prefix] using hh
    have hint1 : Integrable (fun ω ↦ ∑ i : Fin (M + 1), (p i).toReal *
        (f (blockFWStep hC hne D i (2 * m / ((k : ℝ) + 2 * m))
          (blockFWPath hC hne D x₀ ω k)) - f z)) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ ∑ i : Fin (M + 1), (p i).toReal *
          (f (blockFWStep hC hne D i (2 * m / ((k : ℝ) + 2 * m))
            (blockFWPrefix hC hne D x₀ k u)) - f z))
      simpa only [blockFWPath_eq_prefix] using this
    have hint2 : Integrable (fun ω ↦ f (blockFWPath hC hne D x₀ ω k) - f z) ν := by
      have := integrable_infinitePi_finPrefix (fun _ : ℕ ↦ p) k
        (fun u ↦ f (blockFWPrefix hC hne D x₀ k u) - f z)
      simpa only [blockFWPath_eq_prefix] using this
    rw [hstep_int]
    have hle1 : ∫ ω, (∑ i : Fin (M + 1), (p i).toReal *
          (f (blockFWStep hC hne D i (2 * m / ((k : ℝ) + 2 * m))
            (blockFWPath hC hne D x₀ ω k)) - f z)) ∂ν ≤
        (1 - 2 / ((k : ℝ) + 2 * m)) * ∫ ω, (f (blockFWPath hC hne D x₀ ω k) - f z) ∂ν +
          A / 2 * (2 / ((k : ℝ) + 2 * m)) ^ 2 := by
      calc _ ≤ ∫ ω, ((1 - 2 / ((k : ℝ) + 2 * m)) * (f (blockFWPath hC hne D x₀ ω k) - f z) +
              A / 2 * (2 / ((k : ℝ) + 2 * m)) ^ 2) ∂ν :=
            integral_mono hint1 ((hint2.const_mul _).add (integrable_const _))
              fun ω ↦ hpointwise k _ (hmem ω k)
        _ = _ := by
            rw [integral_add (hint2.const_mul _) (integrable_const _), integral_const_mul,
              integral_const]
            simp [ν]
    set d : ℝ := (k : ℝ) + 2 * m
    have hd_pos : 0 < d := by positivity
    have hm1 : 1 ≤ m := by dsimp [m]; exact_mod_cast Nat.succ_pos M
    have hcoef_nn : 0 ≤ 1 - 2 / d := by
      apply sub_nonneg.2; apply (div_le_one hd_pos).2; dsimp [d]; linarith
    have hAB : A ≤ m * B := by
      have := le_max_right (f x₀ - f z) A
      nlinarith
    have hnext : (1 - 2 / d) * (2 * m * B / d) + A / 2 * (2 / d) ^ 2 ≤
        2 * m * B / (d + 1) := by
      have h1 : A / 2 * (2 / d) ^ 2 ≤ (m * B) / 2 * (2 / d) ^ 2 := by
        nlinarith [sq_nonneg (2 / d)]
      have h2 : (1 - 2 / d) * (2 * m * B / d) + (m * B) / 2 * (2 / d) ^ 2 =
          2 * m * B * (d - 1) / d ^ 2 := by field_simp; ring
      have h3 : 2 * m * B * (d - 1) / d ^ 2 ≤ 2 * m * B / (d + 1) := by
        rw [div_le_div_iff₀ (sq_pos_of_pos hd_pos) (by positivity)]
        have : (d - 1) * (d + 1) ≤ d ^ 2 := by nlinarith
        nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hm.le) hB]
      linarith
    have hd_eq : ((k + 1 : ℕ) : ℝ) + 2 * m = d + 1 := by dsimp [d]; push_cast; ring
    rw [hd_eq]
    exact hle1.trans ((add_le_add (mul_le_mul_of_nonneg_left ih hcoef_nn) le_rfl).trans hnext)

end CoupledBlockCoordinateFW

end OptimizationDynamics
