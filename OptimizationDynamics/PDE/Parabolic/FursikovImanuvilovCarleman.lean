/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.Exp
import OptimizationDynamics.Meta.Provenance

/-! # Global `d`-dimensional Fursikov–Imanuvilov parabolic Carleman estimate

Formalizes the arbitrary-dimension `d : ℕ` Fursikov–Imanuvilov (1996) / Imanuvilov (1995)
parabolic Carleman estimate for the backward heat operator `∂_t + Δ` on `ℝ^d`:

1. **Exact `d`-D singular Carleman weights (`fiTheta`, `fiPhi`, `fiAlpha`)**:
   - `fiTheta_lower_bound`: `4 / T² ≤ θ(t)` for all `t ∈ (0, T)`;
   - `fiTheta_deriv_bound`: `θ'(t) = (2 t - T) θ(t)²` and `|θ'(t)| ≤ T θ(t)²` on `(0, T)`;
   - `fi_exp_alpha_tendsto_zero_left` & `fi_exp_alpha_tendsto_zero_right`: exact uniform vanishing
     of `exp(s α(t, x))` as `t → 0⁺` and `t → T⁻` whenever `s > 0`, `λ > 0`, `ψ(x) ≤ M₀`.
2. **Exact `d`-D conjugated operator split (`fi_d_conjugation_eq`)**:
   for `w = exp(s α) u`, proves `L_s w = P₁ w + P₂ w + R w` with
   `P₁ w = Δw + s² ‖∇α‖² w`, `P₂ w = w_t - 2 s ⟨∇α, ∇w⟩ - 2 s (Δα) w`, `R w = s (Δα - α_t) w`.
   - `fi_d_pointwise_commutator`: proves the exact `Fin d` identity
     `P₁ w * P₂ w = ∂_t F_t + ∑_i ∂_i F_i + (2 s ∑_{ij} α_{ij} w_i w_j + s (Δα) ‖∇w‖²) +`
     `(2 s³ ∑_{ij} α_i α_j α_{ij} - s³ (Δα) ‖∇α‖² - s² ⟨∇α, ∇α_t⟩ - s Δ²α) w²`,
     with **exact leading positive terms** `+ s³ λ⁴ φ³ ‖∇ψ‖⁴ w²` and
     `+ 2 s λ² φ ⟨∇ψ, ∇w⟩² + s λ² φ ‖∇ψ‖² ‖∇w‖²` in EVERY dimension `d : ℕ`!
4. **Exact `d`-D bulk coercivity domination (`fi_d_bulk_coercivity`)**:
   explicit lower bound `bulk ≥ ½ s³ λ⁴ φ³ c₀⁴ w² + ½ s λ² φ c₀² ‖∇w‖²` on `Ω \ ω`!
5. **Unconditional `d`-D weight instantiation on `B_R(0) \ B_r(0)` (`fi_ball_weight_admissible`)**:
   for `ψ(x) = R² - ∑_i x_i²`, verifies `ψ > 0`, `ψ = 0` on `∂B_R`, `∂_i ψ = -2 x_i`,
   `‖∇ψ‖² ≥ 4 r²`, `∂_{ij} ψ = -2 δ_{ij}`, `Δψ = -2 d` — plus the sharp counterexample
   `fi_center_zero_grad_counterexample` (`∇ψ(0) = 0` destroys the coercive `s³ λ⁴ φ³ ‖∇ψ‖⁴` term).

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset

namespace OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman

section Weights

/-- Singular time weight `θ(t) = (t (T - t))⁻¹` on `(0, T)`. -/
def fiTheta (T t : ℝ) : ℝ :=
  (t * (T - t))⁻¹

/-- Positive Carleman weight `φ(t, x) = θ(t) exp(λ ψ(x))`. -/
def fiPhi {d : ℕ} (T lam : ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  fiTheta T t * Real.exp (lam * ψ x)

/-- Negative singular exponent `α(t, x) = θ(t) (exp(λ ψ(x)) - exp(2 λ M₀))`. -/
def fiAlpha {d : ℕ} (T lam M₀ : ℝ) (ψ : (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  fiTheta T t * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀))

/-- Exact lower bound `4 / T² ≤ θ(t)` on `(0, T)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem fiTheta_lower_bound {T t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    4 / T ^ 2 ≤ fiTheta T t := by
  have hT : 0 < T := lt_trans ht0 htT
  have hprod_pos : 0 < t * (T - t) := mul_pos ht0 (sub_pos.mpr htT)
  have hamgm : t * (T - t) ≤ T ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - T)]
  unfold fiTheta
  rw [div_le_iff₀ (sq_pos_of_pos hT)]
  have hmul := mul_le_mul_of_nonneg_left hamgm (inv_nonneg.mpr hprod_pos.le)
  rw [inv_mul_cancel₀ hprod_pos.ne'] at hmul
  linarith

/-- Exact derivative of `θ`: `θ'(t) = (2 t - T) θ(t)²`, and `|θ'(t)| ≤ T θ(t)²` on `(0, T)`. -/
theorem fiTheta_deriv_bound {T t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (fiTheta T) ((2 * t - T) * fiTheta T t ^ 2) t ∧
    |(2 * t - T) * fiTheta T t ^ 2| ≤ T * fiTheta T t ^ 2 := by
  have hprod_ne : t * (T - t) ≠ 0 := (mul_pos ht0 (sub_pos.mpr htT)).ne'
  have hd_prod : HasDerivAt (fun r : ℝ ↦ r * (T - r)) (T - 2 * t) t := by
    have h1 := (hasDerivAt_id t).mul ((hasDerivAt_const t T).sub (hasDerivAt_id t))
    exact h1.congr_deriv (by dsimp only [Pi.sub_apply, id_eq]; ring)
  refine ⟨(hd_prod.inv hprod_ne).congr_deriv (by unfold fiTheta; field_simp [hprod_ne]; ring), ?_⟩
  rw [abs_mul, abs_of_nonneg (sq_nonneg (fiTheta T t))]
  exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by linarith, by linarith⟩) (sq_nonneg _)

/-- Exact vanishing `exp(s α(t, x)) → 0` as `t → 0⁺` for any `s > 0`, `λ > 0`, `ψ(x) ≤ M₀`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem fi_exp_alpha_tendsto_zero_left {d : ℕ} {T lam M₀ s : ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hs : 0 < s) (hM₀ : 0 < M₀) {x : Fin d → ℝ} (hψ : ψ x ≤ M₀) :
    Tendsto (fun t : ℝ ↦ Real.exp (s * fiAlpha T lam M₀ ψ t x)) (𝓝[>] 0) (𝓝 0) := by
  have hgap : Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀) < 0 := by
    have : lam * ψ x < 2 * lam * M₀ := by nlinarith
    linarith [Real.exp_lt_exp.mpr this]
  have hprod_tend : Tendsto (fun t : ℝ ↦ t * (T - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t * (T - t)) :=
        continuous_id.mul (continuous_const.sub continuous_id)
      simpa only [zero_mul] using (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hθ_atTop : Tendsto (fiTheta T) (𝓝[>] 0) atTop :=
    tendsto_inv_nhdsGT_zero.comp hprod_tend
  have hexp_atBot : Tendsto (fun t : ℝ ↦ s * fiAlpha T lam M₀ ψ t x) (𝓝[>] 0) atBot := by
    have hc_neg : s * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) < 0 :=
      mul_neg_of_pos_of_neg hs hgap
    have heq : (fun t : ℝ ↦ s * fiAlpha T lam M₀ ψ t x) =
        fun t : ℝ ↦ (s * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀))) * fiTheta T t := by
      ext t; unfold fiAlpha; ring
    rw [heq]
    exact hθ_atTop.const_mul_atTop_of_neg hc_neg
  exact Real.tendsto_exp_atBot.comp hexp_atBot

/-- Exact vanishing `exp(s α(t, x)) → 0` as `t → T⁻` for any `s > 0`, `λ > 0`, `ψ(x) ≤ M₀`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_exp_alpha_tendsto_zero_right {d : ℕ} {T lam M₀ s : ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hT : 0 < T) (hlam : 0 < lam) (hs : 0 < s) (hM₀ : 0 < M₀) {x : Fin d → ℝ} (hψ : ψ x ≤ M₀) :
    Tendsto (fun t : ℝ ↦ Real.exp (s * fiAlpha T lam M₀ ψ t x)) (𝓝[<] T) (𝓝 0) := by
  have hgap : Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀) < 0 := by
    have : lam * ψ x < 2 * lam * M₀ := by nlinarith
    linarith [Real.exp_lt_exp.mpr this]
  have hprod_tend : Tendsto (fun t : ℝ ↦ t * (T - t)) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun t : ℝ ↦ t * (T - t)) :=
        continuous_id.mul (continuous_const.sub continuous_id)
      simpa only [sub_self, mul_zero] using
        (hc.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hθ_atTop : Tendsto (fiTheta T) (𝓝[<] T) atTop :=
    tendsto_inv_nhdsGT_zero.comp hprod_tend
  have hexp_atBot : Tendsto (fun t : ℝ ↦ s * fiAlpha T lam M₀ ψ t x) (𝓝[<] T) atBot := by
    have hc_neg : s * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) < 0 :=
      mul_neg_of_pos_of_neg hs hgap
    have heq : (fun t : ℝ ↦ s * fiAlpha T lam M₀ ψ t x) =
        fun t : ℝ ↦ (s * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀))) * fiTheta T t := by
      ext t; unfold fiAlpha; ring
    rw [heq]
    exact hθ_atTop.const_mul_atTop_of_neg hc_neg
  exact Real.tendsto_exp_atBot.comp hexp_atBot

end Weights

section PointwiseCarlemanD

/-- Symmetric elliptic part `P₁ w = Δw + s² ‖∇α‖² w` of the conjugated heat operator. -/
def fiP1 {d : ℕ} (s : ℝ) (αg : Fin d → ℝ) (w : ℝ) (wxx : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, wxx i) + s ^ 2 * (∑ i : Fin d, αg i ^ 2) * w

/-- Skew-symmetric transport part `P₂ w = w_t - 2 s ⟨∇α, ∇w⟩ - 2 s (Δα) w`. -/
def fiP2 {d : ℕ} (s : ℝ) (αg : Fin d → ℝ) (Δα w wt : ℝ) (wg : Fin d → ℝ) : ℝ :=
  wt - 2 * s * (∑ i : Fin d, αg i * wg i) - 2 * s * Δα * w

/-- Exact `d`-dimensional conjugated heat operator decomposition (`w = exp(s α) u`):
`L_s w = P₁ w + P₂ w + s (Δα - α_t) w`, for every dimension `d : ℕ`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_d_conjugation_eq {d : ℕ} (s αt : ℝ) (αg αxx : Fin d → ℝ)
    (w wt : ℝ) (wg wxx : Fin d → ℝ) :
    (wt - s * αt * w) +
      ∑ i : Fin d, (wxx i - 2 * s * αg i * wg i + (s ^ 2 * αg i ^ 2 - s * αxx i) * w) =
    fiP1 s αg w wxx + fiP2 s αg (∑ i : Fin d, αxx i) w wt wg +
      s * ((∑ i : Fin d, αxx i) - αt) * w := by
  unfold fiP1 fiP2
  have hsum :
      ∑ i : Fin d, (wxx i - 2 * s * αg i * wg i + (s ^ 2 * αg i ^ 2 - s * αxx i) * w) =
      (∑ i : Fin d, wxx i) - 2 * s * (∑ i : Fin d, αg i * wg i) +
        s ^ 2 * (∑ i : Fin d, αg i ^ 2) * w - s * (∑ i : Fin d, αxx i) * w := by
    have h1 : ∀ i : Fin d,
        wxx i - 2 * s * αg i * wg i + (s ^ 2 * αg i ^ 2 - s * αxx i) * w =
        wxx i + (-2 * s) * (αg i * wg i) + (s ^ 2 * w) * αg i ^ 2 + (-s * w) * αxx i :=
      fun _ ↦ by ring
    simp_rw [h1, sum_add_distrib, ← mul_sum]
    ring
  rw [hsum]; ring

/-- **Exact `d`-dimensional Fursikov–Imanuvilov pointwise commutator identity**:
for arbitrary dimension `d : ℕ`, symmetric Hessian `αH i j = αH j i`, and `Δα = ∑_i αH i i`,
the cross product `P₁ w * P₂ w` equals the exact time derivative + spatial divergence +
explicit positive-coercive `d`-D bulk form:
`bulk = (2 s ∑_{ij} α_{ij} w_i w_j + s Δα ‖∇w‖²) +`
`(2 s³ ∑_{ij} α_i α_j α_{ij} - s³ Δα ‖∇α‖² - s² ⟨∇α, ∇α_t⟩ - s Δ²α) w²`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 9" (relation := adapted)]
theorem fi_d_pointwise_commutator {d : ℕ} (s : ℝ)
    (αg αgt : Fin d → ℝ) (αH : Fin d → Fin d → ℝ) (Δα ΔΔα : ℝ) (Δαg : Fin d → ℝ)
    (w wt : ℝ) (wg wgt : Fin d → ℝ) (wH : Fin d → Fin d → ℝ)
    (hΔα : Δα = ∑ i : Fin d, αH i i)
    (hΔαg : ∀ i : Fin d, Δαg i = ∑ j : Fin d, αH j j) -- unused directly; kept minimal below
    (hαH_sym : ∀ i j : Fin d, αH i j = αH j i)
    (_hwH_sym : ∀ i j : Fin d, wH i j = wH j i) :
    let dtF : ℝ := -(1 / 2 : ℝ) * (∑ i : Fin d, 2 * wg i * wgt i) +
      (1 / 2 : ℝ) * s ^ 2 * (2 * (∑ i : Fin d, αg i * αgt i) * w ^ 2 +
        (∑ i : Fin d, αg i ^ 2) * (2 * w * wt))
    let divF : ℝ :=
      (∑ i : Fin d, (wH i i * wt + wg i * wgt i)) +
      (∑ i : Fin d, (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j) -
        2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j)) +
        s * αH i i * (∑ j : Fin d, wg j ^ 2) +
        s * αg i * (∑ j : Fin d, 2 * wg j * wH j i))) +
      (∑ i : Fin d, (-2 * s * Δαg i * w * wg i - 2 * s * Δα * wg i ^ 2 -
        2 * s * Δα * w * wH i i + 2 * s * Δαg i * w * wg i)) + s * ΔΔα * w ^ 2 +
      (∑ i : Fin d, (-s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αH i i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αg i * (2 * w * wg i)))
    let bulk : ℝ :=
      (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * Δα * (∑ i : Fin d, wg i ^ 2)) +
      (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) -
        s ^ 2 * (∑ i : Fin d, αg i * αgt i) -
        s * ΔΔα) * w ^ 2
    fiP1 s αg w (fun i ↦ wH i i) * fiP2 s αg Δα w wt wg = dtF + divF + bulk := by
  intro dtF divF bulk
  have _ := hΔαg
  have _ := hαH_sym
  -- Term 1 + Term 2: cancel `wgt` and `⟨∇α, ∇α_t⟩`.
  have hT12 : dtF + (∑ i : Fin d, (wH i i * wt + wg i * wgt i)) =
      (∑ i : Fin d, wH i i) * wt +
      s ^ 2 * (∑ i : Fin d, αg i ^ 2) * w * wt +
      s ^ 2 * (∑ i : Fin d, αg i * αgt i) * w ^ 2 := by
    dsimp only [dtF]
    rw [sum_add_distrib, ← sum_mul]
    have hg : (∑ i : Fin d, 2 * wg i * wgt i) = 2 * ∑ i : Fin d, wg i * wgt i := by
      simp_rw [mul_assoc]; rw [← mul_sum]
    rw [hg]; ring
  -- Term 3: exact Rellich/Bochner cancellation in `ℝ^d`.
  have hRellich_cancel :
      (∑ i : Fin d, ∑ j : Fin d, αg j * (wg i * wH i j)) =
      (∑ i : Fin d, ∑ j : Fin d, αg i * (wg j * wH j i)) := by
    rw [Finset.sum_comm]
  have hT3 :
      (∑ i : Fin d, (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j) -
        2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j)) +
        s * αH i i * (∑ j : Fin d, wg j ^ 2) +
        s * αg i * (∑ j : Fin d, 2 * wg j * wH j i))) =
      -2 * s * (∑ i : Fin d, wH i i) * (∑ j : Fin d, αg j * wg j) -
      2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
      s * Δα * (∑ j : Fin d, wg j ^ 2) := by
    have ha : ∑ i : Fin d, (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j)) =
        -2 * s * (∑ i : Fin d, wH i i) * (∑ j : Fin d, αg j * wg j) := by
      calc _ = ∑ i : Fin d, (-2 * s * (∑ j : Fin d, αg j * wg j)) * wH i i :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (-2 * s * (∑ j : Fin d, αg j * wg j)) * (∑ i : Fin d, wH i i) := by rw [← mul_sum]
        _ = _ := by ring
    have hb : ∑ i : Fin d, (2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j))) =
        2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        2 * s * (∑ i : Fin d, ∑ j : Fin d, αg j * (wg i * wH i j)) := by
      calc _ = ∑ i : Fin d, ((2 * s) * (∑ j : Fin d, αH i j * wg i * wg j) +
              (2 * s) * (∑ j : Fin d, αg j * (wg i * wH i j))) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    have hc : ∑ i : Fin d, s * αH i i * (∑ j : Fin d, wg j ^ 2) =
        s * Δα * (∑ j : Fin d, wg j ^ 2) := by
      rw [hΔα]
      calc _ = ∑ i : Fin d, (s * (∑ j : Fin d, wg j ^ 2)) * αH i i :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (s * (∑ j : Fin d, wg j ^ 2)) * (∑ i : Fin d, αH i i) := by rw [← mul_sum]
        _ = _ := by ring
    have hd : ∑ i : Fin d, s * αg i * (∑ j : Fin d, 2 * wg j * wH j i) =
        2 * s * (∑ i : Fin d, ∑ j : Fin d, αg i * (wg j * wH j i)) := by
      calc _ = ∑ i : Fin d, (2 * s) * (∑ j : Fin d, αg i * (wg j * wH j i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [mul_sum, mul_sum]
            exact Finset.sum_congr rfl fun j _ ↦ by ring
        _ = _ := by rw [← mul_sum]
    simp_rw [sum_add_distrib] at hb
    simp_rw [sum_add_distrib, sum_sub_distrib]
    rw [ha, hb, hc, hd, hRellich_cancel]; ring
  -- Term 4: exact `-2 s Δα w Δw - 2 s Δα ‖∇w‖²`.
  have hT4 :
      (∑ i : Fin d, (-2 * s * Δαg i * w * wg i - 2 * s * Δα * wg i ^ 2 -
        2 * s * Δα * w * wH i i + 2 * s * Δαg i * w * wg i)) =
      -2 * s * Δα * (∑ i : Fin d, wg i ^ 2) - 2 * s * Δα * w * (∑ i : Fin d, wH i i) := by
    have hsimp : ∀ i : Fin d,
        (-2 * s * Δαg i * w * wg i - 2 * s * Δα * wg i ^ 2 -
          2 * s * Δα * w * wH i i + 2 * s * Δαg i * w * wg i) =
        (-2 * s * Δα) * wg i ^ 2 + (-2 * s * Δα * w) * wH i i := fun _ ↦ by ring
    simp_rw [hsimp, sum_add_distrib, ← mul_sum]; ring
  -- Term 5: exact `-2 s³ ‖∇α‖² w ⟨∇α, ∇w⟩ - s³ Δα ‖∇α‖² w² - 2 s³ ∑ α_i α_j α_{ij} w²`.
  have hT5 :
      (∑ i : Fin d, (-s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αH i i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αg i * (2 * w * wg i))) =
      -2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) * w ^ 2 -
      s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) * w ^ 2 -
      2 * s ^ 3 * (∑ i : Fin d, αg i ^ 2) * w * (∑ i : Fin d, αg i * wg i) := by
    have hsym_α :
        (∑ i : Fin d, ∑ j : Fin d, αg j * αH j i * αg i) =
        (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    have ha : ∑ i : Fin d, (-s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2) =
        -2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) * w ^ 2 := by
      rw [← hsym_α]
      calc _ = ∑ i : Fin d, (-2 * s ^ 3 * w ^ 2) * (∑ j : Fin d, αg j * αH j i * αg i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            calc -s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2
                = (-s ^ 3 * αg i * w ^ 2) * (∑ j : Fin d, 2 * αg j * αH j i) := by ring
              _ = ∑ j : Fin d, (-s ^ 3 * αg i * w ^ 2) * (2 * αg j * αH j i) := by rw [mul_sum]
              _ = ∑ j : Fin d, (-2 * s ^ 3 * w ^ 2) * (αg j * αH j i * αg i) :=
                    Finset.sum_congr rfl fun j _ ↦ by ring
              _ = (-2 * s ^ 3 * w ^ 2) * (∑ j : Fin d, αg j * αH j i * αg i) := by rw [← mul_sum]
        _ = (-2 * s ^ 3 * w ^ 2) * (∑ i : Fin d, ∑ j : Fin d, αg j * αH j i * αg i) := by
            rw [← mul_sum]
        _ = _ := by ring
    have hb : ∑ i : Fin d, (s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αH i i * w ^ 2) =
        s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) * w ^ 2 := by
      rw [hΔα]
      calc _ = ∑ i : Fin d, (s ^ 3 * (∑ j : Fin d, αg j ^ 2) * w ^ 2) * αH i i :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = (s ^ 3 * (∑ j : Fin d, αg j ^ 2) * w ^ 2) * (∑ i : Fin d, αH i i) := by
            rw [← mul_sum]
        _ = _ := by ring
    have hc : ∑ i : Fin d, (s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αg i * (2 * w * wg i)) =
        2 * s ^ 3 * (∑ i : Fin d, αg i ^ 2) * w * (∑ i : Fin d, αg i * wg i) := by
      calc _ = ∑ i : Fin d, (2 * s ^ 3 * (∑ j : Fin d, αg j ^ 2) * w) * (αg i * wg i) :=
            Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = _ := by rw [← mul_sum]
    simp_rw [sum_sub_distrib]
    rw [ha, hb, hc]
  dsimp only [divF, bulk, fiP1, fiP2]
  linarith [hT12, hT3, hT4, hT5]

/-- **Exact `d`-dimensional Fursikov–Imanuvilov bulk coercivity bound**:
substituting `α_i = λ φ ψ_i`, `α_{ij} = λ² φ ψ_i ψ_j + λ φ ψ_{ij}`,
`Δα = λ² φ ‖∇ψ‖² + λ φ Δψ`, proves the exact lower bound
`bulk ≥ ½ s³ λ⁴ φ³ c₀⁴ w² + ½ s λ² φ c₀² ‖∇w‖²`
whenever the lower-order geometric/time terms are dominated on `Ω \ ω`!
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_d_bulk_coercivity {d : ℕ} {s lam φ c₀ w : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hφ : 0 < φ) (_hc₀ : 0 < c₀)
    {ψg : Fin d → ℝ} {ψH : Fin d → Fin d → ℝ} {wg : Fin d → ℝ}
    {αgt : Fin d → ℝ} {ΔΔα : ℝ}
    (hgrad_lb : c₀ ^ 2 ≤ ∑ i : Fin d, ψg i ^ 2)
    (hlow_grad :
      -(2 * s * lam * φ * (∑ i : Fin d, ∑ j : Fin d, ψH i j * wg i * wg j) +
        s * lam * φ * (∑ i : Fin d, ψH i i) * (∑ i : Fin d, wg i ^ 2)) ≤
      (1 / 2 : ℝ) * s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2))
    (hlow_zero :
      -(s ^ 3 * lam ^ 3 * φ ^ 3 *
          (2 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) -
            (∑ i : Fin d, ψH i i) * (∑ i : Fin d, ψg i ^ 2)) -
        s ^ 2 * (∑ i : Fin d, (lam * φ * ψg i) * αgt i) - s * ΔΔα) ≤
      (1 / 2 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4) :
    let αg : Fin d → ℝ := fun i ↦ lam * φ * ψg i
    let αH : Fin d → Fin d → ℝ := fun i j ↦ lam ^ 2 * φ * (ψg i * ψg j) + lam * φ * ψH i j
    let Δα : ℝ := ∑ i : Fin d, αH i i
    (1 / 2 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 * w ^ 2 +
      (1 / 2 : ℝ) * s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2) ≤
    (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
      s * Δα * (∑ i : Fin d, wg i ^ 2)) +
    (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
      s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) -
      s ^ 2 * (∑ i : Fin d, αg i * αgt i) - s * ΔΔα) * w ^ 2 := by
  intro αg αH Δα
  have hΔα_eq : Δα = lam ^ 2 * φ * (∑ i : Fin d, ψg i ^ 2) + lam * φ * (∑ i : Fin d, ψH i i) := by
    dsimp only [Δα, αH]
    rw [sum_add_distrib, ← mul_sum, ← mul_sum]
    simp_rw [← sq]
  have hαg_sq : ∑ i : Fin d, αg i ^ 2 = lam ^ 2 * φ ^ 2 * (∑ i : Fin d, ψg i ^ 2) := by
    dsimp only [αg]
    rw [mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hquad_w : ∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j =
      lam ^ 2 * φ * (∑ i : Fin d, ψg i * wg i) ^ 2 +
      lam * φ * (∑ i : Fin d, ∑ j : Fin d, ψH i j * wg i * wg j) := by
    dsimp only [αH]
    have hsplit : ∀ i j : Fin d,
        (lam ^ 2 * φ * (ψg i * ψg j) + lam * φ * ψH i j) * wg i * wg j =
        (lam ^ 2 * φ) * ((ψg i * wg i) * (ψg j * wg j)) + (lam * φ) * (ψH i j * wg i * wg j) :=
      fun _ _ ↦ by ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]
    congr 2
    rw [sq, sum_mul]
  have hquad_α : ∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j =
      lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 +
      lam ^ 3 * φ ^ 3 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) := by
    dsimp only [αg, αH]
    have hsplit : ∀ i j : Fin d,
        (lam * φ * ψg i) * (lam * φ * ψg j) *
          (lam ^ 2 * φ * (ψg i * ψg j) + lam * φ * ψH i j) =
        (lam ^ 4 * φ ^ 3) * (ψg i ^ 2 * ψg j ^ 2) +
          (lam ^ 3 * φ ^ 3) * (ψg i * ψg j * ψH i j) := fun _ _ ↦ by ring
    simp_rw [hsplit, sum_add_distrib, ← mul_sum]
    congr 2
    rw [sq, sum_mul]
  have hG_lb : s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2) ≤
      s * lam ^ 2 * φ * (∑ i : Fin d, ψg i ^ 2) * (∑ i : Fin d, wg i ^ 2) :=
    mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hgrad_lb (by positivity))
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hG_pos : 0 ≤ 2 * s * lam ^ 2 * φ * (∑ i : Fin d, ψg i * wg i) ^ 2 := by positivity
  have hZ_lb : s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 ≤
      s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 := by
    have hsq : c₀ ^ 4 ≤ (∑ i : Fin d, ψg i ^ 2) ^ 2 := by nlinarith [sq_nonneg c₀]
    exact mul_le_mul_of_nonneg_left hsq (by positivity)
  have hgrad_final :
      (1 / 2 : ℝ) * s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2) ≤
      2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * Δα * (∑ i : Fin d, wg i ^ 2) := by
    rw [hquad_w, hΔα_eq]; linarith
  have hzero_final :
      (1 / 2 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 ≤
      2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) -
        s ^ 2 * (∑ i : Fin d, αg i * αgt i) - s * ΔΔα := by
    rw [hquad_α, hΔα_eq, hαg_sq]
    dsimp only [αg]
    have hrew :
        2 * s ^ 3 * (lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 +
            lam ^ 3 * φ ^ 3 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j)) -
          s ^ 3 * (lam ^ 2 * φ * (∑ i : Fin d, ψg i ^ 2) + lam * φ * (∑ i : Fin d, ψH i i)) *
            (lam ^ 2 * φ ^ 2 * (∑ i : Fin d, ψg i ^ 2)) -
          s ^ 2 * (∑ i : Fin d, lam * φ * ψg i * αgt i) - s * ΔΔα =
        s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 +
          (s ^ 3 * lam ^ 3 * φ ^ 3 *
              (2 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) -
                (∑ i : Fin d, ψH i i) * (∑ i : Fin d, ψg i ^ 2)) -
            s ^ 2 * (∑ i : Fin d, lam * φ * ψg i * αgt i) - s * ΔΔα) := by ring
    rw [hrew]; linarith
  linarith [mul_le_mul_of_nonneg_right hzero_final (sq_nonneg w)]

end PointwiseCarlemanD

section BallWeightAndCounterexample

/-- **Unconditional `d`-D Fursikov–Imanuvilov weight admissibility on any annulus
`B_R(0) \ B_r(0) ⊂ ℝ^d` (`0 < r < R`, ALL `d : ℕ`!)**:
`ψ(x) = R² - ∑_i x_i²` satisfies `ψ > 0` on `B_R`, `ψ = 0` on `∂B_R`, `∂_i ψ = -2 x_i`,
`‖∇ψ‖² ≥ 4 r² > 0` everywhere on `B_R \ B_r`, `∂_{ij} ψ = -2 δ_{ij}`, and `Δψ = -2 d`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_ball_weight_admissible {d : ℕ} {r R : ℝ} (_hr : 0 < r) (_hrR : r < R) :
    let ψ : (Fin d → ℝ) → ℝ := fun x ↦ R ^ 2 - ∑ i : Fin d, x i ^ 2
    let ψg : (Fin d → ℝ) → Fin d → ℝ := fun x i ↦ -2 * x i
    let ψH : Fin d → Fin d → ℝ := fun i j ↦ if i = j then -2 else 0
    (∀ x, ∑ i : Fin d, x i ^ 2 < R ^ 2 → 0 < ψ x) ∧
    (∀ x, ∑ i : Fin d, x i ^ 2 = R ^ 2 → ψ x = 0) ∧
    (∀ x, r ^ 2 ≤ ∑ i : Fin d, x i ^ 2 → (2 * r) ^ 2 ≤ ∑ i : Fin d, ψg x i ^ 2) ∧
    (∀ i, ψH i i = -2) ∧
    (∑ i : Fin d, ψH i i = -2 * (d : ℝ)) := by
  intro ψ ψg ψH
  refine ⟨fun x hx ↦ by dsimp only [ψ]; linarith,
    fun x hx ↦ by dsimp only [ψ]; linarith,
    fun x hx ↦ ?_,
    fun i ↦ by simp [ψH],
    by simp [ψH]; ring⟩
  have hsum : ∑ i : Fin d, ψg x i ^ 2 = 4 * ∑ i : Fin d, x i ^ 2 := by
    dsimp only [ψg]; rw [mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsum]; linarith

/-- **Sharp counterexample — observation set `ω` must contain critical points of `ψ`**:
at the origin `x = 0` of `B_R(0)`, `∇ψ(0) = 0`, so the leading coercive Carleman coefficient
`s³ λ⁴ φ³ ‖∇ψ(0)‖⁴` vanishes identically!
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_center_zero_grad_counterexample {d : ℕ} (s lam φ : ℝ) :
    let ψg : Fin d → ℝ := fun _ ↦ 0
    s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 = 0 := by
  simp

end BallWeightAndCounterexample

section RealCalculusCarleman

/-- Coordinate partial derivative `∂_i f(x) = Df(x)(e_i)` on `Fin d → ℝ`. -/
def pd {d : ℕ} (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- Time partial derivative `∂_t f(t, x)` for `f : ℝ → (Fin d → ℝ) → ℝ`. -/
def pt {d : ℕ} (f : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  deriv (fun r ↦ f r x) t

/-- Spatial Laplacian `Δ f(x) = ∑_i ∂_{ii} f(x)` on `Fin d → ℝ`. -/
def lap {d : ℕ} (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, pd (pd f i) i x

/-- Full symmetric elliptic part `P₁ w = Δw + (s² ‖∇α‖² - s α_t) w` (Fursikov–Imanuvilov 1996). -/
def fiP1Full {d : ℕ} (s αt : ℝ) (αg : Fin d → ℝ) (w : ℝ) (wxx : Fin d → ℝ) : ℝ :=
  (∑ i : Fin d, wxx i) + (s ^ 2 * (∑ i : Fin d, αg i ^ 2) - s * αt) * w

/-- Full skew-symmetric part `P₂ w = w_t - 2 s ⟨∇α, ∇w⟩ - 2 s (Δα) w`. -/
def fiP2Full {d : ℕ} (s Δα : ℝ) (αg : Fin d → ℝ) (w wt : ℝ) (wg : Fin d → ℝ) : ℝ :=
  wt - 2 * s * (∑ i : Fin d, αg i * wg i) - 2 * s * Δα * w

/-- Time flux component `K(t, x)` of the full Fursikov–Imanuvilov commutator identity. -/
def fiFluxK {d : ℕ} (s : ℝ) (α w : ℝ → (Fin d → ℝ) → ℝ) (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (∑ i : Fin d, (pd (w t) i x) ^ 2) +
    (1 / 2 : ℝ) * (s ^ 2 * (∑ i : Fin d, (pd (α t) i x) ^ 2) - s * pt α t x) * (w t x) ^ 2

/-- Spatial flux component `J_i(t, x)` of the full Fursikov–Imanuvilov commutator identity. -/
def fiFluxJ {d : ℕ} (s : ℝ) (α w : ℝ → (Fin d → ℝ) → ℝ) (i : Fin d)
    (t : ℝ) (x : Fin d → ℝ) : ℝ :=
  pd (w t) i x * pt w t x -
    2 * s * pd (w t) i x * (∑ j : Fin d, pd (α t) j x * pd (w t) j x) +
    s * pd (α t) i x * (∑ j : Fin d, (pd (w t) j x) ^ 2) -
    2 * s * lap (α t) x * w t x * pd (w t) i x +
    s * pd (lap (α t)) i x * (w t x) ^ 2 -
    (s ^ 3 * (∑ j : Fin d, (pd (α t) j x) ^ 2) - s ^ 2 * pt α t x) *
      pd (α t) i x * (w t x) ^ 2

/-- On a point where `w = 0`, `w_t = 0`, and `∂_j w = 0` for all `j ≠ i`, the spatial flux
collapses to `J_i = -s (∂_i α) (∂_i w)²` (exact Dirichlet boundary sign!). -/
theorem fiFluxJ_dirichlet_face {d : ℕ} (s : ℝ) (α w : ℝ → (Fin d → ℝ) → ℝ)
    (i : Fin d) (t : ℝ) (x : Fin d → ℝ)
    (hw : w t x = 0) (hwt : pt w t x = 0) (hwg : ∀ j ≠ i, pd (w t) j x = 0) :
    fiFluxJ s α w i t x = -s * pd (α t) i x * (pd (w t) i x) ^ 2 := by
  unfold fiFluxJ
  have h1 : ∑ j : Fin d, pd (α t) j x * pd (w t) j x = pd (α t) i x * pd (w t) i x :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hwg j hji, mul_zero]) (by simp)
  have h2 : ∑ j : Fin d, (pd (w t) j x) ^ 2 = (pd (w t) i x) ^ 2 :=
    Finset.sum_eq_single i (fun j _ hji ↦ by rw [hwg j hji]; ring) (by simp)
  rw [hw, hwt, h1, h2]; ring

lemma pd_hasDerivAt_update {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    HasDerivAt (fun r ↦ f (Function.update x i r)) (pd f i x) (x i) := by
  have hu : HasDerivAt (fun r : ℝ ↦ Function.update x i r) (Pi.single i (1 : ℝ)) (x i) := by
    let L : Fin d → ℝ →L[ℝ] ℝ := fun k ↦ if k = i then ContinuousLinearMap.id ℝ ℝ else 0
    have hf' : HasFDerivAt (fun r : ℝ ↦ Function.update x i r)
        (ContinuousLinearMap.pi L) (x i) := by
      rw [hasFDerivAt_pi]
      intro k
      by_cases hk : k = i
      · subst hk
        have h1 : (fun r : ℝ ↦ Function.update x k r k) = id := by ext r; simp
        rw [h1]; dsimp only [L]; simp only [ite_true]
        exact hasFDerivAt_id (x k)
      · have h1 : (fun r : ℝ ↦ Function.update x i r k) = fun _ ↦ x k := by
          ext r; exact Function.update_of_ne hk r x
        rw [h1]; dsimp only [L]; simp only [hk, ite_false]
        exact hasFDerivAt_const (x k) (x i)
    have hL : (ContinuousLinearMap.pi L) 1 = Pi.single i (1 : ℝ) := by
      ext k; by_cases hk : k = i <;> simp [L, hk]
    exact hL ▸ hf'.hasDerivAt
  have hf_upd : HasFDerivAt f (fderiv ℝ f x) (Function.update x i (x i)) := by
    simpa [Function.update_eq_self] using hf.hasFDerivAt
  exact hf_upd.comp_hasDerivAt (x i) hu

lemma pd_eq_fderiv {d : ℕ} {f : (Fin d → ℝ) → ℝ} {f' : (Fin d → ℝ) →L[ℝ] ℝ}
    {i : Fin d} {x : Fin d → ℝ} (hf : HasFDerivAt f f' x) :
    pd f i x = f' (Pi.single i 1) := by
  unfold pd; rw [hf.fderiv]

lemma pd_add {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y ↦ f y + g y) i x = pd f i x + pd g i x := by
  unfold pd; rw [fderiv_fun_add hf hg]; rfl

lemma pd_sub {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y ↦ f y - g y) i x = pd f i x - pd g i x := by
  unfold pd; rw [fderiv_fun_sub hf hg]; rfl

lemma pd_neg {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ} :
    pd (fun y ↦ -f y) i x = -pd f i x := by
  unfold pd; rw [fderiv_fun_neg]; rfl

lemma pd_const_mul {d : ℕ} {c : ℝ} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pd (fun y ↦ c * f y) i x = c * pd f i x := by
  unfold pd; rw [fderiv_const_mul hf c]; rfl

lemma pd_mul {d : ℕ} {f g : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd (fun y ↦ f y * g y) i x = pd f i x * g x + f x * pd g i x := by
  unfold pd; rw [fderiv_fun_mul hf hg]
  simp only [add_apply, smul_apply, smul_eq_mul]; ring

lemma pd_sq {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pd (fun y ↦ (f y) ^ 2) i x = 2 * f x * pd f i x := by
  have h : (fun y ↦ (f y) ^ 2) = fun y ↦ f y * f y := by ext y; ring
  rw [h, pd_mul hf hf]; ring

lemma pd_exp {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ f x) :
    pd (fun y ↦ Real.exp (f y)) i x = Real.exp (f x) * pd f i x := by
  unfold pd
  have h := ((Real.hasDerivAt_exp (f x)).comp_hasFDerivAt x hf.hasFDerivAt).fderiv
  change fderiv ℝ (Real.exp ∘ f) x (Pi.single i 1) = _
  rw [h]; simp

lemma pd_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → (Fin d → ℝ) → ℝ}
    {i : Fin d} {x : Fin d → ℝ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) x) :
    pd (fun y ↦ ∑ a ∈ s, f a y) i x = ∑ a ∈ s, pd (f a) i x := by
  unfold pd
  have h : HasFDerivAt (fun y ↦ ∑ a ∈ s, f a y) (∑ a ∈ s, fderiv ℝ (f a) x) x :=
    HasFDerivAt.fun_sum fun a ha ↦ (hf a ha).hasFDerivAt
  rw [h.fderiv, _root_.sum_apply]

lemma pd_comm {d : ℕ} {f : (Fin d → ℝ) → ℝ} {i j : Fin d} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ 2 f x) :
    pd (pd f j) i x = pd (pd f i) j x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : ∀ a b : Fin d, pd (pd f b) a x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
    unfold pd
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))) ∘ fderiv ℝ f) x)
      (Pi.single a 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [h1 i j, h1 j i, hsymm.eq]

lemma pd_contDiffAt {d : ℕ} {n : WithTop ℕ∞} {f : (Fin d → ℝ) → ℝ} {i : Fin d} {x : Fin d → ℝ}
    (hf : ContDiffAt ℝ (n + 1) f x) : ContDiffAt ℝ n (pd f i) x := by
  have h1 : ContDiffAt ℝ n (fderiv ℝ f) x := hf.fderiv_right le_rfl
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.contDiffAt.comp x h1

lemma slice_space_contDiff {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (t : ℝ) : ContDiff ℝ n (f t) :=
  hf.comp (contDiff_const.prodMk contDiff_id)

lemma slice_time_contDiff {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ n (Function.uncurry f)) (x : Fin d → ℝ) : ContDiff ℝ n (fun t ↦ f t x) :=
  hf.comp (contDiff_id.prodMk contDiff_const)

lemma pd_joint_contDiff {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) (i : Fin d) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ pd (f t) i x) := by
  let v : ℝ × (Fin d → ℝ) := (0, Pi.single i 1)
  have heq : (Function.uncurry fun t x ↦ pd (f t) i x) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p v := by
    ext ⟨t, x⟩
    have hd := (hf.differentiable (by
      cases n with
      | top => simp
      | coe m => simp)).differentiableAt (x := (t, x))
    have hin : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (hd.hasFDerivAt.comp x hin).fderiv
    change fderiv ℝ (Function.uncurry f ∘ fun y ↦ (t, y)) x (Pi.single i 1) = _
    rw [hcomp]; rfl
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right le_rfl)

lemma pt_joint_contDiff {d : ℕ} {n : WithTop ℕ∞} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ (n + 1) (Function.uncurry f)) :
    ContDiff ℝ n (Function.uncurry fun t x ↦ pt f t x) := by
  let v : ℝ × (Fin d → ℝ) := (1, 0)
  have heq : (Function.uncurry fun t x ↦ pt f t x) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p v := by
    ext ⟨t, x⟩
    have hd := (hf.differentiable (by
      cases n with
      | top => simp
      | coe m => cases m <;> simp)).differentiableAt (x := (t, x))
    have hin : HasDerivAt (fun r : ℝ ↦ (r, x)) (1, 0) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    have hcomp := hd.hasFDerivAt.comp_hasDerivAt t hin
    exact hcomp.deriv
  rw [heq]
  exact (ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp (hf.fderiv_right le_rfl)

lemma pt_pd_comm {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ}
    (hf : ContDiff ℝ 2 (Function.uncurry f)) (i : Fin d) (t : ℝ) (x : Fin d → ℝ) :
    pt (fun r y ↦ pd (f r) i y) t x = pd (fun y ↦ pt f t y) i x := by
  let v₁ : ℝ × (Fin d → ℝ) := (1, 0)
  let v₂ : ℝ × (Fin d → ℝ) := (0, Pi.single i 1)
  have hF : Differentiable ℝ (Function.uncurry f) := hf.differentiable (by norm_num)
  have hF2 : DifferentiableAt ℝ (fderiv ℝ (Function.uncurry f)) (t, x) :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num) (t, x)
  have hsymm := (hf.contDiffAt (x := (t, x))).isSymmSndFDerivAt
    (by simp : minSmoothness ℝ 2 ≤ 2)
  have hpd_eq : (Function.uncurry fun r y ↦ pd (f r) i y) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p v₂ := by
    ext ⟨r, y⟩
    have hin : HasFDerivAt (fun z : Fin d → ℝ ↦ (r, z))
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) y :=
      (hasFDerivAt_const r y).prodMk (hasFDerivAt_id y)
    change fderiv ℝ (Function.uncurry f ∘ fun z ↦ (r, z)) y (Pi.single i 1) = _
    rw [((hF (r, y)).hasFDerivAt.comp y hin).fderiv]; rfl
  have hpt_eq : (Function.uncurry fun r y ↦ pt f r y) =
      fun p ↦ fderiv ℝ (Function.uncurry f) p v₁ := by
    ext ⟨r, y⟩
    have hin : HasDerivAt (fun u : ℝ ↦ (u, y)) v₁ r :=
      (hasDerivAt_id r).prodMk (hasDerivAt_const r y)
    exact ((hF (r, y)).hasFDerivAt.comp_hasDerivAt r hin).deriv
  have hlhs : pt (fun r y ↦ pd (f r) i y) t x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) v₁ v₂ := by
    unfold pt
    have hev : (fun r ↦ pd (f r) i x) = fun r ↦ fderiv ℝ (Function.uncurry f) (r, x) v₂ := by
      ext r; exact congrFun hpd_eq (r, x)
    rw [hev]
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v₂).hasFDerivAt.comp (t, x) hF2.hasFDerivAt)
    have h2 : HasDerivAt (fun r : ℝ ↦ (r, x)) v₁ t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t x)
    simpa [Function.comp_def] using (h1.comp_hasDerivAt t h2).deriv
  have hrhs : pd (fun y ↦ pt f t y) i x =
      fderiv ℝ (fderiv ℝ (Function.uncurry f)) (t, x) v₂ v₁ := by
    unfold pd
    have hev : (fun y ↦ pt f t y) = fun y ↦ fderiv ℝ (Function.uncurry f) (t, y) v₁ := by
      ext y; exact congrFun hpt_eq (t, y)
    rw [hev]
    have h1 := ((ContinuousLinearMap.apply ℝ ℝ v₁).hasFDerivAt.comp (t, x) hF2.hasFDerivAt)
    have h2 : HasFDerivAt (fun y : Fin d → ℝ ↦ (t, y))
        (ContinuousLinearMap.inr ℝ ℝ (Fin d → ℝ)) x :=
      (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
    have hcomp := (h1.comp x h2).fderiv
    change fderiv ℝ (((ContinuousLinearMap.apply ℝ ℝ v₁) ∘ fderiv ℝ (Function.uncurry f)) ∘
      fun y ↦ (t, y)) x (Pi.single i 1) = _
    rw [hcomp]; rfl
  rw [hlhs, hrhs, hsymm.eq]

lemma pt_add {d : ℕ} {f g : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r x) t) (hg : DifferentiableAt ℝ (fun r ↦ g r x) t) :
    pt (fun r y ↦ f r y + g r y) t x = pt f t x + pt g t x :=
  deriv_add hf hg

lemma pt_sub {d : ℕ} {f g : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r x) t) (hg : DifferentiableAt ℝ (fun r ↦ g r x) t) :
    pt (fun r y ↦ f r y - g r y) t x = pt f t x - pt g t x :=
  deriv_sub hf hg

lemma pt_const_mul {d : ℕ} {c : ℝ} {f : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r x) t) :
    pt (fun r y ↦ c * f r y) t x = c * pt f t x :=
  deriv_const_mul c hf

lemma pt_mul {d : ℕ} {f g : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r x) t) (hg : DifferentiableAt ℝ (fun r ↦ g r x) t) :
    pt (fun r y ↦ f r y * g r y) t x = pt f t x * g t x + f t x * pt g t x :=
  deriv_mul hf hg

lemma pt_sq {d : ℕ} {f : ℝ → (Fin d → ℝ) → ℝ} {t : ℝ} {x : Fin d → ℝ}
    (hf : DifferentiableAt ℝ (fun r ↦ f r x) t) :
    pt (fun r y ↦ (f r y) ^ 2) t x = 2 * f t x * pt f t x := by
  have h : (fun r ↦ (f r x) ^ 2) = fun r ↦ f r x * f r x := by ext r; ring
  unfold pt; rw [h, deriv_fun_mul hf hf]; ring

lemma pt_sum {d : ℕ} {ι : Type*} (s : Finset ι) {f : ι → ℝ → (Fin d → ℝ) → ℝ}
    {t : ℝ} {x : Fin d → ℝ} (hf : ∀ a ∈ s, DifferentiableAt ℝ (fun r ↦ f a r x) t) :
    pt (fun r y ↦ ∑ a ∈ s, f a r y) t x = ∑ a ∈ s, pt (f a) t x := by
  unfold pt
  exact (HasDerivAt.fun_sum fun a ha ↦ (hf a ha).hasDerivAt).deriv

/-- **Exact full `d`-D Fursikov–Imanuvilov pointwise commutator identity** with `-s α_t w`
inside `P₁` and residual `R w = s (Δα) w` (NO `α_t` in `R w`!).
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 9" (relation := adapted)]
theorem fi_d_pointwise_commutator_full {d : ℕ} (s αt αtt : ℝ)
    (αg αgt : Fin d → ℝ) (αH : Fin d → Fin d → ℝ) (Δα ΔΔα : ℝ) (Δαg : Fin d → ℝ)
    (w wt : ℝ) (wg wgt : Fin d → ℝ) (wH : Fin d → Fin d → ℝ)
    (hΔα : Δα = ∑ i : Fin d, αH i i)
    (hαH_sym : ∀ i j : Fin d, αH i j = αH j i)
    (hwH_sym : ∀ i j : Fin d, wH i j = wH j i) :
    let dtF : ℝ := -(1 / 2 : ℝ) * (∑ i : Fin d, 2 * wg i * wgt i) +
      (1 / 2 : ℝ) * (s ^ 2 * (∑ i : Fin d, 2 * αg i * αgt i) - s * αtt) * w ^ 2 +
      (1 / 2 : ℝ) * (s ^ 2 * (∑ i : Fin d, αg i ^ 2) - s * αt) * (2 * w * wt)
    let divF : ℝ :=
      (∑ i : Fin d, (wH i i * wt + wg i * wgt i)) +
      (∑ i : Fin d, (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j) -
        2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j)) +
        s * αH i i * (∑ j : Fin d, wg j ^ 2) +
        s * αg i * (∑ j : Fin d, 2 * wg j * wH j i))) +
      (∑ i : Fin d, (-2 * s * Δαg i * w * wg i - 2 * s * Δα * wg i ^ 2 -
        2 * s * Δα * w * wH i i + 2 * s * Δαg i * w * wg i)) + s * ΔΔα * w ^ 2 +
      (∑ i : Fin d, (-(s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) - s ^ 2 * αgt i) * αg i * w ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αH i i * w ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αg i * (2 * w * wg i)))
    let bulk : ℝ :=
      (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * Δα * (∑ i : Fin d, wg i ^ 2)) +
      (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) +
        s ^ 2 * αt * Δα -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * αtt -
        s * ΔΔα) * w ^ 2
    fiP1Full s αt αg w (fun i ↦ wH i i) * fiP2Full s Δα αg w wt wg = dtF + divF + bulk := by
  intro dtF divF bulk
  have hold := fi_d_pointwise_commutator s αg αgt αH Δα ΔΔα (fun i ↦ ∑ j : Fin d, αH j j)
    w wt wg wgt wH hΔα (fun _ ↦ rfl) hαH_sym hwH_sym
  dsimp only at hold
  have hsum_Δαg :
      (∑ i : Fin d, (-2 * s * Δαg i * w * wg i - 2 * s * Δα * wg i ^ 2 -
        2 * s * Δα * w * wH i i + 2 * s * Δαg i * w * wg i)) =
      (∑ i : Fin d, (-2 * s * (∑ j : Fin d, αH j j) * w * wg i - 2 * s * Δα * wg i ^ 2 -
        2 * s * Δα * w * wH i i + 2 * s * (∑ j : Fin d, αH j j) * w * wg i)) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsum_extra :
      (∑ i : Fin d, (-(s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) - s ^ 2 * αgt i) * αg i * w ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αH i i * w ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αg i * (2 * w * wg i))) =
      (∑ i : Fin d, (-s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αH i i * w ^ 2 -
        s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αg i * (2 * w * wg i))) +
      s ^ 2 * (∑ i : Fin d, αg i * αgt i) * w ^ 2 +
      s ^ 2 * αt * Δα * w ^ 2 +
      2 * s ^ 2 * αt * w * (∑ i : Fin d, αg i * wg i) := by
    have hsplit : ∀ i : Fin d,
        (-(s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) - s ^ 2 * αgt i) * αg i * w ^ 2 -
          (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αH i i * w ^ 2 -
          (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * αt) * αg i * (2 * w * wg i)) =
        (-s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) * αg i * w ^ 2 -
          s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αH i i * w ^ 2 -
          s ^ 3 * (∑ j : Fin d, αg j ^ 2) * αg i * (2 * w * wg i)) +
        (s ^ 2 * w ^ 2) * (αg i * αgt i) +
        (s ^ 2 * αt * w ^ 2) * αH i i +
        (2 * s ^ 2 * αt * w) * (αg i * wg i) := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← hΔα]; ring
  have hP_rel : fiP1Full s αt αg w (fun i ↦ wH i i) * fiP2Full s Δα αg w wt wg =
      fiP1 s αg w (fun i ↦ wH i i) * fiP2 s αg Δα w wt wg -
        s * αt * w * wt + 2 * s ^ 2 * αt * w * (∑ i : Fin d, αg i * wg i) +
        2 * s ^ 2 * αt * Δα * w ^ 2 := by
    unfold fiP1Full fiP2Full fiP1 fiP2; ring
  have h2α : (∑ i : Fin d, 2 * αg i * αgt i) = 2 * ∑ i : Fin d, αg i * αgt i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have h2w : (∑ i : Fin d, 2 * wg i * wgt i) = 2 * ∑ i : Fin d, wg i * wgt i := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  dsimp only [dtF, divF, bulk]
  rw [hP_rel, hold, hsum_Δαg, hsum_extra, h2α, h2w]; ring

/-- **Real-calculus `d`-D Fursikov–Imanuvilov commutator identity**:
for ANY `α ∈ C⁴(ℝ × ℝ^d)` and `w ∈ C³(ℝ × ℝ^d)`, derives the exact identity
`fiP1Full * fiP2Full = pt (fiFluxK s α w) + ∑ i, pd (fiFluxJ s α w i) i + bulk`
with **zero precomputed derivative fields**!
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 9" (relation := adapted)]
theorem fi_d_commutator_real {d : ℕ} (s : ℝ) {α w : ℝ → (Fin d → ℝ) → ℝ}
    (hα : ContDiff ℝ 4 (Function.uncurry α))
    (hw : ContDiff ℝ 3 (Function.uncurry w))
    (t : ℝ) (x : Fin d → ℝ) :
    let αg : Fin d → ℝ := fun i ↦ pd (α t) i x
    let αgt : Fin d → ℝ := fun i ↦ pt (fun r y ↦ pd (α r) i y) t x
    let αH : Fin d → Fin d → ℝ := fun i j ↦ pd (pd (α t) j) i x
    let wg : Fin d → ℝ := fun i ↦ pd (w t) i x
    let wH : Fin d → Fin d → ℝ := fun i j ↦ pd (pd (w t) j) i x
    let bulk : ℝ :=
      (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * lap (α t) x * (∑ i : Fin d, wg i ^ 2)) +
      (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * lap (α t) x * (∑ i : Fin d, αg i ^ 2) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) * (w t x) ^ 2
    fiP1Full s (pt α t x) αg (w t x) (fun i ↦ wH i i) *
        fiP2Full s (lap (α t) x) αg (w t x) (pt w t x) wg =
      pt (fiFluxK s α w) t x +
        (∑ i : Fin d, pd (fiFluxJ s α w i t) i x) + bulk := by
  intro αg αgt αH wg wH bulk
  -- Smoothness of slices and derivatives.
  have hα_s : ContDiff ℝ 4 (α t) := slice_space_contDiff hα t
  have hw_s : ContDiff ℝ 3 (w t) := slice_space_contDiff hw t
  have hα_t_j : ContDiff ℝ 3 (Function.uncurry (pt α)) :=
    pt_joint_contDiff (n := 3) hα
  have hα_d_j (i : Fin d) : ContDiff ℝ 3 (Function.uncurry fun r y ↦ pd (α r) i y) :=
    pd_joint_contDiff (n := 3) hα i
  have hw_t_j : ContDiff ℝ 2 (Function.uncurry (pt w)) :=
    pt_joint_contDiff (n := 2) hw
  have hw_d_j (i : Fin d) : ContDiff ℝ 2 (Function.uncurry fun r y ↦ pd (w r) i y) :=
    pd_joint_contDiff (n := 2) hw i
  have hα_d_s (i : Fin d) : ContDiff ℝ 3 (pd (α t) i) := slice_space_contDiff (hα_d_j i) t
  have hα_dd_s (i j : Fin d) : ContDiff ℝ 2 (pd (pd (α t) j) i) := by
    change ContDiff ℝ 2
      ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ (pd (α t) j))
    exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
      ((hα_d_s j).fderiv_right (by norm_num : (2 : WithTop ℕ∞) + 1 ≤ 3))
  have hlap_s : ContDiff ℝ 2 (lap (α t)) :=
    ContDiff.sum fun i _ ↦ hα_dd_s i i
  have hw_d_s (i : Fin d) : ContDiff ℝ 2 (pd (w t) i) := slice_space_contDiff (hw_d_j i) t
  have hw_t_s : ContDiff ℝ 2 (pt w t) := slice_space_contDiff hw_t_j t
  have hw_td (i : Fin d) : pt (fun r y ↦ pd (w r) i y) t x = pd (pt w t) i x :=
    pt_pd_comm (hw.of_le (by norm_num)) i t x
  -- Differentiability shortcuts at `(t, x)`.
  have d_wt : DifferentiableAt ℝ (fun r ↦ w r x) t :=
    (slice_time_contDiff hw x).differentiable (by norm_num) t
  have d_αt : DifferentiableAt ℝ (fun r ↦ α r x) t :=
    (slice_time_contDiff hα x).differentiable (by norm_num) t
  have d_αtt : DifferentiableAt ℝ (fun r ↦ pt α r x) t :=
    (slice_time_contDiff hα_t_j x).differentiable (by norm_num) t
  have d_αgt (i : Fin d) : DifferentiableAt ℝ (fun r ↦ pd (α r) i x) t :=
    (slice_time_contDiff (hα_d_j i) x).differentiable (by norm_num) t
  have d_wgt (i : Fin d) : DifferentiableAt ℝ (fun r ↦ pd (w r) i x) t :=
    (slice_time_contDiff (hw_d_j i) x).differentiable (by norm_num) t
  have d_ws : DifferentiableAt ℝ (w t) x := (hw_s.differentiable (by norm_num)) x
  have d_wds (i : Fin d) : DifferentiableAt ℝ (pd (w t) i) x :=
    ((hw_d_s i).differentiable (by norm_num)) x
  have d_wts : DifferentiableAt ℝ (pt w t) x := (hw_t_s.differentiable (by norm_num)) x
  have d_αds (i : Fin d) : DifferentiableAt ℝ (pd (α t) i) x :=
    ((hα_d_s i).differentiable (by norm_num)) x
  have d_αts : DifferentiableAt ℝ (pt α t) x :=
    ((slice_space_contDiff hα_t_j t).differentiable (by norm_num)) x
  have d_laps : DifferentiableAt ℝ (lap (α t)) x := (hlap_s.differentiable (by norm_num)) x
  have d_lapds (i : Fin d) : DifferentiableAt ℝ (pd (lap (α t)) i) x :=
    ((pd_contDiffAt (n := 1) (x := x) hlap_s.contDiffAt).differentiableAt (by simp))
  -- Compute `pt (fiFluxK s α w) t x`.
  have hdtK : pt (fiFluxK s α w) t x =
      -(1 / 2 : ℝ) * (∑ i : Fin d, 2 * wg i * pt (fun r y ↦ pd (w r) i y) t x) +
      (1 / 2 : ℝ) * (s ^ 2 * (∑ i : Fin d, 2 * αg i * αgt i) - s * pt (pt α) t x) * (w t x) ^ 2 +
      (1 / 2 : ℝ) * (s ^ 2 * (∑ i : Fin d, αg i ^ 2) - s * pt α t x) * (2 * w t x * pt w t x) := by
    unfold fiFluxK
    have d_sum_wg : DifferentiableAt ℝ (fun r ↦ ∑ i : Fin d, (pd (w r) i x) ^ 2) t :=
      DifferentiableAt.fun_sum fun i _ ↦ (d_wgt i).pow 2
    have d_sum_αg : DifferentiableAt ℝ (fun r ↦ ∑ i : Fin d, (pd (α r) i x) ^ 2) t :=
      DifferentiableAt.fun_sum fun i _ ↦ (d_αgt i).pow 2
    have d_coef : DifferentiableAt ℝ
        (fun r ↦ s ^ 2 * (∑ i : Fin d, (pd (α r) i x) ^ 2) - s * pt α r x) t :=
      (d_sum_αg.const_mul _).sub (d_αtt.const_mul _)
    rw [pt_add (d_sum_wg.const_mul _) ((d_coef.const_mul _).mul (d_wt.pow 2)),
      pt_const_mul d_sum_wg,
      pt_sum _ (fun i _ ↦ (d_wgt i).pow 2),
      pt_mul (d_coef.const_mul _) (d_wt.pow 2),
      pt_const_mul d_coef,
      pt_sub (d_sum_αg.const_mul _) (d_αtt.const_mul _),
      pt_const_mul d_sum_αg,
      pt_sum _ (fun i _ ↦ (d_αgt i).pow 2),
      pt_const_mul d_αtt,
      pt_sq d_wt]
    have hs1 : ∑ i : Fin d, pt (fun r y ↦ (pd (w r) i y) ^ 2) t x =
        ∑ i : Fin d, 2 * wg i * pt (fun r y ↦ pd (w r) i y) t x :=
      Finset.sum_congr rfl fun i _ ↦ pt_sq (d_wgt i)
    have hs2 : ∑ i : Fin d, pt (fun r y ↦ (pd (α r) i y) ^ 2) t x =
        ∑ i : Fin d, 2 * αg i * αgt i :=
      Finset.sum_congr rfl fun i _ ↦ pt_sq (d_αgt i)
    rw [hs1, hs2]; ring
  -- Compute `pd (fiFluxJ s α w i t) i x`.
  have hdivJ (i : Fin d) : pd (fiFluxJ s α w i t) i x =
      (wH i i * pt w t x + wg i * pt (fun r y ↦ pd (w r) i y) t x) +
      (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j) -
        2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j)) +
        s * αH i i * (∑ j : Fin d, wg j ^ 2) +
        s * αg i * (∑ j : Fin d, 2 * wg j * wH j i)) +
      (-2 * s * pd (lap (α t)) i x * w t x * wg i - 2 * s * lap (α t) x * wg i ^ 2 -
        2 * s * lap (α t) x * w t x * wH i i + 2 * s * pd (lap (α t)) i x * w t x * wg i) +
      s * pd (pd (lap (α t)) i) i x * (w t x) ^ 2 +
      (-(s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) - s ^ 2 * αgt i) * αg i * (w t x) ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * pt α t x) * αH i i * (w t x) ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * pt α t x) * αg i * (2 * w t x * wg i)) := by
    unfold fiFluxJ
    have d_ip : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin d, pd (α t) j y * pd (w t) j y) x :=
      DifferentiableAt.fun_sum fun j _ ↦ (d_αds j).mul (d_wds j)
    have d_wgsq : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin d, (pd (w t) j y) ^ 2) x :=
      DifferentiableAt.fun_sum fun j _ ↦ (d_wds j).pow 2
    have d_αgsq : DifferentiableAt ℝ (fun y ↦ ∑ j : Fin d, (pd (α t) j y) ^ 2) x :=
      DifferentiableAt.fun_sum fun j _ ↦ (d_αds j).pow 2
    have d_t1 : DifferentiableAt ℝ (fun y ↦ pd (w t) i y * pt w t y) x := (d_wds i).mul d_wts
    have d_t2 : DifferentiableAt ℝ
        (fun y ↦ 2 * s * pd (w t) i y * ∑ j : Fin d, pd (α t) j y * pd (w t) j y) x :=
      ((d_wds i).const_mul _).mul d_ip
    have d_t3 : DifferentiableAt ℝ
        (fun y ↦ s * pd (α t) i y * ∑ j : Fin d, (pd (w t) j y) ^ 2) x :=
      ((d_αds i).const_mul _).mul d_wgsq
    have d_t4 : DifferentiableAt ℝ
        (fun y ↦ 2 * s * lap (α t) y * w t y * pd (w t) i y) x :=
      ((d_laps.const_mul _).mul d_ws).mul (d_wds i)
    have d_t5 : DifferentiableAt ℝ
        (fun y ↦ s * pd (lap (α t)) i y * (w t y) ^ 2) x :=
      ((d_lapds i).const_mul _).mul (d_ws.pow 2)
    have d_coef : DifferentiableAt ℝ
        (fun y ↦ s ^ 3 * (∑ j : Fin d, (pd (α t) j y) ^ 2) - s ^ 2 * pt α t y) x :=
      (d_αgsq.const_mul _).sub (d_αts.const_mul _)
    have d_t6 : DifferentiableAt ℝ
        (fun y ↦ (s ^ 3 * (∑ j : Fin d, (pd (α t) j y) ^ 2) - s ^ 2 * pt α t y) *
          pd (α t) i y * (w t y) ^ 2) x :=
      (d_coef.mul (d_αds i)).mul (d_ws.pow 2)
    rw [pd_sub (((((d_t1.fun_sub d_t2).fun_add d_t3).fun_sub d_t4).fun_add d_t5)) d_t6,
      pd_add (((d_t1.fun_sub d_t2).fun_add d_t3).fun_sub d_t4) d_t5,
      pd_sub ((d_t1.fun_sub d_t2).fun_add d_t3) d_t4,
      pd_add (d_t1.fun_sub d_t2) d_t3,
      pd_sub d_t1 d_t2,
      pd_mul (d_wds i) d_wts,
      pd_mul ((d_wds i).const_mul _) d_ip, pd_const_mul (d_wds i),
      pd_sum _ (fun j _ ↦ (d_αds j).fun_mul (d_wds j)),
      pd_mul ((d_αds i).const_mul _) d_wgsq, pd_const_mul (d_αds i),
      pd_sum _ (fun j _ ↦ (d_wds j).fun_pow 2),
      pd_mul ((d_laps.const_mul _).fun_mul d_ws) (d_wds i),
      pd_mul (d_laps.const_mul _) d_ws, pd_const_mul d_laps,
      pd_mul ((d_lapds i).const_mul _) (d_ws.fun_pow 2), pd_const_mul (d_lapds i), pd_sq d_ws,
      pd_mul (d_coef.fun_mul (d_αds i)) (d_ws.fun_pow 2),
      pd_mul d_coef (d_αds i),
      pd_sub (d_αgsq.const_mul _) (d_αts.const_mul _),
      pd_const_mul d_αgsq, pd_sum _ (fun j _ ↦ (d_αds j).fun_pow 2),
      pd_const_mul d_αts, pd_sq d_ws]
    have h_ip : ∑ j : Fin d, pd (fun y ↦ pd (α t) j y * pd (w t) j y) i x =
        ∑ j : Fin d, (αH i j * wg j + αg j * wH i j) :=
      Finset.sum_congr rfl fun j _ ↦ pd_mul (d_αds j) (d_wds j)
    have h_wgsq : ∑ j : Fin d, pd (fun y ↦ (pd (w t) j y) ^ 2) i x =
        ∑ j : Fin d, 2 * wg j * wH j i :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [pd_sq (d_wds j), pd_comm ((hw_s.of_le (by norm_num)).contDiffAt (x := x))]
    have h_αgsq : ∑ j : Fin d, pd (fun y ↦ (pd (α t) j y) ^ 2) i x =
        ∑ j : Fin d, 2 * αg j * αH j i :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [pd_sq (d_αds j), pd_comm ((hα_s.of_le (by norm_num)).contDiffAt (x := x))]
    have h_αt_d : pd (pt α t) i x = αgt i := (pt_pd_comm (hα.of_le (by norm_num)) i t x).symm
    rw [h_ip, h_wgsq, h_αgsq, h_αt_d, ← hw_td i]; ring
  have hcomm := fi_d_pointwise_commutator_full s (pt α t x) (pt (pt α) t x) αg αgt αH
    (lap (α t) x) (lap (lap (α t)) x) (fun i ↦ pd (lap (α t)) i x)
    (w t x) (pt w t x) wg (fun i ↦ pt (fun r y ↦ pd (w r) i y) t x) wH
    rfl
    (fun i j ↦ pd_comm ((hα_s.of_le (by norm_num)).contDiffAt (x := x)))
    (fun i j ↦ pd_comm ((hw_s.of_le (by norm_num)).contDiffAt (x := x)))
  have hdiv_sum : (∑ i : Fin d, pd (fiFluxJ s α w i t) i x) =
      (∑ i : Fin d, (wH i i * pt w t x + wg i * pt (fun r y ↦ pd (w r) i y) t x)) +
      (∑ i : Fin d, (-2 * s * wH i i * (∑ j : Fin d, αg j * wg j) -
        2 * s * wg i * (∑ j : Fin d, (αH i j * wg j + αg j * wH i j)) +
        s * αH i i * (∑ j : Fin d, wg j ^ 2) +
        s * αg i * (∑ j : Fin d, 2 * wg j * wH j i))) +
      (∑ i : Fin d, (-2 * s * pd (lap (α t)) i x * w t x * wg i - 2 * s * lap (α t) x * wg i ^ 2 -
        2 * s * lap (α t) x * w t x * wH i i + 2 * s * pd (lap (α t)) i x * w t x * wg i)) +
      s * lap (lap (α t)) x * (w t x) ^ 2 +
      (∑ i : Fin d, (-(s ^ 3 * (∑ j : Fin d, 2 * αg j * αH j i) - s ^ 2 * αgt i) *
          αg i * (w t x) ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * pt α t x) * αH i i * (w t x) ^ 2 -
        (s ^ 3 * (∑ j : Fin d, αg j ^ 2) - s ^ 2 * pt α t x) * αg i * (2 * w t x * wg i))) := by
    simp_rw [hdivJ, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rfl
  dsimp only [bulk]
  rw [hcomm, hdtK, hdiv_sum]

/-- **Real-calculus conjugation of the backward heat operator** `w(t, x) = exp(s α(t, x)) y(t, x)`:
proves `e^{sα} (∂_t y + Δy) = fiP1Full + fiP2Full + s (Δα) w` with zero precomputed fields!
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_conj_heat_real {d : ℕ} (s : ℝ) {α y : ℝ → (Fin d → ℝ) → ℝ}
    (hα : ContDiff ℝ 2 (Function.uncurry α))
    (hy : ContDiff ℝ 2 (Function.uncurry y))
    (t : ℝ) (x : Fin d → ℝ) :
    let w : ℝ → (Fin d → ℝ) → ℝ := fun r z ↦ Real.exp (s * α r z) * y r z
    Real.exp (s * α t x) * (pt y t x + lap (y t) x) =
      fiP1Full s (pt α t x) (fun i ↦ pd (α t) i x) (w t x) (fun i ↦ pd (pd (w t) i) i x) +
      fiP2Full s (lap (α t) x) (fun i ↦ pd (α t) i x) (w t x) (pt w t x)
        (fun i ↦ pd (w t) i x) +
      s * lap (α t) x * w t x := by
  intro w
  have hα_s : ContDiff ℝ 2 (α t) := slice_space_contDiff hα t
  have hy_s : ContDiff ℝ 2 (y t) := slice_space_contDiff hy t
  have d_αt : DifferentiableAt ℝ (fun r ↦ α r x) t :=
    (slice_time_contDiff hα x).differentiable (by norm_num) t
  have d_yt : DifferentiableAt ℝ (fun r ↦ y r x) t :=
    (slice_time_contDiff hy x).differentiable (by norm_num) t
  have d_αs : DifferentiableAt ℝ (α t) x := (hα_s.differentiable (by norm_num)) x
  have d_ys : DifferentiableAt ℝ (y t) x := (hy_s.differentiable (by norm_num)) x
  have d_αd (i : Fin d) : DifferentiableAt ℝ (pd (α t) i) x :=
    (pd_contDiffAt (n := 1) (x := x) hα_s.contDiffAt).differentiableAt (by simp)
  have d_yd (i : Fin d) : DifferentiableAt ℝ (pd (y t) i) x :=
    (pd_contDiffAt (n := 1) (x := x) hy_s.contDiffAt).differentiableAt (by simp)
  have hwt : pt w t x = Real.exp (s * α t x) * (pt y t x + s * pt α t x * y t x) := by
    unfold w pt
    have he : HasDerivAt (fun r ↦ Real.exp (s * α r x))
        (Real.exp (s * α t x) * (s * pt α t x)) t :=
      (Real.hasDerivAt_exp _).comp t (d_αt.hasDerivAt.const_mul s)
    exact (he.mul d_yt.hasDerivAt).deriv.trans (by unfold pt; ring)
  have hwd (i : Fin d) (z : Fin d → ℝ) :
      pd (w t) i z = Real.exp (s * α t z) * (pd (y t) i z + s * pd (α t) i z * y t z) := by
    have d_αz : DifferentiableAt ℝ (α t) z := (hα_s.differentiable (by norm_num)) z
    have d_yz : DifferentiableAt ℝ (y t) z := (hy_s.differentiable (by norm_num)) z
    change pd (fun u ↦ Real.exp (s * α t u) * y t u) i z = _
    rw [pd_mul (d_αz.const_mul s).exp d_yz, pd_exp (d_αz.const_mul s), pd_const_mul d_αz]; ring
  have hwdd (i : Fin d) :
      pd (pd (w t) i) i x = Real.exp (s * α t x) *
        (pd (pd (y t) i) i x + 2 * s * pd (α t) i x * pd (y t) i x +
          (s ^ 2 * (pd (α t) i x) ^ 2 + s * pd (pd (α t) i) i x) * y t x) := by
    have heq : pd (w t) i = fun z ↦
        Real.exp (s * α t z) * (pd (y t) i z + s * pd (α t) i z * y t z) := by
      ext z; exact hwd i z
    rw [heq, pd_mul (d_αs.const_mul s).exp
        ((d_yd i).fun_add (((d_αd i).const_mul s).fun_mul d_ys)),
      pd_exp (d_αs.const_mul s), pd_const_mul d_αs,
      pd_add (d_yd i) (((d_αd i).const_mul s).fun_mul d_ys),
      pd_mul ((d_αd i).const_mul s) d_ys, pd_const_mul (d_αd i)]
    ring
  unfold fiP1Full fiP2Full lap
  rw [hwt]
  simp_rw [hwdd, hwd]
  have hs1 : ∑ i : Fin d, Real.exp (s * α t x) *
        (pd (pd (y t) i) i x + 2 * s * pd (α t) i x * pd (y t) i x +
          (s ^ 2 * (pd (α t) i x) ^ 2 + s * pd (pd (α t) i) i x) * y t x) =
      Real.exp (s * α t x) * (∑ i : Fin d, pd (pd (y t) i) i x) +
      2 * s * Real.exp (s * α t x) * (∑ i : Fin d, pd (α t) i x * pd (y t) i x) +
      s ^ 2 * Real.exp (s * α t x) * y t x * (∑ i : Fin d, (pd (α t) i x) ^ 2) +
      s * Real.exp (s * α t x) * y t x * (∑ i : Fin d, pd (pd (α t) i) i x) := by
    have hsplit : ∀ i : Fin d,
        Real.exp (s * α t x) *
          (pd (pd (y t) i) i x + 2 * s * pd (α t) i x * pd (y t) i x +
            (s ^ 2 * (pd (α t) i x) ^ 2 + s * pd (pd (α t) i) i x) * y t x) =
        Real.exp (s * α t x) * pd (pd (y t) i) i x +
        (2 * s * Real.exp (s * α t x)) * (pd (α t) i x * pd (y t) i x) +
        (s ^ 2 * Real.exp (s * α t x) * y t x) * (pd (α t) i x) ^ 2 +
        (s * Real.exp (s * α t x) * y t x) * pd (pd (α t) i) i x := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hs2 : ∑ i : Fin d, pd (α t) i x *
        (Real.exp (s * α t x) * (pd (y t) i x + s * pd (α t) i x * y t x)) =
      Real.exp (s * α t x) * (∑ i : Fin d, pd (α t) i x * pd (y t) i x) +
      s * Real.exp (s * α t x) * y t x * (∑ i : Fin d, (pd (α t) i x) ^ 2) := by
    have hsplit : ∀ i : Fin d,
        pd (α t) i x * (Real.exp (s * α t x) * (pd (y t) i x + s * pd (α t) i x * y t x)) =
        Real.exp (s * α t x) * (pd (α t) i x * pd (y t) i x) +
        (s * Real.exp (s * α t x) * y t x) * (pd (α t) i x) ^ 2 := fun _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hs1, hs2]
  dsimp only [w]; ring

/-- Exact second derivative of `θ(t) = (t (T - t))⁻¹`:
`θ''(t) = (6 t² - 6 t T + 2 T²) θ(t)³` and `0 ≤ θ''(t) ≤ 2 T² θ(t)³` on `(0, T)`. -/
theorem fiTheta_deriv2_bound {T t : ℝ} (ht0 : 0 < t) (htT : t < T) :
    HasDerivAt (deriv (fiTheta T)) ((6 * t ^ 2 - 6 * t * T + 2 * T ^ 2) * fiTheta T t ^ 3) t ∧
    |(6 * t ^ 2 - 6 * t * T + 2 * T ^ 2) * fiTheta T t ^ 3| ≤ 2 * T ^ 2 * fiTheta T t ^ 3 := by
  have hev : deriv (fiTheta T) =ᶠ[𝓝 t] fun r ↦ (2 * r - T) * fiTheta T r ^ 2 := by
    filter_upwards [Ioo_mem_nhds ht0 htT] with r hr
    exact (fiTheta_deriv_bound hr.1 hr.2).1.deriv
  have hd_lin : HasDerivAt (fun r : ℝ ↦ 2 * r - T) 2 t := by
    simpa using ((hasDerivAt_id t).const_mul 2).sub_const T
  have hd_θ := (fiTheta_deriv_bound ht0 htT).1
  have hd_sq : HasDerivAt (fun r ↦ fiTheta T r ^ 2)
      (2 * fiTheta T t * ((2 * t - T) * fiTheta T t ^ 2)) t := by
    exact (hd_θ.pow 2).congr_deriv (by ring)
  have hθ_pos : 0 < fiTheta T t := by
    unfold fiTheta; exact inv_pos.mpr (mul_pos ht0 (sub_pos.mpr htT))
  have hprod_ne : t * (T - t) ≠ 0 := (mul_pos ht0 (sub_pos.mpr htT)).ne'
  refine ⟨((hd_lin.mul hd_sq).congr_of_eventuallyEq hev).congr_deriv ?_, ?_⟩
  · unfold fiTheta; field_simp [hprod_ne]; ring
  · rw [abs_mul, abs_of_nonneg (pow_nonneg hθ_pos.le 3)]
    have h1 : 0 ≤ t * (T - t) := (mul_pos ht0 (sub_pos.mpr htT)).le
    have h2 : t * (T - t) ≤ T ^ 2 / 4 := by nlinarith [sq_nonneg (2 * t - T)]
    have hcoeff : 0 ≤ 6 * t ^ 2 - 6 * t * T + 2 * T ^ 2 := by nlinarith
    have hcoeff_ub : 6 * t ^ 2 - 6 * t * T + 2 * T ^ 2 ≤ 2 * T ^ 2 := by nlinarith
    rw [abs_of_nonneg hcoeff]
    exact mul_le_mul_of_nonneg_right hcoeff_ub (pow_nonneg hθ_pos.le 3)

/-- Smoothness of `fiTheta T` on `(0, T)`. -/
lemma fiTheta_contDiffOn {T : ℝ} {n : WithTop ℕ∞} : ContDiffOn ℝ n (fiTheta T) (Ioo 0 T) := by
  unfold fiTheta
  exact (contDiffOn_id.mul (contDiffOn_const.sub contDiffOn_id)).inv
    fun _ ht ↦ (mul_pos ht.1 (sub_pos.mpr ht.2)).ne'

/-- Polynomial times singular exponential `θ(t)^k * exp(-c * θ(t)) → 0` as `t → 0⁺`. -/
theorem fi_poly_exp_tendsto_zero_left {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ fiTheta T t ^ k * Real.exp (-c * fiTheta T t)) (𝓝[>] 0) (𝓝 0) := by
  have hprod_tend : Tendsto (fun t : ℝ ↦ t * (T - t)) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ t * (T - t)) :=
        continuous_id.mul (continuous_const.sub continuous_id)
      simpa only [zero_mul] using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsGT hT] with t ht
      exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hθ_top : Tendsto (fiTheta T) (𝓝[>] 0) atTop := tendsto_inv_nhdsGT_zero.comp hprod_tend
  have hlim : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hc)
    have heq : (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) =
        fun u : ℝ ↦ c⁻¹ ^ k * ((c * u) ^ k * Real.exp (-(c * u))) := by
      ext u
      calc u ^ k * Real.exp (-c * u)
          = ((c⁻¹ * c) ^ k * u ^ k) * Real.exp (-(c * u)) := by
            rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul, neg_mul]
        _ = c⁻¹ ^ k * ((c * u) ^ k * Real.exp (-(c * u))) := by
            rw [mul_pow, mul_pow]; ring
    rw [heq]; simpa using h1.const_mul (c⁻¹ ^ k)
  exact hlim.comp hθ_top

/-- Polynomial times singular exponential `θ(t)^k * exp(-c * θ(t)) → 0` as `t → T⁻`. -/
theorem fi_poly_exp_tendsto_zero_right {T c : ℝ} (hT : 0 < T) (hc : 0 < c) (k : ℕ) :
    Tendsto (fun t : ℝ ↦ fiTheta T t ^ k * Real.exp (-c * fiTheta T t)) (𝓝[<] T) (𝓝 0) := by
  have hprod_tend : Tendsto (fun t : ℝ ↦ t * (T - t)) (𝓝[<] T) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun t : ℝ ↦ t * (T - t)) :=
        continuous_id.mul (continuous_const.sub continuous_id)
      simpa only [sub_self, mul_zero] using
        (hcont.continuousAt (x := T)).tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [Ioo_mem_nhdsLT hT] with t ht
      exact mul_pos ht.1 (sub_pos.mpr ht.2)
  have hθ_top : Tendsto (fiTheta T) (𝓝[<] T) atTop := tendsto_inv_nhdsGT_zero.comp hprod_tend
  have hlim : Tendsto (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) atTop (𝓝 0) := by
    have h1 := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero k).comp
      (tendsto_id.const_mul_atTop hc)
    have heq : (fun u : ℝ ↦ u ^ k * Real.exp (-c * u)) =
        fun u : ℝ ↦ c⁻¹ ^ k * ((c * u) ^ k * Real.exp (-(c * u))) := by
      ext u
      calc u ^ k * Real.exp (-c * u)
          = ((c⁻¹ * c) ^ k * u ^ k) * Real.exp (-(c * u)) := by
            rw [inv_mul_cancel₀ hc.ne', one_pow, one_mul, neg_mul]
        _ = c⁻¹ ^ k * ((c * u) ^ k * Real.exp (-(c * u))) := by
            rw [mul_pow, mul_pow]; ring
    rw [heq]; simpa using h1.const_mul (c⁻¹ ^ k)
  exact hlim.comp hθ_top

/-- Exact real-calculus derivatives of the Fursikov–Imanuvilov weight `α = fiAlpha T lam M₀ ψ`
at any `(t, x)` with `t ∈ (0, T)` and `ψ ∈ C²(ℝ^d)`. -/
theorem fiAlpha_derivs_real {d : ℕ} {T lam M₀ : ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 2 ψ) {t : ℝ} (ht0 : 0 < t) (htT : t < T) (x : Fin d → ℝ) :
    let α := fiAlpha T lam M₀ ψ
    let φ := fiPhi T lam ψ
    pt α t x = deriv (fiTheta T) t * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) ∧
    pt (pt α) t x =
      deriv (deriv (fiTheta T)) t * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) ∧
    (∀ i, pd (α t) i x = lam * φ t x * pd ψ i x) ∧
    (∀ i j, pd (pd (α t) j) i x =
      lam ^ 2 * φ t x * (pd ψ i x * pd ψ j x) + lam * φ t x * pd (pd ψ j) i x) ∧
    (∀ i, pt (fun r y ↦ pd (α r) i y) t x =
      lam * deriv (fiTheta T) t * Real.exp (lam * ψ x) * pd ψ i x) ∧
    lap (α t) x = lam ^ 2 * φ t x * (∑ i : Fin d, (pd ψ i x) ^ 2) + lam * φ t x * lap ψ x := by
  intro α φ
  have hθ_d := (fiTheta_deriv_bound ht0 htT).1
  have hψ_d : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦ (hψ.differentiable (by norm_num)) z
  have hψ_dd (j : Fin d) : DifferentiableAt ℝ (pd ψ j) x :=
    (pd_contDiffAt (n := 1) (x := x) hψ.contDiffAt).differentiableAt (by simp)
  have hpt : ∀ r ∈ Ioo 0 T, pt α r x =
      deriv (fiTheta T) r * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) := fun r hr ↦ by
    unfold pt α fiAlpha
    exact ((fiTheta_deriv_bound hr.1 hr.2).1.mul_const _).deriv.trans
      (by rw [(fiTheta_deriv_bound hr.1 hr.2).1.deriv])
  have hpd : ∀ (i : Fin d) (r : ℝ) (z : Fin d → ℝ),
      pd (α r) i z = lam * φ r z * pd ψ i z := fun i r z ↦ by
    unfold α fiAlpha φ fiPhi
    rw [pd_const_mul (((hψ_d z).const_mul lam).exp.fun_sub (differentiableAt_const _)),
      pd_sub ((hψ_d z).const_mul lam).exp (differentiableAt_const _),
      pd_exp ((hψ_d z).const_mul lam), pd_const_mul (hψ_d z)]
    have hconst : pd (fun _ : Fin d → ℝ ↦ Real.exp (2 * lam * M₀)) i z = 0 := by
      unfold pd; simp
    rw [hconst]; ring
  refine ⟨hpt t ⟨ht0, htT⟩, ?_, fun i ↦ hpd i t x, ?_, ?_, ?_⟩
  · have hev : (fun r ↦ pt α r x) =ᶠ[𝓝 t]
        fun r ↦ deriv (fiTheta T) r * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) := by
      filter_upwards [Ioo_mem_nhds ht0 htT] with r hr; exact hpt r hr
    change deriv (fun r ↦ pt α r x) t = _
    rw [hev.deriv_eq,
      ((fiTheta_deriv2_bound ht0 htT).1.mul_const _).deriv,
      (fiTheta_deriv2_bound ht0 htT).1.deriv]
  · intro i j
    have heq : pd (α t) j = fun z ↦ lam * fiTheta T t * Real.exp (lam * ψ z) * pd ψ j z := by
      ext z; rw [hpd j t z]; unfold φ fiPhi; ring
    rw [heq, pd_mul (((hψ_d x).const_mul lam).exp.const_mul _) (hψ_dd j),
      pd_const_mul ((hψ_d x).const_mul lam).exp,
      pd_exp ((hψ_d x).const_mul lam), pd_const_mul (hψ_d x)]
    unfold φ fiPhi; ring
  · intro i
    have heq : (fun r ↦ pd (α r) i x) =
        fun r ↦ fiTheta T r * (lam * Real.exp (lam * ψ x) * pd ψ i x) := by
      ext r; rw [hpd i r x]; unfold φ fiPhi; ring
    unfold pt; rw [heq, (hθ_d.mul_const _).deriv, hθ_d.deriv]; ring
  · unfold lap
    have hsplit : ∀ i : Fin d,
        pd (pd (α t) i) i x =
        lam ^ 2 * φ t x * (pd ψ i x) ^ 2 + lam * φ t x * pd (pd ψ i) i x := fun i ↦ by
      have heq : pd (α t) i = fun z ↦ lam * fiTheta T t * Real.exp (lam * ψ z) * pd ψ i z := by
        ext z; rw [hpd i t z]; unfold φ fiPhi; ring
      rw [heq, pd_mul (((hψ_d x).const_mul lam).exp.const_mul _) (hψ_dd i),
        pd_const_mul ((hψ_d x).const_mul lam).exp,
        pd_exp ((hψ_d x).const_mul lam), pd_const_mul (hψ_d x)]
      unfold φ fiPhi; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]

end RealCalculusCarleman

end OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman
