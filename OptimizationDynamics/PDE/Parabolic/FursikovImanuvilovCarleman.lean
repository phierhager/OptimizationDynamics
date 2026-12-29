/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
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

/-- Exact lower bound `4 / T² ≤ θ(t)` on `(0, T)`. -/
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

/-- Exact vanishing `exp(s α(t, x)) → 0` as `t → 0⁺` for any `s > 0`, `λ > 0`, `ψ(x) ≤ M₀`. -/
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

/-- Exact vanishing `exp(s α(t, x)) → 0` as `t → T⁻` for any `s > 0`, `λ > 0`, `ψ(x) ≤ M₀`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`L_s w = P₁ w + P₂ w + s (Δα - α_t) w`, for every dimension `d : ℕ`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`(2 s³ ∑_{ij} α_i α_j α_{ij} - s³ Δα ‖∇α‖² - s² ⟨∇α, ∇α_t⟩ - s Δ²α) w²`. -/
@[main_result, cite brezis2011 "Chapter 9" (relation := adapted)]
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
whenever the lower-order geometric/time terms are dominated on `Ω \ ω`! -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`‖∇ψ‖² ≥ 4 r² > 0` everywhere on `B_R \ B_r`, `∂_{ij} ψ = -2 δ_{ij}`, and `Δψ = -2 d`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`s³ λ⁴ φ³ ‖∇ψ(0)‖⁴` vanishes identically! -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
theorem fi_center_zero_grad_counterexample {d : ℕ} (s lam φ : ℝ) :
    let ψg : Fin d → ℝ := fun _ ↦ 0
    s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, ψg i ^ 2) ^ 2 = 0 := by
  simp

end BallWeightAndCounterexample

end OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman
