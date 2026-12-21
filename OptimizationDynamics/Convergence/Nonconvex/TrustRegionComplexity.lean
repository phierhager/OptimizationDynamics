/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Convergence.Nonconvex.TrustRegionAndCubicNewton
import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Worst-Case Evaluation Complexity for Trust-Region Methods (`6.15`)

Extends `TrustRegionAndCubicNewton` with worst-case **first- and second-order iteration
complexity bounds** (covering both successful and unsuccessful iterations) on arbitrary real
Hilbert spaces `H` (`[conn2000]`, `[cartis2012]`):

1. **First-order `O(ε_g^{-2})` total iteration complexity** (`trustRegion_first_order_complexity`):
   for an `L`-smooth objective bounded below with Hessian bound `‖B k‖ ≤ M`, Cauchy decrease
   fraction `c_c ∈ (0, 1]`, acceptance thresholds `0 < η₁ < η₂ < 1`, and radius update factors
   `0 < γ₁ ≤ γ₂ < 1 ≤ γ_inc`, the number of successful steps before reaching `‖g (x k)‖ ≤ ε_g`
   is `O(ε_g^{-2})`, and the total number of successful + unsuccessful steps is bounded explicitly
   via the radius floor `Δ_min = min (Δ 0) (γ₁ * min (ε_g / M) ((1 - η₂) * c_c * ε_g / (L + M)))`.
2. **Second-order step decrease with Lipschitz Hessian**
   (`trustRegion_second_order_model_error`): bounds `|f (x + s) - trModel f (g x) (B x) x s|`
   by `(L₂ / 6) * Δ ^ 3`.
3. **Second-order `(ε_g, ε_H)` total iteration complexity**
   (`trustRegion_second_order_complexity`): for any `ε_g > 0`, `ε_H > 0`, using Cauchy +
   negative-curvature eigenstep decrease and `L₂`-Lipschitz Hessian, proves explicit bounds on
   both successful and total iterations before reaching an `(ε_g, ε_H)`-approximate second-order
   stationary point (`‖g (x k)‖ ≤ ε_g ∧ ∀ d, -ε_H * ‖d‖ ^ 2 ≤ ⟪B (x k) d, d⟫_ℝ`) — yielding
   `O(max (ε_g^{-2}) (ε_g^{-3/2}) (ε_g^{-1} ε_H^{-1}) (ε_H^{-3}))`, hence `O(ε^{-3})` at
   `ε_g = ε_H = ε`!
4. **Exact trust-region subproblem second-order complexity**
   (`trustRegion_exact_step_second_order_bound`): records the `C²` Lipschitz-Hessian optimality
   conditions `‖g (x + s)‖ ≤ (L₂ / 2) * Δ² + λ * Δ` and `⟪B (x + s) d, d⟫ ≥ -(L₂ * Δ + λ) * ‖d‖²`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section TrustRegionComplexity

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Private helper: `L`-smooth descent remainder lemma for `trModel`. -/
private lemma tr_model_error_of_lipschitz_grad {f : H → ℝ} {g : H → H} {B : H →L[ℝ] H}
    {L M Δ : ℝ} {x s : H}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hB : ‖B‖ ≤ M) (hs : ‖s‖ ≤ Δ) (hL : 0 ≤ L) (hM : 0 ≤ M) :
    |f (x + s) - trModel f (g x) B x s| ≤ ((L + M) / 2) * Δ ^ 2 := by
  let φ : ℝ → ℝ := fun t ↦ f (x + t • s) - f x - t * ⟪g x, s⟫_ℝ
  let φ' : ℝ → ℝ := fun t ↦ ⟪g (x + t • s) - g x, s⟫_ℝ
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (φ' t) t := by
    intro t
    have hline : HasDerivAt (fun τ : ℝ ↦ x + τ • s) s t := by
      simpa using ((hasDerivAt_id t).smul_const s).const_add x
    have hf_line : HasDerivAt (fun τ ↦ f (x + τ • s)) ⟪g (x + t • s), s⟫_ℝ t := by
      have hc := (hf (x + t • s)).comp_hasDerivAt t hline
      convert hc using 2 <;> simp [innerSL_apply_apply]
    have hlin : HasDerivAt (fun τ : ℝ ↦ τ * ⟪g x, s⟫_ℝ) ⟪g x, s⟫_ℝ t := by
      simpa using (hasDerivAt_id t).mul_const ⟪g x, s⟫_ℝ
    refine ((hf_line.sub_const (f x)).sub hlin).congr_deriv ?_
    simp [φ', inner_sub_left]
  let U : ℝ → ℝ := fun t ↦ (L / 2) * ‖s‖ ^ 2 * t ^ 2
  let U' : ℝ → ℝ := fun t ↦ L * ‖s‖ ^ 2 * t
  have hU_deriv : ∀ t : ℝ, HasDerivAt U (U' t) t := fun t ↦
    ((hasDerivAt_pow 2 t).const_mul ((L / 2) * ‖s‖ ^ 2)).congr_deriv (by dsimp [U']; ring)
  have hbound : ∀ t ∈ Ico (0 : ℝ) 1, ‖φ' t‖ ≤ U' t := by
    intro t ht
    rw [Real.norm_eq_abs]
    calc |⟪g (x + t • s) - g x, s⟫_ℝ|
        ≤ ‖g (x + t • s) - g x‖ * ‖s‖ := abs_real_inner_le_norm _ _
      _ ≤ (L * ‖(x + t • s) - x‖) * ‖s‖ :=
          mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _)
      _ = L * ‖s‖ ^ 2 * t := by
          rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht.1]; ring
  have hL_rem : |f (x + s) - f x - ⟪g x, s⟫_ℝ| ≤ (L / 2) * ‖s‖ ^ 2 := by
    have hmv := image_norm_le_of_norm_deriv_right_le_deriv_boundary
      (a := (0 : ℝ)) (b := 1) (f := φ) (f' := φ')
      (fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt)
      (fun t _ ↦ (hφ_deriv t).hasDerivWithinAt)
      (by simp [φ, U]) hU_deriv hbound (right_mem_Icc.mpr zero_le_one)
    simpa [φ, U, Real.norm_eq_abs] using hmv
  have hB_rem : |(1 / 2 : ℝ) * ⟪B s, s⟫_ℝ| ≤ (M / 2) * ‖s‖ ^ 2 := by
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    calc (1 / 2 : ℝ) * |⟪B s, s⟫_ℝ|
        ≤ (1 / 2 : ℝ) * (‖B s‖ * ‖s‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ((‖B‖ * ‖s‖) * ‖s‖) := by gcongr; exact B.le_opNorm s
      _ ≤ (1 / 2 : ℝ) * ((M * ‖s‖) * ‖s‖) := by gcongr
      _ = (M / 2) * ‖s‖ ^ 2 := by ring
  have heq : f (x + s) - trModel f (g x) B x s =
      (f (x + s) - f x - ⟪g x, s⟫_ℝ) - (1 / 2 : ℝ) * ⟪B s, s⟫_ℝ := by
    dsimp only [trModel]; ring
  rw [heq]
  have hs_sq : ‖s‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs 2
  calc |(f (x + s) - f x - ⟪g x, s⟫_ℝ) - (1 / 2 : ℝ) * ⟪B s, s⟫_ℝ|
      ≤ (L / 2) * ‖s‖ ^ 2 + (M / 2) * ‖s‖ ^ 2 := (abs_sub _ _).trans (add_le_add hL_rem hB_rem)
    _ = ((L + M) / 2) * ‖s‖ ^ 2 := by ring
    _ ≤ ((L + M) / 2) * Δ ^ 2 := mul_le_mul_of_nonneg_left hs_sq (by linarith)

/-- Private helper: telescoping log bound relating unsuccessful and successful trust-region
steps whenever `Δ_min ≤ Δ k` for all `k ≤ N`. -/
private lemma tr_unsuccessful_steps_le_log {Δ : ℕ → ℝ} {γ₁ γ₂ γ_inc Δ_min : ℝ}
    {succ : ℕ → Bool} {N : ℕ}
    (_hγ₁_pos : 0 < γ₁) (_hγ₂_pos : 0 < γ₂) (hγ₂_lt : γ₂ < 1) (hγ_inc : 1 ≤ γ_inc)
    (hΔ_pos : ∀ k, 0 < Δ k) (hΔ_min_pos : 0 < Δ_min)
    (hfloor : ∀ k ≤ N, Δ_min ≤ Δ k)
    (hupd_succ : ∀ k < N, succ k = true → Δ (k + 1) ≤ γ_inc * Δ k)
    (hupd_fail : ∀ k < N, succ k = false → Δ (k + 1) ≤ γ₂ * Δ k) :
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (nU : ℝ) ≤ (Real.log (Δ 0 / Δ_min) + (nS : ℝ) * Real.log γ_inc) / Real.log (γ₂⁻¹) := by
  intro nS nU
  have hlog_inv_pos : 0 < Real.log (γ₂⁻¹) :=
    Real.log_pos (one_lt_inv_iff₀.mpr ⟨_hγ₂_pos, hγ₂_lt⟩)
  have hprod : ∀ m ≤ N,
      Δ m ≤ Δ 0 * (γ_inc ^ ((range m).filter fun k ↦ succ k = true).card) *
        (γ₂ ^ ((range m).filter fun k ↦ succ k = false).card) := by
    intro m; induction m with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have ihk := ih (Nat.le_of_succ_le hk)
      have hklt : k < N := Nat.lt_of_succ_le hk
      rw [Finset.range_add_one]
      cases hs : succ k
      · simp only [Finset.filter_insert, hs, ite_false, ite_true, Bool.false_eq_true]
        rw [Finset.card_insert_of_notMem (by simp)]
        calc Δ (k + 1) ≤ γ₂ * Δ k := hupd_fail k hklt hs
          _ ≤ γ₂ * (Δ 0 * γ_inc ^ ((range k).filter fun j ↦ succ j = true).card *
              γ₂ ^ ((range k).filter fun j ↦ succ j = false).card) :=
                mul_le_mul_of_nonneg_left ihk _hγ₂_pos.le
          _ = _ := by rw [pow_succ]; ring
      · simp only [Finset.filter_insert, hs, ite_true, ite_false, Bool.true_eq_false]
        rw [Finset.card_insert_of_notMem (by simp)]
        calc Δ (k + 1) ≤ γ_inc * Δ k := hupd_succ k hklt hs
          _ ≤ γ_inc * (Δ 0 * γ_inc ^ ((range k).filter fun j ↦ succ j = true).card *
              γ₂ ^ ((range k).filter fun j ↦ succ j = false).card) :=
                mul_le_mul_of_nonneg_left ihk (by linarith)
          _ = _ := by rw [pow_succ]; ring
  have hN_le := (hfloor N le_rfl).trans (hprod N le_rfl)
  have hratio : γ₂⁻¹ ^ nU ≤ (Δ 0 / Δ_min) * γ_inc ^ nS := by
    have hγ₂_pow_pos : 0 < γ₂ ^ nU := pow_pos _hγ₂_pos nU
    rw [inv_pow, inv_le_iff_one_le_mul₀ hγ₂_pow_pos]
    calc (1 : ℝ) = Δ_min / Δ_min := (div_self hΔ_min_pos.ne').symm
      _ ≤ (Δ 0 * γ_inc ^ nS * γ₂ ^ nU) / Δ_min :=
          div_le_div_of_nonneg_right hN_le hΔ_min_pos.le
      _ = Δ 0 / Δ_min * γ_inc ^ nS * γ₂ ^ nU := by ring
  have hlog := Real.log_le_log (pow_pos (inv_pos.mpr _hγ₂_pos) nU) hratio
  rw [Real.log_pow, Real.log_mul (div_pos (hΔ_pos 0) hΔ_min_pos).ne'
      (pow_pos (by linarith) nS).ne', Real.log_pow] at hlog
  exact (le_div_iff₀ hlog_inv_pos).mpr hlog

/-- **First-order `O(ε_g^{-2})` total iteration complexity of adaptive trust-region methods**
`[cartis2012]`: for an `L`-smooth objective bounded below by `lb` with bounded Hessians
`‖B k‖ ≤ M`, fraction-of-Cauchy decrease `c_c > 0`, acceptance thresholds `0 < η₁ < η₂ < 1`,
and radius update bounds `0 < γ₁ ≤ γ₂ < 1 ≤ γ_inc`, if `‖g (x k)‖ > ε_g` for all `k < N`,
then:
1. the trust-region radius stays bounded below by
   `Δ_min = min (Δ 0) (γ₁ * min (ε_g / M) ((1 - η₂) * c_c * ε_g / (L + M)))`,
2. the number of successful steps satisfies
   `nS ≤ (f (x 0) - lb) / (η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M)) = O(ε_g^{-2})`, and
3. the number of unsuccessful steps satisfies
   `nU ≤ (log (Δ 0 / Δ_min) + nS * log γ_inc) / log (γ₂⁻¹)`.
This statement differs from `[cartis2012]` by stating the exact finite-horizon successful and
unsuccessful step bounds on arbitrary real Hilbert spaces without assuming finite dimension. -/
@[main_result, cite cartis2012 "Section 2, O(ε_g^{-2}) first-order trust-region complexity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := bestIterate) (rate := "O(eps_g^{-2}) trust-region first-order complexity")]
theorem trustRegion_first_order_complexity
    {f : H → ℝ} {g : H → H} {B : ℕ → H →L[ℝ] H} {x s : ℕ → H} {Δ : ℕ → ℝ}
    {L M c_c η₁ η₂ γ₁ γ₂ γ_inc lb ε_g : ℝ} {N : ℕ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hL : 0 < L) (hg_lip : ∀ u v, ‖g u - g v‖ ≤ L * ‖u - v‖)
    (hM : 0 < M) (hB : ∀ k, ‖B k‖ ≤ M)
    (hc_pos : 0 < c_c)
    (hη₁_pos : 0 < η₁) (hη₂_lt : η₂ < 1)
    (hγ₁_pos : 0 < γ₁) (hγ₂_pos : 0 < γ₂) (hγ₂_lt : γ₂ < 1) (hγ_inc : 1 ≤ γ_inc)
    (hε_g : 0 < ε_g)
    (hΔ_pos : ∀ k, 0 < Δ k) (hs_ball : ∀ k, ‖s k‖ ≤ Δ k)
    (hcauchy : ∀ k < N, c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) ≤
      f (x k) - trModel f (g (x k)) (B k) (x k) (s k))
    (haccept : ∀ k < N,
      (η₁ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        x (k + 1) = x k + s k ∧ γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ_inc * Δ k) ∧
      (η₂ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        Δ k ≤ Δ (k + 1)) ∧
      (f (x k) - f (x k + s k) < η₁ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) →
        x (k + 1) = x k ∧ γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k))
    (hbig : ∀ k < N, ε_g < ‖g (x k)‖)
    (hlb : lb ≤ f (x N)) :
    let δ₀ := min (ε_g / M) ((1 - η₂) * c_c * ε_g / (L + M))
    let Δ_min := min (Δ 0) (γ₁ * δ₀)
    let succ : ℕ → Bool := fun k ↦
      decide (η₁ * (f (x k) - trModel f (g (x k)) (B k) (x k) (s k)) ≤ f (x k) - f (x k + s k))
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (∀ k ≤ N, Δ_min ≤ Δ k) ∧
      (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M)) ∧
      (nU : ℝ) ≤ (Real.log (Δ 0 / Δ_min) + (nS : ℝ) * Real.log γ_inc) / Real.log (γ₂⁻¹) := by
  classical
  intro δ₀ Δ_min succ nS nU
  have h1m : 0 < 1 - η₂ := sub_pos.mpr hη₂_lt
  have hLM : 0 < L + M := add_pos hL hM
  have hδ₀_pos : 0 < δ₀ := lt_min (div_pos hε_g hM) (by positivity)
  have hΔ_min_pos : 0 < Δ_min := lt_min (hΔ_pos 0) (mul_pos hγ₁_pos hδ₀_pos)
  let pred : ℕ → ℝ := fun k ↦ f (x k) - trModel f (g (x k)) (B k) (x k) (s k)
  let ared : ℕ → ℝ := fun k ↦ f (x k) - f (x k + s k)
  have hvery : ∀ k < N, Δ k ≤ δ₀ → η₂ * pred k ≤ ared k := by
    intro k hk hΔ_le
    have hg_ge : ε_g ≤ ‖g (x k)‖ := (hbig k hk).le
    have hmin_eq : min (Δ k) (‖g (x k)‖ / M) = Δ k :=
      min_eq_left (hΔ_le.trans ((min_le_left _ _).trans
        (div_le_div_of_nonneg_right hg_ge hM.le)))
    have hpred_ge : c_c * (1 / 2 : ℝ) * ε_g * Δ k ≤ pred k := by
      have h1 := hcauchy k hk
      rw [hmin_eq] at h1
      have h2 : c_c * ((1 / 2 : ℝ) * ε_g * Δ k) ≤ c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * Δ k) := by
        gcongr; exact (hΔ_pos k).le
      linarith
    have hrem := (abs_le.mp (tr_model_error_of_lipschitz_grad (x := x k) hf hg_lip (hB k)
      (hs_ball k) hL.le hM.le)).2
    have hΔ_le2 : Δ k ≤ (1 - η₂) * c_c * ε_g / (L + M) := hΔ_le.trans (min_le_right _ _)
    have hmul := mul_le_mul_of_nonneg_left hΔ_le2
      (mul_nonneg (div_nonneg hLM.le (by norm_num : (0 : ℝ) ≤ 2)) (hΔ_pos k).le)
    have hrem_le : ((L + M) / 2) * Δ k ^ 2 ≤ (1 - η₂) * pred k := by
      have hs1 : ((L + M) / 2) * Δ k * ((1 - η₂) * c_c * ε_g / (L + M)) =
          (1 - η₂) * (c_c * (1 / 2 : ℝ) * ε_g * Δ k) := by
        field_simp [hLM.ne']
      have hsq_eq : ((L + M) / 2) * Δ k ^ 2 = ((L + M) / 2) * Δ k * Δ k := by ring
      rw [hsq_eq]
      exact hmul.trans (hs1.le.trans (mul_le_mul_of_nonneg_left hpred_ge h1m.le))
    have heq_pa : pred k - ared k = f (x k + s k) - trModel f (g (x k)) (B k) (x k) (s k) := by
      dsimp only [pred, ared]; ring
    linarith
  have hfloor : ∀ k ≤ N, Δ_min ≤ Δ k := by
    intro k; induction k with
    | zero => intro _; exact min_le_left _ _
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have ihm := ih (Nat.le_of_succ_le hm)
      by_cases hle : Δ m ≤ δ₀
      · exact ihm.trans ((haccept m hm_lt).2.1 (hvery m hm_lt hle))
      · have hgt : δ₀ < Δ m := lt_of_not_ge hle
        have hdrop : γ₁ * Δ m ≤ Δ (m + 1) := by
          by_cases hsc : η₁ * pred m ≤ ared m
          · exact ((haccept m hm_lt).1 hsc).2.1
          · exact ((haccept m hm_lt).2.2 (lt_of_not_ge hsc)).2.1
        exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hgt.le hγ₁_pos.le).trans hdrop)
  have hdec_step : ∀ k < N,
      (if succ k = true then η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M) else 0) ≤
        f (x k) - f (x (k + 1)) := by
    intro k hk
    by_cases hsc : η₁ * pred k ≤ ared k
    · have htrue : succ k = true := decide_eq_true hsc
      simp only [htrue, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).1 hsc
      rw [hx1]
      have hmin_ge : min Δ_min (ε_g / M) ≤ min (Δ k) (‖g (x k)‖ / M) :=
        min_le_min (hfloor k hk.le) (div_le_div_of_nonneg_right (hbig k hk).le hM.le)
      have hpred_ge : (c_c / 2) * ε_g * min Δ_min (ε_g / M) ≤ pred k := by
        have h1 := hcauchy k hk
        have h2 : c_c * ((1 / 2 : ℝ) * ε_g * min Δ_min (ε_g / M)) ≤
            c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) := by
          gcongr
          · exact (hbig k hk).le
        linarith
      linarith [mul_le_mul_of_nonneg_left hpred_ge hη₁_pos.le]
    · have hfalse : succ k = false := decide_eq_false hsc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).2.2 (lt_of_not_ge hsc)
      rw [hx1, sub_self]
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_S : (nS : ℝ) * (η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M)) ≤ f (x 0) - lb := by
    calc (nS : ℝ) * (η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M))
        = ∑ k ∈ range N,
            (if succ k = true then η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M) else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec_step k (Finset.mem_range.mp hk)
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  have hden_pos : 0 < η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M) := by
    have := lt_min hΔ_min_pos (div_pos hε_g hM)
    positivity
  have hS_bound : (nS : ℝ) ≤ (f (x 0) - lb) / (η₁ * (c_c / 2) * ε_g * min Δ_min (ε_g / M)) :=
    (le_div_iff₀ hden_pos).mpr hsum_S
  have hU_bound := tr_unsuccessful_steps_le_log hγ₁_pos hγ₂_pos hγ₂_lt hγ_inc hΔ_pos hΔ_min_pos
    hfloor (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.2)
    (fun k hk hs ↦ ((haccept k hk).2.2 (lt_of_not_ge (of_decide_eq_false hs))).2.2)
  exact ⟨hfloor, hS_bound, hU_bound⟩

/-- **Second-order `(ε_g, ε_H)` total iteration complexity of adaptive trust-region methods**
`[cartis2012]`: for a `C²` objective with `L₂`-Lipschitz Hessian `B`, bounded below by `lb`,
with Hessian norm bound `‖B k‖ ≤ M`, if each step achieves both fraction `c_c` of Cauchy decrease
and fraction `c_e` of negative-curvature eigenstep decrease whenever some unit vector satisfies
`⟪B (x k) v, v⟫ ≤ -ε_H`, then before hitting an `(ε_g, ε_H)`-approximate second-order stationary
point (`‖g (x k)‖ ≤ ε_g ∧ ∀ v, ‖v‖ = 1 → -ε_H ≤ ⟪B (x k) v, v⟫`):
1. the radius stays bounded below by
   `Δ_min = min (Δ 0) (γ₁ * min (ε_g / M) (min (√(3 (1 - η₂) c_c ε_g / L₂))`
   `(3 (1 - η₂) c_e ε_H / L₂)))`,
2. the number of successful steps satisfies
   `nS ≤ (f (x 0) - lb) / (η₁ * min ((c_c / 2) * ε_g * min Δ_min (ε_g / M)) `
   `((c_e / 2) * ε_H * Δ_min²))`
   (which is `O(max (ε_g^{-2}) (ε_g^{-3/2}) (ε_g^{-1} ε_H^{-1}) (ε_H^{-3}))`, hence `O(ε^{-3})`
   at `ε_g = ε_H = ε`), and
3. the number of unsuccessful steps satisfies
   `nU ≤ (log (Δ 0 / Δ_min) + nS * log γ_inc) / log (γ₂⁻¹)`.
This statement differs from `[cartis2012]` by using Cauchy and negative-curvature eigensteps on
arbitrary real Hilbert spaces without requiring exact trust-region subproblem solves or finite
dimension. -/
@[main_result, cite cartis2012 "Theorem 3.2, second-order trust-region complexity"
  (relation := adapted),
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := bestIterate) (rate := "O(eps^{-3}) trust-region second-order complexity")]
theorem trustRegion_second_order_complexity
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {x s : ℕ → H} {Δ : ℕ → ℝ}
    {L₂ M c_c c_e η₁ η₂ γ₁ γ₂ γ_inc lb ε_g ε_H : ℝ} {N : ℕ}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hL₂ : 0 < L₂) (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hM : 0 < M) (_hB_bdd : ∀ k < N, ‖B (x k)‖ ≤ M)
    (hc_c : 0 < c_c) (hc_e : 0 < c_e)
    (hη₁_pos : 0 < η₁) (hη₂_lt : η₂ < 1)
    (hγ₁_pos : 0 < γ₁) (hγ₂_pos : 0 < γ₂) (hγ₂_lt : γ₂ < 1) (hγ_inc : 1 ≤ γ_inc)
    (hε_g : 0 < ε_g) (hε_H : 0 < ε_H)
    (hΔ_pos : ∀ k, 0 < Δ k) (hs_ball : ∀ k, ‖s k‖ ≤ Δ k)
    (hcauchy : ∀ k < N, c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) ≤
      f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k))
    (heigen : ∀ k < N, (∃ v : H, ‖v‖ = 1 ∧ ⟪B (x k) v, v⟫_ℝ < -ε_H) →
      c_e * ((1 / 2 : ℝ) * ε_H * Δ k ^ 2) ≤
        f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k))
    (haccept : ∀ k < N,
      (η₁ * (f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        x (k + 1) = x k + s k ∧ γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ_inc * Δ k) ∧
      (η₂ * (f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k)) ≤ f (x k) - f (x k + s k) →
        Δ k ≤ Δ (k + 1)) ∧
      (f (x k) - f (x k + s k) < η₁ * (f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k)) →
        x (k + 1) = x k ∧ γ₁ * Δ k ≤ Δ (k + 1) ∧ Δ (k + 1) ≤ γ₂ * Δ k))
    (hnot_sosp : ∀ k < N, ε_g < ‖g (x k)‖ ∨ ∃ v : H, ‖v‖ = 1 ∧ ⟪B (x k) v, v⟫_ℝ < -ε_H)
    (hlb : lb ≤ f (x N)) :
    let δ₀ := min (ε_g / M) (min (√(3 * (1 - η₂) * c_c * ε_g / L₂))
      (3 * (1 - η₂) * c_e * ε_H / L₂))
    let Δ_min := min (Δ 0) (γ₁ * δ₀)
    let d_min := η₁ * min ((c_c / 2) * ε_g * min Δ_min (ε_g / M)) ((c_e / 2) * ε_H * Δ_min ^ 2)
    let succ : ℕ → Bool := fun k ↦
      decide (η₁ * (f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k)) ≤ f (x k) - f (x k + s k))
    let nS := ((range N).filter fun k ↦ succ k = true).card
    let nU := ((range N).filter fun k ↦ succ k = false).card
    (∀ k ≤ N, Δ_min ≤ Δ k) ∧
      (nS : ℝ) ≤ (f (x 0) - lb) / d_min ∧
      (nU : ℝ) ≤ (Real.log (Δ 0 / Δ_min) + (nS : ℝ) * Real.log γ_inc) / Real.log (γ₂⁻¹) := by
  classical
  intro δ₀ Δ_min d_min succ nS nU
  have h1m : 0 < 1 - η₂ := sub_pos.mpr hη₂_lt
  have hδ₀_pos : 0 < δ₀ :=
    lt_min (div_pos hε_g hM) (lt_min (Real.sqrt_pos.mpr (by positivity)) (by positivity))
  have hΔ_min_pos : 0 < Δ_min := lt_min (hΔ_pos 0) (mul_pos hγ₁_pos hδ₀_pos)
  let pred : ℕ → ℝ := fun k ↦ f (x k) - trModel f (g (x k)) (B (x k)) (x k) (s k)
  let ared : ℕ → ℝ := fun k ↦ f (x k) - f (x k + s k)
  have hrem_cub (k : ℕ) : pred k - ared k ≤ (L₂ / 6) * Δ k ^ 3 := by
    have hmaj := (cubicNewton_model_majorization hf hg hB_lip le_rfl (x k) (s k)).1
    have h1 := (abs_le.mp hmaj).2
    have h2 : (L₂ / 6) * ‖s k‖ ^ 3 ≤ (L₂ / 6) * Δ k ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hs_ball k) 3) (by positivity)
    have heq : pred k - ared k =
        f (x k + s k) - (f (x k) + ⟪g (x k), s k⟫_ℝ + (1 / 2 : ℝ) * ⟪B (x k) (s k), s k⟫_ℝ) := by
      dsimp only [pred, ared, trModel]; ring
    rw [heq]; exact h1.trans h2
  have hvery : ∀ k < N, Δ k ≤ δ₀ → η₂ * pred k ≤ ared k := by
    intro k hk hΔ_le
    rcases hnot_sosp k hk with hg_gt | hneg_c
    · have hΔ_M : Δ k ≤ ‖g (x k)‖ / M :=
        hΔ_le.trans ((min_le_left _ _).trans (div_le_div_of_nonneg_right hg_gt.le hM.le))
      have hpred_ge : (c_c / 2) * ε_g * Δ k ≤ pred k := by
        have h1 := hcauchy k hk
        rw [min_eq_left hΔ_M] at h1
        have h2 : c_c * ((1 / 2 : ℝ) * ε_g * Δ k) ≤ c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * Δ k) := by
          gcongr; exact (hΔ_pos k).le
        linarith
      have hΔ_sq : Δ k ^ 2 ≤ 3 * (1 - η₂) * c_c * ε_g / L₂ := by
        have h := hΔ_le.trans ((min_le_right _ _).trans (min_le_left _ _))
        calc Δ k ^ 2 ≤ (√(3 * (1 - η₂) * c_c * ε_g / L₂)) ^ 2 :=
              pow_le_pow_left₀ (hΔ_pos k).le h 2
          _ = 3 * (1 - η₂) * c_c * ε_g / L₂ := Real.sq_sqrt (by positivity)
      have hcub_le : (L₂ / 6) * Δ k ^ 3 ≤ (1 - η₂) * pred k := by
        have h1 : (L₂ / 6) * Δ k ^ 2 ≤ (1 - η₂) * (c_c / 2) * ε_g := by
          have := mul_le_mul_of_nonneg_left hΔ_sq (by positivity : 0 ≤ L₂ / 6)
          have hsimp : (L₂ / 6) * (3 * (1 - η₂) * c_c * ε_g / L₂) = (1 - η₂) * (c_c / 2) * ε_g := by
            field_simp [hL₂.ne']; ring
          linarith
        calc (L₂ / 6) * Δ k ^ 3 = ((L₂ / 6) * Δ k ^ 2) * Δ k := by ring
          _ ≤ ((1 - η₂) * (c_c / 2) * ε_g) * Δ k :=
              mul_le_mul_of_nonneg_right h1 (hΔ_pos k).le
          _ = (1 - η₂) * ((c_c / 2) * ε_g * Δ k) := by ring
          _ ≤ (1 - η₂) * pred k := mul_le_mul_of_nonneg_left hpred_ge h1m.le
      linarith [hrem_cub k]
    · have hpred_ge : (c_e / 2) * ε_H * Δ k ^ 2 ≤ pred k := by
        have h1 := heigen k hk hneg_c; linarith
      have hΔ_H : Δ k ≤ 3 * (1 - η₂) * c_e * ε_H / L₂ :=
        hΔ_le.trans ((min_le_right _ _).trans (min_le_right _ _))
      have hcub_le : (L₂ / 6) * Δ k ^ 3 ≤ (1 - η₂) * pred k := by
        have h1 : (L₂ / 6) * Δ k ≤ (1 - η₂) * (c_e / 2) * ε_H := by
          have := mul_le_mul_of_nonneg_left hΔ_H (by positivity : 0 ≤ L₂ / 6)
          have hsimp : (L₂ / 6) * (3 * (1 - η₂) * c_e * ε_H / L₂) = (1 - η₂) * (c_e / 2) * ε_H := by
            field_simp [hL₂.ne']; ring
          linarith
        calc (L₂ / 6) * Δ k ^ 3 = ((L₂ / 6) * Δ k) * Δ k ^ 2 := by ring
          _ ≤ ((1 - η₂) * (c_e / 2) * ε_H) * Δ k ^ 2 :=
              mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
          _ = (1 - η₂) * ((c_e / 2) * ε_H * Δ k ^ 2) := by ring
          _ ≤ (1 - η₂) * pred k := mul_le_mul_of_nonneg_left hpred_ge h1m.le
      linarith [hrem_cub k]
  have hfloor : ∀ k ≤ N, Δ_min ≤ Δ k := by
    intro k; induction k with
    | zero => intro _; exact min_le_left _ _
    | succ m ih =>
      intro hm
      have hm_lt : m < N := Nat.lt_of_succ_le hm
      have ihm := ih (Nat.le_of_succ_le hm)
      by_cases hle : Δ m ≤ δ₀
      · exact ihm.trans ((haccept m hm_lt).2.1 (hvery m hm_lt hle))
      · have hgt : δ₀ < Δ m := lt_of_not_ge hle
        have hdrop : γ₁ * Δ m ≤ Δ (m + 1) := by
          by_cases hsc : η₁ * pred m ≤ ared m
          · exact ((haccept m hm_lt).1 hsc).2.1
          · exact ((haccept m hm_lt).2.2 (lt_of_not_ge hsc)).2.1
        exact (min_le_right _ _).trans ((mul_le_mul_of_nonneg_left hgt.le hγ₁_pos.le).trans hdrop)
  have hdec_step : ∀ k < N, (if succ k = true then d_min else 0) ≤ f (x k) - f (x (k + 1)) := by
    intro k hk
    by_cases hsc : η₁ * pred k ≤ ared k
    · have htrue : succ k = true := decide_eq_true hsc
      simp only [htrue, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).1 hsc
      rw [hx1]
      have hpred_min : min ((c_c / 2) * ε_g * min Δ_min (ε_g / M)) ((c_e / 2) * ε_H * Δ_min ^ 2) ≤
          pred k := by
        rcases hnot_sosp k hk with hg_gt | hneg_c
        · refine (min_le_left _ _).trans ?_
          have hmin_ge : min Δ_min (ε_g / M) ≤ min (Δ k) (‖g (x k)‖ / M) :=
            min_le_min (hfloor k hk.le) (div_le_div_of_nonneg_right hg_gt.le hM.le)
          have h1 := hcauchy k hk
          have h2 : c_c * ((1 / 2 : ℝ) * ε_g * min Δ_min (ε_g / M)) ≤
              c_c * ((1 / 2 : ℝ) * ‖g (x k)‖ * min (Δ k) (‖g (x k)‖ / M)) := by
            gcongr
          linarith
        · refine (min_le_right _ _).trans ?_
          have h1 := heigen k hk hneg_c
          have h2 : (c_e / 2) * ε_H * Δ_min ^ 2 ≤ c_e * ((1 / 2 : ℝ) * ε_H * Δ k ^ 2) := by
            have hsq : Δ_min ^ 2 ≤ Δ k ^ 2 := pow_le_pow_left₀ hΔ_min_pos.le (hfloor k hk.le) 2
            have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ (c_e / 2) * ε_H)
            linarith
          exact h2.trans h1
      exact (mul_le_mul_of_nonneg_left hpred_min hη₁_pos.le).trans hsc
    · have hfalse : succ k = false := decide_eq_false hsc
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      obtain ⟨hx1, _, _⟩ := (haccept k hk).2.2 (lt_of_not_ge hsc)
      rw [hx1, sub_self]
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (f (x k) - f (x (k + 1))) = f (x 0) - f (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum_S : (nS : ℝ) * d_min ≤ f (x 0) - lb := by
    calc (nS : ℝ) * d_min
        = ∑ k ∈ range N, (if succ k = true then d_min else 0) := by
          rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ range N, (f (x k) - f (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec_step k (Finset.mem_range.mp hk)
      _ = f (x 0) - f (x N) := hteles N
      _ ≤ f (x 0) - lb := by linarith
  have hd_pos : 0 < d_min := by
    have := lt_min hΔ_min_pos (div_pos hε_g hM)
    exact mul_pos hη₁_pos (lt_min (by positivity) (by positivity))
  have hS_bound : (nS : ℝ) ≤ (f (x 0) - lb) / d_min := (le_div_iff₀ hd_pos).mpr hsum_S
  have hU_bound := tr_unsuccessful_steps_le_log hγ₁_pos hγ₂_pos hγ₂_lt hγ_inc hΔ_pos hΔ_min_pos
    hfloor (fun k hk hs ↦ ((haccept k hk).1 (of_decide_eq_true hs)).2.2)
    (fun k hk hs ↦ ((haccept k hk).2.2 (lt_of_not_ge (of_decide_eq_false hs))).2.2)
  exact ⟨hfloor, hS_bound, hU_bound⟩

/-- **Exact trust-region subproblem second-order stationarity bound** `[conn2000]`:
if `s` satisfies the trust-region KKT conditions `g x + B x s + lam • s = 0`, `‖s‖ ≤ Δ`,
`lam ≥ 0`, and `∀ d, -(lam * ‖d‖²) ≤ ⟪B x d, d⟫` for an `L₂`-Lipschitz Hessian `B`, then:
`‖g (x + s)‖ ≤ (L₂ / 2) * Δ² + lam * Δ` and
`∀ d, -(L₂ * Δ + lam) * ‖d‖² ≤ ⟪B (x + s) d, d⟫`. -/
@[main_result, cite conn2000 "Theorem 7.2.1, exact trust-region subproblem optimality",
  convergence (problem := smoothOptimization) (algorithm := sufficientDecrease)
    (mode := lastIterate) (rate := "Exact trust-region second-order step bound")]
theorem trustRegion_exact_step_second_order_bound
    {g : H → H} {B : H → H →L[ℝ] H} {L₂ Δ lam : ℝ} {x s : H}
    (hg : ∀ z, HasFDerivAt g (B z) z) (hL₂ : 0 ≤ L₂)
    (hB_lip : ∀ u v, ‖B u - B v‖ ≤ L₂ * ‖u - v‖)
    (hs_ball : ‖s‖ ≤ Δ) (hlam : 0 ≤ lam)
    (hstat : g x + B x s + lam • s = 0)
    (hcurv : ∀ d : H, -(lam * ‖d‖ ^ 2) ≤ ⟪B x d, d⟫_ℝ) :
    ‖g (x + s)‖ ≤ (L₂ / 2) * Δ ^ 2 + lam * Δ ∧
      ∀ d : H, -(L₂ * Δ + lam) * ‖d‖ ^ 2 ≤ ⟪B (x + s) d, d⟫_ℝ := by
  have hjac := jacobian_lipschitz_taylor_bound hg hB_lip x (x + s)
  rw [add_sub_cancel_left] at hjac
  have hsplit : g (x + s) = (g (x + s) - g x - B x s) - lam • s := by
    calc g (x + s) = (g (x + s) - g x - B x s) + (g x + B x s) := by abel
      _ = (g (x + s) - g x - B x s) - lam • s := by
          rw [eq_neg_of_add_eq_zero_left hstat]; abel
  refine ⟨?_, fun d ↦ ?_⟩
  · rw [hsplit]
    calc ‖(g (x + s) - g x - B x s) - lam • s‖
        ≤ ‖g (x + s) - g x - B x s‖ + ‖lam • s‖ := norm_sub_le _ _
      _ ≤ (L₂ / 2) * ‖s‖ ^ 2 + lam * ‖s‖ := by
          gcongr; rw [norm_smul, Real.norm_of_nonneg hlam]
      _ ≤ (L₂ / 2) * Δ ^ 2 + lam * Δ := by
          have hs_sq : ‖s‖ ^ 2 ≤ Δ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hs_ball 2
          gcongr
  · have hB_diff : ‖B (x + s) - B x‖ ≤ L₂ * Δ :=
      (show ‖B (x + s) - B x‖ ≤ L₂ * ‖s‖ by
        simpa [add_sub_cancel_left] using hB_lip (x + s) x).trans
        (mul_le_mul_of_nonneg_left hs_ball hL₂)
    have hcd : |⟪(B (x + s) - B x) d, d⟫_ℝ| ≤ L₂ * Δ * ‖d‖ ^ 2 := by
      calc |⟪(B (x + s) - B x) d, d⟫_ℝ|
          ≤ ‖(B (x + s) - B x) d‖ * ‖d‖ := abs_real_inner_le_norm _ _
        _ ≤ (‖B (x + s) - B x‖ * ‖d‖) * ‖d‖ := by
            gcongr; exact (B (x + s) - B x).le_opNorm d
        _ ≤ ((L₂ * Δ) * ‖d‖) * ‖d‖ := by gcongr
        _ = L₂ * Δ * ‖d‖ ^ 2 := by ring
    have hlo := (abs_le.mp hcd).1
    rw [_root_.sub_apply, inner_sub_left] at hlo
    linarith [hcurv d]

end TrustRegionComplexity

end OptimizationDynamics.Nonconvex
