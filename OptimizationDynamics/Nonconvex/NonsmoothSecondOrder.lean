/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.TangentCone.Defs
import Mathlib.Analysis.Calculus.TangentCone.Seq
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import OptimizationDynamics.Nonconvex.SecondOrderStationarity

/-!
# Nonsmooth and Set-Constrained Second-Order Optimality Conditions (`6.02`)

Extends `SecondOrderStationarity` with parabolic second-order tangent sets and nonsmooth
directional second-order necessary and sufficient optimality conditions (`[bonnans2000]`,
`[penot1998]`):

1. **Second-order (parabolic) tangent set** (`secondOrderTangentSet S x d`):
   `w ∈ secondOrderTangentSet S x d` iff `x ∈ S` and there exist `t_n → 0⁺` and `w_n → w`
   with `x + t_n • d + (t_n² / 2) • w_n ∈ S`. Proves monotonicity and the exact tangent-cone
   inclusion `d ∈ posTangentConeAt S x`.
2. **Parabolic second-order necessary condition for nonsmooth objectives**
   (`nonsmooth_second_order_necessary_directional`): on any real normed space `E`, along any
   feasible parabolic curve `x + t_n d + (t_n² / 2) w_n ∈ S`, if `f` has nonnegative second-order
   directional difference quotient limit `q`, then `0 ≤ q`.
3. **General set-constrained `C²` second-order necessary condition on arbitrary real Hilbert
   spaces** (`set_constrained_second_order_necessary`): for ANY constraint set `S ⊆ H` (no
   convexity, closedness, LICQ, or finite dimension!), at a local minimum `x ∈ S`:
   - `0 ≤ ⟪g x, d⟫_ℝ` for all `d ∈ posTangentConeAt S x`, and
   - `0 ≤ ⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ` for every critical `d` (`⟪g x, d⟫_ℝ = 0`) and every
     `w ∈ secondOrderTangentSet S x d`.
4. **Finite-maximum nonsmooth second-order necessary condition**
   (`finite_max_second_order_necessary`): for `Φ x = sup_{i ∈ I} f_i x` of `C²` functions on an
   arbitrary real Hilbert space `H` over any set `S ⊆ H`, every critical direction `d` and
   `w ∈ secondOrderTangentSet S x d` admits an active index `i` with `⟪g_i x, d⟫_ℝ = 0` and
   `0 ≤ ⟪g_i x, w⟫_ℝ + ⟪B_i x d, d⟫_ℝ`.
5. **Nonsmooth/set-constrained strict-saddle non-minimality**
   (`set_constrained_strict_saddle_not_min`): if some `d` with `⟪g x, d⟫_ℝ = 0` and
   `w ∈ secondOrderTangentSet S x d` satisfy `⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ < 0`, then `x` is
   strictly NOT a local minimizer on `S`.
6. **Convex-set second-order sufficient condition with local quadratic growth**
   (`convex_set_second_order_sufficient`): on any finite-dimensional real Hilbert space `H`
   (where compactness of the unit sphere is essential), if `S` is convex, `x ∈ S`,
   `∀ y ∈ S, 0 ≤ ⟪g x, y - x⟫_ℝ`, and `0 < ⟪B x d, d⟫_ℝ` for every nonzero critical tangent
   direction `d ∈ posTangentConeAt S x`, then `x` satisfies strict local quadratic growth
   `∃ α > 0, ∃ δ > 0, ∀ y ∈ S, ‖y - x‖ < δ → f x + (α / 2) * ‖y - x‖ ^ 2 ≤ f y`.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics.Nonconvex

section ParabolicTangents

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Second-order (parabolic) tangent set `T²_S(x, d)` of `S ⊆ E` at `x ∈ S` along `d`:
`w ∈ secondOrderTangentSet S x d` iff there exist `t_n → 0⁺` and `w_n → w` such that
`x + t_n • d + (t_n ^ 2 / 2) • w_n ∈ S` for all `n`. -/
def secondOrderTangentSet (S : Set E) (x d : E) : Set E :=
  {w | x ∈ S ∧ ∃ (t : ℕ → ℝ) (wn : ℕ → E),
    (∀ n, 0 < t n) ∧ Tendsto t atTop (𝓝 0) ∧ Tendsto wn atTop (𝓝 w) ∧
    ∀ n, x + t n • d + (t n ^ 2 / 2) • wn n ∈ S}

/-- Any direction `d` admitting a second-order tangent vector belongs to `posTangentConeAt S x`. -/
lemma mem_posTangentConeAt_of_secondOrderTangent {S : Set E} {x d w : E}
    (hw : w ∈ secondOrderTangentSet S x d) : d ∈ posTangentConeAt S x := by
  obtain ⟨_, t, wn, ht_pos, ht0, hwn, hmem⟩ := hw
  refine mem_tangentConeAt_of_seq atTop
    (fun n ↦ (⟨(t n)⁻¹, inv_nonneg.mpr (ht_pos n).le⟩ : ℝ≥0))
    (fun n ↦ t n • d + (t n ^ 2 / 2) • wn n) ?_ ?_ ?_
  · refine Tendsto.congr (fun n ↦ ?_)
      (((ht0.smul_const d).add (((ht0.pow 2).div_const 2).smul hwn)).trans_eq (by simp))
    rfl
  · filter_upwards with n
    simpa [add_assoc] using hmem n
  · refine Tendsto.congr (fun n ↦ ?_) ((tendsto_const_nhds (x := d)).add
      ((ht0.div_const 2).smul hwn) |>.trans_eq (by simp))
    have htne : t n ≠ 0 := (ht_pos n).ne'
    symm
    change (t n)⁻¹ • (t n • d + (t n ^ 2 / 2) • wn n) = _
    simp only [smul_add, smul_smul, inv_mul_cancel₀ htne, one_smul]
    congr 2; field_simp [htne]

/-- **Parabolic second-order necessary condition for nonsmooth functions** `[penot1998]`:
on an arbitrary real normed space `E`, if `x ∈ S` is a local minimizer of `f : E → ℝ` on `S`,
`w ∈ secondOrderTangentSet S x d` with witnessing sequence `(t, wn)`, and the parabolic
second-order difference quotient `(f (x + t n • d + (t n ^ 2 / 2) • wn n) - f x) / (t n ^ 2 / 2)`
converges to `q`, then `0 ≤ q`.
This statement differs from `[penot1998]` by working with arbitrary sequential parabolic
difference quotients on general real normed spaces without finite dimensionality. -/
@[main_result, cite penot1998 "Proposition 3.1, parabolic second-order necessary condition"
  (relation := adapted)]
theorem nonsmooth_second_order_necessary_directional {f : E → ℝ} {S : Set E} {x d w : E}
    {q : ℝ} (hmin : IsLocalMinOn f S x)
    (t : ℕ → ℝ) (wn : ℕ → E)
    (_ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hwn : Tendsto wn atTop (𝓝 w))
    (hmem : ∀ n, x + t n • d + (t n ^ 2 / 2) • wn n ∈ S)
    (hlim : Tendsto (fun n ↦ (f (x + t n • d + (t n ^ 2 / 2) • wn n) - f x) / (t n ^ 2 / 2))
      atTop (𝓝 q)) :
    0 ≤ q := by
  have hcurve : Tendsto (fun n ↦ x + t n • d + (t n ^ 2 / 2) • wn n) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n ↦ t n • d) atTop (𝓝 0) := by
      simpa only [zero_smul] using ht0.smul_const d
    have h2 : Tendsto (fun n ↦ (t n ^ 2 / 2) • wn n) atTop (𝓝 0) := by
      have ht2 : Tendsto (fun n ↦ t n ^ 2 / 2) atTop (𝓝 0) := by
        simpa using (ht0.pow 2).div_const 2
      simpa only [zero_smul] using ht2.smul hwn
    simpa only [add_zero] using (tendsto_const_nhds.add h1).add h2
  rw [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] at hmin
  have hev : ∀ᶠ n in atTop,
      0 ≤ (f (x + t n • d + (t n ^ 2 / 2) • wn n) - f x) / (t n ^ 2 / 2) :=
    (hcurve.eventually hmin).mono fun n hn ↦
      div_nonneg (sub_nonneg.mpr (hn (hmem n))) (div_nonneg (sq_nonneg _) (by norm_num))
  exact ge_of_tendsto hlim hev

end ParabolicTangents

section SetConstrainedHilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Private helper: parabolic Taylor expansion of a `C²` function along
`x + t n • d + (t n ^ 2 / 2) • wn n`. -/
private lemma parabolic_taylor_limit {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {x d w : H} {t : ℕ → ℝ} {wn : ℕ → H}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hB_cont : ContinuousAt B x)
    (ht_pos : ∀ n, 0 < t n) (ht0 : Tendsto t atTop (𝓝 0)) (hwn : Tendsto wn atTop (𝓝 w)) :
    Tendsto (fun n ↦
      (f (x + t n • d + (t n ^ 2 / 2) • wn n) - f x - t n * ⟪g x, d⟫_ℝ) / (t n ^ 2 / 2))
      atTop (𝓝 (⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ)) := by
  let s : ℕ → H := fun n ↦ t n • d + (t n ^ 2 / 2) • wn n
  have hs_eq : ∀ n, x + t n • d + (t n ^ 2 / 2) • wn n = x + s n := fun n ↦ by dsimp [s]; abel
  have hs_div : Tendsto (fun n ↦ (t n)⁻¹ • s n) atTop (𝓝 d) := by
    have heq : (fun n ↦ (t n)⁻¹ • s n) = fun n ↦ d + (t n / 2) • wn n := by
      ext n; dsimp only [s]
      have htne : t n ≠ 0 := (ht_pos n).ne'
      simp only [smul_add, smul_smul, inv_mul_cancel₀ htne, one_smul]
      congr 2; field_simp [htne]
    rw [heq]
    have h0 : Tendsto (fun n ↦ (t n / 2) • wn n) atTop (𝓝 0) := by
      simpa [zero_div, zero_smul] using (ht0.div_const 2).smul hwn
    simpa only [add_zero] using tendsto_const_nhds.add h0
  have hs_norm : Tendsto (fun n ↦ ‖s n‖) atTop (𝓝 0) := by
    have h1 := ht0.mul hs_div.norm
    rw [zero_mul] at h1
    refine h1.congr fun n ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le),
      ← mul_assoc, mul_inv_cancel₀ (ht_pos n).ne', one_mul]
  have hB_err : ∀ ε > 0, ∀ᶠ n in atTop,
      |f (x + s n) - f x - ⟪g x, s n⟫_ℝ - (1 / 2 : ℝ) * ⟪B x (s n), s n⟫_ℝ| ≤
        (ε / 2) * ‖s n‖ ^ 2 := by
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hB_cont (ε / 2) (half_pos hε)
    have hev_ball : ∀ᶠ n in atTop, ‖s n‖ < δ := by
      simpa [Real.dist_eq] using (tendsto_order.mp hs_norm).2 δ hδ_pos
    filter_upwards [hev_ball] with n hn
    have hcurv_hi : ∀ τ ∈ Icc (0 : ℝ) 1,
        ⟪B (x + τ • s n) (s n), s n⟫_ℝ ≤ ⟪B x (s n), s n⟫_ℝ + ε * ‖s n‖ ^ 2 := by
      intro τ hτ
      have hdist : dist (x + τ • s n) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hn
      have hBn : ‖B (x + τ • s n) - B x‖ < ε := by
        rw [← dist_eq_norm]; exact (hδ hdist).trans (half_lt_self hε)
      have hcd : |⟪(B (x + τ • s n) - B x) (s n), s n⟫_ℝ| ≤ ε * ‖s n‖ ^ 2 := by
        calc |⟪(B (x + τ • s n) - B x) (s n), s n⟫_ℝ|
            ≤ ‖(B (x + τ • s n) - B x) (s n)‖ * ‖s n‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖B (x + τ • s n) - B x‖ * ‖s n‖) * ‖s n‖ := by
              gcongr; exact (B (x + τ • s n) - B x).le_opNorm _
          _ ≤ (ε * ‖s n‖) * ‖s n‖ := by gcongr
          _ = ε * ‖s n‖ ^ 2 := by ring
      have hhi := (abs_le.mp hcd).2
      rw [_root_.sub_apply, inner_sub_left] at hhi
      linarith
    have hcurv_lo : ∀ τ ∈ Icc (0 : ℝ) 1,
        ⟪B x (s n), s n⟫_ℝ - ε * ‖s n‖ ^ 2 ≤ ⟪B (x + τ • s n) (s n), s n⟫_ℝ := by
      intro τ hτ
      have hdist : dist (x + τ • s n) x < δ := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hn
      have hBn : ‖B (x + τ • s n) - B x‖ < ε := by
        rw [← dist_eq_norm]; exact (hδ hdist).trans (half_lt_self hε)
      have hcd : |⟪(B (x + τ • s n) - B x) (s n), s n⟫_ℝ| ≤ ε * ‖s n‖ ^ 2 := by
        calc |⟪(B (x + τ • s n) - B x) (s n), s n⟫_ℝ|
            ≤ ‖(B (x + τ • s n) - B x) (s n)‖ * ‖s n‖ := abs_real_inner_le_norm _ _
          _ ≤ (‖B (x + τ • s n) - B x‖ * ‖s n‖) * ‖s n‖ := by
              gcongr; exact (B (x + τ • s n) - B x).le_opNorm _
          _ ≤ (ε * ‖s n‖) * ‖s n‖ := by gcongr
          _ = ε * ‖s n‖ ^ 2 := by ring
      have hlo := (abs_le.mp hcd).1
      rw [_root_.sub_apply, inner_sub_left] at hlo
      linarith
    have hup := taylor_second_order_upper (f := f) (g := g) (B := B) zero_le_one
      (fun τ _ ↦ hf _) (fun τ _ ↦ hg _) hcurv_hi
    have hlo := taylor_second_order_lower (f := f) (g := g) (B := B) zero_le_one
      (fun τ _ ↦ hf _) (fun τ _ ↦ hg _) hcurv_lo
    simp only [one_smul, one_mul, one_pow, mul_one] at hup hlo
    rw [abs_le]
    constructor <;> linarith
  have hmain_lim : Tendsto (fun n ↦ ⟪g x, wn n⟫_ℝ + ⟪B x ((t n)⁻¹ • s n), (t n)⁻¹ • s n⟫_ℝ)
      atTop (𝓝 (⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ)) := by
    have h1 : Tendsto (fun n ↦ ⟪g x, wn n⟫_ℝ) atTop (𝓝 ⟪g x, w⟫_ℝ) :=
      Filter.Tendsto.inner tendsto_const_nhds hwn
    have h2 : Tendsto (fun n ↦ ⟪B x ((t n)⁻¹ • s n), (t n)⁻¹ • s n⟫_ℝ) atTop (𝓝 ⟪B x d, d⟫_ℝ) :=
      Filter.Tendsto.inner ((B x).continuous.continuousAt.tendsto.comp hs_div) hs_div
    exact h1.add h2
  have hrem_lim : Tendsto (fun n ↦
      (f (x + s n) - f x - ⟪g x, s n⟫_ℝ - (1 / 2 : ℝ) * ⟪B x (s n), s n⟫_ℝ) / (t n ^ 2 / 2))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro η hη
    have hdsq_pos : 0 < ‖d‖ ^ 2 + 1 := by positivity
    set ε : ℝ := η / (‖d‖ ^ 2 + 1)
    have hε : 0 < ε := div_pos hη hdsq_pos
    have hsn_sq : Tendsto (fun n ↦ ‖(t n)⁻¹ • s n‖ ^ 2) atTop (𝓝 (‖d‖ ^ 2)) := hs_div.norm.pow 2
    have hsn_bd : ∀ᶠ n in atTop, ‖(t n)⁻¹ • s n‖ ^ 2 < ‖d‖ ^ 2 + 1 :=
      (tendsto_order.mp hsn_sq).2 (‖d‖ ^ 2 + 1) (by linarith)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hB_err ε hε).and hsn_bd)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨h1, h2⟩ := hN n hn
    have htn2_pos : 0 < t n ^ 2 / 2 := div_pos (sq_pos_of_pos (ht_pos n)) (by norm_num)
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos htn2_pos]
    have hratio : ‖s n‖ ^ 2 / (t n ^ 2 / 2) = 2 * ‖(t n)⁻¹ • s n‖ ^ 2 := by
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (ht_pos n).le), mul_pow, inv_pow]
      field_simp [(ht_pos n).ne']
    calc |f (x + s n) - f x - ⟪g x, s n⟫_ℝ - (1 / 2 : ℝ) * ⟪B x (s n), s n⟫_ℝ| / (t n ^ 2 / 2)
        ≤ ((ε / 2) * ‖s n‖ ^ 2) / (t n ^ 2 / 2) := div_le_div_of_nonneg_right h1 htn2_pos.le
      _ = (ε / 2) * (‖s n‖ ^ 2 / (t n ^ 2 / 2)) := by ring
      _ = ε * ‖(t n)⁻¹ • s n‖ ^ 2 := by rw [hratio]; ring
      _ < ε * (‖d‖ ^ 2 + 1) := mul_lt_mul_of_pos_left h2 hε
      _ = η := div_mul_cancel₀ η hdsq_pos.ne'
  have h0_sum : Tendsto (fun n ↦
      (⟪g x, wn n⟫_ℝ + ⟪B x ((t n)⁻¹ • s n), (t n)⁻¹ • s n⟫_ℝ) +
        (f (x + s n) - f x - ⟪g x, s n⟫_ℝ - (1 / 2 : ℝ) * ⟪B x (s n), s n⟫_ℝ) / (t n ^ 2 / 2))
      atTop (𝓝 (⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ)) := by
    simpa only [add_zero] using Filter.Tendsto.add hmain_lim hrem_lim
  refine h0_sum.congr fun n ↦ ?_
  rw [hs_eq n]
  have htne : t n ≠ 0 := (ht_pos n).ne'
  have hgs : ⟪g x, s n⟫_ℝ = t n * ⟪g x, d⟫_ℝ + (t n ^ 2 / 2) * ⟪g x, wn n⟫_ℝ := by
    dsimp only [s]; rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
  have hBs : ⟪B x ((t n)⁻¹ • s n), (t n)⁻¹ • s n⟫_ℝ =
      (1 / t n ^ 2) * ⟪B x (s n), s n⟫_ℝ := by
    rw [map_smul, real_inner_smul_left, real_inner_smul_right]
    field_simp [htne]
  rw [hgs, hBs]
  field_simp [htne]
  ring

/-- **Set-constrained `C²` second-order necessary optimality condition on arbitrary real Hilbert
spaces** `[bonnans2000]`: for ANY set `S ⊆ H` (no convexity, closedness, LICQ, or finite
dimension!), if `f : H → ℝ` is `C²` at `x ∈ S` (with `B` continuous at `x`) and `x` is a local
minimizer of `f` on `S`, then:
1. `0 ≤ ⟪g x, d⟫_ℝ` for every `d ∈ posTangentConeAt S x`, and
2. `0 ≤ ⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ` for every critical direction `d` with `⟪g x, d⟫_ℝ = 0` and
   every second-order tangent vector `w ∈ secondOrderTangentSet S x d`.
This statement differs from `[bonnans2000]` by dropping completeness, closedness, and finite
dimensionality via direct parabolic Taylor expansion. -/
@[main_result, cite bonnans2000 "Proposition 3.44, set-constrained second-order necessary"
  (relation := adapted)]
theorem set_constrained_second_order_necessary {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {S : Set H} {x : H}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hB_cont : ContinuousAt B x)
    (hmin : IsLocalMinOn f S x) :
    (∀ d ∈ posTangentConeAt S x, 0 ≤ ⟪g x, d⟫_ℝ) ∧
      ∀ d w, ⟪g x, d⟫_ℝ = 0 → w ∈ secondOrderTangentSet S x d →
        0 ≤ ⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ := by
  refine ⟨fun d hd ↦ ?_, fun d w hcrit hw ↦ ?_⟩
  · obtain ⟨c, y, hc_lim, hyS, hcy⟩ := mem_tangentConeAt_iff_exists_seq.mp hd
    have hy0 : Tendsto y atTop (𝓝 0) := hc_lim
    have hcurve : Tendsto (fun n ↦ x + y n) atTop (𝓝 x) := by
      simpa only [add_zero] using tendsto_const_nhds.add hy0
    have hdiff_lim : Tendsto (fun n ↦ (c n : ℝ) * (f (x + y n) - f x)) atTop (𝓝 ⟪g x, d⟫_ℝ) := by
      have hf_o := (hasFDerivAt_iff_isLittleO.mp (hf x))
      have hlin : Tendsto (fun n ↦ (c n : ℝ) * ⟪g x, y n⟫_ℝ) atTop (𝓝 ⟪g x, d⟫_ℝ) := by
        have h1 : Tendsto (fun n ↦ ⟪g x, c n • y n⟫_ℝ) atTop (𝓝 ⟪g x, d⟫_ℝ) :=
          Filter.Tendsto.inner (𝕜 := ℝ) (E := H) tendsto_const_nhds hcy
        refine h1.congr fun n ↦ by
          change ⟪g x, (c n : ℝ) • y n⟫_ℝ = _
          rw [real_inner_smul_right]
      have hrem : Tendsto (fun n ↦ (c n : ℝ) * (f (x + y n) - f x - ⟪g x, y n⟫_ℝ))
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hds : 0 < ‖d‖ + 1 := by positivity
        set η : ℝ := ε / (‖d‖ + 1)
        have hη : 0 < η := div_pos hε hds
        have ho := Asymptotics.isLittleO_iff.mp hf_o hη
        have hcy_bd : ∀ᶠ n in atTop, ‖c n • y n‖ < ‖d‖ + 1 :=
          (tendsto_order.mp hcy.norm).2 (‖d‖ + 1) (by linarith)
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ((hcurve.eventually ho).and hcy_bd)
        refine ⟨N, fun n hn ↦ ?_⟩
        obtain ⟨h1, h2⟩ := hN n hn
        rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg (NNReal.coe_nonneg (c n))]
        have hf_bd : |f (x + y n) - f x - ⟪g x, y n⟫_ℝ| ≤ η * ‖y n‖ := by
          simpa [Real.norm_eq_abs, innerSL_apply_apply, add_sub_cancel_left] using h1
        calc (c n : ℝ) * |f (x + y n) - f x - ⟪g x, y n⟫_ℝ|
            ≤ (c n : ℝ) * (η * ‖y n‖) := mul_le_mul_of_nonneg_left hf_bd (NNReal.coe_nonneg _)
          _ = η * ‖c n • y n‖ := by
              change _ = η * ‖(c n : ℝ) • y n‖
              rw [norm_smul, Real.norm_of_nonneg (NNReal.coe_nonneg _)]; ring
          _ < η * (‖d‖ + 1) := mul_lt_mul_of_pos_left h2 hη
          _ = ε := div_mul_cancel₀ ε hds.ne'
      have hadd := Filter.Tendsto.add hlin hrem
      rw [add_zero] at hadd
      exact hadd.congr fun n ↦ by ring
    have hmin' : ∀ᶠ y in 𝓝 x, y ∈ S → f x ≤ f y := by
      simpa only [IsLocalMinOn, IsMinFilter, eventually_nhdsWithin_iff] using hmin
    have hnn : ∀ᶠ n in atTop, 0 ≤ (c n : ℝ) * (f (x + y n) - f x) :=
      ((hcurve.eventually hmin').and hyS).mono fun n ⟨hn, hS⟩ ↦
        mul_nonneg (NNReal.coe_nonneg _) (sub_nonneg.mpr (hn hS))
    exact ge_of_tendsto hdiff_lim hnn
  · obtain ⟨_, t, wn, ht_pos, ht0, hwn, hmem⟩ := hw
    have hlim := parabolic_taylor_limit (d := d) hf hg hB_cont ht_pos ht0 hwn
    simp only [hcrit, mul_zero, sub_zero] at hlim
    exact nonsmooth_second_order_necessary_directional hmin t wn ht_pos ht0 hwn hmem hlim

/-- **Finite-maximum nonsmooth second-order necessary condition** `[bonnans2000]`:
for `Φ x = sup_{i ∈ I} f_i x` of a nonempty finite family of `C²` functions on an arbitrary real
Hilbert space `H` over any set `S ⊆ H`, at a local minimum `x ∈ S`, for every critical direction
`d` (meaning `∀ i ∈ active, ⟪g i x, d⟫_ℝ ≤ 0` and `∃ i ∈ active, ⟪g i x, d⟫_ℝ = 0`) and every
`w ∈ secondOrderTangentSet S x d`, there exists an active index `i` with `⟪g i x, d⟫_ℝ = 0` and
`0 ≤ ⟪g i x, w⟫_ℝ + ⟪B i x d, d⟫_ℝ`.
This statement differs from `[bonnans2000]` by stating the exact sequential parabolic condition
for finite-maximum objectives on arbitrary real Hilbert spaces. -/
@[main_result, cite bonnans2000 "Section 3.4, finite-max second-order necessary condition"
  (relation := adapted)]
theorem finite_max_second_order_necessary {ι : Type*} (I : Finset ι)
    {f : ι → H → ℝ} {g : ι → H → H} {B : ι → H → H →L[ℝ] H}
    {S : Set H} {x d w : H}
    (hf : ∀ i ∈ I, ∀ z, HasFDerivAt (f i) (innerSL ℝ (g i z)) z)
    (hg : ∀ i ∈ I, ∀ z, HasFDerivAt (g i) (B i z) z)
    (hB_cont : ∀ i ∈ I, ContinuousAt (B i) x)
    (hmax_min : ∀ᶠ y in 𝓝[S] x, ∃ i ∈ I, ∀ j ∈ I, f j x ≤ f i y)
    (hcrit_le : ∀ i ∈ I, ⟪g i x, d⟫_ℝ ≤ 0)
    (hw : w ∈ secondOrderTangentSet S x d) :
    ∃ i ∈ I, ⟪g i x, d⟫_ℝ = 0 ∧ 0 ≤ ⟪g i x, w⟫_ℝ + ⟪B i x d, d⟫_ℝ := by
  obtain ⟨_, t, wn, ht_pos, ht0, hwn, hmem⟩ := hw
  have hcurve : Tendsto (fun n ↦ x + t n • d + (t n ^ 2 / 2) • wn n) atTop (𝓝 x) := by
    have h1 : Tendsto (fun n ↦ t n • d) atTop (𝓝 0) := by
      simpa only [zero_smul] using ht0.smul_const d
    have h2 : Tendsto (fun n ↦ (t n ^ 2 / 2) • wn n) atTop (𝓝 0) := by
      simpa [zero_div, zero_smul] using ((ht0.pow 2).div_const 2).smul hwn
    simpa only [add_zero] using (tendsto_const_nhds.add h1).add h2
  rw [eventually_nhdsWithin_iff] at hmax_min
  have hev : ∀ᶠ n in atTop, ∃ i ∈ I,
      0 ≤ (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) :=
    (hcurve.eventually hmax_min).mono fun n hn ↦ by
      obtain ⟨i, hiI, hge⟩ := hn (hmem n)
      exact ⟨i, hiI, div_nonneg (sub_nonneg.mpr (hge i hiI))
        (div_nonneg (sq_nonneg _) (by norm_num))⟩
  have hinf : ∃ i ∈ I, ∃ᶠ n in atTop,
      0 ≤ (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) := by
    by_contra hno
    push Not at hno
    have hall : ∀ᶠ n in atTop, ∀ i ∈ I,
        (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) < 0 := by
      classical
      have aux : ∀ J : Finset ι,
          (∀ i ∈ J, ∀ᶠ n in atTop,
            (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) < 0) →
          ∀ᶠ n in atTop, ∀ i ∈ J,
            (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) < 0 := by
        intro J
        induction J using Finset.induction_on with
        | empty => intro _; exact Eventually.of_forall fun _ _ h ↦ absurd h (Finset.notMem_empty _)
        | @insert a s _ ih =>
          intro hJ
          have h1 := hJ a (Finset.mem_insert_self a s)
          have h2 := ih fun i hi ↦ hJ i (Finset.mem_insert_of_mem hi)
          exact (h1.and h2).mono fun n ⟨ha1, hs1⟩ i hi ↦ by
            rcases Finset.mem_insert.mp hi with rfl | hmem_s
            · exact ha1
            · exact hs1 i hmem_s
      exact aux I hno
    obtain ⟨n, h1, h2⟩ := (hev.and hall).exists
    obtain ⟨i, hiI, hge⟩ := h1
    linarith [h2 i hiI]
  obtain ⟨i, hiI, hfreq⟩ := hinf
  have hlim := parabolic_taylor_limit (d := d) (hf i hiI) (hg i hiI) (hB_cont i hiI) ht_pos ht0 hwn
  have hgd0 : ⟪g i x, d⟫_ℝ = 0 := by
    refine le_antisymm (hcrit_le i hiI) ?_
    by_contra hneg
    push Not at hneg
    have hneg_lim : Tendsto (fun n ↦
        (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / t n) atTop (𝓝 ⟪g i x, d⟫_ℝ) := by
      have h1 := hlim.mul (ht0.div_const 2)
      rw [zero_div, mul_zero] at h1
      have h2 := h1.add (tendsto_const_nhds (x := ⟪g i x, d⟫_ℝ))
      rw [zero_add] at h2
      refine h2.congr fun n ↦ ?_
      field_simp [(ht_pos n).ne']
      ring
    have hev_neg : ∀ᶠ n in atTop,
        (f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x) / (t n ^ 2 / 2) < 0 :=
      ((tendsto_order.mp hneg_lim).2 0 hneg).mono fun n hn ↦ by
        have h1 : f i (x + t n • d + (t n ^ 2 / 2) • wn n) - f i x < 0 := by
          have := (div_lt_iff₀ (ht_pos n)).mp hn; linarith
        exact div_neg_of_neg_of_pos h1 (by positivity [ht_pos n])
    exact hfreq.and_eventually hev_neg |>.exists.elim fun _ ⟨h1, h2⟩ ↦ by linarith
  simp only [hgd0, mul_zero, sub_zero] at hlim
  have hq_nn : 0 ≤ ⟪g i x, w⟫_ℝ + ⟪B i x d, d⟫_ℝ := by
    by_contra hneg
    push Not at hneg
    have hev_neg := (tendsto_order.mp hlim).2 0 hneg
    exact hfreq.and_eventually hev_neg |>.exists.elim fun _ ⟨h1, h2⟩ ↦ by linarith
  exact ⟨i, hiI, hgd0, hq_nn⟩

/-- **Set-constrained strict-saddle non-minimality** `[bonnans2000]`:
on an arbitrary real Hilbert space `H`, if `x ∈ S` admits a critical direction `d`
(`⟪g x, d⟫_ℝ = 0`) and a second-order tangent vector `w ∈ secondOrderTangentSet S x d` with
strictly negative parabolic curvature `⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ < 0`, then `x` is NOT a local
minimizer of `f` on `S`.
This statement differs from `[bonnans2000]` by packaging the direct contrapositive for arbitrary
(possibly nonconvex or infinite-dimensional) constraint sets `S`. -/
@[main_result, cite bonnans2000 "Proposition 3.44, parabolic strict-saddle descent"
  (relation := adapted)]
theorem set_constrained_strict_saddle_not_min {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H}
    {S : Set H} {x d w : H}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hB_cont : ContinuousAt B x)
    (hcrit : ⟪g x, d⟫_ℝ = 0)
    (hw : w ∈ secondOrderTangentSet S x d)
    (hneg : ⟪g x, w⟫_ℝ + ⟪B x d, d⟫_ℝ < 0) :
    ¬ IsLocalMinOn f S x := by
  intro hmin
  have hge := (set_constrained_second_order_necessary hf hg hB_cont hmin).2 d w hcrit hw
  linarith

/-- **Convex-set second-order sufficient condition with local quadratic growth** `[bonnans2000]`:
on any finite-dimensional real Hilbert space `H` (where unit-sphere compactness is essential),
if `S ⊆ H` is convex, `f : H → ℝ` is `C²` with `B` continuous at `x ∈ S`, `x` is first-order
stationary (`∀ y ∈ S, 0 ≤ ⟪g x, y - x⟫_ℝ`), and `0 < ⟪B x d, d⟫_ℝ` for every nonzero critical
tangent direction `d ∈ posTangentConeAt S x` (`⟪g x, d⟫_ℝ = 0`), then `x` is a strict local
minimizer with quadratic growth:
`∃ α > 0, ∃ δ > 0, ∀ y ∈ S, ‖y - x‖ < δ → f x + (α / 2) * ‖y - x‖ ^ 2 ≤ f y`.
This statement differs from `[bonnans2000]` by stating the exact quadratic growth sufficiency
for arbitrary convex constraint sets `S` without requiring polyhedrality or KKT multipliers. -/
@[main_result, cite bonnans2000 "Theorem 3.62, convex-set second-order sufficiency"
  (relation := adapted)]
theorem convex_set_second_order_sufficient [FiniteDimensional ℝ H]
    {f : H → ℝ} {g : H → H} {B : H → H →L[ℝ] H} {S : Set H} {x : H}
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hg : ∀ z, HasFDerivAt g (B z) z)
    (hB_cont : ContinuousAt B x)
    (_hx : x ∈ S)
    (hstat : ∀ y ∈ S, 0 ≤ ⟪g x, y - x⟫_ℝ)
    (hpos : ∀ d ∈ posTangentConeAt S x, d ≠ 0 → ⟪g x, d⟫_ℝ = 0 → 0 < ⟪B x d, d⟫_ℝ) :
    ∃ α > 0, ∃ δ > 0, ∀ y ∈ S, ‖y - x‖ < δ → f x + (α / 2) * ‖y - x‖ ^ 2 ≤ f y := by
  by_contra hno
  push Not at hno
  have hseq : ∀ n : ℕ, ∃ y ∈ S, ‖y - x‖ < 1 / ((n : ℝ) + 1) ∧
      f y < f x + ((1 / ((n : ℝ) + 1)) / 2) * ‖y - x‖ ^ 2 :=
    fun n ↦ hno (1 / ((n : ℝ) + 1)) (by positivity) (1 / ((n : ℝ) + 1)) (by positivity)
  choose y hyS hy_norm hy_lt using hseq
  have hy_ne : ∀ n : ℕ, y n ≠ x := fun n heq ↦ by
    have := hy_lt n; rw [heq] at this; simp at this
  let u : ℕ → H := fun n ↦ (‖y n - x‖)⁻¹ • (y n - x)
  have hu_norm : ∀ n : ℕ, ‖u n‖ = 1 := fun n ↦ by
    dsimp only [u]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hy_ne n)))]
  have hcomp : IsCompact (Metric.sphere (0 : H) 1) := isCompact_sphere 0 1
  obtain ⟨d, hd_sph, φ, hφ_mono, hφ_lim⟩ :=
    hcomp.tendsto_subseq fun n ↦ by simpa [Metric.mem_sphere, dist_zero_right] using hu_norm n
  have hd_norm : ‖d‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hd_sph
  have hd_ne : d ≠ 0 := by intro h0; rw [h0, norm_zero] at hd_norm; norm_num at hd_norm
  have hyn_lim : Tendsto (fun k ↦ y (φ k) - x) atTop (𝓝 0) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h0 : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    exact squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun k ↦ by simpa only [sub_zero] using (hy_norm (φ k)).le) h0
  have hd_tan : d ∈ posTangentConeAt S x := by
    refine mem_tangentConeAt_of_seq atTop
      (fun k ↦ (⟨(‖y (φ k) - x‖)⁻¹, inv_nonneg.mpr (norm_nonneg _)⟩ : ℝ≥0))
      (fun k ↦ y (φ k) - x) hyn_lim ?_ hφ_lim
    filter_upwards with k
    simpa only [add_sub_cancel] using hyS (φ k)
  have hgd_nn : 0 ≤ ⟪g x, d⟫_ℝ := by
    have hlim : Tendsto (fun k ↦ ⟪g x, u (φ k)⟫_ℝ) atTop (𝓝 ⟪g x, d⟫_ℝ) :=
      tendsto_const_nhds.inner hφ_lim
    refine ge_of_tendsto' hlim fun k ↦ ?_
    dsimp only [u]; rw [real_inner_smul_right]
    exact mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (hstat (y (φ k)) (hyS (φ k)))
  have hgd_le : ⟪g x, d⟫_ℝ ≤ 0 := by
    have hlim : Tendsto (fun k ↦ (f (y (φ k)) - f x) / ‖y (φ k) - x‖) atTop (𝓝 ⟪g x, d⟫_ℝ) := by
      have hf_o := Asymptotics.isLittleO_iff.mp (hasFDerivAt_iff_isLittleO.mp (hf x))
      have h1 : Tendsto (fun k ↦ ⟪g x, u (φ k)⟫_ℝ) atTop (𝓝 ⟪g x, d⟫_ℝ) :=
        tendsto_const_nhds.inner hφ_lim
      have h2 : Tendsto (fun k ↦ (f (y (φ k)) - f x - ⟪g x, y (φ k) - x⟫_ℝ) / ‖y (φ k) - x‖)
          atTop (𝓝 0) := by
        rw [Metric.tendsto_atTop]
        intro ε hε
        have hy_t : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 x) := by
          simpa only [sub_add_cancel, zero_add] using hyn_lim.add_const x
        obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hy_t.eventually (hf_o (half_pos hε)))
        refine ⟨N, fun k hk ↦ ?_⟩
        rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos (norm_pos_iff.mpr
          (sub_ne_zero.mpr (hy_ne (φ k))))]
        have hb : |f (y (φ k)) - f x - ⟪g x, y (φ k) - x⟫_ℝ| ≤ (ε / 2) * ‖y (φ k) - x‖ := by
          simpa [Real.norm_eq_abs, innerSL_apply_apply] using hN k hk
        have hpos_k : 0 < ‖y (φ k) - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
        exact ((div_le_iff₀ hpos_k).mpr hb).trans_lt (half_lt_self hε)
      have hadd := Filter.Tendsto.add h1 h2
      rw [add_zero] at hadd
      refine hadd.congr fun k ↦ ?_
      dsimp only [u]; rw [real_inner_smul_right]; ring
    have hupper : ∀ k : ℕ, (f (y (φ k)) - f x) / ‖y (φ k) - x‖ ≤
        ((1 / (((φ k : ℕ) : ℝ) + 1)) / 2) * ‖y (φ k) - x‖ := fun k ↦ by
      have hpos_k : 0 < ‖y (φ k) - x‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
      refine (div_le_iff₀ hpos_k).mpr ?_
      have hlt := hy_lt (φ k)
      linarith
    have hrhs_lim : Tendsto (fun k ↦ ((1 / (((φ k : ℕ) : ℝ) + 1)) / 2) * ‖y (φ k) - x‖)
        atTop (𝓝 0) := by
      have h0 : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
      simpa using (h0.div_const 2).mul hyn_lim.norm
    exact le_of_tendsto_of_tendsto hlim hrhs_lim (Eventually.of_forall hupper)
  have hgd0 : ⟪g x, d⟫_ℝ = 0 := le_antisymm hgd_le hgd_nn
  have hcurv_pos : 0 < ⟪B x d, d⟫_ℝ := hpos d hd_tan hd_ne hgd0
  have hcurv_le : ⟪B x d, d⟫_ℝ ≤ 0 := by
    let ε : ℝ := ⟪B x d, d⟫_ℝ / 2
    have hε : 0 < ε := half_pos hcurv_pos
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hB_cont (ε / 2) (half_pos hε)
    have hBd_lim : Tendsto (fun k ↦ ⟪B x (u (φ k)), u (φ k)⟫_ℝ) atTop (𝓝 ⟪B x d, d⟫_ℝ) :=
      ((B x).continuous.continuousAt.tendsto.comp hφ_lim).inner hφ_lim
    have hev_curv : ∀ᶠ k in atTop, ⟪B x d, d⟫_ℝ - ε / 2 < ⟪B x (u (φ k)), u (φ k)⟫_ℝ :=
      (tendsto_order.mp hBd_lim).1 _ (by linarith)
    have hev_ball : ∀ᶠ k in atTop, ‖y (φ k) - x‖ < δ := by
      have h1 : Tendsto (fun k ↦ ‖y (φ k) - x‖) atTop (𝓝 0) := by
        simpa only [norm_zero] using hyn_lim.norm
      exact (tendsto_order.mp h1).2 δ hδ_pos
    have h0t : Tendsto (fun k : ℕ ↦ 1 / (((φ k : ℕ) : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ_mono.tendsto_atTop
    have hev_eps : ∀ᶠ k in atTop, 1 / (((φ k : ℕ) : ℝ) + 1) < ε / 2 :=
      (tendsto_order.mp h0t).2 (ε / 2) (half_pos hε)
    obtain ⟨k, hck, hbk, hek⟩ := (hev_curv.and (hev_ball.and hev_eps)).exists
    set s : H := y (φ k) - x
    have hs_pos : 0 < ‖s‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (hy_ne (φ k)))
    have htay_lo := taylor_second_order_lower (f := f) (g := g) (B := B)
      (x := x) (d := s) (T := 1) (C₁ := ⟪B x s, s⟫_ℝ - (ε / 2) * ‖s‖ ^ 2) zero_le_one
      (fun τ _ ↦ hf _) (fun τ _ ↦ hg _) fun τ hτ ↦ by
        have hdist : dist (x + τ • s) x < δ := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ.1]
          exact (mul_le_of_le_one_left (norm_nonneg _) hτ.2).trans_lt hbk
        have hBn : ‖B (x + τ • s) - B x‖ < ε / 2 := by
          simpa [dist_eq_norm] using hδ hdist
        have hcd : |⟪(B (x + τ • s) - B x) s, s⟫_ℝ| ≤ (ε / 2) * ‖s‖ ^ 2 := by
          calc |⟪(B (x + τ • s) - B x) s, s⟫_ℝ|
              ≤ ‖(B (x + τ • s) - B x) s‖ * ‖s‖ := abs_real_inner_le_norm _ _
            _ ≤ (‖B (x + τ • s) - B x‖ * ‖s‖) * ‖s‖ := by gcongr; exact (B _ - B _).le_opNorm _
            _ ≤ ((ε / 2) * ‖s‖) * ‖s‖ := by gcongr
            _ = (ε / 2) * ‖s‖ ^ 2 := by ring
        have hlo := (abs_le.mp hcd).1
        rw [_root_.sub_apply, inner_sub_left] at hlo
        linarith
    simp only [one_smul, one_mul, one_pow, mul_one] at htay_lo
    rw [add_sub_cancel] at htay_lo
    have hBs_eq : ⟪B x s, s⟫_ℝ = ‖s‖ ^ 2 * ⟪B x (u (φ k)), u (φ k)⟫_ℝ := by
      dsimp only [u]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      have hne : ‖s‖ ≠ 0 := hs_pos.ne'
      change ⟪B x s, s⟫_ℝ = ‖s‖ ^ 2 * (‖s‖⁻¹ * (‖s‖⁻¹ * ⟪B x s, s⟫_ℝ))
      field_simp [hne]
    have hgx_s : 0 ≤ ⟪g x, s⟫_ℝ := hstat (y (φ k)) (hyS (φ k))
    have hlt_k := hy_lt (φ k)
    have hsq_pos : 0 < ‖s‖ ^ 2 := sq_pos_of_pos hs_pos
    have hbad : (⟪B x d, d⟫_ℝ - ε) * ‖s‖ ^ 2 ≤ ⟪B x s, s⟫_ℝ - (ε / 2) * ‖s‖ ^ 2 := by
      rw [hBs_eq]; nlinarith
    have hbad2 : (⟪B x d, d⟫_ℝ - ε) * ‖s‖ ^ 2 < (1 / (((φ k : ℕ) : ℝ) + 1)) * ‖s‖ ^ 2 := by
      have h1 : f x + (1 / 2 : ℝ) * (⟪B x d, d⟫_ℝ - ε) * ‖s‖ ^ 2 ≤ f (y (φ k)) := by
        linarith [htay_lo, hgx_s, hbad]
      linarith [hlt_k]
    have hbad3 : ⟪B x d, d⟫_ℝ - ε < 1 / (((φ k : ℕ) : ℝ) + 1) :=
      lt_of_mul_lt_mul_right hbad2 hsq_pos.le
    dsimp only [ε] at hbad3 hek
    linarith
  linarith

end SetConstrainedHilbert

end OptimizationDynamics.Nonconvex
