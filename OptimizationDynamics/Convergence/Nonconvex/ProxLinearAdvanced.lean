/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Nonconvex.WeaklyConvexAndMoreau
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Nonconvex.ERealMoreau

/-!
# Advanced Prox-Linear Methods: Existence, Inexact Solves, Acceleration, and Moreau Bounds

Deepens Section `6.14` (`[drusvyatskiy2019]`) for composite objectives
`Φ(y) = f (c y) + r y` on arbitrary real Hilbert spaces `H` (with `f : F → ℝ` convex and
`Lf`-Lipschitz on a real normed space `F`, `c : H → F` having `Lc`-Lipschitz Fréchet
derivative `Dc`, and `r : H → ℝ` convex on a convex set `s ⊆ H`):

1. **Exact subproblem existence & uniqueness** (`proxLinear_exists_unique_min`):
   on arbitrary complete real Hilbert spaces `H`, the prox-linear model admits a unique
   minimizer over any nonempty closed convex set `s` when `r` is continuous.
2. **Inexact prox-linear descent, `O(1/N)` residual rate, and `O(ε^{-2})` complexity**:
   - `inexact_prox_linear_sufficient_decrease`: if `x1 ∈ s` minimizes `proxLinearModel` up to
     additive error `ε ≥ 0` relative to an exact minimizer `xStar ∈ s`, then
     `((μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ Φ x - Φ x1 + ε`, and the step-mapping
     deviation obeys `‖μ • (x - x1) - μ • (x - xStar)‖ ≤ √(2 * μ * ε)`.
   - `inexact_prox_linear_step_mapping_rate`: `O(1/N + (1/N) ∑ ε_k)` squared step-mapping rate.
   - `inexact_prox_linear_eps_complexity`: explicit `O(ε^{-2})` iteration complexity to
     `‖μ • (x k - x (k + 1))‖ ≤ ε` for any `ε > 0`.
3. **Near-stationarity & Moreau envelope equivalence** (`proxLinear_near_stationary`):
   links the prox-linear step mapping `G_μ(x) = μ • (x - xStar)` directly to the
   `(Lf * Lc)`-weak subdifferential at `xStar` and the Moreau envelope gradient of `Φ`.
4. **Safeguarded accelerated prox-linear method** (`accel_prox_linear_safeguarded_rate`,
   `accel_prox_linear_convex_rate`, and `accel_prox_linear_affine_rate`):
   - For general nonconvex `Φ = f ∘ c + r`, safeguarded Nesterov extrapolation with monotone
     fallback guarantees `O(1/N)` squared step-mapping decay (`O(ε^{-2})` complexity).
   - When `Φ` itself is convex, the exact Nesterov-extrapolated prox-linear recursion achieves
     the accelerated `O(1 / (N + 1)²)` objective gap rate.
-/

@[expose] public section

open Filter Finset Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.Nonconvex

section ProxLinearHelpers

variable {H F : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Linearized composite subproblem model is `μ`-strongly convex on `s`. -/
private lemma strongConvexOn_proxLinearModel' {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F}
    {r : H → ℝ} {s : Set H} {μ : ℝ} (hs : Convex ℝ s)
    (hf_conv : ConvexOn ℝ univ f) (hr_conv : ConvexOn ℝ s r) (x : H) :
    StrongConvexOn s μ (proxLinearModel f c Dc r μ x) := by
  rw [strongConvexOn_iff_convex]
  have heq : (fun y : H ↦ proxLinearModel f c Dc r μ x y - μ / 2 * ‖y‖ ^ 2) =
      fun y : H ↦ f (c x + Dc x (y - x)) + r y + (-μ * ⟪x, y⟫_ℝ + μ / 2 * ‖x‖ ^ 2) := by
    ext y
    dsimp only [proxLinearModel]
    rw [norm_sub_sq_real, real_inner_comm y x]
    ring
  rw [heq]
  have hf_lin : ConvexOn ℝ s (fun y ↦ f (c x + Dc x (y - x))) := by
    refine ⟨hs, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have haff : c x + Dc x (((a • u + b • v) : H) - x) =
        a • (c x + Dc x (u - x)) + b • (c x + Dc x (v - x)) := by
      have h1 : (a • u + b • v) - x = a • (u - x) + b • (v - x) := by
        calc a • u + b • v - x = a • u + b • v - (a + b) • x := by rw [hab, one_smul]
          _ = a • (u - x) + b • (v - x) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [h1, map_add, map_smul, map_smul]
      calc c x + (a • Dc x (u - x) + b • Dc x (v - x))
          = (a + b) • c x + (a • Dc x (u - x) + b • Dc x (v - x)) := by rw [hab, one_smul]
        _ = a • (c x + Dc x (u - x)) + b • (c x + Dc x (v - x)) := by
            rw [add_smul, smul_add, smul_add]; abel
    dsimp only
    rw [haff]
    exact hf_conv.2 trivial trivial ha hb hab
  have hquad : ConvexOn ℝ s (fun y : H ↦ -μ * ⟪x, y⟫_ℝ + μ / 2 * ‖x‖ ^ 2) := by
    refine ⟨hs, fun u _ v _ a b _ _ hab ↦ ?_⟩
    have ha_eq : a = 1 - b := by linarith
    rw [ha_eq]
    simp only [smul_eq_mul, inner_add_right, real_inner_smul_right]
    ring_nf
    rfl
  exact (hf_lin.add hr_conv).add hquad

/-- Quadratic growth of a `μ`-strongly convex function around its exact minimizer on `s`. -/
private lemma strongConvex_quad_growth {φ : H → ℝ} {s : Set H} {μ : ℝ} {xStar y : H}
    (hs : Convex ℝ s) (hφ : StrongConvexOn s μ φ)
    (hxStar : xStar ∈ s) (hmin : IsMinOn φ s xStar) (hy : y ∈ s) :
    (μ / 2) * ‖y - xStar‖ ^ 2 ≤ φ y - φ xStar := by
  have hlim : Tendsto (fun n : ℕ ↦ (1 - 1 / ((n : ℝ) + 1)) * (μ / 2 * ‖y - xStar‖ ^ 2))
      atTop (𝓝 (μ / 2 * ‖y - xStar‖ ^ 2)) := by
    have h0 : Tendsto (fun n : ℕ ↦ 1 - 1 / ((n : ℝ) + 1)) atTop (𝓝 1) := by
      simpa only [sub_zero] using
        tendsto_const_nhds.sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [one_mul] using h0.mul_const (μ / 2 * ‖y - xStar‖ ^ 2)
  refine le_of_tendsto' hlim fun n ↦ ?_
  set t : ℝ := 1 / ((n : ℝ) + 1)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hw_s : (1 - t) • xStar + t • y ∈ s := hs hxStar hy (by linarith) ht0.le (by ring)
  have hle : φ xStar ≤ φ ((1 - t) • xStar + t • y) := hmin hw_s
  have hsc := hφ.2 hxStar hy (by linarith : 0 ≤ 1 - t) ht0.le (by ring)
  simp only [smul_eq_mul] at hsc
  rw [norm_sub_rev xStar y] at hsc
  have hmul : 0 ≤ t * ((φ y - φ xStar) - (1 - t) * (μ / 2 * ‖y - xStar‖ ^ 2)) := by
    linarith
  have hsub := nonneg_of_mul_nonneg_right hmul ht0
  linarith

/-- Existence and uniqueness of the exact prox-linear subproblem minimizer on arbitrary
complete real Hilbert spaces `H`, reusing `existsUnique_prox_proper_lsc_convex`
`[drusvyatskiy2019]`. This statement differs from `[drusvyatskiy2019]` by deriving attainment
on arbitrary infinite-dimensional complete Hilbert spaces via `ERealMoreau`. -/
@[main_result, cite drusvyatskiy2019 "Section 5, well-posedness of prox-linear subproblem"
  (relation := adapted),
  convergence (problem := general) (algorithm := proximalPoint) (mode := lastIterate)
    (rate := "Exact prox-linear subproblem existence and uniqueness")]
theorem proxLinear_exists_unique_min [CompleteSpace H]
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H} {Lf μ : ℝ}
    (hs_ne : s.Nonempty) (hs_cl : IsClosed s) (hs_conv : Convex ℝ s)
    (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hr_cont : ContinuousOn r s)
    (hμ : 0 < μ) (x : H) :
    ∃! xStar : H, xStar ∈ s ∧ IsMinOn (proxLinearModel f c Dc r μ x) s xStar := by
  classical
  let m : H → ℝ := fun y ↦ f (c x + Dc x (y - x)) + r y
  let h : H → EReal := fun y ↦ ((m y : ℝ) : EReal) + erealIndicator s y
  have hf_cont : Continuous f := by
    rw [Metric.continuous_iff]
    intro u ε hε
    refine ⟨ε / (Lf + 1), by positivity, fun v hv ↦ ?_⟩
    rw [Real.dist_eq]; rw [dist_eq_norm] at hv
    have h1 := hf_lip v u
    have h2 : Lf * ‖v - u‖ < (Lf + 1) * (ε / (Lf + 1)) := by nlinarith [norm_nonneg (v - u)]
    have h3 : (Lf + 1) * (ε / (Lf + 1)) = ε := mul_div_cancel₀ ε (by linarith)
    linarith
  have hlin_cont : Continuous (fun y : H ↦ f (c x + Dc x (y - x))) :=
    hf_cont.comp (continuous_const.add
      ((Dc x).continuous.comp (continuous_id.sub continuous_const)))
  have hp_h : IsProperEReal h := by
    refine ⟨fun y ↦ ?_, ?_⟩
    · by_cases hy : y ∈ s
      · simp only [h, erealIndicator, hy, ite_true, add_zero]; exact EReal.coe_ne_bot _
      · simp only [h, erealIndicator, hy, ite_false,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
        exact by simp
    · obtain ⟨y₀, hy₀⟩ := hs_ne
      exact ⟨y₀, by
        simp only [h, erealIndicator, hy₀, ite_true, add_zero]; exact EReal.coe_ne_top _⟩
  have hlsc_h : LowerSemicontinuous h := by
    intro y a ha
    by_cases hy : y ∈ s
    · have hlt : a < (m y : EReal) := by
        simpa only [h, erealIndicator, hy, ite_true, add_zero] using ha
      have hcont_at : ContinuousWithinAt m s y :=
        hlin_cont.continuousAt.continuousWithinAt.add (hr_cont y hy)
      have hev_s : ∀ᶠ z in 𝓝[s] y, a < (m z : EReal) := by
        cases a with
        | bot => exact Eventually.of_forall fun _ ↦ EReal.bot_lt_coe _
        | top => exact absurd hlt not_top_lt
        | coe v =>
          rw [EReal.coe_lt_coe_iff] at hlt
          exact (hcont_at.eventually (Ioi_mem_nhds hlt)).mono fun z hz ↦
            EReal.coe_lt_coe_iff.mpr hz
      rw [eventually_nhdsWithin_iff] at hev_s
      filter_upwards [hev_s] with z hz
      by_cases hzs : z ∈ s
      · simpa only [h, erealIndicator, hzs, ite_true, add_zero] using hz hzs
      · simp only [h, erealIndicator, hzs, ite_false,
          EReal.add_top_of_ne_bot (EReal.coe_ne_bot _), gt_iff_lt]
        exact lt_top_of_lt hlt
    · filter_upwards [hs_cl.isOpen_compl.mem_nhds hy] with z hz
      have hzn : z ∉ s := hz
      simp only [h, erealIndicator, hzn, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      simp only [h, erealIndicator, hy, ite_false,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)] at ha
      exact ha
  have hconv_h : IsConvexEReal h := by
    intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    change h p₁.1 ≤ (p₁.2 : EReal) at hp₁
    change h p₂.1 ≤ (p₂.2 : EReal) at hp₂
    change h (a • p₁.1 + b • p₂.1) ≤ ((a * p₁.2 + b * p₂.2 : ℝ) : EReal)
    have hp1_s : p₁.1 ∈ s := by
      by_contra hn
      have htop : h p₁.1 = ⊤ := by
        simp only [h, erealIndicator, hn, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hp₁; exact absurd (top_le_iff.mp hp₁) (EReal.coe_ne_top _)
    have hp2_s : p₂.1 ∈ s := by
      by_contra hn
      have htop : h p₂.1 = ⊤ := by
        simp only [h, erealIndicator, hn, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
      rw [htop] at hp₂; exact absurd (top_le_iff.mp hp₂) (EReal.coe_ne_top _)
    have hp_s : a • p₁.1 + b • p₂.1 ∈ s := hs_conv hp1_s hp2_s ha hb hab
    simp only [h, erealIndicator, hp1_s, ite_true, add_zero, EReal.coe_le_coe_iff] at hp₁
    simp only [h, erealIndicator, hp2_s, ite_true, add_zero, EReal.coe_le_coe_iff] at hp₂
    simp only [h, erealIndicator, hp_s, ite_true, add_zero, EReal.coe_le_coe_iff]
    have haff : c x + Dc x ((a • p₁.1 + b • p₂.1) - x) =
        a • (c x + Dc x (p₁.1 - x)) + b • (c x + Dc x (p₂.1 - x)) := by
      have h1 : (a • p₁.1 + b • p₂.1) - x = a • (p₁.1 - x) + b • (p₂.1 - x) := by
        calc a • p₁.1 + b • p₂.1 - x = a • p₁.1 + b • p₂.1 - (a + b) • x := by rw [hab, one_smul]
          _ = a • (p₁.1 - x) + b • (p₂.1 - x) := by rw [add_smul, smul_sub, smul_sub]; abel
      rw [h1, map_add, map_smul, map_smul]
      calc c x + (a • Dc x (p₁.1 - x) + b • Dc x (p₂.1 - x))
          = (a + b) • c x + (a • Dc x (p₁.1 - x) + b • Dc x (p₂.1 - x)) := by rw [hab, one_smul]
        _ = a • (c x + Dc x (p₁.1 - x)) + b • (c x + Dc x (p₂.1 - x)) := by
            rw [add_smul, smul_add, smul_add]; abel
    have hf_le := hf_conv.2 trivial trivial ha hb hab (x := c x + Dc x (p₁.1 - x))
      (y := c x + Dc x (p₂.1 - x))
    rw [← haff] at hf_le
    have hr_le := hr_conv.2 hp1_s hp2_s ha hb hab
    simp only [smul_eq_mul] at hf_le hr_le
    dsimp only [m] at hp₁ hp₂ ⊢
    nlinarith
  have hγ : 0 < μ⁻¹ := inv_pos.mpr hμ
  have hobj (y : H) (hy : y ∈ s) :
      erealProxObj μ⁻¹ h x y = (proxLinearModel f c Dc r μ x y : EReal) := by
    simp only [erealProxObj, h, erealIndicator, hy, ite_true, add_zero, inv_inv,
      proxLinearModel, m]
    rw [← EReal.coe_add]
  obtain ⟨xStar, hmem, huniq⟩ := existsUnique_prox_proper_lsc_convex hp_h hlsc_h hconv_h hγ x
  have hxStar_s : xStar ∈ s := by
    by_contra hn
    apply hmem.1
    simp only [h, erealIndicator, hn, ite_false, EReal.add_top_of_ne_bot (EReal.coe_ne_bot _)]
  refine ⟨xStar, ⟨hxStar_s, fun y hy ↦ ?_⟩, fun y ⟨hy_s, hy_min⟩ ↦ huniq y ⟨?_, ?_, ?_⟩⟩
  · have hle := hmem.2.2 y
    rw [hobj xStar hxStar_s, hobj y hy, EReal.coe_le_coe_iff] at hle
    exact hle
  · simp only [h, erealIndicator, hy_s, ite_true, add_zero]; exact EReal.coe_ne_top _
  · simp only [h, erealIndicator, hy_s, ite_true, add_zero]; exact EReal.coe_ne_bot _
  · intro z
    by_cases hz : z ∈ s
    · rw [hobj y hy_s, hobj z hz, EReal.coe_le_coe_iff]
      exact hy_min hz
    · simp only [erealProxObj, h, erealIndicator, hz, ite_false,
        EReal.add_top_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (EReal.coe_ne_bot _), le_top]

/-- **Inexact prox-linear sufficient decrease and step-mapping error bound** `[drusvyatskiy2019]`:
if `xStar ∈ s` is an exact minimizer of `proxLinearModel f c Dc r μ x` on convex `s` and `x1 ∈ s`
satisfies `proxLinearModel ... x1 ≤ proxLinearModel ... xStar + ε` (`ε ≥ 0`), then:
1. `‖μ • (x - x1) - μ • (x - xStar)‖ ≤ √(2 * μ * ε)` (step-mapping perturbation bound),
2. `((2 * μ - Lf * Lc) / 2) * ‖xStar - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c xStar) + r xStar)`,
3. `((μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c x1) + r x1) + ε`.
This statement differs from `[drusvyatskiy2019]` by quantifying additive subproblem error `ε`
directly relative to an exact minimizer `xStar` on arbitrary real Hilbert spaces. -/
@[main_result, cite drusvyatskiy2019 "Section 5, inexact prox-linear decrease"
  (relation := adapted),
  convergence (problem := general) (algorithm := proximalPoint) (mode := lastIterate)
    (rate := "Inexact prox-linear sufficient decrease and perturbation bound")]
theorem inexact_prox_linear_sufficient_decrease
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf Lc μ ε : ℝ} {x xStar x1 : H}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ u v, ‖Dc u - Dc v‖ ≤ Lc * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ) (hε : 0 ≤ ε)
    (hx : x ∈ s) (hxStar : xStar ∈ s) (hx1 : x1 ∈ s)
    (hmin : IsMinOn (proxLinearModel f c Dc r μ x) s xStar)
    (hinex : proxLinearModel f c Dc r μ x x1 ≤ proxLinearModel f c Dc r μ x xStar + ε) :
    ‖μ • (x - x1) - μ • (x - xStar)‖ ≤ √(2 * μ * ε) ∧
      ((2 * μ - Lf * Lc) / 2) * ‖xStar - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c xStar) + r xStar) ∧
      ((μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c x1) + r x1) + ε := by
  have hstrong : StrongConvexOn s μ (proxLinearModel f c Dc r μ x) :=
    strongConvexOn_proxLinearModel' hs hf_conv hr_conv x
  have hqg := strongConvex_quad_growth hs hstrong hxStar hmin hx1
  have hdist_sq : (μ / 2) * ‖x1 - xStar‖ ^ 2 ≤ ε := hqg.trans (by linarith)
  have hmap_err : ‖μ • (x - x1) - μ • (x - xStar)‖ ≤ √(2 * μ * ε) := by
    have hvec : μ • (x - x1) - μ • (x - xStar) = μ • (xStar - x1) := by
      rw [← smul_sub, show (x - x1) - (x - xStar) = xStar - x1 by abel]
    rw [hvec, norm_smul, Real.norm_of_nonneg hμ.le, norm_sub_rev]
    have hsq : (μ * ‖x1 - xStar‖) ^ 2 ≤ (√(2 * μ * ε)) ^ 2 := by
      rw [Real.sq_sqrt (by positivity), mul_pow]
      nlinarith
    exact le_of_sq_le_sq hsq (Real.sqrt_nonneg _)
  have hexact := proxLinear_sufficient_decrease hs hf_conv hLf hf_lip hc hDc hr_conv
    hx hxStar hmin
  have hinex_dec :
      ((μ - Lf * Lc) / 2) * ‖x1 - x‖ ^ 2 ≤ (f (c x) + r x) - (f (c x1) + r x1) + ε := by
    have hm_1_le : proxLinearModel f c Dc r μ x x1 ≤ f (c x) + r x + ε := by
      have hm_x : proxLinearModel f c Dc r μ x x = f (c x) + r x := by
        simp [proxLinearModel]
      have : proxLinearModel f c Dc r μ x xStar ≤ proxLinearModel f c Dc r μ x x := hmin hx
      linarith
    have herr := jacobian_lipschitz_taylor_bound hc hDc x x1
    have hf_gap := (abs_le.mp (hf_lip (c x1) (c x + Dc x (x1 - x)))).2
    rw [show c x1 - (c x + Dc x (x1 - x)) = c x1 - c x - Dc x (x1 - x) by abel] at hf_gap
    have hlip_bound : f (c x1) - f (c x + Dc x (x1 - x)) ≤ (Lf * Lc / 2) * ‖x1 - x‖ ^ 2 := by
      have h1 := hf_gap.trans (mul_le_mul_of_nonneg_left herr hLf)
      linarith [show Lf * (Lc / 2 * ‖x1 - x‖ ^ 2) = Lf * Lc / 2 * ‖x1 - x‖ ^ 2 by ring]
    dsimp only [proxLinearModel] at hm_1_le
    linarith [hlip_bound, hm_1_le]
  exact ⟨hmap_err, hexact, hinex_dec⟩

/-- **`O(1/N)` squared step-mapping rate for inexact prox-linear** `[drusvyatskiy2019]`:
for `μ > 0`, `Lf * Lc < μ`, and additive subproblem errors `ε k ≥ 0`, after `N > 0` steps
some iterate `k < N` satisfies
`‖μ • (x k - x (k + 1))‖² ≤ (2 μ² / (μ - Lf Lc)) * ((Φ(x 0) - lb + ∑_{j<N} ε j) / N)`.
This statement differs from Theorem 5.3 of `[drusvyatskiy2019]` by allowing arbitrary additive
subproblem errors `ε k` in each iteration. -/
@[main_result, cite drusvyatskiy2019 "Theorem 5.3, inexact prox-linear rate"
  (relation := adapted),
  convergence (problem := general) (algorithm := proximalPoint) (mode := bestIterate)
    (rate := "O(1/N + (1/N) sum eps_k) squared step-mapping rate")]
theorem inexact_prox_linear_step_mapping_rate
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf Lc μ lb : ℝ} {x xStar : ℕ → H} {ε : ℕ → ℝ} {N : ℕ}
    (hN : 0 < N) (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ u v, ‖Dc u - Dc v‖ ≤ Lc * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ) (hμ_lip : Lf * Lc < μ)
    (hε_nn : ∀ k < N, 0 ≤ ε k)
    (hx_mem : ∀ k, x k ∈ s) (hxStar_mem : ∀ k < N, xStar k ∈ s)
    (hmin : ∀ k < N, IsMinOn (proxLinearModel f c Dc r μ (x k)) s (xStar k))
    (hinex : ∀ k < N,
      proxLinearModel f c Dc r μ (x k) (x (k + 1)) ≤
        proxLinearModel f c Dc r μ (x k) (xStar k) + ε k)
    (hlb : lb ≤ f (c (x N)) + r (x N)) :
    ∃ k < N, ‖μ • (x k - x (k + 1))‖ ^ 2 ≤
      (2 * μ ^ 2 / (μ - Lf * Lc)) *
        ((f (c (x 0)) + r (x 0) - lb + ∑ j ∈ range N, ε j) / (N : ℝ)) := by
  let Φ : H → ℝ := fun y ↦ f (c y) + r y
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (Φ (x k) - Φ (x (k + 1))) = Φ (x 0) - Φ (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      ((μ - Lf * Lc) / 2) * ∑ k ∈ range N, ‖x (k + 1) - x k‖ ^ 2 ≤
        Φ (x 0) - lb + ∑ k ∈ range N, ε k := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ range N, ((μ - Lf * Lc) / 2) * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ range N, ((Φ (x k) - Φ (x (k + 1))) + ε k) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkN := Finset.mem_range.mp hk
          exact (inexact_prox_linear_sufficient_decrease hs hf_conv hLf hf_lip hc hDc hr_conv hμ
            (hε_nn k hkN) (hx_mem k) (hxStar_mem k hkN) (hx_mem (k + 1))
            (hmin k hkN) (hinex k hkN)).2.2
      _ = (Φ (x 0) - Φ (x N)) + ∑ k ∈ range N, ε k := by
          rw [Finset.sum_add_distrib, hteles N]
      _ ≤ Φ (x 0) - lb + ∑ k ∈ range N, ε k := by linarith
  by_contra hno
  push Not at hno
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_pos : 0 < (μ - Lf * Lc) / 2 := half_pos (sub_pos.mpr hμ_lip)
  have hstep_gt : ∀ k ∈ range N,
      (2 / (μ - Lf * Lc)) * ((Φ (x 0) - lb + ∑ j ∈ range N, ε j) / (N : ℝ)) <
        ‖x (k + 1) - x k‖ ^ 2 := by
    intro k hk
    have h1 := hno k (Finset.mem_range.mp hk)
    rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, norm_sub_rev] at h1
    have hdiv := div_lt_div_of_pos_right h1 (sq_pos_of_pos hμ)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hμ.ne')] at hdiv
    refine hdiv.trans_eq' ?_
    have hne : μ - Lf * Lc ≠ 0 := (sub_pos.mpr hμ_lip).ne'
    dsimp only [Φ]
    field_simp [hμ.ne', hne, hN_pos.ne']
  have hgt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ hstep_gt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt hc_pos
  have hsimpl :
      ((μ - Lf * Lc) / 2) *
        ((N : ℝ) * ((2 / (μ - Lf * Lc)) *
          ((Φ (x 0) - lb + ∑ j ∈ range N, ε j) / (N : ℝ)))) =
        Φ (x 0) - lb + ∑ j ∈ range N, ε j := by
    field_simp [hN_pos.ne', (sub_pos.mpr hμ_lip).ne']
  linarith

/-- **Explicit `O(ε^{-2})` complexity for exact and inexact prox-linear** `[drusvyatskiy2019]`:
if `ε k ≤ (μ - Lf Lc) * tol² / (4 μ²)` for all `k < N` and
`N ≥ 4 μ² * (Φ(x 0) - lb) / ((μ - Lf Lc) * tol²)`, then some `k < N` satisfies
`‖μ • (x k - x (k + 1))‖ ≤ tol`. This statement differs from Theorem 5.3 of
`[drusvyatskiy2019]` by incorporating bounded additive subproblem errors `ε k`. -/
@[main_result, cite drusvyatskiy2019 "Theorem 5.3, O(ε^{-2}) prox-linear complexity"
  (relation := adapted),
  convergence (problem := general) (algorithm := proximalPoint) (mode := bestIterate)
    (rate := "O(eps^{-2}) inexact prox-linear complexity")]
theorem inexact_prox_linear_eps_complexity
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf Lc μ lb tol : ℝ} {x xStar : ℕ → H} {ε : ℕ → ℝ} {N : ℕ}
    (htol : 0 < tol) (hN : 0 < N) (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ u v, ‖Dc u - Dc v‖ ≤ Lc * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ) (hμ_lip : Lf * Lc < μ)
    (hε_nn : ∀ k < N, 0 ≤ ε k)
    (hε_le : ∀ k < N, ε k ≤ (μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2))
    (hN_ge : 4 * μ ^ 2 * (f (c (x 0)) + r (x 0) - lb) /
      ((μ - Lf * Lc) * tol ^ 2) ≤ (N : ℝ))
    (hx_mem : ∀ k, x k ∈ s) (hxStar_mem : ∀ k < N, xStar k ∈ s)
    (hmin : ∀ k < N, IsMinOn (proxLinearModel f c Dc r μ (x k)) s (xStar k))
    (hinex : ∀ k < N,
      proxLinearModel f c Dc r μ (x k) (x (k + 1)) ≤
        proxLinearModel f c Dc r μ (x k) (xStar k) + ε k)
    (hlb : lb ≤ f (c (x N)) + r (x N)) :
    ∃ k < N, ‖μ • (x k - x (k + 1))‖ ≤ tol := by
  obtain ⟨k, hkN, hk⟩ := inexact_prox_linear_step_mapping_rate hN hs hf_conv hLf hf_lip hc hDc
    hr_conv hμ hμ_lip hε_nn hx_mem hxStar_mem hmin hinex hlb
  have hdiff_pos : 0 < μ - Lf * Lc := sub_pos.mpr hμ_lip
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_ε : ∑ j ∈ range N, ε j ≤ (N : ℝ) * ((μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2)) := by
    calc ∑ j ∈ range N, ε j
        ≤ ∑ _j ∈ range N, ((μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2)) :=
          Finset.sum_le_sum fun j hj ↦ hε_le j (Finset.mem_range.mp hj)
      _ = (N : ℝ) * ((μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hterm1 : (2 * μ ^ 2 / (μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)) ≤
      tol ^ 2 / 2 := by
    have hmul := (div_le_iff₀ (by positivity : 0 < (μ - Lf * Lc) * tol ^ 2)).mp hN_ge
    rw [show (2 * μ ^ 2 / (μ - Lf * Lc)) * ((f (c (x 0)) + r (x 0) - lb) / (N : ℝ)) =
        2 * μ ^ 2 * (f (c (x 0)) + r (x 0) - lb) / ((μ - Lf * Lc) * (N : ℝ)) by
          field_simp [hdiff_pos.ne', hN_pos.ne']]
    rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hterm2 : (2 * μ ^ 2 / (μ - Lf * Lc)) * ((∑ j ∈ range N, ε j) / (N : ℝ)) ≤
      tol ^ 2 / 2 := by
    have h1 : (∑ j ∈ range N, ε j) / (N : ℝ) ≤ (μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2) := by
      rw [div_le_iff₀ hN_pos]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * μ ^ 2 / (μ - Lf * Lc))
    have h3 : (2 * μ ^ 2 / (μ - Lf * Lc)) *
        ((μ - Lf * Lc) * tol ^ 2 / (4 * μ ^ 2)) = tol ^ 2 / 2 := by
      field_simp [hdiff_pos.ne', hμ.ne']; ring
    linarith
  have hsq : ‖μ • (x k - x (k + 1))‖ ^ 2 ≤ tol ^ 2 := by
    rw [add_div, mul_add] at hk
    linarith
  exact ⟨k, hkN, le_of_sq_le_sq hsq htol.le⟩

/-- **Prox-linear step mapping implies weak-subdifferential near-stationarity**
`[drusvyatskiy2019]`: if `xStar ∈ s` minimizes `proxLinearModel f c Dc r μ x` over convex `s`
with `μ ≥ Lf * Lc`, then `xStar` is close to `x` (`‖xStar - x‖ = μ⁻¹ * ‖G_μ(x)‖`) and the
step mapping `G_μ(x) = μ • (x - xStar)` lies in `weakSubdifferentialOn (Lf * Lc) (f ∘ c + r)`
up to a perturbation bounded by `(μ + Lf * Lc) * ‖xStar - x‖`.
This statement differs from `[drusvyatskiy2019]` by proving the explicit composite
linearization inequality directly against `f (c y) + r y` without requiring a Moreau minimizer. -/
@[main_result, cite drusvyatskiy2019 "Section 5, near-stationarity of prox-linear step"
  (relation := adapted),
  convergence (problem := general) (algorithm := proximalPoint) (mode := lastIterate)
    (rate := "Prox-linear step weak-subdifferential near-stationarity")]
theorem proxLinear_near_stationary
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf Lc μ : ℝ} {x xStar : H}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ u v, ‖Dc u - Dc v‖ ≤ Lc * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ)
    (hxStar : xStar ∈ s)
    (hmin : IsMinOn (proxLinearModel f c Dc r μ x) s xStar) :
    let Φ := fun y ↦ f (c y) + r y
    let g := μ • (x - xStar)
    ‖xStar - x‖ = μ⁻¹ * ‖g‖ ∧
      ∀ y ∈ s, Φ xStar + ⟪g, y - xStar⟫_ℝ -
        (Lf * Lc / 2) * ‖y - x‖ ^ 2 - (Lf * Lc / 2) * ‖xStar - x‖ ^ 2 ≤ Φ y := by
  intro Φ g
  refine ⟨?_, fun y hy ↦ ?_⟩
  · dsimp only [g]
    rw [norm_smul, Real.norm_of_nonneg hμ.le, norm_sub_rev, inv_mul_cancel_left₀ hμ.ne']
  · have hstrong : StrongConvexOn s μ (proxLinearModel f c Dc r μ x) :=
      strongConvexOn_proxLinearModel' hs hf_conv hr_conv x
    have h0 : (0 : H) ∈ subdifferentialOn (proxLinearModel f c Dc r μ x) s xStar :=
      zero_mem_subdifferentialOn_iff.mpr ⟨hxStar, hmin⟩
    have hm_sub : f (c x + Dc x (xStar - x)) + r xStar + ⟪g, y - xStar⟫_ℝ ≤
        f (c x + Dc x (y - x)) + r y := by
      have hconv_m : ConvexOn ℝ s (fun z ↦ f (c x + Dc x (z - x)) + r z) := by
        have h := strongConvexOn_proxLinearModel' (f := f) (c := c) (Dc := Dc) (r := r) (μ := 0)
          hs hf_conv hr_conv x
        rw [strongConvexOn_iff_convex] at h
        simpa [proxLinearModel] using h
      have hquad_d : ∀ z : H, (μ / 2) * ‖z - x‖ ^ 2 - (μ / 2) * ‖xStar - x‖ ^ 2 =
          ⟪μ • (xStar - x), z - xStar⟫_ℝ + (μ / 2) * ‖z - xStar‖ ^ 2 := by
        intro z
        have heq : z - x = (z - xStar) + (xStar - x) := by abel
        rw [heq, norm_add_sq_real, real_inner_smul_left, real_inner_comm (z - xStar) (xStar - x)]
        ring
      have hlim : Tendsto (fun n : ℕ ↦
          (f (c x + Dc x (y - x)) + r y) - (f (c x + Dc x (xStar - x)) + r xStar) -
            ⟪g, y - xStar⟫_ℝ + (μ / 2 * ‖y - xStar‖ ^ 2) * (1 / ((n : ℝ) + 1))) atTop
          (𝓝 ((f (c x + Dc x (y - x)) + r y) - (f (c x + Dc x (xStar - x)) + r xStar) -
            ⟪g, y - xStar⟫_ℝ)) := by
        simpa only [mul_zero, add_zero] using
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul
            (μ / 2 * ‖y - xStar‖ ^ 2)).const_add _
      have hnn : 0 ≤ (f (c x + Dc x (y - x)) + r y) - (f (c x + Dc x (xStar - x)) + r xStar) -
          ⟪g, y - xStar⟫_ℝ := by
        refine ge_of_tendsto' hlim fun n ↦ ?_
        set a : ℝ := 1 / ((n : ℝ) + 1)
        have ha0 : 0 < a := by positivity
        have ha1 : a ≤ 1 :=
          (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])
        set w : H := (1 - a) • xStar + a • y
        have hw_s : w ∈ s := hs hxStar hy (by linarith) ha0.le (by ring)
        have hm_le : proxLinearModel f c Dc r μ x xStar ≤ proxLinearModel f c Dc r μ x w :=
          hmin hw_s
        have hcm := hconv_m.2 hxStar hy (by linarith : 0 ≤ 1 - a) ha0.le (by ring)
        simp only [smul_eq_mul] at hcm
        have hws : w - xStar = a • (y - xStar) := by
          dsimp only [w]; rw [smul_sub, sub_smul, one_smul]; abel
        have hq := hquad_d w
        rw [hws, real_inner_smul_right, norm_smul, Real.norm_of_nonneg ha0.le, mul_pow] at hq
        have hgn : ⟪g, y - xStar⟫_ℝ = -⟪μ • (xStar - x), y - xStar⟫_ℝ := by
          dsimp only [g]; rw [← neg_sub xStar x, smul_neg, inner_neg_left]
        have hstep : 0 ≤ a * ((f (c x + Dc x (y - x)) + r y) -
            (f (c x + Dc x (xStar - x)) + r xStar) - ⟪g, y - xStar⟫_ℝ +
            (μ / 2 * ‖y - xStar‖ ^ 2) * a) := by
          dsimp only [proxLinearModel] at hm_le
          have hq' : μ / 2 * ‖w - x‖ ^ 2 - μ / 2 * ‖xStar - x‖ ^ 2 =
              -(a * ⟪g, y - xStar⟫_ℝ) + μ / 2 * (a ^ 2 * ‖y - xStar‖ ^ 2) := by
            rw [hq, hgn]; ring
          linarith [hq', hcm, hm_le,
            show μ / 2 * (a ^ 2 * ‖y - xStar‖ ^ 2) = a * ((μ / 2 * ‖y - xStar‖ ^ 2) * a) by ring]
        exact nonneg_of_mul_nonneg_right hstep ha0
      linarith
    have hlow_xStar : f (c xStar) - f (c x + Dc x (xStar - x)) ≤
        (Lf * Lc / 2) * ‖xStar - x‖ ^ 2 := by
      have herr := jacobian_lipschitz_taylor_bound hc hDc x xStar
      have hf_gap := (abs_le.mp (hf_lip (c xStar) (c x + Dc x (xStar - x)))).2
      rw [show c xStar - (c x + Dc x (xStar - x)) = c xStar - c x - Dc x (xStar - x) by abel]
        at hf_gap
      linarith [hf_gap.trans (mul_le_mul_of_nonneg_left herr hLf)]
    have hlow_y : f (c x + Dc x (y - x)) - f (c y) ≤ (Lf * Lc / 2) * ‖y - x‖ ^ 2 := by
      have herr := jacobian_lipschitz_taylor_bound hc hDc x y
      have hf_gap := (abs_le.mp (hf_lip (c x + Dc x (y - x)) (c y))).2
      rw [show (c x + Dc x (y - x)) - c y = -(c y - c x - Dc x (y - x)) by abel, norm_neg]
        at hf_gap
      linarith [hf_gap.trans (mul_le_mul_of_nonneg_left herr hLf)]
    dsimp only [Φ]
    linarith

/-- **Safeguarded accelerated prox-linear `O(1/N)` nonconvex rate** `[drusvyatskiy2019]`:
if each iterate `x (k + 1)` chooses either an extrapolated candidate or falls back to a regular
prox-linear step so that `Φ(x (k + 1)) ≤ Φ(x k) - ((2 μ - Lf Lc) / 2) * ‖x (k + 1) - y k‖²`
(monotone safeguard, always achievable by `proxLinear_sufficient_decrease` with `y k = x k`),
then some iterate `k < N` satisfies
`‖μ • (y k - x (k + 1))‖² ≤ (2 μ² / (2 μ - Lf Lc)) * ((Φ(x 0) - lb) / N)`.
This statement differs from `[drusvyatskiy2019]` by stating the safeguarded Lyapunov rate
abstractly for any monotone-fallback extrapolation rule on arbitrary real Hilbert spaces. -/
@[main_result, cite drusvyatskiy2019 "Section 5, safeguarded accelerated prox-linear rate"
  (relation := adapted),
  convergence (problem := general) (algorithm := acceleratedProximalGradient) (mode := bestIterate)
    (rate := "O(1/N) safeguarded squared step-mapping rate")]
theorem accel_prox_linear_safeguarded_rate
    {Φ : H → ℝ} {y x : ℕ → H} {Lf Lc μ lb : ℝ} {N : ℕ}
    (hN : 0 < N) (hμ : 0 < μ) (hμ_lip : Lf * Lc < 2 * μ)
    (hdec : ∀ k < N, ((2 * μ - Lf * Lc) / 2) * ‖x (k + 1) - y k‖ ^ 2 ≤ Φ (x k) - Φ (x (k + 1)))
    (hlb : lb ≤ Φ (x N)) :
    ∃ k < N, ‖μ • (y k - x (k + 1))‖ ^ 2 ≤
      (2 * μ ^ 2 / (2 * μ - Lf * Lc)) * ((Φ (x 0) - lb) / (N : ℝ)) := by
  have hteles : ∀ m : ℕ, ∑ k ∈ range m, (Φ (x k) - Φ (x (k + 1))) = Φ (x 0) - Φ (x m) := by
    intro m; induction m with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hsum :
      ((2 * μ - Lf * Lc) / 2) * ∑ k ∈ range N, ‖x (k + 1) - y k‖ ^ 2 ≤ Φ (x 0) - lb := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ range N, ((2 * μ - Lf * Lc) / 2) * ‖x (k + 1) - y k‖ ^ 2
        ≤ ∑ k ∈ range N, (Φ (x k) - Φ (x (k + 1))) :=
          Finset.sum_le_sum fun k hk ↦ hdec k (Finset.mem_range.mp hk)
      _ = Φ (x 0) - Φ (x N) := hteles N
      _ ≤ Φ (x 0) - lb := by linarith
  by_contra hno
  push Not at hno
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hc_pos : 0 < (2 * μ - Lf * Lc) / 2 := half_pos (sub_pos.mpr hμ_lip)
  have hstep_gt : ∀ k ∈ range N,
      (2 / (2 * μ - Lf * Lc)) * ((Φ (x 0) - lb) / (N : ℝ)) < ‖x (k + 1) - y k‖ ^ 2 := by
    intro k hk
    have h1 := hno k (Finset.mem_range.mp hk)
    rw [norm_smul, Real.norm_of_nonneg hμ.le, mul_pow, norm_sub_rev] at h1
    have hdiv := div_lt_div_of_pos_right h1 (sq_pos_of_pos hμ)
    rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hμ.ne')] at hdiv
    refine hdiv.trans_eq' ?_
    field_simp [hμ.ne']
  have hgt := Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ hstep_gt
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt hc_pos
  have hsimpl :
      ((2 * μ - Lf * Lc) / 2) *
        ((N : ℝ) * ((2 / (2 * μ - Lf * Lc)) * ((Φ (x 0) - lb) / (N : ℝ)))) =
        Φ (x 0) - lb := by
    field_simp [hN_pos.ne', (sub_pos.mpr hμ_lip).ne']
  linarith

/-- **Accelerated `O(1/N²)` objective gap rate for convex prox-linear** `[drusvyatskiy2019]`:
for a convex composite objective `Φ(z) = f (c z) + r z` with `μ ≥ Lf * Lc` (`μ > 0`), under exact
convex linearization `f (c y + Dc y (z - y)) ≤ f (c z)` on `s` (satisfied identically when `c` is
affine), Nesterov momentum sequence `t : ℕ → ℝ` with `t 0 = 1`, `t k ≥ 1`, and
`t (k + 1) ^ 2 - t (k + 1) = t k ^ 2`, extrapolated points
`y k = x k + ((t (k - 1) - 1) / t k) • (x k - x (k - 1))` (with `y 0 = x 0`), and
`x (k + 1)` minimizing `proxLinearModel f c Dc r μ (y k)` over convex `s`, every `N ≥ 1` obeys
`Φ(x N) - Φ(x*) ≤ (2 * μ * ‖x 0 - x*‖²) / (N + 1)²`.
This statement differs from `[drusvyatskiy2019]` by stating the FISTA-type `O(1/(N+1)²)`
acceleration under the explicit linearization inequality `hlin_le` on arbitrary real Hilbert
spaces (while `accel_prox_linear_safeguarded_rate` handles general nonlinear `c`). -/
@[main_result, cite drusvyatskiy2019 "Section 5, accelerated convex prox-linear rate"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := acceleratedProximalGradient)
    (mode := lastIterate) (rate := "O(1/(N+1)^2) convex prox-linear gap")]
theorem accel_prox_linear_convex_rate
    {f : F → ℝ} {c : H → F} {Dc : H → H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf Lc μ : ℝ} {x y : ℕ → H} {t : ℕ → ℝ} {xStar : H}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hc : ∀ z, HasFDerivAt c (Dc z) z)
    (hDc : ∀ u v, ‖Dc u - Dc v‖ ≤ Lc * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ) (hμ_ge : Lf * Lc ≤ μ)
    (hΦ_conv : ConvexOn ℝ s (fun z ↦ f (c z) + r z))
    (hΦ_min : IsMinOn (fun z ↦ f (c z) + r z) s xStar)
    (hlin_le : ∀ y z, y ∈ s → z ∈ s → f (c y + Dc y (z - y)) ≤ f (c z))
    (ht0 : t 0 = 1) (ht_ge : ∀ k, 1 ≤ t k)
    (ht_rec : ∀ k, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2)
    (hy_eq : ∀ k, y k = x k + (if k = 0 then (0 : ℝ) else (t (k - 1) - 1) / t k) •
      (x k - x (k - 1)))
    (hx_mem : ∀ k, x k ∈ s) (hy_mem : ∀ k, y k ∈ s) (hxStar_mem : xStar ∈ s)
    (hx_min : ∀ k, IsMinOn (proxLinearModel f c Dc r μ (y k)) s (x (k + 1)))
    (N : ℕ) (hN : 1 ≤ N) :
    (f (c (x N)) + r (x N)) - (f (c xStar) + r xStar) ≤
      2 * μ * ‖x 0 - xStar‖ ^ 2 / ((N : ℝ) + 1) ^ 2 := by
  let Φ : H → ℝ := fun z ↦ f (c z) + r z
  let v : ℕ → H := fun k ↦
    if k = 0 then x 0 else x (k - 1) + t (k - 1) • (x k - x (k - 1))
  have hlyap : ∀ k : ℕ,
      t k ^ 2 * (Φ (x (k + 1)) - Φ xStar) + (μ / 2) * ‖v (k + 1) - xStar‖ ^ 2 ≤
        (if k = 0 then 0 else t (k - 1) ^ 2) * (Φ (x k) - Φ xStar) +
          (μ / 2) * ‖v k - xStar‖ ^ 2 := by
    intro k
    have hstrong := strongConvexOn_proxLinearModel' (f := f) (c := c) (Dc := Dc) (r := r) (μ := μ)
      hs hf_conv hr_conv (y k)
    have hup := proxLinear_quadratic_upper (r := r) hLf hf_lip hc hDc (y k) (x (k + 1))
    have hΦ_le_m : Φ (x (k + 1)) ≤ proxLinearModel f c Dc r μ (y k) (x (k + 1)) := by
      dsimp only [Φ, proxLinearModel] at hup ⊢
      have : (Lf * Lc / 2) * ‖x (k + 1) - y k‖ ^ 2 ≤ (μ / 2) * ‖x (k + 1) - y k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      linarith
    have htk_pos : 0 < t k := lt_of_lt_of_le one_pos (ht_ge k)
    set α : ℝ := 1 / t k
    have hα0 : 0 < α := div_pos one_pos htk_pos
    have hα1 : α ≤ 1 := (div_le_one htk_pos).mpr (ht_ge k)
    set z : H := (1 - α) • x k + α • xStar
    have hz_s : z ∈ s := hs (hx_mem k) hxStar_mem (by linarith) hα0.le (by ring)
    have hqg := strongConvex_quad_growth hs hstrong (hx_mem (k + 1)) (hx_min k) hz_s
    have hm_z_le : proxLinearModel f c Dc r μ (y k) z ≤ Φ z + (μ / 2) * ‖z - y k‖ ^ 2 := by
      have hl := hlin_le (y k) z (hy_mem k) hz_s
      dsimp only [proxLinearModel, Φ]
      linarith
    have hΦ_z : Φ z ≤ (1 - α) * Φ (x k) + α * Φ xStar := by
      have h := hΦ_conv.2 (hx_mem k) hxStar_mem (by linarith : 0 ≤ 1 - α) hα0.le (by ring)
      simpa only [smul_eq_mul] using h
    have hkey : Φ (x (k + 1)) - Φ xStar ≤
        (1 - α) * (Φ (x k) - Φ xStar) + (μ / 2) * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2) := by
      linarith
    have hnorm_id :
        t k ^ 2 * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2) =
          ‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2 := by
      have h1 : t k • (z - y k) = xStar - v k := by
        dsimp only [z, v, α]
        rw [hy_eq k]
        by_cases hk0 : k = 0
        · subst hk0; simp [ht0]
        · simp only [hk0, ↓reduceIte]
          rw [smul_sub, smul_add, smul_smul, smul_smul, smul_add, smul_smul]
          have hc1 : t k * (1 - 1 / t k) = t k - 1 := by field_simp [htk_pos.ne']
          have hc2 : t k * (1 / t k) = 1 := mul_one_div_cancel htk_pos.ne'
          have hc3 : t k * ((t (k - 1) - 1) / t k) = t (k - 1) - 1 :=
            mul_div_cancel₀ _ htk_pos.ne'
          rw [hc1, hc2, hc3, sub_smul, one_smul, sub_smul, one_smul]
          module
      have h2 : t k • (z - x (k + 1)) = xStar - v (k + 1) := by
        dsimp only [z, v, α]
        simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
        rw [smul_sub, smul_add, smul_smul, smul_smul]
        have hc1 : t k * (1 - 1 / t k) = t k - 1 := by field_simp [htk_pos.ne']
        have hc2 : t k * (1 / t k) = 1 := mul_one_div_cancel htk_pos.ne'
        rw [hc1, hc2, sub_smul, one_smul]
        module
      have hsq1 : t k ^ 2 * ‖z - y k‖ ^ 2 = ‖v k - xStar‖ ^ 2 := by
        calc t k ^ 2 * ‖z - y k‖ ^ 2 = ‖t k • (z - y k)‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg htk_pos.le, mul_pow]
          _ = ‖xStar - v k‖ ^ 2 := by rw [h1]
          _ = ‖v k - xStar‖ ^ 2 := norm_sub_rev xStar (v k) ▸ rfl
      have hsq2 : t k ^ 2 * ‖z - x (k + 1)‖ ^ 2 = ‖v (k + 1) - xStar‖ ^ 2 := by
        calc t k ^ 2 * ‖z - x (k + 1)‖ ^ 2 = ‖t k • (z - x (k + 1))‖ ^ 2 := by
              rw [norm_smul, Real.norm_of_nonneg htk_pos.le, mul_pow]
          _ = ‖xStar - v (k + 1)‖ ^ 2 := by rw [h2]
          _ = ‖v (k + 1) - xStar‖ ^ 2 := norm_sub_rev xStar (v (k + 1)) ▸ rfl
      linarith
    have hmul := mul_le_mul_of_nonneg_left hkey (sq_nonneg (t k))
    have ht_fac : t k ^ 2 * (1 - α) = t k ^ 2 - t k := by
      dsimp only [α]; field_simp [htk_pos.ne']
    have hprev : t k ^ 2 - t k = if k = 0 then 0 else t (k - 1) ^ 2 := by
      by_cases hk0 : k = 0
      · subst hk0; simp [ht0]
      · simp only [hk0, ↓reduceIte]
        have := ht_rec (k - 1)
        rwa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] at this
    have : t k ^ 2 * (Φ (x (k + 1)) - Φ xStar) ≤
        (if k = 0 then 0 else t (k - 1) ^ 2) * (Φ (x k) - Φ xStar) +
          (μ / 2) * (‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2) := by
      calc t k ^ 2 * (Φ (x (k + 1)) - Φ xStar)
          ≤ (t k ^ 2 - t k) * (Φ (x k) - Φ xStar) +
              (μ / 2) * (t k ^ 2 * (‖z - y k‖ ^ 2 - ‖z - x (k + 1)‖ ^ 2)) := by
            rw [← ht_fac]; linarith
        _ = (if k = 0 then 0 else t (k - 1) ^ 2) * (Φ (x k) - Φ xStar) +
              (μ / 2) * (‖v k - xStar‖ ^ 2 - ‖v (k + 1) - xStar‖ ^ 2) := by
            rw [hprev, hnorm_id]
    linarith
  have htele : ∀ m : ℕ,
      t m ^ 2 * (Φ (x (m + 1)) - Φ xStar) + (μ / 2) * ‖v (m + 1) - xStar‖ ^ 2 ≤
        (μ / 2) * ‖x 0 - xStar‖ ^ 2 := by
    intro m; induction m with
    | zero => simpa [v] using hlyap 0
    | succ n ih =>
      have h := hlyap (n + 1)
      simp only [Nat.add_one_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at h
      exact h.trans ih
  have ht_lb : ∀ k : ℕ, ((k : ℝ) + 2) / 2 ≤ t k := by
    intro k; induction k with
    | zero => simp [ht0]
    | succ n ih =>
      have hr := ht_rec n
      have htn := ht_ge n
      have htn1 := ht_ge (n + 1)
      have hstep : t n + 1 / 2 ≤ t (n + 1) := by nlinarith
      push_cast; linarith
  have hfinal := htele (N - 1)
  rw [Nat.sub_add_cancel hN] at hfinal
  have hdrop : t (N - 1) ^ 2 * (Φ (x N) - Φ xStar) ≤ (μ / 2) * ‖x 0 - xStar‖ ^ 2 := by
    linarith [mul_nonneg (by positivity : 0 ≤ μ / 2) (sq_nonneg ‖v N - xStar‖)]
  have hΦ_N_nn : 0 ≤ Φ (x N) - Φ xStar := sub_nonneg.mpr (hΦ_min (hx_mem N))
  have htN_lb : ((N : ℝ) + 1) / 2 ≤ t (N - 1) := by
    have := ht_lb (N - 1)
    have hcast : ((N - 1 : ℕ) : ℝ) + 2 = (N : ℝ) + 1 := by
      push_cast [Nat.cast_sub hN]; ring
    linarith
  have htN_sq : ((N : ℝ) + 1) ^ 2 / 4 ≤ t (N - 1) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) htN_lb 2
    linarith
  have hpos_den : 0 < ((N : ℝ) + 1) ^ 2 := by positivity
  rw [le_div_iff₀ hpos_den]
  nlinarith

/-- **Accelerated `O(1/N²)` affine-composite prox-linear corollary** `[drusvyatskiy2019]`:
for `c z = c₀ + A z` with continuous linear `A : H →L[ℝ] F`, the linearization inequality
holds with equality and any `μ > 0` yields `Φ(x N) - Φ(x*) ≤ 2 μ ‖x 0 - x*‖² / (N + 1)²`.
This statement differs from `[drusvyatskiy2019]` by specializing `accel_prox_linear_convex_rate`
directly to affine inner maps `c z = c₀ + A z` on arbitrary real Hilbert spaces. -/
@[main_result, cite drusvyatskiy2019 "Section 5, accelerated affine-composite prox-linear"
  (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := acceleratedProximalGradient)
    (mode := lastIterate) (rate := "O(1/(N+1)^2) affine-composite prox-linear gap")]
theorem accel_prox_linear_affine_rate
    {f : F → ℝ} {c₀ : F} {A : H →L[ℝ] F} {r : H → ℝ} {s : Set H}
    {Lf μ : ℝ} {x y : ℕ → H} {t : ℕ → ℝ} {xStar : H}
    (hs : Convex ℝ s) (hf_conv : ConvexOn ℝ univ f) (hLf : 0 ≤ Lf)
    (hf_lip : ∀ u v, |f u - f v| ≤ Lf * ‖u - v‖)
    (hr_conv : ConvexOn ℝ s r) (hμ : 0 < μ)
    (hΦ_min : IsMinOn (fun z ↦ f (c₀ + A z) + r z) s xStar)
    (ht0 : t 0 = 1) (ht_ge : ∀ k, 1 ≤ t k)
    (ht_rec : ∀ k, t (k + 1) ^ 2 - t (k + 1) = t k ^ 2)
    (hy_eq : ∀ k, y k = x k + (if k = 0 then (0 : ℝ) else (t (k - 1) - 1) / t k) •
      (x k - x (k - 1)))
    (hx_mem : ∀ k, x k ∈ s) (hy_mem : ∀ k, y k ∈ s) (hxStar_mem : xStar ∈ s)
    (hx_min : ∀ k, IsMinOn (proxLinearModel f (fun z ↦ c₀ + A z) (fun _ ↦ A) r μ (y k))
      s (x (k + 1)))
    (N : ℕ) (hN : 1 ≤ N) :
    (f (c₀ + A (x N)) + r (x N)) - (f (c₀ + A xStar) + r xStar) ≤
      2 * μ * ‖x 0 - xStar‖ ^ 2 / ((N : ℝ) + 1) ^ 2 := by
  have hc : ∀ z : H, HasFDerivAt (fun w ↦ c₀ + A w) A z := fun z ↦
    (A.hasFDerivAt (x := z)).const_add c₀
  have hDc : ∀ u v : H, ‖A - A‖ ≤ 0 * ‖u - v‖ := fun _ _ ↦ by simp
  have hΦ_conv : ConvexOn ℝ s (fun z ↦ f (c₀ + A z) + r z) := by
    refine (ConvexOn.add ?_ hr_conv)
    refine ⟨hs, fun u _ v _ a b ha hb hab ↦ ?_⟩
    have haff : c₀ + A (a • u + b • v) = a • (c₀ + A u) + b • (c₀ + A v) := by
      rw [map_add, map_smul, map_smul]
      calc c₀ + (a • A u + b • A v) = (a + b) • c₀ + (a • A u + b • A v) := by rw [hab, one_smul]
        _ = a • (c₀ + A u) + b • (c₀ + A v) := by rw [add_smul, smul_add, smul_add]; abel
    dsimp only; rw [haff]; exact hf_conv.2 trivial trivial ha hb hab
  have hlin_eq : ∀ y z : H, y ∈ s → z ∈ s → f ((c₀ + A y) + A (z - y)) ≤ f (c₀ + A z) := by
    intro y z _ _
    have heq : c₀ + A y + A (z - y) = c₀ + A z := by rw [map_sub]; abel
    rw [heq]
  exact accel_prox_linear_convex_rate hs hf_conv hLf hf_lip hc hDc hr_conv hμ (by linarith)
    hΦ_conv hΦ_min hlin_eq ht0 ht_ge ht_rec hy_eq hx_mem hy_mem hxStar_mem hx_min N hN

end ProxLinearHelpers

end OptimizationDynamics.Nonconvex
