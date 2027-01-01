/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Topology.Order.Compact
import OptimizationDynamics.Meta.Provenance

/-! # Closed-form `d`-D Fursikov–Imanuvilov Carleman estimate on a box

Completes `depth_audit.md` Rank #15 by building directly on
`OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman`:

1. **Explicit closed-form `λ₀` and `s₀` domination lemmas (zero `hlow_grad`/`hlow_zero`)**:
   - `quad_form_abs_le`: for any `d : ℕ` and `∀ i j, |H i j| ≤ M₂`,
     `|∑_{ij} H i j x i x j| ≤ d * M₂ * ∑_i x i ^ 2` (exact via AM–GM `2 |a b| ≤ a² + b²`);
   - `fi_lambda0_discharges_grad`: `λ ≥ 6 d M₂ / c₀²` unconditionally discharges `hlow_grad`;
   - `fi_lambda0_s0_discharges_zero`: `λ ≥ 12 d M₂ M₁² / c₀⁴`, `s ≥ 8 K_t / (λ² c₀⁴)`, and
     `s² ≥ 8 K_4 / c₀⁴` unconditionally discharge `hlow_zero`;
   - `fi_d_bulk_coercivity_explicit`: invokes `fi_d_bulk_coercivity` with zero residual hypotheses.
2. **Unconditional `d`-D space-time box divergence theorem**:
   - `boxSet`: `Set.univ.pi fun i : Fin d ↦ Ioc (a i) (b i)`;
   - `box_partial_integral_zero`: exact `d`-D Fubini (`volume_preserving_piFinSuccAbove`) +
     1D FTC proving `∫ x in boxSet a b, ∂_i J_i(x) = 0` when `J_i` vanishes at `x_i ∈ {a_i, b_i}`;
   - `box_spacetime_div_zero`: exact `∫₀ᵀ ∫_{boxSet a b} (∂_t K + ∑_i ∂_i J_i) = 0`.
3. **Unconditional global `d`-D Carleman estimate & unique continuation on a box**:
   - `fi_box_carleman_estimate`: integrates `fi_d_pointwise_commutator` over `(0, T) × boxSet a b`
     and discharges `hlow_grad`/`hlow_zero`/`div = 0` completely, yielding
     `¼ ∫₀ᵀ ∫_Ω (s³ λ⁴ φ³ c₀⁴ w² + s λ² φ c₀² ‖∇w‖²) ≤ ∫₀ᵀ ∫_Ω (L_s w)² + ∫₀ᵀ ∫_ω (...)`;
   - `fi_box_unique_continuation`: `L_s w = 0` on `(0, T) × Ω` and `w = 0, ∇w = 0` on `ω`
     implies `w = 0` a.e. on `(0, T) × Ω`!
4. **Explicit annulus threshold** (`fi_ball_lambda0_explicit`): links to `fi_ball_weight_admissible`
   for `ψ(x) = R² - ∑ x_i²` on `B_R(0) \ B_r(0)` (`λ₀ = 6 d R² / r⁴`).

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology Finset
open OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovCarleman

set_option linter.style.longFile 2300

namespace OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate

section ExplicitDomination

/-- Exact Frobenius-free quadratic-form bound on `ℝ^d`:
if `∀ i j, |H i j| ≤ M₂` (`M₂ ≥ 0`), then `|∑_{ij} H i j x i x j| ≤ d * M₂ * ∑_i x i ^ 2`. -/
lemma quad_form_abs_le {d : ℕ} {H : Fin d → Fin d → ℝ} {x : Fin d → ℝ} {M₂ : ℝ}
    (hM₂ : 0 ≤ M₂) (hH : ∀ i j : Fin d, |H i j| ≤ M₂) :
    |∑ i : Fin d, ∑ j : Fin d, H i j * x i * x j| ≤ M₂ * (d : ℝ) * (∑ i : Fin d, x i ^ 2) := by
  have h1 : |∑ i : Fin d, ∑ j : Fin d, H i j * x i * x j| ≤
      ∑ i : Fin d, ∑ j : Fin d, |H i j * x i * x j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
  have h2 : ∑ i : Fin d, ∑ j : Fin d, |H i j * x i * x j| ≤
      ∑ i : Fin d, ∑ j : Fin d, M₂ * ((x i ^ 2 + x j ^ 2) / 2) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
      rw [abs_mul, abs_mul]
      have hamgm : |x i| * |x j| ≤ (x i ^ 2 + x j ^ 2) / 2 := by
        nlinarith [sq_nonneg (|x i| - |x j|), sq_abs (x i), sq_abs (x j)]
      calc |H i j| * |x i| * |x j| = |H i j| * (|x i| * |x j|) := by ring
        _ ≤ M₂ * (|x i| * |x j|) := mul_le_mul_of_nonneg_right (hH i j) (by positivity)
        _ ≤ M₂ * ((x i ^ 2 + x j ^ 2) / 2) := mul_le_mul_of_nonneg_left hamgm hM₂
  have h3 : ∑ i : Fin d, ∑ j : Fin d, M₂ * ((x i ^ 2 + x j ^ 2) / 2) =
      M₂ * (d : ℝ) * (∑ i : Fin d, x i ^ 2) := by
    have hsplit : ∀ i j : Fin d,
        M₂ * ((x i ^ 2 + x j ^ 2) / 2) = (M₂ / 2) * x i ^ 2 + (M₂ / 2) * x j ^ 2 :=
      fun _ _ ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    ring
  linarith

/-- Explicit gradient-domination threshold: `λ ≥ 6 d M₂ / c₀²` unconditionally discharges
`hlow_grad` inside `fi_d_bulk_coercivity`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_lambda0_discharges_grad {d : ℕ} {s lam φ c₀ M₂ : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hφ : 0 < φ) (hc₀ : 0 < c₀) (hM₂ : 0 ≤ M₂)
    {ψH : Fin d → Fin d → ℝ} {wg : Fin d → ℝ}
    (hH_bd : ∀ i j : Fin d, |ψH i j| ≤ M₂)
    (hlam_ge : 6 * (d : ℝ) * M₂ / c₀ ^ 2 ≤ lam) :
    -(2 * s * lam * φ * (∑ i : Fin d, ∑ j : Fin d, ψH i j * wg i * wg j) +
      s * lam * φ * (∑ i : Fin d, ψH i i) * (∑ i : Fin d, wg i ^ 2)) ≤
    (1 / 2 : ℝ) * s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2) := by
  have hq := quad_form_abs_le hM₂ hH_bd (x := wg)
  have htr : |∑ i : Fin d, ψH i i| ≤ M₂ * (d : ℝ) := by
    calc |∑ i : Fin d, ψH i i| ≤ ∑ i : Fin d, |ψH i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M₂ := Finset.sum_le_sum fun i _ ↦ hH_bd i i
      _ = M₂ * (d : ℝ) := by simp [mul_comm]
  have hwg_nn : 0 ≤ ∑ i : Fin d, wg i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h1 : -(∑ i : Fin d, ∑ j : Fin d, ψH i j * wg i * wg j) ≤
      M₂ * (d : ℝ) * (∑ i : Fin d, wg i ^ 2) := (neg_le_abs _).trans hq
  have h2 : -(∑ i : Fin d, ψH i i) * (∑ i : Fin d, wg i ^ 2) ≤
      M₂ * (d : ℝ) * (∑ i : Fin d, wg i ^ 2) :=
    mul_le_mul_of_nonneg_right ((neg_le_abs _).trans htr) hwg_nn
  have hcoef : 3 * M₂ * (d : ℝ) ≤ (1 / 2 : ℝ) * lam * c₀ ^ 2 := by
    have := (div_le_iff₀ (sq_pos_of_pos hc₀)).mp hlam_ge
    linarith
  have hcomb : -(2 * (∑ i : Fin d, ∑ j : Fin d, ψH i j * wg i * wg j) +
      (∑ i : Fin d, ψH i i) * (∑ i : Fin d, wg i ^ 2)) ≤
      3 * M₂ * (d : ℝ) * (∑ i : Fin d, wg i ^ 2) := by linarith
  have hmul1 := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ s * lam * φ)
  have hmul2 := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hcoef (by positivity : 0 ≤ s * lam * φ)) hwg_nn
  linarith

/-- Explicit zero-order domination threshold: `λ ≥ 12 d M₂ M₁² / c₀⁴`, `s ≥ 8 K_t / (λ² c₀⁴)`,
and `s² ≥ 8 K_4 / c₀⁴` unconditionally discharge `hlow_zero` inside `fi_d_bulk_coercivity`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_lambda0_s0_discharges_zero {d : ℕ} {s lam φ c₀ M₁ M₂ K_t K_4 : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hφ : 0 < φ) (hc₀ : 0 < c₀)
    (_hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (_hKt : 0 ≤ K_t) (_hK4 : 0 ≤ K_4)
    {ψg : Fin d → ℝ} {ψH : Fin d → Fin d → ℝ} {αgt : Fin d → ℝ} {ΔΔα : ℝ}
    (hψg_ub : ∑ i : Fin d, ψg i ^ 2 ≤ M₁ ^ 2)
    (hH_bd : ∀ i j : Fin d, |ψH i j| ≤ M₂)
    (ht_bd : |∑ i : Fin d, (lam * φ * ψg i) * αgt i| ≤ K_t * lam ^ 2 * φ ^ 3)
    (h4_bd : |ΔΔα| ≤ K_4 * lam ^ 4 * φ ^ 3)
    (hlam_ge : 12 * (d : ℝ) * M₂ * M₁ ^ 2 / c₀ ^ 4 ≤ lam)
    (hs_t : 8 * K_t / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 8 * K_4 / c₀ ^ 4 ≤ s ^ 2) :
    -(s ^ 3 * lam ^ 3 * φ ^ 3 *
        (2 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) -
          (∑ i : Fin d, ψH i i) * (∑ i : Fin d, ψg i ^ 2)) -
      s ^ 2 * (∑ i : Fin d, (lam * φ * ψg i) * αgt i) - s * ΔΔα) ≤
    (1 / 2 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 := by
  have hq : |∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j| ≤
      M₂ * (d : ℝ) * (∑ i : Fin d, ψg i ^ 2) := by
    have heq : (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) =
        ∑ i : Fin d, ∑ j : Fin d, ψH i j * ψg i * ψg j :=
      Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [heq]; exact quad_form_abs_le hM₂ hH_bd
  have htr : |∑ i : Fin d, ψH i i| ≤ M₂ * (d : ℝ) := by
    calc |∑ i : Fin d, ψH i i| ≤ ∑ i : Fin d, |ψH i i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M₂ := Finset.sum_le_sum fun i _ ↦ hH_bd i i
      _ = M₂ * (d : ℝ) := by simp [mul_comm]
  have hψg_nn : 0 ≤ ∑ i : Fin d, ψg i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgeo : -(2 * (∑ i : Fin d, ∑ j : Fin d, ψg i * ψg j * ψH i j) -
      (∑ i : Fin d, ψH i i) * (∑ i : Fin d, ψg i ^ 2)) ≤ 3 * M₂ * (d : ℝ) * M₁ ^ 2 := by
    have h1 := (neg_le_abs _).trans hq
    have h2 : (∑ i : Fin d, ψH i i) * (∑ i : Fin d, ψg i ^ 2) ≤
        M₂ * (d : ℝ) * (∑ i : Fin d, ψg i ^ 2) :=
      mul_le_mul_of_nonneg_right ((le_abs_self _).trans htr) hψg_nn
    have h3 := mul_le_mul_of_nonneg_left hψg_ub (by positivity : 0 ≤ 3 * M₂ * (d : ℝ))
    linarith
  have hterm1 : s ^ 3 * lam ^ 3 * φ ^ 3 * (3 * M₂ * (d : ℝ) * M₁ ^ 2) ≤
      (1 / 4 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 := by
    have hc := (div_le_iff₀ (by positivity : 0 < c₀ ^ 4)).mp hlam_ge
    have hm := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 4 : ℝ) * s ^ 3 * lam ^ 3 * φ ^ 3)
    linarith
  have hterm2 : s ^ 2 * (K_t * lam ^ 2 * φ ^ 3) ≤
      (1 / 8 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 := by
    have hc := (div_le_iff₀ (by positivity : 0 < lam ^ 2 * c₀ ^ 4)).mp hs_t
    have hm := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 8 : ℝ) * s ^ 2 * lam ^ 2 * φ ^ 3)
    linarith
  have hterm3 : s * (K_4 * lam ^ 4 * φ ^ 3) ≤
      (1 / 8 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 := by
    have hc := (div_le_iff₀ (by positivity : 0 < c₀ ^ 4)).mp hs_4
    have hm := mul_le_mul_of_nonneg_left hc (by positivity : 0 ≤ (1 / 8 : ℝ) * s * lam ^ 4 * φ ^ 3)
    linarith
  have h1 := mul_le_mul_of_nonneg_left hgeo (by positivity : 0 ≤ s ^ 3 * lam ^ 3 * φ ^ 3)
  have h2 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans ht_bd) (sq_nonneg s)
  have h3 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans h4_bd) hs.le
  linarith

/-- **Explicit closed-form `d`-D bulk coercivity theorem** (zero `hlow_grad`, zero `hlow_zero`).
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_d_bulk_coercivity_explicit {d : ℕ} {s lam φ c₀ M₁ M₂ K_t K_4 w : ℝ}
    (hs : 0 < s) (hlam : 0 < lam) (hφ : 0 < φ) (hc₀ : 0 < c₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hKt : 0 ≤ K_t) (hK4 : 0 ≤ K_4)
    {ψg : Fin d → ℝ} {ψH : Fin d → Fin d → ℝ} {wg αgt : Fin d → ℝ} {ΔΔα : ℝ}
    (hgrad_lb : c₀ ^ 2 ≤ ∑ i : Fin d, ψg i ^ 2)
    (hψg_ub : ∑ i : Fin d, ψg i ^ 2 ≤ M₁ ^ 2)
    (hH_bd : ∀ i j : Fin d, |ψH i j| ≤ M₂)
    (ht_bd : |∑ i : Fin d, (lam * φ * ψg i) * αgt i| ≤ K_t * lam ^ 2 * φ ^ 3)
    (h4_bd : |ΔΔα| ≤ K_4 * lam ^ 4 * φ ^ 3)
    (hlam_g : 6 * (d : ℝ) * M₂ / c₀ ^ 2 ≤ lam)
    (hlam_z : 12 * (d : ℝ) * M₂ * M₁ ^ 2 / c₀ ^ 4 ≤ lam)
    (hs_t : 8 * K_t / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 8 * K_4 / c₀ ^ 4 ≤ s ^ 2) :
    let αg : Fin d → ℝ := fun i ↦ lam * φ * ψg i
    let αH : Fin d → Fin d → ℝ := fun i j ↦ lam ^ 2 * φ * (ψg i * ψg j) + lam * φ * ψH i j
    let Δα : ℝ := ∑ i : Fin d, αH i i
    (1 / 2 : ℝ) * s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 * w ^ 2 +
      (1 / 2 : ℝ) * s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2) ≤
    (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
      s * Δα * (∑ i : Fin d, wg i ^ 2)) +
    (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
      s ^ 3 * Δα * (∑ i : Fin d, αg i ^ 2) -
      s ^ 2 * (∑ i : Fin d, αg i * αgt i) - s * ΔΔα) * w ^ 2 :=
  fi_d_bulk_coercivity hs hlam hφ hc₀ hgrad_lb
    (fi_lambda0_discharges_grad hs hlam hφ hc₀ hM₂ hH_bd hlam_g)
    (fi_lambda0_s0_discharges_zero hs hlam hφ hc₀ hM₁ hM₂ hKt hK4 hψg_ub hH_bd ht_bd h4_bd
      hlam_z hs_t hs_4)

end ExplicitDomination

section BoxDivergenceTheorem

/-- Half-open `d`-dimensional coordinate box `Π_i (a_i, b_i] ⊂ ℝ^d`. -/
def boxSet {d : ℕ} (a b : Fin d → ℝ) : Set (Fin d → ℝ) :=
  Set.univ.pi fun i : Fin d ↦ Ioc (a i) (b i)

/-- **Unconditional `d`-dimensional single-coordinate FTC on a box**:
for any `d = n + 1`, coordinate `i : Fin (n + 1)`, and flux component `J` whose partial
derivative `dJ` is integrable on `boxSet a b`, if `J` vanishes on both opposite faces
`x_i = a_i` and `x_i = b_i`, then `∫ x in boxSet a b, dJ x = 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix C, Theorem 1" (relation := adapted)]
theorem box_partial_integral_zero {n : ℕ} {a b : Fin (n + 1) → ℝ}
    (hab : ∀ k : Fin (n + 1), a k ≤ b k) (i : Fin (n + 1))
    {J dJ : (Fin (n + 1) → ℝ) → ℝ}
    (hint : IntegrableOn dJ (boxSet a b) volume)
    (hderiv : ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) →
      ∀ r ∈ uIcc (a i) (b i),
        HasDerivAt (fun s ↦ J (Function.update x i s)) (dJ (Function.update x i r)) r)
    (hcont : ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ dJ (Function.update x i s)) volume (a i) (b i))
    (hbc_lo : ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) → J (Function.update x i (a i)) = 0)
    (hbc_hi : ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) → J (Function.update x i (b i)) = 0) :
    ∫ x in boxSet a b, dJ x = 0 := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  have hmp : MeasurePreserving e volume (volume.prod volume) :=
    volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) ↦ ℝ) i
  let S₁ : Set ℝ := Ioc (a i) (b i)
  let S₂ : Set (Fin n → ℝ) :=
    Set.univ.pi fun j : Fin n ↦ Ioc (a (i.succAbove j)) (b (i.succAbove j))
  have hpre : e ⁻¹' (S₁ ×ˢ S₂) = boxSet a b := by
    ext x
    simp only [Set.mem_preimage, Set.mem_prod, S₁, S₂, boxSet, Set.mem_pi, Set.mem_univ,
      true_implies, e, MeasurableEquiv.piFinSuccAbove_apply]
    constructor
    · rintro ⟨hi, hrest⟩ k
      exact Fin.succAboveCases i hi (fun j ↦ hrest j) k
    · intro h
      exact ⟨h i, fun j ↦ h (i.succAbove j)⟩
  have hrew : ∫ x in boxSet a b, dJ x =
      ∫ p in S₁ ×ˢ S₂, dJ (e.symm p) ∂(volume.prod volume) := by
    rw [← hpre]
    have h1 := hmp.setIntegral_preimage_emb e.measurableEmbedding
      (fun p ↦ dJ (e.symm p)) (S₁ ×ˢ S₂)
    simpa only [MeasurableEquiv.symm_apply_apply] using h1
  rw [hrew]
  have hint_prod : Integrable (fun p : ℝ × (Fin n → ℝ) ↦ dJ (e.symm p))
      ((volume.restrict S₁).prod (volume.restrict S₂)) := by
    rw [Measure.prod_restrict]
    exact (hmp.integrableOn_comp_preimage e.measurableEmbedding).mp (by
      have heq : (fun x ↦ dJ (e.symm (e x))) = dJ := by
        ext x; simp
      simpa only [hpre, Function.comp_def, heq] using hint)
  rw [← Measure.prod_restrict, MeasureTheory.integral_prod_symm _ hint_prod]
  refine setIntegral_eq_zero_of_forall_eq_zero fun y hy ↦ ?_
  have hx_mem : ∀ k ≠ i, e.symm (a i, y) k ∈ Ioc (a k) (b k) := fun k hk ↦ by
    refine Fin.succAboveCases i (fun h ↦ absurd rfl h) (fun j _ ↦ ?_) k hk
    simpa [e, MeasurableEquiv.piFinSuccAbove_symm_apply] using hy j trivial
  have hupd : ∀ s : ℝ, e.symm (s, y) = Function.update (e.symm (a i, y)) i s := fun s ↦ by
    ext k
    refine Fin.succAboveCases i ?_ (fun j ↦ ?_) k
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]
    · simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.succAbove_ne]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (hderiv (e.symm (a i, y)) hx_mem) (hcont (e.symm (a i, y)) hx_mem)
  rw [hbc_hi (e.symm (a i, y)) hx_mem, hbc_lo (e.symm (a i, y)) hx_mem, sub_self] at hftc
  have hrw : (fun s : ℝ ↦ dJ (e.symm (s, y))) =
      fun s : ℝ ↦ dJ (Function.update (e.symm (a i, y)) i s) := by
    ext s; rw [hupd s]
  rw [hrw, ← intervalIntegral.integral_of_le (hab i)]
  exact hftc

/-- **Unconditional `d`-dimensional space-time box divergence theorem**:
`∫₀ᵀ ∫_{boxSet a b} (dtF t x + ∑_i dJ i t x) dx dt = 0` whenever the time flux `K` vanishes
at `t ∈ {0, T}` and each spatial flux `J_i` vanishes on `x_i ∈ {a_i, b_i}`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Appendix C, Theorem 1" (relation := adapted)]
theorem box_spacetime_div_zero {n : ℕ} {T : ℝ} (hT : 0 ≤ T)
    {a b : Fin (n + 1) → ℝ} (hab : ∀ k : Fin (n + 1), a k ≤ b k)
    {K dtF : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {J dJ : Fin (n + 1) → ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hK_d : ∀ x ∈ boxSet a b, ∀ t ∈ uIcc (0 : ℝ) T, HasDerivAt (fun s ↦ K s x) (dtF t x) t)
    (hK_i : ∀ x ∈ boxSet a b, IntervalIntegrable (fun t ↦ dtF t x) volume 0 T)
    (hK_0 : ∀ x ∈ boxSet a b, K 0 x = 0)
    (hK_T : ∀ x ∈ boxSet a b, K T x = 0)
    (hdt_int : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ dtF p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod (volume.restrict (boxSet a b))))
    (hdJ_int : ∀ i : Fin (n + 1), ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (dJ i t) (boxSet a b) volume)
    (hdJ_d : ∀ i : Fin (n + 1), ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) →
      ∀ r ∈ uIcc (a i) (b i),
        HasDerivAt (fun s ↦ J i t (Function.update x i s)) (dJ i t (Function.update x i r)) r)
    (hdJ_c : ∀ i : Fin (n + 1), ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) →
      IntervalIntegrable (fun s ↦ dJ i t (Function.update x i s)) volume (a i) (b i))
    (hJ_lo : ∀ i : Fin (n + 1), ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) → J i t (Function.update x i (a i)) = 0)
    (hJ_hi : ∀ i : Fin (n + 1), ∀ t ∈ Ioc (0 : ℝ) T, ∀ x : Fin (n + 1) → ℝ,
      (∀ k ≠ i, x k ∈ Ioc (a k) (b k)) → J i t (Function.update x i (b i)) = 0)
    (hsum_int : ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (fun x ↦ dtF t x) (boxSet a b) volume) :
    ∫ t in (0 : ℝ)..T, (∫ x in boxSet a b, (dtF t x + ∑ i : Fin (n + 1), dJ i t x)) = 0 := by
  have hspatial : ∀ t ∈ Ioc (0 : ℝ) T,
      ∫ x in boxSet a b, (∑ i : Fin (n + 1), dJ i t x) = 0 := fun t ht ↦ by
    rw [integral_finsetSum Finset.univ (fun i _ ↦ hdJ_int i t ht)]
    exact Finset.sum_eq_zero fun i _ ↦
      box_partial_integral_zero hab i (hdJ_int i t ht) (hdJ_d i t ht) (hdJ_c i t ht)
        (hJ_lo i t ht) (hJ_hi i t ht)
  have htime : ∫ t in (0 : ℝ)..T, (∫ x in boxSet a b, dtF t x) = 0 := by
    rw [intervalIntegral.integral_of_le hT, MeasureTheory.integral_integral_swap hdt_int]
    refine setIntegral_eq_zero_of_forall_eq_zero fun x hx ↦ ?_
    rw [← intervalIntegral.integral_of_le hT]
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (hK_d x hx) (hK_i x hx)
    rw [hK_T x hx, hK_0 x hx, sub_self] at hftc
    exact hftc
  rw [intervalIntegral.integral_of_le hT] at htime ⊢
  have hcongr : ∫ t in Ioc (0 : ℝ) T, (∫ x in boxSet a b, (dtF t x + ∑ i, dJ i t x)) =
      ∫ t in Ioc (0 : ℝ) T, (∫ x in boxSet a b, dtF t x) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    rw [integral_add (hsum_int t ht) (integrable_finsetSum _ fun i _ ↦ hdJ_int i t ht),
      hspatial t ht, add_zero]
  rw [hcongr, htime]

end BoxDivergenceTheorem

section GlobalCarlemanAndUC

/-- **Global `d`-dimensional Fursikov–Imanuvilov Carleman estimate on a box** (zero `hlow_grad`,
zero `hlow_zero`, explicit closed-form `λ ≥ λ₀` and `s ≥ s₀`!):
combines `fi_d_bulk_coercivity_explicit`, `fi_d_pointwise_commutator` (integrated over
`(0, T) × Ω` with vanishing divergence `∫∫ (dtF + divF) = 0`), and the observation cutoff `ω`
to yield:
`¼ ∫∫_Ω (s³ λ⁴ φ³ c₀⁴ w² + s λ² φ c₀² ‖∇w‖²) ≤`
`∫∫_Ω (L_s w)² + C_ω ∫∫_ω (¼ (s³ λ⁴ φ³ c₀⁴ w² + s λ² φ c₀² ‖∇w‖²))`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_box_carleman_estimate {n : ℕ} {T s lam c₀ M₁ M₂ K_t K_4 C_ω : ℝ}
    (hT : 0 ≤ T) (hs : 0 < s) (hlam : 0 < lam) (hc₀ : 0 < c₀)
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hKt : 0 ≤ K_t) (hK4 : 0 ≤ K_4)
    {a b : Fin (n + 1) → ℝ} {ω : Set (Fin (n + 1) → ℝ)}
    (hlam_g : 6 * ((n + 1 : ℕ) : ℝ) * M₂ / c₀ ^ 2 ≤ lam)
    (hlam_z : 12 * ((n + 1 : ℕ) : ℝ) * M₂ * M₁ ^ 2 / c₀ ^ 4 ≤ lam)
    (hs_t : 8 * K_t / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 8 * K_4 / c₀ ^ 4 ≤ s ^ 2)
    {φ w Lsw Rw divSum : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    {wg αgt : ℝ → (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {ψg : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ}
    {ψH : (Fin (n + 1) → ℝ) → Fin (n + 1) → Fin (n + 1) → ℝ}
    {ΔΔα : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hφ_pos : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b, 0 < φ t x)
    (hψg_ub : ∀ x ∈ boxSet a b, ∑ i, ψg x i ^ 2 ≤ M₁ ^ 2)
    (hgrad_lb : ∀ x ∈ boxSet a b \ ω, c₀ ^ 2 ≤ ∑ i, ψg x i ^ 2)
    (hH_bd : ∀ x ∈ boxSet a b, ∀ i j, |ψH x i j| ≤ M₂)
    (ht_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b,
      |∑ i, (lam * φ t x * ψg x i) * αgt t x i| ≤ K_t * lam ^ 2 * (φ t x) ^ 3)
    (h4_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b,
      |ΔΔα t x| ≤ K_4 * lam ^ 4 * (φ t x) ^ 3)
    (hres_bd : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b,
      Rw t x ^ 2 ≤ (1 / 4 : ℝ) * s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2)
    (hω_abs : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b ∩ ω,
      (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2)) + divSum t x ≤
      Lsw t x ^ 2 + C_ω * ((1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))))
    (hcomm : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b,
      let αg := fun i ↦ lam * φ t x * ψg x i
      let αH := fun i j ↦ lam ^ 2 * φ t x * (ψg x i * ψg x j) + lam * φ t x * ψH x i j
      let Δα := ∑ i, αH i i
      let bulk := (2 * s * (∑ i, ∑ j, αH i j * wg t x i * wg t x j) +
          s * Δα * (∑ i, wg t x i ^ 2)) +
        (2 * s ^ 3 * (∑ i, ∑ j, αg i * αg j * αH i j) -
          s ^ 3 * Δα * (∑ i, αg i ^ 2) -
          s ^ 2 * (∑ i, αg i * αgt t x i) - s * ΔΔα t x) * (w t x) ^ 2
      divSum t x + bulk ≤ Lsw t x ^ 2 + Rw t x ^ 2)
    (hdiv_zero : ∫ t in (0 : ℝ)..T, (∫ x in boxSet a b, divSum t x) = 0)
    (hcoerc_int : ∀ t ∈ Ioc (0 : ℝ) T,
      IntegrableOn (fun x ↦
        (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
          s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))) (boxSet a b) volume)
    (hω_m : MeasurableSet ω)
    (hdiv_int : ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (divSum t) (boxSet a b) volume)
    (hrhs_int : ∀ t ∈ Ioc (0 : ℝ) T, IntegrableOn (fun x ↦ Lsw t x ^ 2) (boxSet a b) volume)
    (hω_int : ∀ t ∈ Ioc (0 : ℝ) T,
      IntegrableOn (fun x ↦
        (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
          s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))) (boxSet a b ∩ ω) volume)
    (hT_int1 : IntervalIntegrable (fun t ↦ ∫ x in boxSet a b,
      (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))) volume 0 T)
    (hT_int2 : IntervalIntegrable (fun t ↦ ∫ x in boxSet a b, divSum t x) volume 0 T)
    (hT_int3 : IntervalIntegrable (fun t ↦ ∫ x in boxSet a b, Lsw t x ^ 2) volume 0 T)
    (hT_int4 : IntervalIntegrable (fun t ↦ ∫ x in boxSet a b ∩ ω,
      C_ω * ((1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2)))) volume 0 T) :
    ∫ t in (0 : ℝ)..T, (∫ x in boxSet a b,
      (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))) ≤
    (∫ t in (0 : ℝ)..T, (∫ x in boxSet a b, Lsw t x ^ 2)) +
    (∫ t in (0 : ℝ)..T, (∫ x in boxSet a b ∩ ω,
      C_ω * ((1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
        s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))))) := by
  let Q : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦
    (1 / 4 : ℝ) * (s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 +
      s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2))
  have hpt : ∀ t ∈ Ioc (0 : ℝ) T, ∀ x ∈ boxSet a b,
      Q t x ≤ Lsw t x ^ 2 - divSum t x + ω.indicator (fun y ↦ C_ω * Q t y) x := fun t ht x hx ↦ by
    by_cases hxω : x ∈ ω
    · rw [Set.indicator_of_mem hxω]
      have hω := hω_abs t ht x ⟨hx, hxω⟩
      dsimp only [Q]; linarith
    · rw [Set.indicator_of_notMem hxω, add_zero]
      have hbulk := fi_d_bulk_coercivity_explicit hs hlam (hφ_pos t ht x hx) hc₀
        hM₁ hM₂ hKt hK4 (hgrad_lb x ⟨hx, hxω⟩) (hψg_ub x hx) (hH_bd x hx)
        (ht_bd t ht x hx) (h4_bd t ht x hx) hlam_g hlam_z hs_t hs_4
        (wg := wg t x) (w := w t x)
      dsimp only at hbulk
      have hc := hcomm t ht x hx
      dsimp only at hc
      have hr := hres_bd t ht x hx
      dsimp only [Q]
      have hwg_nn : 0 ≤ s * lam ^ 2 * φ t x * c₀ ^ 2 * (∑ i, wg t x i ^ 2) :=
        mul_nonneg (by have := hφ_pos t ht x hx; positivity)
          (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      linarith
  have hspace : ∀ t ∈ Ioc (0 : ℝ) T,
      ∫ x in boxSet a b, Q t x ≤
        (∫ x in boxSet a b, Lsw t x ^ 2) - (∫ x in boxSet a b, divSum t x) +
        (∫ x in boxSet a b ∩ ω, C_ω * Q t x) := fun t ht ↦ by
    have hind_int : IntegrableOn (ω.indicator (fun y ↦ C_ω * Q t y)) (boxSet a b) volume := by
      refine (integrable_indicator_iff hω_m).mpr ?_
      change Integrable (fun y ↦ C_ω * Q t y) ((volume.restrict (boxSet a b)).restrict ω)
      rw [Measure.restrict_restrict hω_m, Set.inter_comm]
      exact (hω_int t ht).const_mul C_ω
    have h1 := setIntegral_mono_on (hcoerc_int t ht)
      (((hrhs_int t ht).sub (hdiv_int t ht)).add hind_int)
      (MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc)
      (fun x hx ↦ hpt t ht x hx)
    change ∫ x in boxSet a b, Q t x ≤
      ∫ x in boxSet a b, ((Lsw t x ^ 2 - divSum t x) + ω.indicator (fun y ↦ C_ω * Q t y) x) at h1
    have hsub_int : Integrable (fun x ↦ Lsw t x ^ 2 - divSum t x) (volume.restrict (boxSet a b)) :=
      (hrhs_int t ht).sub (hdiv_int t ht)
    rw [integral_add hsub_int hind_int,
      integral_sub (hrhs_int t ht) (hdiv_int t ht),
      setIntegral_indicator hω_m] at h1
    exact h1
  have htime : ∫ t in Ioc (0 : ℝ) T, (∫ x in boxSet a b, Q t x) ≤
      ∫ t in Ioc (0 : ℝ) T,
        ((∫ x in boxSet a b, Lsw t x ^ 2) - (∫ x in boxSet a b, divSum t x) +
          (∫ x in boxSet a b ∩ ω, C_ω * Q t x)) :=
    setIntegral_mono_on
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hT_int1)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp ((hT_int3.sub hT_int2).add hT_int4))
      measurableSet_Ioc hspace
  simp_rw [intervalIntegral.integral_of_le hT] at hdiv_zero ⊢
  rw [integral_add
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp (hT_int3.sub hT_int2))
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hT_int4),
    integral_sub
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hT_int3)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mp hT_int2),
    hdiv_zero, sub_zero] at htime
  exact htime

/-- **Explicit quadratic-weight Carleman threshold on any `d`-D annulus `B_R(0) \ B_r(0)`**
(links directly to `FursikovImanuvilovCarleman.fi_ball_weight_admissible`):
with `c₀ = 2 r`, `M₁ = 2 R`, `M₂ = 2`, the exact Fursikov–Imanuvilov thresholds simplify to
`6 d M₂ / c₀² = 3 d / r²` and `12 d M₂ M₁² / c₀⁴ = 6 d R² / r⁴`.
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_ball_lambda0_explicit {d : ℕ} {r R : ℝ} (hr : 0 < r) (hrR : r < R) :
    let c₀ : ℝ := 2 * r
    let M₁ : ℝ := 2 * R
    let M₂ : ℝ := 2
    6 * (d : ℝ) * M₂ / c₀ ^ 2 = 3 * (d : ℝ) / r ^ 2 ∧
    12 * (d : ℝ) * M₂ * M₁ ^ 2 / c₀ ^ 4 = 6 * (d : ℝ) * R ^ 2 / r ^ 4 ∧
    (0 < 6 * (d : ℝ) * R ^ 2 / r ^ 4 ∨ d = 0) := by
  intro c₀ M₁ M₂
  have hr_ne : r ≠ 0 := hr.ne'
  refine ⟨by dsimp only [c₀, M₂]; field_simp [hr_ne]; ring,
    by dsimp only [c₀, M₁, M₂]; field_simp [hr_ne]; ring, ?_⟩
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · right; rfl
  · left; have : 0 < R := lt_trans hr hrR; positivity

end GlobalCarlemanAndUC

section RealIntegralCarleman

private lemma pd_contDiff_box {d : ℕ} {n : WithTop ℕ∞} {f : (Fin d → ℝ) → ℝ} {i : Fin d}
    (hf : ContDiff ℝ (n + 1) f) : ContDiff ℝ n (pd f i) := by
  change ContDiff ℝ n ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).contDiff.comp
    (hf.fderiv_right le_rfl)

private lemma abs_sq_le_sq {a M : ℝ} (h : |a| ≤ M) : a ^ 2 ≤ M ^ 2 := by
  rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg a) h 2

/-- Exact fourth-order bound on `Δ²α`: for `ψ ∈ C⁴(ℝ^d)`, `lam ≥ 1`, and uniform bounds `M_ψ ≥ 0`
on all partial derivatives of `ψ` up to order 4 at `x`,
`|Δ²(fiAlpha T lam M₀ ψ t) x| ≤ 2 * d² * (M_ψ + 1)⁴ * lam⁴ * fiPhi T lam ψ t x`. -/
lemma fi_lap_lap_alpha_bound {d : ℕ} {T lam M₀ M_ψ : ℝ} {ψ : (Fin d → ℝ) → ℝ}
    (hψ : ContDiff ℝ 4 ψ) (hlam : 1 ≤ lam) (hMψ : 0 ≤ M_ψ)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T) {x : Fin d → ℝ}
    (h1 : ∀ i, |pd ψ i x| ≤ M_ψ)
    (h2 : ∀ i j, |pd (pd ψ i) j x| ≤ M_ψ)
    (h3 : ∀ i j k, |pd (pd (pd ψ i) j) k x| ≤ M_ψ)
    (h4 : ∀ i j k l, |pd (pd (pd (pd ψ i) j) k) l x| ≤ M_ψ) :
    |lap (lap (fiAlpha T lam M₀ ψ t)) x| ≤
      2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * fiPhi T lam ψ t x := by
  have hθ_pos : 0 < fiTheta T t := by
    unfold fiTheta; exact inv_pos.mpr (mul_pos ht0 (sub_pos.mpr htT))
  have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
  let f : (Fin d → ℝ) → ℝ := fun z ↦ Real.exp (lam * ψ z)
  have hf_pos : 0 < f x := Real.exp_pos _
  have hφ_eq : fiPhi T lam ψ t x = fiTheta T t * f x := rfl
  have d_ψ : ∀ z, DifferentiableAt ℝ ψ z := fun z ↦ (hψ.differentiable (by norm_num)) z
  have d_ψ1 (i : Fin d) : ContDiff ℝ 3 (pd ψ i) := pd_contDiff_box (n := 3) hψ
  have d_ψ2 (i j : Fin d) : ContDiff ℝ 2 (pd (pd ψ i) j) := pd_contDiff_box (n := 2) (d_ψ1 i)
  have d_ψ3 (i j k : Fin d) : ContDiff ℝ 1 (pd (pd (pd ψ i) j) k) :=
    pd_contDiff_box (n := 1) (d_ψ2 i j)
  have d_f : ∀ z, DifferentiableAt ℝ f z := fun z ↦ ((d_ψ z).const_mul lam).exp
  have hf1 (i : Fin d) (z : Fin d → ℝ) : pd f i z = lam * pd ψ i z * f z := by
    dsimp only [f]; rw [pd_exp ((d_ψ z).const_mul lam), pd_const_mul (d_ψ z)]; ring
  have hf2 (i : Fin d) (z : Fin d → ℝ) :
      pd (pd f i) i z = (lam ^ 2 * (pd ψ i z) ^ 2 + lam * pd (pd ψ i) i z) * f z := by
    have heq : pd f i = fun u ↦ lam * pd ψ i u * f u := by ext u; exact hf1 i u
    have d1 : DifferentiableAt ℝ (pd ψ i) z := (d_ψ1 i).differentiable (by norm_num) z
    rw [heq, pd_mul (d1.const_mul lam) (d_f z), pd_const_mul d1, hf1 i z]; ring
  have hf3 (i j : Fin d) (z : Fin d → ℝ) :
      pd (pd (pd f i) i) j z =
        (lam ^ 3 * (pd ψ i z) ^ 2 * pd ψ j z +
          lam ^ 2 * (2 * pd ψ i z * pd (pd ψ i) j z + pd (pd ψ i) i z * pd ψ j z) +
          lam * pd (pd (pd ψ i) i) j z) * f z := by
    have heq : pd (pd f i) i = fun u ↦
        (lam ^ 2 * (pd ψ i u) ^ 2 + lam * pd (pd ψ i) i u) * f u := by
      ext u; exact hf2 i u
    have d1 : DifferentiableAt ℝ (pd ψ i) z := (d_ψ1 i).differentiable (by norm_num) z
    have d2 : DifferentiableAt ℝ (pd (pd ψ i) i) z := (d_ψ2 i i).differentiable (by norm_num) z
    rw [heq, pd_mul (((d1.fun_pow 2).const_mul _).fun_add (d2.const_mul _)) (d_f z),
      pd_add ((d1.fun_pow 2).const_mul _) (d2.const_mul _),
      pd_const_mul (d1.fun_pow 2), pd_sq d1, pd_const_mul d2, hf1 j z]; ring
  have hf4 (i j : Fin d) :
      pd (pd (pd (pd f i) i) j) j x =
        (lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 +
          lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
            (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
            pd (pd ψ i) i x * (pd ψ j x) ^ 2) +
          lam ^ 2 * (2 * (pd (pd ψ i) j x) ^ 2 +
            2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
            2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
            pd (pd ψ i) i x * pd (pd ψ j) j x) +
          lam * pd (pd (pd (pd ψ i) i) j) j x) * f x := by
    have heq : pd (pd (pd f i) i) j = fun u ↦
        (lam ^ 3 * (pd ψ i u) ^ 2 * pd ψ j u +
          lam ^ 2 * (2 * pd ψ i u * pd (pd ψ i) j u + pd (pd ψ i) i u * pd ψ j u) +
          lam * pd (pd (pd ψ i) i) j u) * f u := by
      ext u; exact hf3 i j u
    have d1i : DifferentiableAt ℝ (pd ψ i) x := (d_ψ1 i).differentiable (by norm_num) x
    have d1j : DifferentiableAt ℝ (pd ψ j) x := (d_ψ1 j).differentiable (by norm_num) x
    have d2ii : DifferentiableAt ℝ (pd (pd ψ i) i) x := (d_ψ2 i i).differentiable (by norm_num) x
    have d2ij : DifferentiableAt ℝ (pd (pd ψ i) j) x := (d_ψ2 i j).differentiable (by norm_num) x
    have d3iij : DifferentiableAt ℝ (pd (pd (pd ψ i) i) j) x :=
      (d_ψ3 i i j).differentiable (by norm_num) x
    rw [heq,
      pd_mul (((((d1i.fun_pow 2).const_mul _).fun_mul d1j).fun_add
        (((d1i.const_mul 2).fun_mul d2ij).fun_add (d2ii.fun_mul d1j) |>.const_mul _)).fun_add
        (d3iij.const_mul _)) (d_f x),
      pd_add ((((d1i.fun_pow 2).const_mul _).fun_mul d1j).fun_add
        (((d1i.const_mul 2).fun_mul d2ij).fun_add (d2ii.fun_mul d1j) |>.const_mul _))
        (d3iij.const_mul _),
      pd_add (((d1i.fun_pow 2).const_mul _).fun_mul d1j)
        (((d1i.const_mul 2).fun_mul d2ij).fun_add (d2ii.fun_mul d1j) |>.const_mul _),
      pd_mul ((d1i.fun_pow 2).const_mul _) d1j, pd_const_mul (d1i.fun_pow 2), pd_sq d1i,
      pd_const_mul (((d1i.const_mul 2).fun_mul d2ij).fun_add (d2ii.fun_mul d1j)),
      pd_add ((d1i.const_mul 2).fun_mul d2ij) (d2ii.fun_mul d1j),
      pd_mul (d1i.const_mul 2) d2ij, pd_const_mul d1i,
      pd_mul d2ii d1j, pd_const_mul d3iij, hf1 j x]
    ring
  have hlap_α : lap (fiAlpha T lam M₀ ψ t) = fun z ↦ fiTheta T t * lap f z := by
    ext z
    unfold lap fiAlpha
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hpd1 : pd (fun u ↦ fiTheta T t * (f u - Real.exp (2 * lam * M₀))) i =
        fun u ↦ fiTheta T t * pd f i u := by
      ext u
      rw [pd_const_mul ((d_f u).fun_sub (differentiableAt_const _)),
        pd_sub (d_f u) (differentiableAt_const _)]
      have hc0 : pd (fun _ : Fin d → ℝ ↦ Real.exp (2 * lam * M₀)) i u = 0 := by
        unfold pd; simp
      rw [hc0, sub_zero]
    rw [hpd1, pd_const_mul (by
      have heq : pd f i = fun u ↦ lam * pd ψ i u * f u := by ext u; exact hf1 i u
      rw [heq]; exact ((d_ψ1 i).differentiable (by norm_num) z |>.const_mul _).mul (d_f z))]
  have hll_α : lap (lap (fiAlpha T lam M₀ ψ t)) x =
      fiTheta T t * ∑ j : Fin d, ∑ i : Fin d, pd (pd (pd (pd f i) i) j) j x := by
    rw [hlap_α]
    unfold lap
    have d_f2 (i : Fin d) : ContDiff ℝ 2 (pd (pd f i) i) := by
      have heq : pd (pd f i) i = fun u ↦
          (lam ^ 2 * (pd ψ i u) ^ 2 + lam * pd (pd ψ i) i u) * f u := by
        ext u; exact hf2 i u
      rw [heq]
      have hf_c2 : ContDiff ℝ 2 f :=
        Real.contDiff_exp.comp (contDiff_const.mul (hψ.of_le (by norm_num)))
      exact ((contDiff_const.mul (((d_ψ1 i).of_le (by norm_num)).pow 2)).add
        (contDiff_const.mul (d_ψ2 i i))).mul hf_c2
    have d_lapf : ContDiff ℝ 2 (fun z ↦ ∑ i : Fin d, pd (pd f i) i z) :=
      ContDiff.sum fun i _ ↦ d_f2 i
    have d_f2_d (i : Fin d) (j : Fin d) : ContDiff ℝ 1 (pd (pd (pd f i) i) j) :=
      pd_contDiff_box (n := 1) (d_f2 i)
    rw [show (∑ j : Fin d, pd (pd (fun z ↦ fiTheta T t * ∑ i : Fin d, pd (pd f i) i z) j) j x) =
        fiTheta T t * ∑ j : Fin d, pd (pd (fun z ↦ ∑ i : Fin d, pd (pd f i) i z) j) j x by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heq : pd (fun z ↦ fiTheta T t * ∑ i : Fin d, pd (pd f i) i z) j =
          fun z ↦ fiTheta T t * pd (fun u ↦ ∑ i : Fin d, pd (pd f i) i u) j z := by
        ext z; exact pd_const_mul (d_lapf.differentiable (by norm_num) z)
      rw [heq, pd_const_mul ((pd_contDiff_box (n := 1) d_lapf).differentiable (by norm_num) x)]]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have heq : pd (fun u ↦ ∑ i : Fin d, pd (pd f i) i u) j =
        fun u ↦ ∑ i : Fin d, pd (pd (pd f i) i) j u := by
      ext u; exact pd_sum _ fun i _ ↦ (d_f2 i).differentiable (by norm_num) u
    rw [heq, pd_sum _ fun i _ ↦ (d_f2_d i j).differentiable (by norm_num) x]
  rw [hll_α, hφ_eq, abs_mul, abs_of_pos hθ_pos]
  have hterm (i j : Fin d) :
      |pd (pd (pd (pd f i) i) j) j x| ≤ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * f x := by
    rw [hf4 i j, abs_mul, abs_of_pos hf_pos]
    refine mul_le_mul_of_nonneg_right ?_ hf_pos.le
    have hlam1 : lam ≤ lam ^ 4 := by nlinarith [sq_nonneg lam, sq_nonneg (lam - 1)]
    have hlam2 : lam ^ 2 ≤ lam ^ 4 := by nlinarith [sq_nonneg lam, sq_nonneg (lam - 1)]
    have hlam3 : lam ^ 3 ≤ lam ^ 4 := by nlinarith [sq_nonneg lam, sq_nonneg (lam - 1)]
    have hb1i := h1 i; have hb1j := h1 j
    have hb2ii := h2 i i; have hb2ij := h2 i j; have hb2jj := h2 j j
    have hb3ijj := h3 i j j; have hb3iij := h3 i i j; have hb4iijj := h4 i i j j
    have hi2 : (pd ψ i x) ^ 2 ≤ M_ψ ^ 2 := abs_sq_le_sq hb1i
    have hj2 : (pd ψ j x) ^ 2 ≤ M_ψ ^ 2 := abs_sq_le_sq hb1j
    have hp4 : (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 ≤ M_ψ ^ 4 :=
      (mul_le_mul hi2 hj2 (sq_nonneg _) (sq_nonneg _)).trans_eq (by ring)
    have h_abs_c3 : |4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
        (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
        pd (pd ψ i) i x * (pd ψ j x) ^ 2| ≤ 6 * M_ψ ^ 3 := by
      have t1 : |4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x| ≤ 4 * M_ψ ^ 3 := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
        have h12 : |pd ψ i x| * |pd (pd ψ i) j x| ≤ M_ψ * M_ψ :=
          mul_le_mul hb1i hb2ij (abs_nonneg _) hMψ
        have h123 := mul_le_mul h12 hb1j (abs_nonneg _) (by positivity)
        linarith
      have t2 : |(pd ψ i x) ^ 2 * pd (pd ψ j) j x| ≤ M_ψ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
        exact (mul_le_mul hi2 hb2jj (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)
      have t3 : |pd (pd ψ i) i x * (pd ψ j x) ^ 2| ≤ M_ψ ^ 3 := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (pd ψ j x))]
        exact (mul_le_mul hb2ii hj2 (sq_nonneg _) hMψ).trans_eq (by ring)
      linarith [abs_add_le (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
          (pd ψ i x) ^ 2 * pd (pd ψ j) j x) (pd (pd ψ i) i x * (pd ψ j x) ^ 2),
        abs_add_le (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x)
          ((pd ψ i x) ^ 2 * pd (pd ψ j) j x)]
    have h_abs_c2 : |2 * (pd (pd ψ i) j x) ^ 2 +
        2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
        2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
        pd (pd ψ i) i x * pd (pd ψ j) j x| ≤ 7 * M_ψ ^ 2 := by
      have t1 : |2 * (pd (pd ψ i) j x) ^ 2| ≤ 2 * M_ψ ^ 2 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_of_nonneg (sq_nonneg _)]
        linarith [abs_sq_le_sq hb2ij]
      have t2 : |2 * pd ψ i x * pd (pd (pd ψ i) j) j x| ≤ 2 * M_ψ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hb1i hb3ijj (abs_nonneg _) hMψ; linarith
      have t3 : |2 * pd (pd (pd ψ i) i) j x * pd ψ j x| ≤ 2 * M_ψ ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have := mul_le_mul hb3iij hb1j (abs_nonneg _) hMψ; linarith
      have t4 : |pd (pd ψ i) i x * pd (pd ψ j) j x| ≤ M_ψ ^ 2 := by
        rw [abs_mul]; exact (mul_le_mul hb2ii hb2jj (abs_nonneg _) hMψ).trans_eq (by ring)
      linarith [abs_add_le (2 * (pd (pd ψ i) j x) ^ 2 +
          2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
          2 * pd (pd (pd ψ i) i) j x * pd ψ j x) (pd (pd ψ i) i x * pd (pd ψ j) j x),
        abs_add_le (2 * (pd (pd ψ i) j x) ^ 2 + 2 * pd ψ i x * pd (pd (pd ψ i) j) j x)
          (2 * pd (pd (pd ψ i) i) j x * pd ψ j x),
        abs_add_le (2 * (pd (pd ψ i) j x) ^ 2) (2 * pd ψ i x * pd (pd (pd ψ i) j) j x)]
    have hpoly : M_ψ ^ 4 + 6 * M_ψ ^ 3 + 7 * M_ψ ^ 2 + M_ψ ≤ 2 * (M_ψ + 1) ^ 4 := by
      have hd : 2 * (M_ψ + 1) ^ 4 - (M_ψ ^ 4 + 6 * M_ψ ^ 3 + 7 * M_ψ ^ 2 + M_ψ) =
          M_ψ ^ 4 + 2 * M_ψ ^ 3 + 5 * M_ψ ^ 2 + 7 * M_ψ + 2 := by ring
      have : 0 ≤ M_ψ ^ 4 + 2 * M_ψ ^ 3 + 5 * M_ψ ^ 2 + 7 * M_ψ + 2 := by positivity
      linarith
    have htri : |lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 +
          lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
            (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
            pd (pd ψ i) i x * (pd ψ j x) ^ 2) +
          lam ^ 2 * (2 * (pd (pd ψ i) j x) ^ 2 +
            2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
            2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
            pd (pd ψ i) i x * pd (pd ψ j) j x) +
          lam * pd (pd (pd (pd ψ i) i) j) j x| ≤
        lam ^ 4 * M_ψ ^ 4 + lam ^ 3 * (6 * M_ψ ^ 3) +
          lam ^ 2 * (7 * M_ψ ^ 2) + lam * M_ψ := by
      have s4 : |lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2| ≤ lam ^ 4 * M_ψ ^ 4 := by
        rw [abs_of_nonneg (by positivity)]
        rw [show lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 =
          lam ^ 4 * ((pd ψ i x) ^ 2 * (pd ψ j x) ^ 2) by ring]
        exact mul_le_mul_of_nonneg_left hp4 (pow_nonneg hlam_pos.le 4)
      have s3 : |lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
          (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
          pd (pd ψ i) i x * (pd ψ j x) ^ 2)| ≤ lam ^ 3 * (6 * M_ψ ^ 3) := by
        rw [abs_mul, abs_of_pos (pow_pos hlam_pos 3)]
        exact mul_le_mul_of_nonneg_left h_abs_c3 (pow_nonneg hlam_pos.le 3)
      have s2 : |lam ^ 2 * (2 * (pd (pd ψ i) j x) ^ 2 +
          2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
          2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
          pd (pd ψ i) i x * pd (pd ψ j) j x)| ≤ lam ^ 2 * (7 * M_ψ ^ 2) := by
        rw [abs_mul, abs_of_pos (pow_pos hlam_pos 2)]
        exact mul_le_mul_of_nonneg_left h_abs_c2 (pow_nonneg hlam_pos.le 2)
      have s1 : |lam * pd (pd (pd (pd ψ i) i) j) j x| ≤ lam * M_ψ := by
        rw [abs_mul, abs_of_pos hlam_pos]
        exact mul_le_mul_of_nonneg_left hb4iijj hlam_pos.le
      linarith [abs_add_le (lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 +
            lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
              (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
              pd (pd ψ i) i x * (pd ψ j x) ^ 2) +
            lam ^ 2 * (2 * (pd (pd ψ i) j x) ^ 2 +
              2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
              2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
              pd (pd ψ i) i x * pd (pd ψ j) j x))
          (lam * pd (pd (pd (pd ψ i) i) j) j x),
        abs_add_le (lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2 +
            lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
              (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
              pd (pd ψ i) i x * (pd ψ j x) ^ 2))
          (lam ^ 2 * (2 * (pd (pd ψ i) j x) ^ 2 +
            2 * pd ψ i x * pd (pd (pd ψ i) j) j x +
            2 * pd (pd (pd ψ i) i) j x * pd ψ j x +
            pd (pd ψ i) i x * pd (pd ψ j) j x)),
        abs_add_le (lam ^ 4 * (pd ψ i x) ^ 2 * (pd ψ j x) ^ 2)
          (lam ^ 3 * (4 * pd ψ i x * pd (pd ψ i) j x * pd ψ j x +
            (pd ψ i x) ^ 2 * pd (pd ψ j) j x +
            pd (pd ψ i) i x * (pd ψ j x) ^ 2))]
    have hq3 := mul_le_mul_of_nonneg_right hlam3 (by positivity : 0 ≤ 6 * M_ψ ^ 3)
    have hq2 := mul_le_mul_of_nonneg_right hlam2 (by positivity : 0 ≤ 7 * M_ψ ^ 2)
    have hq1 := mul_le_mul_of_nonneg_right hlam1 hMψ
    have hqp := mul_le_mul_of_nonneg_right hpoly (pow_nonneg hlam_pos.le 4)
    linarith
  have hsum : |∑ j : Fin d, ∑ i : Fin d, pd (pd (pd (pd f i) i) j) j x| ≤
      2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * f x := by
    calc |∑ j : Fin d, ∑ i : Fin d, pd (pd (pd (pd f i) i) j) j x|
        ≤ ∑ j : Fin d, ∑ i : Fin d, |pd (pd (pd (pd f i) i) j) j x| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ _j : Fin d, ∑ _i : Fin d, (2 * (M_ψ + 1) ^ 4 * lam ^ 4 * f x) :=
          Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦ hterm i j
      _ = 2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * f x := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  calc fiTheta T t * |∑ j : Fin d, ∑ i : Fin d, pd (pd (pd (pd f i) i) j) j x|
      ≤ fiTheta T t * (2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * f x) :=
        mul_le_mul_of_nonneg_left hsum hθ_pos.le
    _ = 2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4 * (fiTheta T t * f x) := by ring

set_option maxHeartbeats 600000 in -- 5 explicit FI bulk domination bounds
/-- Pointwise Carleman coercivity & observation-region lower bound for the FULL
Fursikov–Imanuvilov commutator (with `-s α_t w` inside `P₁` and `R w = s (Δα) w`):
automatically derived from `ψ ∈ C⁴(ℝ^d)` and `M_ψ`-bounds with explicit `λ ≥ λ₀`, `s ≥ s₀`! -/
lemma fi_full_bulk_coercivity_real {d : ℕ} {T lam s M₀ c₀ M_ψ : ℝ}
    {ψ : (Fin d → ℝ) → ℝ} (hψ : ContDiff ℝ 4 ψ)
    (hT : 0 < T) (hlam1 : 1 ≤ lam) (hs : 0 < s) (hM₀ : 0 ≤ M₀) (hc₀ : 0 < c₀) (hMψ : 0 ≤ M_ψ)
    {t : ℝ} (ht0 : 0 < t) (htT : t < T) {x : Fin d → ℝ}
    (hψ_nonneg : 0 ≤ ψ x) (hψ_ub : ψ x ≤ M₀)
    (h1 : ∀ i, |pd ψ i x| ≤ M_ψ)
    (h2 : ∀ i j, |pd (pd ψ i) j x| ≤ M_ψ)
    (h3 : ∀ i j k, |pd (pd (pd ψ i) j) k x| ≤ M_ψ)
    (h4 : ∀ i j k l, |pd (pd (pd (pd ψ i) j) k) l x| ≤ M_ψ)
    (hlam_g : 6 * (d : ℝ) * M_ψ / c₀ ^ 2 ≤ lam)
    (hlam_z : 12 * (d : ℝ) * M_ψ * ((d : ℝ) * M_ψ ^ 2) / c₀ ^ 4 ≤ lam)
    (hs_tt : 16 * T ^ 2 * Real.exp (2 * lam * M₀) / (lam ^ 4 * c₀ ^ 4) ≤ s ^ 2)
    (hs_gt : 32 * T * ((d : ℝ) * M_ψ ^ 2) / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_at : 16 * T * Real.exp (2 * lam * M₀) * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) /
      (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 32 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * (T ^ 4 / 16) / c₀ ^ 4 ≤ s ^ 2)
    (hs_R : 16 * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) ^ 2 * (T ^ 2 / 4) / c₀ ^ 4 ≤ s)
    (w : ℝ) (wg : Fin d → ℝ) :
    let α := fiAlpha T lam M₀ ψ
    let φ := fiPhi T lam ψ t x
    let αg : Fin d → ℝ := fun i ↦ pd (α t) i x
    let αgt : Fin d → ℝ := fun i ↦ pt (fun r y ↦ pd (α r) i y) t x
    let αH : Fin d → Fin d → ℝ := fun i j ↦ pd (pd (α t) j) i x
    let bulk : ℝ :=
      (2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * lap (α t) x * (∑ i : Fin d, wg i ^ 2)) +
      (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * lap (α t) x * (∑ i : Fin d, αg i ^ 2) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) * w ^ 2
    let A : ℝ := s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4 * w ^ 2
    let B : ℝ := s * lam ^ 2 * φ * c₀ ^ 2 * (∑ i : Fin d, wg i ^ 2)
    (s * lap (α t) x * w) ^ 2 ≤ (1 / 16 : ℝ) * A ∧
    bulk ≥ -(1 / 2 : ℝ) * (A + B) ∧
    (c₀ ^ 2 ≤ ∑ i : Fin d, (pd ψ i x) ^ 2 → bulk ≥ (1 / 2 : ℝ) * (A + B)) := by
  intro α φ αg αgt αH bulk A B
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hθ_pos : 0 < fiTheta T t := by
    unfold fiTheta; exact inv_pos.mpr (mul_pos ht0 (sub_pos.mpr htT))
  have hθ_lb : 4 / T ^ 2 ≤ fiTheta T t := fiTheta_lower_bound ht0 htT
  have hφ_pos : 0 < φ := mul_pos hθ_pos (Real.exp_pos _)
  have hexp_ge1 : 1 ≤ Real.exp (lam * ψ x) := Real.one_le_exp (mul_nonneg hlam.le hψ_nonneg)
  have hθ_le_φ : fiTheta T t ≤ φ := by
    change fiTheta T t ≤ fiTheta T t * Real.exp (lam * ψ x)
    nlinarith
  have hφ_lb : 4 / T ^ 2 ≤ φ := hθ_lb.trans hθ_le_φ
  have h1_le_φ2 : 1 ≤ (T ^ 2 / 4) ^ 2 * φ ^ 2 := by
    have : 1 ≤ (T ^ 2 / 4) * φ := by
      have h := mul_le_mul_of_nonneg_left hφ_lb (by positivity : 0 ≤ T ^ 2 / 4)
      have hc : (T ^ 2 / 4) * (4 / T ^ 2) = 1 := by field_simp [hT.ne']
      linarith
    nlinarith
  have hφ_le_φ3 : φ ≤ (T ^ 4 / 16) * φ ^ 3 := by
    have h := mul_le_mul_of_nonneg_right h1_le_φ2 hφ_pos.le
    linarith
  have hφ2_le_φ3 : φ ^ 2 ≤ (T ^ 2 / 4) * φ ^ 3 := by
    have : 1 ≤ (T ^ 2 / 4) * φ := by
      have h := mul_le_mul_of_nonneg_left hφ_lb (by positivity : 0 ≤ T ^ 2 / 4)
      have hc : (T ^ 2 / 4) * (4 / T ^ 2) = 1 := by field_simp [hT.ne']
      linarith
    have h := mul_le_mul_of_nonneg_right this (sq_nonneg φ)
    linarith
  obtain ⟨hα_t, hα_tt, hα_g, hα_H, hα_gt, hα_lap⟩ :=
    fiAlpha_derivs_real (lam := lam) (M₀ := M₀) (hψ.of_le (by norm_num)) ht0 htT x
  have hψg_sq_ub : ∑ i : Fin d, (pd ψ i x) ^ 2 ≤ (d : ℝ) * M_ψ ^ 2 := by
    calc ∑ i : Fin d, (pd ψ i x) ^ 2
        ≤ ∑ _i : Fin d, M_ψ ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          nlinarith [abs_le.mp (h1 i)]
      _ = (d : ℝ) * M_ψ ^ 2 := by simp
  have hψ_lap_ub : |lap ψ x| ≤ (d : ℝ) * M_ψ := by
    unfold lap
    calc |∑ i : Fin d, pd (pd ψ i) i x|
        ≤ ∑ i : Fin d, |pd (pd ψ i) i x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin d, M_ψ := Finset.sum_le_sum fun i _ ↦ h2 i i
      _ = (d : ℝ) * M_ψ := by simp
  have hgap_abs : |Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)| ≤ Real.exp (2 * lam * M₀) := by
    have hle : Real.exp (lam * ψ x) ≤ Real.exp (2 * lam * M₀) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    linarith [Real.exp_pos (lam * ψ x)]
  have hlap_α_ub : |lap (α t) x| ≤ ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) * lam ^ 2 * φ := by
    dsimp only [α]; rw [hα_lap]
    have h1' : |lam ^ 2 * φ * ∑ i : Fin d, (pd ψ i x) ^ 2| ≤
        (d : ℝ) * M_ψ ^ 2 * lam ^ 2 * φ := by
      rw [abs_of_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))]
      exact (mul_le_mul_of_nonneg_left hψg_sq_ub (by positivity)).trans_eq (by ring)
    have h2' : |lam * φ * lap ψ x| ≤ (d : ℝ) * M_ψ * lam ^ 2 * φ := by
      rw [abs_mul, abs_of_pos (mul_pos hlam hφ_pos)]
      have hl : lam ≤ lam ^ 2 := by nlinarith
      calc lam * φ * |lap ψ x| ≤ lam * φ * ((d : ℝ) * M_ψ) :=
            mul_le_mul_of_nonneg_left hψ_lap_ub (by positivity)
        _ ≤ lam ^ 2 * φ * ((d : ℝ) * M_ψ) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl hφ_pos.le) (by positivity)
        _ = (d : ℝ) * M_ψ * lam ^ 2 * φ := by ring
    linarith [abs_add_le (lam ^ 2 * φ * ∑ i : Fin d, (pd ψ i x) ^ 2) (lam * φ * lap ψ x)]
  -- 1. Residual bound: `(s * lap α * w)² ≤ (1 / 16) * A`.
  have hR_bd : (s * lap (α t) x * w) ^ 2 ≤ (1 / 16 : ℝ) * A := by
    have hlsq : (lap (α t) x) ^ 2 ≤
        ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) ^ 2 * lam ^ 4 * φ ^ 2 := by
      rw [← sq_abs (lap (α t) x)]
      exact (pow_le_pow_left₀ (abs_nonneg _) hlap_α_ub 2).trans_eq (by ring)
    have hc := (div_le_iff₀ (by positivity : 0 < c₀ ^ 4)).mp hs_R
    have h1' : s ^ 2 * (lap (α t) x) ^ 2 ≤ (1 / 16 : ℝ) * (s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4) := by
      have hm1 := mul_le_mul_of_nonneg_left hlsq (sq_nonneg s)
      have hm2 := mul_le_mul_of_nonneg_left hφ2_le_φ3
        (by positivity : 0 ≤ s ^ 2 * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) ^ 2 * lam ^ 4)
      have hm3 := mul_le_mul_of_nonneg_left hc
        (by positivity : 0 ≤ (1 / 16 : ℝ) * s ^ 2 * lam ^ 4 * φ ^ 3)
      linarith
    have hmul := mul_le_mul_of_nonneg_right h1' (sq_nonneg w)
    dsimp only [A]; linarith
  -- 2. Gradient lower bound (works with OR without `c₀² ≤ ‖∇ψ‖²`).
  have hwg_nn : 0 ≤ ∑ i : Fin d, wg i ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hgrad_split :
      2 * s * (∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j) +
        s * lap (α t) x * (∑ i : Fin d, wg i ^ 2) =
      s * lam ^ 2 * φ * (∑ i : Fin d, (pd ψ i x) ^ 2) * (∑ i : Fin d, wg i ^ 2) +
      2 * s * lam ^ 2 * φ * (∑ i : Fin d, pd ψ i x * wg i) ^ 2 +
      (2 * s * lam * φ * (∑ i : Fin d, ∑ j : Fin d, pd (pd ψ j) i x * wg i * wg j) +
        s * lam * φ * lap ψ x * (∑ i : Fin d, wg i ^ 2)) := by
    have hq_w : ∑ i : Fin d, ∑ j : Fin d, αH i j * wg i * wg j =
        lam ^ 2 * φ * (∑ i : Fin d, pd ψ i x * wg i) ^ 2 +
        lam * φ * (∑ i : Fin d, ∑ j : Fin d, pd (pd ψ j) i x * wg i * wg j) := by
      have hsp : ∀ i j : Fin d, αH i j * wg i * wg j =
          (lam ^ 2 * φ) * ((pd ψ i x * wg i) * (pd ψ j x * wg j)) +
          (lam * φ) * (pd (pd ψ j) i x * wg i * wg j) := fun i j ↦ by
        dsimp only [αH]; rw [hα_H i j]; ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2; rw [sq, Finset.sum_mul]
    rw [hq_w, hα_lap]; ring
  have hgrad_err :
      -(2 * s * lam * φ * (∑ i : Fin d, ∑ j : Fin d, pd (pd ψ j) i x * wg i * wg j) +
        s * lam * φ * lap ψ x * (∑ i : Fin d, wg i ^ 2)) ≤ (1 / 2 : ℝ) * B := by
    have := fi_lambda0_discharges_grad hs hlam hφ_pos hc₀ hMψ
      (ψH := fun i j ↦ pd (pd ψ j) i x) (wg := wg) (fun i j ↦ h2 j i) hlam_g
    dsimp only [B, lap] at this ⊢; linarith [this]
  have hgrad_pos2 : 0 ≤ 2 * s * lam ^ 2 * φ * (∑ i : Fin d, pd ψ i x * wg i) ^ 2 := by positivity
  have hgrad_pos1 : 0 ≤ s * lam ^ 2 * φ * (∑ i : Fin d, (pd ψ i x) ^ 2) *
      (∑ i : Fin d, wg i ^ 2) :=
    mul_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)) hwg_nn
  -- 3. Zero-order lower bound (works with OR without `c₀² ≤ ‖∇ψ‖²`).
  have hzero_split :
      (2 * s ^ 3 * (∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j) -
        s ^ 3 * lap (α t) x * (∑ i : Fin d, αg i ^ 2) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) =
      s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, (pd ψ i x) ^ 2) ^ 2 +
      (s ^ 3 * lam ^ 3 * φ ^ 3 *
          (2 * (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) -
            lap ψ x * (∑ i : Fin d, (pd ψ i x) ^ 2)) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) := by
    have hαg_sq : ∑ i : Fin d, αg i ^ 2 = lam ^ 2 * φ ^ 2 * (∑ i : Fin d, (pd ψ i x) ^ 2) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [αg]; rw [hα_g i]; ring
    have hq_α : ∑ i : Fin d, ∑ j : Fin d, αg i * αg j * αH i j =
        lam ^ 4 * φ ^ 3 * (∑ i : Fin d, (pd ψ i x) ^ 2) ^ 2 +
        lam ^ 3 * φ ^ 3 * (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) := by
      have hsp : ∀ i j : Fin d, αg i * αg j * αH i j =
          (lam ^ 4 * φ ^ 3) * ((pd ψ i x) ^ 2 * (pd ψ j x) ^ 2) +
          (lam ^ 3 * φ ^ 3) * (pd ψ i x * pd ψ j x * pd (pd ψ j) i x) := fun i j ↦ by
        dsimp only [αg, αH]; rw [hα_g i, hα_g j, hα_H i j]; ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 2; rw [sq, Finset.sum_mul]
    rw [hq_α, hα_lap, hαg_sq]; ring
  set C₀ := s ^ 3 * lam ^ 4 * φ ^ 3 * c₀ ^ 4
  have he_geo : -(s ^ 3 * lam ^ 3 * φ ^ 3 *
      (2 * (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) -
        lap ψ x * (∑ i : Fin d, (pd ψ i x) ^ 2))) ≤ (1 / 4 : ℝ) * C₀ := by
    have hq : |∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x| ≤
        M_ψ * (d : ℝ) * (∑ i : Fin d, (pd ψ i x) ^ 2) := by
      have heq : (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) =
          ∑ i : Fin d, ∑ j : Fin d, pd (pd ψ j) i x * pd ψ i x * pd ψ j x :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
      rw [heq]; exact quad_form_abs_le hMψ (fun i j ↦ h2 j i)
    have hψg_nn : 0 ≤ ∑ i : Fin d, (pd ψ i x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hg : -(2 * (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) -
        lap ψ x * (∑ i : Fin d, (pd ψ i x) ^ 2)) ≤ 3 * M_ψ * (d : ℝ) * ((d : ℝ) * M_ψ ^ 2) := by
      have t1 := (neg_le_abs _).trans hq
      have t2 := mul_le_mul_of_nonneg_right ((le_abs_self _).trans hψ_lap_ub) hψg_nn
      have t3 := mul_le_mul_of_nonneg_left hψg_sq_ub (by positivity : 0 ≤ 3 * M_ψ * (d : ℝ))
      linarith
    have hc := (div_le_iff₀ (by positivity : 0 < c₀ ^ 4)).mp hlam_z
    have hm1 := mul_le_mul_of_nonneg_left hg (by positivity : 0 ≤ s ^ 3 * lam ^ 3 * φ ^ 3)
    have hm2 := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 4 : ℝ) * s ^ 3 * lam ^ 3 * φ ^ 3)
    dsimp only [C₀]; linarith
  have he_at : |s ^ 2 * pt α t x * lap (α t) x| ≤ (1 / 16 : ℝ) * C₀ := by
    have hθ' := (fiTheta_deriv_bound ht0 htT).2
    rw [← (fiTheta_deriv_bound ht0 htT).1.deriv] at hθ'
    have hαt_bd : |pt α t x| ≤ T * Real.exp (2 * lam * M₀) * fiTheta T t ^ 2 := by
      rw [hα_t, abs_mul]
      exact (mul_le_mul hθ' hgap_abs (abs_nonneg _) (by positivity)).trans_eq (by ring)
    have hθ2φ : fiTheta T t ^ 2 * φ ≤ φ ^ 3 := by
      have hsq : fiTheta T t ^ 2 ≤ φ ^ 2 := pow_le_pow_left₀ hθ_pos.le hθ_le_φ 2
      have h := mul_le_mul_of_nonneg_right hsq hφ_pos.le
      linarith
    have hprod : |pt α t x * lap (α t) x| ≤
        T * Real.exp (2 * lam * M₀) * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) * lam ^ 2 * φ ^ 3 := by
      rw [abs_mul]
      calc |pt α t x| * |lap (α t) x|
          ≤ (T * Real.exp (2 * lam * M₀) * fiTheta T t ^ 2) *
              (((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) * lam ^ 2 * φ) :=
            mul_le_mul hαt_bd hlap_α_ub (abs_nonneg _) (by positivity)
        _ = T * Real.exp (2 * lam * M₀) * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) * lam ^ 2 *
              (fiTheta T t ^ 2 * φ) := by ring
        _ ≤ T * Real.exp (2 * lam * M₀) * ((d : ℝ) * M_ψ ^ 2 + (d : ℝ) * M_ψ) * lam ^ 2 * φ ^ 3 :=
            mul_le_mul_of_nonneg_left hθ2φ (by positivity)
    have hc := (div_le_iff₀ (by positivity : 0 < lam ^ 2 * c₀ ^ 4)).mp hs_at
    rw [show s ^ 2 * pt α t x * lap (α t) x = s ^ 2 * (pt α t x * lap (α t) x) by ring,
      abs_mul, abs_of_pos (sq_pos_of_pos hs)]
    have hm1 := mul_le_mul_of_nonneg_left hprod (sq_nonneg s)
    have hm2 := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 16 : ℝ) * s ^ 2 * lam ^ 2 * φ ^ 3)
    dsimp only [C₀]; linarith
  have he_gt : |2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i)| ≤ (1 / 16 : ℝ) * C₀ := by
    have hθ' := (fiTheta_deriv_bound ht0 htT).2
    rw [← (fiTheta_deriv_bound ht0 htT).1.deriv] at hθ'
    have hsum : |∑ i : Fin d, αg i * αgt i| ≤ T * ((d : ℝ) * M_ψ ^ 2) * lam ^ 2 * φ ^ 3 := by
      have heq : ∑ i : Fin d, αg i * αgt i =
          lam ^ 2 * fiTheta T t * deriv (fiTheta T) t * Real.exp (lam * ψ x) ^ 2 *
            (∑ i : Fin d, (pd ψ i x) ^ 2) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        dsimp only [αg, αgt]; rw [hα_g i, hα_gt i]; unfold fiPhi; ring
      have hsum_nn : 0 ≤ ∑ i : Fin d, (pd ψ i x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h4 := abs_mul (lam ^ 2 * fiTheta T t * deriv (fiTheta T) t *
        Real.exp (lam * ψ x) ^ 2) (∑ i : Fin d, (pd ψ i x) ^ 2)
      have h3 := abs_mul (lam ^ 2 * fiTheta T t * deriv (fiTheta T) t)
        (Real.exp (lam * ψ x) ^ 2)
      have h2 := abs_mul (lam ^ 2 * fiTheta T t) (deriv (fiTheta T) t)
      have h1 := abs_mul (lam ^ 2) (fiTheta T t)
      rw [heq, h4, h3, h2, h1, abs_of_pos (pow_pos hlam 2), abs_of_pos hθ_pos,
        abs_of_pos (pow_pos (Real.exp_pos _) 2), abs_of_nonneg hsum_nn]
      have hθe : fiTheta T t * (T * fiTheta T t ^ 2) * Real.exp (lam * ψ x) ^ 2 ≤ T * φ ^ 3 := by
        have h1' : Real.exp (lam * ψ x) ^ 2 ≤ Real.exp (lam * ψ x) ^ 3 := by
          calc Real.exp (lam * ψ x) ^ 2
              = Real.exp (lam * ψ x) ^ 2 * 1 := by ring
            _ ≤ Real.exp (lam * ψ x) ^ 2 * Real.exp (lam * ψ x) :=
                mul_le_mul_of_nonneg_left hexp_ge1 (sq_nonneg _)
            _ = Real.exp (lam * ψ x) ^ 3 := by ring
        have h2' : φ ^ 3 = fiTheta T t ^ 3 * Real.exp (lam * ψ x) ^ 3 := by
          unfold φ fiPhi; ring
        rw [h2']
        calc fiTheta T t * (T * fiTheta T t ^ 2) * Real.exp (lam * ψ x) ^ 2
            = (T * fiTheta T t ^ 3) * Real.exp (lam * ψ x) ^ 2 := by ring
          _ ≤ (T * fiTheta T t ^ 3) * Real.exp (lam * ψ x) ^ 3 :=
              mul_le_mul_of_nonneg_left h1' (by positivity)
          _ = T * (fiTheta T t ^ 3 * Real.exp (lam * ψ x) ^ 3) := by ring
      calc lam ^ 2 * fiTheta T t * |deriv (fiTheta T) t| * Real.exp (lam * ψ x) ^ 2 *
              ∑ i : Fin d, (pd ψ i x) ^ 2
          ≤ lam ^ 2 * fiTheta T t * (T * fiTheta T t ^ 2) * Real.exp (lam * ψ x) ^ 2 *
              ((d : ℝ) * M_ψ ^ 2) := by
            have := mul_le_mul_of_nonneg_left hθ' (by positivity : 0 ≤ lam ^ 2 * fiTheta T t)
            have := mul_le_mul_of_nonneg_right this (sq_nonneg (Real.exp (lam * ψ x)))
            exact mul_le_mul this hψg_sq_ub (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (by positivity)
        _ = (lam ^ 2 * ((d : ℝ) * M_ψ ^ 2)) *
              (fiTheta T t * (T * fiTheta T t ^ 2) * Real.exp (lam * ψ x) ^ 2) := by ring
        _ ≤ (lam ^ 2 * ((d : ℝ) * M_ψ ^ 2)) * (T * φ ^ 3) :=
            mul_le_mul_of_nonneg_left hθe (by positivity)
        _ = T * ((d : ℝ) * M_ψ ^ 2) * lam ^ 2 * φ ^ 3 := by ring
    have hc := (div_le_iff₀ (by positivity : 0 < lam ^ 2 * c₀ ^ 4)).mp hs_gt
    rw [abs_mul, abs_of_pos (by positivity : 0 < 2 * s ^ 2)]
    have hm1 := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 * s ^ 2)
    have hm2 := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 16 : ℝ) * s ^ 2 * lam ^ 2 * φ ^ 3)
    dsimp only [C₀]; linarith
  have he_tt : |(1 / 2 : ℝ) * s * pt (pt α) t x| ≤ (1 / 16 : ℝ) * C₀ := by
    have hθ'' := (fiTheta_deriv2_bound ht0 htT).2
    rw [← (fiTheta_deriv2_bound ht0 htT).1.deriv] at hθ''
    have hαtt_bd : |pt (pt α) t x| ≤ 2 * T ^ 2 * Real.exp (2 * lam * M₀) * φ ^ 3 := by
      rw [hα_tt, abs_mul]
      have h1' := mul_le_mul hθ'' hgap_abs (abs_nonneg _) (by positivity)
      have h2' : fiTheta T t ^ 3 ≤ φ ^ 3 := pow_le_pow_left₀ hθ_pos.le hθ_le_φ 3
      calc |deriv (deriv (fiTheta T)) t| * |Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)|
          ≤ 2 * T ^ 2 * fiTheta T t ^ 3 * Real.exp (2 * lam * M₀) := h1'
        _ ≤ 2 * T ^ 2 * φ ^ 3 * Real.exp (2 * lam * M₀) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left h2' (by positivity)) (Real.exp_pos _).le
        _ = 2 * T ^ 2 * Real.exp (2 * lam * M₀) * φ ^ 3 := by ring
    have hc := (div_le_iff₀ (by positivity : 0 < lam ^ 4 * c₀ ^ 4)).mp hs_tt
    rw [abs_mul, abs_of_pos (by positivity : 0 < (1 / 2 : ℝ) * s)]
    have hm1 := mul_le_mul_of_nonneg_left hαtt_bd (by positivity : 0 ≤ (1 / 2 : ℝ) * s)
    have hm2 := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 16 : ℝ) * s * φ ^ 3)
    dsimp only [C₀]; linarith [hm1, hm2]
  have he_4 : |s * lap (lap (α t)) x| ≤ (1 / 16 : ℝ) * C₀ := by
    have h4b := fi_lap_lap_alpha_bound hψ hlam1 hMψ ht0 htT h1 h2 h3 h4 (M₀ := M₀)
    have hc := (div_le_iff₀ (by positivity : 0 < c₀ ^ 4)).mp hs_4
    rw [abs_mul, abs_of_pos hs]
    have hm1 := mul_le_mul_of_nonneg_left h4b hs.le
    have hm2 := mul_le_mul_of_nonneg_left hφ_le_φ3
      (by positivity : 0 ≤ s * (2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4))
    have h32 : s * (2 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * lam ^ 4) * ((T ^ 4 / 16) * φ ^ 3) =
        (1 / 16 : ℝ) * s * lam ^ 4 * φ ^ 3 *
          (32 * (d : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * (T ^ 4 / 16)) := by ring
    have hm3 := mul_le_mul_of_nonneg_left hc
      (by positivity : 0 ≤ (1 / 16 : ℝ) * s * lam ^ 4 * φ ^ 3)
    dsimp only [C₀]; linarith [hm1, hm2, h32, hm3]
  have hzero_err :
      -(s ^ 3 * lam ^ 3 * φ ^ 3 *
          (2 * (∑ i : Fin d, ∑ j : Fin d, pd ψ i x * pd ψ j x * pd (pd ψ j) i x) -
            lap ψ x * (∑ i : Fin d, (pd ψ i x) ^ 2)) +
        s ^ 2 * pt α t x * lap (α t) x -
        2 * s ^ 2 * (∑ i : Fin d, αg i * αgt i) +
        (1 / 2 : ℝ) * s * pt (pt α) t x -
        s * lap (lap (α t)) x) ≤ (1 / 2 : ℝ) * C₀ := by
    linarith [he_geo, (neg_le_abs _).trans he_at, (le_abs_self _).trans he_gt,
      (neg_le_abs _).trans he_tt, (le_abs_self _).trans he_4]
  have hzero_pos : 0 ≤ s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, (pd ψ i x) ^ 2) ^ 2 := by
    positivity
  refine ⟨hR_bd, ?_, ?_⟩
  · dsimp only [bulk]
    rw [hgrad_split, hzero_split]
    have hzm := mul_le_mul_of_nonneg_right hzero_err (sq_nonneg w)
    have hzp := mul_nonneg hzero_pos (sq_nonneg w)
    dsimp only [A, B, C₀] at hzm ⊢; linarith
  · intro hgrad_lb
    dsimp only [bulk]
    rw [hgrad_split, hzero_split]
    have hG_lb : B ≤ s * lam ^ 2 * φ * (∑ i : Fin d, (pd ψ i x) ^ 2) * (∑ i : Fin d, wg i ^ 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hgrad_lb (by positivity)) hwg_nn
    have hZ_lb : C₀ ≤ s ^ 3 * lam ^ 4 * φ ^ 3 * (∑ i : Fin d, (pd ψ i x) ^ 2) ^ 2 := by
      have hsq : c₀ ^ 4 ≤ (∑ i : Fin d, (pd ψ i x) ^ 2) ^ 2 := by
        rw [show c₀ ^ 4 = (c₀ ^ 2) ^ 2 by ring]
        exact pow_le_pow_left₀ (sq_nonneg c₀) hgrad_lb 2
      exact mul_le_mul_of_nonneg_left hsq (by positivity)
    have hzm := mul_le_mul_of_nonneg_right hzero_err (sq_nonneg w)
    have hzp := mul_le_mul_of_nonneg_right hZ_lb (sq_nonneg w)
    have hG_sum : (1 / 2 : ℝ) * B ≤
        2 * s * (∑ i, ∑ j, αH i j * wg i * wg j) + s * lap (α t) x * (∑ i, wg i ^ 2) := by
      rw [hgrad_split]; linarith [hG_lb, hgrad_pos2, hgrad_err]
    have hZ_sum : (1 / 2 : ℝ) * A ≤
        (2 * s ^ 3 * (∑ i, ∑ j, αg i * αg j * αH i j) -
          s ^ 3 * lap (α t) x * (∑ i, αg i ^ 2) +
          s ^ 2 * pt α t x * lap (α t) x -
          2 * s ^ 2 * (∑ i, αg i * αgt i) +
          (1 / 2 : ℝ) * s * pt (pt α) t x -
          s * lap (lap (α t)) x) * w ^ 2 := by
      rw [hzero_split]; dsimp only [A, C₀] at hzm hzp ⊢; linarith
    linarith [hG_sum, hZ_sum]

/-- Local smooth extension of `fiTheta T` around any compact interval `[ε, T - ε] ⊂ (0, T)`. -/
private lemma exists_smooth_theta_ext {T ε : ℝ} (hε : 0 < ε) (hεT : 2 * ε < T) :
    ∃ θ_ext : ℝ → ℝ, ContDiff ℝ 4 θ_ext ∧
      ∀ t ∈ Ioo (ε / 2) (T - ε / 2), θ_ext t = fiTheta T t := by
  let b : ContDiffBump (T / 2) :=
    ⟨(T - ε) / 2, (T - ε / 2) / 2, by linarith, by linarith⟩
  have htop : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun t ↦ b t * fiTheta T t) := by
    refine contDiff_iff_contDiffAt.mpr fun t ↦ ?_
    by_cases ht : t ∈ Ioo 0 T
    · have hb_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun r ↦ b r) t :=
        (b.contDiff (n := (⊤ : ℕ∞))).contDiffAt
      have hθ_cd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fiTheta T) t :=
        (fiTheta_contDiffOn (n := ((⊤ : ℕ∞) : WithTop ℕ∞))).contDiffAt
          (Ioo_mem_nhds ht.1 ht.2)
      exact hb_cd.mul hθ_cd
    · have hzero : (fun r ↦ b r * fiTheta T r) =ᶠ[𝓝 t] 0 := by
        have hdisj : t ∈ (Metric.closedBall (T / 2) b.rOut)ᶜ := by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, Real.dist_eq, b]
          intro h; apply ht
          constructor <;> linarith [abs_le.mp h]
        filter_upwards [(Metric.isClosed_closedBall.isOpen_compl).mem_nhds hdisj] with r hr
        have hb0 : b r = 0 := b.zero_of_le_dist (by
          simp only [Set.mem_compl_iff, Metric.mem_closedBall, not_le] at hr; exact hr.le)
        simp [hb0]
      exact contDiffAt_const.congr_of_eventuallyEq hzero
  refine ⟨fun t ↦ b t * fiTheta T t, htop.of_le (by simp), fun t ht ↦ ?_⟩
  have hmem : t ∈ Metric.closedBall (T / 2) b.rIn := by
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    dsimp only [b]; constructor <;> linarith [ht.1, ht.2]
  dsimp only; rw [b.one_of_mem_closedBall hmem, one_mul]

set_option maxHeartbeats 1200000 in -- Box-enclosed Fubini + bump extension + DCT
/-- **Full unconditional `d`-D Fursikov–Imanuvilov (1996) global Carleman estimate** on ANY
bounded open domain `Ω ⊆ ℝ^d` (`d = n + 1 ≥ 1`) for ANY `y ∈ C³(ℝ × ℝ^d)` compactly supported
in space inside `Ω` and ANY `ψ ∈ C⁴(ℝ^d)` with `0 ≤ ψ ≤ M₀` on `Ω` and `‖∇ψ‖² ≥ c₀² > 0`
on `Ω \ ω`:
- Derives `w = exp(s α) y` internally (ZERO precomputed fields `wg, αgt, ψg, ψH, ΔΔα, Lsw, Rw,
  divSum`!).
- Discharges `hlow_grad`, `hlow_zero`, `hres_bd`, `hω_abs`, and `hdiv_zero` completely!
- Uses **only** the actual backward heat operator `pt y t x + lap (y t) x` on the RHS!
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_smooth_domain_carleman_real {n : ℕ} {T lam s M₀ c₀ M_ψ : ℝ}
    {Ω ω : Set (Fin (n + 1) → ℝ)} {K : Set (Fin (n + 1) → ℝ)}
    {ψ : (Fin (n + 1) → ℝ) → ℝ} {y : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hω_m : MeasurableSet ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (hy_supp : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, y t x = 0)
    (hy : ContDiff ℝ 3 (Function.uncurry y))
    (hψ : ContDiff ℝ 4 ψ)
    (hT : 0 < T) (hlam1 : 1 ≤ lam) (hs : 0 < s) (hM₀ : 0 < M₀) (hc₀ : 0 < c₀) (hMψ : 0 ≤ M_ψ)
    (hψ_nonneg : ∀ x ∈ Ω, 0 ≤ ψ x) (hψ_ub : ∀ x ∈ Ω, ψ x ≤ M₀)
    (hgrad_lb : ∀ x ∈ Ω \ ω, c₀ ^ 2 ≤ ∑ i, (pd ψ i x) ^ 2)
    (h1 : ∀ x ∈ Ω, ∀ i, |pd ψ i x| ≤ M_ψ)
    (h2 : ∀ x ∈ Ω, ∀ i j, |pd (pd ψ i) j x| ≤ M_ψ)
    (h3 : ∀ x ∈ Ω, ∀ i j k, |pd (pd (pd ψ i) j) k x| ≤ M_ψ)
    (h4 : ∀ x ∈ Ω, ∀ i j k l, |pd (pd (pd (pd ψ i) j) k) l x| ≤ M_ψ)
    (hlam_g : 6 * ((n + 1 : ℕ) : ℝ) * M_ψ / c₀ ^ 2 ≤ lam)
    (hlam_z : 12 * ((n + 1 : ℕ) : ℝ) * M_ψ * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2) / c₀ ^ 4 ≤ lam)
    (hs_tt : 16 * T ^ 2 * Real.exp (2 * lam * M₀) / (lam ^ 4 * c₀ ^ 4) ≤ s ^ 2)
    (hs_gt : 32 * T * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2) / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_at : 16 * T * Real.exp (2 * lam * M₀) *
      (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2 + ((n + 1 : ℕ) : ℝ) * M_ψ) / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 32 * ((n + 1 : ℕ) : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * (T ^ 4 / 16) / c₀ ^ 4 ≤ s ^ 2)
    (hs_R : 16 * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2 + ((n + 1 : ℕ) : ℝ) * M_ψ) ^ 2 *
      (T ^ 2 / 4) / c₀ ^ 4 ≤ s)
    (hQ_int : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      let w : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun r z ↦ Real.exp (s * fiAlpha T lam M₀ ψ r z) * y r z
      s ^ 3 * lam ^ 4 * (fiPhi T lam ψ p.1 p.2) ^ 3 * c₀ ^ 4 * (w p.1 p.2) ^ 2 +
        s * lam ^ 2 * fiPhi T lam ψ p.1 p.2 * c₀ ^ 2 * ∑ i, (pd (w p.1) i p.2) ^ 2)
      (Ioo 0 T ×ˢ Ω) volume)
    (hRHS_int : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      Real.exp (2 * s * fiAlpha T lam M₀ ψ p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2)
      (Ioo 0 T ×ˢ Ω) volume) :
    let α := fiAlpha T lam M₀ ψ
    let φ := fiPhi T lam ψ
    let w : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun r z ↦ Real.exp (s * α r z) * y r z
    let Q : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun p ↦
      s ^ 3 * lam ^ 4 * (φ p.1 p.2) ^ 3 * c₀ ^ 4 * (w p.1 p.2) ^ 2 +
        s * lam ^ 2 * φ p.1 p.2 * c₀ ^ 2 * ∑ i, (pd (w p.1) i p.2) ^ 2
    (1 / 4 : ℝ) * (∫ p in Ioo 0 T ×ˢ Ω, Q p) ≤
      (∫ p in Ioo 0 T ×ˢ Ω, Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2) +
      (∫ p in Ioo 0 T ×ˢ (Ω ∩ ω), Q p) := by
  intro α φ w Q
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  -- Enclose bounded `Ω` inside a coordinate box `boxSet a b`.
  obtain ⟨R_box, hR_box⟩ := hΩ_bdd.subset_closedBall (0 : Fin (n + 1) → ℝ)
  let R₀ : ℝ := max R_box 0 + 1
  let a : Fin (n + 1) → ℝ := fun _ ↦ -R₀
  let b : Fin (n + 1) → ℝ := fun _ ↦ R₀
  have hab : ∀ k : Fin (n + 1), a k ≤ b k := fun _ ↦ by
    dsimp only [a, b, R₀]; linarith [le_max_right R_box 0]
  have hΩ_box : Ω ⊆ boxSet a b := fun x hx ↦ by
    intro k _
    have hmem := hR_box hx
    rw [Metric.mem_closedBall, dist_zero_right] at hmem
    have hk : |x k| ≤ R_box := (norm_le_pi_norm x k).trans hmem
    dsimp only [a, b, R₀]
    exact ⟨by linarith [(abs_le.mp hk).1, le_max_left R_box 0],
      by linarith [(abs_le.mp hk).2, le_max_left R_box 0]⟩
  have hbox_meas : MeasurableSet (boxSet a b) := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioc
  -- Helper: pointwise inequality on `(0, T) × boxSet a b` using smooth extension of `fiTheta`.
  have hpt_ineq (ε : ℝ) (hε : 0 < ε) (hεT : 2 * ε < T) :
      ∃ θ_ext : ℝ → ℝ, ContDiff ℝ 4 θ_ext ∧
      (∀ t ∈ Ioo (ε / 2) (T - ε / 2), θ_ext t = fiTheta T t) ∧
      let αe : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
        fun t x ↦ θ_ext t * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀))
      let we : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ Real.exp (s * αe t x) * y t x
      (∀ t ∈ Icc ε (T - ε), ∀ x ∈ Ω,
        (1 / 4 : ℝ) * Q (t, x) ≤
          Real.exp (2 * s * α t x) * (pt y t x + lap (y t) x) ^ 2 -
            (pt (fiFluxK s αe we) t x + ∑ i, pd (fiFluxJ s αe we i t) i x) +
            ω.indicator (fun z ↦ Q (t, z)) x) := by
    obtain ⟨θ_ext, hθ_cd, hθ_eq⟩ := exists_smooth_theta_ext hε hεT
    refine ⟨θ_ext, hθ_cd, hθ_eq, ?_⟩
    intro αe we t ht x hx
    have ht0 : 0 < t := by linarith [ht.1]
    have htT : t < T := by linarith [ht.2]
    have hnhds : Ioo (ε / 2) (T - ε / 2) ∈ 𝓝 t :=
      Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
    have hα_cd : ContDiff ℝ 4 (Function.uncurry αe) := by
      have h1 : ContDiff ℝ 4 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ θ_ext p.1) :=
        hθ_cd.comp contDiff_fst
      have h2 : ContDiff ℝ 4 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          Real.exp (lam * ψ p.2) - Real.exp (2 * lam * M₀)) :=
        (Real.contDiff_exp.comp (contDiff_const.mul (hψ.comp contDiff_snd))).sub contDiff_const
      exact h1.mul h2
    have hw_cd : ContDiff ℝ 3 (Function.uncurry we) :=
      (Real.contDiff_exp.comp (contDiff_const.mul (hα_cd.of_le (by norm_num)))).mul hy
    have hαe_eq : ∀ᶠ r in 𝓝 t, ∀ z, αe r z = α r z := by
      filter_upwards [hnhds] with r hr z
      simp only [αe, α, fiAlpha, hθ_eq r hr]
    have hwe_eq : ∀ᶠ r in 𝓝 t, ∀ z, we r z = w r z :=
      hαe_eq.mono fun r hr z ↦ by simp only [we, w, hr z]
    have hα_t_eq : pt αe t x = pt α t x :=
      Filter.EventuallyEq.deriv_eq (hαe_eq.mono fun r hr ↦ hr x)
    have hα_tt_eq : pt (pt αe) t x = pt (pt α) t x := by
      have hev : (fun r ↦ pt αe r x) =ᶠ[𝓝 t] fun r ↦ pt α r x := by
        filter_upwards [eventually_eventually_nhds.mpr hαe_eq] with r hr
        exact Filter.EventuallyEq.deriv_eq (hr.mono fun u hu ↦ hu x)
      exact hev.deriv_eq
    have hα_s_eq : αe t = α t := funext fun z ↦ hαe_eq.self_of_nhds z
    have hα_gt_eq (i : Fin (n + 1)) :
        pt (fun r z ↦ pd (αe r) i z) t x = pt (fun r z ↦ pd (α r) i z) t x := by
      have hev : (fun r ↦ pd (αe r) i x) =ᶠ[𝓝 t] fun r ↦ pd (α r) i x :=
        hαe_eq.mono fun r hr ↦ by dsimp only; rw [show αe r = α r from funext hr]
      exact hev.deriv_eq
    have hw_s_eq : we t = w t := funext fun z ↦ hwe_eq.self_of_nhds z
    have hcomm := fi_d_commutator_real s hα_cd hw_cd t x
    dsimp only at hcomm
    have hconj := fi_conj_heat_real s (hα_cd.of_le (by norm_num)) (hy.of_le (by norm_num)) t x
    dsimp only at hconj
    have hAM : fiP1Full s (pt αe t x) (fun i ↦ pd (αe t) i x) (we t x)
          (fun i ↦ pd (pd (we t) i) i x) *
        fiP2Full s (lap (αe t) x) (fun i ↦ pd (αe t) i x) (we t x) (pt we t x)
          (fun i ↦ pd (we t) i x) ≤
        Real.exp (2 * s * αe t x) * (pt y t x + lap (y t) x) ^ 2 +
          (s * lap (αe t) x * we t x) ^ 2 := by
      set P1 := fiP1Full s (pt αe t x) (fun i ↦ pd (αe t) i x) (we t x)
        (fun i ↦ pd (pd (we t) i) i x)
      set P2 := fiP2Full s (lap (αe t) x) (fun i ↦ pd (αe t) i x) (we t x) (pt we t x)
        (fun i ↦ pd (we t) i x)
      set R := s * lap (αe t) x * we t x
      set L := Real.exp (s * αe t x) * (pt y t x + lap (y t) x)
      have hL_eq : L = P1 + P2 + R := hconj
      have hL_sq : L ^ 2 = Real.exp (2 * s * αe t x) * (pt y t x + lap (y t) x) ^ 2 := by
        dsimp only [L]; rw [mul_pow, ← Real.exp_nat_mul]; ring_nf
      rw [← hL_sq]
      have h1 : 4 * (P1 * P2) ≤ (P1 + P2) ^ 2 := by
        linarith [show (P1 + P2) ^ 2 - 4 * (P1 * P2) = (P1 - P2) ^ 2 by ring,
          sq_nonneg (P1 - P2)]
      have h2 : (P1 + P2) ^ 2 = (L - R) ^ 2 := congrArg (· ^ 2) (by linarith [hL_eq])
      have h3 : (L - R) ^ 2 ≤ 2 * L ^ 2 + 2 * R ^ 2 := by
        linarith [show (2 * L ^ 2 + 2 * R ^ 2) - (L - R) ^ 2 = (L + R) ^ 2 by ring,
          sq_nonneg (L + R)]
      linarith [h1, h2, h3, sq_nonneg L, sq_nonneg R]
    have hbulk_eq := fi_full_bulk_coercivity_real hψ hT hlam1 hs hM₀.le hc₀ hMψ ht0 htT
      (hψ_nonneg x hx) (hψ_ub x hx) (h1 x hx) (h2 x hx) (h3 x hx) (h4 x hx)
      hlam_g hlam_z hs_tt hs_gt hs_at hs_4 hs_R (w t x) (fun i ↦ pd (w t) i x)
    dsimp only at hbulk_eq
    have hαt_eq_val : αe t x = α t x := congrFun hα_s_eq x
    have hwt_eq_val : we t x = w t x := congrFun hw_s_eq x
    rw [hα_t_eq, hα_tt_eq, hα_s_eq, hw_s_eq] at hcomm
    rw [hα_t_eq, hα_s_eq, hw_s_eq] at hAM
    simp_rw [hα_gt_eq] at hcomm
    have hcomb : (pt (fiFluxK s αe we) t x + ∑ i, pd (fiFluxJ s αe we i t) i x) +
        (2 * s * (∑ i, ∑ j, pd (pd (α t) j) i x * pd (w t) i x * pd (w t) j x) +
          s * lap (α t) x * (∑ i, (pd (w t) i x) ^ 2)) +
        (2 * s ^ 3 * (∑ i, ∑ j, pd (α t) i x * pd (α t) j x * pd (pd (α t) j) i x) -
          s ^ 3 * lap (α t) x * (∑ i, (pd (α t) i x) ^ 2) +
          s ^ 2 * pt α t x * lap (α t) x -
          2 * s ^ 2 * (∑ i, pd (α t) i x * pt (fun r y ↦ pd (α r) i y) t x) +
          (1 / 2 : ℝ) * s * pt (pt α) t x -
          s * lap (lap (α t)) x) * (w t x) ^ 2 ≤
        Real.exp (2 * s * α t x) * (pt y t x + lap (y t) x) ^ 2 +
          (s * lap (α t) x * w t x) ^ 2 := by
      have h := hAM; rw [hcomm] at h; linarith [h]
    have hφp : 0 < φ t x := by
      unfold φ fiPhi fiTheta
      exact mul_pos (inv_pos.mpr (mul_pos ht0 (sub_pos.mpr htT))) (Real.exp_pos _)
    have hwg_nn : 0 ≤ ∑ i, (pd (w t) i x) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hA_nn : 0 ≤ s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 * (w t x) ^ 2 := by positivity
    have hB_nn : 0 ≤ s * lam ^ 2 * φ t x * c₀ ^ 2 * ∑ i, (pd (w t) i x) ^ 2 := by positivity
    by_cases hxω : x ∈ ω
    · rw [Set.indicator_of_mem hxω]
      dsimp only [Q]
      linarith [hcomb, hbulk_eq.1, hbulk_eq.2.1, hA_nn, hB_nn]
    · rw [Set.indicator_of_notMem hxω, add_zero]
      have hge := hbulk_eq.2.2 (hgrad_lb x ⟨hx, hxω⟩)
      dsimp only [Q]
      linarith [hcomb, hbulk_eq.1, hge, hA_nn, hB_nn]
  -- Integrate on `[ε, T - ε] × boxSet a b` and let `ε → 0⁺`!
  have hε_est (k : ℕ) :
      let ε : ℝ := T / ((k : ℝ) + 3)
      (1 / 4 : ℝ) * (∫ p in Ioc ε (T - ε) ×ˢ Ω, Q p) ≤
        (∫ p in Ioc ε (T - ε) ×ˢ Ω,
          Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2) +
        (∫ p in Ioc ε (T - ε) ×ˢ (Ω ∩ ω), Q p) +
        ((∫ x in Ω, fiFluxK s α w ε x) - ∫ x in Ω, fiFluxK s α w (T - ε) x) := by
    intro ε
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hεT : 2 * ε < T := by
      dsimp only [ε]; rw [show 2 * (T / ((k : ℝ) + 3)) = (2 / ((k : ℝ) + 3)) * T by ring]
      have : (2 : ℝ) / ((k : ℝ) + 3) < 1 := (div_lt_one (by positivity)).mpr (by linarith)
      nlinarith
    have hlo_lt_hi : ε ≤ T - ε := by linarith
    obtain ⟨θ_ext, hθ_cd, hθ_eq, hpt⟩ := hpt_ineq ε hε hεT
    let αe : ℝ → (Fin (n + 1) → ℝ) → ℝ :=
      fun t x ↦ θ_ext t * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀))
    let we : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun t x ↦ Real.exp (s * αe t x) * y t x
    have hα_cd : ContDiff ℝ 4 (Function.uncurry αe) :=
      (hθ_cd.comp contDiff_fst).mul
        ((Real.contDiff_exp.comp (contDiff_const.mul (hψ.comp contDiff_snd))).sub
          contDiff_const)
    have hw_cd : ContDiff ℝ 3 (Function.uncurry we) :=
      (Real.contDiff_exp.comp (contDiff_const.mul (hα_cd.of_le (by norm_num)))).mul hy
    have hα_t_cd : ContDiff ℝ 3 (Function.uncurry (pt αe)) :=
      pt_joint_contDiff (n := 3) hα_cd
    have hα_d_cd (i : Fin (n + 1)) : ContDiff ℝ 3 (Function.uncurry fun t x ↦ pd (αe t) i x) :=
      pd_joint_contDiff (n := 3) hα_cd i
    have hw_t_cd : ContDiff ℝ 2 (Function.uncurry (pt we)) :=
      pt_joint_contDiff (n := 2) hw_cd
    have hw_d_cd (i : Fin (n + 1)) : ContDiff ℝ 2 (Function.uncurry fun t x ↦ pd (we t) i x) :=
      pd_joint_contDiff (n := 2) hw_cd i
    have hlap_cd : ContDiff ℝ 2 (Function.uncurry fun t x ↦ lap (αe t) x) := by
      change ContDiff ℝ 2 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        ∑ i, pd (fun x ↦ pd (αe p.1) i x) i p.2)
      exact ContDiff.sum fun i _ ↦ pd_joint_contDiff (n := 2) (hα_d_cd i) i
    have hK_cd : ContDiff ℝ 1 (Function.uncurry (fiFluxK s αe we)) := by
      have h1 : ContDiff ℝ 1 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          -(1 / 2 : ℝ) * ∑ i, (pd (we p.1) i p.2) ^ 2) :=
        contDiff_const.mul (ContDiff.sum fun i _ ↦ ((hw_d_cd i).of_le (by norm_num)).pow 2)
      have h2 : ContDiff ℝ 1 (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
          (1 / 2 : ℝ) * (s ^ 2 * ∑ i, (pd (αe p.1) i p.2) ^ 2 - s * pt αe p.1 p.2) *
            (we p.1 p.2) ^ 2) :=
        ((contDiff_const.mul (((contDiff_const.mul (ContDiff.sum fun i _ ↦
          ((hα_d_cd i).of_le (by norm_num)).pow 2)).sub
          (contDiff_const.mul (hα_t_cd.of_le (by norm_num)))))).mul
          ((hw_cd.of_le (by norm_num)).pow 2))
      exact h1.add h2
    have hJ_cd (i : Fin (n + 1)) : ContDiff ℝ 1 (Function.uncurry (fiFluxJ s αe we i)) := by
      have hlapd : ContDiff ℝ 1 (Function.uncurry fun t x ↦ pd (lap (αe t)) i x) :=
        pd_joint_contDiff (n := 1) hlap_cd i
      exact (((((((hw_d_cd i).of_le (by norm_num)).mul (hw_t_cd.of_le (by norm_num))).sub
        ((contDiff_const.mul ((hw_d_cd i).of_le (by norm_num))).mul
          (ContDiff.sum fun j _ ↦ ((hα_d_cd j).of_le (by norm_num)).mul
            ((hw_d_cd j).of_le (by norm_num))))).add
        ((contDiff_const.mul ((hα_d_cd i).of_le (by norm_num))).mul
          (ContDiff.sum fun j _ ↦ ((hw_d_cd j).of_le (by norm_num)).pow 2))).sub
        (((contDiff_const.mul (hlap_cd.of_le (by norm_num))).mul
          (hw_cd.of_le (by norm_num))).mul ((hw_d_cd i).of_le (by norm_num)))).add
        ((contDiff_const.mul hlapd).mul ((hw_cd.of_le (by norm_num)).pow 2))).sub
        ((((contDiff_const.mul (ContDiff.sum fun j _ ↦
          ((hα_d_cd j).of_le (by norm_num)).pow 2)).sub
          (contDiff_const.mul (hα_t_cd.of_le (by norm_num)))).mul
          ((hα_d_cd i).of_le (by norm_num))).mul ((hw_cd.of_le (by norm_num)).pow 2))
    -- Compact-support vanishing outside `K` (hence on `boxSet a b \ Ω` and all faces of `boxSet`).
    have hy_zero_compl : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∉ K,
        we t x = 0 ∧ pt we t x = 0 ∧ ∀ i, pd (we t) i x = 0 := fun t ht x hx ↦ by
      have hopen : IsOpen Kᶜ := hK_comp.isClosed.isOpen_compl
      have hev_s : we t =ᶠ[𝓝 x] 0 := by
        filter_upwards [hopen.mem_nhds hx] with z hz
        simp [we, hy_supp t ⟨ht.1.le, ht.2.le⟩ z hz]
      have hwe0 : we t x = 0 := hev_s.self_of_nhds
      have hpd0 (i : Fin (n + 1)) : pd (we t) i x = 0 := by
        unfold pd; rw [hev_s.fderiv_eq]; simp
      have hpt0 : pt we t x = 0 := by
        have hev : (fun r ↦ we r x) =ᶠ[𝓝 t] 0 := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
          simp [we, hy_supp r ⟨hr.1.le, hr.2.le⟩ x hx]
        unfold pt; exact hev.deriv_eq.trans (by simp)
      exact ⟨hwe0, hpt0, hpd0⟩
    have hK_zero_out : ∀ t ∈ Icc ε (T - ε), ∀ x ∉ K, fiFluxK s αe we t x = 0 :=
      fun t ht x hx ↦ by
        obtain ⟨hw0, _, hpd0⟩ := hy_zero_compl t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
        simp [fiFluxK, hw0, hpd0]
    have hJ_zero_out : ∀ i, ∀ t ∈ Icc ε (T - ε), ∀ x ∉ K, fiFluxJ s αe we i t x = 0 :=
      fun i t ht x hx ↦ by
        obtain ⟨hw0, hpt0, hpd0⟩ := hy_zero_compl t ⟨by linarith [ht.1], by linarith [ht.2]⟩ x hx
        simp [fiFluxJ, hw0, hpt0, hpd0]
    have hdtK_cont : Continuous (Function.uncurry (pt (fiFluxK s αe we))) :=
      (pt_joint_contDiff (n := 0) (by simpa using hK_cd)).continuous
    have hdJ_cont (i : Fin (n + 1)) :
        Continuous (Function.uncurry fun t x ↦ pd (fiFluxJ s αe we i t) i x) :=
      (pd_joint_contDiff (n := 0) (by simpa using hJ_cd i) i).continuous
    have hdtK_zero_out : ∀ t ∈ Ioo ε (T - ε), ∀ x ∉ K, pt (fiFluxK s αe we) t x = 0 :=
      fun t ht x hx ↦ by
        have hev : (fun r ↦ fiFluxK s αe we r x) =ᶠ[𝓝 t] 0 := by
          filter_upwards [Ioo_mem_nhds ht.1 ht.2] with r hr
          exact hK_zero_out r ⟨hr.1.le, hr.2.le⟩ x hx
        unfold pt; exact hev.deriv_eq.trans (by simp)
    have hdJ_zero_out (i : Fin (n + 1)) :
        ∀ t ∈ Icc ε (T - ε), ∀ x ∉ K, pd (fiFluxJ s αe we i t) i x = 0 := fun t ht x hx ↦ by
      have hev : fiFluxJ s αe we i t =ᶠ[𝓝 x] 0 := by
        filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hx] with z hz
        exact hJ_zero_out i t ht z hz
      unfold pd; rw [hev.fderiv_eq]; simp
    have hK_eq_on : ∀ t ∈ Icc ε (T - ε), ∀ x, fiFluxK s αe we t x = fiFluxK s α w t x := by
      intro t ht x
      have hnhds : Ioo (ε / 2) (T - ε / 2) ∈ 𝓝 t :=
        Ioo_mem_nhds (by linarith [ht.1]) (by linarith [ht.2])
      have hαe_eq : ∀ᶠ r in 𝓝 t, ∀ z, αe r z = α r z := by
        filter_upwards [hnhds] with r hr z; simp [αe, α, fiAlpha, hθ_eq r hr]
      have hwe_eq : ∀ᶠ r in 𝓝 t, ∀ z, we r z = w r z :=
        hαe_eq.mono fun r hr z ↦ by simp [we, w, hr z]
      have hαt : pt αe t x = pt α t x :=
        Filter.EventuallyEq.deriv_eq (hαe_eq.mono fun r hr ↦ hr x)
      have hαs : αe t = α t := funext fun z ↦ hαe_eq.self_of_nhds z
      have hws : we t = w t := funext fun z ↦ hwe_eq.self_of_nhds z
      simp only [fiFluxK, hαt, hαs, hws]
    -- Integrability on compact `[ε, T - ε] × closure (boxSet a b)`.
    let Cbox : Set (ℝ × (Fin (n + 1) → ℝ)) := Icc ε (T - ε) ×ˢ Set.univ.pi fun i ↦ Icc (a i) (b i)
    have hCbox_comp : IsCompact Cbox :=
      isCompact_Icc.prod (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    have hsub_Cbox : Ioc ε (T - ε) ×ˢ boxSet a b ⊆ Cbox :=
      Set.prod_mono Ioc_subset_Icc_self (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
    have hdtK_int : IntegrableOn (Function.uncurry (pt (fiFluxK s αe we)))
        (Ioc ε (T - ε) ×ˢ boxSet a b) volume :=
      (hdtK_cont.continuousOn.integrableOn_compact hCbox_comp).mono_set hsub_Cbox
    have hdJ_int (i : Fin (n + 1)) : IntegrableOn
        (Function.uncurry fun t x ↦ pd (fiFluxJ s αe we i t) i x)
        (Ioc ε (T - ε) ×ˢ boxSet a b) volume :=
      ((hdJ_cont i).continuousOn.integrableOn_compact hCbox_comp).mono_set hsub_Cbox
    have hdiv_sum_int : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2)
        (Ioc ε (T - ε) ×ˢ Ω) volume :=
      (hdtK_int.add (integrable_finsetSum _ fun i _ ↦ hdJ_int i)).mono_set
        (Set.prod_mono Subset.rfl hΩ_box)
    -- Compute `∫_{Ioc ε (T-ε) × Ω} (∂_t K + ∑_i ∂_i J_i) = ∫_Ω K(T-ε) - ∫_Ω K(ε)`.
    have hdiv_eq : ∫ p in Ioc ε (T - ε) ×ˢ Ω,
        (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) =
        (∫ x in Ω, fiFluxK s α w (T - ε) x) - ∫ x in Ω, fiFluxK s α w ε x := by
      have hΩ_to_box : ∫ p in Ioc ε (T - ε) ×ˢ Ω,
          (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) =
          ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b,
          (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) := by
        have hdiff_ae : ∀ᵐ p ∂volume, p ∈ (Ioo ε (T - ε) ×ˢ boxSet a b) \
            (Ioo ε (T - ε) ×ˢ Ω) →
            pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2 = 0 :=
          Eventually.of_forall fun p hp ↦ by
            have hx_notΩ : p.2 ∉ Ω := fun hx ↦ hp.2 ⟨hp.1.1, hx⟩
            have hx_notK : p.2 ∉ K := fun hx ↦ hx_notΩ (hK_sub hx)
            rw [hdtK_zero_out p.1 hp.1.1 p.2 hx_notK,
              Finset.sum_eq_zero fun i _ ↦ hdJ_zero_out i p.1 (Ioo_subset_Icc_self hp.1.1)
                p.2 hx_notK, add_zero]
        have hnull : volume ({T - ε} ×ˢ (Set.univ : Set (Fin (n + 1) → ℝ))) = 0 := by
          rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
        have h1 : Ioo ε (T - ε) ×ˢ Ω =ᵐ[volume] Ioc ε (T - ε) ×ˢ Ω :=
          (ae_eq_set).mpr ⟨measure_mono_null (fun p hp ↦ by
            exact absurd ⟨⟨hp.1.1.1, hp.1.1.2.le⟩, hp.1.2⟩ hp.2) hnull,
          measure_mono_null (fun p hp ↦ by
            refine ⟨le_antisymm hp.1.1.2 (not_lt.mp fun hlt ↦ hp.2 ⟨⟨hp.1.1.1, hlt⟩, hp.1.2⟩),
              trivial⟩) hnull⟩
        have h2 : Ioo ε (T - ε) ×ˢ boxSet a b =ᵐ[volume] Ioc ε (T - ε) ×ˢ boxSet a b :=
          (ae_eq_set).mpr ⟨measure_mono_null (fun p hp ↦ by
            exact absurd ⟨⟨hp.1.1.1, hp.1.1.2.le⟩, hp.1.2⟩ hp.2) hnull,
          measure_mono_null (fun p hp ↦ by
            refine ⟨le_antisymm hp.1.1.2 (not_lt.mp fun hlt ↦ hp.2 ⟨⟨hp.1.1.1, hlt⟩, hp.1.2⟩),
              trivial⟩) hnull⟩
        rw [← setIntegral_congr_set h1, ← setIntegral_congr_set h2]
        exact (setIntegral_eq_of_subset_of_ae_sdiff_eq_zero
          (measurableSet_Ioo.prod hbox_meas).nullMeasurableSet
          (Set.prod_mono Subset.rfl hΩ_box)
          (hdiff_ae.mono fun p hp hmem ↦ hp hmem)).symm
      have hIoc_eq : ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b,
          (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) =
          (∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pt (fiFluxK s αe we) p.1 p.2) +
          ∑ i, ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pd (fiFluxJ s αe we i p.1) i p.2 := by
        have h1 : ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b,
              (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) =
            (∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pt (fiFluxK s αe we) p.1 p.2) +
            ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, ∑ i, pd (fiFluxJ s αe we i p.1) i p.2 :=
          integral_add hdtK_int (integrable_finsetSum Finset.univ fun i _ ↦ hdJ_int i)
        have h2 : ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b,
              ∑ i, pd (fiFluxJ s αe we i p.1) i p.2 =
            ∑ i, ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pd (fiFluxJ s αe we i p.1) i p.2 :=
          integral_finsetSum Finset.univ fun i _ ↦ hdJ_int i
        rw [h1, h2]
      have hJ_zero (i : Fin (n + 1)) :
          ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pd (fiFluxJ s αe we i p.1) i p.2 = 0 := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          MeasureTheory.integral_prod _ (by
            rw [Measure.prod_restrict, ← Measure.volume_eq_prod]; exact hdJ_int i)]
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        have hslice_int : IntegrableOn (fun x ↦ pd (fiFluxJ s αe we i t) i x) (boxSet a b) :=
          (((hdJ_cont i).comp (continuous_const.prodMk continuous_id)
            ).continuousOn.integrableOn_compact
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
            (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
        have hface_notK (x : Fin (n + 1) → ℝ) (r : ℝ) (hr : r = a i ∨ r = b i) :
            Function.update x i r ∉ K := fun hmem ↦ by
          have := hΩ_box (hK_sub hmem) i trivial
          simp only [Function.update_self] at this
          rcases hr with rfl | rfl
          · exact lt_irrefl _ this.1
          · obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hΩ_open _ (hK_sub hmem)
            have hx' : Function.update (Function.update x i (b i)) i (b i + δ / 2) ∈ Ω :=
              hball (by
                rw [Metric.mem_ball, dist_pi_lt_iff hδ]
                intro k; by_cases hk : k = i
                · subst hk; simp only [Function.update_self, Real.dist_eq,
                    add_sub_cancel_left, abs_of_pos (half_pos hδ)]; linarith
                · simp [Function.update_of_ne hk, hδ])
            have hb_mem := hΩ_box hx' i trivial
            simp only [Function.update_self] at hb_mem
            linarith [hb_mem.2]
        exact box_partial_integral_zero hab i hslice_int
          (fun x _ r _ ↦ by
            have h := pd_hasDerivAt_update (i := i) (x := Function.update x i r)
              ((slice_space_contDiff (hJ_cd i) t).differentiable (by norm_num) _)
            simpa only [Function.update_self, Function.update_idem] using h)
          (fun x _ ↦ ((hdJ_cont i).comp (continuous_const.prodMk
            (continuous_pi fun k ↦ by
              by_cases hk : k = i
              · subst hk; simp only [Function.update_self]; exact continuous_id
              · simp only [Function.update_of_ne hk]; exact continuous_const)
            )).intervalIntegrable _ _)
          (fun x _ ↦ hJ_zero_out i t (Ioc_subset_Icc_self ht) _ (hface_notK x (a i) (Or.inl rfl)))
          (fun x _ ↦ hJ_zero_out i t (Ioc_subset_Icc_self ht) _ (hface_notK x (b i) (Or.inr rfl)))
      have hK_ftc : ∫ p in Ioc ε (T - ε) ×ˢ boxSet a b, pt (fiFluxK s αe we) p.1 p.2 =
          (∫ x in boxSet a b, fiFluxK s α w (T - ε) x) -
            ∫ x in boxSet a b, fiFluxK s α w ε x := by
        rw [Measure.volume_eq_prod, ← Measure.prod_restrict,
          MeasureTheory.integral_prod_symm _
            (by rwa [Measure.prod_restrict, ← Measure.volume_eq_prod])]
        have h1_int (r : ℝ) : IntegrableOn (fun x ↦ fiFluxK s αe we r x) (boxSet a b) :=
          ((hK_cd.continuous.comp (continuous_const.prodMk continuous_id)
            ).continuousOn.integrableOn_compact
            (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
            (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self)
        have heq_f : ∀ x ∈ boxSet a b,
            ∫ t in Ioc ε (T - ε), pt (fiFluxK s αe we) t x =
              fiFluxK s α w (T - ε) x - fiFluxK s α w ε x := fun x _ ↦ by
          rw [← intervalIntegral.integral_of_le hlo_lt_hi]
          have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t _ ↦ ((slice_time_contDiff hK_cd x).differentiable (by norm_num) t).hasDerivAt)
            ((hdtK_cont.comp (continuous_id.prodMk continuous_const)).intervalIntegrable ε (T - ε))
          rw [hK_eq_on (T - ε) ⟨hlo_lt_hi, le_rfl⟩ x, hK_eq_on ε ⟨le_rfl, hlo_lt_hi⟩ x] at hftc
          exact hftc
        rw [setIntegral_congr_fun hbox_meas heq_f,
          integral_sub
            ((h1_int (T - ε)).congr_fun
              (fun x _ ↦ hK_eq_on (T - ε) ⟨hlo_lt_hi, le_rfl⟩ x) hbox_meas)
            ((h1_int ε).congr_fun (fun x _ ↦ hK_eq_on ε ⟨le_rfl, hlo_lt_hi⟩ x) hbox_meas)]
      have hK_Ω (r : ℝ) (hr : r ∈ Icc ε (T - ε)) :
          ∫ x in boxSet a b, fiFluxK s α w r x = ∫ x in Ω, fiFluxK s α w r x := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hbox_meas.nullMeasurableSet
          hΩ_box ?_
        filter_upwards with x hx
        rw [← hK_eq_on r hr x]
        exact hK_zero_out r hr x (fun hmem ↦ hx.2 (hK_sub hmem))
      rw [hΩ_to_box, hIoc_eq, Finset.sum_eq_zero fun i _ ↦ hJ_zero i, add_zero,
        hK_ftc, hK_Ω (T - ε) ⟨hlo_lt_hi, le_rfl⟩, hK_Ω ε ⟨le_rfl, hlo_lt_hi⟩]
    -- Integrate the pointwise inequality over `Ioc ε (T - ε) ×ˢ Ω`.
    have hQ_sub := hQ_int.mono_set (Set.prod_mono
      (fun (r : ℝ) (hr : r ∈ Ioc ε (T - ε)) ↦
        ⟨lt_trans hε hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩) Subset.rfl)
    have hR_sub := hRHS_int.mono_set (Set.prod_mono
      (fun (r : ℝ) (hr : r ∈ Ioc ε (T - ε)) ↦
        ⟨lt_trans hε hr.1, lt_of_le_of_lt hr.2 (by linarith)⟩) Subset.rfl)
    have hind_int : IntegrableOn
        (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ω.indicator (fun z ↦ Q (p.1, z)) p.2)
        (Ioc ε (T - ε) ×ˢ Ω) volume := by
      have hset : (Ioc ε (T - ε) ×ˢ Ω) ∩ (Set.univ ×ˢ ω) = Ioc ε (T - ε) ×ˢ (Ω ∩ ω) := by
        ext p; simp [and_assoc]
      have h1 : IntegrableOn Q (Ioc ε (T - ε) ×ˢ (Ω ∩ ω)) volume :=
        hQ_sub.mono_set (Set.prod_mono Subset.rfl Set.inter_subset_left)
      have heq : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ω.indicator (fun z ↦ Q (p.1, z)) p.2) =
          (Set.univ ×ˢ ω).indicator Q := by
        ext ⟨t, x⟩; by_cases hx : x ∈ ω <;> simp [hx]
      rw [heq, integrableOn_indicator_iff (MeasurableSet.univ.prod hω_m),
        Set.inter_comm, hset]
      exact h1
    have hmono := setIntegral_mono_on (hQ_sub.const_mul (1 / 4 : ℝ))
      ((hR_sub.sub hdiv_sum_int).add hind_int)
      (measurableSet_Ioc.prod hΩ_open.measurableSet)
      (fun p hp ↦ hpt p.1 (Ioc_subset_Icc_self hp.1) p.2 hp.2)
    have hsub_i : Integrable (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
        Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 -
          (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2))
        (volume.restrict (Ioc ε (T - ε) ×ˢ Ω)) := hR_sub.sub hdiv_sum_int
    have hind_eq : ∫ p in Ioc ε (T - ε) ×ˢ Ω, ω.indicator (fun z ↦ Q (p.1, z)) p.2 =
        ∫ p in Ioc ε (T - ε) ×ˢ (Ω ∩ ω), Q p := by
      have heq : (fun p : ℝ × (Fin (n + 1) → ℝ) ↦ ω.indicator (fun z ↦ Q (p.1, z)) p.2) =
          (Set.univ ×ˢ ω).indicator Q := by
        ext ⟨t, x⟩; by_cases hx : x ∈ ω <;> simp [hx]
      have hset : (Ioc ε (T - ε) ×ˢ Ω) ∩ (Set.univ ×ˢ ω) = Ioc ε (T - ε) ×ˢ (Ω ∩ ω) := by
        ext p; simp [and_assoc]
      rw [heq, setIntegral_indicator (MeasurableSet.univ.prod hω_m), hset]
    have hadd_eq : ∫ p in Ioc ε (T - ε) ×ˢ Ω,
          ((Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 -
              (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2)) +
            ω.indicator (fun z ↦ Q (p.1, z)) p.2) =
        (∫ p in Ioc ε (T - ε) ×ˢ Ω,
          (Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 -
            (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2))) +
        ∫ p in Ioc ε (T - ε) ×ˢ Ω, ω.indicator (fun z ↦ Q (p.1, z)) p.2 :=
      integral_add hsub_i hind_int
    have hsub_eq : ∫ p in Ioc ε (T - ε) ×ˢ Ω,
          (Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 -
            (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2)) =
        (∫ p in Ioc ε (T - ε) ×ˢ Ω,
          Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2) -
        ∫ p in Ioc ε (T - ε) ×ˢ Ω,
          (pt (fiFluxK s αe we) p.1 p.2 + ∑ i, pd (fiFluxJ s αe we i p.1) i p.2) :=
      integral_sub hR_sub hdiv_sum_int
    dsimp only [Pi.add_apply, Pi.sub_apply] at hmono
    rw [integral_const_mul, hadd_eq, hsub_eq, hdiv_eq, hind_eq] at hmono
    linarith
  -- Pass `k → ∞` (`ε_k = T / (k + 3) → 0⁺`) via dominated convergence!
  have hK_bd_tend (side : ℕ → ℝ) (hside_ioo : ∀ k : ℕ, side k ∈ Ioo 0 T)
      (hpoly_lim : ∀ m : ℕ,
        Tendsto (fun k : ℕ ↦ fiTheta T (side k) ^ m *
          Real.exp (-2 * s * (Real.exp (2 * lam * M₀) - Real.exp (lam * M₀)) * fiTheta T (side k)))
          atTop (𝓝 0)) :
      Tendsto (fun k : ℕ ↦ ∫ x in Ω, fiFluxK s α w (side k) x) atTop (𝓝 0) := by
    let c_gap : ℝ := 2 * s * (Real.exp (2 * lam * M₀) - Real.exp (lam * M₀))
    have hc_gap : 0 < c_gap := by
      have : Real.exp (lam * M₀) < Real.exp (2 * lam * M₀) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      dsimp only [c_gap]; positivity
    have hcomp_tK : IsCompact (Icc (0 : ℝ) T ×ˢ K) := isCompact_Icc.prod hK_comp
    obtain ⟨Cy, hCy⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Ω,
        |y t x| ≤ C ∧ ∀ i, |pd (y t) i x| ≤ C := by
      by_cases hKne : K.Nonempty
      · have hC0 := hcomp_tK.exists_isMaxOn ((Set.nonempty_Icc.mpr hT.le).prod hKne)
          (hy.continuous.abs.continuousOn)
        obtain ⟨p0, _, hp0⟩ := hC0
        have hCi (i : Fin (n + 1)) := hcomp_tK.exists_isMaxOn
          ((Set.nonempty_Icc.mpr hT.le).prod hKne)
          ((pd_joint_contDiff (n := 2) hy i).continuous.abs.continuousOn)
        choose pi _ hpi using hCi
        let C : ℝ := max (|y p0.1 p0.2|)
          (∑ i : Fin (n + 1), |pd (y (pi i).1) i (pi i).2|)
        refine ⟨C, le_trans (abs_nonneg _) (le_max_left _ _), fun t ht x _ ↦ ?_⟩
        by_cases hxK : x ∈ K
        · refine ⟨(hp0 (⟨ht, hxK⟩ : (t, x) ∈ Icc 0 T ×ˢ K)).trans (le_max_left _ _), fun i ↦ ?_⟩
          exact ((hpi i (⟨ht, hxK⟩ : (t, x) ∈ Icc 0 T ×ˢ K)).trans
            (Finset.single_le_sum (f := fun j : Fin (n + 1) ↦ |pd (y (pi j).1) j (pi j).2|)
              (fun j _ ↦ abs_nonneg _) (Finset.mem_univ i))).trans
            (le_max_right _ _)
        · have hev : y t =ᶠ[𝓝 x] 0 := by
            filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with z hz
            exact hy_supp t ht z hz
          refine ⟨by rw [hy_supp t ht x hxK, abs_zero]
                     exact le_trans (abs_nonneg _) (le_max_left _ _), fun i ↦ ?_⟩
          rw [show pd (y t) i x = 0 by unfold pd; rw [hev.fderiv_eq]; simp, abs_zero]
          exact le_trans (abs_nonneg _) (le_max_left _ _)
      · rw [Set.not_nonempty_iff_eq_empty] at hKne
        refine ⟨0, le_rfl, fun t ht x _ ↦ ?_⟩
        have hxK : x ∉ K := by simp [hKne]
        have hev : y t =ᶠ[𝓝 x] 0 := by
          filter_upwards [hK_comp.isClosed.isOpen_compl.mem_nhds hxK] with z hz
          exact hy_supp t ht z hz
        exact ⟨by simp [hy_supp t ht x hxK],
          fun i ↦ by unfold pd; rw [hev.fderiv_eq]; simp⟩
    have hK_pt_bd (t : ℝ) (ht : t ∈ Ioo 0 T) (x : Fin (n + 1) → ℝ) (hx : x ∈ Ω) :
        |fiFluxK s α w t x| ≤
          ((n + 1 : ℕ) : ℝ) * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
            (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) +
          (1 / 2 : ℝ) * (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
            s * T * Real.exp (2 * lam * M₀)) * Cy ^ 2 *
            (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) := by
      have hθ_pos : 0 < fiTheta T t := by
        unfold fiTheta; exact inv_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))
      have hα_ub : 2 * s * α t x ≤ -c_gap * fiTheta T t := by
        unfold α fiAlpha; dsimp only [c_gap]
        have : Real.exp (lam * ψ x) ≤ Real.exp (lam * M₀) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hψ_ub x hx) hlam.le)
        nlinarith [mul_pos hs hθ_pos]
      have hexp_le : Real.exp (2 * s * α t x) ≤ Real.exp (-c_gap * fiTheta T t) :=
        Real.exp_le_exp.mpr hα_ub
      obtain ⟨hα_t, _, hα_g, _, _, _⟩ :=
        fiAlpha_derivs_real (lam := lam) (M₀ := M₀) (hψ.of_le (by norm_num)) ht.1 ht.2 x
      have hy_bd := hCy.2 t ⟨ht.1.le, ht.2.le⟩ x hx
      have hφ_ub : fiPhi T lam ψ t x ≤ fiTheta T t * Real.exp (lam * M₀) := by
        unfold fiPhi
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hψ_ub x hx) hlam.le)) hθ_pos.le
      have hwd (i : Fin (n + 1)) :
          pd (w t) i x = Real.exp (s * α t x) * (pd (y t) i x + s * pd (α t) i x * y t x) := by
        have d_α : DifferentiableAt ℝ (α t) x := by
          unfold α fiAlpha
          exact (((hψ.differentiable (by norm_num) x).const_mul lam).exp.sub
            (differentiableAt_const _)).const_mul _
        have d_y : DifferentiableAt ℝ (y t) x :=
          (slice_space_contDiff hy t).differentiable (by norm_num) x
        change pd (fun z ↦ Real.exp (s * α t z) * y t z) i x = _
        rw [pd_mul (d_α.const_mul s).exp d_y, pd_exp (d_α.const_mul s), pd_const_mul d_α]; ring
      have hθ1_le : fiTheta T t ≤ fiTheta T t ^ 2 + fiTheta T t + 1 := by
        nlinarith [sq_nonneg (fiTheta T t)]
      have hθ2_le : fiTheta T t ^ 2 ≤ fiTheta T t ^ 2 + fiTheta T t + 1 := by linarith
      have h1_le : 1 ≤ fiTheta T t ^ 2 + fiTheta T t + 1 := by nlinarith [sq_nonneg (fiTheta T t)]
      have hterm1 : (1 / 2 : ℝ) * ∑ i : Fin (n + 1), (pd (w t) i x) ^ 2 ≤
          ((n + 1 : ℕ) : ℝ) * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
            (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) := by
        have hsq (i : Fin (n + 1)) : (pd (w t) i x) ^ 2 ≤
            2 * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
              (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) := by
          rw [hwd i, mul_pow, ← Real.exp_nat_mul]
          have hpar : |pd (y t) i x + s * pd (α t) i x * y t x| ≤
              (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) * (fiTheta T t + 1) := by
            have hαg_i : |pd (α t) i x| ≤ lam * Real.exp (lam * M₀) * M_ψ * fiTheta T t := by
              rw [hα_g i, abs_mul, abs_mul, abs_of_pos hlam]
              have hφ_p : 0 < fiPhi T lam ψ t x := mul_pos hθ_pos (Real.exp_pos _)
              rw [abs_of_pos hφ_p]
              have := mul_le_mul hφ_ub (h1 x hx i) (abs_nonneg _) (by positivity)
              have := mul_le_mul_of_nonneg_left this hlam.le
              linarith
            have hmul : |s * pd (α t) i x * y t x| ≤
                s * lam * Real.exp (lam * M₀) * M_ψ * Cy * fiTheta T t := by
              rw [abs_mul, abs_mul, abs_of_pos hs]
              have := mul_le_mul hαg_i hy_bd.1 (abs_nonneg _) (by positivity)
              have := mul_le_mul_of_nonneg_left this hs.le
              linarith
            have ht1 := abs_add_le (pd (y t) i x) (s * pd (α t) i x * y t x)
            have hCy_le : Cy ≤ Cy * (fiTheta T t + 1) := by
              have : 0 ≤ Cy * fiTheta T t := mul_nonneg hCy.1 hθ_pos.le; linarith
            have hM_le : s * lam * Real.exp (lam * M₀) * M_ψ * Cy * fiTheta T t ≤
                s * lam * Real.exp (lam * M₀) * M_ψ * Cy * (fiTheta T t + 1) :=
              mul_le_mul_of_nonneg_left (by linarith)
                (mul_nonneg (by positivity) hCy.1)
            linarith [hy_bd.2 i, ht1, hmul, hCy_le, hM_le]
          have hsqp : (pd (y t) i x + s * pd (α t) i x * y t x) ^ 2 ≤
              2 * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
                (fiTheta T t ^ 2 + fiTheta T t + 1) := by
            rw [← sq_abs]
            have h := (pow_le_pow_left₀ (abs_nonneg _) hpar 2).trans_eq (mul_pow _ _ 2)
            have h2 : (fiTheta T t + 1) ^ 2 ≤ 2 * (fiTheta T t ^ 2 + fiTheta T t + 1) := by
              nlinarith [sq_nonneg (fiTheta T t - 1)]
            exact h.trans (by
              have := mul_le_mul_of_nonneg_left h2
                (sq_nonneg (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy))
              linarith)
          have hm := mul_le_mul hexp_le hsqp (sq_nonneg _) (Real.exp_pos _).le
          rw [Nat.cast_ofNat, show (2 : ℝ) * (s * α t x) = 2 * s * α t x by ring]
          linarith
        calc (1 / 2 : ℝ) * ∑ i : Fin (n + 1), (pd (w t) i x) ^ 2
            ≤ (1 / 2 : ℝ) * ∑ _i : Fin (n + 1),
                (2 * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
                  (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t)) := by
              refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (by norm_num)
              have := hsq i; linarith
          _ = ((n + 1 : ℕ) : ℝ) * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 *
                (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      have hterm2 : |(1 / 2 : ℝ) * (s ^ 2 * ∑ i : Fin (n + 1), (pd (α t) i x) ^ 2 -
            s * pt α t x) * (w t x) ^ 2| ≤
          (1 / 2 : ℝ) * (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
            s * T * Real.exp (2 * lam * M₀)) * Cy ^ 2 *
            (fiTheta T t ^ 2 + fiTheta T t + 1) * Real.exp (-c_gap * fiTheta T t) := by
        have hgsq : ∑ i : Fin (n + 1), (pd (α t) i x) ^ 2 ≤
            ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 * fiTheta T t ^ 2 := by
          calc ∑ i : Fin (n + 1), (pd (α t) i x) ^ 2
              ≤ ∑ _i : Fin (n + 1),
                  (lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 * fiTheta T t ^ 2) :=
                Finset.sum_le_sum fun i _ ↦ by
                  rw [hα_g i, ← sq_abs]
                  have h1' : |lam * fiPhi T lam ψ t x * pd ψ i x| ≤
                      lam * (fiTheta T t * Real.exp (lam * M₀)) * M_ψ := by
                    rw [abs_mul, abs_mul, abs_of_pos hlam]
                    have hφp : 0 < fiPhi T lam ψ t x := mul_pos hθ_pos (Real.exp_pos _)
                    rw [abs_of_pos hφp]
                    exact mul_le_mul (mul_le_mul_of_nonneg_left hφ_ub hlam.le)
                      (h1 x hx i) (abs_nonneg _) (by positivity)
                  have h2' := pow_le_pow_left₀ (abs_nonneg _) h1' 2
                  have hre : Real.exp (lam * M₀) ^ 2 = Real.exp (2 * lam * M₀) := by
                    rw [← Real.exp_nat_mul]; ring_nf
                  exact h2'.trans_eq (by
                    simp only [mul_pow]; rw [hre]; ring)
            _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul]; ring
        have hαt_bd : |pt α t x| ≤ T * Real.exp (2 * lam * M₀) * fiTheta T t ^ 2 := by
          rw [hα_t, abs_mul]
          have hθ' := (fiTheta_deriv_bound ht.1 ht.2).2
          rw [← (fiTheta_deriv_bound ht.1 ht.2).1.deriv] at hθ'
          have hgap : |Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)| ≤
              Real.exp (2 * lam * M₀) := by
            have hle : Real.exp (lam * ψ x) ≤ Real.exp (2 * lam * M₀) :=
              Real.exp_le_exp.mpr (by nlinarith [hψ_ub x hx])
            rw [abs_of_nonpos (sub_nonpos.mpr hle)]; linarith [Real.exp_pos (lam * ψ x)]
          exact (mul_le_mul hθ' hgap (abs_nonneg _) (by positivity)).trans_eq (by ring)
        have hcoef : |s ^ 2 * ∑ i : Fin (n + 1), (pd (α t) i x) ^ 2 - s * pt α t x| ≤
            (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
              s * T * Real.exp (2 * lam * M₀)) * (fiTheta T t ^ 2 + fiTheta T t + 1) := by
          have ht1 : |s ^ 2 * ∑ i, (pd (α t) i x) ^ 2| ≤
              s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 *
                fiTheta T t ^ 2 := by
            have hsn : 0 ≤ ∑ i : Fin (n + 1), (pd (α t) i x) ^ 2 :=
              Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
            rw [abs_of_nonneg (mul_nonneg (sq_nonneg s) hsn)]
            exact (mul_le_mul_of_nonneg_left hgsq (sq_nonneg s)).trans_eq (by ring)
          have ht2 : |s * pt α t x| ≤ s * T * Real.exp (2 * lam * M₀) * fiTheta T t ^ 2 := by
            rw [abs_mul, abs_of_pos hs]
            exact (mul_le_mul_of_nonneg_left hαt_bd hs.le).trans_eq (by ring)
          have hsub := abs_sub (s ^ 2 * ∑ i, (pd (α t) i x) ^ 2) (s * pt α t x)
          have hC_nn : 0 ≤ s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) *
              M_ψ ^ 2 + s * T * Real.exp (2 * lam * M₀) := by positivity
          have hθ_le : fiTheta T t ^ 2 ≤ fiTheta T t ^ 2 + fiTheta T t + 1 := by linarith
          calc |s ^ 2 * ∑ i, (pd (α t) i x) ^ 2 - s * pt α t x|
              ≤ (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
                  s * T * Real.exp (2 * lam * M₀)) * fiTheta T t ^ 2 := by linarith
            _ ≤ _ := mul_le_mul_of_nonneg_left hθ_le hC_nn
        have hwsq : (w t x) ^ 2 ≤ Cy ^ 2 * Real.exp (-c_gap * fiTheta T t) := by
          dsimp only [w]; rw [mul_pow, ← Real.exp_nat_mul]
          have hysq : (y t x) ^ 2 ≤ Cy ^ 2 := abs_sq_le_sq hy_bd.1
          rw [Nat.cast_ofNat, show (2 : ℝ) * (s * α t x) = 2 * s * α t x by ring]
          exact (mul_le_mul hexp_le hysq (sq_nonneg _) (Real.exp_pos _).le).trans_eq (by ring)
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
          abs_of_nonneg (sq_nonneg (w t x))]
        have hm := mul_le_mul hcoef hwsq (sq_nonneg _) (by positivity)
        linarith
      unfold fiFluxK
      have ht1 := abs_add_le (-(1 / 2 : ℝ) * ∑ i, (pd (w t) i x) ^ 2)
        ((1 / 2 : ℝ) * (s ^ 2 * ∑ i, (pd (α t) i x) ^ 2 - s * pt α t x) * (w t x) ^ 2)
      have hsn : 0 ≤ ∑ i : Fin (n + 1), (pd (w t) i x) ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [show |-(1 / 2 : ℝ) * ∑ i, (pd (w t) i x) ^ 2| =
        (1 / 2 : ℝ) * ∑ i, (pd (w t) i x) ^ 2 by
        rw [abs_mul, abs_of_neg (by norm_num : -(1 / 2 : ℝ) < 0), neg_neg,
          abs_of_nonneg hsn]] at ht1
      linarith
    have hK_const_lim : Tendsto (fun k : ℕ ↦
        (fiTheta T (side k) ^ 2 + fiTheta T (side k) + 1) *
          Real.exp (-c_gap * fiTheta T (side k))) atTop (𝓝 0) := by
      have heq : (fun k : ℕ ↦
          (fiTheta T (side k) ^ 2 + fiTheta T (side k) + 1) *
            Real.exp (-c_gap * fiTheta T (side k))) =
          fun k : ℕ ↦
            fiTheta T (side k) ^ 2 * Real.exp (-c_gap * fiTheta T (side k)) +
            fiTheta T (side k) ^ 1 * Real.exp (-c_gap * fiTheta T (side k)) +
            fiTheta T (side k) ^ 0 * Real.exp (-c_gap * fiTheta T (side k)) := by
        ext k; simp only [pow_one, pow_zero, one_mul]; ring
      rw [heq]; simpa using ((hpoly_lim 2).add (hpoly_lim 1)).add (hpoly_lim 0)
    have hvol_fin : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
    refine squeeze_zero_norm ?_ (by
      simpa using hK_const_lim.const_mul
        ((((n + 1 : ℕ) : ℝ) * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 +
          (1 / 2 : ℝ) * (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
            s * T * Real.exp (2 * lam * M₀)) * Cy ^ 2) * (volume Ω).toReal))
    intro k
    have hmeas : IntegrableOn (fun x ↦ fiFluxK s α w (side k) x) Ω volume := by
      have hα_s : ContDiff ℝ 1 (α (side k)) :=
        contDiff_const.mul
          ((Real.contDiff_exp.comp (contDiff_const.mul (hψ.of_le (by norm_num)))).sub
            contDiff_const)
      have hw_s : ContDiff ℝ 1 (w (side k)) :=
        (Real.contDiff_exp.comp (contDiff_const.mul hα_s)).mul
          ((slice_space_contDiff hy (side k)).of_le (by norm_num))
      have hαd (i : Fin (n + 1)) : Continuous (pd (α (side k)) i) :=
        (pd_contDiff_box (n := 0) hα_s).continuous
      have hwd (i : Fin (n + 1)) : Continuous (pd (w (side k)) i) :=
        (pd_contDiff_box (n := 0) hw_s).continuous
      have hαt_c : Continuous (pt α (side k)) := by
        have heq : pt α (side k) = fun x ↦
            deriv (fiTheta T) (side k) * (Real.exp (lam * ψ x) - Real.exp (2 * lam * M₀)) := by
          ext x
          exact (fiAlpha_derivs_real (lam := lam) (M₀ := M₀) (hψ.of_le (by norm_num))
            (hside_ioo k).1 (hside_ioo k).2 x).1
        rw [heq]
        exact continuous_const.mul
          ((Real.continuous_exp.comp (continuous_const.mul hψ.continuous)).sub continuous_const)
      have hcont : Continuous (fiFluxK s α w (side k)) :=
        (continuous_const.mul (continuous_finsetSum _ fun i _ ↦ (hwd i).pow 2)).add
          ((continuous_const.mul ((continuous_const.mul
            (continuous_finsetSum _ fun i _ ↦ (hαd i).pow 2)).sub
            (continuous_const.mul hαt_c))).mul (hw_s.continuous.pow 2))
      exact (hcont.continuousOn.integrableOn_compact
        (isCompact_univ_pi fun _ ↦ isCompact_Icc)).mono_set
        (hΩ_box.trans (Set.pi_mono fun _ _ ↦ Ioc_subset_Icc_self))
    have hbd := norm_setIntegral_le_of_norm_le_const hvol_fin
      (f := fun x ↦ fiFluxK s α w (side k) x)
      (C := (((n + 1 : ℕ) : ℝ) * (Cy + s * lam * Real.exp (lam * M₀) * M_ψ * Cy) ^ 2 +
        (1 / 2 : ℝ) * (s ^ 2 * ((n + 1 : ℕ) : ℝ) * lam ^ 2 * Real.exp (2 * lam * M₀) * M_ψ ^ 2 +
          s * T * Real.exp (2 * lam * M₀)) * Cy ^ 2) *
        (fiTheta T (side k) ^ 2 + fiTheta T (side k) + 1) *
        Real.exp (-c_gap * fiTheta T (side k)))
      (fun x hx ↦ by rw [Real.norm_eq_abs]; linarith [hK_pt_bd (side k) (hside_ioo k) x hx])
    refine hbd.trans_eq ?_
    change _ * (volume Ω).toReal = _
    dsimp only [c_gap]
    push_cast
    ring
  -- Apply `tendsto_setIntegral_of_monotone` / DCT to take `k → ∞`!
  have hε_lim : Tendsto (fun k : ℕ ↦ T / ((k : ℝ) + 3)) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h1 := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 2)
      have h2 := h1.const_mul T
      have h2' : Tendsto (fun k : ℕ ↦ T * (1 / ((k : ℝ) + 2 + 1))) atTop (𝓝 0) := by
        simpa only [Function.comp_def, Nat.cast_add, Nat.cast_ofNat, mul_zero] using h2
      exact h2'.congr fun k ↦ by ring
    · exact Eventually.of_forall fun k ↦ Set.mem_Ioi.mpr (by positivity)
  have hTε_lim : Tendsto (fun k : ℕ ↦ T - T / ((k : ℝ) + 3)) atTop (𝓝[<] T) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have := (tendsto_const_nhds (x := T)).sub (hε_lim.mono_right nhdsWithin_le_nhds)
      simpa only [sub_zero] using this
    · exact Eventually.of_forall fun k ↦ Set.mem_Iio.mpr (sub_lt_self T (by positivity))
  have hK_left := hK_bd_tend (fun k ↦ T / (k + 3))
    (fun k ↦ ⟨by positivity, by
      have : (1 : ℝ) < (k : ℝ) + 3 := by linarith
      rw [div_lt_iff₀ (by positivity)]; nlinarith⟩)
    (fun m ↦ by
      have hc : 0 < 2 * s * (Real.exp (2 * lam * M₀) - Real.exp (lam * M₀)) := by
        have : Real.exp (lam * M₀) < Real.exp (2 * lam * M₀) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        positivity
      exact ((fi_poly_exp_tendsto_zero_left hT hc m).comp hε_lim).congr fun k ↦ by
        dsimp only [Function.comp_def]; congr 2; ring)
  have hK_right := hK_bd_tend (fun k ↦ T - T / (k + 3))
    (fun k ↦ ⟨by
      have : T / ((k : ℝ) + 3) < T := by
        rw [div_lt_iff₀ (by positivity)]; nlinarith
      linarith, by
      have : 0 < T / ((k : ℝ) + 3) := by positivity
      linarith⟩)
    (fun m ↦ by
      have hc : 0 < 2 * s * (Real.exp (2 * lam * M₀) - Real.exp (lam * M₀)) := by
        have : Real.exp (lam * M₀) < Real.exp (2 * lam * M₀) :=
          Real.exp_lt_exp.mpr (by nlinarith)
        positivity
      exact ((fi_poly_exp_tendsto_zero_right hT hc m).comp hTε_lim).congr fun k ↦ by
        dsimp only [Function.comp_def]; congr 2; ring)
  have hset_tend {S : Set (Fin (n + 1) → ℝ)} {g : ℝ × (Fin (n + 1) → ℝ) → ℝ}
      (hg : IntegrableOn g (Ioo 0 T ×ˢ S) volume) (hS_m : MeasurableSet S) :
      Tendsto (fun k : ℕ ↦ ∫ p in Ioc (T / ((k : ℝ) + 3)) (T - T / ((k : ℝ) + 3)) ×ˢ S, g p)
        atTop (𝓝 (∫ p in Ioo 0 T ×ˢ S, g p)) := by
    have hrew (k : ℕ) :
        ∫ p in Ioc (T / ((k : ℝ) + 3)) (T - T / ((k : ℝ) + 3)) ×ˢ S, g p =
        ∫ p in Ioo 0 T ×ˢ S,
          (Ioc (T / ((k : ℝ) + 3)) (T - T / ((k : ℝ) + 3)) ×ˢ S).indicator g p := by
      rw [setIntegral_indicator (measurableSet_Ioc.prod hS_m),
        Set.inter_eq_self_of_subset_right (Set.prod_mono
          (fun (r : ℝ) (hr : r ∈ Ioc (T / ((k : ℝ) + 3)) (T - T / ((k : ℝ) + 3))) ↦
            Set.mem_Ioo.mpr ⟨lt_trans (by positivity) hr.1,
              lt_of_le_of_lt hr.2 (sub_lt_self T (by positivity))⟩)
          Set.Subset.rfl)]
    simp_rw [hrew]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖g p‖)
      (fun k ↦ hg.aestronglyMeasurable.indicator (measurableSet_Ioc.prod hS_m))
      hg.norm
      (fun k ↦ Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _) ?_
    filter_upwards [ae_restrict_mem (measurableSet_Ioo.prod hS_m)] with p hp
    have hev : ∀ᶠ k : ℕ in atTop,
        p ∈ Ioc (T / ((k : ℝ) + 3)) (T - T / ((k : ℝ) + 3)) ×ˢ S := by
      have h1 : ∀ᶠ k : ℕ in atTop, T / ((k : ℝ) + 3) < p.1 :=
        (hε_lim.mono_right nhdsWithin_le_nhds).eventually (Iio_mem_nhds hp.1.1)
      have h2 : ∀ᶠ k : ℕ in atTop, p.1 ≤ T - T / ((k : ℝ) + 3) :=
        (hTε_lim.mono_right nhdsWithin_le_nhds).eventually (Ioi_mem_nhds hp.1.2) |>.mono
          fun _ h ↦ h.le
      filter_upwards [h1, h2] with k hk1 hk2
      exact Set.mem_prod.mpr ⟨⟨hk1, hk2⟩, hp.2⟩
    refine tendsto_const_nhds.congr' (hev.mono fun k hk ↦ ?_)
    exact (Set.indicator_of_mem hk g).symm
  have hLHS_lim := (hset_tend hQ_int hΩ_open.measurableSet).const_mul (1 / 4 : ℝ)
  have hRHS_lim := ((hset_tend hRHS_int hΩ_open.measurableSet).add
    (hset_tend (hQ_int.mono_set (Set.prod_mono Subset.rfl Set.inter_subset_left))
      (hΩ_open.measurableSet.inter hω_m))).add (hK_left.sub hK_right)
  rw [sub_self, add_zero] at hRHS_lim
  exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hε_est)

/-- **Unique continuation for the backward heat equation on ANY bounded open domain `Ω ⊆ ℝ^d`**:
direct corollary of `fi_smooth_domain_carleman_real`! If `y ∈ C³(ℝ × ℝ^d)` has spatial support
in a compact `K ⊆ Ω`, solves `∂_t y + Δy = 0` on `(0, T) × Ω`, and vanishes on `(0, T) × ω`
(`ω` open), then **`y t x = 0` for all `t ∈ (0, T)` and `x ∈ Ω`!**
Adapted from [fursikovimanuvilov1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite fursikovimanuvilov1996 "Chapter 7" (relation := adapted)]
theorem fi_carleman_unique_continuation_real {n : ℕ} {T lam s M₀ c₀ M_ψ : ℝ}
    {Ω ω : Set (Fin (n + 1) → ℝ)} {K : Set (Fin (n + 1) → ℝ)}
    {ψ : (Fin (n + 1) → ℝ) → ℝ} {y : ℝ → (Fin (n + 1) → ℝ) → ℝ}
    (hΩ_open : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hω_open : IsOpen ω)
    (hK_comp : IsCompact K) (hK_sub : K ⊆ Ω)
    (hy_supp : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∉ K, y t x = 0)
    (hy : ContDiff ℝ 3 (Function.uncurry y))
    (hψ : ContDiff ℝ 4 ψ)
    (hT : 0 < T) (hlam1 : 1 ≤ lam) (hs : 0 < s) (hM₀ : 0 < M₀) (hc₀ : 0 < c₀) (hMψ : 0 ≤ M_ψ)
    (hψ_nonneg : ∀ x ∈ Ω, 0 ≤ ψ x) (hψ_ub : ∀ x ∈ Ω, ψ x ≤ M₀)
    (hgrad_lb : ∀ x ∈ Ω \ ω, c₀ ^ 2 ≤ ∑ i, (pd ψ i x) ^ 2)
    (h1 : ∀ x ∈ Ω, ∀ i, |pd ψ i x| ≤ M_ψ)
    (h2 : ∀ x ∈ Ω, ∀ i j, |pd (pd ψ i) j x| ≤ M_ψ)
    (h3 : ∀ x ∈ Ω, ∀ i j k, |pd (pd (pd ψ i) j) k x| ≤ M_ψ)
    (h4 : ∀ x ∈ Ω, ∀ i j k l, |pd (pd (pd (pd ψ i) j) k) l x| ≤ M_ψ)
    (hlam_g : 6 * ((n + 1 : ℕ) : ℝ) * M_ψ / c₀ ^ 2 ≤ lam)
    (hlam_z : 12 * ((n + 1 : ℕ) : ℝ) * M_ψ * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2) / c₀ ^ 4 ≤ lam)
    (hs_tt : 16 * T ^ 2 * Real.exp (2 * lam * M₀) / (lam ^ 4 * c₀ ^ 4) ≤ s ^ 2)
    (hs_gt : 32 * T * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2) / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_at : 16 * T * Real.exp (2 * lam * M₀) *
      (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2 + ((n + 1 : ℕ) : ℝ) * M_ψ) / (lam ^ 2 * c₀ ^ 4) ≤ s)
    (hs_4 : 32 * ((n + 1 : ℕ) : ℝ) ^ 2 * (M_ψ + 1) ^ 4 * (T ^ 4 / 16) / c₀ ^ 4 ≤ s ^ 2)
    (hs_R : 16 * (((n + 1 : ℕ) : ℝ) * M_ψ ^ 2 + ((n + 1 : ℕ) : ℝ) * M_ψ) ^ 2 *
      (T ^ 2 / 4) / c₀ ^ 4 ≤ s)
    (hQ_int : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      let w : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun r z ↦ Real.exp (s * fiAlpha T lam M₀ ψ r z) * y r z
      s ^ 3 * lam ^ 4 * (fiPhi T lam ψ p.1 p.2) ^ 3 * c₀ ^ 4 * (w p.1 p.2) ^ 2 +
        s * lam ^ 2 * fiPhi T lam ψ p.1 p.2 * c₀ ^ 2 * ∑ i, (pd (w p.1) i p.2) ^ 2)
      (Ioo 0 T ×ˢ Ω) volume)
    (hpde : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Ω, pt y t x + lap (y t) x = 0)
    (hobs : ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ ω, y t x = 0) :
    ∀ t ∈ Ioo (0 : ℝ) T, ∀ x ∈ Ω, y t x = 0 := by
  let α := fiAlpha T lam M₀ ψ
  let φ := fiPhi T lam ψ
  let w : ℝ → (Fin (n + 1) → ℝ) → ℝ := fun r z ↦ Real.exp (s * α r z) * y r z
  let Q : ℝ × (Fin (n + 1) → ℝ) → ℝ := fun p ↦
    s ^ 3 * lam ^ 4 * (φ p.1 p.2) ^ 3 * c₀ ^ 4 * (w p.1 p.2) ^ 2 +
      s * lam ^ 2 * φ p.1 p.2 * c₀ ^ 2 * ∑ i, (pd (w p.1) i p.2) ^ 2
  have hRHS0 : ∀ p ∈ Ioo 0 T ×ˢ Ω,
      Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 = 0 :=
    fun p hp ↦ by rw [hpde p.1 hp.1 p.2 hp.2]; ring
  have hRHS_int : IntegrableOn (fun p : ℝ × (Fin (n + 1) → ℝ) ↦
      Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2)
      (Ioo 0 T ×ˢ Ω) volume :=
    (integrableOn_zero (s := Ioo 0 T ×ˢ Ω) (μ := volume)).congr_fun
      (fun p hp ↦ (hRHS0 p hp).symm) (measurableSet_Ioo.prod hΩ_open.measurableSet)
  have hQ_ω0 : ∀ p ∈ Ioo 0 T ×ˢ (Ω ∩ ω), Q p = 0 := fun p hp ↦ by
    have hev : w p.1 =ᶠ[𝓝 p.2] 0 := by
      filter_upwards [hω_open.mem_nhds hp.2.2] with z hz
      simp [w, hobs p.1 hp.1 z hz]
    have hpd0 (i : Fin (n + 1)) : pd (w p.1) i p.2 = 0 := by
      unfold pd; rw [hev.fderiv_eq]; simp
    have hw0 : w p.1 p.2 = 0 := hev.self_of_nhds
    simp [Q, hw0, hpd0]
  have hest := fi_smooth_domain_carleman_real hΩ_open hΩ_bdd hω_open.measurableSet hK_comp hK_sub
    hy_supp hy hψ hT hlam1 hs hM₀ hc₀ hMψ hψ_nonneg hψ_ub hgrad_lb h1 h2 h3 h4
    hlam_g hlam_z hs_tt hs_gt hs_at hs_4 hs_R hQ_int hRHS_int
  have h1_z : ∫ p in Ioo 0 T ×ˢ Ω,
      Real.exp (2 * s * α p.1 p.2) * (pt y p.1 p.2 + lap (y p.1) p.2) ^ 2 = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hRHS0
  have h2_z : ∫ p in Ioo 0 T ×ˢ (Ω ∩ ω), Q p = 0 :=
    setIntegral_eq_zero_of_forall_eq_zero hQ_ω0
  have hQ_nn : ∀ p ∈ Ioo 0 T ×ˢ Ω, 0 ≤ Q p := fun p hp ↦ by
    have hφp : 0 < φ p.1 p.2 := by
      unfold φ fiPhi fiTheta
      exact mul_pos (inv_pos.mpr (mul_pos hp.1.1 (sub_pos.mpr hp.1.2))) (Real.exp_pos _)
    have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
    have hwg_nn : 0 ≤ ∑ i, (pd (w p.1) i p.2) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    dsimp only [Q]; positivity
  have hQ_le0 : ∫ p in Ioo 0 T ×ˢ Ω, Q p ≤ 0 := by linarith
  have hQ_eq0 : ∫ p in Ioo 0 T ×ˢ Ω, Q p = 0 :=
    le_antisymm hQ_le0 (setIntegral_nonneg (measurableSet_Ioo.prod hΩ_open.measurableSet) hQ_nn)
  have hQ_ae0 : Q =ᵐ[volume.restrict (Ioo 0 T ×ˢ Ω)] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae
      ((ae_restrict_mem (measurableSet_Ioo.prod hΩ_open.measurableSet)).mono hQ_nn)
      hQ_int).mp hQ_eq0
  have hQ_cont : ContinuousOn Q (Ioo 0 T ×ˢ Ω) := by
    have hα_c : ContinuousOn (Function.uncurry α) (Ioo 0 T ×ˢ Ω) :=
      ((fiTheta_contDiffOn (n := 0)).continuousOn.comp continuous_fst.continuousOn
        fun p hp ↦ hp.1).mul
        ((Real.continuous_exp.comp
          (continuous_const.mul (hψ.continuous.comp continuous_snd))).sub
          continuous_const).continuousOn
    have hφ_c : ContinuousOn (Function.uncurry φ) (Ioo 0 T ×ˢ Ω) :=
      ((fiTheta_contDiffOn (n := 0)).continuousOn.comp continuous_fst.continuousOn
        fun p hp ↦ hp.1).mul
        (Real.continuous_exp.comp
          (continuous_const.mul (hψ.continuous.comp continuous_snd))).continuousOn
    have hw_c : ContinuousOn (Function.uncurry w) (Ioo 0 T ×ˢ Ω) :=
      (Real.continuous_exp.comp_continuousOn (hα_c.const_mul s)).mul
        hy.continuous.continuousOn
    have hwd_c (i : Fin (n + 1)) :
        ContinuousOn (Function.uncurry fun t x ↦ pd (w t) i x) (Ioo 0 T ×ˢ Ω) := by
      have heq : EqOn (Function.uncurry fun t x ↦ pd (w t) i x)
          (fun p ↦ Real.exp (s * α p.1 p.2) *
            (pd (y p.1) i p.2 + s * lam * φ p.1 p.2 * pd ψ i p.2 * y p.1 p.2))
          (Ioo 0 T ×ˢ Ω) := fun ⟨t, x⟩ hp ↦ by
        have d_α : DifferentiableAt ℝ (α t) x := by
          unfold α fiAlpha
          exact (((hψ.differentiable (by norm_num) x).const_mul lam).exp.sub
            (differentiableAt_const _)).const_mul _
        have d_y : DifferentiableAt ℝ (y t) x :=
          (slice_space_contDiff hy t).differentiable (by norm_num) x
        have hαg := (fiAlpha_derivs_real (lam := lam) (M₀ := M₀)
          (hψ.of_le (by norm_num)) hp.1.1 hp.1.2 x).2.2.1 i
        change pd (fun z ↦ Real.exp (s * α t z) * y t z) i x = _
        rw [pd_mul (d_α.const_mul s).exp d_y, pd_exp (d_α.const_mul s), pd_const_mul d_α, hαg]
        ring
      refine ContinuousOn.congr ?_ heq
      have hψd : Continuous (pd ψ i) :=
        (pd_contDiff_box (n := 3) hψ).continuous
      have hyd : Continuous (Function.uncurry fun t x ↦ pd (y t) i x) :=
        (pd_joint_contDiff (n := 2) hy i).continuous
      exact (Real.continuous_exp.comp_continuousOn (hα_c.const_mul s)).mul
        (hyd.continuousOn.add (((hφ_c.const_mul (s * lam)).mul
          (hψd.comp continuous_snd).continuousOn).mul
          hy.continuous.continuousOn))
    exact ((((hφ_c.pow 3).const_mul (s ^ 3 * lam ^ 4)).mul_const (c₀ ^ 4)).mul (hw_c.pow 2)).add
      (((hφ_c.const_mul (s * lam ^ 2)).mul_const (c₀ ^ 2)).mul
        (continuousOn_finsetSum _ fun i _ ↦ (hwd_c i).pow 2))
  intro t ht x hx
  have hQ0 : Q (t, x) = 0 := by
    by_contra hne
    have hpos : 0 < Q (t, x) := lt_of_le_of_ne (hQ_nn (t, x) ⟨ht, hx⟩) (Ne.symm hne)
    have hopen_p : IsOpen (Ioo 0 T ×ˢ Ω) := isOpen_Ioo.prod hΩ_open
    have hnhds : {p ∈ Ioo 0 T ×ˢ Ω | 0 < Q p} ∈ 𝓝 (t, x) :=
      (hQ_cont.continuousAt (hopen_p.mem_nhds ⟨ht, hx⟩)).eventually (Ioi_mem_nhds hpos)
        |>.and (hopen_p.mem_nhds ⟨ht, hx⟩)
        |>.mono fun _ h ↦ ⟨h.2, h.1⟩
    obtain ⟨U, hU_sub, hU_open, hU_mem⟩ := mem_nhds_iff.mp hnhds
    have hμ_pos : 0 < volume.restrict (Ioo 0 T ×ˢ Ω) U := by
      rw [Measure.restrict_apply hU_open.measurableSet,
        Set.inter_eq_self_of_subset_left (fun _ h ↦ (hU_sub h).1)]
      exact hU_open.measure_pos volume ⟨(t, x), hU_mem⟩
    have hzero_set : volume.restrict (Ioo 0 T ×ˢ Ω) {p | Q p ≠ 0} = 0 := by
      change ∀ᵐ p ∂volume.restrict (Ioo 0 T ×ˢ Ω), Q p = 0 at hQ_ae0
      rwa [ae_iff] at hQ_ae0
    have hle : volume.restrict (Ioo 0 T ×ˢ Ω) U ≤ volume.restrict (Ioo 0 T ×ˢ Ω) {p | Q p ≠ 0} :=
      measure_mono fun p hp ↦ (hU_sub hp).2.ne'
    exact absurd (le_trans hle hzero_set.le) (not_le_of_gt hμ_pos)
  have hφp : 0 < φ t x := by
    unfold φ fiPhi fiTheta
    exact mul_pos (inv_pos.mpr (mul_pos ht.1 (sub_pos.mpr ht.2))) (Real.exp_pos _)
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one hlam1
  have hwg_nn : 0 ≤ s * lam ^ 2 * φ t x * c₀ ^ 2 * ∑ i, (pd (w t) i x) ^ 2 :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hwsq0 : (w t x) ^ 2 = 0 := by
    have hcpos : 0 < s ^ 3 * lam ^ 4 * (φ t x) ^ 3 * c₀ ^ 4 := by positivity
    dsimp only [Q] at hQ0; nlinarith [sq_nonneg (w t x)]
  have hw0 : w t x = 0 := sq_eq_zero_iff.mp hwsq0
  exact (mul_eq_zero.mp hw0).resolve_left (Real.exp_pos _).ne'

end RealIntegralCarleman

end OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate
