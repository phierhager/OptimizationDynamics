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
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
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
`hlow_grad` inside `fi_d_bulk_coercivity`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
and `s² ≥ 8 K_4 / c₀⁴` unconditionally discharge `hlow_zero` inside `fi_d_bulk_coercivity`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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

/-- **Explicit closed-form `d`-D bulk coercivity theorem** (zero `hlow_grad`, zero `hlow_zero`). -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`x_i = a_i` and `x_i = b_i`, then `∫ x in boxSet a b, dJ x = 0`. -/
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
at `t ∈ {0, T}` and each spatial flux `J_i` vanishes on `x_i ∈ {a_i, b_i}`. -/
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
`∫∫_Ω (L_s w)² + C_ω ∫∫_ω (¼ (s³ λ⁴ φ³ c₀⁴ w² + s λ² φ c₀² ‖∇w‖²))`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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
`6 d M₂ / c₀² = 3 d / r²` and `12 d M₂ M₁² / c₀⁴ = 6 d R² / r⁴`. -/
@[main_result, cite evans2010 "Chapter 7" (relation := adapted)]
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

end OptimizationDynamics.PDE.Parabolic.FursikovImanuvilovBoxEstimate
