/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.MeasureTheory.Integral.BorellBrascampLieb
public import Mathlib.Tactic.NormNum
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for Borell–Brascamp–Lieb Inequality & `κ`-Concave Measures

1. **`bbl_exponent_semigroup_r3`**: exact semigroup check `p = -1/4` in `d = 3`:
   `bblExp 3 (-1/4) = -1` and `bblExp 2 (bblExp 1 (-1/4)) = bblExp 3 (-1/4)`.
2. **`cauchy2d_marginal_inv_half_concave`**: the 2D bivariate Cauchy density
   `φ(x, y) = (1 + x² + y²)^(-3/2)` is **`(-1/3)`-concave** on `ℝ × ℝ` (`> -1/1`), so by
   `borell_marginal_concave`, its marginal `x ↦ ∫⁻ y : ℝ, (1 + x² + y²)^(-3/2)` is
   **`(-1/2)`-concave** on `ℝ` (and `cauchy2d_not_logConcave` proves `φ` is NOT log-concave —
   demonstrating that Borell–Brascamp–Lieb strictly generalizes Prékopa–Leindler!).
3. **`bbl_bm_cube3_eq`**: exact recovery & equality of Brunn–Minkowski on `[0, 1]^3` and
   `[0, 2]^3` in `Fin 3 → ℝ` via `brunn_minkowski_of_bbl_compact` (`p = +∞`, `bblExp 3 ⊤ = 1/3`).
-/

@[expose] public section

open MeasureTheory Set
open scoped ENNReal Pointwise

namespace OptimizationDynamics.Test.Foundations.BorellBrascampLieb

open OptimizationDynamics.Foundations.MeasureTheory.BorellBrascampLieb

/-- Exact exponent semigroup check: in `d = 3` at `p = -1/4`, `bblExp 3 (-1/4) = -1`,
and `bblExp 2 (bblExp 1 (-1/4)) = bblExp 3 (-1/4)`. -/
theorem bbl_exponent_semigroup_r3 :
    bblExp 3 ((-1 / 4 : ℝ) : EReal) = ((-1 : ℝ) : EReal) ∧
    bblExp 2 (bblExp 1 ((-1 / 4 : ℝ) : EReal)) = bblExp 3 ((-1 / 4 : ℝ) : EReal) := by
  constructor
  · unfold bblExp; simp; norm_num
  · exact bblExp_comp 2 (by norm_num)

/-- **2D Cauchy / Student-`t` (`ν = 1`) marginal `(-1/2)`-concavity**:
`φ(x, y) = (1 + x² + y²)^(-3/2)` is `(-1/3)`-concave on `ℝ × ℝ`, so its marginal
`x ↦ ∫⁻ y, φ(x, y)` is `(-1/2)`-concave on `ℝ`! -/
theorem cauchy2d_marginal_inv_half_concave {x₁ x₂ lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    let φ : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal ((1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(3 / 2 : ℝ)))
    pMean ((-1 / 2 : ℝ) : EReal) lam (∫⁻ y : ℝ, φ (x₁, y)) (∫⁻ y : ℝ, φ (x₂, y)) ≤
      ∫⁻ y : ℝ, φ ((1 - lam) * x₁ + lam * x₂, y) := by
  intro φ
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hφ_m : Measurable φ :=
    ENNReal.continuous_ofReal.measurable.comp
      (((measurable_const.add (measurable_fst.pow_const 2)).add
        (measurable_snd.pow_const 2)).pow_const (-(3 / 2 : ℝ)))
  have hconc : ∀ (a₁ a₂ b₁ b₂ t : ℝ), 0 < t → t < 1 →
      0 < φ (a₁, b₁) → 0 < φ (a₂, b₂) →
      pMean ((-1 / 3 : ℝ) : EReal) t (φ (a₁, b₁)) (φ (a₂, b₂)) ≤
        φ ((1 - t) • a₁ + t • a₂, (1 - t) • b₁ + t • b₂) := fun a₁ a₂ b₁ b₂ t ht0 ht1 _ _ ↦ by
    have h1t : 0 < 1 - t := sub_pos.mpr ht1
    set u₁ : ℝ := 1 + a₁ ^ 2 + b₁ ^ 2
    set u₂ : ℝ := 1 + a₂ ^ 2 + b₂ ^ 2
    have hu₁ : 0 < u₁ := by positivity
    have hu₂ : 0 < u₂ := by positivity
    have hne₁ : φ (a₁, b₁) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu₁ _)).ne'
    have hne₂ : φ (a₂, b₂) ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hu₂ _)).ne'
    dsimp [φ]
    rw [pMean_real_of_ne_zero (by norm_num) hne₁ hne₂,
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu₁ _),
        ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos hu₂ _),
        ← Real.rpow_mul hu₁.le, ← Real.rpow_mul hu₂.le,
        show -(3 / 2 : ℝ) * (-1 / 3) = 1 / 2 by norm_num,
        ← ENNReal.ofReal_mul h1t.le, ← ENNReal.ofReal_mul ht0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity),
        show (1 : ℝ) / (-1 / 3) = -3 by norm_num]
    refine ENNReal.ofReal_le_ofReal ?_
    set u₀ : ℝ := 1 + ((1 - t) * a₁ + t * a₂) ^ 2 + ((1 - t) * b₁ + t * b₂) ^ 2
    have hu₀ : 0 < u₀ := by positivity
    have hsq_le : u₀ ≤ ((1 - t) * u₁ ^ (1 / 2 : ℝ) + t * u₂ ^ (1 / 2 : ℝ)) ^ 2 := by
      -- Exact Cauchy–Schwarz + convexity of `s ↦ s^2`:
      -- `1+((1-t)a₁+ta₂)²+((1-t)b₁+tb₂)² ≤ ((1-t)√u₁ + t√u₂)²` via Cauchy–Schwarz!
      have hcs : 1 + a₁ * a₂ + b₁ * b₂ ≤ Real.sqrt u₁ * Real.sqrt u₂ := by
        rw [← Real.sqrt_mul hu₁.le]
        refine Real.le_sqrt_of_sq_le ?_
        have h : u₁ * u₂ - (1 + a₁ * a₂ + b₁ * b₂) ^ 2 =
            (a₁ - a₂) ^ 2 + (b₁ - b₂) ^ 2 + (a₁ * b₂ - a₂ * b₁) ^ 2 := by
          dsimp [u₁, u₂]; ring
        linarith [sq_nonneg (a₁ - a₂), sq_nonneg (b₁ - b₂), sq_nonneg (a₁ * b₂ - a₂ * b₁)]
      have hsqrt_eq : ∀ u : ℝ, 0 < u → u ^ (1 / 2 : ℝ) = Real.sqrt u := fun u _ ↦
        (Real.sqrt_eq_rpow u).symm
      rw [hsqrt_eq u₁ hu₁, hsqrt_eq u₂ hu₂]
      have hexp : ((1 - t) * Real.sqrt u₁ + t * Real.sqrt u₂) ^ 2 - u₀ =
          2 * t * (1 - t) * (Real.sqrt u₁ * Real.sqrt u₂ - (1 + a₁ * a₂ + b₁ * b₂)) := by
        rw [add_sq, mul_pow, mul_pow, Real.sq_sqrt hu₁.le, Real.sq_sqrt hu₂.le]
        dsimp [u₀, u₁, u₂]; ring
      nlinarith [mul_nonneg (mul_nonneg ht0.le h1t.le) (sub_nonneg.mpr hcs)]
    have hpow := Real.rpow_le_rpow_of_nonpos hu₀ hsq_le (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    rwa [← Real.rpow_natCast _ 2, ← Real.rpow_mul (by positivity),
         show ((2 : ℕ) : ℝ) * -(3 / 2 : ℝ) = -3 by norm_num] at hpow
  have hbe : bblExp (Module.finrank ℝ ℝ) ((-1 / 3 : ℝ) : EReal) = ((-1 / 2 : ℝ) : EReal) := by
    rw [Module.finrank_self]; unfold bblExp; simp; norm_num
  have h := borell_marginal_concave (E := ℝ) (F := ℝ) volume
    (p := ((-1 / 3 : ℝ) : EReal))
    (by simp only [Module.finrank_self, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one,
          EReal.coe_le_coe_iff]; norm_num)
    hφ_m hconc (x₁ := x₁) (x₂ := x₂) hlam0 hlam1
  rw [hbe] at h
  simpa [smul_eq_mul] using h

/-- **Strict generalization of Prékopa–Leindler**: the 2D Cauchy density
`φ(x, y) = (1 + x² + y²)^(-3/2)` is NOT log-concave (at `(0, 0)` and `(4, 0)` with `λ = 1/2`:
`φ(0, 0) = 1`, `φ(4, 0) = 17^(-3/2)`, `φ(2, 0) = 5^(-3/2)`, and `17 < 5² = 25` gives
`φ(2, 0) < φ(0, 0)^(1/2) * φ(4, 0)^(1/2)`). -/
theorem cauchy2d_not_logConcave :
    let φ : ℝ × ℝ → ℝ≥0∞ :=
      fun p ↦ ENNReal.ofReal ((1 + p.1 ^ 2 + p.2 ^ 2) ^ (-(3 / 2 : ℝ)))
    φ ((1 / 2 : ℝ) • (0, 0) + (1 / 2 : ℝ) • (4, 0)) <
    φ (0, 0) ^ (1 / 2 : ℝ) * φ (4, 0) ^ (1 / 2 : ℝ) := by
  intro φ
  dsimp [φ]
  rw [ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ENNReal.ofReal_rpow_of_pos (Real.rpow_pos_of_pos (by norm_num) _),
      ← ENNReal.ofReal_mul (by positivity)]
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr ?_
  have h1 : (1 + ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 4) ^ 2 +
      ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0) ^ 2) = 5 := by norm_num
  have h2 : (1 + (0 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 1 := by norm_num
  have h3 : (1 + (4 : ℝ) ^ 2 + (0 : ℝ) ^ 2) = 17 := by norm_num
  change (1 + ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 4) ^ 2 +
      ((1 / 2 : ℝ) * 0 + (1 / 2 : ℝ) * 0) ^ 2) ^ (-(3 / 2 : ℝ)) < _
  rw [h1, h2, h3, Real.one_rpow, Real.one_rpow, one_mul,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 17),
      show -(3 / 2 : ℝ) * (1 / 2 : ℝ) = -(3 / 4 : ℝ) by norm_num,
      show (5 : ℝ) ^ (-(3 / 2 : ℝ)) = ((5 : ℝ) ^ (2 : ℝ)) ^ (-(3 / 4 : ℝ)) by
        rw [← Real.rpow_mul (by norm_num)]; norm_num]
  exact Real.rpow_lt_rpow_of_neg (by norm_num : (0 : ℝ) < 17)
    (by norm_num : (17 : ℝ) < (5 : ℝ) ^ (2 : ℝ)) (by norm_num : -(3 / 4 : ℝ) < 0)

/-- **Exact Brunn–Minkowski recovery & saturation** on `[0, 1]^3` and `[0, 2]^3` in `Fin 3 → ℝ`
via `brunn_minkowski_of_bbl_compact` (`p = +∞`, `bblExp 3 ⊤ = 1/3`, `λ = 1/2`:
`((1/2) * 1 + (1/2) * 2)^3 = (3/2)^3 = vol((1/2)[0,1]^3 + (1/2)[0,2]^3)`!). -/
theorem bbl_bm_cube3_eq :
    let K : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Icc 0 1
    let L : Set (Fin 3 → ℝ) := Set.univ.pi fun _ ↦ Icc 0 2
    (ENNReal.ofReal (1 / 2 : ℝ) * volume K ^ (1 / (Module.finrank ℝ (Fin 3 → ℝ) : ℝ)) +
     ENNReal.ofReal (1 / 2 : ℝ) * volume L ^ (1 / (Module.finrank ℝ (Fin 3 → ℝ) : ℝ))) ^
      (Module.finrank ℝ (Fin 3 → ℝ) : ℝ) ≤ volume ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) ∧
    volume ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L) = ENNReal.ofReal ((3 / 2 : ℝ) ^ 3) := by
  intro K L
  have hK_c : IsCompact K := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hL_c : IsCompact L := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hvol : ∀ c : ℝ, 0 ≤ c →
      volume (Set.univ.pi fun _ : Fin 3 ↦ Icc (0 : ℝ) c) = ENNReal.ofReal (c ^ 3) := fun c hc ↦ by
    change (Measure.pi fun _ : Fin 3 ↦ (volume : Measure ℝ)) (Set.univ.pi fun _ ↦ Icc 0 c) = _
    rw [Measure.pi_pi]; simp [Real.volume_Icc, ENNReal.ofReal_pow hc]
  have hK0 : volume K ≠ 0 := by rw [hvol 1 zero_le_one]; norm_num
  have hL0 : volume L ≠ 0 := by rw [hvol 2 (by norm_num)]; norm_num
  have hsum_eq : (1 / 2 : ℝ) • K + (1 / 2 : ℝ) • L = Set.univ.pi fun _ ↦ Icc (0 : ℝ) (3 / 2) := by
    ext x; constructor
    · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩ i _
      exact ⟨by change 0 ≤ (1 / 2 : ℝ) * a i + (1 / 2 : ℝ) * b i
                linarith [(ha i trivial).1, (hb i trivial).1],
             by change (1 / 2 : ℝ) * a i + (1 / 2 : ℝ) * b i ≤ 3 / 2
                linarith [(ha i trivial).2, (hb i trivial).2]⟩
    · intro hx
      refine ⟨(1 / 2 : ℝ) • ((2 / 3 : ℝ) • x), ⟨(2 / 3 : ℝ) • x, fun i _ ↦ ?_, rfl⟩,
              (1 / 2 : ℝ) • ((4 / 3 : ℝ) • x), ⟨(4 / 3 : ℝ) • x, fun i _ ↦ ?_, rfl⟩, ?_⟩
      · exact ⟨by change 0 ≤ (2 / 3 : ℝ) * x i; linarith [(hx i trivial).1],
               by change (2 / 3 : ℝ) * x i ≤ 1; linarith [(hx i trivial).2]⟩
      · exact ⟨by change 0 ≤ (4 / 3 : ℝ) * x i; linarith [(hx i trivial).1],
               by change (4 / 3 : ℝ) * x i ≤ 2; linarith [(hx i trivial).2]⟩
      · ext i; simp; ring
  have h := brunn_minkowski_of_bbl_compact volume (by simp : 0 < Module.finrank ℝ (Fin 3 → ℝ))
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hK_c hL_c hK0 hL0
  have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  rw [hhalf] at h
  exact ⟨h, hsum_eq ▸ hvol (3 / 2) (by norm_num)⟩

end OptimizationDynamics.Test.Foundations.BorellBrascampLieb
