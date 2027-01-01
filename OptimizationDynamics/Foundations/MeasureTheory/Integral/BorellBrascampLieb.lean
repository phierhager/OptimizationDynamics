/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Monotone
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Data.EReal.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Stieltjes
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
import OptimizationDynamics.Foundations.MeasureTheory.Integral.PrekopaLeindlerAndBrunnMinkowski
import OptimizationDynamics.Meta.Provenance

/-!
# Borell–Brascamp–Lieb Inequality (1975/1976) & `κ`-Concave Measures

The grand one-parameter master theorem unifying Brunn–Minkowski (`p = +∞`), Prékopa–Leindler
(`p = 0`), and heavy-tailed `p`-concave / Cauchy / Student-`t` inequalities (`p ∈ [-1 / d, 0)`)
on ANY finite-dimensional real normed space `E` and ANY additive Haar measure `μ`
(Gardner 2002, *Bull. AMS* 39 §10):

1. **Generalized `p`-Power Mean `pMean` & BBL Exponent `bblExp`**:
   - `pMean_mono`: exact monotonicity `p ≤ q → pMean p lam a b ≤ pMean q lam a b`.
   - `pMean_mul_left`: positive homogeneity `pMean p lam (c * a) (c * b) = c * pMean p lam a b`.
   - `pMean_holder_gardner`: pointwise Gardner–Hölder inequality for ALL `p ∈ [-1, +∞]`.
   - `bblExp_comp`: exact semigroup law `bblExp d (bblExp 1 p) = bblExp (d + 1) p`.

2. **Unconditional 1D Borell–Brascamp–Lieb (`borell_brascamp_lieb_1d`)**:
   - Proved for ALL measurable `f, g, h : ℝ → ℝ≥0∞` (zero `C¹`, continuity, strict positivity,
     compact-support, or finite-integral assumptions!) via generalized quantile inverses
     `u(t) = sInf {x | t ≤ F x}`, exact pushforward `map u (vol|_{Ioo 0 1}) = withDensity f₁`,
     `MonotoneOn.ae_differentiableWithinAt`, `LocallyIntegrable.ae_hasDerivAt_integral`,
     `lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn`, and monotone exhaustion!

3. **Unconditional `d`-D Borell–Brascamp–Lieb (`borell_brascamp_lieb_pi`, `borell_brascamp_lieb`)**:
   - Induction on `d : ℕ` via `volume_preserving_piFinSuccAbove` + `bblExp 1 (bblExp d p)`.
   - Transported to ANY finite-dimensional real normed space `E` and ANY `[μ.IsAddHaarMeasure]`.

4. **Exact Recoveries & Borell Marginal `κ`-Concavity**:
   - `prekopa_leindler_of_bbl` (`p = 0`), `brunn_minkowski_of_bbl_compact` (`p = +∞`), and
     `borell_marginal_concave` (marginals of `p`-concave densities on `E × F`).

## References
* Existing keys in `docs/references.bib`: `evans2010`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace OptimizationDynamics.Foundations.MeasureTheory.BorellBrascampLieb

/-! ### Part 1: Generalized `p`-Power Mean, Helpers & Gardner–Hölder -/

private lemma ennreal_rpow_le_rpow_of_nonpos {a b : ℝ≥0∞} {r : ℝ} (hr : r ≤ 0) (hab : a ≤ b) :
    b ^ r ≤ a ^ r := by
  have h := ENNReal.rpow_le_rpow hab (neg_nonneg.mpr hr)
  have hi := ENNReal.inv_le_inv.mpr h
  rwa [← ENNReal.rpow_neg, neg_neg, ← ENNReal.rpow_neg, neg_neg] at hi

private lemma ennreal_mul_rpow_of_pos_ne_top {a : ℝ≥0∞} (ha0 : a ≠ 0) (hat : a ≠ ⊤)
    (b : ℝ≥0∞) (r : ℝ) : (a * b) ^ r = a ^ r * b ^ r := by
  rcases le_or_gt 0 r with hr | hr
  · exact ENNReal.mul_rpow_of_nonneg a b hr
  · by_cases hb0 : b = 0
    · subst hb0
      rw [mul_zero, ENNReal.zero_rpow_of_neg hr,
          ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) hat).ne']
    · by_cases hbt : b = ⊤
      · subst hbt
        rw [ENNReal.mul_top ha0, ENNReal.top_rpow_of_neg hr, mul_zero]
      · rw [← ENNReal.ofReal_toReal hat, ← ENNReal.ofReal_toReal hbt,
            ← ENNReal.ofReal_mul ENNReal.toReal_nonneg,
            ENNReal.ofReal_rpow_of_pos (mul_pos (ENNReal.toReal_pos ha0 hat)
              (ENNReal.toReal_pos hb0 hbt)),
            ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos ha0 hat),
            ENNReal.ofReal_rpow_of_pos (ENNReal.toReal_pos hb0 hbt),
            Real.mul_rpow ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_mul (Real.rpow_nonneg ENNReal.toReal_nonneg _)]

/-- Weighted generalized `p`-power mean on `ℝ≥0∞` (`p ∈ [-∞, +∞]`, `lam ∈ (0, 1)`), with the
Borell–Brascamp–Lieb zero convention `pMean p lam a b = 0` when `a = 0 ∨ b = 0`. -/
noncomputable def pMean (p : EReal) (lam : ℝ) (a b : ℝ≥0∞) : ℝ≥0∞ :=
  if a = 0 ∨ b = 0 then 0
  else p.rec (min a b)
    (fun r ↦ if r = 0 then a ^ (1 - lam) * b ^ lam
      else (ENNReal.ofReal (1 - lam) * a ^ r + ENNReal.ofReal lam * b ^ r) ^ (1 / r))
    (max a b)

/-- Exact Borell–Brascamp–Lieb exponent map `p ↦ p / (1 + d · p)` in `EReal`
(`⊥` for `p ≤ -1 / d`, `(1 / d : ℝ)` for `p = ⊤`, and `p` unchanged for `d = 0`). -/
noncomputable def bblExp (d : ℕ) (p : EReal) : EReal :=
  if d = 0 then p
  else p.rec ⊥
    (fun r ↦ if 1 + (d : ℝ) * r ≤ 0 then ⊥ else ((r / (1 + (d : ℝ) * r) : ℝ) : EReal))
    ((1 / (d : ℝ) : ℝ) : EReal)

@[simp] lemma pMean_zero_left (p : EReal) (lam : ℝ) (b : ℝ≥0∞) : pMean p lam 0 b = 0 := by
  simp [pMean]

@[simp] lemma pMean_zero_right (p : EReal) (lam : ℝ) (a : ℝ≥0∞) : pMean p lam a 0 = 0 := by
  simp [pMean]

@[simp] lemma pMean_bot (lam : ℝ) (a b : ℝ≥0∞) : pMean ⊥ lam a b = min a b := by
  unfold pMean
  by_cases h : a = 0 ∨ b = 0
  · rcases h with rfl | rfl <;> simp
  · simp [h]

lemma pMean_top_of_ne_zero {lam : ℝ} {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    pMean ⊤ lam a b = max a b := by
  simp [pMean, ha, hb]

lemma pMean_zero_exp {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) (a b : ℝ≥0∞) :
    pMean ((0 : ℝ) : EReal) lam a b = a ^ (1 - lam) * b ^ lam := by
  unfold pMean
  by_cases h : a = 0 ∨ b = 0
  · rcases h with rfl | rfl
    · simp [ENNReal.zero_rpow_of_pos (sub_pos.mpr hlam1)]
    · simp [ENNReal.zero_rpow_of_pos hlam0]
  rw [ite_eq_right h]
  change (if (0 : ℝ) = 0 then _ else _) = _
  rw [ite_eq_left rfl]

lemma pMean_real_of_ne_zero {r lam : ℝ} (hr : r ≠ 0) {a b : ℝ≥0∞} (ha : a ≠ 0) (hb : b ≠ 0) :
    pMean (r : EReal) lam a b =
      (ENNReal.ofReal (1 - lam) * a ^ r + ENNReal.ofReal lam * b ^ r) ^ (1 / r) := by
  unfold pMean
  rw [ite_eq_right (by push Not; exact ⟨ha, hb⟩)]
  change (if r = 0 then _ else _) = _
  rw [ite_eq_right hr]

@[simp] lemma bblExp_zero_dim (p : EReal) : bblExp 0 p = p := by simp [bblExp]

lemma bblExp_bot {d : ℕ} (hd : d ≠ 0) : bblExp d ⊥ = ⊥ := by simp [bblExp, hd]

lemma bblExp_top {d : ℕ} (hd : d ≠ 0) : bblExp d ⊤ = ((1 / (d : ℝ) : ℝ) : EReal) := by
  simp [bblExp, hd]

lemma bblExp_coe {d : ℕ} (hd : d ≠ 0) (r : ℝ) :
    bblExp d (r : EReal) =
      if 1 + (d : ℝ) * r ≤ 0 then ⊥ else ((r / (1 + (d : ℝ) * r) : ℝ) : EReal) := by
  simp [bblExp, hd]

lemma bblExp_zero_exp (d : ℕ) : bblExp d ((0 : ℝ) : EReal) = ((0 : ℝ) : EReal) := by
  by_cases hd : d = 0
  · simp [hd]
  · rw [bblExp_coe hd]; norm_num

/-- **Positive homogeneity** of `pMean` for all `p : EReal`, `lam ∈ (0, 1)`, and `c ≠ ⊤`. -/
@[main_result, folklore]
theorem pMean_mul_left (p : EReal) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {c : ℝ≥0∞} (hc : c ≠ ⊤) (a b : ℝ≥0∞) :
    pMean p lam (c * a) (c * b) = c * pMean p lam a b := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases hc0 : c = 0
  · subst hc0; simp
  by_cases hab : a = 0 ∨ b = 0
  · rcases hab with rfl | rfl <;> simp
  push Not at hab
  rcases hab with ⟨ha0, hb0⟩
  have hca : c * a ≠ 0 := mul_ne_zero hc0 ha0
  have hcb : c * b ≠ 0 := mul_ne_zero hc0 hb0
  induction p with
  | bot =>
    simp only [pMean_bot]
    rcases le_total a b with h | h
    · rw [min_eq_left h, min_eq_left (mul_le_mul_right h c)]
    · rw [min_eq_right h, min_eq_right (mul_le_mul_right h c)]
  | top =>
    rw [pMean_top_of_ne_zero hca hcb, pMean_top_of_ne_zero ha0 hb0]
    rcases le_total a b with h | h
    · rw [max_eq_right h, max_eq_right (mul_le_mul_right h c)]
    · rw [max_eq_left h, max_eq_left (mul_le_mul_right h c)]
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [pMean_zero_exp hlam0 hlam1, pMean_zero_exp hlam0 hlam1,
          ENNReal.mul_rpow_of_nonneg _ _ h1lam.le, ENNReal.mul_rpow_of_nonneg _ _ hlam0.le]
      calc (c ^ (1 - lam) * a ^ (1 - lam)) * (c ^ lam * b ^ lam)
          = (c ^ (1 - lam) * c ^ lam) * (a ^ (1 - lam) * b ^ lam) := by ring
        _ = c * (a ^ (1 - lam) * b ^ lam) := by
            rw [← ENNReal.rpow_add_of_nonneg _ _ h1lam.le hlam0.le,
                sub_add_cancel, ENNReal.rpow_one]
    · rw [pMean_real_of_ne_zero hr hca hcb, pMean_real_of_ne_zero hr ha0 hb0,
          ennreal_mul_rpow_of_pos_ne_top hc0 hc a r, ennreal_mul_rpow_of_pos_ne_top hc0 hc b r]
      have hfac : ENNReal.ofReal (1 - lam) * (c ^ r * a ^ r) +
          ENNReal.ofReal lam * (c ^ r * b ^ r) =
          c ^ r * (ENNReal.ofReal (1 - lam) * a ^ r + ENNReal.ofReal lam * b ^ r) := by ring
      have hcr0 : c ^ r ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hc).ne'
      have hcrt : c ^ r ≠ ⊤ := by
        rcases le_or_gt 0 r with hrp | hrn
        · exact (ENNReal.rpow_lt_top_of_nonneg hrp hc).ne
        · rw [show r = -(-r) by ring, ENNReal.rpow_neg]
          exact ENNReal.inv_ne_top.mpr
            (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hc0) hc).ne'
      rw [hfac, ennreal_mul_rpow_of_pos_ne_top hcr0 hcrt,
          ← ENNReal.rpow_mul, mul_one_div_cancel hr, ENNReal.rpow_one]

/-- **Monotonicity** of `pMean` in both arguments `a, b`. -/
lemma pMean_mono_args (p : EReal) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {a₁ a₂ b₁ b₂ : ℝ≥0∞} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pMean p lam a₁ b₁ ≤ pMean p lam a₂ b₂ := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases h1 : a₁ = 0 ∨ b₁ = 0
  · rcases h1 with rfl | rfl <;> simp
  push Not at h1
  have ha₂ : a₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr h1.1) ha).ne'
  have hb₂ : b₂ ≠ 0 := (lt_of_lt_of_le (pos_iff_ne_zero.mpr h1.2) hb).ne'
  induction p with
  | bot => simp only [pMean_bot]; exact min_le_min ha hb
  | top =>
    rw [pMean_top_of_ne_zero h1.1 h1.2, pMean_top_of_ne_zero ha₂ hb₂]
    exact max_le_max ha hb
  | coe r =>
    by_cases hr : r = 0
    · subst hr
      rw [pMean_zero_exp hlam0 hlam1, pMean_zero_exp hlam0 hlam1]
      exact mul_le_mul' (ENNReal.rpow_le_rpow ha h1lam.le) (ENNReal.rpow_le_rpow hb hlam0.le)
    · rw [pMean_real_of_ne_zero hr h1.1 h1.2, pMean_real_of_ne_zero hr ha₂ hb₂]
      rcases lt_or_gt_of_ne hr with hrn | hrp
      · exact ennreal_rpow_le_rpow_of_nonpos (one_div_neg.mpr hrn).le
          (add_le_add (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hrn.le ha) _)
            (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hrn.le hb) _))
      · exact ENNReal.rpow_le_rpow
          (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow ha hrp.le) _)
            (mul_le_mul_right (ENNReal.rpow_le_rpow hb hrp.le) _))
          (div_nonneg zero_le_one hrp.le)

/-- **Exact Power-Mean Monotonicity** in the exponent `p ≤ q` (`EReal`) for all `lam ∈ (0, 1)`
and all `a, b : ℝ≥0∞` (generalized means inequality). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Generalized power-mean monotonicity)"]
theorem pMean_mono {p q : EReal} (hpq : p ≤ q) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    (a b : ℝ≥0∞) :
    pMean p lam a b ≤ pMean q lam a b := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  by_cases hab : a = 0 ∨ b = 0
  · rcases hab with rfl | rfl <;> simp
  push Not at hab
  rcases hab with ⟨ha0, hb0⟩
  have hreal_fin : ∀ {r s : ℝ} (_ : r ≤ s) {x y : ℝ} (_ : 0 < x) (_ : 0 < y),
      pMean (r : EReal) lam (ENNReal.ofReal x) (ENNReal.ofReal y) ≤
      pMean (s : EReal) lam (ENNReal.ofReal x) (ENNReal.ofReal y) := fun {r s} hrs {x y} hx hy ↦ by
    have hxo : ENNReal.ofReal x ≠ 0 := (ENNReal.ofReal_pos.mpr hx).ne'
    have hyo : ENNReal.ofReal y ≠ 0 := (ENNReal.ofReal_pos.mpr hy).ne'
    have h0_le : ∀ {t : ℝ} (_ : 0 < t) {u v : ℝ} (_ : 0 < u) (_ : 0 < v),
        u ^ (1 - lam) * v ^ lam ≤ ((1 - lam) * u ^ t + lam * v ^ t) ^ (1 / t) :=
      fun {t} ht {u v} hu hv ↦ by
        have h := Real.geom_mean_le_arith_mean2_weighted h1lam.le hlam0.le
          (Real.rpow_pos_of_pos hu t).le (Real.rpow_pos_of_pos hv t).le (sub_add_cancel 1 lam)
        have hp := Real.rpow_le_rpow (by positivity) h (div_nonneg zero_le_one ht.le)
        rw [← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le,
            Real.mul_rpow (Real.rpow_pos_of_pos hu _).le (Real.rpow_pos_of_pos hv _).le,
            ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le,
            show t * (1 - lam) * (1 / t) = 1 - lam by field_simp [ht.ne'],
            show t * lam * (1 / t) = lam by field_simp [ht.ne']] at hp
        exact hp
    have hle_0 : ∀ {t : ℝ} (_ : t < 0),
        ((1 - lam) * x ^ t + lam * y ^ t) ^ (1 / t) ≤ x ^ (1 - lam) * y ^ lam := fun {t} ht ↦ by
      have hnt : 0 < -t := neg_pos.mpr ht
      have h := h0_le hnt (inv_pos.mpr hx) (inv_pos.mpr hy)
      have hx_eq : x ^ t = (x⁻¹ ^ (-t)) := by
        rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
      have hy_eq : y ^ t = (y⁻¹ ^ (-t)) := by
        rw [Real.inv_rpow hy.le, ← Real.rpow_neg hy.le, neg_neg]
      rw [hx_eq, hy_eq, show (1 / t) = -(1 / (-t)) by field_simp [ht.ne],
          Real.rpow_neg (by positivity)]
      have hinv := inv_anti₀ (by positivity) h
      calc (((1 - lam) * x⁻¹ ^ (-t) + lam * y⁻¹ ^ (-t)) ^ (1 / -t))⁻¹
          ≤ (x⁻¹ ^ (1 - lam) * y⁻¹ ^ lam)⁻¹ := hinv
        _ = x ^ (1 - lam) * y ^ lam := by
          rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le, ← mul_inv, inv_inv]
    have hof : ∀ {t : ℝ}, t ≠ 0 →
        pMean (t : EReal) lam (ENNReal.ofReal x) (ENNReal.ofReal y) =
          ENNReal.ofReal (((1 - lam) * x ^ t + lam * y ^ t) ^ (1 / t)) := fun {t} ht ↦ by
      rw [pMean_real_of_ne_zero ht hxo hyo,
          ENNReal.ofReal_rpow_of_pos hx, ENNReal.ofReal_rpow_of_pos hy,
          ← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity)]
    have h0_eq : pMean ((0 : ℝ) : EReal) lam (ENNReal.ofReal x) (ENNReal.ofReal y) =
        ENNReal.ofReal (x ^ (1 - lam) * y ^ lam) := by
      rw [pMean_zero_exp hlam0 hlam1, ENNReal.ofReal_rpow_of_pos hx,
          ENNReal.ofReal_rpow_of_pos hy, ← ENNReal.ofReal_mul (by positivity)]
    have hpos_le : ∀ {r' s' : ℝ} (_ : 0 < r') (_ : r' ≤ s') {u v : ℝ} (_ : 0 < u) (_ : 0 < v),
        ((1 - lam) * u ^ r' + lam * v ^ r') ^ (1 / r') ≤
        ((1 - lam) * u ^ s' + lam * v ^ s') ^ (1 / s') := fun {r' s'} hr' hrs' {u v} hu hv ↦ by
      have hs' : 0 < s' := lt_of_lt_of_le hr' hrs'
      rcases eq_or_lt_of_le hrs' with rfl | hlt
      · exact le_rfl
      have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun w : ℝ ↦ w ^ (s' / r')) :=
        convexOn_rpow (by rw [one_le_div hr']; exact hlt.le)
      have hj := hconv.2 (Real.rpow_pos_of_pos hu r').le (Real.rpow_pos_of_pos hv r').le
        h1lam.le hlam0.le (sub_add_cancel 1 lam)
      simp only [smul_eq_mul, ← Real.rpow_mul hu.le, ← Real.rpow_mul hv.le,
        mul_div_cancel₀ s' hr'.ne'] at hj
      have hp := Real.rpow_le_rpow (by positivity) hj (div_nonneg zero_le_one hs'.le)
      rwa [← Real.rpow_mul (by positivity),
           show s' / r' * (1 / s') = 1 / r' by field_simp [hr'.ne', hs'.ne']] at hp
    by_cases hr0 : r = 0
    · subst hr0
      by_cases hs0 : s = 0
      · subst hs0; exact le_rfl
      rw [h0_eq, hof hs0]
      exact ENNReal.ofReal_le_ofReal (h0_le (lt_of_le_of_ne hrs (Ne.symm hs0)) hx hy)
    by_cases hs0 : s = 0
    · subst hs0
      rw [hof hr0, h0_eq]
      exact ENNReal.ofReal_le_ofReal (hle_0 (lt_of_le_of_ne hrs hr0))
    rw [hof hr0, hof hs0]; refine ENNReal.ofReal_le_ofReal ?_
    rcases lt_or_gt_of_ne hr0 with hrn | hrp
    · rcases lt_or_gt_of_ne hs0 with hsn | hsp
      · have h := hpos_le (neg_pos.mpr hsn) (neg_le_neg hrs) (inv_pos.mpr hx) (inv_pos.mpr hy)
        have hl : ((1 - lam) * x ^ r + lam * y ^ r) ^ (1 / r) =
            (((1 - lam) * x⁻¹ ^ (-r) + lam * y⁻¹ ^ (-r)) ^ (1 / (-r)))⁻¹ := by
          rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le,
              ← Real.rpow_neg hx.le, ← Real.rpow_neg hy.le, neg_neg,
              ← Real.rpow_neg (by positivity)]; congr 1; field_simp [hrn.ne]
        have hr_eq : ((1 - lam) * x ^ s + lam * y ^ s) ^ (1 / s) =
            (((1 - lam) * x⁻¹ ^ (-s) + lam * y⁻¹ ^ (-s)) ^ (1 / (-s)))⁻¹ := by
          rw [Real.inv_rpow hx.le, Real.inv_rpow hy.le,
              ← Real.rpow_neg hx.le, ← Real.rpow_neg hy.le, neg_neg,
              ← Real.rpow_neg (by positivity)]; congr 1; field_simp [hsn.ne]
        rw [hl, hr_eq]; exact inv_anti₀ (by positivity) h
      · exact (hle_0 hrn).trans (h0_le hsp hx hy)
    · exact hpos_le hrp hrs hx hy
  have hbot_le : ∀ (q' : EReal), min a b ≤ pMean q' lam a b := fun q' ↦ by
    induction q' with
    | bot => simp
    | top => rw [pMean_top_of_ne_zero ha0 hb0]; exact min_le_max
    | coe s =>
      by_cases hs : s = 0
      · subst hs; rw [pMean_zero_exp hlam0 hlam1]
        calc min a b = (min a b) ^ (1 - lam) * (min a b) ^ lam := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ h1lam.le hlam0.le,
                  sub_add_cancel, ENNReal.rpow_one]
          _ ≤ a ^ (1 - lam) * b ^ lam :=
              mul_le_mul' (ENNReal.rpow_le_rpow (min_le_left _ _) h1lam.le)
                (ENNReal.rpow_le_rpow (min_le_right _ _) hlam0.le)
      · rw [pMean_real_of_ne_zero hs ha0 hb0]
        set m := min a b
        have hm_eq : m = (ENNReal.ofReal (1 - lam) * m ^ s + ENNReal.ofReal lam * m ^ s) ^
            (1 / s) := by
          rw [← add_mul, ← ENNReal.ofReal_add h1lam.le hlam0.le, sub_add_cancel,
              ENNReal.ofReal_one, one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hs,
              ENNReal.rpow_one]
        conv_lhs => rw [hm_eq]
        rcases lt_or_gt_of_ne hs with hsn | hsp
        · exact ennreal_rpow_le_rpow_of_nonpos (one_div_neg.mpr hsn).le
            (add_le_add (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hsn.le
              (min_le_left _ _)) _) (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hsn.le
              (min_le_right _ _)) _))
        · exact ENNReal.rpow_le_rpow
            (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow (min_le_left _ _) hsp.le) _)
              (mul_le_mul_right (ENNReal.rpow_le_rpow (min_le_right _ _) hsp.le) _))
            (div_nonneg zero_le_one hsp.le)
  have hle_top : ∀ (p' : EReal), pMean p' lam a b ≤ max a b := fun p' ↦ by
    induction p' with
    | bot => simp
    | top => rw [pMean_top_of_ne_zero ha0 hb0]
    | coe r =>
      by_cases hr : r = 0
      · subst hr; rw [pMean_zero_exp hlam0 hlam1]
        calc a ^ (1 - lam) * b ^ lam
            ≤ (max a b) ^ (1 - lam) * (max a b) ^ lam :=
              mul_le_mul' (ENNReal.rpow_le_rpow (le_max_left _ _) h1lam.le)
                (ENNReal.rpow_le_rpow (le_max_right _ _) hlam0.le)
          _ = max a b := by
              rw [← ENNReal.rpow_add_of_nonneg _ _ h1lam.le hlam0.le,
                  sub_add_cancel, ENNReal.rpow_one]
      · rw [pMean_real_of_ne_zero hr ha0 hb0]
        set M := max a b
        have hM_eq : M = (ENNReal.ofReal (1 - lam) * M ^ r + ENNReal.ofReal lam * M ^ r) ^
            (1 / r) := by
          rw [← add_mul, ← ENNReal.ofReal_add h1lam.le hlam0.le, sub_add_cancel,
              ENNReal.ofReal_one, one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hr,
              ENNReal.rpow_one]
        conv_rhs => rw [hM_eq]
        rcases lt_or_gt_of_ne hr with hrn | hrp
        · exact ennreal_rpow_le_rpow_of_nonpos (one_div_neg.mpr hrn).le
            (add_le_add (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hrn.le
              (le_max_left _ _)) _) (mul_le_mul_right (ennreal_rpow_le_rpow_of_nonpos hrn.le
              (le_max_right _ _)) _))
        · exact ENNReal.rpow_le_rpow
            (add_le_add (mul_le_mul_right (ENNReal.rpow_le_rpow (le_max_left _ _) hrp.le) _)
              (mul_le_mul_right (ENNReal.rpow_le_rpow (le_max_right _ _) hrp.le) _))
            (div_nonneg zero_le_one hrp.le)
  induction p with
  | bot => simpa only [pMean_bot] using hbot_le q
  | top =>
    have hq : q = ⊤ := top_le_iff.mp hpq; subst hq; exact le_rfl
  | coe r =>
    induction q with
    | bot => exact absurd hpq (not_le_of_gt (EReal.bot_lt_coe r))
    | top => rw [pMean_top_of_ne_zero ha0 hb0]; exact hle_top (r : EReal)
    | coe s =>
      have hrs : r ≤ s := EReal.coe_le_coe_iff.mp hpq
      by_cases ha_t : a = ⊤
      · by_cases hb_t : b = ⊤
        · subst ha_t hb_t
          have htop : ∀ t : ℝ, pMean (t : EReal) lam ⊤ ⊤ = ⊤ := fun t ↦ by
            by_cases ht : t = 0
            · subst ht; rw [pMean_zero_exp hlam0 hlam1, ENNReal.top_rpow_of_pos h1lam,
                ENNReal.top_rpow_of_pos hlam0, ENNReal.top_mul_top]
            · rw [pMean_real_of_ne_zero ht ENNReal.top_ne_zero ENNReal.top_ne_zero]
              rcases lt_or_gt_of_ne ht with htn | htp
              · rw [ENNReal.top_rpow_of_neg htn, mul_zero, mul_zero, add_zero,
                    ENNReal.zero_rpow_of_neg (one_div_neg.mpr htn)]
              · rw [ENNReal.top_rpow_of_pos htp,
                    ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1lam).ne',
                    top_add, ENNReal.top_rpow_of_pos (div_pos one_pos htp)]
          rw [htop r, htop s]
        · subst ha_t
          have hbt : ∀ t : ℝ, pMean (t : EReal) lam ⊤ b =
              if t < 0 then ENNReal.ofReal lam ^ (1 / t) * b else ⊤ := fun t ↦ by
            by_cases ht : t = 0
            · subst ht
              rw [ite_eq_right (lt_irrefl 0), pMean_zero_exp hlam0 hlam1,
                  ENNReal.top_rpow_of_pos h1lam,
                  ENNReal.top_mul (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hb0) hb_t).ne']
            · rw [pMean_real_of_ne_zero ht ENNReal.top_ne_zero hb0]
              rcases lt_or_gt_of_ne ht with htn | htp
              · rw [ite_eq_left htn, ENNReal.top_rpow_of_neg htn, mul_zero, zero_add,
                    ennreal_mul_rpow_of_pos_ne_top (ENNReal.ofReal_pos.mpr hlam0).ne'
                      ENNReal.ofReal_ne_top,
                    ← ENNReal.rpow_mul, mul_one_div_cancel ht, ENNReal.rpow_one]
              · rw [ite_eq_right (not_lt.mpr htp.le), ENNReal.top_rpow_of_pos htp,
                    ENNReal.mul_top (ENNReal.ofReal_pos.mpr h1lam).ne',
                    top_add, ENNReal.top_rpow_of_pos (div_pos one_pos htp)]
          rw [hbt r, hbt s]
          by_cases hrn : r < 0
          · by_cases hsn : s < 0
            · rw [ite_eq_left hrn, ite_eq_left hsn]
              refine mul_le_mul_left ?_ b
              rw [ENNReal.ofReal_rpow_of_pos hlam0, ENNReal.ofReal_rpow_of_pos hlam0]
              refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1.le ?_)
              have hprod : 0 < (-r) * (-s) := mul_pos (neg_pos.mpr hrn) (neg_pos.mpr hsn)
              have hsub : 1 / r - 1 / s = (s - r) / (r * s) := by field_simp [hrn.ne, hsn.ne]
              have hpos_rs : 0 < r * s := by nlinarith
              have : 0 ≤ 1 / r - 1 / s := hsub ▸ div_nonneg (sub_nonneg.mpr hrs) hpos_rs.le
              linarith
            · rw [ite_eq_left hrn, ite_eq_right hsn]; exact le_top
          · rw [ite_eq_right hrn, ite_eq_right (fun h ↦ hrn (lt_of_le_of_lt hrs h))]
      · by_cases hb_t : b = ⊤
        · subst hb_t
          have hat : ∀ t : ℝ, pMean (t : EReal) lam a ⊤ =
              if t < 0 then ENNReal.ofReal (1 - lam) ^ (1 / t) * a else ⊤ := fun t ↦ by
            by_cases ht : t = 0
            · subst ht
              rw [ite_eq_right (lt_irrefl 0), pMean_zero_exp hlam0 hlam1,
                  ENNReal.top_rpow_of_pos hlam0,
                  ENNReal.mul_top (ENNReal.rpow_pos (pos_iff_ne_zero.mpr ha0) ha_t).ne']
            · rw [pMean_real_of_ne_zero ht ha0 ENNReal.top_ne_zero]
              rcases lt_or_gt_of_ne ht with htn | htp
              · rw [ite_eq_left htn, ENNReal.top_rpow_of_neg htn, mul_zero, add_zero,
                    ennreal_mul_rpow_of_pos_ne_top (ENNReal.ofReal_pos.mpr h1lam).ne'
                      ENNReal.ofReal_ne_top,
                    ← ENNReal.rpow_mul, mul_one_div_cancel ht, ENNReal.rpow_one]
              · rw [ite_eq_right (not_lt.mpr htp.le), ENNReal.top_rpow_of_pos htp,
                    ENNReal.mul_top (ENNReal.ofReal_pos.mpr hlam0).ne',
                    add_top, ENNReal.top_rpow_of_pos (div_pos one_pos htp)]
          rw [hat r, hat s]
          by_cases hrn : r < 0
          · by_cases hsn : s < 0
            · rw [ite_eq_left hrn, ite_eq_left hsn]
              refine mul_le_mul_left ?_ a
              rw [ENNReal.ofReal_rpow_of_pos h1lam, ENNReal.ofReal_rpow_of_pos h1lam]
              refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_exponent_ge h1lam
                (by linarith) ?_)
              have hsub : 1 / r - 1 / s = (s - r) / (r * s) := by field_simp [hrn.ne, hsn.ne]
              have hpos_rs : 0 < r * s := by nlinarith
              have : 0 ≤ 1 / r - 1 / s := hsub ▸ div_nonneg (sub_nonneg.mpr hrs) hpos_rs.le
              linarith
            · rw [ite_eq_left hrn, ite_eq_right hsn]; exact le_top
          · rw [ite_eq_right hrn, ite_eq_right (fun h ↦ hrn (lt_of_le_of_lt hrs h))]
        · rw [← ENNReal.ofReal_toReal ha_t, ← ENNReal.ofReal_toReal hb_t]
          exact hreal_fin hrs (ENNReal.toReal_pos ha0 ha_t) (ENNReal.toReal_pos hb0 hb_t)

/-- **Exact BBL Exponent Semigroup Law**: for all `d : ℕ` and `p ≥ -1 / (d + 1)`,
`bblExp d (bblExp 1 p) = bblExp (d + 1) p`. -/
@[main_result, folklore]
theorem bblExp_comp (d : ℕ) {p : EReal} (hp : ((-1 / (d + 1 : ℝ) : ℝ) : EReal) ≤ p) :
    bblExp d (bblExp 1 p) = bblExp (d + 1) p := by
  cases d with
  | zero => simp
  | succ k =>
    set m : ℕ := k + 1
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    induction p with
    | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
    | top =>
      rw [bblExp_top one_ne_zero, Nat.cast_one, one_div, inv_one,
          bblExp_coe (Nat.succ_ne_zero k), bblExp_top (Nat.succ_ne_zero _)]
      have hpos : 0 < 1 + (m : ℝ) * 1 := by positivity
      rw [ite_eq_right (not_le.mpr hpos)]
      congr 1; simp only [one_div, mul_one]
      rw [show (1 : ℝ) + (m : ℝ) = ((m + 1 : ℕ) : ℝ) by push_cast; ring]
    | coe r =>
      have hr : -1 / ((m + 1 : ℕ) : ℝ) ≤ r := by
        have := EReal.coe_le_coe_iff.mp hp
        simpa [m, Nat.cast_add, Nat.cast_one] using this
      have h1r_pos : 0 < 1 + r := by
        have hlt : -1 < -1 / ((m + 1 : ℕ) : ℝ) := by
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
          have hm0 : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
          push_cast; linarith
        linarith
      rw [bblExp_coe one_ne_zero, Nat.cast_one, one_mul, ite_eq_right (not_le.mpr h1r_pos),
          bblExp_coe (Nat.succ_ne_zero k), bblExp_coe (Nat.succ_ne_zero _)]
      have hden : 1 + (m : ℝ) * (r / (1 + r)) = (1 + ((m + 1 : ℕ) : ℝ) * r) / (1 + r) := by
        dsimp [m]; push_cast; field_simp [h1r_pos.ne']; ring
      have hcond : (1 + (m : ℝ) * (r / (1 + r)) ≤ 0) ↔ (1 + ((m + 1 : ℕ) : ℝ) * r ≤ 0) := by
        rw [hden, div_nonpos_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [linarith; exact h]
        · intro h; exact Or.inr ⟨h, h1r_pos.le⟩
      by_cases h0 : 1 + ((m + 1 : ℕ) : ℝ) * r ≤ 0
      · rw [ite_eq_left (hcond.mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (mt hcond.mp h0), ite_eq_right h0]
        congr 1; rw [hden]
        have hnz : 1 + ((m + 1 : ℕ) : ℝ) * r ≠ 0 := ne_of_gt (lt_of_not_ge h0)
        field_simp [h1r_pos.ne', hnz]

/-- Commuted semigroup law `bblExp 1 (bblExp d p) = bblExp (d + 1) p`. -/
lemma bblExp_one_comp (d : ℕ) {p : EReal} (hp : ((-1 / (d + 1 : ℝ) : ℝ) : EReal) ≤ p) :
    bblExp 1 (bblExp d p) = bblExp (d + 1) p := by
  cases d with
  | zero => simp
  | succ k =>
    set m : ℕ := k + 1
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (Nat.succ_pos k)
    have hm1_pos : (0 : ℝ) < (m + 1 : ℝ) := by positivity
    induction p with
    | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
    | top =>
      rw [bblExp_top (Nat.succ_ne_zero k), bblExp_coe one_ne_zero, bblExp_top (Nat.succ_ne_zero _)]
      have hpos : 0 < 1 + (1 : ℝ) * (1 / (m : ℝ)) := by positivity
      rw [Nat.cast_one, ite_eq_right (not_le.mpr hpos)]
      congr 1; simp only [one_mul]
      have hm1 : (1 : ℝ) + 1 / (m : ℝ) = ((m : ℝ) + 1) / (m : ℝ) := by
        field_simp [hm_pos.ne']
      rw [hm1]
      have hne : (m : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hm_pos.ne', hne]
      dsimp only [m]; push_cast; ring
    | coe r =>
      have hr : -1 / ((m + 1 : ℕ) : ℝ) ≤ r := by
        have := EReal.coe_le_coe_iff.mp hp
        simpa [m, Nat.cast_add, Nat.cast_one] using this
      have hden : 0 < 1 + (m : ℝ) * r := by
        have hmul := mul_le_mul_of_nonneg_left hr hm_pos.le
        have hlt : -1 < -(m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          rw [lt_div_iff₀ (by positivity : (0 : ℝ) < ((m + 1 : ℕ) : ℝ))]
          push_cast; linarith
        have heq : (m : ℝ) * (-1 / ((m + 1 : ℕ) : ℝ)) = -(m : ℝ) / ((m + 1 : ℕ) : ℝ) := by ring
        linarith
      rw [bblExp_coe (Nat.succ_ne_zero k), ite_eq_right (not_le.mpr hden),
          bblExp_coe one_ne_zero, bblExp_coe (Nat.succ_ne_zero _)]
      have hden2 : 1 + (1 : ℝ) * (r / (1 + (m : ℝ) * r)) =
          (1 + ((m + 1 : ℕ) : ℝ) * r) / (1 + (m : ℝ) * r) := by
        rw [one_mul, one_add_div hden.ne']; congr 1; push_cast; ring
      have hcond : (1 + (1 : ℝ) * (r / (1 + (m : ℝ) * r)) ≤ 0) ↔
          (1 + ((m + 1 : ℕ) : ℝ) * r ≤ 0) := by
        rw [hden2, div_nonpos_iff]
        constructor
        · rintro (⟨_, h⟩ | ⟨h, _⟩) <;> [linarith; exact h]
        · intro h; exact Or.inr ⟨h, hden.le⟩
      rw [Nat.cast_one]
      by_cases h0 : 1 + ((m + 1 : ℕ) : ℝ) * r ≤ 0
      · rw [ite_eq_left (hcond.mpr h0), ite_eq_left h0]
      · rw [ite_eq_right (mt hcond.mp h0), ite_eq_right h0]
        congr 1; rw [hden2]
        have h1 : (1 + (k.succ : ℝ) * r) = 1 + (m : ℝ) * r := rfl
        have h2 : (1 + ((m + 1 : ℕ) : ℝ) * r) = 1 + (m.succ : ℝ) * r := rfl
        rw [h1, h2, div_div_eq_mul_div, div_mul_cancel₀ _ hden.ne']

/-- **Pointwise Gardner–Hölder Inequality**: for ALL `p ∈ [-1, +∞]`, `lam ∈ (0, 1)`, and
`A, B, α, β > 0`:
`pMean (bblExp 1 p) lam A B ≤ pMean p lam (A * α) (B * β) * ((1 - lam) / α + lam / β)`. -/
lemma pMean_holder_gardner {p : EReal} (hp : ((-1 : ℝ) : EReal) ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {A B α β : ℝ} (hA : 0 < A) (hB : 0 < B) (hα : 0 < α) (hβ : 0 < β) :
    pMean (bblExp 1 p) lam (ENNReal.ofReal A) (ENNReal.ofReal B) ≤
      pMean p lam (ENNReal.ofReal (A * α)) (ENNReal.ofReal (B * β)) *
        ENNReal.ofReal ((1 - lam) / α + lam / β) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  have hAo : ENNReal.ofReal A ≠ 0 := (ENNReal.ofReal_pos.mpr hA).ne'
  have hBo : ENNReal.ofReal B ≠ 0 := (ENNReal.ofReal_pos.mpr hB).ne'
  have hAαo : ENNReal.ofReal (A * α) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hA hα)).ne'
  have hBβo : ENNReal.ofReal (B * β) ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos hB hβ)).ne'
  have hc_pos : 0 < (1 - lam) / α + lam / β := by positivity
  induction p with
  | bot => exact absurd hp (not_le_of_gt (EReal.bot_lt_coe _))
  | top =>
    rw [bblExp_top one_ne_zero, Nat.cast_one, one_div, inv_one,
        pMean_real_of_ne_zero one_ne_zero hAo hBo, pMean_top_of_ne_zero hAαo hBβo,
        show (1 : ℝ) / 1 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
        ENNReal.rpow_one, ← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_max, ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have ha' : (1 - lam) * A ≤ max (A * α) (B * β) * ((1 - lam) / α) := by
      have h := mul_le_mul_of_nonneg_right (le_max_left (A * α) (B * β))
        (div_nonneg h1lam.le hα.le)
      have heq : A * α * ((1 - lam) / α) = (1 - lam) * A := by field_simp [hα.ne']
      linarith
    have hb' : lam * B ≤ max (A * α) (B * β) * (lam / β) := by
      have h := mul_le_mul_of_nonneg_right (le_max_right (A * α) (B * β))
        (div_nonneg hlam0.le hβ.le)
      have heq : B * β * (lam / β) = lam * B := by field_simp [hβ.ne']
      linarith
    linarith
  | coe r =>
    have hr : -1 ≤ r := EReal.coe_le_coe_iff.mp hp
    by_cases hr_eq : r = -1
    · subst hr_eq
      rw [bblExp_coe one_ne_zero, Nat.cast_one, one_mul, ite_eq_left (by norm_num),
          pMean_bot, pMean_real_of_ne_zero (by norm_num) hAαo hBβo,
          ENNReal.ofReal_rpow_of_pos (mul_pos hA hα), ENNReal.ofReal_rpow_of_pos (mul_pos hB hβ),
          ← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ENNReal.ofReal_rpow_of_pos (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_min]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [show (1 : ℝ) / (-1) = -1 by norm_num, Real.rpow_neg_one, Real.rpow_neg_one,
          Real.rpow_neg_one, inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have h1 : (1 - lam) * (min A B / (A * α)) ≤ (1 - lam) / α := by
        rw [show (1 - lam) * (min A B / (A * α)) = (1 - lam) / α * (min A B / A) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hA).mpr (min_le_left A B))
      have h2 : lam * (min A B / (B * β)) ≤ lam / β := by
        rw [show lam * (min A B / (B * β)) = lam / β * (min A B / B) by ring]
        exact mul_le_of_le_one_right (by positivity) ((div_le_one hB).mpr (min_le_right A B))
      have heq : min A B * ((1 - lam) * (A * α)⁻¹ + lam * (B * β)⁻¹) =
          (1 - lam) * (min A B / (A * α)) + lam * (min A B / (B * β)) := by ring
      linarith
    have h1r : 0 < 1 + r := by linarith [lt_of_le_of_ne hr (Ne.symm hr_eq)]
    by_cases hr0 : r = 0
    · subst hr0
      rw [bblExp_zero_exp, pMean_zero_exp hlam0 hlam1, pMean_zero_exp hlam0 hlam1,
          ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_rpow_of_pos hB,
          ENNReal.ofReal_rpow_of_pos (mul_pos hA hα), ENNReal.ofReal_rpow_of_pos (mul_pos hB hβ),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hamgm := Real.geom_mean_le_arith_mean2_weighted h1lam.le hlam0.le
        (inv_nonneg.mpr hα.le) (inv_nonneg.mpr hβ.le) (sub_add_cancel 1 lam)
      calc A ^ (1 - lam) * B ^ lam
          = ((A * α) ^ (1 - lam) * (B * β) ^ lam) * (α⁻¹ ^ (1 - lam) * β⁻¹ ^ lam) := by
            rw [Real.mul_rpow hA.le hα.le, Real.mul_rpow hB.le hβ.le,
                Real.inv_rpow hα.le, Real.inv_rpow hβ.le]
            have hα0 : α ^ (1 - lam) ≠ 0 := (Real.rpow_pos_of_pos hα _).ne'
            have hβ0 : β ^ lam ≠ 0 := (Real.rpow_pos_of_pos hβ _).ne'
            field_simp [hα0, hβ0]
        _ ≤ ((A * α) ^ (1 - lam) * (B * β) ^ lam) * ((1 - lam) * α⁻¹ + lam * β⁻¹) :=
            mul_le_mul_of_nonneg_left hamgm (by positivity)
        _ = ((A * α) ^ (1 - lam) * (B * β) ^ lam) * ((1 - lam) / α + lam / β) := by
            simp only [div_eq_mul_inv]
    set s : ℝ := r / (1 + r)
    have hs0 : s ≠ 0 := div_ne_zero hr0 h1r.ne'
    have hb : bblExp 1 (r : EReal) = (s : EReal) := by
      rw [bblExp_coe one_ne_zero, Nat.cast_one, one_mul, ite_eq_right (not_le.mpr h1r)]
    rw [hb, pMean_real_of_ne_zero hs0 hAo hBo, pMean_real_of_ne_zero hr0 hAαo hBβo,
        ENNReal.ofReal_rpow_of_pos hA, ENNReal.ofReal_rpow_of_pos hB,
        ENNReal.ofReal_rpow_of_pos (mul_pos hA hα), ENNReal.ofReal_rpow_of_pos (mul_pos hB hβ),
        ← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
        ← ENNReal.ofReal_mul h1lam.le, ← ENNReal.ofReal_mul hlam0.le,
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_rpow_of_pos (by positivity), ENNReal.ofReal_rpow_of_pos (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    set P : ℝ := (1 - lam) * (A * α) ^ r + lam * (B * β) ^ r
    set Q : ℝ := (1 - lam) / α + lam / β
    set S : ℝ := (1 - lam) * A ^ s + lam * B ^ s
    have hP : 0 < P := by positivity
    have hQ : 0 < Q := hc_pos
    have hS : 0 < S := by positivity
    rcases lt_or_gt_of_ne hr0 with hrn | hrp
    · set t : ℝ := -r
      have ht0 : 0 < t := neg_pos.mpr hrn
      have h1t : 0 < 1 - t := by linarith
      have hhs : s = -t / (1 - t) := by dsimp [s, t]; ring
      have hA_am := Real.geom_mean_le_arith_mean2_weighted ht0.le h1t.le
        (div_nonneg (inv_nonneg.mpr hα.le) hQ.le)
        (div_nonneg (Real.rpow_pos_of_pos hA s).le hS.le) (by ring)
      have hB_am := Real.geom_mean_le_arith_mean2_weighted ht0.le h1t.le
        (div_nonneg (inv_nonneg.mpr hβ.le) hQ.le)
        (div_nonneg (Real.rpow_pos_of_pos hB s).le hS.le) (by ring)
      have hpow_comb : ∀ (X γ : ℝ), 0 < X → 0 < γ →
          (γ⁻¹ / Q) ^ t * (X ^ s / S) ^ (1 - t) = (X * γ) ^ r / (Q ^ t * S ^ (1 - t)) :=
        fun X γ hX hγ ↦ by
          rw [Real.div_rpow (inv_nonneg.mpr hγ.le) hQ.le,
              Real.div_rpow (Real.rpow_pos_of_pos hX s).le hS.le,
              Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, ← Real.rpow_mul hX.le,
              show s * (1 - t) = r by rw [hhs]; field_simp [h1t.ne']; dsimp [t]; ring,
              show -t = r by dsimp [t]; ring, div_mul_div_comm]
          congr 1; rw [Real.mul_rpow hX.le hγ.le, mul_comm]
      rw [hpow_comb A α hA hα] at hA_am
      rw [hpow_comb B β hB hβ] at hB_am
      have hsum := add_le_add
        (mul_le_mul_of_nonneg_left hA_am h1lam.le)
        (mul_le_mul_of_nonneg_left hB_am hlam0.le)
      have hLHS_eq : (1 - lam) * ((A * α) ^ r / (Q ^ t * S ^ (1 - t))) +
          lam * ((B * β) ^ r / (Q ^ t * S ^ (1 - t))) = P / (Q ^ t * S ^ (1 - t)) := by
        dsimp [P]; ring
      have hRHS_eq : (1 - lam) * (t * (α⁻¹ / Q) + (1 - t) * (A ^ s / S)) +
          lam * (t * (β⁻¹ / Q) + (1 - t) * (B ^ s / S)) = 1 := by
        have h1 : (1 - lam) * (α⁻¹ / Q) + lam * (β⁻¹ / Q) = 1 := by
          dsimp [Q]; simp only [div_eq_mul_inv]; field_simp [hQ.ne']
        have h2 : (1 - lam) * (A ^ s / S) + lam * (B ^ s / S) = 1 := by
          dsimp [S]; field_simp [hS.ne']
        calc _ = t * ((1 - lam) * (α⁻¹ / Q) + lam * (β⁻¹ / Q)) +
                (1 - t) * ((1 - lam) * (A ^ s / S) + lam * (B ^ s / S)) := by ring
          _ = 1 := by rw [h1, h2]; ring
      rw [hLHS_eq, hRHS_eq, div_le_one (by positivity)] at hsum
      have hp_le := Real.rpow_le_rpow_of_nonpos hP hsum
        (show (-1 : ℝ) / t ≤ 0 from div_nonpos_of_nonpos_of_nonneg (by norm_num) ht0.le)
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hQ.le, ← Real.rpow_mul hS.le,
          show t * (-1 / t) = -1 by field_simp [ht0.ne'],
          show (1 - t) * (-1 / t) = -(1 - t) / t by ring, Real.rpow_neg_one] at hp_le
      rw [show 1 / r = -1 / t by dsimp [t]; field_simp [ht0.ne'],
          show 1 / s = -(1 - t) / t by rw [hhs]; field_simp [ht0.ne', h1t.ne']]
      have hmul := mul_le_mul_of_nonneg_right hp_le hQ.le
      have hcl : Q⁻¹ * S ^ (-(1 - t) / t) * Q = S ^ (-(1 - t) / t) := by field_simp [hQ.ne']
      rwa [hcl] at hmul
    · set w₁ : ℝ := 1 / (1 + r)
      set w₂ : ℝ := r / (1 + r)
      have hw₁ : 0 < w₁ := div_pos one_pos h1r
      have hw₂ : 0 < w₂ := div_pos hrp h1r
      have hw_sum : w₁ + w₂ = 1 := by dsimp [w₁, w₂]; field_simp [h1r.ne']
      have hA_am := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
        (div_nonneg (Real.rpow_pos_of_pos (mul_pos hA hα) r).le hP.le)
        (div_nonneg (inv_nonneg.mpr hα.le) hQ.le) hw_sum
      have hB_am := Real.geom_mean_le_arith_mean2_weighted hw₁.le hw₂.le
        (div_nonneg (Real.rpow_pos_of_pos (mul_pos hB hβ) r).le hP.le)
        (div_nonneg (inv_nonneg.mpr hβ.le) hQ.le) hw_sum
      have hpow_comb : ∀ (X γ : ℝ), 0 < X → 0 < γ →
          ((X * γ) ^ r / P) ^ w₁ * (γ⁻¹ / Q) ^ w₂ = X ^ s / (P ^ w₁ * Q ^ w₂) := fun X γ hX hγ ↦ by
          rw [Real.div_rpow (Real.rpow_pos_of_pos (mul_pos hX hγ) r).le hP.le,
              Real.div_rpow (inv_nonneg.mpr hγ.le) hQ.le,
              Real.mul_rpow hX.le hγ.le, Real.mul_rpow (by positivity) (by positivity),
              ← Real.rpow_mul hX.le, ← Real.rpow_mul hγ.le,
              Real.inv_rpow hγ.le, ← Real.rpow_neg hγ.le, div_mul_div_comm]
          congr 1
          have hγc : γ ^ (r * w₁) * γ ^ (-w₂) = 1 := by
            rw [← Real.rpow_add hγ,
                show r * w₁ + -w₂ = 0 by dsimp [w₁, w₂]; field_simp [h1r.ne']; ring,
                Real.rpow_zero]
          calc (X ^ (r * w₁) * γ ^ (r * w₁)) * γ ^ (-w₂)
              = X ^ (r * w₁) * (γ ^ (r * w₁) * γ ^ (-w₂)) := by ring
            _ = X ^ s := by rw [hγc, mul_one, show r * w₁ = s by dsimp [w₁, s]; ring]
      rw [hpow_comb A α hA hα] at hA_am
      rw [hpow_comb B β hB hβ] at hB_am
      have hsum := add_le_add
        (mul_le_mul_of_nonneg_left hA_am h1lam.le)
        (mul_le_mul_of_nonneg_left hB_am hlam0.le)
      have hLHS_eq : (1 - lam) * (A ^ s / (P ^ w₁ * Q ^ w₂)) +
          lam * (B ^ s / (P ^ w₁ * Q ^ w₂)) = S / (P ^ w₁ * Q ^ w₂) := by dsimp [S]; ring
      have hRHS_eq : (1 - lam) * (w₁ * ((A * α) ^ r / P) + w₂ * (α⁻¹ / Q)) +
          lam * (w₁ * ((B * β) ^ r / P) + w₂ * (β⁻¹ / Q)) = 1 := by
        have h1 : (1 - lam) * ((A * α) ^ r / P) + lam * ((B * β) ^ r / P) = 1 := by
          dsimp [P]; field_simp [hP.ne']
        have h2 : (1 - lam) * (α⁻¹ / Q) + lam * (β⁻¹ / Q) = 1 := by
          dsimp [Q]; simp only [div_eq_mul_inv]; field_simp [hQ.ne']
        nlinarith [h1, h2, hw_sum]
      rw [hLHS_eq, hRHS_eq, div_le_one (by positivity)] at hsum
      have hp_le := Real.rpow_le_rpow hS.le hsum (div_nonneg zero_le_one (div_pos hrp h1r).le)
      rw [Real.mul_rpow (by positivity) (by positivity),
          ← Real.rpow_mul hP.le, ← Real.rpow_mul hQ.le,
          show w₁ * (1 / s) = 1 / r by dsimp [w₁, s]; field_simp [hrp.ne', h1r.ne'],
          show w₂ * (1 / s) = 1 by dsimp [w₂, s]; field_simp [hrp.ne', h1r.ne'],
          Real.rpow_one] at hp_le
      exact hp_le

/-! ### Part 2: Unconditional 1D Borell–Brascamp–Lieb via Generalized Quantiles -/

private lemma borell_brascamp_lieb_1d_unit {p : EReal} (hp : ((-1 : ℝ) : EReal) ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (_hh : Measurable h)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hf_int : ∫⁻ x, f x = ENNReal.ofReal A) (hg_int : ∫⁻ y, g y = ENNReal.ofReal B)
    (hpt : ∀ x y : ℝ, 0 < f x → 0 < g y →
      pMean p lam (f x) (g y) ≤ h ((1 - lam) * x + lam * y)) :
    pMean (bblExp 1 p) lam (ENNReal.ofReal A) (ENNReal.ofReal B) ≤ ∫⁻ z, h z := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  let f₁ : ℝ → ℝ≥0∞ := fun x ↦ ENNReal.ofReal A⁻¹ * f x
  let g₁ : ℝ → ℝ≥0∞ := fun y ↦ ENNReal.ofReal B⁻¹ * g y
  have hf₁_m : Measurable f₁ := hf.const_mul _
  have hg₁_m : Measurable g₁ := hg.const_mul _
  have hf₁_one : ∫⁻ x, f₁ x = 1 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hf_int,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hA.le), inv_mul_cancel₀ hA.ne', ENNReal.ofReal_one]
  have hg₁_one : ∫⁻ y, g₁ y = 1 := by
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hg_int,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hB.le), inv_mul_cancel₀ hB.ne', ENNReal.ofReal_one]
  have hquantile : ∀ (φ : ℝ → ℝ≥0∞), Measurable φ → ∫⁻ x, φ x = 1 →
      ∃ (F u : ℝ → ℝ) (N : Set ℝ), MonotoneOn u (Ioo (0 : ℝ) 1) ∧ MeasurableSet N ∧ volume N = 0 ∧
        (∀ t ∈ Ioo (0 : ℝ) 1 \ N,
          HasDerivAt u ((φ (u t)).toReal)⁻¹ t ∧ 0 < φ (u t) ∧ φ (u t) < ⊤) := by
    intro φ hφ hφ_one
    have hφ_fin : ∀ᵐ t : ℝ, φ t ≠ ⊤ :=
      (ae_lt_top hφ (hφ_one ▸ ENNReal.one_ne_top)).mono fun _ ht ↦ ht.ne
    have hφ_int : Integrable (fun x : ℝ ↦ (φ x).toReal) volume := by
      refine ⟨hφ.ennreal_toReal.aestronglyMeasurable, ?_⟩
      refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) (hφ_one ▸ ENNReal.one_lt_top)
      rw [← ofReal_norm, Real.norm_of_nonneg ENNReal.toReal_nonneg]
      exact ENNReal.ofReal_toReal_le
    let F : ℝ → ℝ := fun x ↦ (∫⁻ y in Iic x, φ y).toReal
    have hF_mono : Monotone F := fun x y hxy ↦
      ENNReal.toReal_mono (lt_of_le_of_lt (setLIntegral_le_lintegral _ _)
        (hφ_one ▸ ENNReal.one_lt_top)).ne (lintegral_mono_set (Iic_subset_Iic.mpr hxy))
    have hF_nonneg : ∀ x, 0 ≤ F x := fun _ ↦ ENNReal.toReal_nonneg
    have hF_le1 : ∀ x, F x ≤ 1 := fun x ↦ by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top (hφ_one ▸ setLIntegral_le_lintegral _ _)
    have hF_diff_eq : ∀ x y : ℝ, F y - F x = ∫ t in x..y, (φ t).toReal := fun x y ↦ by
      have hEq : ∀ a b : ℝ, a ≤ b → F b - F a = ∫ t in Ioc a b, (φ t).toReal := fun a b hab ↦ by
        have hdisj : Disjoint (Iic a) (Ioc a b) :=
          Set.disjoint_left.mpr fun _ h1 h2 ↦ not_lt_of_ge h1 h2.1
        have hfa : ∫⁻ t in Iic a, φ t ≠ ⊤ :=
          (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (hφ_one ▸ ENNReal.one_lt_top)).ne
        have hfoc : ∫⁻ t in Ioc a b, φ t ≠ ⊤ :=
          (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (hφ_one ▸ ENNReal.one_lt_top)).ne
        have hadd : F b = F a + (∫⁻ t in Ioc a b, φ t).toReal := by
          dsimp [F]
          rw [(Iic_union_Ioc_eq_Iic hab).symm, lintegral_union measurableSet_Ioc hdisj,
              ENNReal.toReal_add hfa hfoc]
        have hi : ∫ t in Ioc a b, (φ t).toReal = (∫⁻ t in Ioc a b, φ t).toReal := by
          rw [integral_eq_lintegral_of_nonneg_ae
            (Eventually.of_forall fun _ ↦ ENNReal.toReal_nonneg)
            hφ.ennreal_toReal.aestronglyMeasurable.restrict]
          congr 1; exact lintegral_congr_ae (by
            filter_upwards [ae_restrict_of_ae hφ_fin] with t ht
            exact ENNReal.ofReal_toReal ht)
        linarith [hadd, hi]
      rcases le_total x y with hxy | hyx
      · rw [intervalIntegral.integral_of_le hxy]; exact hEq x y hxy
      · rw [intervalIntegral.integral_of_ge hyx, ← hEq y x hyx]; ring
    have hF_cont : Continuous F := by
      have h : F = fun x : ℝ ↦ (∫ t in (0 : ℝ)..x, (φ t).toReal) + F 0 :=
        funext fun x ↦ by linarith [hF_diff_eq 0 x]
      rw [h]
      exact (intervalIntegral.continuous_primitive
        (fun a b ↦ hφ_int.intervalIntegrable) (0 : ℝ)).add continuous_const
    have hF_bot : Tendsto F atBot (𝓝 0) := by
      have hseq : Tendsto (fun n : ℕ ↦ ∫⁻ y in Iic (-(n : ℝ)), φ y) atTop (𝓝 0) := by
        have hrew : (fun n : ℕ ↦ ∫⁻ y in Iic (-(n : ℝ)), φ y) =
            fun n : ℕ ↦ ∫⁻ y : ℝ, (Iic (-(n : ℝ))).indicator φ y :=
          funext fun n ↦ (lintegral_indicator measurableSet_Iic φ).symm
        rw [hrew, show (0 : ℝ≥0∞) = ∫⁻ _y : ℝ, 0 by simp]
        refine tendsto_lintegral_of_dominated_convergence φ
          (fun n ↦ hφ.indicator measurableSet_Iic)
          (fun n ↦ Eventually.of_forall fun y ↦ by
            by_cases hy : y ∈ Iic (-(n : ℝ)) <;> simp [hy])
          (hφ_one ▸ ENNReal.one_ne_top)
          (Eventually.of_forall fun y ↦ ?_)
        refine tendsto_const_nhds.congr' ?_
        obtain ⟨N, hN⟩ := exists_nat_gt (-y)
        filter_upwards [eventually_ge_atTop N] with n hn
        have hnot : y ∉ Iic (-(n : ℝ)) := by
          simp only [mem_Iic, not_le]
          have hle : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
          linarith
        simp [hnot]
      have hr : Tendsto (fun n : ℕ ↦ F (-(n : ℝ))) atTop (𝓝 0) := by
        have hc := (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hseq
        simpa [F, Function.comp_def] using hc
      refine tendsto_order.mpr
        ⟨fun a ha ↦ Eventually.of_forall fun x ↦ lt_of_lt_of_le ha (hF_nonneg x),
        fun b hb ↦ ?_⟩
      obtain ⟨n, hn⟩ := (hr.eventually (gt_mem_nhds hb)).exists
      filter_upwards [Iic_mem_atBot (-(n : ℝ))] with x hx
      exact (hF_mono hx).trans_lt hn
    have hF_top : Tendsto F atTop (𝓝 1) := by
      have hseq : Tendsto (fun n : ℕ ↦ ∫⁻ y in Iic (n : ℝ), φ y) atTop (𝓝 1) := by
        have hmono_Iic : Monotone (fun n : ℕ ↦ Iic (n : ℝ)) :=
          fun m n hmn x hx ↦ hx.trans (by exact_mod_cast hmn)
        have hsup : ⨆ n : ℕ, ∫⁻ y in Iic (n : ℝ), φ y = 1 := by
          have hind : ∀ n : ℕ, ∫⁻ y in Iic (n : ℝ), φ y =
              ∫⁻ y : ℝ, (Iic (n : ℝ)).indicator φ y :=
            fun n ↦ (lintegral_indicator measurableSet_Iic φ).symm
          simp_rw [hind]
          rw [← lintegral_iSup (fun n ↦ hφ.indicator measurableSet_Iic)
            (fun m n hmn y ↦ by
              by_cases hy : y ∈ Iic (m : ℝ)
              · have hyn : y ∈ Iic (n : ℝ) := hmono_Iic hmn hy; simp [hy, hyn]
              · simp [hy]), ← hφ_one]
          refine lintegral_congr fun y ↦ le_antisymm
            (iSup_le fun n ↦ by by_cases hy : y ∈ Iic (n : ℝ) <;> simp [hy])
            (by obtain ⟨n, hn⟩ := exists_nat_ge y
                exact le_iSup_of_le n (by simp [show y ∈ Iic (n : ℝ) from hn]))
        exact hsup ▸ tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono_set (hmono_Iic hmn)
      have hr : Tendsto (fun n : ℕ ↦ F (n : ℝ)) atTop (𝓝 1) := by
        have hc := (ENNReal.continuousAt_toReal ENNReal.one_ne_top).tendsto.comp hseq
        simpa [F, Function.comp_def] using hc
      refine tendsto_order.mpr ⟨fun a ha ↦ ?_,
        fun b hb ↦ Eventually.of_forall fun x ↦ (hF_le1 x).trans_lt hb⟩
      obtain ⟨n, hn⟩ := (hr.eventually (lt_mem_nhds ha)).exists
      filter_upwards [Ici_mem_atTop (n : ℝ)] with x hx
      exact hn.trans_le (hF_mono hx)
    let u : ℝ → ℝ := fun t ↦ sInf {x : ℝ | t ≤ F x}
    have hne : ∀ t ∈ Ioo (0 : ℝ) 1, {x : ℝ | t ≤ F x}.Nonempty := fun t ht ↦ by
      obtain ⟨x, hx⟩ := (hF_top.eventually (lt_mem_nhds ht.2)).exists
      exact ⟨x, hx.le⟩
    have hbdd : ∀ t ∈ Ioo (0 : ℝ) 1, BddBelow {x : ℝ | t ≤ F x} := fun t ht ↦ by
      obtain ⟨x, hx⟩ := (hF_bot.eventually (gt_mem_nhds ht.1)).exists
      exact ⟨x, fun y hy ↦ by
        by_contra hlt; push Not at hlt
        exact not_lt_of_ge (hy.trans (hF_mono hlt.le)) hx⟩
    have hu_mono : MonotoneOn u (Ioo (0 : ℝ) 1) := fun s hs t ht hst ↦
      csInf_le_csInf (hbdd s hs) (hne t ht) (fun x hx ↦ hst.trans hx)
    have hFu : ∀ t ∈ Ioo (0 : ℝ) 1, F (u t) = t := fun t ht ↦ by
      have hge : t ≤ F (u t) :=
        (isClosed_le continuous_const hF_cont).csInf_mem (hne t ht) (hbdd t ht)
      have hle : F (u t) ≤ t := by
        by_contra hgt; push Not at hgt
        obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp hF_cont.continuousAt
          (F (u t) - t) (sub_pos.mpr hgt)
        have hlt : u t - δ / 2 ∈ {x : ℝ | t ≤ F x} := by
          have hdist : dist (u t - δ / 2) (u t) < δ := by
            rw [Real.dist_eq, show u t - δ / 2 - u t = -(δ / 2) by ring, abs_neg,
                abs_of_pos (half_pos hδ)]; linarith
          have hb := hball hdist
          rw [Real.dist_eq] at hb
          have h1 := (abs_lt.mp hb).1
          change t ≤ F (u t - δ / 2)
          linarith [h1]
        have hle' := csInf_le (hbdd t ht) hlt
        linarith
      exact le_antisymm hle hge
    have hu_aem : AEMeasurable u (volume.restrict (Ioo (0 : ℝ) 1)) := by
      have hpre_Iic : ∀ x : ℝ, MeasurableSet (u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) := fun x ↦ by
        have h1 : Ioo (0 : ℝ) (F x) ⊆ u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := fun t ht ↦
          ⟨csInf_le (hbdd t ⟨ht.1, ht.2.trans_le (hF_le1 x)⟩) ht.2.le,
           ⟨ht.1, ht.2.trans_le (hF_le1 x)⟩⟩
        have h2 : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioo (0 : ℝ) 1 ∩ Iic (F x) := fun t ⟨hux, ht⟩ ↦
          ⟨ht, (hFu t ht).symm.trans_le (hF_mono hux)⟩
        by_cases hFx : F x ∈ Ioo (0 : ℝ) 1
        · by_cases hmem : F x ∈ u ⁻¹' Iic x
          · have heq : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioc (0 : ℝ) (F x) :=
              Subset.antisymm (fun t ⟨hux, ht⟩ ↦ ⟨ht.1, (hFu t ht).symm.trans_le (hF_mono hux)⟩)
                (fun t ht ↦ by
                  rcases eq_or_lt_of_le ht.2 with rfl | hlt
                  · exact ⟨hmem, hFx⟩
                  · exact h1 ⟨ht.1, hlt⟩)
            rw [heq]; exact measurableSet_Ioc
          · have heq : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) (F x) :=
              Subset.antisymm (fun t ⟨hux, ht⟩ ↦ by
                have hle : t ≤ F x := (hFu t ht).symm.trans_le (hF_mono hux)
                exact ⟨ht.1, lt_of_le_of_ne hle fun he ↦ hmem (he ▸ hux)⟩) h1
            rw [heq]; exact measurableSet_Ioo
        · by_cases h0 : F x = 0
          · have heq : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = ∅ :=
              eq_empty_iff_forall_notMem.mpr fun t ht ↦ by
                have hmem' : t ≤ F x := (h2 ht).2
                have hpos' : 0 < t := (h2 ht).1.1
                linarith [h0, hmem', hpos']
            rw [heq]; exact MeasurableSet.empty
          · have hFx1 : F x = 1 := le_antisymm (hF_le1 x) (by
              by_contra hlt; push Not at hlt
              exact hFx ⟨lt_of_le_of_ne (hF_nonneg x) (Ne.symm h0), hlt⟩)
            have heq : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 = Ioo (0 : ℝ) 1 :=
              Subset.antisymm (fun _ h ↦ h.2) (fun t ht ↦ h1 (hFx1 ▸ ht))
            rw [heq]; exact measurableSet_Ioo
      have hmeas_ind : Measurable (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) 1 then u t else 0) :=
        measurable_of_Iic fun x ↦ by
          by_cases hx0 : (0 : ℝ) ≤ x
          · have heq : (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) 1 then u t else 0) ⁻¹' Iic x =
                (u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1) ∪ (Ioo (0 : ℝ) 1)ᶜ := by
              ext t; simp only [mem_preimage, mem_Iic, mem_union, mem_inter_iff, mem_compl_iff]
              by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht, hx0]
            rw [heq]; exact (hpre_Iic x).union measurableSet_Ioo.compl
          · have heq : (fun t : ℝ ↦ if t ∈ Ioo (0 : ℝ) 1 then u t else 0) ⁻¹' Iic x =
                u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := by
              ext t; simp only [mem_preimage, mem_Iic, mem_inter_iff]
              by_cases ht : t ∈ Ioo (0 : ℝ) 1 <;> simp [ht, hx0]
            rw [heq]; exact hpre_Iic x
      exact hmeas_ind.aemeasurable.congr
        (by filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht; simp [ht])
    have hpush : Measure.map u (volume.restrict (Ioo (0 : ℝ) 1)) = volume.withDensity φ := by
      refine Measure.ext_of_Iic _ _ fun x ↦ ?_
      rw [Measure.map_apply_of_aemeasurable hu_aem measurableSet_Iic,
          Measure.restrict_apply' measurableSet_Ioo, withDensity_apply _ measurableSet_Iic]
      have hsub1 : Ioo (0 : ℝ) (F x) ⊆ u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 := fun t ht ↦
        ⟨csInf_le (hbdd t ⟨ht.1, ht.2.trans_le (hF_le1 x)⟩) ht.2.le,
         ⟨ht.1, ht.2.trans_le (hF_le1 x)⟩⟩
      have hsub2 : u ⁻¹' Iic x ∩ Ioo (0 : ℝ) 1 ⊆ Ioc (0 : ℝ) (F x) := fun t ⟨hux, ht⟩ ↦
        ⟨ht.1, (hFu t ht).symm.trans_le (hF_mono hux)⟩
      have h1 := measure_mono (μ := volume) hsub1
      have h2 := measure_mono (μ := volume) hsub2
      rw [Real.volume_Ioo, sub_zero] at h1
      rw [Real.volume_Ioc, sub_zero] at h2
      have hFx_eq : ENNReal.ofReal (F x) = ∫⁻ y in Iic x, φ y := ENNReal.ofReal_toReal
          (lt_of_le_of_lt (setLIntegral_le_lintegral _ _) (hφ_one ▸ ENNReal.one_lt_top)).ne
      exact le_antisymm (h2.trans_eq hFx_eq) (hFx_eq ▸ h1)
    have hNu_ae : ∀ᵐ t ∂(volume.restrict (Ioo (0 : ℝ) 1)),
        DifferentiableWithinAt ℝ u (Ioo 0 1) t :=
      hu_mono.ae_differentiableWithinAt measurableSet_Ioo
    have hNF : ∀ᵐ x : ℝ, HasDerivAt F (φ x).toReal x := by
      have hld := LocallyIntegrable.ae_hasDerivAt_integral hφ_int.locallyIntegrable
      filter_upwards [hld] with x hx
      have heq : (fun y : ℝ ↦ (∫ t in (0 : ℝ)..y, (φ t).toReal) + F 0) = F :=
        funext fun y ↦ by linarith [hF_diff_eq 0 y]
      simpa [heq] using (hx 0).add_const (F 0)
    set M_d : Set ℝ := toMeasurable volume {x : ℝ | ¬ HasDerivAt F (φ x).toReal x}
    set M_0 : Set ℝ := φ ⁻¹' {0}
    set M_t : Set ℝ := φ ⁻¹' {⊤}
    set Mbad : Set ℝ := M_d ∪ M_0 ∪ M_t
    have hMbad_m : MeasurableSet Mbad :=
      ((measurableSet_toMeasurable volume _).union (hφ (measurableSet_singleton 0))).union
        (hφ (measurableSet_singleton ⊤))
    have hMbad_null : (volume.withDensity φ) Mbad = 0 := by
      have h1 : (volume.withDensity φ) M_d = 0 := by
        rw [withDensity_apply _ (measurableSet_toMeasurable volume _)]
        exact setLIntegral_measure_zero _ _ (by rw [measure_toMeasurable]; exact ae_iff.mp hNF)
      have h2 : (volume.withDensity φ) M_0 = 0 := by
        rw [withDensity_apply _ (hφ (measurableSet_singleton 0))]
        exact setLIntegral_eq_zero (hφ (measurableSet_singleton 0)) fun _ hx ↦ hx
      have h3 : (volume.withDensity φ) M_t = 0 := by
        rw [withDensity_apply _ (hφ (measurableSet_singleton ⊤))]
        refine setLIntegral_measure_zero _ _ ?_
        have := ae_iff.mp hφ_fin
        convert this using 2; ext x; simp
      exact measure_union_null (measure_union_null h1 h2) h3
    have hu_Mbad_null : volume (u ⁻¹' Mbad ∩ Ioo (0 : ℝ) 1) = 0 := by
      rw [← Measure.restrict_apply' measurableSet_Ioo,
          ← Measure.map_apply_of_aemeasurable hu_aem hMbad_m, hpush, hMbad_null]
    set N_u : Set ℝ := toMeasurable volume {t ∈ Ioo (0 : ℝ) 1 |
      ¬ DifferentiableWithinAt ℝ u (Ioo 0 1) t}
    have hNu_zero : volume N_u = 0 := by
      rw [measure_toMeasurable]
      have h := ae_iff.mp hNu_ae
      rw [Measure.restrict_apply' measurableSet_Ioo] at h
      convert h using 2; ext t; simp [and_comm]
    set N_bad : Set ℝ := toMeasurable volume (u ⁻¹' Mbad ∩ Ioo (0 : ℝ) 1)
    have hNbad_zero : volume N_bad = 0 := by rw [measure_toMeasurable]; exact hu_Mbad_null
    refine ⟨F, u, N_u ∪ N_bad, hu_mono,
      (measurableSet_toMeasurable volume _).union (measurableSet_toMeasurable volume _),
      measure_union_null hNu_zero hNbad_zero, fun t ⟨ht, htN⟩ ↦ ?_⟩
    have ht_diff : DifferentiableAt ℝ u t := by
      have hdw : DifferentiableWithinAt ℝ u (Ioo 0 1) t := by
        by_contra hc; exact htN (Or.inl (subset_toMeasurable volume _ ⟨ht, hc⟩))
      exact hdw.differentiableAt (isOpen_Ioo.mem_nhds ht)
    have ht_good : u t ∉ Mbad := fun hm ↦ htN (Or.inr (subset_toMeasurable volume _ ⟨hm, ht⟩))
    have hF_d : HasDerivAt F (φ (u t)).toReal (u t) := by
      by_contra hc; exact ht_good (Or.inl (Or.inl (subset_toMeasurable volume _ hc)))
    have hpos : 0 < φ (u t) := pos_iff_ne_zero.mpr fun h0 ↦ ht_good (Or.inl (Or.inr h0))
    have hfin : φ (u t) < ⊤ := lt_top_iff_ne_top.mpr fun ht' ↦ ht_good (Or.inr ht')
    have hcomp : HasDerivAt (F ∘ u) ((φ (u t)).toReal * deriv u t) t :=
      hF_d.comp t ht_diff.hasDerivAt
    have hid : HasDerivAt (F ∘ u) 1 t := (hasDerivAt_id t).congr_of_eventuallyEq
        (by filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact hFu s hs)
    have hprod : (φ (u t)).toReal * deriv u t = 1 := hcomp.unique hid
    have hdu : deriv u t = ((φ (u t)).toReal)⁻¹ :=
      eq_inv_of_mul_eq_one_right (mul_comm (φ (u t)).toReal (deriv u t) ▸ hprod)
    exact ⟨hdu ▸ ht_diff.hasDerivAt, hpos, hfin⟩
  obtain ⟨F, u, N₁, hu_mono, hN₁_m, hN₁_zero, hN₁⟩ := hquantile f₁ hf₁_m hf₁_one
  obtain ⟨G, v, N₂, hv_mono, hN₂_m, hN₂_zero, hN₂⟩ := hquantile g₁ hg₁_m hg₁_one
  set s : Set ℝ := Ioo (0 : ℝ) 1 \ (N₁ ∪ N₂)
  have hs_m : MeasurableSet s := measurableSet_Ioo.diff (hN₁_m.union hN₂_m)
  have hs_vol : volume s = 1 := by
    rw [measure_sdiff_null (measure_union_null hN₁_zero hN₂_zero),
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
  let w : ℝ → ℝ := fun t ↦ (1 - lam) * u t + lam * v t
  let w' : ℝ → ℝ := fun t ↦ (1 - lam) * ((f₁ (u t)).toReal)⁻¹ + lam * ((g₁ (v t)).toReal)⁻¹
  have hw_mono : MonotoneOn w s := fun a ha b hb hab ↦
    add_le_add (mul_le_mul_of_nonneg_left (hu_mono ha.1 hb.1 hab) h1lam.le)
      (mul_le_mul_of_nonneg_left (hv_mono ha.1 hb.1 hab) hlam0.le)
  have hw_deriv : ∀ t ∈ s, HasDerivWithinAt w (w' t) s t := fun t ht ↦ by
    have hu_d := (hN₁ t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩).1
    have hv_d := (hN₂ t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩).1
    exact ((hu_d.const_mul (1 - lam)).add (hv_d.const_mul lam)).hasDerivWithinAt
  have hcov := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn hs_m hw_deriv hw_mono h
  calc pMean (bblExp 1 p) lam (ENNReal.ofReal A) (ENNReal.ofReal B)
      = ∫⁻ _t in s, pMean (bblExp 1 p) lam (ENNReal.ofReal A) (ENNReal.ofReal B) := by
        rw [setLIntegral_const, hs_vol, mul_one]
    _ ≤ ∫⁻ t in s, ENNReal.ofReal (w' t) * h (w t) := by
        refine setLIntegral_mono_ae' hs_m (Eventually.of_forall fun t ht ↦ ?_)
        have hf_t := hN₁ t ⟨ht.1, fun h ↦ ht.2 (Or.inl h)⟩
        have hg_t := hN₂ t ⟨ht.1, fun h ↦ ht.2 (Or.inr h)⟩
        set α : ℝ := (f₁ (u t)).toReal
        set β : ℝ := (g₁ (v t)).toReal
        have hα : 0 < α := ENNReal.toReal_pos hf_t.2.1.ne' hf_t.2.2.ne
        have hβ : 0 < β := ENNReal.toReal_pos hg_t.2.1.ne' hg_t.2.2.ne
        have hf_eq : f (u t) = ENNReal.ofReal (A * α) := by
          rw [ENNReal.ofReal_mul hA.le, ENNReal.ofReal_toReal hf_t.2.2.ne]
          dsimp [f₁]; rw [← mul_assoc, ← ENNReal.ofReal_mul hA.le, mul_inv_cancel₀ hA.ne',
            ENNReal.ofReal_one, one_mul]
        have hg_eq : g (v t) = ENNReal.ofReal (B * β) := by
          rw [ENNReal.ofReal_mul hB.le, ENNReal.ofReal_toReal hg_t.2.2.ne]
          dsimp [g₁]; rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le, mul_inv_cancel₀ hB.ne',
            ENNReal.ofReal_one, one_mul]
        have hw'_eq : w' t = (1 - lam) / α + lam / β := by
          dsimp [w', α, β]; simp only [div_eq_mul_inv]
        calc pMean (bblExp 1 p) lam (ENNReal.ofReal A) (ENNReal.ofReal B)
            ≤ pMean p lam (ENNReal.ofReal (A * α)) (ENNReal.ofReal (B * β)) *
                ENNReal.ofReal ((1 - lam) / α + lam / β) :=
              pMean_holder_gardner hp hlam0 hlam1 hA hB hα hβ
          _ = ENNReal.ofReal (w' t) * pMean p lam (f (u t)) (g (v t)) := by
              rw [hw'_eq, mul_comm, hf_eq, hg_eq]
          _ ≤ ENNReal.ofReal (w' t) * h (w t) := mul_le_mul_right (hpt (u t) (v t)
                (hf_eq ▸ ENNReal.ofReal_pos.mpr (mul_pos hA hα))
                (hg_eq ▸ ENNReal.ofReal_pos.mpr (mul_pos hB hβ))) _
    _ = ∫⁻ z in w '' s, h z := hcov.symm
    _ ≤ ∫⁻ z : ℝ, h z := setLIntegral_le_lintegral _ _

private lemma tendsto_pMean_of_ne_zero (q : EReal) {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {as bs : ℕ → ℝ≥0∞} {a b : ℝ≥0∞}
    (ha : Tendsto as atTop (𝓝 a)) (hb : Tendsto bs atTop (𝓝 b))
    (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (has0 : ∀ k, as k ≠ 0) (hbs0 : ∀ k, bs k ≠ 0) :
    Tendsto (fun k ↦ pMean q lam (as k) (bs k)) atTop (𝓝 (pMean q lam a b)) := by
  have h1lam : 0 < 1 - lam := sub_pos.mpr hlam1
  induction q with
  | bot => simp only [pMean_bot]; exact ha.min hb
  | top =>
    have heq : (fun k ↦ pMean ⊤ lam (as k) (bs k)) = fun k ↦ max (as k) (bs k) :=
      funext fun k ↦ pMean_top_of_ne_zero (has0 k) (hbs0 k)
    rw [heq, pMean_top_of_ne_zero ha0 hb0]; exact ha.max hb
  | coe r =>
    by_cases hr0 : r = 0
    · subst hr0
      simp_rw [pMean_zero_exp hlam0 hlam1]
      have h1 := ((ENNReal.continuous_rpow_const (y := 1 - lam)).tendsto a).comp ha
      have h2 := ((ENNReal.continuous_rpow_const (y := lam)).tendsto b).comp hb
      refine ENNReal.Tendsto.mul h1 (Or.inl ?_) h2 (Or.inl ?_)
      · intro h0; rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h, _⟩ | ⟨_, hneg⟩
        · exact ha0 h
        · linarith
      · intro h0; rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨h, _⟩ | ⟨_, hneg⟩
        · exact hb0 h
        · linarith
    · have heq : (fun k ↦ pMean (r : EReal) lam (as k) (bs k)) = fun k ↦
          (ENNReal.ofReal (1 - lam) * as k ^ r + ENNReal.ofReal lam * bs k ^ r) ^ (1 / r) :=
        funext fun k ↦ pMean_real_of_ne_zero hr0 (has0 k) (hbs0 k)
      rw [heq, pMean_real_of_ne_zero hr0 ha0 hb0]
      have h1 := ((ENNReal.continuous_rpow_const (y := r)).tendsto a).comp ha
      have h2 := ((ENNReal.continuous_rpow_const (y := r)).tendsto b).comp hb
      have hc1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (1 - lam)) h1
        (Or.inr ENNReal.ofReal_ne_top)
      have hc2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal lam) h2
        (Or.inr ENNReal.ofReal_ne_top)
      exact ((ENNReal.continuous_rpow_const (y := 1 / r)).tendsto _).comp (hc1.add hc2)

/-- **Unconditional 1D Borell–Brascamp–Lieb Inequality** on `(ℝ, volume)` for ALL
`p ∈ [-1, +∞]`, ALL `lam ∈ (0, 1)`, and ALL measurable `f, g, h : ℝ → ℝ≥0∞`
(zero `C¹`, continuity, positivity, compact-support, or finite-integral assumptions).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (1D Borell–Brascamp–Lieb inequality)"]
theorem borell_brascamp_lieb_1d {p : EReal} (hp : ((-1 : ℝ) : EReal) ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : ℝ → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hpt : ∀ x y : ℝ, 0 < f x → 0 < g y →
      pMean p lam (f x) (g y) ≤ h ((1 - lam) * x + lam * y)) :
    pMean (bblExp 1 p) lam (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  by_cases hf0 : ∫⁻ x, f x = 0
  · rw [hf0, pMean_zero_left]; exact bot_le
  by_cases hg0 : ∫⁻ y, g y = 0
  · rw [hg0, pMean_zero_right]; exact bot_le
  let fk : ℕ → ℝ → ℝ≥0∞ := fun k x ↦ (Icc (-(k : ℝ)) k).indicator (fun x ↦ min (f x) k) x
  let gk : ℕ → ℝ → ℝ≥0∞ := fun k y ↦ (Icc (-(k : ℝ)) k).indicator (fun y ↦ min (g y) k) y
  have hfk_m : ∀ k, Measurable (fk k) := fun k ↦
    (hf.min measurable_const).indicator measurableSet_Icc
  have hgk_m : ∀ k, Measurable (gk k) := fun k ↦
    (hg.min measurable_const).indicator measurableSet_Icc
  have hfk_mono : Monotone fk := fun m n hmn x ↦ by
    dsimp [fk]
    by_cases hxm : x ∈ Icc (-(m : ℝ)) m
    · have hxn : x ∈ Icc (-(n : ℝ)) n := ⟨by linarith [hxm.1, (Nat.cast_le (α := ℝ)).mpr hmn],
         hxm.2.trans ((Nat.cast_le (α := ℝ)).mpr hmn)⟩
      simp [hxm, hxn, min_le_min_left _ ((Nat.cast_le (α := ℝ≥0∞)).mpr hmn)]
    · simp [hxm]
  have hgk_mono : Monotone gk := fun m n hmn y ↦ by
    dsimp [gk]
    by_cases hym : y ∈ Icc (-(m : ℝ)) m
    · have hyn : y ∈ Icc (-(n : ℝ)) n := ⟨by linarith [hym.1, (Nat.cast_le (α := ℝ)).mpr hmn],
         hym.2.trans ((Nat.cast_le (α := ℝ)).mpr hmn)⟩
      simp [hym, hyn, min_le_min_left _ ((Nat.cast_le (α := ℝ≥0∞)).mpr hmn)]
    · simp [hym]
  have hsup_pt : ∀ (φ : ℝ → ℝ≥0∞) (x : ℝ),
      ⨆ k : ℕ, (Icc (-(k : ℝ)) k).indicator (fun u ↦ min (φ u) k) x = φ x := fun φ x ↦ by
    refine le_antisymm (iSup_le fun k ↦ by by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx]) ?_
    refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    obtain ⟨k₁, hk₁⟩ := ENNReal.exists_nat_gt (lt_of_lt_of_le hr le_top).ne
    set k := max k₁ (Nat.ceil |x|)
    refine le_iSup_of_le k ?_
    have hxk : x ∈ Icc (-(k : ℝ)) k :=
      abs_le.mp ((Nat.le_ceil |x|).trans (by exact_mod_cast le_max_right k₁ (Nat.ceil |x|)))
    have hkr : r ≤ (k : ℝ≥0∞) := hk₁.le.trans (by exact_mod_cast le_max_left k₁ (Nat.ceil |x|))
    simp [hxk, le_min hr.le hkr]
  have hIf_sup : ⨆ k, ∫⁻ x, fk k x = ∫⁻ x, f x := by
    rw [← lintegral_iSup hfk_m hfk_mono]; exact lintegral_congr (hsup_pt f)
  have hIg_sup : ⨆ k, ∫⁻ y, gk k y = ∫⁻ y, g y := by
    rw [← lintegral_iSup hgk_m hgk_mono]; exact lintegral_congr (hsup_pt g)
  have hIf_lim : Tendsto (fun k ↦ ∫⁻ x, fk k x) atTop (𝓝 (∫⁻ x, f x)) :=
    hIf_sup ▸ tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hfk_mono hmn)
  have hIg_lim : Tendsto (fun k ↦ ∫⁻ y, gk k y) atTop (𝓝 (∫⁻ y, g y)) :=
    hIg_sup ▸ tendsto_atTop_iSup fun m n hmn ↦ lintegral_mono (hgk_mono hmn)
  have hfk_fin : ∀ k, ∫⁻ x, fk k x < ⊤ := fun k ↦ by
    have hle : ∫⁻ x, fk k x ≤ ∫⁻ _x in Icc (-(k : ℝ)) k, (k : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Icc]
      exact lintegral_mono fun x ↦ by
        dsimp [fk]; by_cases hx : x ∈ Icc (-(k : ℝ)) k <;> simp [hx]
    rw [setLIntegral_const, Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top k))
      ENNReal.ofReal_lt_top)
  have hgk_fin : ∀ k, ∫⁻ y, gk k y < ⊤ := fun k ↦ by
    have hle : ∫⁻ y, gk k y ≤ ∫⁻ _y in Icc (-(k : ℝ)) k, (k : ℝ≥0∞) := by
      rw [← lintegral_indicator measurableSet_Icc]
      exact lintegral_mono fun y ↦ by
        dsimp [gk]; by_cases hy : y ∈ Icc (-(k : ℝ)) k <;> simp [hy]
    rw [setLIntegral_const, Real.volume_Icc] at hle
    exact lt_of_le_of_lt hle (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr (ENNReal.natCast_ne_top k))
      ENNReal.ofReal_lt_top)
  obtain ⟨k₀, hk₀⟩ := eventually_atTop.mp <|
    (hIf_lim.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hf0))).and
    (hIg_lim.eventually (lt_mem_nhds (pos_iff_ne_zero.mpr hg0)))
  have htend := tendsto_pMean_of_ne_zero (bblExp 1 p) hlam0 hlam1
    (hIf_lim.comp (tendsto_add_atTop_nat k₀)) (hIg_lim.comp (tendsto_add_atTop_nat k₀))
    hf0 hg0 (fun k ↦ (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).1.ne')
    (fun k ↦ (hk₀ (k + k₀) (Nat.le_add_left k₀ k)).2.ne')
  refine le_of_tendsto htend (Eventually.of_forall fun k ↦ ?_)
  set m := k + k₀
  have hfp := (hk₀ m (Nat.le_add_left k₀ k)).1
  have hgp := (hk₀ m (Nat.le_add_left k₀ k)).2
  have hAm := hfk_fin m
  have hBm := hgk_fin m
  have h1 := borell_brascamp_lieb_1d_unit hp hlam0 hlam1 (hfk_m m) (hgk_m m) hh
    (ENNReal.toReal_pos hfp.ne' hAm.ne) (ENNReal.toReal_pos hgp.ne' hBm.ne)
    (ENNReal.ofReal_toReal hAm.ne).symm (ENNReal.ofReal_toReal hBm.ne).symm
    (fun x y hx hy ↦ by
      have hfx : fk m x ≤ f x := by
        dsimp [fk]; by_cases hxm : x ∈ Icc (-(m : ℝ)) m <;> simp [hxm]
      have hgy : gk m y ≤ g y := by
        dsimp [gk]; by_cases hym : y ∈ Icc (-(m : ℝ)) m <;> simp [hym]
      exact (pMean_mono_args p hlam0 hlam1 hfx hgy).trans
        (hpt x y (lt_of_lt_of_le hx hfx) (lt_of_lt_of_le hy hgy)))
  rwa [ENNReal.ofReal_toReal hAm.ne, ENNReal.ofReal_toReal hBm.ne] at h1

/-! ### Part 3: Unconditional `d`-D Borell–Brascamp–Lieb on Any `(E, μ)` -/

/-- **`d`-Dimensional Borell–Brascamp–Lieb Inequality** on `(Fin d → ℝ, volume)` for ALL `d : ℕ`,
ALL `p ≥ -1 / d` (`EReal`, including `p = ⊤`), ALL `lam ∈ (0, 1)`, and ALL measurable
`f, g, h : (Fin d → ℝ) → ℝ≥0∞`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Borell–Brascamp–Lieb inequality in ℝ^d)"]
theorem borell_brascamp_lieb_pi : ∀ (d : ℕ) {p : EReal}
    (_ : if d = 0 then True else ((-1 / (d : ℝ) : ℝ) : EReal) ≤ p)
    {lam : ℝ} (_ : 0 < lam) (_ : lam < 1)
    {f g h : (Fin d → ℝ) → ℝ≥0∞} (_ : Measurable f) (_ : Measurable g) (_ : Measurable h),
    (∀ x y, 0 < f x → 0 < g y → pMean p lam (f x) (g y) ≤ h ((1 - lam) • x + lam • y)) →
    pMean (bblExp d p) lam (∫⁻ x, f x) (∫⁻ y, g y) ≤ ∫⁻ z, h z
  | 0, p, _, lam, hlam0, hlam1, f, g, h, _, _, _, hpt => by
    have hvol : (volume : Measure (Fin 0 → ℝ)) univ = 1 := by
      change (Measure.pi fun _ : Fin 0 ↦ (volume : Measure ℝ)) univ = 1
      rw [Measure.pi_univ]; simp
    have hl : ∀ φ : (Fin 0 → ℝ) → ℝ≥0∞, ∫⁻ x, φ x = φ 0 := fun φ ↦ by
      have : φ = fun _ ↦ φ 0 := funext fun x ↦ congrArg φ (Subsingleton.elim x 0)
      rw [this, lintegral_const, hvol, mul_one]
    rw [bblExp_zero_dim, hl f, hl g, hl h]
    by_cases h0 : f 0 = 0
    · rw [h0, pMean_zero_left]; exact bot_le
    by_cases h1 : g 0 = 0
    · rw [h1, pMean_zero_right]; exact bot_le
    simpa [Subsingleton.elim ((1 - lam) • (0 : Fin 0 → ℝ) + lam • 0) 0] using
      hpt 0 0 (pos_iff_ne_zero.mpr h0) (pos_iff_ne_zero.mpr h1)
  | d + 1, p, hp, lam, hlam0, hlam1, f, g, h, hf, hg, hh, hpt => by
    have hp_ge : ((-1 / ((d + 1 : ℕ) : ℝ) : ℝ) : EReal) ≤ p := by
      simpa [Nat.succ_ne_zero] using hp
    have hp1 : ((-1 : ℝ) : EReal) ≤ p := le_trans (by
      rw [EReal.coe_le_coe_iff, le_div_iff₀ (by positivity : (0 : ℝ) < ((d + 1 : ℕ) : ℝ))]
      push_cast; linarith [Nat.cast_nonneg (α := ℝ) d]) hp_ge
    have hp_d : if d = 0 then True else ((-1 / (d : ℝ) : ℝ) : EReal) ≤ p := by
      cases d with
      | zero => trivial
      | succ k =>
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        refine le_trans ?_ hp_ge
        rw [EReal.coe_le_coe_iff, div_le_div_iff₀ (by positivity : (0 : ℝ) < ((k + 1 : ℕ) : ℝ))
              (by positivity : (0 : ℝ) < ((k + 2 : ℕ) : ℝ))]
        push_cast; linarith
    have hbd_ge : ((-1 : ℝ) : EReal) ≤ bblExp d p := by
      cases d with
      | zero => simpa using hp1
      | succ k =>
        have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have hk1 : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
        induction p with
        | bot => exact absurd hp_ge (not_le_of_gt (EReal.bot_lt_coe _))
        | top =>
          rw [bblExp_top (Nat.succ_ne_zero k), EReal.coe_le_coe_iff]
          linarith [div_nonneg zero_le_one hk.le]
        | coe r =>
          have hr : -1 / ((k + 2 : ℕ) : ℝ) ≤ r := EReal.coe_le_coe_iff.mp hp_ge
          have hden : 0 < 1 + ((k + 1 : ℕ) : ℝ) * r := by
            have hmul := mul_le_mul_of_nonneg_left hr hk.le
            have hlt : -1 < -((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
              rw [lt_div_iff₀ hk1]; push_cast; linarith
            have heq : ((k + 1 : ℕ) : ℝ) * (-1 / ((k + 2 : ℕ) : ℝ)) =
                -((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by ring
            linarith
          rw [bblExp_coe (Nat.succ_ne_zero k), ite_eq_right (not_le.mpr hden), EReal.coe_le_coe_iff,
              le_div_iff₀ hden]
          have hmul := mul_le_mul_of_nonneg_left hr hk1.le
          have heq : ((k + 2 : ℕ) : ℝ) * (-1 / ((k + 2 : ℕ) : ℝ)) = -1 := by field_simp [hk1.ne']
          push_cast at hmul heq ⊢; linarith
    have hsem : bblExp 1 (bblExp d p) = bblExp (d + 1) p :=
      bblExp_one_comp d (by simpa [Nat.cast_add, Nat.cast_one] using hp_ge)
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    have hmp : MeasurePreserving e volume (volume.prod volume) :=
      volume_preserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ ℝ) 0
    let F : ℝ → ℝ≥0∞ := fun x₀ ↦ ∫⁻ x', f (Fin.cons x₀ x')
    let G : ℝ → ℝ≥0∞ := fun y₀ ↦ ∫⁻ y', g (Fin.cons y₀ y')
    let H : ℝ → ℝ≥0∞ := fun z₀ ↦ ∫⁻ z', h (Fin.cons z₀ z')
    have hcons : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        Measurable (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x')) := fun φ hφ ↦ by
      have heq : (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x')) = φ ∘ e.symm :=
        funext fun ⟨x₀, x'⟩ ↦ by
          change φ (Fin.cons x₀ x') = φ (e.symm (x₀, x'))
          congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      rw [heq]; exact hφ.comp e.symm.measurable
    have hF_m : Measurable F := (hcons f hf).lintegral_prod_right'
    have hG_m : Measurable G := (hcons g hg).lintegral_prod_right'
    have hH_m : Measurable H := (hcons h hh).lintegral_prod_right'
    have hton : ∀ φ : (Fin (d + 1) → ℝ) → ℝ≥0∞, Measurable φ →
        ∫⁻ x, φ x = ∫⁻ x₀ : ℝ, ∫⁻ x' : Fin d → ℝ, φ (Fin.cons x₀ x') := fun φ hφ ↦ by
      have hcomp : ∫⁻ p : ℝ × (Fin d → ℝ), φ (e.symm p) ∂(volume.prod volume) =
          ∫⁻ x : Fin (d + 1) → ℝ, φ x ∂volume := by
        have hm := hmp.lintegral_comp_emb e.measurableEmbedding (φ ∘ e.symm)
        simpa [Function.comp_def] using hm.symm
      have heq_p : (fun p : ℝ × (Fin d → ℝ) ↦ φ (e.symm p)) =
          Function.uncurry (fun x₀ x' ↦ φ (Fin.cons x₀ x')) := funext fun ⟨x₀, x'⟩ ↦ by
          change φ (e.symm (x₀, x')) = φ (Fin.cons x₀ x')
          congr 1; ext i; refine Fin.cases ?_ ?_ i <;> simp [e]
      rw [← hcomp, heq_p]
      exact lintegral_prod (Function.uncurry fun x₀ x' ↦ φ (Fin.cons x₀ x'))
        (hcons φ hφ).aemeasurable
    rw [hton f hf, hton g hg, hton h hh, ← hsem]
    exact borell_brascamp_lieb_1d hbd_ge hlam0 hlam1 hF_m hG_m hH_m (fun x₀ y₀ _ _ ↦
      borell_brascamp_lieb_pi d hp_d hlam0 hlam1
        ((hcons f hf).comp (measurable_const.prodMk measurable_id))
        ((hcons g hg).comp (measurable_const.prodMk measurable_id))
        ((hcons h hh).comp (measurable_const.prodMk measurable_id))
        (fun x' y' hx' hy' ↦ by
          have heq : (1 - lam) • Fin.cons x₀ x' + lam • Fin.cons y₀ y' =
              Fin.cons ((1 - lam) * x₀ + lam * y₀) ((1 - lam) • x' + lam • y') := by
            ext i; refine Fin.cases ?_ ?_ i <;> simp
          exact heq ▸ hpt (Fin.cons x₀ x') (Fin.cons y₀ y') hx' hy'))

private lemma addHaar_map_equivFun_eq_smul {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    let e := (Module.finBasis ℝ E).equivFun
    ∃ c : ℝ≥0, 0 < c ∧ Measure.map e μ = c • volume := by
  intro e
  have hCe : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hCes : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  have : (Measure.map e μ).IsAddHaarMeasure :=
    (e : E ≃+ (Fin (Module.finrank ℝ E) → ℝ)).isAddHaarMeasure_map μ hCe hCes
  exact ⟨Measure.addHaarScalarFactor (Measure.map e μ) volume,
    Measure.addHaarScalarFactor_pos_of_isAddHaarMeasure _ _,
    Measure.isAddLeftInvariant_eq_smul_of_regular (Measure.map e μ) volume⟩

/-- **General Borell–Brascamp–Lieb Inequality (1975/1976)** on ANY finite-dimensional real
normed space `E` and ANY additive Haar measure `μ`, for ALL `p ≥ -1 / dim E` (`EReal`,
including `p = ⊤`), ALL `lam ∈ (0, 1)`, and ALL measurable `f, g, h : E → ℝ≥0∞`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (General Borell–Brascamp–Lieb inequality)"]
theorem borell_brascamp_lieb {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {p : EReal}
    (hp : if Module.finrank ℝ E = 0 then True
      else ((-1 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) ≤ p)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hpt : ∀ x y : E, 0 < f x → 0 < g y →
      pMean p lam (f x) (g y) ≤ h ((1 - lam) • x + lam • y)) :
    pMean (bblExp (Module.finrank ℝ E) p) lam (∫⁻ x, f x ∂μ) (∫⁻ y, g y ∂μ) ≤
      ∫⁻ z, h z ∂μ := by
  let e := (Module.finBasis ℝ E).equivFun
  have hCe : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have hCes : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  obtain ⟨c, _, hc_eq⟩ := addHaar_map_equivFun_eq_smul μ
  have htr : ∀ φ : E → ℝ≥0∞, Measurable φ →
      ∫⁻ x, φ x ∂μ = (c : ℝ≥0∞) * ∫⁻ u, φ (e.symm u) ∂volume := fun φ hφ ↦ by
    have hmap : ∫⁻ x, φ x ∂μ = ∫⁻ u, φ (e.symm u) ∂(Measure.map e μ) := by
      have hm := lintegral_map (μ := μ) (hφ.comp hCes.measurable) hCe.measurable
      simpa [Function.comp_def] using hm.symm
    rw [hmap, hc_eq, lintegral_smul_measure]; rfl
  rw [htr f hf, htr g hg, htr h hh, pMean_mul_left _ hlam0 hlam1 ENNReal.coe_ne_top]
  exact mul_le_mul_right (borell_brascamp_lieb_pi (Module.finrank ℝ E) hp hlam0 hlam1
    (hf.comp hCes.measurable) (hg.comp hCes.measurable) (hh.comp hCes.measurable)
    fun u v hu hv ↦ by
      simp only [Function.comp_apply]
      have heq : e.symm ((1 - lam) • u + lam • v) =
          (1 - lam) • e.symm u + lam • e.symm v := by simp [map_add, map_smul]
      rw [heq]; exact hpt (e.symm u) (e.symm v) hu hv) _

/-! ### Part 4: Exact Recoveries (`p = 0`, `p = +∞`) & Borell Marginal `κ`-Concavity -/

/-- **Exact Recovery of Prékopa–Leindler** as the `p = 0` specialization of
`borell_brascamp_lieb`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Prékopa–Leindler as p = 0 Borell–Brascamp–Lieb)"]
theorem prekopa_leindler_of_bbl {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {f g h : E → ℝ≥0∞} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (hpt : ∀ x y : E, f x ^ (1 - lam) * g y ^ lam ≤ h ((1 - lam) • x + lam • y)) :
    (∫⁻ x, f x ∂μ) ^ (1 - lam) * (∫⁻ y, g y ∂μ) ^ lam ≤ ∫⁻ z, h z ∂μ := by
  have hp : if Module.finrank ℝ E = 0 then True
      else ((-1 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) ≤ ((0 : ℝ) : EReal) := by
    by_cases hd : Module.finrank ℝ E = 0
    · simp [hd]
    · simp only [hd, ↓reduceIte, EReal.coe_le_coe_iff]
      exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (Nat.cast_nonneg _)
  have hbbl := borell_brascamp_lieb μ hp hlam0 hlam1 hf hg hh fun x y _ _ ↦ by
    rw [pMean_zero_exp hlam0 hlam1]; exact hpt x y
  rwa [bblExp_zero_exp, pMean_zero_exp hlam0 hlam1] at hbbl

/-- **Exact Recovery of Brunn–Minkowski** (for compact sets) as the `p = +∞` specialization of
`borell_brascamp_lieb` (`bblExp d ⊤ = 1 / d`). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 4 (Brunn–Minkowski as p = +∞ Borell–Brascamp–Lieb)"]
theorem brunn_minkowski_of_bbl_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [μ.IsAddHaarMeasure]
    (hd : 0 < Module.finrank ℝ E)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hK0 : μ K ≠ 0) (hL0 : μ L ≠ 0) :
    (ENNReal.ofReal (1 - lam) * μ K ^ (1 / (Module.finrank ℝ E : ℝ)) +
     ENNReal.ofReal lam * μ L ^ (1 / (Module.finrank ℝ E : ℝ))) ^ (Module.finrank ℝ E : ℝ) ≤
      μ ((1 - lam) • K + lam • L) := by
  have hsum_c : IsCompact ((1 - lam) • K + lam • L) := (hK.smul (1 - lam)).add (hL.smul lam)
  have hp : if Module.finrank ℝ E = 0 then True
      else ((-1 / (Module.finrank ℝ E : ℝ) : ℝ) : EReal) ≤ ⊤ := by simp
  have hbbl := borell_brascamp_lieb μ hp hlam0 hlam1
    (measurable_const.indicator hK.isClosed.measurableSet)
    (measurable_const.indicator hL.isClosed.measurableSet)
    (measurable_const.indicator hsum_c.isClosed.measurableSet)
    (f := K.indicator fun _ ↦ (1 : ℝ≥0∞))
    (g := L.indicator fun _ ↦ (1 : ℝ≥0∞))
    (h := ((1 - lam) • K + lam • L).indicator fun _ ↦ (1 : ℝ≥0∞))
    fun x y hx hy ↦ by
      have hxK : x ∈ K := by by_contra h; simp [h] at hx
      have hyL : y ∈ L := by by_contra h; simp [h] at hy
      have hz : (1 - lam) • x + lam • y ∈ (1 - lam) • K + lam • L :=
        ⟨_, ⟨x, hxK, rfl⟩, _, ⟨y, hyL, rfl⟩, rfl⟩
      simp [hxK, hyL, hz, pMean_top_of_ne_zero one_ne_zero one_ne_zero]
  have hd_pos : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr hd
  rw [bblExp_top hd.ne', lintegral_indicator hK.isClosed.measurableSet,
      lintegral_indicator hL.isClosed.measurableSet,
      lintegral_indicator hsum_c.isClosed.measurableSet,
      setLIntegral_one, setLIntegral_one, setLIntegral_one,
      pMean_real_of_ne_zero (div_pos one_pos hd_pos).ne' hK0 hL0, one_div_one_div] at hbbl
  exact hbbl

/-- **Borell's (1975) Marginal `κ`-Concavity Theorem**: if `φ : E × F → ℝ≥0∞` is measurable and
`p`-concave on `E × F` (`p ≥ -1 / dim F`), then `x ↦ ∫⁻ y, φ (x, y) ∂ν` is
`bblExp (dim F) p`-concave on `E` (strictly generalizing Prékopa's marginal log-concavity
to heavy-tailed Student-`t` and Cauchy densities). Ref: [brezis2011]. -/
@[main_result, cite brezis2011 "Chapter 4 (Borell marginal concavity theorem)",
  nolint unusedArguments]
theorem borell_marginal_concave {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (ν : Measure F) [ν.IsAddHaarMeasure]
    {p : EReal}
    (hp : if Module.finrank ℝ F = 0 then True
      else ((-1 / (Module.finrank ℝ F : ℝ) : ℝ) : EReal) ≤ p)
    {φ : E × F → ℝ≥0∞} (hφ : Measurable φ)
    (hconc : ∀ (x₁ x₂ : E) (y₁ y₂ : F) (lam : ℝ), 0 < lam → lam < 1 →
      0 < φ (x₁, y₁) → 0 < φ (x₂, y₂) →
      pMean p lam (φ (x₁, y₁)) (φ (x₂, y₂)) ≤
        φ ((1 - lam) • x₁ + lam • x₂, (1 - lam) • y₁ + lam • y₂))
    {x₁ x₂ : E} {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1) :
    pMean (bblExp (Module.finrank ℝ F) p) lam
      (∫⁻ y, φ (x₁, y) ∂ν) (∫⁻ y, φ (x₂, y) ∂ν) ≤
      ∫⁻ y, φ ((1 - lam) • x₁ + lam • x₂, y) ∂ν :=
  borell_brascamp_lieb ν hp hlam0 hlam1
    (hφ.comp (measurable_const.prodMk measurable_id))
    (hφ.comp (measurable_const.prodMk measurable_id))
    (hφ.comp (measurable_const.prodMk measurable_id))
    (fun y₁ y₂ hy₁ hy₂ ↦ hconc x₁ x₂ y₁ y₂ lam hlam0 hlam1 hy₁ hy₂)

end OptimizationDynamics.Foundations.MeasureTheory.BorellBrascampLieb
