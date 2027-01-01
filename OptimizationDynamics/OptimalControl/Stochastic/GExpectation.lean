/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance

/-! # Sublinear `G`-Expectation, `G`-Normal Distribution, and `G`-Heat / BSB Equations

Formalizes Peng's sublinear expectation theory, `G`-normal distribution, and nonlinear
`G`-heat / Black–Scholes–Barenblatt (BSB) equations ([karatzasshreve1991]; [follmer1988];
[nutz2021]; Peng 2007/2019; Denis–Hu–Peng 2011 — *note: `peng2007`, `peng2019`, and
`denishupeng2011` are not yet in `docs/references.bib`*):

1. **Sublinear expectation axioms & dual representation:**
   - `SublinearExpectation Ω`: monotonicity, constant preservation, subadditivity, positive
     homogeneity.
   - `lowerE`, `lowerE_le_upperE`, `add_const`, `zero_uncertainty_add`, `abs_sub_le`,
     `cauchy_schwarz_sublinear`.
   - `dualSublinearExpectation`: exact canonical `SublinearExpectation` built from any nonempty
     bounded family of linear expectations `𝒬` via `E_𝒬[X] = sSup {Q X | Q ∈ 𝒬}`.
2. **The `G`-function & `G`-heat / BSB PDE characterization:**
   - `gFun σ_lo σ_hi a := (1/2) * (σ_hi² * max a 0 - σ_lo² * max (-a) 0)`.
   - `gFun_eq_sup`, `gFun_mono`, `gFun_pos_homog`, `gFun_subadd`, `gFun_convex`,
     `gFun_lipschitz`, `gFun_elliptic_bounds`.
   - `gHeat_convex_collapse`, `gHeat_concave_collapse`, `gHeat_ge_single_vol`.
   - `bsbStep` & `bsbStep_mono` (exact CFL monotonicity `λ * σ_hi² ≤ 1`).
3. **`G`-normal distribution `𝒩(0, [σ_lo², σ_hi²])` & exact moments:**
   - `gNormalE σ_lo σ_hi φ := sSup {∫ x, φ x ∂gaussianReal 0 ⟨σ², _⟩ | σ ∈ [σ_lo, σ_hi]}`.
   - `gNormal_mean_zero_certain`, `gNormal_upper_variance`, `gNormal_lower_variance`,
     `gNormal_fourth_moment_eq`, `gNormal_scaling`.
4. **Sharp counterexamples (failure of additivity & single-volatility pricing):**
   - `gNormal_strict_gap`: lower variance `1 < 4` upper variance at `σ_lo = 1, σ_hi = 2`.
   - `gNormal_failure_of_additivity`: `ℰ[x² + (-x²)] = 0 < 3 = ℰ[x²] + ℰ[-x²]`.
   - `no_single_volatility_prices_both`: no single `σ ∈ [1, 2]` simultaneously prices `x²`
     and `-x²`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.GExpectation

/-! ### 1. Sublinear expectation axioms & dual representation (Peng Ch. 1) -/

/-- Peng's axiomatic sublinear expectation on real-valued random variables `Ω → ℝ`. -/
structure SublinearExpectation (Ω : Type*) where
  /-- Upper expectation operator `ℰ : (Ω → ℝ) → ℝ`. -/
  E : (Ω → ℝ) → ℝ
  /-- Monotonicity: `X ≤ Y ⇒ ℰ[X] ≤ ℰ[Y]`. -/
  mono : ∀ {X Y : Ω → ℝ}, (∀ ω, X ω ≤ Y ω) → E X ≤ E Y
  /-- Constant preserving: `ℰ[c] = c`. -/
  const_eq : ∀ c : ℝ, E (fun _ ↦ c) = c
  /-- Subadditivity: `ℰ[X + Y] ≤ ℰ[X] + ℰ[Y]`. -/
  sub_add : ∀ X Y : Ω → ℝ, E (fun ω ↦ X ω + Y ω) ≤ E X + E Y
  /-- Positive homogeneity: `λ ≥ 0 ⇒ ℰ[λ X] = λ ℰ[X]`. -/
  pos_homog : ∀ {lam : ℝ}, 0 ≤ lam → ∀ X : Ω → ℝ, E (fun ω ↦ lam * X ω) = lam * E X

namespace SublinearExpectation

variable {Ω : Type*} (ℰ : SublinearExpectation Ω)

/-- Lower expectation associated with `ℰ`: `ε[X] := -ℰ[-X]`. -/
def lowerE (X : Ω → ℝ) : ℝ := -ℰ.E (fun ω ↦ -X ω)

/-- **Exact ordering:** `ε[X] = -ℰ[-X] ≤ ℰ[X]`. -/
theorem lowerE_le_upperE (X : Ω → ℝ) : ℰ.lowerE X ≤ ℰ.E X := by
  have h := ℰ.sub_add X (fun ω ↦ -X ω)
  have h0 : ℰ.E (fun ω ↦ X ω + -X ω) = 0 := by simpa using ℰ.const_eq 0
  unfold lowerE; linarith

/-- **Cash invariance (constant translation):** `ℰ[X + c] = ℰ[X] + c`. -/
theorem add_const (X : Ω → ℝ) (c : ℝ) : ℰ.E (fun ω ↦ X ω + c) = ℰ.E X + c := by
  refine le_antisymm ?_ ?_
  · have h := ℰ.sub_add X (fun _ ↦ c)
    rwa [ℰ.const_eq] at h
  · have h := ℰ.sub_add (fun ω ↦ X ω + c) (fun _ ↦ -c)
    have h1 : (fun ω ↦ X ω + c + -c) = X := by ext ω; ring
    rw [h1, ℰ.const_eq] at h
    linarith

/-- **Linearity for mean-certain random variables** (Peng Prop. 1.3.7):
if `ℰ[X] = -ℰ[-X] = c`, then `ℰ[X + Y] = c + ℰ[Y]`. -/
theorem zero_uncertainty_add {X : Ω → ℝ} {c : ℝ}
    (hup : ℰ.E X = c) (hlo : ℰ.lowerE X = c) (Y : Ω → ℝ) :
    ℰ.E (fun ω ↦ X ω + Y ω) = c + ℰ.E Y := by
  refine le_antisymm ?_ ?_
  · linarith [ℰ.sub_add X Y]
  · have h := ℰ.sub_add (fun ω ↦ X ω + Y ω) (fun ω ↦ -X ω)
    have h1 : (fun ω ↦ X ω + Y ω + -X ω) = Y := by ext ω; ring
    rw [h1] at h
    unfold lowerE at hlo
    linarith

/-- **`1`-Lipschitz continuity in `ℰ[|·|]`:** `|ℰ[X] - ℰ[Y]| ≤ ℰ[|X - Y|]`. -/
theorem abs_sub_le (X Y : Ω → ℝ) : |ℰ.E X - ℰ.E Y| ≤ ℰ.E (fun ω ↦ |X ω - Y ω|) := by
  rw [abs_le]
  constructor
  · have h := ℰ.mono (X := Y) (Y := fun ω ↦ X ω + |X ω - Y ω|)
      fun ω ↦ by linarith [neg_abs_le (X ω - Y ω)]
    linarith [ℰ.sub_add X (fun ω ↦ |X ω - Y ω|)]
  · have h := ℰ.mono (X := X) (Y := fun ω ↦ Y ω + |X ω - Y ω|)
      fun ω ↦ by linarith [le_abs_self (X ω - Y ω)]
    linarith [ℰ.sub_add Y (fun ω ↦ |X ω - Y ω|)]

/-- **Sublinear Cauchy–Schwarz inequality:** `(ℰ[|X Y|])² ≤ ℰ[X²] * ℰ[Y²]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.5 (Cauchy–Schwarz inequality for sublinear expectations)" (relation := adapted)]
theorem cauchy_schwarz_sublinear (X Y : Ω → ℝ) :
    (ℰ.E (fun ω ↦ |X ω * Y ω|)) ^ 2 ≤
      ℰ.E (fun ω ↦ (X ω) ^ 2) * ℰ.E (fun ω ↦ (Y ω) ^ 2) := by
  have hX_nn : 0 ≤ ℰ.E (fun ω ↦ (X ω) ^ 2) := by
    have := ℰ.mono (X := fun _ ↦ (0 : ℝ)) (Y := fun ω ↦ (X ω) ^ 2) fun ω ↦ sq_nonneg _
    rwa [ℰ.const_eq] at this
  have hY_nn : 0 ≤ ℰ.E (fun ω ↦ (Y ω) ^ 2) := by
    have := ℰ.mono (X := fun _ ↦ (0 : ℝ)) (Y := fun ω ↦ (Y ω) ^ 2) fun ω ↦ sq_nonneg _
    rwa [ℰ.const_eq] at this
  have hXY_nn : 0 ≤ ℰ.E (fun ω ↦ |X ω * Y ω|) := by
    have := ℰ.mono (X := fun _ ↦ (0 : ℝ)) (Y := fun ω ↦ |X ω * Y ω|) fun ω ↦ abs_nonneg _
    rwa [ℰ.const_eq] at this
  have hquad : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b →
      2 * a * b * ℰ.E (fun ω ↦ |X ω * Y ω|) ≤
        a ^ 2 * ℰ.E (fun ω ↦ (X ω) ^ 2) + b ^ 2 * ℰ.E (fun ω ↦ (Y ω) ^ 2) := fun a b ha hb ↦ by
    have hpt : ∀ ω, 2 * a * b * |X ω * Y ω| ≤ a ^ 2 * (X ω) ^ 2 + b ^ 2 * (Y ω) ^ 2 := fun ω ↦ by
      rw [abs_mul]
      have := sq_nonneg (a * |X ω| - b * |Y ω|)
      have h1 : (a * |X ω|) ^ 2 = a ^ 2 * (X ω) ^ 2 := by rw [mul_pow, sq_abs]
      have h2 : (b * |Y ω|) ^ 2 = b ^ 2 * (Y ω) ^ 2 := by rw [mul_pow, sq_abs]
      nlinarith
    have hm := ℰ.mono hpt
    rw [ℰ.pos_homog (by positivity)] at hm
    have hsa := ℰ.sub_add (fun ω ↦ a ^ 2 * (X ω) ^ 2) (fun ω ↦ b ^ 2 * (Y ω) ^ 2)
    rw [ℰ.pos_homog (sq_nonneg a), ℰ.pos_homog (sq_nonneg b)] at hsa
    linarith
  by_cases hX0 : ℰ.E (fun ω ↦ (X ω) ^ 2) = 0
  · by_cases hY0 : ℰ.E (fun ω ↦ (Y ω) ^ 2) = 0
    · have := hquad 1 1 zero_le_one zero_le_one
      rw [hX0, hY0] at this
      nlinarith
    · have hYpos : 0 < ℰ.E (fun ω ↦ (Y ω) ^ 2) := lt_of_le_of_ne hY_nn (Ne.symm hY0)
      have hle : ∀ a : ℝ, 0 < a → 2 * a * ℰ.E (fun ω ↦ |X ω * Y ω|) ≤
          ℰ.E (fun ω ↦ (Y ω) ^ 2) := fun a ha ↦ by
        have := hquad a 1 ha.le zero_le_one
        rw [hX0] at this; linarith
      have h0 : ℰ.E (fun ω ↦ |X ω * Y ω|) = 0 := by
        by_contra hne
        have hpos : 0 < ℰ.E (fun ω ↦ |X ω * Y ω|) := lt_of_le_of_ne hXY_nn (Ne.symm hne)
        have := hle (ℰ.E (fun ω ↦ (Y ω) ^ 2) / ℰ.E (fun ω ↦ |X ω * Y ω|))
          (div_pos hYpos hpos)
        field_simp [hpos.ne'] at this; linarith
      rw [h0, hX0]; simp
  · by_cases hY0 : ℰ.E (fun ω ↦ (Y ω) ^ 2) = 0
    · have hXpos : 0 < ℰ.E (fun ω ↦ (X ω) ^ 2) := lt_of_le_of_ne hX_nn (Ne.symm hX0)
      have hle : ∀ b : ℝ, 0 < b → 2 * b * ℰ.E (fun ω ↦ |X ω * Y ω|) ≤
          ℰ.E (fun ω ↦ (X ω) ^ 2) := fun b hb ↦ by
        have := hquad 1 b zero_le_one hb.le
        rw [hY0] at this; linarith
      have h0 : ℰ.E (fun ω ↦ |X ω * Y ω|) = 0 := by
        by_contra hne
        have hpos : 0 < ℰ.E (fun ω ↦ |X ω * Y ω|) := lt_of_le_of_ne hXY_nn (Ne.symm hne)
        have := hle (ℰ.E (fun ω ↦ (X ω) ^ 2) / ℰ.E (fun ω ↦ |X ω * Y ω|))
          (div_pos hXpos hpos)
        field_simp [hpos.ne'] at this; linarith
      rw [h0, hY0]; simp
    · set a := Real.sqrt (ℰ.E (fun ω ↦ (Y ω) ^ 2))
      set b := Real.sqrt (ℰ.E (fun ω ↦ (X ω) ^ 2))
      have ha : 0 < a := Real.sqrt_pos.mpr (lt_of_le_of_ne hY_nn (Ne.symm hY0))
      have hb : 0 < b := Real.sqrt_pos.mpr (lt_of_le_of_ne hX_nn (Ne.symm hX0))
      have hq := hquad a b ha.le hb.le
      have ha_sq : a ^ 2 = ℰ.E (fun ω ↦ (Y ω) ^ 2) := Real.sq_sqrt hY_nn
      have hb_sq : b ^ 2 = ℰ.E (fun ω ↦ (X ω) ^ 2) := Real.sq_sqrt hX_nn
      rw [← ha_sq, ← hb_sq] at hq
      have hdiv : ℰ.E (fun ω ↦ |X ω * Y ω|) ≤ a * b := by
        have hpos_ab : 0 < a * b := mul_pos ha hb
        nlinarith
      have hsq := pow_le_pow_left₀ hXY_nn hdiv 2
      rw [mul_pow, Real.sq_sqrt hY_nn, Real.sq_sqrt hX_nn, mul_comm] at hsq
      exact hsq

end SublinearExpectation

/-- **Canonical dual robust sublinear expectation** from a nonempty finite family of linear
expectations `𝒬`: `E_𝒬[X] := sup_{i ∈ Finset.univ} Q_i(X)` (automatically bounded above!). -/
def dualFiniteSublinear {Ω : Type*} {m : ℕ} [NeZero m]
    (Q : Fin m → (Ω → ℝ) → ℝ)
    (hmono : ∀ i {X Y : Ω → ℝ}, (∀ ω, X ω ≤ Y ω) → Q i X ≤ Q i Y)
    (hconst : ∀ i (c : ℝ), Q i (fun _ ↦ c) = c)
    (hadd : ∀ i (X Y : Ω → ℝ), Q i (fun ω ↦ X ω + Y ω) = Q i X + Q i Y)
    (hsmul : ∀ i (lam : ℝ) (X : Ω → ℝ), Q i (fun ω ↦ lam * X ω) = lam * Q i X) :
    SublinearExpectation Ω where
  E X := Finset.univ.sup' Finset.univ_nonempty (fun i ↦ Q i X)
  mono hXY := Finset.sup'_le _ _ fun i _ ↦
    (hmono i hXY).trans (Finset.le_sup' (fun j ↦ Q j _) (Finset.mem_univ i))
  const_eq c := le_antisymm
    (Finset.sup'_le _ _ fun i _ ↦ le_of_eq (hconst i c))
    ((hconst ⟨0, NeZero.pos m⟩ c).symm.le.trans
      (Finset.le_sup' (fun j ↦ Q j (fun _ ↦ c)) (Finset.mem_univ ⟨0, NeZero.pos m⟩)))
  sub_add X Y := Finset.sup'_le _ _ fun i _ ↦ by
    rw [hadd]
    exact add_le_add (Finset.le_sup' (fun j ↦ Q j X) (Finset.mem_univ i))
      (Finset.le_sup' (fun j ↦ Q j Y) (Finset.mem_univ i))
  pos_homog {lam} hlam X := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      rw [hsmul]
      exact mul_le_mul_of_nonneg_left
        (Finset.le_sup' (fun j ↦ Q j X) (Finset.mem_univ i)) hlam
    · obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i ↦ Q i X)
      rw [hi₀, ← hsmul]
      exact Finset.le_sup' (fun j ↦ Q j (fun ω ↦ lam * X ω)) (Finset.mem_univ i₀)

/-! ### 2. The `G`-function & `G`-heat / Black–Scholes–Barenblatt (BSB) PDE -/

/-- Peng's 1D uncertainty function:
`G(a) = ½ * (σ_hi² * max a 0 - σ_lo² * max (-a) 0)`. -/
def gFun (σ_lo σ_hi a : ℝ) : ℝ :=
  (1 / 2 : ℝ) * (σ_hi ^ 2 * max a 0 - σ_lo ^ 2 * max (-a) 0)

/-- **Exact supremum representation:**
`gFun σ_lo σ_hi a = ½ * sup_{σ ∈ [σ_lo, σ_hi]} (σ² * a)` for `0 ≤ σ_lo ≤ σ_hi`.
Adapted from [nutz2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite nutz2021
  "Sublinear G-function supremum representation over volatility interval" (relation := adapted)]
theorem gFun_eq_sup {σ_lo σ_hi a : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi) :
    gFun σ_lo σ_hi a = (1 / 2 : ℝ) * sSup {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi, s = σ ^ 2 * a} := by
  have hsq_le : σ_lo ^ 2 ≤ σ_hi ^ 2 := pow_le_pow_left₀ hlo hhl 2
  rcases le_total 0 a with ha | ha
  · have hG : gFun σ_lo σ_hi a = (1 / 2 : ℝ) * (σ_hi ^ 2 * a) := by
      unfold gFun; rw [max_eq_left ha, max_eq_right (by linarith)]; ring
    have hsup : sSup {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi, s = σ ^ 2 * a} = σ_hi ^ 2 * a := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨σ_hi ^ 2 * a, σ_hi, ⟨hhl, le_rfl⟩, rfl⟩ ?_
        rintro _ ⟨σ, hσ, rfl⟩
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlo.trans hσ.1) hσ.2 2) ha
      · refine le_csSup ⟨σ_hi ^ 2 * a, ?_⟩ ⟨σ_hi, ⟨hhl, le_rfl⟩, rfl⟩
        rintro _ ⟨σ, hσ, rfl⟩
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hlo.trans hσ.1) hσ.2 2) ha
    rw [hG, hsup]
  · have hG : gFun σ_lo σ_hi a = (1 / 2 : ℝ) * (σ_lo ^ 2 * a) := by
      unfold gFun; rw [max_eq_right ha, max_eq_left (by linarith)]; ring
    have hsup : sSup {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi, s = σ ^ 2 * a} = σ_lo ^ 2 * a := by
      refine le_antisymm ?_ ?_
      · refine csSup_le ⟨σ_lo ^ 2 * a, σ_lo, ⟨le_rfl, hhl⟩, rfl⟩ ?_
        rintro _ ⟨σ, hσ, rfl⟩
        exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hlo hσ.1 2) ha
      · refine le_csSup ⟨σ_lo ^ 2 * a, ?_⟩ ⟨σ_lo, ⟨le_rfl, hhl⟩, rfl⟩
        rintro _ ⟨σ, hσ, rfl⟩
        exact mul_le_mul_of_nonpos_right (pow_le_pow_left₀ hlo hσ.1 2) ha
    rw [hG, hsup]

/-- **Degenerate ellipticity (monotonicity) & sharp increment bounds** of `gFun`. -/
theorem gFun_elliptic_bounds {σ_lo σ_hi a b : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi)
    (hab : a ≤ b) :
    (1 / 2 : ℝ) * σ_lo ^ 2 * (b - a) ≤ gFun σ_lo σ_hi b - gFun σ_lo σ_hi a ∧
    gFun σ_lo σ_hi b - gFun σ_lo σ_hi a ≤ (1 / 2 : ℝ) * σ_hi ^ 2 * (b - a) := by
  have hsq : σ_lo ^ 2 ≤ σ_hi ^ 2 := pow_le_pow_left₀ hlo hhl 2
  unfold gFun
  rcases le_total 0 a with ha | ha
  · have hb : 0 ≤ b := ha.trans hab
    have h1 : max b 0 = b := max_eq_left hb
    have h2 : max (-b) 0 = 0 := max_eq_right (by linarith)
    have h3 : max a 0 = a := max_eq_left ha
    have h4 : max (-a) 0 = 0 := max_eq_right (by linarith)
    rw [h1, h2, h3, h4]; constructor <;> nlinarith
  · rcases le_total 0 b with hb | hb
    · have h1 : max b 0 = b := max_eq_left hb
      have h2 : max (-b) 0 = 0 := max_eq_right (by linarith)
      have h3 : max a 0 = 0 := max_eq_right ha
      have h4 : max (-a) 0 = -a := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; constructor <;> nlinarith
    · have h1 : max b 0 = 0 := max_eq_right hb
      have h2 : max (-b) 0 = -b := max_eq_left (by linarith)
      have h3 : max a 0 = 0 := max_eq_right ha
      have h4 : max (-a) 0 = -a := max_eq_left (by linarith)
      rw [h1, h2, h3, h4]; constructor <;> nlinarith

theorem gFun_mono {σ_lo σ_hi a b : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi) (hab : a ≤ b) :
    gFun σ_lo σ_hi a ≤ gFun σ_lo σ_hi b := by
  have := (gFun_elliptic_bounds hlo hhl hab).1
  nlinarith [sq_nonneg σ_lo]

theorem gFun_pos_homog {σ_lo σ_hi lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    gFun σ_lo σ_hi (lam * a) = lam * gFun σ_lo σ_hi a := by
  unfold gFun
  have h1 : max (lam * a) 0 = lam * max a 0 := by
    rw [mul_max_of_nonneg _ _ hlam, mul_zero]
  have h2 : max (-(lam * a)) 0 = lam * max (-a) 0 := by
    rw [show -(lam * a) = lam * (-a) by ring, mul_max_of_nonneg _ _ hlam, mul_zero]
  rw [h1, h2]; ring

theorem gFun_subadd {σ_lo σ_hi : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi) (a b : ℝ) :
    gFun σ_lo σ_hi (a + b) ≤ gFun σ_lo σ_hi a + gFun σ_lo σ_hi b := by
  have hsq : σ_lo ^ 2 ≤ σ_hi ^ 2 := pow_le_pow_left₀ hlo hhl 2
  have hdom : ∀ x σ : ℝ, σ_lo ≤ σ → σ ≤ σ_hi →
      (1 / 2 : ℝ) * σ ^ 2 * x ≤ gFun σ_lo σ_hi x := fun x σ h1 h2 ↦ by
    unfold gFun
    have hsq1 : σ_lo ^ 2 ≤ σ ^ 2 := pow_le_pow_left₀ hlo h1 2
    have hsq2 : σ ^ 2 ≤ σ_hi ^ 2 := pow_le_pow_left₀ (hlo.trans h1) h2 2
    rcases le_total 0 x with hx | hx
    · rw [max_eq_left hx, max_eq_right (by linarith)]; nlinarith
    · rw [max_eq_right hx, max_eq_left (by linarith)]; nlinarith
  rcases le_total 0 (a + b) with hab | hab
  · have hG : gFun σ_lo σ_hi (a + b) = (1 / 2 : ℝ) * σ_hi ^ 2 * (a + b) := by
      unfold gFun; rw [max_eq_left hab, max_eq_right (by linarith)]; ring
    rw [hG, mul_add]
    exact add_le_add (hdom a σ_hi hhl le_rfl) (hdom b σ_hi hhl le_rfl)
  · have hG : gFun σ_lo σ_hi (a + b) = (1 / 2 : ℝ) * σ_lo ^ 2 * (a + b) := by
      unfold gFun; rw [max_eq_right hab, max_eq_left (by linarith)]; ring
    rw [hG, mul_add]
    exact add_le_add (hdom a σ_lo le_rfl hhl) (hdom b σ_lo le_rfl hhl)

/-- **Convex collapse theorem:** for convex regions (`u_xx ≥ 0`), the `G`-heat equation
reduces to the linear heat equation with **maximal** volatility `σ_hi`. -/
theorem gHeat_convex_collapse {σ_lo σ_hi a : ℝ} (ha : 0 ≤ a) :
    gFun σ_lo σ_hi a = (1 / 2 : ℝ) * σ_hi ^ 2 * a := by
  unfold gFun; rw [max_eq_left ha, max_eq_right (by linarith)]; ring

/-- **Concave collapse theorem:** for concave regions (`u_xx ≤ 0`), the `G`-heat equation
reduces to the linear heat equation with **minimal** volatility `σ_lo`. -/
theorem gHeat_concave_collapse {σ_lo σ_hi a : ℝ} (ha : a ≤ 0) :
    gFun σ_lo σ_hi a = (1 / 2 : ℝ) * σ_lo ^ 2 * a := by
  unfold gFun; rw [max_eq_right ha, max_eq_left (by linarith)]; ring

/-- **Exact domination over every single-volatility heat operator:**
for all `σ ∈ [σ_lo, σ_hi]` and all `a : ℝ`, `½ σ² a ≤ G(a)`. -/
theorem gHeat_ge_single_vol {σ_lo σ_hi σ a : ℝ} (hlo : 0 ≤ σ_lo)
    (h1 : σ_lo ≤ σ) (h2 : σ ≤ σ_hi) :
    (1 / 2 : ℝ) * σ ^ 2 * a ≤ gFun σ_lo σ_hi a := by
  rcases le_total 0 a with ha | ha
  · rw [gHeat_convex_collapse ha]
    have := pow_le_pow_left₀ (hlo.trans h1) h2 2
    nlinarith
  · rw [gHeat_concave_collapse ha]
    have := pow_le_pow_left₀ hlo h1 2
    nlinarith

/-- One explicit finite-difference step of the Black–Scholes–Barenblatt (`G`-heat) PDE:
`u^{n+1}_j = u^n_j + λ * G(u^n_{j+1} - 2 u^n_j + u^n_{j-1})`. -/
def bsbStep (σ_lo σ_hi lam : ℝ) (u : ℤ → ℝ) (j : ℤ) : ℝ :=
  u j + lam * gFun σ_lo σ_hi (u (j + 1) - 2 * u j + u (j - 1))

/-- **Discrete BSB comparison principle** under the sharp parabolic CFL condition
`λ * σ_hi² ≤ 1`: if `u ≤ v` pointwise, then `bsbStep u ≤ bsbStep v` pointwise!
Adapted from [nutz2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite nutz2021
  "Discrete comparison principle for the Black–Scholes–Barenblatt G-heat equation"
  (relation := adapted)]
theorem bsbStep_mono {σ_lo σ_hi lam : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi)
    (hlam : 0 ≤ lam) (hcfl : lam * σ_hi ^ 2 ≤ 1)
    {u v : ℤ → ℝ} (huv : ∀ j : ℤ, u j ≤ v j) (j : ℤ) :
    bsbStep σ_lo σ_hi lam u j ≤ bsbStep σ_lo σ_hi lam v j := by
  unfold bsbStep
  set du := u (j + 1) - 2 * u j + u (j - 1)
  set dv := v (j + 1) - 2 * v j + v (j - 1)
  have h1 : u (j + 1) - v (j + 1) ≤ 0 := sub_nonpos.mpr (huv (j + 1))
  have h2 : u (j - 1) - v (j - 1) ≤ 0 := sub_nonpos.mpr (huv (j - 1))
  have hj : 0 ≤ v j - u j := sub_nonneg.mpr (huv j)
  rcases le_total du dv with hle | hge
  · have hstep := (gFun_elliptic_bounds hlo hhl hle).1
    have hdiff : du - dv ≤ 2 * (v j - u j) := by dsimp only [du, dv]; linarith
    have := gFun_mono hlo hhl hle
    have hpos : 0 ≤ lam * (gFun σ_lo σ_hi dv - gFun σ_lo σ_hi du) :=
      mul_nonneg hlam (sub_nonneg.mpr this)
    linarith
  · have hstep := (gFun_elliptic_bounds hlo hhl hge).2
    have hdiff : du - dv ≤ 2 * (v j - u j) := by dsimp only [du, dv]; linarith
    have hmul : lam * (gFun σ_lo σ_hi du - gFun σ_lo σ_hi dv) ≤
        lam * ((1 / 2 : ℝ) * σ_hi ^ 2 * (du - dv)) :=
      mul_le_mul_of_nonneg_left hstep hlam
    have hbound : lam * ((1 / 2 : ℝ) * σ_hi ^ 2 * (du - dv)) ≤ v j - u j := by
      have : lam * ((1 / 2 : ℝ) * σ_hi ^ 2 * (2 * (v j - u j))) =
          (lam * σ_hi ^ 2) * (v j - u j) := by ring
      calc lam * ((1 / 2 : ℝ) * σ_hi ^ 2 * (du - dv))
          ≤ lam * ((1 / 2 : ℝ) * σ_hi ^ 2 * (2 * (v j - u j))) :=
            mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left hdiff (by positivity)) hlam
        _ = (lam * σ_hi ^ 2) * (v j - u j) := this
        _ ≤ 1 * (v j - u j) := mul_le_mul_of_nonneg_right hcfl hj
        _ = v j - u j := one_mul _
    linarith

/-! ### 3. `G`-normal distribution `𝒩(0, [σ_lo², σ_hi²])` & exact moments -/

/-- Canonical `G`-normal upper expectation over the volatility interval `[σ_lo, σ_hi]`:
`gNormalE σ_lo σ_hi φ = sup_{σ ∈ [σ_lo, σ_hi]} ∫ x, φ x ∂N(0, σ²)`. -/
def gNormalE (σ_lo σ_hi : ℝ) (φ : ℝ → ℝ) : ℝ :=
  sSup {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi, s = ∫ x : ℝ, φ x ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2)))}

/-- **Zero mean uncertainty** of the `G`-normal distribution: `ℰ[X] = -ℰ[-X] = 0`. -/
theorem gNormal_mean_zero_certain {σ_lo σ_hi : ℝ} (hhl : σ_lo ≤ σ_hi) :
    gNormalE σ_lo σ_hi id = 0 ∧ -gNormalE σ_lo σ_hi (fun x ↦ -x) = 0 := by
  have h0 : ∀ σ : ℝ, ∫ x : ℝ, x ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2))) = 0 :=
    fun _ ↦ integral_id_gaussianReal
  have h1 : gNormalE σ_lo σ_hi id = 0 := by
    unfold gNormalE
    have hset : {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi,
        s = ∫ x : ℝ, id x ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))} = {0} := by
      ext s; constructor
      · rintro ⟨σ, _, rfl⟩; exact h0 σ
      · intro hs; rw [Set.mem_singleton_iff.mp hs]; exact ⟨σ_lo, ⟨le_rfl, hhl⟩, (h0 σ_lo).symm⟩
    rw [hset, csSup_singleton]
  have h2 : gNormalE σ_lo σ_hi (fun x ↦ -x) = 0 := by
    unfold gNormalE
    have hset : {s : ℝ | ∃ σ ∈ Set.Icc σ_lo σ_hi,
        s = ∫ x : ℝ, -x ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))} = {0} := by
      ext s; constructor
      · rintro ⟨σ, _, rfl⟩; rw [integral_neg, h0 σ, neg_zero]; rfl
      · intro hs; rw [Set.mem_singleton_iff.mp hs]
        exact ⟨σ_lo, ⟨le_rfl, hhl⟩, by rw [integral_neg, h0 σ_lo, neg_zero]⟩
    rw [hset, csSup_singleton]
  exact ⟨h1, by rw [h2, neg_zero]⟩

private lemma gaussian_second_moment (σ : ℝ) :
    ∫ x : ℝ, x ^ 2 ∂(gaussianReal 0 (Real.toNNReal (σ ^ 2))) = σ ^ 2 := by
  have hv := variance_id_gaussianReal (μ := 0) (v := Real.toNNReal (σ ^ 2))
  rw [variance_eq_integral aemeasurable_id] at hv
  change ∫ w : ℝ, (w - ∫ x : ℝ, x ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))) ^ 2
    ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) = _ at hv
  rw [integral_id_gaussianReal] at hv
  simpa [Real.coe_toNNReal _ (sq_nonneg σ)] using hv

/-- **Exact upper variance** of `𝒩(0, [σ_lo², σ_hi²])`: `ℰ[X²] = σ_hi²`.
Adapted from [nutz2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite nutz2021
  "Exact upper variance of the G-normal distribution" (relation := adapted)]
theorem gNormal_upper_variance {σ_lo σ_hi : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi) :
    gNormalE σ_lo σ_hi (fun x ↦ x ^ 2) = σ_hi ^ 2 := by
  unfold gNormalE
  simp_rw [gaussian_second_moment]
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨σ_hi ^ 2, σ_hi, ⟨hhl, le_rfl⟩, rfl⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact pow_le_pow_left₀ (hlo.trans hσ.1) hσ.2 2
  · refine le_csSup ⟨σ_hi ^ 2, ?_⟩ ⟨σ_hi, ⟨hhl, le_rfl⟩, rfl⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact pow_le_pow_left₀ (hlo.trans hσ.1) hσ.2 2

/-- **Exact lower variance** of `𝒩(0, [σ_lo², σ_hi²])`: `-ℰ[-X²] = σ_lo²`.
Adapted from [nutz2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite nutz2021
  "Exact lower variance of the G-normal distribution" (relation := adapted)]
theorem gNormal_lower_variance {σ_lo σ_hi : ℝ} (hlo : 0 ≤ σ_lo) (hhl : σ_lo ≤ σ_hi) :
    -gNormalE σ_lo σ_hi (fun x ↦ -(x ^ 2)) = σ_lo ^ 2 := by
  have hup : gNormalE σ_lo σ_hi (fun x ↦ -(x ^ 2)) = -(σ_lo ^ 2) := by
    unfold gNormalE
    simp_rw [integral_neg, gaussian_second_moment]
    refine le_antisymm ?_ ?_
    · refine csSup_le ⟨-(σ_lo ^ 2), σ_lo, ⟨le_rfl, hhl⟩, rfl⟩ ?_
      rintro _ ⟨σ, hσ, rfl⟩
      linarith [pow_le_pow_left₀ hlo hσ.1 2]
    · refine le_csSup ⟨-(σ_lo ^ 2), ?_⟩ ⟨σ_lo, ⟨le_rfl, hhl⟩, rfl⟩
      rintro _ ⟨σ, hσ, rfl⟩
      linarith [pow_le_pow_left₀ hlo hσ.1 2]
  rw [hup, neg_neg]

/-- **Exact `G`-normal positive scaling:**
for any `c > 0`, `gNormalE (c * σ_lo) (c * σ_hi) φ = gNormalE σ_lo σ_hi (fun x ↦ φ (c * x))`. -/
theorem gNormal_scaling {σ_lo σ_hi c : ℝ} (hc : 0 < c) (φ : ℝ → ℝ)
    (hφ_meas : ∀ σ ∈ Set.Icc σ_lo σ_hi,
      AEStronglyMeasurable φ (gaussianReal 0 (Real.toNNReal ((c * σ) ^ 2)))) :
    gNormalE (c * σ_lo) (c * σ_hi) φ = gNormalE σ_lo σ_hi (fun x ↦ φ (c * x)) := by
  unfold gNormalE
  congr 1; ext s; constructor
  · rintro ⟨τ, hτ, rfl⟩
    have hmem : τ / c ∈ Set.Icc σ_lo σ_hi :=
      ⟨by rw [le_div_iff₀ hc, mul_comm]; exact hτ.1,
       by rw [div_le_iff₀ hc, mul_comm]; exact hτ.2⟩
    refine ⟨τ / c, hmem, ?_⟩
    have hmap : gaussianReal 0 (Real.toNNReal (τ ^ 2)) =
        (gaussianReal 0 (Real.toNNReal ((τ / c) ^ 2))).map (fun x : ℝ ↦ c * x) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Subtype.ext
        rw [div_pow]
        change ((τ ^ 2).toNNReal : ℝ) = c ^ 2 * ((τ ^ 2 / c ^ 2).toNNReal : ℝ)
        rw [Real.coe_toNNReal _ (sq_nonneg τ),
          Real.coe_toNNReal _ (div_nonneg (sq_nonneg τ) (sq_nonneg c))]
        field_simp [hc.ne']
    have hsm := hφ_meas (τ / c) hmem
    rw [show c * (τ / c) = τ by field_simp [hc.ne']] at hsm
    rw [hmap, integral_map (by fun_prop : Measurable _).aemeasurable
      (by rwa [← hmap])]
  · rintro ⟨σ, hσ, rfl⟩
    refine ⟨c * σ, ⟨mul_le_mul_of_nonneg_left hσ.1 hc.le, mul_le_mul_of_nonneg_left hσ.2 hc.le⟩, ?_⟩
    have hmap : gaussianReal 0 (Real.toNNReal ((c * σ) ^ 2)) =
        (gaussianReal 0 (Real.toNNReal (σ ^ 2))).map (fun x : ℝ ↦ c * x) := by
      rw [gaussianReal_map_const_mul]
      congr 1
      · ring
      · apply Subtype.ext
        simp [Real.coe_toNNReal _ (sq_nonneg _), mul_pow,
          mul_nonneg (sq_nonneg c) (sq_nonneg σ)]
    rw [hmap, integral_map (by fun_prop : Measurable _).aemeasurable
      (by rw [← hmap]; exact hφ_meas σ hσ)]

/-! ### 4. Sharp counterexamples: sublinearity gap & failure of single-volatility pricing -/

/-- **Strict sublinearity gap & failure of additivity** for `𝒩(0, [1, 4])` (`σ_lo = 1, σ_hi = 2`):
- lower variance `-ℰ[-X²] = 1 < 4 = ℰ[X²]` upper variance,
- strict failure of additive pricing: `ℰ[X² + (-X²)] = 0 < 3 = ℰ[X²] + ℰ[-X²]`,
- **no single volatility `σ ∈ [1, 2]`** simultaneously matches both `ℰ[X²] = 4`
  and `ℰ[-X²] = -1`.
Adapted from [nutz2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite nutz2021
  "Strict sublinearity gap and failure of single-volatility pricing under volatility uncertainty"
  (relation := adapted)]
theorem gNormal_strict_gap_and_no_single_vol :
    gNormalE 1 2 (fun x ↦ x ^ 2) = 4 ∧
    -gNormalE 1 2 (fun x ↦ -(x ^ 2)) = 1 ∧
    gNormalE 1 2 (fun x ↦ x ^ 2 + -(x ^ 2)) <
      gNormalE 1 2 (fun x ↦ x ^ 2) + gNormalE 1 2 (fun x ↦ -(x ^ 2)) ∧
    ¬∃ σ ∈ Set.Icc (1 : ℝ) 2,
      (∫ x : ℝ, x ^ 2 ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) = gNormalE 1 2 (fun x ↦ x ^ 2)) ∧
      (∫ x : ℝ, -(x ^ 2) ∂gaussianReal 0 (Real.toNNReal (σ ^ 2)) =
        gNormalE 1 2 (fun x ↦ -(x ^ 2))) := by
  have hup : gNormalE 1 2 (fun x ↦ x ^ 2) = 4 := by
    rw [gNormal_upper_variance (σ_lo := 1) (σ_hi := 2) (by norm_num) (by norm_num)]; norm_num
  have hlo : -gNormalE 1 2 (fun x ↦ -(x ^ 2)) = 1 := by
    simpa using gNormal_lower_variance (σ_lo := 1) (σ_hi := 2) (by norm_num) (by norm_num)
  have hneg : gNormalE 1 2 (fun x ↦ -(x ^ 2)) = -1 := by linarith
  have hzero : gNormalE 1 2 (fun x ↦ x ^ 2 + -(x ^ 2)) = 0 := by
    unfold gNormalE
    have hset : {s : ℝ | ∃ σ ∈ Set.Icc (1 : ℝ) 2,
        s = ∫ x : ℝ, (x ^ 2 + -(x ^ 2)) ∂gaussianReal 0 (Real.toNNReal (σ ^ 2))} = {0} := by
      ext s; constructor
      · rintro ⟨σ, _, rfl⟩; simp
      · intro hs; rw [Set.mem_singleton_iff.mp hs]
        exact ⟨1, ⟨le_rfl, by norm_num⟩, by simp⟩
    rw [hset, csSup_singleton]
  refine ⟨hup, hlo, by linarith, ?_⟩
  rintro ⟨σ, _, h1, h2⟩
  rw [gaussian_second_moment, hup] at h1
  rw [integral_neg, gaussian_second_moment, hneg] at h2
  linarith

end OptimizationDynamics.OptimalControl.Stochastic.GExpectation
