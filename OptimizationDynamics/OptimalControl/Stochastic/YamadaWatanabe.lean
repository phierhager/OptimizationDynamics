/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.MeasureTheory.Constructions.Polish.EmbeddingReal
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import OptimizationDynamics.Foundations.Probability.Wasserstein.ConditionalGluing
public import OptimizationDynamics.OptimalControl.Stochastic.ItoFormulaPathwiseTD
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.MeasurableIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.BSDE
import OptimizationDynamics.OptimalControl.Stochastic.ItoProduct
import OptimizationDynamics.Probability.WienerMoments
import OptimizationDynamics.Probability.WienerPathMoments

/-! # Yamada–Watanabe Theorem (1971) for 1D SDEs

Formalizes the classical Yamada–Watanabe (1971) pathwise uniqueness and weak-to-strong
equivalence theory for 1D Itô SDEs `dX_t = b(t, X_t) dt + σ(t, X_t) dW_t`:

1. **Yamada–Watanabe modulus of continuity & `C²` mollifiers** (`IsYamadaWatanabeModulus`,
   `yamada_watanabe_exists_seq`):
   For any continuous modulus `ρ : ℝ → ℝ` with `ρ 0 = 0`, `ρ u > 0` for `u > 0`, and
   `∫₀^ε ρ(u)⁻² du = +∞` for every `ε > 0`, constructs a strictly decreasing sequence
   `1 = a₀ > a₁ > a₂ > ... → 0` and genuine `C²(ℝ)` functions `φ_n` with explicit `φ_n'`, `φ_n''`
   satisfying:
   - `HasDerivAt φ_n (φ_n' x) x`, `HasDerivAt φ_n' (φ_n'' x) x`, globally continuous;
   - `|φ_n' x| ≤ 1` for all `x : ℝ`;
   - `|x| - a_n ≤ φ_n x ≤ |x|` for all `x : ℝ` (so `φ_n → |·|` uniformly on `ℝ`);
   - `0 ≤ φ_n'' x`, `φ_n'' x = 0` outside `a_{n+1} < |x| < a_n`, globally bounded, and
     `φ_n'' x * ρ |x| ^ 2 ≤ 2 / (n + 1)` for all `x : ℝ`.
2. **Concrete Hölder & CIR/Feller instances** (`isYamadaWatanabeModulus_rpow`,
   `isYamadaWatanabeModulus_sqrt`, `cir_sqrt_holder`):
   Verifies `ρ(u) = C u^α` for all `C > 0`, `α ∈ [1/2, 1]`, including the sharp `1/2`-Hölder
   case `ρ(u) = C √u` and `|√|x| - √|y|| ≤ √|x - y|`.
3. **Unconditional pathwise uniqueness** (`yamada_watanabe_pathwise_unique`,
   `yamada_watanabe_pathwise_unique_holder`, `cir_pathwise_unique`):
   Applies `wiener_ito_formula_td` to `ΔX = X₁ - X₂` and `φ_n`, takes expectations using
   `wienerItoIntegralProcess_integral_eq_zero`, absorbs the diffusion term via
   `φ_n''(ΔX_s) (σ₁ - σ₂)² ≤ 2 / (n + 1) → 0`, passes `n → ∞` by dominated convergence,
   applies Grönwall's inequality on `t ↦ 𝔼[|ΔX_t|]`, and upgrades to pathwise indistinguishability
   `∀ᵐ ω, ∀ t ≤ T, X₁ t ω = X₂ t ω` via sample-path continuity.
4. **Yamada–Watanabe coupling, uniqueness in law & strong existence**
   (`yamada_watanabe_joint_coupling`, `yamada_watanabe_uniqueness_in_law`,
   `yamada_watanabe_dirac_of_diag`, `yamada_watanabe_strong_of_weak`):
   Uses `couplingGlue_marginals` on the canonical Polish product space `X × W × Z` to prove:
   - existence of the joint coupling `(X¹, W, X²)` preserving both pair marginals;
   - pathwise uniqueness on the coupling implies joint-law uniqueness `π₁ = π₂.map Prod.swap`
     and marginal uniqueness in law `π₁.fst = π₂.snd`;
   - pathwise uniqueness on the self-coupling of `π` collapses the regular conditional law
     `K w = (π.map Prod.swap).condKernel w` to a Dirac measure `δ_{F w}` for a **genuinely
     Borel measurable** selector `F : W → X` (constructed via `embeddingReal` and `arctan`
     conditional expectation + Fubini!), giving `∀ᵐ p ∂π, p.1 = F p.2`.

## References

* [karatzasshreve1991]
* [kallenberg2021]
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Finset Set
open MathFin.FilteredIto MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.YamadaWatanabe

section ModulusAndMollifier

/-- Yamada–Watanabe modulus of continuity `ρ : ℝ → ℝ`:
continuous on `[0, ∞)`, `ρ 0 = 0`, strictly positive on `(0, ∞)`, and
`∫₀^ε (ρ u ^ 2)⁻¹ du = +∞` for every `ε > 0`. -/
structure IsYamadaWatanabeModulus (ρ : ℝ → ℝ) : Prop where
  /-- Continuity on `[0, ∞)`. -/
  continuousOn : ContinuousOn ρ (Ici 0)
  /-- Vanishes at the origin. -/
  map_zero : ρ 0 = 0
  /-- Strictly positive away from the origin. -/
  pos : ∀ u : ℝ, 0 < u → 0 < ρ u
  /-- Nondecreasing on `[0, ∞)`. -/
  mono : MonotoneOn ρ (Ici 0)
  /-- Non-integrability of `ρ⁻²` near `0`: `∫_δ^ε ρ(u)⁻² du` diverges as `δ → 0⁺`. -/
  diverges : ∀ ε : ℝ, 0 < ε → ∀ M : ℝ, ∃ δ ∈ Ioo 0 ε,
    M ≤ ∫ u in δ..ε, (ρ u ^ 2)⁻¹

/-- Continuous trapezoid cutoff on `[lo, hi]` with ramp width `δ > 0`. -/
private def trapCutoff (lo hi δ u : ℝ) : ℝ :=
  max 0 (min 1 (min ((u - lo) / δ) ((hi - u) / δ)))

private lemma trapCutoff_continuous (lo hi δ : ℝ) : Continuous (trapCutoff lo hi δ) :=
  continuous_const.max (continuous_const.min
    (((continuous_id.sub continuous_const).div_const δ).min
      ((continuous_const.sub continuous_id).div_const δ)))

private lemma trapCutoff_nonneg (lo hi δ u : ℝ) : 0 ≤ trapCutoff lo hi δ u :=
  le_max_left _ _

private lemma trapCutoff_le_one (lo hi δ u : ℝ) : trapCutoff lo hi δ u ≤ 1 :=
  max_le (by norm_num) (min_le_left _ _)

private lemma trapCutoff_eq_zero_left {lo hi δ u : ℝ} (hδ : 0 < δ) (hu : u ≤ lo) :
    trapCutoff lo hi δ u = 0 := by
  unfold trapCutoff
  have h1 : (u - lo) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le
  have h2 : min ((u - lo) / δ) ((hi - u) / δ) ≤ 0 := (min_le_left _ _).trans h1
  have h3 : min 1 (min ((u - lo) / δ) ((hi - u) / δ)) ≤ 0 := (min_le_right _ _).trans h2
  exact max_eq_left h3

private lemma trapCutoff_eq_zero_right {lo hi δ u : ℝ} (hδ : 0 < δ) (hu : hi ≤ u) :
    trapCutoff lo hi δ u = 0 := by
  unfold trapCutoff
  have h1 : (hi - u) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) hδ.le
  have h2 : min ((u - lo) / δ) ((hi - u) / δ) ≤ 0 := (min_le_right _ _).trans h1
  have h3 : min 1 (min ((u - lo) / δ) ((hi - u) / δ)) ≤ 0 := (min_le_right _ _).trans h2
  exact max_eq_left h3

private lemma trapCutoff_eq_one {lo hi δ u : ℝ} (hδ : 0 < δ)
    (h1 : lo + δ ≤ u) (h2 : u ≤ hi - δ) : trapCutoff lo hi δ u = 1 := by
  unfold trapCutoff
  have ha : 1 ≤ (u - lo) / δ := (one_le_div hδ).mpr (by linarith)
  have hb : 1 ≤ (hi - u) / δ := (one_le_div hδ).mpr (by linarith)
  rw [min_eq_left (le_min ha hb), max_eq_right (by norm_num : (0 : ℝ) ≤ 1)]

/-- Bundled `C²(ℝ)` Yamada–Watanabe approximating function for `|·|` at index `n` (`n ≥ 1`). -/
structure YWMollifier (ρ : ℝ → ℝ) (n : ℕ) (a_prev a_curr : ℝ) where
  /-- The `C²(ℝ)` approximation `φ_n ≈ |·|`. -/
  φ : ℝ → ℝ
  /-- First derivative `φ_n'`. -/
  φ' : ℝ → ℝ
  /-- Second derivative `φ_n''`. -/
  φ'' : ℝ → ℝ
  /-- Exact first derivative everywhere. -/
  hasDerivAt_φ : ∀ x, HasDerivAt φ (φ' x) x
  /-- Exact second derivative everywhere. -/
  hasDerivAt_φ' : ∀ x, HasDerivAt φ' (φ'' x) x
  /-- Continuity of `φ_n`. -/
  cont_φ : Continuous φ
  /-- Continuity of `φ_n'`. -/
  cont_φ' : Continuous φ'
  /-- Continuity of `φ_n''`. -/
  cont_φ'' : Continuous φ''
  /-- Global slope bound `|φ_n'(x)| ≤ 1`. -/
  abs_deriv_le : ∀ x, |φ' x| ≤ 1
  /-- Lower uniform approximation `|x| - a_{n-1} ≤ φ_n(x)`. -/
  approx_lower : ∀ x, |x| - a_prev ≤ φ x
  /-- Upper bound `φ_n(x) ≤ |x|`. -/
  approx_upper : ∀ x, φ x ≤ |x|
  /-- Vanishes at zero: `φ_n(0) = 0`. -/
  φ_zero : φ 0 = 0
  /-- Nonnegativity of `φ_n''`. -/
  second_nonneg : ∀ x, 0 ≤ φ'' x
  /-- Compact support of `φ_n''`: vanishes outside `a_n < |x| < a_{n-1}`. -/
  second_eq_zero : ∀ x, |x| ≤ a_curr ∨ a_prev ≤ |x| → φ'' x = 0
  /-- Uniform global bound on `φ_n''` (for bounded-derivative Itô's formula). -/
  second_bdd : ∃ C : ℝ, ∀ x, |φ'' x| ≤ C
  /-- Key Yamada–Watanabe diffusion cancellation bound: `φ_n''(x) * ρ(|x|)² ≤ 2 / (n + 1)`. -/
  second_mul_sq_le : ∀ x, φ'' x * ρ |x| ^ 2 ≤ 2 / ((n : ℝ) + 1)

/-- **Existence of the Yamada–Watanabe `C²(ℝ)` smoothing sequence** (Karatzas–Shreve 1991,
Lemma 5.2.13): for any `IsYamadaWatanabeModulus ρ`, produces a strictly decreasing sequence
`1 = a 0 > a 1 > ... > 0` with `a k ≤ (1 / 2)^k → 0` and a `YWMollifier ρ k (a k) (a (k + 1))`
for every `k : ℕ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem yamada_watanabe_exists_seq {ρ : ℝ → ℝ} (hρ : IsYamadaWatanabeModulus ρ) :
    ∃ (a : ℕ → ℝ),
      a 0 = 1 ∧
      (∀ k, 0 < a k) ∧
      (∀ k, a (k + 1) < a k) ∧
      (∀ k, a k ≤ (1 / 2 : ℝ) ^ k) ∧
      (∀ k, Nonempty (YWMollifier ρ k (a k) (a (k + 1)))) := by
  have hstep : ∀ (ε : ℝ) (k : ℕ), 0 < ε →
      ∃ lo ∈ Ioo 0 ε, lo ≤ ε / 2 ∧
        2 * ((k : ℝ) + 1) ≤ ∫ u in lo..ε, (ρ u ^ 2)⁻¹ := fun ε k hε ↦ by
    obtain ⟨δ, hδ, hI⟩ := hρ.diverges ε hε (2 * ((k : ℝ) + 1))
    let lo : ℝ := min δ (ε / 2)
    have hlo_pos : 0 < lo := lt_min hδ.1 (by linarith)
    have hlo_le_δ : lo ≤ δ := min_le_left _ _
    have hlo_le_half : lo ≤ ε / 2 := min_le_right _ _
    have hlo_lt_ε : lo < ε := lt_of_le_of_lt hlo_le_half (by linarith)
    have hcont_inv : ContinuousOn (fun u ↦ (ρ u ^ 2)⁻¹) (Icc lo ε) :=
      ((hρ.continuousOn.mono fun u hu ↦ le_trans hlo_pos.le hu.1).pow 2).inv₀
        fun u hu ↦ (sq_pos_of_pos (hρ.pos u (lt_of_lt_of_le hlo_pos hu.1))).ne'
    have hi1 : IntervalIntegrable (fun u ↦ (ρ u ^ 2)⁻¹) volume lo δ :=
      (hcont_inv.mono (Icc_subset_Icc_right hδ.2.le)).intervalIntegrable_of_Icc hlo_le_δ
    have hi2 : IntervalIntegrable (fun u ↦ (ρ u ^ 2)⁻¹) volume δ ε :=
      (hcont_inv.mono (Icc_subset_Icc_left hlo_le_δ)).intervalIntegrable_of_Icc hδ.2.le
    have hnn : 0 ≤ ∫ u in lo..δ, (ρ u ^ 2)⁻¹ :=
      intervalIntegral.integral_nonneg hlo_le_δ fun u hu ↦
        inv_nonneg.mpr (sq_nonneg _)
    have hadd := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
    exact ⟨lo, ⟨hlo_pos, hlo_lt_ε⟩, hlo_le_half, by linarith⟩
  classical
  let a : ℕ → ℝ := Nat.rec 1 fun k ak ↦
    @dite ℝ (0 < ak) (Classical.propDecidable _) (fun h ↦ (hstep ak k h).choose) (fun _ ↦ 1 / 2)
  have ha0 : a 0 = 1 := rfl
  have ha_props : ∀ k, 0 < a k ∧ a (k + 1) < a k ∧ a (k + 1) ≤ a k / 2 ∧
      2 * ((k : ℝ) + 1) ≤ ∫ u in a (k + 1)..a k, (ρ u ^ 2)⁻¹ := by
    intro k
    have hpos : ∀ j, 0 < a j := fun j ↦ by
      induction j with
      | zero => rw [ha0]; norm_num
      | succ j ih =>
        change 0 < @dite ℝ (0 < a j) (Classical.propDecidable _)
          (fun h ↦ (hstep (a j) j h).choose) (fun _ ↦ 1 / 2)
        rw [dite_eq_left ih]; exact (hstep (a j) j ih).choose_spec.1.1
    have hpk := hpos k
    have hspec := (hstep (a k) k hpk).choose_spec
    have heq : a (k + 1) = (hstep (a k) k hpk).choose := by
      change @dite ℝ (0 < a k) (Classical.propDecidable _)
        (fun h ↦ (hstep (a k) k h).choose) (fun _ ↦ 1 / 2) = _
      exact dite_eq_left hpk
    rw [heq]; exact ⟨hpk, hspec.1.2, hspec.2.1, hspec.2.2⟩
  have ha_pow : ∀ k, a k ≤ (1 / 2 : ℝ) ^ k := fun k ↦ by
    induction k with
    | zero => simp [ha0]
    | succ k ih =>
      have h := (ha_props k).2.2.1
      calc a (k + 1) ≤ a k / 2 := h
        _ ≤ (1 / 2 : ℝ) ^ k / 2 := by linarith
        _ = (1 / 2 : ℝ) ^ (k + 1) := by ring
  refine ⟨a, ha0, fun k ↦ (ha_props k).1, fun k ↦ (ha_props k).2.1, ha_pow, fun k ↦ ?_⟩
  let lo := a (k + 1)
  let hi := a k
  have hlo_pos : 0 < lo := (ha_props (k + 1)).1
  have hlo_lt_hi : lo < hi := (ha_props k).2.1
  have hI_ge : 2 * ((k : ℝ) + 1) ≤ ∫ u in lo..hi, (ρ u ^ 2)⁻¹ := (ha_props k).2.2.2
  have hn_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  -- Continuous base function `g u = 2 / ((k + 1) * ρ (max u lo) ^ 2)` on all of `ℝ`.
  let g : ℝ → ℝ := fun u ↦ 2 / (((k : ℝ) + 1) * ρ (max u lo) ^ 2)
  have hg_cont : Continuous g :=
    continuous_const.div
      (continuous_const.mul
        ((hρ.continuousOn.comp_continuous (continuous_id.max continuous_const)
          fun u ↦ le_trans hlo_pos.le (le_max_right u lo)).pow 2))
      fun u ↦ (mul_pos hn_pos (sq_pos_of_pos
        (hρ.pos _ (lt_of_lt_of_le hlo_pos (le_max_right u lo))))).ne'
  have hg_nn : ∀ u, 0 ≤ g u := fun u ↦ by
    dsimp only [g]
    exact div_nonneg (by norm_num) (mul_nonneg hn_pos.le (sq_nonneg _))
  have hg_ub : ∀ u, g u ≤ 2 / (((k : ℝ) + 1) * ρ lo ^ 2) := fun u ↦ by
    dsimp only [g]
    have hρ_lo : 0 < ρ lo := hρ.pos lo hlo_pos
    have hρ_le : ρ lo ≤ ρ (max u lo) := hρ.mono hlo_pos.le
      (le_trans hlo_pos.le (le_max_right u lo)) (le_max_right u lo)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hρ_lo.le hρ_le 2) hn_pos.le)
  have hIg_ge : 4 ≤ ∫ u in lo..hi, g u := by
    have heq : ∫ u in lo..hi, g u =
        ∫ u in lo..hi, (2 / ((k : ℝ) + 1)) * (ρ u ^ 2)⁻¹ :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hlo_lt_hi.le] at hu
        dsimp only [g]; rw [max_eq_left hu.1]; field_simp [hn_pos.ne']
    rw [heq, intervalIntegral.integral_const_mul]
    have hmul := mul_le_mul_of_nonneg_left hI_ge (by positivity : 0 ≤ 2 / ((k : ℝ) + 1))
    have hsimp : (2 / ((k : ℝ) + 1)) * (2 * ((k : ℝ) + 1)) = 4 := by
      field_simp [hn_pos.ne']; norm_num
    linarith
  -- Choose trapezoid width `δ > 0` so `∫_{lo}^{hi} χ(δ) * g ≥ 1`.
  let G : ℝ := 2 / (((k : ℝ) + 1) * ρ lo ^ 2) + 1
  have hG_pos : 0 < G := by dsimp only [G]; have := hρ.pos lo hlo_pos; positivity
  let δ : ℝ := min ((hi - lo) / 4) (1 / (2 * G))
  have hδ_pos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ_len : 2 * δ < hi - lo := by
    have : δ ≤ (hi - lo) / 4 := min_le_left _ _; linarith
  have hδ_G : 2 * δ * G ≤ 2 := by
    have : δ ≤ 1 / (2 * G) := min_le_right _ _
    have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ 2 * G)
    have hsimp : 2 * G * (1 / (2 * G)) = 1 := by field_simp [hG_pos.ne']
    linarith
  have hIχ_ge : 1 ≤ ∫ u in lo..hi, trapCutoff lo hi δ u * g u := by
    have hχg_c : Continuous (fun u ↦ trapCutoff lo hi δ u * g u) :=
      (trapCutoff_continuous lo hi δ).mul hg_cont
    have h1 : lo ≤ lo + δ := by linarith
    have h2 : lo + δ ≤ hi - δ := by linarith
    have h3 : hi - δ ≤ hi := by linarith
    have htail_l : ∫ u in lo..(lo + δ), g u ≤ δ * G := by
      have h := intervalIntegral.integral_mono_on (μ := volume) h1
        (hg_cont.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume) (c := G))
        (fun u _ ↦ (hg_ub u).trans (by dsimp only [G]; linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    have htail_r : ∫ u in (hi - δ)..hi, g u ≤ δ * G := by
      have h := intervalIntegral.integral_mono_on (μ := volume) h3
        (hg_cont.intervalIntegrable (μ := volume) _ _)
        (intervalIntegrable_const (μ := volume) (c := G))
        (fun u _ ↦ (hg_ub u).trans (by dsimp only [G]; linarith))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h; linarith
    have hmid_le : ∫ u in (lo + δ)..(hi - δ), g u ≤
        ∫ u in lo..hi, trapCutoff lo hi δ u * g u := by
      have heq_m : ∫ u in (lo + δ)..(hi - δ), g u =
          ∫ u in (lo + δ)..(hi - δ), trapCutoff lo hi δ u * g u :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le h2] at hu; rw [trapCutoff_eq_one hδ_pos hu.1 hu.2, one_mul]
      rw [heq_m]
      have ha1 := intervalIntegral.integral_add_adjacent_intervals
        (hχg_c.intervalIntegrable (μ := volume) lo (lo + δ))
        (hχg_c.intervalIntegrable (μ := volume) (lo + δ) (hi - δ))
      have ha2 := intervalIntegral.integral_add_adjacent_intervals
        (hχg_c.intervalIntegrable (μ := volume) lo (hi - δ))
        (hχg_c.intervalIntegrable (μ := volume) (hi - δ) hi)
      have hn1 : 0 ≤ ∫ u in lo..(lo + δ), trapCutoff lo hi δ u * g u :=
        intervalIntegral.integral_nonneg h1 fun u _ ↦
          mul_nonneg (trapCutoff_nonneg _ _ _ _) (hg_nn u)
      have hn2 : 0 ≤ ∫ u in (hi - δ)..hi, trapCutoff lo hi δ u * g u :=
        intervalIntegral.integral_nonneg h3 fun u _ ↦
          mul_nonneg (trapCutoff_nonneg _ _ _ _) (hg_nn u)
      linarith
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) lo (lo + δ))
      (hg_cont.intervalIntegrable (μ := volume) (lo + δ) (hi - δ))
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      (hg_cont.intervalIntegrable (μ := volume) lo (hi - δ))
      (hg_cont.intervalIntegrable (μ := volume) (hi - δ) hi)
    linarith
  -- Normalize `ψ u := I⁻¹ * trapCutoff lo hi δ u * g u` so `∫_{lo}^{hi} ψ = 1`.
  let I : ℝ := ∫ u in lo..hi, trapCutoff lo hi δ u * g u
  have hI_pos : 0 < I := lt_of_lt_of_le zero_lt_one hIχ_ge
  let ψ : ℝ → ℝ := fun u ↦ I⁻¹ * (trapCutoff lo hi δ u * g u)
  have hψ_cont : Continuous ψ :=
    continuous_const.mul ((trapCutoff_continuous lo hi δ).mul hg_cont)
  have hψ_nn : ∀ u, 0 ≤ ψ u := fun u ↦
    mul_nonneg (inv_nonneg.mpr hI_pos.le) (mul_nonneg (trapCutoff_nonneg _ _ _ _) (hg_nn u))
  have hψ_z_l : ∀ u, u ≤ lo → ψ u = 0 := fun u hu ↦ by
    simp [ψ, trapCutoff_eq_zero_left hδ_pos hu]
  have hψ_z_r : ∀ u, hi ≤ u → ψ u = 0 := fun u hu ↦ by
    simp [ψ, trapCutoff_eq_zero_right hδ_pos hu]
  have hψ_int_one : ∫ u in lo..hi, ψ u = 1 := by
    change ∫ u in lo..hi, I⁻¹ * (trapCutoff lo hi δ u * g u) = 1
    rw [intervalIntegral.integral_const_mul, inv_mul_cancel₀ hI_pos.ne']
  have hψ_int_zero : ∀ x, 0 ≤ x → x ≤ lo → ∫ u in (0 : ℝ)..x, ψ u = 0 := fun x hx0 hxlo ↦ by
    have heq : ∫ u in (0 : ℝ)..x, ψ u = ∫ _u in (0 : ℝ)..x, (0 : ℝ) :=
      intervalIntegral.integral_congr fun u hu ↦ by
        rw [uIcc_of_le hx0] at hu; exact hψ_z_l u (hu.2.trans hxlo)
    rw [heq, intervalIntegral.integral_zero]
  have hψ_int_hi : ∀ x, hi ≤ x → ∫ u in (0 : ℝ)..x, ψ u = 1 := fun x hhi ↦ by
    have h1 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) 0 lo)
      (hψ_cont.intervalIntegrable (μ := volume) lo hi)
    have h2 := intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable (μ := volume) 0 hi)
      (hψ_cont.intervalIntegrable (μ := volume) hi x)
    have h3 : ∫ u in hi..x, ψ u = 0 := by
      have heq : ∫ u in hi..x, ψ u = ∫ _u in hi..x, (0 : ℝ) :=
        intervalIntegral.integral_congr fun u hu ↦ by
          rw [uIcc_of_le hhi] at hu; exact hψ_z_r u hu.1
      rw [heq, intervalIntegral.integral_zero]
    rw [← h2, ← h1, hψ_int_zero lo hlo_pos.le le_rfl, hψ_int_one, h3]; ring
  -- Define `φ'`, `φ''`, and `φ`.
  let φ' : ℝ → ℝ := fun x ↦
    if 0 ≤ x then ∫ u in (0 : ℝ)..x, ψ u else -(∫ u in (0 : ℝ)..(-x), ψ u)
  let φ'' : ℝ → ℝ := fun x ↦ ψ |x|
  let φ : ℝ → ℝ := fun x ↦ ∫ r in (0 : ℝ)..x, φ' r
  have hφ'_zero_small : ∀ x, |x| ≤ lo → φ' x = 0 := fun x hx ↦ by
    dsimp only [φ']
    split_ifs with h0
    · exact hψ_int_zero x h0 (by rwa [abs_of_nonneg h0] at hx)
    · rw [hψ_int_zero (-x) (by linarith) (by rwa [abs_of_neg (lt_of_not_ge h0)] at hx), neg_zero]
  have hφ'_hd : ∀ x, HasDerivAt φ' (φ'' x) x := fun x ↦ by
    by_cases hx : 0 < x
    · have hev : φ' =ᶠ[𝓝 x] fun r ↦ ∫ u in (0 : ℝ)..r, ψ u := by
        filter_upwards [Ioi_mem_nhds hx] with r hr
        simp [φ', hr.le]
      have hftc := intervalIntegral.integral_hasDerivAt_right
        (hψ_cont.intervalIntegrable 0 x)
        (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hψ_cont.continuousAt
      have hval : φ'' x = ψ x := by simp [φ'', abs_of_pos hx]
      rw [hval]; exact hftc.congr_of_eventuallyEq hev
    · by_cases hx0 : x < 0
      · have hev : φ' =ᶠ[𝓝 x] fun r ↦ -(∫ u in (0 : ℝ)..(-r), ψ u) := by
          filter_upwards [Iio_mem_nhds hx0] with r hr
          simp [φ', not_le_of_gt hr]
        have hftc := intervalIntegral.integral_hasDerivAt_right
          (hψ_cont.intervalIntegrable 0 (-x))
          (hψ_cont.stronglyMeasurableAtFilter volume (𝓝 (-x))) hψ_cont.continuousAt
        have hcomp := (hftc.comp x (hasDerivAt_neg x)).neg
        have hval : φ'' x = ψ (-x) := by simp [φ'', abs_of_neg hx0]
        rw [hval]
        exact (hcomp.congr_deriv (by ring)).congr_of_eventuallyEq hev
      · have hxeq : x = 0 := le_antisymm (not_lt.mp hx) (not_lt.mp hx0)
        subst hxeq
        have hev : φ' =ᶠ[𝓝 0] fun _ ↦ (0 : ℝ) := by
          filter_upwards [Ioo_mem_nhds (by linarith : -lo < 0) hlo_pos] with r hr
          exact hφ'_zero_small r (abs_le.mpr ⟨hr.1.le, hr.2.le⟩)
        have hval : φ'' 0 = 0 := by simp [φ'', hψ_z_l 0 hlo_pos.le]
        rw [hval]; exact (hasDerivAt_const 0 0).congr_of_eventuallyEq hev
  have hφ'_cont : Continuous φ' := continuous_iff_continuousAt.mpr fun x ↦ (hφ'_hd x).continuousAt
  have hφ''_cont : Continuous φ'' := hψ_cont.comp continuous_abs
  have hφ_hd : ∀ x, HasDerivAt φ (φ' x) x := fun x ↦
    intervalIntegral.integral_hasDerivAt_right
      (hφ'_cont.intervalIntegrable 0 x)
      (hφ'_cont.stronglyMeasurableAtFilter volume (𝓝 x)) hφ'_cont.continuousAt
  have hφ_cont : Continuous φ := continuous_iff_continuousAt.mpr fun x ↦ (hφ_hd x).continuousAt
  have hφ'_range : ∀ r, 0 ≤ r → 0 ≤ φ' r ∧ φ' r ≤ 1 := fun r hr ↦ by
    simp only [φ', hr, ↓reduceIte]
    refine ⟨intervalIntegral.integral_nonneg hr fun u _ ↦ hψ_nn u, ?_⟩
    by_cases hrh : r ≤ hi
    · have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
        (hψ_cont.intervalIntegrable (μ := volume) 0 r)
        (hψ_cont.intervalIntegrable (μ := volume) r hi)
      have hnn := intervalIntegral.integral_nonneg (μ := volume) hrh fun u _ ↦ hψ_nn u
      linarith [hψ_int_hi hi le_rfl]
    · rw [hψ_int_hi r (le_of_not_ge hrh)]
  have hφ'_abs : ∀ x, |φ' x| ≤ 1 := fun x ↦ by
    dsimp only [φ']
    split_ifs with h0
    · have hr := hφ'_range x h0
      simp only [φ', h0, ↓reduceIte] at hr
      rw [abs_of_nonneg hr.1]; exact hr.2
    · have hr := hφ'_range (-x) (by linarith)
      simp only [φ', show 0 ≤ -x by linarith, ↓reduceIte] at hr
      rw [abs_neg, abs_of_nonneg hr.1]; exact hr.2
  have hφ_even : ∀ x, φ (-x) = φ x := fun x ↦ by
    dsimp only [φ]
    have hneg : ∀ r, φ' (-r) = -φ' r := fun r ↦ by
      dsimp only [φ']
      by_cases h0 : 0 < r
      · simp [h0.le, not_le_of_gt (by linarith : -r < 0)]
      · by_cases heq : r = 0
        · subst heq; simp
        · have hlt : r < 0 := lt_of_le_of_ne (not_lt.mp h0) heq
          simp [not_le_of_gt hlt, show 0 ≤ -r by linarith]
    have hsub := intervalIntegral.integral_comp_neg φ' (a := (0 : ℝ)) (b := x)
    rw [neg_zero] at hsub
    have hflip : ∫ r in (0 : ℝ)..(-x), φ' r = -(∫ r in (-x)..0, φ' r) :=
      intervalIntegral.integral_symm (-x) 0
    have hneg_i : ∫ r in (0 : ℝ)..x, φ' (-r) = -(∫ r in (0 : ℝ)..x, φ' r) := by
      simp_rw [hneg]; exact intervalIntegral.integral_neg
    linarith
  have hφ_approx_pos : ∀ x, 0 ≤ x → x - hi ≤ φ x ∧ φ x ≤ x := fun x hx ↦ by
    have hub : φ x ≤ x := by
      have h := intervalIntegral.integral_mono_on (μ := volume) hx
        (hφ'_cont.intervalIntegrable (μ := volume) 0 x)
        (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
        fun r hr ↦ (hφ'_range r hr.1).2
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one] at h; exact h
    have hlb : x - hi ≤ φ x := by
      by_cases hxh : x ≤ hi
      · have hnn : 0 ≤ φ x := intervalIntegral.integral_nonneg hx fun r hr ↦ (hφ'_range r hr.1).1
        linarith
      · have h1 := intervalIntegral.integral_add_adjacent_intervals
          (hφ'_cont.intervalIntegrable (μ := volume) 0 hi)
          (hφ'_cont.intervalIntegrable (μ := volume) hi x)
        have hnn : 0 ≤ ∫ r in (0 : ℝ)..hi, φ' r :=
          intervalIntegral.integral_nonneg (by linarith) fun r hr ↦ (hφ'_range r hr.1).1
        have htail : ∫ r in hi..x, φ' r = x - hi := by
          have heq : ∫ r in hi..x, φ' r = ∫ _r in hi..x, (1 : ℝ) :=
            intervalIntegral.integral_congr fun r hr ↦ by
              rw [uIcc_of_le (le_of_not_ge hxh)] at hr
              have hr0 : 0 ≤ r := le_trans (by linarith) hr.1
              simp only [φ', hr0, ↓reduceIte, hψ_int_hi r hr.1]
          rw [heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
        linarith
    exact ⟨hlb, hub⟩
  refine ⟨⟨φ, φ', φ'', hφ_hd, hφ'_hd, hφ_cont, hφ'_cont, hφ''_cont, hφ'_abs,
    fun x ↦ ?_, fun x ↦ ?_, intervalIntegral.integral_same,
    fun x ↦ hψ_nn |x|, fun x hx ↦ ?_,
    ⟨I⁻¹ * (2 / (((k : ℝ) + 1) * ρ lo ^ 2)), fun x ↦ ?_⟩, fun x ↦ ?_⟩⟩
  · by_cases h0 : 0 ≤ x
    · rw [abs_of_nonneg h0]; exact (hφ_approx_pos x h0).1
    · rw [abs_of_neg (lt_of_not_ge h0), ← hφ_even x]
      exact (hφ_approx_pos (-x) (by linarith)).1
  · by_cases h0 : 0 ≤ x
    · rw [abs_of_nonneg h0]; exact (hφ_approx_pos x h0).2
    · rw [abs_of_neg (lt_of_not_ge h0), ← hφ_even x]
      exact (hφ_approx_pos (-x) (by linarith)).2
  · rcases hx with hl | hr
    · exact hψ_z_l |x| hl
    · exact hψ_z_r |x| hr
  · rw [abs_of_nonneg (hψ_nn |x|)]
    dsimp only [φ'', ψ]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_right (trapCutoff_le_one _ _ _ _) (hg_nn |x|)).trans
        (by rw [one_mul]; exact hg_ub |x|))
      (inv_nonneg.mpr hI_pos.le)
  · have : Decidable (lo < |x| ∧ |x| < hi) := Classical.propDecidable _
    by_cases hin : lo < |x| ∧ |x| < hi
    · have hval : φ'' x =
          I⁻¹ * (trapCutoff lo hi δ |x| * (2 / (((k : ℝ) + 1) * ρ (max |x| lo) ^ 2))) := rfl
      rw [hval, max_eq_left hin.1.le]
      have hρ_p : 0 < ρ |x| := hρ.pos |x| (lt_trans hlo_pos hin.1)
      have h1 : I⁻¹ * (trapCutoff lo hi δ |x| * (2 / (((k : ℝ) + 1) * ρ |x| ^ 2))) ≤
          1 * (1 * (2 / (((k : ℝ) + 1) * ρ |x| ^ 2))) :=
        mul_le_mul (inv_le_one_of_one_le₀ hIχ_ge)
          (mul_le_mul_of_nonneg_right (trapCutoff_le_one _ _ _ _) (by positivity))
          (mul_nonneg (trapCutoff_nonneg _ _ _ _) (by positivity)) zero_le_one
      have hmul := mul_le_mul_of_nonneg_right h1 (sq_nonneg (ρ |x|))
      have hsimp : 1 * (1 * (2 / (((k : ℝ) + 1) * ρ |x| ^ 2))) * ρ |x| ^ 2 =
          2 / ((k : ℝ) + 1) := by field_simp [hn_pos.ne', hρ_p.ne']
      linarith
    · have h0 : φ'' x = 0 := by
        by_cases hl : |x| ≤ lo
        · exact hψ_z_l |x| hl
        · exact hψ_z_r |x| (le_of_not_gt fun hh ↦ hin ⟨lt_of_not_ge hl, hh⟩)
      rw [h0, zero_mul]; positivity

/-- Elementary CIR/Feller square-root `1/2`-Hölder inequality:
`|√|x| - √|y|| ≤ √|x - y|` for all `x, y : ℝ`. -/
theorem cir_sqrt_holder (x y : ℝ) : abs (Real.sqrt |x| - Real.sqrt |y|) ≤ Real.sqrt |x - y| := by
  have h1 : abs (Real.sqrt |x| - Real.sqrt |y|) ^ 2 ≤ |(|x| - |y|)| := by
    rw [sq_abs]
    have ha : 0 ≤ Real.sqrt |x| := Real.sqrt_nonneg _
    have hb : 0 ≤ Real.sqrt |y| := Real.sqrt_nonneg _
    by_cases h : Real.sqrt |x| ≥ Real.sqrt |y|
    · have : (Real.sqrt |x| - Real.sqrt |y|) ^ 2 ≤ Real.sqrt |x| ^ 2 - Real.sqrt |y| ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at this
      exact this.trans (le_abs_self _)
    · have : (Real.sqrt |x| - Real.sqrt |y|) ^ 2 ≤ Real.sqrt |y| ^ 2 - Real.sqrt |x| ^ 2 := by
        nlinarith
      rw [Real.sq_sqrt (abs_nonneg _), Real.sq_sqrt (abs_nonneg _)] at this
      exact this.trans (by linarith [neg_le_abs (|x| - |y|)])
  have h2 : |(|x| - |y|)| ≤ |x - y| := abs_abs_sub_abs_le_abs_sub x y
  exact (Real.le_sqrt (abs_nonneg _) (abs_nonneg _)).mpr (h1.trans h2)

/-- Every `α`-Hölder modulus `ρ(u) = C * u^α` with `C > 0` and `α ∈ [1/2, 1]` satisfies
`IsYamadaWatanabeModulus` (including the sharp `α = 1/2` CIR/Feller case `C * √u`!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem isYamadaWatanabeModulus_rpow {C α : ℝ} (hC : 0 < C) (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1) :
    IsYamadaWatanabeModulus (fun u ↦ C * u ^ α) := by
  have hα_pos : 0 < α := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact (continuousOn_const.mul (continuous_id.rpow_const fun _ ↦ Or.inr hα_pos.le).continuousOn)
  · simp [Real.zero_rpow hα_pos.ne']
  · intro u hu; exact mul_pos hC (Real.rpow_pos_of_pos hu α)
  · intro u hu v hv huv
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu huv hα_pos.le) hC.le
  · intro ε hε M
    by_cases hhalf : α = 1 / 2
    · subst hhalf
      let M' := max M 0
      let δ := ε * Real.exp (-(C ^ 2 * M' + 1))
      have hδ_pos : 0 < δ := mul_pos hε (Real.exp_pos _)
      have hδ_lt : δ < ε := by
        have hnn : 0 ≤ C ^ 2 * M' := mul_nonneg (sq_nonneg C) (le_max_right M 0)
        have : Real.exp (-(C ^ 2 * M' + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
        dsimp only [δ]; nlinarith
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
      have heq : EqOn (fun u ↦ ((C * u ^ (1 / 2 : ℝ)) ^ 2)⁻¹)
          (fun u ↦ (C ^ 2)⁻¹ * u⁻¹) (Icc δ ε) := fun u hu ↦ by
        dsimp only
        have hup : 0 < u := lt_of_lt_of_le hδ_pos hu.1
        have hsq : (u ^ (1 / 2 : ℝ)) ^ 2 = u := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hup.le]; norm_num
        rw [mul_pow, hsq]; field_simp [hC.ne', hup.ne']
      rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le hδ_lt.le] using heq)]
      rw [intervalIntegral.integral_const_mul,
        integral_inv_of_pos hδ_pos hε]
      have hlog : Real.log (ε / δ) = C ^ 2 * M' + 1 := by
        dsimp only [δ]
        rw [show ε / (ε * Real.exp (-(C ^ 2 * M' + 1))) = Real.exp (C ^ 2 * M' + 1) by
          rw [Real.exp_neg]; field_simp [hε.ne', (Real.exp_pos _).ne']]
        exact Real.log_exp _
      rw [hlog]
      have hge : M' ≤ (C ^ 2)⁻¹ * (C ^ 2 * M' + 1) := by
        have hsimp : (C ^ 2)⁻¹ * (C ^ 2 * M' + 1) = M' + (C ^ 2)⁻¹ := by
          field_simp [hC.ne']
        rw [hsimp]; linarith [inv_pos.mpr (sq_pos_of_pos hC)]
      exact (le_max_left M 0).trans hge
    · have hα_gt : 1 / 2 < α := lt_of_le_of_ne hα_lo (Ne.symm hhalf)
      let p : ℝ := 2 * α - 1
      have hp_pos : 0 < p := by dsimp only [p]; linarith
      let M' := max M 0
      let K : ℝ := C ^ 2 * p * M' + ε ^ (-p) + 1
      have hK_pos : 0 < K := by
        have h1 : 0 ≤ C ^ 2 * p * M' := mul_nonneg (mul_nonneg (sq_nonneg C) hp_pos.le)
          (le_max_right M 0)
        have h2 : 0 < ε ^ (-p) := Real.rpow_pos_of_pos hε (-p)
        dsimp only [K]; linarith
      let δ := K ^ (-p⁻¹)
      have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hK_pos _
      have hδ_p : δ ^ (-p) = K := by
        dsimp only [δ]; rw [← Real.rpow_mul hK_pos.le, neg_mul_neg,
          inv_mul_cancel₀ hp_pos.ne', Real.rpow_one]
      have hε_p_lt : ε ^ (-p) < δ ^ (-p) := by
        have hnn : 0 ≤ C ^ 2 * p * M' :=
          mul_nonneg (mul_nonneg (sq_nonneg C) hp_pos.le) (le_max_right M 0)
        rw [hδ_p]; dsimp only [K]; linarith
      have hδ_lt : δ < ε := by
        by_contra hge
        push Not at hge
        have : δ ^ (-p) ≤ ε ^ (-p) :=
          Real.rpow_le_rpow_of_nonpos hε hge (by linarith)
        linarith
      refine ⟨δ, ⟨hδ_pos, hδ_lt⟩, ?_⟩
      have heq : EqOn (fun u ↦ ((C * u ^ α) ^ 2)⁻¹)
          (fun u ↦ (C ^ 2)⁻¹ * u ^ (-2 * α)) (Icc δ ε) := fun u hu ↦ by
        dsimp only
        have hup : 0 < u := lt_of_lt_of_le hδ_pos hu.1
        rw [mul_pow, mul_inv, ← Real.rpow_natCast (u ^ α) 2, ← Real.rpow_mul hup.le,
          ← Real.rpow_neg hup.le]
        congr 2; push_cast; ring
      rw [intervalIntegral.integral_congr (by simpa [uIcc_of_le hδ_lt.le] using heq),
        intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, fun h0 ↦ by
          rw [uIcc_of_le hδ_lt.le] at h0; linarith [h0.1, hδ_pos]⟩)]
      have hexp : -(2 * α) + 1 = -p := by dsimp only [p]; ring
      rw [hexp, hδ_p]
      have hval : (ε ^ (-p) - K) / (-p) = (K - ε ^ (-p)) / p := by field_simp [hp_pos.ne']; ring
      rw [hval]
      have hge_M : M' ≤ (C ^ 2)⁻¹ * ((K - ε ^ (-p)) / p) := by
        have : C ^ 2 * p * M' ≤ K - ε ^ (-p) := by dsimp only [K]; linarith
        have := mul_le_mul_of_nonneg_left this (by positivity : 0 ≤ (C ^ 2 * p)⁻¹)
        have hl : (C ^ 2 * p)⁻¹ * (C ^ 2 * p * M') = M' := by field_simp [hC.ne', hp_pos.ne']
        have hr : (C ^ 2 * p)⁻¹ * (K - ε ^ (-p)) = (C ^ 2)⁻¹ * ((K - ε ^ (-p)) / p) := by
          field_simp [hC.ne', hp_pos.ne']
        linarith
      exact (le_max_left M 0).trans hge_M

/-- Classic `1/2`-Hölder CIR/Feller/squared-Bessel modulus `ρ(u) = C * √u`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem isYamadaWatanabeModulus_sqrt {C : ℝ} (hC : 0 < C) :
    IsYamadaWatanabeModulus (fun u ↦ C * Real.sqrt u) := by
  have heq : (fun u : ℝ ↦ C * Real.sqrt u) = fun u : ℝ ↦ C * u ^ (1 / 2 : ℝ) := by
    ext u; rw [Real.sqrt_eq_rpow]
  rw [heq]; exact isYamadaWatanabeModulus_rpow hC le_rfl (by norm_num)

end ModulusAndMollifier

section PathwiseUniqueness

/-- Elementary continuous Grönwall vanishing lemma on `[0, T]` via Picard iteration. -/
private lemma gronwall_zero_on_Icc {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {φ : ℝ → ℝ} (hcont : ContinuousOn φ (Icc 0 T)) (hnn : ∀ t ∈ Icc 0 T, 0 ≤ φ t)
    (hle : ∀ t ∈ Icc 0 T, φ t ≤ L * ∫ s in (0 : ℝ)..t, φ s) :
    ∀ t ∈ Icc 0 T, φ t = 0 := by
  obtain ⟨M, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ ∀ t ∈ Icc 0 T, φ t ≤ M := by
    obtain ⟨t0, ht0, hmax⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hT) hcont
    exact ⟨φ t0, hnn t0 ht0, fun t ht ↦ hmax ht⟩
  have hiter : ∀ k : ℕ, ∀ t ∈ Icc 0 T, φ t ≤ M * (L * t) ^ k / (k.factorial : ℝ) := by
    intro k
    induction k with
    | zero => intro t ht; simpa using hM.2 t ht
    | succ k ih =>
      intro t ht
      have hsub : ContinuousOn φ (Icc 0 t) := hcont.mono (Icc_subset_Icc_right ht.2)
      have hpow_c : Continuous (fun s : ℝ ↦ M * (L * s) ^ k / (k.factorial : ℝ)) :=
        ((continuous_const.mul ((continuous_const.mul continuous_id).pow k)).div_const _)
      have hmono := intervalIntegral.integral_mono_on (μ := volume) ht.1
        (hsub.intervalIntegrable_of_Icc (μ := volume) ht.1)
        (hpow_c.intervalIntegrable (μ := volume) 0 t)
        fun s hs ↦ ih s ⟨hs.1, hs.2.trans ht.2⟩
      have hcalc : ∫ s in (0 : ℝ)..t, M * (L * s) ^ k / (k.factorial : ℝ) =
          M * L ^ k * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k.factorial : ℝ) := by
        have heq : (fun s : ℝ ↦ M * (L * s) ^ k / (k.factorial : ℝ)) =
            fun s ↦ (M * L ^ k / (k.factorial : ℝ)) * s ^ k := by
          ext s; rw [mul_pow]; ring
        rw [heq, intervalIntegral.integral_const_mul, integral_pow,
          zero_pow (Nat.succ_ne_zero k), sub_zero]; push_cast; ring
      rw [hcalc] at hmono
      have hmul := mul_le_mul_of_nonneg_left hmono hL
      have hfac : ((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ) := by
        exact_mod_cast Nat.factorial_succ k
      calc φ t ≤ L * ∫ s in (0 : ℝ)..t, φ s := hle t ht
        _ ≤ L * (M * L ^ k * (t ^ (k + 1) / ((k + 1 : ℕ) : ℝ)) / (k.factorial : ℝ)) := hmul
        _ = M * (L * t) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
            rw [hfac, mul_pow]; field_simp [(Nat.cast_add_one_ne_zero k),
              (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k))]; ring
  intro t ht
  have hlim : Tendsto (fun k : ℕ ↦ M * (L * t) ^ k / (k.factorial : ℝ)) atTop (𝓝 0) := by
    have h := (Real.summable_pow_div_factorial (L * t)).tendsto_atTop_zero.const_mul M
    simpa only [mul_zero, mul_div_assoc] using h
  exact le_antisymm (ge_of_tendsto hlim (Eventually.of_forall fun k ↦ hiter k t ht)) (hnn t ht)

/-- **Yamada–Watanabe Pathwise Uniqueness Theorem (1971)** for 1D Itô SDEs:
under Lipschitz drift `b` and Yamada–Watanabe diffusion modulus `ρ`
(`|σ(t, x) - σ(t, y)| ≤ ρ(|x - y|)` with `∫₀^ε ρ⁻² = +∞`), any two strong Itô solutions
`X₁, X₂` driven by the same Brownian motion with the same initial condition `x₀` are
pathwise indistinguishable on `[0, T]`: `∀ᵐ ω, ∀ t ≤ T, X₁ t ω = X₂ t ω`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem yamada_watanabe_pathwise_unique {T : ℝ≥0} {x₀ L_b : ℝ}
    {b σ : ℝ≥0 → ℝ → ℝ} {ρ : ℝ → ℝ}
    (hLb : 0 ≤ L_b)
    (hb_lip : ∀ s ≤ T, ∀ x y : ℝ, |b s x - b s y| ≤ L_b * |x - y|)
    (hρ : IsYamadaWatanabeModulus ρ)
    (hσ_mod : ∀ s ≤ T, ∀ x y : ℝ, |σ s x - σ s y| ≤ ρ |x - y|)
    (β₁ γ₁ β₂ γ₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hβ₁ : ⇑β₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ b z.1 (wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hβ₂ : ⇑β₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ b z.1 (wienerItoProcess T x₀ β₂ γ₂ z.1 z.2))
    (hγ₁ : ⇑γ₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ σ z.1 (wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hγ₂ : ⇑γ₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ σ z.1 (wienerItoProcess T x₀ β₂ γ₂ z.1 z.2)) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ β₁ γ₁ t ω = wienerItoProcess T x₀ β₂ γ₂ t ω := by
  let X₁ := wienerItoProcess T x₀ β₁ γ₁
  let X₂ := wienerItoProcess T x₀ β₂ γ₂
  let Δβ := β₁ - β₂
  let Δγ := γ₁ - γ₂
  let ΔX := wienerItoProcess T 0 Δβ Δγ
  let μT := trimMeasureT (μ := wienerMeasure) T wienerFiltration
  have hΔX_eq : ∀ t ≤ T, ∀ᵐ ω ∂wienerMeasure, ΔX t ω = X₁ t ω - X₂ t ω := fun t ht ↦ by
    filter_upwards [wienerDriftProcess_sub_ae ht β₁ β₂,
      wienerItoIntegralProcess_sub_ae ht γ₁ γ₂] with ω hd hm
    change (0 + wienerDriftProcess T Δβ t ω + wienerItoIntegralProcess T Δγ t ω) =
      (x₀ + wienerDriftProcess T β₁ t ω + wienerItoIntegralProcess T γ₁ t ω) -
      (x₀ + wienerDriftProcess T β₂ t ω + wienerItoIntegralProcess T γ₂ t ω)
    have hd' : wienerDriftProcess T β₁ t ω - wienerDriftProcess T β₂ t ω =
        wienerDriftProcess T Δβ t ω := hd
    have hm' : wienerItoIntegralProcess T γ₁ t ω - wienerItoIntegralProcess T γ₂ t ω =
        wienerItoIntegralProcess T Δγ t ω := hm
    linarith
  let S : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ ⨆ s : Set.Iic T, |ΔX s ω|
  have hS_max := wienerItoProcess_centered_max_l2 T 0 Δβ Δγ
  have hS_int : Integrable S wienerMeasure := by
    have h := (hS_max.1).integrable one_le_two
    simpa only [S, ΔX, sub_zero] using h
  have hS_bdd : ∀ᵐ ω ∂wienerMeasure, ∀ s ≤ T, |ΔX s ω| ≤ S ω := by
    have hIic : (Set.Iic T : Set ℝ≥0) = Set.Icc 0 T := by
      ext s; simp only [Set.mem_Iic, Set.mem_Icc, zero_le, true_and]
    let : CompactSpace (Set.Iic T) := isCompact_iff_compactSpace.mp (hIic ▸ isCompact_Icc)
    refine (wienerItoProcess_continuousOn T 0 Δβ Δγ).mono fun ω hc s hs ↦ ?_
    have hcb : BddAbove (Set.range fun r : Set.Iic T ↦ |ΔX r ω|) :=
      (isCompact_range (continuous_abs.comp
        (hc.mono (show Set.Iic T ⊆ Set.Icc 0 T from fun _ hr ↦ ⟨zero_le, hr⟩)).domRestrict
        )).bddAbove
    exact le_ciSup hcb ⟨s, hs⟩
  have hX_int_prod : ∀ t ≤ T, Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |ΔX z.1 z.2|)
      ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) := fun t ht ↦ by
    have hfin : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := ⟨by
      simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
        MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
    have hdom : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ S z.2)
        ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) :=
      (integrable_const (1 : ℝ)).mul_prod hS_int |>.congr (ae_of_all _ fun _ ↦ one_mul _)
    have hsm : AEStronglyMeasurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |ΔX z.1 z.2|)
        ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) :=
      (continuous_abs.comp_stronglyMeasurable
        ((wienerItoProcess_predictable T 0 Δβ Δγ).mono
          wienerFiltration.predictable_le_prod)).aestronglyMeasurable
    refine hdom.mono' hsm ?_
    have hae_s : ∀ᵐ s ∂brownianTimeMeasure.restrict (Set.Ioc 0 t), s ≤ T :=
      (ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2.trans ht
    let Sm : C(ℝ≥0, ℝ) → ℝ := hS_int.aestronglyMeasurable.mk S
    have hSm_ae : S =ᵐ[wienerMeasure] Sm := hS_int.aestronglyMeasurable.ae_eq_mk
    have hSm_m : Measurable Sm := hS_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hX_m : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ |ΔX z.1 z.2|) :=
      (continuous_abs.comp_stronglyMeasurable
        ((wienerItoProcess_predictable T 0 Δβ Δγ).mono
          wienerFiltration.predictable_le_prod)).measurable
    have hdom_m : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure),
        |ΔX z.1 z.2| ≤ Sm z.2 := by
      change ∀ᵐ z ∂_, |ΔX z.1 z.2| ≤ (Sm ∘ Prod.snd) z
      rw [Measure.ae_prod_iff_ae_ae (measurableSet_le hX_m (hSm_m.comp measurable_snd))]
      filter_upwards [hae_s] with s hs
      filter_upwards [hS_bdd, hSm_ae] with ω hω hseq
      change |ΔX s ω| ≤ Sm ω; rw [← hseq]; exact hω s hs
    have hSm_prod : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure),
        S z.2 = Sm z.2 :=
      (Measure.quasiMeasurePreserving_snd (μ := brownianTimeMeasure.restrict (Set.Ioc 0 t))
        (ν := wienerMeasure)).ae hSm_ae
    filter_upwards [hdom_m, hSm_prod] with z hz hseq
    rw [Real.norm_eq_abs, abs_abs, hseq]; exact hz
  obtain ⟨a, ha0, ha_pos, ha_dec, ha_pow, hmoll⟩ := yamada_watanabe_exists_seq hρ
  have hE_le : ∀ t ≤ T,
      ∫ ω, |ΔX t ω| ∂wienerMeasure ≤
        L_b * ∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, |ΔX s ω| ∂wienerMeasure) ∂brownianTimeMeasure := by
    intro t ht
    have hstep (k : ℕ) :
        let m := (hmoll k).some
        ∫ ω, m.φ (ΔX t ω) ∂wienerMeasure ≤
          L_b * (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, |ΔX s ω| ∂wienerMeasure)
            ∂brownianTimeMeasure) + (t : ℝ) / ((k : ℝ) + 1) := by
      intro m
      obtain ⟨C₂, hC₂⟩ := m.second_bdd
      have h_sm : StronglyMeasurable[wienerFiltration.predictable]
          (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ m.φ' (ΔX z.1 z.2) * Δγ z) :=
        (m.cont_φ'.comp_stronglyMeasurable (wienerItoProcess_predictable T 0 Δβ Δγ)).mul
          (Lp.stronglyMeasurable Δγ)
      have h_mem : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ m.φ' (ΔX z.1 z.2) * Δγ z) 2 μT := by
        refine (Lp.memLp Δγ).abs.mono' h_sm.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        rw [Real.norm_eq_abs, abs_mul]
        calc |m.φ' (ΔX z.1 z.2)| * |Δγ z| ≤ 1 * |Δγ z| :=
              mul_le_mul_of_nonneg_right (m.abs_deriv_le _) (abs_nonneg _)
          _ = |Δγ z| := one_mul _
      let Γ : PredictableL2 wienerMeasure wienerFiltration T := h_mem.toLp _
      have hΓ : ⇑Γ =ᵐ[μT] fun z ↦ m.φ' (ΔX z.1 z.2) * Δγ z := h_mem.coeFn_toLp
      have hito := wiener_ito_formula_td (T := T) (b_t := t) ht 0 Δβ Δγ
        (V := fun _ x ↦ m.φ x) (V_t := fun _ _ ↦ 0)
        (V_x := fun _ x ↦ m.φ' x) (V_xx := fun _ x ↦ m.φ'' x)
        (fun _ x ↦ hasDerivAt_const _ _)
        (fun _ x ↦ m.hasDerivAt_φ x)
        (fun _ x ↦ m.hasDerivAt_φ' x)
        continuous_const
        (m.cont_φ'.comp continuous_snd)
        (m.cont_φ''.comp continuous_snd)
        (C₀ := 0) (fun _ _ ↦ by norm_num)
        (fun _ x ↦ m.abs_deriv_le x)
        (fun _ x ↦ hC₂ x)
        Γ hΓ
      have hφ0 : m.φ 0 = 0 := m.φ_zero
      have hβ_eq : ⇑Δβ =ᵐ[μT] fun z ↦ b z.1 (X₁ z.1 z.2) - b z.1 (X₂ z.1 z.2) := by
        filter_upwards [Lp.coeFn_sub β₁ β₂, hβ₁, hβ₂] with z hs h1 h2
        change (β₁ - β₂) z = _; rw [hs, Pi.sub_apply, h1, h2]
      have hγ_eq : ⇑Δγ =ᵐ[μT] fun z ↦ σ z.1 (X₁ z.1 z.2) - σ z.1 (X₂ z.1 z.2) := by
        filter_upwards [Lp.coeFn_sub γ₁ γ₂, hγ₁, hγ₂] with z hs h1 h2
        change (γ₁ - γ₂) z = _; rw [hs, Pi.sub_apply, h1, h2]
      have hprod_eq : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure),
          ΔX z.1 z.2 = X₁ z.1 z.2 - X₂ z.1 z.2 := by
        have hm1 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ ΔX z.1 z.2) :=
          ((wienerItoProcess_predictable T 0 Δβ Δγ).mono
            wienerFiltration.predictable_le_prod).measurable
        have hm2 : Measurable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ X₁ z.1 z.2 - X₂ z.1 z.2) :=
          (((wienerItoProcess_predictable T x₀ β₁ γ₁).sub
            (wienerItoProcess_predictable T x₀ β₂ γ₂)).mono
            wienerFiltration.predictable_le_prod).measurable
        have hset : MeasurableSet {z : ℝ≥0 × C(ℝ≥0, ℝ) | ΔX z.1 z.2 = X₁ z.1 z.2 - X₂ z.1 z.2} :=
          measurableSet_eq_fun hm1 hm2
        rw [Measure.ae_prod_iff_ae_ae hset]
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ hΔX_eq s hs.2
      let μT_prod : Measure (ℝ≥0 × C(ℝ≥0, ℝ)) :=
        (brownianTimeMeasure.restrict (Set.Ioc 0 T)).prod wienerMeasure
      have hβ_prod : ⇑Δβ =ᵐ[μT_prod] fun z ↦ b z.1 (X₁ z.1 z.2) - b z.1 (X₂ z.1 z.2) :=
        ae_of_ae_trim wienerFiltration.predictable_le_prod hβ_eq
      have hγ_prod : ⇑Δγ =ᵐ[μT_prod] fun z ↦ σ z.1 (X₁ z.1 z.2) - σ z.1 (X₂ z.1 z.2) :=
        ae_of_ae_trim wienerFiltration.predictable_le_prod hγ_eq
      have hT_prod : ∀ᵐ z ∂μT_prod, z.1 ≤ T :=
        (Measure.quasiMeasurePreserving_fst
          (μ := brownianTimeMeasure.restrict (Set.Ioc 0 T)) (ν := wienerMeasure)).ae
          ((ae_restrict_mem measurableSet_Ioc).mono fun _ hs ↦ hs.2)
      have hdrift_bd : ∀ᵐ z ∂μT_prod, m.φ' (ΔX z.1 z.2) * Δβ z ≤ L_b * |ΔX z.1 z.2| := by
        filter_upwards [hβ_prod, hprod_eq, hT_prod] with z hbz hxz hzT
        calc m.φ' (ΔX z.1 z.2) * Δβ z
            ≤ |m.φ' (ΔX z.1 z.2) * Δβ z| := le_abs_self _
          _ = |m.φ' (ΔX z.1 z.2)| * |Δβ z| := abs_mul _ _
          _ ≤ 1 * |b z.1 (X₁ z.1 z.2) - b z.1 (X₂ z.1 z.2)| := by
              rw [hbz]; exact mul_le_mul_of_nonneg_right (m.abs_deriv_le _) (abs_nonneg _)
          _ ≤ L_b * |X₁ z.1 z.2 - X₂ z.1 z.2| := by rw [one_mul]; exact hb_lip z.1 hzT _ _
          _ = L_b * |ΔX z.1 z.2| := by rw [hxz]
      have hdiff_bd : ∀ᵐ z ∂μT_prod,
          (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * (Δγ z) ^ 2) ≤ 1 / ((k : ℝ) + 1) := by
        filter_upwards [hγ_prod, hprod_eq, hT_prod] with z hgz hxz hzT
        have hsq : (Δγ z) ^ 2 ≤ ρ |ΔX z.1 z.2| ^ 2 := by
          rw [hgz, ← sq_abs (σ z.1 (X₁ z.1 z.2) - σ z.1 (X₂ z.1 z.2)), hxz]
          exact pow_le_pow_left₀ (abs_nonneg _) (hσ_mod z.1 hzT _ _) 2
        calc (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * (Δγ z) ^ 2)
            ≤ (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * ρ |ΔX z.1 z.2| ^ 2) :=
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hsq (m.second_nonneg _)) (by norm_num)
          _ ≤ (1 / 2 : ℝ) * (2 / ((k : ℝ) + 1)) :=
              mul_le_mul_of_nonneg_left (m.second_mul_sq_le _) (by norm_num)
          _ = 1 / ((k : ℝ) + 1) := by ring
      have hint_M : Integrable (fun ω ↦ wienerItoIntegralProcess T Γ t ω) wienerMeasure :=
        (wienerItoIntegralProcess_memLp T Γ ht).integrable one_le_two
      have hμ_le : (brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure ≤ μT_prod :=
        Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right ht) le_rfl) le_rfl
      have hI_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          m.φ' (ΔX z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * Δγ z ^ 2))
          ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) := by
        have hβ_lp := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δβ)
        have hγ_lp := memLp_of_memLp_trim wienerFiltration.predictable_le_prod (Lp.memLp Δγ)
        have h1 : Integrable (fun z ↦ m.φ' (ΔX z.1 z.2) * Δβ z) μT_prod :=
          (hβ_lp.integrable one_le_two).norm.mono'
            (((m.cont_φ'.comp_stronglyMeasurable
              (wienerItoProcess_predictable T 0 Δβ Δγ)).mul
              (Lp.stronglyMeasurable Δβ)).mono
              wienerFiltration.predictable_le_prod).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul]
              exact (mul_le_mul_of_nonneg_right (m.abs_deriv_le _) (abs_nonneg _)).trans_eq
                (one_mul _))
        have h2 : Integrable (fun z ↦ (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * Δγ z ^ 2)) μT_prod :=
          (hγ_lp.integrable_sq.const_mul (|C₂| / 2)).mono'
            ((stronglyMeasurable_const.mul ((m.cont_φ''.comp_stronglyMeasurable
              (wienerItoProcess_predictable T 0 Δβ Δγ)).mul
              ((Lp.stronglyMeasurable Δγ).pow 2))).mono
              wienerFiltration.predictable_le_prod).aestronglyMeasurable
            (ae_of_all _ fun z ↦ by
              rw [Real.norm_eq_abs, abs_mul, abs_mul,
                abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2),
                abs_of_nonneg (sq_nonneg (Δγ z))]
              have h1' : m.φ'' (ΔX z.1 z.2) ≤ |C₂| :=
                (le_abs_self _).trans ((hC₂ (ΔX z.1 z.2)).trans (le_abs_self C₂))
              have h2' := mul_le_mul_of_nonneg_right h1' (sq_nonneg (Δγ z))
              have h3' : 0 ≤ m.φ'' (ΔX z.1 z.2) := m.second_nonneg _
              rw [abs_of_nonneg h3']
              linarith)
        exact (h1.add h2).mono_measure hμ_le
      have hfin_t : IsFiniteMeasure (brownianTimeMeasure.restrict (Set.Ioc 0 t)) := ⟨by
        simp [show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
          MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
      have hR_prod : Integrable (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦
          L_b * |ΔX z.1 z.2| + 1 / ((k : ℝ) + 1))
          ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) :=
        ((hX_int_prod t ht).const_mul L_b).add (integrable_const _)
      have h_eq_E := integral_congr_ae (hito.mono fun ω hω ↦ by
        simp only [hφ0, sub_zero, zero_add] at hω; exact hω)
      rw [h_eq_E, integral_add hint_M hI_prod.integral_prod_right,
        wienerItoIntegralProcess_integral_eq_zero ht Γ, zero_add,
        ← integral_prod_symm _ hI_prod]
      have hbound_prod : ∀ᵐ z ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure),
          m.φ' (ΔX z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * Δγ z ^ 2) ≤
            L_b * |ΔX z.1 z.2| + 1 / ((k : ℝ) + 1) := by
        have hT' : ∀ᵐ z ∂μT_prod,
            m.φ' (ΔX z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * Δγ z ^ 2) ≤
              L_b * |ΔX z.1 z.2| + 1 / ((k : ℝ) + 1) :=
          (hdrift_bd.and hdiff_bd).mono fun _ hz ↦ add_le_add hz.1 hz.2
        rw [ae_iff] at hT' ⊢
        exact nonpos_iff_eq_zero.mp ((hμ_le _).trans_eq hT')
      calc ∫ z, (m.φ' (ΔX z.1 z.2) * Δβ z + (1 / 2 : ℝ) * (m.φ'' (ΔX z.1 z.2) * Δγ z ^ 2))
            ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure)
          ≤ ∫ z, (L_b * |ΔX z.1 z.2| + 1 / ((k : ℝ) + 1))
            ∂((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure) :=
            integral_mono_ae hI_prod hR_prod hbound_prod
        _ = L_b * (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, |ΔX s ω| ∂wienerMeasure)
              ∂brownianTimeMeasure) + (t : ℝ) / ((k : ℝ) + 1) := by
            rw [integral_add ((hX_int_prod t ht).const_mul L_b) (integrable_const _),
              integral_const_mul, integral_prod _ (hX_int_prod t ht), integral_const]
            have hvol_t : ((brownianTimeMeasure.restrict (Set.Ioc 0 t)).prod wienerMeasure)
                Set.univ = ENNReal.ofReal (t : ℝ) := by
              rw [← Set.univ_prod_univ, Measure.prod_prod, Measure.restrict_apply_univ,
                measure_univ, mul_one,
                show brownianTimeMeasure = MathFin.ItoIntegralL2.timeMeasure from rfl,
                MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero]
            rw [Measure.real, hvol_t, ENNReal.toReal_ofReal t.coe_nonneg, smul_eq_mul]
            ring
    have hLHS_lim : Tendsto (fun k : ℕ ↦ ∫ ω, (hmoll k).some.φ (ΔX t ω) ∂wienerMeasure)
        atTop (𝓝 (∫ ω, |ΔX t ω| ∂wienerMeasure)) := by
      have hX := (wienerItoProcess_memLp T 0 Δβ Δγ ht).integrable one_le_two
      refine tendsto_integral_of_dominated_convergence (fun ω ↦ |ΔX t ω| + 1)
        (fun k ↦ (hmoll k).some.cont_φ.comp_aestronglyMeasurable hX.aestronglyMeasurable)
        (hX.norm.add (integrable_const 1))
        (fun k ↦ ae_of_all _ fun ω ↦ by
          have h1 := (hmoll k).some.approx_upper (ΔX t ω)
          have h2 := (hmoll k).some.approx_lower (ΔX t ω)
          have ha1 : a k ≤ 1 := (ha_pow k).trans (by
            exact pow_le_one₀ (by norm_num) (by norm_num))
          rw [Real.norm_eq_abs, abs_le]
          exact ⟨by linarith [abs_nonneg (ΔX t ω)], by linarith⟩)
        (ae_of_all _ fun ω ↦ by
          have hpow : Tendsto (fun k : ℕ ↦ (1 / 2 : ℝ) ^ k) atTop (𝓝 0) :=
            tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
          have ha_lim : Tendsto a atTop (𝓝 0) :=
            squeeze_zero (fun k ↦ (ha_pos k).le) ha_pow hpow
          exact tendsto_of_tendsto_of_tendsto_of_le_of_le
            (by simpa using tendsto_const_nhds.sub ha_lim) tendsto_const_nhds
            (fun k ↦ (hmoll k).some.approx_lower _)
            (fun k ↦ (hmoll k).some.approx_upper _))
    have hRHS_lim : Tendsto (fun k : ℕ ↦
        L_b * (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, |ΔX s ω| ∂wienerMeasure)
          ∂brownianTimeMeasure) + (t : ℝ) / ((k : ℝ) + 1))
        atTop (𝓝 (L_b * (∫ s in Set.Ioc (0 : ℝ≥0) t, (∫ ω, |ΔX s ω| ∂wienerMeasure)
          ∂brownianTimeMeasure))) := by
      have h0 : Tendsto (fun k : ℕ ↦ (t : ℝ) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
        simpa only [mul_zero] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (t : ℝ)
      simpa only [add_zero, mul_one_div] using tendsto_const_nhds.add h0
    exact le_of_tendsto_of_tendsto hLHS_lim hRHS_lim (Eventually.of_forall hstep)
  -- Conclude `𝔼[|ΔX t|] = 0` for all `t ≤ T` via Grönwall, then upgrade by path continuity!
  let φ : ℝ → ℝ := fun r ↦ ∫ ω, |ΔX (Real.toNNReal r) ω| ∂wienerMeasure
  have hφ_cont : ContinuousOn φ (Icc 0 (T : ℝ)) := by
    refine continuousOn_of_dominated (bound := S) ?_ ?_ hS_int ?_
    · intro r hr
      exact ((wienerItoProcess_memLp T 0 Δβ Δγ
        (Real.toNNReal_le_iff_le_coe.mpr hr.2)).integrable one_le_two).norm.aestronglyMeasurable
    · intro r hr
      exact hS_bdd.mono fun ω hω ↦ by
        rw [Real.norm_eq_abs, abs_abs]
        exact hω (Real.toNNReal r) (Real.toNNReal_le_iff_le_coe.mpr hr.2)
    · filter_upwards [wienerItoProcess_continuousOn T 0 Δβ Δγ] with ω hc
      exact (continuous_abs.comp_continuousOn hc).comp continuous_real_toNNReal.continuousOn
        fun r hr ↦ ⟨zero_le, Real.toNNReal_le_iff_le_coe.mpr hr.2⟩
  have hφ_le : ∀ r ∈ Icc (0 : ℝ) (T : ℝ), φ r ≤ L_b * ∫ s in (0 : ℝ)..r, φ s := fun r hr ↦ by
    have htT : Real.toNNReal r ≤ T := Real.toNNReal_le_iff_le_coe.mpr hr.2
    have h1 := hE_le (Real.toNNReal r) htT
    have heq : ∫ s in Set.Ioc (0 : ℝ≥0) (Real.toNNReal r), (∫ ω, |ΔX s ω| ∂wienerMeasure)
          ∂brownianTimeMeasure = ∫ s in (0 : ℝ)..r, φ s := by
      rw [intervalIntegral.integral_of_le hr.1]
      have hme : MeasurableEmbedding ((↑) : ℝ≥0 → ℝ) :=
        NNReal.isClosedEmbedding_coe.measurableEmbedding
      have hmap : Measure.map ((↑) : ℝ≥0 → ℝ) MathFin.ItoIntegralL2.timeMeasure =
          volume.restrict (Set.Ici (0 : ℝ)) := by
        ext t ht
        rw [Measure.map_apply hme.measurable ht, MathFin.ItoIntegralL2.timeMeasure,
          Measure.comap_apply ((↑) : ℝ≥0 → ℝ) hme.injective
            (fun s hs ↦ hme.measurableSet_image.mpr hs) volume (hme.measurable ht),
          Measure.restrict_apply ht]
        congr 1; rw [Set.image_preimage_eq_inter_range, NNReal.range_coe]
      have hIoc_m : MeasurableSet (Set.Ioc (0 : ℝ) r) := measurableSet_Ioc
      have hpre : ((↑) : ℝ≥0 → ℝ) ⁻¹' Set.Ioc 0 r = Set.Ioc 0 (Real.toNNReal r) := by
        ext s; simp only [Set.mem_preimage, Set.mem_Ioc, NNReal.coe_pos,
          Real.le_toNNReal_iff_coe_le hr.1]
      have hmap_r : (MathFin.ItoIntegralL2.timeMeasure.restrict
          (Set.Ioc (0 : ℝ≥0) (Real.toNNReal r))).map ((↑) : ℝ≥0 → ℝ) =
          volume.restrict (Set.Ioc (0 : ℝ) r) := by
        rw [← hpre, ← Measure.restrict_map hme.measurable hIoc_m, hmap,
          Measure.restrict_restrict hIoc_m,
          Set.inter_eq_self_of_subset_left (fun x hx ↦ hx.1.le)]
      have hφ_aem : AEStronglyMeasurable φ (volume.restrict (Set.Ioc (0 : ℝ) r)) :=
        ((hφ_cont.mono (Icc_subset_Icc_right hr.2)).aestronglyMeasurable
          measurableSet_Icc).mono_measure (Measure.restrict_mono Set.Ioc_subset_Icc_self le_rfl)
      have h := MeasureTheory.integral_map (μ := MathFin.ItoIntegralL2.timeMeasure.restrict
          (Set.Ioc (0 : ℝ≥0) (Real.toNNReal r))) (φ := ((↑) : ℝ≥0 → ℝ)) (f := φ)
        hme.measurable.aemeasurable (hmap_r.symm ▸ hφ_aem)
      rw [hmap_r] at h
      exact (integral_congr_ae (ae_of_all _ fun s ↦ by simp [φ])).trans h.symm
    simpa only [φ, heq] using h1
  have hE_zero : ∀ t ≤ T, ∫ ω, |ΔX t ω| ∂wienerMeasure = 0 := fun t ht ↦ by
    simpa [φ] using gronwall_zero_on_Icc T.coe_nonneg hLb hφ_cont
      (fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _) hφ_le (t : ℝ) ⟨t.coe_nonneg, ht⟩
  have hX_ae : ∀ t ≤ T, X₁ t =ᵐ[wienerMeasure] X₂ t := fun t ht ↦ by
    have h0 := (integral_eq_zero_iff_of_nonneg (fun ω ↦ abs_nonneg (ΔX t ω))
      ((wienerItoProcess_memLp T 0 Δβ Δγ ht).integrable one_le_two).norm).mp (hE_zero t ht)
    filter_upwards [h0, hΔX_eq t ht] with ω hω heq
    have : X₁ t ω - X₂ t ω = 0 := by rw [← heq]; exact abs_eq_zero.mp hω
    linarith
  exact MathFin.FilteredIto.ae_forall_eq_of_continuousOn T
    (wienerItoProcess_continuousOn T x₀ β₁ γ₁)
    (wienerItoProcess_continuousOn T x₀ β₂ γ₂) (fun t ht ↦ hX_ae t ht)

/-- **Hölder Pathwise Uniqueness Corollary** (`α ∈ [1/2, 1]`):
if `b` is `L_b`-Lipschitz and `|σ(s, x) - σ(s, y)| ≤ C |x - y|^α` (`α ∈ [1/2, 1]`),
then any two strong Itô solutions with the same initial condition are indistinguishable.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem yamada_watanabe_pathwise_unique_holder {T : ℝ≥0} {x₀ L_b C α : ℝ}
    {b σ : ℝ≥0 → ℝ → ℝ}
    (hLb : 0 ≤ L_b) (hC : 0 < C) (hα_lo : 1 / 2 ≤ α) (hα_hi : α ≤ 1)
    (hb_lip : ∀ s ≤ T, ∀ x y : ℝ, |b s x - b s y| ≤ L_b * |x - y|)
    (hσ_hol : ∀ s ≤ T, ∀ x y : ℝ, |σ s x - σ s y| ≤ C * |x - y| ^ α)
    (β₁ γ₁ β₂ γ₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hβ₁ : ⇑β₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ b z.1 (wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hβ₂ : ⇑β₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ b z.1 (wienerItoProcess T x₀ β₂ γ₂ z.1 z.2))
    (hγ₁ : ⇑γ₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ σ z.1 (wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hγ₂ : ⇑γ₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ σ z.1 (wienerItoProcess T x₀ β₂ γ₂ z.1 z.2)) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ β₁ γ₁ t ω = wienerItoProcess T x₀ β₂ γ₂ t ω :=
  yamada_watanabe_pathwise_unique hLb hb_lip
    (isYamadaWatanabeModulus_rpow hC hα_lo hα_hi) hσ_hol β₁ γ₁ β₂ γ₂ hβ₁ hβ₂ hγ₁ hγ₂

/-- **CIR / Feller / Squared-Bessel Pathwise Uniqueness**:
for any `κ, θ, ξ : ℝ`, the Cox–Ingersoll–Ross SDE
`dX_t = κ (θ - X_t) dt + ξ √|X_t| dW_t` enjoys unconditional pathwise uniqueness on `[0, T]`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 2.13" (relation := adapted)]
theorem cir_pathwise_unique {T : ℝ≥0} (x₀ κ θ ξ : ℝ)
    (β₁ γ₁ β₂ γ₂ : PredictableL2 wienerMeasure wienerFiltration T)
    (hβ₁ : ⇑β₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ κ * (θ - wienerItoProcess T x₀ β₁ γ₁ z.1 z.2))
    (hβ₂ : ⇑β₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ κ * (θ - wienerItoProcess T x₀ β₂ γ₂ z.1 z.2))
    (hγ₁ : ⇑γ₁ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ ξ * Real.sqrt |wienerItoProcess T x₀ β₁ γ₁ z.1 z.2|)
    (hγ₂ : ⇑γ₂ =ᵐ[trimMeasureT (μ := wienerMeasure) T wienerFiltration]
      fun z ↦ ξ * Real.sqrt |wienerItoProcess T x₀ β₂ γ₂ z.1 z.2|) :
    ∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T,
      wienerItoProcess T x₀ β₁ γ₁ t ω = wienerItoProcess T x₀ β₂ γ₂ t ω := by
  have hb_lip : ∀ s ≤ T, ∀ x y : ℝ, |κ * (θ - x) - κ * (θ - y)| ≤ |κ| * |x - y| :=
    fun _ _ x y ↦ by
      rw [show κ * (θ - x) - κ * (θ - y) = -κ * (x - y) by ring, abs_mul, abs_neg]
  have hσ_mod : ∀ s ≤ T, ∀ x y : ℝ,
      abs (ξ * Real.sqrt |x| - ξ * Real.sqrt |y|) ≤ (|ξ| + 1) * Real.sqrt |x - y| :=
    fun _ _ x y ↦ by
      rw [show ξ * Real.sqrt |x| - ξ * Real.sqrt |y| = ξ * (Real.sqrt |x| - Real.sqrt |y|) by ring,
        abs_mul]
      calc |ξ| * abs (Real.sqrt |x| - Real.sqrt |y|)
          ≤ |ξ| * Real.sqrt |x - y| :=
            mul_le_mul_of_nonneg_left (cir_sqrt_holder x y) (abs_nonneg ξ)
        _ ≤ (|ξ| + 1) * Real.sqrt |x - y| :=
            mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  exact yamada_watanabe_pathwise_unique (abs_nonneg κ) hb_lip
    (isYamadaWatanabeModulus_sqrt (by positivity : 0 < |ξ| + 1)) hσ_mod
    β₁ γ₁ β₂ γ₂ hβ₁ hβ₂ hγ₁ hγ₂

end PathwiseUniqueness

section YamadaWatanabeImplication

/-- **Yamada–Watanabe Joint Coupling** on the canonical Polish product path space
`X × W × Z`: glues two weak-solution joint laws `π₁ : Measure (X × W)` and `π₂ : Measure (W × Z)`
sharing the same driving Brownian marginal `π₁.snd = π₂.fst` into a single triple probability
measure `Q = couplingGlue π₁ π₂` preserving both pair marginals exactly!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021 "Theorem 21.14" (relation := adapted)]
theorem yamada_watanabe_joint_coupling
    {X W Z : Type*} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Z]
    [StandardBorelSpace X] [StandardBorelSpace Z] [Nonempty X] [Nonempty Z]
    (π₁ : Measure (X × W)) [IsProbabilityMeasure π₁]
    (π₂ : Measure (W × Z)) [IsProbabilityMeasure π₂]
    (hW : π₁.snd = π₂.fst) :
    (couplingGlue π₁ π₂).map (fun p ↦ (p.1, p.2.1)) = π₁ ∧
      (couplingGlue π₁ π₂).map Prod.snd = π₂ ∧
      (couplingGlue π₁ π₂).map (fun p ↦ p.2.1) = π₁.snd := by
  have hm := couplingGlue_marginals π₁ π₂ hW
  refine ⟨hm.1, hm.2, ?_⟩
  have h1 := congrArg (fun m : Measure (X × W) ↦ m.map Prod.snd) hm.1
  rw [Measure.map_map measurable_snd (by fun_prop)] at h1
  simpa only [Function.comp_def, Measure.snd] using h1

/-- **Yamada–Watanabe Uniqueness in Law**:
if pathwise uniqueness holds on the glued coupling `couplingGlue π₁ π₂`
(`∀ᵐ p, p.1 = p.2.2`), then the two weak solutions have identical joint laws
`π₁ = π₂.map Prod.swap` and identical state marginals `π₁.fst = π₂.snd`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Proposition 3.20" (relation := adapted)]
theorem yamada_watanabe_uniqueness_in_law
    {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [StandardBorelSpace X] [Nonempty X]
    (π₁ : Measure (X × W)) [IsProbabilityMeasure π₁]
    (π₂ : Measure (W × X)) [IsProbabilityMeasure π₂]
    (hW : π₁.snd = π₂.fst)
    (hpu : ∀ᵐ p ∂couplingGlue π₁ π₂, p.1 = p.2.2) :
    π₁ = π₂.map Prod.swap ∧ π₁.fst = π₂.snd := by
  have hm := couplingGlue_marginals π₁ π₂ hW
  have hjoint : π₁ = π₂.map Prod.swap := by
    calc π₁ = (couplingGlue π₁ π₂).map (fun p ↦ (p.1, p.2.1)) := hm.1.symm
      _ = (couplingGlue π₁ π₂).map (Prod.swap ∘ Prod.snd) :=
          Measure.map_congr (hpu.mono fun p hp ↦ by
            simp only [Function.comp_def, hp]; rfl)
      _ = ((couplingGlue π₁ π₂).map Prod.snd).map Prod.swap :=
          (Measure.map_map measurable_swap measurable_snd).symm
      _ = π₂.map Prod.swap := by rw [hm.2]
  refine ⟨hjoint, ?_⟩
  have h := congrArg Measure.fst hjoint
  exact h.trans Measure.fst_map_swap

/-- **Yamada–Watanabe Dirac Collapse & Measurable Selector** (core of Yamada–Watanabe 1971):
on ANY standard Borel space `X` (`[StandardBorelSpace X] [Nonempty X]`), if the self-gluing
`couplingGlue π (π.map Prod.swap)` of a probability measure `π : Measure (X × W)` concentrates
on the diagonal `{p | p.1 = p.2.2}`, then there exists a **genuinely Borel measurable** map
`F : W → X` such that `∀ᵐ p ∂π, p.1 = F p.2` and `π.fst = π.snd.map F`!

Proof: disintegrate `π.map Prod.swap = ν ⊗ₘ K` (`K := (π.map Prod.swap).condKernel`).
Diagonal concentration gives `(K w).prod (K w) {(x, z) | x ≠ z} = 0` for `ν`-a.e. `w`.
Embed `X` measurably into `ℝ` via `e := embeddingReal X`, let `g := Real.arctan ∘ e`
(bounded, injective, measurable), and define `m(w) := ∫ x, g x ∂(K w)` (measurable!).
By Fubini, `∫ (g x - m w)² ∂(K w) = ½ ∫∫ (g x - g z)² ∂(K w) ∂(K w) = 0`, so `K w`-a.e. `x`
satisfies `g x = m w`, hence `x = F w` where `F(w) = e⁻¹ (tan (m w))` is Borel measurable!
Adapted from [kallenberg2021]; differs from the cited statement in formalization scope. -/
@[main_result, cite kallenberg2021 "Theorem 21.14" (relation := adapted)]
theorem yamada_watanabe_dirac_of_diag
    {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [StandardBorelSpace X] [Nonempty X]
    (π : Measure (X × W)) [IsProbabilityMeasure π]
    (hdiag : ∀ᵐ p ∂couplingGlue π (π.map Prod.swap), p.1 = p.2.2) :
    ∃ F : W → X, Measurable F ∧
      (∀ᵐ p ∂π, p.1 = F p.2) ∧
      π.fst = π.snd.map F := by
  let ν : Measure W := π.snd
  let πs : Measure (W × X) := π.map Prod.swap
  let K : Kernel W X := πs.condKernel
  have hdis : ν ⊗ₘ K = πs := by
    have h := πs.disintegrate K
    have hfst : πs.fst = ν := by dsimp only [πs, ν]; exact Measure.fst_map_swap
    rwa [hfst] at h
  -- Push the diagonal property to `ν ⊗ₘ (K ×ₖ K)`.
  let e0 : X → ℝ := embeddingReal X
  have he0 : MeasurableEmbedding e0 := measurableEmbedding_embeddingReal X
  have hdiag_eq_set : MeasurableSet {q : X × X | q.1 = q.2} := by
    have hpre : {q : X × X | q.1 = q.2} =
        (fun q : X × X ↦ (e0 q.1, e0 q.2)) ⁻¹' Set.diagonal ℝ := by
      ext q; simp [he0.injective.eq_iff]
    rw [hpre]
    exact ((he0.measurable.comp measurable_fst).prodMk
      (he0.measurable.comp measurable_snd)) (measurableSet_diagonal (α := ℝ))
  have hdiag_set : MeasurableSet {q : X × X | q.1 ≠ q.2} := hdiag_eq_set.compl
  have hkk_zero : (ν ⊗ₘ (K ×ₖ K)) {p : W × (X × X) | p.2.1 ≠ p.2.2} = 0 := by
    have h1 : couplingGlue π πs = (ν ⊗ₘ (K ×ₖ K)).map (fun p : W × (X × X) ↦ (p.2.1, p.1, p.2.2)) :=
      rfl
    have h2 : (couplingGlue π πs) {p : X × W × X | p.1 ≠ p.2.2} = 0 := by
      simpa only [ae_iff, not_not] using hdiag
    have hmeas_rot : Measurable (fun p : W × (X × X) ↦ (p.2.1, p.1, p.2.2)) := by fun_prop
    rw [h1, Measure.map_apply hmeas_rot (by
      exact (measurable_fst.prodMk (measurable_snd.comp measurable_snd)) hdiag_set)] at h2
    exact h2
  have hkk_ae : ∀ᵐ w ∂ν, ((K w).prod (K w)) {q : X × X | q.1 ≠ q.2} = 0 := by
    have hmp := Measure.compProd_apply (μ := ν) (κ := K ×ₖ K)
      (measurable_snd hdiag_set)
    rw [show Prod.snd ⁻¹' {q : X × X | q.1 ≠ q.2} = {p : W × (X × X) | p.2.1 ≠ p.2.2} from rfl,
      hkk_zero] at hmp
    have hlint : ∫⁻ w, (K ×ₖ K) w {q : X × X | q.1 ≠ q.2} ∂ν = 0 := hmp.symm
    have hmeas_f : Measurable (fun w ↦ (K ×ₖ K) w {q : X × X | q.1 ≠ q.2}) :=
      Kernel.measurable_coe (K ×ₖ K) hdiag_set
    exact (lintegral_eq_zero_iff hmeas_f).mp hlint |>.mono fun w hw ↦ by
      simpa only [Kernel.prod_apply, Pi.zero_apply] using hw
  -- Bounded injective measurable embedding `g = arctan ∘ embeddingReal X`.
  let e : X → ℝ := embeddingReal X
  have he : MeasurableEmbedding e := measurableEmbedding_embeddingReal X
  let g : X → ℝ := fun x ↦ Real.arctan (e x)
  have hg_meas : Measurable g := Real.continuous_arctan.measurable.comp he.measurable
  have hg_inj : Function.Injective g :=
    Real.arctan_injective.comp he.injective
  have hg_bd : ∀ x, |g x| ≤ Real.pi / 2 := fun x ↦
    abs_le.mpr ⟨(Real.neg_pi_div_two_lt_arctan _).le, (Real.arctan_lt_pi_div_two _).le⟩
  -- Measurable conditional mean `m(w) = ∫ x, g x ∂(K w)`.
  let m : W → ℝ := fun w ↦ ∫ x, g x ∂(K w)
  have hm_meas : Measurable m := (hg_meas.stronglyMeasurable.integral_kernel).measurable
  -- Construct Borel measurable inverse `F(w) = e⁻¹(tan(m w))`.
  have hrange_m : MeasurableSet (Set.range e) := he.measurableSet_range
  let invE : ℝ → X := fun r ↦
    by
      classical
      exact if h : r ∈ Set.range e then h.choose else Classical.arbitrary X
  have hinvE_eq : ∀ x : X, invE (e x) = x := fun x ↦ by
    classical
    have hmem : e x ∈ Set.range e := ⟨x, rfl⟩
    dsimp only [invE]; rw [dite_eq_left hmem]
    exact he.injective hmem.choose_spec
  have hinvE_meas : Measurable invE := by
    intro s hs
    have hpre : invE ⁻¹' s = (e '' s) ∪ ((Set.range e)ᶜ ∩ {r | Classical.arbitrary X ∈ s}) := by
      ext r
      by_cases hr : r ∈ Set.range e
      · obtain ⟨x, rfl⟩ := hr
        simp only [Set.mem_preimage, hinvE_eq, Set.mem_union, Set.mem_image,
          Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_range_self, not_true_eq_false,
          false_and, or_false]
        exact ⟨fun hx ↦ ⟨x, hx, rfl⟩, fun ⟨y, hy, hye⟩ ↦ he.injective hye ▸ hy⟩
      · classical
        have hdef : invE r = Classical.arbitrary X := by dsimp only [invE]; rw [dite_eq_right hr]
        simp only [Set.mem_preimage, hdef, Set.mem_union, Set.mem_image, Set.mem_inter_iff,
          Set.mem_compl_iff, hr, not_false_eq_true, true_and]
        exact ⟨fun h ↦ Or.inr h, fun h ↦ by
          rcases h with ⟨x, _, rfl⟩ | h
          · exact absurd ⟨x, rfl⟩ hr
          · exact h⟩
    rw [hpre]
    refine (he.measurableSet_image.mpr hs).union (hrange_m.compl.inter ?_)
    by_cases hc : Classical.arbitrary X ∈ s
    · simp [hc]
    · simp [hc]
  let F : W → X := fun w ↦ invE (Real.tan (m w))
  have htan_meas : Measurable Real.tan := by
    have : Real.tan = fun x ↦ Real.sin x / Real.cos x := by
      ext x; exact Real.tan_eq_sin_div_cos x
    rw [this]; exact Real.continuous_sin.measurable.div Real.continuous_cos.measurable
  have hF_meas : Measurable F := hinvE_meas.comp (htan_meas.comp hm_meas)
  -- For `ν`-a.e. `w`, `K w`-a.e. `x` satisfies `g x = m w`, hence `x = F w`!
  have hK_ae : ∀ᵐ w ∂ν, ∀ᵐ x ∂(K w), x = F w := by
    refine hkk_ae.mono fun w hw ↦ ?_
    have hg_int : Integrable g (K w) :=
      (integrable_const (Real.pi / 2)).mono' hg_meas.aestronglyMeasurable
        (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact hg_bd x)
    have hvar_zero : ∫ x, (g x - m w) ^ 2 ∂(K w) = 0 := by
      have hsq_int : Integrable (fun x ↦ g x ^ 2) (K w) :=
        (integrable_const ((Real.pi / 2) ^ 2)).mono' (hg_meas.pow_const 2).aestronglyMeasurable
          (ae_of_all _ fun x ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd x) 2)
      have hprod_sq_zero : ∫ q : X × X, (g q.1 - g q.2) ^ 2 ∂((K w).prod (K w)) = 0 := by
        refine integral_eq_zero_of_ae ?_
        have hdiag_eq : ∀ᵐ q ∂((K w).prod (K w)), q.1 = q.2 := by
          simpa only [ae_iff, not_not] using hw
        exact hdiag_eq.mono fun q hq ↦ by simp [hq]
      have hprod_int : Integrable (fun q : X × X ↦ (g q.1 - g q.2) ^ 2) ((K w).prod (K w)) :=
        (integrable_const (Real.pi ^ 2)).mono'
          ((hg_meas.comp measurable_fst).sub (hg_meas.comp measurable_snd) |>.pow_const
            2).aestronglyMeasurable
          (ae_of_all _ fun q ↦ by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            have : |g q.1 - g q.2| ≤ Real.pi := by
              linarith [abs_sub (g q.1) (g q.2), hg_bd q.1, hg_bd q.2]
            exact pow_le_pow_left₀ (abs_nonneg _) this 2)
      have hcalc : ∫ q : X × X, (g q.1 - g q.2) ^ 2 ∂((K w).prod (K w)) =
          2 * ∫ x, (g x - m w) ^ 2 ∂(K w) := by
        have hL : ∫ q : X × X, (g q.1 - g q.2) ^ 2 ∂((K w).prod (K w)) =
            2 * (∫ x, g x ^ 2 ∂(K w)) - 2 * (m w) ^ 2 := by
          rw [integral_prod _ hprod_int]
          have hinner (x : X) :
              ∫ z, (g x - g z) ^ 2 ∂(K w) =
                g x ^ 2 - 2 * g x * m w + ∫ z, g z ^ 2 ∂(K w) := by
            have heq : (fun z ↦ (g x - g z) ^ 2) =
                fun z ↦ (g x ^ 2 - 2 * g x * g z) + g z ^ 2 := by ext z; ring
            have hsub_i : Integrable (fun z ↦ g x ^ 2 - 2 * g x * g z) (K w) :=
              (integrable_const (g x ^ 2)).sub (hg_int.const_mul (2 * g x))
            rw [heq, integral_add hsub_i hsq_int,
              integral_sub (integrable_const (g x ^ 2)) (hg_int.const_mul (2 * g x)),
              integral_const, integral_const_mul]
            simp only [Measure.real, measure_univ, ENNReal.toReal_one,
              smul_eq_mul, m]; ring
          simp_rw [hinner]
          have hmul_int : Integrable (fun x ↦ 2 * g x * m w) (K w) :=
            (hg_int.const_mul (2 * m w)).congr (ae_of_all _ fun _ ↦ by ring)
          have hsub_o : Integrable (fun x ↦ g x ^ 2 - 2 * g x * m w) (K w) :=
            hsq_int.sub hmul_int
          have hmul_c : ∫ x, 2 * g x * m w ∂(K w) = 2 * m w * m w := by
            have he : (fun x ↦ 2 * g x * m w) = fun x ↦ (2 * m w) * g x := by ext x; ring
            rw [he, integral_const_mul]
          rw [integral_add hsub_o (integrable_const _),
            integral_sub hsq_int hmul_int, hmul_c, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one,
            smul_eq_mul]
          ring
        have hR : ∫ x, (g x - m w) ^ 2 ∂(K w) = (∫ x, g x ^ 2 ∂(K w)) - (m w) ^ 2 := by
          have heq : (fun x ↦ (g x - m w) ^ 2) =
              fun x ↦ (g x ^ 2 - 2 * m w * g x) + (m w) ^ 2 := by ext x; ring
          have hsub_r : Integrable (fun x ↦ g x ^ 2 - 2 * m w * g x) (K w) :=
            hsq_int.sub (hg_int.const_mul (2 * m w))
          rw [heq, integral_add hsub_r (integrable_const _),
            integral_sub hsq_int (hg_int.const_mul (2 * m w)),
            integral_const_mul, integral_const]
          simp only [Measure.real, measure_univ, ENNReal.toReal_one,
            smul_eq_mul]
          dsimp only [m]; ring
        rw [hL, hR]; ring
      linarith
    have hvar_int : Integrable (fun x ↦ (g x - m w) ^ 2) (K w) :=
      (integrable_const (Real.pi ^ 2)).mono'
        ((hg_meas.sub measurable_const).pow_const 2).aestronglyMeasurable
        (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
          have hm_bd : |m w| ≤ Real.pi / 2 := by
            have := norm_integral_le_of_norm_le_const (μ := K w) (f := g)
              (C := Real.pi / 2) (ae_of_all _ fun y ↦ by rw [Real.norm_eq_abs]; exact hg_bd y)
            simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one,
              mul_one] using this
          have : |g x - m w| ≤ Real.pi := by linarith [abs_sub (g x) (m w), hg_bd x, hm_bd]
          exact pow_le_pow_left₀ (abs_nonneg _) this 2)
    have h_ae_g : ∀ᵐ x ∂(K w), g x = m w :=
      ((integral_eq_zero_iff_of_nonneg (fun x ↦ sq_nonneg _) hvar_int).mp hvar_zero).mono
        fun x hx ↦ sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
    refine h_ae_g.mono fun x hx ↦ ?_
    have htan : Real.tan (m w) = e x := by rw [← hx]; exact Real.tan_arctan (e x)
    dsimp only [F]; rw [htan, hinvE_eq]
  -- Pull back `∀ᵐ (w, x) ∂(ν ⊗ₘ K), x = F w` to `π`.
  have hπs_ae : ∀ᵐ q ∂πs, q.2 = F q.1 := by
    rw [← hdis]
    have hmeas_eq : MeasurableSet {q : W × X | q.2 ≠ F q.1} :=
      (measurable_snd.prodMk (hF_meas.comp measurable_fst)) hdiag_set
    rw [ae_iff]; push Not
    have hmp := Measure.compProd_apply (μ := ν) (κ := K) hmeas_eq
    rw [hmp]
    refine (lintegral_eq_zero_iff (Kernel.measurable_kernel_prodMk_left hmeas_eq)).mpr ?_
    exact hK_ae.mono fun w hw ↦ by
      have : K w {x | x ≠ F w} = 0 := by simpa only [ae_iff, not_not] using hw
      exact this
  have hπ_ae : ∀ᵐ p ∂π, p.1 = F p.2 :=
    (ae_map_iff measurable_swap.aemeasurable
      ((measurable_snd.prodMk (hF_meas.comp measurable_fst)) hdiag_eq_set)).mp hπs_ae
  refine ⟨F, hF_meas, hπ_ae, ?_⟩
  have hmap : π.map Prod.fst = π.map (F ∘ Prod.snd) :=
    Measure.map_congr hπ_ae
  rw [Measure.fst, hmap, ← Measure.map_map hF_meas measurable_snd]; rfl

/-- **Yamada–Watanabe Theorem (1971) — Strong Existence & Uniqueness in Law**:
on any standard Borel path spaces `X, W` (`[StandardBorelSpace X] [Nonempty X]`),
given a weak solution `π : Measure (X × W)` with driving law `ν = π.snd`:
1. If pathwise uniqueness holds on the self-gluing `couplingGlue π (π.map Prod.swap)`,
   then there exists a **Borel measurable strong solution map** `F : W → X` with
   `∀ᵐ p ∂π, p.1 = F p.2` and `π.fst = ν.map F`.
2. For ANY second weak solution `π₂ : Measure (W × X)` with the same driving law `π₂.fst = ν`,
   if pathwise uniqueness holds on `couplingGlue π π₂`, then `π = π₂.map Prod.swap` and
   `π.fst = π₂.snd` (uniqueness in law!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991 "Chapter 5, Corollary 3.23" (relation := adapted)]
theorem yamada_watanabe_strong_of_weak
    {X W : Type*} [MeasurableSpace X] [MeasurableSpace W]
    [StandardBorelSpace X] [Nonempty X]
    (π : Measure (X × W)) [IsProbabilityMeasure π]
    (hpu_self : ∀ᵐ p ∂couplingGlue π (π.map Prod.swap), p.1 = p.2.2) :
    (∃ F : W → X, Measurable F ∧ (∀ᵐ p ∂π, p.1 = F p.2) ∧ π.fst = π.snd.map F) ∧
    (∀ (π₂ : Measure (W × X)) [IsProbabilityMeasure π₂],
      π.snd = π₂.fst →
      (∀ᵐ p ∂couplingGlue π π₂, p.1 = p.2.2) →
      π = π₂.map Prod.swap ∧ π.fst = π₂.snd) :=
  ⟨yamada_watanabe_dirac_of_diag π hpu_self,
   fun π₂ _ hW hpu ↦ yamada_watanabe_uniqueness_in_law π π₂ hW hpu⟩

end YamadaWatanabeImplication

end OptimizationDynamics.OptimalControl.Stochastic.YamadaWatanabe
