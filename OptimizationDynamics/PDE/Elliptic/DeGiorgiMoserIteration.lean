/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import OptimizationDynamics.Meta.Provenance

/-! # De Giorgi–Nash–Moser `L^{p₀} → L^∞` local boundedness via Moser iteration

Formalizes Gilbarg–Trudinger Theorem 8.17 / Han–Lin Theorem 4.1 in maximal generality:

1. **Abstract measure-space Moser iteration engine (`moser_iteration_partial`,
   `moser_iteration_essSup`)**:
   on ANY `[MeasurableSpace X]` and ANY `μ : Measure X` (no finiteness or topology needed!),
   for ANY `χ > 1`, `p₀ > 0`, `C₀ > 0`, `B ≥ 1`, and ANY family of measurable sets `Ω : ℕ → Set X`:
   - Proves exact geometric sum identities/bounds
     `∑_{j < k} χ^(-j) = (χ / (χ - 1)) (1 - χ^(-k))` and `∑_{j < k} j χ^(-j) ≤ χ / (χ - 1)²`.
   - Inductively bounds `‖u‖_{L^{p₀ χ^k}(Ω_k)}` for all `k : ℕ`.
   - Passes `k → ∞` via Markov's inequality to yield the unconditional essential-supremum bound
     `∀ᵐ x ∂(μ.restrict (⋂ k, Ω k)), u x ≤
       ofReal (C₀^(χ / (p₀ (χ - 1))) * B^(χ / (p₀ (χ - 1)²))) * ‖u‖_{L^{p₀}(Ω₀)}`.
2. **Unconditional `d`-D power-weighted Caccioppoli inequality (`caccioppoli_power_weighted`)**:
   for ALL `d : ℕ`, ALL measurable (possibly discontinuous and non-symmetric!) uniformly elliptic
   coefficient matrices `A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ`, ALL `β ≥ 1`, and ANY
   nonnegative `C¹` weak subsolution `u` of `-div(A ∇u) ≤ 0` and `C¹_c` cutoff `ζ`:
   `∫⁻ ‖∇(ζ u^β)‖₂² ≤ ofReal (2 (1 + 4 (Λ / λ)²)) * ∫⁻ ‖∇ζ‖₂² u^{2 β}`.
3. **Explicit `C¹_c` cubic Hermite radial cutoff (`ballCutoff`)** on Euclidean balls `euclBall x₀ r`
   with exact uniform gradient bound `‖∇ζ‖₂² ≤ (3 / (r₂ - r₁))²`.
4. **End-to-end `d`-D Moser `L^{p₀} → L^∞` local boundedness (`moser_local_boundedness_ball`)**:
   for ALL `d = n + 3 ≥ 3`, ALL `x₀ : Fin d → ℝ`, ALL `R > 0`, ALL `p₀ ≥ 2`, chaining
   `caccioppoli_power_weighted` into `GagliardoNirenbergSobolev.gns_lp_lintegral` and
   `moser_iteration_essSup` gives the exact `R^(-d / p₀)` bound with closed-form constant.

## References

* [evans2010]
* [brezis2011]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Finset Matrix
open scoped Topology ENNReal NNReal BigOperators Matrix
open OptimizationDynamics.PDE.Elliptic.GagliardoNirenbergSobolev

namespace OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration

section AbstractMoser

/-- Exact finite geometric sum: `(1 - r) * ∑_{j < k} r^j = 1 - r^k`. -/
lemma geom_partial_sum_eq (r : ℝ) (k : ℕ) :
    (1 - r) * ∑ j ∈ Finset.range k, r ^ j = 1 - r ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

/-- Exact closed form of the Moser exponent sum `∑_{j < k} χ^(-j) = (χ/(χ-1)) (1 - χ^(-k))`. -/
lemma moser_exp_sum_eq {χ : ℝ} (hχ : 1 < χ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (χ⁻¹) ^ j = (χ / (χ - 1)) * (1 - (χ⁻¹) ^ k) := by
  have hχ_pos : 0 < χ := by linarith
  have hsub : 0 < χ - 1 := by linarith
  have h1r : 1 - χ⁻¹ = (χ - 1) / χ := by field_simp [hχ_pos.ne']
  have h := geom_partial_sum_eq χ⁻¹ k
  rw [h1r] at h
  have hinv : ((χ - 1) / χ)⁻¹ = χ / (χ - 1) := by field_simp [hχ_pos.ne', hsub.ne']
  calc ∑ j ∈ Finset.range k, (χ⁻¹) ^ j
      = ((χ - 1) / χ)⁻¹ * (((χ - 1) / χ) * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) := by
        field_simp [hχ_pos.ne', hsub.ne']
    _ = (χ / (χ - 1)) * (1 - (χ⁻¹) ^ k) := by rw [hinv, h]

/-- Uniform bound on the Moser exponent sum: `∑_{j < k} χ^(-j) ≤ χ / (χ - 1)`. -/
lemma moser_exp_sum_le {χ : ℝ} (hχ : 1 < χ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (χ⁻¹) ^ j ≤ χ / (χ - 1) := by
  rw [moser_exp_sum_eq hχ k]
  have hχ_pos : 0 < χ := by linarith
  have hsub : 0 < χ - 1 := by linarith
  have hpow : 0 ≤ (χ⁻¹) ^ k := pow_nonneg (inv_nonneg.mpr hχ_pos.le) k
  nlinarith [div_pos hχ_pos hsub]

/-- Convergence of the Moser exponent sum: `∑_{j < k} χ^(-j) → χ / (χ - 1)` as `k → ∞`. -/
lemma tendsto_moser_exp_sum {χ : ℝ} (hχ : 1 < χ) :
    Tendsto (fun k : ℕ ↦ ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) atTop (𝓝 (χ / (χ - 1))) := by
  simp_rw [moser_exp_sum_eq hχ]
  have hχ_pos : 0 < χ := by linarith
  have hlt : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
  have hpow : Tendsto (fun k : ℕ ↦ (χ⁻¹) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hχ_pos.le) hlt
  have h1 : Tendsto (fun k : ℕ ↦ 1 - (χ⁻¹) ^ k) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub hpow
  simpa only [sub_zero, mul_one] using h1.const_mul (χ / (χ - 1))

/-- Exact weighted geometric sum identity: `(1 - r) ∑_{j < k} j r^j + k r^k = r S_k`. -/
lemma weighted_geom_partial_sum_eq (r : ℝ) (k : ℕ) :
    (1 - r) * (∑ j ∈ Finset.range k, (j : ℝ) * r ^ j) + (k : ℝ) * r ^ k =
      r * ∑ j ∈ Finset.range k, r ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    have hp : r ^ (k + 1) = r * r ^ k := by ring
    push_cast
    rw [hp]
    linarith [ih]

/-- Uniform bound on the weighted Moser sum: `∑_{j < k} j χ^(-j) ≤ χ / (χ - 1)²`. -/
lemma moser_weighted_sum_le {χ : ℝ} (hχ : 1 < χ) (k : ℕ) :
    ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j ≤ χ / (χ - 1) ^ 2 := by
  have hχ_pos : 0 < χ := by linarith
  have hsub : 0 < χ - 1 := by linarith
  have h1r_pos : 0 < 1 - χ⁻¹ := by
    have : χ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hχ
    linarith
  have hid := weighted_geom_partial_sum_eq χ⁻¹ k
  have hnn : 0 ≤ (k : ℝ) * (χ⁻¹) ^ k :=
    mul_nonneg (Nat.cast_nonneg k) (pow_nonneg (inv_nonneg.mpr hχ_pos.le) k)
  have hS := moser_exp_sum_le hχ k
  have hstep : (1 - χ⁻¹) * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j ≤
      χ⁻¹ * (χ / (χ - 1)) := by
    have := mul_le_mul_of_nonneg_left hS (inv_nonneg.mpr hχ_pos.le)
    linarith
  have hdiv : ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j ≤
      χ⁻¹ * (χ / (χ - 1)) / (1 - χ⁻¹) := (le_div_iff₀' h1r_pos).mpr hstep
  have heq : χ⁻¹ * (χ / (χ - 1)) / (1 - χ⁻¹) = χ / (χ - 1) ^ 2 := by
    field_simp [hχ_pos.ne', hsub.ne']
  linarith

/-- **Finite-step abstract Moser iteration** on an arbitrary measure space `(X, μ)`:
tracks the exact finite-sum exponents with ZERO `1 ≤ C₀` restriction!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_iteration_partial {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u : X → ℝ≥0∞} {Ω : ℕ → Set X} {p₀ χ C₀ B : ℝ}
    (_hp₀ : 0 < p₀) (hχ : 1 < χ) (hC₀ : 0 < C₀) (hB : 0 < B)
    (hstep : ∀ k : ℕ,
      (∫⁻ x in Ω (k + 1), u x ^ (p₀ * χ ^ (k + 1)) ∂μ) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal ((C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹) *
          (∫⁻ x in Ω k, u x ^ (p₀ * χ ^ k) ∂μ) ^ (p₀ * χ ^ k)⁻¹) :
    ∀ k : ℕ,
      (∫⁻ x in Ω k, u x ^ (p₀ * χ ^ k) ∂μ) ^ (p₀ * χ ^ k)⁻¹ ≤
        ENNReal.ofReal (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
            B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j)) *
          (∫⁻ x in Ω 0, u x ^ p₀ ∂μ) ^ p₀⁻¹ := by
  have hχ_pos : 0 < χ := by linarith
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    have hcoeff_nn : 0 ≤ (C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹ := by positivity
    have hexp_eq : (C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹ *
        (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
          B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j)) =
        C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range (k + 1), (χ⁻¹) ^ j) *
          B ^ (p₀⁻¹ * ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (χ⁻¹) ^ j) := by
      have hC_step : C₀ ^ (p₀ * χ ^ k)⁻¹ * C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) =
          C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range (k + 1), (χ⁻¹) ^ j) := by
        rw [← Real.rpow_add hC₀]
        congr 1
        rw [Finset.sum_range_succ, mul_add, inv_pow, ← mul_inv]
        ring
      have hB_step : (B ^ k) ^ (p₀ * χ ^ k)⁻¹ *
            B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j) =
          B ^ (p₀⁻¹ * ∑ j ∈ Finset.range (k + 1), (j : ℝ) * (χ⁻¹) ^ j) := by
        rw [← Real.rpow_natCast B k, ← Real.rpow_mul hB.le, ← Real.rpow_add hB]
        congr 1
        rw [Finset.sum_range_succ, mul_add, inv_pow]
        have : (k : ℝ) * (p₀ * χ ^ k)⁻¹ = p₀⁻¹ * ((k : ℝ) * (χ ^ k)⁻¹) := by
          rw [mul_inv]; ring
        linarith
      rw [Real.mul_rpow hC₀.le (pow_nonneg hB.le k)]
      calc (C₀ ^ (p₀ * χ ^ k)⁻¹ * (B ^ k) ^ (p₀ * χ ^ k)⁻¹) *
            (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
              B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j))
          = (C₀ ^ (p₀ * χ ^ k)⁻¹ * C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j)) *
            ((B ^ k) ^ (p₀ * χ ^ k)⁻¹ *
              B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j)) := by ring
        _ = _ := by rw [hC_step, hB_step]
    calc (∫⁻ x in Ω (k + 1), u x ^ (p₀ * χ ^ (k + 1)) ∂μ) ^ (p₀ * χ ^ (k + 1))⁻¹
        ≤ ENNReal.ofReal ((C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹) *
            (∫⁻ x in Ω k, u x ^ (p₀ * χ ^ k) ∂μ) ^ (p₀ * χ ^ k)⁻¹ := hstep k
      _ ≤ ENNReal.ofReal ((C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹) *
            (ENNReal.ofReal (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
                B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j)) *
              (∫⁻ x in Ω 0, u x ^ p₀ ∂μ) ^ p₀⁻¹) := by gcongr
      _ = ENNReal.ofReal ((C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹ *
            (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
              B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j))) *
            (∫⁻ x in Ω 0, u x ^ p₀ ∂μ) ^ p₀⁻¹ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hcoeff_nn]
      _ = _ := by rw [hexp_eq]

/-- **Unconditional abstract `L^{p₀} → L^∞` Moser iteration theorem** on an arbitrary
measure space `(X, μ)`: passes `k → ∞` via Markov's inequality for ANY `C₀ > 0` (handling
both `C₀ ≥ 1` and `0 < C₀ < 1`, e.g., large-radius scaling `C₁ * R^(-2)`) and ANY `B ≥ 1`!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_iteration_essSup {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {Ω : ℕ → Set X} {u : X → ℝ≥0∞}
    (hu : AEMeasurable u (μ.restrict (⋂ k, Ω k)))
    (hu0 : AEMeasurable u (μ.restrict (Ω 0)))
    {p₀ χ C₀ B : ℝ}
    (hp₀ : 0 < p₀) (hχ : 1 < χ) (hC₀ : 0 < C₀) (hB : 1 ≤ B)
    (hstep : ∀ k : ℕ,
      (∫⁻ x in Ω (k + 1), u x ^ (p₀ * χ ^ (k + 1)) ∂μ) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal ((C₀ * B ^ k) ^ (p₀ * χ ^ k)⁻¹) *
          (∫⁻ x in Ω k, u x ^ (p₀ * χ ^ k) ∂μ) ^ (p₀ * χ ^ k)⁻¹) :
    let K : ℝ := C₀ ^ (χ / (p₀ * (χ - 1))) * B ^ (χ / (p₀ * (χ - 1) ^ 2))
    ∀ᵐ x ∂(μ.restrict (⋂ k, Ω k)),
      u x ≤ ENNReal.ofReal K * (∫⁻ y in Ω 0, u y ^ p₀ ∂μ) ^ p₀⁻¹ := by
  intro K
  have hB_pos : 0 < B := by linarith
  have hχ_pos : 0 < χ := by linarith
  have hK_pos : 0 < K := by positivity
  set a₀ : ℝ≥0∞ := (∫⁻ y in Ω 0, u y ^ p₀ ∂μ) ^ p₀⁻¹
  by_cases htop : a₀ = ⊤
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hK_pos).ne']
    exact Eventually.of_forall fun _ ↦ le_top
  by_cases hzero : a₀ = 0
  · have hI0 : ∫⁻ y in Ω 0, u y ^ p₀ ∂μ = 0 := by
      by_contra hne
      have : a₀ ≠ 0 := by
        intro h0
        rcases ENNReal.rpow_eq_zero_iff.mp h0 with ⟨hl, _⟩ | ⟨_, hr⟩
        · exact hne hl
        · linarith [inv_pos.mpr hp₀]
      exact this hzero
    have hpow_ae : u ^ p₀ =ᵐ[μ.restrict (Ω 0)] 0 :=
      (lintegral_eq_zero_iff' (hu0.pow_const p₀)).mp hI0
    have hu_ae0 : ∀ᵐ x ∂(μ.restrict (Ω 0)), u x = 0 := by
      filter_upwards [hpow_ae] with x hx
      rcases ENNReal.rpow_eq_zero_iff.mp hx with ⟨hl, _⟩ | ⟨_, hr⟩
      · exact hl
      · linarith
    have hsub_ae : ∀ᵐ x ∂(μ.restrict (⋂ k, Ω k)), u x = 0 :=
      ae_mono (Measure.restrict_mono (Set.iInter_subset Ω 0) le_rfl) hu_ae0
    filter_upwards [hsub_ae] with x hx
    simp [hx]
  set M_inf : ℝ≥0∞ := ENNReal.ofReal K * a₀
  have hM_pos : 0 < M_inf := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr hK_pos).ne' hzero
  have hM_ne_top : M_inf ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top htop
  have hpart := moser_iteration_partial hp₀ hχ hC₀ hB_pos hstep
  have hnull_t : ∀ t : ℝ, 1 < t →
      μ.restrict (⋂ k, Ω k) {x | ENNReal.ofReal t * M_inf < u x} = 0 := fun t ht ↦ by
    have ht_pos : 0 < t := by linarith
    have hst_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht_pos
    have hsq_t : 1 < Real.sqrt t := by
      rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one ht
    have hlim_S : Tendsto (fun k : ℕ ↦ p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) atTop
        (𝓝 (χ / (p₀ * (χ - 1)))) := by
      have := (tendsto_moser_exp_sum hχ).const_mul p₀⁻¹
      convert this using 1
      field_simp [hp₀.ne', (show χ - 1 ≠ 0 by linarith)]
    have hlim_C : Tendsto (fun k : ℕ ↦ C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j)) atTop
        (𝓝 (C₀ ^ (χ / (p₀ * (χ - 1))))) :=
      (Real.continuousAt_const_rpow hC₀.ne').tendsto.comp hlim_S
    have hC_ev : ∀ᶠ k : ℕ in atTop,
        C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) ≤
          Real.sqrt t * C₀ ^ (χ / (p₀ * (χ - 1))) := by
      have hlt_lim : C₀ ^ (χ / (p₀ * (χ - 1))) <
          Real.sqrt t * C₀ ^ (χ / (p₀ * (χ - 1))) := by
        have hCp : 0 < C₀ ^ (χ / (p₀ * (χ - 1))) := Real.rpow_pos_of_pos hC₀ _
        nlinarith
      exact hlim_C.eventually (Iic_mem_nhds hlt_lim)
    have hmeas_le : ∀ᶠ k : ℕ in atTop,
        μ.restrict (⋂ j, Ω j) {x | ENNReal.ofReal t * M_inf < u x} ≤
          ENNReal.ofReal ((Real.sqrt t) ^ (-(p₀ * χ ^ k))) := by
      filter_upwards [hC_ev] with k hCk
      set pk : ℝ := p₀ * χ ^ k
      have hpk : 0 < pk := by positivity
      have hBk : B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j) ≤
          B ^ (χ / (p₀ * (χ - 1) ^ 2)) := by
        refine Real.rpow_le_rpow_of_exponent_le hB ?_
        have := mul_le_mul_of_nonneg_left (moser_weighted_sum_le hχ k) (inv_nonneg.mpr hp₀.le)
        convert this using 1
        field_simp [hp₀.ne', (show χ - 1 ≠ 0 by linarith)]
      have hcoeff_k : C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
            B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j) ≤
          Real.sqrt t * K := by
        have h1 := mul_le_mul hCk hBk (by positivity) (by positivity)
        dsimp only [K]; linarith
      have hI_k : ∫⁻ x in Ω k, u x ^ pk ∂μ ≤ (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk := by
        have hroot : (∫⁻ x in Ω k, u x ^ pk ∂μ) ^ pk⁻¹ ≤
            ENNReal.ofReal (Real.sqrt t * K) * a₀ := by
          calc (∫⁻ x in Ω k, u x ^ pk ∂μ) ^ pk⁻¹
              ≤ ENNReal.ofReal (C₀ ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (χ⁻¹) ^ j) *
                  B ^ (p₀⁻¹ * ∑ j ∈ Finset.range k, (j : ℝ) * (χ⁻¹) ^ j)) * a₀ := hpart k
            _ ≤ ENNReal.ofReal (Real.sqrt t * K) * a₀ := by gcongr
        have hrew : ENNReal.ofReal (Real.sqrt t * K) * a₀ = ENNReal.ofReal (Real.sqrt t) * M_inf :=
          by rw [ENNReal.ofReal_mul hst_pos.le, mul_assoc]
        rw [hrew] at hroot
        have hpow := ENNReal.rpow_le_rpow hroot hpk.le
        rwa [← ENNReal.rpow_mul, inv_mul_cancel₀ hpk.ne', ENNReal.rpow_one] at hpow
      set thresh : ℝ≥0∞ := ENNReal.ofReal t * M_inf
      have hth_pos : 0 < thresh := ENNReal.mul_pos (ENNReal.ofReal_pos.mpr ht_pos).ne' hM_pos.ne'
      have hth_top : thresh ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne_top
      have hup_meas : AEMeasurable (fun x ↦ u x ^ pk) (μ.restrict (⋂ j, Ω j)) := hu.pow_const pk
      have hmarkov : thresh ^ pk * μ.restrict (⋂ j, Ω j) {x | thresh < u x} ≤
          ∫⁻ x in ⋂ j, Ω j, u x ^ pk ∂μ := by
        have hsub : {x | thresh < u x} ⊆ {x | thresh ^ pk ≤ u x ^ pk} := fun x hx ↦
          ENNReal.rpow_le_rpow hx.le hpk.le
        have h1 : thresh ^ pk * μ.restrict (⋂ j, Ω j) {x | thresh < u x} ≤
            thresh ^ pk * μ.restrict (⋂ j, Ω j) {x | thresh ^ pk ≤ u x ^ pk} := by gcongr
        exact h1.trans (mul_meas_ge_le_lintegral₀ hup_meas (thresh ^ pk))
      have hmono_int : ∫⁻ x in ⋂ j, Ω j, u x ^ pk ∂μ ≤ ∫⁻ x in Ω k, u x ^ pk ∂μ :=
        lintegral_mono_set (Set.iInter_subset Ω k)
      have hcomb : thresh ^ pk * μ.restrict (⋂ j, Ω j) {x | thresh < u x} ≤
          (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk := hmarkov.trans (hmono_int.trans hI_k)
      have htp_pos : thresh ^ pk ≠ 0 := (ENNReal.rpow_pos hth_pos hth_top).ne'
      have htp_top : thresh ^ pk ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpk.le hth_top
      have hdiv_step : μ.restrict (⋂ j, Ω j) {x | thresh < u x} ≤
          (thresh ^ pk)⁻¹ * (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk := by
        calc μ.restrict (⋂ j, Ω j) {x | thresh < u x}
            = (thresh ^ pk)⁻¹ * (thresh ^ pk * μ.restrict (⋂ j, Ω j) {x | thresh < u x}) := by
              rw [← mul_assoc, ENNReal.inv_mul_cancel htp_pos htp_top, one_mul]
          _ ≤ (thresh ^ pk)⁻¹ * (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk := by gcongr
      have hratio : (thresh ^ pk)⁻¹ * (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk =
          ENNReal.ofReal ((Real.sqrt t) ^ (-pk)) := by
        have hsq_eq : t = Real.sqrt t * Real.sqrt t := (Real.mul_self_sqrt ht_pos.le).symm
        have hM_pk_pos : M_inf ^ pk ≠ 0 := (ENNReal.rpow_pos hM_pos hM_ne_top).ne'
        have hM_pk_top : M_inf ^ pk ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hpk.le hM_ne_top
        have hst_pk_pos : ENNReal.ofReal (Real.sqrt t) ^ pk ≠ 0 :=
          (ENNReal.rpow_pos (ENNReal.ofReal_pos.mpr hst_pos) ENNReal.ofReal_ne_top).ne'
        have hst_pk_top : ENNReal.ofReal (Real.sqrt t) ^ pk ≠ ⊤ :=
          ENNReal.rpow_ne_top_of_nonneg hpk.le ENNReal.ofReal_ne_top
        have hth_eq : thresh ^ pk =
            ENNReal.ofReal (Real.sqrt t) ^ pk *
              (ENNReal.ofReal (Real.sqrt t) ^ pk * M_inf ^ pk) := by
          dsimp only [thresh]
          rw [ENNReal.mul_rpow_of_nonneg _ _ hpk.le]
          conv_lhs => arg 1; rw [hsq_eq, ENNReal.ofReal_mul hst_pos.le,
            ENNReal.mul_rpow_of_nonneg _ _ hpk.le]
          rw [mul_assoc]
        have hrhs_eq : (ENNReal.ofReal (Real.sqrt t) * M_inf) ^ pk =
            ENNReal.ofReal (Real.sqrt t) ^ pk * M_inf ^ pk :=
          ENNReal.mul_rpow_of_nonneg _ _ hpk.le
        rw [hth_eq, hrhs_eq,
          ENNReal.mul_inv (Or.inl hst_pk_pos) (Or.inl hst_pk_top),
          mul_assoc,
          ENNReal.inv_mul_cancel (mul_ne_zero hst_pk_pos hM_pk_pos)
            (ENNReal.mul_ne_top hst_pk_top hM_pk_top),
          mul_one, ENNReal.ofReal_rpow_of_pos hst_pos,
          ← ENNReal.ofReal_inv_of_pos (Real.rpow_pos_of_pos hst_pos pk),
          Real.rpow_neg hst_pos.le]
      exact hdiv_step.trans_eq hratio
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ENNReal.ofReal ((Real.sqrt t) ^ (-(p₀ * χ ^ k))))
        atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
      have hpow_top : Tendsto (fun k : ℕ ↦ p₀ * χ ^ k) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hχ).const_mul_atTop hp₀
      have hinv_nn : 0 ≤ (Real.sqrt t)⁻¹ := inv_nonneg.mpr hst_pos.le
      have hinv_zero : Tendsto (fun k : ℕ ↦ ((Real.sqrt t)⁻¹) ^ (p₀ * χ ^ k)) atTop (𝓝 0) :=
        (tendsto_rpow_atTop_of_base_lt_one (Real.sqrt t)⁻¹ (by linarith)
          (inv_lt_one_of_one_lt₀ hsq_t)).comp hpow_top
      refine hinv_zero.congr fun k ↦ ?_
      rw [Real.inv_rpow hst_pos.le, ← Real.rpow_neg hst_pos.le]
    exact le_antisymm (ge_of_tendsto hlim_rhs hmeas_le) zero_le
  have hcov : {x | M_inf < u x} =
      ⋃ m : ℕ, {x | ENNReal.ofReal (1 + ((m : ℝ) + 1)⁻¹) * M_inf < u x} := by
    ext x
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hx
      rcases eq_or_ne (u x) ⊤ with hxt | hxt
      · refine ⟨0, ?_⟩
        rw [hxt]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr hM_ne_top)
      · have hM_r : 0 < M_inf.toReal := ENNReal.toReal_pos hM_pos.ne' hM_ne_top
        have hu_r : M_inf.toReal < (u x).toReal := ENNReal.toReal_strict_mono hxt hx
        set ε := ((u x).toReal - M_inf.toReal) / M_inf.toReal
        have hε : 0 < ε := div_pos (sub_pos.mpr hu_r) hM_r
        obtain ⟨m, hm⟩ := exists_nat_gt ε⁻¹
        refine ⟨m, ?_⟩
        have hinv_lt : ((m : ℝ) + 1)⁻¹ < ε := by
          have h1 : ε⁻¹ < (m : ℝ) + 1 := hm.trans (by linarith)
          exact (inv_lt_comm₀ hε (by positivity : (0 : ℝ) < (m : ℝ) + 1)).mp h1
        have hmul_lt : (1 + ((m : ℝ) + 1)⁻¹) * M_inf.toReal < (u x).toReal := by
          have h2 : ((m : ℝ) + 1)⁻¹ * M_inf.toReal < (u x).toReal - M_inf.toReal :=
            (lt_div_iff₀ hM_r).mp hinv_lt
          linarith
        rw [← ENNReal.ofReal_toReal hM_ne_top, ← ENNReal.ofReal_toReal hxt,
          ← ENNReal.ofReal_mul (by positivity)]
        exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hM_r hu_r)).mpr hmul_lt
    · rintro ⟨m, hm⟩
      have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1 + ((m : ℝ) + 1)⁻¹) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < m + 1)])
      exact lt_of_le_of_lt (by simpa only [one_mul] using mul_le_mul_of_nonneg_right h1 zero_le)
        hm
  rw [ae_iff]
  have hcompl : {x | ¬ u x ≤ M_inf} = {x | M_inf < u x} := by ext x; simp [not_le]
  rw [hcompl, hcov]
  exact measure_iUnion_null fun m ↦ hnull_t (1 + ((m : ℝ) + 1)⁻¹)
    (by linarith [inv_pos.mpr (by positivity : (0 : ℝ) < m + 1)])

end AbstractMoser

section CaccioppoliAndMoserPDE

/-- Euclidean squared norm on `Fin d → ℝ`. -/
def euclNormSq {d : ℕ} (v : Fin d → ℝ) : ℝ := ∑ i : Fin d, v i ^ 2

/-- Gradient vector `i ↦ partialDeriv u i x` on `Fin d → ℝ`. -/
def gradVec {d : ℕ} (u : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ partialDeriv u i x

lemma euclNormSq_nonneg {d : ℕ} (v : Fin d → ℝ) : 0 ≤ euclNormSq v :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma partialDeriv_mul {d : ℕ} {u v : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u)
    (hv : ContDiff ℝ 1 v) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y ↦ u y * v y) i x =
      u x * partialDeriv v i x + v x * partialDeriv u i x := by
  have hd := (hu.differentiable (by decide) x).hasFDerivAt.mul
    (hv.differentiable (by decide) x).hasFDerivAt
  unfold partialDeriv
  change fderiv ℝ (u * v) x (Pi.single i 1) = _
  rw [hd.fderiv]; simp

lemma contDiff_nonneg_rpow {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x) :
    ContDiff ℝ 1 (fun x ↦ (u x) ^ γ) := by
  rcases eq_or_lt_of_le hγ with rfl | hgt
  · simpa only [Real.rpow_one] using hu
  · have heq : (fun x ↦ (u x) ^ γ) = fun x ↦ |u x| ^ γ :=
      funext fun x ↦ by rw [abs_of_nonneg (hu_nn x)]
    rw [heq]
    exact (contDiff_abs_rpow hgt).comp hu

lemma partialDeriv_nonneg_rpow {d : ℕ} {γ : ℝ} (hγ : 1 ≤ γ) {u : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (fun y ↦ (u y) ^ γ) i x = γ * (u x) ^ (γ - 1) * partialDeriv u i x := by
  rcases eq_or_lt_of_le hγ with rfl | hgt
  · simp [Real.rpow_one, Real.rpow_zero]
  · have heq : (fun y ↦ (u y) ^ γ) = (fun r : ℝ ↦ |r| ^ γ) ∘ u :=
      funext fun y ↦ by dsimp only [Function.comp_apply]; rw [abs_of_nonneg (hu_nn y)]
    have hdu := (hu.differentiable (by decide) x).hasFDerivAt
    have hd := (hasDerivAt_abs_rpow hgt (u x)).comp_hasFDerivAt x hdu
    unfold partialDeriv
    rw [heq, hd.fderiv]
    simp [abs_of_nonneg (hu_nn x), hu_nn x]

lemma continuous_partialDeriv {d : ℕ} {u : (Fin d → ℝ) → ℝ} (hu : ContDiff ℝ 1 u) (i : Fin d) :
    Continuous (partialDeriv u i) := by
  have hc : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by decide)
  exact (ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).continuous.comp hc

lemma hasCompactSupport_grad_sq_mul {d : ℕ} {u v : (Fin d → ℝ) → ℝ}
    (hcs : HasCompactSupport u) :
    HasCompactSupport (fun x ↦ euclNormSq (gradVec u x) * v x) := by
  refine HasCompactSupport.of_support_subset_isCompact hcs.isCompact fun x hx ↦ ?_
  by_contra hnot
  have h0 : ∀ i, partialDeriv u i x = 0 := fun i ↦ by
    have hf0 : fderiv ℝ u x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
      hnot (tsupport_fderiv_subset ℝ hm)
    unfold partialDeriv; rw [hf0]; simp
  exact hx (by simp [euclNormSq, gradVec, h0])

/-- **Unconditional `d`-D power-weighted Caccioppoli inequality** (ALL `d : ℕ`, ALL measurable
possibly discontinuous/non-symmetric uniformly elliptic `A`, ALL `β ≥ 1`, ALL nonnegative `C¹`
weak subsolutions `u` of `-div(A ∇u) ≤ 0`, ALL `C¹_c` cutoffs `ζ`):
`∫⁻ ‖∇(ζ u^β)‖₂² ≤ ofReal (2 (1 + 4 (Λ / λ)²)) * ∫⁻ ‖∇ζ‖₂² u^{2 β}`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem caccioppoli_power_weighted {d : ℕ}
    {A : (Fin d → ℝ) → Matrix (Fin d) (Fin d) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 1 ≤ β)
    (hA_meas : ∀ i j : Fin d, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin d → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hsub : ∀ φ : (Fin d → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x : Fin d → ℝ, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec (fun y ↦ ζ y * u y ^ β) x)) ≤
      ENNReal.ofReal (2 * (1 + 4 * (Lam / lam) ^ 2)) *
        ∫⁻ x : Fin d → ℝ, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
  have hβ_pos : 0 < β := by linarith
  have h2β1_ge1 : 1 ≤ 2 * β - 1 := by linarith
  have h2β1_pos : 0 < 2 * β - 1 := by linarith
  let φ : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (2 * β - 1)
  have hφ_c1 : ContDiff ℝ 1 φ := (hζ.pow 2).mul (contDiff_nonneg_rpow h2β1_ge1 hu hu_nn)
  have hζ2_cs : HasCompactSupport (fun x ↦ ζ x ^ 2) :=
    hζ_cs.comp_left (g := fun t : ℝ ↦ t ^ 2) (by norm_num)
  have hφ_cs : HasCompactSupport φ := hζ2_cs.mul_right
  have hφ_nn : ∀ x, 0 ≤ φ x := fun x ↦
    mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)
  have htest := hsub φ hφ_c1 hφ_cs hφ_nn
  have hA_ent_bd : ∀ x i j, |A x i j| ≤ Lam := fun x i j ↦ by
    have h := hA_bd x (Pi.single j 1)
    have hsingle : euclNormSq (Pi.single j (1 : ℝ)) = 1 := by
      unfold euclNormSq
      rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Pi.single_eq_of_ne hk])
        (fun hmem ↦ absurd (Finset.mem_univ j) hmem)]
      simp
    have hle : (A x i j) ^ 2 ≤ euclNormSq (A x *ᵥ Pi.single j 1) := by
      have : (A x *ᵥ Pi.single j 1) i = A x i j := by simp [Matrix.mulVec]
      rw [← this]
      exact Finset.single_le_sum (fun k _ ↦ sq_nonneg ((A x *ᵥ Pi.single j 1) k))
        (Finset.mem_univ i)
    rw [hsingle, mul_one] at h
    nlinarith [hle.trans h, sq_abs (A x i j), abs_nonneg (A x i j)]
  have hA_cs : ∀ x ξ η, dotProduct (A x *ᵥ ξ) η ≤
      Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η) := fun x ξ η ↦ by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A x *ᵥ ξ) η
    have h1 : (dotProduct (A x *ᵥ ξ) η) ^ 2 ≤
        (Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η)) ^ 2 := by
      calc (dotProduct (A x *ᵥ ξ) η) ^ 2
          ≤ euclNormSq (A x *ᵥ ξ) * euclNormSq η := hcs
        _ ≤ (Lam ^ 2 * euclNormSq ξ) * euclNormSq η :=
            mul_le_mul_of_nonneg_right (hA_bd x ξ) (euclNormSq_nonneg η)
        _ = (Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (euclNormSq_nonneg ξ),
              Real.sq_sqrt (euclNormSq_nonneg η)]
    have hr_nn : 0 ≤ Lam * Real.sqrt (euclNormSq ξ) * Real.sqrt (euclNormSq η) := by positivity
    exact (le_abs_self _).trans ((sq_le_sq₀ (abs_nonneg _) hr_nn).mp (by rwa [sq_abs]))
  have hgrad_φ : ∀ x i, partialDeriv φ i x =
      (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x +
      2 * ζ x * u x ^ (2 * β - 1) * partialDeriv ζ i x := fun x i ↦ by
    dsimp only [φ]
    rw [partialDeriv_mul (hζ.pow 2) (contDiff_nonneg_rpow h2β1_ge1 hu hu_nn) i x,
      partialDeriv_nonneg_rpow h2β1_ge1 hu hu_nn i x]
    have hz2 : partialDeriv (fun y ↦ ζ y ^ 2) i x = 2 * ζ x * partialDeriv ζ i x := by
      have : (fun y ↦ ζ y ^ 2) = fun y ↦ ζ y * ζ y := funext fun y ↦ sq (ζ y)
      rw [this, partialDeriv_mul hζ hζ i x]; ring
    rw [hz2]; ring_nf
  let Xf : (Fin d → ℝ) → ℝ := fun x ↦ ζ x ^ 2 * u x ^ (2 * β - 2) * euclNormSq (gradVec u x)
  let Yf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec ζ x) * u x ^ (2 * β)
  have hpt : ∀ x,
      ((2 * β - 1) * lam / 2) * Xf x - (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x ≤
        dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) := fun x ↦ by
    have hdot_split : dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) =
        (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) +
        2 * ζ x * u x ^ (2 * β - 1) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) := by
      unfold dotProduct gradVec
      simp_rw [hgrad_φ x, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1 <;> exact Finset.sum_congr rfl fun i _ ↦ by ring
    have h1 : (2 * β - 1) * lam * Xf x ≤
        (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec u x) := by
      have hc : 0 ≤ (2 * β - 1) * ζ x ^ 2 * u x ^ (2 * β - 2) :=
        mul_nonneg (mul_nonneg h2β1_pos.le (sq_nonneg _)) (Real.rpow_nonneg (hu_nn x) _)
      have := mul_le_mul_of_nonneg_left (hA_ell x (gradVec u x)) hc
      dsimp only [Xf]; linarith
    have h2 : -(2 * ζ x * u x ^ (2 * β - 1) *
          dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)) ≤
        ((2 * β - 1) * lam / 2) * Xf x +
          (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x := by
      have hbd1 : -(2 * ζ x * u x ^ (2 * β - 1) *
            dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)) ≤
          2 * |ζ x| * u x ^ (2 * β - 1) *
            (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
              Real.sqrt (euclNormSq (gradVec ζ x))) := by
        have hpos_rhs : dotProduct (A x *ᵥ gradVec u x) (-gradVec ζ x) ≤
            Lam * Real.sqrt (euclNormSq (gradVec u x)) *
              Real.sqrt (euclNormSq (gradVec ζ x)) := by
          have := hA_cs x (gradVec u x) (-gradVec ζ x)
          have hneg_sq : euclNormSq (-gradVec ζ x) = euclNormSq (gradVec ζ x) := by
            unfold euclNormSq; simp
          rwa [hneg_sq] at this
        have hpos_lhs : -dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x) ≤
            Lam * Real.sqrt (euclNormSq (gradVec u x)) *
              Real.sqrt (euclNormSq (gradVec ζ x)) := by
          simpa only [dotProduct_neg] using hpos_rhs
        have habs_dot : |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| ≤
            Lam * Real.sqrt (euclNormSq (gradVec u x)) *
              Real.sqrt (euclNormSq (gradVec ζ x)) :=
          abs_le.mpr ⟨by linarith, hA_cs x _ _⟩
        have hc : 0 ≤ 2 * |ζ x| * u x ^ (2 * β - 1) :=
          mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg _)) (Real.rpow_nonneg (hu_nn x) _)
        calc -(2 * ζ x * u x ^ (2 * β - 1) *
                dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x))
            ≤ |2 * ζ x * u x ^ (2 * β - 1) *
                dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := neg_le_abs _
          _ = 2 * |ζ x| * u x ^ (2 * β - 1) *
                |dotProduct (A x *ᵥ gradVec u x) (gradVec ζ x)| := by
              rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
                abs_of_nonneg (Real.rpow_nonneg (hu_nn x) _)]
          _ ≤ _ := mul_le_mul_of_nonneg_left habs_dot hc
      have hfact : u x ^ (2 * β - 1) = u x ^ (β - 1) * u x ^ β := by
        rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
        · rw [← h0, Real.zero_rpow h2β1_pos.ne', Real.zero_rpow hβ_pos.ne', mul_zero]
        · rw [← Real.rpow_add hpos]; congr 1; ring
      have hsq_u : (u x ^ (β - 1)) ^ 2 = u x ^ (2 * β - 2) := by
        rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
        · rcases eq_or_lt_of_le hβ with rfl | hβgt
          · simp [← h0]
          · rw [← h0, Real.zero_rpow (by linarith), zero_pow two_ne_zero,
              Real.zero_rpow (by linarith)]
        · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
      have hsq_ub : (u x ^ β) ^ 2 = u x ^ (2 * β) := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; congr 1; push_cast; ring
      set P : ℝ := |ζ x| * u x ^ (β - 1) * Real.sqrt (euclNormSq (gradVec u x))
      set Q : ℝ := Real.sqrt (euclNormSq (gradVec ζ x)) * u x ^ β
      have hP2 : P ^ 2 = Xf x := by
        dsimp only [P, Xf]
        rw [mul_pow, mul_pow, sq_abs, hsq_u, Real.sq_sqrt (euclNormSq_nonneg _)]
      have hQ2 : Q ^ 2 = Yf x := by
        dsimp only [Q, Yf]
        rw [mul_pow, Real.sq_sqrt (euclNormSq_nonneg _), hsq_ub]
      set a : ℝ := (2 * β - 1) * lam / 2
      have ha_pos : 0 < a := by positivity
      have hyoung : 2 * Lam * P * Q ≤ a * P ^ 2 + (Lam ^ 2 / a) * Q ^ 2 := by
        have hnn : 0 ≤ (a * P - Lam * Q) ^ 2 := sq_nonneg _
        have hmul := mul_le_mul_of_nonneg_left hnn (inv_nonneg.mpr ha_pos.le)
        have heq : a⁻¹ * (a * P - Lam * Q) ^ 2 =
            a * P ^ 2 - 2 * Lam * P * Q + (Lam ^ 2 / a) * Q ^ 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
      have ha_eq : Lam ^ 2 / a = 2 * Lam ^ 2 / ((2 * β - 1) * lam) := by
        dsimp only [a]; field_simp [h2β1_pos.ne', hlam.ne']
      rw [hP2, hQ2, ha_eq] at hyoung
      have hrhs_eq : 2 * |ζ x| * u x ^ (2 * β - 1) *
            (Lam * Real.sqrt (euclNormSq (gradVec u x)) *
              Real.sqrt (euclNormSq (gradVec ζ x))) = 2 * Lam * P * Q := by
        rw [hfact]; dsimp only [P, Q]; ring
      linarith [hbd1, hrhs_eq, hyoung]
    rw [hdot_split]; linarith
  have hXf_c : Continuous Xf := by
    have hu_pow_c : Continuous (fun x ↦ u x ^ (2 * β - 2)) := by
      rcases eq_or_lt_of_le hβ with rfl | hgt
      · simp only [show 2 * (1 : ℝ) - 2 = 0 by norm_num, Real.rpow_zero]
        exact continuous_const
      · exact hu.continuous.rpow_const fun _ ↦ Or.inr (by linarith)
    exact ((hζ.continuous.pow 2).mul hu_pow_c).mul
      (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hu i).pow 2)
  have hXf_cs : HasCompactSupport Xf := hζ2_cs.mul_right.mul_right
  have hXf_i : Integrable Xf volume := hXf_c.integrable_of_hasCompactSupport hXf_cs
  have hYf_c : Continuous Yf :=
    (continuous_finsetSum Finset.univ fun i _ ↦ (continuous_partialDeriv hζ i).pow 2).mul
      (contDiff_nonneg_rpow (by linarith : 1 ≤ 2 * β) hu hu_nn).continuous
  have hYf_cs : HasCompactSupport Yf := hasCompactSupport_grad_sq_mul hζ_cs
  have hYf_i : Integrable Yf volume := hYf_c.integrable_of_hasCompactSupport hYf_cs
  have hdot_i : Integrable (fun x ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) volume := by
    have hmeas : AEStronglyMeasurable
        (fun x ↦ dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)) volume := by
      refine (Finset.measurable_sum Finset.univ fun i _ ↦ ?_).aestronglyMeasurable
      have h1 : Measurable (fun x ↦ (A x *ᵥ gradVec u x) i) :=
        Finset.measurable_sum Finset.univ fun j _ ↦
          (hA_meas i j).mul (continuous_partialDeriv hu j).measurable
      exact h1.mul (continuous_partialDeriv hφ_c1 i).measurable
    let dom : (Fin d → ℝ) → ℝ := fun x ↦
      ∑ i : Fin d, ∑ j : Fin d, Lam * |partialDeriv u j x| * |partialDeriv φ i x|
    have hdom_c : Continuous dom :=
      continuous_finsetSum Finset.univ fun i _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_const.mul (continuous_partialDeriv hu j).abs).mul
          (continuous_partialDeriv hφ_c1 i).abs
    have hdom_cs : HasCompactSupport dom := by
      refine HasCompactSupport.of_support_subset_isCompact hφ_cs.isCompact fun x hx ↦ ?_
      by_contra hnot
      have h0 : ∀ i, partialDeriv φ i x = 0 := fun i ↦ by
        have hf0 : fderiv ℝ φ x = 0 := image_eq_zero_of_notMem_tsupport fun hm ↦
          hnot (tsupport_fderiv_subset ℝ hm)
        unfold partialDeriv; rw [hf0]; simp
      exact hx (by simp [dom, h0])
    refine (hdom_c.integrable_of_hasCompactSupport hdom_cs).mono' hmeas
      (Eventually.of_forall fun x ↦ ?_)
    calc ‖dotProduct (A x *ᵥ gradVec u x) (gradVec φ x)‖
        = |∑ i, ∑ j, A x i j * partialDeriv u j x * partialDeriv φ i x| := by
          rw [Real.norm_eq_abs]; unfold dotProduct Matrix.mulVec gradVec
          congr 1; exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_mul _ _ _
      _ ≤ ∑ i, |∑ j, A x i j * partialDeriv u j x * partialDeriv φ i x| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, ∑ j, |A x i j * partialDeriv u j x * partialDeriv φ i x| :=
          Finset.sum_le_sum fun i _ ↦ Finset.abs_sum_le_sum_abs _ _
      _ ≤ dom x := Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ by
          rw [abs_mul, abs_mul]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hA_ent_bd x i j) (abs_nonneg _)) (abs_nonneg _)
  have hcac_int : ∫ x, Xf x ≤ (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by
    have hI1 : Integrable (fun x ↦ ((2 * β - 1) * lam / 2) * Xf x) volume := hXf_i.const_mul _
    have hI2 : Integrable (fun x ↦ (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x) volume :=
      hYf_i.const_mul _
    have hmono : ∫ x, (((2 * β - 1) * lam / 2) * Xf x -
          (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * Yf x) ≤
        ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) :=
      integral_mono (hI1.sub hI2) hdot_i hpt
    rw [integral_sub hI1 hI2, integral_const_mul, integral_const_mul] at hmono
    have h1 : ((2 * β - 1) * lam / 2) * ∫ x, Xf x ≤
        (2 * Lam ^ 2 / ((2 * β - 1) * lam)) * ∫ x, Yf x := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1
      (inv_nonneg.mpr (by positivity : 0 ≤ (2 * β - 1) * lam / 2))
    have hl : ((2 * β - 1) * lam / 2)⁻¹ * (((2 * β - 1) * lam / 2) * ∫ x, Xf x) = ∫ x, Xf x := by
      field_simp [h2β1_pos.ne', hlam.ne']
    have hr : ((2 * β - 1) * lam / 2)⁻¹ * ((2 * Lam ^ 2 / ((2 * β - 1) * lam)) * ∫ x, Yf x) =
        (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by
      field_simp [h2β1_pos.ne', hlam.ne']; ring
    linarith
  let Wf : (Fin d → ℝ) → ℝ := fun x ↦ euclNormSq (gradVec (fun y ↦ ζ y * u y ^ β) x)
  have hW_le : ∀ x, Wf x ≤ 2 * Yf x + 2 * β ^ 2 * Xf x := fun x ↦ by
    have hsq_u : (u x ^ (β - 1)) ^ 2 = u x ^ (2 * β - 2) := by
      rcases eq_or_lt_of_le (hu_nn x) with h0 | hpos
      · rcases eq_or_lt_of_le hβ with rfl | hβgt
        · simp [← h0]
        · rw [← h0, Real.zero_rpow (by linarith), zero_pow two_ne_zero,
            Real.zero_rpow (by linarith)]
      · rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; push_cast; ring
    have hsq_ub : (u x ^ β) ^ 2 = u x ^ (2 * β) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul (hu_nn x)]; congr 1; push_cast; ring
    have hcoord : ∀ i : Fin d, partialDeriv (fun y ↦ ζ y * u y ^ β) i x ^ 2 ≤
        2 * (partialDeriv ζ i x ^ 2 * u x ^ (2 * β)) +
        2 * β ^ 2 * (ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x ^ 2) := fun i ↦ by
      rw [partialDeriv_mul hζ (contDiff_nonneg_rpow hβ hu hu_nn) i x,
        partialDeriv_nonneg_rpow hβ hu hu_nn i x]
      have hab : ∀ s t : ℝ, (s + t) ^ 2 ≤ 2 * s ^ 2 + 2 * t ^ 2 := fun s t ↦ by
        nlinarith [sq_nonneg (s - t)]
      calc (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x) +
              u x ^ β * partialDeriv ζ i x) ^ 2
          ≤ 2 * (u x ^ β * partialDeriv ζ i x) ^ 2 +
              2 * (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x)) ^ 2 := by
            linarith [hab (u x ^ β * partialDeriv ζ i x)
              (ζ x * (β * u x ^ (β - 1) * partialDeriv u i x))]
        _ = _ := by rw [mul_pow, hsq_ub, mul_pow, mul_pow, mul_pow, hsq_u]; ring
    calc Wf x = ∑ i, partialDeriv (fun y ↦ ζ y * u y ^ β) i x ^ 2 := rfl
      _ ≤ ∑ i, (2 * (partialDeriv ζ i x ^ 2 * u x ^ (2 * β)) +
            2 * β ^ 2 * (ζ x ^ 2 * u x ^ (2 * β - 2) * partialDeriv u i x ^ 2)) :=
          Finset.sum_le_sum fun i _ ↦ hcoord i
      _ = 2 * Yf x + 2 * β ^ 2 * Xf x := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
          dsimp only [Yf, Xf, euclNormSq, gradVec]
          rw [← Finset.sum_mul, ← Finset.mul_sum]
  have hW_c : Continuous Wf :=
    continuous_finsetSum Finset.univ fun i _ ↦
      (continuous_partialDeriv (hζ.mul (contDiff_nonneg_rpow hβ hu hu_nn)) i).pow 2
  have hW_cs : HasCompactSupport Wf := by
    have hprod_cs : HasCompactSupport (fun y ↦ ζ y * u y ^ β) := hζ_cs.mul_right
    simpa only [mul_one] using hasCompactSupport_grad_sq_mul (v := fun _ ↦ (1 : ℝ)) hprod_cs
  have hW_i : Integrable Wf volume := hW_c.integrable_of_hasCompactSupport hW_cs
  have hW_int_le : ∫ x, Wf x ≤ 2 * (1 + 4 * (Lam / lam) ^ 2) * ∫ x, Yf x := by
    have hI_y : Integrable (fun x ↦ 2 * Yf x) volume := hYf_i.const_mul 2
    have hI_x : Integrable (fun x ↦ 2 * β ^ 2 * Xf x) volume := hXf_i.const_mul _
    have hmono : ∫ x, Wf x ≤ ∫ x, (2 * Yf x + 2 * β ^ 2 * Xf x) :=
      integral_mono hW_i (hI_y.add hI_x) hW_le
    rw [integral_add hI_y hI_x, integral_const_mul, integral_const_mul] at hmono
    have hβ_rat : (2 * β / (2 * β - 1)) ^ 2 ≤ 4 := by
      have h1 : 2 * β / (2 * β - 1) ≤ 2 := (div_le_iff₀ h2β1_pos).mpr (by linarith)
      have h2 : 0 ≤ 2 * β / (2 * β - 1) := by positivity
      nlinarith
    have hcoeff : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) ≤
        2 * (4 * (Lam / lam) ^ 2) := by
      have heq : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) =
          2 * (2 * β / (2 * β - 1)) ^ 2 * (Lam / lam) ^ 2 := by
        field_simp [h2β1_pos.ne']; ring
      rw [heq]; nlinarith [sq_nonneg (Lam / lam)]
    have hYf_nn : 0 ≤ ∫ x, Yf x := integral_nonneg fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)
    have h1 := mul_le_mul_of_nonneg_left hcac_int (by positivity : 0 ≤ 2 * β ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hcoeff hYf_nn
    have h3 : 2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2 * ∫ x, Yf x) =
        2 * β ^ 2 * (4 * (Lam / lam) ^ 2 / (2 * β - 1) ^ 2) * ∫ x, Yf x := by ring
    linarith [hmono, h1, h2, h3]
  rw [← ofReal_integral_eq_lintegral_ofReal hW_i (Eventually.of_forall fun _ ↦ euclNormSq_nonneg _),
    ← ofReal_integral_eq_lintegral_ofReal hYf_i (Eventually.of_forall fun x ↦
      mul_nonneg (euclNormSq_nonneg _) (Real.rpow_nonneg (hu_nn x) _)),
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hW_int_le

/-- One-step elliptic Moser reverse-Hölder gain combining `caccioppoli_power_weighted` with
`GagliardoNirenbergSobolev.gns_lp_lintegral` (ALL `d = n + 3 ≥ 3`, ALL `β ≥ 1`). -/
lemma moser_step_elliptic_pde {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ} {lam Lam β : ℝ}
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hβ : 1 ≤ β)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u ζ : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hζ : ContDiff ℝ 1 ζ) (hζ_cs : HasCompactSupport ζ)
    (hsub : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    let d : ℝ := (n + 3 : ℕ)
    let χ : ℝ := d / (d - 2)
    let cGNS : ℝ := ((d - 1) / (d - 2)) ^ 2 / d
    let cCac : ℝ := 2 * (1 + 4 * (Lam / lam) ^ 2)
    (∫⁻ x, ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ)) ^ χ⁻¹ ≤
      ENNReal.ofReal (cGNS * cCac) *
        ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
  intro d χ cGNS cCac
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  have hχ_pos : 0 < χ := div_pos hd_pos hdm2_pos
  let w : (Fin (n + 3) → ℝ) → ℝ := fun y ↦ ζ y * u y ^ β
  have hw_c1 : ContDiff ℝ 1 w := hζ.mul (contDiff_nonneg_rpow hβ hu hu_nn)
  have hw_cs : HasCompactSupport w := hζ_cs.mul_right
  have hgns := gns_lp_lintegral (n := n + 1) (p := 2) (by norm_num)
    (by push_cast; linarith) hw_c1 hw_cs
  have hpS : sobolevConj (n + 3) 2 = 2 * χ := by
    dsimp [sobolevConj, χ, d]; ring
  have hγ : gnsGamma (n + 3) 2 = 2 * (d - 1) / (d - 2) := by
    dsimp [gnsGamma, d]
  have hgns' : (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ (2 * χ)⁻¹ ≤
      ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) *
        ∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹ := by
    simpa only [hpS] using hgns
  have hsq_lhs := ENNReal.rpow_le_rpow hgns' (by norm_num : (0 : ℝ) ≤ 2)
  rw [← ENNReal.rpow_mul, show (2 * χ)⁻¹ * 2 = χ⁻¹ by field_simp [hχ_pos.ne'],
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)] at hsq_lhs
  have hsum_sq : (∑ i : Fin (n + 3), (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^
        (2 : ℝ) ≤
      ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
    let a : Fin (n + 3) → ℝ≥0∞ := fun i ↦ (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹
    have hcs_enn : (∑ i : Fin (n + 3), a i) ^ (2 : ℝ) ≤
        ((n + 3 : ℕ) : ℝ≥0∞) * ∑ i : Fin (n + 3), a i ^ (2 : ℝ) := by
      have hfin_cs : ∀ (f : Fin (n + 3) → ℝ),
          (∑ i, f i) ^ 2 ≤ ((n + 3 : ℕ) : ℝ) * ∑ i, f i ^ 2 := fun f ↦ by
        have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin (n + 3) ↦ (1 : ℝ)) f
        simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one] using this
      by_cases htop : ∃ i, a i = ⊤
      · obtain ⟨i₀, hi₀⟩ := htop
        have ha2_top : a i₀ ^ (2 : ℝ) = ⊤ := by simp [hi₀]
        have hsum_top : ∑ i, a i ^ (2 : ℝ) = ⊤ :=
          eq_top_iff.mpr (calc (⊤ : ℝ≥0∞) = a i₀ ^ (2 : ℝ) := ha2_top.symm
            _ ≤ ∑ i, a i ^ (2 : ℝ) :=
              Finset.single_le_sum (f := fun i ↦ a i ^ (2 : ℝ))
                (fun _ _ ↦ zero_le) (Finset.mem_univ i₀))
        rw [hsum_top, ENNReal.mul_top (by norm_cast)]
        exact le_top
      · push Not at htop
        have hrew_l : ∑ i, a i = ENNReal.ofReal (∑ i, (a i).toReal) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ ENNReal.toReal_nonneg]
          exact Finset.sum_congr rfl fun i _ ↦ (ENNReal.ofReal_toReal (htop i)).symm
        have hrew_r : ∑ i, a i ^ (2 : ℝ) = ENNReal.ofReal (∑ i, (a i).toReal ^ 2) := by
          rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          conv_lhs => rw [← ENNReal.ofReal_toReal (htop i)]
          rw [ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg (by norm_num : (0 : ℝ) ≤ 2),
            Real.rpow_two]
        rw [hrew_l, hrew_r, ENNReal.ofReal_rpow_of_nonneg
            (Finset.sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, ← ENNReal.ofReal_natCast (n + 3),
          ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (hfin_cs fun i ↦ (a i).toReal)
    have hsum_eq : ∑ i : Fin (n + 3), a i ^ (2 : ℝ) =
        ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
      have ha2 : ∀ i, a i ^ (2 : ℝ) = ∫⁻ x, ENNReal.ofReal (partialDeriv w i x ^ 2) := fun i ↦ by
        dsimp only [a]
        rw [← ENNReal.rpow_mul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), ENNReal.rpow_one]
        refine lintegral_congr fun x ↦ ?_
        rw [Real.enorm_eq_ofReal_abs,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_two, sq_abs]
      simp_rw [ha2]
      rw [← lintegral_finsetSum (f := fun i x ↦ ENNReal.ofReal (partialDeriv w i x ^ 2)) _
        fun i _ ↦ ENNReal.continuous_ofReal.measurable.comp
          ((continuous_partialDeriv hw_c1 i).measurable.pow_const 2)]
      refine lintegral_congr fun x ↦ ?_
      rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
      rfl
    rw [hsum_eq] at hcs_enn
    convert hcs_enn using 2
    dsimp [d]
    rw [show ((n + 3 : ℕ) : ℝ) = (n : ℝ) + 3 by push_cast; rfl,
      ENNReal.ofReal_add (Nat.cast_nonneg _) (by norm_num), ENNReal.ofReal_natCast]
    norm_num
  have hconst_eq : (ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d))) ^ (2 : ℝ) * ENNReal.ofReal d =
      ENNReal.ofReal cGNS := by
    have hgp : 0 ≤ gnsGamma (n + 3) 2 / (2 * d) := by rw [hγ]; positivity
    rw [ENNReal.ofReal_rpow_of_nonneg hgp (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_two,
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1; rw [hγ]; dsimp [cGNS]; field_simp [hd_pos.ne', hdm2_pos.ne']
  have hcac := caccioppoli_power_weighted hlam hLam hβ hA_meas hA_ell hA_bd hu hu_nn hζ hζ_cs hsub
  have hw_le : (∫⁻ x, ENNReal.ofReal (w x) ^ (2 * χ)) ≤ ∫⁻ x, ‖w x‖ₑ ^ (2 * χ) :=
    lintegral_mono fun x ↦ ENNReal.rpow_le_rpow
      (by rw [Real.enorm_eq_ofReal_abs]; exact ENNReal.ofReal_le_ofReal (le_abs_self _))
      (by linarith)
  calc (∫⁻ x, ENNReal.ofReal (w x) ^ (2 * χ)) ^ χ⁻¹
      ≤ (∫⁻ x, ‖w x‖ₑ ^ (2 * χ)) ^ χ⁻¹ := ENNReal.rpow_le_rpow hw_le (inv_nonneg.mpr hχ_pos.le)
    _ ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
          (∑ i, (∫⁻ x, ‖partialDeriv w i x‖ₑ ^ (2 : ℝ)) ^ (2 : ℝ)⁻¹) ^ (2 : ℝ) := hsq_lhs
    _ ≤ ENNReal.ofReal (gnsGamma (n + 3) 2 / (2 * d)) ^ (2 : ℝ) *
          (ENNReal.ofReal d * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x))) := by gcongr
    _ = ENNReal.ofReal cGNS * ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec w x)) := by
        rw [← mul_assoc, hconst_eq]
    _ ≤ ENNReal.ofReal cGNS *
          (ENNReal.ofReal cCac *
            ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β))) := by gcongr
    _ = ENNReal.ofReal (cGNS * cCac) *
          ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by dsimp [cGNS]; positivity)]

end CaccioppoliAndMoserPDE

section BallCutoffAndLocalBoundedness

/-- Open Euclidean ball `{ x : Fin d → ℝ | ∑ i, (x i - x₀ i)² < r² }`. -/
def euclBall {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : Set (Fin d → ℝ) :=
  {x | euclNormSq (x - x₀) < r ^ 2}

lemma isOpen_euclBall {d : ℕ} (x₀ : Fin d → ℝ) (r : ℝ) : IsOpen (euclBall x₀ r) := by
  have hc : Continuous (fun x : Fin d → ℝ ↦ euclNormSq (x - x₀)) :=
    continuous_finsetSum Finset.univ fun i _ ↦
      ((continuous_apply i).sub continuous_const).pow 2
  exact isOpen_lt hc continuous_const

/-- Smooth `C¹` cubic Hermite transition function `ψ : ℝ → ℝ` with `ψ = 0` on `(-∞, 0]`,
`ψ = 1` on `[1, ∞)`, and `0 ≤ ψ' ≤ 3/2` everywhere. -/
def cubicHermite (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 1 else 3 * t ^ 2 - 2 * t ^ 3

/-- Derivative of `cubicHermite`. -/
def cubicHermiteDeriv (t : ℝ) : ℝ :=
  if t ≤ 0 then 0 else if 1 ≤ t then 0 else 6 * t * (1 - t)

lemma cubicHermiteDeriv_bounds (t : ℝ) :
    0 ≤ cubicHermiteDeriv t ∧ cubicHermiteDeriv t ≤ 3 / 2 := by
  unfold cubicHermiteDeriv
  split_ifs with h0 h1
  · norm_num
  · norm_num
  · push Not at h0 h1
    exact ⟨by nlinarith, by nlinarith [sq_nonneg (t - 1 / 2)]⟩

lemma hasDerivAt_cubicHermite (t : ℝ) : HasDerivAt cubicHermite (cubicHermiteDeriv t) t := by
  unfold cubicHermite cubicHermiteDeriv
  by_cases h0 : t < 0
  · have hev : (fun s ↦ if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3)
        =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds h0] with s hs; simp [le_of_lt hs]
    simp only [h0.le, ↓reduceIte]
    exact (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hev
  by_cases h1 : 1 < t
  · have hev : (fun s ↦ if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3)
        =ᶠ[𝓝 t] fun _ ↦ 1 := by
      filter_upwards [Ioi_mem_nhds h1] with s hs
      have hs0 : ¬ s ≤ 0 := by
        have : (1 : ℝ) < s := hs; linarith
      simp [hs0, le_of_lt hs]
    have ht0 : ¬ t ≤ 0 := by linarith
    simp only [ht0, h1.le, ↓reduceIte]
    exact (hasDerivAt_const t (1 : ℝ)).congr_of_eventuallyEq hev
  by_cases he0 : t = 0
  · subst he0
    simp only [le_refl, ↓reduceIte, hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ s : ℝ, |s| < 1 →
        ‖s⁻¹ • ((if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3) - 0)‖ ≤
          5 * |s| := fun s hs ↦ by
      rw [smul_eq_mul, sub_zero, Real.norm_eq_abs, abs_mul, abs_inv]
      split_ifs with hs0 hs1
      · simp [abs_nonneg]
      · exfalso; linarith [(abs_lt.mp hs).2]
      · push Not at hs0 hs1
        have hs_pos : 0 < s := hs0
        rw [abs_of_pos hs_pos, show 3 * s ^ 2 - 2 * s ^ 3 = s * (3 * s - 2 * s ^ 2) by ring,
          abs_mul, abs_of_pos hs_pos, ← mul_assoc, inv_mul_cancel₀ hs_pos.ne', one_mul]
        rw [abs_of_nonneg (by nlinarith)]
        nlinarith
    have hlim5 : Tendsto (fun s : ℝ ↦ 5 * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa only [mul_zero, abs_zero] using
          (continuous_abs.tendsto (0 : ℝ)).const_mul (5 : ℝ))
    refine squeeze_zero_norm' ?_ hlim5
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
    have habs : |s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    simpa only [zero_add, le_refl, ↓reduceIte, Real.norm_eq_abs] using hbd s habs
  by_cases he1 : t = 1
  · subst he1
    simp only [show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte,
      hasDerivAt_iff_tendsto_slope_zero]
    have hbd : ∀ s : ℝ, |s| < 1 →
        ‖s⁻¹ • ((if 1 + s ≤ 0 then (0 : ℝ) else if 1 ≤ 1 + s then 1
            else 3 * (1 + s) ^ 2 - 2 * (1 + s) ^ 3) - 1)‖ ≤ 5 * |s| := fun s hs ↦ by
      rw [smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_inv]
      split_ifs with hs0 hs1
      · exfalso; linarith [(abs_lt.mp hs).1]
      · simp [abs_nonneg]
      · push Not at hs0 hs1
        have hs_neg : s < 0 := by linarith
        have hfac : 3 * (1 + s) ^ 2 - 2 * (1 + s) ^ 3 - 1 = s * (-s * (3 + 2 * s)) := by ring
        rw [hfac, abs_mul, ← mul_assoc, inv_mul_cancel₀ (abs_pos.mpr hs_neg.ne).ne', one_mul,
          abs_mul, abs_of_pos (by linarith : 0 < -s), abs_of_pos (by linarith : 0 < 3 + 2 * s),
          abs_of_neg hs_neg]
        nlinarith
    have hlim5 : Tendsto (fun s : ℝ ↦ 5 * |s|) (𝓝[≠] (0 : ℝ)) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa only [mul_zero, abs_zero] using
          (continuous_abs.tendsto (0 : ℝ)).const_mul (5 : ℝ))
    refine squeeze_zero_norm' ?_ hlim5
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)] with s hs
    have habs : |s| < 1 := by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hs
    simpa only [show ¬ (1 : ℝ) ≤ 0 by norm_num, le_refl, ↓reduceIte, Real.norm_eq_abs] using
      hbd s habs
  have hlo : 0 < t := lt_of_le_of_ne (not_lt.mp h0) (Ne.symm he0)
  have hhi : t < 1 := lt_of_le_of_ne (not_lt.mp h1) he1
  have hev : (fun s ↦ if s ≤ 0 then (0 : ℝ) else if 1 ≤ s then 1 else 3 * s ^ 2 - 2 * s ^ 3)
      =ᶠ[𝓝 t] fun s ↦ 3 * s ^ 2 - 2 * s ^ 3 := by
    filter_upwards [Ioo_mem_nhds hlo hhi] with s hs
    simp [not_le.mpr hs.1, not_le.mpr hs.2]
  simp only [not_le.mpr hlo, not_le.mpr hhi, ↓reduceIte]
  have hd : HasDerivAt (fun s : ℝ ↦ 3 * s ^ 2 - 2 * s ^ 3) (6 * t * (1 - t)) t :=
    (((hasDerivAt_pow 2 t).const_mul 3).sub ((hasDerivAt_pow 3 t).const_mul 2)).congr_deriv
      (by ring)
  exact hd.congr_of_eventuallyEq hev

lemma contDiff_cubicHermite : ContDiff ℝ 1 cubicHermite := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t ↦ (hasDerivAt_cubicHermite t).differentiableAt, ?_⟩
  have hdeq : deriv cubicHermite = cubicHermiteDeriv :=
    funext fun t ↦ (hasDerivAt_cubicHermite t).deriv
  rw [hdeq]
  exact Continuous.if_le continuous_const
    (Continuous.if_le continuous_const
      ((continuous_const.mul continuous_id).mul (continuous_const.sub continuous_id))
      continuous_const continuous_id fun t ht ↦ by
        have ht1 : (1 : ℝ) = t := ht; rw [← ht1]; norm_num)
    continuous_id continuous_const fun t ht ↦ by subst ht; simp

/-- Explicit `C¹_c` radial cutoff between `euclBall x₀ r₁` and `euclBall x₀ r₂` (`0 ≤ r₁ < r₂`). -/
def ballCutoff {d : ℕ} (x₀ : Fin d → ℝ) (r₁ r₂ : ℝ) (x : Fin d → ℝ) : ℝ :=
  cubicHermite ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2))

lemma ballCutoff_contDiff {d : ℕ} (x₀ : Fin d → ℝ) (r₁ r₂ : ℝ) :
    ContDiff ℝ 1 (ballCutoff x₀ r₁ r₂) := by
  have hs : ContDiff ℝ 1 (fun x : Fin d → ℝ ↦
      (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2)) := by
    refine (contDiff_const.sub ?_).div_const _
    exact ContDiff.sum fun i _ ↦
      ((contDiff_apply ℝ ℝ i).sub contDiff_const).pow 2
  exact contDiff_cubicHermite.comp hs

lemma ballCutoff_eq_one {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr : r₁ < r₂)
    {x : Fin d → ℝ} (hx : x ∈ euclBall x₀ r₁) : ballCutoff x₀ r₁ r₂ x = 1 := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hx' : euclNormSq (x - x₀) < r₁ ^ 2 := hx
  have hge : 1 ≤ (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) :=
    (one_le_div hden).mpr (by linarith)
  unfold ballCutoff cubicHermite
  have hng : ¬ (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 := by linarith
  simp only [hng, hge, ↓reduceIte]

lemma ballCutoff_eq_zero {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ} (hr1 : 0 ≤ r₁) (hr : r₁ < r₂)
    {x : Fin d → ℝ} (hx : x ∉ euclBall x₀ r₂) : ballCutoff x₀ r₁ r₂ x = 0 := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hx' : r₂ ^ 2 ≤ euclNormSq (x - x₀) := by
    simp only [euclBall, mem_ofPred_eq, not_lt] at hx; exact hx
  have hle : (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  unfold ballCutoff cubicHermite
  simp only [hle, ↓reduceIte]

lemma ballCutoff_hasCompactSupport {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ < r₂) : HasCompactSupport (ballCutoff x₀ r₁ r₂) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_closedBall x₀ r₂) fun x hx ↦ ?_
  rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
  intro i
  have hmem : x ∈ euclBall x₀ r₂ := by
    by_contra hnot; exact hx (ballCutoff_eq_zero hr1 hr hnot)
  have hsq : (x i - x₀ i) ^ 2 ≤ r₂ ^ 2 :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j - x₀ j)) (Finset.mem_univ i)).trans hmem.le
  rw [Real.dist_eq]
  nlinarith [sq_abs (x i - x₀ i), abs_nonneg (x i - x₀ i)]

lemma ballCutoff_partialDeriv {d : ℕ} (x₀ : Fin d → ℝ) (r₁ r₂ : ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv (ballCutoff x₀ r₁ r₂) i x =
      cubicHermiteDeriv ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2)) *
        (-2 * (x i - x₀ i) / (r₂ ^ 2 - r₁ ^ 2)) := by
  have hsum : HasFDerivAt (fun y : Fin d → ℝ ↦ euclNormSq (y - x₀))
      (∑ j : Fin d, (2 * (x j - x₀ j)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) x := by
    refine HasFDerivAt.fun_sum fun j _ ↦ ?_
    have hproj : HasFDerivAt (fun y : Fin d → ℝ ↦ y j - x₀ j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) x :=
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j).hasFDerivAt.sub_const _
    have hsq : (fun y : Fin d → ℝ ↦ (y j - x₀ j) ^ 2) =
        fun y ↦ (y j - x₀ j) * (y j - x₀ j) := funext fun y ↦ sq _
    change HasFDerivAt (fun y : Fin d → ℝ ↦ (y j - x₀ j) ^ 2) _ x
    rw [hsq]
    exact (hproj.mul hproj).congr_fderiv (by ext v; simp; ring)
  have hs : HasFDerivAt (fun y : Fin d → ℝ ↦
      (r₂ ^ 2 - euclNormSq (y - x₀)) / (r₂ ^ 2 - r₁ ^ 2))
      (((r₂ ^ 2 - r₁ ^ 2)⁻¹) • (-(∑ j : Fin d,
        (2 * (x j - x₀ j)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j))) x := by
    have hrew : (fun y : Fin d → ℝ ↦ (r₂ ^ 2 - euclNormSq (y - x₀)) / (r₂ ^ 2 - r₁ ^ 2)) =
        fun y ↦ (r₂ ^ 2 - r₁ ^ 2)⁻¹ * (r₂ ^ 2 - euclNormSq (y - x₀)) := by
      ext y; ring
    rw [hrew]
    exact ((hasFDerivAt_const (r₂ ^ 2) x).sub hsum).const_mul (r₂ ^ 2 - r₁ ^ 2)⁻¹
      |>.congr_fderiv (by ext v; simp)
  have hcomp := (hasDerivAt_cubicHermite
    ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2))).comp_hasFDerivAt x hs
  unfold partialDeriv
  change fderiv ℝ (cubicHermite ∘ fun y ↦
    (r₂ ^ 2 - euclNormSq (y - x₀)) / (r₂ ^ 2 - r₁ ^ 2)) x (Pi.single i 1) = _
  rw [hcomp.fderiv]
  simp only [_root_.smul_apply, smul_eq_mul, _root_.neg_apply, FunLike.coe_sum,
    Finset.sum_apply, ContinuousLinearMap.proj_apply]
  have hsingle : ∑ j : Fin d, 2 * (x j - x₀ j) * (Pi.single i (1 : ℝ) : Fin d → ℝ) j =
      2 * (x i - x₀ i) := by
    rw [Finset.sum_eq_single i (fun j _ hj ↦ by simp [Pi.single_eq_of_ne hj])
      (fun hmem ↦ absurd (Finset.mem_univ i) hmem)]
    simp
  rw [hsingle]; ring

lemma ballCutoff_grad_sq_le {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ < r₂) (x : Fin d → ℝ) :
    euclNormSq (gradVec (ballCutoff x₀ r₁ r₂) x) ≤ (3 / (r₂ - r₁)) ^ 2 := by
  have hr2_pos : 0 < r₂ := by linarith
  have hgap_pos : 0 < r₂ - r₁ := by linarith
  have hsum_pos : 0 < r₂ + r₁ := by linarith
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  let t : ℝ := (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2)
  have hnorm_eq : euclNormSq (gradVec (ballCutoff x₀ r₁ r₂) x) =
      cubicHermiteDeriv t ^ 2 * (4 * euclNormSq (x - x₀) / (r₂ ^ 2 - r₁ ^ 2) ^ 2) := by
    unfold euclNormSq gradVec
    simp_rw [ballCutoff_partialDeriv x₀ r₁ r₂, mul_pow]
    rw [← Finset.mul_sum]
    congr 1
    simp_rw [div_pow, ← Finset.sum_div, mul_pow, ← Finset.mul_sum]
    norm_num
  rw [hnorm_eq]
  by_cases ht0 : t ≤ 0
  · have hz : cubicHermiteDeriv t = 0 := by simp only [cubicHermiteDeriv, ht0, ↓reduceIte]
    rw [hz]; norm_num; positivity
  have hs_lt : euclNormSq (x - x₀) < r₂ ^ 2 := by
    have : 0 < (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) := not_le.mp ht0
    have := (lt_div_iff₀ hden).mp this; linarith
  have hbd := cubicHermiteDeriv_bounds t
  calc cubicHermiteDeriv t ^ 2 * (4 * euclNormSq (x - x₀) / (r₂ ^ 2 - r₁ ^ 2) ^ 2)
      ≤ (3 / 2) ^ 2 * (4 * r₂ ^ 2 / (r₂ ^ 2 - r₁ ^ 2) ^ 2) :=
        mul_le_mul (pow_le_pow_left₀ hbd.1 hbd.2 2)
          (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _))
          (div_nonneg (mul_nonneg (by norm_num) (euclNormSq_nonneg _)) (sq_nonneg _))
          (by norm_num)
    _ = (3 * r₂ / ((r₂ - r₁) * (r₂ + r₁))) ^ 2 := by
        field_simp [hden.ne', hgap_pos.ne', hsum_pos.ne']; ring
    _ ≤ (3 / (r₂ - r₁)) ^ 2 := by
        refine pow_le_pow_left₀ (by positivity) ?_ 2
        rw [div_le_div_iff₀ (mul_pos hgap_pos hsum_pos) hgap_pos]
        nlinarith

lemma ballCutoff_grad_eq_zero {d : ℕ} {x₀ : Fin d → ℝ} {r₁ r₂ : ℝ}
    (hr1 : 0 ≤ r₁) (hr : r₁ < r₂) {x : Fin d → ℝ} (hx : x ∉ euclBall x₀ r₂) :
    euclNormSq (gradVec (ballCutoff x₀ r₁ r₂) x) = 0 := by
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hx' : r₂ ^ 2 ≤ euclNormSq (x - x₀) := by
    simp only [euclBall, mem_ofPred_eq, not_lt] at hx; exact hx
  have hle : (r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) hden.le
  have hz : cubicHermiteDeriv ((r₂ ^ 2 - euclNormSq (x - x₀)) / (r₂ ^ 2 - r₁ ^ 2)) = 0 := by
    simp only [cubicHermiteDeriv, hle, ↓reduceIte]
  unfold euclNormSq gradVec
  simp_rw [ballCutoff_partialDeriv x₀ r₁ r₂, hz, zero_mul]
  simp

/-- **De Giorgi–Nash–Moser `L^{p₀} → L^∞` local boundedness (Gilbarg–Trudinger Theorem 8.17)**
for ALL `d = n + 3 ≥ 3`, ALL `x₀ : Fin d → ℝ`, ALL `R > 0`, ALL `p₀ ≥ 2`, and ALL measurable
(possibly discontinuous and non-symmetric!) uniformly elliptic matrices `A`:
$$u(x) \le C_1^{d / (2 p_0)} \, 4^{d (d - 2) / (4 p_0)} \, R^{-d / p_0}
  \left(\int_{B_R(x_0)} u^{p_0}\right)^{1/p_0} \quad \text{a.e. on } B_{R/2}(x_0).$$
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 6.3" (relation := adapted)]
theorem moser_local_boundedness_ball {n : ℕ}
    {A : (Fin (n + 3) → ℝ) → Matrix (Fin (n + 3)) (Fin (n + 3)) ℝ}
    {lam Lam p₀ R : ℝ} (x₀ : Fin (n + 3) → ℝ)
    (hlam : 0 < lam) (hLam : 0 ≤ Lam) (hp₀ : 2 ≤ p₀) (hR : 0 < R)
    (hA_meas : ∀ i j, Measurable (fun x ↦ A x i j))
    (hA_ell : ∀ x ξ, lam * euclNormSq ξ ≤ dotProduct (A x *ᵥ ξ) ξ)
    (hA_bd : ∀ x ξ, euclNormSq (A x *ᵥ ξ) ≤ Lam ^ 2 * euclNormSq ξ)
    {u : (Fin (n + 3) → ℝ) → ℝ}
    (hu : ContDiff ℝ 1 u) (hu_nn : ∀ x, 0 ≤ u x)
    (hsub : ∀ φ : (Fin (n + 3) → ℝ) → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ →
      (∀ x, 0 ≤ φ x) →
      ∫ x, dotProduct (A x *ᵥ gradVec u x) (gradVec φ x) ≤ 0) :
    let d : ℝ := (n + 3 : ℕ)
    let C₁ : ℝ := (((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2)) * 144
    ∀ᵐ x ∂(volume.restrict (euclBall x₀ (R / 2))),
      ENNReal.ofReal (u x) ≤
        ENNReal.ofReal (C₁ ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀)) *
            R ^ (-d / p₀)) *
          (∫⁻ y in euclBall x₀ R, ENNReal.ofReal (u y) ^ p₀) ^ p₀⁻¹ := by
  intro d C₁
  have hd_eq : d = (n : ℝ) + 3 := by dsimp [d]; push_cast; rfl
  have hd_pos : 0 < d := by linarith
  have hdm1_pos : 0 < d - 1 := by linarith
  have hdm2_pos : 0 < d - 2 := by linarith
  have hp₀_pos : 0 < p₀ := by linarith
  let χ : ℝ := d / (d - 2)
  have hχ_gt1 : 1 < χ := (one_lt_div hdm2_pos).mpr (by linarith)
  have hχ_pos : 0 < χ := by linarith
  have hC₁_pos : 0 < C₁ := by dsimp [C₁]; positivity
  let r : ℕ → ℝ := fun k ↦ R * (1 / 2 + (1 / 2 : ℝ) ^ (k + 1))
  let Ω : ℕ → Set (Fin (n + 3) → ℝ) := fun k ↦ euclBall x₀ (r k)
  have hΩ_meas : ∀ k, MeasurableSet (Ω k) := fun k ↦ (isOpen_euclBall x₀ (r k)).measurableSet
  have hr0 : r 0 = R := by dsimp [r]; ring
  have hΩ0 : Ω 0 = euclBall x₀ R := by dsimp [Ω]; rw [hr0]
  have hsub_half : euclBall x₀ (R / 2) ⊆ ⋂ k, Ω k := fun x hx ↦
    mem_iInter.mpr fun k ↦ lt_of_lt_of_le hx (by
      have hge : R / 2 ≤ r k := by
        dsimp [r]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (k + 1)]
      exact pow_le_pow_left₀ (by positivity) hge 2)
  have hstep : ∀ k : ℕ,
      (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x) ^ (p₀ * χ ^ (k + 1))) ^ (p₀ * χ ^ (k + 1))⁻¹ ≤
        ENNReal.ofReal ((C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) ^ (p₀ * χ ^ k)⁻¹) *
          (∫⁻ x in Ω k, ENNReal.ofReal (u x) ^ (p₀ * χ ^ k)) ^ (p₀ * χ ^ k)⁻¹ := fun k ↦ by
    let β : ℝ := (p₀ / 2) * χ ^ k
    have hβ_ge1 : 1 ≤ β := by
      have : 1 ≤ χ ^ k := one_le_pow₀ hχ_gt1.le
      dsimp [β]; nlinarith
    have h2β : 2 * β = p₀ * χ ^ k := by dsimp [β]; ring
    have hr1_nn : 0 ≤ r (k + 1) := by dsimp [r]; positivity
    have hgap : r k - r (k + 1) = R * (1 / 2 : ℝ) ^ (k + 2) := by
      dsimp [r]; ring
    have hr_lt : r (k + 1) < r k := by
      have : 0 < R * (1 / 2 : ℝ) ^ (k + 2) := by positivity
      linarith
    let ζ := ballCutoff x₀ (r (k + 1)) (r k)
    have hms := moser_step_elliptic_pde hlam hLam hβ_ge1 hA_meas hA_ell hA_bd hu hu_nn
      (ballCutoff_contDiff x₀ (r (k + 1)) (r k))
      (ballCutoff_hasCompactSupport hr1_nn hr_lt) hsub
    have hL_le : ∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x) ^ (p₀ * χ ^ (k + 1)) ≤
        ∫⁻ x, ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ) := by
      calc ∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x) ^ (p₀ * χ ^ (k + 1))
          = ∫⁻ x in Ω (k + 1), ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ) :=
            setLIntegral_congr_fun (hΩ_meas (k + 1)) fun x hx ↦ by
              dsimp only [ζ]
              rw [ballCutoff_eq_one hr1_nn hr_lt hx, one_mul,
                ← ENNReal.ofReal_rpow_of_nonneg (hu_nn x) (by linarith),
                ← ENNReal.rpow_mul]
              congr 1; dsimp [β]; ring
        _ ≤ ∫⁻ x, ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ) := setLIntegral_le_lintegral _ _
    have hR_le : ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) ≤
        ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
          ∫⁻ x in Ω k, ENNReal.ofReal (u x) ^ (p₀ * χ ^ k) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β))
          = ∫⁻ x in Ω k, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := by
            rw [← lintegral_indicator (hΩ_meas k)]
            refine lintegral_congr fun x ↦ ?_
            by_cases hx : x ∈ Ω k
            · simp [hx]
            · simp only [indicator_of_notMem hx]
              dsimp only [ζ]
              rw [ballCutoff_grad_eq_zero hr1_nn hr_lt hx, zero_mul, ENNReal.ofReal_zero]
        _ ≤ ∫⁻ x in Ω k, ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
              ENNReal.ofReal (u x) ^ (p₀ * χ ^ k) :=
            lintegral_mono fun x ↦ by
              rw [← h2β, ENNReal.ofReal_rpow_of_nonneg (hu_nn x) (by linarith),
                ← ENNReal.ofReal_mul (sq_nonneg _)]
              exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
                (ballCutoff_grad_sq_le hr1_nn hr_lt x) (Real.rpow_nonneg (hu_nn x) _))
    have hgrad_c : (3 / (r k - r (k + 1))) ^ 2 = 144 * R ^ (-2 : ℝ) * (4 : ℝ) ^ k := by
      rw [hgap]
      have hpow : (1 / 2 : ℝ) ^ (k + 2) = (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k := by ring
      have hR2 : R ^ (-2 : ℝ) = (R ^ 2)⁻¹ := by
        rw [Real.rpow_neg hR.le]; norm_cast
      have h4k : (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ = (4 : ℝ) ^ k := by
        rw [← pow_mul, mul_comm k 2, pow_mul, show (1 / 2 : ℝ) ^ 2 = (4 : ℝ)⁻¹ by norm_num,
          inv_pow, inv_inv]
      rw [hpow, hR2, div_pow, mul_pow, mul_pow]
      have hne1 : (1 / 2 : ℝ) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
      calc (3 : ℝ) ^ 2 / (R ^ 2 * ((1 / 4 : ℝ) ^ 2 * ((1 / 2 : ℝ) ^ k) ^ 2))
          = (3 : ℝ) ^ 2 * ((1 / 4 : ℝ) ^ 2)⁻¹ * (R ^ 2)⁻¹ * (((1 / 2 : ℝ) ^ k) ^ 2)⁻¹ := by
            field_simp [hR.ne', hne1]
        _ = 144 * (R ^ 2)⁻¹ * (4 : ℝ) ^ k := by rw [h4k]; norm_num
    have hcomb : (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x) ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹ ≤
        ENNReal.ofReal (C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
          ∫⁻ x in Ω k, ENNReal.ofReal (u x) ^ (p₀ * χ ^ k) := by
      calc (∫⁻ x in Ω (k + 1), ENNReal.ofReal (u x) ^ (p₀ * χ ^ (k + 1))) ^ χ⁻¹
          ≤ (∫⁻ x, ENNReal.ofReal (ζ x * u x ^ β) ^ (2 * χ)) ^ χ⁻¹ :=
            ENNReal.rpow_le_rpow hL_le (inv_nonneg.mpr hχ_pos.le)
        _ ≤ ENNReal.ofReal ((((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2))) *
              ∫⁻ x, ENNReal.ofReal (euclNormSq (gradVec ζ x) * u x ^ (2 * β)) := hms
        _ ≤ ENNReal.ofReal ((((d - 1) / (d - 2)) ^ 2 / d) * (2 * (1 + 4 * (Lam / lam) ^ 2))) *
              (ENNReal.ofReal ((3 / (r k - r (k + 1))) ^ 2) *
                ∫⁻ x in Ω k, ENNReal.ofReal (u x) ^ (p₀ * χ ^ k)) := by gcongr
        _ = ENNReal.ofReal (C₁ * R ^ (-2 : ℝ) * (4 : ℝ) ^ k) *
              ∫⁻ x in Ω k, ENNReal.ofReal (u x) ^ (p₀ * χ ^ k) := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), hgrad_c]
            congr 2; dsimp [C₁]; ring
    have hraise := ENNReal.rpow_le_rpow hcomb (by positivity : 0 ≤ (p₀ * χ ^ k)⁻¹)
    rw [← ENNReal.rpow_mul, show χ⁻¹ * (p₀ * χ ^ k)⁻¹ = (p₀ * χ ^ (k + 1))⁻¹ by
        rw [← mul_inv]; congr 1; ring,
      ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)] at hraise
    exact hraise
  have hmoser := moser_iteration_essSup
    (Ω := Ω) (u := fun x ↦ ENNReal.ofReal (u x))
    (ENNReal.continuous_ofReal.comp hu.continuous).measurable.aemeasurable
    (ENNReal.continuous_ofReal.comp hu.continuous).measurable.aemeasurable
    hp₀_pos hχ_gt1 (mul_pos hC₁_pos (Real.rpow_pos_of_pos hR (-2)))
    (by norm_num : (1 : ℝ) ≤ 4) hstep
  have hchi1 : χ / (p₀ * (χ - 1)) = d / (2 * p₀) := by
    dsimp [χ]; field_simp [hp₀_pos.ne', hdm2_pos.ne']; ring
  have hchi2 : χ / (p₀ * (χ - 1) ^ 2) = d * (d - 2) / (4 * p₀) := by
    dsimp [χ]; field_simp [hp₀_pos.ne', hdm2_pos.ne']; ring
  have hconst_simp : (C₁ * R ^ (-2 : ℝ)) ^ (χ / (p₀ * (χ - 1))) *
        (4 : ℝ) ^ (χ / (p₀ * (χ - 1) ^ 2)) =
      C₁ ^ (d / (2 * p₀)) * (4 : ℝ) ^ (d * (d - 2) / (4 * p₀)) * R ^ (-d / p₀) := by
    rw [hchi1, hchi2, Real.mul_rpow hC₁_pos.le (Real.rpow_nonneg hR.le (-2)),
      ← Real.rpow_mul hR.le,
      show (-2 : ℝ) * (d / (2 * p₀)) = -d / p₀ by field_simp [hp₀_pos.ne']]
    ring
  rw [hΩ0, hconst_simp] at hmoser
  exact ae_mono (Measure.restrict_mono hsub_half le_rfl) hmoser

end BallCutoffAndLocalBoundedness

end OptimizationDynamics.PDE.Elliptic.DeGiorgiMoserIteration
