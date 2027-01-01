/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Analysis.PSeries
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # Stochastic Heat Equation Driven by Space–Time White Noise

Formalizes the Walsh (1986) / Da Prato–Zabczyk (2014) variance, regularity, and dimension
threshold analysis of the stochastic heat equation `∂_t u = Δ u + ξ` driven by space–time
white noise ([karatzasshreve1991]; [evans2010]; [pazy1983] — *note: `walsh1986`,
`dapratozabczyk2014`, and `khoshnevisan2014` are not yet in `docs/references.bib`*):

1. **Walsh mild-solution variance & exact `d = 1` vs. `d ≥ 2` threshold:**
   - `heatKernel1D`: 1D heat kernel `(4π s)^{-1/2} exp(-y² / (4 s))`.
   - `heatKernel1D_sq_integral`: exact `∫_ℝ G_s(y)² dy = (8π s)^{-1/2}`.
   - `walsh_1d_variance_exact`: exact closed-form `∫₀ᵗ (8π s)^{-1/2} ds = √(t / (2π))`.
   - `walsh_2d_divergence`: exact logarithmic divergence `log(t / ε) / (8π) → +∞` as `ε → 0⁺`.
   - `walsh_ge3_divergence`: exact algebraic divergence `ε^{1 - d/2} → +∞` for all `d ≥ 3`.
2. **Spectral 1D Dirichlet stochastic heat equation on `(0, π)`:**
   - `ouModeVar k t := (1 - exp(-2 k² t)) / (2 k²)` and `ouModeVar_exact_integral`.
   - `she1d_l2_variance_le_pi_sq_div_12`: exact trace bound `∑ ouModeVar(k+1, t) ≤ π² / 12`.
   - `she1d_sobolev_threshold`: exact `H^s` regularity dichotomy (summable iff `s < 1/2`).
3. **Exact `O(h^{1/2})` time-increment variance (Kolmogorov–Chentsov `γ < 1/4`):**
   - `she1d_time_increment_l2_bound`: exact bound
     `∑' k, (1 - exp(-(k+1)² h))² / (2 (k+1)²) ≤ 2 √h` for all `0 < h ≤ 1`.
4. **Sharp 2D spectral divergence counterexample:**
   - `she2d_dirichlet_spectral_not_summable`: `∑_{j,k ≥ 1} 1 / (2 (j² + k²)) = +∞`.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.Dynamics.StochasticHeatWhiteNoise

/-! ### 1. Heat kernel square-integral & `d = 1` vs `d ≥ 2` Walsh–Dalang threshold -/

/-- The 1D heat kernel `G_s(y) = (4π s)^{-1/2} exp(-y² / (4 s))` for `s > 0`. -/
def heatKernel1D (s y : ℝ) : ℝ :=
  (Real.sqrt (4 * Real.pi * s))⁻¹ * Real.exp (-y ^ 2 / (4 * s))

/-- **Exact 1D heat-kernel square integral:**
`∫ y : ℝ, (heatKernel1D s y)² = (Real.sqrt (8 * Real.pi * s))⁻¹` for all `s > 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Section 2.3 (Exact L² norm squared of the 1D heat kernel)" (relation := adapted)]
theorem heatKernel1D_sq_integral {s : ℝ} (hs : 0 < s) :
    ∫ y : ℝ, (heatKernel1D s y) ^ 2 = (Real.sqrt (8 * Real.pi * s))⁻¹ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : (fun y : ℝ ↦ (heatKernel1D s y) ^ 2) =
      fun y : ℝ ↦ (4 * Real.pi * s)⁻¹ * Real.exp (-(1 / (2 * s)) * y ^ 2) := by
    ext y; unfold heatKernel1D
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), ← Real.exp_nat_mul]
    congr 2; push_cast; field_simp [hs.ne']; ring
  rw [hrew, integral_const_mul, integral_gaussian]
  have hsqrt : Real.sqrt (Real.pi / (1 / (2 * s))) = Real.sqrt (2 * Real.pi * s) := by
    congr 1; field_simp [hs.ne']
  rw [hsqrt]
  have hprod : Real.sqrt (8 * Real.pi * s) * Real.sqrt (2 * Real.pi * s) = 4 * Real.pi * s := by
    rw [← Real.sqrt_mul (by positivity)]
    have : 8 * Real.pi * s * (2 * Real.pi * s) = (4 * Real.pi * s) ^ 2 := by ring
    rw [this, Real.sqrt_sq (by positivity)]
  have hne1 : 4 * Real.pi * s ≠ 0 := by positivity
  have hne2 : Real.sqrt (8 * Real.pi * s) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hne1, hne2]
  rw [show Real.pi * s * 2 = 2 * Real.pi * s by ring,
    show Real.pi * s * 8 = 8 * Real.pi * s by ring, mul_comm, hprod]

/-- **Exact 1D Walsh stochastic heat equation variance:**
`∫ s in 0..t, (8π s)^{-1/2} = √(t / (2π))` for all `t ≥ 0` (exact `O(t^{1/4})` std dev!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 4.3 (Exact variance √(t / (2π)) of the 1D stochastic heat equation)"
  (relation := adapted)]
theorem walsh_1d_variance_exact {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (0 : ℝ)..t, (8 * Real.pi * s) ^ (-(1 : ℝ) / 2) =
      Real.sqrt (t / (2 * Real.pi)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hrew : Set.EqOn (fun s : ℝ ↦ (8 * Real.pi * s) ^ (-(1 : ℝ) / 2))
      (fun s : ℝ ↦ (Real.sqrt (8 * Real.pi))⁻¹ * s ^ (-(1 : ℝ) / 2)) (Set.Ioc 0 t) :=
    fun s hs ↦ by
      dsimp only
      rw [Real.mul_rpow (by positivity) hs.1.le]
      congr 1
      rw [show (-(1 : ℝ) / 2) = -((1 : ℝ) / 2) by ring, Real.rpow_neg (by positivity),
        ← Real.sqrt_eq_rpow]
  have hint_eq : ∫ s in (0 : ℝ)..t, (8 * Real.pi * s) ^ (-(1 : ℝ) / 2) =
      (Real.sqrt (8 * Real.pi))⁻¹ * ∫ s in (0 : ℝ)..t, s ^ (-(1 : ℝ) / 2) := by
    rw [intervalIntegral.integral_of_le ht, intervalIntegral.integral_of_le ht,
      setIntegral_congr_fun measurableSet_Ioc hrew, integral_const_mul]
  rw [hint_eq, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -(1 : ℝ) / 2))]
  have h1 : (-(1 : ℝ) / 2) + 1 = (1 : ℝ) / 2 := by norm_num
  rw [h1, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
  have hden : Real.sqrt (8 * Real.pi) = 2 * Real.sqrt (2 * Real.pi) := by
    rw [show 8 * Real.pi = 2 ^ 2 * (2 * Real.pi) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq (by norm_num)]
  rw [hden, Real.sqrt_div ht]
  field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 2 * Real.pi)).ne']

/-- **Exact 2D Walsh divergence (logarithmic blow-up):**
For every `t > 0`:
1. `∫ s in ε..t, (8π s)⁻¹ = (8π)⁻¹ * log(t / ε)` for all `0 < ε ≤ t`,
2. `∫ s in ε..t, (8π s)⁻¹ → +∞` as `ε → 0⁺`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Section 2.3 (Logarithmic divergence of 2D white-noise heat kernel convolution)"
  (relation := adapted)]
theorem walsh_2d_divergence {t : ℝ} (ht : 0 < t) :
    (∀ ε : ℝ, 0 < ε → ε ≤ t →
      ∫ s in ε..t, (8 * Real.pi * s)⁻¹ = (8 * Real.pi)⁻¹ * Real.log (t / ε)) ∧
    Tendsto (fun ε : ℝ ↦ ∫ s in ε..t, (8 * Real.pi * s)⁻¹) (𝓝[>] 0) atTop := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have heval : ∀ ε : ℝ, 0 < ε → ε ≤ t →
      ∫ s in ε..t, (8 * Real.pi * s)⁻¹ = (8 * Real.pi)⁻¹ * Real.log (t / ε) :=
    fun ε hε hεt ↦ by
      have hrew : (fun s : ℝ ↦ (8 * Real.pi * s)⁻¹) =
          fun s : ℝ ↦ (8 * Real.pi)⁻¹ * s⁻¹ := by ext s; rw [mul_inv]
      rw [hrew, intervalIntegral.integral_const_mul,
        integral_inv_of_pos hε ht]
  refine ⟨heval, ?_⟩
  have hev : (fun ε : ℝ ↦ ∫ s in ε..t, (8 * Real.pi * s)⁻¹) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ (8 * Real.pi)⁻¹ * Real.log (t / ε) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact heval ε hε.1 hε.2.le
  refine Tendsto.congr' hev.symm ?_
  have hdiv : Tendsto (fun ε : ℝ ↦ t / ε) (𝓝[>] 0) atTop := by
    simpa [div_eq_mul_inv] using
      tendsto_inv_nhdsGT_zero.const_mul_atTop ht
  exact (Real.tendsto_log_atTop.comp hdiv).const_mul_atTop (by positivity)

/-- **Exact `d ≥ 3` Walsh divergence (algebraic blow-up):**
For every `d ≥ 3` and `t > 0`, `∫ s in ε..t, (8π s)^{-d/2} → +∞` as `ε → 0⁺`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010
  "Section 2.3 (Algebraic divergence of d ≥ 3 white-noise heat kernel convolution)"
  (relation := adapted)]
theorem walsh_ge3_divergence {d : ℕ} (hd : 3 ≤ d) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε : ℝ ↦ ∫ s in ε..t, (8 * Real.pi * s) ^ (-(d : ℝ) / 2))
      (𝓝[>] 0) atTop := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hd_r : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  set α : ℝ := (d : ℝ) / 2 - 1
  have hα : 0 < α := by dsimp only [α]; linarith
  have heval : ∀ ε : ℝ, 0 < ε → ε ≤ t →
      ∫ s in ε..t, (8 * Real.pi * s) ^ (-(d : ℝ) / 2) =
        ((8 * Real.pi) ^ (-(d : ℝ) / 2) / α) * (ε ^ (-α) - t ^ (-α)) :=
    fun ε hε hεt ↦ by
      have hrew : Set.EqOn (fun s : ℝ ↦ (8 * Real.pi * s) ^ (-(d : ℝ) / 2))
          (fun s : ℝ ↦ (8 * Real.pi) ^ (-(d : ℝ) / 2) * s ^ (-(d : ℝ) / 2))
          (Set.uIcc ε t) := fun s hs ↦ by
        rw [Set.uIcc_of_le hεt] at hs
        exact Real.mul_rpow (by positivity) (hε.le.trans hs.1)
      have h0 : (0 : ℝ) ∉ Set.uIcc ε t := by
        rw [Set.uIcc_of_le hεt]; rintro ⟨h1, _⟩; linarith
      rw [intervalIntegral.integral_congr hrew, intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by linarith, h0⟩)]
      have hexp : -(d : ℝ) / 2 + 1 = -α := by ring
      rw [hexp]; field_simp [hα.ne']; ring
  have hev : (fun ε : ℝ ↦ ∫ s in ε..t, (8 * Real.pi * s) ^ (-(d : ℝ) / 2)) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ((8 * Real.pi) ^ (-(d : ℝ) / 2) / α) * (ε ^ (-α) - t ^ (-α)) := by
    filter_upwards [Ioo_mem_nhdsGT ht] with ε hε
    exact heval ε hε.1 hε.2.le
  refine Tendsto.congr' hev.symm ?_
  have hpow : Tendsto (fun ε : ℝ ↦ ε ^ (-α)) (𝓝[>] 0) atTop := by
    have hinv : Tendsto (fun ε : ℝ ↦ ε⁻¹ ^ α) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop hα).comp tendsto_inv_nhdsGT_zero
    refine hinv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    rw [Real.inv_rpow hε.le, ← Real.rpow_neg hε.le]
  have hsub : Tendsto (fun ε : ℝ ↦ ε ^ (-α) - t ^ (-α)) (𝓝[>] 0) atTop :=
    tendsto_atTop_add_const_right _ (-(t ^ (-α))) hpow
  have hc_pos : 0 < (8 * Real.pi) ^ (-(d : ℝ) / 2) / α :=
    div_pos (Real.rpow_pos_of_pos (by positivity) _) hα
  exact hsub.const_mul_atTop hc_pos

/-! ### 2. Spectral 1D Dirichlet stochastic heat equation on `(0, π)` -/

/-- Exact stationary Ornstein–Uhlenbeck mode variance for mode `k` (`λ_k = k²`). -/
def ouModeVar (k : ℕ) (t : ℝ) : ℝ :=
  (1 - Real.exp (-2 * (k : ℝ) ^ 2 * t)) / (2 * (k : ℝ) ^ 2)

/-- Exact Itô-isometry integral for mode `k ≥ 1`: `∫₀ᵗ exp(-2 k² s) ds = ouModeVar k t`. -/
theorem ouModeVar_exact_integral {k : ℕ} (hk : 0 < k) (t : ℝ) :
    ∫ s in (0 : ℝ)..t, Real.exp (-2 * (k : ℝ) ^ 2 * s) = ouModeVar k t := by
  have hk_ne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
  have hd : ∀ s ∈ Set.uIcc (0 : ℝ) t,
      HasDerivAt (fun x ↦ -(Real.exp (-2 * (k : ℝ) ^ 2 * x)) / (2 * (k : ℝ) ^ 2))
        (Real.exp (-2 * (k : ℝ) ^ 2 * s)) s := fun s _ ↦ by
    have h1 := ((((hasDerivAt_id s).const_mul (-2 * (k : ℝ) ^ 2)).exp).neg).div_const
      (2 * (k : ℝ) ^ 2)
    exact h1.congr_deriv (by dsimp only [id_eq]; field_simp [hk_ne])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun s : ℝ ↦
      Real.exp (-2 * (k : ℝ) ^ 2 * s)).intervalIntegrable 0 t)]
  unfold ouModeVar; simp only [mul_zero, Real.exp_zero]; ring

/-- **Exact `L²((0, π))` variance trace bound for the 1D stochastic heat equation:**
`∑' k : ℕ, ouModeVar (k + 1) t ≤ π² / 12` for all `t ≥ 0`!
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Section 5.4 (Exact Hilbert–Schmidt trace bound π² / 12 for 1D stochastic heat equation)"
  (relation := adapted)]
theorem she1d_l2_variance_le_pi_sq_div_12 {t : ℝ} (ht : 0 ≤ t) :
    ∑' k : ℕ, ouModeVar (k + 1) t ≤ Real.pi ^ 2 / 12 := by
  have hzeta : HasSum (fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) ^ 2)) (Real.pi ^ 2 / 6) :=
    hasSum_zeta_two
  have hshift : HasSum (fun k : ℕ ↦ (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2))
      (Real.pi ^ 2 / 12) := by
    have h1 := (hasSum_nat_add_iff' 1).mpr hzeta
    simp only [Finset.sum_range_one, Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, div_zero, sub_zero] at h1
    have h2 := h1.mul_left (1 / 2 : ℝ)
    convert h2 using 1
    · ext k; ring
    · ring
  have hbd : ∀ k : ℕ, ouModeVar (k + 1) t ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := fun k ↦ by
    unfold ouModeVar
    have hpos : 0 < 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    refine div_le_div_of_nonneg_right ?_ hpos.le
    linarith [Real.exp_pos (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * t)]
  have hnn : ∀ k : ℕ, 0 ≤ ouModeVar (k + 1) t := fun k ↦ by
    unfold ouModeVar
    have he : Real.exp (-2 * ((k + 1 : ℕ) : ℝ) ^ 2 * t) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)])
    exact div_nonneg (sub_nonneg.mpr he) (by positivity)
  have hs : Summable (fun k : ℕ ↦ ouModeVar (k + 1) t) :=
    hshift.summable.of_nonneg_of_le hnn hbd
  calc ∑' k : ℕ, ouModeVar (k + 1) t
      ≤ ∑' k : ℕ, (1 : ℝ) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := hs.tsum_le_tsum hbd hshift.summable
    _ = Real.pi ^ 2 / 12 := hshift.tsum_eq

/-- **Exact Sobolev `H^s` regularity threshold (`s < 1/2`)** for the 1D stochastic heat
equation: `∑' k, (k + 1)^{2s} / (2 (k + 1)²)` converges **iff** `s < 1/2`.
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Section 5.4 (Sharp H^s regularity threshold s < 1/2 for 1D stochastic heat equation)"
  (relation := adapted)]
theorem she1d_sobolev_threshold (s : ℝ) :
    Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 * s) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) ↔
      s < 1 / 2 := by
  have hrew : (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ) ^ (2 * s) / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) =
      fun k : ℕ ↦ (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 - 2 * s)) := by
    ext k
    have hk : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
    rw [show (1 / 2 : ℝ) * (1 / ((k + 1 : ℕ) : ℝ) ^ (2 - 2 * s)) =
      (((k + 1 : ℕ) : ℝ) ^ (2 - 2 * s))⁻¹ / 2 by ring,
      ← Real.rpow_neg hk.le, show -(2 - 2 * s) = 2 * s - 2 by ring,
      Real.rpow_sub hk, Real.rpow_two]; ring
  rw [hrew, summable_mul_left_iff (by norm_num : (1 / 2 : ℝ) ≠ 0),
    summable_nat_add_iff (f := fun n : ℕ ↦ 1 / (n : ℝ) ^ (2 - 2 * s)) 1,
    Real.summable_one_div_nat_rpow]
  constructor <;> intro h <;> linarith

/-! ### 3. Exact `O(h^{1/2})` time-increment regularity (Kolmogorov–Chentsov `γ < 1/4`) -/

/-- **Exact `O(h^{1/2})` time-increment `L²` variance bound** for the 1D stochastic heat
equation: for every `0 < h ≤ 1`,
`∑' k : ℕ, (1 - exp(-(k + 1)² h))² / (2 (k + 1)²) ≤ 2 * √h`
(giving Kolmogorov–Chentsov time Hölder regularity `γ < 1/4`!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 2.2.8 (O(h^{1/2}) time-increment variance for 1D stochastic heat equation)"
  (relation := adapted)]
theorem she1d_time_increment_l2_bound {h : ℝ} (hh0 : 0 < h) (hh1 : h ≤ 1) :
    ∑' k : ℕ, (1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h)) ^ 2 /
        (2 * ((k + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * Real.sqrt h := by
  let f : ℕ → ℝ := fun k ↦
    (1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h)) ^ 2 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)
  have hf_nn : ∀ k, 0 ≤ f k := fun k ↦ by positivity
  have h1_bd : ∀ k, f k ≤ 1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2) := fun k ↦ by
    dsimp only [f]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlo : 0 ≤ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]))
    have hhi : 1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h) ≤ 1 := by
      linarith [Real.exp_pos (-((k + 1 : ℕ) : ℝ) ^ 2 * h)]
    nlinarith
  have h2_bd : ∀ k, f k ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 / 2 := fun k ↦ by
    dsimp only [f]
    have hle : 1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h) ≤ ((k + 1 : ℕ) : ℝ) ^ 2 * h := by
      linarith [Real.add_one_le_exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h)]
    have hnn : 0 ≤ 1 - Real.exp (-((k + 1 : ℕ) : ℝ) ^ 2 * h) :=
      sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((k + 1 : ℕ) : ℝ)]))
    have hsq := pow_le_pow_left₀ hnn hle 2
    have hpos : 0 < 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    rw [div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 2)]
    have hk2 : 0 < ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    nlinarith
  have hs_maj : Summable (fun k : ℕ ↦ 1 / (2 * ((k + 1 : ℕ) : ℝ) ^ 2)) := by
    have h1 := ((hasSum_nat_add_iff' 1).mpr hasSum_zeta_two).summable.mul_left (1 / 2 : ℝ)
    exact h1.congr fun k ↦ by ring
  have hs_f : Summable f := hs_maj.of_nonneg_of_le hf_nn h1_bd
  let N : ℕ := Nat.floor (Real.sqrt h)⁻¹
  have hsh_pos : 0 < Real.sqrt h := Real.sqrt_pos.mpr hh0
  have hN_ge1 : 1 ≤ N := Nat.one_le_floor_iff _ |>.mpr
    (one_le_inv₀ hsh_pos |>.mpr (Real.sqrt_le_one.mpr hh1))
  have hN_le : (N : ℝ) ≤ (Real.sqrt h)⁻¹ := Nat.floor_le (by positivity)
  have hN_gt : (Real.sqrt h)⁻¹ < (N : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [← hs_f.sum_add_tsum_nat_add N]
  have hlow : ∑ k ∈ Finset.range N, f k ≤ (1 / 2 : ℝ) * Real.sqrt h := by
    calc ∑ k ∈ Finset.range N, f k
        ≤ ∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ) ^ 2 * h ^ 2 / 2 :=
          Finset.sum_le_sum fun k _ ↦ h2_bd k
      _ ≤ ∑ _k ∈ Finset.range N, (N : ℝ) ^ 2 * h ^ 2 / 2 :=
          Finset.sum_le_sum fun k hk ↦ by
            have hle : ((k + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hk)
            have hsq := pow_le_pow_left₀ (by positivity) hle 2
            nlinarith [sq_nonneg h]
      _ = (N : ℝ) ^ 3 * h ^ 2 / 2 := by
          simp [Finset.sum_const, Finset.card_range]; ring
      _ ≤ ((Real.sqrt h)⁻¹) ^ 3 * h ^ 2 / 2 := by
          have := pow_le_pow_left₀ (Nat.cast_nonneg N) hN_le 3
          nlinarith [sq_nonneg h]
      _ = (1 / 2 : ℝ) * Real.sqrt h := by
          have hsq : Real.sqrt h ^ 2 = h := Real.sq_sqrt hh0.le
          have h3 : h ^ 2 = Real.sqrt h ^ 4 := by
            rw [show Real.sqrt h ^ 4 = (Real.sqrt h ^ 2) ^ 2 by ring, hsq]
          rw [h3, inv_pow]; field_simp [hsh_pos.ne']
  have htail : ∑' k : ℕ, f (k + N) ≤ Real.sqrt h := by
    have htele : ∀ k : ℕ, 1 / ((k + N + 1 : ℕ) : ℝ) ^ 2 ≤
        1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ) := fun k ↦ by
      have hpos1 : (0 : ℝ) < ((k + N : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + N)
      have hpos2 : (0 : ℝ) < ((k + N + 1 : ℕ) : ℝ) := by positivity
      have hsub : ((k + N + 1 : ℕ) : ℝ) - ((k + N : ℕ) : ℝ) = 1 := by push_cast; ring
      rw [div_sub_div _ _ hpos1.ne' hpos2.ne', one_mul, mul_one, hsub]
      refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
      have : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by push_cast; linarith
      nlinarith
    have htel_sum : ∀ M : ℕ,
        ∑ k ∈ Finset.range M,
          (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
        1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := fun M ↦ by
      induction M with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]; push_cast; ring
    have hsum_maj : ∑' k : ℕ, f (k + N) ≤ 1 / (2 * (N : ℝ)) := by
      refine ((summable_nat_add_iff N).mpr hs_f).tsum_le_of_sum_range_le fun M ↦ ?_
      calc ∑ k ∈ Finset.range M, f (k + N)
          ≤ ∑ k ∈ Finset.range M, (1 / 2 : ℝ) * (1 / ((k + N + 1 : ℕ) : ℝ) ^ 2) :=
            Finset.sum_le_sum fun k _ ↦ by
              have h := h1_bd (k + N); convert h using 1; ring
        _ ≤ ∑ k ∈ Finset.range M,
              (1 / 2 : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
            Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (htele k) (by norm_num)
        _ = (1 / 2 : ℝ) * (1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ)) := by
            rw [← Finset.mul_sum, htel_sum M]
        _ ≤ (1 / 2 : ℝ) * (1 / (N : ℝ)) := by
            have : 0 ≤ 1 / ((M + N : ℕ) : ℝ) := by positivity
            linarith
        _ = 1 / (2 * (N : ℝ)) := by ring
    have h2N : (Real.sqrt h)⁻¹ ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
      linarith
    have hfin : 1 / (2 * (N : ℝ)) ≤ Real.sqrt h := by
      have hpos : 0 < 2 * (N : ℝ) := by
        have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN_ge1
        linarith
      rw [div_le_iff₀ hpos]
      have := mul_le_mul_of_nonneg_left h2N hsh_pos.le
      rwa [mul_inv_cancel₀ hsh_pos.ne'] at this
    exact hsum_maj.trans hfin
  linarith

/-! ### 4. Sharp counterexample: `d = 2` Dirichlet torus spectral divergence -/

/-- **Exact 2D Dirichlet stochastic heat equation divergence:**
`∑_{j, k ≥ 1} 1 / (2 (j² + k²))` is **not summable** (diverges logarithmically, matching the
2D Walsh heat-kernel divergence `walsh_2d_divergence`!).
Adapted from [pazy1983]; differs from the cited statement in formalization scope. -/
@[main_result, cite pazy1983
  "Section 5.4 (Divergence of 2D Dirichlet stochastic heat equation mode variance)"
  (relation := adapted)]
theorem she2d_dirichlet_spectral_not_summable :
    ¬ Summable fun p : ℕ × ℕ ↦
      (1 : ℝ) / (2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2)) := by
  intro hs
  let g : ℕ × ℕ → ℝ := fun p ↦
    (1 : ℝ) / (2 * (((p.1 + 1 : ℕ) : ℝ) ^ 2 + ((p.2 + 1 : ℕ) : ℝ) ^ 2))
  have hg_nn : ∀ p, 0 ≤ g p := fun _ ↦ by positivity
  have hbdd : ∀ M : ℕ, ∑ k ∈ Finset.range M, (1 : ℝ) / (4 * ((k + 1 : ℕ) : ℝ)) ≤ ∑' p, g p := by
    intro M
    let B : Finset (ℕ × ℕ) :=
      (Finset.range M).sigma (fun k ↦ Finset.range (k + 1)) |>.map
        ⟨fun x ↦ (x.2, x.1), fun a b h ↦ by
          obtain ⟨h1, h2⟩ := Prod.mk.inj h
          cases a; cases b; dsimp at h1 h2; subst h1; subst h2; rfl⟩
    calc ∑ k ∈ Finset.range M, (1 : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))
        = ∑ k ∈ Finset.range M, ∑ _j ∈ Finset.range (k + 1),
            (1 : ℝ) / (4 * ((k + 1 : ℕ) : ℝ) ^ 2) :=
          Finset.sum_congr rfl fun k _ ↦ by
            simp [Finset.sum_const, Finset.card_range]
            field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)]
      _ ≤ ∑ k ∈ Finset.range M, ∑ j ∈ Finset.range (k + 1), g (j, k) :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j hj ↦ by
            have hjk : ((j + 1 : ℕ) : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by
              exact_mod_cast (Finset.mem_range.mp hj)
            have hsq := pow_le_pow_left₀ (by positivity) hjk 2
            dsimp only [g]
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      _ = ∑ p ∈ B, g p := by
          rw [Finset.sum_map, Finset.sum_sigma]; rfl
      _ ≤ ∑' p, g p := hs.sum_le_tsum B fun p _ ↦ hg_nn p
  have hcomp : Summable (fun k : ℕ ↦ (1 : ℝ) / (4 * ((k + 1 : ℕ) : ℝ))) :=
    summable_of_sum_range_le (fun _ ↦ by positivity) hbdd
  have hharm : Summable (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) :=
    (summable_nat_add_iff 1).mp ((hcomp.mul_left 4).congr fun k ↦ by
      field_simp [Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)])
  exact Real.not_summable_one_div_natCast hharm

end OptimizationDynamics.Dynamics.StochasticHeatWhiteNoise
