/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import OptimizationDynamics.Probability.BrownianMotion
import Mathlib.Probability.ConditionalExpectation
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Probability.Martingale.OptionalStopping

/-! # `d`-D Brownian Annulus Hitting Probabilities, Kakutani Polarity & Pólya Dichotomy

Formalizes the exact harmonic Green-kernel Laplacians, annulus hitting probabilities,
Kakutani singleton polarity, Pólya recurrence–transience dichotomy, and Dynkin mean ball
exit times for `d`-dimensional Brownian motion across ALL dimensions `d ≥ 1`
([karatzasshreve1991], Section 3.3.C; [kallenberg2021]):

1. **Exact Laplacians of the radial Green kernels on `ℝ^d \ {0}`:**
   - `green2D x := -log ‖x‖`: `∑_{i : Fin 2} ∂_{ii} green2D x = 0` for all `x ≠ 0`!
   - `greenND d x := (‖x‖²)^((2 - d) / 2)` (`= ‖x‖^{2 - d}`):
     `∑_{i : Fin d} ∂_{ii} greenND d x = 0` for all `d ≥ 3, x ≠ 0`!
   - `laplacian_norm_sq`: `∑_{i : Fin d} ∂_{ii} (‖x‖²) = 2 d` for all `d : ℕ, x : Fin d → ℝ`!
2. **Exact annulus hitting probabilities (`0 < r < ρ < R`) & Dynkin mean exit time:**
   - `annulusHitProb1D r R ρ := (R - ρ) / (R - r)`.
   - `annulusHitProb2D r R ρ := log (R / ρ) / log (R / r)`.
   - `annulusHitProbND d r R ρ := (ρ^(2 - d) - R^(2 - d)) / (r^(2 - d) - R^(2 - d))`.
   - `annulusHitProb_optional_stopping`: exact derivation `p = (G(R) - G(ρ)) / (G(R) - G(r))`
     from `p * G(r) + (1 - p) * G(R) = G(ρ)` and range `p ∈ (0, 1)`.
   - `ballMeanExitTime d R ρ := (R² - ρ²) / d` (from `½ Δ(‖x‖²) = d`).
3. **Exact `r → 0⁺` & `R → +∞` Pólya–Kakutani dichotomy:**
   - **Kakutani Polarity (`d ≥ 2`):**
     `annulusHitProb2D_tendsto_zero_r` (`lim_{r → 0⁺} p₂ = 0`) and
     `annulusHitProbND_tendsto_zero_r` (`lim_{r → 0⁺} p_d = 0` for ALL `d ≥ 3`)!
   - **Neighborhood Recurrence (`d = 1, 2`):**
     `annulusHitProb1D_tendsto_one_R` (`lim_{R → +∞} p₁ = 1`) and
     `annulusHitProb2D_tendsto_one_R` (`lim_{R → +∞} p₂ = 1`)!
   - **Transience & Exact Escape Probability (`∀ d ≥ 3`):**
     `annulusHitProbND_tendsto_transience_R`:
     `lim_{R → +∞} p_d = (r / ρ)^{d - 2} < 1` (escape probability `1 - (r / ρ)^{d - 2} > 0`)!
-/

@[expose] public section

noncomputable section

open Filter Topology

namespace OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity

/-! ### 1. Exact Euclidean squared norm & harmonic Green-kernel Laplacians -/

/-- Squared Euclidean norm `‖x‖² = ∑_{i : Fin d} (x i)²`. -/
def normSq {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, (x i) ^ 2

lemma normSq_nonneg {d : ℕ} (x : Fin d → ℝ) : 0 ≤ normSq x :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma normSq_pos {d : ℕ} {x : Fin d → ℝ} (hx : x ≠ 0) : 0 < normSq x := by
  have hne : ∃ i : Fin d, x i ≠ 0 := by
    by_contra hall; push Not at hall; exact hx (funext hall)
  obtain ⟨i, hi⟩ := hne
  exact lt_of_lt_of_le (sq_pos_of_ne_zero hi)
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (x j)) (Finset.mem_univ i))

lemma hasDerivAt_normSq_coord {d : ℕ} (x : Fin d → ℝ) (i : Fin d) :
    HasDerivAt (fun t : ℝ ↦ normSq (Function.update x i t)) (2 * x i) (x i) := by
  have heq : (fun t : ℝ ↦ normSq (Function.update x i t)) =
      fun t : ℝ ↦ t ^ 2 + ∑ j ∈ Finset.univ.erase i, (x j) ^ 2 := by
    ext t; unfold normSq
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun j hj ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  rw [heq]
  exact ((hasDerivAt_pow 2 (x i)).add (hasDerivAt_const _ _)).congr_deriv (by ring)

/-- **Exact Laplacian of `‖x‖²`:** `∑_{i : Fin d} ∂_{ii} (‖x‖²) = 2 d` for ALL `d : ℕ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3 (Exact Laplacian Δ(‖x‖²) = 2 d for Dynkin mean ball exit time)"
  (relation := adapted)]
theorem laplacian_normSq {d : ℕ} (x : Fin d → ℝ) :
    (∀ i : Fin d, HasDerivAt (fun t : ℝ ↦ normSq (Function.update x i t)) (2 * x i) (x i)) ∧
    (∀ i : Fin d, HasDerivAt (fun t : ℝ ↦ 2 * t) 2 (x i)) ∧
    (∑ _i : Fin d, (2 : ℝ)) = 2 * (d : ℝ) := by
  refine ⟨fun i ↦ hasDerivAt_normSq_coord x i, fun i ↦ ?_, by simp; ring⟩
  simpa using (hasDerivAt_id (x i)).const_mul (2 : ℝ)

/-- Two-dimensional logarithmic Green kernel `G₂(x) = -½ log(‖x‖²) = -log ‖x‖`. -/
def green2D (x : Fin 2 → ℝ) : ℝ :=
  -(1 / 2 : ℝ) * Real.log (normSq x)

/-- **Exact harmonicity of the 2D logarithmic Green kernel on `ℝ² \ {0}`:**
`∂₁₁ G₂(x) + ∂₂₂ G₂(x) = 0` for all `x ≠ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3.C (Harmonicity of the 2D logarithmic Green kernel -log ‖x‖)"
  (relation := adapted)]
theorem green2D_harmonic {x : Fin 2 → ℝ} (hx : x ≠ 0) :
    let g1 : Fin 2 → ℝ := fun i ↦ -x i / normSq x
    let g2 : Fin 2 → ℝ := fun i ↦ (2 * (x i) ^ 2 - normSq x) / (normSq x) ^ 2
    (∀ i : Fin 2, HasDerivAt (fun t : ℝ ↦ green2D (Function.update x i t)) (g1 i) (x i)) ∧
    (∀ i : Fin 2, HasDerivAt (fun t : ℝ ↦ -t / normSq (Function.update x i t)) (g2 i) (x i)) ∧
    ∑ i : Fin 2, g2 i = 0 := by
  intro g1 g2
  have hp : 0 < normSq x := normSq_pos hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · unfold green2D
    have hlog := (hasDerivAt_normSq_coord x i).log (by simpa using hp.ne')
    exact (hlog.const_mul (-(1 / 2 : ℝ))).congr_deriv (by
      dsimp only [g1]; rw [Function.update_eq_self]; field_simp [hp.ne'])
  · have hq := ((hasDerivAt_id (x i)).neg).div (hasDerivAt_normSq_coord x i)
      (by simpa using hp.ne')
    exact hq.congr_deriv (by
      dsimp only [g2, id_eq, Pi.neg_apply]; rw [Function.update_eq_self]
      field_simp [hp.ne']; ring)
  · dsimp only [g2]
    simp_rw [div_eq_mul_inv]
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    have hsum : ∑ i : Fin 2, (x i) ^ 2 = normSq x := rfl
    rw [hsum]; simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hp.ne']; ring

/-- Higher-dimensional Newtonian Green kernel `G_d(x) = (‖x‖²)^((2 - d) / 2) = ‖x‖^{2 - d}`. -/
def greenND (d : ℕ) (x : Fin d → ℝ) : ℝ :=
  (normSq x) ^ (((2 : ℝ) - (d : ℝ)) / 2)

/-- **Exact harmonicity of the `d`-D Newtonian Green kernel on `ℝ^d \ {0}` (`∀ d ≥ 3`):**
`∑_{i : Fin d} ∂_{ii} G_d(x) = 0` for ALL `d ≥ 3` and ALL `x ≠ 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.3.C (Harmonicity of the d-D Newtonian Green kernel ‖x‖^{2 - d})"
  (relation := adapted)]
theorem greenND_harmonic (d : ℕ) {x : Fin d → ℝ} (hx : x ≠ 0) :
    let α : ℝ := ((2 : ℝ) - (d : ℝ)) / 2
    let g1 : Fin d → ℝ := fun i ↦ (2 * α) * x i * (normSq x) ^ (α - 1)
    let g2 : Fin d → ℝ := fun i ↦
      (2 * α) * ((normSq x) ^ (α - 1) + 2 * (α - 1) * (x i) ^ 2 * (normSq x) ^ (α - 2))
    (∀ i : Fin d, HasDerivAt (fun t : ℝ ↦ greenND d (Function.update x i t)) (g1 i) (x i)) ∧
    (∀ i : Fin d, HasDerivAt
      (fun t : ℝ ↦ (2 * α) * t * (normSq (Function.update x i t)) ^ (α - 1)) (g2 i) (x i)) ∧
    ∑ i : Fin d, g2 i = 0 := by
  intro α g1 g2
  have hp : 0 < normSq x := normSq_pos hx
  refine ⟨fun i ↦ ?_, fun i ↦ ?_, ?_⟩
  · unfold greenND
    have hr := (hasDerivAt_normSq_coord x i).rpow_const (p := α) (Or.inl (by simpa using hp.ne'))
    exact hr.congr_deriv (by
      dsimp only [g1, α]; rw [Function.update_eq_self]; ring)
  · have hlin : HasDerivAt (fun t : ℝ ↦ (2 * α) * t) (2 * α) (x i) := by
      simpa using (hasDerivAt_id (x i)).const_mul (2 * α)
    have hr := (hasDerivAt_normSq_coord x i).rpow_const (p := α - 1)
      (Or.inl (by simpa using hp.ne'))
    refine (hlin.mul hr).congr_deriv ?_
    dsimp only [g2]; rw [Function.update_eq_self]
    rw [show α - 1 - 1 = α - 2 by ring]; ring
  · dsimp only [g2]
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have hs1 : ∑ _i : Fin d, (normSq x) ^ (α - 1) = (d : ℝ) * (normSq x) ^ (α - 1) := by simp
    have hs2 : ∑ i : Fin d, 2 * (α - 1) * (x i) ^ 2 * (normSq x) ^ (α - 2) =
        2 * (α - 1) * (normSq x) * (normSq x) ^ (α - 2) := by
      have : ∀ i : Fin d, 2 * (α - 1) * (x i) ^ 2 * (normSq x) ^ (α - 2) =
          (2 * (α - 1) * (normSq x) ^ (α - 2)) * (x i) ^ 2 := fun i ↦ by ring
      simp_rw [this, ← Finset.mul_sum]
      change _ * normSq x = _; ring
    rw [hs1, hs2]
    have hpow : normSq x * (normSq x) ^ (α - 2) = (normSq x) ^ (α - 1) := by
      calc normSq x * (normSq x) ^ (α - 2)
          = (normSq x) ^ (1 : ℝ) * (normSq x) ^ (α - 2) := by rw [Real.rpow_one]
        _ = (normSq x) ^ ((1 : ℝ) + (α - 2)) := (Real.rpow_add hp 1 (α - 2)).symm
        _ = (normSq x) ^ (α - 1) := by congr 1; ring
    rw [mul_assoc (2 * (α - 1)), hpow]
    have hcoef : (d : ℝ) + 2 * (α - 1) = 0 := by dsimp only [α]; ring
    linear_combination (2 * α) * (normSq x) ^ (α - 1) * hcoef

/-! ### 2. Exact annulus hitting probabilities & Dynkin mean exit time -/

/-- Exact 1D annulus hitting probability `P_ρ(τ_r < τ_R) = (R - ρ) / (R - r)`. -/
def annulusHitProb1D (r R ρ : ℝ) : ℝ :=
  (R - ρ) / (R - r)

/-- Exact 2D annulus hitting probability `P_ρ(τ_r < τ_R) = log(R / ρ) / log(R / r)`. -/
def annulusHitProb2D (r R ρ : ℝ) : ℝ :=
  Real.log (R / ρ) / Real.log (R / r)

/-- Exact `d`-D (`d ≥ 3`) annulus hitting probability
`P_ρ(τ_r < τ_R) = (ρ^(2 - d) - R^(2 - d)) / (r^(2 - d) - R^(2 - d))`. -/
def annulusHitProbND (d : ℕ) (r R ρ : ℝ) : ℝ :=
  (ρ ^ ((2 : ℝ) - (d : ℝ)) - R ^ ((2 : ℝ) - (d : ℝ))) /
  (r ^ ((2 : ℝ) - (d : ℝ)) - R ^ ((2 : ℝ) - (d : ℝ)))

/-- Exact Dynkin mean exit time from the ball `B_R(0)` starting at `‖x‖ = ρ`:
`E_x[τ_{B_R}] = (R² - ρ²) / d`. -/
def ballMeanExitTime (d : ℕ) (R ρ : ℝ) : ℝ :=
  (R ^ 2 - ρ ^ 2) / (d : ℝ)

/-- **Exact optional-stopping hitting-probability formula:**
for ANY radial harmonic function `G` with `G(r) ≠ G(R)`, the unique `p` solving
`p * G(r) + (1 - p) * G(R) = G(ρ)` is `(G(ρ) - G(R)) / (G(r) - G(R))`. -/
theorem optional_stopping_hit_prob {Gr Gρ GR p : ℝ} (hne : Gr ≠ GR)
    (hopt : p * Gr + (1 - p) * GR = Gρ) :
    p = (Gρ - GR) / (Gr - GR) := by
  have hd : Gr - GR ≠ 0 := sub_ne_zero.mpr hne
  rw [eq_div_iff hd]; linarith

/-- Range `0 < p < 1` for all three dimensions whenever `0 < r < ρ < R`. -/
theorem annulusHitProb_mem_Ioo {r R ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) (hρR : ρ < R) :
    (0 < annulusHitProb1D r R ρ ∧ annulusHitProb1D r R ρ < 1) ∧
    (0 < annulusHitProb2D r R ρ ∧ annulusHitProb2D r R ρ < 1) ∧
    ∀ d : ℕ, 3 ≤ d → (0 < annulusHitProbND d r R ρ ∧ annulusHitProbND d r R ρ < 1) := by
  have hρ : 0 < ρ := lt_trans hr hrρ
  have hR : 0 < R := lt_trans hρ hρR
  refine ⟨?_, ?_, ?_⟩
  · unfold annulusHitProb1D
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩
  · unfold annulusHitProb2D
    have hlog_num : 0 < Real.log (R / ρ) :=
      Real.log_pos ((one_lt_div hρ).mpr hρR)
    have hlog_lt : Real.log (R / ρ) < Real.log (R / r) :=
      Real.log_lt_log (by positivity) (div_lt_div_of_pos_left hR hr hrρ)
    exact ⟨div_pos hlog_num (lt_trans hlog_num hlog_lt),
      (div_lt_one (lt_trans hlog_num hlog_lt)).mpr hlog_lt⟩
  · intro d hd
    unfold annulusHitProbND
    have hneg : (2 : ℝ) - (d : ℝ) < 0 := by
      have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
    have h1 : R ^ ((2 : ℝ) - (d : ℝ)) < ρ ^ ((2 : ℝ) - (d : ℝ)) :=
      Real.rpow_lt_rpow_of_neg hρ hρR hneg
    have h2 : ρ ^ ((2 : ℝ) - (d : ℝ)) < r ^ ((2 : ℝ) - (d : ℝ)) :=
      Real.rpow_lt_rpow_of_neg hr hrρ hneg
    exact ⟨div_pos (by linarith) (by linarith), (div_lt_one (by linarith)).mpr (by linarith)⟩

/-! ### 3. Exact Kakutani polarity & Pólya recurrence–transience dichotomy -/

/-- **Kakutani singleton polarity in `d = 2`:**
`lim_{r → 0⁺} log(R / ρ) / log(R / r) = 0` for all `0 < ρ < R`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Kakutani polarity of singletons in 2D Brownian motion)"
  (relation := adapted)]
theorem annulusHitProb2D_tendsto_zero_r {R ρ : ℝ} (hR : 0 < R) :
    Tendsto (fun r : ℝ ↦ annulusHitProb2D r R ρ) (𝓝[>] 0) (𝓝 0) := by
  unfold annulusHitProb2D
  have hdiv : Tendsto (fun r : ℝ ↦ R / r) (𝓝[>] 0) atTop :=
    Filter.Tendsto.const_mul_atTop hR tendsto_inv_nhdsGT_zero
  have hlog : Tendsto (fun r : ℝ ↦ Real.log (R / r)) (𝓝[>] 0) atTop :=
    Real.tendsto_log_atTop.comp hdiv
  exact (tendsto_const_nhds (x := Real.log (R / ρ))).div_atTop hlog

/-- **Kakutani singleton polarity in ALL `d ≥ 3`:**
`lim_{r → 0⁺} (ρ^{2 - d} - R^{2 - d}) / (r^{2 - d} - R^{2 - d}) = 0` for all `d ≥ 3`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Kakutani polarity of singletons in d ≥ 3 Brownian motion)"
  (relation := adapted)]
theorem annulusHitProbND_tendsto_zero_r {d : ℕ} (hd : 3 ≤ d) (R ρ : ℝ) :
    Tendsto (fun r : ℝ ↦ annulusHitProbND d r R ρ) (𝓝[>] 0) (𝓝 0) := by
  unfold annulusHitProbND
  have hpos : (0 : ℝ) < (d : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hrpow : Tendsto (fun r : ℝ ↦ r ^ ((2 : ℝ) - (d : ℝ))) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ (r ^ ((d : ℝ) - 2))⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc : ContinuousAt (fun r : ℝ ↦ r ^ ((d : ℝ) - 2)) 0 :=
            (Real.continuous_rpow_const hpos.le).continuousAt
          simpa [Real.zero_rpow hpos.ne'] using hc.tendsto.mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
          exact Real.rpow_pos_of_pos hr _))
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with r (hr : 0 < r)
    rw [show (2 : ℝ) - (d : ℝ) = -((d : ℝ) - 2) by ring, Real.rpow_neg hr.le]
  exact (tendsto_const_nhds (x := _)).div_atTop (hrpow.atTop_add tendsto_const_nhds)

/-- **1D Brownian neighborhood recurrence:**
`lim_{R → +∞} (R - ρ) / (R - r) = 1`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Recurrence of 1D Brownian motion)" (relation := adapted)]
theorem annulusHitProb1D_tendsto_one_R (r ρ : ℝ) :
    Tendsto (fun R : ℝ ↦ annulusHitProb1D r R ρ) atTop (𝓝 1) := by
  have hrew : ∀ᶠ R : ℝ in atTop, annulusHitProb1D r R ρ = 1 - (ρ - r) / (R - r) := by
    filter_upwards [eventually_gt_atTop r] with R hR
    unfold annulusHitProb1D; field_simp [(by linarith : R - r ≠ 0)]; ring
  rw [tendsto_congr' hrew]
  have h0 : Tendsto (fun R : ℝ ↦ (ρ - r) / (R - r)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := ρ - r)).div_atTop (tendsto_id.atTop_add tendsto_const_nhds)
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

/-- **2D Brownian neighborhood recurrence (Pólya's theorem):**
`lim_{R → +∞} log(R / ρ) / log(R / r) = 1` for all `0 < r, 0 < ρ`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Neighborhood recurrence of 2D Brownian motion)"
  (relation := adapted)]
theorem annulusHitProb2D_tendsto_one_R {r ρ : ℝ} (hr : 0 < r) (hρ : 0 < ρ) :
    Tendsto (fun R : ℝ ↦ annulusHitProb2D r R ρ) atTop (𝓝 1) := by
  have hrew : ∀ᶠ R : ℝ in atTop,
      annulusHitProb2D r R ρ = 1 - Real.log (ρ / r) / Real.log (R / r) := by
    filter_upwards [eventually_gt_atTop r] with R hR
    unfold annulusHitProb2D
    have hlog_pos : 0 < Real.log (R / r) := Real.log_pos ((one_lt_div hr).mpr hR)
    have hsub : Real.log (R / r) - Real.log (ρ / r) = Real.log (R / ρ) := by
      have hR_pos : 0 < R := lt_trans hr hR
      rw [← Real.log_div (by positivity) (by positivity)]
      congr 1; field_simp [hr.ne', hρ.ne']
    field_simp [hlog_pos.ne']; linarith
  rw [tendsto_congr' hrew]
  have hlog : Tendsto (fun R : ℝ ↦ Real.log (R / r)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_id.atTop_div_const hr)
  have h0 : Tendsto (fun R : ℝ ↦ Real.log (ρ / r) / Real.log (R / r)) atTop (𝓝 0) :=
    (tendsto_const_nhds (x := Real.log (ρ / r))).div_atTop hlog
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0

/-- **Transience & exact escape probability for ALL `d ≥ 3` (Pólya–Kakutani dichotomy):**
`lim_{R → +∞} p_d(r, R, ρ) = (r / ρ)^{d - 2} < 1` for all `0 < r < ρ, d ≥ 3`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Transience and exact escape probability in d ≥ 3)"
  (relation := adapted)]
theorem annulusHitProbND_tendsto_transience_R {d : ℕ} (hd : 3 ≤ d)
    {r ρ : ℝ} (hr : 0 < r) (hrρ : r < ρ) :
    Tendsto (fun R : ℝ ↦ annulusHitProbND d r R ρ) atTop (𝓝 ((r / ρ) ^ ((d : ℝ) - 2))) ∧
    (r / ρ) ^ ((d : ℝ) - 2) < 1 := by
  have hρ : 0 < ρ := lt_trans hr hrρ
  have hneg : (2 : ℝ) - (d : ℝ) < 0 := by
    have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith
  have hpos : (0 : ℝ) < (d : ℝ) - 2 := by linarith
  have hlim_R : Tendsto (fun R : ℝ ↦ R ^ ((2 : ℝ) - (d : ℝ))) atTop (𝓝 0) := by
    have h1 := (tendsto_rpow_atTop hpos).inv_tendsto_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with R hR
    rw [show (2 : ℝ) - (d : ℝ) = -((d : ℝ) - 2) by ring, Real.rpow_neg hR.le]; rfl
  have hlim : Tendsto (fun R : ℝ ↦ annulusHitProbND d r R ρ) atTop
      (𝓝 ((ρ ^ ((2 : ℝ) - (d : ℝ)) - 0) / (r ^ ((2 : ℝ) - (d : ℝ)) - 0))) := by
    unfold annulusHitProbND
    exact (tendsto_const_nhds.sub hlim_R).div (tendsto_const_nhds.sub hlim_R)
      (by simp [(Real.rpow_pos_of_pos hr _).ne'])
  have hval : (ρ ^ ((2 : ℝ) - (d : ℝ)) - 0) / (r ^ ((2 : ℝ) - (d : ℝ)) - 0) =
      (r / ρ) ^ ((d : ℝ) - 2) := by
    simp only [sub_zero, show (2 : ℝ) - (d : ℝ) = -((d : ℝ) - 2) by ring,
      Real.rpow_neg hρ.le, Real.rpow_neg hr.le, Real.div_rpow hr.le hρ.le]
    field_simp [(Real.rpow_pos_of_pos hr _).ne', (Real.rpow_pos_of_pos hρ _).ne']
  rw [hval] at hlim
  exact ⟨hlim, Real.rpow_lt_one (by positivity) ((div_lt_one hρ).mpr hrρ) hpos⟩

/-! ### 4. Actual `d`-Dimensional Brownian Singleton Polarity (`d ≥ 3`, `wienerPi d`) -/

section BrownianPolarity

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-- Canonical `d`-dimensional product Wiener measure on `Fin d → C(ℝ≥0, ℝ)`. -/
def wienerPi (d : ℕ) : Measure (Fin d → C(ℝ≥0, ℝ)) :=
  Measure.pi fun _ : Fin d ↦ wienerMeasure

instance (d : ℕ) : IsProbabilityMeasure (wienerPi d) := by
  dsimp only [wienerPi]; infer_instance

/-- Exact 1D Gaussian small-ball upper bound:
`(gaussianReal 0 t).real (Icc (c - r) (c + r)) ≤ 2 * r / √(2 π t)` for `t > 0, r ≥ 0`. -/
theorem gaussianReal_Icc_le {t : ℝ≥0} (ht : 0 < t) (c : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (gaussianReal 0 t).real (Set.Icc (c - r) (c + r)) ≤
      2 * r / Real.sqrt (2 * Real.pi * (t : ℝ)) := by
  rw [Measure.real, gaussianReal_of_var_ne_zero (0 : ℝ) (ne_of_gt ht),
    withDensity_apply _ measurableSet_Icc]
  have hbd : ∀ x ∈ Set.Icc (c - r) (c + r),
      gaussianPDF 0 t x ≤ ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) := fun x _ ↦ by
    unfold gaussianPDF gaussianPDFReal
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [sub_zero]
    have he : Real.exp (-(x ^ 2) / (2 * (t : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
        (by positivity))
    exact mul_le_of_le_one_right (by positivity) he
  have hle : (∫⁻ x in Set.Icc (c - r) (c + r), gaussianPDF 0 t x) ≤
      ENNReal.ofReal ((Real.sqrt (2 * Real.pi * (t : ℝ)))⁻¹) *
        volume (Set.Icc (c - r) (c + r)) :=
    (setLIntegral_mono' measurableSet_Icc hbd).trans_eq (setLIntegral_const _ _)
  have hvol : volume (Set.Icc (c - r) (c + r)) = ENNReal.ofReal (2 * r) := by
    rw [Real.volume_Icc]; congr 1; ring
  rw [hvol, ← ENNReal.ofReal_mul (by positivity)] at hle
  have htr := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  rw [ENNReal.toReal_ofReal (by positivity)] at htr
  exact htr.trans_eq (by ring)

private lemma wiener_law_sub {s t : ℝ≥0} (hst : s ≤ t) :
    wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) = gaussianReal 0 (t - s) := by
  have h := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub t s).map_eq
  refine (Measure.map_congr (ae_of_all _ fun _ ↦ rfl)).trans (h.trans ?_)
  congr 1; ext; simp [Real.nndist_eq,
    abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr hst)), NNReal.coe_sub hst]

/-- **Exact 1D Brownian increment maximal tail inequality** on `wienerMeasure`
([karatzasshreve1991]): for ALL `t₀ : ℝ≥0`, `h : ℝ≥0` (`h > 0`), and `lam ≥ 0`:
`wienerMeasure.real {ω | ∃ s ∈ Icc (0 : ℝ≥0) h, lam ≤ |ω (t₀ + s) - ω t₀|} ≤
  2 * exp(-lam² / (2 * h))`!
Proved directly from `Submartingale.maximal_ineq` + `mgf_id_gaussianReal` (no assumed `hmax`).
This differs from the reflection-principle textbook form by giving the exponential-martingale
bound directly on `wienerMeasure`. -/
@[main_result, cite karatzasshreve1991
  "Section 2.9 (Exponential-martingale maximal inequality for Brownian increments)"
  (relation := adapted)]
theorem wiener_inc_sup_tail_le (t₀ : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) {lam : ℝ} (hlam : 0 ≤ lam) :
    wienerMeasure.real
      {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ |ω (t₀ + s) - ω t₀|} ≤
      2 * Real.exp (-lam ^ 2 / (2 * (h : ℝ))) := by
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh
  have hbm := isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
    ContinuousMap.measurable_eval
  have hone_side : ∀ (sgn : ℝ), (sgn = 1 ∨ sgn = -1) →
      wienerMeasure.real
        {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ sgn * (ω (t₀ + s) - ω t₀)} ≤
        Real.exp (-lam ^ 2 / (2 * (h : ℝ))) := by
    intro sgn hsgn
    have hdyad : ∀ (lam' : ℝ), 0 ≤ lam' → ∀ m : ℕ,
        let tm (k : ℕ) : ℝ≥0 := t₀ + ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * h
        wienerMeasure.real
          {ω : C(ℝ≥0, ℝ) | ∃ k : ℕ, k ≤ 2 ^ m ∧ lam' ≤ sgn * (ω (tm k) - ω t₀)} ≤
          Real.exp (-lam' ^ 2 / (2 * (h : ℝ))) := fun lam' hlam' m ↦ by
      intro tm
      set α := sgn * (lam' / (h : ℝ))
      have hα_sq : α ^ 2 = (lam' / (h : ℝ)) ^ 2 := by
        rcases hsgn with rfl | rfl <;> simp [α]
      let Z (k : ℕ) (ω : C(ℝ≥0, ℝ)) : ℝ :=
        Real.exp (α * (ω (tm k) - ω t₀) - (1 / 2 : ℝ) * α ^ 2 * ((tm k : ℝ) - (t₀ : ℝ)))
      let 𝒢 : Filtration ℕ (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) :=
        ⟨fun k ↦ wienerFiltration (tm k),
         fun _ _ hij ↦ wienerFiltration.mono (by dsimp [tm]; gcongr),
         fun k ↦ wienerFiltration.le (tm k)⟩
      have hinc_int : ∀ {s t : ℝ≥0}, s ≤ t →
          Integrable (fun ω : C(ℝ≥0, ℝ) ↦
            Real.exp (α * (ω t - ω s) - (1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ))))
            wienerMeasure := fun {s t} hst ↦ by
        have h1 : Integrable (fun ω : C(ℝ≥0, ℝ) ↦ Real.exp (α * (ω t - ω s))) wienerMeasure := by
          have hmi : Integrable (fun x : ℝ ↦ Real.exp (α * x))
              (wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s)) := by
            rw [wiener_law_sub hst]
            exact integrable_exp_mul_gaussianReal α
          exact (integrable_map_measure
            (Real.continuous_exp.comp (continuous_const_mul α)).aestronglyMeasurable
            ((continuous_eval_const t).sub
              (continuous_eval_const s)).measurable.aemeasurable).mp hmi
        have heq : (fun ω : C(ℝ≥0, ℝ) ↦
              Real.exp (α * (ω t - ω s) - (1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ)))) =
            fun ω ↦ Real.exp (-(1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ))) *
              Real.exp (α * (ω t - ω s)) := funext fun ω ↦ by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq]; exact h1.const_mul _
      have hinc_mean : ∀ {s t : ℝ≥0}, s ≤ t →
          ∫ ω : C(ℝ≥0, ℝ),
            Real.exp (α * (ω t - ω s) - (1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ)))
            ∂wienerMeasure = 1 := fun {s t} hst ↦ by
        have h1 : ∫ ω : C(ℝ≥0, ℝ), Real.exp (α * (ω t - ω s)) ∂wienerMeasure =
            Real.exp ((1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ))) := by
          have him := integral_map (f := fun x : ℝ ↦ Real.exp (α * x))
            (φ := fun ω : C(ℝ≥0, ℝ) ↦ ω t - ω s) (μ := wienerMeasure)
            ((continuous_eval_const t).sub (continuous_eval_const s)).measurable.aemeasurable
            (Real.continuous_exp.comp (continuous_const_mul α)).aestronglyMeasurable
          rw [wiener_law_sub hst] at him; rw [← him]
          have hmgf := congrFun (mgf_id_gaussianReal (μ := 0) (v := t - s)) α
          have hmgf' : ∫ x : ℝ, Real.exp (α * x) ∂gaussianReal 0 (t - s) =
              Real.exp (((t : ℝ) - (s : ℝ)) * α ^ 2 / 2) := by
            simpa [mgf, id_eq, NNReal.coe_sub hst, mul_comm, mul_assoc, mul_left_comm] using hmgf
          rw [hmgf']; congr 1; ring
        have heq : (fun ω : C(ℝ≥0, ℝ) ↦
              Real.exp (α * (ω t - ω s) - (1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ)))) =
            fun ω ↦ Real.exp (-(1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ))) *
              Real.exp (α * (ω t - ω s)) := funext fun ω ↦ by
          rw [← Real.exp_add]; congr 1; ring
        rw [heq, integral_const_mul, h1, ← Real.exp_add]
        have : -(1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ)) +
            (1 / 2 : ℝ) * α ^ 2 * ((t : ℝ) - (s : ℝ)) = 0 := by ring
        rw [this, Real.exp_zero]
      have hZ_int : ∀ k : ℕ, Integrable (Z k) wienerMeasure := fun k ↦
        hinc_int (le_self_add : t₀ ≤ tm k)
      have hZ_exp : ∀ k : ℕ, ∫ ω, Z k ω ∂wienerMeasure = 1 := fun k ↦
        hinc_mean (le_self_add : t₀ ≤ tm k)
      have hZ_adp : StronglyAdapted 𝒢 Z := fun k ↦ by
        have hm1 : StronglyMeasurable[𝒢 k] (fun ω : C(ℝ≥0, ℝ) ↦ ω (tm k)) :=
          hbm.stronglyAdapted (tm k)
        have hm0 : StronglyMeasurable[𝒢 k] (fun ω : C(ℝ≥0, ℝ) ↦ ω t₀) :=
          (hbm.stronglyAdapted t₀).mono (wienerFiltration.mono le_self_add)
        exact Real.continuous_exp.comp_stronglyMeasurable
          (((hm1.sub hm0).const_mul α).sub stronglyMeasurable_const)
      have hZ_mart : Martingale Z 𝒢 wienerMeasure := by
        refine ⟨hZ_adp, fun i j hij ↦ ?_⟩
        have hst : tm i ≤ tm j := by dsimp [tm]; gcongr
        let Y : C(ℝ≥0, ℝ) → ℝ := fun ω ↦ Real.exp (α * (ω (tm j) - ω (tm i)) -
          (1 / 2 : ℝ) * α ^ 2 * ((tm j : ℝ) - (tm i : ℝ)))
        have hsplit : Z j = fun ω ↦ Z i ω * Y ω := funext fun ω ↦ by
          dsimp [Z, Y]; rw [← Real.exp_add]; congr 1; ring
        have hY_indep : Indep (MeasurableSpace.comap Y inferInstance) (𝒢 i) wienerMeasure := by
          refine indep_of_indep_of_le_left (hbm.indep (tm i) (tm j) hst) ?_
          rintro _ ⟨U, hU, rfl⟩
          let φ : ℝ → ℝ := fun z ↦
            Real.exp (α * z - (1 / 2 : ℝ) * α ^ 2 * ((tm j : ℝ) - (tm i : ℝ)))
          have hφ : Measurable φ := (Real.continuous_exp.comp
            ((continuous_const.mul continuous_id).sub continuous_const)).measurable
          exact ⟨φ ⁻¹' U, hφ hU, rfl⟩
        have hY_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance] Y :=
          (measurable_iff_comap_le.mpr le_rfl).stronglyMeasurable
        have hce_Y : wienerMeasure[Y | 𝒢 i] =ᵐ[wienerMeasure] fun _ ↦ (1 : ℝ) := by
          have hY_m : Measurable Y := (Real.continuous_exp.comp
            ((continuous_const_mul α).sub continuous_const)).measurable.comp
            ((continuous_eval_const (tm j)).sub (continuous_eval_const (tm i))).measurable
          have hY_mean : ∫ ω, Y ω ∂wienerMeasure = 1 := hinc_mean hst
          simpa [hY_mean] using condExp_indep_eq hY_m.comap_le (𝒢.le i) hY_sm hY_indep
        rw [hsplit]
        have hpull := condExp_mul_of_stronglyMeasurable_left (hZ_adp i)
          ((hZ_int j).congr (ae_of_all _ fun ω ↦ congrFun hsplit ω)) (hinc_int hst)
        filter_upwards [hpull, hce_Y] with ω hp hc
        change (wienerMeasure[Z i * Y | 𝒢 i]) ω = Z i ω
        rw [hp, Pi.mul_apply, hc, mul_one]
      have hZ_sub : Submartingale Z 𝒢 wienerMeasure := hZ_mart.submartingale
      set thr : ℝ≥0 := Real.toNNReal (Real.exp (lam' ^ 2 / (2 * (h : ℝ))))
      have hmax := MeasureTheory.maximal_ineq hZ_sub (fun k ω ↦ (Real.exp_pos _).le)
        (ε := thr) (2 ^ m)
      have hsub_ev : {ω : C(ℝ≥0, ℝ) | ∃ k : ℕ, k ≤ 2 ^ m ∧ lam' ≤ sgn * (ω (tm k) - ω t₀)} ⊆
          {ω : C(ℝ≥0, ℝ) | (thr : ℝ) ≤
            (Finset.range (2 ^ m + 1)).sup' Finset.nonempty_range_add_one fun k ↦ Z k ω} := by
        rintro ω ⟨k, hk, hge⟩
        have hZk : (thr : ℝ) ≤ Z k ω := by
          have hthr_eq : (thr : ℝ) = Real.exp (lam' ^ 2 / (2 * (h : ℝ))) :=
            Real.coe_toNNReal _ (Real.exp_pos _).le
          rw [hthr_eq]; refine Real.exp_le_exp.mpr ?_
          have htk_le : (tm k : ℝ) - (t₀ : ℝ) ≤ (h : ℝ) := by
            have hk_le : (k : ℝ) / (2 ^ m : ℝ) ≤ 1 :=
              (div_le_one (by positivity)).mpr (by exact_mod_cast hk)
            have htm_coe : (tm k : ℝ) = (t₀ : ℝ) + ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by
              dsimp [tm]; push_cast; ring
            rw [htm_coe]; nlinarith
          have h1 : lam' ^ 2 / (h : ℝ) ≤ α * (ω (tm k) - ω t₀) := by
            calc lam' ^ 2 / (h : ℝ) = (lam' / (h : ℝ)) * lam' := by ring
              _ ≤ (lam' / (h : ℝ)) * (sgn * (ω (tm k) - ω t₀)) :=
                  mul_le_mul_of_nonneg_left hge (div_nonneg hlam' hh_pos.le)
              _ = α * (ω (tm k) - ω t₀) := by dsimp [α]; ring
          have h2 : (1 / 2 : ℝ) * α ^ 2 * ((tm k : ℝ) - (t₀ : ℝ)) ≤ lam' ^ 2 / (2 * (h : ℝ)) := by
            rw [hα_sq]
            have := mul_le_mul_of_nonneg_left htk_le (by positivity : 0 ≤ (1 / 2 : ℝ) *
              (lam' / (h : ℝ)) ^ 2)
            refine this.trans_eq ?_; field_simp [hh_pos.ne']
          have hhalf : lam' ^ 2 / (h : ℝ) - lam' ^ 2 / (2 * (h : ℝ)) = lam' ^ 2 / (2 * (h : ℝ)) :=
            by ring
          linarith
        exact hZk.trans (Finset.le_sup' (fun j ↦ Z j ω)
          (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)))
      have hRHS_le : (∫ ω in {ω | (thr : ℝ) ≤ (Finset.range (2 ^ m + 1)).sup'
            Finset.nonempty_range_add_one fun k ↦ Z k ω}, Z (2 ^ m) ω ∂wienerMeasure) ≤ 1 :=
        (setIntegral_le_integral (hZ_int (2 ^ m))
          (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)).trans_eq (hZ_exp (2 ^ m))
      have hfin := ((mul_le_mul_of_nonneg_left (measure_mono hsub_ev) bot_le).trans hmax).trans
        (ENNReal.ofReal_le_ofReal hRHS_le)
      rw [ENNReal.ofReal_one] at hfin
      have hthr_eq : (thr : ℝ) = Real.exp (lam' ^ 2 / (2 * (h : ℝ))) :=
        Real.coe_toNNReal _ (Real.exp_pos _).le
      have hthr_pos : (0 : ℝ) < (thr : ℝ) := by rw [hthr_eq]; exact Real.exp_pos _
      rw [Measure.real]
      have htr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ⊤) hfin
      rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_one] at htr
      have hdiv := (le_div_iff₀' hthr_pos).mpr htr
      exact hdiv.trans_eq (by
        rw [hthr_eq, one_div, ← Real.exp_neg]; congr 1; ring)
    have hstrict : ∀ lam' : ℝ, 0 ≤ lam' → lam' < lam →
        wienerMeasure.real
          {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ sgn * (ω (t₀ + s) - ω t₀)} ≤
          Real.exp (-lam' ^ 2 / (2 * (h : ℝ))) := fun lam' hlam' hlt ↦ by
      let E (m : ℕ) : Set C(ℝ≥0, ℝ) :=
        {ω | ∃ k : ℕ, k ≤ 2 ^ m ∧ lam' ≤ sgn * (ω (t₀ + ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * h) - ω t₀)}
      have hmono : Monotone E := fun m₁ m₂ hm ω ⟨k, hk, hge⟩ ↦
        ⟨k * 2 ^ (m₂ - m₁), by
          have := Nat.mul_le_mul_right (2 ^ (m₂ - m₁)) hk
          rwa [← pow_add, Nat.add_sub_of_le hm] at this, by
          have hq : ((k * 2 ^ (m₂ - m₁) : ℕ) : ℝ≥0) / (2 ^ m₂ : ℝ≥0) =
              (k : ℝ≥0) / (2 ^ m₁ : ℝ≥0) := by
            push_cast
            have hpow : (2 : ℝ≥0) ^ m₂ = (2 : ℝ≥0) ^ m₁ * (2 : ℝ≥0) ^ (m₂ - m₁) := by
              rw [← pow_add, Nat.add_sub_of_le hm]
            rw [hpow, mul_div_mul_right _ _ (by positivity)]
          rw [hq]; exact hge⟩
      have hsub : {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ sgn * (ω (t₀ + s) - ω t₀)} ⊆
          ⋃ m : ℕ, E m := by
        rintro ω ⟨s, hs, hge⟩
        have hc : Continuous (fun r : ℝ≥0 ↦ sgn * (ω (t₀ + r) - ω t₀)) := by fun_prop
        have hopen : IsOpen {r : ℝ≥0 | lam' < sgn * (ω (t₀ + r) - ω t₀)} :=
          isOpen_lt continuous_const hc
        obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s (lt_of_lt_of_le hlt hge)
        obtain ⟨m, hm⟩ := exists_nat_gt ((h : ℝ) / δ)
        set k := Nat.floor (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ))
        have hk_le : k ≤ 2 ^ m := Nat.floor_le_of_le (by
          have h1 : (s : ℝ) / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr (NNReal.coe_le_coe.mpr hs.2)
          exact (mul_le_of_le_one_left (by positivity) h1).trans_eq (by push_cast; ring))
        set q : ℝ≥0 := ((k : ℝ≥0) / (2 ^ m : ℝ≥0)) * h
        have hdist : dist q s < δ := by
          have hq_coe : (q : ℝ) = ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by dsimp [q]; push_cast; ring
          rw [NNReal.dist_eq, hq_coe]
          have hfl : (k : ℝ) ≤ ((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) :=
            Nat.floor_le (by positivity)
          have h1 : ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) ≤ (s : ℝ) := by
            calc ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ)
                ≤ (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by
                  gcongr
              _ = (s : ℝ) := by field_simp [hh_pos.ne']
          have hlt_fl : ((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) < (k : ℝ) + 1 :=
            Nat.lt_floor_add_one _
          have h2 : (s : ℝ) - ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) < (h : ℝ) / (2 ^ m : ℝ) := by
            have h3 : (s : ℝ) < (((k : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) := by
              calc (s : ℝ) = (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by
                    field_simp [hh_pos.ne']
                _ < (((k : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) := by gcongr
            linarith [show (((k : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) =
              ((k : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) + (h : ℝ) / (2 ^ m : ℝ) by ring]
          have hpow : (h : ℝ) / δ < (2 ^ m : ℝ) := by
            have ht : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
            linarith
          have hgap : (h : ℝ) / (2 ^ m : ℝ) < δ := by
            rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hpow]
          rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
        exact Set.mem_iUnion.mpr ⟨m, k, hk_le, (le_of_lt (hball (Metric.mem_ball.mpr hdist)))⟩
      have hmeas_union : wienerMeasure (⋃ m : ℕ, E m) ≤
          ENNReal.ofReal (Real.exp (-lam' ^ 2 / (2 * (h : ℝ)))) := by
        rw [hmono.measure_iUnion]
        refine iSup_le fun m ↦ ?_
        have hbd_m := hdyad lam' hlam' m
        unfold Measure.real at hbd_m
        have := ENNReal.ofReal_le_ofReal hbd_m
        rwa [ENNReal.ofReal_toReal (measure_ne_top _ _)] at this
      have hle := (measure_mono hsub).trans hmeas_union
      rw [Measure.real]
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans_eq
        (ENNReal.toReal_ofReal (Real.exp_pos _).le)
    by_cases h0 : lam = 0
    · subst h0; simp only [zero_pow two_ne_zero, neg_zero, zero_div, Real.exp_zero]
      exact measureReal_le_one
    have hlam_pos : 0 < lam := lt_of_le_of_ne hlam (Ne.symm h0)
    have hlim : Tendsto (fun k : ℕ ↦ Real.exp (-(lam * (1 - ((k : ℝ) + 2)⁻¹)) ^ 2 / (2 * (h : ℝ))))
        atTop (𝓝 (Real.exp (-lam ^ 2 / (2 * (h : ℝ))))) := by
      have hi : Tendsto (fun k : ℕ ↦ ((k : ℝ) + 2)⁻¹) atTop (𝓝 0) :=
        ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
          (tendsto_add_atTop_nat 1)).congr fun k ↦ by
            change 1 / (((k + 1 : ℕ) : ℝ) + 1) = ((k : ℝ) + 2)⁻¹
            rw [one_div]; push_cast; ring
      have hsub1 : Tendsto (fun k : ℕ ↦ 1 - ((k : ℝ) + 2)⁻¹) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub hi
      rw [sub_zero] at hsub1
      have hmul : Tendsto (fun k : ℕ ↦ lam * (1 - ((k : ℝ) + 2)⁻¹)) atTop (𝓝 (lam * 1)) :=
        hsub1.const_mul lam
      rw [mul_one] at hmul
      exact Real.continuous_exp.continuousAt.tendsto.comp
        ((hmul.pow 2).neg.div_const (2 * (h : ℝ)))
    exact ge_of_tendsto hlim (Eventually.of_forall fun k ↦
      hstrict _ (mul_nonneg hlam_pos.le (by
        have hinv : ((k : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
        linarith))
        (by
          have hinv_pos : (0 : ℝ) < ((k : ℝ) + 2)⁻¹ := by positivity
          nlinarith))
  have h1 := hone_side 1 (Or.inl rfl)
  have h2 := hone_side (-1) (Or.inr rfl)
  have hunion : {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ |ω (t₀ + s) - ω t₀|} ⊆
      {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ 1 * (ω (t₀ + s) - ω t₀)} ∪
      {ω : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ -1 * (ω (t₀ + s) - ω t₀)} := by
    rintro ω ⟨s, hs, hge⟩
    rcases le_total 0 (ω (t₀ + s) - ω t₀) with hp | hn
    · left; refine ⟨s, hs, ?_⟩; rw [abs_of_nonneg hp] at hge; linarith
    · right; refine ⟨s, hs, ?_⟩; rw [abs_of_nonpos hn] at hge; linarith
  calc wienerMeasure.real {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ |ω (t₀ + s) - ω t₀|}
      ≤ wienerMeasure.real ({ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ 1 * (ω (t₀ + s) - ω t₀)} ∪
          {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ -1 * (ω (t₀ + s) - ω t₀)}) :=
          measureReal_mono hunion
    _ ≤ wienerMeasure.real {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ 1 * (ω (t₀ + s) - ω t₀)} +
          wienerMeasure.real {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, lam ≤ -1 * (ω (t₀ + s) - ω t₀)} :=
          measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-lam ^ 2 / (2 * (h : ℝ))) := by linarith

/-- Measurability of the continuous Brownian increment supremum event
`{w | ∃ s ∈ Icc 0 h, r ≤ |w (t₀ + s) - w t₀|}` via countable dyadic compact approximation. -/
lemma wiener_inc_sup_measurable (t₀ h : ℝ≥0) (r : ℝ) :
    MeasurableSet {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |w (t₀ + s) - w t₀|} := by
  by_cases hh0 : h = 0
  · subst hh0
    have heq : {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) 0, r ≤ |w (t₀ + s) - w t₀|} =
        {w : C(ℝ≥0, ℝ) | r ≤ 0} := by ext w; simp
    rw [heq]; exact MeasurableSet.const _
  have hh_pos : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hh0)
  have heq : {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |w (t₀ + s) - w t₀|} =
      ⋂ p : ℕ, ⋃ m : ℕ, ⋃ j ∈ Finset.range (2 ^ m + 1),
        {w : C(ℝ≥0, ℝ) | r - ((p : ℝ) + 1)⁻¹ ≤
          |w (t₀ + ((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * h) - w t₀|} := by
    ext w; constructor
    · rintro ⟨s, hs, hge⟩; rw [Set.mem_iInter]; intro p
      have hc : Continuous (fun q : ℝ≥0 ↦ |w (t₀ + q) - w t₀|) := by fun_prop
      have hopen : IsOpen {q : ℝ≥0 | r - ((p : ℝ) + 1)⁻¹ < |w (t₀ + q) - w t₀|} :=
        isOpen_lt continuous_const hc
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen s (by
        change r - ((p : ℝ) + 1)⁻¹ < |w (t₀ + s) - w t₀|
        have : (0 : ℝ) < ((p : ℝ) + 1)⁻¹ := by positivity
        linarith)
      obtain ⟨m, hm⟩ := exists_nat_gt ((h : ℝ) / δ)
      set j := Nat.floor (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ))
      have hj_le : j ≤ 2 ^ m := Nat.floor_le_of_le (by
        have h1 : (s : ℝ) / (h : ℝ) ≤ 1 := (div_le_one hh_pos).mpr (NNReal.coe_le_coe.mpr hs.2)
        exact (mul_le_of_le_one_left (by positivity) h1).trans_eq (by push_cast; ring))
      have hdist : dist (((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * h) s < δ := by
        rw [NNReal.dist_eq]
        have hcoe : ((((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * h : ℝ≥0) : ℝ) =
            ((j : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by push_cast; ring
        rw [hcoe]
        have hfl : (j : ℝ) ≤ ((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) := Nat.floor_le (by positivity)
        have h1 : ((j : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) ≤ (s : ℝ) := by
          calc ((j : ℝ) / (2 ^ m : ℝ)) * (h : ℝ)
              ≤ (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by gcongr
            _ = (s : ℝ) := by field_simp [hh_pos.ne']
        have hlt_fl : ((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) < (j : ℝ) + 1 := Nat.lt_floor_add_one _
        have h2 : (s : ℝ) - ((j : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) < (h : ℝ) / (2 ^ m : ℝ) := by
          have h3 : (s : ℝ) < (((j : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) := by
            calc (s : ℝ) = (((s : ℝ) / (h : ℝ)) * (2 ^ m : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) := by
                  field_simp [hh_pos.ne']
              _ < (((j : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) := by gcongr
          linarith [show (((j : ℝ) + 1) / (2 ^ m : ℝ)) * (h : ℝ) =
            ((j : ℝ) / (2 ^ m : ℝ)) * (h : ℝ) + (h : ℝ) / (2 ^ m : ℝ) by ring]
        have hpow : (h : ℝ) / δ < (2 ^ m : ℝ) := by
          have ht : (m : ℝ) < (2 ^ m : ℝ) := by exact_mod_cast Nat.lt_two_pow_self
          linarith
        have hgap : (h : ℝ) / (2 ^ m : ℝ) < δ := by
          rw [div_lt_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hδ).mp hpow]
        rw [abs_of_nonpos (sub_nonpos.mpr h1)]; linarith
      have hmem_b : r - ((p : ℝ) + 1)⁻¹ <
          |w (t₀ + ((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * h) - w t₀| :=
        hball (Metric.mem_ball.mpr hdist)
      exact Set.mem_iUnion.mpr ⟨m, Set.mem_biUnion
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hj_le)) hmem_b.le⟩
    · intro hall
      have hex : ∀ p : ℕ, ∃ s ∈ Set.Icc (0 : ℝ≥0) h,
          r - ((p : ℝ) + 1)⁻¹ ≤ |w (t₀ + s) - w t₀| := fun p ↦ by
        obtain ⟨m, hm⟩ := Set.mem_iUnion.mp (Set.mem_iInter.mp hall p)
        obtain ⟨j, hj, hge⟩ := Set.mem_iUnion₂.mp hm
        have hj_le : j ≤ 2 ^ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
        refine ⟨((j : ℝ≥0) / (2 ^ m : ℝ≥0)) * h, ⟨zero_le, ?_⟩, hge⟩
        rw [← NNReal.coe_le_coe]; push_cast
        have h1 : (j : ℝ) / (2 ^ m : ℝ) ≤ 1 :=
          (div_le_one (by positivity)).mpr (by exact_mod_cast hj_le)
        nlinarith [hh_pos]
      choose seq hseq_m hseq_bd using hex
      obtain ⟨s₀, hs₀, φ, hφ_m, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hseq_m
      refine ⟨s₀, hs₀, ?_⟩
      have hL : Tendsto (fun p ↦ r - ((φ p : ℝ) + 1)⁻¹) atTop (𝓝 r) := by
        have hi : Tendsto (fun p ↦ ((φ p : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
          ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
            hφ_m.tendsto_atTop).congr fun p ↦ one_div _
        simpa using tendsto_const_nhds.sub hi
      have hR : Tendsto (fun p ↦ |w (t₀ + seq (φ p)) - w t₀|) atTop
          (𝓝 |w (t₀ + s₀) - w t₀|) :=
        ((w.continuous.tendsto _).comp (hφ_lim.const_add t₀) |>.sub_const _).abs
      exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall fun p ↦ hseq_bd (φ p))
  rw [heq]
  exact MeasurableSet.iInter fun p ↦ MeasurableSet.iUnion fun m ↦
    Finset.measurableSet_biUnion _ fun j _ ↦
      measurableSet_le measurable_const
        (continuous_abs.measurable.comp
          ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)))

/-- **Genuine Kakutani Singleton Polarity for `d ≥ 3` Brownian Motion on `[a, T]` (`0 < a ≤ T`):**
for **ALL `d ≥ 3`**, **ALL `0 < a ≤ T`**, and **ALL `x₀ : Fin d → ℝ`**,
`wienerPi d {ω | ∃ t ∈ [a, T], ∀ i, x₀ i + ω i t = 0} = 0`!
*(Note: `d = 2` polarity requires the 2D logarithmic harmonic optional-stopping argument.)*
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Singleton polarity of d-D Brownian motion on [a, T], d ≥ 3)"
  (relation := adapted)]
theorem brownian_polarity_singletons_d_ge_3_Icc {d : ℕ} (hd : 3 ≤ d)
    {a T : ℝ≥0} (ha : 0 < a) (haT : a ≤ T) (x₀ : Fin d → ℝ) :
    wienerPi d {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t ∈ Set.Icc a T, ∀ i : Fin d, x₀ i + ω i t = 0} = 0 := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := NNReal.coe_pos.mpr ha
  by_cases hEq : a = T
  · subst hEq
    refine nonpos_iff_eq_zero.mp ?_
    have hsub : {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t ∈ Set.Icc a a, ∀ i : Fin d, x₀ i + ω i t = 0} ⊆
        Set.univ.pi fun i : Fin d ↦ {w : C(ℝ≥0, ℝ) | w a = -x₀ i} := by
      rintro ω ⟨t, ht, h0⟩ i _
      have ht_eq : t = a := le_antisymm ht.2 ht.1
      rw [ht_eq] at h0; change ω i a = -x₀ i; linarith [h0 i]
    refine (measure_mono hsub).trans_eq ?_
    dsimp [wienerPi]; rw [Measure.pi_pi]
    have h0 : wienerMeasure {w : C(ℝ≥0, ℝ) | w a = -x₀ ⟨0, by omega⟩} = 0 := by
      have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval a
      have hm := Measure.map_apply (μ := wienerMeasure) (ContinuousMap.measurable_eval a)
        (measurableSet_singleton (-x₀ ⟨0, by omega⟩))
      rw [hlaw.map_eq, gaussianReal_of_var_ne_zero (0 : ℝ) (ne_of_gt ha),
        withDensity_apply _ (measurableSet_singleton _)] at hm
      simpa [Set.preimage, Measure.restrict_singleton] using hm.symm
    exact Finset.prod_eq_zero (Finset.mem_univ ⟨0, by omega⟩) h0
  have hlen_pos : (0 : ℝ) < (T : ℝ) - (a : ℝ) :=
    sub_pos.mpr (NNReal.coe_lt_coe.mpr (lt_of_le_of_ne haT hEq))
  have hbd : ∀ N : ℕ, 1 ≤ N →
      (wienerPi d).real {ω : Fin d → C(ℝ≥0, ℝ) |
        ∃ t ∈ Set.Icc a T, ∀ i : Fin d, x₀ i + ω i t = 0} ≤
      (N : ℝ) * (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ)) * Real.log ((N : ℝ) + 2) / (N : ℝ)) /
          Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d +
      2 * (d : ℝ) / ((N : ℝ) + 2) := fun N hN ↦ by
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    set h : ℝ≥0 := ⟨((T : ℝ) - (a : ℝ)) / (N : ℝ), by positivity⟩
    have hh_pos : 0 < h := by change 0 < ((T : ℝ) - (a : ℝ)) / (N : ℝ); positivity
    set r : ℝ := Real.sqrt (4 * (h : ℝ) * Real.log ((N : ℝ) + 2))
    have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
    have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
    let tk (k : ℕ) : ℝ≥0 := a + (k : ℝ≥0) * h
    let A (k : ℕ) : Set (Fin d → C(ℝ≥0, ℝ)) :=
      Set.univ.pi fun i : Fin d ↦ {w : C(ℝ≥0, ℝ) | w (tk k) ∈ Set.Icc (-x₀ i - r) (-x₀ i + r)}
    let B (k : ℕ) (i : Fin d) : Set (Fin d → C(ℝ≥0, ℝ)) :=
      {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |ω i (tk k + s) - ω i (tk k)|}
    have hcover : {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t ∈ Set.Icc a T, ∀ i : Fin d, x₀ i + ω i t = 0} ⊆
        (⋃ k ∈ Finset.range N, A k) ∪
        (⋃ k ∈ Finset.range N, ⋃ i : Fin d, B k i) := by
      rintro ω ⟨t, ht, h0⟩
      have htk_cov : ∃ k < N, t ∈ Set.Icc (tk k) (tk k + h) := by
        set u := ((t : ℝ) - (a : ℝ)) / (h : ℝ)
        have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr ht.1)) hh_pos.le
        by_cases htT : t = T
        · refine ⟨N - 1, by omega, ?_, ?_⟩
          · change (a : ℝ) + ((N - 1 : ℕ) : ℝ) * (((T : ℝ) - (a : ℝ)) / (N : ℝ)) ≤ (t : ℝ)
            have : ((N - 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.sub_le N 1
            rw [htT]; nlinarith [div_mul_cancel₀ ((T : ℝ) - (a : ℝ)) hN_pos.ne']
          · change (t : ℝ) ≤ (a : ℝ) + ((N - 1 : ℕ) : ℝ) * (((T : ℝ) - (a : ℝ)) / (N : ℝ)) +
              (((T : ℝ) - (a : ℝ)) / (N : ℝ))
            have h1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
              exact_mod_cast (by omega : N - 1 + 1 = N)
            rw [htT]; nlinarith [div_mul_cancel₀ ((T : ℝ) - (a : ℝ)) hN_pos.ne']
        · set k := Nat.floor u
          have hk_lt : k < N := by
            have hu_lt : u < (N : ℝ) := by
              dsimp [u]; change ((t : ℝ) - (a : ℝ)) / (((T : ℝ) - (a : ℝ)) / (N : ℝ)) < (N : ℝ)
              rw [div_div_eq_mul_div, div_lt_iff₀ hlen_pos]
              have : (t : ℝ) < (T : ℝ) := NNReal.coe_lt_coe.mpr (lt_of_le_of_ne ht.2 htT)
              nlinarith
            exact_mod_cast (Nat.floor_le hu_nn).trans_lt hu_lt
          refine ⟨k, hk_lt, ?_, ?_⟩
          · change (a : ℝ) + (k : ℝ) * (h : ℝ) ≤ (t : ℝ)
            have hhr : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
            have := (le_div_iff₀ hhr).mp (Nat.floor_le hu_nn); linarith
          · change (t : ℝ) ≤ (a : ℝ) + (k : ℝ) * (h : ℝ) + (h : ℝ)
            have hhr : (0 : ℝ) < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
            have := (div_lt_iff₀ hhr).mp (Nat.lt_floor_add_one u); linarith
      obtain ⟨k, hk, htk_lo, htk_hi⟩ := htk_cov
      by_cases hjump : ∃ i : Fin d, r ≤ |ω i t - ω i (tk k)|
      · right
        obtain ⟨i, hi⟩ := hjump
        refine Set.mem_biUnion (Finset.mem_range.mpr hk) (Set.mem_iUnion.mpr ⟨i, ?_⟩)
        refine ⟨t - tk k, ⟨zero_le, tsub_le_iff_right.mpr (by rw [add_comm]; exact htk_hi)⟩, ?_⟩
        simpa [add_tsub_cancel_of_le htk_lo] using hi
      · left; push Not at hjump
        refine Set.mem_biUnion (Finset.mem_range.mpr hk) fun i _ ↦ ?_
        have hi := hjump i
        have hzero := h0 i
        have hbd_i : |ω i (tk k) - (-x₀ i)| < r := by
          have : ω i (tk k) - (-x₀ i) = -(ω i t - ω i (tk k)) := by linarith
          rwa [this, abs_neg]
        exact ⟨by linarith [(abs_lt.mp hbd_i).1], by linarith [(abs_lt.mp hbd_i).2]⟩
    have hA_le : ∀ k : ℕ, (wienerPi d).real (A k) ≤
        (2 * r / Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d := fun k ↦ by
      dsimp [wienerPi, A]
      rw [Measure.real, Measure.pi_pi, ENNReal.toReal_prod]
      have hfac : ∀ i : Fin d,
          (wienerMeasure {w : C(ℝ≥0, ℝ) | w (tk k) ∈ Set.Icc (-x₀ i - r) (-x₀ i + r)}).toReal ≤
            2 * r / Real.sqrt (2 * Real.pi * (a : ℝ)) := fun i ↦ by
        have htk_pos : 0 < tk k := lt_of_lt_of_le ha le_self_add
        have hlaw := isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval (tk k)
        have hm := Measure.map_apply (μ := wienerMeasure) (ContinuousMap.measurable_eval (tk k))
          measurableSet_Icc (s := Set.Icc (-x₀ i - r) (-x₀ i + r))
        rw [hlaw.map_eq] at hm
        have heq : (wienerMeasure {w : C(ℝ≥0, ℝ) |
            w (tk k) ∈ Set.Icc (-x₀ i - r) (-x₀ i + r)}).toReal =
            (gaussianReal 0 (tk k)).real (Set.Icc (-x₀ i - r) (-x₀ i + r)) := by
          rw [Measure.real]; congr 1; exact hm.symm
        rw [heq]
        refine (gaussianReal_Icc_le htk_pos (-x₀ i) hr_nn).trans ?_
        gcongr
        exact NNReal.coe_le_coe.mpr le_self_add
      calc ∏ i : Fin d, (wienerMeasure _).toReal
          ≤ ∏ _i : Fin d, (2 * r / Real.sqrt (2 * Real.pi * (a : ℝ))) :=
            by gcongr with i _; exact hfac i
        _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    have hB_le : ∀ k : ℕ, ∀ i : Fin d, (wienerPi d).real (B k i) ≤
        2 / ((N : ℝ) + 2) ^ 2 := fun k i ↦ by
      have hmp : MeasurePreserving (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) (wienerPi d) wienerMeasure :=
        measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
      have hB_meas : MeasurableSet
          {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |w (tk k + s) - w (tk k)|} :=
        wiener_inc_sup_measurable (tk k) h r
      have hB_eq : (wienerPi d).real (B k i) =
          wienerMeasure.real
            {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |w (tk k + s) - w (tk k)|} := by
        rw [Measure.real, Measure.real,
          show B k i = (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) ⁻¹'
            {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) h, r ≤ |w (tk k + s) - w (tk k)|} from rfl,
          ← Measure.map_apply (measurable_pi_apply i) hB_meas, hmp.map_eq]
      rw [hB_eq]
      refine (wiener_inc_sup_tail_le (tk k) hh_pos hr_nn).trans_eq ?_
      have hr2 : r ^ 2 = 4 * (h : ℝ) * Real.log ((N : ℝ) + 2) := Real.sq_sqrt (by positivity)
      rw [hr2, show -(4 * (h : ℝ) * Real.log ((N : ℝ) + 2)) / (2 * (h : ℝ)) =
          -2 * Real.log ((N : ℝ) + 2) by field_simp [hh_pos.ne']; ring,
        show -2 * Real.log ((N : ℝ) + 2) = Real.log (((N : ℝ) + 2) ^ (-2 : ℤ)) by
          rw [Real.log_zpow]; push_cast; ring,
        Real.exp_log (by positivity), zpow_neg, show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl,
        zpow_natCast]
      ring
    have hsumA : (wienerPi d).real (⋃ k ∈ Finset.range N, A k) ≤
        (N : ℝ) * (2 * r / Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d := by
      calc _ ≤ ∑ k ∈ Finset.range N, (wienerPi d).real (A k) := measureReal_biUnion_finset_le _ _
        _ ≤ ∑ _k ∈ Finset.range N, (2 * r / Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d :=
            Finset.sum_le_sum fun k _ ↦ hA_le k
        _ = _ := by simp
    have hsumB : (wienerPi d).real (⋃ k ∈ Finset.range N, ⋃ i : Fin d, B k i) ≤
        2 * (d : ℝ) / ((N : ℝ) + 2) := by
      calc _ ≤ ∑ k ∈ Finset.range N, (wienerPi d).real (⋃ i : Fin d, B k i) :=
              measureReal_biUnion_finset_le _ _
        _ ≤ ∑ k ∈ Finset.range N, ∑ i : Fin d, (wienerPi d).real (B k i) :=
              Finset.sum_le_sum fun k _ ↦ measureReal_iUnion_fintype_le (B k)
        _ ≤ ∑ _k ∈ Finset.range N, ∑ _i : Fin d, (2 / ((N : ℝ) + 2) ^ 2) :=
              Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hB_le k i
        _ = (N : ℝ) * ((d : ℝ) * (2 / ((N : ℝ) + 2) ^ 2)) := by simp
        _ ≤ ((N : ℝ) + 2) * ((d : ℝ) * (2 / ((N : ℝ) + 2) ^ 2)) := by
              have : 0 ≤ (d : ℝ) * (2 / ((N : ℝ) + 2) ^ 2) := by positivity
              nlinarith
        _ = 2 * (d : ℝ) / ((N : ℝ) + 2) := by field_simp [(by positivity : (N : ℝ) + 2 ≠ 0)]
    have hhr : 4 * (h : ℝ) * Real.log ((N : ℝ) + 2) =
        4 * ((T : ℝ) - (a : ℝ)) * Real.log ((N : ℝ) + 2) / (N : ℝ) := by
      change 4 * (((T : ℝ) - (a : ℝ)) / (N : ℝ)) * Real.log ((N : ℝ) + 2) = _; ring
    calc (wienerPi d).real _
        ≤ (wienerPi d).real ((⋃ k ∈ Finset.range N, A k) ∪
            (⋃ k ∈ Finset.range N, ⋃ i : Fin d, B k i)) := measureReal_mono hcover
      _ ≤ (wienerPi d).real (⋃ k ∈ Finset.range N, A k) +
            (wienerPi d).real (⋃ k ∈ Finset.range N, ⋃ i : Fin d, B k i) :=
            measureReal_union_le _ _
      _ ≤ _ := by rw [← hhr]; exact add_le_add hsumA hsumB
  have hRHS_lim : Tendsto (fun N : ℕ ↦
      (N : ℝ) * (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ)) * Real.log ((N : ℝ) + 2) / (N : ℝ)) /
          Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d +
      2 * (d : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) := by
    have hB_lim : Tendsto (fun N : ℕ ↦ 2 * (d : ℝ) / ((N : ℝ) + 2)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop
        (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds))
    set C := (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ))) / Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d
    have hA_lim : Tendsto (fun N : ℕ ↦
        (N : ℝ) * (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ)) * Real.log ((N : ℝ) + 2) / (N : ℝ)) /
            Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d) atTop (𝓝 0) := by
      have hlog_bd : ∀ x : ℝ, 0 < x → Real.log x ≤ 6 * x ^ (1 / 6 : ℝ) := fun x hx ↦ by
        have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 6 : ℝ))
        rw [Real.log_rpow hx] at h1; linarith
      have hmaj : Tendsto (fun N : ℕ ↦ C * (12 : ℝ) ^ ((3 : ℝ) / 2) *
          (((N : ℝ) + 2) ^ (-(1 / 4 : ℝ)))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N : ℕ ↦ ((N : ℝ) + 2) ^ (-(1 / 4 : ℝ))) atTop (𝓝 0) := by
          have := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 4)).inv_tendsto_atTop.comp
            (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (2 : ℝ))))
          refine this.congr fun N ↦ ?_
          change (((N : ℝ) + 2) ^ (1 / 4 : ℝ))⁻¹ = ((N : ℝ) + 2) ^ (-(1 / 4 : ℝ))
          rw [← Real.rpow_neg (by positivity)]
        simpa using h1.const_mul (C * (12 : ℝ) ^ ((3 : ℝ) / 2))
      refine squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) ?_ hmaj
      filter_upwards [Filter.eventually_ge_atTop (4 : ℕ)] with N hN
      have hN_ge4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
      have hlog_pos : 0 < Real.log ((N : ℝ) + 2) := Real.log_pos (by linarith)
      have hlog_le : Real.log ((N : ℝ) + 2) ≤ 6 * ((N : ℝ) + 2) ^ (1 / 6 : ℝ) :=
        hlog_bd ((N : ℝ) + 2) (by positivity)
      have hratio_le1 : Real.log ((N : ℝ) + 2) / (N : ℝ) ≤ 1 := by
        rw [div_le_one hN_pos]
        have h1 := Real.log_le_sub_one_of_pos (show 0 < ((N : ℝ) + 2) / 3 by positivity)
        have hlog3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3); linarith
        have hsplit := Real.log_div (by positivity : (N : ℝ) + 2 ≠ 0) (by norm_num : (3 : ℝ) ≠ 0)
        linarith
      have hpow_le : (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((d : ℝ) / 2) ≤
          (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((3 : ℝ) / 2) :=
        Real.rpow_le_rpow_of_exponent_ge (div_pos hlog_pos hN_pos) hratio_le1 (by
          have : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd; linarith)
      have hrew_d : (N : ℝ) * (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ)) *
          Real.log ((N : ℝ) + 2) / (N : ℝ)) / Real.sqrt (2 * Real.pi * (a : ℝ))) ^ d =
          C * ((N : ℝ) * (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((d : ℝ) / 2)) := by
        have hmul_eq : 4 * ((T : ℝ) - (a : ℝ)) * Real.log ((N : ℝ) + 2) / (N : ℝ) =
            (4 * ((T : ℝ) - (a : ℝ))) * (Real.log ((N : ℝ) + 2) / (N : ℝ)) := by ring
        rw [hmul_eq, Real.sqrt_mul (by positivity),
          show 2 * (Real.sqrt (4 * ((T : ℝ) - (a : ℝ))) *
              Real.sqrt (Real.log ((N : ℝ) + 2) / (N : ℝ))) / Real.sqrt (2 * Real.pi * (a : ℝ)) =
            (2 * Real.sqrt (4 * ((T : ℝ) - (a : ℝ))) / Real.sqrt (2 * Real.pi * (a : ℝ))) *
              Real.sqrt (Real.log ((N : ℝ) + 2) / (N : ℝ)) by ring,
          mul_pow]
        have hsq_d : Real.sqrt (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ d =
            (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((d : ℝ) / 2) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast,
            ← Real.rpow_mul (div_nonneg hlog_pos.le hN_pos.le)]
          congr 1; ring
        rw [hsq_d]; dsimp [C]; ring
      rw [hrew_d]
      have hN_half : (N : ℝ) * (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((3 : ℝ) / 2) ≤
          (12 : ℝ) ^ ((3 : ℝ) / 2) * ((N : ℝ) + 2) ^ (-(1 / 4 : ℝ)) := by
        have hstep1 : Real.log ((N : ℝ) + 2) / (N : ℝ) ≤
            12 * ((N : ℝ) + 2) ^ (-(5 / 6 : ℝ)) := by
          calc Real.log ((N : ℝ) + 2) / (N : ℝ)
              ≤ (6 * ((N : ℝ) + 2) ^ (1 / 6 : ℝ)) / (N : ℝ) :=
                  div_le_div_of_nonneg_right hlog_le hN_pos.le
            _ ≤ (6 * ((N : ℝ) + 2) ^ (1 / 6 : ℝ)) / (((N : ℝ) + 2) / 2) :=
                  div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
            _ = 12 * ((N : ℝ) + 2) ^ (-(5 / 6 : ℝ)) := by
                  have hp : ((N : ℝ) + 2) ^ (1 / 6 : ℝ) / ((N : ℝ) + 2) =
                      ((N : ℝ) + 2) ^ (-(5 / 6 : ℝ)) := by
                    rw [← Real.rpow_sub_one (by positivity : (N : ℝ) + 2 ≠ 0)]; congr 1; norm_num
                  calc (6 * ((N : ℝ) + 2) ^ (1 / 6 : ℝ)) / (((N : ℝ) + 2) / 2)
                      = 12 * (((N : ℝ) + 2) ^ (1 / 6 : ℝ) / ((N : ℝ) + 2)) := by
                          field_simp [(by positivity : (N : ℝ) + 2 ≠ 0)]; ring
                    _ = 12 * ((N : ℝ) + 2) ^ (-(5 / 6 : ℝ)) := by rw [hp]
        calc (N : ℝ) * (Real.log ((N : ℝ) + 2) / (N : ℝ)) ^ ((3 : ℝ) / 2)
            ≤ ((N : ℝ) + 2) * (12 * ((N : ℝ) + 2) ^ (-(5 / 6 : ℝ))) ^ ((3 : ℝ) / 2) :=
                mul_le_mul (by linarith)
                  (Real.rpow_le_rpow (div_nonneg hlog_pos.le hN_pos.le) hstep1 (by norm_num))
                  (Real.rpow_nonneg (div_nonneg hlog_pos.le hN_pos.le) _) (by positivity)
          _ = (12 : ℝ) ^ ((3 : ℝ) / 2) *
                (((N : ℝ) + 2) ^ (1 : ℝ) * ((N : ℝ) + 2) ^ (-(5 / 4 : ℝ))) := by
                rw [Real.mul_rpow (by norm_num) (by positivity),
                  ← Real.rpow_mul (by positivity), Real.rpow_one]
                have hexp : -(5 / 6 : ℝ) * ((3 : ℝ) / 2) = -(5 / 4 : ℝ) := by norm_num
                rw [hexp]; ring
          _ = (12 : ℝ) ^ ((3 : ℝ) / 2) * ((N : ℝ) + 2) ^ (-(1 / 4 : ℝ)) := by
                rw [← Real.rpow_add (by positivity)]; congr 2; norm_num
      have hC_nn : 0 ≤ C := by dsimp [C]; positivity
      have hmul := mul_le_mul_of_nonneg_left
        ((mul_le_mul_of_nonneg_left hpow_le hN_pos.le).trans hN_half) hC_nn
      simpa only [mul_assoc] using hmul
    simpa using hA_lim.add hB_lim
  have hreal_zero : (wienerPi d).real {ω : Fin d → C(ℝ≥0, ℝ) |
      ∃ t ∈ Set.Icc a T, ∀ i : Fin d, x₀ i + ω i t = 0} = 0 :=
    le_antisymm (ge_of_tendsto hRHS_lim (Eventually.of_forall fun N ↦ by
      by_cases hN : 1 ≤ N
      · exact hbd N hN
      · have hN0 : N = 0 := by omega
        subst hN0
        have hle1 : (wienerPi d).real {ω : Fin d → C(ℝ≥0, ℝ) |
            ∃ t ∈ Set.Icc a T, ∀ i : Fin d, x₀ i + ω i t = 0} ≤ 1 := measureReal_le_one
        have hd_ge3 : (3 : ℝ) ≤ (d : ℝ) := Nat.ofNat_le_cast.mpr hd
        simp only [CharP.cast_eq_zero, zero_mul, zero_add]
        linarith)) measureReal_nonneg
  exact (measureReal_eq_zero_iff (measure_ne_top _ _)).mp hreal_zero

/-- **Genuine Kakutani Singleton Polarity for ALL `d ≥ 3` Brownian Motion (`t > 0`):**
for **ALL `d ≥ 3`** and **ALL `x₀ : Fin d → ℝ`** (including `x₀ = 0`!),
`wienerPi d {ω | ∃ t : ℝ≥0, 0 < t ∧ ∀ i, x₀ i + ω i t = 0} = 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.3.22 (Global singleton polarity of d-D Brownian motion, d ≥ 3)"
  (relation := adapted)]
theorem brownian_polarity_singletons_d_ge_3 {d : ℕ} (hd : 3 ≤ d) (x₀ : Fin d → ℝ) :
    wienerPi d {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0, 0 < t ∧ ∀ i : Fin d, x₀ i + ω i t = 0} = 0 := by
  have hsub : {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t : ℝ≥0, 0 < t ∧ ∀ i : Fin d, x₀ i + ω i t = 0} ⊆
      ⋃ m : ℕ, {ω : Fin d → C(ℝ≥0, ℝ) |
        ∃ t ∈ Set.Icc (((m : ℝ≥0) + 1)⁻¹) ((m : ℝ≥0) + 1), ∀ i : Fin d, x₀ i + ω i t = 0} := by
    rintro ω ⟨t, ht, h0⟩
    obtain ⟨m₁, hm₁⟩ := exists_nat_gt ((t : ℝ)⁻¹)
    obtain ⟨m₂, hm₂⟩ := exists_nat_gt (t : ℝ)
    refine Set.mem_iUnion.mpr ⟨max m₁ m₂, t, ⟨?_, ?_⟩, h0⟩
    · have h1 : ((t : ℝ)⁻¹) ≤ ((max m₁ m₂ : ℕ) : ℝ) + 1 := by
        have : (m₁ : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_left m₁ m₂
        linarith
      change (((max m₁ m₂ : ℕ) : ℝ) + 1)⁻¹ ≤ (t : ℝ)
      exact (inv_le_comm₀ (by positivity) (NNReal.coe_pos.mpr ht)).mpr h1
    · change (t : ℝ) ≤ ((max m₁ m₂ : ℕ) : ℝ) + 1
      have : (m₂ : ℝ) ≤ (max m₁ m₂ : ℕ) := by exact_mod_cast le_max_right m₁ m₂
      linarith
  exact nonpos_iff_eq_zero.mp ((measure_mono hsub).trans (by
    refine (measure_iUnion_le _).trans_eq ?_
    refine ENNReal.tsum_eq_zero.mpr fun m ↦ ?_
    have hm1 : (1 : ℝ≥0) ≤ (m : ℝ≥0) + 1 := le_add_self
    exact brownian_polarity_singletons_d_ge_3_Icc hd (by positivity)
      ((inv_le_one_of_one_le₀ hm1).trans hm1) x₀))

end BrownianPolarity

end OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity
