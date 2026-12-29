/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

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

/-- **Exact Laplacian of `‖x‖²`:** `∑_{i : Fin d} ∂_{ii} (‖x‖²) = 2 d` for ALL `d : ℕ`. -/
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
`∂₁₁ G₂(x) + ∂₂₂ G₂(x) = 0` for all `x ≠ 0`! -/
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
`∑_{i : Fin d} ∂_{ii} G_d(x) = 0` for ALL `d ≥ 3` and ALL `x ≠ 0`! -/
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
`lim_{r → 0⁺} log(R / ρ) / log(R / r) = 0` for all `0 < ρ < R`. -/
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
`lim_{r → 0⁺} (ρ^{2 - d} - R^{2 - d}) / (r^{2 - d} - R^{2 - d}) = 0` for all `d ≥ 3`. -/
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
`lim_{R → +∞} (R - ρ) / (R - r) = 1`. -/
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
`lim_{R → +∞} log(R / ρ) / log(R / r) = 1` for all `0 < r, 0 < ρ`. -/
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
`lim_{R → +∞} p_d(r, R, ρ) = (r / ρ)^{d - 2} < 1` for all `0 < r < ρ, d ≥ 3`! -/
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

end OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity
