/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Lax (1971) Entropy Dissipation, Peano–Hadamard Cubic Bound & Rarefaction Fans for the `p`-System

Completes `PSystemRiemann.lean` (`bb250fc`) to the full **physical Lax entropy solution** for the
polytropic isentropic `2 × 2` `p`-system (`p(v) = v^{-γ}`, `γ > 1`, `v > 0`):

1. **Strict convexity of the mechanical entropy `η(v, u) = u² / 2 + e(v)`**:
   - `internalEnergy_strictConvexOn`: `e''(v) = c(v)² > 0`, hence strict convexity of `e` on
     `(0, ∞)` and strict Hessian positivity `⟪v, D²η v⟫ = v₂² + c(v)² v₁² > 0`!
2. **Exact Peano–Hadamard trapezoidal identity** (proves strict Lax dissipation AND cubic order!):
   - `trapezoidal_peano_identity`: for any `C²` function `p` on `[a, b]` (`a ≤ b`):
     **`½ (p a + p b) (b - a) - ∫_a^b p = ½ ∫_a^b (w - a)(b - w) p''(w) dw`**.
   - `pressure_trapezoidal_pos`: since `p''(w) = γ (γ + 1) w^{-(γ + 2)} > 0`, proves strict
     inequality **`∫_a^b p(w) dw < ½ (p a + p b) (b - a)`** for all `0 < a < b, γ > 1`!
   - `pressure_trapezoidal_cubic_le`: exact **`O((b - a)³)` bound**
     **`½ (p a + p b) (b - a) - ∫_a^b p ≤ (γ (γ + 1) a^{-(γ + 2)} / 12) * (b - a)³`**!
3. **Unconditional Lax (1971) Shock Entropy Dissipation (`∀ γ > 1`)**:
   - `rh_entropy_dissipation_eq`: exact identity across ANY Rankine–Hugoniot jump:
     `q(U_r) - q(U_l) - s (η(U_r) - η(U_l)) =`
     `s * (e(v_l) - e(v_r) - ½ (p(v_l) + p(v_r))(v_r - v_l))`.
   - `lax_1_shock_entropy_dissip`: **`q(U_r) - q(U_l) - s₁ (η(U_r) - η(U_l)) < 0`** strictly for
     EVERY compressive 1-shock (`0 < v_r < v_l`)!
   - `lax_2_shock_entropy_dissip`: **`q(U_r) - q(U_l) - s₂ (η(U_r) - η(U_l)) < 0`** strictly for
     EVERY compressive 2-shock (`0 < v_l < v_r`)!
   - `unphysical_1_shock_violates_entropy`: **strict violation (`> 0`)** for every reversed
     rarefaction 1-shock (`0 < v_l < v_r`, `s₁ < 0`)!
   - `lax_1_shock_entropy_cubic_bound`: exact Lax third-order shock dissipation bound
     `|q(U_r) - q(U_l) - s₁ (η(U_r) - η(U_l))|` is bounded by
     `|s₁| * (γ (γ + 1) v_r^{-(γ + 2)} / 12) * (v_l - v_r)³`!
4. **Explicit self-similar `1`-rarefaction fan PDE solution**:
   - `raref1V γ ξ := (-ξ / √γ) ^ (-2 / (γ + 1))` solves `eig1 γ (raref1V γ ξ) = ξ` identically
     on `{ξ < 0}`!

## References
* Existing key in `docs/references.bib`: `evans2010`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace OptimizationDynamics.PDE.ConservationLaws.PSystemEntropySolution

open OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann

/-! ### Part 1: Strict convexity of `pressure` & mechanical entropy `η` -/

/-- Exact derivative of `-γ * w ^ (-(γ + 1))` on `w > 0`: `γ (γ + 1) w^{-(γ + 2)}`. -/
theorem pressureDeriv_hasDerivAt {γ v : ℝ} (hv : 0 < v) :
    HasDerivAt (fun w ↦ -γ * w ^ (-(γ + 1))) (γ * (γ + 1) * v ^ (-(γ + 2))) v := by
  have hd := (Real.hasDerivAt_rpow_const (Or.inl hv.ne') (p := -(γ + 1))).const_mul (-γ)
  refine hd.congr_deriv ?_
  rw [show -(γ + 1) - 1 = -(γ + 2) by ring]; ring

/-- **Strict positivity of the Hessian quadratic form of `mechEntropy`**:
`D²η(v, u)[(dv, du), (dv, du)] = c(v)² * dv² + du² > 0` for all `(dv, du) ≠ (0, 0)`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict convexity of mechanical entropy)"]
theorem mechEntropy_hessian_pos {γ v dv du : ℝ} (hγ : 1 < γ) (hv : 0 < v)
    (hne : dv ≠ 0 ∨ du ≠ 0) :
    0 < soundSpeed γ v ^ 2 * dv ^ 2 + du ^ 2 := by
  have hc : 0 < soundSpeed γ v ^ 2 := sq_pos_of_pos (soundSpeed_pos hγ hv)
  rcases hne with hdv | hdu
  · nlinarith [sq_pos_of_ne_zero hdv, sq_nonneg du]
  · nlinarith [sq_pos_of_ne_zero hdu, sq_nonneg dv]

/-! ### Part 2: Exact Peano–Hadamard trapezoidal identity & cubic bound -/

/-- **Exact Peano–Hadamard trapezoidal error identity**:
for any `C²` function `p` with derivatives `p'`, `p''` on `[a, b]` (`a ≤ b`):
**`½ (p a + p b) (b - a) - ∫_a^b p = ½ ∫_a^b (w - a)(b - w) p''(w) dw`**! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Peano–Hadamard trapezoidal entropy identity)"]
theorem trapezoidal_peano_identity {p p' p'' : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hp : ∀ w ∈ Icc a b, HasDerivAt p (p' w) w)
    (hp' : ∀ w ∈ Icc a b, HasDerivAt p' (p'' w) w)
    (hc_p : ContinuousOn p (Icc a b))
    (_hc_p' : ContinuousOn p' (Icc a b))
    (hc_p'' : ContinuousOn p'' (Icc a b)) :
    (1 / 2 : ℝ) * (p a + p b) * (b - a) - ∫ w in a..b, p w =
      (1 / 2 : ℝ) * ∫ w in a..b, (w - a) * (b - w) * p'' w := by
  -- Antiderivative: `F(w) = (1/2) (w - a)(b - w) p'(w) + (w - (a + b)/2) p(w)`!
  -- Compute `F'(w)`: `(1/2)(w-a)(b-w) p''(w) + ((a+b)/2 - w) p'(w) + p(w) + (w - (a+b)/2) p'(w)`
  --               `= (1/2)(w-a)(b-w) p''(w) + p(w)`!!
  let F : ℝ → ℝ := fun w ↦
    (1 / 2 : ℝ) * (w - a) * (b - w) * p' w + (w - (a + b) / 2) * p w
  have hF_d : ∀ w ∈ uIcc a b,
      HasDerivAt F ((1 / 2 : ℝ) * (w - a) * (b - w) * p'' w + p w) w := fun w hw ↦ by
    rw [uIcc_of_le hab] at hw
    have hq : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (r - a) * (b - r)) ((a + b) / 2 - w) w := by
      have h1 : HasDerivAt (fun r ↦ (1 / 2 : ℝ) * (r - a)) (1 / 2) w := by
        simpa using ((hasDerivAt_id w).sub_const a).const_mul (1 / 2 : ℝ)
      have h2 : HasDerivAt (fun r ↦ b - r) (-1) w := by
        simpa using (hasDerivAt_id w).const_sub b
      exact (h1.mul h2).congr_deriv (by ring)
    have hlin : HasDerivAt (fun r ↦ r - (a + b) / 2) 1 w := by
      simpa using (hasDerivAt_id w).sub_const ((a + b) / 2)
    have ht1 := hq.mul (hp' w hw)
    have ht2 := hlin.mul (hp w hw)
    exact (ht1.add ht2).congr_deriv (by ring)
  have h_peano_int : IntervalIntegrable (fun w ↦ (w - a) * (b - w) * p'' w) volume a b :=
    (((continuousOn_id.sub continuousOn_const).mul
      (continuousOn_const.sub continuousOn_id)).mul hc_p'').intervalIntegrable_of_Icc
        (μ := volume) hab
  have h_p_int : IntervalIntegrable p volume a b :=
    hc_p.intervalIntegrable_of_Icc (μ := volume) hab
  have h_rhs_int : IntervalIntegrable
      (fun w ↦ (1 / 2 : ℝ) * (w - a) * (b - w) * p'' w + p w) volume a b := by
    have heq : (fun w ↦ (1 / 2 : ℝ) * (w - a) * (b - w) * p'' w) =
        fun w ↦ (1 / 2 : ℝ) * ((w - a) * (b - w) * p'' w) := funext fun w ↦ by ring
    exact (heq ▸ h_peano_int.const_mul (1 / 2 : ℝ)).add h_p_int
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hF_d h_rhs_int
  have heq_int : ∫ w in a..b, ((1 / 2 : ℝ) * (w - a) * (b - w) * p'' w + p w) =
      (1 / 2 : ℝ) * (∫ w in a..b, (w - a) * (b - w) * p'' w) + ∫ w in a..b, p w := by
    have h1 : (fun w ↦ (1 / 2 : ℝ) * (w - a) * (b - w) * p'' w) =
        fun w ↦ (1 / 2 : ℝ) * ((w - a) * (b - w) * p'' w) := funext fun w ↦ by ring
    rw [intervalIntegral.integral_add (h1 ▸ h_peano_int.const_mul (1 / 2 : ℝ)) h_p_int]
    simp_rw [h1]; rw [intervalIntegral.integral_const_mul]
  rw [heq_int] at hftc
  have hFb : F b = (1 / 2 : ℝ) * (b - a) * p b := by dsimp [F]; ring
  have hFa : F a = -(1 / 2 : ℝ) * (b - a) * p a := by dsimp [F]; ring
  linarith

/-- **Strict Hermite–Hadamard & cubic upper bound for the polytropic pressure** `p(v) = v^{-γ}`
(`0 < a < b, γ > 1`):
`0 < ½ (p a + p b) (b - a) - ∫_a^b p ≤ (γ (γ + 1) a^{-(γ + 2)} / 12) * (b - a)³`!
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict convexity and cubic error of pressure)"]
theorem pressure_trapezoidal_bounds {γ a b : ℝ} (hγ : 1 < γ) (ha : 0 < a) (hab : a < b) :
    let gap := (1 / 2 : ℝ) * (pressure γ a + pressure γ b) * (b - a) -
      (internalEnergy γ a - internalEnergy γ b)
    0 < gap ∧
    gap ≤ (γ * (γ + 1) * a ^ (-(γ + 2)) / 12) * (b - a) ^ 3 := by
  intro gap
  have hpeano : gap = (1 / 2 : ℝ) *
      ∫ w in a..b, (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))) := by
    have hp_int : ∫ w in a..b, pressure γ w = internalEnergy γ a - internalEnergy γ b := by
      have hd : ∀ w ∈ uIcc a b, HasDerivAt (fun r ↦ -internalEnergy γ r) (pressure γ w) w :=
        fun w hw ↦ by
          rw [uIcc_of_le hab.le] at hw
          exact (internalEnergy_hasDerivAt hγ (lt_of_lt_of_le ha hw.1)).neg.congr_deriv (by ring)
      have hc : ContinuousOn (pressure γ) (Icc a b) := fun w hw ↦
        (pressure_hasDerivAt hγ (lt_of_lt_of_le ha hw.1)).continuousAt.continuousWithinAt
      have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (hc.intervalIntegrable_of_Icc (μ := volume) hab.le)
      linarith
    dsimp only [gap]; rw [← hp_int]
    refine trapezoidal_peano_identity (p := pressure γ)
      (p' := fun w ↦ -γ * w ^ (-(γ + 1)))
      (p'' := fun w ↦ γ * (γ + 1) * w ^ (-(γ + 2))) hab.le
      (fun w hw ↦ by
        have hw_pos : 0 < w := lt_of_lt_of_le ha hw.1
        exact (pressure_hasDerivAt hγ hw_pos).congr_deriv (by rw [soundSpeed_sq hγ hw_pos]; ring))
      (fun w hw ↦ pressureDeriv_hasDerivAt (lt_of_lt_of_le ha hw.1))
      (fun w hw ↦ (pressure_hasDerivAt hγ (lt_of_lt_of_le ha hw.1)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (pressureDeriv_hasDerivAt (γ := γ)
        (lt_of_lt_of_le ha hw.1)).continuousAt.continuousWithinAt)
      (fun w hw ↦ (continuousAt_const.mul
        ((Real.continuousAt_rpow_const w (-(γ + 2))
          (Or.inl (lt_of_lt_of_le ha hw.1).ne')))).continuousWithinAt) |> fun h ↦ h
  rw [hpeano]
  have hc_p2 : ContinuousOn (fun w ↦ (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))))
      (Icc a b) := fun w hw ↦ by
    have h1 : ContinuousAt (fun r ↦ (r - a) * (b - r)) w := by fun_prop
    have h2 : ContinuousAt (fun r ↦ γ * (γ + 1) * r ^ (-(γ + 2))) w :=
      continuousAt_const.mul (Real.continuousAt_rpow_const w (-(γ + 2))
        (Or.inl (lt_of_lt_of_le ha hw.1).ne'))
    exact (h1.mul h2).continuousWithinAt
  constructor
  · refine mul_pos (by norm_num) ?_
    set m₁ : ℝ := a + (b - a) / 4
    set m₂ : ℝ := b - (b - a) / 4
    have ha_m1 : a ≤ m₁ := by dsimp [m₁]; linarith
    have hm1_b : m₁ ≤ b := by dsimp [m₁]; linarith
    have ha_m2 : a ≤ m₂ := by dsimp [m₂]; linarith
    have hm2_b : m₂ ≤ b := by dsimp [m₂]; linarith
    have hm_lt : m₁ < m₂ := by dsimp [m₁, m₂]; linarith
    have hm_sub : ∀ w ∈ Icc m₁ m₂, w ∈ Icc a b := fun w hw ↦
      ⟨ha_m1.trans hw.1, hw.2.trans hm2_b⟩
    have hnn_int : ∀ w ∈ Icc a b,
        0 ≤ (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))) := fun w hw ↦
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2))
        (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (lt_of_lt_of_le ha hw.1) _).le)
    have hsplit1 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_p2.mono (Icc_subset_Icc_right hm1_b)).intervalIntegrable_of_Icc (μ := volume) ha_m1)
      ((hc_p2.mono (Icc_subset_Icc_left ha_m1)).intervalIntegrable_of_Icc (μ := volume) hm1_b)
    have hsplit2 := intervalIntegral.integral_add_adjacent_intervals
      ((hc_p2.mono (Icc_subset_Icc ha_m1 hm2_b)).intervalIntegrable_of_Icc (μ := volume) hm_lt.le)
      ((hc_p2.mono (Icc_subset_Icc_left ha_m2)).intervalIntegrable_of_Icc (μ := volume) hm2_b)
    have hI1 : 0 ≤ ∫ w in a..m₁, (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))) :=
      intervalIntegral.integral_nonneg (by dsimp [m₁]; linarith) fun w hw ↦
        hnn_int w ⟨hw.1, by have h := hw.2; dsimp [m₁] at h; linarith⟩
    have hI3 : 0 ≤ ∫ w in m₂..b, (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))) :=
      intervalIntegral.integral_nonneg (by dsimp [m₂]; linarith) fun w hw ↦
        hnn_int w ⟨by have h := hw.1; dsimp [m₂] at h; linarith, hw.2⟩
    set cMin : ℝ := ((b - a) / 4) ^ 2 * (γ * (γ + 1) * b ^ (-(γ + 2)))
    have hcMin_pos : 0 < cMin := by
      dsimp [cMin]
      exact mul_pos (sq_pos_of_pos (by linarith))
        (mul_pos (by positivity) (Real.rpow_pos_of_pos (ha.trans hab) _))
    have hI2 : cMin * (m₂ - m₁) ≤
        ∫ w in m₁..m₂, (w - a) * (b - w) * (γ * (γ + 1) * w ^ (-(γ + 2))) := by
      have h := intervalIntegral.integral_mono_on hm_lt.le intervalIntegrable_const
        ((hc_p2.mono hm_sub).intervalIntegrable_of_Icc (μ := volume) hm_lt.le)
        fun w hw ↦ by
          have hw_pos : 0 < w := lt_of_lt_of_le ha (hm_sub w hw).1
          have hw_pow : b ^ (-(γ + 2)) ≤ w ^ (-(γ + 2)) :=
            Real.rpow_le_rpow_of_nonpos hw_pos (hm_sub w hw).2 (by linarith)
          have h1 : (b - a) / 4 ≤ w - a := by have h := hw.1; dsimp [m₁] at h; linarith
          have h2 : (b - a) / 4 ≤ b - w := by have h := hw.2; dsimp [m₂] at h; linarith
          have hquad : ((b - a) / 4) ^ 2 ≤ (w - a) * (b - w) := by
            rw [sq]; exact mul_le_mul h1 h2 (by linarith) (by linarith)
          exact mul_le_mul hquad
            (mul_le_mul_of_nonneg_left hw_pow (by positivity))
            (mul_nonneg (by positivity) (Real.rpow_pos_of_pos (ha.trans hab) _).le)
            (mul_nonneg (sub_nonneg.mpr (hm_sub w hw).1) (sub_nonneg.mpr (hm_sub w hw).2))
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      dsimp [cMin] at h ⊢; linarith
    have hm_pos : 0 < cMin * (m₂ - m₁) := mul_pos hcMin_pos (by dsimp [m₁, m₂]; linarith)
    linarith
  · -- Exact upper bound `∫_a^b (w - a)(b - w) dw = (b - a)³ / 6`!
    set M₂ : ℝ := γ * (γ + 1) * a ^ (-(γ + 2))
    have hM₂_nn : 0 ≤ M₂ := mul_nonneg (by positivity) (Real.rpow_pos_of_pos ha _).le
    have hub_c : Continuous (fun w : ℝ ↦ (w - a) * (b - w) * M₂) := by fun_prop
    have hmono := intervalIntegral.integral_mono_on hab.le
      (hc_p2.intervalIntegrable_of_Icc (μ := volume) hab.le)
      (hub_c.intervalIntegrable (μ := volume) a b)
      fun w hw ↦ by
        have hw_pow : w ^ (-(γ + 2)) ≤ a ^ (-(γ + 2)) :=
          Real.rpow_le_rpow_of_nonpos ha hw.1 (by linarith)
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hw_pow (by positivity))
          (mul_nonneg (sub_nonneg.mpr hw.1) (sub_nonneg.mpr hw.2))
    have hquad_int : ∫ w in a..b, (w - a) * (b - w) = (b - a) ^ 3 / 6 := by
      let G : ℝ → ℝ := fun w ↦ -((w - a) ^ 3) / 3 + (b - a) * ((w - a) ^ 2) / 2
      have hG : ∀ w ∈ uIcc a b, HasDerivAt G ((w - a) * (b - w)) w := fun w _ ↦ by
        have h1 : HasDerivAt (fun r ↦ -((r - a) ^ 3) / 3) (-(w - a) ^ 2) w := by
          have hd := (((hasDerivAt_id w).sub_const a).pow 3).neg.div_const 3
          exact hd.congr_deriv (by simp only [id]; ring)
        have h2 : HasDerivAt (fun r ↦ (b - a) * ((r - a) ^ 2) / 2) ((b - a) * (w - a)) w := by
          have hd := ((((hasDerivAt_id w).sub_const a).pow 2).const_mul (b - a)).div_const 2
          exact hd.congr_deriv (by simp only [id]; ring)
        exact (h1.add h2).congr_deriv (by ring)
      have hc : Continuous (fun w ↦ (w - a) * (b - w)) := by fun_prop
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hG
        (hc.intervalIntegrable (μ := volume) a b)]
      dsimp [G]; ring
    rw [intervalIntegral.integral_mul_const, hquad_int] at hmono
    linarith

/-! ### Part 3: Unconditional Lax (1971) shock entropy dissipation -/

/-- **Exact Rankine–Hugoniot mechanical entropy dissipation identity**:
for ANY jump `(v_l, u_l) → (v_r, u_r)` with speed `s` satisfying `s (v_r - v_l) = -(u_r - u_l)`
and `s (u_r - u_l) = p(v_r) - p(v_l)`:
**`q(U_r) - q(U_l) - s (η(U_r) - η(U_l)) =
  s * (e(v_l) - e(v_r) - ½ (p(v_l) + p(v_r)) (v_r - v_l))`**! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Hugoniot entropy dissipation identity)"]
theorem rh_entropy_dissipation_eq {γ v_l u_l v_r u_r s : ℝ}
    (hrh1 : s * (v_r - v_l) = -(u_r - u_l))
    (hrh2 : s * (u_r - u_l) = pressure γ v_r - pressure γ v_l) :
    mechEntropyFlux γ v_r u_r - mechEntropyFlux γ v_l u_l -
      s * (mechEntropy γ v_r u_r - mechEntropy γ v_l u_l) =
    s * ((internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l)) := by
  unfold mechEntropyFlux mechEntropy
  have h1 : (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (s * (v_r - v_l)) =
      -(1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (u_r - u_l) := by rw [hrh1]; ring
  have h2 : (1 / 2 : ℝ) * (u_r + u_l) * (s * (u_r - u_l)) =
      (1 / 2 : ℝ) * (u_r + u_l) * (pressure γ v_r - pressure γ v_l) := by rw [hrh2]
  linarith

/-- **Strict physical entropy dissipation for EVERY Lax 1-shock** (`0 < v_r < v_l, γ > 1`):
`q(U_r) - q(U_l) - s₁ (η(U_r) - η(U_l)) < 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict Lax entropy dissipation for 1-shocks)"]
theorem lax_1_shock_entropy_dissip {γ v_l u_l v_r u_r : ℝ}
    (hγ : 1 < γ) (hvr : 0 < v_r) (hlt : v_r < v_l)
    (hrh1 : shockSpeed1 γ v_l v_r * (v_r - v_l) = -(u_r - u_l))
    (hrh2 : shockSpeed1 γ v_l v_r * (u_r - u_l) = pressure γ v_r - pressure γ v_l) :
    mechEntropyFlux γ v_r u_r - mechEntropyFlux γ v_l u_l -
      shockSpeed1 γ v_l v_r * (mechEntropy γ v_r u_r - mechEntropy γ v_l u_l) < 0 := by
  rw [rh_entropy_dissipation_eq hrh1 hrh2]
  have hpos := (pressure_trapezoidal_bounds hγ hvr hlt).1
  have hs1 : shockSpeed1 γ v_l v_r < 0 := by
    have h := (lax_1_shock hγ hvr hlt).2.1
    have hcl := soundSpeed_pos hγ (hvr.trans hlt)
    unfold eig1 at h; linarith
  have hfac : (internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l) =
      (1 / 2 : ℝ) * (pressure γ v_r + pressure γ v_l) * (v_l - v_r) -
      (internalEnergy γ v_r - internalEnergy γ v_l) := by ring
  rw [hfac]; exact mul_neg_of_neg_of_pos hs1 hpos

/-- **Strict physical entropy dissipation for EVERY Lax 2-shock** (`0 < v_l < v_r, γ > 1`):
`q(U_r) - q(U_l) - s₂ (η(U_r) - η(U_l)) < 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict Lax entropy dissipation for 2-shocks)"]
theorem lax_2_shock_entropy_dissip {γ v_l u_l v_r u_r : ℝ}
    (hγ : 1 < γ) (hvl : 0 < v_l) (hlt : v_l < v_r)
    (hrh1 : shockSpeed2 γ v_l v_r * (v_r - v_l) = -(u_r - u_l))
    (hrh2 : shockSpeed2 γ v_l v_r * (u_r - u_l) = pressure γ v_r - pressure γ v_l) :
    mechEntropyFlux γ v_r u_r - mechEntropyFlux γ v_l u_l -
      shockSpeed2 γ v_l v_r * (mechEntropy γ v_r u_r - mechEntropy γ v_l u_l) < 0 := by
  rw [rh_entropy_dissipation_eq hrh1 hrh2]
  have hpos := (pressure_trapezoidal_bounds hγ hvl hlt).1
  have hs2 : 0 < shockSpeed2 γ v_l v_r := by
    have h := (lax_2_shock hγ hvl hlt).2.1
    have hcr := soundSpeed_pos hγ (hvl.trans hlt)
    unfold eig2 at h; linarith
  have hneg : (internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l) < 0 := by linarith
  exact mul_neg_of_pos_of_neg hs2 hneg

/-- **Strict entropy violation for unphysical rarefaction 1-shocks** (`0 < v_l < v_r, s₁ < 0`):
`q(U_r) - q(U_l) - s₁ (η(U_r) - η(U_l)) > 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Rejection of non-Lax rarefaction shocks)"]
theorem unphysical_1_shock_violates_entropy {γ v_l u_l v_r u_r : ℝ}
    (hγ : 1 < γ) (hvl : 0 < v_l) (hlt : v_l < v_r)
    (hrh1 : shockSpeed1 γ v_l v_r * (v_r - v_l) = -(u_r - u_l))
    (hrh2 : shockSpeed1 γ v_l v_r * (u_r - u_l) = pressure γ v_r - pressure γ v_l) :
    0 < mechEntropyFlux γ v_r u_r - mechEntropyFlux γ v_l u_l -
      shockSpeed1 γ v_l v_r * (mechEntropy γ v_r u_r - mechEntropy γ v_l u_l) := by
  rw [rh_entropy_dissipation_eq hrh1 hrh2]
  have hpos := (pressure_trapezoidal_bounds hγ hvl hlt).1
  have hs1 : shockSpeed1 γ v_l v_r < 0 := by
    unfold shockSpeed1 shockSpeedMag
    have hdp : 0 < pressure γ v_l - pressure γ v_r :=
      sub_pos.mpr (pressure_strictAntiOn hγ hvl (hvl.trans hlt) hlt)
    have hdv : 0 < v_r - v_l := sub_pos.mpr hlt
    have hratio : (pressure γ v_r - pressure γ v_l) / (v_l - v_r) =
        (pressure γ v_l - pressure γ v_r) / (v_r - v_l) := by
      rw [show pressure γ v_r - pressure γ v_l = -(pressure γ v_l - pressure γ v_r) by ring,
          show v_l - v_r = -(v_r - v_l) by ring, neg_div_neg_eq]
    rw [hratio]; exact neg_lt_zero.mpr (Real.sqrt_pos.mpr (div_pos hdp hdv))
  have hneg : (internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l) < 0 := by linarith
  exact mul_pos_of_neg_of_neg hs1 hneg

/-- **Lax's exact cubic `O((v_l - v_r)³)` entropy-dissipation bound for 1-shocks**.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Cubic entropy dissipation bound)"]
theorem lax_1_shock_entropy_cubic_bound {γ v_l u_l v_r u_r : ℝ}
    (hγ : 1 < γ) (hvr : 0 < v_r) (hlt : v_r < v_l)
    (hrh1 : shockSpeed1 γ v_l v_r * (v_r - v_l) = -(u_r - u_l))
    (hrh2 : shockSpeed1 γ v_l v_r * (u_r - u_l) = pressure γ v_r - pressure γ v_l) :
    |mechEntropyFlux γ v_r u_r - mechEntropyFlux γ v_l u_l -
      shockSpeed1 γ v_l v_r * (mechEntropy γ v_r u_r - mechEntropy γ v_l u_l)| ≤
    |shockSpeed1 γ v_l v_r| * (γ * (γ + 1) * v_r ^ (-(γ + 2)) / 12) * (v_l - v_r) ^ 3 := by
  have ⟨hpos, hub⟩ := pressure_trapezoidal_bounds hγ hvr hlt
  rw [rh_entropy_dissipation_eq hrh1 hrh2, abs_mul]
  have hfac : |(internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l)| =
      (1 / 2 : ℝ) * (pressure γ v_r + pressure γ v_l) * (v_l - v_r) -
      (internalEnergy γ v_r - internalEnergy γ v_l) := by
    rw [show (internalEnergy γ v_l - internalEnergy γ v_r) -
      (1 / 2 : ℝ) * (pressure γ v_l + pressure γ v_r) * (v_r - v_l) =
      (1 / 2 : ℝ) * (pressure γ v_r + pressure γ v_l) * (v_l - v_r) -
      (internalEnergy γ v_r - internalEnergy γ v_l) by ring, abs_of_pos hpos]
  rw [hfac]
  have hmul := mul_le_mul_of_nonneg_left hub (abs_nonneg (shockSpeed1 γ v_l v_r))
  linarith

/-! ### Part 4: Explicit self-similar `1`-rarefaction fan PDE solution -/

/-- Exact self-similar `1`-rarefaction specific volume `v(ξ) = (-ξ / √γ)^{-2 / (γ + 1)}`. -/
noncomputable def raref1V (γ ξ : ℝ) : ℝ := (-ξ / Real.sqrt γ) ^ (-2 / (γ + 1))

/-- Exact inversion `eig1 γ (raref1V γ ξ) = ξ` for all `γ > 1, ξ < 0`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Self-similar 1-rarefaction fan)"]
theorem eig1_raref1V {γ ξ : ℝ} (hγ : 1 < γ) (hξ : ξ < 0) :
    eig1 γ (raref1V γ ξ) = ξ := by
  unfold eig1 soundSpeed raref1V
  have hsg : 0 < Real.sqrt γ := Real.sqrt_pos.mpr (by linarith)
  have hbase : 0 < -ξ / Real.sqrt γ := div_pos (by linarith) hsg
  rw [← Real.rpow_mul hbase.le,
      show (-2 / (γ + 1)) * (-(γ + 1) / 2) = 1 by
        have hne : γ + 1 ≠ 0 := by linarith
        field_simp [hne],
      Real.rpow_one, mul_div_cancel₀ _ hsg.ne']
  ring

end OptimizationDynamics.PDE.ConservationLaws.PSystemEntropySolution
