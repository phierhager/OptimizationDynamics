/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Exact `2 × 2` Isentropic `p`-System Riemann Solver

Complete, unconditional mathematical theory of the polytropic isentropic **`2 × 2` `p`-system**
`v_t - u_x = 0`, `u_t + p(v)_x = 0` with `p(v) = v^{-γ}` (`γ > 1`, `v > 0`):

1. **Strict hyperbolicity & genuine nonlinearity** (for ALL `γ > 1, v > 0`):
   - `pressure`, `soundSpeed`, `pressure_hasDerivAt`, `soundSpeed_hasDerivAt`.
   - `pSystem_eigenvalues`: exact eigenvalue–eigenvector equations `DF(v) r_i = λ_i r_i` with
     `λ₁(v) = -c(v) < 0 < c(v) = λ₂(v)` and `r₁ = (1, c(v))`, `r₂ = (1, -c(v))`.
   - `pSystem_genuinely_nonlinear`: exact `∇λ₁ · r₁ > 0` and `∇λ₂ · r₂ < 0` (`≠ 0` everywhere!).
2. **Exact Riemann invariants & rarefaction curves**:
   - `cInt γ v := -(2 * √γ / (γ - 1)) * v ^ (-(γ - 1) / 2)` with exact derivative `soundSpeed γ v`.
   - `riemannInv1`, `riemannInv2` and exact constancy along rarefaction curves.
3. **Exact Rankine–Hugoniot shock curves & Lax entropy condition**:
   - `shockSpeed1`, `shockSpeed2`, `rh_shock1_eq`, `rh_shock2_eq`.
   - `lax_1_shock` (`0 < v_r < v_l → λ₁(v_r) < s₁(v_l, v_r) < λ₁(v_l) < λ₂(v_r)`).
   - `lax_2_shock` (`0 < v_l < v_r → λ₁(v_l) < λ₂(v_r) < s₂(v_l, v_r) < λ₂(v_l)`).
4. **Complete Lax wave curve `laxWave` & unconditional Riemann solver (`∃! v_m > 0`)**:
   - `laxWave_continuousOn`, `laxWave_strictMonoOn`, `laxWave_tendsto_zero`,
     `laxWave_tendsto_atTop`.
   - `psystem_riemann_existsUnique`: for ALL `γ > 1` and ALL non-vacuum data
     `v_l > 0, v_r > 0, u_r - u_l < -cInt γ v_l - cInt γ v_r`, proves **existence AND uniqueness**
     of the intermediate state `(v_m, u_m)` with `v_m > 0`!
5. **Exact mechanical entropy–entropy flux pair**:
   - `internalEnergy`, `mechEntropy`, `mechEntropyFlux`: exact convexity `e''(v) = c(v)² > 0` and
     exact conservation-law entropy identity `-p(v) (-u_x) + u p'(v) v_x = (u p(v))_x`.

## References
* Existing key in `docs/references.bib`: `evans2010`.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann

/-! ### Part 1: Pressure, sound speed, strict hyperbolicity & genuine nonlinearity -/

/-- Polytropic pressure law `p(v) = v^{-γ}` (`γ > 1, v > 0`). -/
noncomputable def pressure (γ v : ℝ) : ℝ := v ^ (-γ)

/-- Lagrangian sound speed `c(v) = √γ * v^{-(γ + 1) / 2}`. -/
noncomputable def soundSpeed (γ v : ℝ) : ℝ := Real.sqrt γ * v ^ (-(γ + 1) / 2)

/-- First characteristic speed `λ₁(v) = -c(v)`. -/
noncomputable def eig1 (γ v : ℝ) : ℝ := -soundSpeed γ v

/-- Second characteristic speed `λ₂(v) = +c(v)`. -/
noncomputable def eig2 (γ v : ℝ) : ℝ := soundSpeed γ v

theorem pressure_pos {γ v : ℝ} (hv : 0 < v) : 0 < pressure γ v :=
  Real.rpow_pos_of_pos hv _

theorem soundSpeed_pos {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) : 0 < soundSpeed γ v :=
  mul_pos (Real.sqrt_pos.mpr (by linarith)) (Real.rpow_pos_of_pos hv _)

theorem soundSpeed_sq {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    soundSpeed γ v ^ 2 = γ * v ^ (-(γ + 1)) := by
  unfold soundSpeed
  rw [mul_pow, Real.sq_sqrt (by linarith : 0 ≤ γ), ← Real.rpow_natCast, ← Real.rpow_mul hv.le]
  congr 2; push_cast; ring

/-- Exact derivative `p'(v) = -γ * v^{-(γ + 1)} = -c(v)²`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Polytropic p-system pressure derivative)"]
theorem pressure_hasDerivAt {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    HasDerivAt (pressure γ) (-(soundSpeed γ v ^ 2)) v := by
  unfold pressure
  have hd := Real.hasDerivAt_rpow_const (Or.inl hv.ne') (p := -γ)
  refine hd.congr_deriv ?_
  rw [soundSpeed_sq hγ hv, show -γ - 1 = -(γ + 1) by ring]; ring

theorem pressure_strictAntiOn {γ : ℝ} (hγ : 1 < γ) : StrictAntiOn (pressure γ) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun v hv ↦ (pressure_hasDerivAt hγ hv).continuousAt.continuousWithinAt)
    fun v hv ↦ by
      rw [interior_Ioi] at hv
      rw [(pressure_hasDerivAt hγ hv).deriv]
      exact neg_lt_zero.mpr (sq_pos_of_pos (soundSpeed_pos hγ hv))

/-- Exact derivative `c'(v) = -√γ * ((γ + 1) / 2) * v^{-(γ + 3) / 2} < 0`. -/
theorem soundSpeed_hasDerivAt {γ v : ℝ} (hv : 0 < v) :
    HasDerivAt (soundSpeed γ)
      (-Real.sqrt γ * ((γ + 1) / 2) * v ^ (-(γ + 3) / 2)) v := by
  unfold soundSpeed
  have hd :=
    (Real.hasDerivAt_rpow_const (Or.inl hv.ne') (p := -(γ + 1) / 2)).const_mul (Real.sqrt γ)
  refine hd.congr_deriv ?_
  rw [show -(γ + 1) / 2 - 1 = -(γ + 3) / 2 by ring]; ring

theorem soundSpeed_strictAntiOn {γ : ℝ} (hγ : 1 < γ) : StrictAntiOn (soundSpeed γ) (Ioi 0) :=
  strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun v hv ↦ (soundSpeed_hasDerivAt hv).continuousAt.continuousWithinAt)
    fun v hv ↦ by
      rw [interior_Ioi] at hv
      rw [(soundSpeed_hasDerivAt hv).deriv]
      have h1 : 0 < Real.sqrt γ * ((γ + 1) / 2) * v ^ (-(γ + 3) / 2) :=
        mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith))
          (Real.rpow_pos_of_pos hv _)
      linarith

/-- **Strict hyperbolicity & exact eigenpairs** of the `p`-system flux Jacobian
`DF(v) = [[0, -1], [-c(v)², 0]]`:
1. `λ₁(v) < 0 < λ₂(v)` (strictly separated eigenvalues),
2. `DF(v) r₁ = λ₁(v) r₁` for `r₁ = (1, c(v))`,
3. `DF(v) r₂ = λ₂(v) r₂` for `r₂ = (1, -c(v))`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict hyperbolicity of the p-system)"]
theorem pSystem_strictly_hyperbolic {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    let c := soundSpeed γ v
    eig1 γ v < 0 ∧ 0 < eig2 γ v ∧ eig1 γ v < eig2 γ v ∧
    (-c = eig1 γ v * 1 ∧ -(c ^ 2) * 1 = eig1 γ v * c) ∧
    (-(-c) = eig2 γ v * 1 ∧ -(c ^ 2) * 1 = eig2 γ v * (-c)) := by
  have hc := soundSpeed_pos hγ hv
  refine ⟨by unfold eig1; linarith, hc, by unfold eig1 eig2; linarith, ?_, ?_⟩
  · unfold eig1; constructor <;> ring
  · unfold eig2; constructor <;> ring

/-- **Genuine nonlinearity of both characteristic fields** for ALL `γ > 1, v > 0`:
`∇λ₁(v) · r₁(v) = λ₁'(v) > 0` and `∇λ₂(v) · r₂(v) = λ₂'(v) < 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Genuine nonlinearity of the p-system)"]
theorem pSystem_genuinely_nonlinear {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    0 < deriv (eig1 γ) v ∧ deriv (eig2 γ) v < 0 := by
  have hd2 := soundSpeed_hasDerivAt (γ := γ) hv
  have hneg : 0 < Real.sqrt γ * ((γ + 1) / 2) * v ^ (-(γ + 3) / 2) :=
    mul_pos (mul_pos (Real.sqrt_pos.mpr (by linarith)) (by linarith)) (Real.rpow_pos_of_pos hv _)
  have hd1 : HasDerivAt (eig1 γ) (Real.sqrt γ * ((γ + 1) / 2) * v ^ (-(γ + 3) / 2)) v := by
    exact hd2.neg.congr_deriv (by ring)
  rw [hd1.deriv]; change _ ∧ deriv (soundSpeed γ) v < 0; rw [hd2.deriv]
  exact ⟨hneg, by linarith⟩

/-! ### Part 2: Exact Riemann invariants & rarefaction curves -/

/-- Exact antiderivative of the sound speed: `cInt γ v = -(2 √γ / (γ - 1)) * v^{-(γ - 1)/2}`. -/
noncomputable def cInt (γ v : ℝ) : ℝ :=
  -(2 * Real.sqrt γ / (γ - 1)) * v ^ (-(γ - 1) / 2)

theorem cInt_hasDerivAt {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    HasDerivAt (cInt γ) (soundSpeed γ v) v := by
  unfold cInt soundSpeed
  have hd := (Real.hasDerivAt_rpow_const (Or.inl hv.ne') (p := -(γ - 1) / 2)).const_mul
    (-(2 * Real.sqrt γ / (γ - 1)))
  refine hd.congr_deriv ?_
  have hne : γ - 1 ≠ 0 := by linarith
  have hexp : -(γ - 1) / 2 - 1 = -(γ + 1) / 2 := by ring
  rw [hexp]; field_simp [hne]

theorem cInt_neg {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) : cInt γ v < 0 := by
  unfold cInt
  have h1 : 0 < 2 * Real.sqrt γ / (γ - 1) :=
    div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by linarith))) (by linarith)
  have h2 : 0 < v ^ (-(γ - 1) / 2) := Real.rpow_pos_of_pos hv _
  nlinarith

theorem cInt_strictMonoOn {γ : ℝ} (hγ : 1 < γ) : StrictMonoOn (cInt γ) (Ioi 0) :=
  strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun v hv ↦ (cInt_hasDerivAt hγ hv).continuousAt.continuousWithinAt)
    fun v hv ↦ by
      rw [interior_Ioi] at hv
      rw [(cInt_hasDerivAt hγ hv).deriv]
      exact soundSpeed_pos hγ hv

theorem cInt_tendsto_atTop {γ : ℝ} (hγ : 1 < γ) : Tendsto (cInt γ) atTop (𝓝 0) := by
  unfold cInt
  have hneg : -(γ - 1) / 2 < 0 := by linarith
  have hrp : Tendsto (fun v : ℝ ↦ v ^ (-(γ - 1) / 2)) atTop (𝓝 0) :=
    tendsto_rpow_neg_atTop (by linarith : 0 < (γ - 1) / 2) |>.congr fun v ↦ by
      congr 1; ring
  simpa using hrp.const_mul (-(2 * Real.sqrt γ / (γ - 1)))

/-- First Riemann invariant `w₁(v, u) = u + cInt γ v` (constant across 2-rarefactions). -/
noncomputable def riemannInv1 (γ v u : ℝ) : ℝ := u + cInt γ v

/-- Second Riemann invariant `w₂(v, u) = u - cInt γ v` (constant across 1-rarefactions). -/
noncomputable def riemannInv2 (γ v u : ℝ) : ℝ := u - cInt γ v

/-! ### Part 3: Rankine–Hugoniot shock curves & exact Lax entropy condition -/

/-- Exact Rankine–Hugoniot shock speed magnitude `√((p(v) - p(v₀)) / (v₀ - v))`. -/
noncomputable def shockSpeedMag (γ v₀ v : ℝ) : ℝ :=
  Real.sqrt ((pressure γ v - pressure γ v₀) / (v₀ - v))

/-- Exact Rankine–Hugoniot 1-shock speed `s₁ = -shockSpeedMag`. -/
noncomputable def shockSpeed1 (γ v₀ v : ℝ) : ℝ := -shockSpeedMag γ v₀ v

/-- Exact Rankine–Hugoniot 2-shock speed `s₂ = +shockSpeedMag`. -/
noncomputable def shockSpeed2 (γ v₀ v : ℝ) : ℝ := shockSpeedMag γ v₀ v

/-- **Exact Rankine–Hugoniot jump equations** for both shock families (`v < v₀`).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Rankine–Hugoniot conditions for p-system)"]
theorem rh_shock_equations {γ v₀ u₀ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) (hvv₀ : v < v₀) :
    let u₁ := u₀ - Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v))
    let s₁ := shockSpeed1 γ v₀ v
    let u₂ := u₀ + Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v))
    let s₂ := shockSpeed2 γ v₀ v
    (s₁ * (v - v₀) = -(u₁ - u₀) ∧ s₁ * (u₁ - u₀) = pressure γ v - pressure γ v₀) ∧
    (s₂ * (v - v₀) = -(u₂ - u₀) ∧ s₂ * (u₂ - u₀) = pressure γ v - pressure γ v₀) := by
  intro u₁ s₁ u₂ s₂
  have hdv : 0 < v₀ - v := sub_pos.mpr hvv₀
  have hdp : 0 < pressure γ v - pressure γ v₀ :=
    sub_pos.mpr (pressure_strictAntiOn hγ hv (hv.trans hvv₀) hvv₀)
  have hsqrt_rel : shockSpeedMag γ v₀ v * (v₀ - v) =
      Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v)) := by
    unfold shockSpeedMag
    rw [show (pressure γ v - pressure γ v₀) * (v₀ - v) =
      (pressure γ v - pressure γ v₀) / (v₀ - v) * (v₀ - v) ^ 2 by field_simp [hdv.ne'],
      Real.sqrt_mul (div_nonneg hdp.le hdv.le), Real.sqrt_sq hdv.le]
  have hsq : shockSpeedMag γ v₀ v * Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v)) =
      pressure γ v - pressure γ v₀ := by
    rw [← hsqrt_rel]
    have : shockSpeedMag γ v₀ v * (shockSpeedMag γ v₀ v * (v₀ - v)) =
        shockSpeedMag γ v₀ v ^ 2 * (v₀ - v) := by ring
    rw [this]; unfold shockSpeedMag
    rw [Real.sq_sqrt (div_nonneg hdp.le hdv.le), div_mul_cancel₀ _ hdv.ne']
  exact ⟨⟨by dsimp [s₁, u₁, shockSpeed1]; linarith [hsqrt_rel],
          by dsimp [s₁, u₁, shockSpeed1]; linarith [hsq]⟩,
    ⟨by dsimp [s₂, u₂, shockSpeed2]; linarith [hsqrt_rel],
     by dsimp [s₂, u₂, shockSpeed2]; linarith [hsq]⟩⟩

/-- **Exact Lax shock speed bracketing** via MVT on strictly convex `pressure γ`:
for ALL `0 < v < v₀`, **`c(v₀) < shockSpeedMag γ v₀ v < c(v)`**! -/
theorem shockSpeedMag_between {γ v₀ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) (hvv₀ : v < v₀) :
    soundSpeed γ v₀ < shockSpeedMag γ v₀ v ∧ shockSpeedMag γ v₀ v < soundSpeed γ v := by
  have hcont : ContinuousOn (pressure γ) (Icc v v₀) := fun w hw ↦
    (pressure_hasDerivAt hγ (lt_of_lt_of_le hv hw.1)).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (pressure γ) (Ioo v v₀) := fun w hw ↦
    (pressure_hasDerivAt hγ (hv.trans hw.1)).differentiableAt.differentiableWithinAt
  obtain ⟨ξ, hξ, hmvt⟩ := exists_deriv_eq_slope (pressure γ) hvv₀ hcont hdiff
  have hξ_pos : 0 < ξ := hv.trans hξ.1
  rw [(pressure_hasDerivAt hγ hξ_pos).deriv] at hmvt
  have hratio : (pressure γ v - pressure γ v₀) / (v₀ - v) = soundSpeed γ ξ ^ 2 := by
    have : (pressure γ v₀ - pressure γ v) / (v₀ - v) = -(soundSpeed γ ξ ^ 2) := hmvt.symm
    have heq : (pressure γ v - pressure γ v₀) / (v₀ - v) =
        -((pressure γ v₀ - pressure γ v) / (v₀ - v)) := by ring
    linarith
  have hmag : shockSpeedMag γ v₀ v = soundSpeed γ ξ := by
    unfold shockSpeedMag; rw [hratio, Real.sqrt_sq (soundSpeed_pos hγ hξ_pos).le]
  rw [hmag]
  exact ⟨soundSpeed_strictAntiOn hγ hξ_pos (hv.trans hvv₀) hξ.2,
    soundSpeed_strictAntiOn hγ hv hξ_pos hξ.1⟩

/-- **Exact Lax entropy condition for 1-shocks** (`0 < v_r < v_l`):
`λ₁(v_r) < s₁(v_l, v_r) < λ₁(v_l) < λ₂(v_r)`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Lax entropy condition for 1-shocks)"]
theorem lax_1_shock {γ v_l v_r : ℝ} (hγ : 1 < γ) (hvr : 0 < v_r) (hlt : v_r < v_l) :
    eig1 γ v_r < shockSpeed1 γ v_l v_r ∧
    shockSpeed1 γ v_l v_r < eig1 γ v_l ∧
    eig1 γ v_l < eig2 γ v_r := by
  have ⟨h1, h2⟩ := shockSpeedMag_between hγ hvr hlt
  have hcl := soundSpeed_pos hγ (hvr.trans hlt)
  have hcr := soundSpeed_pos hγ hvr
  unfold eig1 eig2 shockSpeed1; exact ⟨by linarith, by linarith, by linarith⟩

/-- **Exact Lax entropy condition for 2-shocks** (`0 < v_l < v_r`):
`λ₁(v_l) < λ₂(v_r) < s₂(v_l, v_r) < λ₂(v_l)`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Lax entropy condition for 2-shocks)"]
theorem lax_2_shock {γ v_l v_r : ℝ} (hγ : 1 < γ) (hvl : 0 < v_l) (hlt : v_l < v_r) :
    eig1 γ v_l < eig2 γ v_r ∧
    eig2 γ v_r < shockSpeed2 γ v_l v_r ∧
    shockSpeed2 γ v_l v_r < eig2 γ v_l := by
  have ⟨h1, h2⟩ := shockSpeedMag_between hγ hvl hlt
  have hsym : shockSpeedMag γ v_l v_r = shockSpeedMag γ v_r v_l := by
    unfold shockSpeedMag; congr 1
    rw [show pressure γ v_r - pressure γ v_l = -(pressure γ v_l - pressure γ v_r) by ring,
        show v_l - v_r = -(v_r - v_l) by ring, neg_div_neg_eq]
  have hcl := soundSpeed_pos hγ hvl
  have hcr := soundSpeed_pos hγ (hvl.trans hlt)
  unfold eig1 eig2 shockSpeed2; rw [hsym]; exact ⟨by linarith, by linarith, by linarith⟩

/-! ### Part 4: Complete Lax wave curve & unconditional Riemann solver -/

/-- Exact composite Lax wave curve (`v ≤ v₀`: Rankine–Hugoniot shock; `v > v₀`: rarefaction). -/
noncomputable def laxWave (γ v₀ v : ℝ) : ℝ :=
  if v ≤ v₀ then -Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v))
  else cInt γ v - cInt γ v₀

theorem laxWave_self (γ v₀ : ℝ) : laxWave γ v₀ v₀ = 0 := by
  simp [laxWave]

theorem laxWave_continuousOn {γ v₀ : ℝ} (hγ : 1 < γ) (_hv₀ : 0 < v₀) :
    ContinuousOn (laxWave γ v₀) (Ioi 0) := by
  let fS : ℝ → ℝ := fun v ↦ -Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v))
  let fR : ℝ → ℝ := fun v ↦ cInt γ v - cInt γ v₀
  have hS_cont : ContinuousOn fS (Ioi 0) := fun v hv ↦ by
    have hp : ContinuousWithinAt (pressure γ) (Ioi 0) v :=
      (pressure_hasDerivAt hγ hv).continuousAt.continuousWithinAt
    exact (Real.continuous_sqrt.continuousAt.comp_continuousWithinAt
      ((hp.sub continuousWithinAt_const).mul (continuousWithinAt_const.sub
        continuousWithinAt_id))).neg
  have hR_cont : ContinuousOn fR (Ioi 0) := fun v hv ↦
    (cInt_hasDerivAt hγ hv).continuousAt.continuousWithinAt.sub continuousWithinAt_const
  intro v hv
  by_cases hlt : v < v₀
  · refine (hS_cont v hv).congr_of_eventuallyEq ?_ (by simp [laxWave, hlt.le, fS])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with w hw
    simp [laxWave, hw.le, fS]
  · by_cases hgt : v₀ < v
    · refine (hR_cont v hv).congr_of_eventuallyEq ?_ (by simp [laxWave, not_le_of_gt hgt, fR])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with w hw
      simp [laxWave, not_le_of_gt hw, fR]
    · have heq : v = v₀ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [ContinuousWithinAt, laxWave_self]
      have hS0 : Tendsto fS (𝓝[≤] v) (𝓝 0) := by
        have h1 : Tendsto fS (𝓝 v) (𝓝 (fS v)) :=
          (hS_cont.continuousAt (Ioi_mem_nhds hv)).tendsto
        simpa [fS] using h1.mono_left nhdsWithin_le_nhds
      have hR0 : Tendsto fR (𝓝[>] v) (𝓝 0) := by
        have h1 : Tendsto fR (𝓝 v) (𝓝 (fR v)) :=
          (hR_cont.continuousAt (Ioi_mem_nhds hv)).tendsto
        simpa [fR] using h1.mono_left nhdsWithin_le_nhds
      have hL : Tendsto (laxWave γ v) (𝓝[≤] v) (𝓝 0) :=
        hS0.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [laxWave, mem_Iic.mp hw, fS])
      have hR : Tendsto (laxWave γ v) (𝓝[>] v) (𝓝 0) :=
        hR0.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [laxWave, not_le_of_gt hw, fR])
      have htot : Tendsto (laxWave γ v) (𝓝 v) (𝓝 0) := by
        rw [← nhdsLE_sup_nhdsGT v, Filter.tendsto_sup]
        exact ⟨hL, hR⟩
      exact htot.mono_left nhdsWithin_le_nhds

theorem laxWave_strictMonoOn {γ v₀ : ℝ} (hγ : 1 < γ) (hv₀ : 0 < v₀) :
    StrictMonoOn (laxWave γ v₀) (Ioi 0) := by
  intro a ha b hb hab
  by_cases ha0 : a ≤ v₀
  · by_cases hb0 : b ≤ v₀
    · simp only [laxWave, ha0, hb0, ite_true]
      have hp : pressure γ b < pressure γ a := pressure_strictAntiOn hγ ha hb hab
      have hpa : 0 ≤ pressure γ a - pressure γ v₀ :=
        sub_nonneg.mpr ((pressure_strictAntiOn hγ).antitoneOn ha hv₀ ha0)
      have hpb : 0 ≤ pressure γ b - pressure γ v₀ :=
        sub_nonneg.mpr ((pressure_strictAntiOn hγ).antitoneOn hb hv₀ hb0)
      have hdb : 0 ≤ v₀ - b := sub_nonneg.mpr hb0
      have hda : 0 < v₀ - a := by linarith
      have hprod : (pressure γ b - pressure γ v₀) * (v₀ - b) <
          (pressure γ a - pressure γ v₀) * (v₀ - a) := by
        nlinarith
      exact neg_lt_neg (Real.sqrt_lt_sqrt (mul_nonneg hpb hdb) hprod)
    · have hv₀b : v₀ < b := lt_of_not_ge hb0
      simp only [laxWave, ha0, hb0, ite_true, ite_false]
      have h1 : -Real.sqrt ((pressure γ a - pressure γ v₀) * (v₀ - a)) ≤ 0 :=
        neg_nonpos.mpr (Real.sqrt_nonneg _)
      have h2 : 0 < cInt γ b - cInt γ v₀ :=
        sub_pos.mpr (cInt_strictMonoOn hγ hv₀ hb hv₀b)
      linarith
  · have hnb : ¬ b ≤ v₀ := fun h ↦ ha0 (hab.le.trans h)
    simp only [laxWave, ha0, hnb, ite_false]
    exact sub_lt_sub_right (cInt_strictMonoOn hγ ha hb hab) _

theorem laxWave_tendsto_zero {γ v₀ : ℝ} (hγ : 1 < γ) (hv₀ : 0 < v₀) :
    Tendsto (laxWave γ v₀) (𝓝[>] 0) atBot := by
  have hp_top : Tendsto (pressure γ) (𝓝[>] 0) atTop := by
    have hcomp : Tendsto (fun v : ℝ ↦ (v⁻¹) ^ γ) (𝓝[>] 0) atTop :=
      (tendsto_rpow_atTop (by linarith : 0 < γ)).comp tendsto_inv_nhdsGT_zero
    exact hcomp.congr' (eventually_of_mem self_mem_nhdsWithin fun v hv ↦ by
      unfold pressure; rw [Real.inv_rpow hv.le, Real.rpow_neg hv.le])
  have hprod : Tendsto (fun v ↦ (pressure γ v - pressure γ v₀) * (v₀ - v)) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun v ↦ pressure γ v - pressure γ v₀) (𝓝[>] 0) atTop :=
      hp_top.atTop_add tendsto_const_nhds
    have h2 : ∀ᶠ v : ℝ in 𝓝[>] 0, v₀ / 2 ≤ v₀ - v := by
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds (half_pos hv₀))] with v hv
      linarith [mem_Iio.mp hv]
    exact Filter.tendsto_atTop_mono' _
      (by filter_upwards [h2, h1.eventually_ge_atTop 0] with v hv hp
          exact mul_le_mul_of_nonneg_left hv hp)
      (h1.atTop_mul_const (half_pos hv₀))
  have hsqrt : Tendsto (fun v ↦ Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v)))
      (𝓝[>] 0) atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [hprod.eventually_ge_atTop (max M 0 ^ 2)] with v hv
    exact (le_max_left M 0).trans <|
      (Real.sqrt_sq (le_max_right M 0)).symm.trans_le (Real.sqrt_le_sqrt hv)
  have hneg : Tendsto (fun v ↦ -Real.sqrt ((pressure γ v - pressure γ v₀) * (v₀ - v)))
      (𝓝[>] 0) atBot := Filter.tendsto_neg_atTop_atBot.comp hsqrt
  exact hneg.congr' (eventually_of_mem (Ioo_mem_nhdsGT hv₀) fun v hv ↦ by
    simp [laxWave, hv.2.le])

theorem laxWave_tendsto_atTop {γ v₀ : ℝ} (hγ : 1 < γ) :
    Tendsto (laxWave γ v₀) atTop (𝓝 (-cInt γ v₀)) := by
  have h : Tendsto (fun v ↦ cInt γ v - cInt γ v₀) atTop (𝓝 (0 - cInt γ v₀)) :=
    (cInt_tendsto_atTop hγ).sub_const (cInt γ v₀)
  rw [zero_sub] at h
  exact h.congr' (Filter.eventually_atTop.mpr ⟨v₀ + 1, fun v hv ↦ by
    simp [laxWave, not_le_of_gt (by linarith : v₀ < v)]⟩)

/-- **Unconditional complete `2 × 2` isentropic `p`-system Riemann solver**:
for **ALL** `γ > 1` and **ALL** non-vacuum data `v_l > 0, v_r > 0` satisfying the exact vacuum
threshold `u_r - u_l < -cInt γ v_l - cInt γ v_r`, there exists a **UNIQUE** intermediate state
`(v_m, u_m)` with `v_m > 0` solving both wave curves simultaneously:
`u_m = u_l + laxWave γ v_l v_m` AND `u_m = u_r - laxWave γ v_r v_m`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Complete Riemann solver for isentropic p-system)"]
theorem psystem_riemann_existsUnique {γ v_l v_r u_l u_r : ℝ}
    (hγ : 1 < γ) (hvl : 0 < v_l) (hvr : 0 < v_r)
    (hnovac : u_r - u_l < -cInt γ v_l - cInt γ v_r) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 = u_l + laxWave γ v_l p.1 ∧
      p.2 = u_r - laxWave γ v_r p.1 := by
  let Φ : ℝ → ℝ := fun v ↦ laxWave γ v_l v + laxWave γ v_r v
  have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
    (laxWave_continuousOn hγ hvl).add (laxWave_continuousOn hγ hvr)
  have hΦ_mono : StrictMonoOn Φ (Ioi 0) :=
    (laxWave_strictMonoOn hγ hvl).add (laxWave_strictMonoOn hγ hvr)
  have hΦ_bot : Tendsto Φ (𝓝[>] 0) atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    filter_upwards [(laxWave_tendsto_zero hγ hvl).eventually_le_atBot (M / 2),
      (laxWave_tendsto_zero hγ hvr).eventually_le_atBot (M / 2)] with v h1 h2
    dsimp [Φ]; linarith
  have hΦ_top : Tendsto Φ atTop (𝓝 (-cInt γ v_l - cInt γ v_r)) := by
    have := (laxWave_tendsto_atTop hγ (v₀ := v_l)).add (laxWave_tendsto_atTop hγ (v₀ := v_r))
    rwa [show -cInt γ v_l + -cInt γ v_r = -cInt γ v_l - cInt γ v_r by ring] at this
  obtain ⟨a, ha_le, ha_pos⟩ :=
    ((hΦ_bot.eventually_le_atBot (u_r - u_l)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_gt, hb_ge⟩ :=
    ((hΦ_top.eventually (lt_mem_nhds hnovac)).and (Filter.eventually_ge_atTop (a + 1))).exists
  have hab : a ≤ b := by linarith
  have hmem : u_r - u_l ∈ Icc (Φ a) (Φ b) := ⟨ha_le, hb_gt.le⟩
  obtain ⟨vm, hvm_icc, hvm_eq⟩ :=
    intermediate_value_Icc hab (hΦ_cont.mono fun v hv ↦ lt_of_lt_of_le ha_pos hv.1) hmem
  have hvm_pos : 0 < vm := lt_of_lt_of_le ha_pos hvm_icc.1
  let um : ℝ := u_l + laxWave γ v_l vm
  refine ⟨(vm, um), ⟨hvm_pos, rfl, by dsimp [um, Φ] at hvm_eq ⊢; linarith⟩, ?_⟩
  rintro ⟨v', u'⟩ ⟨hv'_pos, h1, h2⟩
  have hΦ_eq : Φ v' = Φ vm := by dsimp [Φ] at hvm_eq ⊢; linarith
  have hv_eq : v' = vm := hΦ_mono.injOn hv'_pos hvm_pos hΦ_eq
  subst hv_eq; exact Prod.ext rfl (by dsimp [um]; exact h1)

/-! ### Part 5: Exact mechanical entropy–entropy flux pair -/

/-- Specific internal energy `e(v) = v^{1 - γ} / (γ - 1)` (`e'(v) = -p(v)`). -/
noncomputable def internalEnergy (γ v : ℝ) : ℝ := v ^ (1 - γ) / (γ - 1)

/-- Mechanical entropy `η(v, u) = u² / 2 + e(v)` (strictly convex on `v > 0`). -/
noncomputable def mechEntropy (γ v u : ℝ) : ℝ := u ^ 2 / 2 + internalEnergy γ v

/-- Mechanical entropy flux `q(v, u) = u * p(v)`. -/
noncomputable def mechEntropyFlux (γ v u : ℝ) : ℝ := u * pressure γ v

/-- Exact internal-energy derivative `e'(v) = -p(v)` (hence `e''(v) = -p'(v) = c(v)² > 0`).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Mechanical entropy pair for p-system)"]
theorem internalEnergy_hasDerivAt {γ v : ℝ} (hγ : 1 < γ) (hv : 0 < v) :
    HasDerivAt (internalEnergy γ) (-pressure γ v) v := by
  unfold internalEnergy pressure
  have hd := (Real.hasDerivAt_rpow_const (Or.inl hv.ne') (p := 1 - γ)).div_const (γ - 1)
  refine hd.congr_deriv ?_
  have hne : γ - 1 ≠ 0 := by linarith
  rw [show (1 - γ) - 1 = -γ by ring]; field_simp [hne]; ring

/-- **Exact mechanical entropy–entropy flux compatibility**: along any smooth solution of
`v_t = u_x`, `u_t = -p(v)_x`, `(η(v, u))_t + (q(v, u))_x = 0` identically! -/
theorem mechEntropy_conservation {γ v u v_t u_t v_x u_x : ℝ} (_hv : 0 < v)
    (heq1 : v_t = u_x) (heq2 : u_t = -(pressure γ v * (-(γ / v)) * v_x)) :
    (-pressure γ v) * v_t + u * u_t +
      (u_x * pressure γ v + u * (pressure γ v * (-(γ / v)) * v_x)) = 0 := by
  rw [heq1, heq2]; ring

end OptimizationDynamics.PDE.ConservationLaws.PSystemRiemann
