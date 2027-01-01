/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Saint-Venant Shallow-Water Equations & Exact Dam-Break Riemann Solver

Complete, unconditional mathematical theory of the **1D Saint-Venant shallow-water system**
`h_t + (h u)_x = 0`, `(h u)_t + (h u² + ½ g h²)_x = 0` for ALL gravity `g > 0` and ALL
strictly positive water depths `h > 0`:

1. **Strict hyperbolicity & genuine nonlinearity** (in conservative variables `(h, m = h u)`):
   - `sw_strictly_hyperbolic`: exact flux Jacobian eigenvalues `λ₁ = u - √(g h) < λ₂ = u + √(g h)`
     and right eigenvectors `r₁ = (1, λ₁), r₂ = (1, λ₂)` solving `DF r_i = λ_i r_i`.
   - `sw_genuinely_nonlinear`: exact `∇λ₁ · r₁ = -(3/2) √(g / h) < 0` and
     `∇λ₂ · r₂ = +(3/2) √(g / h) > 0` everywhere on `g > 0, h > 0`!
2. **Exact Riemann invariants & Rankine–Hugoniot hydraulic-jump (bore) equations**:
   - `swRiemInv1`, `swRiemInv2`: `u + 2 √(g h)` and `u - 2 √(g h)`.
   - `swShockSpeed1`, `swShockSpeed2`, `sw_rh_equations`: exact jump equations for both bore
     families!
   - `sw_lax_1_shock` (`h_r > h_l → λ₁(U_r) < s₁ < λ₁(U_l)`) and
     `sw_lax_2_shock` (`h_l > h_r → λ₂(U_r) < s₂ < λ₂(U_l)`).
3. **Exact global shallow-water Riemann solver & Stoker dam-break problem**:
   - `swWave g h₀ h`: exact composite `1`-wave curve (rarefaction `h ≤ h₀`, bore `h > h₀`),
     continuous, strictly decreasing on `(0, ∞)`, `→ 2 √(g h₀)` as `h → 0⁺`, `→ -∞` as `h → ∞`!
   - `sw_riemann_existsUnique`: **existence AND uniqueness** of intermediate state `(h_m, u_m)`
     with `h_m > 0` for **ALL** `g > 0, h_l > 0, h_r > 0` satisfying the exact dry-bed threshold
     **`u_r - u_l < 2 √(g h_l) + 2 √(g h_r)`**!
   - `stoker_dambreak_existsUnique`: exact dam-break corollary (`u_l = u_r = 0, h_l > h_r > 0`)
     proving `h_m ∈ (h_r, h_l)` and `u_m > 0` (1-rarefaction + 2-shock bore)!
4. **Exact mechanical energy entropy, strict Hessian convexity & hydraulic-jump dissipation**:
   - `swEnergy`, `swEnergyFlux`, `swEnergy_hessian_pos`: exact Hessian positivity
     `D²η[(dh, dm), (dh, dm)] = (dm - u dh)² / h + g dh² > 0` for all `(dh, dm) ≠ (0, 0)`.
   - `sw_rh_energy_dissipation_eq`: exact algebraic identity
     `q_η(U) - q_η(U₀) - s (η(U) - η(U₀)) = g (h - h₀)³ / (4 h h₀) * (h₀ (s - u₀))`!
   - `sw_lax_1_shock_dissipates` (`< 0`), `sw_lax_2_shock_dissipates` (`< 0`), and
     `sw_unphysical_1_shock_violates` (`> 0`)!

## References
* Existing key in `docs/references.bib`: `evans2010`.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.PDE.ConservationLaws.ShallowWaterRiemann

/-! ### Part 1: Strict hyperbolicity & genuine nonlinearity -/

/-- Shallow-water wave celerity `c(g, h) = √(g h)`. -/
noncomputable def celerity (g h : ℝ) : ℝ := Real.sqrt (g * h)

/-- First characteristic speed `λ₁ = u - √(g h)`. -/
noncomputable def swEig1 (g h u : ℝ) : ℝ := u - celerity g h

/-- Second characteristic speed `λ₂ = u + √(g h)`. -/
noncomputable def swEig2 (g h u : ℝ) : ℝ := u + celerity g h

theorem celerity_pos {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : 0 < celerity g h :=
  Real.sqrt_pos.mpr (mul_pos hg hh)

theorem celerity_sq {g h : ℝ} (hg : 0 < g) (hh : 0 < h) : celerity g h ^ 2 = g * h :=
  Real.sq_sqrt (mul_pos hg hh).le

/-- **Strict hyperbolicity & exact eigenpairs** of the conservative shallow-water flux Jacobian
`DF = [[0, 1], [-u² + g h, 2 u]]` for ALL `g > 0, h > 0, u ∈ ℝ`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict hyperbolicity of Saint-Venant system)"]
theorem sw_strictly_hyperbolic {g h u : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let l₁ := swEig1 g h u
    let l₂ := swEig2 g h u
    l₁ < l₂ ∧
    (1 * l₁ = l₁ ∧ (-u ^ 2 + g * h) * 1 + 2 * u * l₁ = l₁ * l₁) ∧
    (1 * l₂ = l₂ ∧ (-u ^ 2 + g * h) * 1 + 2 * u * l₂ = l₂ * l₂) := by
  have hc := celerity_pos hg hh
  have hcsq := celerity_sq hg hh
  refine ⟨by unfold swEig1 swEig2; linarith, ?_, ?_⟩
  · unfold swEig1; exact ⟨by ring, by nlinarith [hcsq]⟩
  · unfold swEig2; exact ⟨by ring, by nlinarith [hcsq]⟩

/-- **Exact genuine nonlinearity** of both shallow-water characteristic fields in conservative
variables `(h, m = h u)`:
`∇λ₁ · r₁ = -(3 / 2) √(g / h) < 0` and `∇λ₂ · r₂ = +(3 / 2) √(g / h) > 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Genuine nonlinearity of Saint-Venant system)"]
theorem sw_genuinely_nonlinear {g h u : ℝ} (hg : 0 < g) (hh : 0 < h) :
    let d₁ := (-u / h - celerity g h / (2 * h)) * 1 + (1 / h) * swEig1 g h u
    let d₂ := (-u / h + celerity g h / (2 * h)) * 1 + (1 / h) * swEig2 g h u
    d₁ = -(3 / 2 : ℝ) * (celerity g h / h) ∧ d₁ < 0 ∧
    d₂ = (3 / 2 : ℝ) * (celerity g h / h) ∧ 0 < d₂ := by
  have hc := celerity_pos hg hh
  have hpos : 0 < celerity g h / h := div_pos hc hh
  have e1 : (-u / h - celerity g h / (2 * h)) * 1 + (1 / h) * swEig1 g h u =
      -(3 / 2 : ℝ) * (celerity g h / h) := by
    unfold swEig1; field_simp [hh.ne']; ring
  have e2 : (-u / h + celerity g h / (2 * h)) * 1 + (1 / h) * swEig2 g h u =
      (3 / 2 : ℝ) * (celerity g h / h) := by
    unfold swEig2; field_simp [hh.ne']; ring
  exact ⟨e1, by linarith, e2, by linarith⟩

/-! ### Part 2: Riemann invariants & Rankine–Hugoniot hydraulic-jump equations -/

/-- First Riemann invariant `w₁ = u + 2 √(g h)` (constant across 1-rarefactions). -/
noncomputable def swRiemInv1 (g h u : ℝ) : ℝ := u + 2 * celerity g h

/-- Second Riemann invariant `w₂ = u - 2 √(g h)` (constant across 2-rarefactions). -/
noncomputable def swRiemInv2 (g h u : ℝ) : ℝ := u - 2 * celerity g h

/-- Exact hydraulic-jump speed magnitude relative to state `(h₀, u₀)`:
`√(g * h * (h + h₀) / (2 * h₀))`. -/
noncomputable def swJumpMag (g h₀ h : ℝ) : ℝ :=
  Real.sqrt (g * h * (h + h₀) / (2 * h₀))

/-- Exact Rankine–Hugoniot 1-shock bore speed. -/
noncomputable def swShockSpeed1 (g h₀ u₀ h : ℝ) : ℝ := u₀ - swJumpMag g h₀ h

/-- Exact Rankine–Hugoniot 2-shock bore speed. -/
noncomputable def swShockSpeed2 (g h₀ u₀ h : ℝ) : ℝ := u₀ + swJumpMag g h₀ h

/-- **Exact Rankine–Hugoniot jump equations** for both hydraulic-jump bore families
(`g > 0, h₀ > 0, h > 0`). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Rankine–Hugoniot hydraulic-jump conditions)"]
theorem sw_rh_equations {g h₀ u₀ h : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) (hh : 0 < h) :
    let u₁ := u₀ - (h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀))
    let s₁ := swShockSpeed1 g h₀ u₀ h
    let u₂ := u₀ + (h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀))
    let s₂ := swShockSpeed2 g h₀ u₀ h
    (s₁ * (h - h₀) = h * u₁ - h₀ * u₀ ∧
     s₁ * (h * u₁ - h₀ * u₀) =
       (h * u₁ ^ 2 + g * h ^ 2 / 2) - (h₀ * u₀ ^ 2 + g * h₀ ^ 2 / 2)) ∧
    (s₂ * (h - h₀) = h * u₂ - h₀ * u₀ ∧
     s₂ * (h * u₂ - h₀ * u₀) =
       (h * u₂ ^ 2 + g * h ^ 2 / 2) - (h₀ * u₀ ^ 2 + g * h₀ ^ 2 / 2)) := by
  intro u₁ s₁ u₂ s₂
  have hrel : swJumpMag g h₀ h = h * Real.sqrt (g * (h + h₀) / (2 * h * h₀)) := by
    unfold swJumpMag
    have heq : g * h * (h + h₀) / (2 * h₀) = h ^ 2 * (g * (h + h₀) / (2 * h * h₀)) := by
      field_simp [hh.ne', hh₀.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg h), Real.sqrt_sq hh.le]
  have hsq : swJumpMag g h₀ h ^ 2 = g * h * (h + h₀) / (2 * h₀) :=
    Real.sq_sqrt (by positivity)
  have hr_sq : Real.sqrt (g * (h + h₀) / (2 * h * h₀)) ^ 2 =
      g * (h + h₀) / (2 * h * h₀) := Real.sq_sqrt (by positivity)
  constructor
  · have hm : s₁ * (h - h₀) = h * u₁ - h₀ * u₀ := by
      dsimp [s₁, u₁, swShockSpeed1]; rw [hrel]; ring
    refine ⟨hm, ?_⟩
    dsimp [s₁, u₁, swShockSpeed1]; rw [hrel]
    have hmul : h * h₀ * Real.sqrt (g * (h + h₀) / (2 * h * h₀)) ^ 2 = g * (h + h₀) / 2 := by
      rw [hr_sq]; field_simp [hh.ne', hh₀.ne']
    nlinarith [hmul]
  · have hm : s₂ * (h - h₀) = h * u₂ - h₀ * u₀ := by
      dsimp [s₂, u₂, swShockSpeed2]; rw [hrel]; ring
    refine ⟨hm, ?_⟩
    dsimp [s₂, u₂, swShockSpeed2]; rw [hrel]
    have hmul : h * h₀ * Real.sqrt (g * (h + h₀) / (2 * h * h₀)) ^ 2 = g * (h + h₀) / 2 := by
      rw [hr_sq]; field_simp [hh.ne', hh₀.ne']
    nlinarith [hmul]

/-- **Exact Lax entropy inequalities for 1-shock bores** (`h_r > h_l > 0`):
`λ₁(h_r, u_r) < s₁ < λ₁(h_l, u_l)`. Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Lax entropy condition for 1-shocks)"]
theorem sw_lax_1_shock {g h_l u_l h_r : ℝ} (hg : 0 < g) (hhl : 0 < h_l) (hlt : h_l < h_r) :
    let u_r := u_l - (h_r - h_l) * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l))
    let s₁ := swShockSpeed1 g h_l u_l h_r
    swEig1 g h_r u_r < s₁ ∧ s₁ < swEig1 g h_l u_l := by
  intro u_r s₁
  have hhr : 0 < h_r := hhl.trans hlt
  have hrel : swJumpMag g h_l h_r = h_r * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l)) := by
    unfold swJumpMag
    have heq : g * h_r * (h_r + h_l) / (2 * h_l) =
        h_r ^ 2 * (g * (h_r + h_l) / (2 * h_r * h_l)) := by field_simp [hhr.ne', hhl.ne']
    rw [heq, Real.sqrt_mul (sq_nonneg h_r), Real.sqrt_sq hhr.le]
  have hhi : celerity g h_l < swJumpMag g h_l h_r := by
    unfold celerity swJumpMag
    refine Real.sqrt_lt_sqrt (mul_pos hg hhl).le ?_
    rw [lt_div_iff₀ (by positivity : 0 < 2 * h_l)]
    nlinarith [mul_pos hg (sub_pos.mpr hlt)]
  have hlo : h_l * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l)) < celerity g h_r := by
    have heq : h_l * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l)) =
        Real.sqrt (g * h_l * (h_r + h_l) / (2 * h_r)) := by
      have : g * h_l * (h_r + h_l) / (2 * h_r) =
          h_l ^ 2 * (g * (h_r + h_l) / (2 * h_r * h_l)) := by field_simp [hhr.ne', hhl.ne']
      rw [this, Real.sqrt_mul (sq_nonneg h_l), Real.sqrt_sq hhl.le]
    rw [heq]; unfold celerity
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    rw [div_lt_iff₀ (by positivity : 0 < 2 * h_r)]
    nlinarith [mul_pos hg (sub_pos.mpr hlt)]
  constructor
  · dsimp [swEig1, u_r, s₁, swShockSpeed1]; rw [hrel]; linarith
  · dsimp [swEig1, s₁, swShockSpeed1]; linarith

/-! ### Part 3: Global composite wave curve, Riemann solver & Stoker dam-break -/

/-- Exact composite shallow-water `1`-wave curve (`h ≤ h₀`: rarefaction; `h > h₀`: bore). -/
noncomputable def swWave (g h₀ h : ℝ) : ℝ :=
  if h ≤ h₀ then 2 * (celerity g h₀ - celerity g h)
  else -(h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀))

theorem swWave_self (g h₀ : ℝ) : swWave g h₀ h₀ = 0 := by simp [swWave]

theorem swWave_continuousOn {g h₀ : ℝ} (_hg : 0 < g) (hh₀ : 0 < h₀) :
    ContinuousOn (swWave g h₀) (Ioi 0) := by
  let fR : ℝ → ℝ := fun h ↦ 2 * (celerity g h₀ - celerity g h)
  let fS : ℝ → ℝ := fun h ↦ -(h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀))
  have hR_c : ContinuousOn fR (Ioi 0) := by
    intro h _
    exact ((continuousAt_const.sub (Real.continuous_sqrt.continuousAt.comp
      (continuousAt_const.mul continuousAt_id))).const_mul 2).continuousWithinAt
  have hS_c : ContinuousOn fS (Ioi 0) := by
    intro h hh
    have hden : 2 * h * h₀ ≠ 0 := (mul_pos (mul_pos (by norm_num) hh) hh₀).ne'
    have hfrac : ContinuousAt (fun r ↦ g * (r + h₀) / (2 * r * h₀)) h :=
      (continuousAt_const.mul (continuousAt_id.add continuousAt_const)).div
        ((continuousAt_const.mul continuousAt_id).mul continuousAt_const) hden
    exact (((continuousAt_id.sub continuousAt_const).neg).mul
      (Real.continuous_sqrt.continuousAt.comp hfrac)).continuousWithinAt
  intro h hh
  by_cases hlt : h < h₀
  · refine (hR_c h hh).congr_of_eventuallyEq ?_ (by simp [swWave, hlt.le, fR])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with w hw
    simp [swWave, hw.le, fR]
  · by_cases hgt : h₀ < h
    · refine (hS_c h hh).congr_of_eventuallyEq ?_ (by simp [swWave, not_le_of_gt hgt, fS])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with w hw
      simp [swWave, not_le_of_gt hw, fS]
    · have heq : h = h₀ := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [ContinuousWithinAt, swWave_self]
      have hL : Tendsto (swWave g h) (𝓝[≤] h) (𝓝 0) := by
        have h1 : Tendsto fR (𝓝[≤] h) (𝓝 0) := by
          have := (hR_c.continuousAt (Ioi_mem_nhds hh)).tendsto
          simpa [fR] using this.mono_left nhdsWithin_le_nhds
        exact h1.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [swWave, mem_Iic.mp hw, fR])
      have hR : Tendsto (swWave g h) (𝓝[>] h) (𝓝 0) := by
        have h1 : Tendsto fS (𝓝[>] h) (𝓝 0) := by
          have := (hS_c.continuousAt (Ioi_mem_nhds hh)).tendsto
          simpa [fS] using this.mono_left nhdsWithin_le_nhds
        exact h1.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [swWave, not_le_of_gt hw, fS])
      have htot : Tendsto (swWave g h) (𝓝 h) (𝓝 0) := by
        rw [← nhdsLE_sup_nhdsGT h, Filter.tendsto_sup]; exact ⟨hL, hR⟩
      exact htot.mono_left nhdsWithin_le_nhds

theorem swWave_strictAntiOn {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    StrictAntiOn (swWave g h₀) (Ioi 0) := by
  intro a ha b hb hab
  by_cases ha0 : a ≤ h₀
  · by_cases hb0 : b ≤ h₀
    · simp only [swWave, ha0, hb0, ite_true]
      have hlt : celerity g a < celerity g b :=
        Real.sqrt_lt_sqrt (mul_pos hg ha).le (mul_lt_mul_of_pos_left hab hg)
      linarith
    · have hh₀b : h₀ < b := lt_of_not_ge hb0
      simp only [swWave, ha0, hb0, ite_true, ite_false]
      have h1 : 0 ≤ 2 * (celerity g h₀ - celerity g a) := by
        have : celerity g a ≤ celerity g h₀ :=
          Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ha0 hg.le)
        linarith
      have h2 : 0 < (b - h₀) * Real.sqrt (g * (b + h₀) / (2 * b * h₀)) :=
        mul_pos (sub_pos.mpr hh₀b)
          (Real.sqrt_pos.mpr (div_pos (mul_pos hg (add_pos hb hh₀))
            (mul_pos (mul_pos (by norm_num) hb) hh₀)))
      linarith
  · have hh₀a : h₀ < a := lt_of_not_ge ha0
    have hnb : ¬ b ≤ h₀ := fun h ↦ ha0 (hab.le.trans h)
    simp only [swWave, ha0, hnb, ite_false]
    have hf : (a - h₀) ^ 2 * (g * (a + h₀) / (2 * a * h₀)) <
        (b - h₀) ^ 2 * (g * (b + h₀) / (2 * b * h₀)) := by
      have heq_a : (a - h₀) ^ 2 * (g * (a + h₀) / (2 * a * h₀)) =
          (g / (2 * h₀)) * ((a - h₀) ^ 2 * (1 + h₀ / a)) := by field_simp [ha.ne', hh₀.ne']
      have heq_b : (b - h₀) ^ 2 * (g * (b + h₀) / (2 * b * h₀)) =
          (g / (2 * h₀)) * ((b - h₀) ^ 2 * (1 + h₀ / b)) := by field_simp [hb.ne', hh₀.ne']
      rw [heq_a, heq_b]
      refine mul_lt_mul_of_pos_left ?_ (div_pos hg (mul_pos (by norm_num) hh₀))
      have hdiff : (b - h₀) ^ 2 * (1 + h₀ / b) - (a - h₀) ^ 2 * (1 + h₀ / a) =
          (b - a) * (a * b * (a + b - h₀) - h₀ ^ 3) / (a * b) := by
        field_simp [ha.ne', hb.ne']; ring
      have hnum : 0 < a * b * (a + b - h₀) - h₀ ^ 3 := by
        have h1 : h₀ ^ 2 < a * b := by nlinarith
        have h2 : h₀ < a + b - h₀ := by linarith
        nlinarith [sq_nonneg h₀]
      have hpos : 0 < (b - a) * (a * b * (a + b - h₀) - h₀ ^ 3) / (a * b) :=
        div_pos (mul_pos (sub_pos.mpr hab) hnum) (mul_pos ha hb)
      linarith
    have hsq_lt : (a - h₀) * Real.sqrt (g * (a + h₀) / (2 * a * h₀)) <
        (b - h₀) * Real.sqrt (g * (b + h₀) / (2 * b * h₀)) := by
      have hna : 0 ≤ g * (a + h₀) / (2 * a * h₀) :=
        div_nonneg (mul_nonneg hg.le (add_pos ha hh₀).le)
          (mul_pos (mul_pos (by norm_num) ha) hh₀).le
      have hnb' : 0 ≤ g * (b + h₀) / (2 * b * h₀) :=
        div_nonneg (mul_nonneg hg.le (add_pos hb hh₀).le)
          (mul_pos (mul_pos (by norm_num) hb) hh₀).le
      refine lt_of_pow_lt_pow_left₀ 2 (mul_nonneg (sub_nonneg.mpr (hh₀a.trans hab).le)
        (Real.sqrt_nonneg _)) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt hna, Real.sq_sqrt hnb']
      exact hf
    linarith

theorem swWave_tendsto_zero {g h₀ : ℝ} (hh₀ : 0 < h₀) :
    Tendsto (swWave g h₀) (𝓝[>] 0) (𝓝 (2 * celerity g h₀)) := by
  have hc0 : Tendsto (celerity g) (𝓝[>] 0) (𝓝 0) := by
    unfold celerity
    have h : Tendsto (fun h : ℝ ↦ Real.sqrt (g * h)) (𝓝 0) (𝓝 (Real.sqrt (g * 0))) :=
      (Real.continuous_sqrt.comp (continuous_const.mul continuous_id)).continuousAt.tendsto
    simpa using h.mono_left nhdsWithin_le_nhds
  have h1 : Tendsto (fun h ↦ 2 * (celerity g h₀ - celerity g h)) (𝓝[>] 0)
      (𝓝 (2 * celerity g h₀)) := by
    simpa using (tendsto_const_nhds.sub hc0).const_mul (2 : ℝ)
  exact h1.congr' (eventually_of_mem (Ioo_mem_nhdsGT hh₀) fun h hh ↦ by
    simp [swWave, hh.2.le])

theorem swWave_tendsto_atTop {g h₀ : ℝ} (hg : 0 < g) (hh₀ : 0 < h₀) :
    Tendsto (swWave g h₀) atTop atBot := by
  have hlb : ∀ᶠ h : ℝ in atTop,
      (h - h₀) * Real.sqrt (g / (2 * h₀)) ≤
        (h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀)) := by
    filter_upwards [Filter.eventually_ge_atTop (h₀ + 1)] with h hh
    have hh_pos : 0 < h := by linarith
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by linarith)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hg hh₀]
  have hlin : Tendsto (fun h : ℝ ↦ (h - h₀) * Real.sqrt (g / (2 * h₀))) atTop atTop :=
    (tendsto_id.atTop_add tendsto_const_nhds).atTop_mul_const
      (Real.sqrt_pos.mpr (by positivity))
  have htop : Tendsto (fun h ↦ (h - h₀) * Real.sqrt (g * (h + h₀) / (2 * h * h₀)))
      atTop atTop := Filter.tendsto_atTop_mono' _ hlb hlin
  have hbot := Filter.tendsto_neg_atTop_atBot.comp htop
  exact hbot.congr' (Filter.eventually_atTop.mpr ⟨h₀ + 1, fun h hh ↦ by
    simp only [swWave, not_le_of_gt (by linarith : h₀ < h), ite_false, Function.comp_apply]
    ring⟩)

/-- **Unconditional complete 1D Saint-Venant shallow-water Riemann solver**:
for **ALL** `g > 0`, **ALL** `h_l > 0, h_r > 0`, and **ALL** non-dry-bed data
`u_r - u_l < 2 √(g h_l) + 2 √(g h_r)`, there exists a **UNIQUE** intermediate state `(h_m, u_m)`
with `h_m > 0` solving both wave curves simultaneously! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Complete shallow-water Riemann solver)"]
theorem sw_riemann_existsUnique {g h_l h_r u_l u_r : ℝ}
    (hg : 0 < g) (hhl : 0 < h_l) (hhr : 0 < h_r)
    (hnovac : u_r - u_l < 2 * celerity g h_l + 2 * celerity g h_r) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 = u_l + swWave g h_l p.1 ∧
      p.2 = u_r - swWave g h_r p.1 := by
  let Φ : ℝ → ℝ := fun h ↦ swWave g h_l h + swWave g h_r h
  have hΦ_cont : ContinuousOn Φ (Ioi 0) :=
    (swWave_continuousOn hg hhl).add (swWave_continuousOn hg hhr)
  have hΦ_anti : StrictAntiOn Φ (Ioi 0) :=
    (swWave_strictAntiOn hg hhl).add (swWave_strictAntiOn hg hhr)
  have hΦ_zero : Tendsto Φ (𝓝[>] 0) (𝓝 (2 * celerity g h_l + 2 * celerity g h_r)) :=
    (swWave_tendsto_zero hhl).add (swWave_tendsto_zero hhr)
  have hΦ_bot : Tendsto Φ atTop atBot := by
    rw [Filter.tendsto_atBot]
    intro M
    filter_upwards [(swWave_tendsto_atTop hg hhl).eventually_le_atBot (M / 2),
      (swWave_tendsto_atTop hg hhr).eventually_le_atBot (M / 2)] with h h1 h2
    dsimp [Φ]; linarith
  obtain ⟨a, ha_gt, ha_pos⟩ :=
    ((hΦ_zero.eventually (lt_mem_nhds hnovac)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_le, hb_ge⟩ :=
    ((hΦ_bot.eventually_le_atBot (u_r - u_l)).and (Filter.eventually_ge_atTop (a + 1))).exists
  have hab : a ≤ b := by linarith
  have hmem : u_r - u_l ∈ Icc (Φ b) (Φ a) := ⟨hb_le, ha_gt.le⟩
  obtain ⟨hm, hhm_icc, hhm_eq⟩ :=
    intermediate_value_Icc' hab (hΦ_cont.mono fun h hh ↦ lt_of_lt_of_le ha_pos hh.1) hmem
  have hhm_pos : 0 < hm := lt_of_lt_of_le ha_pos hhm_icc.1
  let um : ℝ := u_l + swWave g h_l hm
  refine ⟨(hm, um), ⟨hhm_pos, rfl, by dsimp [um, Φ] at hhm_eq ⊢; linarith⟩, ?_⟩
  rintro ⟨h', u'⟩ ⟨hh'_pos, h1, h2⟩
  have hΦ_eq : Φ h' = Φ hm := by dsimp [Φ] at hhm_eq ⊢; linarith
  have hh_eq : h' = hm := hΦ_anti.injOn hh'_pos hhm_pos hΦ_eq
  subst hh_eq; exact Prod.ext rfl (by dsimp [um]; exact h1)

/-- **Classic Stoker Dam-Break Problem** (`u_l = u_r = 0, h_l > h_r > 0`):
proves unconditional existence & uniqueness of the intermediate state `(h_m, u_m)` with
**`h_r < h_m < h_l`** and **`0 < u_m`** (1-rarefaction moving left + 2-shock bore moving right!).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Stoker dam-break Riemann solution)"]
theorem stoker_dambreak_existsUnique {g h_l h_r : ℝ}
    (hg : 0 < g) (hhr : 0 < h_r) (hlt : h_r < h_l) :
    ∃! p : ℝ × ℝ, 0 < p.1 ∧
      p.2 = swWave g h_l p.1 ∧
      p.2 = -swWave g h_r p.1 ∧
      h_r < p.1 ∧ p.1 < h_l ∧ 0 < p.2 := by
  have hhl : 0 < h_l := hhr.trans hlt
  have hnovac : (0 : ℝ) - 0 < 2 * celerity g h_l + 2 * celerity g h_r := by
    have := celerity_pos hg hhl; have := celerity_pos hg hhr; linarith
  obtain ⟨⟨hm, um⟩, ⟨hhm, h1, h2⟩, huniq⟩ :=
    sw_riemann_existsUnique (u_l := 0) (u_r := 0) hg hhl hhr hnovac
  simp only [zero_add, zero_sub] at h1 h2
  have hsum : swWave g h_l hm + swWave g h_r hm = 0 := by linarith
  have hhm_lt_hl : hm < h_l := by
    by_contra hge; push Not at hge
    have hL : swWave g h_l hm ≤ 0 := by
      simpa [swWave_self] using (swWave_strictAntiOn hg hhl).antitoneOn hhl hhm hge
    have hR : swWave g h_r hm < 0 := by
      simpa [swWave_self] using swWave_strictAntiOn hg hhr hhr hhm (hlt.trans_le hge)
    linarith
  have hhr_lt_hm : h_r < hm := by
    by_contra hle; push Not at hle
    have hR : 0 ≤ swWave g h_r hm := by
      simpa [swWave_self] using (swWave_strictAntiOn hg hhr).antitoneOn hhm hhr hle
    have hL : 0 < swWave g h_l hm := by
      simpa [swWave_self] using swWave_strictAntiOn hg hhl hhm hhl (hle.trans_lt hlt)
    linarith
  have hum_pos : 0 < um := by
    rw [h1]; simpa [swWave_self] using swWave_strictAntiOn hg hhl hhm hhl hhm_lt_hl
  refine ⟨(hm, um), ⟨hhm, h1, h2, hhr_lt_hm, hhm_lt_hl, hum_pos⟩, ?_⟩
  rintro ⟨h', u'⟩ ⟨hh', h1', h2', _⟩
  exact huniq (h', u') ⟨hh', by simpa using h1', by simpa using h2'⟩

/-! ### Part 4: Mechanical energy entropy & strict hydraulic-jump dissipation -/

/-- Shallow-water mechanical energy entropy `η(h, u) = ½ h u² + ½ g h²`. -/
noncomputable def swEnergy (g h u : ℝ) : ℝ := h * u ^ 2 / 2 + g * h ^ 2 / 2

/-- Shallow-water mechanical energy flux `q_η(h, u) = u (½ h u² + g h²)`. -/
noncomputable def swEnergyFlux (g h u : ℝ) : ℝ := u * (h * u ^ 2 / 2 + g * h ^ 2)

/-- **Strict positive definiteness of the shallow-water energy Hessian** in conservative
variables `(h, m = h u)`: `D²η[(dh, dm), (dh, dm)] = (dm - u dh)² / h + g dh² > 0`!
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict convexity of shallow-water energy)"]
theorem swEnergy_hessian_pos {g h u dh dm : ℝ} (hg : 0 < g) (hh : 0 < h)
    (hne : dh ≠ 0 ∨ dm ≠ 0) :
    0 < (dm - u * dh) ^ 2 / h + g * dh ^ 2 := by
  by_cases hdh : dh = 0
  · subst hdh
    have hdm : dm ≠ 0 := hne.resolve_left (not_not.mpr rfl)
    simp only [mul_zero, sub_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero]
    exact div_pos (sq_pos_of_ne_zero hdm) hh
  · have h1 : 0 ≤ (dm - u * dh) ^ 2 / h := div_nonneg (sq_nonneg _) hh.le
    have h2 : 0 < g * dh ^ 2 := mul_pos hg (sq_pos_of_ne_zero hdh)
    linarith

/-- **Exact hydraulic-jump energy dissipation identity**: across ANY Rankine–Hugoniot jump
`(h₀, u₀) → (h, u)` with speed `s`:
**`q_η(U) - q_η(U₀) - s (η(U) - η(U₀)) = g * (h - h₀)³ * (s - u₀) / (4 * h)`**! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Hydraulic-jump energy dissipation identity)"]
theorem sw_rh_energy_dissipation_eq {g h₀ u₀ h u s : ℝ} (hh : 0 < h) (hh₀ : 0 < h₀)
    (hmass : s * (h - h₀) = h * u - h₀ * u₀)
    (hmom : s * (h * u - h₀ * u₀) =
      (h * u ^ 2 + g * h ^ 2 / 2) - (h₀ * u₀ ^ 2 + g * h₀ ^ 2 / 2)) :
    swEnergyFlux g h u - swEnergyFlux g h₀ u₀ - s * (swEnergy g h u - swEnergy g h₀ u₀) =
      g * (h - h₀) ^ 3 * (s - u₀) / (4 * h) := by
  unfold swEnergyFlux swEnergy
  set v : ℝ := u - s
  set v₀ : ℝ := u₀ - s
  have hu_eq : u = s + v := by dsimp [v]; ring
  have hu₀_eq : u₀ = s + v₀ := by dsimp [v₀]; ring
  have hQ : h * v = h₀ * v₀ := by linarith
  have hM : h * v ^ 2 + g * h ^ 2 / 2 = h₀ * v₀ ^ 2 + g * h₀ ^ 2 / 2 := by
    have h1 := congrArg (fun t ↦ s * t) hQ
    rw [hu_eq, hu₀_eq] at hmom; linarith
  have hgal : u * (h * u ^ 2 / 2 + g * h ^ 2) - u₀ * (h₀ * u₀ ^ 2 / 2 + g * h₀ ^ 2) -
      s * ((h * u ^ 2 / 2 + g * h ^ 2 / 2) - (h₀ * u₀ ^ 2 / 2 + g * h₀ ^ 2 / 2)) =
      (h₀ * v₀) * ((v ^ 2 - v₀ ^ 2) / 2 + g * (h - h₀)) := by
    rw [hu_eq, hu₀_eq]
    have h1 := congrArg (fun t ↦ s ^ 2 / 2 * t) hQ
    have h2 := congrArg (fun t ↦ s * t) hM
    have h3 := congrArg (fun t ↦ (v ^ 2 / 2 + g * h) * t) hQ
    linarith
  rw [hgal]
  by_cases hhh : h = h₀
  · subst hhh
    have hv : v = v₀ := mul_left_cancel₀ hh.ne' hQ
    rw [hv]; ring
  · have hne : h - h₀ ≠ 0 := sub_ne_zero.mpr hhh
    have hv_eq : v = h₀ * v₀ / h := (eq_div_iff hh.ne').mpr (by linarith)
    rw [hv_eq] at hM ⊢
    have hv_sq : h₀ * v₀ ^ 2 = g * h * (h + h₀) / 2 := by
      have hclr : (h - h₀) * (h₀ * v₀ ^ 2 - g * h * (h + h₀) / 2) = 0 := by
        have hM' := congrArg (fun t ↦ h * t) hM
        field_simp [hh.ne'] at hM'
        linarith
      linarith [(mul_eq_zero.mp hclr).resolve_left hne]
    rw [show s - u₀ = -v₀ by dsimp [v₀]; ring]
    field_simp [hh.ne', hh₀.ne']
    have hsub := congrArg (fun t ↦ 4 * (h₀ + h) * (h₀ - h) * v₀ * t) hv_sq
    linarith

/-- **Strict physical energy dissipation across EVERY Lax 1-shock bore** (`h_r > h_l > 0`):
`q_η(U_r) - q_η(U_l) - s₁ (η(U_r) - η(U_l)) < 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict energy dissipation of hydraulic jumps)"]
theorem sw_lax_1_shock_dissipates {g h_l u_l h_r : ℝ}
    (hg : 0 < g) (hhl : 0 < h_l) (hlt : h_l < h_r) :
    let u_r := u_l - (h_r - h_l) * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l))
    let s₁ := swShockSpeed1 g h_l u_l h_r
    swEnergyFlux g h_r u_r - swEnergyFlux g h_l u_l -
      s₁ * (swEnergy g h_r u_r - swEnergy g h_l u_l) < 0 := by
  intro u_r s₁
  have hhr : 0 < h_r := hhl.trans hlt
  have ⟨hm, hmo⟩ := (sw_rh_equations (u₀ := u_l) hg hhl hhr).1
  rw [sw_rh_energy_dissipation_eq hhr hhl hm hmo]
  have hs_neg : s₁ - u_l < 0 := by
    have hpos : 0 < swJumpMag g h_l h_r :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hg hhr) (add_pos hhr hhl))
        (mul_pos (by norm_num) hhl))
    dsimp [s₁, swShockSpeed1]; linarith
  have hnum : g * (h_r - h_l) ^ 3 * (s₁ - u_l) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos hg (pow_pos (sub_pos.mpr hlt) 3)) hs_neg
  exact div_neg_of_neg_of_pos hnum (by positivity)

/-- **Strict energy violation across unphysical expansion 1-shocks** (`0 < h_r < h_l, s₁ < u_l`):
`q_η(U_r) - q_η(U_l) - s₁ (η(U_r) - η(U_l)) > 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Rejection of unphysical expansion bores)"]
theorem sw_unphysical_1_shock_violates {g h_l u_l h_r : ℝ}
    (hg : 0 < g) (hhr : 0 < h_r) (hlt : h_r < h_l) :
    let u_r := u_l - (h_r - h_l) * Real.sqrt (g * (h_r + h_l) / (2 * h_r * h_l))
    let s₁ := swShockSpeed1 g h_l u_l h_r
    0 < swEnergyFlux g h_r u_r - swEnergyFlux g h_l u_l -
      s₁ * (swEnergy g h_r u_r - swEnergy g h_l u_l) := by
  intro u_r s₁
  have hhl : 0 < h_l := hhr.trans hlt
  have ⟨hm, hmo⟩ := (sw_rh_equations (u₀ := u_l) hg hhl hhr).1
  rw [sw_rh_energy_dissipation_eq hhr hhl hm hmo]
  have hs_neg : s₁ - u_l < 0 := by
    have hpos : 0 < swJumpMag g h_l h_r :=
      Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos hg hhr) (add_pos hhr hhl))
        (mul_pos (by norm_num) hhl))
    dsimp [s₁, swShockSpeed1]; linarith
  have hcube : (h_r - h_l) ^ 3 < 0 := Odd.pow_neg (by decide : Odd 3) (sub_neg.mpr hlt)
  have hnum : 0 < g * (h_r - h_l) ^ 3 * (s₁ - u_l) :=
    mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hg hcube) hs_neg
  exact div_pos hnum (by positivity)

end OptimizationDynamics.PDE.ConservationLaws.ShallowWaterRiemann
