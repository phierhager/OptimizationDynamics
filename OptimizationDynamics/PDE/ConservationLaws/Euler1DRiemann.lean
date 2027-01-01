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
# 1D Ideal-Gas Euler Equations & Exact Toro Riemann Solver

Complete, unconditional mathematical theory of the **`3 × 3` 1D compressible ideal-gas Euler
equations** (`ρ_t + (ρ u)_x = 0`, `(ρ u)_t + (ρ u² + p)_x = 0`, `E_t + (u (E + p))_x = 0`,
`E = ½ ρ u² + p / (γ - 1)`) for **ALL `γ > 1`, `ρ > 0`, `p > 0`**:

1. **Exact `3 × 3` primitive quasi-linear eigenstructure**:
   - `eulerSoundSpeed γ ρ p := √(γ * p / ρ)`, eigenvalues `λ₁ = u - c < λ₂ = u < λ₃ = u + c`,
     right eigenvectors `r₁ = (ρ, -c, γ p)`, `r₂ = (1, 0, 0)`, `r₃ = (ρ, c, γ p)`.
   - `euler_strictly_hyperbolic`: exact `A r_i = λ_i r_i` and `λ₁ < λ₂ < λ₃`.
   - `euler_field_classification`: exact **linear degeneracy** of the 2-contact field
     (`∇λ₂ · r₂ = 0`) and **genuine nonlinearity** of both acoustic fields
     (`∇λ₁ · r₁ = -((γ + 1) / 2) c < 0`, `∇λ₃ · r₃ = +((γ + 1) / 2) c > 0`)!
2. **Exact conservative Rankine–Hugoniot contact discontinuity**:
   - `euler_contact_rh`: `(ρ_L, u, p) → (ρ_R, u, p)` with speed `s = u` satisfies ALL 3
     conservative Euler jump equations (mass, momentum, total energy) for arbitrary `ρ_L, ρ_R`!
3. **Complete exact Toro (2009) pressure-equation Riemann solver (`∃! p* > 0`)**:
   - `eulerWave γ ρ_k p_k p`: exact composite wave curve (`p ≤ p_k`: isentropic rarefaction;
     `p > p_k`: Rankine–Hugoniot shock with `A_k = 2 / ((γ + 1) ρ_k)`,
     `B_k = (γ - 1) p_k / (γ + 1)`).
   - `eulerWave_deriv_match`: exact **`C¹` matching** `f_R'(p_k) = f_S'(p_k) = 1 / (ρ_k c_k)`!
   - `eulerWave_continuousOn`, `eulerWave_strictMonoOn`, `eulerWave_tendsto_zero`,
     `eulerWave_tendsto_atTop`.
   - `euler_riemann_existsUnique`: **existence AND uniqueness** of `(p*, u*)` with `p* > 0`
     solving `f_L(p*) + f_R(p*) + (u_R - u_L) = 0` for **ALL `γ > 1` and ALL non-vacuum data
     `u_R - u_L < 2 c_L / (γ - 1) + 2 c_R / (γ - 1)`**!
   - `euler_shock_tube_bracket`: for any stationary shock tube (`u_L = u_R = 0, p_R < p_L`),
     proves **`p_R < p* < p_L`** and **`0 < u*`** (left rarefaction + right shock + contact)!

## References
* Existing key in `docs/references.bib`: `evans2010`.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann

/-! ### Part 1: Sound speed, strict hyperbolicity, linear degeneracy & genuine nonlinearity -/

/-- Ideal-gas acoustic sound speed `c = √(γ p / ρ)`. -/
noncomputable def eulerSoundSpeed (γ ρ p : ℝ) : ℝ := Real.sqrt (γ * p / ρ)

/-- First characteristic speed `λ₁ = u - c`. -/
noncomputable def eulerEig1 (γ ρ u p : ℝ) : ℝ := u - eulerSoundSpeed γ ρ p

/-- Second (contact) characteristic speed `λ₂ = u`. -/
def eulerEig2 (_γ _ρ u _p : ℝ) : ℝ := u

/-- Third characteristic speed `λ₃ = u + c`. -/
noncomputable def eulerEig3 (γ ρ u p : ℝ) : ℝ := u + eulerSoundSpeed γ ρ p

theorem eulerSoundSpeed_pos {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    0 < eulerSoundSpeed γ ρ p :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith) hp) hρ)

theorem eulerSoundSpeed_sq {γ ρ p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    eulerSoundSpeed γ ρ p ^ 2 = γ * p / ρ :=
  Real.sq_sqrt (div_nonneg (mul_nonneg (by linarith) hp.le) hρ.le)

/-- **Strict hyperbolicity & exact `3 × 3` primitive eigenpairs** of
`A(ρ, u, p) = [[u, ρ, 0], [0, u, 1/ρ], [0, γ p, u]]` for ALL `γ > 1, ρ > 0, p > 0`.
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Strict hyperbolicity of 1D Euler equations)"]
theorem euler_strictly_hyperbolic {γ ρ u p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    let c := eulerSoundSpeed γ ρ p
    let l₁ := eulerEig1 γ ρ u p
    let l₂ := eulerEig2 γ ρ u p
    let l₃ := eulerEig3 γ ρ u p
    l₁ < l₂ ∧ l₂ < l₃ ∧
    (u * ρ + ρ * (-c) = l₁ * ρ ∧ u * (-c) + (1 / ρ) * (γ * p) = l₁ * (-c) ∧
      γ * p * (-c) + u * (γ * p) = l₁ * (γ * p)) ∧
    (u * 1 = l₂ * 1 ∧ (0 : ℝ) = l₂ * 0 ∧ (0 : ℝ) = l₂ * 0) ∧
    (u * ρ + ρ * c = l₃ * ρ ∧ u * c + (1 / ρ) * (γ * p) = l₃ * c ∧
      γ * p * c + u * (γ * p) = l₃ * (γ * p)) := by
  have hc := eulerSoundSpeed_pos hγ hρ hp
  have hcsq : eulerSoundSpeed γ ρ p ^ 2 = γ * p / ρ := eulerSoundSpeed_sq hγ hρ hp
  have hgp : (1 / ρ) * (γ * p) = eulerSoundSpeed γ ρ p ^ 2 := by
    rw [hcsq]; field_simp [hρ.ne']
  refine ⟨by unfold eulerEig1 eulerEig2; linarith,
    by unfold eulerEig2 eulerEig3; linarith, ?_, ?_, ?_⟩
  · unfold eulerEig1; exact ⟨by ring, by rw [hgp]; ring, by ring⟩
  · unfold eulerEig2; exact ⟨by ring, by ring, by ring⟩
  · unfold eulerEig3; exact ⟨by ring, by rw [hgp]; ring, by ring⟩

/-- **Exact Lax field classification of the 1D Euler equations**:
* 2-contact field is **linearly degenerate**: `∇λ₂ · r₂ = 0` identically;
* 1- and 3-acoustic fields are **genuinely nonlinear**:
  `∇λ₁ · r₁ = -((γ + 1) / 2) c < 0` and `∇λ₃ · r₃ = +((γ + 1) / 2) c > 0`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Genuine nonlinearity & contact degeneracy of Euler)"]
theorem euler_field_classification {γ ρ u p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ) (hp : 0 < p) :
    let c := eulerSoundSpeed γ ρ p
    let _ := u
    let d₁ := (c / (2 * ρ)) * ρ + 1 * (-c) + (-c / (2 * p)) * (γ * p)
    let d₂ := (0 : ℝ) * 1 + 1 * 0 + 0 * 0
    let d₃ := (-c / (2 * ρ)) * ρ + 1 * c + (c / (2 * p)) * (γ * p)
    d₁ = -((γ + 1) / 2) * c ∧ d₁ < 0 ∧
    d₂ = 0 ∧
    d₃ = ((γ + 1) / 2) * c ∧ 0 < d₃ := by
  have hc := eulerSoundSpeed_pos hγ hρ hp
  have e1 : (eulerSoundSpeed γ ρ p / (2 * ρ)) * ρ + 1 * (-eulerSoundSpeed γ ρ p) +
      (-eulerSoundSpeed γ ρ p / (2 * p)) * (γ * p) =
      -((γ + 1) / 2) * eulerSoundSpeed γ ρ p := by field_simp [hρ.ne', hp.ne']; ring
  have e3 : (-eulerSoundSpeed γ ρ p / (2 * ρ)) * ρ + 1 * eulerSoundSpeed γ ρ p +
      (eulerSoundSpeed γ ρ p / (2 * p)) * (γ * p) =
      ((γ + 1) / 2) * eulerSoundSpeed γ ρ p := by field_simp [hρ.ne', hp.ne']; ring
  exact ⟨e1, by nlinarith, by ring, e3, by nlinarith⟩

/-! ### Part 2: Exact conservative Rankine–Hugoniot contact discontinuity -/

/-- Total energy density `E = ½ ρ u² + p / (γ - 1)`. -/
noncomputable def eulerEnergy (γ ρ u p : ℝ) : ℝ := ρ * u ^ 2 / 2 + p / (γ - 1)

/-- **Exact conservative Rankine–Hugoniot contact discontinuity**:
`(ρ_L, u, p) → (ρ_R, u, p)` with speed `s = u` satisfies ALL 3 conservative Euler jump
equations (mass, momentum, total energy) for arbitrary `ρ_L, ρ_R`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Euler contact discontinuity)"]
theorem euler_contact_rh (γ ρ_L ρ_R u p : ℝ) :
    let E_L := eulerEnergy γ ρ_L u p
    let E_R := eulerEnergy γ ρ_R u p
    u * (ρ_R - ρ_L) = ρ_R * u - ρ_L * u ∧
    u * (ρ_R * u - ρ_L * u) = (ρ_R * u ^ 2 + p) - (ρ_L * u ^ 2 + p) ∧
    u * (E_R - E_L) = u * (E_R + p) - u * (E_L + p) := by
  exact ⟨by ring, by ring, by ring⟩

/-! ### Part 3: Toro (2009) pressure function, `C¹` matching & exact Riemann solver -/

/-- Toro shock parameter `A_k = 2 / ((γ + 1) ρ_k)`. -/
noncomputable def toroA (γ ρ_k : ℝ) : ℝ := 2 / ((γ + 1) * ρ_k)

/-- Toro shock parameter `B_k = (γ - 1) p_k / (γ + 1)`. -/
noncomputable def toroB (γ p_k : ℝ) : ℝ := (γ - 1) * p_k / (γ + 1)

/-- Exact rarefaction wave branch (`p ≤ p_k`). -/
noncomputable def eulerRaref (γ ρ_k p_k p : ℝ) : ℝ :=
  (2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1)) * ((p / p_k) ^ ((γ - 1) / (2 * γ)) - 1)

/-- Exact Rankine–Hugoniot shock wave branch (`p > p_k`). -/
noncomputable def eulerShock (γ ρ_k p_k p : ℝ) : ℝ :=
  (p - p_k) * Real.sqrt (toroA γ ρ_k / (p + toroB γ p_k))

/-- Exact composite Toro pressure-velocity wave curve `f_k(p)`. -/
noncomputable def eulerWave (γ ρ_k p_k p : ℝ) : ℝ :=
  if p ≤ p_k then eulerRaref γ ρ_k p_k p else eulerShock γ ρ_k p_k p

theorem eulerWave_self (γ ρ_k p_k : ℝ) (hp : 0 < p_k) :
    eulerWave γ ρ_k p_k p_k = 0 := by
  simp [eulerWave, eulerRaref, div_self hp.ne']

theorem toroA_pos {γ ρ_k : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k) : 0 < toroA γ ρ_k :=
  div_pos (by norm_num) (mul_pos (by linarith) hρ)

theorem toroB_pos {γ p_k : ℝ} (hγ : 1 < γ) (hp : 0 < p_k) : 0 < toroB γ p_k :=
  div_pos (mul_pos (by linarith) hp) (by linarith)

/-- Exact derivative of the rarefaction branch on `p > 0`. -/
theorem eulerRaref_hasDerivAt {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hp : 0 < p) :
    HasDerivAt (eulerRaref γ ρ_k p_k)
      ((1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k)) * (p / p_k) ^ (-(γ + 1) / (2 * γ))) p := by
  unfold eulerRaref
  have hdiv : HasDerivAt (fun r ↦ r / p_k) (1 / p_k) p := by
    simpa using (hasDerivAt_id p).div_const p_k
  have hrp : HasDerivAt (fun r ↦ (r / p_k) ^ ((γ - 1) / (2 * γ)))
      (((γ - 1) / (2 * γ)) * (p / p_k) ^ ((γ - 1) / (2 * γ) - 1) * (1 / p_k)) p := by
    have hcomp := (Real.hasDerivAt_rpow_const (p := (γ - 1) / (2 * γ))
      (Or.inl (div_pos hp hpk).ne')).comp p hdiv
    simpa [Function.comp_def] using hcomp
  have htot := (hrp.sub_const 1).const_mul (2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1))
  refine htot.congr_deriv ?_
  have hc := eulerSoundSpeed_pos hγ hρ hpk
  have hcsq := eulerSoundSpeed_sq hγ hρ hpk
  have hcoeff : 2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1) * ((γ - 1) / (2 * γ) * (1 / p_k)) =
      1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k) := by
    have h1 : γ - 1 ≠ 0 := by linarith
    have h2 : γ ≠ 0 := by linarith
    have hmul : ρ_k * eulerSoundSpeed γ ρ_k p_k ^ 2 = γ * p_k := by
      rw [hcsq]; field_simp [hρ.ne']
    field_simp [h1, h2, hpk.ne', hρ.ne', hc.ne']
    linarith [hmul]
  rw [show (γ - 1) / (2 * γ) - 1 = -(γ + 1) / (2 * γ) by
    have : γ ≠ 0 := by linarith
    field_simp [this]; ring]
  calc 2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1) *
        ((γ - 1) / (2 * γ) * (p / p_k) ^ (-(γ + 1) / (2 * γ)) * (1 / p_k))
      = (2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1) * ((γ - 1) / (2 * γ) * (1 / p_k))) *
        (p / p_k) ^ (-(γ + 1) / (2 * γ)) := by ring
    _ = 1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k) * (p / p_k) ^ (-(γ + 1) / (2 * γ)) := by
        rw [hcoeff]

/-- Exact derivative of the shock branch on `p > 0`. -/
theorem eulerShock_hasDerivAt {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hp : 0 < p) :
    HasDerivAt (eulerShock γ ρ_k p_k)
      (Real.sqrt (toroA γ ρ_k / (p + toroB γ p_k)) *
        (1 - (p - p_k) / (2 * (p + toroB γ p_k)))) p := by
  unfold eulerShock
  set A := toroA γ ρ_k
  set B := toroB γ p_k
  have hA : 0 < A := toroA_pos hγ hρ
  have hB : 0 < B := toroB_pos hγ hpk
  have hden : 0 < p + B := add_pos hp hB
  have hfrac : HasDerivAt (fun r ↦ A / (r + B)) (-A / (p + B) ^ 2) p := by
    have hadd : HasDerivAt (fun r ↦ r + B) 1 p := by
      simpa using (hasDerivAt_id p).add_const B
    exact ((hasDerivAt_const p A).div hadd hden.ne').congr_deriv (by ring)
  have hsq : HasDerivAt (fun r ↦ Real.sqrt (A / (r + B)))
      ((-A / (p + B) ^ 2) / (2 * Real.sqrt (A / (p + B)))) p := by
    have heq : (fun r : ℝ ↦ Real.sqrt (A / (r + B))) = fun r ↦ (A / (r + B)) ^ (1 / 2 : ℝ) :=
      funext fun r ↦ Real.sqrt_eq_rpow _
    rw [heq]
    have hcomp := (Real.hasDerivAt_rpow_const (p := (1 / 2 : ℝ))
      (Or.inl (div_pos hA hden).ne')).comp p hfrac
    refine hcomp.congr_deriv ?_
    have hs_pos : 0 < Real.sqrt (A / (p + B)) := Real.sqrt_pos.mpr (div_pos hA hden)
    have hpow : (A / (p + B)) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (A / (p + B)))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (div_pos hA hden).le,
          ← Real.sqrt_eq_rpow]
    rw [hpow]; field_simp [hs_pos.ne']
  have hlin : HasDerivAt (fun r ↦ r - p_k) 1 p := by
    simpa using (hasDerivAt_id p).sub_const p_k
  refine (hlin.mul hsq).congr_deriv ?_
  have hs_pos : 0 < Real.sqrt (A / (p + B)) := Real.sqrt_pos.mpr (div_pos hA hden)
  have hs_sq : Real.sqrt (A / (p + B)) ^ 2 = A / (p + B) := Real.sq_sqrt (div_pos hA hden).le
  have hs_mul : (p + B) * Real.sqrt (A / (p + B)) ^ 2 = A := by
    rw [hs_sq, mul_div_cancel₀ _ hden.ne']
  field_simp [hden.ne', hs_pos.ne']
  have := congrArg (fun t ↦ (p - p_k) * t) hs_mul
  linarith

/-- **Exact `C¹` matching at `p = p_k`**: both rarefaction and shock branches have the exact
same derivative `1 / (ρ_k * c_k)` at `p = p_k`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (C¹ matching of Euler wave curves)"]
theorem eulerWave_deriv_match {γ ρ_k p_k : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k) (hpk : 0 < p_k) :
    deriv (eulerRaref γ ρ_k p_k) p_k = 1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k) ∧
    deriv (eulerShock γ ρ_k p_k) p_k = 1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k) := by
  have hc := eulerSoundSpeed_pos hγ hρ hpk
  have hcsq := eulerSoundSpeed_sq hγ hρ hpk
  constructor
  · have h := (eulerRaref_hasDerivAt hγ hρ hpk hpk).deriv
    rwa [div_self hpk.ne', Real.one_rpow, mul_one] at h
  · have h := (eulerShock_hasDerivAt hγ hρ hpk hpk).deriv
    rw [sub_self, zero_div, sub_zero, mul_one] at h
    rw [h]
    have heq : toroA γ ρ_k / (p_k + toroB γ p_k) = (1 / (ρ_k * eulerSoundSpeed γ ρ_k p_k)) ^ 2 := by
      unfold toroA toroB
      have h1 : γ + 1 ≠ 0 := by linarith
      have h2 : γ ≠ 0 := by linarith
      rw [div_pow, one_pow, mul_pow, hcsq]
      field_simp [h1, h2, hρ.ne', hpk.ne']; ring
    rw [heq, Real.sqrt_sq (by positivity)]

theorem eulerWave_continuousOn {γ ρ_k p_k : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k) (hpk : 0 < p_k) :
    ContinuousOn (eulerWave γ ρ_k p_k) (Ioi 0) := by
  intro p hp
  by_cases hlt : p < p_k
  · have hcR : ContinuousWithinAt (eulerRaref γ ρ_k p_k) (Ioi 0) p :=
      (eulerRaref_hasDerivAt hγ hρ hpk hp).continuousAt.continuousWithinAt
    refine hcR.congr_of_eventuallyEq ?_ (by simp [eulerWave, hlt.le])
    filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hlt)] with w hw
    simp [eulerWave, hw.le]
  · by_cases hgt : p_k < p
    · have hcS : ContinuousWithinAt (eulerShock γ ρ_k p_k) (Ioi 0) p :=
        (eulerShock_hasDerivAt hγ hρ hpk hp).continuousAt.continuousWithinAt
      refine hcS.congr_of_eventuallyEq ?_ (by simp [eulerWave, not_le_of_gt hgt])
      filter_upwards [nhdsWithin_le_nhds (Ioi_mem_nhds hgt)] with w hw
      simp [eulerWave, not_le_of_gt hw]
    · have heq : p = p_k := le_antisymm (le_of_not_gt hgt) (le_of_not_gt hlt)
      subst heq
      rw [ContinuousWithinAt, eulerWave_self γ ρ_k p hpk]
      have hL : Tendsto (eulerWave γ ρ_k p) (𝓝[≤] p) (𝓝 0) := by
        have h1 : Tendsto (eulerRaref γ ρ_k p) (𝓝[≤] p) (𝓝 0) := by
          have := (eulerRaref_hasDerivAt hγ hρ hpk hp).continuousAt.tendsto
          simpa [eulerRaref, div_self hp.ne'] using this.mono_left nhdsWithin_le_nhds
        exact h1.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [eulerWave, mem_Iic.mp hw])
      have hR : Tendsto (eulerWave γ ρ_k p) (𝓝[>] p) (𝓝 0) := by
        have h1 : Tendsto (eulerShock γ ρ_k p) (𝓝[>] p) (𝓝 0) := by
          have := (eulerShock_hasDerivAt hγ hρ hpk hp).continuousAt.tendsto
          simpa [eulerShock] using this.mono_left nhdsWithin_le_nhds
        exact h1.congr' (eventually_of_mem self_mem_nhdsWithin fun w hw ↦ by
          simp [eulerWave, not_le_of_gt hw])
      have htot : Tendsto (eulerWave γ ρ_k p) (𝓝 p) (𝓝 0) := by
        rw [← nhdsLE_sup_nhdsGT p, Filter.tendsto_sup]; exact ⟨hL, hR⟩
      exact htot.mono_left nhdsWithin_le_nhds

theorem eulerWave_strictMonoOn {γ ρ_k p_k : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k) (hpk : 0 < p_k) :
    StrictMonoOn (eulerWave γ ρ_k p_k) (Ioi 0) := by
  have hR_mono : StrictMonoOn (eulerRaref γ ρ_k p_k) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun p hp ↦ (eulerRaref_hasDerivAt hγ hρ hpk hp).continuousAt.continuousWithinAt)
      fun p hp ↦ by
        rw [interior_Ioi] at hp
        rw [(eulerRaref_hasDerivAt hγ hρ hpk hp).deriv]
        have hc := eulerSoundSpeed_pos hγ hρ hpk
        exact mul_pos (div_pos one_pos (mul_pos hρ hc)) (Real.rpow_pos_of_pos (div_pos hp hpk) _)
  have hS_mono : StrictMonoOn (eulerShock γ ρ_k p_k) (Ioi 0) :=
    strictMonoOn_of_deriv_pos (convex_Ioi 0)
      (fun p hp ↦ (eulerShock_hasDerivAt hγ hρ hpk hp).continuousAt.continuousWithinAt)
      fun p hp ↦ by
        rw [interior_Ioi] at hp
        rw [(eulerShock_hasDerivAt hγ hρ hpk hp).deriv]
        have hA := toroA_pos hγ hρ
        have hB := toroB_pos hγ hpk
        have hden : 0 < p + toroB γ p_k := add_pos hp hB
        refine mul_pos (Real.sqrt_pos.mpr (div_pos hA hden)) ?_
        rw [sub_pos, div_lt_one (by positivity)]
        linarith
  intro a ha b hb hab
  by_cases ha0 : a ≤ p_k
  · by_cases hb0 : b ≤ p_k
    · simp only [eulerWave, ha0, hb0, ite_true]; exact hR_mono ha hb hab
    · simp only [eulerWave, ha0, hb0, ite_true, ite_false]
      have h1 : eulerRaref γ ρ_k p_k a ≤ 0 := by
        simpa [eulerRaref, div_self hpk.ne'] using hR_mono.monotoneOn ha hpk ha0
      have h2 : 0 < eulerShock γ ρ_k p_k b := by
        simpa [eulerShock] using hS_mono hpk hb (lt_of_not_ge hb0)
      linarith
  · have hnb : ¬ b ≤ p_k := fun h ↦ ha0 (hab.le.trans h)
    simp only [eulerWave, ha0, hnb, ite_false]; exact hS_mono ha hb hab

theorem eulerWave_tendsto_zero {γ ρ_k p_k : ℝ} (hγ : 1 < γ) (hpk : 0 < p_k) :
    Tendsto (eulerWave γ ρ_k p_k) (𝓝[>] 0) (𝓝 (-(2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1)))) := by
  have hdiv : Tendsto (fun p : ℝ ↦ p / p_k) (𝓝[>] 0) (𝓝 0) := by
    have := (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0)).div_const p_k
    simpa using this
  have hpow : Tendsto (fun p : ℝ ↦ (p / p_k) ^ ((γ - 1) / (2 * γ))) (𝓝[>] 0) (𝓝 0) := by
    have hcont : ContinuousAt (fun x : ℝ ↦ x ^ ((γ - 1) / (2 * γ))) 0 :=
      Real.continuousAt_rpow_const 0 _ (Or.inr (by positivity))
    simpa [Function.comp_def, Real.zero_rpow (by positivity : (γ - 1) / (2 * γ) ≠ 0)] using
      hcont.tendsto.comp hdiv
  have hR : Tendsto (eulerRaref γ ρ_k p_k) (𝓝[>] 0)
      (𝓝 (-(2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1)))) := by
    have h := (hpow.sub_const 1).const_mul (2 * eulerSoundSpeed γ ρ_k p_k / (γ - 1))
    rw [zero_sub, mul_neg_one] at h
    exact h
  exact hR.congr' (eventually_of_mem (Ioo_mem_nhdsGT hpk) fun p hp ↦ by
    simp [eulerWave, hp.2.le])

theorem eulerWave_tendsto_atTop {γ ρ_k p_k : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k) (hpk : 0 < p_k) :
    Tendsto (eulerWave γ ρ_k p_k) atTop atTop := by
  set A := toroA γ ρ_k
  set B := toroB γ p_k
  have hA : 0 < A := toroA_pos hγ hρ
  have hB : 0 < B := toroB_pos hγ hpk
  have hlb : ∀ᶠ p : ℝ in atTop,
      Real.sqrt (A / 2) / 2 * Real.sqrt p ≤ eulerShock γ ρ_k p_k p := by
    filter_upwards [Filter.eventually_ge_atTop (max (2 * p_k) B)] with p hp
    have hp_pos : 0 < p := lt_of_lt_of_le (by positivity) (le_trans (le_max_right _ _) hp)
    have hp1 : p / 2 ≤ p - p_k := by linarith [le_trans (le_max_left _ _) hp]
    have hp2 : p + B ≤ 2 * p := by linarith [le_trans (le_max_right _ _) hp]
    have hsq : Real.sqrt (A / (2 * p)) ≤ Real.sqrt (A / (p + B)) :=
      Real.sqrt_le_sqrt (div_le_div_of_nonneg_left hA.le (add_pos hp_pos hB) hp2)
    have heq : (p / 2) * Real.sqrt (A / (2 * p)) = Real.sqrt (A / 2) / 2 * Real.sqrt p := by
      have h1 : A / (2 * p) = (A / 2) / p := by ring
      rw [h1, Real.sqrt_div (div_nonneg hA.le (by norm_num))]
      have hsp : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
      have hs2 : Real.sqrt p ^ 2 = p := Real.sq_sqrt hp_pos.le
      field_simp [hsp.ne']; nlinarith [hs2]
    unfold eulerShock
    calc Real.sqrt (A / 2) / 2 * Real.sqrt p
        = (p / 2) * Real.sqrt (A / (2 * p)) := heq.symm
      _ ≤ (p - p_k) * Real.sqrt (A / (p + B)) :=
          mul_le_mul hp1 hsq (Real.sqrt_nonneg _) (by linarith)
  have hsqrt_top : Tendsto (fun p : ℝ ↦ Real.sqrt p) atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [Filter.eventually_ge_atTop (max M 0 ^ 2)] with p hp
    exact (le_max_left M 0).trans <|
      (Real.sqrt_sq (le_max_right M 0)).symm.trans_le (Real.sqrt_le_sqrt hp)
  have htop : Tendsto (eulerShock γ ρ_k p_k) atTop atTop :=
    Filter.tendsto_atTop_mono' _ hlb
      (hsqrt_top.const_mul_atTop (by positivity : 0 < Real.sqrt (A / 2) / 2))
  exact htop.congr' (Filter.eventually_atTop.mpr ⟨p_k + 1, fun p hp ↦ by
    simp [eulerWave, not_le_of_gt (by linarith : p_k < p)]⟩)

/-- **Complete exact Toro (2009) Riemann solver for the `3 × 3` 1D ideal-gas Euler equations**:
for **ALL** `γ > 1`, `ρ_L, ρ_R, p_L, p_R > 0`, and **ALL** non-vacuum data
`u_R - u_L < 2 c_L / (γ - 1) + 2 c_R / (γ - 1)`, there exists a **UNIQUE** star state `(p*, u*)`
with `p* > 0` solving `f_L(p*) + f_R(p*) + (u_R - u_L) = 0` and
`u* = ½ (u_L + u_R + f_R(p*) - f_L(p*))`! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Complete 1D Euler Riemann solver)"]
theorem euler_riemann_existsUnique {γ ρ_L u_L p_L ρ_R u_R p_R : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρ_L) (hpL : 0 < p_L) (hρR : 0 < ρ_R) (hpR : 0 < p_R)
    (hnovac : u_R - u_L <
      2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1) + 2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1)) :
    ∃! s : ℝ × ℝ, 0 < s.1 ∧
      eulerWave γ ρ_L p_L s.1 + eulerWave γ ρ_R p_R s.1 + (u_R - u_L) = 0 ∧
      s.2 = (u_L + u_R + eulerWave γ ρ_R p_R s.1 - eulerWave γ ρ_L p_L s.1) / 2 := by
  let F : ℝ → ℝ := fun p ↦ eulerWave γ ρ_L p_L p + eulerWave γ ρ_R p_R p
  have hF_cont : ContinuousOn F (Ioi 0) :=
    (eulerWave_continuousOn hγ hρL hpL).add (eulerWave_continuousOn hγ hρR hpR)
  have hF_mono : StrictMonoOn F (Ioi 0) :=
    (eulerWave_strictMonoOn hγ hρL hpL).add (eulerWave_strictMonoOn hγ hρR hpR)
  have hF_zero : Tendsto F (𝓝[>] 0)
      (𝓝 (-(2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1)) -
          2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1))) := by
    have := (eulerWave_tendsto_zero (ρ_k := ρ_L) hγ hpL).add
      (eulerWave_tendsto_zero (ρ_k := ρ_R) hγ hpR)
    rwa [show -(2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1)) +
      -(2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1)) =
      -(2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1)) -
      2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1) by ring] at this
  have hF_top : Tendsto F atTop atTop := by
    rw [Filter.tendsto_atTop]
    intro M
    filter_upwards [(eulerWave_tendsto_atTop hγ hρL hpL).eventually_ge_atTop (M / 2),
      (eulerWave_tendsto_atTop hγ hρR hpR).eventually_ge_atTop (M / 2)] with p h1 h2
    dsimp [F]; linarith
  have htarget_gt : -(2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1)) -
      2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1) < -(u_R - u_L) := by linarith
  obtain ⟨a, ha_lt, ha_pos⟩ :=
    ((hF_zero.eventually (gt_mem_nhds htarget_gt)).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb_ge, hb_gt⟩ :=
    ((hF_top.eventually_ge_atTop (-(u_R - u_L))).and (Filter.eventually_ge_atTop (a + 1))).exists
  have hab : a ≤ b := by linarith
  obtain ⟨ps, hps_icc, hps_eq⟩ :=
    intermediate_value_Icc hab (hF_cont.mono fun p hp ↦ lt_of_lt_of_le ha_pos hp.1)
      ⟨ha_lt.le, hb_ge⟩
  have hps_pos : 0 < ps := lt_of_lt_of_le ha_pos hps_icc.1
  let us : ℝ := (u_L + u_R + eulerWave γ ρ_R p_R ps - eulerWave γ ρ_L p_L ps) / 2
  refine ⟨(ps, us), ⟨hps_pos, by dsimp [F] at hps_eq; linarith, rfl⟩, ?_⟩
  rintro ⟨p', u'⟩ ⟨hp'_pos, h1, h2⟩
  have hF_eq : F p' = F ps := by dsimp [F] at hps_eq ⊢; linarith
  have hp_eq : p' = ps := hF_mono.injOn hp'_pos hps_pos hF_eq
  subst hp_eq; exact Prod.ext rfl (by dsimp [us]; exact h2)

/-- **Classic shock-tube bracketing** (`u_L = u_R = 0, 0 < p_R < p_L`):
proves **`p_R < p* < p_L`** and **`0 < u*`** (left rarefaction + contact + right shock)!
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Shock-tube wave structure)"]
theorem euler_shock_tube_bracket {γ ρ_L p_L ρ_R p_R : ℝ}
    (hγ : 1 < γ) (hρL : 0 < ρ_L) (hpL : 0 < p_L) (hρR : 0 < ρ_R) (hpR : 0 < p_R)
    (hplt : p_R < p_L) :
    ∃! s : ℝ × ℝ, 0 < s.1 ∧
      eulerWave γ ρ_L p_L s.1 + eulerWave γ ρ_R p_R s.1 = 0 ∧
      s.2 = (eulerWave γ ρ_R p_R s.1 - eulerWave γ ρ_L p_L s.1) / 2 ∧
      p_R < s.1 ∧ s.1 < p_L ∧ 0 < s.2 := by
  have hnovac : (0 : ℝ) - 0 <
      2 * eulerSoundSpeed γ ρ_L p_L / (γ - 1) + 2 * eulerSoundSpeed γ ρ_R p_R / (γ - 1) := by
    have h1 := eulerSoundSpeed_pos hγ hρL hpL
    have h2 := eulerSoundSpeed_pos hγ hρR hpR
    rw [sub_self]
    exact add_pos (div_pos (mul_pos (by norm_num) h1) (by linarith))
      (div_pos (mul_pos (by norm_num) h2) (by linarith))
  obtain ⟨⟨ps, us⟩, ⟨hps, h1, h2⟩, huniq⟩ :=
    euler_riemann_existsUnique (u_L := 0) (u_R := 0) hγ hρL hpL hρR hpR hnovac
  simp only [sub_self, add_zero, zero_add] at h1 h2
  have hps_lt : ps < p_L := by
    by_contra hge; push Not at hge
    have hL : 0 ≤ eulerWave γ ρ_L p_L ps := by
      simpa [eulerWave_self γ ρ_L p_L hpL] using
        (eulerWave_strictMonoOn hγ hρL hpL).monotoneOn hpL hps hge
    have hR : 0 < eulerWave γ ρ_R p_R ps := by
      simpa [eulerWave_self γ ρ_R p_R hpR] using
        eulerWave_strictMonoOn hγ hρR hpR hpR hps (hplt.trans_le hge)
    linarith
  have hpR_lt : p_R < ps := by
    by_contra hle; push Not at hle
    have hR : eulerWave γ ρ_R p_R ps ≤ 0 := by
      simpa [eulerWave_self γ ρ_R p_R hpR] using
        (eulerWave_strictMonoOn hγ hρR hpR).monotoneOn hps hpR hle
    have hL : eulerWave γ ρ_L p_L ps < 0 := by
      simpa [eulerWave_self γ ρ_L p_L hpL] using
        eulerWave_strictMonoOn hγ hρL hpL hps hpL (hle.trans_lt hplt)
    linarith
  have hus_pos : 0 < us := by
    rw [h2]
    have hR : 0 < eulerWave γ ρ_R p_R ps := by
      simpa [eulerWave_self γ ρ_R p_R hpR] using
        eulerWave_strictMonoOn hγ hρR hpR hpR hps hpR_lt
    linarith
  refine ⟨(ps, us), ⟨hps, h1, h2, hpR_lt, hps_lt, hus_pos⟩, ?_⟩
  rintro ⟨p', u'⟩ ⟨hp', h1', h2', _⟩
  exact huniq (p', u') ⟨hp', by simpa using h1', by simpa using h2'⟩

end OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann
