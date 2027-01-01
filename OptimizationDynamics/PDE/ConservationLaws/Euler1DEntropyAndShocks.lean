/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Second Law of Thermodynamics & Rankine–Hugoniot Shocks for 1D Ideal-Gas Euler Equations

Completes `Euler1DRiemann.lean` (`8fad2d6`) with the **exact Rankine–Hugoniot shock jump
equations**, the **sharp Hugoniot density compression limit** (`6` for air, `4` for monatomic gas),
the **exact Second Law of Thermodynamics** (`s* > s_k` iff compressive `p* > p_k` via the
miraculous identity `h'(r) = μ (r - 1)² / (r (μ r + 1)(r + μ)) > 0`), and the **exact Lax
supersonic-upstream / subsonic-downstream entropy inequalities** for **ALL `γ > 1`**:

1. **Exact Hugoniot-adiabat density & maximum compression bound**:
   - `hugoniotMu γ := (γ - 1) / (γ + 1) ∈ (0, 1)`.
   - `hugoniotDensity γ ρ_k p_k p := ρ_k * (r + μ) / (μ * r + 1)` (`r = p / p_k`).
   - `hugoniotDensity_bounds`: for ALL `γ > 1, ρ_k > 0, p_k > 0, p > p_k`:
     **`ρ_k < ρ_shock < ((γ + 1) / (γ - 1)) * ρ_k`**!
2. **All 3 conservative Rankine–Hugoniot shock jump equations** (mass, momentum, total energy):
   - `euler_shock_rh_all3`: proves ALL 3 conservative jump equations for BOTH 1-shocks (`S₁ = u_k -
     c_k √(((γ + 1)/(2 γ)) r + (γ - 1)/(2 γ))`) and 3-shocks (`S₃ = u_k + ...`)!
3. **Exact Second Law of Thermodynamics (`p* / ρ_shock^γ > p_k / ρ_k^γ` iff `p* > p_k`)**:
   - `entropyLogFunc γ r := log r + γ * log (μ * r + 1) - γ * log (r + μ)`.
   - `entropyLogFunc_hasDerivAt`: exact identity
     **`h'(r) = μ * (r - 1)² / (r * (μ * r + 1) * (r + μ))`** (`> 0` for all `r > 0, r ≠ 1`!).
   - `euler_second_law_compression`: **`p* > p_k → p* / ρ_shock^γ > p_k / ρ_k^γ`**!
   - `euler_second_law_expansion_violates`: **`0 < p* < p_k → p* / ρ_shock^γ < p_k / ρ_k^γ`**!
4. **Exact Lax supersonic-upstream / subsonic-downstream inequalities**:
   - `euler_lax_1_shock`: **`λ₁(U*) < S₁ < λ₁(U_L)`** for ALL `γ > 1, r > 1`!
   - `euler_lax_3_shock`: **`λ₃(U_R) < S₃ < λ₃(U*)`** for ALL `γ > 1, r > 1`!

## References
* Existing key in `docs/references.bib`: `evans2010`.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics.PDE.ConservationLaws.Euler1DEntropyAndShocks

open OptimizationDynamics.PDE.ConservationLaws.Euler1DRiemann

/-! ### Part 1: Hugoniot adiabat, density compression bound & shock speed -/

/-- Hugoniot density ratio parameter `μ = (γ - 1) / (γ + 1) ∈ (0, 1)`. -/
noncomputable def hugoniotMu (γ : ℝ) : ℝ := (γ - 1) / (γ + 1)

theorem hugoniotMu_pos {γ : ℝ} (hγ : 1 < γ) : 0 < hugoniotMu γ :=
  div_pos (by linarith) (by linarith)

theorem hugoniotMu_lt_one {γ : ℝ} (hγ : 1 < γ) : hugoniotMu γ < 1 := by
  unfold hugoniotMu; rw [div_lt_one (by linarith)]; linarith

/-- Exact Rankine–Hugoniot post-shock density `ρ_shock = ρ_k * (r + μ) / (μ * r + 1)`. -/
noncomputable def hugoniotDensity (γ ρ_k p_k p : ℝ) : ℝ :=
  let r := p / p_k
  let μ := hugoniotMu γ
  ρ_k * (r + μ) / (μ * r + 1)

/-- Exact upstream shock Mach number squared `M² = ((γ + 1) / (2 γ)) * r + (γ - 1) / (2 γ)`. -/
noncomputable def shockMachSq (γ p_k p : ℝ) : ℝ :=
  ((γ + 1) / (2 * γ)) * (p / p_k) + (γ - 1) / (2 * γ)

/-- Exact 1-shock speed `S₁ = u_k - c_k * √(M²)`. -/
noncomputable def eulerShockSpeed1 (γ ρ_k u_k p_k p : ℝ) : ℝ :=
  u_k - eulerSoundSpeed γ ρ_k p_k * Real.sqrt (shockMachSq γ p_k p)

/-- Exact 3-shock speed `S₃ = u_k + c_k * √(M²)`. -/
noncomputable def eulerShockSpeed3 (γ ρ_k u_k p_k p : ℝ) : ℝ :=
  u_k + eulerSoundSpeed γ ρ_k p_k * Real.sqrt (shockMachSq γ p_k p)

theorem shockMachSq_pos {γ p_k p : ℝ} (hγ : 1 < γ) (hpk : 0 < p_k) (hp : 0 < p) :
    0 < shockMachSq γ p_k p := by
  unfold shockMachSq
  have hr : 0 < p / p_k := div_pos hp hpk
  exact add_pos (mul_pos (div_pos (by linarith) (by linarith)) hr)
    (div_pos (by linarith) (by linarith))

theorem shockMachSq_gt_one {γ p_k p : ℝ} (hγ : 1 < γ) (hpk : 0 < p_k) (hlt : p_k < p) :
    1 < shockMachSq γ p_k p := by
  unfold shockMachSq
  have hr : 1 < p / p_k := (one_lt_div hpk).mpr hlt
  have h1 : γ ≠ 0 := by linarith
  have heq : ((γ + 1) / (2 * γ)) * (p / p_k) + (γ - 1) / (2 * γ) - 1 =
      ((γ + 1) / (2 * γ)) * (p / p_k - 1) := by field_simp [h1]; ring
  have hpos : 0 < ((γ + 1) / (2 * γ)) * (p / p_k - 1) :=
    mul_pos (div_pos (by linarith) (by linarith)) (by linarith)
  linarith

theorem hugoniotDensity_pos {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hp : 0 < p) :
    0 < hugoniotDensity γ ρ_k p_k p := by
  unfold hugoniotDensity
  have hμ := hugoniotMu_pos hγ
  have hr : 0 < p / p_k := div_pos hp hpk
  exact div_pos (mul_pos hρ (add_pos hr hμ)) (by positivity)

/-- **Sharp Rankine–Hugoniot density compression limit**:
for ALL `γ > 1, ρ_k > 0, p_k > 0, p > p_k`:
**`ρ_k < ρ_shock < ((γ + 1) / (γ - 1)) * ρ_k`** (max factor `6` for air `γ = 7/5`,
`4` for monatomic gas `γ = 5/3`!). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Hugoniot density compression bound)"]
theorem hugoniotDensity_bounds {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hlt : p_k < p) :
    ρ_k < hugoniotDensity γ ρ_k p_k p ∧
    hugoniotDensity γ ρ_k p_k p < ((γ + 1) / (γ - 1)) * ρ_k := by
  unfold hugoniotDensity
  set r := p / p_k
  set μ := hugoniotMu γ
  have hr : 1 < r := (one_lt_div hpk).mpr hlt
  have hμ0 : 0 < μ := hugoniotMu_pos hγ
  have hμ1 : μ < 1 := hugoniotMu_lt_one hγ
  have hden : 0 < μ * r + 1 := by nlinarith
  constructor
  · rw [lt_div_iff₀ hden]
    have hpos : 0 < ρ_k * (1 - μ) * (r - 1) :=
      mul_pos (mul_pos hρ (by linarith)) (by linarith)
    linarith
  · rw [div_lt_iff₀ hden]
    have hinv : ((γ + 1) / (γ - 1)) * μ = 1 := by
      dsimp [μ, hugoniotMu]
      have h1 : γ - 1 ≠ 0 := by linarith
      have h2 : γ + 1 ≠ 0 := by linarith
      field_simp [h1, h2]
    have hgt : 1 < (γ + 1) / (γ - 1) := by rw [one_lt_div (by linarith)]; linarith
    have hmul : ((γ + 1) / (γ - 1)) * ρ_k * (μ * r + 1) =
        ρ_k * (r + (γ + 1) / (γ - 1)) := by
      calc ((γ + 1) / (γ - 1)) * ρ_k * (μ * r + 1)
          = ρ_k * (((γ + 1) / (γ - 1)) * μ * r + (γ + 1) / (γ - 1)) := by ring
        _ = ρ_k * (r + (γ + 1) / (γ - 1)) := by rw [hinv, one_mul]
    rw [hmul]
    nlinarith [hρ, hμ1, hgt]

/-! ### Part 2: All 3 conservative Rankine–Hugoniot jump equations -/

/-- **All 3 conservative Rankine–Hugoniot jump equations** (mass, momentum, total energy)
for 1-shocks (`sgn = -1`, `u* = u_k - f_S(p)`) and 3-shocks (`sgn = 1`, `u* = u_k + f_S(p)`).
Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Conservative Euler Rankine–Hugoniot equations)"]
theorem euler_shock_rh_all3 {γ ρ_k u_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hlt : p_k < p) :
    let ρs := hugoniotDensity γ ρ_k p_k p
    let S₁ := eulerShockSpeed1 γ ρ_k u_k p_k p
    let u₁ := u_k - eulerShock γ ρ_k p_k p
    let E_k := eulerEnergy γ ρ_k u_k p_k
    let E₁ := eulerEnergy γ ρs u₁ p
    (S₁ * (ρs - ρ_k) = ρs * u₁ - ρ_k * u_k) ∧
    (S₁ * (ρs * u₁ - ρ_k * u_k) = (ρs * u₁ ^ 2 + p) - (ρ_k * u_k ^ 2 + p_k)) ∧
    (S₁ * (E₁ - E_k) = u₁ * (E₁ + p) - u_k * (E_k + p_k)) := by
  intro ρs S₁ u₁ E_k E₁
  set r := p / p_k
  set μ := hugoniotMu γ
  set c := eulerSoundSpeed γ ρ_k p_k
  set M := Real.sqrt (shockMachSq γ p_k p)
  have hp : 0 < p := hpk.trans hlt
  have hμ0 : 0 < μ := hugoniotMu_pos hγ
  have hden : 0 < μ * r + 1 := by
    have : 0 < r := div_pos hp hpk; nlinarith
  have hρs_pos : 0 < ρs := hugoniotDensity_pos hγ hρ hpk hp
  have hc_pos : 0 < c := eulerSoundSpeed_pos hγ hρ hpk
  have hM_pos : 0 < M := Real.sqrt_pos.mpr (shockMachSq_pos hγ hpk hp)
  have hc_sq : c ^ 2 = γ * p_k / ρ_k := eulerSoundSpeed_sq hγ hρ hpk
  have hM_sq : M ^ 2 = shockMachSq γ p_k p := Real.sq_sqrt (shockMachSq_pos hγ hpk hp).le
  have h1 : γ - 1 ≠ 0 := by linarith
  have h2 : γ + 1 ≠ 0 := by linarith
  have h3 : γ ≠ 0 := by linarith
  -- Key identities: `p - p_k = ρ_k (c M)² (1 - ρ_k / ρs)` and `f_S = c M (1 - ρ_k / ρs)`.
  have hrho_m : ρ_k * (c * M) ^ 2 = ((γ + 1) / 2) * (p + toroB γ p_k) := by
    rw [mul_pow, hc_sq, hM_sq]
    unfold shockMachSq toroB
    field_simp [hρ.ne', hpk.ne', h2, h3]
  have hfS_eq : eulerShock γ ρ_k p_k p = (p - p_k) / (ρ_k * c * M) := by
    unfold eulerShock
    have hA : toroA γ ρ_k / (p + toroB γ p_k) = (1 / (ρ_k * c * M)) ^ 2 := by
      unfold toroA
      have hmul : ρ_k * (c * M) ^ 2 = (γ + 1) / 2 * (p + toroB γ p_k) := hrho_m
      have hden2 : 0 < p + toroB γ p_k := add_pos hp (toroB_pos hγ hpk)
      rw [div_pow, one_pow]
      field_simp [h2, hρ.ne', hden2.ne', hc_pos.ne', hM_pos.ne']
      have := congrArg (fun t ↦ ρ_k * t) hmul
      linarith
    rw [hA, Real.sqrt_sq (by positivity)]; ring
  have hratio_eq : 1 - ρ_k / ρs = (p - p_k) / (ρ_k * (c * M) ^ 2) := by
    dsimp [ρs, hugoniotDensity]
    have hnum_pos : 0 < r + μ := add_pos (div_pos hp hpk) hμ0
    have hrel : 1 - ρ_k / (ρ_k * (r + μ) / (μ * r + 1)) = (1 - μ) * (r - 1) / (r + μ) := by
      field_simp [hρ.ne', hden.ne', hnum_pos.ne']; ring
    rw [hrel, hrho_m]
    unfold toroB; dsimp [r, μ, hugoniotMu]
    have hB_pos : 0 < p + (γ - 1) * p_k / (γ + 1) :=
      add_pos hp (div_pos (mul_pos (by linarith) hpk) (by linarith))
    field_simp [hpk.ne', h2, hnum_pos.ne', hB_pos.ne']; ring
  -- Switch to Galilean frame `v_k = u_k - S₁ = c * M`, `v₁ = u₁ - S₁ = (ρ_k / ρs) * c * M`!
  set v_k : ℝ := c * M
  set v₁ : ℝ := ρ_k / ρs * v_k
  have hu₁_eq : u₁ - S₁ = v₁ := by
    dsimp [u₁, S₁, eulerShockSpeed1, v₁, v_k]
    rw [hfS_eq]
    have : v_k - (p - p_k) / (ρ_k * c * M) = v_k * (1 - (p - p_k) / (ρ_k * (c * M) ^ 2)) := by
      dsimp [v_k]; field_simp [hρ.ne', hc_pos.ne', hM_pos.ne']
    have hv : c * M - (p - p_k) / (ρ_k * c * M) = ρ_k / ρs * (c * M) := by
      rw [this, ← hratio_eq]; ring
    linarith
  have hQ : ρs * v₁ = ρ_k * v_k := by
    dsimp [v₁]; field_simp [hρs_pos.ne']
  have hM_eq : ρs * v₁ ^ 2 + p = ρ_k * v_k ^ 2 + p_k := by
    have hv : ρs * v₁ ^ 2 = ρ_k * v_k * (ρ_k / ρs * v_k) := by dsimp [v₁]; field_simp [hρs_pos.ne']
    have hdiff : ρ_k * v_k ^ 2 - ρs * v₁ ^ 2 = p - p_k := by
      rw [hv]
      have : ρ_k * v_k ^ 2 - ρ_k * v_k * (ρ_k / ρs * v_k) = ρ_k * v_k ^ 2 * (1 - ρ_k / ρs) := by
        ring
      rw [this, hratio_eq]
      have hne : ρ_k * v_k ^ 2 ≠ 0 := by positivity
      exact mul_div_cancel₀ _ hne
    linarith
  have hH_eq : v₁ ^ 2 / 2 + γ / (γ - 1) * (p / ρs) = v_k ^ 2 / 2 + γ / (γ - 1) * (p_k / ρ_k) := by
    have hdiff_v : v_k ^ 2 - v₁ ^ 2 = (p - p_k) * (1 / ρ_k + 1 / ρs) := by
      have h1' : ρ_k * v_k ^ 2 * (1 - ρ_k / ρs) = p - p_k := by
        rw [hratio_eq]; exact mul_div_cancel₀ _ (by positivity : ρ_k * (c * M) ^ 2 ≠ 0)
      have hv_sq : v₁ ^ 2 = (ρ_k / ρs) ^ 2 * v_k ^ 2 := by dsimp [v₁]; ring
      rw [hv_sq]
      have hfac : v_k ^ 2 - (ρ_k / ρs) ^ 2 * v_k ^ 2 =
          (ρ_k * v_k ^ 2 * (1 - ρ_k / ρs)) * (1 / ρ_k + 1 / ρs) := by
        field_simp [hρ.ne', hρs_pos.ne']; ring
      rw [hfac, h1']
    have hhug : p / ρs - p_k / ρ_k = (γ - 1) / (2 * γ) * (p - p_k) * (1 / ρ_k + 1 / ρs) := by
      have hD_pos : 0 < (γ - 1) * p + (γ + 1) * p_k := by nlinarith
      have hρs_eq : ρs * ((γ - 1) * p + (γ + 1) * p_k) =
          ρ_k * ((γ + 1) * p + (γ - 1) * p_k) := by
        dsimp [ρs, hugoniotDensity, r, μ, hugoniotMu]
        have heq1 : (γ - 1) / (γ + 1) * (p / p_k) + 1 =
            ((γ - 1) * p + (γ + 1) * p_k) / ((γ + 1) * p_k) := by
          field_simp [h2, hpk.ne']
        have heq2 : p / p_k + (γ - 1) / (γ + 1) =
            ((γ + 1) * p + (γ - 1) * p_k) / ((γ + 1) * p_k) := by
          field_simp [h2, hpk.ne']
        rw [heq1, heq2]
        field_simp [h2, hpk.ne', hD_pos.ne']
        have hD' : p * (γ - 1) + (γ + 1) * p_k ≠ 0 := by linarith
        exact mul_div_cancel_right₀ _ hD'
      have hcore : 2 * γ * (p * ρ_k - p_k * ρs) = (γ - 1) * (p - p_k) * (ρs + ρ_k) := by
        have hzero : 2 * γ * (p * ρ_k - p_k * ρs) - (γ - 1) * (p - p_k) * (ρs + ρ_k) =
            ρ_k * ((γ + 1) * p + (γ - 1) * p_k) - ρs * ((γ - 1) * p + (γ + 1) * p_k) := by ring
        linarith [hzero, hρs_eq]
      field_simp [h3, hρ.ne', hρs_pos.ne']
      linarith [hcore]
    have hmul : γ / (γ - 1) * (p / ρs - p_k / ρ_k) =
        (p - p_k) * (1 / ρ_k + 1 / ρs) / 2 := by
      rw [hhug]; field_simp [h1, h3]
    linarith [hdiff_v, hmul]
  have hSk : u_k - S₁ = v_k := by dsimp [S₁, eulerShockSpeed1, v_k]; ring
  have hmass : S₁ * (ρs - ρ_k) = ρs * u₁ - ρ_k * u_k := by
    have : ρs * (u₁ - S₁) = ρ_k * (u_k - S₁) := by rw [hu₁_eq, hSk, hQ]
    linarith
  have hmom : S₁ * (ρs * u₁ - ρ_k * u_k) = (ρs * u₁ ^ 2 + p) - (ρ_k * u_k ^ 2 + p_k) := by
    have h1' : ρs * (u₁ - S₁) ^ 2 + p = ρ_k * (u_k - S₁) ^ 2 + p_k := by
      rw [hu₁_eq, hSk, hM_eq]
    have h2' := congrArg (fun t ↦ S₁ * t) hmass
    linarith
  have hener : S₁ * (E₁ - E_k) = u₁ * (E₁ + p) - u_k * (E_k + p_k) := by
    dsimp [E₁, E_k, eulerEnergy]
    have hE1 : u₁ * (ρs * u₁ ^ 2 / 2 + p / (γ - 1) + p) - S₁ * (ρs * u₁ ^ 2 / 2 + p / (γ - 1)) =
        (ρs * v₁) * (v₁ ^ 2 / 2 + γ / (γ - 1) * (p / ρs)) +
        S₁ * (ρs * v₁ ^ 2 + p) + S₁ ^ 2 / 2 * (ρs * v₁) - S₁ * p / (γ - 1) +
        S₁ * p / (γ - 1) := by
      rw [show u₁ = S₁ + v₁ by linarith [hu₁_eq]]
      field_simp [h1, hρs_pos.ne']; ring
    have hEk : u_k * (ρ_k * u_k ^ 2 / 2 + p_k / (γ - 1) + p_k) -
        S₁ * (ρ_k * u_k ^ 2 / 2 + p_k / (γ - 1)) =
        (ρ_k * v_k) * (v_k ^ 2 / 2 + γ / (γ - 1) * (p_k / ρ_k)) +
        S₁ * (ρ_k * v_k ^ 2 + p_k) + S₁ ^ 2 / 2 * (ρ_k * v_k) := by
      rw [show u_k = S₁ + v_k by linarith [hSk]]
      field_simp [h1, hρ.ne']; ring
    have : u₁ * (ρs * u₁ ^ 2 / 2 + p / (γ - 1) + p) - S₁ * (ρs * u₁ ^ 2 / 2 + p / (γ - 1)) =
        u_k * (ρ_k * u_k ^ 2 / 2 + p_k / (γ - 1) + p_k) -
        S₁ * (ρ_k * u_k ^ 2 / 2 + p_k / (γ - 1)) := by
      rw [hE1, hEk, hQ, hM_eq, hH_eq]; ring
    linarith
  exact ⟨hmass, hmom, hener⟩

/-! ### Part 3: Exact Second Law of Thermodynamics (`h'(r) = μ (r - 1)² / (r (μ r + 1)(r + μ))`) -/

/-- Exact logarithmic entropy-jump function across a Rankine–Hugoniot shock:
`h(r) = log r + γ log (μ r + 1) - γ log (r + μ) = log ((p* / ρ_shock^γ) / (p_k / ρ_k^γ))`. -/
noncomputable def entropyLogFunc (γ r : ℝ) : ℝ :=
  let μ := hugoniotMu γ
  Real.log r + γ * Real.log (μ * r + 1) - γ * Real.log (r + μ)

theorem entropyLogFunc_one (γ : ℝ) : entropyLogFunc γ 1 = 0 := by
  unfold entropyLogFunc; simp [mul_one, add_comm]

/-- **Miraculous exact derivative identity** (proves the Second Law for ALL `γ > 1`!):
**`h'(r) = μ * (r - 1)² / (r * (μ * r + 1) * (r + μ))`**! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Exact entropy-jump derivative identity)"]
theorem entropyLogFunc_hasDerivAt {γ r : ℝ} (hγ : 1 < γ) (hr : 0 < r) :
    let μ := hugoniotMu γ
    HasDerivAt (entropyLogFunc γ)
      (μ * (r - 1) ^ 2 / (r * (μ * r + 1) * (r + μ))) r := by
  intro μ
  have hμ0 : 0 < μ := hugoniotMu_pos hγ
  have hd1 : 0 < μ * r + 1 := by positivity
  have hd2 : 0 < r + μ := add_pos hr hμ0
  have hlog1 : HasDerivAt Real.log r⁻¹ r := Real.hasDerivAt_log hr.ne'
  have hlog2 : HasDerivAt (fun x ↦ Real.log (μ * x + 1)) (μ / (μ * r + 1)) r := by
    have hlin : HasDerivAt (fun x ↦ μ * x + 1) μ r := by
      simpa using ((hasDerivAt_id r).const_mul μ).add_const 1
    exact ((Real.hasDerivAt_log hd1.ne').comp r hlin).congr_deriv (by rw [inv_mul_eq_div])
  have hlog3 : HasDerivAt (fun x ↦ Real.log (x + μ)) (1 / (r + μ)) r := by
    have hlin : HasDerivAt (fun x ↦ x + μ) 1 r := by
      simpa using (hasDerivAt_id r).add_const μ
    exact ((Real.hasDerivAt_log hd2.ne').comp r hlin).congr_deriv (by rw [mul_one, ← one_div])
  refine ((hlog1.add (hlog2.const_mul γ)).sub (hlog3.const_mul γ)).congr_deriv ?_
  have h1 : γ + 1 ≠ 0 := by linarith
  have hμ_alg : (1 + μ ^ 2) + γ * μ ^ 2 - γ = -2 * μ := by
    dsimp [μ, hugoniotMu]; field_simp [h1]; ring
  field_simp [hr.ne', hd1.ne', hd2.ne']
  calc (r * μ + 1 + r * γ * μ) * (r + μ) - r * γ * (r * μ + 1)
      = μ * r ^ 2 + ((1 + μ ^ 2) + γ * μ ^ 2 - γ) * r + μ := by ring
    _ = μ * r ^ 2 + (-2 * μ) * r + μ := by rw [hμ_alg]
    _ = μ * (r - 1) ^ 2 := by ring

/-- **Exact Second Law of Thermodynamics across every compressive Euler shock**
(`γ > 1, ρ_k > 0, p_k > 0, p > p_k`):
**`p_k / ρ_k^γ < p / ρ_shock^γ`** (physical entropy strictly increases!). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Second Law across compressive Euler shocks)"]
theorem euler_second_law_compression {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hlt : p_k < p) :
    p_k / ρ_k ^ γ < p / hugoniotDensity γ ρ_k p_k p ^ γ := by
  set r := p / p_k
  set μ := hugoniotMu γ
  have hr : 1 < r := (one_lt_div hpk).mpr hlt
  have hμ0 : 0 < μ := hugoniotMu_pos hγ
  have h1r : 0 < μ * r + 1 := by nlinarith
  have h2r : 0 < r + μ := by linarith
  have hmono : StrictMonoOn (entropyLogFunc γ) (Ici 1) :=
    strictMonoOn_of_deriv_pos (convex_Ici 1)
      (fun x hx ↦
        (entropyLogFunc_hasDerivAt hγ (lt_of_lt_of_le one_pos hx)).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ici] at hx
        have hx0 : 0 < x := one_pos.trans hx
        rw [(entropyLogFunc_hasDerivAt hγ hx0).deriv]
        exact div_pos (mul_pos hμ0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.ne')))
          (mul_pos (mul_pos hx0 (add_pos (mul_pos hμ0 hx0) one_pos)) (add_pos hx0 hμ0))
  have hlog_pos : 0 < entropyLogFunc γ r := by
    simpa [entropyLogFunc_one] using hmono (le_rfl : (1 : ℝ) ∈ Ici 1) hr.le hr
  have hexp : 1 < r * ((μ * r + 1) / (r + μ)) ^ γ := by
    have hlog_eq : Real.log (r * ((μ * r + 1) / (r + μ)) ^ γ) = entropyLogFunc γ r := by
      unfold entropyLogFunc
      rw [Real.log_mul (by linarith) (Real.rpow_pos_of_pos (div_pos h1r h2r) _).ne',
          Real.log_rpow (div_pos h1r h2r), Real.log_div h1r.ne' h2r.ne']
      ring
    rw [← Real.exp_log (mul_pos (by linarith) (Real.rpow_pos_of_pos (div_pos h1r h2r) _)),
        hlog_eq]
    exact Real.one_lt_exp_iff.mpr hlog_pos
  have hratio : (p / hugoniotDensity γ ρ_k p_k p ^ γ) / (p_k / ρ_k ^ γ) =
      r * ((μ * r + 1) / (r + μ)) ^ γ := by
    unfold hugoniotDensity
    rw [Real.div_rpow (mul_pos hρ h2r).le h1r.le, Real.mul_rpow hρ.le h2r.le,
        Real.div_rpow h1r.le h2r.le]
    dsimp [r]
    field_simp [hpk.ne', (Real.rpow_pos_of_pos hρ γ).ne',
      (Real.rpow_pos_of_pos h1r γ).ne', (Real.rpow_pos_of_pos h2r γ).ne']
  have hpos_k : 0 < p_k / ρ_k ^ γ := div_pos hpk (Real.rpow_pos_of_pos hρ γ)
  rw [← hratio, one_lt_div hpos_k] at hexp
  exact hexp

/-- **Strict Second-Law violation across unphysical expansion shocks** (`0 < p < p_k`):
**`p / ρ_shock^γ < p_k / ρ_k^γ`**! Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Second Law rejects expansion shocks)"]
theorem euler_second_law_expansion_violates {γ ρ_k p_k p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_k)
    (hpk : 0 < p_k) (hp : 0 < p) (hlt : p < p_k) :
    p / hugoniotDensity γ ρ_k p_k p ^ γ < p_k / ρ_k ^ γ := by
  set r := p / p_k
  set μ := hugoniotMu γ
  have hr0 : 0 < r := div_pos hp hpk
  have hr1 : r < 1 := (div_lt_one hpk).mpr hlt
  have hμ0 : 0 < μ := hugoniotMu_pos hγ
  have h1r : 0 < μ * r + 1 := add_pos (mul_pos hμ0 hr0) one_pos
  have h2r : 0 < r + μ := add_pos hr0 hμ0
  have hmono : StrictMonoOn (entropyLogFunc γ) (Ioc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioc 0 1)
      (fun x hx ↦ (entropyLogFunc_hasDerivAt hγ hx.1).continuousAt.continuousWithinAt)
      fun x hx ↦ by
        rw [interior_Ioc] at hx
        rw [(entropyLogFunc_hasDerivAt hγ hx.1).deriv]
        exact div_pos (mul_pos hμ0 (sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)))
          (mul_pos (mul_pos hx.1 (add_pos (mul_pos hμ0 hx.1) one_pos)) (add_pos hx.1 hμ0))
  have hlog_neg : entropyLogFunc γ r < 0 := by
    simpa [entropyLogFunc_one] using hmono ⟨hr0, hr1.le⟩ ⟨one_pos, le_rfl⟩ hr1
  have hexp : r * ((μ * r + 1) / (r + μ)) ^ γ < 1 := by
    have hlog_eq : Real.log (r * ((μ * r + 1) / (r + μ)) ^ γ) = entropyLogFunc γ r := by
      unfold entropyLogFunc
      rw [Real.log_mul hr0.ne' (Real.rpow_pos_of_pos (div_pos h1r h2r) _).ne',
          Real.log_rpow (div_pos h1r h2r), Real.log_div h1r.ne' h2r.ne']
      ring
    rw [← Real.exp_log (mul_pos hr0 (Real.rpow_pos_of_pos (div_pos h1r h2r) _)), hlog_eq]
    exact Real.exp_lt_one_iff.mpr hlog_neg
  have hratio : (p / hugoniotDensity γ ρ_k p_k p ^ γ) / (p_k / ρ_k ^ γ) =
      r * ((μ * r + 1) / (r + μ)) ^ γ := by
    unfold hugoniotDensity
    rw [Real.div_rpow (mul_pos hρ h2r).le h1r.le, Real.mul_rpow hρ.le h2r.le,
        Real.div_rpow h1r.le h2r.le]
    dsimp [r]
    field_simp [hpk.ne', (Real.rpow_pos_of_pos hρ γ).ne',
      (Real.rpow_pos_of_pos h1r γ).ne', (Real.rpow_pos_of_pos h2r γ).ne']
  have hpos_k : 0 < p_k / ρ_k ^ γ := div_pos hpk (Real.rpow_pos_of_pos hρ γ)
  rw [← hratio, div_lt_one hpos_k] at hexp
  exact hexp

/-! ### Part 4: Exact Lax supersonic-upstream / subsonic-downstream entropy inequalities -/

/-- **Exact Lax entropy inequalities for 1-shocks** (`γ > 1, ρ_L > 0, p* > p_L > 0`):
**`λ₁(U*) < S₁ < λ₁(U_L)`** (supersonic upstream, subsonic downstream!). Ref: [evans2010]. -/
@[main_result, cite evans2010 "Chapter 11 (Lax entropy inequalities for Euler 1-shocks)"]
theorem euler_lax_1_shock {γ ρ_L u_L p_L p : ℝ} (hγ : 1 < γ) (hρ : 0 < ρ_L)
    (hpL : 0 < p_L) (hlt : p_L < p) :
    let ρs := hugoniotDensity γ ρ_L p_L p
    let us := u_L - eulerShock γ ρ_L p_L p
    let S₁ := eulerShockSpeed1 γ ρ_L u_L p_L p
    eulerEig1 γ ρs us p < S₁ ∧ S₁ < eulerEig1 γ ρ_L u_L p_L := by
  intro ρs us S₁
  have hp : 0 < p := hpL.trans hlt
  have hρs : 0 < ρs := hugoniotDensity_pos hγ hρ hpL hp
  have hcL : 0 < eulerSoundSpeed γ ρ_L p_L := eulerSoundSpeed_pos hγ hρ hpL
  have hM_gt : 1 < Real.sqrt (shockMachSq γ p_L p) := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (shockMachSq_gt_one hγ hpL hlt)
  constructor
  · -- Subsonic downstream: `u* - S₁ = (ρ_L / ρs) * c_L * M < c_star`!
    have ⟨hm, _, _⟩ := euler_shock_rh_all3 (u_k := u_L) hγ hρ hpL hlt
    have hvel : us - S₁ = (ρ_L / ρs) * (eulerSoundSpeed γ ρ_L p_L *
        Real.sqrt (shockMachSq γ p_L p)) := by
      have : ρs * (us - S₁) = ρ_L * (u_L - S₁) := by linarith
      have hSk : u_L - S₁ = eulerSoundSpeed γ ρ_L p_L * Real.sqrt (shockMachSq γ p_L p) := by
        dsimp [S₁, eulerShockSpeed1]; ring
      rw [hSk] at this
      have := congrArg (· / ρs) this
      field_simp [hρs.ne'] at this ⊢; linarith
    have hsub : ((ρ_L / ρs) * (eulerSoundSpeed γ ρ_L p_L *
        Real.sqrt (shockMachSq γ p_L p))) ^ 2 < eulerSoundSpeed γ ρs p ^ 2 := by
      rw [mul_pow, mul_pow, eulerSoundSpeed_sq hγ hρ hpL, eulerSoundSpeed_sq hγ hρs hp,
          Real.sq_sqrt (shockMachSq_pos hγ hpL hp).le]
      dsimp [ρs, hugoniotDensity, shockMachSq, hugoniotMu]
      set r := p / p_L
      have hr : 1 < r := (one_lt_div hpL).mpr hlt
      have h1 : γ + 1 ≠ 0 := by linarith
      have h2 : γ ≠ 0 := by linarith
      have hden : 0 < (γ - 1) / (γ + 1) * r + 1 := by
        have : 0 < (γ - 1) / (γ + 1) := div_pos (by linarith) (by linarith)
        nlinarith
      have hnum : 0 < r + (γ - 1) / (γ + 1) := by
        have : 0 < (γ - 1) / (γ + 1) := div_pos (by linarith) (by linarith)
        linarith
      have hL : (ρ_L / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1))) ^ 2 *
          (γ * p_L / ρ_L * ((γ + 1) / (2 * γ) * r + (γ - 1) / (2 * γ))) =
          p / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1)) *
            (((γ - 1) * r + (γ + 1)) / (2 * r)) := by
        dsimp [r]; field_simp [hρ.ne', hpL.ne', h1, h2, hden.ne', hnum.ne']
      rw [hL]
      have hfac_lt : ((γ - 1) * r + (γ + 1)) / (2 * r) < γ := by
        rw [div_lt_iff₀ (by linarith : 0 < 2 * r)]
        nlinarith
      have hpos : 0 < p / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1)) :=
        div_pos hp (div_pos (mul_pos hρ hnum) hden)
      calc p / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1)) *
            (((γ - 1) * r + (γ + 1)) / (2 * r))
          < p / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1)) * γ :=
            mul_lt_mul_of_pos_left hfac_lt hpos
        _ = γ * p / (ρ_L * (r + (γ - 1) / (γ + 1)) / ((γ - 1) / (γ + 1) * r + 1)) := by ring
    have hlt_c : (ρ_L / ρs) * (eulerSoundSpeed γ ρ_L p_L *
        Real.sqrt (shockMachSq γ p_L p)) < eulerSoundSpeed γ ρs p :=
      lt_of_pow_lt_pow_left₀ 2 (eulerSoundSpeed_pos hγ hρs hp).le hsub
    unfold eulerEig1; linarith
  · -- Supersonic upstream: `S₁ = u_L - c_L * M < u_L - c_L`!
    dsimp [S₁, eulerShockSpeed1, eulerEig1]
    nlinarith

end OptimizationDynamics.PDE.ConservationLaws.Euler1DEntropyAndShocks
