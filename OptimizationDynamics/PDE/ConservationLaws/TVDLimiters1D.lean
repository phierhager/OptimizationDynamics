/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific
import Mathlib.Tactic.Positivity.Finset
import Mathlib.Tactic.Ring.RingNF

/-!
# Harten TVD Theorem, Sweby Flux Limiters, and Godunov's Order Barrier

This module formalizes high-resolution total-variation-diminishing (TVD) schemes and the linear
monotonicity-order barrier for 1D advection `u_t + a u_x = 0` (Godunov 1959; Harten 1983;
Sweby 1984; LeVeque 2002, Chapter 6):

1. **Harten (1983) TVD sufficient theorem** on periodic grids `Fin N → ℝ` (`[NeZero N]`):
   - `hartenStep C D u j = u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))`.
   - `harten_tvd`: `0 ≤ C`, `0 ≤ D`, `C + D ≤ 1` yields `TV(hartenStep C D u) ≤ TV(u)`.
   - `harten_monotone_preserving`: preserves nondecreasing differences `0 ≤ u (j + 1) - u j`.
   - `harten_max_principle`: under `C j + D (j - 1) ≤ 1`, preserves any box `[m, M]`.
2. **Sweby (1984) second-order TVD flux-limiter region**:
   - `IsSwebyTVD φ` and `IsSwebySecondOrder φ`.
   - `sweby_coeff_bounds`: exact sharp bounds `ν² ≤ D ≤ 1 - (1 - ν)² ≤ 1` for all `ν ∈ (0, 1]`.
   - All 4 classic limiters proven `IsSwebySecondOrder`:
     `minmodLimiter`, `vanLeerLimiter`, `superbeeLimiter`, and `mcLimiter`.
3. **Godunov (1959) order barrier theorem**:
   - `godunov_order_barrier`: every linear 3-point conservative second-order scheme equals
     Lax–Wendroff `(ν(ν+1)/2, 1 - ν², ν(ν-1)/2)`, whose right weight is strictly negative for
     every `ν ∈ (0, 1)`.
   - `laxWendroff_step_oscillation`: exact `Fin 8` periodic step profile at `ν = 1 / 2` gives
     undershoot `-1 / 8 < 0`, overshoot `9 / 8 > 1`, and strict TV increase `5 / 2 > 2`.

Background references: [evans2010], Harten (1983), Sweby (1984), and LeVeque (2002).
-/

@[expose] public section

noncomputable section

open BigOperators Finset

namespace OptimizationDynamics.PDE.ConservationLaws.TVDLimiters

section FinPeriodicHelpers

private lemma fin_sub_add_cancel {N : ℕ} [NeZero N] (j : Fin N) : j - 1 + 1 = j := by
  have hN : 0 < N := NeZero.pos N
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_sub, Fin.val_one']
  by_cases h1 : N = 1
  · subst h1; omega
  · rw [Nat.mod_eq_of_lt (by omega : 1 < N)]
    by_cases hj0 : j.1 = 0
    · rw [hj0, add_zero, Nat.mod_eq_of_lt (by omega : N - 1 < N),
        Nat.sub_add_cancel hN, Nat.mod_self]
    · have hsub : (N - 1 + j.1) % N = j.1 - 1 := by
        rw [Nat.mod_eq_sub_mod (by omega : N ≤ N - 1 + j.1),
          show N - 1 + j.1 - N = j.1 - 1 by omega, Nat.mod_eq_of_lt (by omega)]
      rw [hsub, Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.2]

private lemma fin_add_sub_cancel {N : ℕ} [NeZero N] (j : Fin N) : j + 1 - 1 = j := by
  have hN : 0 < N := NeZero.pos N
  apply Fin.ext
  simp only [Fin.val_add, Fin.val_sub, Fin.val_one']
  by_cases h1 : N = 1
  · subst h1; omega
  · rw [Nat.mod_eq_of_lt (by omega : 1 < N)]
    by_cases hlast : j.1 + 1 = N
    · rw [hlast, Nat.mod_self, add_zero, Nat.mod_eq_of_lt (by omega : N - 1 < N)]; omega
    · rw [Nat.mod_eq_of_lt (by omega : j.1 + 1 < N),
        Nat.mod_eq_sub_mod (by omega : N ≤ N - 1 + (j.1 + 1)),
        show N - 1 + (j.1 + 1) - N = j.1 by omega, Nat.mod_eq_of_lt j.2]

private lemma sum_shift_add {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∑ j : Fin N, f (j + 1) = ∑ j : Fin N, f j :=
  Equiv.sum_comp ⟨fun j ↦ j + 1, fun j ↦ j - 1, fin_add_sub_cancel, fin_sub_add_cancel⟩ f

private lemma sum_shift_sub {N : ℕ} [NeZero N] (f : Fin N → ℝ) :
    ∑ j : Fin N, f (j - 1) = ∑ j : Fin N, f j :=
  Equiv.sum_comp ⟨fun j ↦ j - 1, fun j ↦ j + 1, fin_sub_add_cancel, fin_add_sub_cancel⟩ f

end FinPeriodicHelpers

section HartenTVD

/-- Periodic total variation `TV(u) = ∑ j, |u (j + 1) - u j|`. -/
def tvPeriodic {N : ℕ} [NeZero N] (u : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, |u (j + 1) - u j|

/-- Harten (1983) incremental-form update:
`u^{n+1}_j = u_j + C_j (u_{j+1} - u_j) - D_{j-1} (u_j - u_{j-1})`. -/
def hartenStep {N : ℕ} [NeZero N] (C D u : Fin N → ℝ) (j : Fin N) : ℝ :=
  u j + C j * (u (j + 1) - u j) - D (j - 1) * (u j - u (j - 1))

/-- Exact incremental forward-difference identity for Harten's scheme. -/
lemma hartenStep_diff_eq {N : ℕ} [NeZero N] (C D u : Fin N → ℝ) (j : Fin N) :
    hartenStep C D u (j + 1) - hartenStep C D u j =
      (1 - C j - D j) * (u (j + 1) - u j) +
      C (j + 1) * (u (j + 1 + 1) - u (j + 1)) +
      D (j - 1) * (u j - u (j - 1)) := by
  unfold hartenStep
  rw [fin_add_sub_cancel]
  ring

/-- **Harten's (1983) TVD sufficient theorem**:
if `0 ≤ C j`, `0 ≤ D j`, and `C j + D j ≤ 1` for every `j : Fin N`, then
**`tvPeriodic (hartenStep C D u) ≤ tvPeriodic u`**! -/
@[main_result, folklore]
theorem harten_tvd {N : ℕ} [NeZero N] {C D : Fin N → ℝ} (u : Fin N → ℝ)
    (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j) (hCD : ∀ j, C j + D j ≤ 1) :
    tvPeriodic (hartenStep C D u) ≤ tvPeriodic u := by
  let Δ : Fin N → ℝ := fun j ↦ u (j + 1) - u j
  have hpt : ∀ j : Fin N,
      |hartenStep C D u (j + 1) - hartenStep C D u j| ≤
        (1 - C j - D j) * |Δ j| + C (j + 1) * |Δ (j + 1)| + D (j - 1) * |Δ (j - 1)| := by
    intro j
    have heq := hartenStep_diff_eq C D u j
    have hΔm : u j - u (j - 1) = Δ (j - 1) := by dsimp [Δ]; rw [fin_sub_add_cancel]
    rw [heq, hΔm]
    calc |(1 - C j - D j) * Δ j + C (j + 1) * Δ (j + 1) + D (j - 1) * Δ (j - 1)|
        ≤ |(1 - C j - D j) * Δ j + C (j + 1) * Δ (j + 1)| + |D (j - 1) * Δ (j - 1)| :=
          abs_add_le _ _
      _ ≤ |(1 - C j - D j) * Δ j| + |C (j + 1) * Δ (j + 1)| + |D (j - 1) * Δ (j - 1)| := by
          linarith [abs_add_le ((1 - C j - D j) * Δ j) (C (j + 1) * Δ (j + 1))]
      _ = (1 - C j - D j) * |Δ j| + C (j + 1) * |Δ (j + 1)| + D (j - 1) * |Δ (j - 1)| := by
          rw [abs_mul, abs_mul, abs_mul,
            abs_of_nonneg (by linarith [hCD j]), abs_of_nonneg (hC (j + 1)),
            abs_of_nonneg (hD (j - 1))]
  unfold tvPeriodic
  calc ∑ j : Fin N, |hartenStep C D u (j + 1) - hartenStep C D u j|
      ≤ ∑ j : Fin N, ((1 - C j - D j) * |Δ j| +
          C (j + 1) * |Δ (j + 1)| + D (j - 1) * |Δ (j - 1)|) :=
        Finset.sum_le_sum fun j _ ↦ hpt j
    _ = ∑ j : Fin N, (1 - C j - D j) * |Δ j| +
        ∑ j : Fin N, C (j + 1) * |Δ (j + 1)| +
        ∑ j : Fin N, D (j - 1) * |Δ (j - 1)| := by
        simp only [Finset.sum_add_distrib]
    _ = ∑ j : Fin N, (1 - C j - D j) * |Δ j| +
        ∑ j : Fin N, C j * |Δ j| +
        ∑ j : Fin N, D j * |Δ j| := by
        rw [sum_shift_add (fun j ↦ C j * |Δ j|), sum_shift_sub (fun j ↦ D j * |Δ j|)]
    _ = ∑ j : Fin N, |Δ j| := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- **Monotonicity preservation** of Harten's scheme (no new local extrema). -/
theorem harten_monotone_preserving {N : ℕ} [NeZero N] {C D u : Fin N → ℝ}
    (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j) (hCD : ∀ j, C j + D j ≤ 1)
    (hmono : ∀ j : Fin N, 0 ≤ u (j + 1) - u j) (j : Fin N) :
    0 ≤ hartenStep C D u (j + 1) - hartenStep C D u j := by
  rw [hartenStep_diff_eq]
  have h1 : 0 ≤ (1 - C j - D j) * (u (j + 1) - u j) :=
    mul_nonneg (by linarith [hCD j]) (hmono j)
  have h2 : 0 ≤ C (j + 1) * (u (j + 1 + 1) - u (j + 1)) :=
    mul_nonneg (hC (j + 1)) (hmono (j + 1))
  have h3 : 0 ≤ D (j - 1) * (u j - u (j - 1)) := by
    have := hmono (j - 1); rw [fin_sub_add_cancel] at this
    exact mul_nonneg (hD (j - 1)) this
  linarith

/-- **Discrete maximum principle** for Harten's scheme under `C j + D (j - 1) ≤ 1`. -/
theorem harten_max_principle {N : ℕ} [NeZero N] {C D u : Fin N → ℝ} {m M : ℝ}
    (hC : ∀ j, 0 ≤ C j) (hD : ∀ j, 0 ≤ D j) (hCD : ∀ j, C j + D (j - 1) ≤ 1)
    (hlo : ∀ j, m ≤ u j) (hhi : ∀ j, u j ≤ M) (j : Fin N) :
    m ≤ hartenStep C D u j ∧ hartenStep C D u j ≤ M := by
  have hrew : hartenStep C D u j =
      (1 - C j - D (j - 1)) * u j + C j * u (j + 1) + D (j - 1) * u (j - 1) := by
    unfold hartenStep; ring
  have hw0 : 0 ≤ 1 - C j - D (j - 1) := by linarith [hCD j]
  rw [hrew]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left (hlo j) hw0,
      mul_le_mul_of_nonneg_left (hlo (j + 1)) (hC j),
      mul_le_mul_of_nonneg_left (hlo (j - 1)) (hD (j - 1))]
  · nlinarith [mul_le_mul_of_nonneg_left (hhi j) hw0,
      mul_le_mul_of_nonneg_left (hhi (j + 1)) (hC j),
      mul_le_mul_of_nonneg_left (hhi (j - 1)) (hD (j - 1))]

end HartenTVD

section SwebyLimiters

/-- **Sweby (1984) TVD flux-limiter admissibility condition**:
`φ(r) = 0` for `r ≤ 0`, and `0 ≤ φ(r) ≤ min(2, 2 r)` for `r > 0`. -/
def IsSwebyTVD (φ : ℝ → ℝ) : Prop :=
  (∀ r ≤ 0, φ r = 0) ∧ (∀ r > 0, 0 ≤ φ r ∧ φ r ≤ 2 ∧ φ r ≤ 2 * r)

/-- **Sweby (1984) second-order TVD flux-limiter region**:
`IsSwebyTVD φ`, `φ 1 = 1`, and `min r 1 ≤ φ r ≤ max r 1` for all `r > 0`. -/
def IsSwebySecondOrder (φ : ℝ → ℝ) : Prop :=
  IsSwebyTVD φ ∧ φ 1 = 1 ∧ (∀ r > 0, min r 1 ≤ φ r ∧ φ r ≤ max r 1)

/-- Normalized limiter quotient `ψ(r) = φ(r) / r` for `r > 0`, `0` for `r ≤ 0`. -/
def swebyPsi (φ : ℝ → ℝ) (r : ℝ) : ℝ :=
  if r ≤ 0 then 0 else φ r / r

/-- **Exact sharp Sweby coefficient bounds**:
for any `IsSwebyTVD φ` and CFL `ν ∈ (0, 1]`, the incremental coefficient
`D = ν * (1 + (1 / 2) * (1 - ν) * (ψ(r₁) - φ(r₂)))` satisfies
**`ν² ≤ D ∧ D ≤ 1 - (1 - ν)² ∧ 0 ≤ D ∧ D ≤ 1`**! -/
@[main_result, folklore]
theorem sweby_coeff_bounds {φ : ℝ → ℝ} (hφ : IsSwebyTVD φ)
    {ν : ℝ} (hν0 : 0 < ν) (hν1 : ν ≤ 1) (r₁ r₂ : ℝ) :
    let D := ν * (1 + (1 / 2 : ℝ) * (1 - ν) * (swebyPsi φ r₁ - φ r₂))
    ν ^ 2 ≤ D ∧ D ≤ 1 - (1 - ν) ^ 2 ∧ 0 ≤ D ∧ D ≤ 1 := by
  intro D
  have hpsi : 0 ≤ swebyPsi φ r₁ ∧ swebyPsi φ r₁ ≤ 2 := by
    unfold swebyPsi
    split_ifs with h
    · norm_num
    · have hp : 0 < r₁ := lt_of_not_ge h
      have ⟨h1, _, h3⟩ := hφ.2 r₁ hp
      exact ⟨div_nonneg h1 hp.le, (div_le_iff₀ hp).mpr h3⟩
  have hphi : 0 ≤ φ r₂ ∧ φ r₂ ≤ 2 := by
    by_cases h : r₂ ≤ 0
    · rw [hφ.1 r₂ h]; norm_num
    · have ⟨h1, h2, _⟩ := hφ.2 r₂ (lt_of_not_ge h)
      exact ⟨h1, h2⟩
  have hlow : ν ^ 2 ≤ D := by
    have hcoeff : 0 ≤ ν * (1 - ν) := mul_nonneg hν0.le (sub_nonneg.mpr hν1)
    dsimp [D]; nlinarith [mul_nonneg hcoeff (by linarith [hpsi.1, hphi.2] :
      0 ≤ swebyPsi φ r₁ - φ r₂ + 2)]
  have hhi : D ≤ 1 - (1 - ν) ^ 2 := by
    have hcoeff : 0 ≤ ν * (1 - ν) := mul_nonneg hν0.le (sub_nonneg.mpr hν1)
    dsimp [D]; nlinarith [mul_nonneg hcoeff (by linarith [hpsi.2, hphi.1] :
      0 ≤ 2 - (swebyPsi φ r₁ - φ r₂))]
  exact ⟨hlow, hhi, by nlinarith, by nlinarith⟩

/-- Minmod flux limiter `φ_MM(r) = max 0 (min 1 r)`. -/
def minmodLimiter (r : ℝ) : ℝ := max 0 (min 1 r)

/-- Van Leer flux limiter `φ_VL(r) = (r + |r|) / (1 + |r|)`. -/
def vanLeerLimiter (r : ℝ) : ℝ := (r + |r|) / (1 + |r|)

/-- Superbee flux limiter `φ_SB(r) = max 0 (max (min (2 r) 1) (min r 2))`. -/
def superbeeLimiter (r : ℝ) : ℝ := max 0 (max (min (2 * r) 1) (min r 2))

/-- Monotonized Central (MC) flux limiter `φ_MC(r) = max 0 (min ((1 + r) / 2) (min 2 (2 r)))`. -/
def mcLimiter (r : ℝ) : ℝ := max 0 (min ((1 + r) / 2) (min 2 (2 * r)))

theorem minmod_isSwebySecondOrder : IsSwebySecondOrder minmodLimiter := by
  refine ⟨⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · unfold minmodLimiter; rw [min_eq_right (by linarith), max_eq_left hr]
  · unfold minmodLimiter
    exact ⟨le_max_left _ _,
      max_le (by norm_num) ((min_le_left _ _).trans (by norm_num)),
      max_le (by linarith) ((min_le_right _ _).trans (by linarith))⟩
  · unfold minmodLimiter; norm_num
  · unfold minmodLimiter
    constructor
    · exact (min_comm r 1 ▸ le_max_right 0 (min 1 r))
    · exact max_le (le_trans (by linarith) (le_max_left r 1))
        (by rcases le_total r 1 with h | h
            · rw [min_eq_right h, max_eq_right h]; linarith
            · rw [min_eq_left h, max_eq_left h]; exact h)

theorem vanLeer_isSwebySecondOrder : IsSwebySecondOrder vanLeerLimiter := by
  refine ⟨⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · unfold vanLeerLimiter; rw [abs_of_nonpos hr]; simp
  · unfold vanLeerLimiter; rw [abs_of_pos hr]
    have hd : 0 < 1 + r := by linarith
    refine ⟨by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ hd]; linarith
    · rw [div_le_iff₀ hd]; nlinarith
  · unfold vanLeerLimiter; norm_num
  · unfold vanLeerLimiter; rw [abs_of_pos hr]
    have hd : 0 < 1 + r := by linarith
    rcases le_total r 1 with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨(le_div_iff₀ hd).mpr (by nlinarith), (div_le_iff₀ hd).mpr (by linarith)⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨(le_div_iff₀ hd).mpr (by linarith), (div_le_iff₀ hd).mpr (by nlinarith)⟩

theorem superbee_isSwebySecondOrder : IsSwebySecondOrder superbeeLimiter := by
  refine ⟨⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · unfold superbeeLimiter
    exact max_eq_left (max_le ((min_le_left _ _).trans (by linarith))
      ((min_le_left _ _).trans (by linarith)))
  · unfold superbeeLimiter
    exact ⟨le_max_left _ _,
      max_le (by norm_num) (max_le ((min_le_right _ _).trans (by norm_num)) (min_le_right _ _)),
      max_le (by linarith) (max_le (min_le_left _ _) ((min_le_left _ _).trans (by linarith)))⟩
  · unfold superbeeLimiter; norm_num
  · unfold superbeeLimiter
    rcases le_total r 1 with h | h
    · rw [min_eq_left h, max_eq_right h]
      constructor
      · exact le_trans (le_min le_rfl (by linarith : r ≤ 2))
          (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact max_le (by norm_num) (max_le (min_le_right _ _) ((min_le_left _ _).trans h))
    · rw [min_eq_right h, max_eq_left h]
      constructor
      · exact le_trans (le_min (by linarith) le_rfl) (le_trans (le_max_left _ _) (le_max_right _ _))
      · exact max_le (by linarith) (max_le ((min_le_right _ _).trans h) (min_le_left _ _))

theorem mc_isSwebySecondOrder : IsSwebySecondOrder mcLimiter := by
  refine ⟨⟨fun r hr ↦ ?_, fun r hr ↦ ?_⟩, ?_, fun r hr ↦ ?_⟩
  · unfold mcLimiter
    exact max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans (by linarith)))
  · unfold mcLimiter
    exact ⟨le_max_left _ _,
      max_le (by norm_num) ((min_le_right _ _).trans (min_le_left _ _)),
      max_le (by linarith) ((min_le_right _ _).trans (min_le_right _ _))⟩
  · unfold mcLimiter; norm_num
  · unfold mcLimiter
    rcases le_total r 1 with h | h
    · rw [min_eq_left h, max_eq_right h]
      exact ⟨le_trans (le_min (by linarith) (le_min (by linarith) (by linarith)))
        (le_max_right _ _), max_le (by norm_num) ((min_le_left _ _).trans (by linarith))⟩
    · rw [min_eq_right h, max_eq_left h]
      exact ⟨le_trans (le_min (by linarith) (le_min (by norm_num) (by linarith)))
        (le_max_right _ _), max_le (by linarith) ((min_le_left _ _).trans (by linarith))⟩

end SwebyLimiters

section GodunovOrderBarrier

/-- **Godunov's (1959) Order Barrier Theorem**:
for ANY linear 3-point conservative advection scheme `u^{n+1}_j = c₋ u_{j-1} + c₀ u_j + c₊ u_{j+1}`
with CFL `ν ∈ (0, 1)`:
1. Order-1 consistency (`c₋ + c₀ + c₊ = 1`, `c₋ - c₊ = ν`) and order-2 accuracy (`c₋ + c₊ = ν²`)
   **uniquely force the Lax–Wendroff coefficients** `(ν(ν+1)/2, 1 - ν², ν(ν-1)/2)`.
2. The right coefficient `c₊ = ν(ν - 1) / 2` is **strictly negative** for every `ν ∈ (0, 1)`.
3. Therefore, **NO linear 3-point scheme is both monotone (`c₋, c₀, c₊ ≥ 0`) and second-order
   accurate**! -/
@[main_result, folklore]
theorem godunov_order_barrier {cM c0 cP ν : ℝ} (hν0 : 0 < ν) (hν1 : ν < 1)
    (hsum : cM + c0 + cP = 1) (h1 : cM - cP = ν) (h2 : cM + cP = ν ^ 2) :
    (cM = ν * (ν + 1) / 2 ∧ c0 = 1 - ν ^ 2 ∧ cP = ν * (ν - 1) / 2) ∧
    cP < 0 ∧
    ¬ (0 ≤ cM ∧ 0 ≤ c0 ∧ 0 ≤ cP) := by
  have hcM : cM = ν * (ν + 1) / 2 := by linarith
  have hc0 : c0 = 1 - ν ^ 2 := by linarith
  have hcP : cP = ν * (ν - 1) / 2 := by linarith
  have hneg : cP < 0 := by rw [hcP]; nlinarith
  exact ⟨⟨hcM, hc0, hcP⟩, hneg, fun ⟨_, _, hge⟩ ↦ by linarith⟩

/-- One step of the linear 3-point periodic Lax–Wendroff scheme at CFL `ν`. -/
def laxWendroffStep {N : ℕ} [NeZero N] (ν : ℝ) (u : Fin N → ℝ) (j : Fin N) : ℝ :=
  (ν * (ν + 1) / 2) * u (j - 1) + (1 - ν ^ 2) * u j + (ν * (ν - 1) / 2) * u (j + 1)

/-- **Sharp Lax–Wendroff oscillation counterexample** on a periodic `Fin 8` unit step at `ν = 1/2`:
- Initial TV is exactly `2`, with values in `[0, 1]`.
- After 1 Lax–Wendroff step: spurious undershoot **`u^1_3 = -1 / 8 < 0`**, overshoot
  **`u^1_7 = 9 / 8 > 1`**, and strict TV increase **`TV(u^1) = 5 / 2 > 2 = TV(u^0)`**! -/
@[main_result, folklore]
theorem laxWendroff_step_oscillation :
    let u : Fin 8 → ℝ := ![0, 0, 0, 0, 1, 1, 1, 1]
    tvPeriodic u = 2 ∧
    laxWendroffStep (1 / 2) u 3 = -(1 / 8 : ℝ) ∧
    laxWendroffStep (1 / 2) u 7 = 9 / 8 ∧
    tvPeriodic (laxWendroffStep (1 / 2) u) = 5 / 2 := by
  intro u
  have htv0 : tvPeriodic u = 2 := by
    simp only [tvPeriodic, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [u]; norm_num
  have h3 : laxWendroffStep (1 / 2) u 3 = -(1 / 8 : ℝ) := by
    unfold laxWendroffStep; simp [u]; norm_num
  have h7 : laxWendroffStep (1 / 2) u 7 = 9 / 8 := by
    unfold laxWendroffStep; simp [u]; norm_num
  have htv1 : tvPeriodic (laxWendroffStep (1 / 2) u) = 5 / 2 := by
    simp only [tvPeriodic, laxWendroffStep, Fin.sum_univ_succ, Fin.sum_univ_zero]
    simp [u]; norm_num
  exact ⟨htv0, h3, h7, htv1⟩

end GodunovOrderBarrier

end OptimizationDynamics.PDE.ConservationLaws.TVDLimiters
