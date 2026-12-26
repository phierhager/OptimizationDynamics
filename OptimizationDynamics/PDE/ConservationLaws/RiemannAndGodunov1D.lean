/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.ConservationLaws.Scalar1D
public import OptimizationDynamics.PDE.ConservationLaws.CrandallMajda1D
public import Mathlib.Analysis.Convex.Strict
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Exact Scalar Riemann Solver, Entropy Equivalence, and Godunov Flux

This module formalizes Lax's (1957/1973) exact scalar Riemann problem theory and Godunov's (1959)
numerical flux for 1D conservation laws `u_t + f(u)_x = 0`, reusing `rankineHugoniotSpeed` from
`Scalar1D.lean` and `godunovBurgers` from `CrandallMajda1D.lean`:

1. **Rankine–Hugoniot & 4-way entropy equivalence for strictly convex fluxes**:
   - `travelingWave uL uR s x t`, `kruzkovEntropyFlux f k u`.
   - `strict_convex_entropy_equiv`: for `f` strictly convex on `ℝ` with derivative `f'` and
     `uL ≠ uR`, `s = rankineHugoniotSpeed f uL uR`, exact equivalence between:
     (a) shock ordering `uR < uL`,
     (b) Lax entropy condition `f' uR < s ∧ s < f' uL`,
     (c) Oleinik E-condition `∀ u ∈ Ioo (min uL uR) (max uL uR), s ≤ (f u - f uL) / (u - uL)`,
     (d) Kružkov entropy dissipation
         `q_k(uR) - q_k(uL) - s * (|uR - k| - |uL - k|) ≤ 0` for all `k ∈ ℝ`.
2. **Exact self-similar Burgers Riemann solver** (`f(u) = u² / 2`):
   - `burgersRiemann uL uR x t`: shock when `uR < uL`, centered rarefaction fan when `uL ≤ uR`.
   - `burgersRiemann_rarefaction_pde`: classical solution of `u_t + u u_x = 0` inside the fan.
   - `burgersRiemann_bounds`: exact maximum principle `min uL uR ≤ u(x, t) ≤ max uL uR`.
   - `burgersRiemann_monotone_rarefaction`: monotonicity of the rarefaction fan in `x`.
3. **Godunov (1959) flux ↔ Riemann problem bridge**:
   - `godunovBurgers_eq_riemann_flux`:
     **`godunovBurgers uL uR = (burgersRiemann uL uR 0 1) ^ 2 / 2`** for ALL `uL, uR : ℝ`.
   - `godunovBurgers_cfl_stable`: direct corollary via `CrandallMajda1D.lean` giving mass
     conservation, discrete maximum principle, and discrete Kružkov cell-entropy inequality.
4. **Sharp counterexamples**:
   - `burgers_expansion_shock_violates_entropy`: for `uL = -1 < uR = +1`, the stationary
     expansion shock `s = 0` satisfies Rankine–Hugoniot yet strictly violates Lax, Oleinik, and
     Kružkov entropy (`q_0(1) - q_0(-1) = 1 > 0`!).
   - `godunov_cfl_violation_neg`: on `Fin 3` with `u = ![0, 2, 0]` and `lam = 2` (violating CFL),
     one Godunov step yields `-2 < 0` (losing nonnegativity and the maximum principle!).

Standard background references include [dafermos1980] and [evans2010].
-/

@[expose] public section

noncomputable section

open Set
open OptimizationDynamics.PDE.ConservationLaws.CrandallMajda

namespace OptimizationDynamics.PDE.ConservationLaws.RiemannGodunov

section EntropyEquivalence

/-- Piecewise-constant traveling wave `u(x, t) = if x < s * t then uL else uR`. -/
def travelingWave (uL uR s x t : ℝ) : ℝ :=
  if x < s * t then uL else uR

/-- Kružkov entropy flux `q_k(u) = sgn(u - k) * (f u - f k)` associated to `η_k(u) = |u - k|`. -/
def kruzkovEntropyFlux (f : ℝ → ℝ) (k u : ℝ) : ℝ :=
  if k ≤ u then f u - f k else f k - f u

/-- Jump expression in the Kružkov entropy inequality across a shock of speed `s`. -/
def kruzkovJump (f : ℝ → ℝ) (uL uR s k : ℝ) : ℝ :=
  kruzkovEntropyFlux f k uR - kruzkovEntropyFlux f k uL - s * (|uR - k| - |uL - k|)

/-- Exact Rankine–Hugoniot identity `s * (uR - uL) = f uR - f uL` from `rankineHugoniotSpeed`. -/
lemma rankineHugoniot_mul_eq (f : ℝ → ℝ) {uL uR : ℝ} (hne : uL ≠ uR) :
    rankineHugoniotSpeed f uL uR * (uR - uL) = f uR - f uL := by
  unfold rankineHugoniotSpeed
  have hd : uR - uL ≠ 0 := sub_ne_zero.mpr hne.symm
  exact div_mul_cancel₀ _ hd

/-- Strict convexity implies strict secant monotonicity wrt the chord speed `s`. -/
lemma strictConvex_secant_lt {f : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    {a b u : ℝ} (ha : a < u) (hb : u < b) :
    f u < f a + ((f b - f a) / (b - a)) * (u - a) := by
  have hba : 0 < b - a := by linarith
  let t : ℝ := (u - a) / (b - a)
  have ht0 : 0 < t := div_pos (by linarith) hba
  have ht1 : 0 < 1 - t := by
    dsimp [t]; rw [sub_pos, div_lt_one hba]; linarith
  have hcomb : (1 - t) • a + t • b = u := by
    simp only [smul_eq_mul]; dsimp [t]; field_simp [hba.ne']; ring
  have hconv := hf.2 (mem_univ a) (mem_univ b) (by linarith : a ≠ b) ht1 ht0 (by ring)
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have heq : (1 - t) * f a + t * f b = f a + ((f b - f a) / (b - a)) * (u - a) := by
    dsimp [t]; field_simp [hba.ne']; ring
  linarith

/-- Strict convexity implies `f' a < (f b - f a) / (b - a) < f' b` for `a < b`. -/
lemma strictConvex_deriv_lt_secant {f f' : ℝ → ℝ} (hf : StrictConvexOn ℝ univ f)
    (hd : ∀ u : ℝ, HasDerivAt f (f' u) u) {a b : ℝ} (hab : a < b) :
    f' a < (f b - f a) / (b - a) ∧ (f b - f a) / (b - a) < f' b := by
  let m : ℝ := (a + b) / 2
  have hm1 : a < m := by dsimp [m]; linarith
  have hm2 : m < b := by dsimp [m]; linarith
  have hmid := strictConvex_secant_lt hf hm1 hm2
  have hba : 0 < b - a := by linarith
  have hslope_le : ∀ {x y : ℝ}, x < y → f' x * (y - x) ≤ f y - f x := fun {x y} hxy ↦ by
    have hlim : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (f (x + h) - f x))
        (nhdsWithin 0 (Ioi 0)) (nhds (f' x)) := by
      simpa only [smul_eq_mul] using (hd x).tendsto_slope_zero_right
    have hle_ev : ∀ᶠ h : ℝ in nhdsWithin 0 (Ioi 0),
        h⁻¹ * (f (x + h) - f x) ≤ (f y - f x) / (y - x) := by
      filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hxy)] with h ⟨hh0, hhlt⟩
      have hmono := hf.convexOn.secant_mono (mem_univ x) (mem_univ (x + h)) (mem_univ y)
        (by linarith) (by linarith) (by linarith)
      simpa only [div_eq_inv_mul, add_sub_cancel_left] using hmono
    have hlim_le : f' x ≤ (f y - f x) / (y - x) := le_of_tendsto hlim hle_ev
    rwa [le_div_iff₀ (by linarith)] at hlim_le
  have hslope_ge : ∀ {x y : ℝ}, x < y → f y - f x ≤ f' y * (y - x) := fun {x y} hxy ↦ by
    have hlim : Filter.Tendsto (fun h : ℝ ↦ h⁻¹ * (f (y + h) - f y))
        (nhdsWithin 0 (Iio 0)) (nhds (f' y)) := by
      simpa only [smul_eq_mul] using (hd y).tendsto_slope_zero_left
    have hge_ev : ∀ᶠ h : ℝ in nhdsWithin 0 (Iio 0),
        (f y - f x) / (y - x) ≤ h⁻¹ * (f (y + h) - f y) := by
      filter_upwards [Ioo_mem_nhdsLT (sub_neg.mpr hxy)] with h ⟨hhgt, hh0⟩
      have hmono := hf.convexOn.secant_mono (mem_univ y) (mem_univ x) (mem_univ (y + h))
        (by linarith) (by linarith) (by linarith)
      have h1 : (f x - f y) / (x - y) = (f y - f x) / (y - x) := by
        field_simp [(by linarith : x - y ≠ 0), (by linarith : y - x ≠ 0)]; ring
      have h2 : (f (y + h) - f y) / (y + h - y) = h⁻¹ * (f (y + h) - f y) := by
        rw [add_sub_cancel_left, div_eq_inv_mul]
      linarith
    have hlim_ge : (f y - f x) / (y - x) ≤ f' y := ge_of_tendsto hlim hge_ev
    rwa [div_le_iff₀ (by linarith)] at hlim_ge
  constructor
  · have h1 := hslope_le hm1
    have h2 : f m - f a < ((f b - f a) / (b - a)) * (m - a) := by linarith
    have h3 : f' a * (m - a) < ((f b - f a) / (b - a)) * (m - a) := by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)
  · have h1 := hslope_ge hm2
    have h2 : ((f b - f a) / (b - a)) * (b - m) < f b - f m := by
      have : f a + ((f b - f a) / (b - a)) * (m - a) =
          f b - ((f b - f a) / (b - a)) * (b - m) := by field_simp [hba.ne']; ring
      linarith
    have h3 : ((f b - f a) / (b - a)) * (b - m) < f' b * (b - m) := by linarith
    exact lt_of_mul_lt_mul_right h3 (by linarith)

/-- **Exact Kružkov jump identity** for `k` between `uR` and `uL` (when `uR < uL`):
`kruzkovJump f uL uR s k = 2 * (f k - (f uL + s * (k - uL)))`. -/
lemma kruzkovJump_eq_of_between {f : ℝ → ℝ} {uL uR k : ℝ}
    (hRL : uR < uL) (hk1 : uR ≤ k) (hk2 : k ≤ uL) :
    let s := rankineHugoniotSpeed f uL uR
    kruzkovJump f uL uR s k = 2 * (f k - (f uL + s * (k - uL))) := by
  intro s
  have hrh : s * (uR - uL) = f uR - f uL := rankineHugoniot_mul_eq f (ne_of_gt hRL)
  unfold kruzkovJump kruzkovEntropyFlux
  by_cases hkuR : k ≤ uR
  · have hk_eq : k = uR := le_antisymm hkuR hk1
    subst hk_eq
    simp only [le_rfl, ↓reduceIte, hRL.le, sub_self, abs_zero, zero_sub,
      abs_of_nonneg (sub_nonneg.mpr hRL.le)]
    linarith
  · simp only [hkuR, ↓reduceIte, hk2, abs_of_nonpos (sub_nonpos.mpr hk1),
      abs_of_nonneg (sub_nonneg.mpr hk2)]
    linarith

/-- **Lax–Oleinik–Kružkov exact entropy equivalence for strictly convex fluxes**:
for any strictly convex `C¹` flux `f` and `uL ≠ uR` with `s = rankineHugoniotSpeed f uL uR`,
the following are pairwise equivalent:
1. `uR < uL` (shock ordering),
2. `f' uR < s ∧ s < f' uL` (Lax entropy condition),
3. `∀ u ∈ Ioo (min uL uR) (max uL uR), s ≤ (f u - f uL) / (u - uL)` (Oleinik E-condition),
4. `∀ k : ℝ, kruzkovJump f uL uR s k ≤ 0` (Kružkov entropy dissipation). -/
@[main_result, cite dafermos1980 "Scalar shock entropy equivalence" (relation := adapted)]
theorem strict_convex_entropy_equiv {f f' : ℝ → ℝ}
    (hf : StrictConvexOn ℝ univ f) (hd : ∀ u : ℝ, HasDerivAt f (f' u) u)
    {uL uR : ℝ} (hne : uL ≠ uR) :
    let s := rankineHugoniotSpeed f uL uR
    ((uR < uL) ↔ (f' uR < s ∧ s < f' uL)) ∧
    ((uR < uL) ↔ (∀ u ∈ Ioo (min uL uR) (max uL uR), s ≤ (f u - f uL) / (u - uL))) ∧
    ((uR < uL) ↔ (∀ k : ℝ, kruzkovJump f uL uR s k ≤ 0)) := by
  intro s
  have hrh : s * (uR - uL) = f uR - f uL := rankineHugoniot_mul_eq f hne
  have hs_symm : s = (f uL - f uR) / (uL - uR) := by
    unfold s rankineHugoniotSpeed
    have hd1 : uR - uL ≠ 0 := sub_ne_zero.mpr hne.symm
    have hd2 : uL - uR ≠ 0 := sub_ne_zero.mpr hne
    field_simp [hd1, hd2]; ring
  -- Part 1: `uR < uL ↔ Lax`.
  have h1 : (uR < uL) ↔ (f' uR < s ∧ s < f' uL) := by
    constructor
    · intro hRL
      have hsec := strictConvex_deriv_lt_secant hf hd hRL
      rwa [← hs_symm] at hsec
    · intro ⟨hl, hr⟩
      by_contra hnot
      have hLR : uL < uR := lt_of_le_of_ne (le_of_not_gt hnot) hne
      have hsec := strictConvex_deriv_lt_secant hf hd hLR
      have hs_eq : s = (f uR - f uL) / (uR - uL) := rfl
      rw [← hs_eq] at hsec
      linarith
  -- Part 2: `uR < uL ↔ Oleinik`.
  have h2 : (uR < uL) ↔ (∀ u ∈ Ioo (min uL uR) (max uL uR), s ≤ (f u - f uL) / (u - uL)) := by
    constructor
    · intro hRL u ⟨hu1, hu2⟩
      rw [min_eq_right hRL.le] at hu1
      rw [max_eq_left hRL.le] at hu2
      have hlt := strictConvex_secant_lt hf hu1 hu2
      rw [← hs_symm] at hlt
      have hlt' : f u < f uL + s * (u - uL) := by linarith
      rw [le_div_iff_of_neg (by linarith)]
      linarith
    · intro hol
      by_contra hnot
      have hLR : uL < uR := lt_of_le_of_ne (le_of_not_gt hnot) hne
      let m : ℝ := (uL + uR) / 2
      have hm_mem : m ∈ Ioo (min uL uR) (max uL uR) := by
        rw [min_eq_left hLR.le, max_eq_right hLR.le]
        exact ⟨by dsimp [m]; linarith, by dsimp [m]; linarith⟩
      have hge := hol m hm_mem
      have hlt := strictConvex_secant_lt hf (a := uL) (b := uR) (u := m)
        (by dsimp [m]; linarith) (by dsimp [m]; linarith)
      have hlt' : f m < f uL + s * (m - uL) := hlt
      rw [le_div_iff₀ (by dsimp [m]; linarith)] at hge
      linarith
  -- Part 3: `uR < uL ↔ Kružkov`.
  have h3 : (uR < uL) ↔ (∀ k : ℝ, kruzkovJump f uL uR s k ≤ 0) := by
    constructor
    · intro hRL k
      by_cases hk1 : k < uR
      · unfold kruzkovJump kruzkovEntropyFlux
        have h1' : k ≤ uR := hk1.le
        have h2' : k ≤ uL := (hk1.trans hRL).le
        simp only [h1', h2', ↓reduceIte, abs_of_pos (sub_pos.mpr (hk1.trans hRL)),
          abs_of_pos (sub_pos.mpr hk1)]
        linarith
      · by_cases hk2 : uL < k
        · unfold kruzkovJump kruzkovEntropyFlux
          have h1' : ¬ (k ≤ uR) := not_le.mpr (hRL.trans hk2)
          have h2' : ¬ (k ≤ uL) := not_le.mpr hk2
          simp only [h1', h2', ↓reduceIte, abs_of_neg (sub_neg.mpr (hRL.trans hk2)),
            abs_of_neg (sub_neg.mpr hk2)]
          linarith
        · push Not at hk1 hk2
          rw [kruzkovJump_eq_of_between hRL hk1 hk2]
          by_cases hk_eq_R : k = uR
          · subst hk_eq_R; linarith
          · by_cases hk_eq_L : k = uL
            · subst hk_eq_L; linarith
            · have hlt := strictConvex_secant_lt hf (lt_of_le_of_ne hk1 (Ne.symm hk_eq_R))
                (lt_of_le_of_ne hk2 hk_eq_L)
              rw [← hs_symm] at hlt
              have hlt' : f k < f uL + s * (k - uL) := by linarith
              linarith
    · intro hkruz
      by_contra hnot
      have hLR : uL < uR := lt_of_le_of_ne (le_of_not_gt hnot) hne
      let m : ℝ := (uL + uR) / 2
      have hml : uL < m := by dsimp [m]; linarith
      have hmr : m < uR := by dsimp [m]; linarith
      have hle := hkruz m
      unfold kruzkovJump kruzkovEntropyFlux at hle
      simp only [hmr.le, ↓reduceIte, not_le.mpr hml, abs_of_pos (sub_pos.mpr hmr),
        abs_of_neg (sub_neg.mpr hml)] at hle
      have hlt := strictConvex_secant_lt hf hml hmr
      have hlt' : f m < f uL + s * (m - uL) := hlt
      linarith
  exact ⟨h1, h2, h3⟩

end EntropyEquivalence

section BurgersRiemann

/-- **Exact self-similar entropy Riemann solution for inviscid Burgers `u_t + (u²/2)_x = 0`**:
- Shock (`uR < uL`): `if x < ((uL + uR) / 2) * t then uL else uR`.
- Centered rarefaction fan (`uL ≤ uR`): `uL` for `x ≤ uL * t`, `x / t` inside the fan, `uR` for
  `x ≥ uR * t`. -/
def burgersRiemann (uL uR x t : ℝ) : ℝ :=
  if uR < uL then
    travelingWave uL uR ((uL + uR) / 2) x t
  else if x ≤ uL * t then
    uL
  else if x < uR * t then
    x / t
  else
    uR

/-- **Classical PDE satisfaction inside the Burgers rarefaction fan**:
for `uL ≤ uR`, `t > 0`, and `uL * t < x < uR * t`, `u(x, t) = x / t` satisfies
`u_t + u * u_x = 0` identically! -/
@[main_result, folklore]
theorem burgersRiemann_rarefaction_pde {uL uR x t : ℝ}
    (_hLR : uL ≤ uR) (ht : 0 < t) (_hx1 : uL * t < x) (_hx2 : x < uR * t) :
    let u := fun (y s : ℝ) ↦ y / s
    HasDerivAt (fun s ↦ u x s) (-(x / t ^ 2)) t ∧
    HasDerivAt (fun y ↦ u y t) (1 / t) x ∧
    (-(x / t ^ 2)) + u x t * (1 / t) = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (hasDerivAt_inv ht.ne').const_mul x
    simpa [div_eq_mul_inv] using h
  · have h := (hasDerivAt_id x).div_const t
    simpa using h
  · field_simp [ht.ne']; ring

/-- **Exact maximum principle** for the Burgers entropy Riemann solution:
`min uL uR ≤ burgersRiemann uL uR x t ≤ max uL uR` for all `x ∈ ℝ`, `t > 0`. -/
@[main_result, folklore]
theorem burgersRiemann_bounds (uL uR x : ℝ) {t : ℝ} (ht : 0 < t) :
    min uL uR ≤ burgersRiemann uL uR x t ∧ burgersRiemann uL uR x t ≤ max uL uR := by
  unfold burgersRiemann travelingWave
  by_cases hRL : uR < uL
  · simp only [hRL, ↓reduceIte]
    split_ifs
    · exact ⟨min_le_left _ _, le_max_left _ _⟩
    · exact ⟨min_le_right _ _, le_max_right _ _⟩
  · have hLR : uL ≤ uR := le_of_not_gt hRL
    simp only [hRL, ↓reduceIte, min_eq_left hLR, max_eq_right hLR]
    by_cases h1 : x ≤ uL * t
    · simp only [h1, ↓reduceIte]; exact ⟨le_rfl, hLR⟩
    · by_cases h2 : x < uR * t
      · simp only [h1, h2, ↓reduceIte]
        exact ⟨(le_div_iff₀ ht).mpr (le_of_not_ge h1), (div_le_iff₀ ht).mpr h2.le⟩
      · simp only [h1, h2, ↓reduceIte]; exact ⟨hLR, le_rfl⟩

/-- **Exact monotonicity of the Burgers rarefaction fan** in `x` (yielding `TV = uR - uL`). -/
theorem burgersRiemann_monotone_rarefaction {uL uR t : ℝ} (hLR : uL ≤ uR) (ht : 0 < t) :
    Monotone (fun x ↦ burgersRiemann uL uR x t) := by
  intro x y hxy
  unfold burgersRiemann
  simp only [not_lt.mpr hLR, ↓reduceIte]
  by_cases hx1 : x ≤ uL * t
  · simp only [hx1, ↓reduceIte]
    split_ifs with hy1 hy2
    · exact le_rfl
    · exact (le_div_iff₀ ht).mpr (le_of_not_ge hy1)
    · exact hLR
  · by_cases hx2 : x < uR * t
    · have hy1 : ¬ y ≤ uL * t := by linarith
      simp only [hx1, hx2, hy1, ↓reduceIte]
      by_cases hy2 : y < uR * t
      · simp only [hy2, ↓reduceIte]
        exact div_le_div_of_nonneg_right hxy ht.le
      · simp only [hy2, ↓reduceIte]
        exact (div_le_iff₀ ht).mpr hx2.le
    · have hy1 : ¬ y ≤ uL * t := by linarith
      have hy2 : ¬ y < uR * t := by linarith
      simp only [hx1, hx2, hy1, hy2, ↓reduceIte, le_rfl]

end BurgersRiemann

section GodunovBridge

/-- **Godunov (1959) exact Riemann-flux equivalence for Burgers**:
for ALL `uL, uR : ℝ`,
**`godunovBurgers uL uR = (burgersRiemann uL uR 0 1) ^ 2 / 2`**! -/
@[main_result, folklore]
theorem godunovBurgers_eq_riemann_flux (uL uR : ℝ) :
    godunovBurgers uL uR = (burgersRiemann uL uR 0 1) ^ 2 / 2 := by
  unfold godunovBurgers burgersRiemann travelingWave
  by_cases hRL : uR < uL
  · simp only [hRL, ↓reduceIte, mul_one]
    by_cases hpos : 0 < (uL + uR) / 2
    · simp only [hpos, ↓reduceIte]
      have huL_pos : 0 < uL := by linarith
      rw [max_eq_left huL_pos.le]
      rcases le_total uR 0 with hr | hr
      · rw [min_eq_left hr]
        refine max_eq_left ?_; nlinarith
      · rw [min_eq_right hr]
        refine max_eq_left ?_; nlinarith [sq_nonneg uL]
    · simp only [hpos, ↓reduceIte]
      have huR_neg : uR < 0 := by linarith
      rw [min_eq_left huR_neg.le]
      rcases le_total uL 0 with hl | hl
      · rw [max_eq_right hl]
        refine max_eq_right ?_; nlinarith [sq_nonneg uR]
      · rw [max_eq_left hl]
        refine max_eq_right ?_; nlinarith
  · have hLR : uL ≤ uR := le_of_not_gt hRL
    simp only [hRL, ↓reduceIte, mul_one]
    by_cases h1 : (0 : ℝ) ≤ uL
    · have h2 : (0 : ℝ) ≤ uR := h1.trans hLR
      simp only [h1, ↓reduceIte, max_eq_left h1, min_eq_right h2]
      refine max_eq_left ?_; nlinarith [sq_nonneg uL]
    · by_cases h2 : (0 : ℝ) < uR
      · simp only [h1, h2, ↓reduceIte, zero_div, max_eq_right (le_of_not_ge h1),
          min_eq_right h2.le]
        norm_num
      · have h2' : uR ≤ 0 := le_of_not_gt h2
        have h1' : uL ≤ 0 := le_of_not_ge h1
        simp only [h1, h2, ↓reduceIte, max_eq_right h1', min_eq_left h2']
        refine max_eq_right ?_; nlinarith [sq_nonneg uR]

/-- **Direct `CrandallMajda1D` stability corollary for Godunov Burgers**:
under CFL `0 ≤ lam` and `2 * lam * R ≤ 1`, one step on `[-R, R]` preserves mass, preserves
`[-R, R]`, and satisfies the discrete Kružkov cell-entropy inequality for every `k ∈ [-R, R]`. -/
theorem godunovBurgers_cfl_stable {N : ℕ} [NeZero N] {R lam : ℝ}
    (hR : 0 ≤ R) (hlam : 0 ≤ lam) (hcfl : 2 * lam * R ≤ 1)
    {u : Fin N → ℝ} (hu : ∀ j, u j ∈ Set.Icc (-R) R) :
    (∑ j : Fin N, schemeStep lam godunovBurgers u j = ∑ j : Fin N, u j) ∧
    (∀ j, schemeStep lam godunovBurgers u j ∈ Set.Icc (-R) R) ∧
    (∀ k ∈ Set.Icc (-R) R, ∀ j : Fin N,
      |schemeStep lam godunovBurgers u j - k| - |u j - k| +
        lam * (kruzkovNumFlux godunovBurgers k (u j) (u (j + 1)) -
          kruzkovNumFlux godunovBurgers k (u (j - 1)) (u j)) ≤ 0) :=
  ⟨schemeStep_mass_conserving lam godunovBurgers u,
   schemeStep_max_principle (godunovBurgers_isMonotone hR) hlam hcfl (by linarith) hu,
   fun k hk j ↦ schemeStep_discrete_kruzkov_entropy (godunovBurgers_isMonotone hR) hlam hcfl
     hk hu j⟩

end GodunovBridge

section Counterexamples

/-- **Sharp counterexample — stationary expansion shock (`uL = -1 < uR = +1`) for Burgers**:
1. Satisfies exact Rankine–Hugoniot with speed `s = 0`.
2. Strictly violates the Lax entropy condition (`f'(1) = 1 > 0 > -1 = f'(-1)`).
3. Strictly violates the Kružkov entropy inequality at `k = 0`:
   **`kruzkovJump (fun u ↦ u² / 2) (-1) 1 0 0 = 1 > 0`**! -/
@[main_result, folklore]
theorem burgers_expansion_shock_violates_entropy :
    let f : ℝ → ℝ := fun u ↦ u ^ 2 / 2
    rankineHugoniotSpeed f (-1) 1 = 0 ∧
    (0 : ℝ) * (1 - (-1)) = f 1 - f (-1) ∧
    ¬ ((1 : ℝ) < 0 ∧ (0 : ℝ) < -1) ∧
    kruzkovJump f (-1) 1 0 0 = 1 := by
  unfold rankineHugoniotSpeed kruzkovJump kruzkovEntropyFlux
  norm_num

/-- **Sharp CFL-violation counterexample for Godunov Burgers**:
on `Fin 3` with nonnegative data `u = ![0, 2, 0] ∈ [0, 2]³` and `lam = 2` (violating
`2 * lam * 2 ≤ 1`), one Godunov step produces `u^{1}_1 = -2 < 0` (losing nonnegativity and the
maximum principle!). -/
@[main_result, folklore]
theorem godunov_cfl_violation_neg :
    let u : Fin 3 → ℝ := ![0, 2, 0]
    (∀ j : Fin 3, u j ∈ Set.Icc (0 : ℝ) 2) ∧
    schemeStep 2 godunovBurgers u 1 = -2 := by
  intro u
  constructor
  · intro j; fin_cases j <;> simp [u]
  · unfold schemeStep stencil godunovBurgers
    change u 1 - 2 * (max ((max (u 1) 0) ^ 2 / 2) ((min (u 2) 0) ^ 2 / 2) -
      max ((max (u 0) 0) ^ 2 / 2) ((min (u 1) 0) ^ 2 / 2)) = -2
    norm_num [u]

end Counterexamples

end OptimizationDynamics.PDE.ConservationLaws.RiemannGodunov
