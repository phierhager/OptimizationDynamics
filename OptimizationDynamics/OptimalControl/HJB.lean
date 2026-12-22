/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Pontryagin
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Hamilton–Jacobi–Bellman Theory, Viscosity Solutions, and Pontryagin Equivalence

This module formalizes deterministic continuous-time dynamic programming and
Hamilton–Jacobi–Bellman (HJB) theory on real Hilbert spaces:

- **13.19**: Controlled Bolza problem data, time-concatenation of open-loop controls, Bellman's
  Dynamic Programming Principle (DPP) for the value function `V(t, x)`, and the HJB Hamiltonian
  `H_hjb(t, x, q) = inf_{v ∈ U_set} (⟪q, f(t, x, v)⟫ + L(t, x, v))` related to Pontryagin's
  maximized Hamiltonian via `H_hjb(t, x, q) = -H_PMP^*(t, x, -q)`.
- **13.20**: Classical `C¹` HJB verification theorem: any smooth subsolution (`0 ≤ ∂_t W + H_hjb`,
  `W(T, ·) = Φ`) bounds every admissible Bolza cost from below, and a pointwise minimizing control
  achieves global optimality (`W(t, x) = V(t, x)`).
- **13.21**: Crandall–Lions viscosity subsolutions, supersolutions, and viscosity solutions; proof
  that the Bellman value function is a viscosity solution under uniform local dynamics/cost bounds;
  and Crandall–Lions variable-doubling comparison principle and uniqueness on
  finite-dimensional real Hilbert spaces.
- **13.22**: Exact Bellman–Pontryagin bridge: equivalence between the smooth HJB minimizer
  condition and the Pontryagin Hamiltonian maximum condition along `p(t) = -∇_x W(t, x*(t))`
  (with `C²` adjoint ODE derivation), plus the nonsmooth viscosity inclusion
  `-p(t) ∈ D_x^+ V(t, x*(t))` giving `p(t) = -∇_x V(t, x*(t))` at points of differentiability.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics
namespace OptimalControl

/-! ### 13.19 Dynamic Programming Principle and HJB Hamiltonian -/

section DynamicProgramming

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

/-- Original data for a finite-horizon Bolza optimal control problem over `[0, T]` with
Carathéodory-Lipschitz state dynamics and integrable running cost along every trajectory. -/
structure BolzaControlData (H U : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace U] where
  /-- Horizon endpoint `T ≥ 0`. -/
  T : ℝ
  /-- Horizon nonnegativity. -/
  hT : 0 ≤ T
  /-- Controlled vector field `(t, x, u) ↦ f t x u`. -/
  f : ℝ → H → U → H
  /-- Running Lagrange cost `(t, x, u) ↦ L t x u`. -/
  L : ℝ → H → U → ℝ
  /-- Terminal Mayer cost `x ↦ Φ x`. -/
  Φ : H → ℝ
  /-- Time-dependent set of admissible control values. -/
  admissible : ℝ → Set U
  /-- Carathéodory spatial Lipschitz weight on `[0, T]`. -/
  k : ℝ → ℝ
  /-- Global Carathéodory-Lipschitz well-posedness on every subinterval `[a, b] ⊆ [0, T]`. -/
  hcar : ∀ {a b : ℝ} {u : ℝ → U}, 0 ≤ a → a ≤ b → b ≤ T →
    IsOpenLoopAdmissible admissible a b u →
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (u t)) a b k
  /-- Running cost is interval-integrable along every admissible trajectory on `[a, b] ⊆ [0, T]`. -/
  hL_int : ∀ {a b : ℝ} {u : ℝ → U} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ T)
    (hu : IsOpenLoopAdmissible admissible a b u) (x₀ : H),
    IntervalIntegrable
      (fun t ↦ L t ((hcar ha hab hb hu).forwardSol x₀ t) (u t)) volume a b

namespace BolzaControlData

/-- Forward controlled trajectory starting from state `x₀` at time `a` over `[a, b]`. -/
noncomputable def stateFrom (D : BolzaControlData H U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T)
    (x₀ : H) {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible a b u) : ℝ → H :=
  (D.hcar ha hab hb hu).forwardSol x₀

theorem stateFrom_initial (D : BolzaControlData H U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T)
    (x₀ : H) {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible a b u) :
    D.stateFrom ha hab hb x₀ hu a = x₀ :=
  (D.hcar ha hab hb hu).forwardSol_initial x₀

theorem continuousOn_stateFrom (D : BolzaControlData H U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T)
    (x₀ : H) {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible a b u) :
    ContinuousOn (D.stateFrom ha hab hb x₀ hu) (Icc a b) :=
  (D.hcar ha hab hb hu).continuousOn_forwardSol x₀

theorem stateFrom_eq_add_intervalIntegral (D : BolzaControlData H U) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ D.T)
    (x₀ : H) {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible a b u) :
    ∀ t ∈ Icc a b, D.stateFrom ha hab hb x₀ hu t =
      x₀ + ∫ s in a..t, D.f s (D.stateFrom ha hab hb x₀ hu s) (u s) :=
  (D.hcar ha hab hb hu).forwardSol_eq_add_intervalIntegral x₀

/-- Bolza objective evaluated from initial `(t, x)` to horizon `D.T` under control `u`. -/
noncomputable def bolzaCostFrom (D : BolzaControlData H U) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ D.T) (x : H)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible t D.T u) : ℝ :=
  bolzaCost D.L D.Φ t D.T (D.stateFrom ht0 htT le_rfl x hu) u

/-- Set of achievable Bolza costs starting at `(t, x)`. -/
def bolzaCostSet (D : BolzaControlData H U) (t : ℝ) (x : H) : Set ℝ :=
  { J : ℝ | ∃ (ht0 : 0 ≤ t) (htT : t ≤ D.T) (u : ℝ → U)
    (hu : IsOpenLoopAdmissible D.admissible t D.T u),
    J = D.bolzaCostFrom ht0 htT x hu }

/-- Bellman value function `V(t, x) = inf_{u} J(t, x; u)` on `[0, D.T] × H`. -/
noncomputable def valueFunction (D : BolzaControlData H U) (t : ℝ) (x : H) : ℝ :=
  sInf (D.bolzaCostSet t x)

theorem valueFunction_le_bolzaCostFrom (D : BolzaControlData H U) {t : ℝ}
    (ht0 : 0 ≤ t) (htT : t ≤ D.T) (x : H)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible t D.T u)
    (hbdd : BddBelow (D.bolzaCostSet t x)) :
    D.valueFunction t x ≤ D.bolzaCostFrom ht0 htT x hu :=
  csInf_le hbdd ⟨ht0, htT, u, hu, rfl⟩

@[simp]
theorem valueFunction_terminal (D : BolzaControlData H U) (x : H)
    (hadm : ∃ u : ℝ → U, IsOpenLoopAdmissible D.admissible D.T D.T u) :
    D.valueFunction D.T x = D.Φ x := by
  obtain ⟨u₀, hu₀⟩ := hadm
  have hset : D.bolzaCostSet D.T x = {D.Φ x} := by
    ext J
    constructor
    · rintro ⟨ht0, htT, u, hu, rfl⟩
      simp [bolzaCostFrom, bolzaCost, stateFrom_initial]
    · rintro rfl
      refine ⟨D.hT, le_rfl, u₀, hu₀, ?_⟩
      simp [bolzaCostFrom, bolzaCost, stateFrom_initial]
  simp [valueFunction, hset]

end BolzaControlData

lemma isOpenLoopAdmissible_mono {adm : ℝ → Set U} {a b c d : ℝ} {u : ℝ → U}
    (hsub : Icc c d ⊆ Icc a b) (hu : IsOpenLoopAdmissible adm a b u) :
    IsOpenLoopAdmissible adm c d u :=
  ⟨hu.1, ae_restrict_of_ae_restrict_of_subset hsub hu.2⟩

/-- Time-concatenation of two controls at switching time `τ`: uses `u₁` for `s < τ` and `u₂`
for `τ ≤ s`. -/
noncomputable def concatControl (τ : ℝ) (u₁ u₂ : ℝ → U) : ℝ → U :=
  fun s ↦ if s < τ then u₁ s else u₂ s

lemma isOpenLoopAdmissible_concat {adm : ℝ → Set U} {t τ b : ℝ}
    (_htτ : t ≤ τ) (_hτb : τ ≤ b) {u₁ u₂ : ℝ → U}
    (hu₁ : IsOpenLoopAdmissible adm t τ u₁) (hu₂ : IsOpenLoopAdmissible adm τ b u₂) :
    IsOpenLoopAdmissible adm t b (concatControl τ u₁ u₂) := by
  refine ⟨Measurable.ite measurableSet_Iio hu₁.1 hu₂.1, ?_⟩
  rw [ae_restrict_iff' measurableSet_Icc]
  have h1 := (ae_restrict_iff' measurableSet_Icc).mp hu₁.2
  have h2 := (ae_restrict_iff' measurableSet_Icc).mp hu₂.2
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  filter_upwards [h1, h2, hne] with s hs1 hs2 _hsne hmem
  by_cases hlt : s < τ
  · simp only [concatControl, hlt, ↓reduceIte]
    exact hs1 ⟨hmem.1, hlt.le⟩
  · simp only [concatControl, hlt, ↓reduceIte]
    exact hs2 ⟨le_of_not_gt hlt, hmem.2⟩

lemma stateFrom_concat_eqOn_left (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H) {u₁ u₂ : ℝ → U}
    (hu₁ : IsOpenLoopAdmissible D.admissible t τ u₁)
    (hu₂ : IsOpenLoopAdmissible D.admissible τ D.T u₂) :
    EqOn (D.stateFrom ht0 (htτ.trans hτT) le_rfl x
        (isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂))
      (D.stateFrom ht0 htτ hτT x hu₁) (Icc t τ) := by
  let w := concatControl τ u₁ u₂
  let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
  let xw := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw
  refine (D.hcar ht0 htτ hτT hu₁).eqOn_forwardSol_of_eq_add_intervalIntegral
    ((D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hw).mono (Icc_subset_Icc_right hτT))
    fun r hr ↦ ?_
  have hr_full : r ∈ Icc t D.T := ⟨hr.1, hr.2.trans hτT⟩
  rw [D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hw r hr_full]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  filter_upwards [hne] with s hsne hs_mem
  rw [uIoc_of_le hr.1] at hs_mem
  have hlt : s < τ := lt_of_le_of_ne (hs_mem.2.trans hr.2) hsne
  dsimp [w, concatControl]; split_ifs; rfl

lemma stateFrom_concat_eqOn_right (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H) {u₁ u₂ : ℝ → U}
    (hu₁ : IsOpenLoopAdmissible D.admissible t τ u₁)
    (hu₂ : IsOpenLoopAdmissible D.admissible τ D.T u₂) :
    let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
    let x_mid := D.stateFrom ht0 htτ hτT x hu₁ τ
    EqOn (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw)
      (D.stateFrom (ht0.trans htτ) hτT le_rfl x_mid hu₂) (Icc τ D.T) := by
  intro hw x_mid
  let w := concatControl τ u₁ u₂
  let xw := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw
  have hleft := stateFrom_concat_eqOn_left D ht0 htτ hτT x hu₁ hu₂
  have hxτ : xw τ = x_mid := hleft (right_mem_Icc.mpr htτ)
  refine (D.hcar (ht0.trans htτ) hτT le_rfl hu₂).eqOn_forwardSol_of_eq_add_intervalIntegral
    ((D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hw).mono (Icc_subset_Icc_left htτ))
    fun r hr ↦ ?_
  have hr_full : r ∈ Icc t D.T := ⟨htτ.trans hr.1, hr.2⟩
  have hxτ_eq : xw τ = x + ∫ s in t..τ, D.f s (xw s) (w s) :=
    D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hw τ ⟨htτ, hτT⟩
  have hxr_eq : xw r = x + ∫ s in t..r, D.f s (xw s) (w s) :=
    D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hw r hr_full
  have hint_full : IntegrableOn (fun s ↦ D.f s (xw s) (w s)) (Icc t D.T) :=
    (D.hcar ht0 (htτ.trans hτT) le_rfl hw).integrableOn_comp
      (D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hw)
  have hi1 : IntervalIntegrable (fun s ↦ D.f s (xw s) (w s)) volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
      (hint_full.mono_set (Icc_subset_Icc_right hτT))
  have hi2 : IntervalIntegrable (fun s ↦ D.f s (xw s) (w s)) volume τ r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hint_full.mono_set (Icc_subset_Icc htτ hr.2))
  change xw r = _
  rw [hxr_eq, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← add_assoc, ← hxτ_eq,
    hxτ]
  congr 1
  refine intervalIntegral.integral_congr_ae ?_
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  filter_upwards [hne] with s _hsne hs_mem
  rw [uIoc_of_le hr.1] at hs_mem
  have hnlt : ¬ (s < τ) := not_lt.mpr hs_mem.1.le
  dsimp [w, concatControl]; split_ifs; rfl

lemma stateFrom_restrict_eqOn_left (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible D.admissible t D.T u) :
    EqOn (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu)
      (D.stateFrom ht0 htτ hτT x (isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu))
      (Icc t τ) := by
  let hu₁ := isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu
  refine (D.hcar ht0 htτ hτT hu₁).eqOn_forwardSol_of_eq_add_intervalIntegral
    ((D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hu).mono (Icc_subset_Icc_right hτT))
    fun r hr ↦ D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hu r
      ⟨hr.1, hr.2.trans hτT⟩

lemma stateFrom_restrict_eqOn_right (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible D.admissible t D.T u) :
    let x_full := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu
    let hu₂ := isOpenLoopAdmissible_mono (Icc_subset_Icc_left htτ) hu
    EqOn x_full (D.stateFrom (ht0.trans htτ) hτT le_rfl (x_full τ) hu₂) (Icc τ D.T) := by
  intro x_full hu₂
  refine (D.hcar (ht0.trans htτ) hτT le_rfl hu₂).eqOn_forwardSol_of_eq_add_intervalIntegral
    ((D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hu).mono (Icc_subset_Icc_left htτ))
    fun r hr ↦ ?_
  have hxτ := D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hu τ ⟨htτ, hτT⟩
  have hxr := D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x hu r
    ⟨htτ.trans hr.1, hr.2⟩
  have hint_full : IntegrableOn (fun s ↦ D.f s (x_full s) (u s)) (Icc t D.T) :=
    (D.hcar ht0 (htτ.trans hτT) le_rfl hu).integrableOn_comp
      (D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x hu)
  have hi1 : IntervalIntegrable (fun s ↦ D.f s (x_full s) (u s)) volume t τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mpr
      (hint_full.mono_set (Icc_subset_Icc_right hτT))
  have hi2 : IntervalIntegrable (fun s ↦ D.f s (x_full s) (u s)) volume τ r :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
      (hint_full.mono_set (Icc_subset_Icc htτ hr.2))
  change x_full τ = _ at hxτ
  change x_full r = _ at hxr
  change x_full r = _
  rw [hxr, ← intervalIntegral.integral_add_adjacent_intervals hi1 hi2, ← add_assoc, ← hxτ]

lemma bolzaCostFrom_concat (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H) {u u₂ : ℝ → U}
    (hu : IsOpenLoopAdmissible D.admissible t D.T u)
    (hu₂ : IsOpenLoopAdmissible D.admissible τ D.T u₂) :
    let hu₁ := isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu
    let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
    let x_τ := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ
    D.bolzaCostFrom ht0 (htτ.trans hτT) x hw =
      (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
      D.bolzaCostFrom (ht0.trans htτ) hτT x_τ hu₂ := by
  intro hu₁ hw x_τ
  let w := concatControl τ u u₂
  have hleft_w := stateFrom_concat_eqOn_left D ht0 htτ hτT x hu₁ hu₂
  have hright_w := stateFrom_concat_eqOn_right D ht0 htτ hτT x hu₁ hu₂
  have hleft_u := stateFrom_restrict_eqOn_left D ht0 htτ hτT x hu
  have hxτ_eq : D.stateFrom ht0 htτ hτT x hu₁ τ = x_τ :=
    (hleft_u (right_mem_Icc.mpr htτ)).symm
  have hL_w : IntervalIntegrable
      (fun s ↦ D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw s) (w s)) volume t D.T :=
    D.hL_int ht0 (htτ.trans hτT) le_rfl hw x
  have hLw1 := hL_w.mono_set
    (by rw [uIcc_of_le htτ, uIcc_of_le (htτ.trans hτT)]; exact Icc_subset_Icc_right hτT)
  have hLw2 := hL_w.mono_set
    (by rw [uIcc_of_le hτT, uIcc_of_le (htτ.trans hτT)]; exact Icc_subset_Icc_left htτ)
  have hne : ∀ᵐ s : ℝ ∂volume, s ≠ τ := by rw [ae_iff]; simp
  have hI1 : (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw s) (w s)) =
      ∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s hsne hsm
    rw [uIoc_of_le htτ] at hsm
    have hlt_s : s < τ := lt_of_le_of_ne hsm.2 hsne
    have hmIcc : s ∈ Icc t τ := ⟨hsm.1.le, hsm.2⟩
    rw [hleft_w hmIcc, ← hleft_u hmIcc]
    simp only [w, concatControl, hlt_s, ↓reduceIte]
  have hI2 : (∫ s in τ..D.T, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw s) (w s)) =
      ∫ s in τ..D.T, D.L s (D.stateFrom (ht0.trans htτ) hτT le_rfl x_τ hu₂ s) (u₂ s) := by
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [hne] with s _hsne hsm
    rw [uIoc_of_le hτT] at hsm
    have hnlt : ¬ (s < τ) := not_lt.mpr hsm.1.le
    have hmIcc : s ∈ Icc τ D.T := ⟨hsm.1.le, hsm.2⟩
    rw [hright_w hmIcc, hxτ_eq]
    simp only [w, concatControl, hnlt, ↓reduceIte]
  have hterm : D.Φ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hw D.T) =
      D.Φ (D.stateFrom (ht0.trans htτ) hτT le_rfl x_τ hu₂ D.T) := by
    rw [hright_w (right_mem_Icc.mpr hτT), hxτ_eq]
  simp only [BolzaControlData.bolzaCostFrom, bolzaCost]
  rw [← intervalIntegral.integral_add_adjacent_intervals hLw1 hLw2, hI1, hI2, hterm]
  ring

/-- **13.19 Bellman Dynamic Programming Principle (DPP).**
For every `0 ≤ t ≤ τ ≤ D.T` and `x ∈ H` (when cost sets are bounded below and admissible controls
exist on `[τ, D.T]`), the Bellman value function satisfies
`V(t, x) = inf_u (∫ s in t..τ, L(s, x_u(s), u(s)) + V(τ, x_u(τ)))`. -/
@[main_result, folklore]
theorem bellman_dynamic_programming_principle (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H)
    (hbdd_t : BddBelow (D.bolzaCostSet t x))
    (hne_t : (D.bolzaCostSet t x).Nonempty)
    (hbdd_tau : ∀ y : H, BddBelow (D.bolzaCostSet τ y))
    (hne_tau : ∀ y : H, (D.bolzaCostSet τ y).Nonempty) :
    D.valueFunction t x =
      sInf { r : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t D.T u),
        r = (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
          D.valueFunction τ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ) } := by
  let S_dpp : Set ℝ :=
    { r : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t D.T u),
      r = (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
        D.valueFunction τ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ) }
  have hS_ne : S_dpp.Nonempty := by
    obtain ⟨_, _, _, u₀, hu₀, rfl⟩ := hne_t
    exact ⟨_, u₀, hu₀, rfl⟩
  have hsplit_adm : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t D.T u),
      D.bolzaCostFrom ht0 (htτ.trans hτT) x hu =
        (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
        D.bolzaCostFrom (ht0.trans htτ) hτT
          (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ)
          (isOpenLoopAdmissible_mono (Icc_subset_Icc_left htτ) hu) := by
    intro u hu
    let x_full := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu
    let hu₂ := isOpenLoopAdmissible_mono (Icc_subset_Icc_left htτ) hu
    let x_right := D.stateFrom (ht0.trans htτ) hτT le_rfl (x_full τ) hu₂
    have hright := stateFrom_restrict_eqOn_right D ht0 htτ hτT x hu
    have hL_full : IntervalIntegrable (fun s ↦ D.L s (x_full s) (u s)) volume t D.T :=
      D.hL_int ht0 (htτ.trans hτT) le_rfl hu x
    have hL1 : IntervalIntegrable (fun s ↦ D.L s (x_full s) (u s)) volume t τ :=
      hL_full.mono_set (by
        rw [uIcc_of_le htτ, uIcc_of_le (htτ.trans hτT)]; exact Icc_subset_Icc_right hτT)
    have hL2 : IntervalIntegrable (fun s ↦ D.L s (x_full s) (u s)) volume τ D.T :=
      hL_full.mono_set (by
        rw [uIcc_of_le hτT, uIcc_of_le (htτ.trans hτT)]; exact Icc_subset_Icc_left htτ)
    have hint_eq : (∫ s in τ..D.T, D.L s (x_full s) (u s)) =
        ∫ s in τ..D.T, D.L s (x_right s) (u s) := by
      refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hτT] at hs
      rw [show x_full s = x_right s from hright hs]
    have hterm : D.Φ (x_full D.T) = D.Φ (x_right D.T) := by
      rw [show x_full D.T = x_right D.T from hright (right_mem_Icc.mpr hτT)]
    simp only [BolzaControlData.bolzaCostFrom, bolzaCost]
    rw [← intervalIntegral.integral_add_adjacent_intervals hL1 hL2, hint_eq, hterm]
    ring
  have hS_bdd : BddBelow S_dpp := by
    obtain ⟨M, hM⟩ := hbdd_t
    refine ⟨M, ?_⟩
    rintro r ⟨u, hu, rfl⟩
    by_contra hlt
    push Not at hlt
    set J₁ := ∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)
    set x_τ := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ
    set ε := M - (J₁ + D.valueFunction τ x_τ)
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨J₂, ⟨_, _, u₂, hu₂, rfl⟩, hJ₂⟩ :=
      exists_lt_of_csInf_lt (hne_tau x_τ) (by linarith : D.valueFunction τ x_τ <
        D.valueFunction τ x_τ + ε / 2)
    let hu₁ := isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu
    let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
    have hJ_w := bolzaCostFrom_concat D ht0 htτ hτT x hu hu₂
    have hM_le := hM ⟨ht0, htτ.trans hτT, _, hw, rfl⟩
    rw [hJ_w] at hM_le
    dsimp [ε] at hJ₂
    linarith
  refine le_antisymm ?_ ?_
  · refine le_csInf hS_ne ?_
    rintro r ⟨u, hu, rfl⟩
    by_contra hlt
    push Not at hlt
    set J₁ := ∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)
    set x_τ := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ
    set ε := D.valueFunction t x - (J₁ + D.valueFunction τ x_τ)
    have hε : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨J₂, ⟨_, _, u₂, hu₂, rfl⟩, hJ₂⟩ :=
      exists_lt_of_csInf_lt (hne_tau x_τ) (by linarith : D.valueFunction τ x_τ <
        D.valueFunction τ x_τ + ε / 2)
    let hu₁ := isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu
    let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
    have hJ_w := bolzaCostFrom_concat D ht0 htτ hτT x hu hu₂
    have hV_le := D.valueFunction_le_bolzaCostFrom ht0 (htτ.trans hτT) x hw hbdd_t
    rw [hJ_w] at hV_le
    dsimp [ε] at hJ₂
    linarith
  · refine le_csInf hne_t ?_
    rintro J ⟨_, _, u, hu, rfl⟩
    have hV_le := D.valueFunction_le_bolzaCostFrom (ht0.trans htτ) hτT
      (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ)
      (isOpenLoopAdmissible_mono (Icc_subset_Icc_left htτ) hu)
      (hbdd_tau _)
    have hS_le : sInf S_dpp ≤
        (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
        D.valueFunction τ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ) :=
      csInf_le hS_bdd ⟨u, hu, rfl⟩
    rw [hsplit_adm u hu]
    linarith

lemma bellman_dpp_le (D : BolzaControlData H U) {t τ : ℝ}
    (ht0 : 0 ≤ t) (htτ : t ≤ τ) (hτT : τ ≤ D.T) (x : H)
    (hbdd_t : BddBelow (D.bolzaCostSet t x))
    (_hbdd_tau : ∀ y : H, BddBelow (D.bolzaCostSet τ y))
    (hne_tau : ∀ y : H, (D.bolzaCostSet τ y).Nonempty)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible t D.T u) :
    D.valueFunction t x ≤
      (∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)) +
        D.valueFunction τ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ) := by
  by_contra hlt
  push Not at hlt
  set J₁ := ∫ s in t..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu s) (u s)
  set x_τ := D.stateFrom ht0 (htτ.trans hτT) le_rfl x hu τ
  set ε := D.valueFunction t x - (J₁ + D.valueFunction τ x_τ)
  have hε : 0 < ε := by dsimp [ε]; linarith
  obtain ⟨J₂, ⟨_, _, u₂, hu₂, rfl⟩, hJ₂⟩ :=
    exists_lt_of_csInf_lt (hne_tau x_τ) (by linarith : D.valueFunction τ x_τ <
      D.valueFunction τ x_τ + ε / 2)
  let hu₁ := isOpenLoopAdmissible_mono (Icc_subset_Icc_right hτT) hu
  let hw := isOpenLoopAdmissible_concat htτ hτT hu₁ hu₂
  have hJ_w := bolzaCostFrom_concat D ht0 htτ hτT x hu hu₂
  have hV_le := D.valueFunction_le_bolzaCostFrom ht0 (htτ.trans hτT) x hw hbdd_t
  rw [hJ_w] at hV_le
  dsimp [ε] at hJ₂
  linarith

end DynamicProgramming

section Hamiltonian

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- HJB Hamiltonian `H_hjb(t, x, q) := inf_{v ∈ U_set} (⟪q, f(t, x, v)⟫ + L(t, x, v))`. -/
noncomputable def hjbHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (U_set : Set U)
    (t : ℝ) (x q : H) : ℝ :=
  sInf ((fun v ↦ ⟪q, f t x v⟫_ℝ + L t x v) '' U_set)

lemma hjbHamiltonian_le (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (U_set : Set U)
    (t : ℝ) (x q : H) (hbdd : BddBelow ((fun v ↦ ⟪q, f t x v⟫_ℝ + L t x v) '' U_set))
    {v : U} (hv : v ∈ U_set) :
    hjbHamiltonian f L U_set t x q ≤ ⟪q, f t x v⟫_ℝ + L t x v :=
  csInf_le hbdd ⟨v, hv, rfl⟩

/-- Exact polarity relation between the minimization-form HJB Hamiltonian and Pontryagin's
maximization-form Hamiltonian: `H_hjb(t, x, q) = -H_PMP^*(t, x, -q)`. -/
theorem hjbHamiltonian_eq_neg_maximizedHamiltonian (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ)
    (U_set : Set U) (t : ℝ) (x q : H)
    (hne : U_set.Nonempty)
    (hbdd : BddBelow ((fun v ↦ ⟪q, f t x v⟫_ℝ + L t x v) '' U_set)) :
    hjbHamiltonian f L U_set t x q = -maximizedHamiltonian f L U_set t x (-q) := by
  let S₁ := (fun v ↦ ⟪q, f t x v⟫_ℝ + L t x v) '' U_set
  let S₂ := (fun v ↦ pontryaginHamiltonian f L t x v (-q)) '' U_set
  have hS1_ne : S₁.Nonempty := hne.image _
  have hS2_ne : S₂.Nonempty := hne.image _
  have hS2_bdd : BddAbove S₂ := by
    obtain ⟨m, hm⟩ := hbdd
    refine ⟨-m, ?_⟩
    rintro r ⟨v, hv, rfl⟩
    have h1 : m ≤ ⟪q, f t x v⟫_ℝ + L t x v := hm ⟨v, hv, rfl⟩
    simp only [pontryaginHamiltonian, inner_neg_left]
    linarith
  have hle1 : sInf S₁ ≤ -sSup S₂ := by
    rw [le_neg]
    refine csSup_le hS2_ne ?_
    rintro r ⟨v, hv, rfl⟩
    have h1 : sInf S₁ ≤ ⟪q, f t x v⟫_ℝ + L t x v := csInf_le hbdd ⟨v, hv, rfl⟩
    simp only [pontryaginHamiltonian, inner_neg_left]
    linarith
  have hle2 : -sSup S₂ ≤ sInf S₁ := by
    refine le_csInf hS1_ne ?_
    rintro r ⟨v, hv, rfl⟩
    have h1 : pontryaginHamiltonian f L t x v (-q) ≤ sSup S₂ := le_csSup hS2_bdd ⟨v, hv, rfl⟩
    simp only [pontryaginHamiltonian, inner_neg_left] at h1
    linarith
  exact le_antisymm hle1 hle2

end Hamiltonian

/-! ### 13.20 Smooth HJB Verification Theorem -/

section ClassicalVerification

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

/-- Helper differential formula: `(t, x) ↦ W t x` has joint Fréchet derivative
`W_t(t, x) dt + ⟪W_x(t, x), dx⟫` at `(t, x)`. -/
def HasJointDeriv (W : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (t : ℝ) (x : H) : Prop :=
  HasFDerivAt (fun p : ℝ × H ↦ W p.1 p.2)
    (W_t t x • ContinuousLinearMap.fst ℝ ℝ H +
      (innerSL ℝ (W_x t x)).comp (ContinuousLinearMap.snd ℝ ℝ H)) (t, x)

lemma absolutelyContinuousOnInterval_id (a b : ℝ) :
    AbsolutelyContinuousOnInterval (fun s : ℝ ↦ s) a b := by
  have h1 : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) volume a b := intervalIntegrable_const
  have hg := h1.absolutelyContinuousOnInterval_intervalIntegral (c := a) (by simp)
  refine _root_.AbsolutelyContinuousOnInterval.of_dist_le (hg := hg) fun s r _ _ ↦ ?_
  simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.dist_eq]
  exact le_of_eq (congrArg abs (by ring))

omit [CompleteSpace H] in
lemma hasDerivAt_comp_trajectory {W : ℝ → H → ℝ} {W_t : ℝ → H → ℝ} {W_x : ℝ → H → H}
    {x : ℝ → H} {v : H} {s : ℝ}
    (hW : HasJointDeriv W W_t W_x s (x s)) (hx : HasDerivAt x v s) :
    HasDerivAt (fun r ↦ W r (x r)) (W_t s (x s) + ⟪W_x s (x s), v⟫_ℝ) s := by
  have hWf : HasFDerivAt (fun p : ℝ × H ↦ W p.1 p.2)
      (W_t s (x s) • ContinuousLinearMap.fst ℝ ℝ H +
        (innerSL ℝ (W_x s (x s))).comp (ContinuousLinearMap.snd ℝ ℝ H)) (s, x s) := hW
  have hpair : HasDerivAt (fun r ↦ (r, x r)) ((1 : ℝ), v) s :=
    (hasDerivAt_id s).prodMk hx
  have hcomp := hWf.comp_hasDerivAt s hpair
  refine hcomp.congr_deriv ?_
  simp [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
    innerSL_apply_apply, smul_eq_mul]

lemma hjb_trajectory_ftc (D : BolzaControlData H U)
    (W : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W))
    (hW_deriv : ∀ t ∈ Icc 0 D.T, ∀ x : H, HasJointDeriv W W_t W_x t x)
    {t₀ τ : ℝ} (ht0 : 0 ≤ t₀) (htτ : t₀ ≤ τ) (hτT : τ ≤ D.T) (x₀ : H)
    {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u) :
    let x := D.stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu
    IntervalIntegrable (fun s ↦ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) volume t₀ τ ∧
    ∫ s in t₀..τ, (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) = W τ (x τ) - W t₀ x₀ := by
  intro x
  have hx_ac := _root_.AbsolutelyContinuousOnInterval.mono
    ((D.hcar ht0 (htτ.trans hτT) le_rfl hu).absolutelyContinuousOnInterval_forwardSol x₀)
    (by rw [uIcc_of_le htτ, uIcc_of_le (htτ.trans hτT)]; exact Icc_subset_Icc_right hτT)
  have hpair_ac := _root_.AbsolutelyContinuousOnInterval.prodMk
    (absolutelyContinuousOnInterval_id t₀ τ) hx_ac
  have hcomp_ac := _root_.AbsolutelyContinuousOnInterval.comp_of_contDiffAt hpair_ac
    (φ := Function.uncurry W) fun _ _ ↦ hW_c1.contDiffAt
  have hder : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      HasDerivAt (fun r ↦ W r (x r)) (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) s := by
    have hx_der := (D.hcar ht0 (htτ.trans hτT) le_rfl hu).forwardSol_ae_hasDerivAt x₀
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hτT) le_rfl) hx_der,
      ae_restrict_mem measurableSet_Icc] with s hxs hs_mem
    exact hasDerivAt_comp_trajectory
      (hW_deriv s ⟨ht0.trans hs_mem.1, hs_mem.2.trans hτT⟩ (x s)) hxs
  have hint_deriv : IntervalIntegrable (deriv (fun r ↦ W r (x r))) volume t₀ τ :=
    hcomp_ac.intervalIntegrable_deriv
  have hae_eq : ∀ᵐ s ∂volume, s ∈ uIoc t₀ τ →
      deriv (fun r ↦ W r (x r)) s = W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ := by
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hder] with s hs hsm
    rw [uIoc_of_le htτ] at hsm
    exact (hs ⟨hsm.1.le, hsm.2⟩).deriv
  have hint_W : IntervalIntegrable
      (fun s ↦ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) volume t₀ τ := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le htτ]
    have hderiv_on := (intervalIntegrable_iff_integrableOn_Icc_of_le htτ).mp hint_deriv
    exact hderiv_on.congr_fun_ae (hder.mono fun s hs ↦ hs.deriv)
  have hftc : ∫ s in t₀..τ, (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) =
      W τ (x τ) - W t₀ x₀ := by
    have hcongr : (∫ s in t₀..τ, deriv (fun r ↦ W r (x r)) s) =
        ∫ s in t₀..τ, (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ) :=
      intervalIntegral.integral_congr_ae hae_eq
    have hsub := hcomp_ac.integral_deriv_eq_sub
    change (∫ s in t₀..τ, deriv (fun r ↦ W r (x r)) s) = W τ (x τ) - W t₀ (x t₀) at hsub
    have hx0 : x t₀ = x₀ := D.stateFrom_initial ht0 (htτ.trans hτT) le_rfl x₀ hu
    rw [← hcongr, hsub, hx0]
  exact ⟨hint_W, hftc⟩

/-- **13.20 Smooth HJB Verification Theorem.**
Let `W ∈ C¹([0, T] × H, ℝ)` satisfy the terminal condition `W(T, y) = Φ(y)` and the HJB
subsolution inequality `0 ≤ ∂_t W(s, y) + H_hjb(s, y, ∇_x W(s, y))` on `[t₀, T) × H`. Then:
1. For every admissible control `u` taking values a.e. in `U_set`, `W(t₀, x₀) ≤ J(t₀, x₀; u)`.
2. If an admissible control `u*` (taking values a.e. in `U_set`) achieves pointwise HJB equality
   `∂_t W(s, x*(s)) + ⟪∇_x W(s, x*(s)), f(s, x*(s), u*(s))⟫ + L(s, x*(s), u*(s)) = 0` a.e. on
   `[t₀, T]`, then `W(t₀, x₀) = J(t₀, x₀; u*)`, so `u*` is globally optimal and
   `W(t₀, x₀) = V(t₀, x₀)`. -/
@[main_result, folklore]
theorem hjb_verification_classical (D : BolzaControlData H U) (U_set : Set U)
    (W : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W))
    (hW_deriv : ∀ t ∈ Icc 0 D.T, ∀ x : H, HasJointDeriv W W_t W_x t x)
    (hW_term : ∀ x : H, W D.T x = D.Φ x)
    (hW_sub : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      0 ≤ W_t s y + hjbHamiltonian D.f D.L U_set s y (W_x s y))
    (hH_bdd : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      BddBelow ((fun v ↦ ⟪W_x s y, D.f s y v⟫_ℝ + D.L s y v) '' U_set))
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H) :
    (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u),
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T), u s ∈ U_set) →
      W t₀ x₀ ≤ D.bolzaCostFrom ht0 htT x₀ hu) ∧
    (∀ (u_star : ℝ → U) (hu_star : IsOpenLoopAdmissible D.admissible t₀ D.T u_star),
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
        W_t s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) +
          ⟪W_x s (D.stateFrom ht0 htT le_rfl x₀ hu_star s),
            D.f s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s)⟫_ℝ +
          D.L s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s) = 0) →
      W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star ∧
        (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u),
          (∀ᵐ s ∂volume.restrict (Icc t₀ D.T), u s ∈ U_set) →
          D.bolzaCostFrom ht0 htT x₀ hu_star ≤ D.bolzaCostFrom ht0 htT x₀ hu)) := by
  have hlower : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u),
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T), u s ∈ U_set) →
      W t₀ x₀ ≤ D.bolzaCostFrom ht0 htT x₀ hu := by
    intro u hu hu_U
    rcases eq_or_lt_of_le htT with rfl | _ht_lt
    · simp [BolzaControlData.bolzaCostFrom, bolzaCost,
        D.stateFrom_initial ht0 le_rfl le_rfl x₀ hu, hW_term x₀]
    let x := D.stateFrom ht0 htT le_rfl x₀ hu
    obtain ⟨hint_W, hftc⟩ := hjb_trajectory_ftc D W W_t W_x hW_c1 hW_deriv ht0 htT le_rfl x₀ hu
    have hint_L : IntervalIntegrable (fun s ↦ D.L s (x s) (u s)) volume t₀ D.T :=
      D.hL_int ht0 htT le_rfl hu x₀
    have hsum_nn : 0 ≤ ∫ s in t₀..D.T,
        (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ + D.L s (x s) (u s)) := by
      have h0 : (0 : ℝ) = ∫ _s in t₀..D.T, (0 : ℝ) := by simp
      rw [h0]
      have hsub : ∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
          0 ≤ W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u s)⟫_ℝ + D.L s (x s) (u s) := by
        rw [ae_restrict_iff' measurableSet_Icc]
        have hne_T : ∀ᵐ s : ℝ ∂volume, s ≠ D.T := by rw [ae_iff]; simp
        filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_U, hne_T] with s hsU hsne
          hs_mem
        have hsIco : s ∈ Ico 0 D.T :=
          ⟨ht0.trans hs_mem.1, lt_of_le_of_ne hs_mem.2 hsne⟩
        have h1 := hW_sub s hsIco (x s)
        have h2 := hjbHamiltonian_le D.f D.L U_set s (x s) (W_x s (x s))
          (hH_bdd s hsIco (x s)) (hsU hs_mem)
        linarith
      exact intervalIntegral.integral_mono_ae_restrict htT intervalIntegrable_const
        (hint_W.add hint_L) hsub
    rw [intervalIntegral.integral_add hint_W hint_L, hftc, hW_term (x D.T)] at hsum_nn
    simp only [BolzaControlData.bolzaCostFrom, bolzaCost]
    linarith
  refine ⟨hlower, ?_⟩
  intro u_star hu_star heq_ae
  have hcost_eq : W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star := by
    let x := D.stateFrom ht0 htT le_rfl x₀ hu_star
    have hftc_res :=
      hjb_trajectory_ftc D W W_t W_x hW_c1 hW_deriv ht0 htT le_rfl x₀ hu_star
    have hint_W := hftc_res.1
    have hftc := hftc_res.2
    have hint_L : IntervalIntegrable (fun s ↦ D.L s (x s) (u_star s)) volume t₀ D.T :=
      D.hL_int ht0 htT le_rfl hu_star x₀
    have hzero : ∫ s in t₀..D.T,
        (W_t s (x s) + ⟪W_x s (x s), D.f s (x s) (u_star s)⟫_ℝ + D.L s (x s) (u_star s)) = 0 := by
      rw [← intervalIntegral.integral_zero (a := t₀) (b := D.T)]
      refine intervalIntegral.integral_congr_ae ?_
      filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp heq_ae] with s hs hsm
      rw [uIoc_of_le htT] at hsm
      exact hs ⟨hsm.1.le, hsm.2⟩
    rw [intervalIntegral.integral_add hint_W hint_L, hftc, hW_term (x D.T)] at hzero
    simp only [BolzaControlData.bolzaCostFrom, bolzaCost]
    linarith
  exact ⟨hcost_eq, fun u hu hu_U ↦ hcost_eq ▸ hlower u hu hu_U⟩

end ClassicalVerification

/-! ### 13.21 Crandall–Lions Viscosity Solutions and Comparison/Uniqueness -/

section ViscositySolutions

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

/-- **Crandall–Lions Viscosity Subsolution** on `[0, T) × H` for the backward terminal-value HJB
equation `∂_t u + H_hjb(t, x, D_x u) ≥ 0`: whenever `φ ∈ C¹(ℝ × H)` touches `u` from above on
`(Ico 0 T) ×ˢ univ` at `(t₀, x₀)` (local maximum of `u - φ` in `[0, T) × H`), we have
`0 ≤ φ_t(t₀, x₀) + H_hjb(t₀, x₀, φ_x(t₀, x₀))`. -/
def IsHJBViscositySubsolution (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (U_set : Set U)
    (T : ℝ) (u : ℝ → H → ℝ) : Prop :=
  ∀ (φ : ℝ → H → ℝ) (φ_t : ℝ) (φ_x : H) (t₀ : ℝ) (x₀ : H),
    t₀ ∈ Ico 0 T → ContDiff ℝ 1 (Function.uncurry φ) →
    HasJointDeriv φ (fun _ _ ↦ φ_t) (fun _ _ ↦ φ_x) t₀ x₀ →
    (∃ δ > 0, ∀ t ∈ Ico 0 T, ∀ x : H,
      |t - t₀| ≤ δ → ‖x - x₀‖ ≤ δ → u t x - φ t x ≤ u t₀ x₀ - φ t₀ x₀) →
    0 ≤ φ_t + hjbHamiltonian f L U_set t₀ x₀ φ_x

/-- **Crandall–Lions Viscosity Supersolution** on `[0, T) × H` for `∂_t v + H_hjb(t, x, D_x v) ≤ 0`:
whenever `φ ∈ C¹(ℝ × H)` touches `v` from below on `(Ico 0 T) ×ˢ univ` at `(t₀, x₀)` (local minimum
of `v - φ` in `[0, T) × H`), we have `φ_t(t₀, x₀) + H_hjb(t₀, x₀, φ_x(t₀, x₀)) ≤ 0`. -/
def IsHJBViscositySupersolution (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (U_set : Set U)
    (T : ℝ) (v : ℝ → H → ℝ) : Prop :=
  ∀ (φ : ℝ → H → ℝ) (φ_t : ℝ) (φ_x : H) (t₀ : ℝ) (x₀ : H),
    t₀ ∈ Ico 0 T → ContDiff ℝ 1 (Function.uncurry φ) →
    HasJointDeriv φ (fun _ _ ↦ φ_t) (fun _ _ ↦ φ_x) t₀ x₀ →
    (∃ δ > 0, ∀ t ∈ Ico 0 T, ∀ x : H,
      |t - t₀| ≤ δ → ‖x - x₀‖ ≤ δ → v t₀ x₀ - φ t₀ x₀ ≤ v t x - φ t x) →
    φ_t + hjbHamiltonian f L U_set t₀ x₀ φ_x ≤ 0

/-- A **Crandall–Lions Viscosity Solution** of the HJB terminal-value problem is both a viscosity
subsolution and a viscosity supersolution on `[0, T) × H`, satisfying `u(T, ·) = Φ`. -/
structure IsHJBViscositySolution (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (Φ : H → ℝ)
    (U_set : Set U) (T : ℝ) (u : ℝ → H → ℝ) : Prop where
  /-- Terminal boundary condition `u(T, x) = Φ(x)`. -/
  terminal : ∀ x : H, u T x = Φ x
  /-- Viscosity subsolution property on `[0, T) × H`. -/
  subsolution : IsHJBViscositySubsolution f L U_set T u
  /-- Viscosity supersolution property on `[0, T) × H`. -/
  supersolution : IsHJBViscositySupersolution f L U_set T u

lemma stateFrom_stay_in_ball (D : BolzaControlData H U) {t₀ τ : ℝ}
    (ht0 : 0 ≤ t₀) (htτ : t₀ ≤ τ) (hτT : τ ≤ D.T)
    (x₀ : H) {u : ℝ → U} (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u)
    {M_f δ₀ δ₁ : ℝ} (hMf : 0 < M_f) (_hδ₁ : 0 < δ₁) (hδ_le : δ₁ ≤ δ₀)
    (hτ_small : M_f * (τ - t₀) < δ₁)
    (hf_bd : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
      ∀ y ∈ Metric.closedBall x₀ δ₀, ‖D.f s y (u s)‖ ≤ M_f) :
    ∀ s ∈ Icc t₀ τ, ‖D.stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu s - x₀‖ ≤ δ₁ := by
  let x := D.stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu
  have hx_cont : ContinuousOn x (Icc t₀ τ) :=
    (D.continuousOn_stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu).mono (Icc_subset_Icc_right hτT)
  let B : Set ℝ := { r ∈ Icc t₀ τ | δ₁ ≤ ‖x r - x₀‖ }
  by_contra hnot
  push Not at hnot
  obtain ⟨r₀, hr₀_mem, hr₀_lt⟩ := hnot
  have hB_ne : B.Nonempty := ⟨r₀, hr₀_mem, hr₀_lt.le⟩
  have hB_closed : IsClosed B :=
    ((hx_cont.sub continuousOn_const).norm).preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hr_mem : sInf B ∈ B := hB_closed.csInf_mem hB_ne ⟨t₀, fun _ hr ↦ hr.1.1⟩
  let r_star := sInf B
  have hr_Icc : r_star ∈ Icc t₀ τ := hr_mem.1
  have hr_δ : δ₁ ≤ ‖x r_star - x₀‖ := hr_mem.2
  have hbefore : ∀ s ∈ Ico t₀ r_star, ‖x s - x₀‖ ≤ δ₀ := by
    intro s hs
    have hs_not : s ∉ B := fun hmem ↦ (not_le_of_gt hs.2)
      (csInf_le ⟨t₀, fun _ hr ↦ hr.1.1⟩ hmem)
    have hlt : ‖x s - x₀‖ < δ₁ := by
      by_contra hge
      exact hs_not ⟨⟨hs.1, hs.2.le.trans hr_Icc.2⟩, not_lt.mp hge⟩
    exact hlt.le.trans hδ_le
  have hbound_int : ‖∫ s in t₀..r_star, D.f s (x s) (u s)‖ ≤
      ∫ _s in t₀..r_star, M_f := by
    refine intervalIntegral.norm_integral_le_of_norm_le hr_Icc.1 ?_ intervalIntegrable_const
    have hsub : Icc t₀ r_star ⊆ Icc t₀ τ := Icc_subset_Icc_right hr_Icc.2
    have hf_r : ∀ᵐ s ∂volume.restrict (Icc t₀ r_star),
        ∀ y ∈ Metric.closedBall x₀ δ₀, ‖D.f s y (u s)‖ ≤ M_f :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hf_bd
    have hne_r : ∀ᵐ s : ℝ ∂volume, s ≠ r_star := by rw [ae_iff]; simp
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hf_r, hne_r] with s hs hsne hsm
    have hs_Ico : s ∈ Ico t₀ r_star := ⟨hsm.1.le, lt_of_le_of_ne hsm.2 hsne⟩
    exact hs ⟨hsm.1.le, hsm.2⟩ (x s) (Metric.mem_closedBall.mpr
      (by rw [dist_eq_norm]; exact hbefore s hs_Ico))
  have hxr_eq : x r_star - x₀ = ∫ s in t₀..r_star, D.f s (x s) (u s) := by
    have h := D.stateFrom_eq_add_intervalIntegral ht0 (htτ.trans hτT) le_rfl x₀ hu r_star
      ⟨hr_Icc.1, hr_Icc.2.trans hτT⟩
    change x r_star = _ at h
    rw [h, add_sub_cancel_left]
  rw [hxr_eq] at hr_δ
  simp only [intervalIntegral.integral_const, smul_eq_mul] at hbound_int
  have hlt_final : M_f * (r_star - t₀) < δ₁ :=
    (mul_le_mul_of_nonneg_left (by linarith [hr_Icc.2]) hMf.le).trans_lt hτ_small
  linarith

/-- **13.21 Value Function is a Viscosity Solution of HJB.**
Under boundedness below/nonemptiness of Bolza cost sets, constant-control admissibility for `U_set`,
and local boundedness + uniform equicontinuity in `(t, x)` of `(f, L)` across `v ∈ U_set`,
the Bellman value function `D.valueFunction` is a Crandall–Lions viscosity solution of the HJB
equation. -/
@[main_result, folklore]
theorem bellman_valueFunction_isViscositySolution (D : BolzaControlData H U) (U_set : Set U)
    (hU_ne : U_set.Nonempty)
    (hU_const : ∀ v ∈ U_set, ∀ t ∈ Icc 0 D.T, v ∈ D.admissible t)
    (h_adm_U : ∀ {a b : ℝ} {u : ℝ → U}, 0 ≤ a → a ≤ b → b ≤ D.T →
      IsOpenLoopAdmissible D.admissible a b u →
      ∀ᵐ s ∂volume.restrict (Icc a b), u s ∈ U_set)
    (hbdd : ∀ t ∈ Icc 0 D.T, ∀ x : H, BddBelow (D.bolzaCostSet t x))
    (hne : ∀ t ∈ Icc 0 D.T, ∀ x : H, (D.bolzaCostSet t x).Nonempty)
    (hH_bdd : ∀ t ∈ Ico 0 D.T, ∀ x q : H,
      BddBelow ((fun v ↦ ⟪q, D.f t x v⟫_ℝ + D.L t x v) '' U_set))
    (hfL_local : ∀ t₀ ∈ Ico 0 D.T, ∀ x₀ : H,
      ∃ M_f > 0, ∃ δ₀ > 0,
        (∀ s ∈ Icc t₀ (min D.T (t₀ + δ₀)), ∀ y ∈ Metric.closedBall x₀ δ₀,
          ∀ v ∈ U_set, ‖D.f s y v‖ ≤ M_f) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc t₀ (min D.T (t₀ + δ)), ∀ y ∈ Metric.closedBall x₀ δ,
          ∀ v ∈ U_set,
            ‖D.f s y v - D.f t₀ x₀ v‖ ≤ ε ∧ |D.L s y v - D.L t₀ x₀ v| ≤ ε)) :
    IsHJBViscositySolution D.f D.L D.Φ U_set D.T D.valueFunction := by
  have hterm : ∀ x : H, D.valueFunction D.T x = D.Φ x := by
    intro x
    obtain ⟨v₀, hv₀⟩ := hU_ne
    refine D.valueFunction_terminal x ⟨fun _ ↦ v₀, measurable_const, ?_⟩
    exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht ↦ hU_const v₀ hv₀ t
      ⟨D.hT.trans ht.1, ht.2⟩
  have hD_φ_fn : ∀ (φ : ℝ → H → ℝ), ContDiff ℝ 1 (Function.uncurry φ) →
      ∀ (s : ℝ) (y : H),
        HasJointDeriv φ
          (fun r z ↦ fderiv ℝ (Function.uncurry φ) (r, z) (1, 0))
          (fun r z ↦ (InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ H)))
          s y := by
    intro φ hφ_c1 s y
    let Dφ := fderiv ℝ (Function.uncurry φ) (s, y)
    let gt := Dφ (1, 0)
    let gx := (InnerProductSpace.toDual ℝ H).symm (Dφ.comp (ContinuousLinearMap.inr ℝ ℝ H))
    have hfd := (hφ_c1.differentiable one_ne_zero (s, y)).hasFDerivAt
    refine hfd.congr_fderiv (ContinuousLinearMap.ext fun ⟨dt, dx⟩ ↦ ?_)
    have hp_eq : (dt, dx) = dt • ((1 : ℝ), (0 : H)) + ContinuousLinearMap.inr ℝ ℝ H dx := by
      ext <;> simp
    conv_lhs => rw [hp_eq, map_add, map_smul]
    simp only [_root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
      innerSL_apply_apply]
    change dt * gt + Dφ (ContinuousLinearMap.inr ℝ ℝ H dx) =
      gt • dt + ((InnerProductSpace.toDual ℝ H) gx) dx
    rw [LinearIsometryEquiv.apply_symm_apply]
    simp [Dφ, gt, smul_eq_mul, mul_comm]
  have hφ_cont_fn : ∀ (φ : ℝ → H → ℝ), ContDiff ℝ 1 (Function.uncurry φ) →
      Continuous (fun p : ℝ × H ↦ (fderiv ℝ (Function.uncurry φ) p (1, 0),
        (InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) p).comp (ContinuousLinearMap.inr ℝ ℝ H)))) := by
    intro φ hφ_c1
    have hcont_fderiv : Continuous fun p : ℝ × H ↦ fderiv ℝ (Function.uncurry φ) p :=
      hφ_c1.continuous_fderiv one_ne_zero
    refine Continuous.prodMk ?_ ?_
    · exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : H))).continuous.comp hcont_fderiv
    · refine (InnerProductSpace.toDual ℝ H).symm.continuous.comp ?_
      exact (ContinuousLinearMap.precomp ℝ (ContinuousLinearMap.inr ℝ ℝ H)).continuous.comp
        hcont_fderiv
  have hderiv_extract : ∀ (φ : ℝ → H → ℝ) (φ_t : ℝ) (φ_x : H) (t₀ : ℝ) (x₀ : H),
      ContDiff ℝ 1 (Function.uncurry φ) →
      HasJointDeriv φ (fun _ _ ↦ φ_t) (fun _ _ ↦ φ_x) t₀ x₀ →
      fderiv ℝ (Function.uncurry φ) (t₀, x₀) (1, 0) = φ_t ∧
      (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ H)) = φ_x := by
    intro φ φ_t φ_x t₀ x₀ hφ_c1 hφ_der
    have huniq := (hD_φ_fn φ hφ_c1 t₀ x₀).unique hφ_der
    refine ⟨?_, ?_⟩
    · have := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L ((1 : ℝ), (0 : H))) huniq
      simpa using this
    · refine ext_inner_right ℝ fun w ↦ ?_
      change ((InnerProductSpace.toDual ℝ H) ((InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (Function.uncurry φ) (t₀, x₀)).comp (ContinuousLinearMap.inr ℝ ℝ H)))) w =
        ⟪φ_x, w⟫_ℝ
      rw [LinearIsometryEquiv.apply_symm_apply]
      have := congrArg (fun L : ℝ × H →L[ℝ] ℝ ↦ L ((0 : ℝ), w)) huniq
      simpa [ContinuousLinearMap.comp_apply, innerSL_apply_apply] using this
  refine ⟨hterm, ?_, ?_⟩
  · intro φ φ_t φ_x t₀ x₀ ht₀ hφ_c1 hφ_der ⟨δ_loc, hδ_loc, hmax⟩
    obtain ⟨hφt_eq, hφx_eq⟩ := hderiv_extract φ φ_t φ_x t₀ x₀ hφ_c1 hφ_der
    rw [add_comm, ← neg_le_iff_add_nonneg]
    refine le_csInf (hU_ne.image _) ?_
    rintro _ ⟨v, hvU, rfl⟩
    obtain ⟨M_f, hMf, δ₀, hδ₀, hf_bd, hfL_cont⟩ := hfL_local t₀ ht₀ x₀
    by_contra hneg
    push Not at hneg
    set gap := -(φ_t + ⟪φ_x, D.f t₀ x₀ v⟫_ℝ + D.L t₀ x₀ v)
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have hcont_at := (hφ_cont_fn φ hφ_c1).continuousAt (x := (t₀, x₀))
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ_φ, hδ_φ, hδ_φ_spec⟩ := hcont_at (gap / (8 * (M_f + 1))) (by positivity)
    obtain ⟨δ_fl, hδ_fl, hfl_spec⟩ := hfL_cont (gap / (8 * (‖φ_x‖ + 1))) (by positivity)
    let δ₁ := min (min δ_loc δ₀) (min (δ_φ / 2) δ_fl)
    have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ_loc hδ₀) (lt_min (half_pos hδ_φ) hδ_fl)
    let h := min ((D.T - t₀) / 2) (min (δ₁ / 2) (δ₁ / (2 * (M_f + 1))))
    have hh : 0 < h :=
      lt_min (half_pos (sub_pos.mpr ht₀.2)) (lt_min (half_pos hδ₁) (div_pos hδ₁ (by positivity)))
    let τ := t₀ + h
    have hτT : τ ≤ D.T := by
      have : h ≤ (D.T - t₀) / 2 := min_le_left _ _
      dsimp [τ]; linarith [ht₀.2]
    have htτ : t₀ ≤ τ := le_add_of_nonneg_right hh.le
    have hδ₁_le_0 : δ₁ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hMf_lt : M_f * (τ - t₀) < δ₁ := by
      have hh_bd : h ≤ δ₁ / (2 * (M_f + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [show τ - t₀ = h by dsimp [τ]; ring]
      calc M_f * h ≤ M_f * (δ₁ / (2 * (M_f + 1))) := mul_le_mul_of_nonneg_left hh_bd hMf.le
        _ ≤ (M_f + 1) * (δ₁ / (2 * (M_f + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ₁.le (by positivity))
        _ = δ₁ / 2 := by field_simp [show (M_f + 1 : ℝ) ≠ 0 by positivity]
        _ < δ₁ := half_lt_self hδ₁
    let u_v : ℝ → U := fun _ ↦ v
    have hu_adm : IsOpenLoopAdmissible D.admissible t₀ D.T u_v :=
      ⟨measurable_const, ae_restrict_of_forall_mem measurableSet_Icc fun s hs ↦
        hU_const v hvU s ⟨ht₀.1.trans hs.1, hs.2⟩⟩
    let x := D.stateFrom ht₀.1 ht₀.2.le le_rfl x₀ hu_adm
    have hstay : ∀ s ∈ Icc t₀ τ, ‖x s - x₀‖ ≤ δ₁ := by
      refine stateFrom_stay_in_ball D ht₀.1 htτ hτT x₀ hu_adm hMf hδ₁ hδ₁_le_0 hMf_lt ?_
      refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs y hy ↦ ?_
      have hs' : s ∈ Icc t₀ (min D.T (t₀ + δ₀)) := by
        refine ⟨hs.1, le_min (hs.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [τ] at hs; linarith [hs.2, hδ₁_le_0, hδ₁]
      exact hf_bd s hs' y hy v hvU
    have hdpp_le := bellman_dpp_le D ht₀.1 htτ hτT x₀
      (hbdd t₀ ⟨ht₀.1, ht₀.2.le⟩ x₀)
      (fun y ↦ hbdd τ ⟨ht₀.1.trans htτ, hτT⟩ y) (fun y ↦ hne τ ⟨ht₀.1.trans htτ, hτT⟩ y) hu_adm
    have hτ_diff_le : |τ - t₀| ≤ δ_loc := by
      have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : δ₁ ≤ δ_loc := (min_le_left _ _).trans (min_le_left _ _)
      rw [show τ - t₀ = h by dsimp [τ]; ring, abs_of_pos hh]
      linarith
    have hxτ_le : ‖x τ - x₀‖ ≤ δ_loc :=
      (hstay τ (right_mem_Icc.mpr htτ)).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hτ_lt : τ < D.T := by
      have : h ≤ (D.T - t₀) / 2 := min_le_left _ _
      dsimp [τ]; linarith [ht₀.2]
    have hmax_τ := hmax τ ⟨ht₀.1.trans htτ, hτ_lt⟩ (x τ) hτ_diff_le hxτ_le
    have hcomb_int : 0 ≤ φ τ (x τ) - φ t₀ x₀ + ∫ s in t₀..τ, D.L s (x s) v := by
      dsimp [x] at hdpp_le hmax_τ ⊢
      linarith
    obtain ⟨hint_φ, hftc_φ⟩ := hjb_trajectory_ftc D φ
      (fun r z ↦ fderiv ℝ (Function.uncurry φ) (r, z) (1, 0))
      (fun r z ↦ (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (Function.uncurry φ) (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ H)))
      hφ_c1 (fun r _ z ↦ hD_φ_fn φ hφ_c1 r z) ht₀.1 htτ hτT x₀ hu_adm
    dsimp [u_v] at hint_φ hftc_φ
    rw [← hftc_φ] at hcomb_int
    have hint_L : IntervalIntegrable (fun s ↦ D.L s (x s) v) volume t₀ τ :=
      (D.hL_int ht₀.1 ht₀.2.le le_rfl hu_adm x₀).mono_set
        (by rw [uIcc_of_le htτ, uIcc_of_le ht₀.2.le]; exact Icc_subset_Icc_right hτT)
    rw [← intervalIntegral.integral_add hint_φ hint_L] at hcomb_int
    have hpt_neg : ∀ s ∈ Icc t₀ τ,
        fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) +
        ⟪(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
          D.f s (x s) v⟫_ℝ + D.L s (x s) v ≤ -gap / 4 := by
      intro s hs
      have h_dist_sx : dist (s, x s) (t₀, x₀) < δ_φ := by
        have hs1 : |s - t₀| ≤ δ₁ := by
          have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          dsimp [τ] at hs; linarith [hs.2, hδ₁]
        have hs2 : ‖x s - x₀‖ ≤ δ₁ := hstay s hs
        have h1 : δ₁ ≤ δ_φ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact (max_le (hs1.trans h1) (hs2.trans h1)).trans_lt (half_lt_self hδ_φ)
      have hφ_bd := hδ_φ_spec h_dist_sx
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hφ_bd
      have hdt : |fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) - φ_t| < gap / (8 * (M_f + 1)) := by
        rw [← hφt_eq]
        exact (le_max_left _ _).trans_lt hφ_bd
      have hdx : ‖(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)) -
          φ_x‖ < gap / (8 * (M_f + 1)) := by
        rw [← hφx_eq]
        exact (le_max_right _ _).trans_lt hφ_bd
      have hs_fl : s ∈ Icc t₀ (min D.T (t₀ + δ_fl)) := by
        refine ⟨hs.1, le_min (hs.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h1 : δ₁ ≤ δ_fl := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [τ] at hs; linarith [hs.2, h1, hδ₁]
      have hy_fl : x s ∈ Metric.closedBall x₀ δ_fl := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hstay s hs).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hs_0 : s ∈ Icc t₀ (min D.T (t₀ + δ₀)) := by
        refine ⟨hs.1, le_min (hs.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [τ] at hs; linarith [hs.2, hδ₁_le_0, hδ₁]
      have hy_0 : x s ∈ Metric.closedBall x₀ δ₀ := Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (hstay s hs).trans hδ₁_le_0)
      have hf_s_bd : ‖D.f s (x s) v‖ ≤ M_f := hf_bd s hs_0 (x s) hy_0 v hvU
      obtain ⟨hf_diff, hL_diff⟩ := hfl_spec s hs_fl (x s) hy_fl v hvU
      have hterm1 : fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) ≤ φ_t + gap / 8 := by
        have h1 : fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) - φ_t ≤
            gap / (8 * (M_f + 1)) := (le_abs_self _).trans hdt.le
        have h2 : gap / (8 * (M_f + 1)) ≤ gap / 8 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) (by linarith [hMf])
        linarith
      have hterm2 : ⟪(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
          D.f s (x s) v⟫_ℝ ≤ ⟪φ_x, D.f t₀ x₀ v⟫_ℝ + gap / 4 := by
        have hsplit : ⟪(InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
            D.f s (x s) v⟫_ℝ - ⟪φ_x, D.f t₀ x₀ v⟫_ℝ =
            ⟪(InnerProductSpace.toDual ℝ H).symm
              ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)) -
              φ_x, D.f s (x s) v⟫_ℝ + ⟪φ_x, D.f s (x s) v - D.f t₀ x₀ v⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right]; ring
        have hA : ⟪(InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)) -
            φ_x, D.f s (x s) v⟫_ℝ ≤ gap / 8 := by
          refine (real_inner_le_norm _ _).trans ?_
          calc ‖(InnerProductSpace.toDual ℝ H).symm
                ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp
                  (ContinuousLinearMap.inr ℝ ℝ H)) - φ_x‖ * ‖D.f s (x s) v‖
            _ ≤ (gap / (8 * (M_f + 1))) * M_f :=
                mul_le_mul hdx.le hf_s_bd (norm_nonneg _) (by positivity)
            _ ≤ (gap / (8 * (M_f + 1))) * (M_f + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = gap / 8 := by field_simp [show (M_f + 1 : ℝ) ≠ 0 by positivity]
        have hB : ⟪φ_x, D.f s (x s) v - D.f t₀ x₀ v⟫_ℝ ≤ gap / 8 := by
          refine (real_inner_le_norm _ _).trans ?_
          calc ‖φ_x‖ * ‖D.f s (x s) v - D.f t₀ x₀ v‖
            _ ≤ ‖φ_x‖ * (gap / (8 * (‖φ_x‖ + 1))) :=
                mul_le_mul_of_nonneg_left hf_diff (norm_nonneg _)
            _ ≤ (‖φ_x‖ + 1) * (gap / (8 * (‖φ_x‖ + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = gap / 8 := by field_simp [show (‖φ_x‖ + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have hterm3 : D.L s (x s) v ≤ D.L t₀ x₀ v + gap / 8 := by
        have h1 : D.L s (x s) v - D.L t₀ x₀ v ≤ gap / (8 * (‖φ_x‖ + 1)) :=
          (le_abs_self _).trans hL_diff
        have h2 : gap / (8 * (‖φ_x‖ + 1)) ≤ gap / 8 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) (by linarith [norm_nonneg φ_x])
        linarith
      have hgap_eq : φ_t + ⟪φ_x, D.f t₀ x₀ v⟫_ℝ + D.L t₀ x₀ v = -gap := by dsimp [gap]; ring
      linarith
    have hupper : ∫ s in t₀..τ,
        (fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) +
        ⟪(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
          D.f s (x s) v⟫_ℝ + D.L s (x s) v) ≤ ∫ _s in t₀..τ, (-gap / 4) := by
      refine intervalIntegral.integral_mono_on htτ (hint_φ.add hint_L)
        intervalIntegrable_const fun s hs ↦ hpt_neg s hs
    simp only [intervalIntegral.integral_const, smul_eq_mul] at hupper
    have hneg_int : (τ - t₀) * (-gap / 4) < 0 :=
      mul_neg_of_pos_of_neg (by dsimp [τ]; linarith [hh]) (by linarith)
    linarith
  · intro φ φ_t φ_x t₀ x₀ ht₀ hφ_c1 hφ_der ⟨δ_loc, hδ_loc, hmin⟩
    obtain ⟨hφt_eq, hφx_eq⟩ := hderiv_extract φ φ_t φ_x t₀ x₀ hφ_c1 hφ_der
    obtain ⟨M_f, hMf, δ₀, hδ₀, hf_bd, hfL_cont⟩ := hfL_local t₀ ht₀ x₀
    by_contra hpos
    push Not at hpos
    set gap := φ_t + hjbHamiltonian D.f D.L U_set t₀ x₀ φ_x
    have hgap : 0 < gap := by dsimp [gap]; linarith
    have hcont_at := (hφ_cont_fn φ hφ_c1).continuousAt (x := (t₀, x₀))
    rw [Metric.continuousAt_iff] at hcont_at
    obtain ⟨δ_φ, hδ_φ, hδ_φ_spec⟩ := hcont_at (gap / (8 * (M_f + 1))) (by positivity)
    obtain ⟨δ_fl, hδ_fl, hfl_spec⟩ := hfL_cont (gap / (8 * (‖φ_x‖ + 1))) (by positivity)
    let δ₁ := min (min δ_loc δ₀) (min (δ_φ / 2) δ_fl)
    have hδ₁ : 0 < δ₁ := lt_min (lt_min hδ_loc hδ₀) (lt_min (half_pos hδ_φ) hδ_fl)
    let h := min ((D.T - t₀) / 2) (min (δ₁ / 2) (δ₁ / (2 * (M_f + 1))))
    have hh : 0 < h :=
      lt_min (half_pos (sub_pos.mpr ht₀.2)) (lt_min (half_pos hδ₁) (div_pos hδ₁ (by positivity)))
    let τ := t₀ + h
    have hτT : τ ≤ D.T := by
      have : h ≤ (D.T - t₀) / 2 := min_le_left _ _
      dsimp [τ]; linarith [ht₀.2]
    have htτ : t₀ ≤ τ := le_add_of_nonneg_right hh.le
    have hδ₁_le_0 : δ₁ ≤ δ₀ := (min_le_left _ _).trans (min_le_right _ _)
    have hMf_lt : M_f * (τ - t₀) < δ₁ := by
      have hh_bd : h ≤ δ₁ / (2 * (M_f + 1)) := (min_le_right _ _).trans (min_le_right _ _)
      rw [show τ - t₀ = h by dsimp [τ]; ring]
      calc M_f * h ≤ M_f * (δ₁ / (2 * (M_f + 1))) := mul_le_mul_of_nonneg_left hh_bd hMf.le
        _ ≤ (M_f + 1) * (δ₁ / (2 * (M_f + 1))) :=
            mul_le_mul_of_nonneg_right (by linarith) (div_nonneg hδ₁.le (by positivity))
        _ = δ₁ / 2 := by field_simp [show (M_f + 1 : ℝ) ≠ 0 by positivity]
        _ < δ₁ := half_lt_self hδ₁
    let S_dpp : Set ℝ :=
      { r : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u),
        r = (∫ s in t₀..τ, D.L s (D.stateFrom ht₀.1 ht₀.2.le le_rfl x₀ hu s) (u s)) +
          D.valueFunction τ (D.stateFrom ht₀.1 ht₀.2.le le_rfl x₀ hu τ) }
    have hS_ne : S_dpp.Nonempty := by
      obtain ⟨_, _, _, u₀, hu₀, rfl⟩ := hne t₀ ⟨ht₀.1, ht₀.2.le⟩ x₀
      exact ⟨_, u₀, hu₀, rfl⟩
    have hdpp := bellman_dynamic_programming_principle D ht₀.1 htτ hτT x₀
      (hbdd t₀ ⟨ht₀.1, ht₀.2.le⟩ x₀) (hne t₀ ⟨ht₀.1, ht₀.2.le⟩ x₀)
      (fun y ↦ hbdd τ ⟨ht₀.1.trans htτ, hτT⟩ y) (fun y ↦ hne τ ⟨ht₀.1.trans htτ, hτT⟩ y)
    obtain ⟨r_opt, ⟨u, hu, rfl⟩, hr_lt⟩ := exists_lt_of_csInf_lt hS_ne
      (by rw [← hdpp]; linarith [mul_pos hh hgap] :
        sInf S_dpp < D.valueFunction t₀ x₀ + (gap / 4) * h)
    let x := D.stateFrom ht₀.1 ht₀.2.le le_rfl x₀ hu
    have hu_U : ∀ᵐ s ∂volume.restrict (Icc t₀ τ), u s ∈ U_set :=
      ae_mono (Measure.restrict_mono (Icc_subset_Icc_right hτT) le_rfl)
        (h_adm_U ht₀.1 ht₀.2.le le_rfl hu)
    have hstay : ∀ s ∈ Icc t₀ τ, ‖x s - x₀‖ ≤ δ₁ := by
      refine stateFrom_stay_in_ball D ht₀.1 htτ hτT x₀ hu hMf hδ₁ hδ₁_le_0 hMf_lt ?_
      filter_upwards [hu_U, ae_restrict_mem measurableSet_Icc] with s hsU hs_mem y hy
      have hs' : s ∈ Icc t₀ (min D.T (t₀ + δ₀)) := by
        refine ⟨hs_mem.1, le_min (hs_mem.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [τ] at hs_mem; linarith [hs_mem.2, hδ₁_le_0, hδ₁]
      exact hf_bd s hs' y hy (u s) hsU
    have hτ_diff_le : |τ - t₀| ≤ δ_loc := by
      have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
      have h1 : δ₁ ≤ δ_loc := (min_le_left _ _).trans (min_le_left _ _)
      rw [show τ - t₀ = h by dsimp [τ]; ring, abs_of_pos hh]
      linarith
    have hxτ_le : ‖x τ - x₀‖ ≤ δ_loc :=
      (hstay τ (right_mem_Icc.mpr htτ)).trans ((min_le_left _ _).trans (min_le_left _ _))
    have hτ_lt : τ < D.T := by
      have : h ≤ (D.T - t₀) / 2 := min_le_left _ _
      dsimp [τ]; linarith [ht₀.2]
    have hmin_τ := hmin τ ⟨ht₀.1.trans htτ, hτ_lt⟩ (x τ) hτ_diff_le hxτ_le
    have hcomb_lt : φ τ (x τ) - φ t₀ x₀ + ∫ s in t₀..τ, D.L s (x s) (u s) < (gap / 4) * h := by
      dsimp [x] at hr_lt hmin_τ ⊢
      linarith
    obtain ⟨hint_φ, hftc_φ⟩ := hjb_trajectory_ftc D φ
      (fun r z ↦ fderiv ℝ (Function.uncurry φ) (r, z) (1, 0))
      (fun r z ↦ (InnerProductSpace.toDual ℝ H).symm
        ((fderiv ℝ (Function.uncurry φ) (r, z)).comp (ContinuousLinearMap.inr ℝ ℝ H)))
      hφ_c1 (fun r _ z ↦ hD_φ_fn φ hφ_c1 r z) ht₀.1 htτ hτT x₀ hu
    rw [← hftc_φ] at hcomb_lt
    have hint_L : IntervalIntegrable (fun s ↦ D.L s (x s) (u s)) volume t₀ τ :=
      (D.hL_int ht₀.1 ht₀.2.le le_rfl hu x₀).mono_set
        (by rw [uIcc_of_le htτ, uIcc_of_le ht₀.2.le]; exact Icc_subset_Icc_right hτT)
    rw [← intervalIntegral.integral_add hint_φ hint_L] at hcomb_lt
    have hpt_pos : ∀ᵐ s ∂volume.restrict (Icc t₀ τ),
        gap / 2 ≤ fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) +
        ⟪(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
          D.f s (x s) (u s)⟫_ℝ + D.L s (x s) (u s) := by
      filter_upwards [hu_U, ae_restrict_mem measurableSet_Icc] with s hsU hs
      have h_dist_sx : dist (s, x s) (t₀, x₀) < δ_φ := by
        have hs1 : |s - t₀| ≤ δ₁ := by
          have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
          rw [abs_of_nonneg (sub_nonneg.mpr hs.1)]
          dsimp [τ] at hs; linarith [hs.2, hδ₁]
        have hs2 : ‖x s - x₀‖ ≤ δ₁ := hstay s hs
        have h1 : δ₁ ≤ δ_φ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm]
        exact (max_le (hs1.trans h1) (hs2.trans h1)).trans_lt (half_lt_self hδ_φ)
      have hφ_bd := hδ_φ_spec h_dist_sx
      rw [Prod.dist_eq, Real.dist_eq, dist_eq_norm] at hφ_bd
      have hdt : |fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) - φ_t| < gap / (8 * (M_f + 1)) := by
        rw [← hφt_eq]
        exact (le_max_left _ _).trans_lt hφ_bd
      have hdx : ‖(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)) -
          φ_x‖ < gap / (8 * (M_f + 1)) := by
        rw [← hφx_eq]
        exact (le_max_right _ _).trans_lt hφ_bd
      have hs_fl : s ∈ Icc t₀ (min D.T (t₀ + δ_fl)) := by
        refine ⟨hs.1, le_min (hs.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        have h1 : δ₁ ≤ δ_fl := (min_le_right _ _).trans (min_le_right _ _)
        dsimp [τ] at hs; linarith [hs.2, h1, hδ₁]
      have hy_fl : x s ∈ Metric.closedBall x₀ δ_fl := by
        rw [Metric.mem_closedBall, dist_eq_norm]
        exact (hstay s hs).trans ((min_le_right _ _).trans (min_le_right _ _))
      have hs_0 : s ∈ Icc t₀ (min D.T (t₀ + δ₀)) := by
        refine ⟨hs.1, le_min (hs.2.trans hτT) ?_⟩
        have : h ≤ δ₁ / 2 := (min_le_right _ _).trans (min_le_left _ _)
        dsimp [τ] at hs; linarith [hs.2, hδ₁_le_0, hδ₁]
      have hy_0 : x s ∈ Metric.closedBall x₀ δ₀ := Metric.mem_closedBall.mpr
        (by rw [dist_eq_norm]; exact (hstay s hs).trans hδ₁_le_0)
      have hf_s_bd : ‖D.f s (x s) (u s)‖ ≤ M_f := hf_bd s hs_0 (x s) hy_0 (u s) hsU
      obtain ⟨hf_diff, hL_diff⟩ := hfl_spec s hs_fl (x s) hy_fl (u s) hsU
      have hterm1 : φ_t - gap / 8 ≤ fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) := by
        have h1 : φ_t - fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) ≤
            gap / (8 * (M_f + 1)) :=
          (le_abs_self _).trans (by rw [abs_sub_comm]; exact hdt.le)
        have h2 : gap / (8 * (M_f + 1)) ≤ gap / 8 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) (by linarith [hMf])
        linarith
      have hterm2 : ⟪φ_x, D.f t₀ x₀ (u s)⟫_ℝ - gap / 4 ≤
          ⟪(InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
            D.f s (x s) (u s)⟫_ℝ := by
        have hsplit : ⟪φ_x, D.f t₀ x₀ (u s)⟫_ℝ -
            ⟪(InnerProductSpace.toDual ℝ H).symm
              ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
              D.f s (x s) (u s)⟫_ℝ =
            ⟪φ_x - (InnerProductSpace.toDual ℝ H).symm
              ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
              D.f s (x s) (u s)⟫_ℝ + ⟪φ_x, D.f t₀ x₀ (u s) - D.f s (x s) (u s)⟫_ℝ := by
          rw [inner_sub_left, inner_sub_right]; ring
        have hA : ⟪φ_x - (InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
            D.f s (x s) (u s)⟫_ℝ ≤ gap / 8 := by
          refine (real_inner_le_norm _ _).trans ?_
          calc ‖φ_x - (InnerProductSpace.toDual ℝ H).symm
                ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp
                  (ContinuousLinearMap.inr ℝ ℝ H))‖ * ‖D.f s (x s) (u s)‖
            _ ≤ (gap / (8 * (M_f + 1))) * M_f := by
                rw [norm_sub_rev]; exact mul_le_mul hdx.le hf_s_bd (norm_nonneg _) (by positivity)
            _ ≤ (gap / (8 * (M_f + 1))) * (M_f + 1) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
            _ = gap / 8 := by field_simp [show (M_f + 1 : ℝ) ≠ 0 by positivity]
        have hB : ⟪φ_x, D.f t₀ x₀ (u s) - D.f s (x s) (u s)⟫_ℝ ≤ gap / 8 := by
          refine (real_inner_le_norm _ _).trans ?_
          calc ‖φ_x‖ * ‖D.f t₀ x₀ (u s) - D.f s (x s) (u s)‖
            _ ≤ ‖φ_x‖ * (gap / (8 * (‖φ_x‖ + 1))) := by
                rw [norm_sub_rev]; exact mul_le_mul_of_nonneg_left hf_diff (norm_nonneg _)
            _ ≤ (‖φ_x‖ + 1) * (gap / (8 * (‖φ_x‖ + 1))) :=
                mul_le_mul_of_nonneg_right (by linarith) (by positivity)
            _ = gap / 8 := by field_simp [show (‖φ_x‖ + 1 : ℝ) ≠ 0 by positivity]
        linarith
      have hterm3 : D.L t₀ x₀ (u s) - gap / 8 ≤ D.L s (x s) (u s) := by
        have h1 : D.L t₀ x₀ (u s) - D.L s (x s) (u s) ≤ gap / (8 * (‖φ_x‖ + 1)) :=
          (abs_sub_le_iff.mp hL_diff).2
        have h2 : gap / (8 * (‖φ_x‖ + 1)) ≤ gap / 8 :=
          div_le_div_of_nonneg_left hgap.le (by norm_num) (by linarith [norm_nonneg φ_x])
        linarith
      have hH_le := hjbHamiltonian_le D.f D.L U_set t₀ x₀ φ_x (hH_bdd t₀ ht₀ x₀ φ_x) hsU
      dsimp [gap] at hterm1 hterm2 hterm3 ⊢
      linarith
    have hlower : (gap / 2) * h ≤ ∫ s in t₀..τ,
        (fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) +
        ⟪(InnerProductSpace.toDual ℝ H).symm
          ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
          D.f s (x s) (u s)⟫_ℝ + D.L s (x s) (u s)) := by
      have h1 : ∫ _s in t₀..τ, (gap / 2 : ℝ) ≤ ∫ s in t₀..τ,
          (fderiv ℝ (Function.uncurry φ) (s, x s) (1, 0) +
          ⟪(InnerProductSpace.toDual ℝ H).symm
            ((fderiv ℝ (Function.uncurry φ) (s, x s)).comp (ContinuousLinearMap.inr ℝ ℝ H)),
            D.f s (x s) (u s)⟫_ℝ + D.L s (x s) (u s)) := by
        refine intervalIntegral.integral_mono_ae_restrict htτ intervalIntegrable_const
          (hint_φ.add hint_L) hpt_pos
      simp only [intervalIntegral.integral_const, smul_eq_mul,
        show τ - t₀ = h by dsimp [τ]; ring] at h1
      linarith
    linarith [mul_pos hh hgap]

end ViscositySolutions

end OptimalControl
end OptimizationDynamics
