/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory

/-!
# Continuous-Time Infinite-Horizon Dynamic Programming Principle (`13.18`)

Extends the finite-horizon Bellman DPP and viscosity HJB theory of `HJB.lean` to **autonomous
continuous-time infinite-horizon discounted optimal control** on an arbitrary real Hilbert space
`H` (`[bardi1997]`):

1. **Discounted control data & value function** (`DiscountedControlData`, `discountedStateFrom`,
   `discountedCostFrom`, `discountedValueFunction`).
2. **Continuous-time infinite-horizon Bellman Dynamic Programming Principle**
   (`discounted_bellman_dpp`): for every `τ ≥ 0` and `x ∈ H`,
   `V(x) = inf_u { ∫_0^τ e^{-ρ s} L(x_u(s), u(s)) ds + e^{-ρ τ} V(x_u(τ)) }`.
3. **Global Lipschitz regularity** (`lipschitz_discounted_value_function`):
   `|V(x₁) - V(x₂)| ≤ (L_L / (ρ - lipF)) * ‖x₁ - x₂‖` whenever `ρ > lipF`.
4. **Global midpoint semiconcavity** (`semiconcave_discounted_value_function`): for affine
   dynamics `f(x, u) = A x + B u + f₀` and `c_L`-semiconcave running cost `L(·, u)`,
   `V((x₁ + x₂)/2) ≥ (V(x₁) + V(x₂))/2 - (c_L / (ρ - 2‖A‖)) * ‖x₁ - x₂‖²` whenever `ρ > 2‖A‖`.
5. **Classical `C¹` verification** (`discounted_hjb_verification_classical`) and **Crandall–Lions
   viscosity HJB solution** (`discounted_valueFunction_isViscositySolution`) for
   `ρ V(x) + H(x, ∇V(x)) = 0`.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.OptimalControl.InfiniteHorizonDPP

section DataAndDPP

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

/-- Original data for an autonomous continuous-time infinite-horizon discounted optimal control
problem `min_u ∫_0^∞ e^{-ρ t} L(x(t), u(t)) dt` subject to `x'(t) = f(x(t), u(t))`, `x(0) = x₀`,
and `u(t) ∈ controlSet` on an arbitrary real Hilbert space `H`. -/
structure DiscountedControlData (H U : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace U] where
  /-- Discount rate `ρ > 0`. -/
  ρ : ℝ
  /-- Positivity of the discount rate. -/
  hρ : 0 < ρ
  /-- Autonomous controlled vector field `(x, u) ↦ f x u`. -/
  f : H → U → H
  /-- Autonomous running cost `(x, u) ↦ L x u`. -/
  L : H → U → ℝ
  /-- Admissible control set `controlSet ⊆ U`. -/
  controlSet : Set U
  /-- Uniform spatial Lipschitz constant `lipF ≥ 0` for `x ↦ f x u`. -/
  lipF : ℝ
  /-- Nonnegativity of `lipF`. -/
  hlipF : 0 ≤ lipF
  /-- Admissible open-loop controls on `[0, ∞)` (`StronglyMeasurable`, valued in `controlSet`). -/
  adm : Set (ℝ → U)
  /-- Global Carathéodory-Lipschitz well-posedness on every `[0, T]` (`T ≥ 0`). -/
  hcar : ∀ {u : ℝ → U} {T : ℝ}, u ∈ adm → 0 ≤ T →
    ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f x (u t)) 0 T (fun _ ↦ lipF)
  /-- Shift invariance: `t ↦ u (τ + t)` is admissible for every `τ ≥ 0`. -/
  hshift : ∀ {u : ℝ → U} {τ : ℝ}, u ∈ adm → 0 ≤ τ → (fun t ↦ u (τ + t)) ∈ adm
  /-- Concatenation invariance: splicing `u₁` on `[0, τ]` with `u₂ (· - τ)` on `(τ, ∞)`. -/
  hconcat : ∀ {u₁ u₂ : ℝ → U} {τ : ℝ}, u₁ ∈ adm → u₂ ∈ adm → 0 ≤ τ →
    (fun t ↦ if t ≤ τ then u₁ t else u₂ (t - τ)) ∈ adm
  /-- Discounted running cost is Lebesgue-integrable on `(0, ∞)` along every trajectory. -/
  hL_int : ∀ {u : ℝ → U} (hu : u ∈ adm) (x₀ : H),
    IntegrableOn
      (fun t ↦ Real.exp (-ρ * t) * L (
        if ht : 0 ≤ t then (hcar hu ht).forwardSol x₀ t else x₀) (u t)) (Ioi 0)

namespace DiscountedControlData

/-- Forward trajectory `x_u : ℝ → H` starting from `x₀` at `t = 0` under `u ∈ D.adm`. -/
def stateFrom (D : DiscountedControlData H U) (x₀ : H) {u : ℝ → U} (hu : u ∈ D.adm) (t : ℝ) : H :=
  if ht : 0 ≤ t then (D.hcar hu ht).forwardSol x₀ t else x₀

lemma stateFrom_zero (D : DiscountedControlData H U) (x₀ : H) {u : ℝ → U} (hu : u ∈ D.adm) :
    D.stateFrom x₀ hu 0 = x₀ := by
  simp [stateFrom]

lemma stateFrom_eq_forwardSol (D : DiscountedControlData H U) (x₀ : H)
    {u : ℝ → U} (hu : u ∈ D.adm) {t T : ℝ} (ht0 : 0 ≤ t) (htT : t ≤ T) :
    D.stateFrom x₀ hu t = (D.hcar hu (ht0.trans htT)).forwardSol x₀ t := by
  simp only [stateFrom, ht0, ↓reduceDIte]
  have h1 := D.hcar hu ht0
  have h2 := D.hcar hu (ht0.trans htT)
  have hsol : ∀ r ∈ Icc 0 t,
      h2.forwardSol x₀ r = x₀ + ∫ s in (0 : ℝ)..r, D.f (h2.forwardSol x₀ s) (u s) :=
    fun r hr ↦ h2.forwardSol_eq_add_intervalIntegral x₀ r ⟨hr.1, hr.2.trans htT⟩
  have hcont : ContinuousOn (h2.forwardSol x₀) (Icc 0 t) :=
    (h2.continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right htT)
  exact (h1.eqOn_forwardSol_of_eq_add_intervalIntegral hcont hsol ⟨ht0, le_rfl⟩).symm

lemma continuousOn_stateFrom (D : DiscountedControlData H U) (x₀ : H)
    {u : ℝ → U} (hu : u ∈ D.adm) {T : ℝ} (hT : 0 ≤ T) :
    ContinuousOn (D.stateFrom x₀ hu) (Icc 0 T) :=
  ((D.hcar hu hT).continuousOn_forwardSol x₀).congr
    fun _ ht ↦ D.stateFrom_eq_forwardSol x₀ hu ht.1 ht.2

lemma stateFrom_eq_add_intervalIntegral (D : DiscountedControlData H U) (x₀ : H)
    {u : ℝ → U} (hu : u ∈ D.adm) {t : ℝ} (ht : 0 ≤ t) :
    D.stateFrom x₀ hu t = x₀ + ∫ s in (0 : ℝ)..t, D.f (D.stateFrom x₀ hu s) (u s) := by
  rw [D.stateFrom_eq_forwardSol x₀ hu ht le_rfl,
    (D.hcar hu ht).forwardSol_eq_add_intervalIntegral x₀ t ⟨ht, le_rfl⟩]
  congr 1
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  rw [uIcc_of_le ht] at hs
  rw [D.stateFrom_eq_forwardSol x₀ hu hs.1 hs.2]

/-- Grönwall stability helper: `‖x₁(t) - x₂(t)‖ ≤ exp(lipF * t) * ‖x₁ - x₂‖` for `t ≥ 0`. -/
lemma norm_stateFrom_sub_le (D : DiscountedControlData H U) (x₁ x₂ : H)
    {u : ℝ → U} (hu : u ∈ D.adm) {t : ℝ} (ht : 0 ≤ t) :
    ‖D.stateFrom x₁ hu t - D.stateFrom x₂ hu t‖ ≤ Real.exp (D.lipF * t) * ‖x₁ - x₂‖ := by
  have h1 := D.continuousOn_stateFrom x₁ hu ht
  have h2 := D.continuousOn_stateFrom x₂ hu ht
  have hb := ODE.norm_sub_le_of_eq_add_intervalIntegral
    (f₁ := fun s x ↦ D.f x (u s)) (f₂ := fun s x ↦ D.f x (u s))
    (D.hcar hu ht) h1 h2
    ((D.hcar hu ht).integrableOn_comp h2)
    (fun r hr ↦ by
      rw [D.stateFrom_zero x₁ hu]; exact D.stateFrom_eq_add_intervalIntegral x₁ hu hr.1)
    (fun r hr ↦ by
      rw [D.stateFrom_zero x₂ hu]; exact D.stateFrom_eq_add_intervalIntegral x₂ hu hr.1)
    t ⟨ht, le_rfl⟩
  simp only [D.stateFrom_zero x₁ hu, D.stateFrom_zero x₂ hu, sub_self, norm_zero,
    intervalIntegral.integral_zero, add_zero, intervalIntegral.integral_const, sub_zero,
    smul_eq_mul] at hb
  simpa only [mul_comm] using hb

/-- Infinite-horizon discounted cost `∫_0^∞ e^{-ρ t} L(x_u(t), u(t)) dt`. -/
def discountedCostFrom (D : DiscountedControlData H U) (x₀ : H) {u : ℝ → U}
    (hu : u ∈ D.adm) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-D.ρ * t) * D.L (D.stateFrom x₀ hu t) (u t)

/-- Set of attainable discounted costs starting from `x₀`. -/
def costSet (D : DiscountedControlData H U) (x₀ : H) : Set ℝ :=
  { r : ℝ | ∃ (u : ℝ → U) (hu : u ∈ D.adm), r = D.discountedCostFrom x₀ hu }

/-- Infinite-horizon discounted value function `V(x₀) = inf_{u ∈ adm} J(x₀, u)`. -/
def valueFunction (D : DiscountedControlData H U) (x₀ : H) : ℝ :=
  sInf (D.costSet x₀)

/-- Semigroup flow property for shifted controls:
`x_u(τ + s) = x_{shift τ u}(s)` starting from `x_u(τ)`. -/
lemma stateFrom_add (D : DiscountedControlData H U) (x₀ : H) {u : ℝ → U} (hu : u ∈ D.adm)
    {τ s : ℝ} (hτ : 0 ≤ τ) (hs : 0 ≤ s) :
    D.stateFrom x₀ hu (τ + s) =
      D.stateFrom (D.stateFrom x₀ hu τ) (D.hshift hu hτ) s := by
  let x₁ : ℝ → H := fun r ↦ D.stateFrom x₀ hu (τ + r)
  let x₂ : ℝ → H := D.stateFrom (D.stateFrom x₀ hu τ) (D.hshift hu hτ)
  have hcar_s := D.hcar (D.hshift hu hτ) hs
  have hx₁_eq : ∀ r ∈ Icc 0 s,
      x₁ r = D.stateFrom x₀ hu τ + ∫ θ in (0 : ℝ)..r, D.f (x₁ θ) (u (τ + θ)) := by
    intro r hr
    have hτr : 0 ≤ τ + r := by linarith [hr.1]
    have hfull := D.stateFrom_eq_add_intervalIntegral x₀ hu hτr
    have hpart := D.stateFrom_eq_add_intervalIntegral x₀ hu hτ
    have hint_full := (D.hcar hu hτr).integrableOn_comp (D.continuousOn_stateFrom x₀ hu hτr)
    have hI1 : IntervalIntegrable (fun θ ↦ D.f (D.stateFrom x₀ hu θ) (u θ)) volume 0 τ :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le hτ).mpr
        (hint_full.mono_set (Icc_subset_Icc_right (by linarith [hr.1])))
    have hI2 : IntervalIntegrable (fun θ ↦ D.f (D.stateFrom x₀ hu θ) (u θ)) volume τ (τ + r) :=
      (intervalIntegrable_iff_integrableOn_Icc_of_le (by linarith [hr.1])).mpr
        (hint_full.mono_set (Icc_subset_Icc_left hτ))
    have hadd := intervalIntegral.integral_add_adjacent_intervals hI1 hI2
    have hshift_int : ∫ θ in τ..(τ + r), D.f (D.stateFrom x₀ hu θ) (u θ) =
        ∫ θ in (0 : ℝ)..r, D.f (x₁ θ) (u (τ + θ)) := by
      have := intervalIntegral.integral_comp_add_left
        (fun θ ↦ D.f (D.stateFrom x₀ hu θ) (u θ)) τ (a := 0) (b := r)
      simpa [x₁] using this.symm
    dsimp only [x₁]
    rw [hfull, hpart, ← hadd, hshift_int]
    abel
  have hx₁_cont : ContinuousOn x₁ (Icc 0 s) :=
    (D.continuousOn_stateFrom x₀ hu (by linarith : 0 ≤ τ + s)).comp
      (continuous_const.add continuous_id).continuousOn
      fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hsol_eq : x₁ s = hcar_s.forwardSol (D.stateFrom x₀ hu τ) s :=
    hcar_s.eqOn_forwardSol_of_eq_add_intervalIntegral hx₁_cont hx₁_eq ⟨hs, le_rfl⟩
  rw [D.stateFrom_eq_forwardSol _ _ hs le_rfl]
  exact hsol_eq

/-- Exact cost-splitting identity along any admissible control `u` at time `τ ≥ 0`. -/
lemma discountedCostFrom_split (D : DiscountedControlData H U) (x₀ : H)
    {u : ℝ → U} (hu : u ∈ D.adm) {τ : ℝ} (hτ : 0 ≤ τ) :
    D.discountedCostFrom x₀ hu =
      (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x₀ hu s) (u s)) +
        Real.exp (-D.ρ * τ) *
          D.discountedCostFrom (D.stateFrom x₀ hu τ) (D.hshift hu hτ) := by
  have hint : IntegrableOn
      (fun t ↦ Real.exp (-D.ρ * t) * D.L (D.stateFrom x₀ hu t) (u t)) (Ioi 0) :=
    D.hL_int hu x₀
  have hsplit : Ioi (0 : ℝ) = Ioc 0 τ ∪ Ioi τ := (Ioc_union_Ioi_eq_Ioi hτ).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) τ) (Ioi τ) := Set.Ioc_disjoint_Ioi le_rfl
  dsimp only [discountedCostFrom]
  conv_lhs => rw [hsplit]
  rw [setIntegral_union hdisj measurableSet_Ioi
      (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hτ)),
    ← intervalIntegral.integral_of_le hτ]
  congr 1
  -- Change of variables `t = τ + s` on `Ioi τ`.
  have hcov : ∫ t in Ioi τ, Real.exp (-D.ρ * t) * D.L (D.stateFrom x₀ hu t) (u t) =
      ∫ s in Ioi (0 : ℝ),
        Real.exp (-D.ρ * (τ + s)) * D.L (D.stateFrom x₀ hu (τ + s)) (u (τ + s)) := by
    let F : ℝ → ℝ := fun t ↦ Real.exp (-D.ρ * t) * D.L (D.stateFrom x₀ hu t) (u t)
    have h := integral_add_left_eq_self (μ := volume) (fun t ↦ (Ioi τ).indicator F t) τ
    have hL : ∫ t, (Ioi τ).indicator F t = ∫ t in Ioi τ, F t :=
      integral_indicator measurableSet_Ioi
    have hR : ∫ s, (Ioi τ).indicator F (τ + s) = ∫ s in Ioi (0 : ℝ), F (τ + s) := by
      have hind : (fun s ↦ (Ioi τ).indicator F (τ + s)) =
          (Ioi (0 : ℝ)).indicator (fun s ↦ F (τ + s)) := by
        ext s; by_cases hs : 0 < s
        · simp [Set.indicator, hs, show τ < τ + s by linarith]
        · simp [Set.indicator, hs, show ¬(τ < τ + s) by linarith]
      rw [hind, integral_indicator measurableSet_Ioi]
    rw [← hL, ← hR, h]
  rw [hcov, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  rw [D.stateFrom_add x₀ hu hτ hs.le]
  have hexp : Real.exp (-D.ρ * (τ + s)) = Real.exp (-D.ρ * τ) * Real.exp (-D.ρ * s) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [hexp]; ring

/-- Trajectory consistency for concatenated controls: for `t ∈ [0, τ]` the concatenated
trajectory agrees with `u₁`, and for `t = τ + s` (`s ≥ 0`) it follows `u₂` from `x_{u₁}(τ)`. -/
lemma stateFrom_concat_left (D : DiscountedControlData H U) (x₀ : H)
    {u₁ u₂ : ℝ → U} (hu₁ : u₁ ∈ D.adm) (hu₂ : u₂ ∈ D.adm) {τ t : ℝ}
    (hτ : 0 ≤ τ) (ht0 : 0 ≤ t) (htτ : t ≤ τ) :
    D.stateFrom x₀ (D.hconcat hu₁ hu₂ hτ) t = D.stateFrom x₀ hu₁ t := by
  let uc : ℝ → U := fun s ↦ if s ≤ τ then u₁ s else u₂ (s - τ)
  have huc : uc ∈ D.adm := D.hconcat hu₁ hu₂ hτ
  have hx_eq : ∀ r ∈ Icc 0 τ,
      D.stateFrom x₀ hu₁ r = x₀ + ∫ s in (0 : ℝ)..r, D.f (D.stateFrom x₀ hu₁ s) (uc s) := by
    intro r hr
    rw [D.stateFrom_eq_add_intervalIntegral x₀ hu₁ hr.1]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hr.1] at hs
    simp [uc, hs.2.trans hr.2]
  have hsol := (D.hcar huc hτ).eqOn_forwardSol_of_eq_add_intervalIntegral
    (D.continuousOn_stateFrom x₀ hu₁ hτ) hx_eq ⟨ht0, htτ⟩
  rw [D.stateFrom_eq_forwardSol x₀ huc ht0 htτ]
  exact hsol.symm

/-- Trajectory congruence: if two admissible controls agree on `(0, T]`, their trajectories from
`x₀` coincide on `[0, T]`. -/
lemma stateFrom_congr_Ioc (D : DiscountedControlData H U) (x₀ : H)
    {u₁ u₂ : ℝ → U} (hu₁ : u₁ ∈ D.adm) (hu₂ : u₂ ∈ D.adm) {T : ℝ} (hT : 0 ≤ T)
    (heq : ∀ s ∈ Ioc 0 T, u₁ s = u₂ s) :
    ∀ t ∈ Icc 0 T, D.stateFrom x₀ hu₁ t = D.stateFrom x₀ hu₂ t := by
  have hx_eq : ∀ r ∈ Icc 0 T,
      D.stateFrom x₀ hu₁ r = x₀ + ∫ s in (0 : ℝ)..r, D.f (D.stateFrom x₀ hu₁ s) (u₂ s) := by
    intro r hr
    rw [D.stateFrom_eq_add_intervalIntegral x₀ hu₁ hr.1]
    congr 1; refine intervalIntegral.integral_congr_ae (Eventually.of_forall fun s hs ↦ ?_)
    rw [uIoc_of_le hr.1] at hs
    rw [heq s ⟨hs.1, hs.2.trans hr.2⟩]
  intro t ht
  rw [D.stateFrom_eq_forwardSol x₀ hu₂ ht.1 ht.2]
  exact (D.hcar hu₂ hT).eqOn_forwardSol_of_eq_add_intervalIntegral
    (D.continuousOn_stateFrom x₀ hu₁ hT) hx_eq ht

/-- Tail cost consistency for concatenated controls: splicing `u₁` on `[0, τ]` with `u₂` on
`(τ, ∞)` yields tail discounted cost equal to `J(x_{u₁}(τ), u₂)`. -/
lemma discountedCostFrom_concat_tail (D : DiscountedControlData H U) (x₀ : H)
    {u₁ u₂ : ℝ → U} (hu₁ : u₁ ∈ D.adm) (hu₂ : u₂ ∈ D.adm) {τ : ℝ} (hτ : 0 ≤ τ) :
    D.discountedCostFrom (D.stateFrom x₀ (D.hconcat hu₁ hu₂ hτ) τ)
        (D.hshift (D.hconcat hu₁ hu₂ hτ) hτ) =
      D.discountedCostFrom (D.stateFrom x₀ hu₁ τ) hu₂ := by
  have htail_y : D.stateFrom x₀ (D.hconcat hu₁ hu₂ hτ) τ = D.stateFrom x₀ hu₁ τ :=
    D.stateFrom_concat_left x₀ hu₁ hu₂ hτ hτ le_rfl
  dsimp only [discountedCostFrom]
  refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
  have hnot : ¬(τ + s ≤ τ) := by linarith [hs.out]
  have hst : D.stateFrom (D.stateFrom x₀ (D.hconcat hu₁ hu₂ hτ) τ)
        (D.hshift (D.hconcat hu₁ hu₂ hτ) hτ) s =
      D.stateFrom (D.stateFrom x₀ hu₁ τ) hu₂ s := by
    rw [htail_y]
    exact D.stateFrom_congr_Ioc (D.stateFrom x₀ hu₁ τ)
      (D.hshift (D.hconcat hu₁ hu₂ hτ) hτ) hu₂ hs.le
      (fun θ hθ ↦ by simp [show ¬(τ + θ ≤ τ) by linarith [hθ.1]])
      s ⟨hs.le, le_rfl⟩
  rw [hst]
  simp only [hnot, ↓reduceIte, add_sub_cancel_left]

/-- Reusable DPP lower bound: for every `τ ≥ 0` and `u ∈ D.adm`,
`V(x) ≤ ∫_0^τ e^{-ρ s} L(x_u(s), u(s)) ds + e^{-ρ τ} V(x_u(τ))`. -/
lemma valueFunction_le_bellman_rhs (D : DiscountedControlData H U) {τ : ℝ} (hτ : 0 ≤ τ) (x : H)
    (hbdd_x : BddBelow (D.costSet x)) (hne_all : ∀ y : H, (D.costSet y).Nonempty)
    {u : ℝ → U} (hu : u ∈ D.adm) :
    D.valueFunction x ≤
      (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) +
        Real.exp (-D.ρ * τ) * D.valueFunction (D.stateFrom x hu τ) := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let y : H := D.stateFrom x hu τ
  have hε' : 0 < ε * Real.exp (D.ρ * τ) := mul_pos hε (Real.exp_pos _)
  obtain ⟨_, ⟨u₂, hu₂, rfl⟩, hu₂_lt⟩ :=
    exists_lt_of_csInf_lt (hne_all y) (lt_add_of_pos_right (D.valueFunction y) hε')
  let uc : ℝ → U := fun t ↦ if t ≤ τ then u t else u₂ (t - τ)
  have huc : uc ∈ D.adm := D.hconcat hu hu₂ hτ
  have hcs_le : D.valueFunction x ≤ D.discountedCostFrom x huc :=
    csInf_le hbdd_x ⟨uc, huc, rfl⟩
  have huc_split := D.discountedCostFrom_split x huc hτ
  have hprefix : ∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x huc s) (uc s) =
      ∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s) :=
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [uIcc_of_le hτ] at hs
      rw [D.stateFrom_concat_left x hu hu₂ hτ hs.1 hs.2]
      simp [uc, hs.2]
  have htail_cost := D.discountedCostFrom_concat_tail x hu hu₂ hτ
  rw [hprefix, htail_cost] at huc_split
  have hmul : Real.exp (-D.ρ * τ) * D.discountedCostFrom y hu₂ ≤
      Real.exp (-D.ρ * τ) * (D.valueFunction y + ε * Real.exp (D.ρ * τ)) :=
    mul_le_mul_of_nonneg_left hu₂_lt.le (Real.exp_pos _).le
  have hcancel : Real.exp (-D.ρ * τ) * (ε * Real.exp (D.ρ * τ)) = ε := by
    have he : Real.exp (-D.ρ * τ) * Real.exp (D.ρ * τ) = 1 := by rw [← Real.exp_add]; simp
    calc Real.exp (-D.ρ * τ) * (ε * Real.exp (D.ρ * τ))
        = ε * (Real.exp (-D.ρ * τ) * Real.exp (D.ρ * τ)) := by ring
      _ = ε := by rw [he, mul_one]
  linarith [hcs_le, huc_split, hmul, hcancel]

end DiscountedControlData

/-- **13.18 Continuous-time infinite-horizon discounted Bellman Dynamic Programming Principle**
(`[bardi1997]`).
For every `τ ≥ 0` and initial state `x ∈ H`, when cost sets are nonempty and bounded below,
`V(x) = inf_{u ∈ adm} (∫_0^τ e^{-ρ s} L(x_u(s), u(s)) ds + e^{-ρ τ} V(x_u(τ)))`. -/
@[main_result, folklore]
theorem discounted_bellman_dpp (D : DiscountedControlData H U) {τ : ℝ} (hτ : 0 ≤ τ) (x : H)
    (hbdd_x : BddBelow (D.costSet x)) (hne_x : (D.costSet x).Nonempty)
    (hbdd_all : ∀ y : H, BddBelow (D.costSet y)) (hne_all : ∀ y : H, (D.costSet y).Nonempty) :
    D.valueFunction x =
      sInf { r : ℝ | ∃ (u : ℝ → U) (hu : u ∈ D.adm),
        r = (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) +
          Real.exp (-D.ρ * τ) * D.valueFunction (D.stateFrom x hu τ) } := by
  let S_dpp : Set ℝ := { r : ℝ | ∃ (u : ℝ → U) (hu : u ∈ D.adm),
    r = (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) +
      Real.exp (-D.ρ * τ) * D.valueFunction (D.stateFrom x hu τ) }
  have hS_ne : S_dpp.Nonempty := by
    obtain ⟨_, u₀, hu₀, rfl⟩ := hne_x
    exact ⟨_, u₀, hu₀, rfl⟩
  have hS_lb : ∀ r ∈ S_dpp, D.valueFunction x ≤ r := by
    rintro _ ⟨u, hu, rfl⟩
    exact D.valueFunction_le_bellman_rhs hτ x hbdd_x hne_all hu
  have hS_bdd : BddBelow S_dpp := ⟨D.valueFunction x, hS_lb⟩
  refine le_antisymm (le_csInf hS_ne hS_lb) ?_
  refine le_csInf hne_x ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [D.discountedCostFrom_split x hu hτ]
  have h1 : S_dpp.Nonempty := hS_ne
  have h2 : D.valueFunction (D.stateFrom x hu τ) ≤
      D.discountedCostFrom (D.stateFrom x hu τ) (D.hshift hu hτ) :=
    csInf_le (hbdd_all _) ⟨fun s ↦ u (τ + s), D.hshift hu hτ, rfl⟩
  exact (csInf_le hS_bdd ⟨u, hu, rfl⟩).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))

/-! ### Global Lipschitz regularity and midpoint semiconcavity -/

/-- **13.18 Global Lipschitz regularity of the discounted value function** (`[bardi1997]`).
If `|L(x₁, u) - L(x₂, u)| ≤ L_L ‖x₁ - x₂‖` uniformly in `u` and `D.lipF < D.ρ`, then
`|V(x₁) - V(x₂)| ≤ (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖` on all of `H`. -/
@[main_result, folklore]
theorem lipschitz_discounted_value_function (D : DiscountedControlData H U) {L_L : ℝ}
    (hL_L_nn : 0 ≤ L_L) (hρ_big : D.lipF < D.ρ)
    (hL_lip : ∀ x₁ x₂ : H, ∀ u ∈ D.controlSet, |D.L x₁ u - D.L x₂ u| ≤ L_L * ‖x₁ - x₂‖)
    (hu_in : ∀ u ∈ D.adm, ∀ t ≥ 0, u t ∈ D.controlSet)
    (hbdd : ∀ x : H, BddBelow (D.costSet x)) (hne : ∀ x : H, (D.costSet x).Nonempty)
    (x₁ x₂ : H) :
    |D.valueFunction x₁ - D.valueFunction x₂| ≤ (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖ := by
  have hcost_diff : ∀ {u : ℝ → U} (hu : u ∈ D.adm),
      |D.discountedCostFrom x₁ hu - D.discountedCostFrom x₂ hu| ≤
        (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖ := fun {u} hu ↦ by
    have hgron : ∀ t ≥ 0,
        ‖D.stateFrom x₁ hu t - D.stateFrom x₂ hu t‖ ≤ Real.exp (D.lipF * t) * ‖x₁ - x₂‖ :=
      fun _ ht ↦ D.norm_stateFrom_sub_le x₁ x₂ hu ht
    have hdiff_int : IntegrableOn
        (fun t ↦ Real.exp (-D.ρ * t) *
          (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t))) (Ioi 0) :=
      ((D.hL_int hu x₁).sub (D.hL_int hu x₂)).congr_fun
        (fun t _ ↦ by dsimp only [Pi.sub_apply, DiscountedControlData.stateFrom]; ring)
        measurableSet_Ioi
    have hdom_int : IntegrableOn
        (fun t ↦ L_L * ‖x₁ - x₂‖ * Real.exp (-(D.ρ - D.lipF) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(D.ρ - D.lipF) < 0) 0).const_mul _
    have hI_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-(D.ρ - D.lipF) * t) = (D.ρ - D.lipF)⁻¹ := by
      have hderiv : ∀ t ∈ Ici (0 : ℝ),
          HasDerivAt (fun s : ℝ ↦ -(Real.exp (-(D.ρ - D.lipF) * s) / (D.ρ - D.lipF)))
            (Real.exp (-(D.ρ - D.lipF) * t)) t := fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ -(D.ρ - D.lipF) * s) (-(D.ρ - D.lipF)) t := by
          simpa using (hasDerivAt_id' t).const_mul (-(D.ρ - D.lipF))
        convert (h1.exp.div_const (D.ρ - D.lipF)).neg using 1
        field_simp [(by linarith : D.ρ - D.lipF ≠ 0)]
      have htend : Tendsto (fun s : ℝ ↦ -(Real.exp (-(D.ρ - D.lipF) * s) / (D.ρ - D.lipF)))
          atTop (𝓝 0) := by
        have he : Tendsto (fun s : ℝ ↦ -(D.ρ - D.lipF) * s) atTop atBot :=
          Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
        simpa using ((Real.tendsto_exp_atBot.comp he).div_const (D.ρ - D.lipF)).neg
      have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
        (integrableOn_exp_mul_Ioi (by linarith : -(D.ρ - D.lipF) < 0) 0) htend
      simpa [div_eq_mul_inv] using hI
    have heq_sub : D.discountedCostFrom x₁ hu - D.discountedCostFrom x₂ hu =
        ∫ t in Ioi (0 : ℝ), Real.exp (-D.ρ * t) *
          (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t)) := by
      dsimp only [DiscountedControlData.discountedCostFrom, DiscountedControlData.stateFrom]
      rw [← integral_sub (D.hL_int hu x₁) (D.hL_int hu x₂)]
      refine setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by ring
    rw [heq_sub]
    calc |∫ t in Ioi (0 : ℝ), Real.exp (-D.ρ * t) *
            (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t))|
        ≤ ∫ t in Ioi (0 : ℝ), |Real.exp (-D.ρ * t) *
            (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t))| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
            (fun t ↦ Real.exp (-D.ρ * t) *
              (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t)))
      _ ≤ ∫ t in Ioi (0 : ℝ), L_L * ‖x₁ - x₂‖ * Real.exp (-(D.ρ - D.lipF) * t) := by
          refine integral_mono_ae hdiff_int.norm hdom_int ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          change |Real.exp (-D.ρ * t) *
              (D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t))| ≤ _
          rw [abs_mul, abs_of_pos (Real.exp_pos _)]
          calc Real.exp (-D.ρ * t) *
                  |D.L (D.stateFrom x₁ hu t) (u t) - D.L (D.stateFrom x₂ hu t) (u t)|
              ≤ Real.exp (-D.ρ * t) * (L_L * ‖D.stateFrom x₁ hu t - D.stateFrom x₂ hu t‖) :=
                mul_le_mul_of_nonneg_left (hL_lip _ _ _ (hu_in u hu t ht.le)) (Real.exp_pos _).le
            _ ≤ Real.exp (-D.ρ * t) * (L_L * (Real.exp (D.lipF * t) * ‖x₁ - x₂‖)) :=
                mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hgron t ht.le) hL_L_nn) (Real.exp_pos _).le
            _ = L_L * ‖x₁ - x₂‖ * (Real.exp (-D.ρ * t) * Real.exp (D.lipF * t)) := by ring
            _ = L_L * ‖x₁ - x₂‖ * Real.exp (-(D.ρ - D.lipF) * t) := by
                rw [← Real.exp_add]; congr 2; ring
      _ = L_L * ‖x₁ - x₂‖ * ∫ t in Ioi (0 : ℝ), Real.exp (-(D.ρ - D.lipF) * t) :=
          integral_const_mul _ _
      _ = (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖ := by rw [hI_exp]; ring
  have h12 : D.valueFunction x₁ ≤ D.valueFunction x₂ + (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hne x₂) (lt_add_of_pos_right (D.valueFunction x₂) hε)
    have hcs := csInf_le (hbdd x₁) ⟨u, hu, rfl⟩
    have hd := (le_abs_self _).trans (hcost_diff hu)
    change D.valueFunction x₁ ≤ _ at hcs
    linarith
  have h21 : D.valueFunction x₂ ≤ D.valueFunction x₁ + (L_L / (D.ρ - D.lipF)) * ‖x₁ - x₂‖ := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
      exists_lt_of_csInf_lt (hne x₁) (lt_add_of_pos_right (D.valueFunction x₁) hε)
    have hcs := csInf_le (hbdd x₂) ⟨u, hu, rfl⟩
    have hd := (neg_le_abs _).trans (hcost_diff hu)
    change D.valueFunction x₂ ≤ _ at hcs
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **13.18 Global midpoint semiconcavity of the discounted value function** (`[bardi1997]`).
For affine controlled dynamics `f(x, u) = A x + g(u)` and `c_L`-semiconcave running cost
`L((x₁ + x₂)/2, u) ≥ (L(x₁, u) + L(x₂, u))/2 - c_L ‖x₁ - x₂‖²` with `2 * ‖A‖ < D.ρ`,
the value function satisfies
`V((x₁ + x₂)/2) ≥ (V(x₁) + V(x₂))/2 - (c_L / (D.ρ - 2 * ‖A‖)) * ‖x₁ - x₂‖²`. -/
@[main_result, folklore]
theorem semiconcave_discounted_value_function (D : DiscountedControlData H U)
    (A : H →L[ℝ] H) (g : U → H) (hf_aff : ∀ x u, D.f x u = A x + g u)
    (hlipF_eq : ‖A‖ ≤ D.lipF) (hρ_big : 2 * D.lipF < D.ρ)
    {c_L : ℝ} (hc_L_nn : 0 ≤ c_L)
    (hL_sc : ∀ x₁ x₂ : H, ∀ u ∈ D.controlSet,
      (D.L x₁ u + D.L x₂ u) / 2 - c_L * ‖x₁ - x₂‖ ^ 2 ≤
        D.L ((1 / 2 : ℝ) • (x₁ + x₂)) u)
    (hu_in : ∀ u ∈ D.adm, ∀ t ≥ 0, u t ∈ D.controlSet)
    (hbdd : ∀ x : H, BddBelow (D.costSet x)) (hne : ∀ x : H, (D.costSet x).Nonempty)
    (x₁ x₂ : H) :
    (D.valueFunction x₁ + D.valueFunction x₂) / 2 -
        (c_L / (D.ρ - 2 * D.lipF)) * ‖x₁ - x₂‖ ^ 2 ≤
      D.valueFunction ((1 / 2 : ℝ) • (x₁ + x₂)) := by
  let xm : H := (1 / 2 : ℝ) • (x₁ + x₂)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ :=
    exists_lt_of_csInf_lt (hne xm) (lt_add_of_pos_right (D.valueFunction xm) hε)
  -- Midpoint trajectory equals `(1/2) • (x₁(t) + x₂(t))` by uniqueness for affine dynamics.
  have hmid_traj : ∀ t ≥ 0,
      D.stateFrom xm hu t = (1 / 2 : ℝ) • (D.stateFrom x₁ hu t + D.stateFrom x₂ hu t) := by
    intro t ht
    let ym : ℝ → H := fun s ↦ (1 / 2 : ℝ) • (D.stateFrom x₁ hu s + D.stateFrom x₂ hu s)
    have hcont : ContinuousOn ym (Icc 0 t) :=
      ((D.continuousOn_stateFrom x₁ hu ht).add (D.continuousOn_stateFrom x₂ hu ht)).const_smul _
    have hint1 := (D.hcar hu ht).integrableOn_comp (D.continuousOn_stateFrom x₁ hu ht)
    have hint2 := (D.hcar hu ht).integrableOn_comp (D.continuousOn_stateFrom x₂ hu ht)
    have hy_eq : ∀ r ∈ Icc 0 t,
        ym r = xm + ∫ s in (0 : ℝ)..r, D.f (ym s) (u s) := fun r hr ↦ by
      have hi1 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hint1.mono_set (Icc_subset_Icc_right hr.2))
      have hi2 := (intervalIntegrable_iff_integrableOn_Icc_of_le hr.1).mpr
        (hint2.mono_set (Icc_subset_Icc_right hr.2))
      have hfn : (fun s ↦ D.f (ym s) (u s)) =
          fun s ↦ (1 / 2 : ℝ) • (D.f (D.stateFrom x₁ hu s) (u s) +
            D.f (D.stateFrom x₂ hu s) (u s)) := funext fun s ↦ by
        simp only [hf_aff, ym, map_smul, map_add, smul_add]
        module
      rw [hfn, intervalIntegral.integral_smul, intervalIntegral.integral_add hi1 hi2]
      dsimp only [ym, xm]
      rw [D.stateFrom_eq_add_intervalIntegral x₁ hu hr.1,
        D.stateFrom_eq_add_intervalIntegral x₂ hu hr.1]
      module
    have hsol := (D.hcar hu ht).eqOn_forwardSol_of_eq_add_intervalIntegral hcont hy_eq ⟨ht, le_rfl⟩
    rw [D.stateFrom_eq_forwardSol xm hu ht le_rfl]
    exact hsol.symm
  have _ := hlipF_eq
  have hgron : ∀ t ≥ 0,
      ‖D.stateFrom x₁ hu t - D.stateFrom x₂ hu t‖ ^ 2 ≤
        Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2 := fun t ht ↦ by
    have hg := D.norm_stateFrom_sub_le x₁ x₂ hu ht
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hg 2
    have heq : (Real.exp (D.lipF * t) * ‖x₁ - x₂‖) ^ 2 =
        Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul]; push_cast; ring_nf
    linarith
  have hI_exp : ∫ t in Ioi (0 : ℝ), Real.exp (-(D.ρ - 2 * D.lipF) * t) =
      (D.ρ - 2 * D.lipF)⁻¹ := by
    have hderiv : ∀ t ∈ Ici (0 : ℝ),
        HasDerivAt (fun s : ℝ ↦ -(Real.exp (-(D.ρ - 2 * D.lipF) * s) / (D.ρ - 2 * D.lipF)))
          (Real.exp (-(D.ρ - 2 * D.lipF) * t)) t := fun t _ ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ -(D.ρ - 2 * D.lipF) * s) (-(D.ρ - 2 * D.lipF)) t := by
        simpa using (hasDerivAt_id' t).const_mul (-(D.ρ - 2 * D.lipF))
      convert (h1.exp.div_const (D.ρ - 2 * D.lipF)).neg using 1
      field_simp [(by linarith : D.ρ - 2 * D.lipF ≠ 0)]
    have htend : Tendsto
        (fun s : ℝ ↦ -(Real.exp (-(D.ρ - 2 * D.lipF) * s) / (D.ρ - 2 * D.lipF)))
        atTop (𝓝 0) := by
      have he : Tendsto (fun s : ℝ ↦ -(D.ρ - 2 * D.lipF) * s) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa using ((Real.tendsto_exp_atBot.comp he).div_const (D.ρ - 2 * D.lipF)).neg
    have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv
      (integrableOn_exp_mul_Ioi (by linarith : -(D.ρ - 2 * D.lipF) < 0) 0) htend
    simpa [div_eq_mul_inv] using hI
  have hcost_sc : (D.discountedCostFrom x₁ hu + D.discountedCostFrom x₂ hu) / 2 -
      (c_L / (D.ρ - 2 * D.lipF)) * ‖x₁ - x₂‖ ^ 2 ≤ D.discountedCostFrom xm hu := by
    have hi_lhs : IntegrableOn
        (fun t ↦ (Real.exp (-D.ρ * t) * D.L (D.stateFrom x₁ hu t) (u t) +
          Real.exp (-D.ρ * t) * D.L (D.stateFrom x₂ hu t) (u t)) / 2 -
          c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t)) (Ioi 0) :=
      (((D.hL_int hu x₁).add (D.hL_int hu x₂)).div_const 2).sub
        ((integrableOn_exp_mul_Ioi (by linarith : -(D.ρ - 2 * D.lipF) < 0) 0).const_mul _)
    have hmono : ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-D.ρ * t) * D.L (D.stateFrom x₁ hu t) (u t) +
          Real.exp (-D.ρ * t) * D.L (D.stateFrom x₂ hu t) (u t)) / 2 -
          c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t)) ≤
        D.discountedCostFrom xm hu := by
      refine integral_mono_ae hi_lhs (D.hL_int hu xm) ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      rw [hmid_traj t ht.le]
      have hsc := hL_sc (D.stateFrom x₁ hu t) (D.stateFrom x₂ hu t) (u t) (hu_in u hu t ht.le)
      have hm := mul_le_mul_of_nonneg_left hsc (Real.exp_pos (-D.ρ * t)).le
      have hgr := mul_le_mul_of_nonneg_left (hgron t ht.le)
        (mul_nonneg (Real.exp_pos (-D.ρ * t)).le hc_L_nn)
      have hexp_eq : Real.exp (-D.ρ * t) * (Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2) =
          ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t) := by
        rw [← mul_assoc, mul_comm (Real.exp (-D.ρ * t)) (Real.exp (2 * D.lipF * t)),
          ← Real.exp_add]
        have : 2 * D.lipF * t + -D.ρ * t = -(D.ρ - 2 * D.lipF) * t := by ring
        rw [this, mul_comm]
      have hc_eq : Real.exp (-D.ρ * t) * c_L * (Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2) =
          c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t) := by
        calc Real.exp (-D.ρ * t) * c_L * (Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2)
            = c_L * (Real.exp (-D.ρ * t) * (Real.exp (2 * D.lipF * t) * ‖x₁ - x₂‖ ^ 2)) := by ring
          _ = c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t) := by rw [hexp_eq]; ring
      linarith
    have hL_eval : ∫ t in Ioi (0 : ℝ),
        ((Real.exp (-D.ρ * t) * D.L (D.stateFrom x₁ hu t) (u t) +
          Real.exp (-D.ρ * t) * D.L (D.stateFrom x₂ hu t) (u t)) / 2 -
          c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t)) =
        (D.discountedCostFrom x₁ hu + D.discountedCostFrom x₂ hu) / 2 -
          (c_L / (D.ρ - 2 * D.lipF)) * ‖x₁ - x₂‖ ^ 2 := by
      have hi1 : IntegrableOn (fun t ↦ Real.exp (-D.ρ * t) * D.L (D.stateFrom x₁ hu t) (u t))
          (Ioi 0) := D.hL_int hu x₁
      have hi2 : IntegrableOn (fun t ↦ Real.exp (-D.ρ * t) * D.L (D.stateFrom x₂ hu t) (u t))
          (Ioi 0) := D.hL_int hu x₂
      have hi_add : IntegrableOn (fun t ↦
          (Real.exp (-D.ρ * t) * D.L (D.stateFrom x₁ hu t) (u t) +
            Real.exp (-D.ρ * t) * D.L (D.stateFrom x₂ hu t) (u t)) / 2) (Ioi 0) :=
        (hi1.add hi2).div_const 2
      have hi_exp : IntegrableOn
          (fun t ↦ c_L * ‖x₁ - x₂‖ ^ 2 * Real.exp (-(D.ρ - 2 * D.lipF) * t)) (Ioi 0) :=
        (integrableOn_exp_mul_Ioi (by linarith : -(D.ρ - 2 * D.lipF) < 0) 0).const_mul _
      rw [integral_sub hi_add hi_exp, integral_div, integral_add hi1 hi2,
        integral_const_mul, hI_exp]
      dsimp only [DiscountedControlData.discountedCostFrom]
      ring
    linarith
  have h1 : D.valueFunction x₁ ≤ D.discountedCostFrom x₁ hu := csInf_le (hbdd x₁) ⟨u, hu, rfl⟩
  have h2 : D.valueFunction x₂ ≤ D.discountedCostFrom x₂ hu := csInf_le (hbdd x₂) ⟨u, hu, rfl⟩
  linarith

/-! ### Classical verification and Crandall–Lions viscosity HJB equation -/

/-- Discounted infinite-horizon HJB Hamiltonian
`H(x, p) = sup_{v ∈ controlSet} (-⟪p, f(x, v)⟫ - L(x, v))`. -/
def discountedHJBHam (f : H → U → H) (L : H → U → ℝ) (controlSet : Set U) (x p : H) : ℝ :=
  sSup ((fun v ↦ -⟪p, f x v⟫_ℝ - L x v) '' controlSet)

/-- **13.18 Classical verification theorem** for the discounted infinite-horizon HJB equation
`ρ W(x) + H(x, ∇W(x)) = 0` (`[bardi1997]`).
Any `C¹` function `W : H → ℝ` satisfying `ρ W(x) + H(x, ∇W(x)) ≤ 0` everywhere with
transversality `liminf_{T → ∞} e^{-ρ T} W(x_u(T)) ≥ 0` satisfies `W(x) ≤ V(x)`. -/
@[main_result, folklore]
theorem discounted_hjb_verification_classical (D : DiscountedControlData H U)
    (W : H → ℝ) (gradW : H → H)
    (hW_c1 : ContDiff ℝ 1 W)
    (hW_fderiv : ∀ x : H, HasFDerivAt W (innerSL ℝ (gradW x)) x)
    (hH_bdd : ∀ x : H, BddAbove ((fun v ↦ -⟪gradW x, D.f x v⟫_ℝ - D.L x v) '' D.controlSet))
    (hsub : ∀ x : H, D.ρ * W x + discountedHJBHam D.f D.L D.controlSet x (gradW x) ≤ 0)
    (hu_in : ∀ u ∈ D.adm, ∀ t ≥ 0, u t ∈ D.controlSet)
    (htrans : ∀ (x : H) {u : ℝ → U} (hu : u ∈ D.adm),
      Tendsto (fun T : ℝ ↦ Real.exp (-D.ρ * T) * W (D.stateFrom x hu T)) atTop (𝓝 0))
    (x : H) (hne : (D.costSet x).Nonempty) :
    W x ≤ D.valueFunction x := by
  refine le_csInf hne ?_
  rintro _ ⟨u, hu, rfl⟩
  have hT_bound : ∀ T ≥ 0,
      W x ≤ (∫ t in (0 : ℝ)..T, Real.exp (-D.ρ * t) * D.L (D.stateFrom x hu t) (u t)) +
        Real.exp (-D.ρ * T) * W (D.stateFrom x hu T) := by
    intro T hT
    rcases eq_or_lt_of_le hT with rfl | _hT_pos
    · simp [D.stateFrom_zero x hu]
    let x_sol : ℝ → H := (D.hcar hu hT).forwardSol x
    have hx_eq : ∀ t ∈ Icc 0 T, D.stateFrom x hu t = x_sol t :=
      fun _ ht ↦ D.stateFrom_eq_forwardSol x hu ht.1 ht.2
    let φ : ℝ → ℝ := fun t ↦ Real.exp (-D.ρ * t) * W (x_sol t)
    have hψ_c1 : ContDiff ℝ 1 (fun q : ℝ × H ↦ Real.exp (-D.ρ * q.1) * W q.2) :=
      (Real.contDiff_exp.comp (contDiff_const.mul contDiff_fst)).mul (hW_c1.comp contDiff_snd)
    have hid_ac : _root_.AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 T := by
      have hg := (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume) (a := 0) (b := T)
        ).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp)
      refine _root_.AbsolutelyContinuousOnInterval.of_dist_le (hg := hg) fun s r _ _ ↦ ?_
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one, Real.dist_eq]
      exact le_of_eq (congrArg abs (by ring))
    have hx_ac := (D.hcar hu hT).absolutelyContinuousOnInterval_forwardSol x
    have hpair_ac := _root_.AbsolutelyContinuousOnInterval.prodMk hid_ac hx_ac
    have hφ_ac := _root_.AbsolutelyContinuousOnInterval.comp_of_contDiffAt hpair_ac
      (φ := fun q : ℝ × H ↦ Real.exp (-D.ρ * q.1) * W q.2) fun _ _ ↦ hψ_c1.contDiffAt
    have hder : ∀ᵐ s ∂volume.restrict (Icc 0 T),
        HasDerivAt φ (Real.exp (-D.ρ * s) * (-D.ρ * W (x_sol s) +
          ⟪gradW (x_sol s), D.f (x_sol s) (u s)⟫_ℝ)) s := by
      filter_upwards [(D.hcar hu hT).forwardSol_ae_hasDerivAt x] with s hs_d
      have hW_d : HasDerivAt (fun r ↦ W (x_sol r)) ⟪gradW (x_sol s), D.f (x_sol s) (u s)⟫_ℝ s := by
        have hc := (hW_fderiv (x_sol s)).comp_hasDerivAt s hs_d
        exact hc.congr_deriv (by simp [innerSL_apply_apply, x_sol])
      have hexp_d : HasDerivAt (fun r : ℝ ↦ Real.exp (-D.ρ * r))
          (Real.exp (-D.ρ * s) * (-D.ρ)) s :=
        ((hasDerivAt_id' s).const_mul (-D.ρ) |>.congr_deriv (mul_one (-D.ρ))).exp
      convert hexp_d.mul hW_d using 1; ring
    have hint_deriv : IntervalIntegrable (deriv φ) volume 0 T := hφ_ac.intervalIntegrable_deriv
    have hftc : ∫ s in (0 : ℝ)..T, deriv φ s = φ T - φ 0 := hφ_ac.integral_deriv_eq_sub
    have hL_part : IntervalIntegrable
        (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
        ((D.hL_int hu x).mono_set Ioc_subset_Ioi_self)
    have hsum_nn : 0 ≤ ∫ s in (0 : ℝ)..T,
        (deriv φ s + Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) := by
      calc (0 : ℝ) = ∫ _ in (0 : ℝ)..T, (0 : ℝ) := by simp
        _ ≤ ∫ s in (0 : ℝ)..T,
              (deriv φ s + Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) := by
            refine intervalIntegral.integral_mono_ae_restrict hT intervalIntegrable_const
              (hint_deriv.add hL_part) ?_
            filter_upwards [hder, ae_restrict_mem measurableSet_Icc] with s hs_d hs_m
            rw [hs_d.deriv, hx_eq s hs_m]
            have hv := le_csSup (hH_bdd (x_sol s)) ⟨u s, hu_in u hu s hs_m.1, rfl⟩
            have hsub_s := hsub (x_sol s)
            dsimp only [discountedHJBHam] at hsub_s
            dsimp only at hv
            have hpt : 0 ≤ -D.ρ * W (x_sol s) + ⟪gradW (x_sol s), D.f (x_sol s) (u s)⟫_ℝ +
                D.L (x_sol s) (u s) := by linarith
            have hm := mul_le_mul_of_nonneg_left hpt (Real.exp_pos (-D.ρ * s)).le
            linarith
    rw [intervalIntegral.integral_add hint_deriv hL_part, hftc] at hsum_nn
    have h0 : φ 0 = W x := by simp [φ, x_sol]
    have hT_eq : φ T = Real.exp (-D.ρ * T) * W (D.stateFrom x hu T) := by
      simp [φ, hx_eq T ⟨hT, le_rfl⟩]
    rw [h0, hT_eq] at hsum_nn
    linarith
  have hlim_L : Tendsto
      (fun T : ℝ ↦ ∫ t in (0 : ℝ)..T, Real.exp (-D.ρ * t) * D.L (D.stateFrom x hu t) (u t))
      atTop (𝓝 (D.discountedCostFrom x hu)) :=
    intervalIntegral_tendsto_integral_Ioi 0 (D.hL_int hu x) tendsto_id
  have hlim_R : Tendsto
      (fun T : ℝ ↦ (∫ t in (0 : ℝ)..T, Real.exp (-D.ρ * t) * D.L (D.stateFrom x hu t) (u t)) +
        Real.exp (-D.ρ * T) * W (D.stateFrom x hu T))
      atTop (𝓝 (D.discountedCostFrom x hu)) := by
    simpa only [add_zero] using hlim_L.add (htrans x hu)
  exact ge_of_tendsto hlim_R ((eventually_ge_atTop (0 : ℝ)).mono hT_bound)

/-- **13.18 Crandall–Lions viscosity subsolution** condition for `ρ V(x) + H(x, ∇V(x)) = 0`:
for every `C¹` test function `φ` with `V - φ` attaining a local maximum at `x`,
`ρ V(x) + H(x, ∇φ(x)) ≤ 0`. -/
def IsDiscountedViscositySubsolution (f : H → U → H) (L : H → U → ℝ) (controlSet : Set U)
    (ρ : ℝ) (V : H → ℝ) : Prop :=
  ∀ (x : H) (φ : H → ℝ) (p : H),
    HasFDerivAt φ (innerSL ℝ p) x → IsLocalMax (fun y ↦ V y - φ y) x →
    ρ * V x + discountedHJBHam f L controlSet x p ≤ 0

/-- **13.18 Crandall–Lions viscosity supersolution** condition for `ρ V(x) + H(x, ∇V(x)) = 0`:
for every `C¹` test function `φ` with `V - φ` attaining a local minimum at `x`,
`ρ V(x) + H(x, ∇φ(x)) ≥ 0`. -/
def IsDiscountedViscositySupersolution (f : H → U → H) (L : H → U → ℝ) (controlSet : Set U)
    (ρ : ℝ) (V : H → ℝ) : Prop :=
  ∀ (x : H) (φ : H → ℝ) (p : H),
    HasFDerivAt φ (innerSL ℝ p) x → IsLocalMin (fun y ↦ V y - φ y) x →
    0 ≤ ρ * V x + discountedHJBHam f L controlSet x p

/-- **13.18 Viscosity subsolution property of the discounted value function** (`[bardi1997]`).
Derived directly from `discounted_bellman_dpp` using constant controls `v ∈ controlSet` on `[0, τ]`
and letting `τ → 0⁺`. -/
@[main_result, folklore]
theorem discounted_value_is_viscosity_subsolution (D : DiscountedControlData H U)
    (hconst_adm : ∀ v ∈ D.controlSet, (fun _ : ℝ ↦ v) ∈ D.adm)
    (hU_ne : D.controlSet.Nonempty)
    (hf_cont : ∀ v ∈ D.controlSet, Continuous (fun y ↦ D.f y v))
    (hL_cont : ∀ v ∈ D.controlSet, Continuous (fun y ↦ D.L y v))
    (hbdd : ∀ y : H, BddBelow (D.costSet y)) (hne : ∀ y : H, (D.costSet y).Nonempty) :
    IsDiscountedViscositySubsolution D.f D.L D.controlSet D.ρ D.valueFunction := by
  intro x φ p hφ_d hmax
  have hbound_v : ∀ v ∈ D.controlSet,
      D.ρ * D.valueFunction x + (-⟪p, D.f x v⟫_ℝ - D.L x v) ≤ 0 := by
    intro v hv
    let u : ℝ → U := fun _ ↦ v
    have hu : u ∈ D.adm := hconst_adm v hv
    have hx_cont : ContinuousOn (D.stateFrom x hu) (Icc 0 1) :=
      D.continuousOn_stateFrom x hu zero_le_one
    -- From `IsLocalMax (V - φ) x`, for small `τ > 0`, `V(x_u(τ)) - V(x) ≤ φ(x_u(τ)) - φ(x)`.
    obtain ⟨δ, hδ_pos, hδ_max⟩ := Metric.eventually_nhds_iff.mp hmax
    have hx_t0 : Tendsto (D.stateFrom x hu) (𝓝[>] 0) (𝓝 x) := by
      have hcw : ContinuousWithinAt (D.stateFrom x hu) (Icc 0 1) 0 :=
        hx_cont 0 ⟨le_rfl, zero_le_one⟩
      have hcw' : Tendsto (D.stateFrom x hu) (𝓝[Icc 0 1] 0) (𝓝 x) := by
        simpa only [ContinuousWithinAt, D.stateFrom_zero x hu] using hcw
      have hle : 𝓝[>] (0 : ℝ) ≤ 𝓝[Icc 0 1] 0 := nhdsWithin_le_iff.mpr (by
        filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
        exact ⟨ht.1.le, ht.2.le⟩)
      exact hcw'.mono_left hle
    have hτ_ev : ∀ᶠ τ : ℝ in 𝓝[>] 0,
        0 ≤ (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v) +
          Real.exp (-D.ρ * τ) * (φ (D.stateFrom x hu τ) - φ x) +
          (Real.exp (-D.ρ * τ) - 1) * D.valueFunction x := by
      filter_upwards [Ioo_mem_nhdsGT zero_lt_one,
        hx_t0.eventually (Metric.ball_mem_nhds x hδ_pos)] with τ hτ hball
      have hloc : D.valueFunction (D.stateFrom x hu τ) - φ (D.stateFrom x hu τ) ≤
          D.valueFunction x - φ x := hδ_max hball
      have hle_dpp := D.valueFunction_le_bellman_rhs hτ.1.le x (hbdd x) hne hu
      have hmul := mul_le_mul_of_nonneg_left hloc (Real.exp_pos (-D.ρ * τ)).le
      linarith
    -- Divide by `τ > 0` and pass to the limit `τ → 0⁺`.
    have hlim_L : Tendsto
        (fun τ : ℝ ↦ τ⁻¹ * ∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v)
        (𝓝[>] 0) (𝓝 (D.L x v)) := by
      have hcont_g : ContinuousOn (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v)
          (Icc 0 1) :=
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
          ((hL_cont v hv).comp_continuousOn hx_cont)
      have hcw0 : ContinuousWithinAt
          (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v) (Icc 0 1) 0 :=
        hcont_g 0 ⟨le_rfl, zero_le_one⟩
      have hcw0' : Tendsto
          (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v)
          (𝓝[Icc 0 1] 0) (𝓝 (D.L x v)) := by
        simpa only [ContinuousWithinAt, mul_zero, Real.exp_zero, one_mul,
          D.stateFrom_zero x hu] using hcw0
      rw [Metric.tendsto_nhds]
      intro ε hε
      obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcw0' (ε / 2) (half_pos hε)
      filter_upwards [Ioo_mem_nhdsGT (lt_min hη_pos zero_lt_one)] with τ hτ
      have hτ_pos : 0 < τ := hτ.1
      have hτ_le1 : τ ≤ 1 := hτ.2.le.trans (min_le_right _ _)
      have hint_g : IntervalIntegrable
          (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v) volume 0 τ :=
        (hcont_g.mono (Icc_subset_Icc_right hτ_le1)).intervalIntegrable_of_Icc hτ_pos.le
      have hsub_eq : τ⁻¹ * (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v) -
          D.L x v = τ⁻¹ * ∫ s in (0 : ℝ)..τ,
            (Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v - D.L x v) := by
        rw [intervalIntegral.integral_sub hint_g intervalIntegrable_const,
          intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_sub,
          inv_mul_cancel_left₀ hτ_pos.ne']
      rw [Real.dist_eq, hsub_eq, abs_mul, abs_of_pos (inv_pos.mpr hτ_pos)]
      have hbd_int : |∫ s in (0 : ℝ)..τ,
          (Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v - D.L x v)| ≤ (ε / 2) * τ := by
        calc |∫ s in (0 : ℝ)..τ, (Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v - D.L x v)|
            ≤ ∫ s in (0 : ℝ)..τ, |Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v - D.L x v| := by
              simpa only [Real.norm_eq_abs] using
                intervalIntegral.norm_integral_le_integral_norm
                  (f := fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v - D.L x v)
                  hτ_pos.le
          _ ≤ ∫ _ in (0 : ℝ)..τ, (ε / 2) := by
              refine intervalIntegral.integral_mono_on hτ_pos.le
                (hint_g.sub intervalIntegrable_const).norm intervalIntegrable_const fun s hs ↦ ?_
              have hs_d : dist s 0 < η := by
                rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                exact hs.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
              exact (Real.dist_eq _ _ ▸ (hη ⟨hs.1, hs.2.trans hτ_le1⟩ hs_d)).le
          _ = (ε / 2) * τ := by
              rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
      have := mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr hτ_pos.le)
      have hsimp : τ⁻¹ * ((ε / 2) * τ) = ε / 2 := by field_simp [hτ_pos.ne']
      linarith
    have hx_d0 : HasDerivWithinAt (D.stateFrom x hu) (D.f x v) (Ici 0) 0 := by
      have hcw_f : ContinuousWithinAt (fun s ↦ D.f (D.stateFrom x hu s) v) (Icc 0 1) 0 :=
        ((hf_cont v hv).comp_continuousOn hx_cont) 0 ⟨le_rfl, zero_le_one⟩
      have hcw_f' : Tendsto (fun s ↦ D.f (D.stateFrom x hu s) v) (𝓝[Icc 0 1] 0) (𝓝 (D.f x v)) := by
        simpa only [ContinuousWithinAt, D.stateFrom_zero x hu] using hcw_f
      rw [hasDerivWithinAt_iff_tendsto_slope]
      have hlim_f : Tendsto (fun τ : ℝ ↦ τ⁻¹ • (D.stateFrom x hu τ - x)) (𝓝[>] 0)
          (𝓝 (D.f x v)) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        obtain ⟨η, hη_pos, hη⟩ := Metric.tendsto_nhdsWithin_nhds.mp hcw_f' (ε / 2) (half_pos hε)
        filter_upwards [Ioo_mem_nhdsGT (lt_min hη_pos zero_lt_one)] with τ hτ
        have hτ_pos : 0 < τ := hτ.1
        have hτ_le1 : τ ≤ 1 := hτ.2.le.trans (min_le_right _ _)
        have hcont_f : ContinuousOn (fun s ↦ D.f (D.stateFrom x hu s) v) (Icc 0 τ) :=
          ((hf_cont v hv).comp_continuousOn (hx_cont.mono (Icc_subset_Icc_right hτ_le1)))
        have hint_f : IntervalIntegrable (fun s ↦ D.f (D.stateFrom x hu s) v) volume 0 τ :=
          hcont_f.intervalIntegrable_of_Icc hτ_pos.le
        have hsub_eq : τ⁻¹ • (D.stateFrom x hu τ - x) - D.f x v =
            τ⁻¹ • ∫ s in (0 : ℝ)..τ, (D.f (D.stateFrom x hu s) v - D.f x v) := by
          rw [D.stateFrom_eq_add_intervalIntegral x hu hτ_pos.le, add_sub_cancel_left,
            intervalIntegral.integral_sub hint_f intervalIntegrable_const,
            intervalIntegral.integral_const, sub_zero, smul_sub,
            inv_smul_smul₀ hτ_pos.ne']
        rw [dist_eq_norm, hsub_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ_pos.le)]
        have hbd_int : ‖∫ s in (0 : ℝ)..τ, (D.f (D.stateFrom x hu s) v - D.f x v)‖ ≤
            (ε / 2) * τ := by
          calc ‖∫ s in (0 : ℝ)..τ, (D.f (D.stateFrom x hu s) v - D.f x v)‖
              ≤ ∫ s in (0 : ℝ)..τ, ‖D.f (D.stateFrom x hu s) v - D.f x v‖ :=
                intervalIntegral.norm_integral_le_integral_norm hτ_pos.le
            _ ≤ ∫ _ in (0 : ℝ)..τ, (ε / 2) := by
                refine intervalIntegral.integral_mono_on hτ_pos.le
                  (hint_f.sub intervalIntegrable_const).norm intervalIntegrable_const fun s hs ↦ ?_
                have hs_d : dist s 0 < η := by
                  rw [Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
                  exact hs.2.trans_lt (hτ.2.trans_le (min_le_left _ _))
                have h := hη ⟨hs.1, hs.2.trans hτ_le1⟩ hs_d
                rw [dist_eq_norm] at h
                exact h.le
            _ = (ε / 2) * τ := by
                rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
        have := mul_le_mul_of_nonneg_left hbd_int (inv_nonneg.mpr hτ_pos.le)
        have hsimp : τ⁻¹ * ((ε / 2) * τ) = ε / 2 := by field_simp [hτ_pos.ne']
        linarith
      have heq_nhds : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] 0 := by
        congr 1; ext t; simp [lt_iff_le_and_ne, eq_comm]
      rw [heq_nhds]
      exact hlim_f.congr fun τ ↦ by simp [slope_def_module, sub_zero, D.stateFrom_zero x hu]
    have hφ_d0 : HasDerivWithinAt (fun τ ↦ φ (D.stateFrom x hu τ)) ⟪p, D.f x v⟫_ℝ (Ici 0) 0 := by
      have hf0 : HasFDerivAt φ (innerSL ℝ p) (D.stateFrom x hu 0) := by
        rwa [D.stateFrom_zero x hu]
      exact (hf0.comp_hasDerivWithinAt 0 hx_d0).congr_deriv (by simp [innerSL_apply_apply])
    have hlim_φ : Tendsto
        (fun τ : ℝ ↦ Real.exp (-D.ρ * τ) * (τ⁻¹ * (φ (D.stateFrom x hu τ) - φ x)))
        (𝓝[>] 0) (𝓝 ⟪p, D.f x v⟫_ℝ) := by
      have he_lim : Tendsto (fun τ : ℝ ↦ Real.exp (-D.ρ * τ)) (𝓝[>] 0) (𝓝 1) := by
        have hc : Continuous (fun τ : ℝ ↦ Real.exp (-D.ρ * τ)) :=
          Real.continuous_exp.comp (continuous_const.mul continuous_id)
        have ht0 : Tendsto (fun τ : ℝ ↦ Real.exp (-D.ρ * τ)) (𝓝 (0 : ℝ)) (𝓝 1) := by
          simpa using hc.tendsto 0
        exact ht0.mono_left nhdsWithin_le_nhds
      have hslope : Tendsto (fun τ : ℝ ↦ τ⁻¹ * (φ (D.stateFrom x hu τ) - φ x))
          (𝓝[>] 0) (𝓝 ⟪p, D.f x v⟫_ℝ) := by
        have heq_nhds : 𝓝[Ici (0 : ℝ) \ {0}] 0 = 𝓝[>] 0 := by
          congr 1; ext t; simp [lt_iff_le_and_ne, eq_comm]
        have hs := hasDerivWithinAt_iff_tendsto_slope.mp hφ_d0
        rw [heq_nhds] at hs
        exact hs.congr fun τ ↦ by
          simp only [slope_def_field, sub_zero, D.stateFrom_zero x hu, div_eq_inv_mul]
      simpa using he_lim.mul hslope
    have hlim_e : Tendsto
        (fun τ : ℝ ↦ τ⁻¹ * ((Real.exp (-D.ρ * τ) - 1) * D.valueFunction x))
        (𝓝[>] 0) (𝓝 (-D.ρ * D.valueFunction x)) := by
      have he_d : HasDerivAt (fun τ : ℝ ↦ Real.exp (-D.ρ * τ)) (-D.ρ) 0 := by
        have hl : HasDerivAt (fun τ : ℝ ↦ -D.ρ * τ) (-D.ρ) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_mul (-D.ρ)).congr_deriv (mul_one (-D.ρ))
        exact hl.exp.congr_deriv (by simp)
      have hmono : 𝓝[>] (0 : ℝ) ≤ 𝓝[≠] (0 : ℝ) := nhdsWithin_mono 0 fun _ ht ↦ ne_of_gt ht
      have hs := (hasDerivAt_iff_tendsto_slope_zero.mp he_d).mono_left hmono
      have h := hs.mul_const (D.valueFunction x)
      exact h.congr fun τ ↦ by
        simp only [smul_eq_mul, zero_add, mul_zero, Real.exp_zero, mul_assoc]
    have hlim_tot : Tendsto
        (fun τ : ℝ ↦ τ⁻¹ *
          ((∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) v) +
            Real.exp (-D.ρ * τ) * (φ (D.stateFrom x hu τ) - φ x) +
            (Real.exp (-D.ρ * τ) - 1) * D.valueFunction x))
        (𝓝[>] 0) (𝓝 (D.L x v + ⟪p, D.f x v⟫_ℝ + (-D.ρ * D.valueFunction x))) := by
      have h := (hlim_L.add hlim_φ).add hlim_e
      refine h.congr fun τ ↦ by ring
    have hge0 : 0 ≤ D.L x v + ⟪p, D.f x v⟫_ℝ + (-D.ρ * D.valueFunction x) :=
      ge_of_tendsto hlim_tot (by
        filter_upwards [hτ_ev, self_mem_nhdsWithin] with τ hτ hpos
        exact mul_nonneg (inv_nonneg.mpr (le_of_lt hpos)) hτ)
    linarith
  have hsup : discountedHJBHam D.f D.L D.controlSet x p ≤ -D.ρ * D.valueFunction x :=
    csSup_le (hU_ne.image _) (by rintro _ ⟨v, hv, rfl⟩; linarith [hbound_v v hv])
  linarith

omit [CompleteSpace H] in
private lemma supersolution_pt_lower_bound
    {ρ lipF M_f K_L γ τ s L_xs L_x V_x : ℝ} {p f_xs f_x : H}
    (hρ : 0 < ρ) (hlipF : 0 ≤ lipF) (hM_f : 0 ≤ M_f) (hK_L : 0 ≤ K_L)
    (hγ : 0 < γ) (hτ : 0 < τ) (hs0 : 0 ≤ s) (hsτ : s ≤ τ)
    (hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-ρ * τ))
    (hdist : ‖f_xs - f_x‖ ≤ lipF * (M_f * τ))
    (hf_bd : ‖f_xs‖ ≤ M_f)
    (hL_err : -K_L * M_f * τ ≤ L_xs - L_x)
    (hgap : γ ≤ L_x + ⟪p, f_x⟫_ℝ - ρ * V_x) :
    γ / 2 - (K_L * M_f + ‖p‖ * lipF * M_f + ρ * ‖p‖ * M_f) * τ ≤
      Real.exp (-ρ * s) * L_xs + Real.exp (-ρ * τ) * ⟪p, f_xs⟫_ℝ +
        Real.exp (-ρ * s) * (-ρ * V_x) := by
  have hexp_s : (1 / 2 : ℝ) ≤ Real.exp (-ρ * s) :=
    hexp_half.trans (Real.exp_le_exp.mpr (by nlinarith))
  have hexp_le1 : Real.exp (-ρ * s) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith)
  have hf_err : -‖p‖ * lipF * M_f * τ ≤ ⟪p, f_xs⟫_ℝ - ⟪p, f_x⟫_ℝ := by
    rw [← inner_sub_right]
    have h1 : |⟪p, f_xs - f_x⟫_ℝ| ≤ ‖p‖ * (lipF * (M_f * τ)) :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hdist (norm_nonneg _))
    linarith [neg_le_abs ⟪p, f_xs - f_x⟫_ℝ]
  have he_diff : |Real.exp (-ρ * τ) - Real.exp (-ρ * s)| ≤ ρ * τ := by
    have hle : Real.exp (-ρ * τ) ≤ Real.exp (-ρ * s) :=
      Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (sub_nonpos.mpr hle)]
    have h1 : 1 - Real.exp (-ρ * (τ - s)) ≤ ρ * (τ - s) := by
      linarith [Real.add_one_le_exp (-ρ * (τ - s))]
    have h2 : Real.exp (-ρ * s) - Real.exp (-ρ * τ) =
        Real.exp (-ρ * s) * (1 - Real.exp (-ρ * (τ - s))) := by
      rw [mul_sub, mul_one, ← Real.exp_add]; congr 2; ring
    have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-ρ * s)).le
    have h4 : Real.exp (-ρ * s) * (ρ * (τ - s)) ≤ 1 * (ρ * τ) :=
      mul_le_mul hexp_le1 (mul_le_mul_of_nonneg_left (sub_le_self τ hs0) hρ.le)
        (mul_nonneg hρ.le (sub_nonneg.mpr hsτ)) zero_le_one
    linarith
  have hmain : γ / 2 ≤ Real.exp (-ρ * s) * (L_x + ⟪p, f_x⟫_ℝ - ρ * V_x) := by
    have h1 := mul_le_mul_of_nonneg_left hgap (Real.exp_pos (-ρ * s)).le
    have h2 := mul_le_mul_of_nonneg_right hexp_s hγ.le
    linarith
  have herr1 : -K_L * M_f * τ ≤ Real.exp (-ρ * s) * (L_xs - L_x) := by
    have h1 := mul_le_mul_of_nonneg_left hL_err (Real.exp_pos (-ρ * s)).le
    have h2 := mul_le_mul_of_nonneg_right hexp_le1 (mul_nonneg (mul_nonneg hK_L hM_f) hτ.le)
    linarith
  have herr2 : -‖p‖ * lipF * M_f * τ ≤ Real.exp (-ρ * s) * (⟪p, f_xs⟫_ℝ - ⟪p, f_x⟫_ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hf_err (Real.exp_pos (-ρ * s)).le
    have h2 := mul_le_mul_of_nonneg_right hexp_le1
      (mul_nonneg (mul_nonneg (mul_nonneg (norm_nonneg p) hlipF) hM_f) hτ.le)
    linarith
  have hed_f : -(ρ * ‖p‖ * M_f * τ) ≤
      (Real.exp (-ρ * τ) - Real.exp (-ρ * s)) * ⟪p, f_xs⟫_ℝ := by
    have hpf : |⟪p, f_xs⟫_ℝ| ≤ ‖p‖ * M_f :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hf_bd (norm_nonneg _))
    have habs : |(Real.exp (-ρ * τ) - Real.exp (-ρ * s)) * ⟪p, f_xs⟫_ℝ| ≤
        ρ * ‖p‖ * M_f * τ := by
      rw [abs_mul]
      calc |Real.exp (-ρ * τ) - Real.exp (-ρ * s)| * |⟪p, f_xs⟫_ℝ|
          ≤ (ρ * τ) * (‖p‖ * M_f) :=
            mul_le_mul he_diff hpf (abs_nonneg _) (mul_nonneg hρ.le hτ.le)
        _ = ρ * ‖p‖ * M_f * τ := by ring
    linarith [neg_abs_le ((Real.exp (-ρ * τ) - Real.exp (-ρ * s)) * ⟪p, f_xs⟫_ℝ)]
  linarith

/-- **13.18 Viscosity supersolution property of the discounted value function** (`[bardi1997]`).
Derived directly from `discounted_bellman_dpp` using `τ²`-optimal controls on `[0, τ]` under
bounded dynamics and local Lipschitz regularity of `L(·, v)` uniformly in `v ∈ controlSet`. -/
@[main_result, folklore]
theorem discounted_value_is_viscosity_supersolution (D : DiscountedControlData H U)
    (hu_in : ∀ u ∈ D.adm, ∀ t ≥ 0, u t ∈ D.controlSet)
    (hbdd : ∀ y : H, BddBelow (D.costSet y)) (hne : ∀ y : H, (D.costSet y).Nonempty)
    {M_f : ℝ} (hM_f_nn : 0 ≤ M_f)
    (hf_bd : ∀ y : H, ∀ v ∈ D.controlSet, ‖D.f y v‖ ≤ M_f)
    (hL_lip_loc : ∀ x : H, ∃ r > 0, ∃ K_L ≥ 0,
      ∀ y ∈ Metric.ball x r, ∀ v ∈ D.controlSet, |D.L y v - D.L x v| ≤ K_L * ‖y - x‖)
    (hH_bdd : ∀ x p : H, BddAbove ((fun v ↦ -⟪p, D.f x v⟫_ℝ - D.L x v) '' D.controlSet)) :
    IsDiscountedViscositySupersolution D.f D.L D.controlSet D.ρ D.valueFunction := by
  intro x φ p hφ_d hmin
  by_contra hneg; push Not at hneg
  let γ : ℝ := -(D.ρ * D.valueFunction x + discountedHJBHam D.f D.L D.controlSet x p)
  have hγ_pos : 0 < γ := by dsimp [γ]; linarith
  have hgap : ∀ v ∈ D.controlSet, γ ≤ D.L x v + ⟪p, D.f x v⟫_ℝ - D.ρ * D.valueFunction x := by
    intro v hv
    have hle := le_csSup (hH_bdd x p) ⟨v, hv, rfl⟩
    change -⟪p, D.f x v⟫_ℝ - D.L x v ≤ discountedHJBHam D.f D.L D.controlSet x p at hle
    dsimp only [γ]
    linarith
  obtain ⟨δ_m, hδ_m, hmin_ball⟩ := Metric.eventually_nhds_iff.mp hmin
  obtain ⟨r_L, hr_L, K_L, hK_L_nn, hK_L_bd⟩ := hL_lip_loc x
  obtain ⟨δ_φ, hδ_φ, hφ_lin⟩ := Metric.eventually_nhds_iff.mp
    (hφ_d.isLittleO.bound (by positivity : 0 < γ / (8 * (M_f + 1))))
  let r₀ : ℝ := min δ_m (min r_L δ_φ)
  have hr₀_pos : 0 < r₀ := lt_min hδ_m (lt_min hr_L hδ_φ)
  let C_err : ℝ := K_L * M_f + ‖p‖ * D.lipF * M_f + D.ρ * ‖p‖ * M_f
  have hC_err_nn : 0 ≤ C_err :=
    add_nonneg (add_nonneg (mul_nonneg hK_L_nn hM_f_nn)
      (mul_nonneg (mul_nonneg (norm_nonneg p) D.hlipF) hM_f_nn))
      (mul_nonneg (mul_nonneg D.hρ.le (norm_nonneg p)) hM_f_nn)
  have hτ_f : ∀ τ > 0, ∀ (u : ℝ → U) (hu : u ∈ D.adm),
      ∀ s ∈ Icc 0 τ, ‖D.stateFrom x hu s - x‖ ≤ M_f * s := fun τ _ u hu s hs ↦ by
    rw [D.stateFrom_eq_add_intervalIntegral x hu hs.1, add_sub_cancel_left]
    calc ‖∫ θ in (0 : ℝ)..s, D.f (D.stateFrom x hu θ) (u θ)‖
        ≤ ∫ θ in (0 : ℝ)..s, ‖D.f (D.stateFrom x hu θ) (u θ)‖ :=
          intervalIntegral.norm_integral_le_integral_norm hs.1
      _ ≤ ∫ _ in (0 : ℝ)..s, M_f := by
          have hi := (D.hcar hu hs.1).integrableOn_comp (D.continuousOn_stateFrom x hu hs.1)
          refine intervalIntegral.integral_mono_on hs.1
            ((intervalIntegrable_iff_integrableOn_Icc_of_le hs.1).mpr hi).norm
            intervalIntegrable_const fun θ hθ ↦ hf_bd _ _ (hu_in u hu θ hθ.1)
      _ = M_f * s := by rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
  -- Choose `τ > 0` small enough that all error terms sum to `< γ / 2 * τ`.
  let τ : ℝ := min (r₀ / (2 * (M_f + 1)))
    (min (Real.log 2 / (2 * D.ρ)) (γ / (8 * (C_err + 1))))
  have hτ_pos : 0 < τ :=
    lt_min (div_pos hr₀_pos (by linarith))
      (lt_min (div_pos (Real.log_pos (by norm_num)) (by linarith [D.hρ]))
        (div_pos hγ_pos (by linarith)))
  have hτ_r : τ * (M_f + 1) < r₀ := by
    have h1 : τ ≤ r₀ / (2 * (M_f + 1)) := min_le_left _ _
    have h2 : τ * (M_f + 1) ≤ r₀ / 2 := by
      have := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ M_f + 1)
      have heq : r₀ / (2 * (M_f + 1)) * (M_f + 1) = r₀ / 2 := by field_simp
      linarith
    linarith
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-D.ρ * τ) := by
    have h1 : τ ≤ Real.log 2 / (2 * D.ρ) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : D.ρ * τ ≤ Real.log 2 := by
      have := mul_le_mul_of_nonneg_left h1 D.hρ.le
      have heq : D.ρ * (Real.log 2 / (2 * D.ρ)) = Real.log 2 / 2 := by field_simp [D.hρ.ne']
      have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
      linarith
    have h3 := Real.exp_le_exp.mpr (by linarith : -Real.log 2 ≤ -D.ρ * τ)
    rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at h3
    linarith
  have hτ_err : C_err * τ ≤ γ / 8 := by
    have h1 : τ ≤ γ / (8 * (C_err + 1)) := (min_le_right _ _).trans (min_le_right _ _)
    calc C_err * τ ≤ (C_err + 1) * τ := by nlinarith
      _ ≤ (C_err + 1) * (γ / (8 * (C_err + 1))) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = γ / 8 := by field_simp
  -- Apply `discounted_bellman_dpp` at `τ` to pick a `(γ / 8) * τ`-optimal control `u`.
  have hdpp := discounted_bellman_dpp D hτ_pos.le x (hbdd x) (hne x) hbdd hne
  have hS_lt : D.valueFunction x < D.valueFunction x + (γ / 8) * τ := by
    linarith [mul_pos (by positivity : 0 < γ / 8) hτ_pos]
  rw [hdpp] at hS_lt
  have hS_ne : ({ r : ℝ | ∃ (u : ℝ → U) (hu : u ∈ D.adm),
      r = (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) +
        Real.exp (-D.ρ * τ) * D.valueFunction (D.stateFrom x hu τ) }).Nonempty := by
    obtain ⟨_, u₀, hu₀, rfl⟩ := hne x; exact ⟨_, u₀, hu₀, rfl⟩
  obtain ⟨_, ⟨u, hu, rfl⟩, hlt_u⟩ := exists_lt_of_csInf_lt hS_ne hS_lt
  have hball_s : ∀ s ∈ Icc 0 τ, dist (D.stateFrom x hu s) x < r₀ := fun s hs ↦ by
    rw [dist_eq_norm]
    calc ‖D.stateFrom x hu s - x‖ ≤ M_f * s := hτ_f τ hτ_pos u hu s hs
      _ ≤ M_f * τ := mul_le_mul_of_nonneg_left hs.2 hM_f_nn
      _ ≤ τ * (M_f + 1) := by nlinarith
      _ < r₀ := hτ_r
  have hloc_V : φ (D.stateFrom x hu τ) - φ x ≤
      D.valueFunction (D.stateFrom x hu τ) - D.valueFunction x := by
    have h := hmin_ball ((hball_s τ ⟨hτ_pos.le, le_rfl⟩).trans_le (min_le_left _ _))
    linarith
  have hφ_rem : -(γ / 8) * τ ≤
      φ (D.stateFrom x hu τ) - φ x - ⟪p, D.stateFrom x hu τ - x⟫_ℝ := by
    have h := hφ_lin ((hball_s τ ⟨hτ_pos.le, le_rfl⟩).trans_le
      ((min_le_right _ _).trans (min_le_right _ _)))
    simp only [Real.norm_eq_abs, innerSL_apply_apply] at h
    have hneg_le := (neg_le_abs _).trans h
    have hd := hτ_f τ hτ_pos u hu τ ⟨hτ_pos.le, le_rfl⟩
    have hm := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ γ / (8 * (M_f + 1)))
    have hbd : γ / (8 * (M_f + 1)) * (M_f * τ) ≤ γ / 8 * τ := by
      calc γ / (8 * (M_f + 1)) * (M_f * τ)
          ≤ γ / (8 * (M_f + 1)) * ((M_f + 1) * τ) :=
            mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        _ = γ / 8 * τ := by field_simp
    linarith
  -- Exact integral lower bound on `[0, τ]`.
  have hI_exp_V : ∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * (-D.ρ * D.valueFunction x) =
      (Real.exp (-D.ρ * τ) - 1) * D.valueFunction x := by
    have hderiv : ∀ s ∈ uIcc 0 τ,
        HasDerivAt (fun r : ℝ ↦ Real.exp (-D.ρ * r) * D.valueFunction x)
          (Real.exp (-D.ρ * s) * (-D.ρ * D.valueFunction x)) s := fun s _ ↦ by
      have h1 : HasDerivAt (fun r : ℝ ↦ -D.ρ * r) (-D.ρ) s := by
        simpa using (hasDerivAt_id' s).const_mul (-D.ρ)
      convert h1.exp.mul_const (D.valueFunction x) using 1; ring
    have hc : Continuous (fun s : ℝ ↦ Real.exp (-D.ρ * s) * (-D.ρ * D.valueFunction x)) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul continuous_const
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hc.intervalIntegrable 0 τ)]
    simp; ring
  have hI_f : ⟪p, D.stateFrom x hu τ - x⟫_ℝ =
      ∫ s in (0 : ℝ)..τ, ⟪p, D.f (D.stateFrom x hu s) (u s)⟫_ℝ := by
    rw [D.stateFrom_eq_add_intervalIntegral x hu hτ_pos.le, add_sub_cancel_left]
    have hi : Integrable (fun s ↦ D.f (D.stateFrom x hu s) (u s))
        (volume.restrict (Ioc 0 τ)) :=
      ((D.hcar hu hτ_pos.le).integrableOn_comp (D.continuousOn_stateFrom x hu hτ_pos.le)
        ).mono_set Ioc_subset_Icc_self
    rw [intervalIntegral.integral_of_le hτ_pos.le, intervalIntegral.integral_of_le hτ_pos.le]
    have hc := (innerSL ℝ p).integral_comp_comm hi
    simpa only [innerSL_apply_apply] using hc.symm
  have hL_ii : IntervalIntegrable
      (fun s ↦ Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hτ_pos.le).mpr
      ((D.hL_int hu x).mono_set Ioc_subset_Ioi_self)
  have hf_ii : IntervalIntegrable
      (fun s ↦ ⟪p, D.f (D.stateFrom x hu s) (u s)⟫_ℝ) volume 0 τ :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hτ_pos.le).mpr
      ((integrableOn_const (C := ‖p‖ * M_f) (hs := measure_Icc_lt_top.ne)).mono'
        (continuous_inner.comp_aestronglyMeasurable
          (aestronglyMeasurable_const.prodMk
            ((D.hcar hu hτ_pos.le).integrableOn_comp
              (D.continuousOn_stateFrom x hu hτ_pos.le)).aestronglyMeasurable))
        (by filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
            exact (abs_real_inner_le_norm _ _).trans
              (mul_le_mul_of_nonneg_left (hf_bd _ _ (hu_in u hu s hs.1)) (norm_nonneg _))))
  have heV_ii : IntervalIntegrable
      (fun s ↦ Real.exp (-D.ρ * s) * (-D.ρ * D.valueFunction x)) volume 0 τ :=
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul
      continuous_const).intervalIntegrable 0 τ
  have hcomb_ge : (γ / 2 - C_err * τ) * τ ≤
      (∫ s in (0 : ℝ)..τ, Real.exp (-D.ρ * s) * D.L (D.stateFrom x hu s) (u s)) +
        Real.exp (-D.ρ * τ) * ⟪p, D.stateFrom x hu τ - x⟫_ℝ +
        (Real.exp (-D.ρ * τ) - 1) * D.valueFunction x := by
    rw [hI_f, ← intervalIntegral.integral_const_mul, ← hI_exp_V,
      ← intervalIntegral.integral_add hL_ii (hf_ii.const_mul _),
      ← intervalIntegral.integral_add (hL_ii.add (hf_ii.const_mul _)) heV_ii]
    have hconst : (γ / 2 - C_err * τ) * τ = ∫ _ in (0 : ℝ)..τ, (γ / 2 - C_err * τ) := by
      rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm]
    rw [hconst]
    refine intervalIntegral.integral_mono_ae_restrict hτ_pos.le intervalIntegrable_const
      ((hL_ii.add (hf_ii.const_mul _)).add heV_ii) ?_
    filter_upwards [(D.hcar hu hτ_pos.le).2.2.2.2.2, ae_restrict_mem measurableSet_Icc]
      with s hlip_s hs
    have hdist_s : ‖D.stateFrom x hu s - x‖ ≤ M_f * τ :=
      (hτ_f τ hτ_pos u hu s hs).trans (mul_le_mul_of_nonneg_left hs.2 hM_f_nn)
    have hL_err : -K_L * M_f * τ ≤ D.L (D.stateFrom x hu s) (u s) - D.L x (u s) := by
      have h := hK_L_bd _ ((hball_s s hs).trans_le ((min_le_right _ _).trans (min_le_left _ _)))
        (u s) (hu_in u hu s hs.1)
      have h1 := (neg_le_abs _).trans h
      have h2 := mul_le_mul_of_nonneg_left hdist_s hK_L_nn
      linarith
    exact supersolution_pt_lower_bound D.hρ D.hlipF hM_f_nn hK_L_nn hγ_pos hτ_pos hs.1 hs.2
      hexp_half ((hlip_s (D.stateFrom x hu s) x).trans (mul_le_mul_of_nonneg_left hdist_s D.hlipF))
      (hf_bd _ _ (hu_in u hu s hs.1)) hL_err (hgap (u s) (hu_in u hu s hs.1))
  have hmul_loc := mul_le_mul_of_nonneg_left hloc_V (Real.exp_pos (-D.ρ * τ)).le
  have hmul_rem := mul_le_mul_of_nonneg_left hφ_rem (Real.exp_pos (-D.ρ * τ)).le
  have hexp_le1_τ : Real.exp (-D.ρ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (by nlinarith [hτ_pos, D.hρ])
  have hrem_bd : -(γ / 8) * τ ≤ Real.exp (-D.ρ * τ) * (-(γ / 8) * τ) := by
    have hnn : 0 ≤ (γ / 8) * τ := mul_nonneg (div_nonneg hγ_pos.le (by norm_num)) hτ_pos.le
    have h1 := mul_le_mul_of_nonneg_right hexp_le1_τ hnn
    linarith
  rw [← hdpp] at hlt_u
  have hτ_err_mul : C_err * τ * τ ≤ (γ / 8) * τ := mul_le_mul_of_nonneg_right hτ_err hτ_pos.le
  linarith [hlt_u, hcomb_ge, hmul_loc, hmul_rem, hrem_bd, hτ_err_mul]

end DataAndDPP

end OptimizationDynamics.OptimalControl.InfiniteHorizonDPP
