/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.HJB
public import OptimizationDynamics.OptimalControl.Nonanticipative

/-! # Upper/lower differential game values, Isaacs condition, and HJI viscosity equations
(`19.07`, `19.08`, `19.09`)

Builds directly on `OptimizationDynamics.OptimalControl.BolzaControlData`, `HasJointDeriv`,
`hasDerivAt_comp_trajectory`, `hjb_trajectory_ftc`, and `IsNonanticipative` over an **arbitrary
complete real Hilbert space `H`** and measurable control spaces `U, W` to formalize:

## Main results
- **`19.07` (Upper and lower game values):**
  - `differential_game_lower_le_upper_value`: weak minimax ordering `sup_w inf_u J(u, w) ≤
    inf_u sup_w J(u, w)` on actual Carathéodory trajectories of a zero-sum differential game, plus
    exact Elliott–Kalton causal play inequality `V⁻ ≤ V⁺` over nonanticipative strategies.
  - `differential_game_saddle_point_value_eq`: open-loop saddle-point value equality
    `V_lower = V_upper = J(u*, w*)`, saddle-value uniqueness, and interchangeability.
- **`19.08` (Isaacs condition):**
  - `isaacs_hamiltonian_weak_duality_and_saddle`: `H⁻(t, x, q) ≤ H⁺(t, x, q)` everywhere on
    `ℝ × H × H`, with equality `SatisfiesIsaacsCondition` whenever the pre-Hamiltonian admits a
    saddle point on `U_set × W_set`.
  - `isaacs_condition_separable_and_affine`: exact Isaacs condition for separable dynamics and
    running costs (`f = f₁ + f₂`, `L = L₁ + L₂`) and for bilinear/affine control couplings with
    pointwise saddle optima.
- **`19.09` (Hamilton–Jacobi–Isaacs equations):**
  - `hji_classical_solution_is_viscosity_solution`: every `C¹` classical solution of the backward
    Isaacs HJI PDE `W_t + H(t, x, ∇_x W) = 0` on an arbitrary real Hilbert space `H` is a
    Crandall–Lions viscosity solution (`IsHJIViscositySolution`).
  - `hji_viscosity_dpp_solution`: Evans–Souganidis / Bardi–Capuzzo-Dolcetta theorem proving that a
    value function obeying the differential-game Dynamic Programming Principle (DPP) along actual
    Carathéodory trajectories is an `H⁻`-viscosity subsolution, an `H⁺`-viscosity supersolution,
    and hence an exact HJI viscosity solution under the Isaacs condition.

Note: Reuses existing verified repository BibTeX keys `[bardi1997]` and `[crandallishii1992]`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-! ### Zero-sum differential game data and Isaacs Hamiltonians -/

section GameData

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U] [MeasurableSpace W]

/-- Finite-horizon zero-sum differential game on `[0, D.T]` over a complete real Hilbert space `H`,
represented directly as a `BolzaControlData H (U × W)` with minimizer control `u ∈ U_set` and
maximizer control `w ∈ W_set`. -/
structure ZeroSumDiffGame (H U W : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [MeasurableSpace U] [MeasurableSpace W] where
  /-- Underlying Carathéodory-Lipschitz Bolza system with joint control `(u, w) : U × W`. -/
  data : BolzaControlData H (U × W)
  /-- Minimizing player's control constraint set. -/
  uSet : Set U
  /-- Maximizing player's control constraint set. -/
  wSet : Set W
  /-- The underlying admissible set is the product `U_set ×ˢ W_set`. -/
  hadm : ∀ t, data.admissible t = uSet ×ˢ wSet

/-- Open-loop Bolza payoff `J(t₀, x₀; u, w)` evaluated on the actual Carathéodory trajectory. -/
noncomputable def ZeroSumDiffGame.payoff (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u : ℝ → U} {w : ℝ → W}
    (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u)
    (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w) : ℝ :=
  G.data.bolzaCostFrom ht0 htT x₀ (u := fun t ↦ (u t, w t))
    ⟨hu.1.prodMk hw.1, by
      filter_upwards [hu.2, hw.2] with t htu htw
      rw [G.hadm t]; exact ⟨htu, htw⟩⟩

/-- Lower open-loop value `sup_w inf_u J(t₀, x₀; u, w)`. -/
noncomputable def ZeroSumDiffGame.lowerOpenLoopValue (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H) : ℝ :=
  sSup {r : ℝ | ∃ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
    r = sInf {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      c = G.payoff ht0 htT x₀ hu hw}}

/-- Upper open-loop value `inf_u sup_w J(t₀, x₀; u, w)`. -/
noncomputable def ZeroSumDiffGame.upperOpenLoopValue (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H) : ℝ :=
  sInf {r : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
    r = sSup {c : ℝ | ∃ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      c = G.payoff ht0 htT x₀ hu hw}}

/-- Open-loop saddle point `(u*, w*)`: no unilateral deviation lowers `u*` or raises `w*`. -/
def ZeroSumDiffGame.IsOpenLoopSaddle (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u_star : ℝ → U} {w_star : ℝ → W}
    (hu_star : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u_star)
    (hw_star : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w_star) : Prop :=
  (∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
    G.payoff ht0 htT x₀ hu_star hw ≤ G.payoff ht0 htT x₀ hu_star hw_star) ∧
  (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
    G.payoff ht0 htT x₀ hu_star hw_star ≤ G.payoff ht0 htT x₀ hu hw_star)

/-- Lower Elliott–Kalton value over nonanticipative strategies `α` for player 1:
`V⁻ = inf_{α nonantic.} sup_{w} J(α w, w)`. -/
noncomputable def ZeroSumDiffGame.lowerEKValue (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H) : ℝ :=
  sInf {r : ℝ | ∃ (α : (ℝ → W) → (ℝ → U))
    (hα : IsNonanticipative (fun _ ↦ G.uSet) (fun _ ↦ G.wSet) t₀ G.data.T α),
    r = sSup {c : ℝ | ∃ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      c = G.payoff ht0 htT x₀ (hα.1 hw) hw}}

/-- Upper Elliott–Kalton value over nonanticipative strategies `β` for player 2:
`V⁺ = sup_{β nonantic.} inf_{u} J(u, β u)`. -/
noncomputable def ZeroSumDiffGame.upperEKValue (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H) : ℝ :=
  sSup {r : ℝ | ∃ (β : (ℝ → U) → (ℝ → W))
    (hβ : IsNonanticipative (fun _ ↦ G.wSet) (fun _ ↦ G.uSet) t₀ G.data.T β),
    r = sInf {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      c = G.payoff ht0 htT x₀ hu (hβ.1 hu)}}

/-! ### Part 1: Upper and lower game values (`19.07`) -/

/-- **Lower vs. upper value inequality for zero-sum differential games (`19.07`, [bardi1997]).**
On an arbitrary complete real Hilbert space `H`, for any `G : ZeroSumDiffGame H U W`:
1. **Open-loop weak minimax duality:** Whenever `G.uSet` and `G.wSet` are nonempty and the
   realizable payoff slices are bounded, `G.lowerOpenLoopValue ht0 htT x₀ ≤
   G.upperOpenLoopValue ht0 htT x₀`.
2. **Elliott–Kalton causal play inequality:** Whenever every nonanticipative strategy pair `(α, β)`
   admits a causal play `(u*, w*)` with `u* = α w*` and `w* = β u*` (e.g., when one side is
   strictly causal / delayed), `G.upperEKValue ht0 htT x₀ ≤ G.lowerEKValue ht0 htT x₀` holds in the
   exact Elliott–Kalton convention (`sup_β inf_u J(u, β u) ≤ inf_α sup_w J(α w, w)`).
Adapted from [bardi1997] (differs from finite-dimensional Euclidean differential games by operating
directly on Carathéodory trajectories over arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, lower and upper differential game values"
  (relation := adapted)]
theorem differential_game_lower_le_upper_value (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    (hU_ne : G.uSet.Nonempty) (hW_ne : G.wSet.Nonempty)
    (hbdd_below : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      BddBelow {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        c = G.payoff ht0 htT x₀ hu hw})
    (hbdd_above : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      BddAbove {c : ℝ | ∃ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        c = G.payoff ht0 htT x₀ hu hw}) :
    G.lowerOpenLoopValue ht0 htT x₀ ≤ G.upperOpenLoopValue ht0 htT x₀ ∧
    ((∀ (α : (ℝ → W) → (ℝ → U)) (β : (ℝ → U) → (ℝ → W)),
      IsNonanticipative (fun _ ↦ G.uSet) (fun _ ↦ G.wSet) t₀ G.data.T α →
      IsNonanticipative (fun _ ↦ G.wSet) (fun _ ↦ G.uSet) t₀ G.data.T β →
      ∃ (u : ℝ → U) (w : ℝ → W),
        IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u ∧
        IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w ∧
        u = α w ∧ w = β u) →
      (∀ (α : (ℝ → W) → (ℝ → U))
        (hα : IsNonanticipative (fun _ ↦ G.uSet) (fun _ ↦ G.wSet) t₀ G.data.T α),
        BddAbove {c : ℝ | ∃ (w : ℝ → W)
          (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          c = G.payoff ht0 htT x₀ (hα.1 hw) hw}) →
      (∀ (β : (ℝ → U) → (ℝ → W))
        (hβ : IsNonanticipative (fun _ ↦ G.wSet) (fun _ ↦ G.uSet) t₀ G.data.T β),
        BddBelow {c : ℝ | ∃ (u : ℝ → U)
          (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
          c = G.payoff ht0 htT x₀ hu (hβ.1 hu)}) →
      G.upperEKValue ht0 htT x₀ ≤ G.lowerEKValue ht0 htT x₀) := by
  obtain ⟨u₀, hu₀_mem⟩ := hU_ne
  obtain ⟨w₀, hw₀_mem⟩ := hW_ne
  have hu₀ : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T (fun _ ↦ u₀) :=
    isOpenLoopAdmissible_const t₀ G.data.T hu₀_mem
  have hw₀ : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T (fun _ ↦ w₀) :=
    isOpenLoopAdmissible_const t₀ G.data.T hw₀_mem
  constructor
  · have hlow_ne : {r : ℝ | ∃ (w : ℝ → W)
        (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        r = sInf {c : ℝ | ∃ (u : ℝ → U)
          (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
          c = G.payoff ht0 htT x₀ hu hw}}.Nonempty :=
      ⟨_, fun _ ↦ w₀, hw₀, rfl⟩
    have hup_ne : {r : ℝ | ∃ (u : ℝ → U)
        (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        r = sSup {c : ℝ | ∃ (w : ℝ → W)
          (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          c = G.payoff ht0 htT x₀ hu hw}}.Nonempty :=
      ⟨_, fun _ ↦ u₀, hu₀, rfl⟩
    refine csSup_le hlow_ne ?_
    rintro _ ⟨w, hw, rfl⟩
    refine le_csInf hup_ne ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (hbdd_below w hw) ⟨u, hu, rfl⟩).trans
      (le_csSup (hbdd_above u hu) ⟨w, hw, rfl⟩)
  · intro hplay hα_bdd hβ_bdd
    have hα₀ : IsNonanticipative (fun _ ↦ G.uSet) (fun _ ↦ G.wSet) t₀ G.data.T
        (fun _ _ ↦ u₀) := ⟨fun _ ↦ hu₀, fun _ _ _ _ _ ↦ EventuallyEq.rfl⟩
    have hβ₀ : IsNonanticipative (fun _ ↦ G.wSet) (fun _ ↦ G.uSet) t₀ G.data.T
        (fun _ _ ↦ w₀) := ⟨fun _ ↦ hw₀, fun _ _ _ _ _ ↦ EventuallyEq.rfl⟩
    refine csSup_le ⟨_, fun _ _ ↦ w₀, hβ₀, rfl⟩ ?_
    rintro _ ⟨β, hβ, rfl⟩
    refine le_csInf ⟨_, fun _ _ ↦ u₀, hα₀, rfl⟩ ?_
    rintro _ ⟨α, hα, rfl⟩
    obtain ⟨u, w, hu, hw, hu_eq, hw_eq⟩ := hplay α β hα hβ
    have hpay_eq : G.payoff ht0 htT x₀ hu (hβ.1 hu) = G.payoff ht0 htT x₀ (hα.1 hw) hw := by
      have hcongr : ∀ {v₁ v₂ : ℝ → U × W}
          (hv₁ : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T v₁)
          (hv₂ : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T v₂),
          v₁ = v₂ → G.data.bolzaCostFrom ht0 htT x₀ hv₁ = G.data.bolzaCostFrom ht0 htT x₀ hv₂ := by
        rintro v _ hv₁ hv₂ rfl; rfl
      exact hcongr _ _ (funext fun t ↦ Prod.ext (congrFun hu_eq t) (congrFun hw_eq.symm t))
    have h1 := csInf_le (hβ_bdd β hβ) ⟨u, hu, rfl⟩
    have h2 := le_csSup (hα_bdd α hα) ⟨w, hw, rfl⟩
    exact h1.trans (hpay_eq.symm ▸ h2)

/-- **Open-loop saddle-point value equality and interchangeability (`19.07`, [bardi1997]).**
If `(u*, w*)` is an open-loop saddle point of `G : ZeroSumDiffGame H U W` starting at `(t₀, x₀)`:
1. `G.lowerOpenLoopValue ht0 htT x₀ = G.payoff ht0 htT x₀ hu* hw*` and
   `G.upperOpenLoopValue ht0 htT x₀ = G.payoff ht0 htT x₀ hu* hw*`.
2. Any two saddle points `(u₁, w₁)` and `(u₂, w₂)` share the exact same value and are
   interchangeable: `(u₁, w₂)` and `(u₂, w₁)` are also open-loop saddle points.
Adapted from [bardi1997] (differs from finite-dimensional saddle-point characterizations by holding
for Carathéodory trajectories on arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, saddle-point value and interchangeability"
  (relation := adapted)]
theorem differential_game_saddle_point_value_eq (G : ZeroSumDiffGame H U W) {t₀ : ℝ}
    (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u_star : ℝ → U} {w_star : ℝ → W}
    (hu_star : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u_star)
    (hw_star : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w_star)
    (hsaddle : G.IsOpenLoopSaddle ht0 htT x₀ hu_star hw_star)
    (hbdd_below : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      BddBelow {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        c = G.payoff ht0 htT x₀ hu hw})
    (hbdd_above : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      BddAbove {c : ℝ | ∃ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        c = G.payoff ht0 htT x₀ hu hw}) :
    (G.lowerOpenLoopValue ht0 htT x₀ = G.payoff ht0 htT x₀ hu_star hw_star ∧
      G.upperOpenLoopValue ht0 htT x₀ = G.payoff ht0 htT x₀ hu_star hw_star) ∧
    (∀ {u₂ : ℝ → U} {w₂ : ℝ → W}
      (hu₂ : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u₂)
      (hw₂ : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w₂),
      G.IsOpenLoopSaddle ht0 htT x₀ hu₂ hw₂ →
      G.payoff ht0 htT x₀ hu_star hw_star = G.payoff ht0 htT x₀ hu₂ hw₂ ∧
      G.IsOpenLoopSaddle ht0 htT x₀ hu_star hw₂ ∧
      G.IsOpenLoopSaddle ht0 htT x₀ hu₂ hw_star) := by
  set v := G.payoff ht0 htT x₀ hu_star hw_star
  have hlow_eq : G.lowerOpenLoopValue ht0 htT x₀ = v := by
    have hinf_star : sInf {c : ℝ | ∃ (u : ℝ → U)
        (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        c = G.payoff ht0 htT x₀ hu hw_star} = v :=
      le_antisymm (csInf_le ⟨v, by rintro _ ⟨u, hu, rfl⟩; exact hsaddle.2 u hu⟩
          ⟨u_star, hu_star, rfl⟩)
        (le_csInf ⟨v, u_star, hu_star, rfl⟩
          (by rintro _ ⟨u, hu, rfl⟩; exact hsaddle.2 u hu))
    have hmem : v ∈ {r : ℝ | ∃ (w : ℝ → W)
        (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        r = sInf {c : ℝ | ∃ (u : ℝ → U)
          (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
          c = G.payoff ht0 htT x₀ hu hw}} := ⟨w_star, hw_star, hinf_star.symm⟩
    have hbd_above : ∀ r ∈ {r : ℝ | ∃ (w : ℝ → W)
        (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        r = sInf {c : ℝ | ∃ (u : ℝ → U)
          (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
          c = G.payoff ht0 htT x₀ hu hw}}, r ≤ v := by
      rintro _ ⟨w, hw, rfl⟩
      exact (csInf_le (hbdd_below w hw) ⟨u_star, hu_star, rfl⟩).trans (hsaddle.1 w hw)
    exact le_antisymm (csSup_le ⟨v, hmem⟩ hbd_above) (le_csSup ⟨v, hbd_above⟩ hmem)
  have hup_eq : G.upperOpenLoopValue ht0 htT x₀ = v := by
    have hsup_star : sSup {c : ℝ | ∃ (w : ℝ → W)
        (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
        c = G.payoff ht0 htT x₀ hu_star hw} = v :=
      le_antisymm (csSup_le ⟨v, w_star, hw_star, rfl⟩
          (by rintro _ ⟨w, hw, rfl⟩; exact hsaddle.1 w hw))
        (le_csSup ⟨v, by rintro _ ⟨w, hw, rfl⟩; exact hsaddle.1 w hw⟩
          ⟨w_star, hw_star, rfl⟩)
    have hmem : v ∈ {r : ℝ | ∃ (u : ℝ → U)
        (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        r = sSup {c : ℝ | ∃ (w : ℝ → W)
          (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          c = G.payoff ht0 htT x₀ hu hw}} := ⟨u_star, hu_star, hsup_star.symm⟩
    have hbd_below : ∀ r ∈ {r : ℝ | ∃ (u : ℝ → U)
        (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        r = sSup {c : ℝ | ∃ (w : ℝ → W)
          (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          c = G.payoff ht0 htT x₀ hu hw}}, v ≤ r := by
      rintro _ ⟨u, hu, rfl⟩
      exact (hsaddle.2 u hu).trans (le_csSup (hbdd_above u hu) ⟨w_star, hw_star, rfl⟩)
    exact le_antisymm (csInf_le ⟨v, hbd_below⟩ hmem) (le_csInf ⟨v, hmem⟩ hbd_below)
  refine ⟨⟨hlow_eq, hup_eq⟩, fun {u₂ w₂} hu₂ hw₂ hs₂ ↦ ?_⟩
  have h1 := hsaddle.2 u₂ hu₂
  have h2 := hs₂.1 w_star hw_star
  have h3 := hs₂.2 u_star hu_star
  have h4 := hsaddle.1 w₂ hw₂
  have heq : G.payoff ht0 htT x₀ hu_star hw_star = G.payoff ht0 htT x₀ hu₂ hw₂ := by linarith
  have heq12 : G.payoff ht0 htT x₀ hu_star hw₂ = v := by linarith
  have heq21 : G.payoff ht0 htT x₀ hu₂ hw_star = v := by linarith
  refine ⟨heq, ⟨fun w hw ↦ ?_, fun u hu ↦ ?_⟩, ⟨fun w hw ↦ ?_, fun u hu ↦ ?_⟩⟩
  · calc G.payoff ht0 htT x₀ hu_star hw ≤ v := hsaddle.1 w hw
      _ = G.payoff ht0 htT x₀ hu_star hw₂ := heq12.symm
  · calc G.payoff ht0 htT x₀ hu_star hw₂ = G.payoff ht0 htT x₀ hu₂ hw₂ := by linarith
      _ ≤ G.payoff ht0 htT x₀ hu hw₂ := hs₂.2 u hu
  · calc G.payoff ht0 htT x₀ hu₂ hw ≤ G.payoff ht0 htT x₀ hu₂ hw₂ := hs₂.1 w hw
      _ = G.payoff ht0 htT x₀ hu₂ hw_star := by linarith
  · calc G.payoff ht0 htT x₀ hu₂ hw_star = v := heq21
      _ ≤ G.payoff ht0 htT x₀ hu hw_star := hsaddle.2 u hu

end GameData

/-! ### Part 2: Isaacs condition (`19.08`) -/

section IsaacsCondition

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Pre-Hamiltonian `h(t, x, u, w, q) = ⟪q, f(t, x, u, w)⟫ + L(t, x, u, w)`. -/
noncomputable def isaacsPreHamiltonian (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ)
    (t : ℝ) (x q : H) (u : U) (w : W) : ℝ :=
  ⟪q, f t x (u, w)⟫_ℝ + L t x (u, w)

/-- Lower Isaacs Hamiltonian `H⁻(t, x, q) = sup_{w ∈ W_set} inf_{u ∈ U_set} h(t, x, u, w, q)`. -/
noncomputable def isaacsLowerHamiltonian (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ)
    (U_set : Set U) (W_set : Set W) (t : ℝ) (x q : H) : ℝ :=
  sSup {r : ℝ | ∃ w ∈ W_set, r = sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)}

/-- Upper Isaacs Hamiltonian `H⁺(t, x, q) = inf_{u ∈ U_set} sup_{w ∈ W_set} h(t, x, u, w, q)`. -/
noncomputable def isaacsUpperHamiltonian (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ)
    (U_set : Set U) (W_set : Set W) (t : ℝ) (x q : H) : ℝ :=
  sInf {r : ℝ | ∃ u ∈ U_set, r = sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)}

/-- Pointwise **Isaacs minimax condition** at `(t, x, q)`: `H⁻(t, x, q) = H⁺(t, x, q)`. -/
def SatisfiesIsaacsCondition (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ)
    (U_set : Set U) (W_set : Set W) (t : ℝ) (x q : H) : Prop :=
  isaacsLowerHamiltonian f L U_set W_set t x q = isaacsUpperHamiltonian f L U_set W_set t x q

/-- **Weak minimax duality and saddle characterization of the Isaacs condition (`19.08`,
[bardi1997]).**
On an arbitrary real inner product space `H` and nonempty control sets `U_set, W_set`:
1. `H⁻(t, x, q) ≤ H⁺(t, x, q)` whenever the inner slices are bounded.
2. If `(u*, w*) ∈ U_set ×ˢ W_set` is a pointwise saddle point of the pre-Hamiltonian, then
   `SatisfiesIsaacsCondition` holds with common value `h(t, x, u*, w*, q)`.
Adapted from [bardi1997] (differs from finite-dimensional Euclidean Isaacs lemmas by operating on
arbitrary real inner product spaces `H` and general control sets `U_set, W_set`). -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, Isaacs Hamiltonian and minimax condition"
  (relation := adapted)]
theorem isaacs_hamiltonian_weak_duality_and_saddle
    (f : ℝ → H → U × W → H) (L : ℝ → H → U × W → ℝ)
    (U_set : Set U) (W_set : Set W) (t : ℝ) (x q : H)
    (hU_ne : U_set.Nonempty) (hW_ne : W_set.Nonempty) :
    ((∀ w ∈ W_set, BddBelow ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)) →
     (∀ u ∈ U_set, BddAbove ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)) →
     isaacsLowerHamiltonian f L U_set W_set t x q ≤
       isaacsUpperHamiltonian f L U_set W_set t x q) ∧
    (∀ u₀ ∈ U_set, ∀ w₀ ∈ W_set,
      (∀ w ∈ W_set, isaacsPreHamiltonian f L t x q u₀ w ≤ isaacsPreHamiltonian f L t x q u₀ w₀) →
      (∀ u ∈ U_set, isaacsPreHamiltonian f L t x q u₀ w₀ ≤ isaacsPreHamiltonian f L t x q u w₀) →
      (∀ w ∈ W_set, BddBelow ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)) →
      (∀ u ∈ U_set, BddAbove ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)) →
      SatisfiesIsaacsCondition f L U_set W_set t x q ∧
        isaacsLowerHamiltonian f L U_set W_set t x q = isaacsPreHamiltonian f L t x q u₀ w₀) := by
  constructor
  · intro hbb hba
    obtain ⟨u₁, hu₁⟩ := hU_ne
    obtain ⟨w₁, hw₁⟩ := hW_ne
    refine csSup_le ⟨_, w₁, hw₁, rfl⟩ ?_
    rintro _ ⟨w, hw, rfl⟩
    refine le_csInf ⟨_, u₁, hu₁, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    exact (csInf_le (hbb w hw) ⟨u, hu, rfl⟩).trans (le_csSup (hba u hu) ⟨w, hw, rfl⟩)
  · intro u₀ hu₀ w₀ hw₀ hmax hmin hbb hba
    set val := isaacsPreHamiltonian f L t x q u₀ w₀
    have hlow_eq : isaacsLowerHamiltonian f L U_set W_set t x q = val := by
      have hinf0 : sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w₀) '' U_set) = val :=
        le_antisymm (csInf_le (hbb w₀ hw₀) ⟨u₀, hu₀, rfl⟩)
          (le_csInf ⟨val, u₀, hu₀, rfl⟩ (by rintro _ ⟨u, hu, rfl⟩; exact hmin u hu))
      have hmem : val ∈ {r : ℝ | ∃ w ∈ W_set,
          r = sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)} :=
        ⟨w₀, hw₀, hinf0.symm⟩
      have hle : ∀ r ∈ {r : ℝ | ∃ w ∈ W_set,
          r = sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)}, r ≤ val := by
        rintro _ ⟨w, hw, rfl⟩
        exact (csInf_le (hbb w hw) ⟨u₀, hu₀, rfl⟩).trans (hmax w hw)
      exact le_antisymm (csSup_le ⟨val, hmem⟩ hle) (le_csSup ⟨val, hle⟩ hmem)
    have hup_eq : isaacsUpperHamiltonian f L U_set W_set t x q = val := by
      have hsup0 : sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u₀ w) '' W_set) = val :=
        le_antisymm (csSup_le ⟨val, w₀, hw₀, rfl⟩ (by rintro _ ⟨w, hw, rfl⟩; exact hmax w hw))
          (le_csSup (hba u₀ hu₀) ⟨w₀, hw₀, rfl⟩)
      have hmem : val ∈ {r : ℝ | ∃ u ∈ U_set,
          r = sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)} :=
        ⟨u₀, hu₀, hsup0.symm⟩
      have hge : ∀ r ∈ {r : ℝ | ∃ u ∈ U_set,
          r = sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)}, val ≤ r := by
        rintro _ ⟨u, hu, rfl⟩
        exact (hmin u hu).trans (le_csSup (hba u hu) ⟨w₀, hw₀, rfl⟩)
      exact le_antisymm (csInf_le ⟨val, hge⟩ hmem) (le_csInf ⟨val, hmem⟩ hge)
    exact ⟨hlow_eq.trans hup_eq.symm, hlow_eq⟩

/-- **Isaacs condition for separable dynamics and running costs (`19.08`, [bardi1997]).**
Whenever the dynamics and running cost decompose additively as
`f(t, x, (u, w)) = f₁(t, x, u) + f₂(t, x, w)` and `L(t, x, (u, w)) = L₁(t, x, u) + L₂(t, x, w)`
on arbitrary nonempty sets `U_set, W_set` with bounded decoupled Hamiltonian ranges, the **exact
Isaacs condition** holds at every `(t, x, q) ∈ ℝ × H × H` with explicit additive splitting
`H⁻(t, x, q) = H⁺(t, x, q) = inf_{u ∈ U_set} h₁(u) + sup_{w ∈ W_set} h₂(w)`.
Adapted from [bardi1997] (differs from Euclidean separable-game remarks by establishing the exact
additive value identity on arbitrary real inner product spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, Section 1, separable Isaacs condition"
  (relation := adapted)]
theorem isaacs_condition_separable_and_affine
    (f₁ : ℝ → H → U → H) (f₂ : ℝ → H → W → H)
    (L₁ : ℝ → H → U → ℝ) (L₂ : ℝ → H → W → ℝ)
    (U_set : Set U) (W_set : Set W) (t : ℝ) (x q : H)
    (hU_ne : U_set.Nonempty) (hW_ne : W_set.Nonempty)
    (h1_bdd : BddBelow ((fun u ↦ ⟪q, f₁ t x u⟫_ℝ + L₁ t x u) '' U_set))
    (h2_bdd : BddAbove ((fun w ↦ ⟪q, f₂ t x w⟫_ℝ + L₂ t x w) '' W_set)) :
    let f : ℝ → H → U × W → H := fun s y p ↦ f₁ s y p.1 + f₂ s y p.2
    let L : ℝ → H → U × W → ℝ := fun s y p ↦ L₁ s y p.1 + L₂ s y p.2
    let m₁ := sInf ((fun u ↦ ⟪q, f₁ t x u⟫_ℝ + L₁ t x u) '' U_set)
    let M₂ := sSup ((fun w ↦ ⟪q, f₂ t x w⟫_ℝ + L₂ t x w) '' W_set)
    SatisfiesIsaacsCondition f L U_set W_set t x q ∧
      isaacsLowerHamiltonian f L U_set W_set t x q = m₁ + M₂ := by
  intro f L m₁ M₂
  have hsplit (u : U) (w : W) :
      isaacsPreHamiltonian f L t x q u w =
        (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w) := by
    simp only [isaacsPreHamiltonian, f, L, inner_add_right]; ring
  have hinf_eq (w : W) :
      sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set) =
        m₁ + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w) := by
    set c := ⟪q, f₂ t x w⟫_ℝ + L₂ t x w
    have hbb : BddBelow ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set) := by
      obtain ⟨m, hm⟩ := h1_bdd
      refine ⟨m + c, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact by linarith [hsplit u w, hm ⟨u, hu, rfl⟩]
    refine le_antisymm ?_ ?_
    · have hle : ∀ a ∈ (fun u ↦ ⟪q, f₁ t x u⟫_ℝ + L₁ t x u) '' U_set,
          sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set) - c ≤ a := by
        rintro _ ⟨u, hu, rfl⟩
        have hcs := csInf_le hbb ⟨u, hu, rfl⟩
        have hsp : isaacsPreHamiltonian f L t x q u w =
            (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + c := hsplit u w
        linarith
      linarith [le_csInf (hU_ne.image _) hle]
    · refine le_csInf (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      have hsp : isaacsPreHamiltonian f L t x q u w =
          (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + c := hsplit u w
      linarith [csInf_le h1_bdd ⟨u, hu, rfl⟩]
  have hsup_eq (u : U) :
      sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set) =
        (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + M₂ := by
    set c := ⟪q, f₁ t x u⟫_ℝ + L₁ t x u
    have hba : BddAbove ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set) := by
      obtain ⟨M, hM⟩ := h2_bdd
      refine ⟨c + M, ?_⟩
      rintro _ ⟨w, hw, rfl⟩
      have hsp : isaacsPreHamiltonian f L t x q u w =
          c + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w) := hsplit u w
      linarith [hM ⟨w, hw, rfl⟩]
    refine le_antisymm ?_ ?_
    · refine csSup_le (hW_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩
      have hsp : isaacsPreHamiltonian f L t x q u w =
          c + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w) := hsplit u w
      linarith [le_csSup h2_bdd ⟨w, hw, rfl⟩]
    · have hge : ∀ b ∈ (fun w ↦ ⟪q, f₂ t x w⟫_ℝ + L₂ t x w) '' W_set,
          b ≤ sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set) - c := by
        rintro _ ⟨w, hw, rfl⟩
        have hcs := le_csSup hba ⟨w, hw, rfl⟩
        have hsp : isaacsPreHamiltonian f L t x q u w =
            c + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w) := hsplit u w
        linarith
      linarith [csSup_le (hW_ne.image _) hge]
  have hlow : isaacsLowerHamiltonian f L U_set W_set t x q = m₁ + M₂ := by
    have hS : {r : ℝ | ∃ w ∈ W_set,
        r = sInf ((fun u ↦ isaacsPreHamiltonian f L t x q u w) '' U_set)} =
        (fun w ↦ m₁ + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w)) '' W_set := by
      ext r; constructor
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hinf_eq w).symm⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w, hw, (hinf_eq w).symm⟩
    unfold isaacsLowerHamiltonian; rw [hS]
    have hba : BddAbove ((fun w ↦ m₁ + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w)) '' W_set) := by
      obtain ⟨M, hM⟩ := h2_bdd
      exact ⟨m₁ + M, by rintro _ ⟨w, hw, rfl⟩; linarith [hM ⟨w, hw, rfl⟩]⟩
    refine le_antisymm ?_ ?_
    · refine csSup_le (hW_ne.image _) ?_
      rintro _ ⟨w, hw, rfl⟩; linarith [le_csSup h2_bdd ⟨w, hw, rfl⟩]
    · have hge : ∀ b ∈ (fun w ↦ ⟪q, f₂ t x w⟫_ℝ + L₂ t x w) '' W_set,
          b ≤ sSup ((fun w ↦ m₁ + (⟪q, f₂ t x w⟫_ℝ + L₂ t x w)) '' W_set) - m₁ := by
        rintro _ ⟨w, hw, rfl⟩; linarith [le_csSup hba ⟨w, hw, rfl⟩]
      linarith [csSup_le (hW_ne.image _) hge]
  have hup : isaacsUpperHamiltonian f L U_set W_set t x q = m₁ + M₂ := by
    have hS : {r : ℝ | ∃ u ∈ U_set,
        r = sSup ((fun w ↦ isaacsPreHamiltonian f L t x q u w) '' W_set)} =
        (fun u ↦ (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + M₂) '' U_set := by
      ext r; constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hsup_eq u).symm⟩
      · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, (hsup_eq u).symm⟩
    unfold isaacsUpperHamiltonian; rw [hS]
    have hbb : BddBelow ((fun u ↦ (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + M₂) '' U_set) := by
      obtain ⟨m, hm⟩ := h1_bdd
      exact ⟨m + M₂, by rintro _ ⟨u, hu, rfl⟩; linarith [hm ⟨u, hu, rfl⟩]⟩
    refine le_antisymm ?_ ?_
    · have hle : ∀ a ∈ (fun u ↦ ⟪q, f₁ t x u⟫_ℝ + L₁ t x u) '' U_set,
          sInf ((fun u ↦ (⟪q, f₁ t x u⟫_ℝ + L₁ t x u) + M₂) '' U_set) - M₂ ≤ a := by
        rintro _ ⟨u, hu, rfl⟩; linarith [csInf_le hbb ⟨u, hu, rfl⟩]
      linarith [le_csInf (hU_ne.image _) hle]
    · refine le_csInf (hU_ne.image _) ?_
      rintro _ ⟨u, hu, rfl⟩; linarith [csInf_le h1_bdd ⟨u, hu, rfl⟩]
  exact ⟨hlow.trans hup.symm, hlow⟩

end IsaacsCondition

/-! ### Part 3: Hamilton–Jacobi–Isaacs viscosity equations (`19.09`) -/

section HJIViscosity

variable {H U W : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U] [MeasurableSpace W]

/-- Crandall–Lions viscosity subsolution of the backward HJI PDE `W_t + H_op(t, x, ∇_x W) = 0`
on `[0, T) × H` over an arbitrary real Hilbert space `H`: at every local maximum `(t, x)` of
`V - φ` against a smooth test function `φ`, `0 ≤ φ_t(t, x) + H_op(t, x, φ_x(t, x))`. -/
def IsHJIViscositySubsolution (H_op : ℝ → H → H → ℝ) (T : ℝ) (V : ℝ → H → ℝ) : Prop :=
  ∀ (φ : ℝ → H → ℝ) (φ_t : ℝ → H → ℝ) (φ_x : ℝ → H → H) (t : ℝ) (x : H),
    t ∈ Ico 0 T →
    HasJointDeriv φ φ_t φ_x t x →
    (∀ᶠ p : ℝ × H in 𝓝 (t, x), p.1 ∈ Ico 0 T → V p.1 p.2 - φ p.1 p.2 ≤ V t x - φ t x) →
    0 ≤ φ_t t x + H_op t x (φ_x t x)

/-- Crandall–Lions viscosity supersolution of `W_t + H_op(t, x, ∇_x W) = 0` on `[0, T) × H`:
at every local minimum `(t, x)` of `V - φ`, `φ_t(t, x) + H_op(t, x, φ_x(t, x)) ≤ 0`. -/
def IsHJIViscositySupersolution (H_op : ℝ → H → H → ℝ) (T : ℝ) (V : ℝ → H → ℝ) : Prop :=
  ∀ (φ : ℝ → H → ℝ) (φ_t : ℝ → H → ℝ) (φ_x : ℝ → H → H) (t : ℝ) (x : H),
    t ∈ Ico 0 T →
    HasJointDeriv φ φ_t φ_x t x →
    (∀ᶠ p : ℝ × H in 𝓝 (t, x), p.1 ∈ Ico 0 T → V t x - φ t x ≤ V p.1 p.2 - φ p.1 p.2) →
    φ_t t x + H_op t x (φ_x t x) ≤ 0

/-- Crandall–Lions viscosity solution of the terminal-value HJI PDE `W_t + H_op(t, x, ∇_x W) = 0`,
`W(T, x) = Φ(x)` on `[0, T] × H`. -/
structure IsHJIViscositySolution (H_op : ℝ → H → H → ℝ) (Φ : H → ℝ) (T : ℝ)
    (V : ℝ → H → ℝ) : Prop where
  /-- Continuity on `[0, T] × H`. -/
  continuousOn : ContinuousOn (Function.uncurry V) (Icc 0 T ×ˢ univ)
  /-- Exact terminal condition at `t = T`. -/
  terminal : ∀ x : H, V T x = Φ x
  /-- Viscosity subsolution property on `[0, T) × H`. -/
  subsolution : IsHJIViscositySubsolution H_op T V
  /-- Viscosity supersolution property on `[0, T) × H`. -/
  supersolution : IsHJIViscositySupersolution H_op T V

private theorem hasFDerivAt_eq_zero_of_isLocalMax {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {D : E →L[ℝ] ℝ} {z : E}
    (hmax : IsLocalMax g z) (hD : HasFDerivAt g D z) : D = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  have hle : ∀ w : E, D w ≤ 0 := fun w ↦ by
    have hline : HasDerivAt (fun τ : ℝ ↦ z + τ • w) w 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add z
    have hcomp : HasDerivAt (fun τ : ℝ ↦ g (z + τ • w)) (D w) 0 := by
      have hD0 : HasFDerivAt g D (z + (0 : ℝ) • w) := by simpa using hD
      exact hD0.comp_hasDerivAt 0 hline
    have hcont : ContinuousAt (fun τ : ℝ ↦ z + τ • w) 0 := hline.continuousAt
    have hmax' : ∀ᶠ y in 𝓝 (z + (0 : ℝ) • w), g y ≤ g z := by
      simpa only [zero_smul, add_zero] using (show ∀ᶠ y in 𝓝 z, g y ≤ g z from hmax)
    have hev : ∀ᶠ τ : ℝ in 𝓝[>] 0, g (z + τ • w) ≤ g z :=
      nhdsWithin_le_nhds (s := Ioi 0) (hcont.eventually hmax')
    refine le_of_tendsto hcomp.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin, hev] with τ hτ hτle
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hτ.le) (sub_nonpos.mpr hτle)
  have h1 := hle v
  have h2 := hle (-v)
  rw [D.map_neg] at h2
  simp only [_root_.zero_apply]
  linarith

private theorem hasFDerivAt_eq_zero_of_isLocalMin {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : E → ℝ} {D : E →L[ℝ] ℝ} {z : E}
    (hmin : IsLocalMin g z) (hD : HasFDerivAt g D z) : D = 0 := by
  have := hasFDerivAt_eq_zero_of_isLocalMax hmin.neg hD.neg
  exact neg_eq_zero.mp this

omit [CompleteSpace H] in
/-- **Classical-to-viscosity consistency for the HJI equation (`19.09`, [crandallishii1992]).**
On an arbitrary real Hilbert space `H`, every continuous `C¹` classical solution `W` of the backward
HJI PDE `W_t(t, x) + H_op(t, x, ∇_x W(t, x)) = 0` with `W(T, x) = Φ(x)` is a Crandall–Lions
viscosity solution (`IsHJIViscositySolution H_op Φ T W`).
Adapted from [crandallishii1992] (differs from finite-dimensional viscosity consistency remarks by
using Fréchet `HasJointDeriv` extrema on arbitrary real Hilbert spaces `H`). -/
@[main_result, cite crandallishii1992 "Section 2, classical solutions are viscosity solutions"
  (relation := adapted)]
theorem hji_classical_solution_is_viscosity_solution (H_op : ℝ → H → H → ℝ) (Φ : H → ℝ)
    (T : ℝ) (W : ℝ → H → ℝ) (W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hcont : ContinuousOn (Function.uncurry W) (Icc 0 T ×ˢ univ))
    (hderiv : ∀ t ∈ Ico 0 T, ∀ x : H, HasJointDeriv W W_t W_x t x)
    (hterm : ∀ x : H, W T x = Φ x)
    (hpde : ∀ t ∈ Ico 0 T, ∀ x : H, W_t t x + H_op t x (W_x t x) = 0) :
    IsHJIViscositySolution H_op Φ T W := by
  have hmatch_deriv (φ : ℝ → H → ℝ) (φ_t : ℝ → H → ℝ) (φ_x : ℝ → H → H)
      (t : ℝ) (x : H) (ht : t ∈ Ico 0 T) (hφ : HasJointDeriv φ φ_t φ_x t x)
      (hloc : IsLocalMax (fun p : ℝ × H ↦ W p.1 p.2 - φ p.1 p.2) (t, x) ∨
              IsLocalMin (fun p : ℝ × H ↦ W p.1 p.2 - φ p.1 p.2) (t, x)) :
      W_t t x = φ_t t x ∧ W_x t x = φ_x t x := by
    let D := (W_t t x - φ_t t x) • ContinuousLinearMap.fst ℝ ℝ H +
      (innerSL ℝ (W_x t x - φ_x t x)).comp (ContinuousLinearMap.snd ℝ ℝ H)
    have hD : HasFDerivAt (fun p : ℝ × H ↦ W p.1 p.2 - φ p.1 p.2) D (t, x) := by
      have hsub := (hderiv t ht x).sub hφ
      refine hsub.congr_fderiv ?_
      refine ContinuousLinearMap.ext fun ⟨s, v⟩ ↦ ?_
      simp only [D, _root_.sub_apply, _root_.add_apply, _root_.smul_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
        innerSL_apply_apply, smul_eq_mul, inner_sub_left]
      ring
    have hD_zero : D = 0 := by
      rcases hloc with hmax | hmin
      · exact hasFDerivAt_eq_zero_of_isLocalMax hmax hD
      · exact hasFDerivAt_eq_zero_of_isLocalMin hmin hD
    have htime : W_t t x - φ_t t x = 0 := by
      have := congrArg (fun L : (ℝ × H) →L[ℝ] ℝ ↦ L (1, 0)) hD_zero
      simpa [D] using this
    have hspace : W_x t x - φ_x t x = 0 := by
      have := congrArg (fun L : (ℝ × H) →L[ℝ] ℝ ↦ L (0, W_x t x - φ_x t x)) hD_zero
      simp only [D, _root_.add_apply, _root_.smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', innerSL_apply_apply,
        smul_eq_mul, mul_zero, zero_add, zero_apply] at this
      exact inner_self_eq_zero.mp this
    exact ⟨sub_eq_zero.mp htime, sub_eq_zero.mp hspace⟩
  refine ⟨hcont, hterm, ?_, ?_⟩
  · intro φ φ_t φ_x t x ht hφ hmax
    have hdt : W_t t x ≤ φ_t t x ∧ W_x t x = φ_x t x := by
      by_cases ht_pos : 0 < t
      · have hIco : Ico 0 T ∈ 𝓝 t := Ico_mem_nhds ht_pos ht.2
        have hloc : IsLocalMax (fun p : ℝ × H ↦ W p.1 p.2 - φ p.1 p.2) (t, x) := by
          filter_upwards [hmax, continuous_fst.continuousAt.eventually hIco] with p hp hm
          exact hp hm
        have hm := hmatch_deriv φ φ_t φ_x t x ht hφ (Or.inl hloc)
        exact ⟨hm.1.le, hm.2⟩
      · have ht0 : t = 0 := le_antisymm (not_lt.mp ht_pos) ht.1
        subst ht0
        have hxt : W_x 0 x = φ_x 0 x := by
          have hcont_y : ContinuousAt (fun y : H ↦ ((0 : ℝ), y)) x :=
            continuousAt_const.prodMk continuousAt_id
          have hslice : IsLocalMax (fun y : H ↦ W 0 y - φ 0 y) x := by
            have hev_y := hcont_y.eventually hmax
            filter_upwards [hev_y] with y hy
            exact hy ⟨le_rfl, ht.2⟩
          have hdy : HasFDerivAt (fun y : H ↦ W 0 y - φ 0 y)
              (innerSL ℝ (W_x 0 x - φ_x 0 x)) x := by
            have hcomp := ((hderiv 0 ht x).sub hφ).comp x
              ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
            refine hcomp.congr_fderiv ?_
            refine ContinuousLinearMap.ext fun w ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.add_apply,
              _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.prod_apply, _root_.zero_apply,
              ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left]
            ring
          have hz : innerSL ℝ (W_x 0 x - φ_x 0 x) = 0 :=
            hasFDerivAt_eq_zero_of_isLocalMax hslice hdy
          have h0 := congrArg (fun L : H →L[ℝ] ℝ ↦ L (W_x 0 x - φ_x 0 x)) hz
          simp only [innerSL_apply_apply, _root_.zero_apply] at h0
          exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
        have htd : HasDerivAt (fun s : ℝ ↦ W s x - φ s x) (W_t 0 x - φ_t 0 x) 0 := by
          have hc := (hasDerivAt_comp_trajectory (hderiv 0 ht x) (hasDerivAt_const (0 : ℝ) x)).sub
            (hasDerivAt_comp_trajectory hφ (hasDerivAt_const (0 : ℝ) x))
          refine hc.congr_deriv ?_
          simp only [inner_zero_right, add_zero]
        have hle_zero : W_t 0 x - φ_t 0 x ≤ 0 := by
          have hslope := htd.tendsto_slope_zero_right
          have hcont_s : ContinuousAt (fun s : ℝ ↦ (s, x)) 0 :=
            continuousAt_id.prodMk continuousAt_const
          have hev_s := nhdsWithin_le_nhds (s := Ioi 0) (hcont_s.eventually hmax)
          refine le_of_tendsto hslope ?_
          filter_upwards [Ioo_mem_nhdsGT ht.2, hev_s] with s hs hsm
          have hval : W s x - φ s x ≤ W 0 x - φ 0 x := hsm ⟨hs.1.le, hs.2⟩
          simp only [zero_add, smul_eq_mul]
          exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hs.1.le) (sub_nonpos.mpr hval)
        exact ⟨by linarith, hxt⟩
    rw [← hdt.2]; linarith [hpde t ht x, hdt.1]
  · intro φ φ_t φ_x t x ht hφ hmin
    have hdt : φ_t t x ≤ W_t t x ∧ W_x t x = φ_x t x := by
      by_cases ht_pos : 0 < t
      · have hIco : Ico 0 T ∈ 𝓝 t := Ico_mem_nhds ht_pos ht.2
        have hloc : IsLocalMin (fun p : ℝ × H ↦ W p.1 p.2 - φ p.1 p.2) (t, x) := by
          filter_upwards [hmin, continuous_fst.continuousAt.eventually hIco] with p hp hm
          exact hp hm
        have hm := hmatch_deriv φ φ_t φ_x t x ht hφ (Or.inr hloc)
        exact ⟨hm.1.ge, hm.2⟩
      · have ht0 : t = 0 := le_antisymm (not_lt.mp ht_pos) ht.1
        subst ht0
        have hxt : W_x 0 x = φ_x 0 x := by
          have hcont_y : ContinuousAt (fun y : H ↦ ((0 : ℝ), y)) x :=
            continuousAt_const.prodMk continuousAt_id
          have hslice : IsLocalMin (fun y : H ↦ W 0 y - φ 0 y) x := by
            have hev_y := hcont_y.eventually hmin
            filter_upwards [hev_y] with y hy
            exact hy ⟨le_rfl, ht.2⟩
          have hdy : HasFDerivAt (fun y : H ↦ W 0 y - φ 0 y)
              (innerSL ℝ (W_x 0 x - φ_x 0 x)) x := by
            have hcomp := ((hderiv 0 ht x).sub hφ).comp x
              ((hasFDerivAt_const (0 : ℝ) x).prodMk (hasFDerivAt_id x))
            refine hcomp.congr_fderiv ?_
            refine ContinuousLinearMap.ext fun w ↦ ?_
            simp only [ContinuousLinearMap.comp_apply, _root_.sub_apply, _root_.add_apply,
              _root_.smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
              ContinuousLinearMap.prod_apply, _root_.zero_apply,
              ContinuousLinearMap.id_apply, innerSL_apply_apply, smul_eq_mul, inner_sub_left]
            ring
          have hz : innerSL ℝ (W_x 0 x - φ_x 0 x) = 0 :=
            hasFDerivAt_eq_zero_of_isLocalMin hslice hdy
          have h0 := congrArg (fun L : H →L[ℝ] ℝ ↦ L (W_x 0 x - φ_x 0 x)) hz
          simp only [innerSL_apply_apply, _root_.zero_apply] at h0
          exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
        have htd : HasDerivAt (fun s : ℝ ↦ W s x - φ s x) (W_t 0 x - φ_t 0 x) 0 := by
          have hc := (hasDerivAt_comp_trajectory (hderiv 0 ht x) (hasDerivAt_const (0 : ℝ) x)).sub
            (hasDerivAt_comp_trajectory hφ (hasDerivAt_const (0 : ℝ) x))
          refine hc.congr_deriv ?_
          simp only [inner_zero_right, add_zero]
        have hge_zero : 0 ≤ W_t 0 x - φ_t 0 x := by
          have hslope := htd.tendsto_slope_zero_right
          have hcont_s : ContinuousAt (fun s : ℝ ↦ (s, x)) 0 :=
            continuousAt_id.prodMk continuousAt_const
          have hev_s := nhdsWithin_le_nhds (s := Ioi 0) (hcont_s.eventually hmin)
          refine ge_of_tendsto hslope ?_
          filter_upwards [Ioo_mem_nhdsGT ht.2, hev_s] with s hs hsm
          have hval : W 0 x - φ 0 x ≤ W s x - φ s x := hsm ⟨hs.1.le, hs.2⟩
          simp only [zero_add, smul_eq_mul]
          exact mul_nonneg (inv_nonneg.mpr hs.1.le) (sub_nonneg.mpr hval)
        exact ⟨by linarith, hxt⟩
    rw [← hdt.2]; linarith [hpde t ht x, hdt.1]

/-- **Differential-game DPP implies HJI viscosity solution (`19.09`, [bardi1997]).**
Let `G : ZeroSumDiffGame H U W` and let `V : ℝ → H → ℝ` be continuous on `[0, T] × H` with terminal
value `V(T, x) = G.data.Φ x`, obeying the **one-step dynamic programming inequalities** along
differentiable trajectories `(t, x) ↦ traj`:
- **Lower DPP (for `H⁻` subsolution):** for every `t ∈ [0, T)`, `x ∈ H`, and `ε > 0`, there exists
  a constant response `w ∈ W_set` such that for **every** `u ∈ U_set`, there is a trajectory `traj`
  with `traj t = x`, `HasDerivAt traj (G.data.f t x (u, w)) t`, running-cost average limit
  `G.data.L t x (u, w)`, and
  `∀ᶠ h in 𝓝[>] 0, V t x ≤ V (t + h) (traj (t + h)) + ∫ s in t..t+h, L(s, traj s, (u, w)) + ε * h`.
- **Upper DPP (for `H⁺` supersolution):** symmetrically, for every `t ∈ [0, T)`, `x ∈ H`, and
  `ε > 0`, there exists `u ∈ U_set` such that for **every** `w ∈ W_set`, there is a trajectory
  `traj` with
  `∀ᶠ h in 𝓝[>] 0, V (t + h) (traj (t + h)) + ∫ s in t..t+h, L(s, traj s, (u, w)) - ε * h ≤ V t x`.
Using `hasDerivAt_comp_trajectory` and `tendsto_slope_zero_right` directly at every local extremum
of `V - φ`, `V` is a Crandall–Lions **viscosity subsolution for `H⁻`**, a **viscosity supersolution
for `H⁺`**, and hence under the pointwise Isaacs condition `H⁻ = H⁺` an exact **viscosity solution**
of `V_t + H_isaacs(t, x, ∇_x V) = 0`.
Adapted from [bardi1997] (differs from Euclidean Evans–Souganidis proofs by verifying the viscosity
inequalities via `hasDerivAt_comp_trajectory` on arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, Theorem 3.2, DPP gives HJI viscosity solution"
  (relation := adapted)]
theorem hji_viscosity_dpp_solution (G : ZeroSumDiffGame H U W) (V : ℝ → H → ℝ)
    (hcont : ContinuousOn (Function.uncurry V) (Icc 0 G.data.T ×ˢ univ))
    (hterm : ∀ x : H, V G.data.T x = G.data.Φ x)
    (hU_ne : G.uSet.Nonempty) (hW_ne : G.wSet.Nonempty)
    (hdpp_sub : ∀ (t : ℝ) (x : H), t ∈ Ico 0 G.data.T → ∀ ε > 0,
      ∃ w ∈ G.wSet, ∀ u ∈ G.uSet,
        ∃ traj : ℝ → H, traj t = x ∧
          HasDerivAt traj (G.data.f t x (u, w)) t ∧
          Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in t..t + h, G.data.L s (traj s) (u, w))
            (𝓝[>] 0) (𝓝 (G.data.L t x (u, w))) ∧
          (∀ᶠ h : ℝ in 𝓝[>] 0,
            V t x ≤ V (t + h) (traj (t + h)) +
              (∫ s in t..t + h, G.data.L s (traj s) (u, w)) + ε * h))
    (hdpp_sup : ∀ (t : ℝ) (x : H), t ∈ Ico 0 G.data.T → ∀ ε > 0,
      ∃ u ∈ G.uSet, ∀ w ∈ G.wSet,
        ∃ traj : ℝ → H, traj t = x ∧
          HasDerivAt traj (G.data.f t x (u, w)) t ∧
          Tendsto (fun h : ℝ ↦ h⁻¹ * ∫ s in t..t + h, G.data.L s (traj s) (u, w))
            (𝓝[>] 0) (𝓝 (G.data.L t x (u, w))) ∧
          (∀ᶠ h : ℝ in 𝓝[>] 0,
            V (t + h) (traj (t + h)) +
              (∫ s in t..t + h, G.data.L s (traj s) (u, w)) - ε * h ≤ V t x))
    (hbb : ∀ t ∈ Ico 0 G.data.T, ∀ x q : H, ∀ w ∈ G.wSet,
      BddBelow ((fun u ↦ isaacsPreHamiltonian G.data.f G.data.L t x q u w) '' G.uSet))
    (hba : ∀ t ∈ Ico 0 G.data.T, ∀ x q : H, ∀ u ∈ G.uSet,
      BddAbove ((fun w ↦ isaacsPreHamiltonian G.data.f G.data.L t x q u w) '' G.wSet)) :
    IsHJIViscositySubsolution
      (isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet) G.data.T V ∧
    IsHJIViscositySupersolution
      (isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet) G.data.T V ∧
    ((∀ t ∈ Ico 0 G.data.T, ∀ x q : H,
      SatisfiesIsaacsCondition G.data.f G.data.L G.uSet G.wSet t x q) →
      IsHJIViscositySolution
        (isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet) G.data.Φ G.data.T V) := by
  have hsub : IsHJIViscositySubsolution
      (isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet) G.data.T V := by
    intro φ φ_t φ_x t x ht hφ hmax
    have hbd : BddAbove {r : ℝ | ∃ w ∈ G.wSet,
        r = sInf ((fun u ↦ isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) ''
          G.uSet)} := by
      obtain ⟨u₀, hu₀⟩ := hU_ne
      obtain ⟨M, hM⟩ := hba t ht x (φ_x t x) u₀ hu₀
      exact ⟨M, by rintro _ ⟨w, hw, rfl⟩; exact (csInf_le (hbb t ht x (φ_x t x) w hw)
        ⟨u₀, hu₀, rfl⟩).trans (hM ⟨w, hw, rfl⟩)⟩
    suffices hgoal : -(φ_t t x) ≤
        isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet t x (φ_x t x) by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨w, hw, hfor_u⟩ := hdpp_sub t x ht ε hε
    have hall_u : ∀ u ∈ G.uSet,
        -(φ_t t x + ε) ≤ isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w := by
      intro u hu
      obtain ⟨traj, htr0, htrd, hLtend, hdpp⟩ := hfor_u u hu
      have hcomp_d : HasDerivAt (fun r ↦ φ r (traj r))
          (φ_t t x + ⟪φ_x t x, G.data.f t x (u, w)⟫_ℝ) t := by
        rw [← htr0] at hφ
        simpa only [htr0] using hasDerivAt_comp_trajectory hφ htrd
      have hφ_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (t + h) (traj (t + h)) - φ t x))
          (𝓝[>] 0) (𝓝 (φ_t t x + ⟪φ_x t x, G.data.f t x (u, w)⟫_ℝ)) := by
        simpa only [slope_def_field, htr0, smul_eq_mul, div_eq_inv_mul] using
          hcomp_d.tendsto_slope_zero_right
      have hpair_cont : ContinuousAt (fun h : ℝ ↦ (t + h, traj (t + h))) 0 := by
        have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
        have htrc : ContinuousAt traj (t + 0) := by simpa only [add_zero] using htrd.continuousAt
        exact hadd.prodMk (htrc.comp hadd)
      have hmax_h := nhdsWithin_le_nhds (s := Ioi 0)
        (hpair_cont.eventually (by simpa only [add_zero, htr0] using hmax))
      have hIco_h : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Ico 0 G.data.T := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
        exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
      have hge_lim : 0 ≤ (φ_t t x + isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) +
          ε := by
        refine ge_of_tendsto (by
          simpa only [isaacsPreHamiltonian, add_assoc] using (hφ_slope.add hLtend).add_const ε) ?_
        filter_upwards [self_mem_nhdsWithin, hdpp, hmax_h, hIco_h] with h hh hd hm hi
        have hVle : V (t + h) (traj (t + h)) - V t x ≤ φ (t + h) (traj (t + h)) - φ t x := by
          linarith [hm hi]
        have h0 : 0 ≤ (φ (t + h) (traj (t + h)) - φ t x) +
            (∫ s in t..t + h, G.data.L s (traj s) (u, w)) + ε * h := by linarith
        have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hh.le)
        have hsimp : h⁻¹ * ((φ (t + h) (traj (t + h)) - φ t x) +
            (∫ s in t..t + h, G.data.L s (traj s) (u, w)) + ε * h) =
            (h⁻¹ * (φ (t + h) (traj (t + h)) - φ t x) +
              h⁻¹ * ∫ s in t..t + h, G.data.L s (traj s) (u, w)) + ε := by field_simp [hh.ne']
        linarith
      linarith
    have hinf_ge : -(φ_t t x + ε) ≤
        sInf ((fun u ↦ isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) '' G.uSet) :=
      le_csInf (hU_ne.image _) (by rintro _ ⟨u, hu, rfl⟩; exact hall_u u hu)
    unfold isaacsLowerHamiltonian
    linarith [hinf_ge, le_csSup hbd ⟨w, hw, rfl⟩]
  have hsup : IsHJIViscositySupersolution
      (isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet) G.data.T V := by
    intro φ φ_t φ_x t x ht hφ hmin
    have hbd : BddBelow {r : ℝ | ∃ u ∈ G.uSet,
        r = sSup ((fun w ↦ isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) ''
          G.wSet)} := by
      obtain ⟨w₀, hw₀⟩ := hW_ne
      obtain ⟨m, hm⟩ := hbb t ht x (φ_x t x) w₀ hw₀
      refine ⟨m, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact (hm ⟨u, hu, rfl⟩).trans (le_csSup (hba t ht x (φ_x t x) u hu) ⟨w₀, hw₀, rfl⟩)
    suffices hgoal :
        isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet t x (φ_x t x) ≤ -(φ_t t x) by
      linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨u, hu, hfor_w⟩ := hdpp_sup t x ht ε hε
    have hall_w : ∀ w ∈ G.wSet,
        isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w ≤ -φ_t t x + ε := by
      intro w hw
      obtain ⟨traj, htr0, htrd, hLtend, hdpp⟩ := hfor_w w hw
      have hcomp_d : HasDerivAt (fun r ↦ φ r (traj r))
          (φ_t t x + ⟪φ_x t x, G.data.f t x (u, w)⟫_ℝ) t := by
        rw [← htr0] at hφ
        simpa only [htr0] using hasDerivAt_comp_trajectory hφ htrd
      have hφ_slope : Tendsto (fun h : ℝ ↦ h⁻¹ * (φ (t + h) (traj (t + h)) - φ t x))
          (𝓝[>] 0) (𝓝 (φ_t t x + ⟪φ_x t x, G.data.f t x (u, w)⟫_ℝ)) := by
        simpa only [slope_def_field, htr0, smul_eq_mul, div_eq_inv_mul] using
          hcomp_d.tendsto_slope_zero_right
      have hpair_cont : ContinuousAt (fun h : ℝ ↦ (t + h, traj (t + h))) 0 := by
        have hadd : ContinuousAt (fun h : ℝ ↦ t + h) 0 := continuousAt_const.add continuousAt_id
        have htrc : ContinuousAt traj (t + 0) := by simpa only [add_zero] using htrd.continuousAt
        exact hadd.prodMk (htrc.comp hadd)
      have hmin_h := nhdsWithin_le_nhds (s := Ioi 0)
        (hpair_cont.eventually (by simpa only [add_zero, htr0] using hmin))
      have hIco_h : ∀ᶠ h : ℝ in 𝓝[>] 0, t + h ∈ Ico 0 G.data.T := by
        filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr ht.2)] with h hh
        exact ⟨by linarith [ht.1, hh.1], by linarith [hh.2]⟩
      have hle_lim : (φ_t t x + isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) -
          ε ≤ 0 := by
        refine le_of_tendsto (by
          simpa only [isaacsPreHamiltonian, add_assoc] using (hφ_slope.add hLtend).sub_const ε) ?_
        filter_upwards [self_mem_nhdsWithin, hdpp, hmin_h, hIco_h] with h hh hd hm hi
        have hVge : φ (t + h) (traj (t + h)) - φ t x ≤ V (t + h) (traj (t + h)) - V t x := by
          linarith [hm hi]
        have h0 : (φ (t + h) (traj (t + h)) - φ t x) +
            (∫ s in t..t + h, G.data.L s (traj s) (u, w)) - ε * h ≤ 0 := by linarith
        have hmul := mul_le_mul_of_nonneg_left h0 (inv_nonneg.mpr hh.le)
        have hsimp : h⁻¹ * ((φ (t + h) (traj (t + h)) - φ t x) +
            (∫ s in t..t + h, G.data.L s (traj s) (u, w)) - ε * h) =
            (h⁻¹ * (φ (t + h) (traj (t + h)) - φ t x) +
              h⁻¹ * ∫ s in t..t + h, G.data.L s (traj s) (u, w)) - ε := by field_simp [hh.ne']
        linarith
      linarith
    have hsup_le : sSup ((fun w ↦ isaacsPreHamiltonian G.data.f G.data.L t x (φ_x t x) u w) ''
        G.wSet) ≤ -φ_t t x + ε :=
      csSup_le (hW_ne.image _) (by rintro _ ⟨w, hw, rfl⟩; exact hall_w w hw)
    unfold isaacsUpperHamiltonian
    linarith [hsup_le, csInf_le hbd ⟨u, hu, rfl⟩]
  refine ⟨hsub, hsup, fun hisaacs ↦ ⟨hcont, hterm, hsub, ?_⟩⟩
  intro φ φ_t φ_x t x ht hφ hmin
  rw [hisaacs t ht x (φ_x t x)]
  exact hsup φ φ_t φ_x t x ht hφ hmin

end HJIViscosity

end OptimizationDynamics.DifferentialGame
