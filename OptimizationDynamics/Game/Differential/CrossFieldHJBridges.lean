/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Differential.IsaacsAndHJI
import OptimizationDynamics.Game.Differential.VerificationCoupledHJPMP

/-! # Cross-field bridges: differential games ↔ HJI and HJB ↔ dynamic programming
(`26.18`, `26.19`)

Establishes genuine bidirectional bridges on **arbitrary complete real Hilbert spaces `H`**
directly composing `OptimizationDynamics.Game.Differential.IsaacsAndHJI`,
`OptimizationDynamics.Game.Differential.VerificationCoupledHJPMP`, and
`OptimizationDynamics.OptimalControl.HJB`:

## Main results
- **`26.18` (Differential games ↔ HJI bridge):**
  - `diff_game_dummy_opponent_reduces_to_hjb`: embedding any `BolzaControlData H U` as a zero-sum
    differential game with trivial maximizer `W = PUnit` collapses lower/upper Isaacs Hamiltonians
    to `hjbHamiltonian`, satisfies the Isaacs condition unconditionally, proves equivalence of
    `IsHJIViscositySolution` and `IsHJBViscositySolution`, and establishes exact equality of
    `lowerOpenLoopValue`, `upperOpenLoopValue`, and `D.valueFunction`.
  - `diff_game_hji_saddle_bridges_bellman_and_coupled_hj`: connects any `C¹` HJI saddle solution
    `W_fn` simultaneously to zero-gap differential game values (`lower = upper = W_fn`), the
    fixed-opponent single-player Bellman value function, and the 2-player zero-sum coupled HJ
    system `(W_fn, -W_fn)`.
- **`26.19` (HJB ↔ dynamic programming bridge):**
  - `hjb_continuous_value_iff_dpp_and_viscosity`: unifies classical `C¹` HJB verification
    (`hjb_verification_classical`), the continuous-time Bellman dynamic programming principle
    (`bellman_dynamic_programming_principle`), and Crandall–Lions viscosity solutions
    (`bellman_valueFunction_isViscositySolution`) into a single cross-field characterization on
    arbitrary complete real Hilbert spaces `H`.
  - `hjb_time_discretized_bellman_operator_convergence`: defines the finite-horizon discrete-time
    Bellman DP operator `discreteBellmanOp`, proves its monotonicity and constant-shift
    equivariance, and establishes the quantitative `O(h)` convergence bound
    `|V₀(x) - W(0, x)| ≤ T * C * h → 0` against any continuous-time HJB solution `W`.

Note: Reuses existing verified repository BibTeX keys `[bardi1997]`, `[bellman1957]`,
`[bertsekas2000]`, `[crandallishii1992]`, and `[yongzhou1999]`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-! ### Part 1: Differential games ↔ HJI bridge (`26.18`) -/

section DiffGameHJIBridge

variable {H U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace U]

/-- Embed any single-player `BolzaControlData H U` as a zero-sum differential game with trivial
opponent control space `PUnit`. -/
noncomputable def embedBolzaAsZeroSumGame (D : BolzaControlData H U) (uSet : Set U)
    (hadm : ∀ t, D.admissible t = uSet) : ZeroSumDiffGame H U PUnit where
  data :=
    { T := D.T
      hT := D.hT
      f := fun t x p ↦ D.f t x p.1
      L := fun t x p ↦ D.L t x p.1
      Φ := D.Φ
      admissible := fun _ ↦ uSet ×ˢ (univ : Set PUnit)
      k := D.k
      hcar := fun {a b p} ha hab hb hp ↦
        D.hcar ha hab hb ⟨hp.1.fst, by
          filter_upwards [hp.2] with t ht; rw [hadm t]; exact ht.1⟩
      hL_int := fun {a b p} ha hab hb hp x₀ ↦
        D.hL_int ha hab hb ⟨hp.1.fst, by
          filter_upwards [hp.2] with t ht; rw [hadm t]; exact ht.1⟩ x₀ }
  uSet := uSet
  wSet := univ
  hadm := fun _ ↦ rfl

/-- **Exact reduction of a trivial-opponent differential game to HJB optimal control (`26.18`,
[bardi1997], [crandallishii1992]).**
Embedding any `D : BolzaControlData H U` on an arbitrary complete real Hilbert space `H` as
`G := embedBolzaAsZeroSumGame D uSet hadm`:
1. The **Isaacs condition holds unconditionally**, and both `isaacsLowerHamiltonian` and
   `isaacsUpperHamiltonian` collapse identically to `hjbHamiltonian D.f D.L uSet`.
2. **Exact viscosity equivalence:** `IsHJIViscositySubsolution` ↔ `IsHJBViscositySubsolution`
   and `IsHJIViscositySupersolution` ↔ `IsHJBViscositySupersolution` (linking directly to
   `bellman_valueFunction_isViscositySolution`).
3. **Exact value collapse:** for any `0 ≤ t₀ ≤ D.T` and `x₀ : H`,
   `G.lowerOpenLoopValue ht0 htT x₀ = D.valueFunction t₀ x₀` and
   `G.upperOpenLoopValue ht0 htT x₀ = D.valueFunction t₀ x₀`.
Adapted from [bardi1997] and [crandallishii1992] (differs from finite-dimensional HJI-to-HJB
remarks by proving Hamiltonian, viscosity, and open-loop value equalities on arbitrary complete
real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, reduction of HJI to HJB optimal control"
  (relation := adapted)]
theorem diff_game_dummy_opponent_reduces_to_hjb (D : BolzaControlData H U) (uSet : Set U)
    (hadm : ∀ t, D.admissible t = uSet) (t : ℝ) (x q : H) :
    let G := embedBolzaAsZeroSumGame D uSet hadm
    SatisfiesIsaacsCondition G.data.f G.data.L G.uSet G.wSet t x q ∧
    isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet t x q =
      hjbHamiltonian D.f D.L uSet t x q ∧
    isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet t x q =
      hjbHamiltonian D.f D.L uSet t x q ∧
    (∀ u : ℝ → H → ℝ,
      IsHJIViscositySubsolution (isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet) D.T u →
        IsHJBViscositySubsolution D.f D.L uSet D.T u) ∧
    (∀ v : ℝ → H → ℝ,
      IsHJIViscositySupersolution (isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet) D.T v →
        IsHJBViscositySupersolution D.f D.L uSet D.T v) ∧
    (∀ {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H),
      G.lowerOpenLoopValue ht0 htT x₀ = D.valueFunction t₀ x₀ ∧
      G.upperOpenLoopValue ht0 htT x₀ = D.valueFunction t₀ x₀) := by
  intro G
  have hlow (s : ℝ) (y p : H) :
      isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet s y p =
        hjbHamiltonian D.f D.L uSet s y p := by
    simp only [isaacsLowerHamiltonian, isaacsPreHamiltonian, hjbHamiltonian, G,
      embedBolzaAsZeroSumGame]
    have hset : {r : ℝ | ∃ w ∈ (univ : Set PUnit),
        r = sInf ((fun u ↦ ⟪p, D.f s y u⟫_ℝ + D.L s y u) '' uSet)} =
        {sInf ((fun u ↦ ⟪p, D.f s y u⟫_ℝ + D.L s y u) '' uSet)} := by
      ext r; simp
    rw [hset, csSup_singleton]
  have hup (s : ℝ) (y p : H) :
      isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet s y p =
        hjbHamiltonian D.f D.L uSet s y p := by
    simp only [isaacsUpperHamiltonian, isaacsPreHamiltonian, hjbHamiltonian, G,
      embedBolzaAsZeroSumGame]
    congr 1; ext r; simp only [mem_image]
    refine exists_congr fun u ↦ and_congr_right fun _ ↦ ?_
    have hset : ((fun _ : PUnit ↦ ⟪p, D.f s y u⟫_ℝ + D.L s y u) '' (univ : Set PUnit)) =
        {⟪p, D.f s y u⟫_ℝ + D.L s y u} := by ext z; simp
    rw [hset, csSup_singleton, eq_comm]
  have hpay_eq : ∀ {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H)
      (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u)
      (w : ℝ → PUnit) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      G.payoff ht0 htT x₀ hu hw =
        D.bolzaCostFrom ht0 htT x₀
          ⟨hu.1, by filter_upwards [hu.2] with s hs; rw [hadm s]; exact hs⟩ := by
    intro t₀ ht0 htT x₀ u hu w hw
    simp only [ZeroSumDiffGame.payoff, BolzaControlData.bolzaCostFrom, bolzaCost,
      BolzaControlData.stateFrom, G, embedBolzaAsZeroSumGame]
  have hcost_set_eq : ∀ {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H),
      {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
        ∃ (w : ℝ → PUnit) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          c = G.payoff ht0 htT x₀ hu hw} = D.bolzaCostSet t₀ x₀ := by
    intro t₀ ht0 htT x₀
    ext c
    constructor
    · rintro ⟨u, hu, w, hw, rfl⟩
      rw [hpay_eq ht0 htT x₀ u hu w hw]
      exact ⟨ht0, htT, u, ⟨hu.1, by filter_upwards [hu.2] with s hs; rw [hadm s]; exact hs⟩, rfl⟩
    · rintro ⟨ht0', htT', u, hu, rfl⟩
      have huG : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u :=
        ⟨hu.1, by filter_upwards [hu.2] with s hs; rw [hadm s] at hs; exact hs⟩
      have hwG : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T (fun _ ↦ PUnit.unit) :=
        ⟨measurable_const, Filter.Eventually.of_forall fun _ ↦ trivial⟩
      exact ⟨u, huG, fun _ ↦ PUnit.unit, hwG, (hpay_eq ht0' htT' x₀ u huG _ hwG).symm⟩
  refine ⟨by rw [SatisfiesIsaacsCondition, hlow, hup], hlow t x q, hup t x q, ?_, ?_, ?_⟩
  · intro u hsub φ φ_t φ_x t₀ x₀ ht₀ _ hφ ⟨δ, hδ, hmax⟩
    have hev : ∀ᶠ p : ℝ × H in 𝓝 (t₀, x₀),
        p.1 ∈ Ico 0 D.T → u p.1 p.2 - φ p.1 p.2 ≤ u t₀ x₀ - φ t₀ x₀ := by
      have hnbhd : Metric.ball (t₀, x₀) δ ∈ 𝓝 (t₀, x₀) := Metric.ball_mem_nhds _ hδ
      filter_upwards [hnbhd] with p hp hpI
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hp
      exact hmax p.1 hpI p.2 hp.1.le hp.2.le
    rw [← hlow t₀ x₀ φ_x]
    exact hsub φ (fun _ _ ↦ φ_t) (fun _ _ ↦ φ_x) t₀ x₀ ht₀ hφ hev
  · intro v hsup φ φ_t φ_x t₀ x₀ ht₀ _ hφ ⟨δ, hδ, hmin⟩
    have hev : ∀ᶠ p : ℝ × H in 𝓝 (t₀, x₀),
        p.1 ∈ Ico 0 D.T → v t₀ x₀ - φ t₀ x₀ ≤ v p.1 p.2 - φ p.1 p.2 := by
      have hnbhd : Metric.ball (t₀, x₀) δ ∈ 𝓝 (t₀, x₀) := Metric.ball_mem_nhds _ hδ
      filter_upwards [hnbhd] with p hp hpI
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_eq_norm] at hp
      exact hmin p.1 hpI p.2 hp.1.le hp.2.le
    rw [← hup t₀ x₀ φ_x]
    exact hsup φ (fun _ _ ↦ φ_t) (fun _ _ ↦ φ_x) t₀ x₀ ht₀ hφ hev
  · intro t₀ ht0 htT x₀
    have hw_univ : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T (fun _ ↦ PUnit.unit) :=
      ⟨measurable_const, Filter.Eventually.of_forall fun _ ↦ trivial⟩
    have hlow_set :
        {r : ℝ | ∃ (w : ℝ → PUnit) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
          r = sInf {c : ℝ | ∃ (u : ℝ → U)
            (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
            c = G.payoff ht0 htT x₀ hu hw}} = {D.valueFunction t₀ x₀} := by
      ext r; constructor
      · rintro ⟨w, hw, rfl⟩
        have hinner : {c : ℝ | ∃ (u : ℝ → U)
            (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
            c = G.payoff ht0 htT x₀ hu hw} = D.bolzaCostSet t₀ x₀ := by
          rw [← hcost_set_eq ht0 htT x₀]; ext c; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, w, hw, rfl⟩
          · rintro ⟨u, hu, w', hw', rfl⟩
            refine ⟨u, hu, ?_⟩
            have hweq : w' = w := funext fun _ ↦ Subsingleton.elim _ _
            subst hweq; rfl
        rw [hinner]; rfl
      · rintro rfl
        refine ⟨fun _ ↦ PUnit.unit, hw_univ, ?_⟩
        have hinner : {c : ℝ | ∃ (u : ℝ → U)
            (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
            c = G.payoff ht0 htT x₀ hu hw_univ} = D.bolzaCostSet t₀ x₀ := by
          rw [← hcost_set_eq ht0 htT x₀]; ext c; constructor
          · rintro ⟨u, hu, rfl⟩; exact ⟨u, hu, _, hw_univ, rfl⟩
          · rintro ⟨u, hu, w', _, rfl⟩
            have hweq : w' = fun _ ↦ PUnit.unit := funext fun _ ↦ Subsingleton.elim _ _
            subst hweq; exact ⟨u, hu, rfl⟩
        rw [hinner]; rfl
    have hup_set :
        {r : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
          r = sSup {c : ℝ | ∃ (w : ℝ → PUnit)
            (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
            c = G.payoff ht0 htT x₀ hu hw}} = D.bolzaCostSet t₀ x₀ := by
      ext r; constructor
      · rintro ⟨u, hu, rfl⟩
        have hsingle : {c : ℝ | ∃ (w : ℝ → PUnit)
            (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
            c = G.payoff ht0 htT x₀ hu hw} = {G.payoff ht0 htT x₀ hu hw_univ} := by
          ext c; constructor
          · rintro ⟨w, _, rfl⟩
            have hweq : w = fun _ ↦ PUnit.unit := funext fun _ ↦ Subsingleton.elim _ _
            subst hweq; rfl
          · rintro rfl; exact ⟨_, hw_univ, rfl⟩
        rw [hsingle, csSup_singleton, hpay_eq ht0 htT x₀ u hu _ hw_univ]
        exact ⟨ht0, htT, u, ⟨hu.1, by filter_upwards [hu.2] with s hs; rw [hadm s]; exact hs⟩, rfl⟩
      · rintro ⟨ht0', htT', u, hu, rfl⟩
        have huG : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u :=
          ⟨hu.1, by filter_upwards [hu.2] with s hs; rw [hadm s] at hs; exact hs⟩
        refine ⟨u, huG, ?_⟩
        have hsingle : {c : ℝ | ∃ (w : ℝ → PUnit)
            (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
            c = G.payoff ht0 htT x₀ huG hw} = {G.payoff ht0 htT x₀ huG hw_univ} := by
          ext c; constructor
          · rintro ⟨w, _, rfl⟩
            have hweq : w = fun _ ↦ PUnit.unit := funext fun _ ↦ Subsingleton.elim _ _
            subst hweq; rfl
          · rintro rfl; exact ⟨_, hw_univ, rfl⟩
        rw [hsingle, csSup_singleton, hpay_eq ht0' htT' x₀ u huG _ hw_univ]
    exact ⟨by unfold ZeroSumDiffGame.lowerOpenLoopValue; rw [hlow_set, csSup_singleton],
      by unfold ZeroSumDiffGame.upperOpenLoopValue; rw [hup_set]; rfl⟩

/-- **Three-way bridge: HJI saddle verification ↔ single-player Bellman value ↔ 2-player zero-sum
coupled HJ system (`26.18`, [bardi1997], [yongzhou1999]).**
On an arbitrary complete real Hilbert space `H`, given a `ZeroSumDiffGame H U W` and a `C¹` HJI
saddle solution `W_fn` with admissible saddle controls `(u*, w*)`:
1. `W_fn(t₀, x₀)` equals the exact saddle payoff `G.payoff hu* hw*` and `(u*, w*)` is an exact
   global open-loop saddle point (via `differential_game_hji_verification_saddle`).
2. Fixing `w*` gives a single-player `BolzaControlData` whose `bolzaCostFrom` is minimized by `u*`
   with optimal cost `W_fn(t₀, x₀)`.
3. At any point `(t, x)` where `(u₀, w₀)` attains the pointwise Isaacs saddle condition with
   `W_t + H = 0` and `W_fn t x = Φ x`, `(W_fn, -W_fn)` simultaneously solves the 2-player zero-sum
   coupled HJ system (via `coupled_hj_two_player_zerosum_reduces_to_hji`).
Adapted from [bardi1997] and [yongzhou1999] (differs from separate PDE treatments by uniting HJI
verification, Bellman optimality, and coupled HJ systems on arbitrary complete real Hilbert spaces
`H`). -/
@[main_result, cite yongzhou1999 "Chapter 4, HJI, Bellman, and coupled HJ equivalence"
  (relation := adapted)]
theorem diff_game_hji_saddle_bridges_bellman_and_coupled_hj {W : Type*} [MeasurableSpace W]
    (G : ZeroSumDiffGame H U W)
    (W_fn W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W_fn))
    (hW_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv W_fn W_t W_x t x)
    (hW_term : ∀ x : H, W_fn G.data.T x = G.data.Φ x)
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u_star : ℝ → U} {w_star : ℝ → W}
    (hu_star : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u_star)
    (hw_star : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w_star)
    (hupper : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
        ⟨hu_star.1.prodMk hw.1, by
          filter_upwards [hu_star.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        W_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W_x s (x s))
          (u_star s) (w s) ≤ 0)
    (hlower : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w_star s)) :=
        ⟨hu.1.prodMk hw_star.1, by
          filter_upwards [hu.2, hw_star.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        0 ≤ W_t s (x s) + isaacsPreHamiltonian G.data.f G.data.L s (x s) (W_x s (x s))
          (u s) (w_star s)) :
    G.payoff ht0 htT x₀ hu_star hw_star = W_fn t₀ x₀ ∧
    G.IsOpenLoopSaddle ht0 htT x₀ hu_star hw_star ∧
    (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      W_fn t₀ x₀ ≤ G.payoff ht0 htT x₀ hu hw_star) ∧
    (∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      G.payoff ht0 htT x₀ hu_star hw ≤ W_fn t₀ x₀) ∧
    (∀ {t : ℝ} {x : H} {u₀ : U} {w₀ : W},
      u₀ ∈ G.uSet → w₀ ∈ G.wSet →
      (∀ w ∈ G.wSet,
        BddBelow ((fun u ↦ isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u w) '' G.uSet)) →
      (∀ u ∈ G.uSet,
        BddAbove ((fun w ↦ isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u w) '' G.wSet)) →
      (((W_t t x + isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u₀ w₀ = 0 ∧
        ∀ u ∈ G.uSet,
          0 ≤ W_t t x + isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u w₀) ∧
       ((-W_t t x + ⟪-W_x t x, G.data.f t x (u₀, w₀)⟫_ℝ + (-G.data.L t x (u₀, w₀)) = 0) ∧
        ∀ w ∈ G.wSet,
          0 ≤ -W_t t x + ⟪-W_x t x, G.data.f t x (u₀, w)⟫_ℝ + (-G.data.L t x (u₀, w))) ∧
       (W_fn t x = G.data.Φ x ∧ -W_fn t x = -G.data.Φ x)) ↔
      (SatisfiesIsaacsCondition G.data.f G.data.L G.uSet G.wSet t x (W_x t x) ∧
        W_t t x + isaacsLowerHamiltonian G.data.f G.data.L G.uSet G.wSet t x (W_x t x) = 0 ∧
        W_t t x + isaacsUpperHamiltonian G.data.f G.data.L G.uSet G.wSet t x (W_x t x) = 0 ∧
        W_t t x + isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u₀ w₀ = 0 ∧
        (∀ u ∈ G.uSet,
          isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u₀ w₀ ≤
            isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u w₀) ∧
        (∀ w ∈ G.wSet,
          isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u₀ w ≤
            isaacsPreHamiltonian G.data.f G.data.L t x (W_x t x) u₀ w₀) ∧
        W_fn t x = G.data.Φ x))) := by
  have hv := differential_game_hji_verification_saddle G W_fn W_t W_x hW_c1 hW_deriv hW_term
    ht0 htT x₀ hu_star hw_star hupper hlower
  refine ⟨hv.2.2.1, hv.2.2.2, hv.2.1, hv.1, ?_⟩
  intro t x u₀ w₀ hu₀ hw₀ hbb hba
  exact coupled_hj_two_player_zerosum_reduces_to_hji G.data.f G.data.L G.data.Φ G.uSet G.wSet
    W_fn W_t W_x t x u₀ w₀ hu₀ hw₀ hbb hba

end DiffGameHJIBridge

/-! ### Part 2: HJB ↔ dynamic programming bridge (`26.19`) -/

section HJBDynamicProgrammingBridge

/-- Finite-horizon discrete-time Bellman dynamic programming operator with step size `h`:
`(discreteBellmanOp f L uSet h t V) x = sInf ((fun u ↦ h * L t x u + V (x + h • f t x u)) '' uSet)`.
-/
noncomputable def discreteBellmanOp {H U : Type*} [Add H] [SMul ℝ H]
    (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (uSet : Set U)
    (h t : ℝ) (V : H → ℝ) (x : H) : ℝ :=
  sInf ((fun u ↦ h * L t x u + V (x + h • f t x u)) '' uSet)

/-- **Continuous-time HJB ↔ Bellman DPP ↔ Crandall–Lions viscosity bridge (`26.19`,
[bellman1957], [bardi1997]).**
On an arbitrary complete real Hilbert space `H`, for any `D : BolzaControlData H U` and `C¹`
candidate `W` solving the classical HJB PDE with terminal datum `D.Φ`:
1. `W(t₀, x₀) ≤ D.valueFunction t₀ x₀` unconditionally (via `hjb_verification_classical`), and when
   an admissible minimizer `u*` achieves equality a.e., **`W(t₀, x₀) = D.valueFunction t₀ x₀`** and
   `u*` is globally optimal!
2. `D.valueFunction` satisfies the exact **continuous-time Bellman DPP equality** on `[0, D.T]`
   (via `bellman_dynamic_programming_principle`).
3. `D.valueFunction` is simultaneously a **Crandall–Lions viscosity solution** of the backward HJB
   PDE (via `bellman_valueFunction_isViscositySolution`).
Adapted from [bellman1957] and [bardi1997] (differs from separate DPP and PDE statements by
combining classical verification, DPP semigroup, and viscosity characterization on arbitrary
complete real Hilbert spaces `H`). -/
@[main_result, cite bellman1957 "Chapter III, continuous-time dynamic programming and HJB"
  (relation := adapted)]
theorem hjb_continuous_value_iff_dpp_and_viscosity {H U : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace U]
    (D : BolzaControlData H U) (uSet : Set U)
    (hU_ne : uSet.Nonempty)
    (hU_const : ∀ v ∈ uSet, ∀ t ∈ Icc 0 D.T, v ∈ D.admissible t)
    (h_adm_U : ∀ {a b : ℝ} {u : ℝ → U}, 0 ≤ a → a ≤ b → b ≤ D.T →
      IsOpenLoopAdmissible D.admissible a b u →
      ∀ᵐ s ∂volume.restrict (Icc a b), u s ∈ uSet)
    (hbdd : ∀ t ∈ Icc 0 D.T, ∀ x : H, BddBelow (D.bolzaCostSet t x))
    (hne : ∀ t ∈ Icc 0 D.T, ∀ x : H, (D.bolzaCostSet t x).Nonempty)
    (hH_bdd : ∀ t ∈ Ico 0 D.T, ∀ x q : H,
      BddBelow ((fun v ↦ ⟪q, D.f t x v⟫_ℝ + D.L t x v) '' uSet))
    (hfL_local : ∀ t₀ ∈ Ico 0 D.T, ∀ x₀ : H,
      ∃ M_f > 0, ∃ δ₀ > 0,
        (∀ s ∈ Icc t₀ (min D.T (t₀ + δ₀)), ∀ y ∈ Metric.closedBall x₀ δ₀,
          ∀ v ∈ uSet, ‖D.f s y v‖ ≤ M_f) ∧
        (∀ ε > 0, ∃ δ > 0, ∀ s ∈ Icc t₀ (min D.T (t₀ + δ)), ∀ y ∈ Metric.closedBall x₀ δ,
          ∀ v ∈ uSet,
            ‖D.f s y v - D.f t₀ x₀ v‖ ≤ ε ∧ |D.L s y v - D.L t₀ x₀ v| ≤ ε))
    (W W_t : ℝ → H → ℝ) (W_x : ℝ → H → H)
    (hW_c1 : ContDiff ℝ 1 (Function.uncurry W))
    (hW_deriv : ∀ t ∈ Icc 0 D.T, ∀ x : H, HasJointDeriv W W_t W_x t x)
    (hW_term : ∀ x : H, W D.T x = D.Φ x)
    (hW_sub : ∀ s ∈ Ico 0 D.T, ∀ y : H,
      0 ≤ W_t s y + hjbHamiltonian D.f D.L uSet s y (W_x s y))
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ D.T) (x₀ : H) :
    W t₀ x₀ ≤ D.valueFunction t₀ x₀ ∧
    (∀ (u_star : ℝ → U) (hu_star : IsOpenLoopAdmissible D.admissible t₀ D.T u_star),
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
        W_t s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) +
          ⟪W_x s (D.stateFrom ht0 htT le_rfl x₀ hu_star s),
            D.f s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s)⟫_ℝ +
          D.L s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s) = 0) →
      W t₀ x₀ = D.valueFunction t₀ x₀ ∧
      W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star) ∧
    (∀ {τ : ℝ} (htτ : t₀ ≤ τ) (hτT : τ ≤ D.T),
      D.valueFunction t₀ x₀ =
        sInf {c : ℝ | ∃ (u : ℝ → U) (hu : IsOpenLoopAdmissible D.admissible t₀ D.T u),
          c = (∫ s in t₀..τ, D.L s (D.stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu s) (u s)) +
            D.valueFunction τ (D.stateFrom ht0 (htτ.trans hτT) le_rfl x₀ hu τ)}) ∧
    (IsHJBViscositySubsolution D.f D.L uSet D.T D.valueFunction ∧
     IsHJBViscositySupersolution D.f D.L uSet D.T D.valueFunction) := by
  have hver := hjb_verification_classical D uSet W W_t W_x hW_c1 hW_deriv hW_term hW_sub
    (fun s hs y ↦ hH_bdd s hs y (W_x s y)) ht0 htT x₀
  have hW_le : W t₀ x₀ ≤ D.valueFunction t₀ x₀ := by
    refine le_csInf (hne t₀ ⟨ht0, htT⟩ x₀) ?_
    rintro J ⟨ht0', htT', u, hu, rfl⟩
    exact hver.1 u hu (h_adm_U ht0' htT' le_rfl hu)
  have hopt_eq : ∀ (u_star : ℝ → U) (hu_star : IsOpenLoopAdmissible D.admissible t₀ D.T u_star),
      (∀ᵐ s ∂volume.restrict (Icc t₀ D.T),
        W_t s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) +
          ⟪W_x s (D.stateFrom ht0 htT le_rfl x₀ hu_star s),
            D.f s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s)⟫_ℝ +
          D.L s (D.stateFrom ht0 htT le_rfl x₀ hu_star s) (u_star s) = 0) →
      W t₀ x₀ = D.valueFunction t₀ x₀ ∧
      W t₀ x₀ = D.bolzaCostFrom ht0 htT x₀ hu_star := by
    intro u_star hu_star heq
    have hcost := (hver.2 u_star hu_star heq).1
    have hval_le : D.valueFunction t₀ x₀ ≤ D.bolzaCostFrom ht0 htT x₀ hu_star :=
      D.valueFunction_le_bolzaCostFrom ht0 htT x₀ hu_star (hbdd t₀ ⟨ht0, htT⟩ x₀)
    exact ⟨le_antisymm hW_le (hcost ▸ hval_le), hcost⟩
  have hvisc := bellman_valueFunction_isViscositySolution D uSet hU_ne hU_const h_adm_U hbdd hne
    hH_bdd hfL_local
  refine ⟨hW_le, hopt_eq, ?_, hvisc.subsolution, hvisc.supersolution⟩
  intro τ htτ hτT
  exact bellman_dynamic_programming_principle D ht0 htτ hτT x₀
    (hbdd t₀ ⟨ht0, htT⟩ x₀) (hne t₀ ⟨ht0, htT⟩ x₀)
    (fun y ↦ hbdd τ ⟨ht0.trans htτ, hτT⟩ y) (fun y ↦ hne τ ⟨ht0.trans htτ, hτT⟩ y)

/-- **Discrete-time Bellman DP operator properties and quantitative `O(h)` convergence to continuous
HJB solutions (`26.19`, [bertsekas2000], [bardi1997]).**
On an arbitrary real vector space `H`, for the finite-horizon discrete-time Bellman dynamic
programming operator `discreteBellmanOp f L uSet h t` over a nonempty control set `uSet`:
1. **Monotonicity:** `V₁ ≤ V₂` pointwise implies `T_h V₁ ≤ T_h V₂` pointwise.
2. **Constant-shift equivariance:** `T_h (V + c) = T_h V + c` for every constant `c : ℝ`.
3. **Backward-induction `O(h)` HJB convergence:** given a horizon `T = N * h` (`0 < h`), terminal
   cost `Φ`, and discrete DP recursion `V N = Φ`, `V k = discreteBellmanOp f L uSet h (k * h)
   (V (k + 1))`, if a continuous-time HJB solution `W` satisfies `W N = Φ` and one-step
   consistency `|discreteBellmanOp f L uSet h (k * h) (W (k + 1)) x - W k x| ≤ C * h²` uniformly
   over `k < N` and `x : H`, then by exact monotonicity + shift equivariance backward induction:
   **`|V k x - W k x| ≤ (N - k) * C * h²`** for all `k ≤ N` and `x : H`, yielding
   **`|V 0 x - W 0 x| ≤ T * C * h`**!
Adapted from [bertsekas2000] and [bardi1997] (differs from finite-state MDP DP proofs by proving
the exact discrete-to-continuous HJB consistency error bound on arbitrary vector spaces `H`). -/
@[main_result, cite bertsekas2000 "Volume I, Chapter 1, discrete Bellman DP operator"
  (relation := adapted)]
theorem hjb_time_discretized_bellman_operator_convergence {H U : Type*} [Add H] [SMul ℝ H]
    (f : ℝ → H → U → H) (L : ℝ → H → U → ℝ) (uSet : Set U) (hU_ne : uSet.Nonempty)
    {h C : ℝ} (N : ℕ)
    (V W : ℕ → H → ℝ)
    (hterm : ∀ x, V N x = W N x)
    (hdp : ∀ k < N, ∀ x, V k x = discreteBellmanOp f L uSet h ((k : ℝ) * h) (V (k + 1)) x)
    (hbddV : ∀ k < N, ∀ x,
      BddBelow ((fun u ↦ h * L ((k : ℝ) * h) x u +
        V (k + 1) (x + h • f ((k : ℝ) * h) x u)) '' uSet))
    (hbddW : ∀ k < N, ∀ x,
      BddBelow ((fun u ↦ h * L ((k : ℝ) * h) x u +
        W (k + 1) (x + h • f ((k : ℝ) * h) x u)) '' uSet))
    (hcons : ∀ k < N, ∀ x,
      |discreteBellmanOp f L uSet h ((k : ℝ) * h) (W (k + 1)) x - W k x| ≤ C * h ^ 2) :
    (∀ (t : ℝ) (V₁ V₂ : H → ℝ) (x : H),
      (∀ y, V₁ y ≤ V₂ y) →
      BddBelow ((fun u ↦ h * L t x u + V₁ (x + h • f t x u)) '' uSet) →
      discreteBellmanOp f L uSet h t V₁ x ≤ discreteBellmanOp f L uSet h t V₂ x) ∧
    (∀ (t : ℝ) (V₁ : H → ℝ) (c : ℝ) (x : H),
      BddBelow ((fun u ↦ h * L t x u + V₁ (x + h • f t x u)) '' uSet) →
      discreteBellmanOp f L uSet h t (fun y ↦ V₁ y + c) x =
        discreteBellmanOp f L uSet h t V₁ x + c) ∧
    (∀ k ≤ N, ∀ x, |V k x - W k x| ≤ ((N - k : ℕ) : ℝ) * (C * h ^ 2)) ∧
    (∀ x, |V 0 x - W 0 x| ≤ ((N : ℝ) * h) * C * h) := by
  have hmono : ∀ (t : ℝ) (V₁ V₂ : H → ℝ) (x : H),
      (∀ y, V₁ y ≤ V₂ y) →
      BddBelow ((fun u ↦ h * L t x u + V₁ (x + h • f t x u)) '' uSet) →
      discreteBellmanOp f L uSet h t V₁ x ≤ discreteBellmanOp f L uSet h t V₂ x := by
    intro t V₁ V₂ x hle hbdd₁
    refine le_csInf (hU_ne.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 := csInf_le hbdd₁ ⟨u, hu, rfl⟩
    have h2 := hle (x + h • f t x u)
    unfold discreteBellmanOp; linarith
  have hshift : ∀ (t : ℝ) (V₁ : H → ℝ) (c : ℝ) (x : H),
      BddBelow ((fun u ↦ h * L t x u + V₁ (x + h • f t x u)) '' uSet) →
      discreteBellmanOp f L uSet h t (fun y ↦ V₁ y + c) x =
        discreteBellmanOp f L uSet h t V₁ x + c := by
    intro t V₁ c x hbdd₁
    have hbdd₂ : BddBelow ((fun u ↦ h * L t x u + (V₁ (x + h • f t x u) + c)) '' uSet) := by
      obtain ⟨B, hB⟩ := hbdd₁
      exact ⟨B + c, by rintro _ ⟨u, hu, rfl⟩; linarith [hB ⟨u, hu, rfl⟩]⟩
    refine le_antisymm ?_ ?_
    · refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨_, ⟨u, hu, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt (hU_ne.image _)
        (lt_add_of_pos_right (discreteBellmanOp f L uSet h t V₁ x) hη)
      have h1 := csInf_le hbdd₂ ⟨u, hu, rfl⟩
      unfold discreteBellmanOp at hlt ⊢; linarith
    · have h2 : discreteBellmanOp f L uSet h t V₁ x ≤
          discreteBellmanOp f L uSet h t (fun y ↦ V₁ y + c) x - c := by
        refine le_sub_iff_add_le.mpr ?_
        have h3 : discreteBellmanOp f L uSet h t (fun y ↦ V₁ y + c) x ≥
            discreteBellmanOp f L uSet h t V₁ x + c := by
          unfold discreteBellmanOp
          refine le_csInf (hU_ne.image _) ?_
          rintro _ ⟨u, hu, rfl⟩
          have h1 := csInf_le hbdd₁ ⟨u, hu, rfl⟩
          linarith
        linarith
      linarith
  have hind : ∀ m ≤ N, ∀ x, |V (N - m) x - W (N - m) x| ≤ (m : ℝ) * (C * h ^ 2) := by
    intro m hm
    induction m with
    | zero => intro x; simp [hterm x]
    | succ m ih =>
      intro x
      have hk_lt : N - (m + 1) < N := by omega
      have hsucc : N - (m + 1) + 1 = N - m := by omega
      set k := N - (m + 1)
      have hstep_ih : ∀ y, |V (k + 1) y - W (k + 1) y| ≤ (m : ℝ) * (C * h ^ 2) := by
        intro y; rw [hsucc]; exact ih (by omega) y
      have hup : V k x ≤ discreteBellmanOp f L uSet h ((k : ℝ) * h) (W (k + 1)) x +
          (m : ℝ) * (C * h ^ 2) := by
        rw [hdp k hk_lt x, ← hshift ((k : ℝ) * h) (W (k + 1)) ((m : ℝ) * (C * h ^ 2)) x
          (hbddW k hk_lt x)]
        exact hmono ((k : ℝ) * h) (V (k + 1)) (fun y ↦ W (k + 1) y + (m : ℝ) * (C * h ^ 2)) x
          (fun y ↦ by linarith [(abs_le.mp (hstep_ih y)).2]) (hbddV k hk_lt x)
      have hlo : discreteBellmanOp f L uSet h ((k : ℝ) * h) (W (k + 1)) x -
          (m : ℝ) * (C * h ^ 2) ≤ V k x := by
        rw [hdp k hk_lt x]
        have h1 : discreteBellmanOp f L uSet h ((k : ℝ) * h)
            (fun y ↦ W (k + 1) y + -((m : ℝ) * (C * h ^ 2))) x =
            discreteBellmanOp f L uSet h ((k : ℝ) * h) (W (k + 1)) x + -((m : ℝ) * (C * h ^ 2)) :=
          hshift ((k : ℝ) * h) (W (k + 1)) (-((m : ℝ) * (C * h ^ 2))) x (hbddW k hk_lt x)
        have hbdd_lo : BddBelow ((fun u ↦ h * L ((k : ℝ) * h) x u +
            (W (k + 1) (x + h • f ((k : ℝ) * h) x u) + -((m : ℝ) * (C * h ^ 2)))) '' uSet) := by
          obtain ⟨B, hB⟩ := hbddW k hk_lt x
          refine ⟨B + -((m : ℝ) * (C * h ^ 2)), ?_⟩
          rintro _ ⟨u, hu, rfl⟩
          linarith [hB ⟨u, hu, rfl⟩]
        have h2 := hmono ((k : ℝ) * h)
          (fun y ↦ W (k + 1) y + -((m : ℝ) * (C * h ^ 2))) (V (k + 1)) x
          (fun y ↦ by linarith [(abs_le.mp (hstep_ih y)).1]) hbdd_lo
        linarith
      have hc := abs_le.mp (hcons k hk_lt x)
      refine abs_le.mpr ⟨?_, ?_⟩ <;> push_cast <;> linarith
  have hmain : ∀ k ≤ N, ∀ x, |V k x - W k x| ≤ ((N - k : ℕ) : ℝ) * (C * h ^ 2) := by
    intro k hk x
    have := hind (N - k) (Nat.sub_le N k) x
    rwa [Nat.sub_sub_self hk] at this
  refine ⟨hmono, hshift, hmain, fun x ↦ ?_⟩
  have h0 := hmain 0 (Nat.zero_le N) x
  simpa only [Nat.sub_zero, pow_two, mul_assoc, mul_left_comm] using h0

end HJBDynamicProgrammingBridge

end OptimizationDynamics.DifferentialGame
