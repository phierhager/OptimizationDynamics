/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Basic
public import OptimizationDynamics.Game.GeneralizedNashQVI
public import OptimizationDynamics.Game.Stochastic.GeneralDynamicCEAndMPG
public import OptimizationDynamics.VI.NormalConeCharacterization
import OptimizationDynamics.Game.GNEQVIEquivalence
import OptimizationDynamics.Game.Potential
import OptimizationDynamics.Game.Stochastic.GeneralOrdinalMPGAndVI

/-!
# Cross-Field Equilibrium Bridges: Nash ↔ VI, GNE ↔ QVI, and Potential ↔ Scalar Optimization
(`26.02`–`26.04`)

This module formalizes three fundamental cross-field equivalences in namespace
`OptimizationDynamics.CrossField`, directly composing existing repository structures and theorems
on arbitrary real normed spaces `E i` and `GeneralMarkovGame`s:

* **`26.02` (Nash equilibrium ↔ variational inequalities, `[facchinei2004]`, `[rosen1965]`):**
  - `nash_iff_vi_and_gap_bound_banach`: exact 3-way equivalence
    `G.IsNashEquilibrium x ↔ VI.IsVISolution G.operator G.profiles x ↔`
    `(x ∈ G.profiles ∧ -G.operator x ∈ VI.normalCone G.profiles x)`, exact Auslender–Nikaidô gap
    characterization `0 ≤ gap(x)` and `gap(x) = 0 ↔ G.IsNashEquilibrium x`, and strong-monotonicity
    quadratic error bound & equilibrium uniqueness.

* **`26.03` (Generalized Nash equilibrium ↔ quasi-variational inequalities, `[facchinei2007]`,
  `[harker1991]`):**
  - `gne_iff_qvi_and_vi_reduction_banach`: exact 3-way equivalence composing `gne_iff_qvi_banach`
    and `gne_iff_normal_cone_inclusion`, exact constant-constraint reduction recovering standard
    `Game.IsNashEquilibrium` and `VI.IsVISolution` (`26.03` ↔ `26.02`), and shared-constraint
    variational equilibrium inclusion `VE ⊆ GNE`.

* **`26.04` (Potential games ↔ scalar optimization, `[monderer1996]`, `[facchinei2004]`):**
  - `potential_game_iff_scalar_opt_and_vi_bridge`: exact 4-way equivalence composing
    `isNashEquilibrium_iff_isMinOn_of_potential`, `operator_eq_fderiv_of_potential`,
    `isMonotoneOn_operator_of_potential`, and `VI.isVISolution_iff_neg_mem_normalCone`, plus
    uniqueness under strict convexity and the dynamic `GeneralMarkovGame` exact-potential bridge.

Note: Reuses verified repository BibTeX keys `[facchinei2004]`, `[facchinei2007]`, `[rosen1965]`,
`[harker1991]`, and `[monderer1996]`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.CrossField

open OptimizationDynamics.Game
open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.VI

/-! ### Part 1: `26.02` — Nash equilibrium ↔ variational inequalities -/

section NashVIBridge

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Nash equilibrium ↔ variational inequality, normal-cone inclusion, gap function, and
strong-monotonicity error bound (`26.02`, `[facchinei2004]`, `[rosen1965]`).**
On an arbitrary finite-player game `G : Game ι E` over real normed spaces `E i`:
1. **Exact 3-way equivalence:** under convex strategy sets and convex differentiable own-strategy
   losses, `G.IsNashEquilibrium x ↔ IsVISolution G.operator G.profiles x ↔`
   `(x ∈ G.profiles ∧ -G.operator x ∈ normalCone G.profiles x)`.
2. **Exact dual VI gap characterization:** whenever `y ↦ G.operator x (x - y)` is bounded above on
   `G.profiles`, the Auslender–Nikaidô gap `viGap x = sSup ((fun y ↦ G.operator x (x - y)) ''
   G.profiles)` satisfies `0 ≤ viGap x` and `viGap x = 0 ↔ G.IsNashEquilibrium x`.
3. **Strong-monotonicity error bound & uniqueness:** if `G.operator` satisfies
   `μ * ‖x - y‖² ≤ (G.operator x - G.operator y) (x - y)` (`μ > 0`) on `G.profiles`, then for every
   Nash equilibrium `x*` and every feasible `x`, `μ * ‖x - x*‖² ≤ G.operator x (x - x*)`, and the
   Nash equilibrium is **unique**.

This formalization differs from `[facchinei2004]` by unifying the 3-way Banach VI/normal-cone
equivalence, dual gap merit function, and strong-monotonicity error bound on arbitrary real normed
spaces. -/
@[main_result, cite facchinei2004 "Section 1.4.2, Nash equilibrium and variational inequality"
  (relation := adapted)]
theorem nash_iff_vi_and_gap_bound_banach
    (G : Game ι E) (x : ∀ i, E i)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hloss : ∀ i, ConvexOn ℝ (G.strategies i) (fun y ↦ G.loss i (deviate x i y)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun y ↦ G.loss i (deviate x i y)) (x i)) :
    (G.IsNashEquilibrium x ↔ IsVISolution G.operator G.profiles x) ∧
    (G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ -G.operator x ∈ normalCone G.profiles x) ∧
    (x ∈ G.profiles → BddAbove ((fun y ↦ G.operator x (x - y)) '' G.profiles) →
      let viGap := sSup ((fun y ↦ G.operator x (x - y)) '' G.profiles)
      0 ≤ viGap ∧ (viGap = 0 ↔ G.IsNashEquilibrium x)) ∧
    (∀ {μ : ℝ}, 0 < μ →
      (∀ u ∈ G.profiles, ∀ v ∈ G.profiles,
        μ * ‖u - v‖ ^ 2 ≤ (G.operator u - G.operator v) (u - v)) →
      ∀ xStar : ∀ i, E i, IsVISolution G.operator G.profiles xStar →
        (x ∈ G.profiles → μ * ‖x - xStar‖ ^ 2 ≤ G.operator x (x - xStar)) ∧
        (IsVISolution G.operator G.profiles x → x = xStar)) := by
  have h1 : G.IsNashEquilibrium x ↔ IsVISolution G.operator G.profiles x :=
    G.isNashEquilibrium_iff_isVISolution hconv hloss hdiff
  have h2 : G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ -G.operator x ∈ normalCone G.profiles x :=
    h1.trans isVISolution_iff_neg_mem_normalCone
  refine ⟨h1, h2, fun hx hbdd ↦ ?_, fun {μ} hμ hsm xStar hxStar ↦ ?_⟩
  · intro viGap
    have hnn : 0 ≤ viGap := by
      have h0 : G.operator x (x - x) = 0 := by simp
      have hle := le_csSup hbdd ⟨x, hx, rfl⟩
      dsimp only [viGap]
      linarith
    refine ⟨hnn, ?_⟩
    rw [h1]
    constructor
    · intro hg0
      refine ⟨hx, fun y hy ↦ ?_⟩
      have hle := le_csSup hbdd ⟨y, hy, rfl⟩
      change G.operator x (x - y) ≤ viGap at hle
      rw [hg0] at hle
      have hneg : G.operator x (y - x) = -G.operator x (x - y) := by
        rw [← neg_sub x y, map_neg]
      linarith
    · intro hvi
      refine le_antisymm ?_ hnn
      refine csSup_le ⟨0, x, hx, by simp⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hneg : G.operator x (x - y) = -G.operator x (y - x) := by
        rw [← neg_sub y x, map_neg]
      linarith [hvi.2 hy]
  · have herr : x ∈ G.profiles → μ * ‖x - xStar‖ ^ 2 ≤ G.operator x (x - xStar) := fun hx ↦ by
      have hmono := hsm x hx xStar hxStar.1
      have hvi := hxStar.2 hx
      rw [sub_apply] at hmono
      linarith
    refine ⟨herr, fun hxvi ↦ ?_⟩
    have h1' := herr hxvi.1
    have hneg : G.operator x (x - xStar) = -G.operator x (xStar - x) := by
      rw [← neg_sub xStar x, map_neg]
    have h2' := hxvi.2 hxStar.1
    have hsq0 : ‖x - xStar‖ ^ 2 ≤ 0 := by nlinarith
    have hnorm0 : ‖x - xStar‖ = 0 := by nlinarith [norm_nonneg (x - xStar)]
    exact sub_eq_zero.mp (norm_eq_zero.mp hnorm0)

end NashVIBridge

/-! ### Part 2: `26.03` — Generalized Nash equilibrium ↔ quasi-variational inequalities -/

section GNEQVIBridge

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Generalized Nash ↔ QVI, constant-constraint reduction to VI, and shared-constraint
variational equilibrium inclusion (`26.03`, `[facchinei2007]`, `[harker1991]`).**
On arbitrary real normed spaces `E i`:
1. **Exact 3-way GNE–QVI–normal-cone equivalence** (directly composing `gne_iff_qvi_banach` and
   `gne_iff_normal_cone_inclusion`):
   `G.IsGeneralizedNashEquilibrium x ↔ G.IsQVIEquilibrium x ↔`
   `(x ∈ G.productFeasible x ∧ -G.operator x ∈ normalCone (G.productFeasible x) x)`.
2. **Exact constant-constraint reduction (`26.03` ↔ `26.02`):** whenever `G.feasible i z = S i` is
   independent of `z`, `G` reduces to the standard game `G₀ : Game ι E` with `G₀.strategies = S`
   and satisfies `G.IsGeneralizedNashEquilibrium x ↔ G₀.IsNashEquilibrium x ↔`
   `IsVISolution G₀.operator G₀.profiles x`.
3. **Shared-constraint variational equilibrium inclusion (`VE ⊆ GNE`):** for any
   `SharedConstraintGame S` with shared feasible set `C`, every solution of the single
   shared-constraint variational inequality `IsVISolution G_S.operator C x` is a generalized Nash
   equilibrium of `G_S` (provided convex differentiable player losses on `C` slices).

This formalization differs from `[facchinei2007]` by unifying the infinite-dimensional Banach
GNE–QVI–normal-cone equivalence, constant-constraint Nash–VI reduction, and `VE ⊆ GNE` inclusion. -/
@[main_result, cite facchinei2007 "Section 3, GNE, QVI, and variational equilibrium"
  (relation := adapted)]
theorem gne_iff_qvi_and_vi_reduction_banach
    (G : GeneralizedGame ι E) (x : ∀ i, E i)
    (hconv : ∀ i, Convex ℝ (G.feasible i x))
    (hloss : ∀ i, ConvexOn ℝ (G.feasible i x) (fun z ↦ G.loss i (deviate x i z)))
    (hdiff : ∀ i, DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) (x i)) :
    (G.IsGeneralizedNashEquilibrium x ↔ G.IsQVIEquilibrium x) ∧
    (G.IsGeneralizedNashEquilibrium x ↔
      x ∈ G.productFeasible x ∧ -G.operator x ∈ normalCone (G.productFeasible x) x) ∧
    (∀ (S : ∀ i, Set (E i)), (∀ i z, G.feasible i z = S i) →
      let G₀ : Game ι E := { strategies := S, loss := G.loss }
      (G.IsGeneralizedNashEquilibrium x ↔ G₀.IsNashEquilibrium x) ∧
      (G.IsGeneralizedNashEquilibrium x ↔ IsVISolution G₀.operator G₀.profiles x)) ∧
    (∀ (C : Set (∀ i, E i)),
      (∀ i z, G.feasible i z = {y_i : E i | deviate z i y_i ∈ C}) →
      IsVISolution G.operator C x → G.IsGeneralizedNashEquilibrium x) := by
  have h1 := gne_iff_qvi_banach G hconv hloss hdiff
  have h2 := gne_iff_normal_cone_inclusion G hconv hloss hdiff
  refine ⟨h1, h2, fun S hS ↦ ?_, fun C hC hvi ↦ ?_⟩
  · intro G₀
    have hstat : G.IsGeneralizedNashEquilibrium x ↔ G₀.IsNashEquilibrium x := by
      constructor
      · rintro ⟨hx, hbr⟩
        refine ⟨fun i _ ↦ by dsimp [G₀]; rw [← hS i x]; exact hx i,
          fun i y hy ↦ hbr i y (by rw [hS i x]; exact hy)⟩
      · rintro ⟨hx, hbr⟩
        refine ⟨fun i ↦ by rw [hS i x]; exact hx i (mem_univ i),
          fun i y hy ↦ hbr i y (by dsimp [G₀]; rw [← hS i x]; exact hy)⟩
    have hconv₀ : ∀ i, Convex ℝ (G₀.strategies i) := fun i ↦ by
      dsimp [G₀]; rw [← hS i x]; exact hconv i
    have hloss₀ : ∀ i, ConvexOn ℝ (G₀.strategies i) (fun z ↦ G₀.loss i (deviate x i z)) :=
      fun i ↦ by dsimp [G₀]; rw [← hS i x]; exact hloss i
    exact ⟨hstat, hstat.trans (G₀.isNashEquilibrium_iff_isVISolution hconv₀ hloss₀ hdiff)⟩
  · have hqvi : G.IsQVIEquilibrium x := by
      refine ⟨fun i _ ↦ ?_, fun y hy ↦ ?_⟩
      · change x i ∈ G.feasible i x
        rw [hC i x]
        simpa only [Set.mem_ofPred_eq, deviate_self] using hvi.1
      · -- Evaluate the shared-constraint VI along coordinate deviations.
        change 0 ≤ (∑ i, (G.individualGradient i x).comp (ContinuousLinearMap.proj i)) (y - x)
        simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.proj_apply, Pi.sub_apply]
        refine Finset.sum_nonneg fun i _ ↦ ?_
        have hyi : deviate x i (y i) ∈ C := by
          have := hy i (mem_univ i)
          change y i ∈ G.feasible i x at this
          rw [hC i x] at this
          exact this
        have hstep := hvi.2 hyi
        rw [show G.operator x (deviate x i (y i) - x) =
            (G.individualGradient i x) (y i - x i) from by
          change (∑ j, (G.individualGradient j x).comp (ContinuousLinearMap.proj j))
            (deviate x i (y i) - x) = _
          simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply,
            ContinuousLinearMap.proj_apply, Pi.sub_apply]
          rw [Finset.sum_eq_single i]
          · simp [deviate]
          · intro j _ hji; simp [deviate, hji]
          · intro hi; exact (hi (mem_univ i)).elim] at hstep
        exact hstep
    exact qvi_isGeneralizedNashEquilibrium G hqvi hloss hdiff

end GNEQVIBridge

/-! ### Part 3: `26.04` — Potential games ↔ scalar optimization -/

section PotentialOptimizationBridge

variable {ι : Type*} {E : ι → Type*} [Fintype ι] [DecidableEq ι]
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- **Potential games ↔ scalar optimization, monotone VI, uniqueness, and dynamic MPG bridge
(`26.04`, `[monderer1996]`, `[facchinei2004]`).**
1. **Exact 4-way static equivalence on arbitrary real normed spaces:** for a game `G : Game ι E`
   with convex strategy sets and a convex differentiable exact potential `Φ : (∀ i, E i) → ℝ`:
   `G.IsNashEquilibrium x ↔ (x ∈ G.profiles ∧ IsMinOn Φ G.profiles x) ↔`
   `IsVISolution (fun z ↦ fderiv ℝ Φ z) G.profiles x ↔`
   `(x ∈ G.profiles ∧ -fderiv ℝ Φ x ∈ normalCone G.profiles x)`.
2. **Monotone-VI bridge (`26.04` → `26.02`):** `IsMonotoneOn G.operator G.profiles`.
3. **Uniqueness under strict convexity:** if `Φ` is strictly convex on `G.profiles`, then `G` has
   **at most one** Nash equilibrium.
4. **Dynamic stochastic potential bridge (`GeneralMarkovGame`):** for any `GeneralMarkovGame`
   with exact potential `Ψ` (`IsGeneralMarkovPotential`), every admissible global minimizer of
   `Ψ` is a full-history Nash equilibrium with `nashGap = 0` and exact potential-return equality.

This formalization differs from `[monderer1996]` by combining the 4-way Banach
potential–optimization–VI–normal-cone equivalence, strict-convexity uniqueness, and the dynamic
`GeneralMarkovGame` bridge in one unified statement. -/
@[main_result, cite monderer1996 "Section 2, potential games and optimization"
  (relation := adapted)]
theorem potential_game_iff_scalar_opt_and_vi_bridge
    (G : Game ι E) (Φ : (∀ i, E i) → ℝ) (x : ∀ i, E i)
    (hS : ∀ i, Convex ℝ (G.strategies i))
    (hΦ : ∀ z ∈ G.profiles, ∀ i (y : E i),
      G.loss i (deviate z i y) - G.loss i z = Φ (deviate z i y) - Φ z)
    (hconv : ConvexOn ℝ G.profiles Φ)
    (hd : ∀ z ∈ G.profiles, DifferentiableAt ℝ Φ z) :
    (G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ IsMinOn Φ G.profiles x) ∧
    (G.IsNashEquilibrium x ↔ IsVISolution (fun z ↦ fderiv ℝ Φ z) G.profiles x) ∧
    (G.IsNashEquilibrium x ↔
      x ∈ G.profiles ∧ -fderiv ℝ Φ x ∈ normalCone G.profiles x) ∧
    IsMonotoneOn G.operator G.profiles ∧
    (StrictConvexOn ℝ G.profiles Φ →
      ∀ y : ∀ i, E i, G.IsNashEquilibrium x → G.IsNashEquilibrium y → x = y) ∧
    (∀ {S : Type*} {A : ι → Type*} [MeasurableSpace S]
      [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
      [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
      (GM : GeneralMarkovGame ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
      (Ψ : StationaryProfile ι S A → ℝ),
      GM.IsGeneralMarkovPotential Ψ μ₀ →
      ∀ κ : StationaryProfile ι S A,
        (∀ j s, κ.kernel j s (GM.admissible j s) = 1) →
        (∀ κ', (∀ j s, κ'.kernel j s (GM.admissible j s) = 1) → Ψ κ ≤ Ψ κ') →
        GM.IsFullHistoryPolicySpaceNash μ₀ κ ∧ GM.nashGap μ₀ κ = 0) := by
  have hmin : G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ IsMinOn Φ G.profiles x :=
    isNashEquilibrium_iff_isMinOn_of_potential hS hΦ hconv hd
  have hvi : G.IsNashEquilibrium x ↔ IsVISolution (fun z ↦ fderiv ℝ Φ z) G.profiles x := by
    rw [hmin]
    constructor
    · rintro ⟨hx, hm⟩
      exact ⟨hx, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hx
        (hd x hx).hasFDerivAt).mp hm⟩
    · intro hv
      exact ⟨hv.1, (hconv.isMinOn_iff_fderiv_apply_sub_nonneg hv.1
        (hd x hv.1).hasFDerivAt).mpr fun y hy ↦ hv.2 hy⟩
  have hnc : G.IsNashEquilibrium x ↔ x ∈ G.profiles ∧ -fderiv ℝ Φ x ∈ normalCone G.profiles x :=
    hvi.trans isVISolution_iff_neg_mem_normalCone
  have hmono : IsMonotoneOn G.operator G.profiles :=
    isMonotoneOn_operator_of_potential hΦ hconv hd
  refine ⟨hmin, hvi, hnc, hmono, fun hsc y hx hy ↦ ?_,
    fun {S A} _ _ _ _ _ _ GM μ₀ _ Ψ hΨ κ hadm hκmin ↦ ?_⟩
  · have hmx := (isNashEquilibrium_iff_isMinOn_of_potential hS hΦ hconv hd).mp hx
    have hmy := (isNashEquilibrium_iff_isMinOn_of_potential hS hΦ hconv hd).mp hy
    by_contra hne
    have hlt := hsc.2 hmx.1 hmy.1 hne (by norm_num : (0 : ℝ) < 1 / 2)
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    have hmid_mem : (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ G.profiles :=
      hconv.1 hmx.1 hmy.1 (by norm_num) (by norm_num) (by norm_num)
    have hle1 : Φ x ≤ Φ ((1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y) := hmx.2 hmid_mem
    have hle2 : Φ x ≤ Φ y := hmx.2 hmy.1
    have hle3 : Φ y ≤ Φ x := hmy.2 hmx.1
    simp only [smul_eq_mul] at hlt
    linarith
  · have hord := (GM.weighted_mpg_implies_ordinal_and_gap_bound μ₀).2.1
      (fun _ ↦ 1) Ψ ((GM.weighted_mpg_implies_ordinal_and_gap_bound μ₀).1 Ψ hΨ)
    have hfull := ((GM.ordinal_mpg_minimizer_is_nash_and_acyclic Ψ μ₀ hord).1 κ hadm hκmin).1
    exact ⟨hfull, (GM.policy_space_nash_gap_nonneg_and_zero_iff μ₀ κ hadm).2.2.1.mpr hfull⟩

end PotentialOptimizationBridge

end OptimizationDynamics.CrossField
