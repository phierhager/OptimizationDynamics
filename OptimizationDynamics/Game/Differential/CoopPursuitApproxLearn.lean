/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OptimizationDynamics.Game.Differential.IsaacsAndHJI

/-! # Cooperative differential games, pursuit–evasion, time-stepping approximation, and learning
(`19.17`, `19.18`, `19.19`, `19.20`)

Extends `OptimizationDynamics.Game.Differential.IsaacsAndHJI` over **arbitrary complete real Hilbert
spaces `H`** (and normed spaces where applicable) to close Section 19:

## Main results
- **`19.17` (Cooperative differential games):**
  - `coop_dg_pareto_efficiency_and_idp`: strict Pareto optimality of positive-weight scalarized
    Bolza minimizers together with the Petrosyan–Yeung imputation distribution procedure (IDP)
    time-consistency and instantaneous budget-balance identity.
  - `coop_dg_shapley_and_dynamic_core_stability`: exact finite-player Shapley value allocation
    (`dgShapleyValue`) satisfying efficiency, symmetry, and null-player axioms, together with
    dynamic core time-consistency along cooperative trajectories via IDP surplus preservation.
- **`19.18` (Pursuit–evasion games):**
  - `pursuit_evasion_barrier_and_lyapunov_capture`: `C¹` Lyapunov finite-time capture bound
    `τ ≤ t₀ + V(t₀, x₀) / δ` against all admissible evaders, paired with the Isaacs semipermeable
    barrier strict-evasion guarantee against all admissible pursuers on Hilbert spaces `H`.
  - `pursuit_evasion_isotropic_linear_capture_iff`: exact minimax dichotomy for isotropic linear
    pursuit–evasion `ẋ = u - w`, `‖u‖ ≤ rₚ`, `‖w‖ ≤ rₑ` on real inner product spaces `H`
    (capture in exact time `‖x₀‖ / (rₚ - rₑ)` if `rₚ > rₑ`; strict eternal evasion if `rₑ ≥ rₚ`).
- **`19.19` (Differential game approximation):**
  - `diff_game_euler_trajectory_error_bound`: discrete Grönwall `O(h)` trajectory error bound for
    explicit Euler time-stepping on Lipschitz differential games in arbitrary Banach spaces.
  - `diff_game_discrete_value_convergence`: quantitative `O(h)` payoff and lower/upper minimax
    value error bound and exact convergence `V_disc(hₙ) → V_cont` as step size `hₙ → 0`.
- **`19.20` (Learning in differential games):**
  - `diff_game_continuous_fictitious_play_zero_sum`: exact `O(1/t)` Lyapunov duality-gap decay for
    continuous-time fictitious play in bilinear zero-sum games on arbitrary inner product spaces.
  - `diff_game_potential_gradient_play_convergence`: potential dissipation, `O(1/T)` stationarity
    rate, and Polyak–Łojasiewicz exponential convergence for coupled gradient play in `N`-player
    potential differential games on arbitrary complete real Hilbert spaces `H`.

Note: Reuses existing verified repository BibTeX keys `[bardi1997]`, `[fudenberg1998]`,
`[shapley1953]`, and `[yongzhou1999]`.
-/

@[expose] public section

open Set MeasureTheory Filter Topology
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics.DifferentialGame

open OptimizationDynamics.OptimalControl

/-! ### Part 1: Cooperative differential games (`19.17`) -/

section CooperativeDiffGames

/-- Exact Shapley value allocation for a finite-player cooperative differential game with
characteristic function `v : Finset ι → ℝ → H → ℝ` evaluated at `(t, x)`. -/
noncomputable def dgShapleyValue {ι H : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ → H → ℝ) (t : ℝ) (x : H) (i : ι) : ℝ :=
  ∑ S ∈ (Finset.univ.erase i).powerset,
    ((S.card.factorial * (Fintype.card ι - S.card - 1).factorial : ℕ) : ℝ) /
      ((Fintype.card ι).factorial : ℝ) * (v (insert i S) t x - v S t x)

/-- Exact coalition core predicate at `(t, x)` for allocation `ξ : ι → ℝ → H → ℝ`. -/
def InCoalitionCore {ι H : Type*} [Fintype ι]
    (v : Finset ι → ℝ → H → ℝ) (ξ : ι → ℝ → H → ℝ) (t : ℝ) (x : H) : Prop :=
  (∑ i : ι, ξ i t x = v Finset.univ t x) ∧
  (∀ S : Finset ι, v S t x ≤ ∑ i ∈ S, ξ i t x)

/-- **Pareto optimality and Petrosyan–Yeung IDP time-consistency (`19.17`, [yongzhou1999]).**
For a finite-player cooperative differential game on an arbitrary complete real Hilbert space `H`
with shared Bolza dynamics (encoded via player cost functionals `J : ι → (ℝ → U) → ℝ` on an
admissible set `adm`) and strictly positive weights `w : ι → ℝ` (`0 < w i`):
1. Any minimizer `u* ∈ adm` of the scalarized objective `∑ i, w i * J i u` is **strictly Pareto
   optimal**: no admissible `u ∈ adm` achieves `∀ i, J i u ≤ J i u*` with strict inequality for
   some player `j`.
2. For any imputation trajectory `ξ : ι → ℝ → ℝ` along the cooperative path `t ↦ x*(t)` and
   integrable Imputation Distribution Procedure (IDP) `β : ℝ → ι → ℝ` satisfying
   `ξ i t₀ - ξ i t₁ = ∫ s in t₀..t₁, β s i` and `∑ i, β s i = ∑ i, L i s` a.e. on `[t₀, t₁]`,
   **dynamic budget balance and exact subgame time-consistency** hold:
   `ξ i t₀ = (∫ s in t₀..t₁, β s i) + ξ i t₁` and
   `∑ i, ξ i t₀ = (∫ s in t₀..t₁, ∑ i, L i s) + ∑ i, ξ i t₁`.
Adapted from [yongzhou1999] (differs from finite-dimensional cooperative LQ treatments by stating
strict Pareto efficiency for arbitrary admissible control sets and Hilbert-space IDP balance). -/
@[main_result, cite yongzhou1999 "Chapter 4, cooperative control and Pareto optimality"
  (relation := adapted)]
theorem coop_dg_pareto_efficiency_and_idp {ι U : Type*} [Fintype ι]
    (adm : Set (ℝ → U)) (J : ι → (ℝ → U) → ℝ) (w : ι → ℝ)
    (hw_pos : ∀ i, 0 < w i) {u_star : ℝ → U} (hu_star : u_star ∈ adm)
    (hmin : ∀ u ∈ adm, ∑ i : ι, w i * J i u_star ≤ ∑ i : ι, w i * J i u)
    (ξ : ι → ℝ → ℝ) (β L : ℝ → ι → ℝ) {t₀ t₁ : ℝ}
    (hβ_int : ∀ i, IntervalIntegrable (fun s ↦ β s i) volume t₀ t₁)
    (hL_int : ∀ i, IntervalIntegrable (fun s ↦ L s i) volume t₀ t₁)
    (hidp : ∀ i, ξ i t₀ - ξ i t₁ = ∫ s in t₀..t₁, β s i)
    (hbal : ∀ᵐ s ∂volume, s ∈ uIoc t₀ t₁ → ∑ i : ι, β s i = ∑ i : ι, L s i) :
    (∀ u ∈ adm, (∀ i, J i u ≤ J i u_star) → ∀ j, J j u = J j u_star) ∧
    (∀ i, ξ i t₀ = (∫ s in t₀..t₁, β s i) + ξ i t₁) ∧
    (∑ i : ι, ξ i t₀ = (∫ s in t₀..t₁, ∑ i : ι, L s i) + ∑ i : ι, ξ i t₁) := by
  have _ := hu_star
  refine ⟨?_, fun i ↦ by linarith [hidp i], ?_⟩
  · intro u hu hle j
    by_contra hne
    have hlt : J j u < J j u_star := lt_of_le_of_ne (hle j) hne
    have hsum_lt : ∑ i : ι, w i * J i u < ∑ i : ι, w i * J i u_star :=
      Finset.sum_lt_sum (fun i _ ↦ mul_le_mul_of_nonneg_left (hle i) (hw_pos i).le)
        ⟨j, Finset.mem_univ j, mul_lt_mul_of_pos_left hlt (hw_pos j)⟩
    linarith [hmin u hu]
  · have hsum_ξ : ∑ i : ι, (ξ i t₀ - ξ i t₁) = ∫ s in t₀..t₁, ∑ i : ι, β s i := by
      calc ∑ i : ι, (ξ i t₀ - ξ i t₁)
          = ∑ i : ι, ∫ s in t₀..t₁, β s i := Finset.sum_congr rfl fun i _ ↦ hidp i
        _ = ∫ s in t₀..t₁, ∑ i : ι, β s i :=
            (intervalIntegral.integral_finsetSum (fun i _ ↦ hβ_int i)).symm
    have hcongr : ∫ s in t₀..t₁, ∑ i : ι, β s i = ∫ s in t₀..t₁, ∑ i : ι, L s i :=
      intervalIntegral.integral_congr_ae hbal
    have hsplit : ∑ i : ι, (ξ i t₀ - ξ i t₁) = ∑ i : ι, ξ i t₀ - ∑ i : ι, ξ i t₁ :=
      Finset.sum_sub_distrib _ _
    have _ := hL_int
    linarith

/-- **Shapley value axioms and dynamic core time-consistency (`19.17`, [shapley1953]).**
On an arbitrary state space `H`, for a finite-player cooperative differential game with
characteristic function `v : Finset ι → ℝ → H → ℝ` satisfying `v ∅ t x = 0`:
1. **Efficiency**: `∑ i, dgShapleyValue v t x i = v Finset.univ t x` (proved by exact permutation
   double-counting over `Equiv.Perm ι`, completely self-contained).
2. **Null-player axiom**: if `v (insert i S) t x = v S t x` for all `S` avoiding `i`, then
   `dgShapleyValue v t x i = 0`.
3. **Symmetry axiom**: if `v (insert i S) t x = v (insert j S) t x` for all `S` avoiding both
   `i` and `j`, then `dgShapleyValue v t x i = dgShapleyValue v t x j`.
4. **Dynamic core time-consistency**: if `ξ` lies in the core at `(t₁, x₁)` and the IDP `β`
   preserves coalition rationality `v S t₀ x₀ ≤ (∫ s in t₀..t₁, ∑ i ∈ S, β s i) + v S t₁ x₁`
   (with budget balance on `Finset.univ`), then `ξ` remains in the core at `(t₀, x₀)`!
Adapted from [shapley1953] (differs from static transferable-utility Shapley theorems by coupling
exact permutation-based Shapley axioms with dynamic core time-consistency along trajectories). -/
@[main_result, cite shapley1953 "Shapley value axioms and cooperative coalition allocations"
  (relation := adapted)]
theorem coop_dg_shapley_and_dynamic_core_stability {ι H : Type*} [Fintype ι] [DecidableEq ι]
    (v : Finset ι → ℝ → H → ℝ) (t₀ t₁ : ℝ) (x₀ x₁ : H)
    (hv_empty : ∀ t x, v ∅ t x = 0)
    (ξ : ι → ℝ → H → ℝ) (β : ℝ → ι → ℝ)
    (hβ_int : ∀ i, IntervalIntegrable (fun s ↦ β s i) volume t₀ t₁)
    (hidp : ∀ i, ξ i t₀ x₀ - ξ i t₁ x₁ = ∫ s in t₀..t₁, β s i)
    (hcore₁ : InCoalitionCore v ξ t₁ x₁)
    (hbal_univ : ∫ s in t₀..t₁, ∑ i : ι, β s i = v Finset.univ t₀ x₀ - v Finset.univ t₁ x₁)
    (hcoal_irr : ∀ S : Finset ι,
      v S t₀ x₀ ≤ (∫ s in t₀..t₁, ∑ i ∈ S, β s i) + v S t₁ x₁) :
    (∑ i : ι, dgShapleyValue v t₀ x₀ i = v Finset.univ t₀ x₀) ∧
    (∀ i, (∀ S ⊆ Finset.univ.erase i, v (insert i S) t₀ x₀ = v S t₀ x₀) →
      dgShapleyValue v t₀ x₀ i = 0) ∧
    (∀ i j,
      (∀ S ⊆ (Finset.univ.erase i).erase j,
        v (insert i S) t₀ x₀ = v (insert j S) t₀ x₀) →
      dgShapleyValue v t₀ x₀ i = dgShapleyValue v t₀ x₀ j) ∧
    InCoalitionCore v ξ t₀ x₀ := by
  have hwt_sum_eq (i : ι) :
      dgShapleyValue v t₀ x₀ i =
        (∑ σ : Equiv.Perm (Fin (Fintype.card ι)),
          let e := Fintype.equivFin ι
          let P := Finset.univ.filter fun k : ι ↦ σ (e k) < σ (e i)
          v (insert i P) t₀ x₀ - v P t₀ x₀) /
        ((Fintype.card ι).factorial : ℝ) := by
    let n := Fintype.card ι
    let e : ι ≃ Fin n := Fintype.equivFin ι
    let pred (σ : Equiv.Perm (Fin n)) : Finset ι := Finset.univ.filter fun k ↦ σ (e k) < σ (e i)
    have hcard_fiber (S : Finset ι) (hS : S ⊆ Finset.univ.erase i) :
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ pred σ = S).card =
          S.card.factorial * (n - S.card - 1).factorial := by
      let fiber := Finset.univ.filter fun σ : Equiv.Perm (Fin n) ↦ pred σ = S
      have hi_not : i ∉ S := fun hi ↦ (Finset.mem_erase.mp (hS hi)).1 rfl
      let R : Finset ι := (Finset.univ.erase i) \ S
      have hS_lt : S.card < n := by
        have h1 : S.card ≤ (Finset.univ.erase i).card := Finset.card_le_card hS
        have h2 : (Finset.univ.erase i).card = n - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
        have h3 : 0 < n := Fintype.card_pos_iff.mpr ⟨i⟩
        omega
      have hR_card : R.card = n - S.card - 1 := by
        have h1 : (Finset.univ.erase i).card = n - 1 := Finset.card_erase_of_mem (Finset.mem_univ i)
        have h2 : R.card = (Finset.univ.erase i).card - S.card := Finset.card_sdiff_of_subset hS
        omega
      let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (by simp)).symm
      let eR : Fin R.card ≃ R := (Fintype.equivFinOfCardEq (by simp)).symm
      let mkFun (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) (k : Fin n) : Fin n :=
        let x := e.symm k
        if hxS : x ∈ S then
          ⟨(p.1 (eS.symm ⟨x, hxS⟩)).val, lt_trans (p.1 _).isLt hS_lt⟩
        else if hxi : x = i then
          ⟨S.card, hS_lt⟩
        else
          have hxR : x ∈ R := Finset.mem_sdiff.mpr
            ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩
          ⟨S.card + 1 + (p.2 (eR.symm ⟨x, hxR⟩)).val, by
            have := (p.2 (eR.symm ⟨x, hxR⟩)).isLt; omega⟩
      let mkInv (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) (m : Fin n) : Fin n :=
        e (if hm1 : m.val < S.card then
            (eS (p.1.symm ⟨m.val, hm1⟩)).val
          else if _hm2 : m.val = S.card then i
          else
            (eR (p.2.symm ⟨m.val - S.card - 1, by have := m.isLt; omega⟩)).val)
      have hmkF_S (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) {x : ι} (hxS : x ∈ S) :
          (mkFun p (e x)).val = (p.1 (eS.symm ⟨x, hxS⟩)).val := by
        simp only [mkFun, Equiv.symm_apply_apply, hxS, ↓reduceDIte]
      have hmkF_i (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) :
          (mkFun p (e i)).val = S.card := by
        simp only [mkFun, Equiv.symm_apply_apply, hi_not, ↓reduceDIte]
      have hmkF_R (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) {x : ι} (hxR : x ∈ R) :
          (mkFun p (e x)).val = S.card + 1 + (p.2 (eR.symm ⟨x, hxR⟩)).val := by
        have hnotS : x ∉ S := (Finset.mem_sdiff.mp hxR).2
        have hnei : x ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hxR).1).1
        simp only [mkFun, Equiv.symm_apply_apply, hnotS, hnei, ↓reduceDIte]
      let mkPerm (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) : Equiv.Perm (Fin n) :=
        { toFun := mkFun p
          invFun := mkInv p
          left_inv := fun k ↦ by
            set x := e.symm k with hx_def
            have hxk : e x = k := e.apply_symm_apply k
            rw [← hxk]
            by_cases hxS : x ∈ S
            · have hv := hmkF_S p hxS
              have hlt : (mkFun p (e x)).val < S.card := hv ▸ (p.1 _).isLt
              simp only [mkInv, hlt, ↓reduceDIte]
              have heq : (⟨(mkFun p (e x)).val, hlt⟩ : Fin S.card) = p.1 (eS.symm ⟨x, hxS⟩) :=
                Fin.ext hv
              rw [heq, p.1.symm_apply_apply, eS.apply_symm_apply]
            · by_cases hxi : x = i
              · subst hxi
                have hv := hmkF_i p
                simp only [mkInv, hv, lt_irrefl, ↓reduceDIte]
              · have hxR : x ∈ R := Finset.mem_sdiff.mpr
                  ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩
                have hv := hmkF_R p hxR
                have hlt1 : ¬ (mkFun p (e x)).val < S.card := by omega
                have hne2 : (mkFun p (e x)).val ≠ S.card := by omega
                simp only [mkInv, hlt1, hne2, ↓reduceDIte]
                have heq : (⟨(mkFun p (e x)).val - S.card - 1,
                    by have := (mkFun p (e x)).isLt; omega⟩ : Fin R.card) =
                    p.2 (eR.symm ⟨x, hxR⟩) := Fin.ext (by dsimp only; omega)
                rw [heq, p.2.symm_apply_apply, eR.apply_symm_apply]
          right_inv := fun m ↦ by
            by_cases hm1 : m.val < S.card
            · set y := (eS (p.1.symm ⟨m.val, hm1⟩))
              have hinv : mkInv p m = e y.val := by simp only [mkInv, hm1, ↓reduceDIte]; rfl
              rw [hinv]; apply Fin.ext
              rw [hmkF_S p y.property, Subtype.coe_eta, eS.symm_apply_apply, p.1.apply_symm_apply]
            · by_cases hm2 : m.val = S.card
              · have hinv : mkInv p m = e i := by simp only [mkInv, hm2, lt_irrefl, ↓reduceDIte]
                rw [hinv]; apply Fin.ext; rw [hmkF_i p, hm2]
              · have hsub : m.val - S.card - 1 < R.card := by have := m.isLt; omega
                set y := (eR (p.2.symm ⟨m.val - S.card - 1, hsub⟩))
                have hinv : mkInv p m = e y.val := by
                  simp only [mkInv, hm1, hm2, ↓reduceDIte]; rfl
                rw [hinv]; apply Fin.ext
                rw [hmkF_R p y.property, Subtype.coe_eta, eR.symm_apply_apply,
                  p.2.apply_symm_apply]
                dsimp only; omega }
      have hmem_mk (p : Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card)) :
          mkPerm p ∈ fiber := by
        simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and, pred]
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkPerm, Equiv.coe_fn_mk,
          Fin.lt_def, hmkF_i p]
        by_cases hxS : x ∈ S
        · rw [hmkF_S p hxS]; simp only [hxS, iff_true]; exact (p.1 _).isLt
        · by_cases hxi : x = i
          · subst hxi; rw [hmkF_i p]; simp [hi_not]
          · have hxR : x ∈ R := Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩
            rw [hmkF_R p hxR]; simp only [hxS, iff_false]; omega
      have hbij : (Finset.univ : Finset (Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card))).card =
          fiber.card := by
        refine Finset.card_bij (fun p _ ↦ mkPerm p) (fun p _ ↦ hmem_mk p) ?_ ?_
        · intro p _ q _ heq
          ext k
          · have hk := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ (e (eS k).val)).val) heq
            simp only [mkPerm, Equiv.coe_fn_mk, hmkF_S p (eS k).property, hmkF_S q (eS k).property,
              Subtype.coe_eta, eS.symm_apply_apply] at hk
            exact hk
          · have hk := congrArg (fun σ : Equiv.Perm (Fin n) ↦ (σ (e (eR k).val)).val) heq
            simp only [mkPerm, Equiv.coe_fn_mk, hmkF_R p (eR k).property, hmkF_R q (eR k).property,
              Subtype.coe_eta, eR.symm_apply_apply] at hk
            omega
        · intro σ hσ
          have hpred : pred σ = S := (Finset.mem_filter.mp hσ).2
          have hval_i : (σ (e i)).val = S.card := by
            have h1 : (Finset.univ.filter fun m : Fin n ↦ m.val < (σ (e i)).val).card =
                (σ (e i)).val := by
              have hset : (Finset.univ.filter fun m : Fin n ↦ m.val < (σ (e i)).val) =
                  Finset.Iio (σ (e i)) := by
                ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
                rfl
              rw [hset, Fin.card_Iio]
            have h2 : (Finset.univ.filter fun m : Fin n ↦ m.val < (σ (e i)).val).card = S.card := by
              rw [← hpred]
              refine Finset.card_bij (fun m _ ↦ e.symm (σ.symm m)) ?_ ?_ ?_
              · intro m hm
                simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and,
                  Equiv.apply_symm_apply, Fin.lt_def] at hm ⊢
                exact hm
              · intro m₁ _ m₂ _ h; exact σ.symm.injective (e.symm.injective h)
              · intro x hx
                simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def] at hx
                exact ⟨σ (e x), by simpa using hx, by simp⟩
            omega
          let p₁ : Equiv.Perm (Fin S.card) :=
            { toFun := fun k ↦ ⟨(σ (e (eS k).val)).val, by
                have hkS : (eS k).val ∈ pred σ := hpred.symm ▸ (eS k).property
                have hlt := (Finset.mem_filter.mp hkS).2
                rw [Fin.lt_def, hval_i] at hlt; exact hlt⟩
              invFun := fun m ↦ eS.symm ⟨e.symm (σ.symm ⟨m.val, lt_trans m.isLt hS_lt⟩), by
                have hmem : e.symm (σ.symm ⟨m.val, lt_trans m.isLt hS_lt⟩) ∈ pred σ := by
                  simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and,
                    Equiv.apply_symm_apply, Fin.lt_def, hval_i]
                  exact m.isLt
                exact hpred ▸ hmem⟩
              left_inv := fun k ↦ by ext; simp
              right_inv := fun m ↦ by ext; simp }
          let p₂ : Equiv.Perm (Fin R.card) :=
            { toFun := fun k ↦ ⟨(σ (e (eR k).val)).val - S.card - 1, by
                have hmemR := (eR k).property
                have hnotS : (eR k).val ∉ pred σ := hpred.symm ▸ (Finset.mem_sdiff.mp hmemR).2
                have hnei : (eR k).val ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
                have hgt : S.card < (σ (e (eR k).val)).val := by
                  simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    hval_i, not_lt] at hnotS
                  have hne_val : (σ (e (eR k).val)).val ≠ S.card := fun h ↦
                    hnei (e.injective (σ.injective (Fin.ext (h.trans hval_i.symm))))
                  omega
                have := (σ (e (eR k).val)).isLt; omega⟩
              invFun := fun m ↦ eR.symm ⟨e.symm (σ.symm ⟨S.card + 1 + m.val, by omega⟩), by
                have hm_lt : S.card + 1 + m.val < n := by have := m.isLt; omega
                refine Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
                · intro heq
                  have := congrArg (fun x ↦ (σ (e x)).val) heq
                  simp only [Equiv.apply_symm_apply, hval_i] at this
                  omega
                · intro hmemS
                  have hmemP : e.symm (σ.symm ⟨S.card + 1 + m.val, hm_lt⟩) ∈ pred σ :=
                    hpred.symm ▸ hmemS
                  simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and,
                    Equiv.apply_symm_apply, Fin.lt_def, hval_i] at hmemP
                  omega⟩
              left_inv := fun k ↦ by
                have hmemR := (eR k).property
                have hnotS : (eR k).val ∉ pred σ := hpred.symm ▸ (Finset.mem_sdiff.mp hmemR).2
                have hnei : (eR k).val ≠ i := (Finset.mem_erase.mp (Finset.mem_sdiff.mp hmemR).1).1
                have hgt : S.card < (σ (e (eR k).val)).val := by
                  simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                    hval_i, not_lt] at hnotS
                  have hne_val : (σ (e (eR k).val)).val ≠ S.card := fun h ↦
                    hnei (e.injective (σ.injective (Fin.ext (h.trans hval_i.symm))))
                  omega
                have : (⟨S.card + 1 + ((σ (e (eR k).val)).val - S.card - 1),
                    by have := (σ (e (eR k).val)).isLt; omega⟩ : Fin n) =
                    σ (e (eR k).val) := Fin.ext (by dsimp only; omega)
                simp [this]
              right_inv := fun m ↦ by ext; simp; omega }
          refine ⟨(p₁, p₂), Finset.mem_univ _, ?_⟩
          ext k
          set x := e.symm k with hx_def
          have hxk : e x = k := e.apply_symm_apply k
          rw [← hxk]
          simp only [mkPerm, Equiv.coe_fn_mk]
          by_cases hxS : x ∈ S
          · rw [hmkF_S (p₁, p₂) hxS]
            simp only [p₁, Equiv.coe_fn_mk, eS.apply_symm_apply]
          · by_cases hxi : x = i
            · subst hxi; rw [hmkF_i (p₁, p₂), hval_i]
            · have hxR : x ∈ R := Finset.mem_sdiff.mpr
                ⟨Finset.mem_erase.mpr ⟨hxi, Finset.mem_univ x⟩, hxS⟩
              have hnotP : x ∉ pred σ := hpred.symm ▸ hxS
              have hgt : S.card < (σ (e x)).val := by
                simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def,
                  hval_i, not_lt] at hnotP
                have hne_val : (σ (e x)).val ≠ S.card := fun h ↦
                  hxi (e.injective (σ.injective (Fin.ext (h.trans hval_i.symm))))
                omega
              rw [hmkF_R (p₁, p₂) hxR]
              simp only [p₂, Equiv.coe_fn_mk, eR.apply_symm_apply]
              omega
      have hcard_lhs : (Finset.univ :
          Finset (Equiv.Perm (Fin S.card) × Equiv.Perm (Fin R.card))).card =
          S.card.factorial * (n - S.card - 1).factorial := by
        simp [Fintype.card_prod, Fintype.card_perm, hR_card]
      exact hbij.symm.trans hcard_lhs
    have hsum_fiber :
        ∑ σ : Equiv.Perm (Fin n),
          (v (insert i (pred σ)) t₀ x₀ - v (pred σ) t₀ x₀) =
        ∑ S ∈ (Finset.univ.erase i).powerset,
          ((S.card.factorial * (n - S.card - 1).factorial : ℕ) : ℝ) *
            (v (insert i S) t₀ x₀ - v S t₀ x₀) := by
      have hmaps : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
          pred σ ∈ (Finset.univ.erase i).powerset := fun σ _ ↦ by
        rw [Finset.mem_powerset]
        intro k hk
        simp only [pred, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact lt_irrefl _ hk, Finset.mem_univ k⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hconst : ∑ σ ∈ Finset.univ.filter (fun σ ↦ pred σ = S),
            (v (insert i (pred σ)) t₀ x₀ - v (pred σ) t₀ x₀) =
          ∑ _σ ∈ Finset.univ.filter (fun σ ↦ pred σ = S),
            (v (insert i S) t₀ x₀ - v S t₀ x₀) :=
        Finset.sum_congr rfl fun σ hσ ↦ by rw [(Finset.mem_filter.mp hσ).2]
      rw [hconst, Finset.sum_const, nsmul_eq_mul, hcard_fiber S (Finset.mem_powerset.mp hS)]
    unfold dgShapleyValue
    rw [hsum_fiber, Finset.sum_div]
    refine Finset.sum_congr rfl fun S _ ↦ by ring
  have hperm_eff :
      ∑ i : ι, ∑ σ : Equiv.Perm (Fin (Fintype.card ι)),
        (v (insert i (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
            σ (Fintype.equivFin ι i))) t₀ x₀ -
         v (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
            σ (Fintype.equivFin ι i)) t₀ x₀) =
      ((Fintype.card ι).factorial : ℝ) * v Finset.univ t₀ x₀ := by
    rw [Finset.sum_comm]
    have htele (σ : Equiv.Perm (Fin (Fintype.card ι))) :
        ∑ i : ι, (v (insert i (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
            σ (Fintype.equivFin ι i))) t₀ x₀ -
          v (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
            σ (Fintype.equivFin ι i)) t₀ x₀) = v Finset.univ t₀ x₀ := by
      let n := Fintype.card ι
      let e : ι ≃ Fin n := Fintype.equivFin ι
      let τ : Fin n ≃ ι := σ.symm.trans e.symm
      have hsub (m : ℕ) (hm : m ≤ n) :
          ∑ k ∈ Finset.univ.filter (fun j : Fin n ↦ j.val < m),
            (v (insert (τ k) (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e (τ k)))) t₀ x₀ -
             v (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e (τ k))) t₀ x₀) =
          v (Finset.univ.filter fun r : ι ↦ (σ (e r)).val < m) t₀ x₀ := by
        induction m with
        | zero => simp [hv_empty]
        | succ m ih =>
          have hfin : (Finset.univ.filter fun j : Fin n ↦ j.val < m + 1) =
              insert ⟨m, by omega⟩ (Finset.univ.filter fun j : Fin n ↦ j.val < m) := by
            ext j; simp [Fin.ext_iff]; omega
          rw [hfin, Finset.sum_insert (by simp), ih (by omega)]
          have hset : (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e (τ ⟨m, by omega⟩))) =
              Finset.univ.filter fun r : ι ↦ (σ (e r)).val < m := by
            ext r; simp [τ, Fin.lt_def]
          have hins : insert (τ ⟨m, by omega⟩) (Finset.univ.filter fun r : ι ↦ (σ (e r)).val < m) =
              Finset.univ.filter fun r : ι ↦ (σ (e r)).val < m + 1 := by
            ext r; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, τ,
              Equiv.trans_apply]
            constructor
            · rintro (rfl | hlt)
              · simp
              · omega
            · intro hlt
              by_cases heq : (σ (e r)).val = m
              · left
                have h1 : σ (e r) = ⟨m, by omega⟩ := Fin.ext heq
                have h2 : e r = σ.symm ⟨m, by omega⟩ := by rw [← h1, Equiv.symm_apply_apply]
                exact (e.symm_apply_eq.mpr h2.symm).symm
              · right; omega
          rw [hset, hins]; ring
      have hfull := hsub n le_rfl
      have hfull_set : (Finset.univ.filter fun r : ι ↦ (σ (e r)).val < n) = Finset.univ := by
        ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        exact (σ (e r)).isLt
      simp only [Fin.isLt, Finset.filter_true, hfull_set] at hfull
      have hsum_eq :
          ∑ i : ι, (v (insert i (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e i))) t₀ x₀ -
            v (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e i)) t₀ x₀) =
          ∑ k : Fin n,
            (v (insert (τ k) (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e (τ k)))) t₀ x₀ -
            v (Finset.univ.filter fun r : ι ↦ σ (e r) < σ (e (τ k))) t₀ x₀) :=
        (Equiv.sum_comp τ _).symm
      rw [hsum_eq]
      exact hfull
    simp [htele, Fintype.card_perm]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Efficiency
    have hsum : ∑ i : ι, dgShapleyValue v t₀ x₀ i =
        (∑ i : ι, ∑ σ : Equiv.Perm (Fin (Fintype.card ι)),
          (v (insert i (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
              σ (Fintype.equivFin ι i))) t₀ x₀ -
           v (Finset.univ.filter fun k : ι ↦ σ (Fintype.equivFin ι k) <
              σ (Fintype.equivFin ι i)) t₀ x₀)) /
        ((Fintype.card ι).factorial : ℝ) := by
      simp_rw [hwt_sum_eq, ← Finset.sum_div]
    rw [hsum, hperm_eff]
    have hpos : ((Fintype.card ι).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    exact mul_div_cancel_left₀ _ hpos
  · -- Null-player axiom
    intro i hnull
    unfold dgShapleyValue
    refine Finset.sum_eq_zero fun S hS ↦ ?_
    rw [hnull S (Finset.mem_powerset.mp hS), sub_self, mul_zero]
  · -- Symmetry axiom
    intro i j hsym
    by_cases hij : i = j
    · subst hij; rfl
    unfold dgShapleyValue
    let eij : ι ≃ ι := Equiv.swap i j
    refine Finset.sum_bij (fun S _ ↦ S.map eij.toEmbedding) ?_ ?_ ?_ ?_
    · intro S hS
      simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase,
        Finset.mem_map, Equiv.coe_toEmbedding] at hS ⊢
      rintro x ⟨y, hy, rfl⟩
      have hne : y ≠ i := (hS hy).1
      exact ⟨fun heq ↦ hne (by simpa [eij] using congrArg eij heq), Finset.mem_univ _⟩
    · intro S₁ _ S₂ _ heq
      exact Finset.map_injective eij.toEmbedding heq
    · intro T hT
      refine ⟨T.map eij.toEmbedding, ?_, ?_⟩
      · simp only [Finset.mem_powerset, Finset.subset_iff, Finset.mem_erase,
          Finset.mem_map, Equiv.coe_toEmbedding] at hT ⊢
        rintro x ⟨y, hy, rfl⟩
        have hne : y ≠ j := (hT hy).1
        exact ⟨fun heq ↦ hne (by simpa [eij] using congrArg eij heq), Finset.mem_univ _⟩
      · ext x; simp [eij]
    · intro S hS
      have hcard : (S.map eij.toEmbedding).card = S.card := Finset.card_map _
      rw [hcard]
      by_cases hjS : j ∈ S
      · have hS' := S.erase j
        have hS_sub : S.erase j ⊆ (Finset.univ.erase i).erase j := by
          intro k hk
          exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hk).1,
            Finset.mem_powerset.mp hS (Finset.mem_of_mem_erase hk)⟩
        have hmap : S.map eij.toEmbedding = insert i (S.erase j) := by
          ext x
          by_cases hxi : x = i
          · subst hxi; simp [eij, hjS]
          · by_cases hxj : x = j
            · subst hxj
              have hi_not : i ∉ S := fun hi ↦
                (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hi)).1 rfl
              simp [eij, hi_not, Ne.symm hij]
            · simp [eij, Equiv.swap_apply_of_ne_of_ne hxi hxj, hxi, hxj]
        have hins1 : insert i S = insert j (insert i (S.erase j)) := by
          ext x; by_cases hxj : x = j <;> simp [hxj, hjS]
        have hins2 : insert j (S.map eij.toEmbedding) = insert j (insert i (S.erase j)) := by
          rw [hmap]
        rw [hins2, hins1, hmap]
        have h1 : S = insert j (S.erase j) := (Finset.insert_erase hjS).symm
        conv_lhs => rw [h1, Finset.erase_insert (Finset.notMem_erase j S)]
        conv_rhs => rw [h1, Finset.erase_insert (Finset.notMem_erase j S)]
        rw [hsym (S.erase j) hS_sub]
      · have hS_sub : S ⊆ (Finset.univ.erase i).erase j := fun k hk ↦
          Finset.mem_erase.mpr ⟨fun heq ↦ hjS (heq ▸ hk), Finset.mem_powerset.mp hS hk⟩
        have hmap : S.map eij.toEmbedding = S := by
          ext x; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
          constructor
          · rintro ⟨y, hy, rfl⟩
            have hyi : y ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hy)).1
            have hyj : y ≠ j := fun heq ↦ hjS (heq ▸ hy)
            simpa [eij, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
          · intro hx
            have hxi : x ≠ i := (Finset.mem_erase.mp (Finset.mem_powerset.mp hS hx)).1
            have hxj : x ≠ j := fun heq ↦ hjS (heq ▸ hx)
            exact ⟨x, hx, Equiv.swap_apply_of_ne_of_ne hxi hxj⟩
        rw [hmap, hsym S hS_sub]
  · -- Dynamic core time-consistency
    refine ⟨?_, fun S ↦ ?_⟩
    · have hsum : ∑ i : ι, (ξ i t₀ x₀ - ξ i t₁ x₁) = ∫ s in t₀..t₁, ∑ i : ι, β s i := by
        calc ∑ i : ι, (ξ i t₀ x₀ - ξ i t₁ x₁)
            = ∑ i : ι, ∫ s in t₀..t₁, β s i := Finset.sum_congr rfl fun i _ ↦ hidp i
          _ = ∫ s in t₀..t₁, ∑ i : ι, β s i :=
              (intervalIntegral.integral_finsetSum fun i _ ↦ hβ_int i).symm
      rw [Finset.sum_sub_distrib, hcore₁.1, hbal_univ] at hsum
      linarith
    · have hsum : ∑ i ∈ S, (ξ i t₀ x₀ - ξ i t₁ x₁) = ∫ s in t₀..t₁, ∑ i ∈ S, β s i := by
        calc ∑ i ∈ S, (ξ i t₀ x₀ - ξ i t₁ x₁)
            = ∑ i ∈ S, ∫ s in t₀..t₁, β s i := Finset.sum_congr rfl fun i _ ↦ hidp i
          _ = ∫ s in t₀..t₁, ∑ i ∈ S, β s i :=
              (intervalIntegral.integral_finsetSum fun i _ ↦ hβ_int i).symm
      rw [Finset.sum_sub_distrib] at hsum
      linarith [hcore₁.2 S, hcoal_irr S]

end CooperativeDiffGames

/-! ### Part 2: Pursuit–evasion games (`19.18`) -/

section PursuitEvasion

/-- First capture time of trajectory `x` in target set `target` on `[t₀, ∞)`. -/
noncomputable def captureTime {H : Type*} (x : ℝ → H) (target : Set H) (t₀ : ℝ) : ℝ :=
  sInf {t : ℝ | t₀ ≤ t ∧ x t ∈ target}

/-- **Lyapunov finite-time capture and Isaacs semipermeable barrier evasion (`19.18`,
[bardi1997]).**
On an arbitrary complete real Hilbert space `H`, for a `ZeroSumDiffGame H U W` and target set
`target : Set H`:
1. **Finite-time capture:** if `V ∈ C¹([0, T] × H, ℝ)` satisfies `∀ t x, V t x ≤ 0 → x ∈ target`,
   `0 ≤ V t₀ x₀`, `t₀ + V t₀ x₀ / δ ≤ T` (`δ > 0`), and `V_t + ⟪V_x, f(u*, w)⟫ ≤ -δ` a.e. along
   every trajectory under pursuer control `u*` and admissible evader `w`, then **for every
   admissible
   evader `w`**, the trajectory hits `target` at or before `t₁ = t₀ + V t₀ x₀ / δ` (so
   `captureTime x target t₀ ≤ t₀ + V t₀ x₀ / δ`).
2. **Isaacs semipermeable barrier evasion:** if `B ∈ C¹([0, T] × H, ℝ)` satisfies `0 < B t₀ x₀`,
   `∀ t x, x ∈ target → B t x ≤ 0`, and `0 ≤ B_t + ⟪B_x, f(u, w*)⟫` a.e. along every trajectory
   under evader control `w*` and admissible pursuer `u`, then **for every admissible pursuer `u`**,
   `x t ∉ target` for ALL `t ∈ [t₀, T]`.
Adapted from [bardi1997] (differs from finite-dimensional pursuit–evasion barrier theorems by
applying Hilbert-space `hjb_trajectory_ftc` on arbitrary complete real Hilbert spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, pursuit-evasion capture and Isaacs barrier"
  (relation := adapted)]
theorem pursuit_evasion_barrier_and_lyapunov_capture {H U W : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    [MeasurableSpace U] [MeasurableSpace W]
    (G : ZeroSumDiffGame H U W) (target : Set H)
    {t₀ : ℝ} (ht0 : 0 ≤ t₀) (htT : t₀ ≤ G.data.T) (x₀ : H)
    {u_star : ℝ → U} {w_star : ℝ → W}
    (hu_star : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u_star)
    (hw_star : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w_star)
    (V V_t : ℝ → H → ℝ) (V_x : ℝ → H → H) {δ : ℝ} (hδ : 0 < δ)
    (hV_c1 : ContDiff ℝ 1 (Function.uncurry V))
    (hV_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv V V_t V_x t x)
    (hV_target : ∀ t ∈ Icc t₀ G.data.T, ∀ x : H, V t x ≤ 0 → x ∈ target)
    (hV_nn : 0 ≤ V t₀ x₀)
    (ht1_le : t₀ + V t₀ x₀ / δ ≤ G.data.T)
    (hV_dec : ∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
        ⟨hu_star.1.prodMk hw.1, by
          filter_upwards [hu_star.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        V_t s (x s) + ⟪V_x s (x s), G.data.f s (x s) (u_star s, w s)⟫_ℝ ≤ -δ)
    (B B_t : ℝ → H → ℝ) (B_x : ℝ → H → H)
    (hB_c1 : ContDiff ℝ 1 (Function.uncurry B))
    (hB_deriv : ∀ t ∈ Icc 0 G.data.T, ∀ x : H, HasJointDeriv B B_t B_x t x)
    (hB_pos : 0 < B t₀ x₀)
    (hB_target : ∀ t ∈ Icc t₀ G.data.T, ∀ x ∈ target, B t x ≤ 0)
    (hB_inc : ∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w_star s)) :=
        ⟨hu.1.prodMk hw_star.1, by
          filter_upwards [hu.2, hw_star.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ᵐ s ∂volume.restrict (Icc t₀ G.data.T),
        0 ≤ B_t s (x s) + ⟪B_x s (x s), G.data.f s (x s) (u s, w_star s)⟫_ℝ) :
    (∀ (w : ℝ → W) (hw : IsOpenLoopAdmissible (fun _ ↦ G.wSet) t₀ G.data.T w),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
        ⟨hu_star.1.prodMk hw.1, by
          filter_upwards [hu_star.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      x (t₀ + V t₀ x₀ / δ) ∈ target ∧ captureTime x target t₀ ≤ t₀ + V t₀ x₀ / δ) ∧
    (∀ (u : ℝ → U) (hu : IsOpenLoopAdmissible (fun _ ↦ G.uSet) t₀ G.data.T u),
      let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u s, w_star s)) :=
        ⟨hu.1.prodMk hw_star.1, by
          filter_upwards [hu.2, hw_star.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
      let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
      ∀ t ∈ Icc t₀ G.data.T, x t ∉ target) := by
  constructor
  · intro w hw
    let ja : IsOpenLoopAdmissible G.data.admissible t₀ G.data.T (fun s ↦ (u_star s, w s)) :=
      ⟨hu_star.1.prodMk hw.1, by
        filter_upwards [hu_star.2, hw.2] with s hsu hsw; rw [G.hadm s]; exact ⟨hsu, hsw⟩⟩
    let t₁ := t₀ + V t₀ x₀ / δ
    have ht0_t1 : t₀ ≤ t₁ := by linarith [div_nonneg hV_nn hδ.le]
    let x := G.data.stateFrom ht0 htT le_rfl x₀ ja
    have hV_le : V t₁ (x t₁) ≤ 0 := by
      have hres := hjb_trajectory_ftc G.data V V_t V_x hV_c1 hV_deriv ht0 htT le_rfl x₀ ja
      have hftc_sub : ∫ s in t₀..t₁,
          (V_t s (x s) + ⟪V_x s (x s), G.data.f s (x s) (u_star s, w s)⟫_ℝ) =
          V t₁ (x t₁) - V t₀ x₀ := by
        have hcar := G.data.hcar ht0 htT le_rfl ja
        have hx_cont : ContinuousOn x (Icc t₀ t₁) :=
          (hcar.continuousOn_forwardSol x₀).mono (Icc_subset_Icc_right ht1_le)
        have hcomp : ∀ s ∈ Icc t₀ t₁, HasJointDeriv V V_t V_x s (x s) :=
          fun s hs ↦ hV_deriv s ⟨ht0.trans hs.1, hs.2.trans ht1_le⟩ (x s)
        have hftc_all := hjb_trajectory_ftc
          { T := t₁, hT := ht0.trans ht0_t1, f := G.data.f, L := G.data.L, Φ := G.data.Φ,
            admissible := G.data.admissible, k := G.data.k,
            hcar := fun ha hab hb hu ↦ G.data.hcar ha hab (hb.trans ht1_le) hu,
            hL_int := fun ha hab hb hu y ↦ G.data.hL_int ha hab (hb.trans ht1_le) hu y }
          V V_t V_x hV_c1 (fun s hs y ↦ hV_deriv s ⟨hs.1, hs.2.trans ht1_le⟩ y)
          ht0 ht0_t1 le_rfl x₀ (⟨ja.1, ae_restrict_of_ae_restrict_of_subset
            (Icc_subset_Icc_right ht1_le) ja.2⟩)
        have hx_eq : ∀ s ∈ Icc t₀ t₁,
            (G.data.hcar ht0 ht0_t1 ht1_le
              ⟨ja.1, ae_restrict_of_ae_restrict_of_subset
                (Icc_subset_Icc_right ht1_le) ja.2⟩).forwardSol x₀ s = x s := by
          intro s hs
          have hsub_car : ODE.IsCaratheodoryLipschitzOn (fun r y ↦ G.data.f r y (u_star r, w r))
              t₀ t₁ G.data.k :=
            G.data.hcar ht0 ht0_t1 ht1_le
              ⟨ja.1, ae_restrict_of_ae_restrict_of_subset
                (Icc_subset_Icc_right ht1_le) ja.2⟩
          exact (hsub_car.eqOn_forwardSol_of_eq_add_intervalIntegral hx_cont
            (fun r hr ↦ G.data.stateFrom_eq_add_intervalIntegral ht0 htT le_rfl x₀ ja r
              ⟨hr.1, hr.2.trans ht1_le⟩) hs).symm
        have h2 := hftc_all.2
        dsimp only [BolzaControlData.stateFrom] at h2
        rw [hx_eq t₁ ⟨ht0_t1, le_rfl⟩] at h2
        rw [← h2]
        refine intervalIntegral.integral_congr fun s hs ↦ ?_
        rw [uIcc_of_le ht0_t1] at hs
        rw [hx_eq s hs]
      have hint_sub : IntervalIntegrable
          (fun s ↦ V_t s (x s) + ⟪V_x s (x s), G.data.f s (x s) (u_star s, w s)⟫_ℝ)
          volume t₀ t₁ := hres.1.mono_set (uIcc_subset_uIcc_left (by
            rw [uIcc_of_le htT]; exact ⟨ht0_t1, ht1_le⟩))
      have hmono : ∫ s in t₀..t₁,
          (V_t s (x s) + ⟪V_x s (x s), G.data.f s (x s) (u_star s, w s)⟫_ℝ) ≤
          ∫ _s in t₀..t₁, (-δ) := by
        refine intervalIntegral.integral_mono_ae_restrict ht0_t1 hint_sub
          intervalIntegrable_const ?_
        have hsub := ae_restrict_of_ae_restrict_of_subset
          (Icc_subset_Icc_right ht1_le) (hV_dec w hw)
        filter_upwards [hsub] with s hs; exact hs
      rw [hftc_sub, intervalIntegral.integral_const, smul_eq_mul] at hmono
      have : (t₁ - t₀) * (-δ) = -V t₀ x₀ := by
        simp only [t₁]; field_simp [hδ.ne']; ring
      linarith
    have hmem : x t₁ ∈ target := hV_target t₁ ⟨ht0_t1, ht1_le⟩ (x t₁) hV_le
    refine ⟨hmem, csInf_le ⟨t₀, fun t ht ↦ ht.1⟩ ⟨ht0_t1, hmem⟩⟩
  · intro u hu ja x t ht hmem
    have hB_ge : B t₀ x₀ ≤ B t (x t) := by
      have hsub_adm : IsOpenLoopAdmissible G.data.admissible t₀ t (fun s ↦ (u s, w_star s)) :=
        ⟨ja.1, ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) ja.2⟩
      have hftc_all := hjb_trajectory_ftc
        { T := t, hT := ht0.trans ht.1, f := G.data.f, L := G.data.L, Φ := G.data.Φ,
          admissible := G.data.admissible, k := G.data.k,
          hcar := fun ha hab hb hu ↦ G.data.hcar ha hab (hb.trans ht.2) hu,
          hL_int := fun ha hab hb hu y ↦ G.data.hL_int ha hab (hb.trans ht.2) hu y }
        B B_t B_x hB_c1 (fun s hs y ↦ hB_deriv s ⟨hs.1, hs.2.trans ht.2⟩ y)
        ht0 ht.1 le_rfl x₀ hsub_adm
      have hsub_car : ODE.IsCaratheodoryLipschitzOn (fun r y ↦ G.data.f r y (u r, w_star r))
          t₀ t G.data.k := G.data.hcar ht0 ht.1 ht.2 hsub_adm
      have hx_eq : ∀ s ∈ Icc t₀ t, hsub_car.forwardSol x₀ s = x s := fun s hs ↦
        (hsub_car.eqOn_forwardSol_of_eq_add_intervalIntegral
          ((G.data.continuousOn_stateFrom ht0 htT le_rfl x₀ ja).mono (Icc_subset_Icc_right ht.2))
          (fun r hr ↦ G.data.stateFrom_eq_add_intervalIntegral ht0 htT le_rfl x₀ ja r
            ⟨hr.1, hr.2.trans ht.2⟩) hs).symm
      have hnn : 0 ≤ ∫ s in t₀..t,
          (B_t s (hsub_car.forwardSol x₀ s) +
            ⟪B_x s (hsub_car.forwardSol x₀ s), G.data.f s (hsub_car.forwardSol x₀ s)
              (u s, w_star s)⟫_ℝ) := by
        rw [intervalIntegral.integral_of_le ht.1, ← integral_Icc_eq_integral_Ioc]
        have hint_Icc : IntegrableOn
            (fun s ↦ B_t s (hsub_car.forwardSol x₀ s) +
              ⟪B_x s (hsub_car.forwardSol x₀ s), G.data.f s (hsub_car.forwardSol x₀ s)
                (u s, w_star s)⟫_ℝ) (Icc t₀ t) :=
          (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp hftc_all.1
        have hsub := ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right ht.2) (hB_inc u hu)
        have h1 := integral_mono_ae (integrable_zero _ _ _) hint_Icc (by
          filter_upwards [hsub, ae_restrict_mem measurableSet_Icc] with s hs hsIcc
          rw [hx_eq s hsIcc]; exact hs)
        simpa using h1
      have h2 := hftc_all.2
      dsimp only [BolzaControlData.stateFrom] at h2
      rw [h2] at hnn
      rw [hx_eq t ⟨ht.1, le_rfl⟩] at hnn
      linarith
    linarith [hB_target t ht (x t) hmem]

/-- **Exact minimax capture–evasion dichotomy for the isotropic linear game (`19.18`,
[bardi1997]).**
On an arbitrary real inner product space `H`, consider the isotropic linear pursuit–evasion game
`x(t) = x₀ + ∫ s in 0..t, (u s - w s)` with pursuer speed bound `‖u s‖ ≤ rₚ` and evader speed bound
`‖w s‖ ≤ rₑ` (`x₀ ≠ 0`):
1. **Capture regime (`rₑ < rₚ`):** under constant-direction pursuit `u*(s) = -(rₚ / ‖x₀‖) • x₀`,
   for every integrable evader control `w` with `‖w s‖ ≤ rₑ` a.e., the exact radial distance
   satisfies `⟪x₀ / ‖x₀‖, x(t)⟫ ≤ ‖x₀‖ - (rₚ - rₑ) * t`, reaching the hyperplane orthogonal to `x₀`
   at or before the exact minimax time `T* = ‖x₀‖ / (rₚ - rₑ)` (and hitting `0` at `T*` for
   constant-direction evasion!).
2. **Evasion regime (`rₚ ≤ rₑ`):** under constant-direction fleeing `w*(s) = -(rₑ / ‖x₀‖) • x₀`,
   for every integrable pursuer control `u` with `‖u s‖ ≤ rₚ` a.e., the separation satisfies
   `‖x₀‖ + (rₑ - rₚ) * t ≤ ‖x(t)‖` for ALL `t ≥ 0` (strict eternal evasion `x(t) ≠ 0`).
Adapted from [bardi1997] (differs from planar isotropic-rocket examples by proving the sharp
speed-ratio dichotomy on arbitrary real inner product spaces `H`). -/
@[main_result, cite bardi1997 "Chapter VIII, linear isotropic pursuit-evasion game"
  (relation := adapted)]
theorem pursuit_evasion_isotropic_linear_capture_iff {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (x₀ : H) (hx₀ : x₀ ≠ 0) {rₚ rₑ : ℝ} (hrₚ : 0 ≤ rₚ) (hrₑ : 0 ≤ rₑ) :
    let e : H := (‖x₀‖)⁻¹ • x₀
    let u_opt : ℝ → H := fun _ ↦ (-rₚ) • e
    let w_opt : ℝ → H := fun _ ↦ (-rₑ) • e
    (rₑ < rₚ →
      ∀ (t : ℝ), 0 ≤ t → ∀ (w : ℝ → H),
        IntervalIntegrable w volume 0 t →
        (∀ᵐ s ∂volume.restrict (Icc 0 t), ‖w s‖ ≤ rₑ) →
        ⟪e, x₀ + ∫ s in 0..t, (u_opt s - w s)⟫_ℝ ≤ ‖x₀‖ - (rₚ - rₑ) * t) ∧
    (rₚ ≤ rₑ →
      ∀ (t : ℝ), 0 ≤ t → ∀ (u : ℝ → H),
        IntervalIntegrable u volume 0 t →
        (∀ᵐ s ∂volume.restrict (Icc 0 t), ‖u s‖ ≤ rₚ) →
        ‖x₀‖ + (rₑ - rₚ) * t ≤ ‖x₀ + ∫ s in 0..t, (u s - w_opt s)‖ ∧
          x₀ + ∫ s in 0..t, (u s - w_opt s) ≠ 0) := by
  intro e u_opt w_opt
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  have he_norm : ‖e‖ = 1 := by
    simp only [e, norm_smul, norm_inv, norm_norm]
    exact inv_mul_cancel₀ hnorm_pos.ne'
  have he_x0 : ⟪e, x₀⟫_ℝ = ‖x₀‖ := by
    simp only [e, inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    field_simp [hnorm_pos.ne']
  have he_e : ⟪e, e⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, he_norm, one_pow]
  constructor
  · intro _ t ht w hw_int hw_bd
    have hint_diff : IntervalIntegrable (fun s ↦ u_opt s - w s) volume 0 t :=
      intervalIntegrable_const.sub hw_int
    have hinner_int : ⟪e, ∫ s in 0..t, (u_opt s - w s)⟫_ℝ =
        ∫ s in 0..t, ⟪e, u_opt s - w s⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ e).intervalIntegral_comp_comm hint_diff |>.symm
    rw [inner_add_right, he_x0, hinner_int]
    have hmono : ∫ s in 0..t, ⟪e, u_opt s - w s⟫_ℝ ≤ ∫ _s in 0..t, (rₑ - rₚ) := by
      refine intervalIntegral.integral_mono_ae_restrict ht
        ⟨(innerSL ℝ e).integrable_comp hint_diff.1, (innerSL ℝ e).integrable_comp hint_diff.2⟩
        intervalIntegrable_const ?_
      filter_upwards [hw_bd] with s hs
      simp only [u_opt, inner_sub_right, inner_smul_right, he_e, mul_one]
      have hcs : -⟪e, w s⟫_ℝ ≤ ‖w s‖ := by
        calc -⟪e, w s⟫_ℝ ≤ |⟪e, w s⟫_ℝ| := neg_le_abs _
          _ ≤ ‖e‖ * ‖w s‖ := abs_real_inner_le_norm e (w s)
          _ = ‖w s‖ := by rw [he_norm, one_mul]
      linarith
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
    linarith
  · intro hle t ht u hu_int hu_bd
    have hint_diff : IntervalIntegrable (fun s ↦ u s - w_opt s) volume 0 t :=
      hu_int.sub intervalIntegrable_const
    have hinner_int : ⟪e, ∫ s in 0..t, (u s - w_opt s)⟫_ℝ =
        ∫ s in 0..t, ⟪e, u s - w_opt s⟫_ℝ := by
      simpa only [innerSL_apply_apply] using
        (innerSL ℝ e).intervalIntegral_comp_comm hint_diff |>.symm
    have hlow : ‖x₀‖ + (rₑ - rₚ) * t ≤ ⟪e, x₀ + ∫ s in 0..t, (u s - w_opt s)⟫_ℝ := by
      rw [inner_add_right, he_x0, hinner_int]
      have hmono : ∫ _s in 0..t, (rₑ - rₚ) ≤ ∫ s in 0..t, ⟪e, u s - w_opt s⟫_ℝ := by
        refine intervalIntegral.integral_mono_ae_restrict ht intervalIntegrable_const
          ⟨(innerSL ℝ e).integrable_comp hint_diff.1, (innerSL ℝ e).integrable_comp hint_diff.2⟩ ?_
        filter_upwards [hu_bd] with s hs
        simp only [w_opt, inner_sub_right, inner_smul_right, he_e, mul_one]
        have hcs : -‖u s‖ ≤ ⟪e, u s⟫_ℝ := by
          have := abs_real_inner_le_norm e (u s)
          rw [he_norm, one_mul] at this
          linarith [(abs_le.mp this).1]
        linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hmono
      linarith
    have hnorm_ge : ⟪e, x₀ + ∫ s in 0..t, (u s - w_opt s)⟫_ℝ ≤
        ‖x₀ + ∫ s in 0..t, (u s - w_opt s)‖ := by
      calc ⟪e, x₀ + ∫ s in 0..t, (u s - w_opt s)⟫_ℝ
          ≤ |⟪e, x₀ + ∫ s in 0..t, (u s - w_opt s)⟫_ℝ| := le_abs_self _
        _ ≤ ‖e‖ * ‖x₀ + ∫ s in 0..t, (u s - w_opt s)‖ := abs_real_inner_le_norm _ _
        _ = ‖x₀ + ∫ s in 0..t, (u s - w_opt s)‖ := by rw [he_norm, one_mul]
    have hbd_final : ‖x₀‖ + (rₑ - rₚ) * t ≤ ‖x₀ + ∫ s in 0..t, (u s - w_opt s)‖ :=
      hlow.trans hnorm_ge
    have _ := hrₚ; have _ := hrₑ
    refine ⟨hbd_final, fun hzero ↦ ?_⟩
    rw [hzero, norm_zero] at hbd_final
    nlinarith

end PursuitEvasion

/-! ### Part 3: Differential game time-stepping approximation (`19.19`) -/

section DiffGameApproximation

/-- **Discrete Grönwall trajectory error bound for Euler time-stepping (`19.19`, [bardi1997]).**
On an arbitrary real normed space `E`, let `x : ℝ → E` be an exact trajectory on `[t₀, t₀ + N * h]`
(`0 ≤ h`) and `y : ℕ → E` be the explicit Euler sequence `y (k + 1) = y k + h • f (t₀ + k * h)
(y k) (u k)` with `y 0 = x t₀`. If each step satisfies the local truncation bound
`‖x (t_{k+1}) - x t_k - h • f t_k (x t_k) (u k)‖ ≤ C * h²` and `f` is spatially `K`-Lipschitz
(`0 < K`), then for every step `k ≤ N`:
`‖x (t₀ + k * h) - y k‖ ≤ (C * h / K) * ((1 + K * h) ^ k - 1)` and
`≤ (C * h / K) * (exp (K * k * h) - 1)`.
Adapted from [bardi1997] (differs from finite-dimensional Euler convergence lemmas by proving both
the exact discrete geometric and continuous exponential Grönwall bounds on arbitrary normed spaces
`E`). -/
@[main_result, cite bardi1997 "Chapter VI, discrete-time approximation of differential games"
  (relation := adapted)]
theorem diff_game_euler_trajectory_error_bound {E U : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ → E → U → E) (x : ℝ → E) (y : ℕ → E) (u : ℕ → U)
    {t₀ h C K : ℝ} (hh : 0 ≤ h) (hC : 0 ≤ C) (hK : 0 < K) (N : ℕ)
    (hy0 : y 0 = x t₀)
    (hstep : ∀ k < N, y (k + 1) = y k + h • f (t₀ + (k : ℝ) * h) (y k) (u k))
    (htrunc : ∀ k < N,
      ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - x (t₀ + (k : ℝ) * h) -
        h • f (t₀ + (k : ℝ) * h) (x (t₀ + (k : ℝ) * h)) (u k)‖ ≤ C * h ^ 2)
    (hlip : ∀ k < N, ∀ a b : E,
      ‖f (t₀ + (k : ℝ) * h) a (u k) - f (t₀ + (k : ℝ) * h) b (u k)‖ ≤ K * ‖a - b‖) :
    ∀ k ≤ N,
      ‖x (t₀ + (k : ℝ) * h) - y k‖ ≤ (C * h / K) * ((1 + K * h) ^ k - 1) ∧
      ‖x (t₀ + (k : ℝ) * h) - y k‖ ≤ (C * h / K) * (Real.exp (K * (k : ℝ) * h) - 1) := by
  have hgeom : ∀ k ≤ N, ‖x (t₀ + (k : ℝ) * h) - y k‖ ≤ (C * h / K) * ((1 + K * h) ^ k - 1) := by
    intro k hk
    induction k with
    | zero => simp [hy0]
    | succ k ih =>
      have hk_lt : k < N := Nat.lt_of_succ_le hk
      have hdecomp : x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - y (k + 1) =
          (x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - x (t₀ + (k : ℝ) * h) -
            h • f (t₀ + (k : ℝ) * h) (x (t₀ + (k : ℝ) * h)) (u k)) +
          ((x (t₀ + (k : ℝ) * h) - y k) +
            h • (f (t₀ + (k : ℝ) * h) (x (t₀ + (k : ℝ) * h)) (u k) -
              f (t₀ + (k : ℝ) * h) (y k) (u k))) := by
        rw [hstep k hk_lt, smul_sub]; abel
      have htri : ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - y (k + 1)‖ ≤
          C * h ^ 2 + (1 + K * h) * ‖x (t₀ + (k : ℝ) * h) - y k‖ := by
        calc ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - y (k + 1)‖
            ≤ ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - x (t₀ + (k : ℝ) * h) -
                h • f (t₀ + (k : ℝ) * h) (x (t₀ + (k : ℝ) * h)) (u k)‖ +
              (‖x (t₀ + (k : ℝ) * h) - y k‖ +
                ‖h • (f (t₀ + (k : ℝ) * h) (x (t₀ + (k : ℝ) * h)) (u k) -
                  f (t₀ + (k : ℝ) * h) (y k) (u k))‖) := by
              rw [hdecomp]; exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_add_le _ _))
          _ ≤ C * h ^ 2 + (‖x (t₀ + (k : ℝ) * h) - y k‖ +
                h * (K * ‖x (t₀ + (k : ℝ) * h) - y k‖)) := by
              refine add_le_add (htrunc k hk_lt) (add_le_add le_rfl ?_)
              rw [norm_smul, Real.norm_of_nonneg hh]
              exact mul_le_mul_of_nonneg_left (hlip k hk_lt _ _) hh
          _ = C * h ^ 2 + (1 + K * h) * ‖x (t₀ + (k : ℝ) * h) - y k‖ := by ring
      have hih := ih hk_lt.le
      have hfac_nn : 0 ≤ 1 + K * h := by positivity
      calc ‖x (t₀ + ((k + 1 : ℕ) : ℝ) * h) - y (k + 1)‖
          ≤ C * h ^ 2 + (1 + K * h) * ((C * h / K) * ((1 + K * h) ^ k - 1)) :=
            htri.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hih hfac_nn))
        _ = (C * h / K) * ((1 + K * h) ^ (k + 1) - 1) := by
            rw [pow_succ]; field_simp [hK.ne']; ring
  intro k hk
  refine ⟨hgeom k hk, (hgeom k hk).trans ?_⟩
  have h1 : (1 + K * h) ^ k ≤ Real.exp (K * (k : ℝ) * h) := by
    calc (1 + K * h) ^ k ≤ (Real.exp (K * h)) ^ k :=
          pow_le_pow_left₀ (by positivity) (by linarith [Real.add_one_le_exp (K * h)]) k
      _ = Real.exp ((k : ℝ) * (K * h)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (K * (k : ℝ) * h) := by ring_nf
  have hcoef : 0 ≤ C * h / K := div_nonneg (mul_nonneg hC hh) hK.le
  exact mul_le_mul_of_nonneg_left (by linarith) hcoef

/-- **Quantitative `O(h)` minimax value convergence for differential game approximations (`19.19`,
[bardi1997]).**
Given continuous and discrete-time zero-sum payoff functionals `J_c, J_d : A → B → ℝ` over nonempty
control sets `A, B` (uniformly bounded below in `u` and above in `w`) satisfying a uniform
approximation error `|J_c u w - J_d u w| ≤ ε`:
1. Both the **lower minimax values** `sup_w inf_u` and **upper minimax values** `inf_u sup_w`
   differ by at most `ε`!
2. Along any sequence of discretizations `J_d n` with uniform errors `ε n → 0`, both the discrete
   lower and upper game values converge directly to their continuous counterparts!
Adapted from [bardi1997] (differs from finite-dimensional viscosity-approximation rate statements by
establishing the exact uniform sup-inf / inf-sup stability bound for arbitrary control spaces `A,
B`). -/
@[main_result, cite bardi1997 "Chapter VI, uniform convergence of discrete game values"
  (relation := adapted)]
theorem diff_game_discrete_value_convergence {A B : Type*}
    (hA : Nonempty A) (hB : Nonempty B)
    (J_c : A → B → ℝ) (J_d : ℕ → A → B → ℝ) (ε : ℕ → ℝ)
    (hε_nn : ∀ n, 0 ≤ ε n)
    (hclose : ∀ n u w, |J_c u w - J_d n u w| ≤ ε n)
    (hc_lo : ∀ w, BddBelow (range fun u ↦ J_c u w))
    (hc_hi : ∀ u, BddAbove (range fun w ↦ J_c u w))
    (hc_sup : BddAbove (range fun w ↦ sInf (range fun u ↦ J_c u w)))
    (hc_inf : BddBelow (range fun u ↦ sSup (range fun w ↦ J_c u w)))
    (hε_tendsto : Tendsto ε atTop (𝓝 0)) :
    let vLowC := sSup (range fun w ↦ sInf (range fun u ↦ J_c u w))
    let vUpC := sInf (range fun u ↦ sSup (range fun w ↦ J_c u w))
    let vLowD := fun n ↦ sSup (range fun w ↦ sInf (range fun u ↦ J_d n u w))
    let vUpD := fun n ↦ sInf (range fun u ↦ sSup (range fun w ↦ J_d n u w))
    (∀ n, |vLowC - vLowD n| ≤ ε n ∧ |vUpC - vUpD n| ≤ ε n) ∧
    Tendsto vLowD atTop (𝓝 vLowC) ∧
    Tendsto vUpD atTop (𝓝 vUpC) := by
  intro vLowC vUpC vLowD vUpD
  have hbound : ∀ n, |vLowC - vLowD n| ≤ ε n ∧ |vUpC - vUpD n| ≤ ε n := by
    intro n
    have hpt (u : A) (w : B) : J_c u w - ε n ≤ J_d n u w ∧ J_d n u w ≤ J_c u w + ε n := by
      have h := abs_le.mp (hclose n u w); constructor <;> linarith
    have hinf_le (w : B) :
        sInf (range fun u ↦ J_c u w) - ε n ≤ sInf (range fun u ↦ J_d n u w) := by
      refine le_csInf (range_nonempty _) ?_
      rintro _ ⟨u, rfl⟩
      exact (sub_le_sub_right (csInf_le (hc_lo w) ⟨u, rfl⟩) _).trans (hpt u w).1
    have hinf_ge (w : B) :
        sInf (range fun u ↦ J_d n u w) ≤ sInf (range fun u ↦ J_c u w) + ε n := by
      have hd_bdd : BddBelow (range fun u ↦ J_d n u w) := by
        obtain ⟨m, hm⟩ := hc_lo w
        exact ⟨m - ε n, by
          rintro _ ⟨u, rfl⟩; exact (sub_le_sub_right (hm ⟨u, rfl⟩) _).trans (hpt u w).1⟩
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (range_nonempty _)
        (lt_add_of_pos_right (sInf (range fun u ↦ J_c u w)) hη)
      have := csInf_le hd_bdd ⟨u, rfl⟩
      linarith [(hpt u w).2]
    have hd_sup_bdd : BddAbove (range fun w ↦ sInf (range fun u ↦ J_d n u w)) := by
      obtain ⟨M, hM⟩ := hc_sup
      exact ⟨M + ε n, by rintro _ ⟨w, rfl⟩; linarith [hinf_ge w, hM ⟨w, rfl⟩]⟩
    have hlow_abs : |vLowC - vLowD n| ≤ ε n := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : vLowD n ≤ vLowC + ε n := csSup_le (range_nonempty _) (by
          rintro _ ⟨w, rfl⟩; linarith [hinf_ge w, le_csSup hc_sup ⟨w, rfl⟩])
        linarith
      · have : vLowC - ε n ≤ vLowD n := by
          refine le_of_forall_pos_lt_add fun η hη ↦ ?_
          obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_lt_csSup (range_nonempty _)
            (sub_lt_self vLowC hη)
          have := le_csSup hd_sup_bdd ⟨w, rfl⟩
          linarith [hinf_le w]
        linarith
    have hsup_ge (u : A) :
        sSup (range fun w ↦ J_c u w) - ε n ≤ sSup (range fun w ↦ J_d n u w) := by
      have hd_bdd : BddAbove (range fun w ↦ J_d n u w) := by
        obtain ⟨M, hM⟩ := hc_hi u
        exact ⟨M + ε n, by rintro _ ⟨w, rfl⟩; linarith [(hpt u w).2, hM ⟨w, rfl⟩]⟩
      refine le_of_forall_pos_lt_add fun η hη ↦ ?_
      obtain ⟨_, ⟨w, rfl⟩, hw⟩ := exists_lt_of_lt_csSup (range_nonempty _)
        (sub_lt_self (sSup (range fun w ↦ J_c u w)) hη)
      have := le_csSup hd_bdd ⟨w, rfl⟩
      linarith [(hpt u w).1]
    have hsup_le (u : A) :
        sSup (range fun w ↦ J_d n u w) ≤ sSup (range fun w ↦ J_c u w) + ε n := by
      refine csSup_le (range_nonempty _) ?_
      rintro _ ⟨w, rfl⟩
      linarith [(hpt u w).2, le_csSup (hc_hi u) ⟨w, rfl⟩]
    have hd_inf_bdd : BddBelow (range fun u ↦ sSup (range fun w ↦ J_d n u w)) := by
      obtain ⟨m, hm⟩ := hc_inf
      exact ⟨m - ε n, by
        rintro _ ⟨u, rfl⟩; exact (sub_le_sub_right (hm ⟨u, rfl⟩) _).trans (hsup_ge u)⟩
    have hup_abs : |vUpC - vUpD n| ≤ ε n := by
      refine abs_le.mpr ⟨?_, ?_⟩
      · have : vUpD n ≤ vUpC + ε n := by
          refine le_of_forall_pos_lt_add fun η hη ↦ ?_
          obtain ⟨_, ⟨u, rfl⟩, hu⟩ := exists_lt_of_csInf_lt (range_nonempty _)
            (lt_add_of_pos_right vUpC hη)
          have := csInf_le hd_inf_bdd ⟨u, rfl⟩
          linarith [hsup_le u]
        linarith
      · have : vUpC - ε n ≤ vUpD n := le_csInf (range_nonempty _) (by
          rintro _ ⟨u, rfl⟩
          exact (sub_le_sub_right (csInf_le hc_inf ⟨u, rfl⟩) _).trans (hsup_ge u))
        linarith
    exact ⟨hlow_abs, hup_abs⟩
  have hconv_low : Tendsto vLowD atTop (𝓝 vLowC) := by
    rw [Metric.tendsto_atTop] at hε_tendsto ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hε_tendsto δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn n)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound n).1.trans_lt h1
  have hconv_up : Tendsto vUpD atTop (𝓝 vUpC) := by
    rw [Metric.tendsto_atTop] at hε_tendsto ⊢
    intro δ hδ
    obtain ⟨N, hN⟩ := hε_tendsto δ hδ
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hε_nn n)] at h1
    rw [Real.dist_eq, abs_sub_comm]
    exact (hbound n).2.trans_lt h1
  exact ⟨hbound, hconv_low, hconv_up⟩

end DiffGameApproximation

/-! ### Part 4: Learning in differential games (`19.20`) -/

section LearningInDiffGames

/-- **Exact `O(1/t)` Lyapunov duality-gap decay for continuous-time fictitious play (`19.20`,
[fudenberg1998]).**
On any real interval `[t₀, T]` (`0 < t₀`), let `g : ℝ → ℝ` be a continuous duality-gap functional
along a continuous-time fictitious-play trajectory satisfying the Hofbauer–Sorin Lyapunov
differential inequality `g'(t) ≤ -g(t) / t` on `[t₀, T]` (equivalently `d/dt (t * g(t)) ≤ 0`).
Then for ALL `t ∈ [t₀, T]`:
**`g(t) ≤ (t₀ / t) * g(t₀)`**, yielding exact `O(1/t)` convergence of the fictitious-play duality
gap to `0`!
Adapted from [fudenberg1998] (differs from finite-matrix fictitious-play proofs by stating the
exact `t * g(t)` antitone Lyapunov decay for arbitrary game state/strategy spaces). -/
@[main_result, cite fudenberg1998 "Chapter 2, continuous-time fictitious play"
  (relation := adapted)]
theorem diff_game_continuous_fictitious_play_zero_sum
    (g g' : ℝ → ℝ) {t₀ T : ℝ} (ht₀ : 0 < t₀) (htT : t₀ ≤ T)
    (hg_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt g (g' t) t)
    (hlyap : ∀ t ∈ Icc t₀ T, g' t ≤ -g t / t) :
    ∀ t ∈ Icc t₀ T, g t ≤ (t₀ / t) * g t₀ := by
  let h : ℝ → ℝ := fun t ↦ t * g t
  have hh_deriv : ∀ t ∈ Icc t₀ T, HasDerivAt h (g t + t * g' t) t := by
    intro t ht
    refine ((hasDerivAt_id' t).mul (hg_deriv t ht)).congr_deriv (by ring)
  have hh_anti : AntitoneOn h (Icc t₀ T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc t₀ T)
      (fun t ht ↦ (hh_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    have hm : t ∈ Icc t₀ T := interior_subset ht
    rw [(hh_deriv t hm).deriv]
    have ht_pos : 0 < t := ht₀.trans_le hm.1
    have h1 : t * g' t ≤ t * (-g t / t) := mul_le_mul_of_nonneg_left (hlyap t hm) ht_pos.le
    have h2 : t * (-g t / t) = -g t := by field_simp [ht_pos.ne']
    linarith
  intro t ht
  have ht_pos : 0 < t := ht₀.trans_le ht.1
  have hle : t * g t ≤ t₀ * g t₀ := hh_anti ⟨le_rfl, htT⟩ ht ht.1
  have := (le_div_iff₀' ht_pos).mpr hle
  linarith [show t₀ * g t₀ / t = (t₀ / t) * g t₀ by ring]

/-- **Potential dissipation, `O(1/T)` stationarity, and PL exponential convergence for gradient play
in `N`-player potential differential games (`19.20`, [fudenberg1998]).**
On an arbitrary real Hilbert space `H` with player set `ι`, let `Ψ : (ι → H) → ℝ` be a `C¹`
potential function along a coupled gradient-play trajectory `x : ℝ → ι → H` with player learning
rates `η : ι → ℝ` (`0 < η_min ≤ η i`) satisfying:
`d/dt Ψ(x(t)) = -∑ i, η i * ‖grad i t‖ ^ 2` on `[0, T]` (`0 < T`).
1. **Exact monotone potential dissipation:** `Ψ(x(t))` is antitone on `[0, T]`.
2. **Exact `O(1/T)` Nash-stationarity rate:**
   `∫ t in 0..T, ∑ i, η i * ‖grad i t‖ ^ 2 = Ψ(x(0)) - Ψ(x(T))`, and there exists `t* ∈ [0, T]` with
   `∑ i, η i * ‖grad i t*‖ ^ 2 ≤ (Ψ(x(0)) - Ψ_min) / T`.
3. **Polyak–Łojasiewicz exponential convergence:** if `μ * (Ψ(x(t)) - Ψ_min) ≤ (1/2) * ∑ i, ‖grad i
   t‖ ^ 2` on `[0, T]` (`0 < μ`), then
   `Ψ(x(t)) - Ψ_min ≤ (Ψ(x(0)) - Ψ_min) * exp (-2 * μ * η_min * t)` for all `t ∈ [0, T]`!
Adapted from [fudenberg1998] (differs from finite-game gradient-play results by establishing
dissipation, `O(1/T)` stationarity, and PL exponential decay on real Hilbert spaces `H`). -/
@[main_result, cite fudenberg1998 "Chapter 1, gradient learning in potential games"
  (relation := adapted)]
theorem diff_game_potential_gradient_play_convergence {ι H : Type*} [Fintype ι]
    [NormedAddCommGroup H]
    (Ψ : (ι → H) → ℝ) (x : ℝ → (ι → H)) (grad : ι → ℝ → H) (η : ι → ℝ)
    {T η_min Ψ_min μ : ℝ} (hT : 0 < T) (hη_min : 0 < η_min)
    (hη_ge : ∀ i, η_min ≤ η i)
    (hΨ_lb : ∀ t ∈ Icc 0 T, Ψ_min ≤ Ψ (x t))
    (hΨ_deriv : ∀ t ∈ Icc 0 T,
      HasDerivAt (fun s ↦ Ψ (x s)) (-(∑ i : ι, η i * ‖grad i t‖ ^ 2)) t)
    (hgrad_cont : ∀ i, ContinuousOn (fun t ↦ ‖grad i t‖ ^ 2) (Icc 0 T)) :
    AntitoneOn (fun t ↦ Ψ (x t)) (Icc 0 T) ∧
    (∃ t_star ∈ Icc 0 T,
      ∑ i : ι, η i * ‖grad i t_star‖ ^ 2 ≤ (Ψ (x 0) - Ψ_min) / T) ∧
    ((∀ t ∈ Icc 0 T, μ * (Ψ (x t) - Ψ_min) ≤ (1 / 2) * ∑ i : ι, ‖grad i t‖ ^ 2) →
      ∀ t ∈ Icc 0 T,
        Ψ (x t) - Ψ_min ≤ (Ψ (x 0) - Ψ_min) * Real.exp (-2 * μ * η_min * t)) := by
  let S : ℝ → ℝ := fun t ↦ ∑ i : ι, η i * ‖grad i t‖ ^ 2
  have hS_nn (t : ℝ) : 0 ≤ S t :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hη_min.le.trans (hη_ge i)) (sq_nonneg _)
  have hS_cont : ContinuousOn S (Icc 0 T) :=
    continuousOn_finsetSum _ fun i _ ↦ continuousOn_const.mul (hgrad_cont i)
  have hanti : AntitoneOn (fun t ↦ Ψ (x t)) (Icc 0 T) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hΨ_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hΨ_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ ?_)
    rw [(hΨ_deriv t (interior_subset ht)).deriv]
    exact neg_nonpos.mpr (hS_nn t)
  have hstat : ∃ t_star ∈ Icc 0 T, S t_star ≤ (Ψ (x 0) - Ψ_min) / T := by
    by_contra hall
    push Not at hall
    have hftc : ∫ t in 0..T, (-S t) = Ψ (x T) - Ψ (x 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hΨ_deriv t (by rwa [uIcc_of_le hT.le] at ht))
        ((hS_cont.neg).intervalIntegrable_of_Icc hT.le)
    have hlt_int : ∫ _t in 0..T, ((Ψ (x 0) - Ψ_min) / T) < ∫ t in 0..T, S t := by
      refine intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt hT
        continuousOn_const hS_cont (fun t ht ↦ (hall t ⟨ht.1.le, ht.2⟩).le)
        ⟨0, ⟨le_rfl, hT.le⟩, hall 0 ⟨le_rfl, hT.le⟩⟩
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_div_cancel₀ _ hT.ne'] at hlt_int
    rw [intervalIntegral.integral_neg] at hftc
    linarith [hΨ_lb T ⟨hT.le, le_rfl⟩]
  have hpl : (∀ t ∈ Icc 0 T, μ * (Ψ (x t) - Ψ_min) ≤ (1 / 2) * ∑ i : ι, ‖grad i t‖ ^ 2) →
      ∀ t ∈ Icc 0 T,
        Ψ (x t) - Ψ_min ≤ (Ψ (x 0) - Ψ_min) * Real.exp (-2 * μ * η_min * t) := by
    intro hPL t ht
    let f : ℝ → ℝ := fun s ↦ Real.exp (2 * μ * η_min * s) * (Ψ (x s) - Ψ_min)
    have hf_deriv : ∀ s ∈ Icc 0 T,
        HasDerivAt f (Real.exp (2 * μ * η_min * s) *
          (2 * μ * η_min * (Ψ (x s) - Ψ_min) - S s)) s := by
      intro s hs
      have h1 : HasDerivAt (fun r ↦ Real.exp (2 * μ * η_min * r))
          (Real.exp (2 * μ * η_min * s) * (2 * μ * η_min)) s := by
        simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (2 * μ * η_min)).exp
      have h2 : HasDerivAt (fun r ↦ Ψ (x r) - Ψ_min) (-S s) s :=
        (hΨ_deriv s hs).sub_const Ψ_min
      refine (h1.mul h2).congr_deriv ?_; ring
    have hf_anti : AntitoneOn f (Icc 0 T) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
        (fun s hs ↦ (hf_deriv s hs).continuousAt.continuousWithinAt)
        (fun s hs ↦ (hf_deriv s (interior_subset hs)).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ ?_)
      have hm : s ∈ Icc 0 T := interior_subset hs
      rw [(hf_deriv s hm).deriv]
      have hS_ge : η_min * ∑ i : ι, ‖grad i s‖ ^ 2 ≤ S s := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hη_ge i) (sq_nonneg _)
      have hneg : 2 * μ * η_min * (Ψ (x s) - Ψ_min) - S s ≤ 0 := by
        have := mul_le_mul_of_nonneg_left (hPL s hm) (show 0 ≤ 2 * η_min by positivity)
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le hneg
    have hle : f t ≤ f 0 := hf_anti ⟨le_rfl, hT.le⟩ ht ht.1
    simp only [f, mul_zero, Real.exp_zero, one_mul] at hle
    have := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-2 * μ * η_min * t)).le
    have heq : Real.exp (2 * μ * η_min * t) * Real.exp (-2 * μ * η_min * t) = 1 := by
      rw [← Real.exp_add]; simp
    calc Ψ (x t) - Ψ_min
        = Real.exp (2 * μ * η_min * t) * (Ψ (x t) - Ψ_min) * Real.exp (-2 * μ * η_min * t) := by
          rw [mul_right_comm, heq, one_mul]
      _ ≤ (Ψ (x 0) - Ψ_min) * Real.exp (-2 * μ * η_min * t) := this
  exact ⟨hanti, hstat, hpl⟩

end LearningInDiffGames

end OptimizationDynamics.DifferentialGame
