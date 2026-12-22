/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CorrelatedEquilibrium
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import OptimizationDynamics.Foundations.Analysis.Convex.Minimax
import OptimizationDynamics.Foundations.Topology.FixedPoint.Schauder
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.Game.StaticExistenceInfinite

/-!
# General Correlated and Coarse Correlated Equilibrium Existence (`10.03`)

We prove **direct** existence of correlated equilibria (`CE`) and coarse correlated equilibria
(`CCE`) — **without** embedding a Nash equilibrium — following [hart1989] and [aumann1974]:

1. **Direct finite-game CE existence (`exists_isCorrelatedEquilibrium_direct_sion`, `[hart1989]`):**
   For every finite game and every nonnegative deviation-weight matrix `y`, the finite Markov chain
   on each player's action set with off-diagonal rates `y i (j, k)` admits a stationary distribution
   `p_i ∈ simplex (A i)` via `schauder_fixedPoint`. Under `productDistribution p`, the weighted
   swap-regret functional vanishes identically (`= 0`). Applying `Minimax.sion_minimax` yields an
   exact correlated equilibrium directly.
2. **General measurable CE and CCE definitions (`IsMeasurableCE`, `IsMeasurableCCE`):**
   Defined for any probability measure `μ : ProbabilityMeasure (∀ j, A j)` on arbitrary measurable
   action spaces `A j` and measurable losses `ℓ i : (∀ j, A j) → ℝ` (requiring no gain over any
   Borel measurable swap `φ : A i → A i` or constant action `b : A i`).
3. **Infinite-action compact-metric CCE existence (`exists_isMeasurableCCE_compact`,
   `[hart1989]`):**
   Direct Sion minimax proof on `ProbabilityMeasure (∀ j, A j)` embedded in
   `WeakDual ℝ ((∀ j, A j) →ᵇ ℝ)`.
4. **Infinite-action compact-metric Borel-measurable CE existence (`exists_isMeasurableCE_compact`,
   `[hart1989]`):**
   Finite `ε_n`-net discretization using `exists_isCorrelatedEquilibrium_direct_sion`, weak-*
   compactness of `ProbabilityMeasure (∀ j, A j)`, nonnegative continuous test functions, Borel
   measure regularity, and uniform finite-range measurable approximation of every Borel swap
   `φ : A i → A i`.
-/

@[expose] public section

open Filter Finset MeasureTheory Set Topology
open scoped BoundedContinuousFunction

namespace OptimizationDynamics.Game

section DirectFiniteSion

/-- **Existence of a stationary distribution for a finite nonnegative transition-rate matrix.**
Given `y : A → A → ℝ` with `y j k ≥ 0`, there exists `p ∈ simplex A` satisfying global balance
`∑ j, p j * y j k = p k * ∑ m, y k m` for every `k : A`. -/
private lemma exists_stationary_of_rates {A : Type*} [Fintype A] [Nonempty A]
    (y : A → A → ℝ) (hy : ∀ j k, 0 ≤ y j k) :
    ∃ p ∈ simplex A, ∀ k, ∑ j, p j * y j k = p k * ∑ m, y k m := by
  classical
  let lam : ℝ := 1 + ∑ j, ∑ k, y j k
  have hlam : 0 < lam := by
    have hnn : 0 ≤ ∑ j, ∑ k, y j k := sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ hy j k
    linarith
  have hrow_le : ∀ j, ∑ m, y j m ≤ lam := fun j ↦ by
    have h1 : ∑ m, y j m ≤ ∑ j', ∑ k, y j' k :=
      single_le_sum (fun j' _ ↦ sum_nonneg fun k _ ↦ hy j' k) (mem_univ j)
    linarith
  let M : A → A → ℝ := fun j k ↦ (if j = k then 1 - lam⁻¹ * ∑ m, y j m else 0) + lam⁻¹ * y j k
  have hM_nn : ∀ j k, 0 ≤ M j k := fun j k ↦ by
    dsimp only [M]
    split_ifs with h
    · have h1 : lam⁻¹ * ∑ m, y j m ≤ 1 := by
        rw [inv_mul_le_iff₀ hlam, mul_one]; exact hrow_le j
      have h2 : 0 ≤ lam⁻¹ * y j k := mul_nonneg (inv_nonneg.mpr hlam.le) (hy j k)
      linarith
    · simp only [zero_add]; exact mul_nonneg (inv_nonneg.mpr hlam.le) (hy j k)
  have hM_row : ∀ j, ∑ k, M j k = 1 := fun j ↦ by
    dsimp only [M]
    rw [sum_add_distrib, sum_ite_eq, ← mul_sum]
    simp
  let T : (A → ℝ) → (A → ℝ) := fun p k ↦ ∑ j, p j * M j k
  have hmaps : MapsTo T (simplex A) (simplex A) := by
    intro p hp
    rw [mem_simplex]
    refine ⟨fun k ↦ sum_nonneg fun j _ ↦ mul_nonneg (nonneg_of_mem_simplex hp j) (hM_nn j k), ?_⟩
    dsimp only [T]
    rw [sum_comm]
    simp_rw [← mul_sum, hM_row, mul_one]
    exact sum_eq_one_of_mem_simplex hp
  have hcont : ContinuousOn T (simplex A) :=
    (continuous_pi fun k ↦ continuous_finsetSum univ fun j _ ↦
      (continuous_apply j).mul continuous_const).continuousOn
  obtain ⟨p, hp, hfix⟩ := schauder_fixedPoint convex_simplex isCompact_simplex
    ⟨simplexBarycenter A, simplexBarycenter_mem_simplex⟩ hmaps hcont
  refine ⟨p, hp, fun k ↦ ?_⟩
  have hk := congrFun hfix k
  dsimp only [T, M] at hk
  have hrew : (∑ j, p j * ((if j = k then 1 - lam⁻¹ * ∑ m, y j m else 0) + lam⁻¹ * y j k)) =
      p k * (1 - lam⁻¹ * ∑ m, y k m) + ∑ j, p j * (lam⁻¹ * y j k) := by
    simp_rw [mul_add, sum_add_distrib, mul_ite, mul_zero]
    simp
  rw [hrew] at hk
  have hbal : lam⁻¹ * ∑ j, p j * y j k = lam⁻¹ * (p k * ∑ m, y k m) := by
    have h1 : ∑ j, p j * (lam⁻¹ * y j k) = lam⁻¹ * ∑ j, p j * y j k := by
      rw [mul_sum]; exact sum_congr rfl fun j _ ↦ by ring
    have h2 : p k * (1 - lam⁻¹ * ∑ m, y k m) = p k - lam⁻¹ * (p k * ∑ m, y k m) := by ring
    rw [h1, h2] at hk
    linarith
  exact mul_left_cancel₀ (inv_ne_zero hlam.ne') hbal

/-- **Direct Hart–Schmeidler finite-game correlated equilibrium existence (`10.03`, [hart1989]).**
Proved **without** embedding a Nash equilibrium, by combining stationary distributions of
playerwise Markov chains with `Minimax.sion_minimax`. This differs from [hart1989] Theorem 1 by
using `schauder_fixedPoint` for the stationary distribution and `Minimax.sion_minimax` directly on
the swap-pair simplex. -/
@[main_result, cite hart1989 "Theorem 1, direct existence of correlated equilibria"
    (relation := adapted)]
theorem exists_isCorrelatedEquilibrium_direct_sion {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {A : ι → Type*} [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (ℓ : ι → (∀ j, A j) → ℝ) :
    ∃ μ, IsCorrelatedEquilibrium ℓ μ := by
  classical
  let D := Σ i : ι, A i × A i
  let f : ((∀ j, A j) → ℝ) → (D → ℝ) → ℝ := fun μ w ↦
    ∑ d : D, w d * ∑ a : ∀ j, A j,
      if a d.1 = d.2.1 then μ a * (ℓ d.1 a - ℓ d.1 (deviate a d.1 d.2.2)) else 0
  have hDne : Nonempty D := by
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    obtain ⟨a₀⟩ := ‹∀ i, Nonempty (A i)› i₀
    exact ⟨⟨i₀, a₀, a₀⟩⟩
  have hmin : (⨅ μ ∈ simplex (∀ j, A j), ⨆ w ∈ simplex D, (f μ w : EReal)) =
      ⨆ w ∈ simplex D, ⨅ μ ∈ simplex (∀ j, A j), (f μ w : EReal) := by
    refine Minimax.sion_minimax ⟨simplexBarycenter _, simplexBarycenter_mem_simplex⟩
      isCompact_simplex convex_simplex convex_simplex ?_ ?_ ?_ ?_
    · intro w _
      exact (continuous_finsetSum univ fun d _ ↦ continuous_const.mul
        (continuous_finsetSum univ fun a _ ↦ by
          split_ifs
          · exact (continuous_apply a).mul continuous_const
          · exact continuous_const)).continuousOn.lowerSemicontinuousOn
    · intro w _
      refine (ConvexOn.quasiconvexOn ⟨convex_simplex, fun μ₁ _ μ₂ _ s t _ _ _ ↦ ?_⟩)
      dsimp only [f]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine le_of_eq (sum_congr rfl fun d _ ↦ ?_)
      rw [smul_eq_mul, smul_eq_mul, mul_left_comm s, mul_left_comm t, ← mul_add]
      congr 1; rw [mul_sum, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun a _ ↦ ?_
      split_ifs <;> (simp [Pi.add_apply, Pi.smul_apply]; try ring)
    · intro μ _
      exact (continuous_finsetSum univ fun d _ ↦
        (continuous_apply d).mul continuous_const).continuousOn.upperSemicontinuousOn
    · intro μ _
      refine (ConcaveOn.quasiconcaveOn ⟨convex_simplex, fun w₁ _ w₂ _ s t _ _ _ ↦ ?_⟩)
      dsimp only [f]
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine le_of_eq (sum_congr rfl fun d _ ↦ ?_)
      simp [Pi.add_apply, Pi.smul_apply]; ring
  have hrhs_le : (⨆ w ∈ simplex D, ⨅ μ ∈ simplex (∀ j, A j), (f μ w : EReal)) ≤ 0 := by
    refine iSup₂_le fun w hw ↦ ?_
    -- Build playerwise stationary distributions `p i` for rates `y i j k = w ⟨i, j, k⟩`
    have hstat : ∀ i : ι, ∃ p ∈ simplex (A i),
        ∀ k : A i, ∑ j : A i, p j * w ⟨i, j, k⟩ = p k * ∑ m : A i, w ⟨i, k, m⟩ :=
      fun i ↦ exists_stationary_of_rates (fun j k ↦ w ⟨i, j, k⟩)
        fun j k ↦ nonneg_of_mem_simplex hw ⟨i, j, k⟩
    choose p hp hbal using hstat
    let μ : (∀ j, A j) → ℝ := productDistribution p
    have hμ : μ ∈ simplex (∀ j, A j) := productDistribution_mem hp
    have hzero : f μ w = 0 := by
      dsimp only [f]
      rw [Fintype.sum_sigma]
      refine sum_eq_zero fun i _ ↦ ?_
      rw [Fintype.sum_prod_type]
      -- Rewrite the player-`i` sum using `Equiv.piSplitAt`
      have hsplit_self : ∀ (j : A i) (r : ∀ l : {l // l ≠ i}, A l.1),
          (Equiv.piSplitAt i A).symm (j, r) i = j := fun j r ↦ by
        simp [Equiv.piSplitAt]
      have hsplit_ne : ∀ (j : A i) (r : ∀ l : {l // l ≠ i}, A l.1) {l : ι} (hl : l ≠ i),
          (Equiv.piSplitAt i A).symm (j, r) l = r ⟨l, hl⟩ := fun j r _ hl ↦ by
        simp [Equiv.piSplitAt, hl]
      have hdev_split : ∀ (j k : A i) (r : ∀ l : {l // l ≠ i}, A l.1),
          deviate ((Equiv.piSplitAt i A).symm (j, r)) i k =
            (Equiv.piSplitAt i A).symm (k, r) := fun j k r ↦ by
        funext l
        by_cases hl : l = i
        · subst hl; simp [deviate_same, hsplit_self]
        · simp [deviate_of_ne _ hl, hsplit_ne _ _ hl]
      have hsplit : ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ *
            ∑ a : ∀ l, A l,
              (if a i = j then μ a * (ℓ i a - ℓ i (deviate a i k)) else 0) =
          ∑ r : (∀ l : {l // l ≠ i}, A l.1), (∏ l : {l // l ≠ i}, p l.1 (r l)) *
            ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ * p i j *
              (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                ℓ i ((Equiv.piSplitAt i A).symm (k, r))) := by
        have hstep : ∀ j k : A i,
            ∑ a : ∀ l, A l,
              (if a i = j then μ a * (ℓ i a - ℓ i (deviate a i k)) else 0) =
            ∑ r : (∀ l : {l // l ≠ i}, A l.1), (∏ l : {l // l ≠ i}, p l.1 (r l)) *
              (p i j * (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                ℓ i ((Equiv.piSplitAt i A).symm (k, r)))) := by
          intro j k
          rw [← Equiv.sum_comp (Equiv.piSplitAt i A).symm, Fintype.sum_prod_type,
            sum_eq_single j]
          · refine sum_congr rfl fun r _ ↦ ?_
            simp only [hsplit_self, ite_true, hdev_split]
            have hprod : μ ((Equiv.piSplitAt i A).symm (j, r)) =
                p i j * ∏ l : {l // l ≠ i}, p l.1 (r l) := by
              dsimp only [μ, productDistribution]
              rw [← Finset.mul_prod_erase univ _ (mem_univ i), hsplit_self]
              congr 1
              have hp1 : (∏ l : {l // l ≠ i}, p l.1 (r l)) =
                  ∏ l : {l // l ≠ i}, p l.1 ((Equiv.piSplitAt i A).symm (j, r) l.1) :=
                prod_congr rfl fun l _ ↦ by rw [hsplit_ne _ _ l.2]
              rw [hp1]
              exact Finset.prod_subtype (univ.erase i) (p := fun l ↦ l ≠ i)
                (fun l ↦ by simp) (fun l ↦ p l ((Equiv.piSplitAt i A).symm (j, r) l))
            rw [hprod]; ring
          · intro j' _ hj'
            exact sum_eq_zero fun r _ ↦ by simp [hsplit_self, hj']
          · simp
        calc ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ *
              ∑ a : ∀ l, A l,
                (if a i = j then μ a * (ℓ i a - ℓ i (deviate a i k)) else 0)
          _ = ∑ j : A i, ∑ k : A i, ∑ r : (∀ l : {l // l ≠ i}, A l.1),
              w ⟨i, j, k⟩ * ((∏ l : {l // l ≠ i}, p l.1 (r l)) *
                (p i j * (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                  ℓ i ((Equiv.piSplitAt i A).symm (k, r))))) := by
              simp_rw [hstep, mul_sum]
          _ = ∑ j : A i, ∑ r : (∀ l : {l // l ≠ i}, A l.1), ∑ k : A i,
                w ⟨i, j, k⟩ * ((∏ l : {l // l ≠ i}, p l.1 (r l)) *
                  (p i j * (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                    ℓ i ((Equiv.piSplitAt i A).symm (k, r))))) :=
              sum_congr rfl fun j _ ↦ sum_comm
          _ = ∑ r : (∀ l : {l // l ≠ i}, A l.1), ∑ j : A i, ∑ k : A i,
                w ⟨i, j, k⟩ * ((∏ l : {l // l ≠ i}, p l.1 (r l)) *
                  (p i j * (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                    ℓ i ((Equiv.piSplitAt i A).symm (k, r))))) := sum_comm
          _ = ∑ r : (∀ l : {l // l ≠ i}, A l.1), (∏ l : {l // l ≠ i}, p l.1 (r l)) *
                ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ * p i j *
                  (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
                    ℓ i ((Equiv.piSplitAt i A).symm (k, r))) := by
              symm
              refine sum_congr rfl fun r _ ↦ ?_
              rw [Finset.mul_sum]
              refine sum_congr rfl fun j _ ↦ ?_
              rw [Finset.mul_sum]
              exact sum_congr rfl fun k _ ↦ by ring
      rw [hsplit]
      refine sum_eq_zero fun r _ ↦ ?_
      have hinner : ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ * p i j *
            (ℓ i ((Equiv.piSplitAt i A).symm (j, r)) -
              ℓ i ((Equiv.piSplitAt i A).symm (k, r))) = 0 := by
        simp_rw [mul_sub, sum_sub_distrib]
        have h1 : ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ * p i j *
              ℓ i ((Equiv.piSplitAt i A).symm (j, r)) =
            ∑ j : A i, (p i j * ∑ k : A i, w ⟨i, j, k⟩) *
              ℓ i ((Equiv.piSplitAt i A).symm (j, r)) :=
          sum_congr rfl fun j _ ↦ by rw [mul_sum, sum_mul]; exact sum_congr rfl fun k _ ↦ by ring
        have h2 : ∑ j : A i, ∑ k : A i, w ⟨i, j, k⟩ * p i j *
              ℓ i ((Equiv.piSplitAt i A).symm (k, r)) =
            ∑ k : A i, (∑ j : A i, p i j * w ⟨i, j, k⟩) *
              ℓ i ((Equiv.piSplitAt i A).symm (k, r)) := by
          rw [sum_comm]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by ring
        rw [h1, h2]
        have heq : ∑ k : A i, (∑ j : A i, p i j * w ⟨i, j, k⟩) *
              ℓ i ((Equiv.piSplitAt i A).symm (k, r)) =
            ∑ k : A i, (p i k * ∑ m : A i, w ⟨i, k, m⟩) *
              ℓ i ((Equiv.piSplitAt i A).symm (k, r)) :=
          sum_congr rfl fun k _ ↦ by rw [hbal i k]
        rw [heq, sub_self]
      rw [hinner, mul_zero]
    exact (biInf_le (fun μ ↦ (f μ w : EReal)) hμ).trans (by rw [hzero]; rfl)
  have hinf_le : (⨅ μ ∈ simplex (∀ j, A j), ⨆ w ∈ simplex D, (f μ w : EReal)) ≤ 0 :=
    hmin ▸ hrhs_le
  -- Compactness gives an attaining `μ*` with `sup_w f μ* w ≤ 0`
  have hatt : ∃ μ ∈ simplex (∀ j, A j), ∀ d : D, f μ (Pi.single d 1) ≤ 0 := by
    let g : ((∀ j, A j) → ℝ) → ℝ := fun μ ↦
      Finset.univ.sup' ⟨Classical.arbitrary D, mem_univ _⟩ fun d : D ↦ f μ (Pi.single d 1)
    have hg_cont : Continuous g := by
      refine continuous_iff_continuousAt.mpr fun μ ↦ ContinuousAt.finset_sup'_apply _ fun d _ ↦ ?_
      exact (continuous_finsetSum univ fun d' _ ↦ continuous_const.mul
        (continuous_finsetSum univ fun a _ ↦ by
          split_ifs
          · exact (continuous_apply a).mul continuous_const
          · exact continuous_const)).continuousAt
    obtain ⟨μ, hμ, hμ_min⟩ := isCompact_simplex.exists_isMinOn
      ⟨simplexBarycenter _, simplexBarycenter_mem_simplex⟩ hg_cont.continuousOn
    refine ⟨μ, hμ, fun d ↦ ?_⟩
    have hg_le : (g μ : EReal) ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hpos_r : 0 < g μ := by exact_mod_cast hpos
      have hlb : (g μ : EReal) ≤ ⨅ ν ∈ simplex (∀ j, A j), ⨆ w ∈ simplex D, (f ν w : EReal) := by
        refine le_iInf₂ fun ν hν ↦ ?_
        have h1 : g μ ≤ g ν := hμ_min hν
        obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_eq_sup' ⟨Classical.arbitrary D, mem_univ _⟩
          fun d : D ↦ f ν (Pi.single d 1)
        have h2 : (f ν (Pi.single d₀ 1) : EReal) ≤ ⨆ w ∈ simplex D, (f ν w : EReal) :=
          le_biSup (fun w ↦ (f ν w : EReal)) (single_mem_simplex d₀)
        exact (by exact_mod_cast h1.trans_eq hd₀ : (g μ : EReal) ≤ _).trans h2
      have : (g μ : EReal) ≤ 0 := hlb.trans hinf_le
      exact not_lt_of_ge this hpos
    have hfd : f μ (Pi.single d 1) ≤ g μ := Finset.le_sup' (fun d' : D ↦ f μ (Pi.single d' 1))
      (mem_univ d)
    have hgr : g μ ≤ 0 := by exact_mod_cast hg_le
    exact hfd.trans hgr
  obtain ⟨μ, hμ, hce⟩ := hatt
  refine ⟨μ, isCorrelatedEquilibrium_iff_forall_sum_ite.mpr ⟨hμ, fun i j k ↦ ?_⟩⟩
  have h := hce ⟨i, j, k⟩
  dsimp only [f] at h
  rw [sum_eq_single (⟨i, j, k⟩ : D) (fun d _ hd ↦ by simp [Pi.single_eq_of_ne hd]) (by simp)] at h
  simp only [Pi.single_eq_same, one_mul] at h
  have heq : (∑ a : ∀ l, A l, if a i = j then μ a * (ℓ i (deviate a i k) - ℓ i a) else 0) =
      -(∑ a : ∀ l, A l, if a i = j then μ a * (ℓ i a - ℓ i (deviate a i k)) else 0) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun a _ ↦ by split_ifs <;> ring
  linarith

end DirectFiniteSion

section MeasurableCorrelated

private lemma continuous_deviate_const {ι : Type*} [DecidableEq ι] {A : ι → Type*}
    [∀ i, TopologicalSpace (A i)] (i : ι) (b : A i) :
    Continuous (fun a : ∀ j, A j ↦ deviate a i b) :=
  continuous_pi fun j ↦ by
    by_cases hj : j = i
    · subst hj
      have heq : (fun a : ∀ k, A k ↦ deviate a j b j) = fun _ ↦ b :=
        funext fun a ↦ deviate_same ..
      rw [heq]; exact continuous_const
    · have heq : (fun a : ∀ k, A k ↦ deviate a i b j) = fun a ↦ a j :=
        funext fun a ↦ deviate_of_ne a hj b
      rw [heq]; exact continuous_apply j

variable {ι : Type*} [Finite ι] [DecidableEq ι] {A : ι → Type*}
  [∀ i, MeasurableSpace (A i)]

/-- A probability measure `μ` on pure action profiles `∀ j, A j` is a **general measurable
correlated equilibrium** (`10.03`, [aumann1974]) if no player lowers its expected loss via any
measurable swap map `φ : A i → A i`. -/
def IsMeasurableCE
    (ℓ : ι → (∀ j, A j) → ℝ) (μ : ProbabilityMeasure (∀ j, A j)) : Prop :=
  ∀ i (φ : A i → A i), Measurable φ →
    ∫ a, ℓ i a ∂(μ : Measure (∀ j, A j)) ≤
      ∫ a, ℓ i (deviate a i (φ (a i))) ∂(μ : Measure (∀ j, A j))

/-- A probability measure `μ` on pure action profiles `∀ j, A j` is a **general measurable coarse
correlated equilibrium** (`10.03`) if no player lowers its expected loss by committing to a fixed
action `b : A i`. -/
def IsMeasurableCCE
    (ℓ : ι → (∀ j, A j) → ℝ) (μ : ProbabilityMeasure (∀ j, A j)) : Prop :=
  ∀ i (b : A i),
    ∫ a, ℓ i a ∂(μ : Measure (∀ j, A j)) ≤
      ∫ a, ℓ i (deviate a i b) ∂(μ : Measure (∀ j, A j))

omit [Finite ι] in
/-- Every measurable correlated equilibrium is a measurable coarse correlated equilibrium. -/
theorem IsMeasurableCE.isMeasurableCCE
    {ℓ : ι → (∀ j, A j) → ℝ} {μ : ProbabilityMeasure (∀ j, A j)}
    (h : IsMeasurableCE ℓ μ) : IsMeasurableCCE ℓ μ :=
  fun i b ↦ h i (fun _ ↦ b) measurable_const

/-- **Infinite-action compact-metric coarse correlated equilibrium existence (`10.03`,
[hart1989]).**
Proved directly via `Minimax.sion_minimax` on `ProbabilityMeasure (∀ j, A j)` (no finite-action
reduction and no Nash equilibrium required). This differs from [hart1989] by stating CCE existence
on arbitrary finite products of compact Hausdorff Borel action spaces. -/
@[main_result, cite hart1989 "Section 2, infinite-action coarse correlated equilibrium via minimax"
    (relation := adapted)]
theorem exists_isMeasurableCCE_compact
    [∀ i, TopologicalSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, T2Space (A i)]
    [∀ i, BorelSpace (A i)] [BorelSpace (∀ j, A j)] [∀ i, Nonempty (A i)]
    (ℓ : ι → C(∀ j, A j, ℝ)) :
    ∃ μ : ProbabilityMeasure (∀ j, A j), IsMeasurableCCE (fun i ↦ ℓ i) μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let X := ∀ j, A j
  let W := WeakDual ℝ (X →ᵇ ℝ)
  let S : Set W := probToWeakDual '' (Set.univ : Set (ProbabilityMeasure X))
  have hS_comp : IsCompact S := isCompact_univ.image continuous_probToWeakDual
  have hS_ne : S.Nonempty := by
    let a₀ : X := fun i ↦ Classical.arbitrary (A i)
    exact ⟨probToWeakDual ⟨Measure.dirac a₀, Measure.dirac.isProbabilityMeasure⟩,
      ⟨Measure.dirac a₀, Measure.dirac.isProbabilityMeasure⟩, Set.mem_univ _, rfl⟩
  have hS_conv : Convex ℝ S := by
    rintro _ ⟨μ₁, -, rfl⟩ _ ⟨μ₂, -, rfl⟩ s t hs ht hst
    have hp : IsProbabilityMeasure
        (ENNReal.ofReal s • (μ₁ : Measure X) + ENNReal.ofReal t • (μ₂ : Measure X)) := by
      constructor
      simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_add hs ht, hst, ENNReal.ofReal_one]
    refine ⟨⟨ENNReal.ofReal s • (μ₁ : Measure X) + ENNReal.ofReal t • (μ₂ : Measure X), hp⟩,
      Set.mem_univ _, ?_⟩
    apply (WeakDual.toStrongDual_inj _ _).mp
    ext f
    change ∫ x, f x ∂(ENNReal.ofReal s • (μ₁ : Measure X) + ENNReal.ofReal t • (μ₂ : Measure X)) =
      s * ∫ x, f x ∂(μ₁ : Measure X) + t * ∫ x, f x ∂(μ₂ : Measure X)
    rw [integral_add_measure
          ((f.integrable (μ := (μ₁ : Measure X))).smul_measure ENNReal.ofReal_ne_top)
          ((f.integrable (μ := (μ₂ : Measure X))).smul_measure ENNReal.ofReal_ne_top),
      integral_smul_measure, integral_smul_measure,
      ENNReal.toReal_ofReal hs, ENNReal.toReal_ofReal ht]
    simp [smul_eq_mul]
  let g_dev : ∀ i, A i → (X →ᵇ ℝ) := fun i b ↦
    BoundedContinuousFunction.mkOfCompact
      ⟨fun a : X ↦ ℓ i a - ℓ i (deviate a i b),
       (ℓ i).continuous.sub ((ℓ i).continuous.comp (continuous_deviate_const i b))⟩
  -- For any finite set `F : Finset (Σ i, A i)`, apply Sion minimax directly on `S × simplex F`!
  let C_dev : (Σ i, A i) → Set (ProbabilityMeasure X) := fun ⟨i, b⟩ ↦
    {μ | ∫ a, g_dev i b a ∂(μ : Measure X) ≤ 0}
  have hC_closed : ∀ d : Σ i, A i, IsClosed (C_dev d) := fun ⟨i, b⟩ ↦
    isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g_dev i b))
      continuous_const
  -- Finite intersection property via Sion minimax on `S × simplex F`
  have hfip : ∀ F : Finset (Σ i, A i), (⋂ d ∈ F, C_dev d).Nonempty := by
    intro F
    by_cases hF : F = ∅
    · subst hF; simp only [Finset.notMem_empty, iInter_of_empty, iInter_univ]
      exact ⟨⟨Measure.dirac (fun i ↦ Classical.arbitrary (A i)),
        Measure.dirac.isProbabilityMeasure⟩, Set.mem_univ _⟩
    have hFne : F.Nonempty := Finset.nonempty_iff_ne_empty.mpr hF
    let fF : W → (F → ℝ) → ℝ := fun w α ↦ ∑ d : F, α d * w (g_dev d.1.1 d.1.2)
    have : Nonempty F := hFne.to_subtype
    have hmin : (⨅ w ∈ S, ⨆ α ∈ simplex F, (fF w α : EReal)) =
        ⨆ α ∈ simplex F, ⨅ w ∈ S, (fF w α : EReal) := by
      refine Minimax.sion_minimax hS_ne hS_comp hS_conv convex_simplex ?_ ?_ ?_ ?_
      · intro α _
        exact (continuous_finsetSum univ fun d _ ↦ continuous_const.mul
          (WeakDual.eval_continuous (g_dev d.1.1 d.1.2))).continuousOn.lowerSemicontinuousOn
      · intro α _
        refine ConvexOn.quasiconvexOn ⟨hS_conv, fun w₁ _ w₂ _ s t _ _ _ ↦ ?_⟩
        dsimp only [fF]; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact le_of_eq (sum_congr rfl fun d _ ↦ by
          change α d * (s * w₁ (g_dev d.1.1 d.1.2) + t * w₂ (g_dev d.1.1 d.1.2)) =
            s * (α d * w₁ (g_dev d.1.1 d.1.2)) + t * (α d * w₂ (g_dev d.1.1 d.1.2))
          ring)
      · intro w _
        exact (continuous_finsetSum univ fun d _ ↦
          (continuous_apply d).mul continuous_const).continuousOn.upperSemicontinuousOn
      · intro w _
        refine ConcaveOn.quasiconcaveOn ⟨convex_simplex, fun α₁ _ α₂ _ s t _ _ _ ↦ ?_⟩
        dsimp only [fF]; rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
        exact le_of_eq (sum_congr rfl fun d _ ↦ by
          simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]; ring)
    have hrhs_le : (⨆ α ∈ simplex F, ⨅ w ∈ S, (fF w α : EReal)) ≤ 0 := by
      refine iSup₂_le fun α hα ↦ ?_
      -- Build the product measure `μ_i = ∑_{d : d.1 = i} α_d δ_{d.2}` (normalized!)
      let w_i : ι → ℝ := fun i ↦ ∑ d : F, if d.1.1 = i then α d else 0
      let ν : ∀ i, ProbabilityMeasure (A i) := fun i ↦
        if hi : w_i i = 0 then
          ⟨Measure.dirac (Classical.arbitrary (A i)), Measure.dirac.isProbabilityMeasure⟩
        else
          ⟨∑ d : F, if hd : d.1.1 = i then
              ENNReal.ofReal (α d / w_i i) • Measure.dirac (hd ▸ d.1.2) else 0, by
            constructor
            have hwpos : 0 < w_i i :=
              lt_of_le_of_ne (sum_nonneg fun d _ ↦ by
                split_ifs
                · exact nonneg_of_mem_simplex hα d
                · exact le_rfl) (Ne.symm hi)
            simp only [Measure.finsetSum_apply]
            have hsum_eq : (∑ d : F, (if hd : d.1.1 = i then
                  ENNReal.ofReal (α d / w_i i) • Measure.dirac (hd ▸ d.1.2) else 0) Set.univ) =
                ∑ d : F, ENNReal.ofReal (if d.1.1 = i then α d / w_i i else 0) :=
              sum_congr rfl fun d _ ↦ by split_ifs <;> simp
            rw [hsum_eq, ← ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ by
              split_ifs
              · exact div_nonneg (nonneg_of_mem_simplex hα d) hwpos.le
              · exact le_rfl)]
            have hr : (∑ d : F, if d.1.1 = i then α d / w_i i else 0) = 1 := by
              rw [show (∑ d : F, if d.1.1 = i then α d / w_i i else 0) =
                  (∑ d : F, if d.1.1 = i then α d else 0) / w_i i by
                rw [sum_div]; exact sum_congr rfl fun d _ ↦ by split_ifs <;> simp]
              exact div_self hwpos.ne'
            rw [hr, ENNReal.ofReal_one]⟩
      let μ : ProbabilityMeasure X :=
        ⟨Measure.pi fun i ↦ (ν i : Measure (A i)), Measure.pi.instIsProbabilityMeasure _⟩
      have hzero : fF (probToWeakDual μ) α = 0 := by
        dsimp only [fF]
        change ∑ d : F, α d *
          ∫ a, g_dev d.1.1 d.1.2 a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) = 0
        have hby_i : (∑ d : F, α d *
              ∫ a, g_dev d.1.1 d.1.2 a ∂(Measure.pi fun j ↦ (ν j : Measure (A j)))) =
            ∑ i : ι, ∑ d : F, if hd : d.1.1 = i then α d *
              ∫ a, g_dev i (hd ▸ d.1.2) a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) else 0 := by
          rw [sum_comm]
          refine sum_congr rfl fun d _ ↦ ?_
          rw [sum_eq_single d.1.1]
          · simp
          · intro i _ hi; simp [Ne.symm hi]
          · simp
        rw [hby_i]
        refine sum_eq_zero fun i _ ↦ ?_
        by_cases hi : w_i i = 0
        · have hall : ∀ d : F, d.1.1 = i → α d = 0 := fun d hd ↦ by
            have hle : α d ≤ w_i i := by
              dsimp only [w_i]
              have := single_le_sum (f := fun d' : F ↦ if d'.1.1 = i then α d' else 0)
                (fun d' _ ↦ by
                  split_ifs
                  · exact nonneg_of_mem_simplex hα d'
                  · exact le_rfl)
                (mem_univ d)
              simpa [hd] using this
            exact le_antisymm (hle.trans_eq hi) (nonneg_of_mem_simplex hα d)
          refine sum_eq_zero fun d _ ↦ ?_
          split_ifs with hd
          · rw [hall d hd, zero_mul]
          · rfl
        · have hwpos : 0 < w_i i := lt_of_le_of_ne
            (sum_nonneg fun d _ ↦ by
              split_ifs
              · exact nonneg_of_mem_simplex hα d
              · exact le_rfl) (Ne.symm hi)
          let e_i := MeasurableEquiv.piEquivPiSubtypeProd A (fun j ↦ j = i)
          let e_uniq : (∀ j : {j // j = i}, A j.1) ≃ᵐ A i :=
            { toFun := fun x ↦ x ⟨i, rfl⟩
              invFun := fun a j ↦ j.2.symm ▸ a
              left_inv := fun x ↦ funext fun ⟨j, hj⟩ ↦ by subst hj; rfl
              right_inv := fun _ ↦ rfl
              measurable_toFun := measurable_pi_apply (⟨i, rfl⟩ : {j // j = i})
              measurable_invFun := measurable_pi_iff.mpr fun ⟨j, hj⟩ ↦ by
                subst hj; exact measurable_id }
          let ν_rest : Measure (∀ j : {j // ¬j = i}, A j.1) :=
            Measure.pi fun j ↦ (ν j.1 : Measure (A j.1))
          have hνi_eq : (ν i : Measure (A i)) =
              ∑ d : F, if hd : d.1.1 = i then
                ENNReal.ofReal (α d / w_i i) • Measure.dirac (hd ▸ d.1.2) else 0 := by
            dsimp only [ν]; exact congrArg Subtype.val (dite_eq_right hi)
          have hterm : ∀ b : A i,
              ∫ a, g_dev i b a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) =
              (∑ d : F, if hd : d.1.1 = i then (α d / w_i i) *
                  ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest else 0) -
              ∫ r, ℓ i (e_i.symm (e_uniq.symm b, r)) ∂ν_rest := by
            intro b
            have hmp := measurePreserving_piEquivPiSubtypeProd
              (fun j ↦ (ν j : Measure (A j))) (fun j ↦ j = i)
            have hmp_u : MeasurePreserving e_uniq
                (Measure.pi fun j : {j // j = i} ↦ (ν j.1 : Measure (A j.1)))
                (ν i : Measure (A i)) :=
              measurePreserving_eval (fun j : {j // j = i} ↦ (ν j.1 : Measure (A j.1))) ⟨i, rfl⟩
            have hsplit : ∀ h : C(X, ℝ),
                ∫ a, h a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) =
                  ∫ x : A i, ∫ r, h (e_i.symm (e_uniq.symm x, r)) ∂ν_rest
                    ∂(ν i : Measure (A i)) := by
              intro h
              have hint : Integrable (fun q ↦ h (e_i.symm q))
                  ((Measure.pi fun j : {j // j = i} ↦ (ν j.1 : Measure (A j.1))).prod ν_rest) :=
                Integrable.of_bound
                  (h.continuous.measurable.comp e_i.symm.measurable).aestronglyMeasurable
                  ‖BoundedContinuousFunction.mkOfCompact h‖
                  (Eventually.of_forall fun q ↦
                    (BoundedContinuousFunction.mkOfCompact h).norm_coe_le_norm _)
              have h1 : ∫ a, h a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) =
                  ∫ q, h (e_i.symm q)
                    ∂((Measure.pi fun j : {j // j = i} ↦ (ν j.1 : Measure (A j.1))).prod
                      ν_rest) := by
                have := hmp.integral_comp' (g := fun q ↦ h (e_i.symm q))
                convert this using 1
                · exact congrArg (fun g ↦ ∫ a, g a ∂(Measure.pi fun j ↦ (ν j : Measure (A j))))
                    (funext fun a ↦ congrArg h (e_i.symm_apply_apply a).symm)
                · congr 2
                  exact congrArg (fun inst : Fintype {j // j = i} ↦
                    @Measure.pi {j // j = i} (fun j ↦ A j.1) inst _
                      fun j ↦ (ν j.1 : Measure (A j.1)))
                    (Subsingleton.elim _ _)
              rw [h1, integral_prod _ hint, ← hmp_u.integral_comp' (g := fun x ↦
                ∫ r, h (e_i.symm (e_uniq.symm x, r)) ∂ν_rest)]
              simp only [MeasurableEquiv.symm_apply_apply]
            let ℓdev : C(X, ℝ) :=
              ⟨fun a ↦ ℓ i (deviate a i b), (ℓ i).continuous.comp (continuous_deviate_const i b)⟩
            have h1 := hsplit (ℓ i)
            have h2 := hsplit ℓdev
            have hi1 : Integrable (fun a ↦ ℓ i a) (Measure.pi fun j ↦ (ν j : Measure (A j))) :=
              (BoundedContinuousFunction.mkOfCompact (ℓ i)).integrable
                (μ := Measure.pi fun j ↦ (ν j : Measure (A j)))
            have hi2 : Integrable (fun a ↦ ℓ i (deviate a i b))
                (Measure.pi fun j ↦ (ν j : Measure (A j))) :=
              (BoundedContinuousFunction.mkOfCompact ℓdev).integrable
                (μ := Measure.pi fun j ↦ (ν j : Measure (A j)))
            change ∫ a, (ℓ i a - ℓ i (deviate a i b))
              ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) = _
            rw [integral_sub hi1 hi2, h1, show (∫ a, ℓ i (deviate a i b)
              ∂(Measure.pi fun j ↦ (ν j : Measure (A j)))) = ∫ a, ℓdev a
              ∂(Measure.pi fun j ↦ (ν j : Measure (A j))) from rfl, h2]
            have hconst_dev : ∀ x : A i,
                (∫ r, ℓdev (e_i.symm (e_uniq.symm x, r)) ∂ν_rest) =
                ∫ r, ℓ i (e_i.symm (e_uniq.symm b, r)) ∂ν_rest := fun x ↦ by
              refine integral_congr_ae (Eventually.of_forall fun r ↦ ?_)
              dsimp only [ℓdev, ContinuousMap.coe_mk]
              congr 1; funext j
              by_cases hj : j = i
              · subst hj; simp [deviate_same, e_i, e_uniq]
              · simp [deviate_of_ne _ hj, e_i, hj]
            simp_rw [hconst_dev]
            have hconst_int : ∫ _, (∫ r, ℓ i (e_i.symm (e_uniq.symm b, r)) ∂ν_rest)
                ∂(ν i : Measure (A i)) = ∫ r, ℓ i (e_i.symm (e_uniq.symm b, r)) ∂ν_rest := by simp
            rw [hconst_int, hνi_eq]
            congr 1
            let g_r : A i → ℝ := fun x ↦ ∫ r, ℓ i (e_i.symm (e_uniq.symm x, r)) ∂ν_rest
            have hgr_int : ∀ d : F, Integrable g_r
                (if hd : d.1.1 = i then
                  ENNReal.ofReal (α d / w_i i) • Measure.dirac (hd ▸ d.1.2) else 0) := by
              intro d; split_ifs
              · exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
              · exact integrable_zero_measure
            rw [integral_finsetSum_measure fun d _ ↦ hgr_int d]
            refine sum_congr rfl fun d _ ↦ ?_
            split_ifs with hd
            · rw [integral_smul_measure, integral_dirac,
                ENNReal.toReal_ofReal (div_nonneg (nonneg_of_mem_simplex hα d) hwpos.le)]
              simp [smul_eq_mul, g_r]
            · simp
          simp_rw [hterm]
          set avg := ∑ d : F, if hd : d.1.1 = i then (α d / w_i i) *
              ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest else 0
          have h1 : (∑ d : F, if d.1.1 = i then α d * avg else 0) = w_i i * avg := by
            dsimp only [w_i]; rw [sum_mul]; exact sum_congr rfl fun d _ ↦ by split_ifs <;> ring
          have h2 : (∑ d : F, if hd : d.1.1 = i then α d *
                ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest else 0) =
              w_i i * avg := by
            dsimp only [avg]; rw [mul_sum]
            refine sum_congr rfl fun d _ ↦ ?_
            split_ifs
            · field_simp
            · ring
          have hsub : (∑ d : F, if hd : d.1.1 = i then α d *
                (avg - ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest) else 0) =
              (∑ d : F, if d.1.1 = i then α d * avg else 0) -
              (∑ d : F, if hd : d.1.1 = i then α d *
                ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest else 0) := by
            rw [← sum_sub_distrib]; exact sum_congr rfl fun d _ ↦ by split_ifs <;> ring
          have hrew_l : (∑ d : F, if hd : d.1.1 = i then α d * (avg -
                ∫ r, ℓ i (e_i.symm (e_uniq.symm (hd ▸ d.1.2), r)) ∂ν_rest) else 0) =
              w_i i * avg - w_i i * avg := by
            rw [hsub, h1, h2]
          exact hrew_l.trans (sub_self _)
      exact (biInf_le (fun w ↦ (fF w α : EReal))
        (⟨μ, Set.mem_univ _, rfl⟩ : probToWeakDual μ ∈ S)).trans (by rw [hzero]; rfl)
    have hinf_le : (⨅ w ∈ S, ⨆ α ∈ simplex F, (fF w α : EReal)) ≤ 0 := hmin ▸ hrhs_le
    let g : W → ℝ := fun w ↦
      Finset.univ.sup' ⟨Classical.arbitrary F, mem_univ _⟩ fun d : F ↦ w (g_dev d.1.1 d.1.2)
    have hg_cont : Continuous g :=
      continuous_iff_continuousAt.mpr fun w ↦ ContinuousAt.finset_sup'_apply _ fun d _ ↦
        (WeakDual.eval_continuous (g_dev d.1.1 d.1.2)).continuousAt
    obtain ⟨w, hw, hw_min⟩ := hS_comp.exists_isMinOn hS_ne hg_cont.continuousOn
    obtain ⟨μ, -, rfl⟩ := hw
    refine ⟨μ, mem_iInter₂.mpr fun d hd ↦ ?_⟩
    have hg_le : g (probToWeakDual μ) ≤ 0 := by
      have hge : (g (probToWeakDual μ) : EReal) ≤ ⨅ w' ∈ S, ⨆ α ∈ simplex F, (fF w' α : EReal) := by
        refine le_iInf₂ fun w' hw' ↦ ?_
        obtain ⟨d₀, -, hd₀⟩ := Finset.exists_mem_eq_sup' ⟨Classical.arbitrary F, mem_univ _⟩
          fun d' : F ↦ w' (g_dev d'.1.1 d'.1.2)
        have h1 : g (probToWeakDual μ) ≤ w' (g_dev d₀.1.1 d₀.1.2) :=
          (hw_min hw').trans_eq hd₀
        have h2 : fF w' (Pi.single d₀ 1) = w' (g_dev d₀.1.1 d₀.1.2) := by
          dsimp only [fF]
          rw [sum_eq_single d₀ (fun d' _ hne ↦ by simp [Pi.single_eq_of_ne hne]) (by simp)]
          simp
        exact (by exact_mod_cast h1.trans_eq h2.symm : (g _ : EReal) ≤ _).trans
          (le_biSup (fun α ↦ (fF w' α : EReal)) (single_mem_simplex d₀))
      exact_mod_cast hge.trans hinf_le
    have hfd : (probToWeakDual μ) (g_dev d.1 d.2) ≤ g (probToWeakDual μ) :=
      Finset.le_sup' (fun d' : F ↦ (probToWeakDual μ) (g_dev d'.1.1 d'.1.2))
        (mem_univ ⟨d, hd⟩)
    exact hfd.trans hg_le
  obtain ⟨μ, hμ⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    (fun F : Finset (Σ i, A i) ↦ ⋂ d ∈ F, C_dev d)
    (fun F₁ F₂ ↦ ⟨F₁ ∪ F₂,
      fun _ h ↦ mem_iInter₂.mpr fun d hd ↦ mem_iInter₂.mp h d (mem_union_left _ hd),
      fun _ h ↦ mem_iInter₂.mpr fun d hd ↦ mem_iInter₂.mp h d (mem_union_right _ hd)⟩)
    hfip
    (fun F ↦ (isClosed_biInter fun d _ ↦ hC_closed d).isCompact)
    (fun F ↦ isClosed_biInter fun d _ ↦ hC_closed d)
  refine ⟨μ, fun i b ↦ ?_⟩
  have hmem := mem_iInter₂.mp (mem_iInter.mp hμ {⟨i, b⟩}) ⟨i, b⟩ (mem_singleton_self _)
  dsimp only [C_dev, mem_ofPred_eq] at hmem
  have h1 : Integrable (fun a : X ↦ ℓ i a) (μ : Measure X) :=
    (BoundedContinuousFunction.mkOfCompact (ℓ i)).integrable (μ := (μ : Measure X))
  have h2 : Integrable (fun a : X ↦ ℓ i (deviate a i b)) (μ : Measure X) :=
    (BoundedContinuousFunction.mkOfCompact
      ⟨fun a : X ↦ ℓ i (deviate a i b),
       (ℓ i).continuous.comp (continuous_deviate_const i b)⟩).integrable (μ := (μ : Measure X))
  change ∫ a, (ℓ i a - ℓ i (deviate a i b)) ∂(μ : Measure X) ≤ 0 at hmem
  rw [integral_sub h1 h2] at hmem
  linarith

/-- **Infinite-action compact-metric Borel-measurable correlated equilibrium existence (`10.03`,
[hart1989], [aumann1974]).** On any finite player set `ι` and any nonempty compact metric action
spaces `A i` with continuous losses `ℓ i : C(∀ j, A j, ℝ)`, there exists a Borel probability
measure `μ : ProbabilityMeasure (∀ j, A j)` that is a correlated equilibrium against **every Borel
measurable swap** `φ : A i → A i`. Proved directly from Hart–Schmeidler finite-grid CE existence
(`exists_isCorrelatedEquilibrium_direct_sion`), weak-* compactness of `ProbabilityMeasure`, Borel
measure regularity, and uniform finite-range measurable approximation (no Nash embedding). This
differs from [hart1989] by establishing full Borel-measurable swap immunity on compact metric
action spaces. -/
@[main_result, cite hart1989 "Theorem 1, measurable correlated equilibrium on compact metric spaces"
    (relation := adapted)]
theorem exists_isMeasurableCE_compact [Nonempty ι]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)] [∀ i, BorelSpace (A i)]
    [∀ i, Nonempty (A i)]
    (ℓ : ι → C(∀ j, A j, ℝ)) :
    ∃ μ : ProbabilityMeasure (∀ j, A j), IsMeasurableCE (fun i ↦ ℓ i) μ := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  let X := ∀ j, A j
  -- Step 1: For each `n : ℕ`, build a finite `1/(n+1)`-net `G n i` of `A i`
  have hnet : ∀ (n : ℕ) (i : ι), ∃ G : Finset (A i),
      G.Nonempty ∧ ∀ a : A i, ∃ g ∈ G, dist a g < ((n : ℝ) + 1)⁻¹ := by
    intro n i
    have hpos : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
    obtain ⟨t, -, ht_fin, ht_cov⟩ :=
      Metric.finite_approx_of_totallyBounded (isCompact_univ (X := A i)).totallyBounded _ hpos
    let G : Finset (A i) := ht_fin.toFinset
    have hGcov' : ∀ a : A i, ∃ g ∈ G, dist a g < ((n : ℝ) + 1)⁻¹ := fun a ↦ by
      obtain ⟨g, hg, hdist⟩ := mem_iUnion₂.mp (ht_cov (Set.mem_univ a))
      exact ⟨g, ht_fin.mem_toFinset.mpr hg, by simpa only [Metric.mem_ball] using hdist⟩
    have hGne : G.Nonempty := by
      obtain ⟨g, hg, -⟩ := hGcov' (Classical.arbitrary (A i))
      exact ⟨g, hg⟩
    exact ⟨G, hGne, hGcov'⟩
  choose G hGne hGcov using hnet
  -- Step 2: Finite-game Hart–Schmeidler CE on `G n` pushed forward to `ProbabilityMeasure X`
  have hfin_ce : ∀ n : ℕ, ∃ ν : ProbabilityMeasure X,
      ∀ i (b : {g : A i // g ∈ G n i}) (h : A i → ℝ), (∀ x, 0 ≤ h x) →
        ∫ a, h (a i) * (ℓ i a - ℓ i (deviate a i b.1)) ∂(ν : Measure X) ≤ 0 := by
    intro n
    have : ∀ i, Nonempty {g : A i // g ∈ G n i} := fun i ↦ (hGne n i).to_subtype
    let ℓn : ι → (∀ j, {g : A j // g ∈ G n j}) → ℝ := fun i g ↦ ℓ i (fun j ↦ (g j).1)
    obtain ⟨μn, hμn⟩ := exists_isCorrelatedEquilibrium_direct_sion ℓn
    obtain ⟨hμn_mem, hμn_ce⟩ := isCorrelatedEquilibrium_iff_forall_sum_ite.mp hμn
    have hprob : IsProbabilityMeasure
        (∑ g : ∀ j, {a : A j // a ∈ G n j},
          ENNReal.ofReal (μn g) • Measure.dirac (fun j ↦ (g j).1)) := by
      constructor
      simp only [Measure.finsetSum_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
      rw [← ENNReal.ofReal_sum_of_nonneg (fun g _ ↦ nonneg_of_mem_simplex hμn_mem g),
        sum_eq_one_of_mem_simplex hμn_mem, ENNReal.ofReal_one]
    let ν : ProbabilityMeasure X :=
      ⟨∑ g : ∀ j, {a : A j // a ∈ G n j},
        ENNReal.ofReal (μn g) • Measure.dirac (fun j ↦ (g j).1), hprob⟩
    refine ⟨ν, fun i b h hh ↦ ?_⟩
    have hint_g : ∀ g : ∀ j, {a : A j // a ∈ G n j},
        Integrable (fun a : X ↦ h (a i) * (ℓ i a - ℓ i (deviate a i b.1)))
          (ENNReal.ofReal (μn g) • Measure.dirac (fun j ↦ (g j).1)) := fun g ↦
      (integrable_dirac (f := fun a : X ↦ h (a i) * (ℓ i a - ℓ i (deviate a i b.1)))
        (a := fun j ↦ (g j).1) enorm_lt_top).smul_measure ENNReal.ofReal_ne_top
    change ∫ a, h (a i) * (ℓ i a - ℓ i (deviate a i b.1))
        ∂(∑ g : ∀ j, {a : A j // a ∈ G n j},
          ENNReal.ofReal (μn g) • Measure.dirac (fun j ↦ (g j).1)) ≤ 0
    rw [integral_finsetSum_measure fun g _ ↦ hint_g g]
    have hsum_eq : (∑ g : ∀ j, {a : A j // a ∈ G n j},
          ∫ a, h (a i) * (ℓ i a - ℓ i (deviate a i b.1))
            ∂(ENNReal.ofReal (μn g) • Measure.dirac (fun j ↦ (g j).1))) =
        ∑ j : {a : A i // a ∈ G n i}, h j.1 *
          ∑ g : ∀ l, {a : A l // a ∈ G n l},
            if g i = j then μn g * (ℓn i g - ℓn i (deviate g i b)) else 0 := by
      simp_rw [integral_smul_measure, integral_dirac,
        ENNReal.toReal_ofReal (nonneg_of_mem_simplex hμn_mem _), smul_eq_mul, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun g _ ↦ ?_
      rw [sum_eq_single (g i)]
      · simp only [ite_true, ℓn]
        have hd : (fun l ↦ (deviate g i b l).1) = deviate (fun l ↦ (g l).1) i b.1 := by
          funext l; by_cases hl : l = i
          · subst hl; simp [deviate_same]
          · simp [deviate_of_ne _ hl]
        rw [hd]; ring
      · intro j _ hj; simp [Ne.symm hj]
      · simp
    rw [hsum_eq]
    refine sum_nonpos fun j _ ↦ ?_
    have hce := hμn_ce i j b
    have hneg : (∑ g : ∀ l, {a : A l // a ∈ G n l},
          if g i = j then μn g * (ℓn i g - ℓn i (deviate g i b)) else 0) =
        -(∑ g : ∀ l, {a : A l // a ∈ G n l},
          if g i = j then μn g * (ℓn i (deviate g i b) - ℓn i g) else 0) := by
      rw [← sum_neg_distrib]; exact sum_congr rfl fun g _ ↦ by split_ifs <;> ring
    exact mul_nonpos_of_nonneg_of_nonpos (hh j.1) (by linarith)
  choose ν hν_ce using hfin_ce
  -- Step 3: Extract a weak-* cluster point `μ*` of `ν` using compactness of `ProbabilityMeasure X`
  obtain ⟨μ, hclust⟩ := exists_clusterPt_of_compactSpace (Filter.map ν atTop)
  -- Step 4: Pass to the limit for every nonnegative continuous test function `h : C(A i, ℝ)`
  have hcont_test : ∀ i (b : A i) (h : C(A i, ℝ)), (∀ x, 0 ≤ h x) →
      ∫ a, h (a i) * (ℓ i a - ℓ i (deviate a i b)) ∂(μ : Measure X) ≤ 0 := by
    intro i b h hh
    let g_cont : ∀ b' : A i, (X →ᵇ ℝ) := fun b' ↦
      BoundedContinuousFunction.mkOfCompact
        ⟨fun a : X ↦ h (a i) * (ℓ i a - ℓ i (deviate a i b')),
         (h.continuous.comp (continuous_apply i)).mul
           ((ℓ i).continuous.sub ((ℓ i).continuous.comp (continuous_deviate_const i b')))⟩
    have hle_eps : ∀ δ : ℝ, 0 < δ →
        ∫ a, g_cont b a ∂(μ : Measure X) ≤ δ := by
      intro δ hδ
      let h_norm := ‖BoundedContinuousFunction.mkOfCompact h‖ + 1
      have hh_pos : 0 < h_norm := by positivity
      have hu : UniformContinuous (ℓ i) :=
        CompactSpace.uniformContinuous_of_continuous (ℓ i).continuous
      obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hu (δ / h_norm) (by positivity)
      obtain ⟨N, hN⟩ := exists_nat_gt (r⁻¹)
      have hev : ∀ᶠ n in atTop, ∫ a, g_cont b a ∂(ν n : Measure X) ≤ δ := by
        filter_upwards [Filter.eventually_ge_atTop N] with n hn
        have hstep : ((n : ℝ) + 1)⁻¹ < r := by
          have h1 : r⁻¹ < (n : ℝ) + 1 := by
            have : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
            linarith
          exact (inv_lt_comm₀ hr_pos (by positivity)).mp h1
        obtain ⟨bn, hbn_mem, hbn_dist⟩ := hGcov n i b
        have hce := hν_ce n i ⟨bn, hbn_mem⟩ h hh
        have hdiff_pt : ∀ a : X,
            |g_cont b a - g_cont bn a| ≤ δ := by
          intro a
          have hd_prof : dist (deviate a i b) (deviate a i bn) < r := by
            rw [dist_pi_lt_iff hr_pos]
            intro j; by_cases hj : j = i
            · subst hj; rw [deviate_same, deviate_same]; exact hbn_dist.trans hstep
            · rw [deviate_of_ne _ hj, deviate_of_ne _ hj, dist_self]; exact hr_pos
          have hld : |ℓ i (deviate a i bn) - ℓ i (deviate a i b)| < δ / h_norm := by
            simpa only [Real.dist_eq, abs_sub_comm] using hr hd_prof
          have hheq : g_cont b a - g_cont bn a =
              h (a i) * (ℓ i (deviate a i bn) - ℓ i (deviate a i b)) := by
            change h (a i) * (ℓ i a - ℓ i (deviate a i b)) -
                h (a i) * (ℓ i a - ℓ i (deviate a i bn)) = _
            ring
          rw [hheq, abs_mul, abs_of_nonneg (hh (a i))]
          have hh_le : h (a i) ≤ h_norm := by
            have := (BoundedContinuousFunction.mkOfCompact h).norm_coe_le_norm (a i)
            change |h (a i)| ≤ _ at this
            rw [abs_of_nonneg (hh (a i))] at this
            linarith
          calc h (a i) * |ℓ i (deviate a i bn) - ℓ i (deviate a i b)|
            _ ≤ h_norm * (δ / h_norm) := mul_le_mul hh_le hld.le (abs_nonneg _) hh_pos.le
            _ = δ := mul_div_cancel₀ δ hh_pos.ne'
        have hi_b : Integrable (g_cont b : X → ℝ) (ν n : Measure X) :=
          (g_cont b).integrable (μ := (ν n : Measure X))
        have hi_bn : Integrable (g_cont bn : X → ℝ) (ν n : Measure X) :=
          (g_cont bn).integrable (μ := (ν n : Measure X))
        have h1 : ∫ a, g_cont b a ∂(ν n : Measure X) - ∫ a, g_cont bn a ∂(ν n : Measure X) ≤ δ := by
          rw [← integral_sub hi_b hi_bn]
          calc ∫ a, (g_cont b a - g_cont bn a) ∂(ν n : Measure X)
            _ ≤ ∫ a, |g_cont b a - g_cont bn a| ∂(ν n : Measure X) :=
                integral_mono (hi_b.sub hi_bn) (hi_b.sub hi_bn).abs fun _ ↦ le_abs_self _
            _ ≤ ∫ _, δ ∂(ν n : Measure X) :=
                integral_mono (hi_b.sub hi_bn).abs (integrable_const δ) hdiff_pt
            _ = δ := by simp
        change ∫ a, g_cont bn a ∂(ν n : Measure X) ≤ 0 at hce
        linarith
      have hcl : IsClosed {ρ : ProbabilityMeasure X | ∫ a, g_cont b a ∂(ρ : Measure X) ≤ δ} :=
        isClosed_le (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (g_cont b))
          continuous_const
      exact hcl.mem_of_mapClusterPt hclust hev
    by_contra hpos; push Not at hpos
    let I : ℝ := ∫ a, g_cont b a ∂(μ : Measure X)
    have hI : 0 < I := hpos
    have hI2 : I ≤ I / 2 := hle_eps (I / 2) (by linarith)
    linarith
  -- Step 5: Extend from nonnegative continuous functions to arbitrary closed sets, then Borel sets
  have hclosed_test : ∀ i (b : A i) (K : Set (A i)), IsClosed K →
      ∫ a in (Function.eval i) ⁻¹' K, (ℓ i a - ℓ i (deviate a i b)) ∂(μ : Measure X) ≤ 0 := by
    intro i b K hK
    by_cases hKne : K = ∅
    · subst hKne; simp
    have hKne' : K.Nonempty := Set.nonempty_iff_ne_empty.mpr hKne
    let g_i : X → ℝ := fun a ↦ ℓ i a - ℓ i (deviate a i b)
    have hgi_cont : Continuous g_i :=
      (ℓ i).continuous.sub ((ℓ i).continuous.comp (continuous_deviate_const i b))
    let M : ℝ := ‖BoundedContinuousFunction.mkOfCompact ⟨g_i, hgi_cont⟩‖
    let h_seq : ℕ → C(A i, ℝ) := fun m ↦
      ⟨fun x ↦ max 0 (1 - ((m : ℝ) + 1) * Metric.infDist x K),
       continuous_const.max (continuous_const.sub
         (continuous_const.mul (Metric.continuous_infDist_pt K)))⟩
    have htend : Tendsto (fun m ↦ ∫ a, (h_seq m) (a i) * g_i a ∂(μ : Measure X)) atTop
        (𝓝 (∫ a, K.indicator (fun _ ↦ (1 : ℝ)) (a i) * g_i a ∂(μ : Measure X))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ ↦ M) ?_ (integrable_const M) ?_ ?_
      · intro m
        exact (((h_seq m).continuous.comp (continuous_apply i)).mul hgi_cont).aestronglyMeasurable
      · intro m
        refine Eventually.of_forall fun a ↦ ?_
        have h0 : 0 ≤ (h_seq m) (a i) := le_max_left _ _
        have h1 : (h_seq m) (a i) ≤ 1 := max_le zero_le_one (by
          have := mul_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) + 1)
            (Metric.infDist_nonneg (x := a i) (s := K))
          linarith)
        rw [norm_mul, Real.norm_of_nonneg h0]
        calc (h_seq m) (a i) * ‖g_i a‖
          _ ≤ 1 * M := mul_le_mul h1
              ((BoundedContinuousFunction.mkOfCompact ⟨g_i, hgi_cont⟩).norm_coe_le_norm a)
              (norm_nonneg _) zero_le_one
          _ = M := one_mul M
      · refine Eventually.of_forall fun a ↦ ?_
        by_cases ha : a i ∈ K
        · have hdist : Metric.infDist (a i) K = 0 := Metric.infDist_zero_of_mem ha
          simp [h_seq, hdist, Set.indicator_of_mem ha]
        · have hpos : 0 < Metric.infDist (a i) K :=
            (hK.notMem_iff_infDist_pos hKne').mp ha
          simp only [Set.indicator_of_notMem ha, zero_mul]
          obtain ⟨m₀, hm₀⟩ := exists_nat_gt ((Metric.infDist (a i) K)⁻¹)
          have hev : ∀ᶠ m in atTop, (h_seq m) (a i) * g_i a = 0 := by
            filter_upwards [Filter.eventually_ge_atTop m₀] with m hm
            have h1 : 1 ≤ ((m : ℝ) + 1) * Metric.infDist (a i) K := by
              have hle : (Metric.infDist (a i) K)⁻¹ < (m : ℝ) + 1 := by
                have : (m₀ : ℝ) ≤ m := Nat.cast_le.mpr hm
                linarith
              have := mul_lt_mul_of_pos_right hle hpos
              rw [inv_mul_cancel₀ hpos.ne'] at this; linarith
            have : max 0 (1 - ((m : ℝ) + 1) * Metric.infDist (a i) K) = 0 :=
              max_eq_left (by linarith)
            simp [h_seq, this]
          exact tendsto_const_nhds.congr' (hev.mono fun _ h ↦ h.symm)
    have hlim_le : ∫ a, K.indicator (fun _ ↦ (1 : ℝ)) (a i) * g_i a ∂(μ : Measure X) ≤ 0 :=
      le_of_tendsto htend (Eventually.of_forall fun m ↦
        hcont_test i b (h_seq m) fun _ ↦ le_max_left _ _)
    have hind : (fun a : X ↦ K.indicator (fun _ ↦ (1 : ℝ)) (a i) * g_i a) =
        ((Function.eval i) ⁻¹' K).indicator g_i := by
      funext a; by_cases ha : a i ∈ K <;> simp [ha]
    rw [hind, integral_indicator (hK.measurableSet.preimage (measurable_pi_apply i))] at hlim_le
    exact hlim_le
  have hborel_test : ∀ i (b : A i) (B : Set (A i)), MeasurableSet B →
      ∫ a in (Function.eval i) ⁻¹' B, (ℓ i a - ℓ i (deviate a i b)) ∂(μ : Measure X) ≤ 0 := by
    intro i b B hB
    let g_i : X → ℝ := fun a ↦ ℓ i a - ℓ i (deviate a i b)
    have hgi_cont : Continuous g_i :=
      (ℓ i).continuous.sub ((ℓ i).continuous.comp (continuous_deviate_const i b))
    let M : ℝ := ‖BoundedContinuousFunction.mkOfCompact ⟨g_i, hgi_cont⟩‖ + 1
    have hM_pos : 0 < M := by positivity
    let μi : Measure (A i) := (μ : Measure X).map (Function.eval i)
    have : IsFiniteMeasure μi := Measure.isFiniteMeasure_map _ _
    have hle_eps : ∀ ε : ℝ, 0 < ε →
        ∫ a in (Function.eval i) ⁻¹' B, g_i a ∂(μ : Measure X) ≤ ε := by
      intro ε hε
      obtain ⟨K, hKB, hKcl, hKlt⟩ := hB.exists_isClosed_sdiff_lt (μ := μi) (measure_ne_top μi B)
        (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε / M)).ne'
      have hK_le := hclosed_test i b K hKcl
      have hsub_m : (Function.eval i) ⁻¹' K ⊆ (Function.eval i) ⁻¹' B := preimage_mono hKB
      have hdiff_m : (Function.eval i) ⁻¹' B \ (Function.eval i) ⁻¹' K =
          (Function.eval i) ⁻¹' (B \ K) := rfl
      have hgi_int : Integrable g_i (μ : Measure X) :=
        (BoundedContinuousFunction.mkOfCompact ⟨g_i, hgi_cont⟩).integrable (μ := (μ : Measure X))
      have hunion : ∫ a in (Function.eval i) ⁻¹' B, g_i a ∂(μ : Measure X) =
          ∫ a in (Function.eval i) ⁻¹' K, g_i a ∂(μ : Measure X) +
          ∫ a in (Function.eval i) ⁻¹' (B \ K), g_i a ∂(μ : Measure X) := by
        have hset : (Function.eval i) ⁻¹' B =
            (Function.eval i) ⁻¹' K ∪ (Function.eval i) ⁻¹' (B \ K) := by
          ext a; simp only [Set.mem_preimage, Set.mem_union, Set.mem_sdiff]; constructor
          · intro ha
            by_cases h : a i ∈ K
            · exact Or.inl h
            · exact Or.inr ⟨ha, h⟩
          · rintro (ha | ⟨ha, -⟩)
            · exact hKB ha
            · exact ha
        conv_lhs => rw [hset]
        exact setIntegral_union (disjoint_left.mpr fun a ha1 ha2 ↦ ha2.2 ha1)
          ((hB.diff hKcl.measurableSet).preimage (measurable_pi_apply i))
          hgi_int.integrableOn hgi_int.integrableOn
      have htail : ∫ a in (Function.eval i) ⁻¹' (B \ K), g_i a ∂(μ : Measure X) ≤ ε := by
        calc ∫ a in (Function.eval i) ⁻¹' (B \ K), g_i a ∂(μ : Measure X)
          _ ≤ ∫ a in (Function.eval i) ⁻¹' (B \ K), M ∂(μ : Measure X) :=
              setIntegral_mono_on hgi_int.integrableOn (integrable_const M).integrableOn
                ((hB.diff hKcl.measurableSet).preimage (measurable_pi_apply i)) fun a _ ↦ by
                  have := (BoundedContinuousFunction.mkOfCompact ⟨g_i, hgi_cont⟩).norm_coe_le_norm a
                  change |g_i a| ≤ _ at this
                  linarith [le_abs_self (g_i a)]
          _ = ((μ : Measure X) ((Function.eval i) ⁻¹' (B \ K))).toReal * M := by
              rw [setIntegral_const, smul_eq_mul]; rfl
          _ = (μi (B \ K)).toReal * M := by
              rw [Measure.map_apply (measurable_pi_apply i) (hB.diff hKcl.measurableSet)]
          _ ≤ (ε / M) * M := by
              gcongr
              exact (ENNReal.toReal_le_of_le_ofReal (by positivity) hKlt.le)
          _ = ε := div_mul_cancel₀ ε hM_pos.ne'
      linarith
    by_contra hpos; push Not at hpos
    let I : ℝ := ∫ a in (Function.eval i) ⁻¹' B, g_i a ∂(μ : Measure X)
    have hI : 0 < I := hpos
    have hI2 : I ≤ I / 2 := hle_eps (I / 2) (by linarith)
    linarith
  -- Step 6: Uniform finite-range measurable approximation for any Borel measurable swap `φ`
  refine ⟨μ, fun i φ hφ ↦ ?_⟩
  have h1 : Integrable (fun a : X ↦ ℓ i a) (μ : Measure X) :=
    (BoundedContinuousFunction.mkOfCompact (ℓ i)).integrable (μ := (μ : Measure X))
  have h2 : Integrable (fun a : X ↦ ℓ i (deviate a i (φ (a i)))) (μ : Measure X) := by
    refine Integrable.of_bound ?_ ‖BoundedContinuousFunction.mkOfCompact (ℓ i)‖
      (Eventually.of_forall fun a ↦
        (BoundedContinuousFunction.mkOfCompact (ℓ i)).norm_coe_le_norm _)
    refine ((ℓ i).continuous.measurable.comp
      (measurable_pi_iff.mpr fun j ↦ ?_)).aestronglyMeasurable
    by_cases hj : j = i
    · subst hj
      have heq : (fun a : X ↦ deviate a j (φ (a j)) j) = fun a ↦ φ (a j) :=
        funext fun a ↦ deviate_same ..
      rw [heq]; exact hφ.comp (measurable_pi_apply j)
    · have heq : (fun a : X ↦ deviate a i (φ (a i)) j) = fun a ↦ a j :=
        funext fun a ↦ deviate_of_ne a hj _
      rw [heq]; exact measurable_pi_apply j
  have hle_eps : ∀ δ : ℝ, 0 < δ →
      ∫ a, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) ≤ δ := by
    intro δ hδ
    have hu : UniformContinuous (ℓ i) :=
      CompactSpace.uniformContinuous_of_continuous (ℓ i).continuous
    obtain ⟨r, hr_pos, hr⟩ := Metric.uniformContinuous_iff.mp hu δ hδ
    obtain ⟨k, c, hcov⟩ : ∃ (k : ℕ) (c : Fin k → A i),
        ∀ x : A i, ∃ m : Fin k, dist x (c m) < r := by
      obtain ⟨t, -, ht_fin, ht_cov⟩ :=
        Metric.finite_approx_of_totallyBounded (isCompact_univ (X := A i)).totallyBounded _ hr_pos
      let F : Finset (A i) := ht_fin.toFinset
      let e := F.equivFin
      refine ⟨F.card, fun m ↦ (e.symm m).1, fun x ↦ ?_⟩
      obtain ⟨g, hg, hd⟩ := mem_iUnion₂.mp (ht_cov (Set.mem_univ x))
      have hgF : g ∈ F := ht_fin.mem_toFinset.mpr hg
      exact ⟨e ⟨g, hgF⟩, by simpa only [Equiv.symm_apply_apply, Metric.mem_ball] using hd⟩
    -- Disjointify the open balls `ball (c m) r` into Borel sets `E m`
    let E : Fin k → Set (A i) := fun m ↦
      Metric.ball (c m) r \ ⋃ (l : Fin k) (_ : l < m), Metric.ball (c l) r
    have hE_meas : ∀ m, MeasurableSet (E m) := fun m ↦
      Metric.isOpen_ball.measurableSet.diff
        (MeasurableSet.iUnion fun l ↦ MeasurableSet.iUnion fun _ ↦ Metric.isOpen_ball.measurableSet)
    have hE_disj : Pairwise fun m₁ m₂ : Fin k ↦ Disjoint (E m₁) (E m₂) := by
      intro m₁ m₂ hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact disjoint_left.mpr fun x h1 h2 ↦ h2.2 (mem_iUnion₂.mpr ⟨m₁, hlt, h1.1⟩)
      · exact disjoint_left.mpr fun x h1 h2 ↦ h1.2 (mem_iUnion₂.mpr ⟨m₂, hgt, h2.1⟩)
    have hE_univ : (⋃ m : Fin k, E m) = Set.univ := by
      ext x; simp only [mem_iUnion, Set.mem_univ, iff_true]
      let Sx : Finset (Fin k) := Finset.univ.filter fun m ↦ x ∈ Metric.ball (c m) r
      have hSx : Sx.Nonempty := by
        obtain ⟨m, hm⟩ := hcov x
        exact ⟨m, Finset.mem_filter.mpr ⟨mem_univ m, Metric.mem_ball.mpr hm⟩⟩
      let m₀ : Fin k := Sx.min' hSx
      refine ⟨m₀, (Finset.mem_filter.mp (Finset.min'_mem Sx hSx)).2, ?_⟩
      simp only [mem_iUnion, not_exists]
      intro l hl hmem
      exact not_lt_of_ge (Finset.min'_le Sx l (Finset.mem_filter.mpr ⟨mem_univ l, hmem⟩)) hl
    -- Build finite-range measurable swap approximation
    let B : Fin k → Set X := fun m ↦ (Function.eval i) ⁻¹' (φ ⁻¹' E m)
    have hB_meas : ∀ m, MeasurableSet (B m) := fun m ↦
      (hE_meas m).preimage (hφ.comp (measurable_pi_apply i))
    have hB_disj : Pairwise fun m₁ m₂ : Fin k ↦ Disjoint (B m₁) (B m₂) := fun _ _ hne ↦
      (hE_disj hne).preimage _
    have hB_univ : (⋃ m : Fin k, B m) = Set.univ := by
      ext a; simp only [mem_iUnion, Set.mem_univ, iff_true, B, Set.mem_preimage]
      have hx : φ (a i) ∈ ⋃ m : Fin k, E m := by rw [hE_univ]; exact Set.mem_univ _
      exact mem_iUnion.mp hx
    have hfin_sum : ∑ m : Fin k,
        ∫ a in B m, (ℓ i a - ℓ i (deviate a i (c m))) ∂(μ : Measure X) ≤ 0 :=
      sum_nonpos fun m _ ↦ hborel_test i (c m) (φ ⁻¹' E m) ((hE_meas m).preimage hφ)
    have happrox_m : ∀ m : Fin k,
        ∫ a in B m, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) ≤
        ∫ a in B m, (ℓ i a - ℓ i (deviate a i (c m))) ∂(μ : Measure X) +
          ((μ : Measure X) (B m)).toReal * δ := by
      intro m
      have hi_a : IntegrableOn (fun a : X ↦ ℓ i a - ℓ i (deviate a i (φ (a i)))) (B m)
          (μ : Measure X) := (h1.sub h2).integrableOn
      have hi_c : IntegrableOn (fun a : X ↦ ℓ i a - ℓ i (deviate a i (c m))) (B m)
          (μ : Measure X) :=
        (BoundedContinuousFunction.mkOfCompact
          ⟨fun a : X ↦ ℓ i a - ℓ i (deviate a i (c m)),
           (ℓ i).continuous.sub ((ℓ i).continuous.comp
             (continuous_deviate_const i (c m)))⟩).integrable
          (μ := (μ : Measure X)) |>.integrableOn
      calc ∫ a in B m, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X)
        _ ≤ ∫ a in B m, ((ℓ i a - ℓ i (deviate a i (c m))) + δ) ∂(μ : Measure X) :=
            setIntegral_mono_on hi_a (hi_c.add (integrable_const δ).integrableOn) (hB_meas m)
              fun a ha ↦ by
                have hd : dist (deviate a i (φ (a i))) (deviate a i (c m)) < r := by
                  rw [dist_pi_lt_iff hr_pos]
                  intro j; by_cases hj : j = i
                  · subst hj; rw [deviate_same, deviate_same]
                    exact Metric.mem_ball.mp ha.1
                  · rw [deviate_of_ne _ hj, deviate_of_ne _ hj, dist_self]; exact hr_pos
                have hld : |ℓ i (deviate a i (c m)) - ℓ i (deviate a i (φ (a i)))| < δ := by
                  simpa only [Real.dist_eq, abs_sub_comm] using hr hd
                linarith [(abs_lt.mp hld).2]
        _ = ∫ a in B m, (ℓ i a - ℓ i (deviate a i (c m))) ∂(μ : Measure X) +
              ((μ : Measure X) (B m)).toReal * δ := by
            rw [integral_add hi_c (integrable_const δ).integrableOn, setIntegral_const, smul_eq_mul]
            rfl
    have hsplit_int : ∫ a, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) =
        ∑ m : Fin k, ∫ a in B m, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) := by
      have h := integral_iUnion_fintype hB_meas hB_disj (f := fun a : X ↦
        ℓ i a - ℓ i (deviate a i (φ (a i)))) (fun _ ↦ (h1.sub h2).integrableOn)
      simpa only [hB_univ, setIntegral_univ] using h
    have hmass : ∑ m : Fin k, ((μ : Measure X) (B m)).toReal = 1 := by
      have h := measure_iUnion (μ := (μ : Measure X)) hB_disj hB_meas
      rw [hB_univ, measure_univ, tsum_fintype] at h
      have : (∑ m : Fin k, (μ : Measure X) (B m)).toReal = 1 := by rw [← h]; simp
      rwa [ENNReal.toReal_sum fun _ _ ↦ measure_ne_top _ _] at this
    calc ∫ a, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X)
      _ = ∑ m : Fin k, ∫ a in B m, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) :=
          hsplit_int
      _ ≤ ∑ m : Fin k, (∫ a in B m, (ℓ i a - ℓ i (deviate a i (c m))) ∂(μ : Measure X) +
            ((μ : Measure X) (B m)).toReal * δ) := sum_le_sum fun m _ ↦ happrox_m m
      _ = (∑ m : Fin k, ∫ a in B m, (ℓ i a - ℓ i (deviate a i (c m))) ∂(μ : Measure X)) +
            (∑ m : Fin k, ((μ : Measure X) (B m)).toReal) * δ := by
          rw [sum_add_distrib, sum_mul]
      _ ≤ 0 + 1 * δ := by rw [hmass]; linarith
      _ = δ := by ring
  have hnonpos : ∫ a, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X) ≤ 0 := by
    by_contra hpos; push Not at hpos
    let I : ℝ := ∫ a, (ℓ i a - ℓ i (deviate a i (φ (a i)))) ∂(μ : Measure X)
    have hI : 0 < I := hpos
    have hI2 : I ≤ I / 2 := hle_eps (I / 2) (by linarith)
    linarith
  rw [integral_sub h1 h2] at hnonpos
  linarith

end MeasurableCorrelated

end OptimizationDynamics.Game
