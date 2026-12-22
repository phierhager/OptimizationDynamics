/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Selected and adapted from PaperLib/Optimization/FirstOrder/BlockCoordinateDescent.lean,
formal-papers commit 6fbdced1be1cb1154052f19f5ca64052e32dc819 (see [paperlib2026t]).
Changes: shared exact cyclic prefixes and trajectory limit set, compact initial feasible
sublevel rather than compact coordinate constraints, and existing first-order calculus.
-/

module

public import OptimizationDynamics.Dynamics.CyclicBlockCoordinate
public import OptimizationDynamics.Dynamics.LimitSet
public import Mathlib.Analysis.Calculus.FDeriv.Defs
import OptimizationDynamics.Convergence.BlockCoordinate.CyclicBasic
import OptimizationDynamics.Foundations.Analysis.Convex.FlatDerivative
import Mathlib.Analysis.Calculus.FDeriv.Pi
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv

/-!
# Convex finite cyclic minimization without slice uniqueness

One compact initial feasible sublevel bounds all actual intermediate states. Simultaneous
compact extraction and flat-segment derivative invariance give global optimality of
cluster points, without requiring compact coordinate constraints or unique slice minima.
-/

@[expose] public section

open Filter Set Topology

namespace OptimizationDynamics

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

omit [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] in
private lemma real_cyclic_prefix_bounds {X : ∀ i, Set (E i)} {F : (∀ i, E i) → ℝ}
    {x : ℕ → ∀ i, E i}
    (hx : IsCyclicBlockCoordinateSequence X (fun z ↦ (F z : EReal)) x)
    (n : ℕ) {r : ℕ} (hr : r ≤ m + 1) :
    F (x (n + 1)) ≤ F (cyclicBlockPrefix (x n) (x (n + 1)) r) ∧
      F (cyclicBlockPrefix (x n) (x (n + 1)) r) ≤ F (x n) :=
  ⟨EReal.coe_le_coe_iff.mp (hx.prefix_bounds n hr).1,
    EReal.coe_le_coe_iff.mp (hx.prefix_bounds n hr).2⟩

/-- **Global optimality of convex cyclic cluster points without slice uniqueness.**
Convex coordinate constraints, a globally convex differentiable objective, and one compact
initial feasible sublevel make every actual cyclic trajectory cluster point a global minimum.
This differs from [paperlib2026t] by using the shared cycle and limit set, one joint compact
extraction, existing first-order calculus, and no globally compact coordinate constraints. -/
@[main_result, cite paperlib2026t (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Global minimum cluster points without slice uniqueness")]
theorem cyclicBlockCoordinate_cluster_minimizer_of_convex
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {F : (∀ i, E i) → ℝ} (hF : ConvexOn ℝ univ F) (hd : Differentiable ℝ F)
    {x : ℕ → ∀ i, E i}
    (hx : IsCyclicBlockCoordinateSequence X (fun z ↦ (F z : EReal)) x)
    (hK : IsCompact {z | z ∈ pi univ X ∧ F z ≤ F (x 0)})
    {p : ∀ i, E i} (hp : p ∈ trajectoryLimitSet atTop x) :
    p ∈ pi univ X ∧ IsMinOn F (pi univ X) p := by
  let K := {z | z ∈ pi univ X ∧ F z ≤ F (x 0)}
  let z : ℕ → Fin (m + 2) → ∀ i, E i :=
    fun n j ↦ cyclicBlockPrefix (x n) (x (n + 1)) j.val
  have hz₀ : ∀ n, z n 0 = x n := fun n ↦ cyclicBlockPrefix_zero _ _
  have hanti : Antitone (fun n ↦ F (x n)) :=
    fun _ _ hab ↦ EReal.coe_le_coe_iff.mp (hx.antitone_obj hab)
  have hzK : ∀ n j, z n j ∈ K := fun n j ↦
    ⟨cyclicBlockPrefix_mem_pi (hx.mem_pi n) (hx.mem_pi (n + 1)) j.val,
      ((real_cyclic_prefix_bounds hx n (Nat.le_of_lt_succ j.isLt)).2).trans
        (hanti (Nat.zero_le n))⟩
  have hxK : ∀ n, x n ∈ K := fun n ↦ by simpa only [hz₀] using hzK n 0
  have hbdd : BddBelow (range (fun n ↦ F (x n))) := by
    obtain ⟨B, hB⟩ := (hK.image hd.continuous).bddBelow
    exact ⟨B, by rintro _ ⟨n, rfl⟩; exact hB ⟨x n, hxK n, rfl⟩⟩
  let L := ⨅ n, F (x n)
  have hcost : Tendsto (fun n ↦ F (x n)) atTop (𝓝 L) :=
    tendsto_atTop_ciInf hanti hbdd
  have hzcost : ∀ j, Tendsto (fun n ↦ F (z n j)) atTop (𝓝 L) := by
    intro j
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le
      (hcost.comp (tendsto_add_atTop_nat 1)) hcost
      (fun n ↦ (real_cyclic_prefix_bounds hx n (Nat.le_of_lt_succ j.isLt)).1)
      (fun n ↦ (real_cyclic_prefix_bounds hx n (Nat.le_of_lt_succ j.isLt)).2)
  obtain ⟨σ, hσ, hxp⟩ := (mem_trajectoryLimitSet.mp hp).tendsto_subseq
  have htuple : IsCompact (pi univ (fun _ : Fin (m + 2) ↦ K)) :=
    isCompact_univ_pi fun _ ↦ hK
  obtain ⟨zb, hzb, τ, hτ, hzt⟩ := htuple.tendsto_subseq
    (x := fun n ↦ z (σ n)) (fun n j _ ↦ hzK (σ n) j)
  have hlim : ∀ j, Tendsto (fun n ↦ z (σ (τ n)) j) atTop (𝓝 (zb j)) :=
    fun j ↦ (tendsto_pi_nhds.mp hzt) j
  have hzb₀ : zb 0 = p := tendsto_nhds_unique (hlim 0) (by
    simpa only [hz₀, Function.comp_def] using hxp.comp hτ.tendsto_atTop)
  have hzbX : ∀ j, zb j ∈ pi univ X := fun j ↦ (hzb j (mem_univ j)).1
  have hFzb : ∀ j, F (zb j) = L := fun j ↦ tendsto_nhds_unique
    ((hd.continuous.tendsto (zb j)).comp (hlim j))
    ((hzcost j).comp (hσ.comp hτ).tendsto_atTop)
  have hstep : ∀ n (i : Fin (m + 1)),
      z n i.succ = Function.update (z n i.castSucc) i (z n i.succ i) := by
    intro n i
    change cyclicBlockPrefix (x n) (x (n + 1)) (i.val + 1) =
      Function.update (cyclicBlockPrefix (x n) (x (n + 1)) i.val) i
        (cyclicBlockPrefix (x n) (x (n + 1)) (i.val + 1) i)
    rw [cyclicBlockPrefix_apply_of_lt _ _ (Nat.lt_succ_self _)]
    exact (update_cyclicBlockPrefix _ _ i).symm
  have hsubmin : ∀ (i : Fin (m + 1)) {v : E i}, v ∈ X i →
      L ≤ F (Function.update (zb i.castSucc) i v) := by
    intro i v hv
    refine le_of_tendsto_of_tendsto
      ((hzcost i.succ).comp (hσ.comp hτ).tendsto_atTop)
      ((hd.continuous.tendsto _).comp ((hlim i.castSucc).update i tendsto_const_nhds))
      (Eventually.of_forall fun n ↦ ?_)
    have hh := hx.isMinOn_step (σ (τ n)) i hv
    change (F (Function.update (cyclicBlockPrefix (x (σ (τ n)))
      (x (σ (τ n) + 1)) i.val) i (x (σ (τ n) + 1) i)) : EReal) ≤
      F (Function.update (z (σ (τ n)) i.castSucc) i v) at hh
    rw [update_cyclicBlockPrefix] at hh
    exact EReal.coe_le_coe_iff.mp hh
  have hgrad : ∀ j : Fin (m + 2), fderiv ℝ F (zb j) = fderiv ℝ F p := by
    intro j
    induction j using Fin.induction with
    | zero => rw [hzb₀]
    | succ i ih =>
      have hsucc : zb i.succ = Function.update (zb i.castSucc) i (zb i.succ i) := by
        have hu := (hlim i.castSucc).update i
          (((continuous_apply i).tendsto (zb i.succ)).comp (hlim i.succ))
        have hu' := hu.congr (fun n ↦ (hstep (σ (τ n)) i).symm)
        exact tendsto_nhds_unique (hlim i.succ) hu'
      let w : E i := (1 / 2 : ℝ) • (zb i.castSucc i + zb i.succ i)
      have hw : w ∈ X i := by
        have hc := hX i (hzbX i.castSucc i (mem_univ i)) (hzbX i.succ i (mem_univ i))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        simpa [w, smul_add] using hc
      have hmid : Function.update (zb i.castSucc) i w =
          (1 / 2 : ℝ) • (zb i.castSucc + zb i.succ) := by
        ext j
        by_cases hji : j = i
        · subst hji; simp [w]
        · rw [Function.update_of_ne hji]
          have hcoord : zb i.succ j = zb i.castSucc j := by
            rw [hsucc, Function.update_of_ne hji]
          simp only [Pi.smul_apply, Pi.add_apply, hcoord]
          module
      have hge : L ≤ F ((1 / 2 : ℝ) • (zb i.castSucc + zb i.succ)) := by
        rw [← hmid]
        exact hsubmin i hw
      have hle : F ((1 / 2 : ℝ) • (zb i.castSucc + zb i.succ)) ≤ L := by
        have hc := hF.2 (mem_univ (zb i.castSucc)) (mem_univ (zb i.succ))
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [← smul_add] at hc
        simp only [smul_eq_mul] at hc
        linarith [hFzb i.castSucc, hFzb i.succ]
      have heq := hF.fderiv_eq_of_eq_midpoint (hd (zb i.castSucc)) (hd (zb i.succ))
        (hd ((1 / 2 : ℝ) • (zb i.castSucc + zb i.succ)))
        ((hFzb i.castSucc).trans (hFzb i.succ).symm)
        ((le_antisymm hle hge).trans (hFzb i.castSucc).symm)
      exact heq.symm.trans ih
  have hcoord : ∀ i : Fin (m + 1), zb i.castSucc i = p i := by
    intro i
    exact tendsto_nhds_unique
      (((continuous_apply i).tendsto (zb i.castSucc)).comp (hlim i.castSucc)) (by
        simpa [z, cyclicBlockPrefix, Function.comp_def] using
          (((continuous_apply i).tendsto p).comp (hxp.comp hτ.tendsto_atTop)))
  refine ⟨hzb₀ ▸ hzbX 0, fun y hy ↦ ?_⟩
  have hdir : ∀ i : Fin (m + 1),
      0 ≤ fderiv ℝ F p (Pi.single i (y i - p i)) := by
    intro i
    have hmin : IsMinOn (fun u ↦ F (Function.update (zb i.castSucc) i u)) (X i)
        (zb i.castSucc i) := by
      intro v hv
      change F (Function.update (zb i.castSucc) i (zb i.castSucc i)) ≤
        F (Function.update (zb i.castSucc) i v)
      rw [Function.update_eq_self, hFzb i.castSucc]
      exact hsubmin i hv
    have hFd : HasFDerivAt F (fderiv ℝ F (zb i.castSucc))
        (Function.update (zb i.castSucc) i (zb i.castSucc i)) := by
      simpa only [Function.update_eq_self] using (hd (zb i.castSucc)).hasFDerivAt
    have hslice := hFd.comp (zb i.castSucc i)
      (hasFDerivAt_update (𝕜 := ℝ) (zb i.castSucc) (zb i.castSucc i))
    have hn := hmin.fderiv_apply_sub_nonneg (hX i) (hzbX i.castSucc i (mem_univ i))
      (hy i (mem_univ i)) hslice
    have hsingle : (ContinuousLinearMap.pi (Pi.single i (ContinuousLinearMap.id ℝ (E i))))
        (y i - zb i.castSucc i) = Pi.single i (y i - zb i.castSucc i) := by
      ext j
      by_cases hji : j = i
      · subst hji; simp
      · simp [hji]
    simp only [ContinuousLinearMap.comp_apply, hsingle] at hn
    rwa [hgrad i.castSucc, hcoord i] at hn
  have hdecomp : y - p = ∑ i : Fin (m + 1), Pi.single i (y i - p i) := by
    ext i
    simp
  have hnonneg : 0 ≤ fderiv ℝ F p (y - p) := by
    rw [hdecomp, map_sum]
    exact Finset.sum_nonneg fun i _ ↦ hdir i
  have hs := hF.fderiv_apply_sub_le (mem_univ p) (mem_univ y) (hd p).hasFDerivAt
  change F p ≤ F y
  linarith


/-- **Constructed convex cyclic path, global minima, and limiting optimal value.**
A feasible start and one compact initial feasible sublevel construct every exact cyclic
update, a nonempty compact global-minimum cluster set, and convergence of objective values.
This differs from [paperlib2026t] by constructing the trajectory and minimum points from the
initial sublevel, without supplied minima, slice uniqueness, or compact whole constraints. -/
@[main_result, cite paperlib2026t (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := subsequential)
    (rate := "Constructed global-minimum cluster set and convergence of objective values")]
theorem cyclicBlockCoordinate_minimizing_trajectory_exists
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {F : (∀ i, E i) → ℝ} (hF : ConvexOn ℝ univ F) (hd : Differentiable ℝ F)
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X)
    (hK : IsCompact {z | z ∈ pi univ X ∧ F z ≤ F p₀}) :
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧
      IsCyclicBlockCoordinateSequence X (fun z ↦ (F z : EReal)) x ∧
      (∀ n, x n ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀}) ∧
      (trajectoryLimitSet atTop x).Nonempty ∧ IsCompact (trajectoryLimitSet atTop x) ∧
      ∀ p ∈ trajectoryLimitSet atTop x,
        p ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀} ∧ IsMinOn F (pi univ X) p ∧
        Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F p)) := by
  obtain ⟨x, hx, hseq, hmid⟩ := cyclicBlockCoordinate_trajectory_exists
    (Φ := fun z ↦ (F z : EReal)) p₀ hp₀
    (continuous_coe_real_ereal.comp hd.continuous).lowerSemicontinuous
    (by simpa only [EReal.coe_le_coe_iff] using hK)
  have hmem : ∀ n, x n ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀} := by
    intro n
    have hm : x n ∈ pi univ X ∧ (F (x n) : EReal) ≤ F p₀ := by
      simpa only [cyclicBlockPrefix_zero] using hmid n 0 (Nat.zero_le (m + 1))
    exact ⟨hm.1, EReal.coe_le_coe_iff.mp hm.2⟩
  have hKx : IsCompact {z | z ∈ pi univ X ∧ F z ≤ F (x 0)} := by
    simpa only [hx] using hK
  have hsub := trajectoryLimitSet_subset (l := atTop) hK.isClosed
    (Eventually.of_forall hmem)
  have hanti : Antitone (fun n ↦ F (x n)) :=
    fun _ _ hab ↦ EReal.coe_le_coe_iff.mp (hseq.antitone_obj hab)
  refine ⟨x, hx, hseq, hmem,
    trajectoryLimitSet_nonempty hK (Eventually.of_forall hmem),
    isCompact_trajectoryLimitSet hK (Eventually.of_forall hmem), fun p hp ↦ ?_⟩
  obtain ⟨_, hmin⟩ := cyclicBlockCoordinate_cluster_minimizer_of_convex hX hF hd hseq hKx hp
  have hb : BddBelow (range (fun n ↦ F (x n))) :=
    ⟨F p, by rintro _ ⟨n, rfl⟩; exact hmin (hseq.mem_pi n)⟩
  have ht := tendsto_atTop_ciInf hanti hb
  obtain ⟨σ, hσ, hxp⟩ := (mem_trajectoryLimitSet.mp hp).tendsto_subseq
  have heq : (⨅ n, F (x n)) = F p :=
    tendsto_nhds_unique (ht.comp hσ.tendsto_atTop)
      ((hd.continuous.tendsto p).comp hxp)
  exact ⟨hsub hp, hmin, heq ▸ ht⟩

/-- **Constructed convex cyclic convergence under uniqueness of the global minimum.**
The trajectory and its global-minimum limit are constructed from the compact initial
feasible sublevel. This differs from [paperlib2026t] by using shared compact unique-cluster
convergence without a supplied minimizer, slice uniqueness, or compact whole constraints. -/
@[main_result, cite paperlib2026t (relation := adapted),
  convergence (problem := convexOptimization) (algorithm := blockCoordinate) (mode := lastIterate)
    (rate := "Constructed convergence to a unique global minimum")]
theorem cyclicBlockCoordinate_trajectory_tendsto_of_unique_minimizer
    {X : ∀ i, Set (E i)} (hX : ∀ i, Convex ℝ (X i))
    {F : (∀ i, E i) → ℝ} (hF : ConvexOn ℝ univ F) (hd : Differentiable ℝ F)
    (p₀ : ∀ i, E i) (hp₀ : p₀ ∈ pi univ X)
    (hK : IsCompact {z | z ∈ pi univ X ∧ F z ≤ F p₀})
    (huniq : ∀ p ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀},
      ∀ q ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀},
      IsMinOn F (pi univ X) p → IsMinOn F (pi univ X) q → p = q) :
    ∃ x : ℕ → ∀ i, E i, x 0 = p₀ ∧
      IsCyclicBlockCoordinateSequence X (fun z ↦ (F z : EReal)) x ∧
      ∃ p ∈ {z | z ∈ pi univ X ∧ F z ≤ F p₀},
        IsMinOn F (pi univ X) p ∧ Tendsto x atTop (𝓝 p) ∧
        Tendsto (fun n ↦ F (x n)) atTop (𝓝 (F p)) := by
  obtain ⟨x, hx, hseq, hmem, hne, _, hstat⟩ :=
    cyclicBlockCoordinate_minimizing_trajectory_exists hX hF hd p₀ hp₀ hK
  obtain ⟨p, hp⟩ := hne
  obtain ⟨hpK, hpmin, hpcost⟩ := hstat p hp
  refine ⟨x, hx, hseq, p, hpK, hpmin, hK.tendsto_nhds_of_unique_mapClusterPt
    (Eventually.of_forall hmem) ?_, hpcost⟩
  intro q hq hqc
  exact huniq q hq p hpK (hstat q (mem_trajectoryLimitSet.mpr hqc)).2.1 hpmin

end OptimizationDynamics
