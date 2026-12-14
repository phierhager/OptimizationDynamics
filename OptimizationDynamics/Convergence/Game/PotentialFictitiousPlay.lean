/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay
public import OptimizationDynamics.Game.Potential
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.PSeries
import OptimizationDynamics.Operator.SmoothGradient
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy

/-!
# Fictitious play in finite exact-potential games

The expected potential is a polynomial on the product of mixed-strategy
simplexes. Its first-order decrease is the sum of best-response improvements,
and the simultaneous update has a summable second-order remainder.
-/

public section

open Finset Set Filter Topology

namespace OptimizationDynamics.Game

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
  [∀ i, DecidableEq (A i)] {ℓ : ι → (∀ j, A j) → ℝ} {P : (∀ j, A j) → ℝ}

private theorem lossVector_sub_eq_of_isPotential (hP : (normalForm ℓ).IsPotential P)
    (x : ∀ i, A i → ℝ) (i : ι) (b c : A i) :
    lossVector ℓ i x b - lossVector ℓ i x c =
      lossVector (fun _ ↦ P) i x b - lossVector (fun _ ↦ P) i x c := by
  simp only [lossVector_eq_sum, ← sum_sub_distrib, ← mul_sub]
  refine sum_congr rfl fun r _ ↦ ?_
  let a := (Equiv.piSplitAt i A).symm (c, r)
  have he : deviate a i b = (Equiv.piSplitAt i A).symm (b, r) := by
    ext j
    by_cases hj : j = i
    · subst j
      simp only [deviate, Function.update_self, piSplitAt_symm_apply_self]
    · simp only [a, deviate, Function.update_of_ne hj, piSplitAt_symm_apply_of_ne _ _ _ hj]
  have h := hP (x := a) (by intro j _; exact Set.mem_univ _) i (y := b) (Set.mem_univ _)
  change ℓ i (deviate a i b) - ℓ i a = P (deviate a i b) - P a at h
  rw [he] at h
  rw [h]

private theorem tendsto_zero_of_summable_weighted_of_le_add {e γ : ℕ → ℝ} {B : ℝ}
    (he : ∀ n, 0 ≤ e n) (hγ : ∀ n, 0 ≤ γ n) (hB : 0 ≤ B)
    (hγsum : ¬ Summable γ) (hγsq : Summable fun n ↦ γ n ^ 2)
    (hs : Summable fun n ↦ γ n * e n) (hstep : ∀ n, e (n + 1) ≤ e n + B * γ n) :
    Tendsto e atTop (𝓝 0) := by
  let r (n : ℕ) := 2 * B * (γ n * e n) + B ^ 2 * γ n ^ 2
  have hr : Summable r := (hs.mul_left (2 * B)).add (hγsq.mul_left (B ^ 2))
  obtain ⟨l, hl⟩ := deterministicRobbinsSiegmund_convergence (V := fun n ↦ e n ^ 2) (a := 0)
    (fun n ↦ sq_nonneg _) (fun _ ↦ le_rfl)
    (fun n ↦ add_nonneg (mul_nonneg (by positivity) (mul_nonneg (hγ n) (he n))) (by positivity))
    hr (fun n ↦ by
      have hh := (sq_le_sq₀ (he (n + 1)) (add_nonneg (he n) (mul_nonneg hB (hγ n)))).mpr (hstep n)
      simp only [Pi.zero_apply, add_zero]
      nlinarith only [hh])
  have hl₀ : 0 ≤ l := ge_of_tendsto' hl fun n ↦ sq_nonneg _
  have hlzero : l = 0 := by
    by_contra hlne
    let δ := Real.sqrt (l / 2)
    have hpos : 0 < l := lt_of_le_of_ne hl₀ (Ne.symm hlne)
    have hδ : 0 < δ := Real.sqrt_pos.mpr (half_pos hpos)
    have hδsq : δ ^ 2 = l / 2 := Real.sq_sqrt (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually (lt_mem_nhds (half_lt_self hpos)))
    apply hγsum
    refine (summable_nat_add_iff N).mp ?_
    have htail := (summable_nat_add_iff N).mpr hs
    refine (htail.mul_left δ⁻¹).of_nonneg_of_le (fun n ↦ hγ _) fun n ↦ ?_
    have hb : δ ≤ e (n + N) :=
      (sq_le_sq₀ hδ.le (he _)).mp (hδsq.trans_le (hN _ (by omega)).le)
    rw [le_inv_mul_iff₀ hδ]
    simpa only [mul_comm (γ (n + N)) (e (n + N))] using mul_le_mul_of_nonneg_right hb (hγ (n + N))
  rw [hlzero] at hl
  simpa only [Real.sqrt_zero] using hl.sqrt.congr (fun n ↦ Real.sqrt_sq (he n))

/-- In a finite exact-potential game, every cluster point of the empirical
marginals of simultaneous fictitious play is a mixed Nash equilibrium. The
argument uses the identical-interest reduction of [monderer1996a] and keeps
each player's actual pure best-response choices. -/
@[main_result, cite monderer1996a "Fictitious play property for finite identical-interest games"
    (relation := specializes),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := subsequential)
    (rate := "All cluster points of the empirical marginals are mixed Nash equilibria")]
theorem potentialFictitiousPlay_cluster_point_is_nash
    {a : ℕ → ∀ i, A i} (ha : IsFictitiousPlay ℓ a) (hP : (normalForm ℓ).IsPotential P)
    {p : ∀ i, A i → ℝ} (hp : MapClusterPt p atTop (fun n ↦ fictitiousBeliefs a (n + 1))) :
    (mixedExtension ℓ).IsNashEquilibrium p := by
  let E := ∀ i, A i → ℝ
  let S : Set E := (mixedExtension ℓ).profiles
  let x (n : ℕ) := fictitiousBeliefs a (n + 1)
  let q (n : ℕ) := pureStrategy (a (n + 1))
  let Φ (z : E) := ∑ b : (∀ i, A i), (∏ i, z i (b i)) * P b
  let F := fderiv ℝ Φ
  let gain (z w : E) := -F z (w - z)
  let e (n : ℕ) := gain (x n) (q n)
  let γ (n : ℕ) : ℝ := ((n : ℝ) + 2)⁻¹
  have hγ (n : ℕ) : 0 < γ n := by dsimp [γ]; positivity
  have hγeq (n : ℕ) : γ n = ((n + 2 : ℕ) : ℝ)⁻¹ := by push_cast; rfl
  have hγsum : ¬ Summable γ := by
    simp only [show γ = _ from funext hγeq]
    exact mt (summable_nat_add_iff (f := fun n : ℕ ↦ (n : ℝ)⁻¹) 2).mp
      Real.not_summable_natCast_inv
  have hγsq : Summable fun n ↦ γ n ^ 2 := by
    simp only [hγeq, inv_pow]
    exact (summable_nat_add_iff 2).mpr (Real.summable_nat_pow_inv.mpr (by decide : 1 < 2))
  have hx n : x n ∈ S := fictitiousBeliefs_mem_profiles ℓ a (Nat.succ_pos n)
  have hq n : q n ∈ S := (mem_profiles_mixedExtension ℓ).mpr
    (fun i ↦ single_mem_simplex (a (n + 1) i))
  have hSconv : Convex ℝ S := convex_pi fun _ _ ↦ convex_simplex
  have hScomp : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_simplex
  have hSclosed : IsClosed S := hScomp.isClosed
  have hΦ : ContDiff ℝ 2 Φ := by
    unfold Φ
    apply ContDiff.sum
    intro b _
    apply ContDiff.mul _ contDiff_const
    apply contDiff_prod
    intro i _
    let Pr : E →L[ℝ] (A i → ℝ) := ContinuousLinearMap.proj i
    let Ev : (A i → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (b i)
    exact (Ev.comp Pr).contDiff
  have hF : ContDiff ℝ 1 F := hΦ.fderiv_right (by norm_num)
  obtain ⟨L, hL⟩ := hF.contDiffOn.exists_lipschitzOnWith one_ne_zero hSconv hScomp
  have hg : ContDiff ℝ 1 (fun z : E × E ↦ gain z.1 z.2) := by
    exact (hF.comp contDiff_fst |>.clm_apply (contDiff_snd.sub contDiff_fst)).neg
  obtain ⟨K, hK⟩ := hg.contDiffOn.exists_lipschitzOnWith one_ne_zero
    (hSconv.prod hSconv) (hScomp.prod hScomp)
  have hchoice (n : ℕ) (i : ι) (b : A i) :
      lossVector (fun _ ↦ P) i (x n) (a (n + 1) i) ≤
        lossVector (fun _ ↦ P) i (x n) b := by
    have hbest := ha n i b
    change lossVector ℓ i (x n) (a (n + 1) i) ≤ lossVector ℓ i (x n) b at hbest
    rw [← sub_nonpos, ← lossVector_sub_eq_of_isPotential hP]
    exact sub_nonpos.mpr hbest
  have hgain (z w : E) : gain z w =
      ∑ i, (Φ z - ∑ b, w i b * lossVector (fun _ ↦ P) i z b) := by
    have hg' : (mixedExtension (fun _ : ι ↦ P)).operator z = F z := by
      apply operator_eq_fderiv_of_potential (Φ := Φ) _ (hΦ.differentiable (by decide) z)
      intro i w
      rfl
    change -(F z (w - z)) = _
    rw [← hg', operator_mixedExtension_apply]
    rw [← sum_neg_distrib]
    apply sum_congr rfl fun i _ ↦ ?_
    change -(∑ b, (w i b - z i b) * lossVector (fun _ ↦ P) i z b) = _
    rw [show Φ z = expectedLoss (fun _ ↦ P) i z from rfl, expectedLoss_eq_sum_mul_lossVector]
    simp only [sub_mul, sum_sub_distrib, neg_sub]
  have heq n : e n = ∑ i, (Φ (x n) - lossVector (fun _ ↦ P) i (x n) (a (n + 1) i)) := by
    rw [show e n = gain (x n) (q n) from rfl, hgain]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [show q n i = Pi.single (a (n + 1) i) 1 from rfl, sum_eq_single (a (n + 1) i)]
    · simp
    · intro b _ hb
      simp [hb]
    · simp
  have hmin n i : 0 ≤ Φ (x n) - lossVector (fun _ ↦ P) i (x n) (a (n + 1) i) := by
    have hi := (mem_profiles_mixedExtension ℓ).mp (hx n) i
    have hsum := sum_le_sum (s := (univ : Finset (A i))) fun b _ ↦
      mul_le_mul_of_nonneg_left (hchoice n i b) (hi.1 b)
    rw [← sum_mul, hi.2, one_mul, ← expectedLoss_eq_sum_mul_lossVector] at hsum
    exact sub_nonneg.mpr hsum
  have he n : 0 ≤ e n := by rw [heq]; exact sum_nonneg fun i _ ↦ hmin n i
  have hmax n {w : E} (hw : w ∈ S) : gain (x n) w ≤ e n := by
    rw [hgain, heq]
    apply sum_le_sum fun i _ ↦ sub_le_sub_left ?_ _
    have hi := (mem_profiles_mixedExtension ℓ).mp hw i
    have hsum := sum_le_sum (s := (univ : Finset (A i))) fun b _ ↦
      mul_le_mul_of_nonneg_left (hchoice n i b) (hi.1 b)
    rwa [← sum_mul, hi.2, one_mul] at hsum
  have hupdate n : x (n + 1) - x n = γ n • (q n - x n) := by
    ext i b
    have hh := fictitiousBeliefs_succ a (n + 1) i b
    simp only [Nat.cast_add, Nat.cast_one, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hh ⊢
    change x (n + 1) i b - x n i b = γ n * (q n i b - x n i b)
    change x (n + 1) i b = ((n : ℝ) + 1) / ((n : ℝ) + 1 + 1) * x n i b +
      ((n : ℝ) + 1 + 1)⁻¹ * q n i b at hh
    rw [hh]
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    simp only [γ, show ∀ z : ℝ, z + 1 + 1 = z + 2 by intro z; ring]
    field_simp
    ring
  obtain ⟨C, hC⟩ := hScomp.isBounded.exists_norm_le
  let B : ℝ := max (2 * C) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hdx n : ‖x (n + 1) - x n‖ ≤ γ n * B := by
    rw [hupdate, norm_smul, Real.norm_of_nonneg (hγ n).le]
    apply mul_le_mul_of_nonneg_left _ (hγ n).le
    exact (norm_sub_le _ _).trans ((add_le_add (hC (q n) (hq n)) (hC (x n) (hx n))).trans
      (by dsimp [B]; linarith only [le_max_left (2 * C) 0]))
  obtain ⟨z, _, hlow⟩ := hScomp.exists_isMinOn ⟨x 0, hx 0⟩ hΦ.continuous.continuousOn
  have hdes n :
      Φ (x (n + 1)) - Φ z + γ n * e n ≤ Φ (x n) - Φ z +
        ((L : ℝ) * B ^ 2 / 2) * γ n ^ 2 := by
    have hh := descentLemma_fderiv hSconv (hx n) (hx (n + 1))
      (fun z _ ↦ (hΦ.differentiable (by decide) z).hasFDerivAt) hL
    have hg' : F (x n) (x (n + 1) - x n) = -(γ n * e n) := by
      rw [hupdate, map_smul, smul_eq_mul]
      simp only [e, gain, mul_neg, neg_neg]
    change Φ (x (n + 1)) ≤ Φ (x n) + F (x n) (x (n + 1) - x n) + _ at hh
    rw [hg'] at hh
    have hs := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (hdx n)
    nlinarith only [hh, mul_le_mul_of_nonneg_left hs (show 0 ≤ (L : ℝ) from L.coe_nonneg)]
  let c : ℝ := (L : ℝ) * B ^ 2 / 2
  have hs : Summable (fun n ↦ γ n * e n) :=
    summable_of_add_le_add (V := fun n ↦ Φ (x n) - Φ z)
      (fun n ↦ sub_nonneg.mpr (hlow (hx n))) (fun n ↦ mul_nonneg (hγ n).le (he n))
      (fun _ ↦ by dsimp [c]; positivity) (hγsq.mul_left c) hdes
  have hstep n : e (n + 1) ≤ e n + ((K : ℝ) * B) * γ n := by
    have hdist := hK.dist_le_mul (x (n + 1), q (n + 1)) ⟨hx _, hq _⟩
      (x n, q (n + 1)) ⟨hx _, hq _⟩
    change dist (e (n + 1)) (gain (x n) (q (n + 1))) ≤
      (K : ℝ) * max (dist (x (n + 1)) (x n)) (dist (q (n + 1)) (q (n + 1))) at hdist
    rw [Real.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm] at hdist
    have hle := (le_abs_self _).trans hdist
    nlinarith only [hle, hmax n (hq (n + 1)),
      mul_le_mul_of_nonneg_left (hdx n) K.coe_nonneg]
  have hlim := tendsto_zero_of_summable_weighted_of_le_add he (fun n ↦ (hγ n).le)
    (show 0 ≤ (K : ℝ) * B by positivity) hγsum hγsq hs hstep
  obtain ⟨m, hm, hmp⟩ := hp.tendsto_subseq
  rw [isNashEquilibrium_mixedExtension_iff]
  refine ⟨(mem_profiles_mixedExtension ℓ).mp
    (hSclosed.mem_of_tendsto hmp (Eventually.of_forall fun j ↦ hx (m j))), fun i b ↦ ?_⟩
  have hdev (n : ℕ) : expectedLoss ℓ i (x n) - lossVector ℓ i (x n) b ≤ e n := by
    have hi := (mem_profiles_mixedExtension ℓ).mp (hx n) i
    have hs' := sum_congr (s₁ := univ) rfl fun d _ ↦ congrArg (fun r ↦ x n i d * r)
      (lossVector_sub_eq_of_isPotential hP (x n) i d b)
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hi.2, one_mul,
      ← expectedLoss_eq_sum_mul_lossVector] at hs'
    rw [hs']
    change Φ (x n) - lossVector (fun _ ↦ P) i (x n) b ≤ e n
    rw [heq]
    exact (sub_le_sub_left (hchoice n i b) _).trans
      (single_le_sum (fun j _ ↦ hmin n j) (mem_univ i))
  have hcont : Continuous fun z ↦ expectedLoss ℓ i z - lossVector ℓ i z b := by
    have hcont' : Continuous (expectedLoss ℓ i) := by
      unfold expectedLoss
      fun_prop
    exact hcont'.sub (continuous_lossVector ℓ i b)
  exact sub_nonpos.mp (le_of_tendsto_of_tendsto' (hcont.continuousAt.tendsto.comp hmp)
    (hlim.comp hm.tendsto_atTop) (fun j ↦ hdev (m j)))

/-- Empirical marginals approach the set of mixed Nash equilibria in finite
exact-potential games, by the fictitious-play property in [monderer1996a]. -/
@[main_result, cite monderer1996a "Convergence to the set of mixed Nash equilibria"
    (relation := specializes),
  convergence (problem := potential) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "Convergence to the mixed Nash set")]
theorem potentialFictitiousPlay_approaches_nash_set {a : ℕ → ∀ i, A i}
    (ha : IsFictitiousPlay ℓ a) (hP : (normalForm ℓ).IsPotential P) :
    Tendsto (fun n ↦ fictitiousBeliefs a (n + 1)) atTop
      (𝓝ˢ {p | (mixedExtension ℓ).IsNashEquilibrium p}) := by
  have hC : IsCompact (mixedExtension ℓ).profiles := isCompact_univ_pi fun _ ↦ isCompact_simplex
  exact hC.tendsto_nhdsSet_of_mapClusterPt
    (Eventually.of_forall fun n ↦ fictitiousBeliefs_mem_profiles ℓ a (Nat.succ_pos n))
    (fun p _ hp ↦ potentialFictitiousPlay_cluster_point_is_nash ha hP hp)

end OptimizationDynamics.Game

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias Game.isNashEquilibrium_of_mapClusterPt_fictitiousBeliefs_of_isPotential :=
  OptimizationDynamics.Game.potentialFictitiousPlay_cluster_point_is_nash

@[deprecated (since := "2026-12-13")]
alias Game.tendsto_nhdsSet_fictitiousBeliefs_of_isPotential :=
  OptimizationDynamics.Game.potentialFictitiousPlay_approaches_nash_set

@[deprecated (since := "2026-12-13")]
alias Game.potentialFictitiousPlay_approachesNashSet :=
  OptimizationDynamics.Game.potentialFictitiousPlay_approaches_nash_set

@[deprecated (since := "2026-12-13")]
alias Game.potentialFictitiousPlay_clusterPoint_isNash :=
  OptimizationDynamics.Game.potentialFictitiousPlay_cluster_point_is_nash

end OptimizationDynamics
