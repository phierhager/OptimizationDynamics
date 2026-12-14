/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay.ZeroSum
public import OptimizationDynamics.Dynamics.StochasticApproximation.Limit
public import OptimizationDynamics.Game.CorrelatedEquilibrium
import Mathlib.Analysis.PSeries
import OptimizationDynamics.Dynamics.StochasticApproximation.AffinePath

/-!
# Discrete matrix fictitious play and its Marchaud drift

The iterates are the two empirical marginals. The row minimizes and the
column maximizes, with arbitrary pure best responses at ties. The affine
interpolation in harmonic time is a perturbed solution of the same
best-response inclusion used in the continuous gap analysis.
-/

@[expose] public section

open Set Filter Finset Topology MeasureTheory Matrix

namespace OptimizationDynamics.Game

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
  {M : Matrix I J ℝ}

/-- Mixtures supported on the actions of score `c`. When `c` is an extremal
score, these are the mixed best responses. -/
def optimalMixtures {K : Type*} [Fintype K] (scores : K → ℝ) (c : ℝ) : Set (K → ℝ) :=
  {p | p ∈ simplex K ∧ ∀ i, p i * (scores i - c) = 0}

private theorem single_mem_optimalMixtures {K : Type*} [Fintype K]
    [DecidableEq K] {scores : K → ℝ} {c : ℝ} {i : K} (h : scores i = c) :
    (Pi.single i 1 : K → ℝ) ∈ optimalMixtures scores c := by
  refine ⟨single_mem_simplex i, fun j ↦ ?_⟩
  by_cases hj : j = i
  · subst j
    simp [h]
  · simp [Pi.single_eq_of_ne hj]

private theorem optimalMixtures_convex {K : Type*} [Fintype K] (scores : K → ℝ) (c : ℝ) :
    Convex ℝ (optimalMixtures scores c) := by
  intro p hp q hq α β hα hβ hab
  refine ⟨convex_simplex hp.1 hq.1 hα hβ hab, fun i ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
    hp.2 i, hq.2 i, mul_zero, add_zero]

private theorem isClosed_optimalMixtures_preimage {K X : Type*} [Fintype K] [TopologicalSpace X]
    {p scores : X → K → ℝ} {value : X → ℝ} (hp : Continuous p) (hs : Continuous scores)
    (hv : Continuous value) : IsClosed {z | p z ∈ optimalMixtures (scores z) (value z)} := by
  have heq : {z | p z ∈ optimalMixtures (scores z) (value z)} =
      (p ⁻¹' simplex K) ∩ ⋂ i, {z | p z i * (scores z i - value z) = 0} := by
    ext z
    simp [optimalMixtures]
  rw [heq]
  refine (isClosed_simplex.preimage hp).inter (isClosed_iInter fun i ↦ ?_)
  exact isClosed_eq (((continuous_apply i).comp hp).mul (((continuous_apply i).comp hs).sub hv))
    continuous_const

private theorem norm_le_one_of_mem_simplex {K : Type*} [Fintype K] {p : K → ℝ}
    (hp : p ∈ simplex K) : ‖p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i ↦ ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 i)]
  exact le_one_of_mem_simplex hp i

/-- The negative best-response velocity at a pair of marginals. The drift is
the current pair minus any supported pair of optimal mixed responses. -/
noncomputable def matrixBestResponseDrift (M : Matrix I J ℝ)
    (z : (I → ℝ) × (J → ℝ)) : Set ((I → ℝ) × (J → ℝ)) :=
  {v | z.1 - v.1 ∈ optimalMixtures (matrixRowLosses M z.2) (matrixGameLowerValue M z.2) ∧
    z.2 - v.2 ∈ optimalMixtures (matrixColumnLosses M z.1) (matrixGameUpperValue M z.1)}

/-- The zero-sum best-response drift satisfies the hypotheses of the
differential-inclusion limit theorem. The value envelopes are continuous,
and each response fiber is a face of a finite simplex. -/
theorem isMarchaudDrift_matrixBestResponseDrift (M : Matrix I J ℝ) :
    IsMarchaudDrift (matrixBestResponseDrift M) := by
  classical
  refine ⟨?_, ?_, ?_, ⟨1, ?_⟩⟩
  · intro z
    obtain ⟨i, _, hi⟩ :=
      exists_mem_eq_sup' univ_nonempty (fun i ↦ -matrixRowLosses M z.2 i)
    obtain ⟨j, _, hj⟩ := exists_mem_eq_sup' univ_nonempty (matrixColumnLosses M z.1)
    have hi' : matrixRowLosses M z.2 i = matrixGameLowerValue M z.2 := by
      simp only [matrixGameLowerValue, hi, neg_neg]
    have hj' : matrixColumnLosses M z.1 j = matrixGameUpperValue M z.1 := hj.symm
    refine ⟨(z.1 - Pi.single i 1, z.2 - Pi.single j 1), ?_⟩
    change z.1 - (z.1 - Pi.single i 1) ∈
      optimalMixtures (matrixRowLosses M z.2) (matrixGameLowerValue M z.2) ∧
      z.2 - (z.2 - Pi.single j 1) ∈
        optimalMixtures (matrixColumnLosses M z.1) (matrixGameUpperValue M z.1)
    rw [sub_sub_cancel, sub_sub_cancel]
    exact ⟨single_mem_optimalMixtures hi', single_mem_optimalMixtures hj'⟩
  · intro z p hp q hq α β hα hβ hab
    have he (r u v : (I → ℝ) × (J → ℝ)) :
        r - (α • u + β • v) = α • (r - u) + β • (r - v) := by
      rw [smul_sub, smul_sub, sub_add_sub_comm, ← add_smul, hab, one_smul]
    have h₁ := congrArg Prod.fst (he z p q)
    have h₂ := congrArg Prod.snd (he z p q)
    simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst, Prod.snd_sub, Prod.snd_add,
      Prod.smul_snd] at h₁ h₂
    exact ⟨h₁ ▸ optimalMixtures_convex _ _ hp.1 hq.1 hα hβ hab,
      h₂ ▸ optimalMixtures_convex _ _ hp.2 hq.2 hα hβ hab⟩
  · exact (isClosed_optimalMixtures_preimage
      (p := fun z : ((I → ℝ) × (J → ℝ)) × ((I → ℝ) × (J → ℝ)) ↦ z.1.1 - z.2.1)
      (scores := fun z ↦ matrixRowLosses M z.1.2) (value := fun z ↦ matrixGameLowerValue M z.1.2)
      (continuous_fst.fst.sub continuous_snd.fst)
      ((matrixRowLosses M).continuous.comp continuous_fst.snd)
      ((matrixGameLowerValue_lipschitz M).continuous.comp continuous_fst.snd)).inter
        (isClosed_optimalMixtures_preimage
          (p := fun z : ((I → ℝ) × (J → ℝ)) × ((I → ℝ) × (J → ℝ)) ↦ z.1.2 - z.2.2)
          (scores := fun z ↦ matrixColumnLosses M z.1.1)
          (value := fun z ↦ matrixGameUpperValue M z.1.1)
          (continuous_fst.snd.sub continuous_snd.snd)
          ((matrixColumnLosses M).continuous.comp continuous_fst.fst)
          ((matrixGameUpperValue_lipschitz M).continuous.comp continuous_fst.fst))
  · intro z v hv
    have hn : ‖z - v‖ ≤ 1 := by
      rw [Prod.norm_def, max_le_iff]
      exact ⟨norm_le_one_of_mem_simplex hv.1.1, norm_le_one_of_mem_simplex hv.2.1⟩
    calc
      ‖v‖ ≤ ‖v - z‖ + ‖z‖ := norm_le_norm_sub_add _ _
      _ ≤ 1 + ‖z‖ := add_le_add_left (by rwa [norm_sub_rev v z]) _
      _ = _ := by simp

/-- An entire solution of the matrix best-response drift in the two simplices
gives the forward best-response solution used in the gap identity. -/
theorem isZeroSumBestResponseSolution_of_entire {z : ℝ → (I → ℝ) × (J → ℝ)}
    (h : IsDifferentialInclusionSolution (matrixBestResponseDrift M) z)
    (hz : ∀ t ≥ 0, z t ∈ simplex I ×ˢ simplex J) :
    IsZeroSumBestResponseSolution M (fun t ↦ (z t).1) (fun t ↦ (z t).2) := by
  refine ⟨hz, fun t _ ↦ ⟨?_, ?_⟩, ?_⟩
  · exact (LipschitzWith.prod_fst.comp_absolutelyContinuousOnInterval (h.absolutelyContinuous 0 t))
  · exact (LipschitzWith.prod_snd.comp_absolutelyContinuousOnInterval (h.absolutelyContinuous 0 t))
  filter_upwards [h.velocity] with t ht _
  obtain ⟨d, hd, hv⟩ := ht
  let a := (z t).1 - (-d).1
  let b := (z t).2 - (-d).2
  have ha : a - (z t).1 = d.1 := by simp [a, sub_neg_eq_add, add_sub_cancel_left]
  have hb : b - (z t).2 = d.2 := by simp [b, sub_neg_eq_add, add_sub_cancel_left]
  refine ⟨a, b, hv.1.1, hv.2.1, ?_, ?_, ?_, ?_⟩
  · rw [ha]
    exact (ContinuousLinearMap.fst ℝ (I → ℝ) (J → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  · rw [hb]
    exact (ContinuousLinearMap.snd ℝ (I → ℝ) (J → ℝ)).hasFDerivAt.comp_hasDerivAt t hd
  · intro i hi
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hv.1.2 i)).resolve_left hi.ne')
  · intro j hj
    exact sub_eq_zero.mp ((mul_eq_zero.mp (hv.2.2 j)).resolve_left hj.ne')

variable [DecidableEq I] [DecidableEq J]

/-- The empirical row and column marginals after the first `n` pure plays. -/
noncomputable def matrixFictitiousBeliefs (a : ℕ → I) (b : ℕ → J) (n : ℕ) :
    (I → ℝ) × (J → ℝ) :=
  (empiricalDistribution a n, empiricalDistribution b n)

/-- A pair of pure responses optimal against the two current empirical marginals. -/
def IsMatrixFictitiousPlayUpdate (M : Matrix I J ℝ) (p : (I → ℝ) × (J → ℝ))
    (a : I) (b : J) : Prop :=
  matrixRowLosses M p.2 a = matrixGameLowerValue M p.2 ∧
    matrixColumnLosses M p.1 b = matrixGameUpperValue M p.1

/-- Simultaneous pure fictitious play for a matrix game, with the first play
arbitrary and every subsequent play optimal against the other marginal. -/
def IsMatrixFictitiousPlay (M : Matrix I J ℝ) (a : ℕ → I) (b : ℕ → J) : Prop :=
  ∀ n : ℕ, IsMatrixFictitiousPlayUpdate M (matrixFictitiousBeliefs a b (n + 1))
    (a (n + 1)) (b (n + 1))

omit [Nonempty I] [Nonempty J] in
theorem matrixFictitiousBeliefs_mem (a : ℕ → I) (b : ℕ → J) {n : ℕ} (hn : 0 < n) :
    matrixFictitiousBeliefs a b n ∈ simplex I ×ˢ simplex J :=
  ⟨empiricalDistribution_mem a hn, empiricalDistribution_mem b hn⟩

private theorem empiricalDistribution_succ_update {K : Type*} [DecidableEq K] (a : ℕ → K)
    (n : ℕ) : empiricalDistribution a (n + 2) = empiricalDistribution a (n + 1) -
      ((n : ℝ) + 2)⁻¹ • (empiricalDistribution a (n + 1) - Pi.single (a (n + 1)) 1) := by
  ext i
  simp only [empiricalDistribution, averageDistribution, Pi.sub_apply, Pi.smul_apply,
    Nat.cast_add, Nat.cast_one, Nat.cast_ofNat, sum_range_succ, smul_eq_mul]
  have h₁ : (n : ℝ) + 1 ≠ 0 := by positivity
  have h₂ : (n : ℝ) + 2 ≠ 0 := by positivity
  field_simp [h₁, h₂]
  ring

/-- The empirical-marginal recursion is the selected drift recursion with
harmonic time increments and zero additive noise. -/
theorem IsMatrixFictitiousPlay.exists_interpolation {a : ℕ → I} {b : ℕ → J}
    (h : IsMatrixFictitiousPlay M a b) :
    ∃ (x : ℝ → (I → ℝ) × (J → ℝ)),
      (∀ t ≥ 0, x t ∈ simplex I ×ˢ simplex J) ∧
      IsDifferentialInclusionPerturbedSolution (matrixBestResponseDrift M) x (fun _ ↦ 0) ∧
      ∃ (η : ℕ → ℝ), Tendsto (stochasticApproximationTime η) atTop atTop ∧
        ∀ n, x (stochasticApproximationTime η n) = matrixFictitiousBeliefs a b (n + 1) := by
  let η (n : ℕ) := ((n : ℝ) + 2)⁻¹
  let u (n : ℕ) := matrixFictitiousBeliefs a b (n + 1)
  let v (n : ℕ) := u n - (Pi.single (a (n + 1)) 1, Pi.single (b (n + 1)) 1)
  have hη (n : ℕ) : 0 < η n := by dsimp [η]; positivity
  have hinf : Tendsto (stochasticApproximationTime η) atTop atTop := by
    change Tendsto (fun n ↦ ∑ i ∈ range n, η i) atTop atTop
    rw [← not_summable_iff_tendsto_nat_atTop_of_nonneg]
    · have hh := mt (summable_nat_add_iff 2).mp Real.not_summable_natCast_inv
      simpa only [η, Nat.cast_add, Nat.cast_ofNat] using hh
    · exact fun i ↦ (hη i).le
  have hu (n : ℕ) : u n ∈ simplex I ×ˢ simplex J := matrixFictitiousBeliefs_mem a b (by omega)
  have hv (n : ℕ) : v n ∈ matrixBestResponseDrift M (u n) := by
    change (u n).1 - ((u n).1 - Pi.single (a (n + 1)) 1) ∈ _ ∧
      (u n).2 - ((u n).2 - Pi.single (b (n + 1)) 1) ∈ _
    rw [sub_sub_cancel, sub_sub_cancel]
    exact ⟨single_mem_optimalMixtures (h n).1, single_mem_optimalMixtures (h n).2⟩
  have hrec (n : ℕ) : u (n + 1) = u n - η n • (v n + 0) := by
    rw [add_zero]
    apply Prod.ext
    · exact empiricalDistribution_succ_update a n
    · exact empiricalDistribution_succ_update b n
  obtain ⟨x, w, hxw⟩ := exists_isSelectedDriftInterpolation hη hinf hrec
  have hx := hxw.mapsTo_Ici hη hinf (convex_simplex.prod convex_simplex) hu
  have hvanish : Tendsto (fun n ↦ η n • v n) atTop (𝓝 0) := by
    have hη₀ : Tendsto η atTop (𝓝 0) := by
      have hh := Filter.tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
      exact hh.inv_tendsto_atTop
    have hbound (n : ℕ) : ‖η n • v n‖ ≤ η n * 2 := by
      have hbounded : ‖v n‖ ≤ 2 := by
        have hnorm : ‖u n‖ ≤ 1 := (max_le_iff).mpr
          ⟨norm_le_one_of_mem_simplex (hu n).1, norm_le_one_of_mem_simplex (hu n).2⟩
        have hpure : ‖((Pi.single (a (n + 1)) 1, Pi.single (b (n + 1)) 1) :
            (I → ℝ) × (J → ℝ))‖ ≤ 1 := max_le_iff.mpr
          ⟨norm_le_one_of_mem_simplex (single_mem_simplex _),
            norm_le_one_of_mem_simplex (single_mem_simplex _)⟩
        exact (norm_sub_le _ _).trans (by linarith only [hnorm, hpure])
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη n).le]
      exact mul_le_mul_of_nonneg_left hbounded (hη n).le
    exact squeeze_zero_norm hbound (by simpa only [zero_mul] using hη₀.mul_const 2)
  refine ⟨x, hx, ?_, η, hinf, fun n ↦ hxw.position_at_node (fun n ↦ (hη n).le) n⟩
  -- With zero oracle noise, use the constant primitive directly.
  have hx0 : IsSelectedDriftInterpolation η v (fun _ ↦ 0) u x (fun _ ↦ 0) :=
    ⟨hxw.position, fun n t ht ↦ by simp⟩
  apply hx0.isDifferentialInclusionPerturbedSolution (fun n ↦ (hη n).le) hinf hv hvanish
    (W := 0)
  simpa only [smul_zero, sum_const_zero] using tendsto_const_nhds

end OptimizationDynamics.Game
