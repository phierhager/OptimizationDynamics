/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.PushSumExtensions
import OptimizationDynamics.Convergence.Distributed.GossipExtensions
import OptimizationDynamics.Convergence.Distributed.ExactDiffusionExtensions
import Mathlib.Analysis.PSeries

/-!
# Verification tests for Section 21 checked theorems (`21.05`, `21.06`, `21.11`)

Concrete 2-agent `K_2` instantiations for `PushSumExtensions`, `GossipExtensions`, and
`ExactDiffusionExtensions`, plus `#print axioms` on all 6 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.DistributedChecked2

open OptimizationDynamics OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed Matrix MeasureTheory Filter
open scoped InnerProductSpace BigOperators

noncomputable section

private def W : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 4; 1 / 4, 3 / 4]

private lemma W_gap : HasSpectralMixingGap W (1 / 2) := by
  refine ⟨?_, ?_, by norm_num, by norm_num, fun y hy ↦ ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [W]
  · ext i; fin_cases i <;> simp [W, Matrix.mulVec, dotProduct] <;> norm_num
  · have hy1 : y 1 = -y 0 := by
      have hsum : y 0 + y 1 = 0 := by simpa [Fin.sum_univ_two] using hy
      linarith
    simp only [W, Fin.sum_univ_two, Matrix.mulVec, dotProduct, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, hy1]
    ring_nf; linarith

private def center (i : Fin 2) : ℝ := if i = 0 then 1 else -1

private def fQuad (i : Fin 2) (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - center i) ^ 2

private def FQuad (i : Fin 2) (x : ℝ) : ℝ := x - center i

private lemma fQuad_strongConvex (i : Fin 2) : StrongConvexOn Set.univ 1 (fQuad i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (1 / 2 : ℝ) * (a * x + b * y - center i) ^ 2 =
        a * ((1 / 2 : ℝ) * (x - center i) ^ 2) + b * ((1 / 2 : ℝ) * (y - center i) ^ 2) -
          (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    rw [hb_eq]; ring
  simp only [fQuad, smul_eq_mul, Real.norm_eq_abs, sq_abs]; linarith

private lemma fQuad_convex (i : Fin 2) : ConvexOn ℝ Set.univ (fQuad i) :=
  (fQuad_strongConvex i).convexOn (fun _ ↦ by positivity)

private lemma fQuad_hasFDeriv (i : Fin 2) (x : ℝ) :
    HasFDerivAt (fQuad i) (innerSL ℝ (FQuad i x)) x := by
  have h1 : HasDerivAt (fQuad i) (FQuad i x) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ t - center i) 1 x := (hasDerivAt_id x).sub_const (center i)
    have hp : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - center i) ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℕ) * (x - center i) ^ (2 - 1) * 1)) x :=
      (hs.pow 2).const_mul (1 / 2 : ℝ)
    exact hp.congr_deriv (by simp [FQuad])
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext; simp

private lemma FQuad_lipschitz (i : Fin 2) : LipschitzWith 1 (FQuad i) := by
  intro x y; simp [FQuad, edist_dist, dist_eq_norm]

private lemma FQuad_avg_zero : FAvg FQuad (0 : ℝ) = 0 := by
  simp [FAvg, avgVec, FQuad, center, Fin.sum_univ_two]

/-! ### 1. Push-Sum Convex Ergodic & Diminishing Convergence (`21.05`) -/

private def APush : ℕ → Matrix (Fin 2) (Fin 2) ℝ :=
  fun _ ↦ !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

private def AdjPush : ℕ → Fin 2 → Fin 2 → Prop := fun _ _ _ ↦ True

private lemma APush_col (t : ℕ) : IsColumnStochastic (APush t) := by
  refine ⟨fun i j ↦ ?_, fun j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [APush]
  · fin_cases j <;> simp [APush, Fin.sum_univ_two] <;> norm_num

private lemma AdjPush_conn : IsJointlyStronglyConnected 1 AdjPush :=
  ⟨by decide, fun s i j ↦
    Relation.ReflTransGen.single ⟨s, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self s⟩, trivial⟩⟩

private lemma APush_edges : HasUniformPositiveEdges APush AdjPush (1 / 2) := by
  refine ⟨by norm_num, fun t i j ↦ ?_, fun t i ↦ ?_, fun t j i _ ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [APush]
  · fin_cases i <;> simp [APush]
  · fin_cases i <;> fin_cases j <;> simp [APush]

private def fAbs (i : Fin 2) (x : ℝ) : ℝ := |x - center i|

private lemma fAbs_convex (i : Fin 2) : ConvexOn ℝ Set.univ (fAbs i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  dsimp only [fAbs, smul_eq_mul]
  have h1 : a * x + b * y - center i = a * (x - center i) + b * (y - center i) := by
    have : (a + b) * center i = center i := by rw [hab, one_mul]
    linarith
  rw [h1]
  calc |a * (x - center i) + b * (y - center i)|
      ≤ |a * (x - center i)| + |b * (y - center i)| := abs_add_le _ _
    _ = a * |x - center i| + b * |y - center i| := by
        rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private lemma fAbs_lip (i : Fin 2) (u v : ℝ) : fAbs i u - fAbs i v ≤ 1 * ‖u - v‖ := by
  simp only [fAbs, one_mul, Real.norm_eq_abs]
  have h := abs_sub_abs_le_abs_sub (u - center i) (v - center i)
  rwa [show (u - center i) - (v - center i) = u - v by ring] at h

private lemma fAbs_avg_min (u : ℝ) : fAvg fAbs (0 : ℝ) ≤ fAvg fAbs u := by
  simp only [fAvg, fAbs, center, Fin.sum_univ_two, Fintype.card_fin]
  norm_num
  have h : (2 : ℝ) = |(u - 1) - (u + 1)| := by
    rw [show (u - 1) - (u + 1) = -2 by ring]; norm_num
  have htri : |(u - 1) - (u + 1)| ≤ |u - 1| + |u + 1| := abs_sub _ _
  linarith

private def αPush (t : ℕ) : ℝ := 1 / ((t : ℝ) + 1)

private def subgAbs (i : Fin 2) (z : ℝ) : ℝ := if center i ≤ z then 1 else -1

private def xPush : ℕ → Fin 2 → ℝ :=
  Nat.rec (fun _ ↦ 0) fun t prev i ↦
    (∑ j : Fin 2, APush t i j • prev j) -
      αPush t • subgAbs i ((pushSumY APush t i)⁻¹ • prev i)

private def gPush (t : ℕ) (i : Fin 2) : ℝ :=
  subgAbs i ((pushSumY APush t i)⁻¹ • xPush t i)

private lemma subgAbs_bound (i : Fin 2) (z : ℝ) : ‖subgAbs i z‖ ≤ 1 := by
  dsimp only [subgAbs]; split_ifs <;> norm_num

private lemma subgAbs_mem (i : Fin 2) (z u : ℝ) :
    fAbs i z + ⟪subgAbs i z, u - z⟫_ℝ ≤ fAbs i u := by
  dsimp only [fAbs, subgAbs]
  simp only [RCLike.inner_apply, conj_trivial]
  split_ifs with h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    linarith [le_abs_self (u - center i)]
  · push Not at h
    rw [abs_of_neg (sub_neg.mpr h)]
    linarith [neg_le_abs (u - center i)]

example (T : ℕ) (hT : 0 < T) :
    let M := (Fintype.card (Fin 2) - 1) * 1
    let q := 1 - (1 / 2 : ℝ) ^ (2 * M)
    let C₀ := (M : ℝ) * 0 / (1 - q)
    let C₁ := (1 : ℝ) ^ 2 / 2 + 2 * 1 * (0 / 2 + (2 * (Fintype.card (Fin 2) : ℝ) * 1 /
      (1 / 2 : ℝ) ^ M) * ((M : ℝ) / (1 - q) + (M : ℝ)))
    let S := ∑ t ∈ Finset.range T, αPush t
    let xBar (t : ℕ) : ℝ := (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, xPush t j
    fAvg fAbs (S⁻¹ • ∑ t ∈ Finset.range T, αPush t • xBar t) - fAvg fAbs 0 ≤
      (‖xBar 0 - 0‖ ^ 2 / 2 + 2 * 1 * C₀ + C₁ * ∑ t ∈ Finset.range T, αPush t ^ 2) / S :=
  subgradientPush_ergodic_objective_bound APush_col AdjPush_conn APush_edges fAbs_convex
    (fun t ↦ by dsimp [αPush]; positivity) zero_le_one le_rfl
    (fun t i u ↦ subgAbs_mem i _ u) fAbs_lip (fun t i ↦ subgAbs_bound i _)
    (fun i j ↦ by simp [xPush]) (fun _ _ ↦ rfl) (by decide) 0 T
    (Finset.sum_pos (fun t _ ↦ by dsimp [αPush]; positivity) ⟨0, Finset.mem_range.mpr hT⟩)

example :
    let xBar (t : ℕ) : ℝ := (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, xPush t j
    Tendsto (fun T ↦ fAvg fAbs ((∑ t ∈ Finset.range T, αPush t)⁻¹ •
      ∑ t ∈ Finset.range T, αPush t • xBar t)) atTop (nhds (fAvg fAbs 0)) := by
  have hdiv : Tendsto (fun T ↦ ∑ t ∈ Finset.range T, αPush t) atTop atTop := by
    have hns : ¬ Summable αPush := by
      intro hs
      have h : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := by
        have h0 : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) :=
          hs.congr fun t ↦ by dsimp only [αPush]; push_cast; rw [one_div]
        exact (summable_nat_add_iff 1).mp h0
      exact Real.not_summable_natCast_inv h
    exact (not_summable_iff_tendsto_nat_atTop_of_nonneg
      (fun t ↦ by dsimp [αPush]; positivity)).mp hns
  have hsq : Summable (fun t ↦ αPush t ^ 2) := by
    have h : Summable (fun n : ℕ ↦ ((n : ℝ) ^ 2)⁻¹) :=
      Real.summable_nat_pow_inv.mpr (by norm_num)
    have h' := (summable_nat_add_iff 1).mpr h
    refine h'.congr fun t ↦ ?_
    dsimp only [αPush]; push_cast; rw [one_div, inv_pow]
  exact subgradientPush_diminishing_convergence APush_col AdjPush_conn APush_edges fAbs_convex
    (fun t ↦ by dsimp [αPush]; positivity) zero_le_one le_rfl
    (fun t i u ↦ subgAbs_mem i _ u) fAbs_lip (fun t i ↦ subgAbs_bound i _)
    (fun i j ↦ by simp [xPush]) (fun _ _ ↦ rfl) (by decide) hdiv hsq fAbs_avg_min

/-! ### 2. Almost-Sure & Asynchronous Clock Gossip (`21.06`) -/

private def pNode2 : PMF (Fin 2) :=
  PMF.ofFintype (fun _ : Fin 2 ↦ (2⁻¹ : ENNReal)) (by
    rw [Fin.sum_univ_two]; exact ENNReal.inv_two_add_inv_two)

private lemma pNode2_toReal (i : Fin 2) : (pNode2 i).toReal = 1 / 2 := by
  simp [pNode2, ENNReal.toReal_inv]

private def P2 : Matrix (Fin 2) (Fin 2) ℝ := !![(1 / 2 : ℝ), 1 / 2; 1 / 2, 1 / 2]

private lemma P2_row : IsRowStochastic P2 := by
  refine ⟨fun i j ↦ ?_, fun i ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [P2]
  · fin_cases i <;> simp [P2, Fin.sum_univ_two] <;> norm_num

private lemma K2_conn : (⊤ : SimpleGraph (Fin 2)).Connected :=
  SimpleGraph.connected_top

private lemma clock_expected_eq :
    expectedGossipMatrix (clockEdgePMF pNode2 P2_row) id = W := by
  ext i j
  have hp : ∀ a : Fin 2 × Fin 2, (clockEdgePMF pNode2 P2_row a).toReal = 1 / 4 := by
    intro ⟨a1, a2⟩; fin_cases a1 <;> fin_cases a2 <;>
      simp [clockEdgePMF, pNode2_toReal, P2, ENNReal.toReal_mul] <;>
      norm_num
  simp only [expectedGossipMatrix, Fintype.sum_prod_type, Fin.sum_univ_two, id_eq, hp]
  fin_cases i <;> fin_cases j <;> simp [gossipMatrix, W] <;> norm_num

example (x₀ : Fin 2 → ℝ) :
    let p := clockEdgePMF pNode2 P2_row
    let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    (∀ r : ℝ, 1 / 2 < r → r < 1 →
      ∀ᵐ ω ∂μ, ∀ᶠ n in atTop, consensusEnergy (gossipTrajectory id x₀ ω n) ≤ r ^ n) ∧
    (∀ᵐ ω ∂μ, ∀ i : Fin 2,
      Tendsto (fun n ↦ gossipTrajectory id x₀ ω n i) atTop (nhds (avgVec x₀))) :=
  randomized_gossip_almost_sure_convergence (clockEdgePMF pNode2 P2_row) id
    (clock_expected_eq.symm ▸ W_gap) x₀

example (x₀ : Fin 2 → ℝ) (n : ℕ) :
    let p := clockEdgePMF pNode2 P2_row
    let μ := Measure.infinitePi (fun _ : ℕ ↦ p.toMeasure)
    ∫ ω, consensusEnergy (gossipTrajectory id x₀ ω n) ∂μ ≤
      (1 - (1 / 4 : ℝ) * algebraicConnectivity (⊤ : SimpleGraph (Fin 2))) ^ n *
        consensusEnergy x₀ :=
  async_clock_gossip_expected_contraction (⊤ : SimpleGraph (Fin 2)) (by decide) K2_conn
    pNode2 P2_row (by norm_num)
    (fun i j _ ↦ by
      fin_cases i <;> fin_cases j <;> simp [pNode2_toReal, P2] <;> norm_num)
    x₀ n

/-! ### 3. Exact Diffusion Ergodic & Stochastic Convergence (`21.11`) -/

example (x₀ : Fin 2 → ℝ) :
    let sMin := (1 - (1 / 2 : ℝ)) / (1 + 1 / 2)
    let x := exactDiffusionTrajectory W FQuad (1 / 2) x₀
    ∃ qStar : Fin 2 → ℝ,
      (∑ i : Fin 2, qStar i = 0) ∧
      ∀ K : ℕ, 0 < K →
        let xBar : Fin 2 → ℝ := fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, x (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 2, ‖x₀ i - 0‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin 2, ‖qStar i‖ ^ 2
        consensusEnergy xBar ≤ 8 * V₀ / (sMin * (K : ℝ) ^ 2) ∧
        fAvg fQuad (avgVec xBar) - fAvg fQuad 0 ≤
          (Fintype.card (Fin 2) : ℝ)⁻¹ *
            (2 * V₀ / ((1 / 2 : ℝ) * (K : ℝ)) +
              4 * Real.sqrt (8 * V₀ / sMin * ∑ i : Fin 2, ‖FQuad i 0‖ ^ 2) / (K : ℝ) +
              8 * (1 : ℝ) * V₀ / (sMin * (K : ℝ) ^ 2)) :=
  exact_diffusion_ergodic_convex_convergence W_gap fQuad_convex fQuad_hasFDeriv FQuad_lipschitz
    zero_lt_one FQuad_avg_zero (by norm_num) (by norm_num) x₀

example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let ℙ : Measure Unit := Measure.dirac ()
    let x : ℕ → Unit → Fin 2 → ℝ := fun m _ ↦ exactDiffusionTrajectory W FQuad (1 / 4) x₀ m
    let sMin := (1 - (1 / 2 : ℝ)) / (1 + 1 / 2)
    let cX := 2 * (1 / 4 : ℝ) * 1 * (1 : ℝ) / ((1 : ℝ) + 1)
    let cQ := sMin / 4
    let r := min cX (cQ / (1 + cQ))
    let S := spectralMatrix W W_gap.1 (edPhiS (1 / 2))
    let q (m : ℕ) (ω : Unit) : Fin 2 → ℝ :=
      Nat.rec 0 (fun j prev ↦ prev + mixVec S (x (j + 1) ω)) m
    ∃ qStar : Fin 2 → ℝ, (∑ i : Fin 2, qStar i = 0) ∧
      (∫ ω, (∑ i : Fin 2, ‖x k ω i - 0‖ ^ 2) +
          (1 + cQ) * (∑ i : Fin 2, ‖q k ω i - qStar i‖ ^ 2) ∂ℙ) ≤
        (1 - r) ^ k *
          (∫ ω, (∑ i : Fin 2, ‖x 0 ω i - 0‖ ^ 2) + (1 + cQ) * (∑ i : Fin 2, ‖qStar i‖ ^ 2) ∂ℙ) +
          (1 + cQ) * (1 / 4 : ℝ) ^ 2 * (Fintype.card (Fin 2) : ℝ) * (0 : ℝ) ^ 2 / r := by
  let ℙ : Measure Unit := Measure.dirac ()
  let ℱ : Filtration ℕ (⊤ : MeasurableSpace Unit) := ⊥
  let x : ℕ → Unit → Fin 2 → ℝ := fun m _ ↦ exactDiffusionTrajectory W FQuad (1 / 4) x₀ m
  let ξ : ℕ → Fin 2 → Unit → ℝ := fun _ _ _ ↦ 0
  have hnoise : ∀ i : Fin 2, IsCenteredOracleNoise ℙ ℱ (fun m ω ↦ x m ω i)
      (fun m ω ↦ innerSL ℝ (ξ m i ω)) := fun _ ↦
    ⟨fun _ ↦ stronglyMeasurable_const,
      fun _ ↦ by simp [ξ],
      fun _ ↦ by simp [ξ],
      fun _ ↦ by
        simp only [ξ, map_zero]
        change ℙ[(0 : Unit → ℝ →L[ℝ] ℝ) | ℱ _] =ᵐ[ℙ] 0
        rw [condExp_zero]⟩
  exact stochastic_exact_diffusion_expected_convergence (ℙ := ℙ) (ℱ := ℱ)
    W_gap fQuad_strongConvex fQuad_hasFDeriv FQuad_lipschitz zero_lt_one le_rfl FQuad_avg_zero
    hnoise (fun _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ memLp_const _)
    (fun _ _ ↦ memLp_const 0) (fun _ _ ↦ by simp [ξ])
    (by norm_num) (by norm_num)
    ⟨fun _ _ ↦ by simp [x, ξ, exactDiffusionTrajectory],
     fun _ _ _ ↦ by simp [x, ξ, exactDiffusionTrajectory]⟩ k

end

#print axioms OptimizationDynamics.Convergence.Distributed.subgradientPush_ergodic_objective_bound
#print axioms OptimizationDynamics.Convergence.Distributed.subgradientPush_diminishing_convergence
#print axioms OptimizationDynamics.Convergence.Distributed.randomized_gossip_almost_sure_convergence
#print axioms OptimizationDynamics.Convergence.Distributed.async_clock_gossip_expected_contraction
#print axioms
  OptimizationDynamics.Convergence.Distributed.exact_diffusion_ergodic_convex_convergence
#print axioms
  OptimizationDynamics.Convergence.Distributed.stochastic_exact_diffusion_expected_convergence

end OptimizationDynamicsTest.DistributedChecked2
