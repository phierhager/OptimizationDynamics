/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Distributed.Quantization
import OptimizationDynamics.Convergence.Distributed.Compression
import OptimizationDynamics.Convergence.Distributed.ByzantineRobust
import OptimizationDynamics.Convergence.Distributed.NetworkGames
import OptimizationDynamics.Convergence.Distributed.ConsensusControl
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Tests for Compression, Byzantine GD, Network Games, and Consensus Control (`21.17`–`21.22`)

Concrete instantiations verifying `ef21_linear_convergence`,
`stochasticQuantize_isUnbiasedCompressor`, `qsgd_quantized_convergence`,
`trimmedMean_byzantine_deviation_le`, `byzantine_robust_aggregator_gd_convergence`,
`byzantine_robust_gd_convergence`, `networkGame_nash_unique`,
`distributed_nash_seeking_linear_convergence`, `continuous_consensus_exponential_convergence`, and
`leader_follower_pinning_exponential_convergence`.
-/

namespace OptimizationDynamicsTest.DistributedCompressedRobustGames

open OptimizationDynamics OptimizationDynamics.Distributed OptimizationDynamics.Game
open OptimizationDynamics.Convergence.Distributed Matrix MeasureTheory ProbabilityTheory
open scoped InnerProductSpace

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

private def f (i : Fin 2) (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - center i) ^ 2

private def F (i : Fin 2) (x : ℝ) : ℝ := x - center i

private lemma f_strongConvex (i : Fin 2) : StrongConvexOn Set.univ 1 (f i) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  have hb_eq : b = 1 - a := by linarith
  have hident :
      (1 / 2 : ℝ) * (a * x + b * y - center i) ^ 2 =
        a * ((1 / 2 : ℝ) * (x - center i) ^ 2) + b * ((1 / 2 : ℝ) * (y - center i) ^ 2) -
          (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
    rw [hb_eq]; ring
  simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]
  linarith

private lemma f_hasFDeriv (i : Fin 2) (x : ℝ) : HasFDerivAt (f i) (innerSL ℝ (F i x)) x := by
  have h1 : HasDerivAt (f i) (F i x) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ t - center i) 1 x :=
      (hasDerivAt_id x).sub_const (center i)
    have h2 : HasDerivAt (f i) ((1 / 2 : ℝ) * ((2 : ℕ) * (x - center i) ^ (2 - 1) * 1)) x :=
      (hs.pow 2).const_mul (1 / 2 : ℝ)
    refine h2.congr_deriv ?_
    simp [F]
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext; simp

private lemma F_lipschitz (i : Fin 2) : LipschitzWith 1 (F i) := fun x y ↦ by
  simp [F, edist_dist, dist_eq_norm]

private lemma FAvg_zero : FAvg F (0 : ℝ) = 0 := by
  simp [FAvg, avgVec, F, center, Fin.sum_univ_two]

private lemma F_het_le :
    (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖F i 0‖ ^ 2 ≤ (1 : ℝ) := by
  simp [F, center]

private def efComp (_i : Fin 2) (v : ℝ) : ℝ := (1 / 2 : ℝ) • v

private lemma efComp_contr : ∀ i : Fin 2, IsContractiveCompressor (efComp i) (3 / 4) := fun _ ↦
  ⟨by norm_num, by norm_num, fun v ↦ by
    simp only [efComp, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg v]⟩

private def efPair (x0 : ℝ) : ℕ → ℝ × (Fin 2 → ℝ)
  | 0 => (x0, fun _ ↦ 0)
  | k + 1 =>
    let prev := efPair x0 k
    let xNext := prev.1 - (3 / 16 : ℝ) • avgVec prev.2
    let gNext := fun i ↦ prev.2 i + efComp i (F i xNext - prev.2 i)
    (xNext, gNext)

/-- Linear convergence of `EF21` on the 2-agent `K_2` heterogeneous quadratic benchmark. -/
example (x0 : ℝ) (K : ℕ) :
    let x : ℕ → ℝ := fun k ↦ (efPair x0 k).1
    let g : ℕ → Fin 2 → ℝ := fun k ↦ (efPair x0 k).2
    let n : ℝ := Fintype.card (Fin 2)
    let G (k : ℕ) : ℝ := n⁻¹ * ∑ i : Fin 2, ‖g k i - F i (x k)‖ ^ 2
    let Φ (k : ℕ) : ℝ :=
      (fAvg f (x k) - fAvg f 0) + (2 * (3 / 16 : ℝ) / (3 / 4 : ℝ)) * G k
    Φ K ≤ (1 - (3 / 16 : ℝ) * 1) ^ K * Φ 0 := by
  let x : ℕ → ℝ := fun k ↦ (efPair x0 k).1
  let g : ℕ → Fin 2 → ℝ := fun k ↦ (efPair x0 k).2
  have hef : IsEF21 (3 / 16) efComp F x g := ⟨fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact ef21_linear_convergence f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one (le_refl 1)
    FAvg_zero (δ := 3 / 4) efComp_contr (γ := 3 / 16) (by norm_num) (by norm_num) hef K

/-- Unbiased stochastic coordinate quantization (`QSGD`) variance parameter on `ℝ²`. -/
example :
    let μ₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
    let ℙ : Measure (Fin 2 → ℝ) := Measure.pi (fun _ ↦ μ₀)
    IsUnbiasedCompressor ℙ (stochasticQuantize 2)
      ((↑(2 : ℕ) : ℝ) / (4 * (↑(2 : ℕ) : ℝ) ^ 2)) :=
  stochasticQuantize_isUnbiasedCompressor (by norm_num)

private def unitMeas : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure unitMeas := by
  unfold unitMeas; infer_instance

private def unitFilt : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_top

private lemma unit_condExp_zero (m : MeasurableSpace Unit) :
    unitMeas[fun _ : Unit ↦ (0 : StrongDual ℝ ℝ) | m] =ᵐ[unitMeas] 0 := by
  have h0 : (fun _ : Unit ↦ (0 : StrongDual ℝ ℝ)) = 0 := rfl
  rw [h0, condExp_zero]

private def qsgdX (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => qsgdX x0 k - (1 / 2 : ℝ) • avgVec (fun i ↦ F i (qsgdX x0 k))

private def qsgdX' (x0 : ℝ) (k : ℕ) (_ : Unit) : ℝ := qsgdX x0 k
private def qsgdQ (_ : Unit) (v : ℝ) : ℝ := v
private def qsgdXi (_ : ℕ) (_ : Fin 2) (_ : Unit) : Unit := ()

/-- Expected convergence of `QSGD` on the 2-agent `K_2` quadratic benchmark. -/
example (x0 : ℝ) (K : ℕ) :
    let n : ℝ := Fintype.card (Fin 2)
    let q : ℝ := 1 - (1 / 2 : ℝ) * 1 / 2
    (∫ ω, ‖qsgdX' x0 K ω - 0‖ ^ 2 ∂unitMeas) ≤
      q ^ K * (∫ ω, ‖qsgdX' x0 0 ω - 0‖ ^ 2 ∂unitMeas) +
        8 * (1 / 2 : ℝ) * (0 : ℝ) * (1 : ℝ) / (1 * n) := by
  exact qsgd_quantized_convergence (ℙ := unitMeas) (ℱ := unitFilt) (ω_q := 0) (η := 1 / 2)
    f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one (le_refl 1) FAvg_zero (le_refl 0) F_het_le
    (Q := qsgdQ) (x := qsgdX' x0) (ξ := qsgdXi)
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _)
    (fun _ _ ↦ by simp only [qsgdQ, sub_self]; exact MemLp.zero)
    (fun k _ ↦ by simpa [qsgdQ] using unit_condExp_zero (unitFilt k))
    (fun _ _ ↦ by simp [qsgdQ])
    (fun _ _ _ _ ↦ by simp [qsgdQ])
    (by norm_num) (by norm_num) (by norm_num) (fun _ _ ↦ rfl) K

/-- Coordinate-wise trimmed mean deviation bound (`4` workers, `1` Byzantine) in `ℝ²`. -/
example (g : Fin 4 → EuclideanSpace ℝ (Fin 2))
    (hg_bd : ∀ i ∈ ({0, 1, 2} : Finset (Fin 4)),
      ‖g i - (({0, 1, 2} : Finset (Fin 4)).card : ℝ)⁻¹ •
        ∑ j ∈ ({0, 1, 2} : Finset (Fin 4)), g j‖ ≤ 1) :
    let H_set : Finset (Fin 4) := {0, 1, 2}
    let honestAvg := (H_set.card : ℝ)⁻¹ • ∑ j ∈ H_set, g j
    ‖trimmedMean 1 g - honestAvg‖ ≤
      Real.sqrt (2 : ℕ) *
        (3 * (↑(1 : ℕ) : ℝ) / ((Fintype.card (Fin 4) - 2 * 1 : ℕ) : ℝ)) * 1 :=
  trimmedMean_byzantine_deviation_le (by norm_num) {0, 1, 2} (by decide) g zero_le_one hg_bd

private def byzCenter3 (i : Fin 4) : ℝ :=
  if i = 0 then 1 else if i = 1 then -1 else 0

private def byzObj3 (i : Fin 4) (x : ℝ) : ℝ := (1 / 2 : ℝ) * (x - byzCenter3 i) ^ 2

private def byzGrad3 (i : Fin 4) (x : ℝ) : ℝ := x - byzCenter3 i

private def byzAgg3 (v : Fin 4 → ℝ) : ℝ :=
  (({0, 1, 2} : Finset (Fin 4)).card : ℝ)⁻¹ •
    ∑ i ∈ ({0, 1, 2} : Finset (Fin 4)), v i

private def byzX3 (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | k + 1 => byzX3 x0 k - (1 / 2 : ℝ) • byzAgg3 (fun i ↦
      if i ∈ ({0, 1, 2} : Finset (Fin 4)) then byzGrad3 i (byzX3 x0 k) else 1000)

/-- General Byzantine-robust aggregator GD convergence on an arbitrary Hilbert space (`ℝ`). -/
example (x0 : ℝ) (K : ℕ) :
    ‖byzX3 x0 K - 0‖ ≤
      (1 - (1 / 2 : ℝ) * 1 / 4) ^ K * ‖byzX3 x0 0 - 0‖ + 4 * 0 * 1 / 1 := by
  let H_set : Finset (Fin 4) := {0, 1, 2}
  have hobj : ∀ i ∈ H_set, StrongConvexOn Set.univ 1 (byzObj3 i) := fun i _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hident :
        (1 / 2 : ℝ) * (a * x + b * y - byzCenter3 i) ^ 2 =
          a * ((1 / 2 : ℝ) * (x - byzCenter3 i) ^ 2) +
            b * ((1 / 2 : ℝ) * (y - byzCenter3 i) ^ 2) -
            (1 / 2 : ℝ) * a * b * (x - y) ^ 2 := by
      rw [hb_eq]; ring
    simp only [byzObj3, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    linarith
  have hF : ∀ i ∈ H_set, ∀ y, HasFDerivAt (byzObj3 i) (innerSL ℝ (byzGrad3 i y)) y :=
    fun i _ y ↦ by
      have h1 : HasDerivAt (byzObj3 i) (byzGrad3 i y) y := by
        have hs : HasDerivAt (fun t : ℝ ↦ t - byzCenter3 i) 1 y :=
          (hasDerivAt_id y).sub_const (byzCenter3 i)
        refine ((hs.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv ?_
        simp [byzGrad3]
      refine h1.hasFDerivAt.congr_fderiv ?_
      ext; simp
  have hL : ∀ i ∈ H_set, LipschitzWith 1 (byzGrad3 i) := fun i _ x y ↦ by
    simp [byzGrad3, edist_dist, dist_eq_norm]
  exact byzantine_robust_aggregator_gd_convergence H_set ⟨0, by simp [H_set]⟩ hobj hF hL
    zero_lt_one (le_refl 1) (by simp [H_set, byzGrad3, byzCenter3]) zero_le_one
    (fun i _ ↦ by
      fin_cases i <;> simp [byzGrad3, byzCenter3])
    (le_refl 0) (by norm_num)
    (fun v R hR hv ↦ by simp [byzAgg3, H_set])
    (by norm_num) (by norm_num)
    ⟨fun k i hi ↦ by dsimp only [H_set] at hi; simp [hi], fun k ↦ rfl⟩ K

private def tmObj (_i : Fin 26) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * ‖x‖ ^ 2

private def tmGrad (_i : Fin 26) (x : EuclideanSpace ℝ (Fin 1)) :
    EuclideanSpace ℝ (Fin 1) := x

private def tmX (x0 : EuclideanSpace ℝ (Fin 1)) : ℕ → EuclideanSpace ℝ (Fin 1)
  | 0 => x0
  | k + 1 => tmX x0 k - (1 : ℝ) • trimmedMean 1
      (fun i ↦ if i ∈ Finset.univ.erase (0 : Fin 26) then tmGrad i (tmX x0 k) else 0)

/-- Trimmed-mean Byzantine GD convergence on 26 workers (`f = 1` Byzantine worker) in `ℝ¹`. -/
example (x0 : EuclideanSpace ℝ (Fin 1)) (K : ℕ) :
    let _H_set : Finset (Fin 26) := Finset.univ.erase 0
    let δ : ℝ :=
      Real.sqrt (1 : ℕ) *
        (3 * (↑(1 : ℕ) : ℝ) / ((Fintype.card (Fin 26) - 2 * 1 : ℕ) : ℝ))
    ‖tmX x0 K - 0‖ ≤ (1 - (1 : ℝ) * 1 / 4) ^ K * ‖tmX x0 0 - 0‖ + 4 * δ * 0 / 1 := by
  let H_set : Finset (Fin 26) := Finset.univ.erase 0
  have hobj : ∀ i ∈ H_set, StrongConvexOn Set.univ 1 (tmObj i) := fun _ _ ↦ by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hb_eq : b = 1 - a := by linarith
    have hnorm : ‖a • x + b • y‖ ^ 2 =
        a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - a * b * ‖x - y‖ ^ 2 := by
      have hsub : a • x + b • y = x + b • (y - x) := by rw [hb_eq]; module
      rw [hsub, norm_add_sq_real, norm_smul, Real.norm_of_nonneg hb, real_inner_smul_right,
        norm_sub_rev y x]
      have hxy : 2 * ⟪x, y - x⟫_ℝ = ‖y‖ ^ 2 - ‖x‖ ^ 2 - ‖x - y‖ ^ 2 := by
        rw [norm_sub_sq_real, inner_sub_right, real_inner_self_eq_norm_sq, real_inner_comm]
        ring
      rw [mul_pow,
        show 2 * (b * ⟪x, y - x⟫_ℝ) = b * (2 * ⟪x, y - x⟫_ℝ) from by ring, hxy, hb_eq]
      ring
    simp only [tmObj, smul_eq_mul]
    linarith
  have hF : ∀ i ∈ H_set, ∀ y, HasFDerivAt (tmObj i) (innerSL ℝ (tmGrad i y)) y :=
    fun i _ y ↦ by
      have hid : HasFDerivAt (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (ContinuousLinearMap.id ℝ _) y := hasFDerivAt_id y
      have hi := (hid.inner ℝ hid).const_mul (1 / 2 : ℝ)
      have hfn : (fun z : EuclideanSpace ℝ (Fin 1) ↦
          (1 / 2 : ℝ) * ⟪id z, id z⟫_ℝ) = tmObj i := by
        ext z; rw [tmObj]; dsimp only [id]; rw [real_inner_self_eq_norm_sq]
      rw [hfn] at hi
      refine hi.congr_fderiv ?_
      ext z; simp [tmGrad, innerSL_apply_apply, real_inner_comm]; ring
  have hL : ∀ i ∈ H_set, LipschitzWith 1 (tmGrad i) := fun _ _ x y ↦ by
    simp [tmGrad]
  have hByz : (H_setᶜ).card ≤ 1 := by simp [H_set]
  have hxStar : (H_set.card : ℝ)⁻¹ • ∑ i ∈ H_set, tmGrad i 0 = 0 := by
    simp [tmGrad]
  exact byzantine_robust_gd_convergence (by norm_num) H_set hByz hobj hF hL
    zero_lt_one (le_refl 1) hxStar (le_refl 0) (fun _ _ ↦ by simp [tmGrad])
    (by simp; norm_num) (by norm_num) (by norm_num)
    ⟨fun k i hi ↦ by dsimp only [H_set] at hi; simp [hi], fun k ↦ rfl⟩ K

private def gameLoss (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := (1 / 2 : ℝ) * (x i) ^ 2

private def simpleGame : Game (Fin 2) (fun _ ↦ ℝ) where
  strategies _ := Set.univ
  loss := gameLoss

private def gameOp (i : Fin 2) (x : Fin 2 → ℝ) : ℝ := x i

/-- Unique Nash equilibrium of the 2-player decoupled quadratic network game (`[pavel2020]`). -/
example {x₁ x₂ : Fin 2 → ℝ} (hx₁ : IsNashEquilibrium simpleGame x₁)
    (hx₂ : IsNashEquilibrium simpleGame x₂) : x₁ = x₂ := by
  have hfderiv : ∀ i : Fin 2, ∀ x : Fin 2 → ℝ,
      HasFDerivAt (fun v : ℝ ↦ simpleGame.loss i (Function.update x i v))
        (innerSL ℝ (gameOp i x)) (x i) := fun i x ↦ by
    have h1 : HasDerivAt (fun v : ℝ ↦ (1 / 2 : ℝ) * v ^ 2) (x i) (x i) := by
      have hs := (hasDerivAt_id (x i)).pow 2 |>.const_mul (1 / 2 : ℝ)
      refine hs.congr_deriv ?_
      dsimp only [id]; ring
    have hfn : (fun v : ℝ ↦ simpleGame.loss i (Function.update x i v)) =
        fun v ↦ (1 / 2 : ℝ) * v ^ 2 := by
      ext v; simp [simpleGame, gameLoss]
    rw [hfn]
    refine h1.hasFDerivAt.congr_fderiv ?_
    exact ContinuousLinearMap.ext fun z ↦ by simp [gameOp, innerSL_apply_apply]
  have hmono : IsStronglyMonotoneGameOp gameOp 1 := fun x y ↦ by
    simp only [gameOp, one_mul, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring)
  exact networkGame_nash_unique simpleGame gameOp zero_lt_one hmono (fun _ ↦ convex_univ)
    hfderiv hx₁ hx₂

private def nashY (y0 : Fin 2 → Fin 2 → ℝ) : ℕ → Fin 2 → Fin 2 → ℝ
  | 0 => y0
  | k + 1 => fun i j ↦
      (∑ l : Fin 2, W i l • nashY y0 k l j) -
        if i = j then (1 / 128 : ℝ) • gameOp i (nashY y0 k i) else 0

/-- Linear convergence of distributed Nash seeking on the 2-player `K_2` quadratic game. -/
example (y0 : Fin 2 → Fin 2 → ℝ) (K : ℕ) :
    let n : ℝ := Fintype.card (Fin 2)
    let zBar (k : ℕ) (j : Fin 2) : ℝ := avgVec (fun i ↦ nashY y0 k i j)
    let Φ (k : ℕ) : ℝ :=
      (∑ j : Fin 2, ‖zBar k j - 0‖ ^ 2) +
        ∑ i : Fin 2, ∑ j : Fin 2, ‖nashY y0 k i j - zBar k j‖ ^ 2
    Φ K ≤ (1 - (1 / 128 : ℝ) * 1 / (2 * n)) ^ K * Φ 0 ∧
      ∑ j : Fin 2, ‖nashY y0 K j j - 0‖ ^ 2 ≤
        2 * (1 - (1 / 128 : ℝ) * 1 / (2 * n)) ^ K * Φ 0 :=
  distributed_nash_seeking_linear_convergence W_gap (L := 1)
    (fun x y ↦ by
      simp only [gameOp, one_mul, Real.inner_apply, Real.norm_eq_abs, sq_abs]
      exact le_of_eq (Finset.sum_congr rfl fun i _ ↦ by ring))
    (fun i u v ↦ by
      simp only [gameOp, NNReal.coe_one, one_pow, one_mul]
      exact Finset.single_le_sum (fun l _ ↦ sq_nonneg ‖u l - v l‖) (Finset.mem_univ i))
    zero_lt_one (fun _ ↦ rfl) (by norm_num) (by norm_num) (by norm_num)
    (fun _ _ _ ↦ rfl) K

private def ccTraj (a : ℝ) (t : ℝ) (i : Fin 2) : ℝ :=
  if i = 0 then Real.exp (-2 * t) * a else -(Real.exp (-2 * t) * a)

/-- Exponential convergence of continuous consensus on `K_2` (`[olfatisaber2004]`). -/
example (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let G : SimpleGraph (Fin 2) := ⊤
    avgVec (ccTraj a t) = avgVec (ccTraj a 0) ∧
      consensusEnergy (ccTraj a t) ≤
        Real.exp (-2 * algebraicConnectivity G * t) * consensusEnergy (ccTraj a 0) := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hcc : IsContinuousConsensus G (ccTraj a) := fun s _ i ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-2 * r) * a)
        (-2 * (Real.exp (-2 * s) * a)) s := by
      have h1 := ((hasDerivAt_id s).const_mul (-2 : ℝ)).exp
      refine (h1.mul_const a).congr_deriv ?_
      dsimp only [id]; ring
    fin_cases i
    · dsimp only
      change HasDerivAt (fun r ↦ Real.exp (-2 * r) * a) _ s
      refine hexp.congr_deriv ?_
      simp [ccTraj, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Fin.sum_univ_two]
      ring
    · dsimp only
      change HasDerivAt (fun r ↦ -(Real.exp (-2 * r) * a)) _ s
      refine hexp.neg.congr_deriv ?_
      simp [ccTraj, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Fin.sum_univ_two]
      ring
  exact continuous_consensus_exponential_convergence G (by decide)
    SimpleGraph.connected_top hcc ht

private def pinTraj (a : ℝ) (t : ℝ) (_i : Fin 2) : ℝ := Real.exp (-t) * a

/-- Exponential leader-follower pinning consensus on `K_2` (`[olfatisaber2004]`). -/
example (a : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    let G : SimpleGraph (Fin 2) := ⊤
    let lam2 := algebraicConnectivity G
    let lamPin := ((1 : ℝ) * lam2) / ((Fintype.card (Fin 2) : ℝ) * (2 * (1 : ℝ) + lam2))
    ∑ i : Fin 2, ‖pinTraj a t i - 0‖ ^ 2 ≤
      Real.exp (-2 * lamPin * t) * ∑ i : Fin 2, ‖pinTraj a 0 i - 0‖ ^ 2 := by
  let G : SimpleGraph (Fin 2) := ⊤
  have hpin : IsPinningConsensus G (fun _ ↦ (1 : ℝ)) (0 : ℝ) (pinTraj a) := fun s _ i ↦ by
    have hexp : HasDerivAt (fun r : ℝ ↦ Real.exp (-r) * a) (-(Real.exp (-s) * a)) s := by
      have h1 := (hasDerivAt_id s).neg.exp
      refine (h1.mul_const a).congr_deriv ?_
      simp
    change HasDerivAt (fun r ↦ Real.exp (-r) * a) _ s
    refine hexp.congr_deriv ?_
    fin_cases i <;>
      simp [pinTraj, G, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, Fin.sum_univ_two]
  exact leader_follower_pinning_exponential_convergence G (by decide)
    SimpleGraph.connected_top (fun _ ↦ by norm_num) 0 (by norm_num) (0 : ℝ) hpin ht

end

end OptimizationDynamicsTest.DistributedCompressedRobustGames
