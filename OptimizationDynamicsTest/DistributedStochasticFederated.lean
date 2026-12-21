/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.StochasticGD
import OptimizationDynamics.Convergence.Distributed.Federated

/-!
# Tests for Decentralized Stochastic GD, FedAvg, and SCAFFOLD (`21.14`–`21.16`)

Concrete 2-agent `K_2` heterogeneous quadratic instantiations (`center 0 = 1`, `center 1 = -1`,
`xStar = 0`, heterogeneity `ζ_*² = 1`) on `Unit` with `Measure.dirac ()`, verifying
`dsgd_expected_convergence`, `fedavg_expected_convergence`, and `scaffold_expected_convergence`.
-/

namespace OptimizationDynamicsTest.DistributedStochasticFederated

open OptimizationDynamics OptimizationDynamics.Distributed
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

private def unitMeas : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure unitMeas := by
  unfold unitMeas; infer_instance

private def trivFilt : Filtration ℕ (inferInstance : MeasurableSpace Unit) where
  seq _ := ⊤
  mono' _ _ _ := le_rfl
  le' _ := le_top

private lemma triv_condExp_zero (m : MeasurableSpace Unit) :
    unitMeas[fun _ : Unit ↦ (0 : StrongDual ℝ ℝ) | m] =ᵐ[unitMeas] 0 := by
  have h0 : (fun _ : Unit ↦ (0 : StrongDual ℝ ℝ)) = 0 := rfl
  rw [h0, condExp_zero]

private def dsgdDet (x0 : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => x0
  | k + 1 => fun i ↦ mixVec W (dsgdDet x0 k) i - (1 / 32 : ℝ) • F i (dsgdDet x0 k i)

private def dsgdX (x0 : Fin 2 → ℝ) (m : ℕ) (_ : Unit) : Fin 2 → ℝ := dsgdDet x0 m

private def dsgdXi (_ : ℕ) (_ : Fin 2) (_ : Unit) : ℝ := 0

/-- Expected convergence of `D-PSGD` on the 2-agent `K_2` heterogeneous quadratic benchmark. -/
example (x0 : Fin 2 → ℝ) (k : ℕ) :
    let n : ℝ := Fintype.card (Fin 2)
    let w : ℝ :=
      12 * (1 / 32 : ℝ) * ((1 : NNReal) : ℝ) ^ 2 / (1 * n * (1 - (1 / 2 : ℝ) ^ 2))
    let q : ℝ := 1 - (1 / 32 : ℝ) * 1 / 4
    let Φ (m : ℕ) : ℝ :=
      (∫ ω, ‖avgVec (dsgdX x0 m ω) - 0‖ ^ 2 ∂unitMeas) +
        w * (∫ ω, consensusEnergy (dsgdX x0 m ω) ∂unitMeas)
    Φ k ≤ q ^ k * Φ 0 +
      (4 * (1 / 32 : ℝ) * (0 : ℝ) ^ 2 / (1 * n) +
        48 * (1 / 32 : ℝ) ^ 2 * ((1 : NNReal) : ℝ) ^ 2 / (1 ^ 2 * (1 - (1 / 2 : ℝ) ^ 2)) *
          ((0 : ℝ) ^ 2 + 9 * (1 : ℝ) / (1 - (1 / 2 : ℝ) ^ 2))) := by
  have hnoise : ∀ i, IsCenteredOracleNoise unitMeas trivFilt (fun m ω ↦ dsgdX x0 m ω i)
      (fun m ω ↦ innerSL ℝ (dsgdXi m i ω)) := fun i ↦
    { query_adapted := fun _ ↦ stronglyMeasurable_const
      stronglyMeasurable := fun _ ↦ by simp [dsgdXi]
      integrable := fun _ ↦ by simp [dsgdXi]
      condExp_eq_zero := fun m ↦ by
        simpa [dsgdXi] using triv_condExp_zero (trivFilt m) }
  exact dsgd_expected_convergence (ℙ := unitMeas) (ℱ := trivFilt) W_gap f_strongConvex
    f_hasFDeriv F_lipschitz zero_lt_one (le_refl 1) FAvg_zero F_het_le
    (x := dsgdX x0) (ξ := dsgdXi) hnoise
    (fun _ _ ↦ memLp_const _) (fun _ _ ↦ MemLp.zero) (fun _ _ ↦ by simp [dsgdXi])
    (fun _ _ _ _ ↦ by simp [dsgdXi]) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (fun m _ i ↦ by simp [dsgdX, dsgdXi, dsgdDet]) k

private def fedU (x0 : ℝ) : ℕ → ℕ → Fin 2 → ℝ
  | 0, 0 => fun _ ↦ x0
  | r + 1, 0 => fun _ ↦ avgVec (fun i ↦ fedU x0 r 2 i)
  | r, e + 1 => fun i ↦ fedU x0 r e i - (1 / 60 : ℝ) • F i (fedU x0 r e i)

private def fedX (x0 : ℝ) : ℕ → ℝ
  | 0 => x0
  | r + 1 => avgVec (fun i ↦ fedU x0 r 2 i)

private def fedX' (x0 : ℝ) (r : ℕ) (_ : Unit) : ℝ := fedX x0 r
private def fedU' (x0 : ℝ) (r e : ℕ) (_ : Unit) : Fin 2 → ℝ := fedU x0 r e
private def fedXi (_ _ : ℕ) (_ : Fin 2) (_ : Unit) : ℝ := 0

/-- Expected convergence of `FedAvg` on the 2-agent `K_2` heterogeneous benchmark (`E = 2`). -/
example (x0 : ℝ) (R : ℕ) :
    let n : ℝ := Fintype.card (Fin 2)
    let q : ℝ := 1 - (1 / 60 : ℝ) * (2 : ℕ) * 1 / 8
    (∫ ω, ‖fedX' x0 R ω - 0‖ ^ 2 ∂unitMeas) ≤
      q ^ R * (∫ ω, ‖fedX' x0 0 ω - 0‖ ^ 2 ∂unitMeas) +
        (8 * (1 / 60 : ℝ) * (0 : ℝ) ^ 2 / (1 * n) +
          72 * (1 / 60 : ℝ) ^ 2 * (2 : ℕ) * ((1 : NNReal) : ℝ) ^ 2 * (0 : ℝ) ^ 2 / 1 ^ 2 +
          648 * (1 / 60 : ℝ) ^ 2 * ((2 : ℕ) : ℝ) ^ 2 * ((1 : NNReal) : ℝ) ^ 2 *
            (1 : ℝ) / 1 ^ 2) := by
  have hfed : IsFedAvg 2 (1 / 60) F (fedX' x0) (fedU' x0) fedXi := by
    refine ⟨fun r _ i ↦ ?_, fun r e _ i ↦ by simp [fedU', fedXi, fedU], fun r _ ↦ rfl⟩
    cases r <;> simp [fedU', fedX', fedU, fedX]
  exact fedavg_expected_convergence (ℙ := unitMeas) (ℱ := trivFilt) (E := 2) (σ := 0)
    (η := 1 / 60) (by norm_num) f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one (le_refl 1)
    FAvg_zero F_het_le (x := fedX' x0) (u := fedU' x0) (ξ := fedXi)
    (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ memLp_const _)
    (fun _ _ _ ↦ MemLp.zero)
    (fun r e _ ↦ by simpa [fedXi] using triv_condExp_zero (trivFilt (r * 2 + e)))
    (fun _ _ _ ↦ by simp [fedXi]) (fun _ _ _ _ _ ↦ by simp [fedXi])
    (by norm_num) (by norm_num) (by norm_num) hfed R

private def scafInner (x : ℝ) (c : Fin 2 → ℝ) : ℕ → Fin 2 → ℝ
  | 0 => fun _ ↦ x
  | e + 1 =>
    fun i ↦ scafInner x c e i -
      (1 / 320 : ℝ) • (F i (scafInner x c e i) - c i + avgVec c)

private def scafRound (x0 : ℝ) : ℕ → ℝ × (Fin 2 → ℝ)
  | 0 => (x0, fun _ ↦ 0)
  | r + 1 =>
    let prev := scafRound x0 r
    let xNext := avgVec (fun i ↦ scafInner prev.1 prev.2 2 i)
    let cNext := fun i ↦
      (2 : ℝ)⁻¹ • ∑ e ∈ Finset.range 2, F i (scafInner prev.1 prev.2 e i)
    (xNext, cNext)

private def scafX (x0 : ℝ) (r : ℕ) : ℝ := (scafRound x0 r).1
private def scafC (x0 : ℝ) (r : ℕ) : Fin 2 → ℝ := (scafRound x0 r).2
private def scafU (x0 : ℝ) (r e : ℕ) : Fin 2 → ℝ := scafInner (scafX x0 r) (scafC x0 r) e
private def scafX' (x0 : ℝ) (r : ℕ) (_ : Unit) : ℝ := scafX x0 r
private def scafC' (x0 : ℝ) (r : ℕ) (_ : Unit) : Fin 2 → ℝ := scafC x0 r
private def scafU' (x0 : ℝ) (r e : ℕ) (_ : Unit) : Fin 2 → ℝ := scafU x0 r e

/-- Heterogeneity-free convergence of `SCAFFOLD` on the 2-agent `K_2` benchmark (`E = 2`). -/
example (x0 : ℝ) (R : ℕ) :
    let n : ℝ := Fintype.card (Fin 2)
    let wC : ℝ := 576 * (1 / 320 : ℝ) ^ 3 * (2 : ℕ) ^ 3 * ((1 : NNReal) : ℝ) ^ 2 / 1
    let q : ℝ := 1 - (1 / 320 : ℝ) * (2 : ℕ) * 1 / 8
    let Φ (r : ℕ) : ℝ :=
      (∫ ω, ‖scafX' x0 r ω - 0‖ ^ 2 ∂unitMeas) +
        wC * (n⁻¹ * ∑ i : Fin 2, ∫ ω, ‖scafC' x0 r ω i - F i 0‖ ^ 2 ∂unitMeas)
    Φ R ≤ q ^ R * Φ 0 +
      (8 * (1 / 320 : ℝ) * (0 : ℝ) ^ 2 / (1 * n) +
        13896 * (1 / 320 : ℝ) ^ 2 * (2 : ℕ) * ((1 : NNReal) : ℝ) ^ 2 * (0 : ℝ) ^ 2 /
          1 ^ 2) := by
  have hscaf : IsScaffold 2 (1 / 320) F (scafX' x0) (scafC' x0) (scafU' x0) fedXi := by
    refine ⟨fun r _ i ↦ rfl, fun r e _ i ↦ ?_,
      fun r _ ↦ rfl, fun r _ i ↦ ?_⟩
    · simp [scafU', scafU, scafInner, scafC', fedXi]
    · simp [scafC', scafC, scafRound, scafU', scafU, scafX, fedXi]
  exact scaffold_expected_convergence (ℙ := unitMeas) (ℱ := trivFilt) (E := 2) (σ := 0)
    (η := 1 / 320) (by norm_num) f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one (le_refl 1)
    FAvg_zero (x := scafX' x0) (c := scafC' x0) (u := scafU' x0) (ξ := fedXi)
    (fun _ _ _ _ ↦ stronglyMeasurable_const) (fun _ _ ↦ stronglyMeasurable_const)
    (fun _ _ _ ↦ stronglyMeasurable_const) (fun _ _ _ _ ↦ memLp_const _)
    (fun _ _ ↦ memLp_const _) (fun _ _ _ ↦ MemLp.zero)
    (fun r e _ ↦ by simpa [fedXi] using triv_condExp_zero (trivFilt (r * 2 + e)))
    (fun _ _ _ ↦ by simp [fedXi]) (fun _ _ _ _ _ ↦ by simp [fedXi])
    (by norm_num) (by norm_num) (by norm_num) hscaf R

end

end OptimizationDynamicsTest.DistributedStochasticFederated
