/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Convergence.Distributed.DGDExtensions
import OptimizationDynamics.Convergence.Distributed.GradientTrackingExtensions
import OptimizationDynamics.Convergence.Distributed.StochasticGradientTracking
import OptimizationDynamics.Convergence.Distributed.ExtraExtensions

/-!
# Verification tests for Section 21 checked theorems (`21.08`, `21.09`, `21.10`)

Concrete 2-agent `K_2` heterogeneous quadratic and non-symmetric column-stochastic Push-DIGing
instantiations across `DGDExtensions`, `GradientTrackingExtensions`, `StochasticGradientTracking`,
and `ExtraExtensions`, plus `#print axioms` on all 10 `@[main_result]` declarations.
-/

namespace OptimizationDynamicsTest.DistributedChecked

open OptimizationDynamics OptimizationDynamics.Distributed
open OptimizationDynamics.Convergence.Distributed Matrix MeasureTheory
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
  simp only [f, smul_eq_mul, Real.norm_eq_abs, sq_abs]; linarith

private lemma f_convex (i : Fin 2) : ConvexOn ℝ Set.univ (f i) :=
  (f_strongConvex i).convexOn (fun _ ↦ by positivity)

private lemma f_hasFDeriv (i : Fin 2) (x : ℝ) : HasFDerivAt (f i) (innerSL ℝ (F i x)) x := by
  have h1 : HasDerivAt (f i) (F i x) x := by
    have hs : HasDerivAt (fun t : ℝ ↦ t - center i) 1 x := (hasDerivAt_id x).sub_const (center i)
    have hp : HasDerivAt (fun y : ℝ ↦ (1 / 2 : ℝ) * (y - center i) ^ 2)
        ((1 / 2 : ℝ) * ((2 : ℕ) * (x - center i) ^ (2 - 1) * 1)) x :=
      (hs.pow 2).const_mul (1 / 2 : ℝ)
    exact hp.congr_deriv (by simp [F])
  refine h1.hasFDerivAt.congr_fderiv ?_
  ext; simp

private lemma F_lipschitz (i : Fin 2) : LipschitzWith 1 (F i) := by
  intro x y; simp [F, edist_dist, dist_eq_norm]

private lemma FAvg_zero : FAvg F (0 : ℝ) = 0 := by
  simp [FAvg, avgVec, F, center, Fin.sum_univ_two]

private lemma fAvg_ge_half (z : ℝ) : (1 / 2 : ℝ) ≤ fAvg f z := by
  simp only [fAvg, f, center, Fin.sum_univ_two, Fintype.card_fin]
  norm_num; nlinarith [sq_nonneg z]

private lemma fAvg_pl (z : ℝ) : 2 * (1 : ℝ) * (fAvg f z - 1 / 2) ≤ ‖FAvg F z‖ ^ 2 := by
  simp only [fAvg, FAvg, avgVec, f, F, center, Fin.sum_univ_two, Fintype.card_fin,
    Real.norm_eq_abs, sq_abs, smul_eq_mul]
  norm_num; nlinarith

private lemma het_le_one (z : ℝ) :
    (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖F i z - FAvg F z‖ ^ 2 ≤ (1 : ℝ) ^ 2 := by
  simp only [FAvg, avgVec, F, center, Fin.sum_univ_two, Fintype.card_fin, Real.norm_eq_abs,
    sq_abs, smul_eq_mul]
  norm_num; linarith [show (z - 1 - 2⁻¹ * (z + z)) ^ 2 = 1 by ring,
    show (z + 1 - 2⁻¹ * (z + z)) ^ 2 = 1 by ring]

/-! ### 1. Extended DGD (`21.08`) -/

example (x₀ : Fin 2 → ℝ) {T : ℕ} (hT : 0 < T) :
    let δ := 1 - (1 / 2 : ℝ) ^ 2
    let α := δ / (8 * (1 : ℝ) * Real.sqrt (T : ℝ))
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let c₀ := (Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy x₀
    (T : ℝ)⁻¹ * ∑ k ∈ Finset.range T, ‖FAvg F (avgVec (x k))‖ ^ 2 ≤
      (32 * (1 : ℝ) * (fAvg f (avgVec x₀) - 1 / 2) / δ + 16 * (1 : ℝ) ^ 2 * c₀ / δ + (1 : ℝ) ^ 2) /
        Real.sqrt (T : ℝ) :=
  dgd_nonconvex_sqrt_rate W_gap f_hasFDeriv F_lipschitz fAvg_ge_half het_le_one zero_lt_one x₀ hT

example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let δ := 1 - (1 / 2 : ℝ) ^ 2
    let α := (1 / 16 : ℝ)
    let x := dgdTrajectory W F (fun _ ↦ α) x₀
    let Φ := fun y : Fin 2 → ℝ ↦
      (fAvg f (avgVec y) - 1 / 2) +
        (4 * α * (1 : ℝ) ^ 2 / δ) * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy y)
    Φ (x k) ≤
      (1 - α * 1 / 2) ^ k * Φ x₀ + 32 * α ^ 2 * (1 : ℝ) ^ 2 * (1 : ℝ) ^ 2 / (1 * δ ^ 2) :=
  dgd_pl_linear_neighborhood_rate W_gap f_hasFDeriv F_lipschitz fAvg_ge_half fAvg_pl
    zero_lt_one (le_refl 1) het_le_one (by norm_num) (by norm_num) x₀ k

example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 32
    let e := fun y : Fin 2 → ℝ ↦ ‖avgVec y - 0‖ ^ 2
    let c := fun y : Fin 2 → ℝ ↦ (Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy y
    let M₀ := 12 * (1 : ℝ) ^ 2 * α / (1 * (1 - (1 / 2 : ℝ) ^ 2))
    let Vlyap := fun y : Fin 2 → ℝ ↦ e y + M₀ * c y
    let σSq := (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖F i 0‖ ^ 2
    let x := dgdTimeVaryingTrajectory (fun _ ↦ W) F (fun _ ↦ α) x₀
    Vlyap (x k) ≤
      (1 - α * 1 / 4) ^ k * Vlyap x₀ + (16 * M₀ / (1 * (1 - (1 / 2 : ℝ) ^ 2))) * α * σSq :=
  dgd_time_varying_strongly_convex_rate (fun _ ↦ W_gap) f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀ k

example (t : ℕ) (i : Fin 2) :
    let A : ℕ → Matrix (Fin 2) (Fin 2) ℝ := fun _ ↦ W
    let g : ℕ → Fin 2 → ℝ := fun _ j ↦ center j
    let α : ℕ → ℝ := fun _ ↦ (1 / 4 : ℝ)
    let x : ℕ → Fin 2 → ℝ := Nat.rec center fun s prev a ↦
      (∑ j : Fin 2, A s a j • prev j) - α s • g s a
    let y := pushSumY A
    let M := (Fintype.card (Fin 2) - 1) * 1
    let q := 1 - (1 / 4 : ℝ) ^ (2 * M)
    let xBar := (Fintype.card (Fin 2) : ℝ)⁻¹ • ∑ j : Fin 2, x t j
    let bound :=
      q ^ (t / M) * 2 +
        (2 * (Fintype.card (Fin 2) : ℝ) * 1 / (1 / 4 : ℝ) ^ M) *
          ((∑ r ∈ Finset.range (t / M),
              q ^ (t / M - 1 - r) * ∑ m ∈ Finset.range M, α (r * M + m)) +
            ∑ m ∈ Finset.range (t % M), α ((t / M) * M + m))
    0 < y t i ∧ (1 / 4 : ℝ) ^ M ≤ y t i ∧
      (∀ j : Fin 2, ‖(y t i)⁻¹ • x t i - (y t j)⁻¹ • x t j‖ ≤ bound) ∧
      ‖(y t i)⁻¹ • x t i - xBar‖ ≤ bound := by
  have hCol : ∀ s : ℕ, IsColumnStochastic W := fun _ ↦
    ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [W],
     fun b ↦ by fin_cases b <;> simp [W, Fin.sum_univ_two] <;> norm_num⟩
  have hConn : IsJointlyStronglyConnected 1 (fun (_ : ℕ) (_ _ : Fin 2) ↦ True) :=
    ⟨by norm_num, fun s _ _ ↦
      Relation.ReflTransGen.single ⟨s, Finset.mem_Ico.mpr ⟨le_rfl, Nat.lt_succ_self s⟩, trivial⟩⟩
  have hEdges : HasUniformPositiveEdges (fun _ ↦ W) (fun (_ : ℕ) (_ _ : Fin 2) ↦ True) (1 / 4) :=
    ⟨by norm_num, fun _ a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [W],
     fun _ a ↦ by fin_cases a <;> norm_num [W],
     fun _ a b _ ↦ by fin_cases a <;> fin_cases b <;> norm_num [W]⟩
  exact subgradientPush_consensus_bound hCol hConn hEdges
    (x := Nat.rec center fun s prev a ↦ (∑ j : Fin 2, W a j • prev j) - (1 / 4 : ℝ) • center a)
    (g := fun _ j ↦ center j) (α := fun _ ↦ (1 / 4 : ℝ)) (G := 1) (D₀ := 2)
    (fun _ ↦ by norm_num) (by norm_num)
    (fun _ j ↦ by fin_cases j <;> norm_num [center])
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [center])
    (fun _ _ ↦ rfl) t i

/-! ### 2. Extended Gradient Tracking (`21.09`) -/

example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 256
    let δ := 1 - (1 / 2 : ℝ) ^ 2
    let β := 16 * (1 : ℝ) ^ 2 * α / (1 * δ)
    let γ := 128 * (1 : ℝ) ^ 2 * α ^ 3 / (1 * δ ^ 3)
    let st := digingTimeVaryingTrajectory (fun _ ↦ W) F α x₀
    let Vlyap := fun j ↦
      ‖avgVec (st j).1 - 0‖ ^ 2 +
        β * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (st j).1) +
        γ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * consensusEnergy (st j).2)
    Vlyap k ≤ (1 - α * 1 / 4) ^ k * Vlyap 0 ∧
      ∑ i : Fin 2, ‖(st k).1 i - 0‖ ^ 2 ≤
        (1 - α * 1 / 4) ^ k *
          (max (Fintype.card (Fin 2) : ℝ) ((Fintype.card (Fin 2) : ℝ) / β) * Vlyap 0) :=
  diging_time_varying_linear_convergence (fun _ ↦ W_gap) f_strongConvex f_hasFDeriv F_lipschitz
    zero_lt_one (le_refl 1) FAvg_zero (by norm_num) (by norm_num) x₀ k

/-- Non-symmetric, non-row-stochastic column-stochastic 2-agent mixing matrix for Push-DIGing. -/
private def Apd : Matrix (Fin 2) (Fin 2) ℝ :=
  !![(3 / 4 : ℝ), 1 / 2; 1 / 4, 1 / 2]

private def pdStep (α : ℝ) (st : (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ)) :
    (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  let w' : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, Apd i j * st.1 j
  let z' : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, Apd i j • (st.2.1 j - α • st.2.2 j)
  let x  : Fin 2 → ℝ := fun i ↦ (st.1 i)⁻¹ • st.2.1 i
  let x' : Fin 2 → ℝ := fun i ↦ (w' i)⁻¹ • z' i
  let y' : Fin 2 → ℝ := fun i ↦ ∑ j : Fin 2, Apd i j • (st.2.2 j + (F j (x' j) - F j (x j)))
  (w', z', y')

example (z₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 512
    let δ := 1 - (1 / 4 : ℝ) ^ 2
    let w_min : ℝ := 1 / 2
    let β := 16 * (1 : ℝ) ^ 2 * w_min⁻¹ ^ 2 * α / (1 * δ)
    let γ := 128 * (1 : ℝ) ^ 2 * w_min⁻¹ ^ 2 * α ^ 3 / (1 * δ ^ 3)
    let st : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
      Nat.rec (fun _ ↦ 1, z₀, fun i ↦ F i ((1 : ℝ)⁻¹ • z₀ i)) fun _ prev ↦ pdStep α prev
    let w j := (st j).1
    let z j := (st j).2.1
    let y j := (st j).2.2
    let cu j := (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖z j i - w j i • avgVec (z j)‖ ^ 2
    let cv j := (Fintype.card (Fin 2) : ℝ)⁻¹ * ∑ i : Fin 2, ‖y j i - w j i • avgVec (y j)‖ ^ 2
    let Vlyap j := ‖avgVec (z j) - 0‖ ^ 2 + β * cu j + γ * cv j
    Vlyap k ≤ (1 - α * 1 / 4) ^ k * Vlyap 0 := by
  let α : ℝ := 1 / 512
  let st : ℕ → (Fin 2 → ℝ) × (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
    Nat.rec (fun _ ↦ 1, z₀, fun i ↦ F i ((1 : ℝ)⁻¹ • z₀ i)) fun _ prev ↦ pdStep α prev
  have hCol : ∀ _j : ℕ, IsColumnStochastic Apd := fun _ ↦
    ⟨fun a b ↦ by fin_cases a <;> fin_cases b <;> norm_num [Apd],
     fun b ↦ by fin_cases b <;> simp [Apd, Fin.sum_univ_two] <;> norm_num⟩
  have hcontr : ∀ (_j : ℕ) (d : Fin 2 → ℝ), ∑ i : Fin 2, d i = 0 →
      ∑ i : Fin 2, ‖∑ j : Fin 2, Apd i j • d j‖ ^ 2 ≤ (1 / 4 : ℝ) ^ 2 * ∑ i : Fin 2, ‖d i‖ ^ 2 := by
    intro _ d hd
    have hd1 : d 1 = -d 0 := by
      have hs : d 0 + d 1 = 0 := by simpa [Fin.sum_univ_two] using hd
      linarith
    simp only [Apd, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Real.norm_eq_abs, sq_abs, hd1]
    ring_nf; linarith
  have hw_inv : ∀ j : ℕ, (st j).1 0 + (st j).1 1 = 2 ∧ 0 ≤ (st j).1 0 ∧ 0 ≤ (st j).1 1 ∧
      1 / 2 ≤ (st j).1 0 ∧ 1 / 2 ≤ (st j).1 1 := fun j ↦ by
    induction j with
    | zero => simp [st]; norm_num
    | succ j ih =>
      obtain ⟨hsum, h0, h1, _, _⟩ := ih
      change (∑ a : Fin 2, Apd 0 a * (st j).1 a) + (∑ a : Fin 2, Apd 1 a * (st j).1 a) = 2 ∧
        0 ≤ (∑ a : Fin 2, Apd 0 a * (st j).1 a) ∧ 0 ≤ (∑ a : Fin 2, Apd 1 a * (st j).1 a) ∧
        1 / 2 ≤ (∑ a : Fin 2, Apd 0 a * (st j).1 a) ∧ 1 / 2 ≤ (∑ a : Fin 2, Apd 1 a * (st j).1 a)
      simp only [Apd, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩
  have hpd : IsPushDIGing (fun _ ↦ Apd) F α (fun j ↦ (st j).1) (fun j ↦ (st j).2.1)
      (fun j ↦ (st j).2.2) (fun j i ↦ ((st j).1 i)⁻¹ • (st j).2.1 i) :=
    ⟨fun _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩
  exact push_diging_small_gain_linear_convergence (A := fun _ ↦ Apd) (ρ := 1 / 4) (w_min := 1 / 2)
    hCol (by norm_num) (by norm_num) hcontr (by norm_num) (by norm_num)
    f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one le_rfl FAvg_zero
    (by norm_num [α]) (by norm_num [α]) hpd
    (fun j i ↦ by
      fin_cases i
      · exact (hw_inv j).2.2.2.1
      · exact (hw_inv j).2.2.2.2) k

private def unitProb : Measure Unit := Measure.dirac ()

private instance : IsProbabilityMeasure unitProb := by
  dsimp [unitProb]; infer_instance

private def unitFilt : Filtration ℕ (inferInstance : MeasurableSpace Unit) :=
  ⟨fun _ ↦ ⊤, fun _ _ _ ↦ le_rfl, fun _ ↦ le_top⟩

example (x₀ : Fin 2 → ℝ) (k : ℕ) :
    let α : ℝ := 1 / 256
    let δ := 1 - (1 / 2 : ℝ) ^ 2
    let β := 16 * (1 : ℝ) ^ 2 * α / (1 * δ)
    let γ := 128 * (1 : ℝ) ^ 2 * α ^ 3 / (1 * δ ^ 3)
    let st := digingTimeVaryingTrajectory (fun _ ↦ W) F α x₀
    let Vlyap (m : ℕ) : ℝ :=
      (∫ _ω, ‖avgVec (st m).1 - 0‖ ^ 2 ∂unitProb) +
        β * ((Fintype.card (Fin 2) : ℝ)⁻¹ * ∫ _ω, consensusEnergy (st m).1 ∂unitProb) +
        γ * ((Fintype.card (Fin 2) : ℝ)⁻¹ * ∫ _ω, consensusEnergy (st m).2 ∂unitProb)
    Vlyap k ≤
      (1 - α * 1 / 4) ^ k * Vlyap 0 +
        4 * α * (0 : ℝ) ^ 2 / (1 * (Fintype.card (Fin 2) : ℝ)) +
        128 * γ * (0 : ℝ) ^ 2 / (α * 1 * δ) := by
  let x : ℕ → Unit → Fin 2 → ℝ := fun m _ ↦
    (digingTimeVaryingTrajectory (fun _ ↦ W) F (1 / 256) x₀ m).1
  let y : ℕ → Unit → Fin 2 → ℝ := fun m _ ↦
    (digingTimeVaryingTrajectory (fun _ ↦ W) F (1 / 256) x₀ m).2
  let ξ : ℕ → Fin 2 → Unit → ℝ := fun _ _ _ ↦ 0
  have hnoise : ∀ i : Fin 2, IsCenteredOracleNoise unitProb unitFilt
      (fun m ω ↦ x m ω i) (fun m ω ↦ innerSL ℝ (ξ m i ω)) := fun _ ↦
    ⟨fun _ ↦ stronglyMeasurable_const, fun _ ↦ by simp [ξ],
     fun _ ↦ by simp [ξ], fun _ ↦ by
       change unitProb[fun _ : Unit ↦ innerSL ℝ (0 : ℝ) | unitFilt _] =ᵐ[unitProb] 0
       simp only [map_zero]
       exact (condExp_const le_top (0 : ℝ →L[ℝ] ℝ)).eventuallyEq⟩
  have hdsgt : IsDSGT W (1 / 256) F x y ξ :=
    ⟨fun _ _ ↦ by simp [x, y, ξ, digingTimeVaryingTrajectory],
     fun m _ i ↦ by simp [x, y, digingTimeVaryingTrajectory, gradientTrackingStep],
     fun m _ i ↦ by simp [x, y, ξ, digingTimeVaryingTrajectory, gradientTrackingStep]⟩
  exact stochastic_gradient_tracking_expected_convergence (ℙ := unitProb) (ℱ := unitFilt)
    W_gap f_strongConvex f_hasFDeriv F_lipschitz zero_lt_one le_rfl FAvg_zero
    (σ := 0) (x := x) (y := y) (ξ := ξ)
    hnoise (fun _ _ ↦ memLp_const _) (fun _ _ ↦ memLp_const _) (fun _ _ ↦ memLp_const _)
    (fun _ _ ↦ by simp [ξ]) (fun _ _ _ _ ↦ by simp [ξ]) (by norm_num) (by norm_num) hdsgt k

/-! ### 3. Extended EXTRA (`21.10`) -/

example (x₀ : Fin 2 → ℝ) :
    ∃ qStar : Fin 2 → ℝ,
      ∀ K : ℕ, 0 < K →
        let S := spectralMatrix W W_gap.1 (fun t ↦ Real.sqrt ((1 - min 1 t) / 2))
        let xBar : Fin 2 → ℝ :=
          fun i ↦ (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, extraTrajectory W F (1 / 4) x₀ (k + 1) i
        let V₀ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin 2, ‖x₀ i - 0‖ ^ 2 +
          (1 / 2 : ℝ) * ∑ i : Fin 2, ‖mixVec S x₀ i - qStar i‖ ^ 2
        fAvg f (avgVec xBar) - fAvg f 0 ≤
          (Fintype.card (Fin 2) : ℝ)⁻¹ *
            (2 * (V₀ / (1 / 4) + 4 * Real.sqrt ((∑ i : Fin 2, ‖F i 0‖ ^ 2) *
                (V₀ / (1 - 1 / 2)))) / (K : ℝ) +
              8 * Real.sqrt ((∑ i : Fin 2, ‖F i 0‖ ^ 2) * (V₀ / (1 - 1 / 2))) / (K : ℝ) +
              16 * (1 : ℝ) * V₀ / ((1 - 1 / 2) * (K : ℝ) ^ 2)) :=
  extra_avg_objective_gap_rate W_gap (by norm_num) f_convex f_hasFDeriv F_lipschitz zero_lt_one
    (by norm_num) FAvg_zero x₀

/-! ### 4. Axiom checks for every `@[main_result]` -/

#print axioms OptimizationDynamics.Convergence.Distributed.dgd_nonconvex_smooth_rate
#print axioms OptimizationDynamics.Convergence.Distributed.dgd_nonconvex_sqrt_rate
#print axioms OptimizationDynamics.Convergence.Distributed.dgd_pl_linear_neighborhood_rate
#print axioms OptimizationDynamics.Convergence.Distributed.dgd_time_varying_strongly_convex_rate
#print axioms OptimizationDynamics.Convergence.Distributed.subgradientPush_consensus_bound
#print axioms OptimizationDynamics.Convergence.Distributed.diging_time_varying_linear_convergence
#print axioms OptimizationDynamics.Convergence.Distributed.push_diging_small_gain_linear_convergence
#print axioms
  OptimizationDynamics.Convergence.Distributed.stochastic_gradient_tracking_expected_convergence
#print axioms OptimizationDynamics.Convergence.Distributed.extra_ergodic_convex_convergence
#print axioms OptimizationDynamics.Convergence.Distributed.extra_avg_objective_gap_rate

end

end OptimizationDynamicsTest.DistributedChecked
