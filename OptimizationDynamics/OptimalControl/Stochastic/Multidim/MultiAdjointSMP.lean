/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDE
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEExistence

/-! # Multidimensional First- and Second-Order Stochastic Adjoint BSDEs and Peng SMP (`16.17`)

This module formalizes general `d`-dimensional, `m`-Brownian first-order and second-order
(matrix-valued) stochastic adjoint BSDEs and the multidimensional sufficient stochastic maximum
principle on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` carrying an `m`-dimensional
orthogonal filtered Brownian system `W` (`IsOrthogonalFilteredBrownian W ℱ μ`):

1. **First-order adjoint BSDE** (`IsMultiFirstOrderAdjoint`,
   `existsUnique_multi_stochastic_adjoint`):
   `-dp_t = (b_x(t)ᵀ p_t + ∑_j σ_{j,x}(t)ᵀ q_{t,j} + ℓ_x(t)) dt - q_t dW_t`, `p_T = g_x(X_T)`.
2. **Exact multidimensional Itô–BSDE duality** (`multi_stochastic_duality_identity`) and
   **multidimensional sufficient SMP** (`multi_sufficient_smp`).
3. **Peng's (1990) second-order matrix-valued adjoint BSDE** (`IsMultiSecondOrderAdjoint`,
   `existsUnique_multi_second_order_adjoint`):
   `-dP_t = (b_xᵀ P_t + P_t b_x + ∑_j σ_{j,x}ᵀ P_t σ_{j,x}`
   `       + ∑_j (σ_{j,x}ᵀ Q_{t,j} + Q_{t,j} σ_{j,x})
     + H_{xx}(t)) dt - Q_t dW_t`, `P_T = g_{xx}(X_T)`.
4. **Symmetry invariance** (`multi_second_order_adjoint_symmetric`) and Peng's generalized
   Hamiltonian (`pengGeneralizedHamiltonian`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

section FirstOrderAdjoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Matrix-vector action `(Aᵀ p) ∈ MultiState d` for `A : Matrix (Fin d) (Fin d) ℝ`. -/
def matTransposeAct {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : MultiState d) : MultiState d :=
  multiVecOf fun a ↦ ∑ b : Fin d, A b a * p b

/-- Matrix-vector action norm bound `‖Aᵀ p‖ ≤ (∑_{a,b} A_{a,b}²)^{1/2} * ‖p‖`. -/
lemma norm_matTransposeAct_le {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (p : MultiState d) :
    ‖matTransposeAct A p‖ ≤
      Real.sqrt (∑ a : Fin d, ∑ b : Fin d, (A b a) ^ 2) * ‖p‖ := by
  refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
  have hL : ‖matTransposeAct A p‖ ^ 2 = ∑ a : Fin d, (∑ b : Fin d, A b a * p b) ^ 2 :=
    multiVecOf_norm_sq _
  have hR : (Real.sqrt (∑ a : Fin d, ∑ b : Fin d, (A b a) ^ 2) * ‖p‖) ^ 2 =
      (∑ a : Fin d, ∑ b : Fin d, (A b a) ^ 2) * (∑ b : Fin d, (p b) ^ 2) := by
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      sq_nonneg _), EuclideanSpace.real_norm_sq_eq]
  rw [← sq, ← sq, hL, hR, Finset.sum_mul]
  refine Finset.sum_le_sum fun a _ ↦ ?_
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ A b a) (fun b ↦ p b)

/-- Matrix Frobenius norm squared of `A : Matrix (Fin d) (Fin d) ℝ`. -/
def matFrobSq {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ∑ a : Fin d, ∑ b : Fin d, (A a b) ^ 2

lemma matFrobSq_nonneg {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) : 0 ≤ matFrobSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

lemma matFrobSq_transpose {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    matFrobSq Aᵀ = matFrobSq A := by
  simp only [matFrobSq, Matrix.transpose_apply]; exact Finset.sum_comm

/-- Submultiplicativity of Frobenius norm: `matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B`. -/
lemma matFrobSq_mul_le {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    matFrobSq (A * B) ≤ matFrobSq A * matFrobSq B := by
  simp only [matFrobSq, Matrix.mul_apply]
  calc ∑ a : Fin d, ∑ c : Fin d, (∑ b : Fin d, A a b * B b c) ^ 2
      ≤ ∑ a : Fin d, ∑ c : Fin d,
          (∑ b : Fin d, (A a b) ^ 2) * (∑ b : Fin d, (B b c) ^ 2) :=
        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun c _ ↦
          Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun b ↦ A a b) (fun b ↦ B b c)
    _ = (∑ a : Fin d, ∑ b : Fin d, (A a b) ^ 2) *
          (∑ c : Fin d, ∑ b : Fin d, (B b c) ^ 2) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [Finset.mul_sum]
    _ = (∑ a : Fin d, ∑ b : Fin d, (A a b) ^ 2) *
          (∑ b : Fin d, ∑ c : Fin d, (B b c) ^ 2) := by
        congr 1; exact Finset.sum_comm

/-- First-order multidimensional adjoint driver:
`f(t, ω, p, q) = b_x(t, ω)ᵀ p + ∑_j σ_{j,x}(t, ω)ᵀ q_{·,j} + ℓ_x(t, ω)`. -/
def firstOrderAdjointDriver {d m : ℕ}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℓx : ℝ≥0 → Ω → MultiState d)
    (t : ℝ≥0) (ω : Ω) (p : MultiState d) (q : Fin d → Fin m → ℝ) : MultiState d :=
  matTransposeAct (bx t ω) p +
    (∑ j : Fin m, matTransposeAct (σx j t ω) (multiVecOf fun a ↦ q a j)) +
    ℓx t ω

/-- Adjoint driver is uniformly Lipschitz whenever `bx` and `σx j` are uniformly bounded. -/
lemma firstOrderAdjointDriver_lip {d m : ℕ}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℓx : ℝ≥0 → Ω → MultiState d)
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2) :
    ∀ t ω p₁ p₂ q₁ q₂,
      ‖firstOrderAdjointDriver bx σx ℓx t ω p₁ q₁ -
        firstOrderAdjointDriver bx σx ℓx t ω p₂ q₂‖ ≤
        (M : ℝ) * ‖p₁ - p₂‖ +
        (Real.sqrt (m : ℝ) * (M : ℝ)) *
          Real.sqrt (frobNormSq (fun a j ↦ q₁ a j - q₂ a j)) := by
  intro t ω p₁ p₂ q₁ q₂
  have hdiff : firstOrderAdjointDriver bx σx ℓx t ω p₁ q₁ -
        firstOrderAdjointDriver bx σx ℓx t ω p₂ q₂ =
      matTransposeAct (bx t ω) (p₁ - p₂) +
      ∑ j : Fin m, matTransposeAct (σx j t ω) (multiVecOf fun a ↦ q₁ a j - q₂ a j) := by
    ext a
    simp only [firstOrderAdjointDriver, matTransposeAct, multiVecOf_apply, PiLp.sub_apply,
      PiLp.add_apply]
    have hsum_apply : ∀ (s : Finset (Fin m)) (g : Fin m → MultiState d),
        (∑ j ∈ s, g j) a = ∑ j ∈ s, g j a := by
      intro s g; induction s using Finset.induction with
      | empty => simp
      | @insert j s hj ih => simp [Finset.sum_insert hj, PiLp.add_apply, ih]
    rw [hsum_apply, hsum_apply, hsum_apply]
    simp only [multiVecOf_apply, mul_sub, Finset.sum_sub_distrib]
    ring
  rw [hdiff]
  have h1 : ‖matTransposeAct (bx t ω) (p₁ - p₂)‖ ≤ (M : ℝ) * ‖p₁ - p₂‖ := by
    refine (norm_matTransposeAct_le _ _).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    have heq : ∑ a : Fin d, ∑ b : Fin d, (bx t ω b a) ^ 2 = matFrobSq (bx t ω) := by
      simpa [matFrobSq] using matFrobSq_transpose (bx t ω)
    rw [heq]
    calc Real.sqrt (matFrobSq (bx t ω)) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt (hbx_bd t ω)
      _ = (M : ℝ) := Real.sqrt_sq M.coe_nonneg
  have h2 : ‖∑ j : Fin m, matTransposeAct (σx j t ω) (multiVecOf fun a ↦ q₁ a j - q₂ a j)‖ ≤
      Real.sqrt (m : ℝ) * (M : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ q₁ a j - q₂ a j)) := by
    calc ‖∑ j : Fin m, matTransposeAct (σx j t ω) (multiVecOf fun a ↦ q₁ a j - q₂ a j)‖
        ≤ ∑ j : Fin m, ‖matTransposeAct (σx j t ω) (multiVecOf fun a ↦ q₁ a j - q₂ a j)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ j : Fin m, (M : ℝ) * ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ :=
          Finset.sum_le_sum fun j _ ↦ (norm_matTransposeAct_le _ _).trans
            (mul_le_mul_of_nonneg_right (by
              have heq : ∑ a : Fin d, ∑ b : Fin d, (σx j t ω b a) ^ 2 = matFrobSq (σx j t ω) := by
                simpa [matFrobSq] using matFrobSq_transpose (σx j t ω)
              rw [heq]
              calc Real.sqrt (matFrobSq (σx j t ω)) ≤ Real.sqrt ((M : ℝ) ^ 2) :=
                    Real.sqrt_le_sqrt (hσx_bd j t ω)
                _ = (M : ℝ) := Real.sqrt_sq M.coe_nonneg) (norm_nonneg _))
      _ = (M : ℝ) * ∑ j : Fin m, ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ := (Finset.mul_sum _ _ _).symm
      _ ≤ (M : ℝ) * (Real.sqrt (m : ℝ) *
            Real.sqrt (∑ j : Fin m, ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ ^ 2)) := by
          refine mul_le_mul_of_nonneg_left ?_ M.coe_nonneg
          refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
            (fun j : Fin m ↦ ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          have hr : (Real.sqrt (m : ℝ) *
              Real.sqrt (∑ j : Fin m, ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ ^ 2)) ^ 2 =
              (m : ℝ) * ∑ j : Fin m, ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ ^ 2 := by
            rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
              Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
          rw [← sq, ← sq, hr]; exact hcs
      _ = Real.sqrt (m : ℝ) * (M : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ q₁ a j - q₂ a j)) := by
          have hf : ∑ j : Fin m, ‖multiVecOf fun a ↦ q₁ a j - q₂ a j‖ ^ 2 =
              frobNormSq (fun a j ↦ q₁ a j - q₂ a j) := by
            rw [frobNormSq_eq_sum_sq]; simp_rw [multiVecOf_norm_sq]; exact Finset.sum_comm
          rw [hf]; ring
  exact (norm_add_le _ _).trans (add_le_add h1 h2)

/-- Solution predicate for the multidimensional first-order linear stochastic adjoint BSDE. -/
abbrev IsMultiFirstOrderAdjoint (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (ℓx : ℝ≥0 → Ω → MultiState d) (gx : Ω → MultiState d)
    (p : ℝ≥0 → Ω → MultiState d)
    (q : Fin d → Fin m → PredictableL2 μ ℱ T)
    (β : Fin d → PredictableL2 μ ℱ T)
    (p₀ : Ω → MultiState d) : Prop :=
  IsMultiBSDESolution hW T (firstOrderAdjointDriver bx σx ℓx) gx p q β p₀

/-- **Global existence and uniqueness of multidimensional first-order stochastic adjoint BSDEs
(`16.17`, [peng1990]).** On any filtered probability space carrying an `m`-dimensional orthogonal
Brownian motion `W` satisfying `HasMultiMRT hW T`, every bounded-coefficient `d`-dimensional
linear adjoint BSDE admits a unique strong predictable `L²` solution `(p, q, β, p₀)` on any finite
horizon `T : ℝ≥0`.

Adapted from [peng1990]: differs from Section 2 by formulating the linear adjoint BSDE as a
multidimensional Lipschitz BSDE on `MultiState d` and invoking
`existsUnique_multi_bsde_pardoux_peng`
directly under `HasMultiMRT hW T`. -/
@[main_result, cite peng1990 "Section 2, First-order and second-order adjoint BSDEs"
  (relation := adapted)]
theorem existsUnique_multi_stochastic_adjoint
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (hmrt : HasMultiMRT (d := d) hW T)
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {ℓx : ℝ≥0 → Ω → MultiState d} {gx : Ω → MultiState d}
    (hbx_sm : ∀ a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ bx r.1 r.2 a b))
    (hσx_sm : ∀ j a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ σx j r.1 r.2 a b))
    (hℓx_sm : StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ ℓx r.1 r.2))
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (hℓx_mem : ∀ a : Fin d, MemLp (fun r : ℝ≥0 × Ω ↦ ℓx r.1 r.2 a) 2 (trimMeasureT (μ := μ) T ℱ))
    (hgx_sm : StronglyMeasurable[ℱ T] gx) (hgx_mem : MemLp gx 2 μ) :
    (∃ p q β p₀, IsMultiFirstOrderAdjoint hW T bx σx ℓx gx p q β p₀ ∧
        IsStronglyPredictable ℱ p) ∧
      ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
        IsMultiFirstOrderAdjoint hW T bx σx ℓx gx p₁ q₁ β₁ p₁₀ →
        IsMultiFirstOrderAdjoint hW T bx σx ℓx gx p₂ q₂ β₂ p₂₀ →
        (p₁₀ =ᵐ[μ] p₂₀) ∧ (∀ a j, q₁ a j = q₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, p₁ t ω = p₂ t ω) := by
  let Lz : ℝ≥0 := ⟨Real.sqrt (m : ℝ) * (M : ℝ), by positivity⟩
  have hf_sm : ∀ p q, StronglyMeasurable[ℱ.predictable]
      (fun r : ℝ≥0 × Ω ↦ firstOrderAdjointDriver bx σx ℓx r.1 r.2 p q) := by
    intro p q
    have h1 : StronglyMeasurable[ℱ.predictable]
        (fun r : ℝ≥0 × Ω ↦ matTransposeAct (bx r.1 r.2) p) := by
      let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
      exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun a ↦ Finset.measurable_sum Finset.univ fun b _ ↦
          (hbx_sm b a).measurable.mul measurable_const)).stronglyMeasurable
    have h2 : StronglyMeasurable[ℱ.predictable]
        (fun r : ℝ≥0 × Ω ↦
          ∑ j : Fin m, matTransposeAct (σx j r.1 r.2) (multiVecOf fun a ↦ q a j)) :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦ by
        let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
        exact ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable.comp
          (Measurable.of_eval fun a ↦ Finset.measurable_sum Finset.univ fun b _ ↦
            (hσx_sm j b a).measurable.mul measurable_const)).stronglyMeasurable
    exact (h1.add h2).add hℓx_sm
  have hf_lip : ∀ t ω p₁ p₂ q₁ q₂,
      ‖firstOrderAdjointDriver bx σx ℓx t ω p₁ q₁ -
        firstOrderAdjointDriver bx σx ℓx t ω p₂ q₂‖ ≤
        (M : ℝ) * ‖p₁ - p₂‖ +
        (Lz : ℝ) * Real.sqrt (frobNormSq (fun a j ↦ q₁ a j - q₂ a j)) :=
    firstOrderAdjointDriver_lip bx σx ℓx hbx_bd hσx_bd
  have hf0 : ∀ a : Fin d, MemLp (fun r : ℝ≥0 × Ω ↦
      firstOrderAdjointDriver bx σx ℓx r.1 r.2 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ) := fun a ↦ by
    have heq : (fun r : ℝ≥0 × Ω ↦ firstOrderAdjointDriver bx σx ℓx r.1 r.2 0 0 a) =
        fun r ↦ ℓx r.1 r.2 a := by
      ext r
      simp [firstOrderAdjointDriver, matTransposeAct, multiVecOf]
    rw [heq]; exact hℓx_mem a
  exact existsUnique_multi_bsde_pardoux_peng hW hmrt hf_sm hf_lip hf0 hgx_sm hgx_mem

/-- **Exact multidimensional Itô–BSDE duality identity (`16.17`, [yongzhou1999]).**
For any forward variation process `δX_t = δX₀ + ∫₀ᵗ δb ds + ∫₀ᵗ δσ dW_s` and any backward
process `p_t = p₀ - ∫₀ᵗ β ds + ∫₀ᵗ q dW_s`:
`𝔼⟪δX_T, p_T⟫ - 𝔼⟪δX₀, p₀⟫ = ∫₀ᵀ 𝔼(⟪δb_r, p_r⟫ - ⟪δX_r, β_r⟫ + ⟨δσ_r, q_r⟩_F) dr`.

Adapted from [yongzhou1999]: differs from Chapter 3, Section 3 by giving the unconditional
multidimensional `L²` duality identity directly from `multiItoProduct_expected_eq`. -/
@[main_result, cite yongzhou1999 "Chapter 3, Section 3 (Stochastic maximum principle)"
  (relation := adapted)]
theorem multi_stochastic_duality_identity
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {δX₀ p₀ : Ω → MultiState d}
    (hδX₀_sm : StronglyMeasurable[ℱ 0] δX₀) (hp₀_sm : StronglyMeasurable[ℱ 0] p₀)
    (hδX₀_mem : MemLp δX₀ 2 μ) (hp₀_mem : MemLp p₀ 2 μ)
    (δb β : Fin d → PredictableL2 μ ℱ T)
    (δσ q : Fin d → Fin m → PredictableL2 μ ℱ T) :
    let δX := multiItoProcess hW T δX₀ δb δσ
    let p := multiItoProcess hW T p₀ (fun a ↦ -β a) q
    (∫ ω, ⟪δX T ω, p T ω⟫ ∂μ) - (∫ ω, ⟪δX₀ ω, p₀ ω⟫ ∂μ) =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ⟪multiVecOf fun a ↦ ⇑(δb a) (r, ω), p r ω⟫ -
          ⟪δX r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ +
          frobInner (fun a j ↦ ⇑(δσ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) ∂μ)
        ∂timeMeasure := by
  intro δX p
  have hprod := multiItoProduct_expected_eq hW le_rfl hδX₀_sm hp₀_sm hδX₀_mem hp₀_mem
    δb (fun a ↦ -β a) δσ q
  dsimp only at hprod
  rw [hprod]
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc 0 T)
  have hneg : ∀ᵐ r ∂μr, ∀ᵐ ω ∂μ, ∀ a : Fin d, ⇑(-β a) (r, ω) = -⇑(β a) (r, ω) :=
    (ae_all_iff.mpr fun a ↦ by
      have hprod_ae := ae_prod_of_ae_trim (Lp.stronglyMeasurable (-β a))
        (Lp.stronglyMeasurable (β a)).neg (Lp.coeFn_neg (β a))
      have hms : MeasurableSet {p : ℝ≥0 × Ω | ⇑(-β a) p = -⇑(β a) p} :=
        measurableSet_eq_fun
          ((Lp.stronglyMeasurable (-β a)).mono ℱ.predictable_le_prod).measurable
          ((Lp.stronglyMeasurable (β a)).neg.mono ℱ.predictable_le_prod).measurable
      exact (Measure.ae_prod_iff_ae_ae hms).mp hprod_ae)
    |>.mono fun r hr ↦ ae_all_iff.mpr hr
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [hneg] with r hr
  refine integral_congr_ae (hr.mono fun ω hω ↦ ?_)
  have hb : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(-β a) (r, ω)) =
      -multiVecOf fun a ↦ ⇑(β a) (r, ω) := by
    ext a; exact hω a
  have h1 : (WithLp.equiv 2 (Fin d → ℝ)).symm (fun a ↦ ⇑(δb a) (r, ω)) =
      multiVecOf fun a ↦ ⇑(δb a) (r, ω) := rfl
  dsimp only [δX, p] at hb ⊢
  rw [hb, h1, inner_neg_right]; ring

end FirstOrderAdjoint

/-! ### 2. Matrix-Valued Second-Order Adjoint BSDE (Peng 1990) -/

section SecondOrderAdjoint

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Isometric packing of a `d × d` real matrix into `MultiState (d * d)`. -/
def matToVec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) : MultiState (d * d) :=
  multiVecOf fun k ↦ P (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2

/-- Inverse unpacking of `MultiState (d * d)` into a `d × d` real matrix. -/
def vecToMat {d : ℕ} (v : MultiState (d * d)) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun a b ↦ v (finProdFinEquiv (a, b))

@[simp] lemma vecToMat_matToVec {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    vecToMat (matToVec P) = P := by
  ext a b
  change P (finProdFinEquiv.symm (finProdFinEquiv (a, b))).1
    (finProdFinEquiv.symm (finProdFinEquiv (a, b))).2 = P a b
  rw [Equiv.symm_apply_apply]

@[simp] lemma matToVec_vecToMat {d : ℕ} (v : MultiState (d * d)) :
    matToVec (vecToMat v) = v := by
  ext k
  change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
  rw [Equiv.apply_symm_apply]

lemma matToVec_norm_sq {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) :
    ‖matToVec P‖ ^ 2 = matFrobSq P := by
  dsimp only [matToVec]
  rw [multiVecOf_norm_sq, matFrobSq]
  have he := Equiv.sum_comp finProdFinEquiv.symm (fun p : Fin d × Fin d ↦ (P p.1 p.2) ^ 2)
  rw [he, Fintype.sum_prod_type]

lemma matToVec_sub {d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ) :
    matToVec (P₁ - P₂) = matToVec P₁ - matToVec P₂ := by
  ext k; simp [matToVec]

lemma matToVec_add {d : ℕ} (P₁ P₂ : Matrix (Fin d) (Fin d) ℝ) :
    matToVec (P₁ + P₂) = matToVec P₁ + matToVec P₂ := by
  ext k; simp [matToVec]

/-- Peng (1990) second-order matrix-valued adjoint BSDE driver:
`F(t, ω, P, Q) = b_xᵀ P + P b_x + ∑_j σ_{j,x}ᵀ P σ_{j,x} +`
`∑_j (σ_{j,x}ᵀ Q_j + Q_j σ_{j,x}) + H_{xx}`. -/
def secondOrderAdjointDriverMat {d m : ℕ}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω)
    (P : Matrix (Fin d) (Fin d) ℝ)
    (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (bx t ω)ᵀ * P + P * bx t ω +
    (∑ j : Fin m, (σx j t ω)ᵀ * P * σx j t ω) +
    (∑ j : Fin m, ((σx j t ω)ᵀ * Q j + Q j * σx j t ω)) +
    Hxx t ω

/-- Vectorized form of `secondOrderAdjointDriverMat` on `MultiState (d * d)`. -/
def secondOrderAdjointDriver {d m : ℕ}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω)
    (v : MultiState (d * d))
    (q : Fin (d * d) → Fin m → ℝ) : MultiState (d * d) :=
  matToVec (secondOrderAdjointDriverMat bx σx Hxx t ω (vecToMat v)
    (fun j ↦ vecToMat (multiVecOf fun k ↦ q k j)))

/-- Transpose symmetry identity for `secondOrderAdjointDriverMat`: when `Hxx` is symmetric,
transposing the driver transposes `(P, Q)`. -/
lemma secondOrderAdjointDriverMat_transpose {d m : ℕ}
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (t : ℝ≥0) (ω : Ω) (hHsym : (Hxx t ω)ᵀ = Hxx t ω)
    (P : Matrix (Fin d) (Fin d) ℝ) (Q : Fin m → Matrix (Fin d) (Fin d) ℝ) :
    (secondOrderAdjointDriverMat bx σx Hxx t ω P Q)ᵀ =
      secondOrderAdjointDriverMat bx σx Hxx t ω Pᵀ (fun j ↦ (Q j)ᵀ) := by
  simp only [secondOrderAdjointDriverMat, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_sum, hHsym, Matrix.mul_assoc]
  have hq : ∑ j : Fin m, ((Q j)ᵀ * σx j t ω + (σx j t ω)ᵀ * (Q j)ᵀ) =
      ∑ j : Fin m, ((σx j t ω)ᵀ * (Q j)ᵀ + (Q j)ᵀ * σx j t ω) :=
    Finset.sum_congr rfl fun _ _ ↦ add_comm _ _
  ext a b; simp only [Matrix.add_apply, Matrix.sum_apply, hq]; ring

/-- Solution predicate for Peng's (1990) second-order matrix-valued adjoint BSDE. -/
abbrev IsMultiSecondOrderAdjoint (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (gxx : Ω → Matrix (Fin d) (Fin d) ℝ)
    (P : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ)
    (Q : Fin (d * d) → Fin m → PredictableL2 μ ℱ T)
    (β : Fin (d * d) → PredictableL2 μ ℱ T)
    (P₀ : Ω → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  IsMultiBSDESolution hW T (secondOrderAdjointDriver bx σx Hxx)
    (fun ω ↦ matToVec (gxx ω)) (fun t ω ↦ matToVec (P t ω)) Q β (fun ω ↦ matToVec (P₀ ω))

/-- **Global existence and uniqueness of Peng's (1990) second-order matrix-valued adjoint BSDE
(`16.17`, [peng1990]).**

Adapted from [peng1990]: differs from Theorem 2 by encoding the `d × d` matrix BSDE
isometrically in `MultiState (d * d)` and establishing global existence and uniqueness on any
finite horizon `T : ℝ≥0` under `HasMultiMRT hW T`. -/
@[main_result, cite peng1990 "Theorem 2, Second-order adjoint BSDE (general SMP)"
  (relation := adapted)]
theorem existsUnique_multi_second_order_adjoint
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (hmrt : HasMultiMRT (d := d * d) hW T)
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gxx : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hbx_sm : ∀ a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ bx r.1 r.2 a b))
    (hσx_sm : ∀ j a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ σx j r.1 r.2 a b))
    (hHxx_sm : ∀ a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ Hxx r.1 r.2 a b))
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (hHxx_mem : ∀ a b, MemLp (fun r : ℝ≥0 × Ω ↦ Hxx r.1 r.2 a b) 2 (trimMeasureT (μ := μ) T ℱ))
    (hgxx_sm : ∀ a b, StronglyMeasurable[ℱ T] (fun ω ↦ gxx ω a b))
    (hgxx_mem : ∀ a b, MemLp (fun ω ↦ gxx ω a b) 2 μ) :
    (∃ P Q β P₀, IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P Q β P₀ ∧
        IsStronglyPredictable ℱ (fun t ω ↦ matToVec (P t ω))) ∧
      ∀ P₁ Q₁ β₁ P₁₀ P₂ Q₂ β₂ P₂₀,
        IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P₁ Q₁ β₁ P₁₀ →
        IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P₂ Q₂ β₂ P₂₀ →
        ((fun ω ↦ matToVec (P₁₀ ω)) =ᵐ[μ] fun ω ↦ matToVec (P₂₀ ω)) ∧
          (∀ k j, Q₁ k j = Q₂ k j) ∧ (∀ k, β₁ k = β₂ k) ∧
          (∀ᵐ ω ∂μ, ∀ t ≤ T, P₁ t ω = P₂ t ω) := by
  let Ly : ℝ≥0 := ⟨2 * (M : ℝ) + (m : ℝ) * (M : ℝ) ^ 2, by positivity⟩
  let Lz : ℝ≥0 := ⟨2 * Real.sqrt (m : ℝ) * (M : ℝ), by positivity⟩
  have hsqrt_frob : ∀ {A : Matrix (Fin d) (Fin d) ℝ},
      matFrobSq A ≤ (M : ℝ) ^ 2 → Real.sqrt (matFrobSq A) ≤ (M : ℝ) := fun h ↦ by
    calc Real.sqrt (matFrobSq _) ≤ Real.sqrt ((M : ℝ) ^ 2) := Real.sqrt_le_sqrt h
      _ = (M : ℝ) := Real.sqrt_sq M.coe_nonneg
  have hmul_norm : ∀ A B : Matrix (Fin d) (Fin d) ℝ,
      Real.sqrt (matFrobSq (A * B)) ≤ Real.sqrt (matFrobSq A) * Real.sqrt (matFrobSq B) := by
    intro A B
    rw [← Real.sqrt_mul (matFrobSq_nonneg A)]
    exact Real.sqrt_le_sqrt (matFrobSq_mul_le A B)
  have hf_lip : ∀ t ω v₁ v₂ q₁ q₂,
      ‖secondOrderAdjointDriver bx σx Hxx t ω v₁ q₁ -
        secondOrderAdjointDriver bx σx Hxx t ω v₂ q₂‖ ≤
        (Ly : ℝ) * ‖v₁ - v₂‖ +
        (Lz : ℝ) * Real.sqrt (frobNormSq (fun k j ↦ q₁ k j - q₂ k j)) := by
    intro t ω v₁ v₂ q₁ q₂
    let ΔP := vecToMat (v₁ - v₂)
    let ΔQ (j : Fin m) := vecToMat (multiVecOf fun k ↦ q₁ k j - q₂ k j)
    have hΔP_norm : Real.sqrt (matFrobSq ΔP) = ‖v₁ - v₂‖ := by
      rw [← matToVec_norm_sq, matToVec_vecToMat, Real.sqrt_sq (norm_nonneg _)]
    have hdiff : secondOrderAdjointDriver bx σx Hxx t ω v₁ q₁ -
          secondOrderAdjointDriver bx σx Hxx t ω v₂ q₂ =
        matToVec ((bx t ω)ᵀ * ΔP + ΔP * bx t ω +
          (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω) +
          (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))) := by
      simp only [secondOrderAdjointDriver, secondOrderAdjointDriverMat, ← matToVec_sub]
      congr 1
      have hv : vecToMat v₁ - vecToMat v₂ = ΔP := by ext a b; simp [ΔP, vecToMat]
      have hq : ∀ j, vecToMat (multiVecOf fun k ↦ q₁ k j) -
          vecToMat (multiVecOf fun k ↦ q₂ k j) = ΔQ j := fun j ↦ by ext a b; simp [ΔQ, vecToMat]
      simp_rw [← hv, ← hq]
      simp only [Matrix.mul_sub, Matrix.sub_mul]
      ext a b
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.sum_apply, Finset.sum_sub_distrib,
        Finset.sum_add_distrib]
      ring
    rw [hdiff]
    have hn : ∀ A : Matrix (Fin d) (Fin d) ℝ, ‖matToVec A‖ = Real.sqrt (matFrobSq A) := fun A ↦ by
      rw [← matToVec_norm_sq, Real.sqrt_sq (norm_nonneg _)]
    have hbx_n : Real.sqrt (matFrobSq (bx t ω)) ≤ (M : ℝ) := hsqrt_frob (hbx_bd t ω)
    have hbxT_n : Real.sqrt (matFrobSq (bx t ω)ᵀ) ≤ (M : ℝ) := by
      rw [matFrobSq_transpose]; exact hbx_n
    have hσ_n : ∀ j, Real.sqrt (matFrobSq (σx j t ω)) ≤ (M : ℝ) := fun j ↦ hsqrt_frob (hσx_bd j t ω)
    have hσT_n : ∀ j, Real.sqrt (matFrobSq (σx j t ω)ᵀ) ≤ (M : ℝ) := fun j ↦ by
      rw [matFrobSq_transpose]; exact hσ_n j
    have ht1 : ‖matToVec ((bx t ω)ᵀ * ΔP)‖ ≤ (M : ℝ) * ‖v₁ - v₂‖ := by
      rw [hn]
      exact (hmul_norm _ _).trans (by
        rw [hΔP_norm]; exact mul_le_mul_of_nonneg_right hbxT_n (norm_nonneg _))
    have ht2 : ‖matToVec (ΔP * bx t ω)‖ ≤ (M : ℝ) * ‖v₁ - v₂‖ := by
      rw [hn]; exact (hmul_norm _ _).trans (by
        rw [hΔP_norm, mul_comm]; exact mul_le_mul_of_nonneg_right hbx_n (norm_nonneg _))
    have ht3 : ‖matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω)‖ ≤
        (m : ℝ) * (M : ℝ) ^ 2 * ‖v₁ - v₂‖ := by
      have hlin : matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω) =
          ∑ j : Fin m, matToVec ((σx j t ω)ᵀ * ΔP * σx j t ω) := by
        ext k; simp [matToVec, Matrix.sum_apply]
      rw [hlin]
      calc ‖∑ j : Fin m, matToVec ((σx j t ω)ᵀ * ΔP * σx j t ω)‖
          ≤ ∑ j : Fin m, ‖matToVec ((σx j t ω)ᵀ * ΔP * σx j t ω)‖ := norm_sum_le _ _
        _ ≤ ∑ _j : Fin m, (M : ℝ) ^ 2 * ‖v₁ - v₂‖ := Finset.sum_le_sum fun j _ ↦ by
            rw [hn]
            calc Real.sqrt (matFrobSq ((σx j t ω)ᵀ * ΔP * σx j t ω))
                ≤ Real.sqrt (matFrobSq ((σx j t ω)ᵀ * ΔP)) * Real.sqrt (matFrobSq (σx j t ω)) :=
                  hmul_norm _ _
              _ ≤ (Real.sqrt (matFrobSq (σx j t ω)ᵀ) * Real.sqrt (matFrobSq ΔP)) *
                    Real.sqrt (matFrobSq (σx j t ω)) :=
                  mul_le_mul_of_nonneg_right (hmul_norm _ _) (Real.sqrt_nonneg _)
              _ ≤ ((M : ℝ) * ‖v₁ - v₂‖) * (M : ℝ) := by
                  rw [hΔP_norm]
                  exact mul_le_mul (mul_le_mul_of_nonneg_right (hσT_n j) (norm_nonneg _))
                    (hσ_n j) (Real.sqrt_nonneg _) (by positivity)
              _ = (M : ℝ) ^ 2 * ‖v₁ - v₂‖ := by ring
        _ = (m : ℝ) * (M : ℝ) ^ 2 * ‖v₁ - v₂‖ := by simp; ring
    have ht4 : ‖matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))‖ ≤
        (Lz : ℝ) * Real.sqrt (frobNormSq (fun k j ↦ q₁ k j - q₂ k j)) := by
      have hlin : matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω)) =
          ∑ j : Fin m, (matToVec ((σx j t ω)ᵀ * ΔQ j) + matToVec (ΔQ j * σx j t ω)) := by
        ext k; simp [matToVec, Matrix.sum_apply]
      rw [hlin]
      calc ‖∑ j : Fin m, (matToVec ((σx j t ω)ᵀ * ΔQ j) + matToVec (ΔQ j * σx j t ω))‖
          ≤ ∑ j : Fin m, (‖matToVec ((σx j t ω)ᵀ * ΔQ j)‖ + ‖matToVec (ΔQ j * σx j t ω)‖) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ norm_add_le _ _)
        _ ≤ ∑ j : Fin m, (2 * (M : ℝ) * Real.sqrt (matFrobSq (ΔQ j))) :=
            Finset.sum_le_sum fun j _ ↦ by
              rw [hn, hn]
              have ha := (hmul_norm (σx j t ω)ᵀ (ΔQ j)).trans
                (mul_le_mul_of_nonneg_right (hσT_n j) (Real.sqrt_nonneg _))
              have hb := (hmul_norm (ΔQ j) (σx j t ω)).trans
                (mul_le_mul_of_nonneg_left (hσ_n j) (Real.sqrt_nonneg _))
              linarith
        _ = 2 * (M : ℝ) * ∑ j : Fin m, Real.sqrt (matFrobSq (ΔQ j)) :=
            (Finset.mul_sum _ _ _).symm
        _ ≤ 2 * (M : ℝ) * (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, matFrobSq (ΔQ j))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine nonneg_le_nonneg_of_sq_le_sq (by positivity) ?_
            have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin m ↦ (1 : ℝ))
              (fun j : Fin m ↦ Real.sqrt (matFrobSq (ΔQ j)))
            simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul, mul_one, Real.sq_sqrt (matFrobSq_nonneg _)] at hcs
            have hr : (Real.sqrt (m : ℝ) * Real.sqrt (∑ j : Fin m, matFrobSq (ΔQ j))) ^ 2 =
                (m : ℝ) * ∑ j : Fin m, matFrobSq (ΔQ j) := by
              rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg m),
                Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ matFrobSq_nonneg _)]
            rw [← sq, ← sq, hr]; exact hcs
        _ = (Lz : ℝ) * Real.sqrt (frobNormSq (fun k j ↦ q₁ k j - q₂ k j)) := by
            have hf : ∑ j : Fin m, matFrobSq (ΔQ j) = frobNormSq (fun k j ↦ q₁ k j - q₂ k j) := by
              rw [frobNormSq_eq_sum_sq]
              calc ∑ j : Fin m, matFrobSq (ΔQ j)
                  = ∑ j : Fin m, ‖multiVecOf fun k ↦ q₁ k j - q₂ k j‖ ^ 2 :=
                    Finset.sum_congr rfl fun j _ ↦ by
                      rw [← matToVec_norm_sq, matToVec_vecToMat]
                _ = ∑ j : Fin m, ∑ k : Fin (d * d), (q₁ k j - q₂ k j) ^ 2 :=
                    Finset.sum_congr rfl fun j _ ↦ multiVecOf_norm_sq _
                _ = ∑ k : Fin (d * d), ∑ j : Fin m, (q₁ k j - q₂ k j) ^ 2 := Finset.sum_comm
            rw [hf]; change _ = (2 * Real.sqrt (m : ℝ) * (M : ℝ)) * _; ring
    simp only [matToVec_add]
    calc ‖(matToVec ((bx t ω)ᵀ * ΔP) + matToVec (ΔP * bx t ω) +
            matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω)) +
            matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))‖
        ≤ ‖matToVec ((bx t ω)ᵀ * ΔP) + matToVec (ΔP * bx t ω) +
            matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω)‖ +
          ‖matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))‖ :=
          norm_add_le _ _
      _ ≤ (‖matToVec ((bx t ω)ᵀ * ΔP) + matToVec (ΔP * bx t ω)‖ +
            ‖matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω)‖) +
          ‖matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))‖ :=
          add_le_add (norm_add_le _ _) le_rfl
      _ ≤ ((‖matToVec ((bx t ω)ᵀ * ΔP)‖ + ‖matToVec (ΔP * bx t ω)‖) +
            ‖matToVec (∑ j : Fin m, (σx j t ω)ᵀ * ΔP * σx j t ω)‖) +
          ‖matToVec (∑ j : Fin m, ((σx j t ω)ᵀ * ΔQ j + ΔQ j * σx j t ω))‖ :=
          add_le_add (add_le_add (norm_add_le _ _) le_rfl) le_rfl
      _ ≤ (2 * (M : ℝ) + (m : ℝ) * (M : ℝ) ^ 2) * ‖v₁ - v₂‖ +
            (Lz : ℝ) * Real.sqrt (frobNormSq fun k j ↦ q₁ k j - q₂ k j) := by linarith
  have hf_sm : ∀ v q, StronglyMeasurable[ℱ.predictable]
      (fun r : ℝ≥0 × Ω ↦ secondOrderAdjointDriver bx σx Hxx r.1 r.2 v q) := by
    intro v q
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    refine ((EuclideanSpace.equiv (Fin (d * d)) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun k ↦ ?_)).stronglyMeasurable
    let a := (finProdFinEquiv.symm k).1
    let b := (finProdFinEquiv.symm k).2
    change Measurable (fun r : ℝ≥0 × Ω ↦ secondOrderAdjointDriverMat bx σx Hxx r.1 r.2
      (vecToMat v) (fun j ↦ vecToMat (multiVecOf fun l ↦ q l j)) a b)
    simp only [secondOrderAdjointDriverMat, Matrix.add_apply, Matrix.mul_apply, Matrix.sum_apply,
      Matrix.transpose_apply]
    refine ((((Finset.measurable_sum Finset.univ fun c _ ↦ (hbx_sm c a).measurable.mul
        measurable_const).add
      (Finset.measurable_sum Finset.univ fun c _ ↦ measurable_const.mul
        (hbx_sm c b).measurable)).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        Finset.measurable_sum Finset.univ fun c _ ↦
          (Finset.measurable_sum Finset.univ fun l _ ↦
            (hσx_sm j l a).measurable.mul measurable_const).mul (hσx_sm j c b).measurable)).add
      (Finset.measurable_sum Finset.univ fun j _ ↦
        (Finset.measurable_sum Finset.univ fun c _ ↦
          (hσx_sm j c a).measurable.mul measurable_const).add
        (Finset.measurable_sum Finset.univ fun c _ ↦
          measurable_const.mul (hσx_sm j c b).measurable))).add (hHxx_sm a b).measurable
  have hf0 : ∀ k : Fin (d * d), MemLp (fun r : ℝ≥0 × Ω ↦
      secondOrderAdjointDriver bx σx Hxx r.1 r.2 0 0 k) 2 (trimMeasureT (μ := μ) T ℱ) := fun k ↦ by
    have heq : (fun r : ℝ≥0 × Ω ↦ secondOrderAdjointDriver bx σx Hxx r.1 r.2 0 0 k) =
        fun r ↦ Hxx r.1 r.2 (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2 := by
      ext r
      change secondOrderAdjointDriverMat bx σx Hxx r.1 r.2 0 (fun _ ↦ 0) _ _ = _
      simp [secondOrderAdjointDriverMat]
    rw [heq]; exact hHxx_mem _ _
  have hgx_sm' : StronglyMeasurable[ℱ T] (fun ω ↦ matToVec (gxx ω)) := by
    let _ : MeasurableSpace Ω := ℱ T
    exact ((EuclideanSpace.equiv (Fin (d * d)) ℝ).symm.continuous.measurable.comp
      (Measurable.of_eval fun k ↦ (hgxx_sm _ _).measurable)).stronglyMeasurable
  have hgx_mem' : MemLp (fun ω ↦ matToVec (gxx ω)) 2 μ :=
    multiState_memLp_of_coords (hgx_sm'.mono (ℱ.le T)).aestronglyMeasurable
      fun k ↦ hgxx_mem _ _
  obtain ⟨⟨V, Q, β, V₀, hS, hpred⟩, huniq⟩ :=
    existsUnique_multi_bsde_pardoux_peng hW hmrt hf_sm hf_lip hf0 hgx_sm' hgx_mem'
  refine ⟨⟨fun t ω ↦ vecToMat (V t ω), Q, β, fun ω ↦ vecToMat (V₀ ω), ?_, ?_⟩, ?_⟩
  · dsimp only [IsMultiSecondOrderAdjoint]; simpa only [matToVec_vecToMat] using hS
  · simpa only [matToVec_vecToMat] using hpred
  · intro P₁ Q₁ β₁ P₁₀ P₂ Q₂ β₂ P₂₀ h1 h2
    obtain ⟨h0, hQ, hβ, hP⟩ := huniq _ Q₁ β₁ _ _ Q₂ β₂ _ h1 h2
    refine ⟨h0, hQ, hβ, hP.mono fun ω hω t htT ↦ ?_⟩
    have := congrArg vecToMat (hω t htT)
    simpa only [vecToMat_matToVec] using this

/-- **Peng (1990) generalized Hamiltonian** for nonconvex control domains:
`ℋ(t, x, u, p, q, P) = ⟪b(t, x, u), p⟫ + ∑_j ⟪σ_j(t, x, u), q_j⟫ + ℓ(t, x, u)`
`+ ½ ∑_j ⟪σ_j(t, x, u) - σ*_j(t), P (σ_j(t, x, u) - σ*_j(t))⟫`. -/
def pengGeneralizedHamiltonian {d m : ℕ}
    (b : MultiState d) (σ σ_star : Fin m → MultiState d) (ℓ : ℝ)
    (p : MultiState d) (q : Fin m → MultiState d) (P : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  ⟪b, p⟫ + (∑ j : Fin m, ⟪σ j, q j⟫) + ℓ +
    (1 / 2 : ℝ) * ∑ j : Fin m,
      ⟪σ j - σ_star j, multiVecOf (P.mulVec (fun a ↦ (σ j - σ_star j) a))⟫

end SecondOrderAdjoint

/-! ### 3. Symmetry of Second-Order Adjoint and Multidimensional Sufficient SMP -/

section SymmetryAndSufficientSMP

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Transpose permutation on `Fin (d * d)` induced by swapping matrix indices `(a, b) ↦ (b, a)`. -/
def matTransposePerm (d : ℕ) : Equiv.Perm (Fin (d * d)) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm (Fin d) (Fin d)).trans finProdFinEquiv)

@[simp] lemma matToVec_transpose_apply {d : ℕ} (P : Matrix (Fin d) (Fin d) ℝ) (k : Fin (d * d)) :
    matToVec Pᵀ k = matToVec P (matTransposePerm d k) := by
  change P (finProdFinEquiv.symm k).2 (finProdFinEquiv.symm k).1 =
    P (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv.symm k).swap)).1
      (finProdFinEquiv.symm (finProdFinEquiv (finProdFinEquiv.symm k).swap)).2
  rw [Equiv.symm_apply_apply]; rfl

@[simp] lemma matTransposePerm_symm {d : ℕ} (k : Fin (d * d)) :
    matTransposePerm d (matTransposePerm d k) = k := by
  dsimp only [matTransposePerm, Equiv.trans_apply]
  rw [Equiv.symm_apply_apply]
  exact (congrArg finProdFinEquiv (Prod.swap_swap _)).trans (Equiv.apply_symm_apply _ _)

/-- **Symmetry of Peng's (1990) second-order matrix-valued adjoint BSDE (`16.17`, [peng1990]).**
Whenever the terminal Hessian `gxx` and running Hamiltonian Hessian `Hxx` are symmetric,
the unique solution `(P, Q)` satisfies `(P t ω)ᵀ = P t ω` for all `t ≤ T` a.s., and
`Q (matTransposePerm d k) j = Q k j`.

Adapted from [peng1990]: differs from Theorem 2 by deducing matrix symmetry directly via
transpose-equivariance and uniqueness of the vectorized `d²`-dimensional Lipschitz BSDE. -/
@[main_result, cite peng1990 "Theorem 2, Second-order adjoint BSDE (general SMP)"
  (relation := adapted)]
theorem multi_second_order_adjoint_symmetric
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (hmrt : HasMultiMRT (d := d * d) hW T)
    {bx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {gxx : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hbx_sm : ∀ a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ bx r.1 r.2 a b))
    (hσx_sm : ∀ j a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ σx j r.1 r.2 a b))
    (hHxx_sm : ∀ a b, StronglyMeasurable[ℱ.predictable] (fun r : ℝ≥0 × Ω ↦ Hxx r.1 r.2 a b))
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (hHxx_mem : ∀ a b, MemLp (fun r : ℝ≥0 × Ω ↦ Hxx r.1 r.2 a b) 2 (trimMeasureT (μ := μ) T ℱ))
    (hgxx_sm : ∀ a b, StronglyMeasurable[ℱ T] (fun ω ↦ gxx ω a b))
    (hgxx_mem : ∀ a b, MemLp (fun ω ↦ gxx ω a b) 2 μ)
    (hH_sym : ∀ t ω, (Hxx t ω)ᵀ = Hxx t ω)
    (hg_sym : ∀ ω, (gxx ω)ᵀ = gxx ω)
    {P : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ}
    {Q : Fin (d * d) → Fin m → PredictableL2 μ ℱ T}
    {β : Fin (d * d) → PredictableL2 μ ℱ T}
    {P₀ : Ω → Matrix (Fin d) (Fin d) ℝ}
    (hS : IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx P Q β P₀) :
    (∀ᵐ ω ∂μ, ∀ t ≤ T, (P t ω)ᵀ = P t ω) ∧
      (∀ k j, Q (matTransposePerm d k) j = Q k j) := by
  let τ := matTransposePerm d
  let Pt : ℝ≥0 → Ω → Matrix (Fin d) (Fin d) ℝ := fun t ω ↦ (P t ω)ᵀ
  let Qt : Fin (d * d) → Fin m → PredictableL2 μ ℱ T := fun k j ↦ Q (τ k) j
  let βt : Fin (d * d) → PredictableL2 μ ℱ T := fun k ↦ β (τ k)
  let P₀t : Ω → Matrix (Fin d) (Fin d) ℝ := fun ω ↦ (P₀ ω)ᵀ
  have hSt : IsMultiSecondOrderAdjoint hW T bx σx Hxx gxx Pt Qt βt P₀t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · let _ : MeasurableSpace Ω := ℱ 0
      have heq : (fun ω ↦ matToVec (P₀t ω)) =
          fun ω ↦ (EuclideanSpace.equiv (Fin (d * d)) ℝ).symm fun k ↦ matToVec (P₀ ω) (τ k) := by
        funext ω; ext k; exact matToVec_transpose_apply (P₀ ω) k
      rw [heq]
      exact ((EuclideanSpace.equiv (Fin (d * d)) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun k ↦
          ((PiLp.continuous_apply 2 (fun _ : Fin (d * d) ↦ ℝ) (τ k)).comp_stronglyMeasurable
            hS.Y₀_sm).measurable)).stronglyMeasurable
    · refine multiState_memLp_of_coords ?_ fun k ↦ by
        have := multiState_memLp_coord hS.Y₀_mem (τ k)
        exact this.ae_eq (ae_of_all _ fun ω ↦ (matToVec_transpose_apply (P₀ ω) k).symm)
      have heq : (fun ω ↦ matToVec (P₀t ω)) =
          fun ω ↦ (EuclideanSpace.equiv (Fin (d * d)) ℝ).symm fun k ↦ matToVec (P₀ ω) (τ k) := by
        funext ω; ext k; exact matToVec_transpose_apply (P₀ ω) k
      rw [heq]
      exact ((EuclideanSpace.equiv (Fin (d * d)) ℝ).symm.continuous.measurable.comp
        (Measurable.of_eval fun k ↦
          ((PiLp.continuous_apply 2 (fun _ : Fin (d * d) ↦ ℝ) (τ k)).comp_stronglyMeasurable
            (hS.Y₀_sm.mono (ℱ.le 0))).measurable)).aestronglyMeasurable
    · filter_upwards [hS.eq_process] with ω hω t htT
      ext k
      have hk := congrArg (fun v : MultiState (d * d) ↦ v (τ k)) (hω t htT)
      simpa only [Pt, P₀t, Qt, βt, matToVec_transpose_apply, multiItoProcess, multiDriftProcess,
        multiItoIntegralAt_apply, PiLp.add_apply] using hk
    · filter_upwards [hS.terminal] with ω hω
      ext k
      have hk := congrArg (fun v : MultiState (d * d) ↦ v (τ k)) hω
      have hgk : matToVec (gxx ω) (τ k) = matToVec (gxx ω) k := by
        rw [← matToVec_transpose_apply, hg_sym ω]
      simpa only [Pt, matToVec_transpose_apply, hgk] using hk
    · intro k
      filter_upwards [hS.driver_ae (τ k)] with p hp
      dsimp only [βt, Pt, Qt]
      rw [hp]
      change matToVec (secondOrderAdjointDriverMat bx σx Hxx p.1 p.2
          (vecToMat (matToVec (P p.1 p.2)))
          (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q l j) p))) (τ k) =
        matToVec (secondOrderAdjointDriverMat bx σx Hxx p.1 p.2
          (vecToMat (matToVec (P p.1 p.2)ᵀ))
          (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q (τ l) j) p))) k
      have hq_tr : ∀ j, vecToMat (multiVecOf fun l ↦ ⇑(Q (τ l) j) p) =
          (vecToMat (multiVecOf fun l ↦ ⇑(Q l j) p))ᵀ := fun j ↦ by
        ext a b
        change ⇑(Q (τ (finProdFinEquiv (a, b))) j) p = ⇑(Q (finProdFinEquiv (b, a)) j) p
        have hτ : τ (finProdFinEquiv (a, b)) = finProdFinEquiv (b, a) := by
          dsimp [τ, matTransposePerm]; rw [Equiv.symm_apply_apply]; rfl
        rw [hτ]
      rw [← matToVec_transpose_apply, secondOrderAdjointDriverMat_transpose _ _ _ _ _ (hH_sym _ _)]
      simp_rw [vecToMat_matToVec, hq_tr]
    · intro k
      filter_upwards [hS.driver_ae_prod (τ k)] with p hp
      dsimp only [βt, Pt, Qt]
      rw [hp]
      change matToVec (secondOrderAdjointDriverMat bx σx Hxx p.1 p.2
          (vecToMat (matToVec (P p.1 p.2)))
          (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q l j) p))) (τ k) =
        matToVec (secondOrderAdjointDriverMat bx σx Hxx p.1 p.2
          (vecToMat (matToVec (P p.1 p.2)ᵀ))
          (fun j ↦ vecToMat (multiVecOf fun l ↦ ⇑(Q (τ l) j) p))) k
      have hq_tr : ∀ j, vecToMat (multiVecOf fun l ↦ ⇑(Q (τ l) j) p) =
          (vecToMat (multiVecOf fun l ↦ ⇑(Q l j) p))ᵀ := fun j ↦ by
        ext a b
        change ⇑(Q (τ (finProdFinEquiv (a, b))) j) p = ⇑(Q (finProdFinEquiv (b, a)) j) p
        have hτ : τ (finProdFinEquiv (a, b)) = finProdFinEquiv (b, a) := by
          dsimp [τ, matTransposePerm]; rw [Equiv.symm_apply_apply]; rfl
        rw [hτ]
      rw [← matToVec_transpose_apply, secondOrderAdjointDriverMat_transpose _ _ _ _ _ (hH_sym _ _)]
      simp_rw [vecToMat_matToVec, hq_tr]
  obtain ⟨_, huniq⟩ := existsUnique_multi_second_order_adjoint hW hmrt hbx_sm hσx_sm hHxx_sm
    hbx_bd hσx_bd hHxx_mem hgxx_sm hgxx_mem
  obtain ⟨_, hQeq, _, hPeq⟩ := huniq Pt Qt βt P₀t P Q β P₀ hSt hS
  exact ⟨hPeq, hQeq⟩

/-- **Multidimensional sufficient stochastic maximum principle (`16.17`, [yongzhou1999]).**
For any admissible state perturbation `X` and reference optimal trajectory `X*` with common
initial condition `X₀`, if `(p, q, β, p₀)` satisfies `p_T = ∇g(X*_T)` with `g` convex at `X*_T`,
and the Pontryagin Hamiltonian satisfies the first-order convexity/minimality inequality
`⟪b - b*, p⟫ + ⟨σ - σ*, q⟩_F + (ℓ - ℓ*) ≥ ⟪X - X*, β⟫` a.e., then `J(X*, u*) ≤ J(X, u)`.

Adapted from [yongzhou1999]: differs from Chapter 3, Theorem 5.2 by proving the global
optimality inequality for arbitrary `(d, m)` using `multi_stochastic_duality_identity`. -/
@[main_result, cite yongzhou1999 "Chapter 3, Theorem 5.2 (Sufficient stochastic maximum principle)"
  (relation := adapted)]
theorem multi_sufficient_smp
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {X₀ p₀ : Ω → MultiState d}
    (hp₀_sm : StronglyMeasurable[ℱ 0] p₀)
    (hp₀_mem : MemLp p₀ 2 μ)
    (b b_star β : Fin d → PredictableL2 μ ℱ T)
    (σ σ_star q : Fin d → Fin m → PredictableL2 μ ℱ T)
    (ℓ ℓ_star : ℝ≥0 → Ω → ℝ)
    (g : MultiState d → ℝ) (grad_g : MultiState d → MultiState d)
    (hℓ_int : Integrable (fun p : ℝ≥0 × Ω ↦ ℓ p.1 p.2) ((timeMeasureT T).prod μ))
    (hℓs_int : Integrable (fun p : ℝ≥0 × Ω ↦ ℓ_star p.1 p.2) ((timeMeasureT T).prod μ))
    (hg_int : Integrable (fun ω ↦ g (multiItoProcess hW T X₀ b σ T ω)) μ)
    (hgs_int : Integrable (fun ω ↦ g (multiItoProcess hW T X₀ b_star σ_star T ω)) μ)
    (hTerm : multiItoProcess hW T p₀ (fun a ↦ -β a) q T =ᵐ[μ]
      fun ω ↦ grad_g (multiItoProcess hW T X₀ b_star σ_star T ω))
    (hg_convex : ∀ x y : MultiState d, ⟪x - y, grad_g y⟫ ≤ g x - g y)
    (hHam_min : ∀ᵐ r ∂(timeMeasureT T), ∀ᵐ ω ∂μ,
      let X := multiItoProcess hW T X₀ b σ
      let Xs := multiItoProcess hW T X₀ b_star σ_star
      let p := multiItoProcess hW T p₀ (fun a ↦ -β a) q
      ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ +
        frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
        (ℓ_star r ω - ℓ r ω) ≤
        ⟪Xs r ω - X r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫) :
    (∫ r in Set.Ioc 0 T, (∫ ω, ℓ_star r ω ∂μ) ∂timeMeasure) +
        (∫ ω, g (multiItoProcess hW T X₀ b_star σ_star T ω) ∂μ) ≤
      (∫ r in Set.Ioc 0 T, (∫ ω, ℓ r ω ∂μ) ∂timeMeasure) +
        (∫ ω, g (multiItoProcess hW T X₀ b σ T ω) ∂μ) := by
  let Xs := multiItoProcess hW T X₀ b_star σ_star
  let X := multiItoProcess hW T X₀ b σ
  let p := multiItoProcess hW T p₀ (fun a ↦ -β a) q
  let δX := multiItoProcess hW T (0 : Ω → MultiState d) (fun a ↦ b_star a - b a)
    (fun a j ↦ σ_star a j - σ a j)
  have hdual := multi_stochastic_duality_identity hW (δX₀ := (0 : Ω → MultiState d))
    stronglyMeasurable_const hp₀_sm MemLp.zero hp₀_mem
    (fun a ↦ b_star a - b a) β (fun a j ↦ σ_star a j - σ a j) q
  dsimp only at hdual
  have hδX_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, Xs r ω - X r ω = δX r ω := by
    have hD : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ r ≤ T,
        scalarDriftMod T ℱ (b_star a) r ω - scalarDriftMod T ℱ (b a) r ω =
          scalarDriftMod T ℱ (b_star a - b a) r ω := fun a ↦ by
      have hprod := ae_prod_of_ae_trim
        ((Lp.stronglyMeasurable (b_star a)).sub (Lp.stronglyMeasurable (b a)))
        (Lp.stronglyMeasurable (b_star a - b a)) (Lp.coeFn_sub (b_star a) (b a)).symm
      have hsw := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
          |>.quasiMeasurePreserving.ae hprod)
      filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (b_star a),
        scalarDriftMod_eq_setIntegral_all T ℱ (b a),
        scalarDriftMod_eq_setIntegral_all T ℱ (b_star a - b a),
        memLp_time_slice_of_predictableL2 (b_star a),
        memLp_time_slice_of_predictableL2 (b a), hsw] with ω h1 h2 h3 hm1 hm2 hda r hr
      rw [h1 r hr, h2 r hr, h3 r hr,
        ← integral_sub ((hm1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
          ((hm2.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))
    filter_upwards [ae_all_iff.mpr hD,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
        itoContinuousMod_sub_all hW T j (σ_star a j) (σ a j)] with ω hωD hωM r hr
    ext a
    simp only [Xs, X, δX, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      PiLp.sub_apply, PiLp.add_apply]
    have hda := hωD a r hr
    have hma : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ_star a j) r ω) -
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ a j) r ω) =
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ_star a j - σ a j) r ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hωM a j r hr
    have h0a : (0 : Ω → MultiState d) ω a = 0 := rfl
    rw [h0a, zero_add]; linarith
  have hterm_le : ∫ ω, g (Xs T ω) ∂μ - ∫ ω, g (X T ω) ∂μ ≤ ∫ ω, ⟪δX T ω, p T ω⟫ ∂μ := by
    rw [← integral_sub hgs_int hg_int]
    have h_int_rhs : Integrable (fun ω ↦ ⟪δX T ω, p T ω⟫) μ :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul
          (multiState_memLp_coord (multiItoProcess_memLp hW T MemLp.zero _ _ le_rfl) a)
          (multiState_memLp_coord (multiItoProcess_memLp hW T hp₀_mem _ _ le_rfl) a))
        |>.congr (ae_of_all _ fun ω ↦ by
          dsimp only; rw [PiLp.inner_apply]
          exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
    refine integral_mono_ae (hgs_int.sub hg_int) h_int_rhs ?_
    filter_upwards [hδX_eq, hTerm] with ω hδ hpt
    rw [← hδ T le_rfl]
    dsimp only [p]
    rw [hpt]
    have hcx := hg_convex (X T ω) (Xs T ω)
    rw [show X T ω - Xs T ω = -(Xs T ω - X T ω) by abel, inner_neg_left] at hcx
    dsimp only [Xs, X] at hcx ⊢
    linarith
  have h0_zero : ∫ ω, ⟪(0 : Ω → MultiState d) ω, p₀ ω⟫ ∂μ = 0 := by simp
  rw [h0_zero, sub_zero] at hdual
  let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc 0 T)
  have h_duality_int : Integrable (fun p' : ℝ≥0 × Ω ↦
      ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) p', p p'.1 p'.2⟫ -
      ⟪δX p'.1 p'.2, multiVecOf fun a ↦ ⇑(β a) p'⟫ +
      frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) p') (fun a j ↦ ⇑(q a j) p')) (μr.prod μ) := by
    have h1 : Integrable (fun p' : ℝ≥0 × Ω ↦
        ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) p', p p'.1 p'.2⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul
          ((predictableL2_memLp_prod (b_star a - b a)).mono_measure le_rfl)
          (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl hp₀_sm hp₀_mem
            (fun a ↦ -β a) q a)).congr (ae_of_all _ fun p' ↦ by
              change ∑ a : Fin d, ⇑(b_star a - b a) p' * p p'.1 p'.2 a =
                ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) p', p p'.1 p'.2⟫
              rw [PiLp.inner_apply]
              exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have h2 : Integrable (fun p' : ℝ≥0 × Ω ↦
        ⟪δX p'.1 p'.2, multiVecOf fun a ↦ ⇑(β a) p'⟫) (μr.prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        memLp_int_mul
          (multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
            stronglyMeasurable_const MemLp.zero _ _ a)
          (predictableL2_memLp_prod (β a))).congr (ae_of_all _ fun p' ↦ by
            change ∑ a : Fin d, δX p'.1 p'.2 a * ⇑(β a) p' =
              ⟪δX p'.1 p'.2, multiVecOf fun a ↦ ⇑(β a) p'⟫
            rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
    have h3 : Integrable (fun p' : ℝ≥0 × Ω ↦
        frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) p') (fun a j ↦ ⇑(q a j) p')) (μr.prod μ) :=
      integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun j _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (σ_star a j - σ a j) (q a j)
    exact (h1.sub h2).add h3
  have h_run_nonpos : ∫ r in Set.Ioc 0 T,
      (∫ ω, (⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ -
          ⟪δX r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ +
          frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω))) +
        (ℓ_star r ω - ℓ r ω) ∂μ) ∂timeMeasure ≤ 0 := by
    refine integral_nonpos_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc, hHam_min, h_duality_int.prod_right_ae,
      (hℓs_int.sub hℓ_int).prod_right_ae] with r hr hhm hdi hli
    refine integral_nonpos_of_ae ?_
    filter_upwards [hhm, hδX_eq] with ω hω hδ
    rw [← hδ r hr.2]
    have hω' : ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ +
        frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) +
        (ℓ_star r ω - ℓ r ω) ≤
        ⟪Xs r ω - X r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ := hω
    change _ ≤ (0 : ℝ)
    linarith [hω']
  have h_split : ∫ r in Set.Ioc 0 T,
      (∫ ω, (⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ -
          ⟪δX r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ +
          frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω))) +
        (ℓ_star r ω - ℓ r ω) ∂μ) ∂timeMeasure =
      (∫ r in Set.Ioc 0 T, (∫ ω, ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ -
          ⟪δX r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ +
          frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) ∂μ)
        ∂timeMeasure) +
      ((∫ r in Set.Ioc 0 T, (∫ ω, ℓ_star r ω ∂μ) ∂timeMeasure) -
       (∫ r in Set.Ioc 0 T, (∫ ω, ℓ r ω ∂μ) ∂timeMeasure)) := by
    have hℓs_r : Integrable (fun r ↦ ∫ ω, ℓ_star r ω ∂μ) μr := hℓs_int.integral_prod_left
    have hℓ_r : Integrable (fun r ↦ ∫ ω, ℓ r ω ∂μ) μr := hℓ_int.integral_prod_left
    have hd_r : Integrable (fun r ↦ ∫ ω, ⟪multiVecOf fun a ↦ ⇑(b_star a - b a) (r, ω), p r ω⟫ -
        ⟪δX r ω, multiVecOf fun a ↦ ⇑(β a) (r, ω)⟫ +
        frobInner (fun a j ↦ ⇑(σ_star a j - σ a j) (r, ω)) (fun a j ↦ ⇑(q a j) (r, ω)) ∂μ) μr :=
      h_duality_int.integral_prod_left
    have hsub_r : Integrable (fun r ↦ (∫ ω, ℓ_star r ω ∂μ) - ∫ ω, ℓ r ω ∂μ) μr := hℓs_r.sub hℓ_r
    rw [← integral_sub hℓs_r hℓ_r]
    change ∫ r, _ ∂μr = (∫ r, _ ∂μr) + ∫ r, _ ∂μr
    rw [← int_add_pt hd_r hsub_r]
    refine integral_congr_ae ?_
    filter_upwards [h_duality_int.prod_right_ae, hℓs_int.prod_right_ae, hℓ_int.prod_right_ae]
      with r h1 h2 h3
    have h23 : Integrable (fun y ↦ ℓ_star r y - ℓ r y) μ := h2.sub h3
    change ∫ ω, _ + _ ∂μ = (∫ ω, _ ∂μ) + ((∫ ω, ℓ_star r ω ∂μ) - ∫ ω, ℓ r ω ∂μ)
    rw [int_add_pt h1 h23, integral_sub h2 h3]
  rw [h_split] at h_run_nonpos
  dsimp only [Xs, X, p, δX] at hterm_le h_run_nonpos ⊢
  linarith

end SymmetryAndSufficientSMP

end OptimizationDynamics.OptimalControl.Stochastic.Multidim
