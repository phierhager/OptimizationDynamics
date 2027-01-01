/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ConsistentMasterEquation
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiWienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiFBSDEContinuation
public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiAdjointSMP
public import OptimizationDynamics.OptimalControl.Stochastic.WienerMRT
public import OptimizationDynamics.OptimalControl.Stochastic.FBSDE
public import OptimizationDynamics.OptimalControl.Stochastic.FBSDEContraction
public import OptimizationDynamics.OptimalControl.Stochastic.MaximumPrinciple
import OptimizationDynamics.Meta.Provenance

/-! # Unconditional Master-Equation Characteristic FBSDEs and Stochastic Maximum Principle

This module combines the unconditional 1D and multidimensional Brownian martingale representation
theorems (`hasMartingaleRepresentation_wiener` in `WienerMRT.lean` and `hasMultiMRT_multiWiener`
in `MultiWienerMRT.lean`) with `ConsistentMasterEquation.lean`, `MultiFBSDEContinuation.lean`,
`MultiAdjointSMP.lean`, `FBSDE.lean`, `FBSDEContraction.lean`, and `MaximumPrinciple.lean`.

It removes **every remaining** `HasMartingaleRepresentation` and `HasMultiMRT` hypothesis on
canonical Wiener spaces across the repository:

1. **Consistent Master-Equation Characteristic FBSDE** (`[pengwu1999]`):
   * `consistent_master_fbsde_existsUnique_multiWiener`: global existence and uniqueness for the
     Peng–Wu monotone characteristic FBSDE on canonical `m`-dimensional product Wiener space,
     bridged directly to `consistent_master_fbsde_uniqueness`.
2. **Multidimensional Decoupled FBSDE & Second-Order Peng Adjoint BSDEs**
   (`[pardouxpeng1990]`, `[peng1990]`):
   * `existsUnique_multi_decoupled_fbsde_multiWiener`
   * `existsUnique_multi_second_order_adjoint_multiWiener`
   * `multi_second_order_adjoint_symmetric_multiWiener`
3. **1D Decoupled/Coupled FBSDEs and Bismut–Peng Stochastic Adjoint**
   (`[yongzhou1999]`, `[bismut1978]`):
   * `existsUnique_decoupled_wiener_fbsde_uncond`
   * `existsUnique_coupled_wiener_fbsde_small_horizon_uncond`
   * `existsUnique_coupled_wiener_fbsde_small_horizon_drift_uncond`
   * `existsUnique_stochastic_adjoint_uncond`
   * `lq_stochastic_adjoint_exists_uncond`
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.Probability.Multidim
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.Multidim
open scoped NNReal Matrix

namespace OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional

/-! ### 1. Unconditional Master-Equation Characteristic FBSDE -/

/-- **Unconditional characteristic FBSDE existence and uniqueness for consistent master equations
([pengwu1999], Theorem 2.6).**
On the canonical `m`-fold product Wiener space `(MWPath m, MWFilt m, MWMeas m)`, every Peng–Wu
monotone coupled multidimensional FBSDE `D` admits a globally unique strong predictable `L²`
solution on any finite horizon `T : ℝ≥0`, with **zero `HasMultiMRT` hypothesis**, and any two
solutions agree globally via `consistent_master_fbsde_uniqueness`.
Adapted; differs from [pengwu1999] in formalization scope. -/
@[main_result, cite pengwu1999
  "Theorem 2.6 (Unconditional characteristic FBSDE well-posedness for master equations)"
  (relation := adapted)]
theorem consistent_master_fbsde_existsUnique_multiWiener (m d : ℕ) {T : ℝ≥0}
    (D : MultiFBSDEData (MWFilt m) (MWMeas m) T d m)
    {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {x₀ : MWPath m → MultiState d} (hx₀_sm : StronglyMeasurable[MWFilt m 0] x₀)
    (hx₀_mem : MemLp x₀ 2 (MWMeas m)) :
    (∃ X Y Z bP fP σP Y₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X Y Z bP fP σP Y₀) ∧
    ∀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀,
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀ →
      IsMultiCoupledFBSDESolution (isOrthogonalFilteredBrownian_multiWiener m)
        T D.b D.f D.σ D.g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀ →
      (∀ a j, Z₁ a j = Z₂ a j) ∧
        (∀ a, b₁P a = b₂P a) ∧ (∀ a, f₁P a = f₂P a) ∧ (∀ a j, σ₁P a j = σ₂P a j) ∧
        (Y₁₀ =ᵐ[MWMeas m] Y₂₀) ∧
        (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧
        (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  ⟨(existsUnique_multi_coupled_fbsde_monotone_multiWiener m d D hM hx₀_sm hx₀_mem).1,
   fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hS₁ hS₂ ↦
     ConsistentMasterEquation.consistent_master_fbsde_uniqueness
       (isOrthogonalFilteredBrownian_multiWiener m) D hM hx₀_sm hx₀_mem hS₁ hS₂⟩

/-! ### 2. Unconditional Multidimensional Decoupled FBSDE & Peng Second-Order Adjoint -/

/-- **Unconditional multidimensional decoupled FBSDE well-posedness ([pardouxpeng1990]).**
Discharges `HasMultiMRT` from `existsUnique_multi_decoupled_fbsde` on canonical `m`-D Wiener
space. Adapted; differs from [pardouxpeng1990] in formalization scope. -/
@[main_result, cite pardouxpeng1990 "Theorem 3.1 (Decoupled FBSDE specialization)"
  (relation := adapted)]
theorem existsUnique_multi_decoupled_fbsde_multiWiener (m d : ℕ) {T Lx Ly Lz : ℝ≥0}
    {f : ℝ≥0 → MWPath m → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d}
    {g : MWPath m → MultiState d → MultiState d}
    {X : ℝ≥0 → MWPath m → MultiState d}
    (hX_sp : IsStronglyPredictable (MWFilt m) X)
    (hX_mem : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × MWPath m ↦ X p.1 p.2 a) 2
      (trimMeasureT (μ := MWMeas m) T (MWFilt m)))
    (hXT_sm : StronglyMeasurable[MWFilt m T] (X T))
    (hXT_mem : MemLp (X T) 2 (MWMeas m))
    (hf_sm : ∀ x y z, StronglyMeasurable[(MWFilt m).predictable]
      (fun p : ℝ≥0 × MWPath m ↦ f p.1 p.2 x y z))
    (hf_lip : ∀ s ω x₁ x₂ y₁ y₂ z₁ z₂,
      ‖f s ω x₁ y₁ z₁ - f s ω x₂ y₂ z₂‖ ≤
        (Lx : ℝ) * ‖x₁ - x₂‖ + (Ly : ℝ) * ‖y₁ - y₂‖ +
          (Lz : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))
    (hf0 : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × MWPath m ↦ f p.1 p.2 0 0 0 a) 2
      (trimMeasureT (μ := MWMeas m) T (MWFilt m)))
    (hg_sm : ∀ x, StronglyMeasurable[MWFilt m T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω x₁ x₂, ‖g ω x₁ - g ω x₂‖ ≤ (Lx : ℝ) * ‖x₁ - x₂‖)
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 (MWMeas m)) :
    let fX : ℝ≥0 → MWPath m → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
      fun s ω y z ↦ f s ω (X s ω) y z
    let ξX : MWPath m → MultiState d := fun ω ↦ g ω (X T ω)
    (∃ Y Z β Y₀,
        IsMultiBSDESolution (isOrthogonalFilteredBrownian_multiWiener m) T fX ξX Y Z β Y₀ ∧
        IsStronglyPredictable (MWFilt m) Y) ∧
      ∀ Y₁ Z₁ β₁ Y₁₀ Y₂ Z₂ β₂ Y₂₀,
        IsMultiBSDESolution (isOrthogonalFilteredBrownian_multiWiener m) T fX ξX Y₁ Z₁ β₁ Y₁₀ →
        IsMultiBSDESolution (isOrthogonalFilteredBrownian_multiWiener m) T fX ξX Y₂ Z₂ β₂ Y₂₀ →
        (Y₁₀ =ᵐ[MWMeas m] Y₂₀) ∧ (∀ a j, Z₁ a j = Z₂ a j) ∧ (∀ a, β₁ a = β₂ a) ∧
          (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  existsUnique_multi_decoupled_fbsde (isOrthogonalFilteredBrownian_multiWiener m)
    (hasMultiMRT_multiWiener m d T)
    hX_sp hX_mem hXT_sm hXT_mem hf_sm hf_lip hf0 hg_sm hg_lip hg0

/-- **Unconditional multidimensional second-order Peng adjoint BSDE existence and uniqueness
([peng1990], Theorem 2).** Discharges `HasMultiMRT (d := d * d)` on canonical `m`-D Wiener
space. Adapted; differs from [peng1990] in formalization scope. -/
@[main_result, cite peng1990 "Theorem 2, Second-order adjoint BSDE (general SMP)"
  (relation := adapted)]
theorem existsUnique_multi_second_order_adjoint_multiWiener (m d : ℕ) {T : ℝ≥0}
    {bx : ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {gxx : MWPath m → Matrix (Fin d) (Fin d) ℝ}
    (hbx_sm : ∀ a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ bx r.1 r.2 a b))
    (hσx_sm : ∀ j a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ σx j r.1 r.2 a b))
    (hHxx_sm : ∀ a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ Hxx r.1 r.2 a b))
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (hHxx_mem : ∀ a b, MemLp (fun r : ℝ≥0 × MWPath m ↦ Hxx r.1 r.2 a b) 2
      (trimMeasureT (μ := MWMeas m) T (MWFilt m)))
    (hgxx_sm : ∀ a b, StronglyMeasurable[MWFilt m T] (fun ω ↦ gxx ω a b))
    (hgxx_mem : ∀ a b, MemLp (fun ω ↦ gxx ω a b) 2 (MWMeas m)) :
    (∃ P Q β P₀,
        IsMultiSecondOrderAdjoint (isOrthogonalFilteredBrownian_multiWiener m)
          T bx σx Hxx gxx P Q β P₀ ∧
        IsStronglyPredictable (MWFilt m) (fun t ω ↦ matToVec (P t ω))) ∧
      ∀ P₁ Q₁ β₁ P₁₀ P₂ Q₂ β₂ P₂₀,
        IsMultiSecondOrderAdjoint (isOrthogonalFilteredBrownian_multiWiener m)
          T bx σx Hxx gxx P₁ Q₁ β₁ P₁₀ →
        IsMultiSecondOrderAdjoint (isOrthogonalFilteredBrownian_multiWiener m)
          T bx σx Hxx gxx P₂ Q₂ β₂ P₂₀ →
        ((fun ω ↦ matToVec (P₁₀ ω)) =ᵐ[MWMeas m] fun ω ↦ matToVec (P₂₀ ω)) ∧
          (∀ k j, Q₁ k j = Q₂ k j) ∧ (∀ k, β₁ k = β₂ k) ∧
          (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, P₁ t ω = P₂ t ω) :=
  existsUnique_multi_second_order_adjoint (isOrthogonalFilteredBrownian_multiWiener m)
    (hasMultiMRT_multiWiener m (d * d) T)
    hbx_sm hσx_sm hHxx_sm hbx_bd hσx_bd hHxx_mem hgxx_sm hgxx_mem

/-- **Unconditional symmetry of the second-order Peng adjoint BSDE ([peng1990], Theorem 2).**
Discharges `HasMultiMRT (d := d * d)` on canonical `m`-D Wiener space.
Adapted; differs from [peng1990] in formalization scope. -/
@[main_result, cite peng1990 "Theorem 2, Second-order adjoint BSDE (general SMP)"
  (relation := adapted)]
theorem multi_second_order_adjoint_symmetric_multiWiener (m d : ℕ) {T : ℝ≥0}
    {bx : ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {σx : Fin m → ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {Hxx : ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {gxx : MWPath m → Matrix (Fin d) (Fin d) ℝ}
    (hbx_sm : ∀ a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ bx r.1 r.2 a b))
    (hσx_sm : ∀ j a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ σx j r.1 r.2 a b))
    (hHxx_sm : ∀ a b, StronglyMeasurable[(MWFilt m).predictable]
      (fun r : ℝ≥0 × MWPath m ↦ Hxx r.1 r.2 a b))
    {M : ℝ≥0}
    (hbx_bd : ∀ t ω, matFrobSq (bx t ω) ≤ (M : ℝ) ^ 2)
    (hσx_bd : ∀ j t ω, matFrobSq (σx j t ω) ≤ (M : ℝ) ^ 2)
    (hHxx_mem : ∀ a b, MemLp (fun r : ℝ≥0 × MWPath m ↦ Hxx r.1 r.2 a b) 2
      (trimMeasureT (μ := MWMeas m) T (MWFilt m)))
    (hgxx_sm : ∀ a b, StronglyMeasurable[MWFilt m T] (fun ω ↦ gxx ω a b))
    (hgxx_mem : ∀ a b, MemLp (fun ω ↦ gxx ω a b) 2 (MWMeas m))
    (hH_sym : ∀ t ω, (Hxx t ω)ᵀ = Hxx t ω)
    (hg_sym : ∀ ω, (gxx ω)ᵀ = gxx ω)
    {P : ℝ≥0 → MWPath m → Matrix (Fin d) (Fin d) ℝ}
    {Q : Fin (d * d) → Fin m → PredictableL2 (MWMeas m) (MWFilt m) T}
    {β : Fin (d * d) → PredictableL2 (MWMeas m) (MWFilt m) T}
    {P₀ : MWPath m → Matrix (Fin d) (Fin d) ℝ}
    (hS : IsMultiSecondOrderAdjoint (isOrthogonalFilteredBrownian_multiWiener m)
      T bx σx Hxx gxx P Q β P₀) :
    (∀ᵐ ω ∂(MWMeas m), ∀ t ≤ T, (P t ω)ᵀ = P t ω) ∧
      (∀ k j, Q (matTransposePerm d k) j = Q k j) :=
  multi_second_order_adjoint_symmetric (isOrthogonalFilteredBrownian_multiWiener m)
    (hasMultiMRT_multiWiener m (d * d) T)
    hbx_sm hσx_sm hHxx_sm hbx_bd hσx_bd hHxx_mem hgxx_sm hgxx_mem hH_sym hg_sym hS

/-! ### 3. Unconditional 1D Wiener FBSDEs and Stochastic Maximum Principle Adjoint -/

/-- **Unconditional 1D decoupled Wiener FBSDE well-posedness ([yongzhou1999]).**
Adapted; differs from [yongzhou1999] in formalization scope. -/
@[main_result, cite yongzhou1999 "Chapter 7, Section 3, Decoupled FBSDE well-posedness"
  (relation := adapted)]
theorem existsUnique_decoupled_wiener_fbsde_uncond {T Lb Lσ Lfx Lfy Lfz Lg : ℝ≥0}
    (b σ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hb_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ b z.1 z.2 x))
    (hσ_meas : ∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun z ↦ σ z.1 z.2 x))
    (hb_lip : ∀ t ω, LipschitzWith Lb (b t ω))
    (hσ_lip : ∀ t ω, LipschitzWith Lσ (σ t ω))
    (hb0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b z.1 z.2 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (hσ0 : MemLp (fun z : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ z.1 z.2 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ)
    (hf_meas : ∀ x y z, StronglyMeasurable[wienerFiltration.predictable]
      (fun p ↦ f p.1 p.2 x y z))
    (hf_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
      |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
        (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|)
    (hf0 : MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
      (trimMeasureT (μ := wienerMeasure) T wienerFiltration))
    (g : C(ℝ≥0, ℝ) → ℝ → ℝ)
    (hg_meas : ∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x))
    (hg_lip : ∀ ω, LipschitzWith Lg (g ω))
    (hg0 : MemLp (fun ω ↦ g ω 0) 2 wienerMeasure)
    (x₀ : ℝ) :
    let b' := fun t ω x (_ _ : ℝ) ↦ b t ω x
    let σ' := fun t ω x (_ _ : ℝ) ↦ σ t ω x
    (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b' σ' f g x₀ X H Y Z β Y₀) ∧
      ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
        IsCoupledWienerFBSDESolution T b' σ' f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
        IsCoupledWienerFBSDESolution T b' σ' f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
          (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
          (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) :=
  existsUnique_decoupled_wiener_fbsde (hasMartingaleRepresentation_wiener T)
    b σ hb_meas hσ_meas hb_lip hσ_lip hb0 hσ0 f hf_meas hf_lip hf0 g hg_meas hg_lip hg0 x₀

/-- **Unconditional 1D coupled Wiener FBSDE small-horizon well-posedness ([yongzhou1999]).**
Adapted; differs from [yongzhou1999] in formalization scope. -/
@[main_result, cite yongzhou1999
  "Chapter 8, Theorem 2.1, Small-horizon existence and uniqueness of coupled FBSDEs"
  (relation := adapted)]
theorem existsUnique_coupled_wiener_fbsde_small_horizon_uncond
    (Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg : ℝ≥0)
    (h_coupling : 4 * Real.exp 1 * (Lg : ℝ) ^ 2 * max ((Lσy : ℝ) ^ 2) ((Lσz : ℝ) ^ 2) < 1 / 16) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ (T : ℝ≥0), T ≤ T₀ →
      ∀ (b σ f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ),
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ σ p.1 p.2 x y z)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 x y z)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
          (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |σ t ω x₁ y₁ z₁ - σ t ω x₂ y₂ z₂| ≤
          (Lσx : ℝ) * |x₁ - x₂| + (Lσy : ℝ) * |y₁ - y₂| + (Lσz : ℝ) * |z₁ - z₂|) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
          (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ p.1 p.2 0 0 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        ∀ (g : C(ℝ≥0, ℝ) → ℝ → ℝ),
          (∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x)) →
          (∀ ω, LipschitzWith Lg (g ω)) →
          MemLp (fun ω ↦ g ω 0) 2 wienerMeasure →
          ∀ (x₀ : ℝ),
            (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ f g x₀ X H Y Z β Y₀) ∧
            ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
              IsCoupledWienerFBSDESolution T b σ f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
              (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
                (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
                (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  obtain ⟨T₀, hT₀, hmain⟩ := existsUnique_coupled_wiener_fbsde_small_horizon
    Lbx Lby Lbz Lσx Lσy Lσz Lfx Lfy Lfz Lg h_coupling
  exact ⟨T₀, hT₀, fun T hT ↦ hmain T hT (hasMartingaleRepresentation_wiener T)⟩

/-- **Unconditional drift-coupled 1D Wiener FBSDE small-horizon well-posedness
([yongzhou1999]).** -/
theorem existsUnique_coupled_wiener_fbsde_small_horizon_drift_uncond
    (Lbx Lby Lbz Lσx Lfx Lfy Lfz Lg : ℝ≥0) :
    ∃ T₀ : ℝ≥0, 0 < T₀ ∧ ∀ (T : ℝ≥0), T ≤ T₀ →
      ∀ (b f : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ → ℝ → ℝ) (σ : ℝ≥0 → C(ℝ≥0, ℝ) → ℝ → ℝ),
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ b p.1 p.2 x y z)) →
        (∀ x, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ σ p.1 p.2 x)) →
        (∀ x y z, StronglyMeasurable[wienerFiltration.predictable] (fun p ↦ f p.1 p.2 x y z)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂| ≤
          (Lbx : ℝ) * |x₁ - x₂| + (Lby : ℝ) * |y₁ - y₂| + (Lbz : ℝ) * |z₁ - z₂|) →
        (∀ t ω, LipschitzWith Lσx (σ t ω)) →
        (∀ t ω x₁ x₂ y₁ y₂ z₁ z₂, |f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂| ≤
          (Lfx : ℝ) * |x₁ - x₂| + (Lfy : ℝ) * |y₁ - y₂| + (Lfz : ℝ) * |z₁ - z₂|) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ b p.1 p.2 0 0 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ σ p.1 p.2 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        MemLp (fun p : ℝ≥0 × C(ℝ≥0, ℝ) ↦ f p.1 p.2 0 0 0) 2
          (trimMeasureT (μ := wienerMeasure) T wienerFiltration) →
        ∀ (g : C(ℝ≥0, ℝ) → ℝ → ℝ),
          (∀ x, StronglyMeasurable[wienerFiltration T] (fun ω ↦ g ω x)) →
          (∀ ω, LipschitzWith Lg (g ω)) →
          MemLp (fun ω ↦ g ω 0) 2 wienerMeasure →
          ∀ (x₀ : ℝ),
            let σ' := fun t ω x (_ _ : ℝ) ↦ σ t ω x
            (∃ X H Y Z β Y₀, IsCoupledWienerFBSDESolution T b σ' f g x₀ X H Y Z β Y₀) ∧
            ∀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀,
              IsCoupledWienerFBSDESolution T b σ' f g x₀ X₁ H₁ Y₁ Z₁ β₁ Y₁₀ →
              IsCoupledWienerFBSDESolution T b σ' f g x₀ X₂ H₂ Y₂ Z₂ β₂ Y₂₀ →
              (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, X₁ t ω = X₂ t ω) ∧ H₁ = H₂ ∧
                (∀ᵐ ω ∂wienerMeasure, Y₁₀ ω = Y₂₀ ω) ∧ Z₁ = Z₂ ∧ β₁ = β₂ ∧
                (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, Y₁ t ω = Y₂ t ω) := by
  obtain ⟨T₀, hT₀, hmain⟩ := existsUnique_coupled_wiener_fbsde_small_horizon_drift
    Lbx Lby Lbz Lσx Lfx Lfy Lfz Lg
  exact ⟨T₀, hT₀, fun T hT ↦ hmain T hT (hasMartingaleRepresentation_wiener T)⟩

/-- **Unconditional 1D Bismut–Peng stochastic adjoint BSDE well-posedness ([bismut1978]).**
Adapted; differs from [bismut1978] in formalization scope. -/
@[main_result, cite bismut1978 "Section 4, Linear adjoint BSDE well-posedness"
  (relation := adapted)]
theorem existsUnique_stochastic_adjoint_uncond {T Cb_x Cσ_x : ℝ≥0} {Cℓ_x Cg_x Cb : ℝ}
    {U_set : Set ℝ} {P : StochasticControlProblem T U_set}
    (b_x σ_x ℓ_x : ℝ → ℝ → ℝ) (g_x : ℝ → ℝ)
    (hbx_cont : Continuous (Function.uncurry b_x))
    (hσx_cont : Continuous (Function.uncurry σ_x))
    (hℓx_cont : Continuous (Function.uncurry ℓ_x))
    (hgx_cont : Continuous g_x)
    (hbx_bd : ∀ x u, |b_x x u| ≤ (Cb_x : ℝ))
    (hσx_bd : ∀ x u, |σ_x x u| ≤ (Cσ_x : ℝ))
    (hℓx_gr : ∀ x u, |ℓ_x x u| ≤ Cℓ_x * (1 + |x| + |u|))
    (hgx_gr : ∀ x, |g_x x| ≤ Cg_x * (1 + |x|))
    (hb_cont : Continuous (Function.uncurry P.drift))
    (hb_gr : ∀ x u, |P.drift x u| ≤ Cb * (1 + |x| + |u|))
    (sys : StrongControlledSystem P) :
    (∃ p q β p₀, IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p q β p₀ ∧
      IsStronglyPredictable wienerFiltration p) ∧
    ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
      IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p₁ q₁ β₁ p₁₀ →
      IsStochasticAdjointSolution P b_x σ_x ℓ_x g_x sys p₂ q₂ β₂ p₂₀ →
      (∀ᵐ ω ∂wienerMeasure, p₁₀ ω = p₂₀ ω) ∧ q₁ = q₂ ∧ β₁ = β₂ ∧
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, p₁ t ω = p₂ t ω) :=
  existsUnique_stochastic_adjoint (hasMartingaleRepresentation_wiener T)
    b_x σ_x ℓ_x g_x hbx_cont hσx_cont hℓx_cont hgx_cont
    hbx_bd hσx_bd hℓx_gr hgx_gr hb_cont hb_gr sys

/-- **Unconditional LQ stochastic adjoint BSDE existence and uniqueness.** -/
theorem lq_stochastic_adjoint_exists_uncond {T : ℝ≥0}
    (A B C D : ℝ) (Q R G : ℝ≥0) (x₀ : ℝ)
    (sys : StrongControlledSystem
      (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
        fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
        fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)) :
    (∃ p q β p₀, IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C) (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x)
        sys p q β p₀ ∧ IsStronglyPredictable wienerFiltration p) ∧
    ∀ p₁ q₁ β₁ p₁₀ p₂ q₂ β₂ p₂₀,
      IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C)
        (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x) sys p₁ q₁ β₁ p₁₀ →
      IsStochasticAdjointSolution
        (⟨fun x u ↦ A * x + B * u, fun x u ↦ C * x + D * u,
          fun x u ↦ 1 / 2 * ((Q : ℝ) * x ^ 2 + (R : ℝ) * u ^ 2),
          fun x ↦ 1 / 2 * ((G : ℝ) * x ^ 2), x₀⟩ : StochasticControlProblem T Set.univ)
        (fun _ _ ↦ A) (fun _ _ ↦ C)
        (fun x _ ↦ (Q : ℝ) * x) (fun x ↦ (G : ℝ) * x) sys p₂ q₂ β₂ p₂₀ →
      (∀ᵐ ω ∂wienerMeasure, p₁₀ ω = p₂₀ ω) ∧ q₁ = q₂ ∧ β₁ = β₂ ∧
        (∀ᵐ ω ∂wienerMeasure, ∀ t ≤ T, p₁ t ω = p₂ t ω) :=
  lq_stochastic_adjoint_exists (hasMartingaleRepresentation_wiener T) A B C D Q R G x₀ sys

end OptimizationDynamics.Game.MeanField.MasterFBSDEUnconditional
