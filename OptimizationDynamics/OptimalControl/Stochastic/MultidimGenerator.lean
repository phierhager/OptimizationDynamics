/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.Multidim.LyapunovFokkerPlanck
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional Controlled Diffusion and Lévy–Itô Jump Generators (`16.10`)

Lifts the scalar controlled generator of `GeneratorHJB.lean` to **multidimensional controlled
diffusions** on `MultiState d = EuclideanSpace ℝ (Fin d)` driven by `m`-dimensional orthogonal
Brownian systems `W : Fin m → ℝ≥0 → Ω → ℝ` over arbitrary filtered probability spaces
`(Ω, mΩ, ℱ, μ)`, arbitrary `ℱ₀`-measurable `L²` initial data `X₀`, and arbitrary control
spaces `U`, plus **compensated Lévy–Itô jump-measure integral generator extensions**:

* `multiControlledGenerator` and `multiControlledGenerator_eq_trace`:
  `L^a F(t, x) = ∂_t F + D_x F(b(t, x, a)) + (1 / 2) Tr(D²F(t, x) (σ(t, x, a) σ(t, x, a)ᵀ))`.
* `controlledMultiSDEData`: constructs a `NonautonomousMultiSDEData ℱ μ d m` from any predictable
  control process `u : ℝ≥0 → Ω → U` and uniformly spatial-Lipschitz controlled
  coefficients.
* `controlled_multi_dynkin_trace`: multidimensional controlled Dynkin expectation formula in
  covariance-Hessian trace form (`[flemingrishel1975]`).
* `controlled_multi_dynkin_stopped`: stopped multidimensional controlled Dynkin formula at
  arbitrary bounded stopping times `min T (τ ω)`.
* `controlled_multi_martingale_zero`: stationary/elliptic compensated martingale-problem
  identity `𝔼[V(X_t) - V(X₀) - ∫₀ᵗ L^{u_s} V(X_s) ds] = 0`.
* `levyJumpGenerator`, `controlledPIDEGenerator`, `levy_jump_generator_integrable`, and
  `levyJumpGenerator_mono_touching_below`: compensated Lévy–Itô nonlocal jump operator, exact
  integrability under `∫ min(‖γ(z)‖², ‖γ(z)‖) dν < ∞`, and maximum-principle
  positivity at global minima (degenerate ellipticity for jump-diffusion PIDEs).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonStopping
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section ControlledMultiGenerator

variable {Ω U : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- The `d × m` controlled diffusion matrix `σ(t, x, a)_{r, j}`. -/
def multiDiffMat (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (t : ℝ) (x : MultiState d) (a : U) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun r j ↦ σ t x a j r

/-- Pointwise multidimensional controlled second-order diffusion generator (`16.10`) in
covariance-Hessian trace form:
`L^a F(t, x) = ∂_t F(t, x) + D_x F(t, x)(b(t, x, a)) + (1/2) Tr(D²F(t, x) (σ σᵀ))`. -/
def multiControlledGenerator
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (F : MultiItoSmoothData d) (t : ℝ) (x : MultiState d) (a : U) : ℝ :=
  F.ft t x + F.fx t x (b t x a) +
    (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix t x *
      (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ))

/-- Elliptic (time-independent) multidimensional controlled diffusion generator
`L^a V(x) = ⟪∇V(x), b(x, a)⟫ + (1/2) Tr(D²V(x) (σ(x, a) σ(x, a)ᵀ))`. -/
def multiEllipticGenerator
    (b : MultiState d → U → MultiState d)
    (σ : MultiState d → U → Fin m → MultiState d)
    (gradV : MultiState d → MultiState d)
    (hessV : MultiState d → Matrix (Fin d) (Fin d) ℝ)
    (x : MultiState d) (a : U) : ℝ :=
  ⟪gradV x, b x a⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace (hessV x *
      ((Matrix.of fun r j ↦ σ x a j r) * (Matrix.of fun r j ↦ σ x a j r)ᵀ))

/-- Construct `NonautonomousMultiSDEData` from a strongly predictable control
`u : ℝ≥0 → Ω → U` and controlled coefficients `(b, σ)` that are uniformly spatial-Lipschitz
in `x` and satisfy `L²` integrability at `x = 0` along `u`. -/
def controlledMultiSDEData
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (Lb Lσ : ℝ≥0)
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_pred : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
      StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ b (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2)))
    (hσ_pred : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
      ∀ j : Fin m, StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ σ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2) j))
    (hb0 : ∀ T : ℝ≥0,
      MemLp (fun z : ℝ≥0 × Ω ↦ b (z.1 : ℝ) 0 (u z.1 z.2)) 2
        (trimMeasureT (μ := μ) T ℱ))
    (hσ0 : ∀ T : ℝ≥0, ∀ j : Fin m,
      MemLp (fun z : ℝ≥0 × Ω ↦ σ (z.1 : ℝ) 0 (u z.1 z.2) j) 2
        (trimMeasureT (μ := μ) T ℱ)) :
    NonautonomousMultiSDEData ℱ μ d m where
  drift t ω x := b (t : ℝ) x (u t ω)
  diff t ω x j := σ (t : ℝ) x (u t ω) j
  driftLip := Lb
  diffLip := Lσ
  drift_lipschitz t ω := hb_lip (t : ℝ) (u t ω)
  diff_lipschitz t ω j := hσ_lip (t : ℝ) (u t ω) j
  drift_predictable hX := hb_pred hX
  diff_predictable hX j := hσ_pred hX j
  drift_zero_memLp T := hb0 T
  diff_zero_memLp T j := hσ0 T j

omit [IsProbabilityMeasure μ] in
/-- Private algebraic helper equating `NonautonomousMultiSDEData.generator` with
`multiControlledGenerator` in covariance-Hessian trace form. -/
private lemma multiGenerator_eq_multiControlledGenerator
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    (F : MultiItoSmoothData d) (s : ℝ≥0) (ω : Ω) (x : MultiState d) :
    S.generator F s ω x = multiControlledGenerator b σ F (s : ℝ) x (u s ω) := by
  have hsum_basis : ∀ v : MultiState d, ∑ a : Fin d, v a • basisVec d a = v := fun v ↦ by
    ext r
    have h_app : ∀ sf : Finset (Fin d),
        (∑ a ∈ sf, v a • basisVec d a) r =
          ∑ a ∈ sf, (v a • basisVec d a) r := fun sf ↦ by
      induction sf using Finset.induction_on with
      | empty => simp
      | @insert a sf ha ih => simp [Finset.sum_insert ha, ih]
    change (∑ a : Fin d, v a • basisVec d a) r = v r
    rw [h_app]; simp [basisVec]
  have hfxx : ∀ v : MultiState d,
      F.fxx (s : ℝ) x v v =
        ∑ r : Fin d, ∑ c : Fin d,
          F.fxx (s : ℝ) x (basisVec d r) (basisVec d c) * v r * v c := fun v ↦ by
    have hlin : ∀ w : MultiState d,
        F.fxx (s : ℝ) x w v =
          ∑ r : Fin d, v r * F.fxx (s : ℝ) x w (basisVec d r) := fun w ↦ by
      conv_lhs => rw [← hsum_basis v]
      rw [map_sum]
      refine Finset.sum_congr rfl fun r _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hlin v]
    have hlin2 : ∀ r : Fin d,
        F.fxx (s : ℝ) x v (basisVec d r) =
          ∑ c : Fin d, v c * F.fxx (s : ℝ) x (basisVec d c) (basisVec d r) := fun r ↦ by
      conv_lhs => rw [← hsum_basis v]
      rw [map_sum, sum_apply]
      refine Finset.sum_congr rfl fun c _ ↦ by rw [map_smul, smul_apply, smul_eq_mul]
    calc ∑ r : Fin d, v r * F.fxx (s : ℝ) x v (basisVec d r)
        = ∑ r : Fin d, ∑ c : Fin d,
            F.fxx (s : ℝ) x (basisVec d c) (basisVec d r) * v c * v r := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [hlin2 r, Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
      _ = ∑ r : Fin d, ∑ c : Fin d,
            F.fxx (s : ℝ) x (basisVec d r) (basisVec d c) * v r * v c := by
          rw [Finset.sum_comm]
  dsimp only [NonautonomousMultiSDEData.generator, multiGenerator, multiControlledGenerator,
    multiDiffMat]
  rw [hS_drift]
  congr 2
  calc ∑ j : Fin m, F.fxx (s : ℝ) x (S.diff s ω x j) (S.diff s ω x j)
      = ∑ j : Fin m, ∑ r : Fin d, ∑ c : Fin d,
          F.fxx (s : ℝ) x (basisVec d r) (basisVec d c) *
            σ (s : ℝ) x (u s ω) j r * σ (s : ℝ) x (u s ω) j c := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [hS_diff]; exact hfxx _
    _ = ∑ r : Fin d, ∑ c : Fin d,
          F.fxx (s : ℝ) x (basisVec d r) (basisVec d c) *
            ∑ j : Fin m, σ (s : ℝ) x (u s ω) j r * σ (s : ℝ) x (u s ω) j c := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ = Matrix.trace (F.hessianMatrix (s : ℝ) x *
          ((Matrix.of fun r j ↦ σ (s : ℝ) x (u s ω) j r) *
            (Matrix.of fun r j ↦ σ (s : ℝ) x (u s ω) j r)ᵀ)) := by
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.of_apply, MultiItoSmoothData.hessianMatrix]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ ?_
        congr 1
        refine Finset.sum_congr rfl fun j _ ↦ by ring

omit [IsProbabilityMeasure μ] in
/-- Equivalence between `NonautonomousMultiSDEData.generator` and `multiControlledGenerator` in
covariance-Hessian trace form. -/
theorem controlledMultiSDEData_generator_eq_trace
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (Lb Lσ : ℝ≥0)
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_pred : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
      StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ b (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2)))
    (hσ_pred : ∀ {X : ℝ≥0 → Ω → MultiState d}, IsStronglyPredictable ℱ X →
      ∀ j : Fin m, StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ σ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2) j))
    (hb0 : ∀ T : ℝ≥0,
      MemLp (fun z : ℝ≥0 × Ω ↦ b (z.1 : ℝ) 0 (u z.1 z.2)) 2
        (trimMeasureT (μ := μ) T ℱ))
    (hσ0 : ∀ T : ℝ≥0, ∀ j : Fin m,
      MemLp (fun z : ℝ≥0 × Ω ↦ σ (z.1 : ℝ) 0 (u z.1 z.2) j) 2
        (trimMeasureT (μ := μ) T ℱ))
    (F : MultiItoSmoothData d) (s : ℝ≥0) (ω : Ω) (x : MultiState d) :
    (controlledMultiSDEData Lb Lσ hb_lip hσ_lip hb_pred hσ_pred hb0 hσ0).generator F s ω x =
      multiControlledGenerator b σ F (s : ℝ) x (u s ω) :=
  multiGenerator_eq_multiControlledGenerator
    (controlledMultiSDEData Lb Lσ hb_lip hσ_lip hb_pred hσ_pred hb0 hσ0)
    (fun _ _ _ ↦ rfl) (fun _ _ _ _ ↦ rfl) F s ω x

/-- **16.10 Multidimensional controlled Dynkin formula (trace form).**
For any `m`-dimensional orthogonal filtered Brownian system `W` on `(Ω, mΩ, ℱ, μ)`, any
`ℱ₀`-measurable `L²` initial state `X₀`, and any controlled SDE solution `(X, bZ, HZ)` driven
by `S : NonautonomousMultiSDEData ℱ μ d m` constructed from a predictable control
`u : ℝ≥0 → Ω → U`,
every `F : MultiItoSmoothData d` satisfies the exact trace-form Dynkin expectation identity on
`[0, t]` (`t ≤ T`). This differs from [flemingrishel1975] (Chapter V) by proving the identity for
general `d`-dimensional states and `m`-dimensional Brownian noise directly from the library's
`L²` multidimensional Itô calculus. -/
@[main_result, cite flemingrishel1975 "Chapter V, Controlled Dynkin formula" (relation := adapted)]
theorem controlled_multi_dynkin_trace
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    (∫ ω, F.f (t : ℝ) (X t ω) ∂μ) = (∫ ω, F.f 0 (X₀ ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        (∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
          ∂timeMeasure := by
  have htr := multi_sde_dynkin_trace hW F hX₀ hX₀_mem hX htT
  rw [htr]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  simp only [multiControlledGenerator, multiDiffMat, hS_drift, hS_diff]

/-- **16.10 Stopped multidimensional controlled Dynkin formula.**
At any bounded stopping time `min T (τ ω)` with `τ` an `ℱ`-stopping time, every
`F : MultiItoSmoothData d` satisfies the stopped Dynkin expectation identity along any
multidimensional controlled SDE solution. This differs from [flemingrishel1975] (Chapter V) by
handling arbitrary `d`-dimensional states, `m`-dimensional noise, and stopping times directly via
`multi_sde_dynkin_stopped`. -/
@[main_result, cite flemingrishel1975 "Chapter V, Stopped Dynkin formula" (relation := adapted)]
theorem controlled_multi_dynkin_stopped
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {τ : Ω → ℝ≥0} (hτ : IsStop ℱ τ) :
    Integrable (fun ω ↦ F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω)) μ ∧
      Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
        S.generator F s ω (X s ω) ∂timeMeasure) μ ∧
      (∫ ω, F.f (min T (τ ω) : ℝ) (X (min T (τ ω)) ω) ∂μ) =
        (∫ ω, F.f 0 (X₀ ω) ∂μ) +
        ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) (min T (τ ω)),
          multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂timeMeasure) ∂μ := by
  obtain ⟨h1, h2, h3⟩ := multi_sde_dynkin_stopped hW F hX₀ hX₀_mem hX hτ
  refine ⟨h1, h2, ?_⟩
  rw [h3]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)
  refine setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
    multiGenerator_eq_multiControlledGenerator S hS_drift hS_diff F s ω (X s ω)

/-- **16.10 Compensated martingale-problem identity for multidimensional controlled diffusions.**
For any `F : MultiItoSmoothData d`, the compensated process
`F(t, X_t) - F(0, X₀) - ∫₀ᵗ L^{u_s} F(s, X_s) ds` has expectation zero at every horizon
`t ≤ T`.
This differs from [flemingrishel1975] (Chapter V) by proving the centered identity directly from
Fubini's theorem and `multi_sde_dynkin`. -/
@[main_result, cite flemingrishel1975 "Chapter V, Martingale problem identity"
  (relation := adapted)]
theorem controlled_multi_martingale_zero
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} (F : MultiItoSmoothData d)
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ) {t : ℝ≥0} (htT : t ≤ T) :
    (∫ ω, (F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω) -
      ∫ s in Set.Ioc (0 : ℝ≥0) t,
        multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂timeMeasure) ∂μ) = 0 := by
  obtain ⟨hFt, hG, hdyn⟩ := multi_sde_dynkin hW F hX₀ hX₀_mem hX htT
  have hF0 : Integrable (fun ω ↦ F.f 0 (X₀ ω)) μ := by
    have hb : ∀ x : MultiState d,
        ‖F.f 0 x‖ ≤ ‖F.f 0 0‖ + F.bound * ‖x‖ := fun x ↦ by
      have hmvt : ‖F.f 0 x - F.f 0 0‖ ≤ F.bound * ‖x - 0‖ :=
        Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ ↦ (F.hasFDerivAt_x 0 y).hasFDerivWithinAt)
          (fun y _ ↦ F.fx_bound 0 y) convex_univ (mem_univ 0) (mem_univ x)
      simp only [sub_zero] at hmvt
      have hle := norm_add_le (F.f 0 0) (F.f 0 x - F.f 0 0)
      rw [add_sub_cancel] at hle
      linarith
    have hX0_int : Integrable (fun ω ↦ ‖X₀ ω‖) μ :=
      (hX₀_mem.integrable one_le_two).norm
    exact ((integrable_const ‖F.f 0 0‖).add (hX0_int.const_mul F.bound)).mono'
      ((Differentiable.continuous fun x ↦ (F.hasFDerivAt_x 0 x).differentiableAt
        ).comp_aestronglyMeasurable hX₀_mem.aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ hb (X₀ ω))
  have hsub :
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)).prod μ ≤ (timeMeasureT T).prod μ :=
    Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right htT) le_rfl) le_rfl
  have hGt := hG.mono_measure hsub
  have hint_gen : Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t,
      S.generator F s ω (X s ω) ∂timeMeasure) μ := hGt.integral_prod_right
  have hcongr_ω : (fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω) -
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂timeMeasure) =
      fun ω ↦ F.f (t : ℝ) (X t ω) - F.f 0 (X₀ ω) -
        ∫ s in Set.Ioc (0 : ℝ≥0) t, S.generator F s ω (X s ω) ∂timeMeasure := by
    ext ω; congr 1
    exact setIntegral_congr_fun measurableSet_Ioc fun s _ ↦
      (multiGenerator_eq_multiControlledGenerator S hS_drift hS_diff F s ω (X s ω)).symm
  rw [hcongr_ω]
  have hsub_all := integral_sub (hFt.sub hF0) hint_gen
  have hsub_12 := integral_sub hFt hF0
  dsimp only [Pi.sub_apply] at hsub_all hsub_12
  rw [hsub_all, hsub_12]
  have hswap := integral_integral_swap (f := fun s ω ↦ S.generator F s ω (X s ω)) hGt
  rw [hswap] at hdyn
  linarith

end ControlledMultiGenerator

section LevyJumpGenerator

variable {U E : Type*} [MeasurableSpace E] {d m : ℕ}

/-- Compensated Lévy–Itô jump-measure integral generator (`16.10`) for a controlled jump-size
map `γ : MultiState d → U → E → MultiState d`, Lévy measure `ν` on `E`, and small-jump
truncation set `S₀ ⊆ E` (typically `{z | ‖z‖ ≤ 1}`):
`J^a V(x) = ∫ z, (V (x + γ x a z) - V x -`
`  S₀.indicator (fun z ↦ ⟪∇V x, γ x a z⟫) z) ∂ν`.
-/
def levyJumpGenerator (ν : Measure E) (S₀ : Set E)
    (γ : MultiState d → U → E → MultiState d)
    (V : MultiState d → ℝ) (gradV : MultiState d → MultiState d)
    (x : MultiState d) (a : U) : ℝ :=
  ∫ z, (V (x + γ x a z) - V x -
    S₀.indicator (fun z ↦ ⟪gradV x, γ x a z⟫_ℝ) z) ∂ν

/-- Full controlled jump-diffusion integro-differential (PIDE) generator (`16.10`):
`L^a_{PIDE} V = L^a_{diff} V + J^a V`. -/
def controlledPIDEGenerator
    (b : MultiState d → U → MultiState d)
    (σ : MultiState d → U → Fin m → MultiState d)
    (ν : Measure E) (S₀ : Set E)
    (γ : MultiState d → U → E → MultiState d)
    (V : MultiState d → ℝ) (gradV : MultiState d → MultiState d)
    (hessV : MultiState d → Matrix (Fin d) (Fin d) ℝ)
    (x : MultiState d) (a : U) : ℝ :=
  multiEllipticGenerator b σ gradV hessV x a +
    levyJumpGenerator ν S₀ γ V gradV x a

/-- **16.10 Exact integrability of the compensated Lévy–Itô jump integral.**
If `V` satisfies the quadratic Taylor bound
`|V(x + h) - V(x) - ⟪∇V(x), h⟫| ≤ C₂ ‖h‖²` on small jumps `S₀`, the Lipschitz bound
`|V(x + h) - V(x)| ≤ C₁ ‖h‖` on large jumps `S₀ᶜ`, `∫ z in S₀, ‖γ x a z‖² dν < ∞`, and
`∫ z in S₀ᶜ, ‖γ x a z‖ dν < ∞`, then the compensated
Lévy–Itô integrand is `ν`-integrable. This differs from [flemingrishel1975] (Chapter V) by
verifying the
integrability on an arbitrary measurable jump space `(E, ν)` with general truncation set `S₀`. -/
@[main_result, cite flemingrishel1975 "Chapter V, Jump-diffusion generator" (relation := adapted)]
theorem levy_jump_generator_integrable
    (ν : Measure E) {S₀ : Set E} (hS₀ : MeasurableSet S₀)
    (γ : MultiState d → U → E → MultiState d)
    (V : MultiState d → ℝ) (gradV : MultiState d → MultiState d)
    (x : MultiState d) (a : U) {C₁ C₂ : ℝ}
    (hV_small : ∀ h : MultiState d,
      |V (x + h) - V x - ⟪gradV x, h⟫_ℝ| ≤ C₂ * ‖h‖ ^ 2)
    (hV_large : ∀ h : MultiState d, |V (x + h) - V x| ≤ C₁ * ‖h‖)
    (hmeas : AEStronglyMeasurable
      (fun z ↦ V (x + γ x a z) - V x -
        S₀.indicator (fun z ↦ ⟪gradV x, γ x a z⟫_ℝ) z) ν)
    (hsmall_int : IntegrableOn (fun z ↦ ‖γ x a z‖ ^ 2) S₀ ν)
    (hlarge_int : IntegrableOn (fun z ↦ ‖γ x a z‖) S₀ᶜ ν) :
    Integrable (fun z ↦ V (x + γ x a z) - V x -
      S₀.indicator (fun z ↦ ⟪gradV x, γ x a z⟫_ℝ) z) ν := by
  let dom : E → ℝ := fun z ↦
    S₀.indicator (fun z ↦ max C₂ 0 * ‖γ x a z‖ ^ 2) z +
      S₀ᶜ.indicator (fun z ↦ max C₁ 0 * ‖γ x a z‖) z
  have hdom_int : Integrable dom ν :=
    ((integrable_indicator_iff hS₀).mpr (hsmall_int.const_mul (max C₂ 0))).add
      ((integrable_indicator_iff hS₀.compl).mpr (hlarge_int.const_mul (max C₁ 0)))
  refine hdom_int.mono' hmeas (Eventually.of_forall fun z ↦ ?_)
  rw [Real.norm_eq_abs]
  by_cases hz : z ∈ S₀
  · simp only [dom, Set.indicator_of_mem hz,
      Set.indicator_of_notMem (show z ∉ S₀ᶜ from fun h ↦ h hz), add_zero]
    exact (hV_small (γ x a z)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₂ 0) (sq_nonneg _))
  · simp only [dom, Set.indicator_of_notMem hz, Set.indicator_of_mem (show z ∈ S₀ᶜ from hz),
      zero_add, sub_zero]
    exact (hV_large (γ x a z)).trans
      (mul_le_mul_of_nonneg_right (le_max_left C₁ 0) (norm_nonneg _))

/-- **16.10 Nonlocal degenerate ellipticity (positive maximum principle) of the Lévy–Itô jump
operator.** At any global minimum `x` of `V - φ` where `∇φ(x) = 0` (or after compensating the
linear term with `⟪∇φ(x), γ x a z⟫` when `S₀` is empty/symmetric or `φ = V - V_min`), if
`0 ≤ V(x + γ x a z) - V(x) - S₀.indicator (⟪p, γ x a z⟫) z` holds `ν`-a.e., then
`0 ≤ levyJumpGenerator ν S₀ γ V (fun _ ↦ p) x a`. In particular, for any `C¹` test function
`φ` touching `V` from below globally at `x` (`φ ≤ V`, `φ x = V x`),
`levyJumpGenerator ν S₀ γ φ (fun _ ↦ p) x a ≤`
`levyJumpGenerator ν S₀ γ V (fun _ ↦ p) x a`.
-/
theorem levyJumpGenerator_mono_touching_below
    (ν : Measure E) (S₀ : Set E) (γ : MultiState d → U → E → MultiState d)
    {V φ : MultiState d → ℝ} {p : MultiState d} {x : MultiState d} {a : U}
    (hV_int : Integrable (fun z ↦ V (x + γ x a z) - V x -
      S₀.indicator (fun z ↦ ⟪p, γ x a z⟫_ℝ) z) ν)
    (hφ_int : Integrable (fun z ↦ φ (x + γ x a z) - φ x -
      S₀.indicator (fun z ↦ ⟪p, γ x a z⟫_ℝ) z) ν)
    (hle : ∀ y : MultiState d, φ y ≤ V y) (heq : φ x = V x) :
    levyJumpGenerator ν S₀ γ φ (fun _ ↦ p) x a ≤
      levyJumpGenerator ν S₀ γ V (fun _ ↦ p) x a := by
  refine integral_mono hφ_int hV_int fun z ↦ ?_
  have hz := hle (x + γ x a z)
  linarith

end LevyJumpGenerator

end OptimizationDynamics.OptimalControl.Stochastic
