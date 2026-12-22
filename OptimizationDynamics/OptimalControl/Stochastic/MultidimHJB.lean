/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimGenerator
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Foundations.Probability.Ito.SDE.VolterraPicard
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional Stochastic HJB Equations, Verification, and Regularity (`16.11`)

Extends the scalar stochastic HJB theory of `GeneratorHJB.lean` to **multidimensional controlled
diffusions** on `MultiState d = EuclideanSpace ℝ (Fin d)` driven by `m`-dimensional orthogonal
Brownian systems `W : Fin m → ℝ≥0 → Ω → ℝ`:

* `multiHJBHamiltonian` and `multi_hjb_hamiltonian_degenerate_elliptic`:
  cost-minimization backward parabolic Hamiltonian
  `H(t, x, p, X) = inf_{a ∈ U_set} { ℓ(t, x, a) + ⟪p, b(t, x, a)⟫ + ½ Tr(X (σ σᵀ)) }`,
  proved monotone in the Loewner/PSD matrix order `Matrix.PosSemidef (X₂ - X₁)`.
* `IsClassicalMultiHJBSolution` and `exists_measurable_multi_hjb_feedback`:
  measurable Berge selection of a jointly Borel-measurable optimal feedback policy
  `π : ℝ × MultiState d → U` attaining `H(t, x, ∇V, D²V)` over any nonempty compact
  metrizable control set `U_set`.
* `multi_hjb_verification` and `multi_hjb_verification_eq`: global `C^{1,2}` stochastic HJB
  verification theorem on `MultiState d` derived directly from `controlled_multi_dynkin_trace`:
  any classical subsolution `V` satisfies `𝔼[V(0, X₀)] ≤ J(u)` for every admissible control `u`,
  with equality whenever `V(T, ·) = g` and `u` attains the Hamiltonian equality a.e.
* `multi_sde_initial_l2_stability` and `multi_hjb_value_lipschitz`: genuine Grönwall `L²`
  initial-state stability proved directly from `IsMultiSDESolution`, plus global spatial Lipschitz
  regularity of `V(x) = inf_u J(x, u)` for controlled diffusions (with the `sde`-connected
  corollary `multi_hjb_value_lipschitz_of_sde`).
* `multi_hjb_value_semiconcave`: global midpoint semiconcavity of `V(x) = inf_u J(x, u)` under
  affine-in-initial-state trajectory stability and semiconcave costs.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal InnerProductSpace Matrix Topology

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section MultiHJB

variable {U : Type*} {d m : ℕ}

/-- Multidimensional backward stochastic HJB Hamiltonian (`16.11`) for cost minimization:
`H(t, x, p, X) = inf_{a ∈ U_set} { ℓ(t, x, a) + ⟪p, b(t, x, a)⟫ + ½ Tr(X (σ σᵀ)) }`. -/
def multiHJBHamiltonian
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (t : ℝ) (x p : MultiState d) (X : Matrix (Fin d) (Fin d) ℝ) : ℝ :=
  sInf ((fun a ↦ ℓ t x a + ⟪p, b t x a⟫_ℝ +
    (1 / 2 : ℝ) * Matrix.trace
      (X * (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ))) '' U_set)

/-- PSD trace monotonicity helper: if `M = X₂ - X₁` is positive semidefinite, then
`Tr(X₁ (S Sᵀ)) ≤ Tr(X₂ (S Sᵀ))` for every real `d × m` matrix `S`. -/
lemma trace_mul_self_transpose_mono
    {X₁ X₂ : Matrix (Fin d) (Fin d) ℝ} {S : Matrix (Fin d) (Fin m) ℝ}
    (hpsd : (X₂ - X₁).PosSemidef) :
    Matrix.trace (X₁ * (S * Sᵀ)) ≤ Matrix.trace (X₂ * (S * Sᵀ)) := by
  have hdiff : Matrix.trace (X₂ * (S * Sᵀ)) - Matrix.trace (X₁ * (S * Sᵀ)) =
      ∑ j : Fin m, star (fun r : Fin d ↦ S r j) ⬝ᵥ
        ((X₂ - X₁).mulVec (fun r : Fin d ↦ S r j)) := by
    rw [← Matrix.trace_sub, ← Matrix.sub_mul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.mulVec, dotProduct, star_trivial]
    calc ∑ r : Fin d, ∑ c : Fin d, (X₂ - X₁) r c * ∑ j : Fin m, S c j * S r j
        = ∑ r : Fin d, ∑ j : Fin m, ∑ c : Fin d, (X₂ - X₁) r c * (S c j * S r j) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [show (∑ c : Fin d, (X₂ - X₁) r c * ∑ j : Fin m, S c j * S r j) =
            ∑ c : Fin d, ∑ j : Fin m, (X₂ - X₁) r c * (S c j * S r j) from
              Finset.sum_congr rfl fun c _ ↦ Finset.mul_sum _ _ _]
          exact Finset.sum_comm
      _ = ∑ j : Fin m, ∑ r : Fin d, S r j * ∑ c : Fin d, (X₂ - X₁) r c * S c j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ by ring
  have hnn : 0 ≤ ∑ j : Fin m,
      star (fun r : Fin d ↦ S r j) ⬝ᵥ ((X₂ - X₁).mulVec (fun r : Fin d ↦ S r j)) :=
    Finset.sum_nonneg fun j _ ↦ hpsd.dotProduct_mulVec_nonneg (fun r : Fin d ↦ S r j)
  linarith

/-- **16.11 Degenerate ellipticity of the multidimensional stochastic HJB Hamiltonian.**
If `X₂ - X₁` is positive semidefinite and `U_set` is nonempty compact with continuous
coefficients,
then `H(t, x, p, X₁) ≤ H(t, x, p, X₂)`. This differs from [flemingrishel1975] (Chapter VI) by
establishing Loewner-order monotonicity via the PSD trace inequality on `Matrix (Fin d) (Fin d)`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Degenerate ellipticity of HJB Hamiltonian"
  (relation := adapted)]
theorem multi_hjb_hamiltonian_degenerate_elliptic [TopologicalSpace U]
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (hb_cont : ∀ t x, Continuous (b t x))
    (hσ_cont : ∀ t x j, Continuous (fun a ↦ σ t x a j))
    (hℓ_cont : ∀ t x, Continuous (ℓ t x))
    (t : ℝ) (x p : MultiState d) {X₁ X₂ : Matrix (Fin d) (Fin d) ℝ}
    (hpsd : (X₂ - X₁).PosSemidef) :
    multiHJBHamiltonian b σ ℓ U_set t x p X₁ ≤
      multiHJBHamiltonian b σ ℓ U_set t x p X₂ := by
  have hc₁ : Continuous fun a ↦ ℓ t x a + ⟪p, b t x a⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace
        (X₁ * (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ)) := by
    have htr : Continuous fun a ↦
        Matrix.trace (X₁ * (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        multiDiffMat, Matrix.of_apply]
      refine continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun c _ ↦
        continuous_const.mul (continuous_finsetSum _ fun j _ ↦ ?_)
      have hcoord : ∀ k : Fin d, Continuous fun a ↦ σ t x a j k := fun k ↦
        (EuclideanSpace.proj k).continuous.comp (hσ_cont t x j)
      exact (hcoord c).mul (hcoord r)
    exact ((hℓ_cont t x).add (continuous_const.inner (hb_cont t x))).add
      (continuous_const.mul htr)
  refine le_csInf (hUne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  have hle₁ := csInf_le (hUc.image hc₁).bddBelow ⟨a, ha, rfl⟩
  have htr_le := trace_mul_self_transpose_mono (S := multiDiffMat σ t x a) hpsd
  dsimp only [multiHJBHamiltonian]
  linarith

/-- Classical `C^{1,2}` solution certificate for the multidimensional backward stochastic HJB PDE
`∂_t V(t, x) + H(t, x, ∇V(t, x), D²V(t, x)) = 0` on `[0, T] × ℝ^d` with terminal condition
`V(T, x) = g(x)`. -/
structure IsClassicalMultiHJBSolution (T : ℝ≥0)
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (g : MultiState d → ℝ) (U_set : Set U)
    (F : MultiItoSmoothData d) (gradF : ℝ → MultiState d → MultiState d) : Prop where
  /-- Riesz representation `D_x F(t, x)(v) = ⟪gradF t x, v⟫`. -/
  fx_eq_inner : ∀ t x v, F.fx t x v = ⟪gradF t x, v⟫_ℝ
  /-- Terminal boundary condition `F.f T x = g x`. -/
  terminal : ∀ x : MultiState d, F.f (T : ℝ) x = g x
  /-- Backward stochastic HJB equation on `[0, T] × ℝ^d`. -/
  hjb_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : MultiState d,
    F.ft t x + multiHJBHamiltonian b σ ℓ U_set t x (gradF t x) (F.hessianMatrix t x) = 0

/-- **16.11 Measurable multidimensional HJB feedback selector.**
Given a classical `C^{1,2}` solution `(F, gradF)` to the multidimensional backward stochastic HJB
PDE over a nonempty compact Polish/metrizable control set `U_set` with jointly continuous
coefficients `(b, σ, ℓ)`, there exists a jointly Borel-measurable optimal feedback policy
`π : ℝ × MultiState d → U` attaining the HJB infimum at every `(t, x) ∈ [0, T] × ℝ^d`.
This differs from [yongzhou1999] (Chapter 4) by extracting the selector via measurable Berge
minimization on arbitrary compact Polish action spaces. -/
@[main_result, cite yongzhou1999 "Chapter 4, HJB optimal feedback selection" (relation := adapted)]
theorem exists_measurable_multi_hjb_feedback
    [MetricSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    (T : ℝ≥0)
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ} {U_set : Set U}
    (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    (hb_cont : Continuous (fun q : (ℝ × MultiState d) × U ↦ b q.1.1 q.1.2 q.2))
    (hσ_cont : ∀ j, Continuous (fun q : (ℝ × MultiState d) × U ↦ σ q.1.1 q.1.2 q.2 j))
    (hℓ_cont : Continuous (fun q : (ℝ × MultiState d) × U ↦ ℓ q.1.1 q.1.2 q.2))
    {F : MultiItoSmoothData d} {gradF : ℝ → MultiState d → MultiState d}
    (hgrad_cont : Continuous (Function.uncurry gradF))
    (hHJB : IsClassicalMultiHJBSolution T b σ ℓ g U_set F gradF) :
    ∃ π : ℝ × MultiState d → U, Measurable π ∧
      ∀ t ∈ Icc (0 : ℝ) T, ∀ x : MultiState d, π (t, x) ∈ U_set ∧
        ℓ t x (π (t, x)) + multiControlledGenerator b σ F t x (π (t, x)) = 0 := by
  let H_obj : (ℝ × MultiState d) → U → ℝ := fun q a ↦
    ℓ q.1 q.2 a + ⟪gradF q.1 q.2, b q.1 q.2 a⟫_ℝ +
      (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix q.1 q.2 *
        (multiDiffMat σ q.1 q.2 a * (multiDiffMat σ q.1 q.2 a)ᵀ))
  have hH_cont : Continuous (Function.uncurry H_obj) := by
    have hgrad_p : Continuous fun p : (ℝ × MultiState d) × U ↦ gradF p.1.1 p.1.2 :=
      hgrad_cont.comp continuous_fst
    have hhess_coord : ∀ r c : Fin d,
        Continuous fun p : (ℝ × MultiState d) × U ↦
          F.hessianMatrix p.1.1 p.1.2 r c := fun r c ↦ by
      dsimp only [MultiItoSmoothData.hessianMatrix, Matrix.of_apply]
      have h1 : Continuous fun p : (ℝ × MultiState d) × U ↦ F.fxx p.1.1 p.1.2 :=
        F.continuous_fxx.comp continuous_fst
      have h2 : Continuous fun p : (ℝ × MultiState d) × U ↦
          F.fxx p.1.1 p.1.2 (basisVec d r) :=
        (ContinuousLinearMap.apply ℝ (MultiState d →L[ℝ] ℝ) (basisVec d r)
          ).continuous.comp h1
      exact (ContinuousLinearMap.apply ℝ ℝ (basisVec d c)).continuous.comp h2
    have hσ_coord : ∀ j : Fin m, ∀ k : Fin d,
        Continuous fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j k := fun j k ↦
      (EuclideanSpace.proj k).continuous.comp (hσ_cont j)
    have htr : Continuous fun p : (ℝ × MultiState d) × U ↦
        Matrix.trace (F.hessianMatrix p.1.1 p.1.2 *
          (multiDiffMat σ p.1.1 p.1.2 p.2 * (multiDiffMat σ p.1.1 p.1.2 p.2)ᵀ)) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        multiDiffMat, Matrix.of_apply]
      refine continuous_finsetSum _ fun r _ ↦ continuous_finsetSum _ fun c _ ↦
        (hhess_coord r c).mul (continuous_finsetSum _ fun j _ ↦
          (hσ_coord j c).mul (hσ_coord j r))
    exact (hℓ_cont.add (hgrad_p.inner hb_cont)).add (continuous_const.mul htr)
  obtain ⟨sel, hsel_meas, hsel_min⟩ := ParametricOptimization.exists_measurable_minimizer
    (M := fun _ : ℝ × MultiState d ↦ U_set) (F := H_obj)
    (fun _ ↦ hUc) (fun _ ↦ hUne) (Correspondence.isEffrosMeasurable_const U_set)
    (fun a ↦ (hH_cont.comp (continuous_id.prodMk continuous_const)).measurable)
    (fun q ↦ hH_cont.comp (continuous_const.prodMk continuous_id))
  refine ⟨sel, hsel_meas, fun t ht x ↦ ?_⟩
  obtain ⟨hmem, hmin⟩ := hsel_min (t, x)
  refine ⟨hmem, ?_⟩
  have hgen : ℓ t x (sel (t, x)) + multiControlledGenerator b σ F t x (sel (t, x)) =
      F.ft t x + H_obj (t, x) (sel (t, x)) := by
    dsimp only [multiControlledGenerator, H_obj]
    rw [hHJB.fx_eq_inner]
    ring
  rw [hgen]
  have hmin' : H_obj (t, x) (sel (t, x)) =
      ParametricOptimization.minimumValue (fun _ ↦ U_set) (Function.uncurry H_obj) (t, x) := hmin
  rw [hmin']
  exact hHJB.hjb_eq t ht x

section Verification

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- **16.11 Global `C^{1,2}` verification theorem for multidimensional stochastic HJB equations.**
If `F : MultiItoSmoothData d` is a classical subsolution (`0 ≤ ∂_t F + H(t, x, ∇F, D²F)` on
`[0, T] × ℝ^d` with `F(T, x) ≤ g(x)`), then for every admissible multidimensional controlled
SDE solution `(X, u)` starting from `X₀ ∈ L²(ℱ₀)`,
`𝔼[F(0, X₀)] ≤ 𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s)] ds`.
If moreover `F(T, x) = g(x)` and `u` attains the HJB equality `∂_t F + ℓ + L^u F = 0` a.e., then
equality holds. This differs from [yongzhou1999] (Chapter 4) by establishing global verification
for arbitrary `d`-dimensional states and `m`-dimensional orthogonal Brownian noise directly from
`controlled_multi_dynkin_trace`. -/
@[main_result, cite yongzhou1999 "Chapter 4, Stochastic HJB verification theorem"
  (relation := adapted)]
theorem multi_hjb_verification
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ} {U_set : Set U}
    {F : MultiItoSmoothData d} {gradF : ℝ → MultiState d → MultiState d}
    (hfx : ∀ t x v, F.fx t x v = ⟪gradF t x, v⟫_ℝ)
    (hH_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ x : MultiState d, ∀ a ∈ U_set,
      0 ≤ F.ft t x + ℓ t x a + ⟪gradF t x, b t x a⟫_ℝ +
        (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix t x *
          (multiDiffMat σ t x a * (multiDiffMat σ t x a)ᵀ)))
    (hterm : ∀ x : MultiState d, F.f (T : ℝ) x ≤ g x)
    {u : ℝ≥0 → Ω → U} (hu_in : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ ω, u s ω ∈ U_set)
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hFT_int : Integrable (fun ω ↦ F.f (T : ℝ) (X T ω)) μ)
    (hg_int : Integrable (fun ω ↦ g (X T ω)) μ)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgen_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ F (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    (∫ ω, F.f 0 (X₀ ω) ∂μ) ≤ (∫ ω, g (X T ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure := by
  have hdyn := controlled_multi_dynkin_trace hW F S hS_drift hS_diff hX₀ hX₀_mem hX le_rfl
  have hℓ_s_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_int.integral_prod_left
  have hgen_s_int : Integrable
      (fun s : ℝ≥0 ↦
        ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hgen_int.integral_prod_left
  have hsum_nn : 0 ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ +
        ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      ∂timeMeasure := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hℓ_int.prod_right_ae, hgen_int.prod_right_ae,
      ae_restrict_mem measurableSet_Ioc] with s h1 h2 hs
    rw [← integral_add h1 h2]
    refine integral_nonneg fun ω ↦ ?_
    have h := hH_le (s : ℝ) ⟨s.coe_nonneg, NNReal.coe_le_coe.mpr hs.2⟩ (X s ω) (u s ω)
      (hu_in s hs ω)
    dsimp only [multiControlledGenerator]
    rw [hfx]
    change 0 ≤ _
    linarith
  rw [integral_add hℓ_s_int hgen_s_int] at hsum_nn
  have hterm_le : ∫ ω, F.f (T : ℝ) (X T ω) ∂μ ≤ ∫ ω, g (X T ω) ∂μ :=
    integral_mono hFT_int hg_int fun ω ↦ hterm (X T ω)
  linarith

/-- **16.11 Equality branch of the multidimensional stochastic HJB verification theorem.**
When `F(T, x) = g(x)` and an admissible control `u` attains the pointwise HJB equality
`∂_t F + ℓ + L^u F = 0` a.e. on `(0, T] × Ω`, exact equality
`𝔼[F(0, X₀)] = 𝔼[g(X_T)] + ∫₀ᵀ 𝔼[ℓ(s, X_s, u_s)] ds` holds. -/
theorem multi_hjb_verification_eq
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    {b : ℝ → MultiState d → U → MultiState d}
    {σ : ℝ → MultiState d → U → Fin m → MultiState d}
    {ℓ : ℝ → MultiState d → U → ℝ}
    {g : MultiState d → ℝ}
    {F : MultiItoSmoothData d} {gradF : ℝ → MultiState d → MultiState d}
    (hfx : ∀ t x v, F.fx t x v = ⟪gradF t x, v⟫_ℝ)
    (hterm : ∀ x : MultiState d, F.f (T : ℝ) x = g x)
    {u : ℝ≥0 → Ω → U}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    (hS_drift : ∀ s ω x, S.drift s ω x = b (s : ℝ) x (u s ω))
    (hS_diff : ∀ s ω x j, S.diff s ω x j = σ (s : ℝ) x (u s ω) j)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀)
    (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T S X₀ X bZ HZ)
    (hH_eq : ∀ᵐ (s : ℝ≥0) ∂(timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)), ∀ᵐ ω ∂μ,
      F.ft (s : ℝ) (X s ω) + ℓ (s : ℝ) (X s ω) (u s ω) +
        ⟪gradF (s : ℝ) (X s ω), b (s : ℝ) (X s ω) (u s ω)⟫_ℝ +
          (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix (s : ℝ) (X s ω) *
            (multiDiffMat σ (s : ℝ) (X s ω) (u s ω) *
              (multiDiffMat σ (s : ℝ) (X s ω) (u s ω))ᵀ)) = 0)
    (hℓ_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ))
    (hgen_int : Integrable (fun z : ℝ≥0 × Ω ↦
      multiControlledGenerator b σ F (z.1 : ℝ) (X z.1 z.2) (u z.1 z.2))
      ((timeMeasureT T).prod μ)) :
    (∫ ω, F.f 0 (X₀ ω) ∂μ) = (∫ ω, g (X T ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ) ∂timeMeasure := by
  have hdyn := controlled_multi_dynkin_trace hW F S hS_drift hS_diff hX₀ hX₀_mem hX le_rfl
  have hℓ_s_int : Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hℓ_int.integral_prod_left
  have hgen_s_int : Integrable
      (fun s : ℝ≥0 ↦
        ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) T)) := hgen_int.integral_prod_left
  have hsum_zero : ∫ s in Set.Ioc (0 : ℝ≥0) T,
      (∫ ω, ℓ (s : ℝ) (X s ω) (u s ω) ∂μ +
        ∫ ω, multiControlledGenerator b σ F (s : ℝ) (X s ω) (u s ω) ∂μ)
      ∂timeMeasure = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hℓ_int.prod_right_ae, hgen_int.prod_right_ae, hH_eq] with s h1 h2 h3
    rw [← integral_add h1 h2]
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3] with ω hω
    dsimp only [multiControlledGenerator]
    rw [hfx]
    change _ = (0 : ℝ)
    linarith
  rw [integral_add hℓ_s_int hgen_s_int] at hsum_zero
  have hterm_eq : ∫ ω, F.f (T : ℝ) (X T ω) ∂μ = ∫ ω, g (X T ω) ∂μ :=
    integral_congr_ae (Eventually.of_forall fun ω ↦ hterm (X T ω))
  linarith

/-- Integral Grönwall inequality on `[0, T]` against `timeMeasure` (Lebesgue measure on `ℝ≥0`). -/
private lemma timeMeasure_gronwall_le {T : ℝ≥0} {A K M : ℝ} (hA : 0 ≤ A) (hK : 0 ≤ K)
    {φ : ℝ≥0 → ℝ} (hφ_int : IntegrableOn φ (Set.Ioc 0 T) timeMeasure)
    (hφ_bdd : ∀ s ≤ T, φ s ≤ M)
    (hφ_ineq : ∀ s ≤ T, φ s ≤ A + K * ∫ u in Set.Ioc (0 : ℝ≥0) s, φ u ∂timeMeasure) :
    ∀ s ≤ T, φ s ≤ A * Real.exp (K * (s : ℝ)) := by
  have hiter : ∀ n : ℕ, ∀ s ≤ T,
      φ s ≤ A * (∑ k ∈ Finset.range n, (K * (s : ℝ)) ^ k / (k.factorial : ℝ)) +
        M * (K * (s : ℝ)) ^ n / (n.factorial : ℝ) := by
    intro n
    induction n with
    | zero =>
      intro s hs
      simpa using hφ_bdd s hs
    | succ n ih =>
      intro s hs
      have hsub : Set.Ioc (0 : ℝ≥0) s ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right hs
      have hpow_i : ∀ k : ℕ,
          IntegrableOn (fun u : ℝ≥0 ↦ (u : ℝ) ^ k) (Set.Ioc 0 s) timeMeasure := fun k ↦ by
        have hfin : timeMeasure (Set.Ioc (0 : ℝ≥0) s) ≠ ⊤ := by
          rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
        refine (integrableOn_const (C := (s : ℝ) ^ k) (hs := hfin)).mono' ?_ ?_
        · exact (NNReal.continuous_coe.pow k).aestronglyMeasurable
        · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
          rw [Real.norm_of_nonneg (pow_nonneg u.coe_nonneg k)]
          exact pow_le_pow_left₀ u.coe_nonneg (NNReal.coe_le_coe.mpr hu.2) k
      let rhs : ℝ≥0 → ℝ := fun u ↦
        A * (∑ k ∈ Finset.range n, (K * (u : ℝ)) ^ k / (k.factorial : ℝ)) +
          M * (K * (u : ℝ)) ^ n / (n.factorial : ℝ)
      have h1_i : IntegrableOn
          (fun u : ℝ≥0 ↦ ∑ k ∈ Finset.range n,
            A * (K ^ k / (k.factorial : ℝ)) * (u : ℝ) ^ k)
          (Set.Ioc 0 s) timeMeasure :=
        integrable_finsetSum _ fun k _ ↦ (hpow_i k).const_mul _
      have h1_eq : (fun u : ℝ≥0 ↦
          A * (∑ k ∈ Finset.range n, (K * (u : ℝ)) ^ k / (k.factorial : ℝ))) =
          fun u : ℝ≥0 ↦ ∑ k ∈ Finset.range n,
            A * (K ^ k / (k.factorial : ℝ)) * (u : ℝ) ^ k := by
        ext u; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ ↦ by rw [mul_pow]; ring
      have h2_i : IntegrableOn
          (fun u : ℝ≥0 ↦ M * (K ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n)
          (Set.Ioc 0 s) timeMeasure := (hpow_i n).const_mul _
      have h2_eq : (fun u : ℝ≥0 ↦ M * (K * (u : ℝ)) ^ n / (n.factorial : ℝ)) =
          fun u : ℝ≥0 ↦ M * (K ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n := by
        ext u; rw [mul_pow]; ring
      have hrhs_i : IntegrableOn rhs (Set.Ioc 0 s) timeMeasure := by
        have hreq : rhs = fun u : ℝ≥0 ↦
            (∑ k ∈ Finset.range n, A * (K ^ k / (k.factorial : ℝ)) * (u : ℝ) ^ k) +
              M * (K ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n := by
          ext u; dsimp only [rhs]; rw [congrFun h1_eq u, congrFun h2_eq u]
        rw [hreq]; exact h1_i.add h2_i
      have hmono : (∫ u in Set.Ioc (0 : ℝ≥0) s, φ u ∂timeMeasure) ≤
          ∫ u in Set.Ioc (0 : ℝ≥0) s, rhs u ∂timeMeasure :=
        setIntegral_mono_on (hφ_int.mono_set hsub) hrhs_i measurableSet_Ioc
          fun u hu ↦ ih u (hu.2.trans hs)
      have hrhs_val : (∫ u in Set.Ioc (0 : ℝ≥0) s, rhs u ∂timeMeasure) =
          A * (∑ k ∈ Finset.range n,
            K ^ k / (k.factorial : ℝ) * ((s : ℝ) ^ (k + 1) / (k + 1 : ℝ))) +
            M * (K ^ n / (n.factorial : ℝ)) * ((s : ℝ) ^ (n + 1) / (n + 1 : ℝ)) := by
        have hreq : rhs = fun u : ℝ≥0 ↦
            (∑ k ∈ Finset.range n, A * (K ^ k / (k.factorial : ℝ)) * (u : ℝ) ^ k) +
              M * (K ^ n / (n.factorial : ℝ)) * (u : ℝ) ^ n := by
          ext u; dsimp only [rhs]; rw [congrFun h1_eq u, congrFun h2_eq u]
        rw [hreq, integral_add h1_i h2_i,
          integral_finsetSum _ fun k _ ↦ (hpow_i k).const_mul _, integral_const_mul,
          MathFin.Volterra.setIntegral_pow_Ioc_timeMeasure, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_const_mul, MathFin.Volterra.setIntegral_pow_Ioc_timeMeasure]; ring
      have hsum_step :
          A + K * (A * (∑ k ∈ Finset.range n,
            K ^ k / (k.factorial : ℝ) * ((s : ℝ) ^ (k + 1) / (k + 1 : ℝ))) +
            M * (K ^ n / (n.factorial : ℝ)) * ((s : ℝ) ^ (n + 1) / (n + 1 : ℝ))) =
          A * (∑ k ∈ Finset.range (n + 1), (K * (s : ℝ)) ^ k / (k.factorial : ℝ)) +
            M * (K * (s : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
        have hsum_eq : ∑ k ∈ Finset.range n,
            (K * (s : ℝ)) ^ (k + 1) / (((k + 1 : ℝ) * (k.factorial : ℝ))) =
            K * ∑ k ∈ Finset.range n,
              K ^ k / (k.factorial : ℝ) * ((s : ℝ) ^ (k + 1) / (k + 1 : ℝ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow, pow_succ]
          have h1 : (k.factorial : ℝ) ≠ 0 := by positivity
          have h2 : (k + 1 : ℝ) ≠ 0 := by positivity
          field_simp [h1, h2]
        rw [mul_pow, pow_succ K n]
        have hf1 : (n.factorial : ℝ) ≠ 0 := by positivity
        have hf2 : (n + 1 : ℝ) ≠ 0 := by positivity
        have hKmul : K * (A * ∑ k ∈ Finset.range n,
            K ^ k / (k.factorial : ℝ) * ((s : ℝ) ^ (k + 1) / (k + 1 : ℝ))) =
            A * ∑ k ∈ Finset.range n,
              (K * (s : ℝ)) ^ (k + 1) / (((k + 1 : ℝ) * (k.factorial : ℝ))) := by
          rw [hsum_eq]; ring
        have hMmul : K * (M * (K ^ n / (n.factorial : ℝ)) *
            ((s : ℝ) ^ (n + 1) / (n + 1 : ℝ))) =
            M * (K ^ n * K * (s : ℝ) ^ (n + 1)) / ((n + 1 : ℝ) * (n.factorial : ℝ)) := by
          field_simp [hf1, hf2]
        linarith
      have hstep := (hφ_ineq s hs).trans (add_le_add_right
        (mul_le_mul_of_nonneg_left (hmono.trans_eq hrhs_val) hK) A)
      linarith
  intro s hs
  have hbound_n : ∀ n : ℕ, φ s ≤ A * Real.exp (K * (s : ℝ)) +
      M * (K * (s : ℝ)) ^ n / (n.factorial : ℝ) := fun n ↦ by
    have hsum_le : ∑ k ∈ Finset.range n, (K * (s : ℝ)) ^ k / (k.factorial : ℝ) ≤
        Real.exp (K * (s : ℝ)) :=
      Real.sum_le_exp_of_nonneg (mul_nonneg hK s.coe_nonneg) n
    exact (hiter n s hs).trans (add_le_add_left (mul_le_mul_of_nonneg_left hsum_le hA) _)
  have hrem : Tendsto (fun n : ℕ ↦ M * (K * (s : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
    have h1 := (Real.summable_pow_div_factorial (K * (s : ℝ))).tendsto_atTop_zero
    simpa [mul_div_assoc] using h1.const_mul M
  have hlim : Tendsto (fun n : ℕ ↦ A * Real.exp (K * (s : ℝ)) +
      M * (K * (s : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 (A * Real.exp (K * (s : ℝ)))) := by
    simpa only [add_zero] using tendsto_const_nhds.add hrem
  exact ge_of_tendsto hlim (Eventually.of_forall hbound_n)

/-- **16.11 Grönwall `L²` initial-state stability for actual controlled multidimensional SDE
solutions.** For any two `IsMultiSDESolution`s `(X₁, X₂)` driven by the same
`NonautonomousMultiSDEData` `S` with initial states `X₀₁, X₀₂ ∈ L²(ℱ₀)`, every time slice `t ≤ T`
satisfies
`𝔼[‖X₁(t) - X₂(t)‖²] ≤ 3 (1 + K T exp(K T)) 𝔼[‖X₀₁ - X₀₂‖²]`,
with `K = 3 (T · Lb² + m · Lσ²)`. -/
theorem multi_sde_initial_l2_stability
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (S : NonautonomousMultiSDEData ℱ μ d m)
    {X₀₁ X₀₂ : Ω → MultiState d}
    (hX₀₁_mem : MemLp X₀₁ 2 μ) (hX₀₂_mem : MemLp X₀₂ 2 μ)
    {X₁ X₂ : ℝ≥0 → Ω → MultiState d}
    {bZ₁ bZ₂ : Fin d → PredictableL2 μ ℱ T}
    {HZ₁ HZ₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX₁ : IsMultiSDESolution hW T S X₀₁ X₁ bZ₁ HZ₁)
    (hX₂ : IsMultiSDESolution hW T S X₀₂ X₂ bZ₂ HZ₂) :
    let K : ℝ := 3 * ((T : ℝ) * (S.driftLip : ℝ) ^ 2 + (m : ℝ) * (S.diffLip : ℝ) ^ 2)
    ∀ t ≤ T,
      ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤
        3 * (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))) *
          ∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂μ := by
  intro K
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  let Z₁ : PredictableMultiL2 μ ℱ T d := hX₁.memLp.toLp (Function.uncurry X₁)
  let Z₂ : PredictableMultiL2 μ ℱ T d := hX₂.memLp.toLp (Function.uncurry X₂)
  let Δb := bZ₁ - bZ₂
  let ΔH := HZ₁ - HZ₂
  let E₀ : ℝ := ∫ ω, ‖X₀₁ ω - X₀₂ ω‖ ^ 2 ∂μ
  have hE₀_nn : 0 ≤ E₀ := integral_nonneg fun _ ↦ sq_nonneg _
  have hZ_sub_ae : ⇑(Z₁ - Z₂) =ᵐ[trimMeasureT (μ := μ) T ℱ]
      Function.uncurry fun s ω ↦ X₁ s ω - X₂ s ω := by
    filter_upwards [Lp.coeFn_sub Z₁ Z₂, hX₁.memLp.coeFn_toLp, hX₂.memLp.coeFn_toLp]
      with z hs h1 h2
    exact hs.trans (by rw [Pi.sub_apply, h1, h2]; rfl)
  -- Slice inequality: `𝔼[‖X₁ u - X₂ u‖²] ≤ 3 E₀ + K * multiBandEnergy T u (Z₁ - Z₂)`.
  have hslice : ∀ u ≤ T,
      ∫ ω, ‖X₁ u ω - X₂ u ω‖ ^ 2 ∂μ ≤ 3 * E₀ + K * multiBandEnergy T u (Z₁ - Z₂) := by
    intro u huT
    have h_ae : (fun ω ↦ X₁ u ω - X₂ u ω) =ᵐ[μ] fun ω ↦
        (X₀₁ ω - X₀₂ ω) + multiDriftProcess T ℱ Δb u ω + multiItoIntegralAt hW T ΔH u ω := by
      filter_upwards [hX₁.equation, hX₂.equation,
        multiDriftProcess_sub_ae T ℱ bZ₁ bZ₂,
        multiItoIntegralAt_sub_ae hW T HZ₁ HZ₂] with ω e1 e2 hd hi
      rw [e1 u huT, e2 u huT]
      simp only [multiItoProcess]
      have hrew : (X₀₁ ω + multiDriftProcess T ℱ bZ₁ u ω + multiItoIntegralAt hW T HZ₁ u ω) -
          (X₀₂ ω + multiDriftProcess T ℱ bZ₂ u ω + multiItoIntegralAt hW T HZ₂ u ω) =
          (X₀₁ ω - X₀₂ ω) +
          (multiDriftProcess T ℱ bZ₁ u ω - multiDriftProcess T ℱ bZ₂ u ω) +
          (multiItoIntegralAt hW T HZ₁ u ω - multiItoIntegralAt hW T HZ₂ u ω) := by abel
      rw [hrew, hd u huT, hi u huT]
    have hi_0 : Integrable (fun ω ↦ ‖X₀₁ ω - X₀₂ ω‖ ^ 2) μ :=
      (hX₀₁_mem.sub hX₀₂_mem).norm.integrable_sq
    have hi_d : Integrable (fun ω ↦ ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2) μ := by
      simpa [multiDriftProcess_zero] using
        (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := u)) huT).norm.integrable_sq
    have hi_i : Integrable (fun ω ↦ ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2) μ :=
      (multiItoIntegralAt_memLp hW T ΔH huT).norm.integrable_sq
    have hpt3 : ∀ (a b c : MultiState d),
        ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := fun a b c ↦ by
      have htri : ‖a + b + c‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ := by
        linarith [norm_add_le (a + b) c, norm_add_le a b]
      nlinarith [norm_nonneg a, norm_nonneg b, norm_nonneg c, norm_nonneg (a + b + c),
        sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖a‖ - ‖c‖), sq_nonneg (‖b‖ - ‖c‖)]
    have hi_lhs : Integrable (fun ω ↦ ‖X₁ u ω - X₂ u ω‖ ^ 2) μ := by
      have hi_sum : Integrable (fun ω ↦ 3 * ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 +
          3 * ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2) μ :=
        ((hi_0.const_mul 3).add (hi_d.const_mul 3)).add (hi_i.const_mul 3)
      have hmeas : AEStronglyMeasurable (fun ω ↦ ‖X₁ u ω - X₂ u ω‖ ^ 2) μ :=
        ((((hX₀₁_mem.sub hX₀₂_mem).aestronglyMeasurable.add
          (multiDriftProcess_memLp_sub T ℱ Δb (zero_le (a := u)) huT).aestronglyMeasurable).add
          (multiItoIntegralAt_memLp hW T ΔH huT).aestronglyMeasurable).norm.pow 2).congr
          (h_ae.symm.mono fun ω hω ↦ by
            have heq : X₀₁ ω - X₀₂ ω + multiDriftProcess T ℱ Δb u ω +
                multiItoIntegralAt hW T ΔH u ω = X₁ u ω - X₂ u ω := hω
            simp only [Pi.pow_apply, Pi.add_apply, Pi.sub_apply, multiDriftProcess_zero, sub_zero]
            rw [heq])
      exact hi_sum.mono' hmeas (h_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _), show X₁ u ω - X₂ u ω = _ from hω]
        exact hpt3 _ _ _)
    have h_three : ∫ ω, ‖X₁ u ω - X₂ u ω‖ ^ 2 ∂μ ≤
        3 * E₀ + 3 * ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ := by
      have h12_i : Integrable (fun ω ↦ 3 * ‖X₀₁ ω - X₀₂ ω‖ ^ 2 +
          3 * ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2) μ :=
        (hi_0.const_mul 3).add (hi_d.const_mul 3)
      have hrhs_eq : 3 * E₀ + 3 * ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ +
          3 * ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ =
          ∫ ω, (3 * ‖X₀₁ ω - X₀₂ ω‖ ^ 2 + 3 * ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 +
            3 * ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2) ∂μ := by
        rw [integral_add h12_i (hi_i.const_mul 3),
          integral_add (hi_0.const_mul 3) (hi_d.const_mul 3),
          integral_const_mul, integral_const_mul, integral_const_mul]
      rw [hrhs_eq]
      exact integral_mono_ae hi_lhs (h12_i.add (hi_i.const_mul 3))
        (h_ae.mono fun ω hω ↦ by
          dsimp only; rw [show X₁ u ω - X₂ u ω = _ from hω]; exact hpt3 _ _ _)
    have hb_band : ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
        (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have hi_ba : ∀ a : Fin d, IntegrableOn (fun z ↦ (Δb a z) ^ 2)
          (Set.Ioc 0 u ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun a ↦
        (Lp.memLp (Δb a)).integrable_sq.integrableOn
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_ba a, multiBandEnergy,
        ← integral_const_mul]
      refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_ba a)
        ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _).integrableOn
        (ae_restrict_of_ae ?_)
      have hb_ae : ∀ a : Fin d, ⇑(Δb a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ S.drift z.1 z.2 (X₁ z.1 z.2) a - S.drift z.1 z.2 (X₂ z.1 z.2) a := fun a ↦ by
        filter_upwards [Lp.coeFn_sub (bZ₁ a) (bZ₂ a), hX₁.drift_ae a, hX₂.drift_ae a]
          with z hs h1 h2
        exact hs.trans (by rw [Pi.sub_apply, h1, h2])
      filter_upwards [ae_all_iff.mpr hb_ae, hZ_sub_ae] with z hbz hz
      have hsum : ∑ a : Fin d, (Δb a z) ^ 2 =
          ‖S.drift z.1 z.2 (X₁ z.1 z.2) - S.drift z.1 z.2 (X₂ z.1 z.2)‖ ^ 2 := by
        rw [EuclideanSpace.real_norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by rw [hbz a, PiLp.sub_apply]
      rw [hsum, hz]
      have hlip := (S.drift_lipschitz z.1 z.2).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
      rw [dist_eq_norm, dist_eq_norm] at hlip
      change ‖S.drift z.1 z.2 (X₁ z.1 z.2) - S.drift z.1 z.2 (X₂ z.1 z.2)‖ ^ 2 ≤
        (S.driftLip : ℝ) ^ 2 * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2
      nlinarith [norm_nonneg (S.drift z.1 z.2 (X₁ z.1 z.2) - S.drift z.1 z.2 (X₂ z.1 z.2)),
        norm_nonneg (X₁ z.1 z.2 - X₂ z.1 z.2), (S.driftLip : ℝ≥0).coe_nonneg]
    have hH_band : ∑ a : Fin d, ∑ j : Fin m, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
        (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have hi_Ha : ∀ j a, IntegrableOn (fun z ↦ (ΔH a j z) ^ 2)
          (Set.Ioc 0 u ×ˢ Set.univ) (trimMeasureT (μ := μ) T ℱ) := fun j a ↦
        (Lp.memLp (ΔH a j)).integrable_sq.integrableOn
      rw [Finset.sum_comm]
      have h_each : ∀ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
          (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
          (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := fun j ↦ by
        rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_Ha j a, multiBandEnergy,
          ← integral_const_mul]
        refine setIntegral_mono_ae_restrict (integrable_finsetSum Finset.univ fun a _ ↦ hi_Ha j a)
          ((Lp.memLp (Z₁ - Z₂)).norm.integrable_sq.const_mul _).integrableOn
          (ae_restrict_of_ae ?_)
        have hH_ae : ∀ a : Fin d, ⇑(ΔH a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun z ↦ S.diff z.1 z.2 (X₁ z.1 z.2) j a - S.diff z.1 z.2 (X₂ z.1 z.2) j a :=
          fun a ↦ by
          filter_upwards [Lp.coeFn_sub (HZ₁ a j) (HZ₂ a j), hX₁.diff_ae a j, hX₂.diff_ae a j]
            with z hs h1 h2
          exact hs.trans (by rw [Pi.sub_apply, h1, h2])
        filter_upwards [ae_all_iff.mpr hH_ae, hZ_sub_ae] with z hHz hz
        have hsum : ∑ a : Fin d, (ΔH a j z) ^ 2 =
            ‖S.diff z.1 z.2 (X₁ z.1 z.2) j - S.diff z.1 z.2 (X₂ z.1 z.2) j‖ ^ 2 := by
          rw [EuclideanSpace.real_norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by rw [hHz a, PiLp.sub_apply]
        rw [hsum, hz]
        have hlip := (S.diff_lipschitz z.1 z.2 j).dist_le_mul (X₁ z.1 z.2) (X₂ z.1 z.2)
        rw [dist_eq_norm, dist_eq_norm] at hlip
        change ‖S.diff z.1 z.2 (X₁ z.1 z.2) j - S.diff z.1 z.2 (X₂ z.1 z.2) j‖ ^ 2 ≤
          (S.diffLip : ℝ) ^ 2 * ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2
        nlinarith [norm_nonneg (S.diff z.1 z.2 (X₁ z.1 z.2) j - S.diff z.1 z.2 (X₂ z.1 z.2) j),
          norm_nonneg (X₁ z.1 z.2 - X₂ z.1 z.2), (S.diffLip : ℝ≥0).coe_nonneg]
      calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
            (ΔH a j z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ)
          ≤ ∑ _j : Fin m, (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) :=
            Finset.sum_le_sum fun j _ ↦ h_each j
        _ = (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hd_bnd : ∫ ω, ‖multiDriftProcess T ℱ Δb u ω‖ ^ 2 ∂μ ≤
        (T : ℝ) * (S.driftLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      have h0 := multiDriftProcess_norm_sq_sub_le T ℱ Δb (zero_le (a := u)) huT
      simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
      refine h0.trans ?_
      have hnn : 0 ≤ ∑ a : Fin d, ∫ z in Set.Ioc 0 u ×ˢ Set.univ,
          (Δb a z) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) :=
        Finset.sum_nonneg fun _ _ ↦ setIntegral_nonneg
          (measurableSet_predictable_Ioc_prod 0 u MeasurableSet.univ) fun _ _ ↦ sq_nonneg _
      have h1 := (mul_le_mul_of_nonneg_right (by exact_mod_cast huT : (u : ℝ) ≤ T) hnn).trans
        (mul_le_mul_of_nonneg_left hb_band (by positivity))
      linarith
    have hi_bnd : ∫ ω, ‖multiItoIntegralAt hW T ΔH u ω‖ ^ 2 ∂μ ≤
        (m : ℝ) * (S.diffLip : ℝ) ^ 2 * multiBandEnergy T u (Z₁ - Z₂) := by
      rw [multiItoIntegralAt_isometry hW T ΔH huT]; exact hH_band
    dsimp only [K]
    linarith
  -- Apply `timeMeasure_gronwall_le` to `φ(s) = multiBandEnergy T s (Z₁ - Z₂)`.
  have hZ_prod_int : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2)
      ((timeMeasureT T).prod μ) := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2) :=
      (hX₁.predictable.sub hX₂.predictable).norm.pow 2
    have hti : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2)
        (trimMeasureT (μ := μ) T ℱ) :=
      (hX₁.memLp.sub hX₂.memLp).norm.integrable_sq
    refine ⟨(hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2‖ₑ ∂((timeMeasureT T).prod μ) < ⊤
    rw [← lintegral_trim ℱ.predictable_le_prod hsm.enorm]
    exact hti.2
  have hφ_bound : ∀ s ≤ T,
      multiBandEnergy T s (Z₁ - Z₂) ≤ 3 * (T : ℝ) * E₀ * Real.exp (K * (s : ℝ)) := by
    refine timeMeasure_gronwall_le (M := ‖Z₁ - Z₂‖ ^ 2) (by positivity) hK_nn
      (integrable_multiBandEnergy T T (Z₁ - Z₂))
      (fun s _ ↦ multiBandEnergy_le_norm_sq T s (Z₁ - Z₂))
      (fun s hsT ↦ ?_)
    have hbe := multiBandEnergy_eq_slices T hsT (Z₁ - Z₂) hZ_sub_ae
    have hfin_s : timeMeasure (Set.Ioc (0 : ℝ≥0) s) ≠ ⊤ := by
      rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top
    have hs_int : IntegrableOn (fun u : ℝ≥0 ↦ ∫ ω, ‖X₁ u ω - X₂ u ω‖ ^ 2 ∂μ)
        (Set.Ioc 0 s) timeMeasure :=
      (hZ_prod_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hsT) le_rfl) le_rfl)).integral_prod_left
    have hconst_i : IntegrableOn (fun _ : ℝ≥0 ↦ 3 * E₀) (Set.Ioc 0 s) timeMeasure :=
      integrableOn_const (hs := hfin_s)
    have hrhs_int : IntegrableOn (fun u : ℝ≥0 ↦ 3 * E₀ + K * multiBandEnergy T u (Z₁ - Z₂))
        (Set.Ioc 0 s) timeMeasure :=
      hconst_i.add ((integrable_multiBandEnergy T s (Z₁ - Z₂)).const_mul K)
    have hmono := setIntegral_mono_on hs_int hrhs_int measurableSet_Ioc
      fun u hu ↦ hslice u (hu.2.trans hsT)
    have hrhs_eq : (∫ u in Set.Ioc (0 : ℝ≥0) s,
        (3 * E₀ + K * multiBandEnergy T u (Z₁ - Z₂)) ∂timeMeasure) =
        3 * E₀ * (s : ℝ) + K * ∫ u in Set.Ioc (0 : ℝ≥0) s,
          multiBandEnergy T u (Z₁ - Z₂) ∂timeMeasure := by
      rw [integral_add hconst_i ((integrable_multiBandEnergy T s (Z₁ - Z₂)).const_mul K),
        setIntegral_const, smul_eq_mul, integral_const_mul,
        Measure.real, timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal s.coe_nonneg]
      ring
    rw [hbe]
    have hst : 3 * E₀ * (s : ℝ) ≤ 3 * (T : ℝ) * E₀ := by
      nlinarith [NNReal.coe_le_coe.mpr hsT]
    linarith
  intro t ht
  have h1 := hslice t ht
  have h2 := hφ_bound t ht
  have h3 : Real.exp (K * (t : ℝ)) ≤ Real.exp (K * (T : ℝ)) :=
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (NNReal.coe_le_coe.mpr ht) hK_nn)
  have h2' : multiBandEnergy T t (Z₁ - Z₂) ≤ 3 * (T : ℝ) * E₀ * Real.exp (K * (T : ℝ)) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
  have h4 := h1.trans (add_le_add_right (mul_le_mul_of_nonneg_left h2' hK_nn) (3 * E₀))
  dsimp only [E₀] at h4
  linarith

end Verification

section ValueRegularity

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}

/-- **16.11 Global spatial Lipschitz regularity of the multidimensional stochastic value function.**
If for every admissible control `u ∈ adm`, the controlled trajectories satisfy the `L²` stability
bound `𝔼[‖X₁(t) - X₂(t)‖] ≤ exp(L_s * t) * ‖x₁ - x₂‖` and the costs `(ℓ, g)`
are uniformly spatial-Lipschitz, then the value function `V(x) = inf_{u ∈ adm} J(x, u)` is
globally Lipschitz
on `MultiState d`. This differs from [flemingrishel1975] (Chapter VI) by abstracting the `L²`
trajectory sensitivity directly for arbitrary `d`-dimensional controlled diffusions. -/
@[main_result, cite flemingrishel1975 "Chapter VI, Value function Lipschitz regularity"
  (relation := adapted)]
theorem multi_hjb_value_lipschitz {Adm : Type*} {T L_s L_ℓ L_g : ℝ}
    (hT : 0 ≤ T) (hL_ℓ : 0 ≤ L_ℓ) (hL_g : 0 ≤ L_g)
    (X : MultiState d → Adm → ℝ → Ω → MultiState d)
    (ℓ : ℝ → MultiState d → Adm → Ω → ℝ)
    (g : MultiState d → ℝ)
    (J : MultiState d → Adm → ℝ)
    (hJ_def : ∀ x u, J x u = (∫ ω, g (X x u T ω) ∂μ) +
      ∫ s in Ioc (0 : ℝ) T, (∫ ω, ℓ s (X x u s ω) u ω ∂μ))
    (hstab : ∀ x₁ x₂ u, ∀ s ∈ Icc (0 : ℝ) T,
      ∫ ω, ‖X x₁ u s ω - X x₂ u s ω‖ ∂μ ≤ Real.exp (L_s * s) * ‖x₁ - x₂‖)
    (hℓ_lip : ∀ s ∈ Ioc (0 : ℝ) T, ∀ y₁ y₂ u ω,
      |ℓ s y₁ u ω - ℓ s y₂ u ω| ≤ L_ℓ * ‖y₁ - y₂‖)
    (hg_lip : ∀ y₁ y₂, |g y₁ - g y₂| ≤ L_g * ‖y₁ - y₂‖)
    (hg_int : ∀ x u, Integrable (fun ω ↦ g (X x u T ω)) μ)
    (hX_int : ∀ x₁ x₂ u, ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ ‖X x₁ u s ω - X x₂ u s ω‖) μ)
    (hℓ_int : ∀ x u, ∀ s ∈ Ioc (0 : ℝ) T,
      Integrable (fun ω ↦ ℓ s (X x u s ω) u ω) μ)
    (hℓ_s_int : ∀ x u,
      Integrable (fun s ↦ ∫ ω, ℓ s (X x u s ω) u ω ∂μ) (volume.restrict (Ioc 0 T)))
    (hL_s_pos : 0 ≤ L_s)
    (hAdm_ne : Nonempty Adm) (hbdd : ∀ x, BddBelow (range (J x)))
    (x₁ x₂ : MultiState d) :
    |sInf (range (J x₁)) - sInf (range (J x₂))| ≤
      (L_g + L_ℓ * T) * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by
  let K : ℝ := (L_g + L_ℓ * T) * Real.exp (L_s * T) * ‖x₁ - x₂‖
  have hcost : ∀ u : Adm, |J x₁ u - J x₂ u| ≤ K := fun u ↦ by
    rw [hJ_def x₁ u, hJ_def x₂ u]
    have hg_d : |(∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ| ≤
        L_g * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by
      rw [← integral_sub (hg_int x₁ u) (hg_int x₂ u)]
      calc |∫ ω, (g (X x₁ u T ω) - g (X x₂ u T ω)) ∂μ|
          ≤ ∫ ω, |g (X x₁ u T ω) - g (X x₂ u T ω)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g (X x₁ u T ω) - g (X x₂ u T ω))
        _ ≤ ∫ ω, L_g * ‖X x₁ u T ω - X x₂ u T ω‖ ∂μ :=
            integral_mono ((hg_int x₁ u).sub (hg_int x₂ u)).norm
              ((hX_int x₁ x₂ u T ⟨hT, le_rfl⟩).const_mul L_g) fun ω ↦ hg_lip _ _
        _ = L_g * ∫ ω, ‖X x₁ u T ω - X x₂ u T ω‖ ∂μ := integral_const_mul _ _
        _ ≤ L_g * (Real.exp (L_s * T) * ‖x₁ - x₂‖) :=
            mul_le_mul_of_nonneg_left (hstab x₁ x₂ u T ⟨hT, le_rfl⟩) hL_g
        _ = L_g * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by ring
    have hℓ_d : |(∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
          ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ| ≤
        L_ℓ * T * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by
      rw [← integral_sub (hℓ_s_int x₁ u) (hℓ_s_int x₂ u)]
      have hpt : ∀ s ∈ Ioc (0 : ℝ) T,
          |(∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
              ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ| ≤
            L_ℓ * Real.exp (L_s * T) * ‖x₁ - x₂‖ := fun s hs ↦ by
        rw [← integral_sub (hℓ_int x₁ u s hs) (hℓ_int x₂ u s hs)]
        calc |∫ ω, (ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω) ∂μ|
            ≤ ∫ ω, |ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun ω ↦ ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω)
          _ ≤ ∫ ω, L_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ∂μ :=
              integral_mono ((hℓ_int x₁ u s hs).sub (hℓ_int x₂ u s hs)).norm
                ((hX_int x₁ x₂ u s ⟨hs.1.le, hs.2⟩).const_mul L_ℓ) fun ω ↦ hℓ_lip s hs _ _ u ω
          _ = L_ℓ * ∫ ω, ‖X x₁ u s ω - X x₂ u s ω‖ ∂μ := integral_const_mul _ _
          _ ≤ L_ℓ * (Real.exp (L_s * s) * ‖x₁ - x₂‖) :=
              mul_le_mul_of_nonneg_left (hstab x₁ x₂ u s ⟨hs.1.le, hs.2⟩) hL_ℓ
          _ ≤ L_ℓ * (Real.exp (L_s * T) * ‖x₁ - x₂‖) := by
              refine mul_le_mul_of_nonneg_left ?_ hL_ℓ
              refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
              exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hs.2 hL_s_pos)
          _ = L_ℓ * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by ring
      calc |∫ s in Ioc (0 : ℝ) T,
              ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
                ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ)|
          ≤ ∫ s in Ioc (0 : ℝ) T,
              |(∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
                ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ| := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s ↦
                (∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
                  ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ)
        _ ≤ ∫ _ in Ioc (0 : ℝ) T, (L_ℓ * Real.exp (L_s * T) * ‖x₁ - x₂‖) :=
            integral_mono_ae ((hℓ_s_int x₁ u).sub (hℓ_s_int x₂ u)).norm
              (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hpt s hs)
        _ = L_ℓ * T * Real.exp (L_s * T) * ‖x₁ - x₂‖ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
              ENNReal.toReal_ofReal hT]
            ring
    have htri := abs_add_le
      ((∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ)
      ((∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
        ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ)
    have hrew : ((∫ ω, g (X x₁ u T ω) ∂μ) +
          ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
        ((∫ ω, g (X x₂ u T ω) ∂μ) +
          ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) =
        ((∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ) +
        ((∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
          ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) := by ring
    rw [hrew]
    dsimp only [K]
    linarith
  have h12 : sInf (range (J x₁)) ≤ sInf (range (J x₂)) + K := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : Nonempty Adm := hAdm_ne
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (J x₂))
      (lt_add_of_pos_right (sInf (range (J x₂))) hε)
    have hcs := csInf_le (hbdd x₁) ⟨u, rfl⟩
    have hd := (le_abs_self _).trans (hcost u)
    linarith
  have h21 : sInf (range (J x₂)) ≤ sInf (range (J x₁)) + K := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : Nonempty Adm := hAdm_ne
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (J x₁))
      (lt_add_of_pos_right (sInf (range (J x₁))) hε)
    have hcs := csInf_le (hbdd x₂) ⟨u, rfl⟩
    have hd := (neg_le_abs _).trans (hcost u)
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **16.11 Global spatial Lipschitz regularity directly from controlled multidimensional SDE
solutions.** Connects `multi_sde_initial_l2_stability` directly to the stochastic optimal control
value function `V(x) = inf_u J(x, u)`: given any family of controlled SDEs
`S : Adm → NonautonomousMultiSDEData ℱ μ d m` with uniform Lipschitz bounds `(Lb, Lσ)`, actual
strong solutions `IsMultiSDESolution`, and uniformly spatial-Lipschitz costs `(ℓ, g)`, the value
function is globally Lipschitz with an explicit Grönwall constant depending only on
`(T, m, Lb, Lσ, L_ℓ, L_g)`. -/
theorem multi_hjb_value_lipschitz_of_sde [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0} {Lb Lσ : ℝ≥0}
    {Adm : Type*} {L_ℓ L_g : ℝ} (hL_ℓ : 0 ≤ L_ℓ) (hL_g : 0 ≤ L_g)
    (S : Adm → NonautonomousMultiSDEData ℱ μ d m)
    (hLb : ∀ u, (S u).driftLip ≤ Lb) (hLσ : ∀ u, (S u).diffLip ≤ Lσ)
    (X : MultiState d → Adm → ℝ≥0 → Ω → MultiState d)
    (bZ : MultiState d → Adm → Fin d → PredictableL2 μ ℱ T)
    (HZ : MultiState d → Adm → Fin d → Fin m → PredictableL2 μ ℱ T)
    (hX : ∀ x u, IsMultiSDESolution hW T (S u) (fun _ ↦ x) (X x u) (bZ x u) (HZ x u))
    (ℓ : ℝ≥0 → MultiState d → Adm → Ω → ℝ)
    (g : MultiState d → ℝ) (J : MultiState d → Adm → ℝ)
    (hJ_def : ∀ x u, J x u = (∫ ω, g (X x u T ω) ∂μ) +
      ∫ s in Set.Ioc (0 : ℝ≥0) T, (∫ ω, ℓ s (X x u s ω) u ω ∂μ) ∂timeMeasure)
    (hℓ_lip : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, ∀ y₁ y₂ u ω,
      |ℓ s y₁ u ω - ℓ s y₂ u ω| ≤ L_ℓ * ‖y₁ - y₂‖)
    (hg_lip : ∀ y₁ y₂, |g y₁ - g y₂| ≤ L_g * ‖y₁ - y₂‖)
    (hg_int : ∀ x u, Integrable (fun ω ↦ g (X x u T ω)) μ)
    (hℓ_int : ∀ x u, ∀ s ∈ Set.Ioc (0 : ℝ≥0) T, Integrable (fun ω ↦ ℓ s (X x u s ω) u ω) μ)
    (hℓ_s_int : ∀ x u, Integrable (fun s : ℝ≥0 ↦ ∫ ω, ℓ s (X x u s ω) u ω ∂μ)
      (timeMeasure.restrict (Set.Ioc 0 T)))
    (hAdm_ne : Nonempty Adm) (hbdd : ∀ x, BddBelow (range (J x)))
    (x₁ x₂ : MultiState d) :
    let K : ℝ := 3 * ((T : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2)
    let C : ℝ := Real.sqrt (3 * (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))))
    |sInf (range (J x₁)) - sInf (range (J x₂))| ≤ (L_g + L_ℓ * (T : ℝ)) * C * ‖x₁ - x₂‖ := by
  intro K C
  have hK_nn : 0 ≤ K := by dsimp [K]; positivity
  have hC_nn : 0 ≤ C := Real.sqrt_nonneg _
  -- Derive uniform `L¹` initial-state stability from `multi_sde_initial_l2_stability` + CS.
  have hstab1 : ∀ u : Adm, ∀ t ≤ T,
      Integrable (fun ω ↦ ‖X x₁ u t ω - X x₂ u t ω‖) μ ∧
        ∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ∂μ ≤ C * ‖x₁ - x₂‖ := fun u t ht ↦ by
    have hL2 := multi_sde_initial_l2_stability hW (S u)
      (memLp_const x₁) (memLp_const x₂) (hX x₁ u) (hX x₂ u) t ht
    have hKu_le : 3 * ((T : ℝ) * ((S u).driftLip : ℝ) ^ 2 +
        (m : ℝ) * ((S u).diffLip : ℝ) ^ 2) ≤ K := by
      dsimp only [K]
      have h1 : ((S u).driftLip : ℝ) ^ 2 ≤ (Lb : ℝ) ^ 2 :=
        pow_le_pow_left₀ (S u).driftLip.coe_nonneg (by exact_mod_cast hLb u) 2
      have h2 : ((S u).diffLip : ℝ) ^ 2 ≤ (Lσ : ℝ) ^ 2 :=
        pow_le_pow_left₀ (S u).diffLip.coe_nonneg (by exact_mod_cast hLσ u) 2
      nlinarith [T.coe_nonneg, Nat.cast_nonneg (α := ℝ) m]
    have hL2_K : ∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ^ 2 ∂μ ≤ C ^ 2 * ‖x₁ - x₂‖ ^ 2 := by
      have hE₀ : ∫ ω, ‖(fun _ : Ω ↦ x₁) ω - (fun _ : Ω ↦ x₂) ω‖ ^ 2 ∂μ = ‖x₁ - x₂‖ ^ 2 := by
        simp [integral_const]
      rw [hE₀] at hL2
      have hfac : 3 * (1 + 3 * ((T : ℝ) * ((S u).driftLip : ℝ) ^ 2 +
            (m : ℝ) * ((S u).diffLip : ℝ) ^ 2) * (T : ℝ) *
            Real.exp (3 * ((T : ℝ) * ((S u).driftLip : ℝ) ^ 2 +
              (m : ℝ) * ((S u).diffLip : ℝ) ^ 2) * (T : ℝ))) ≤
          3 * (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))) := by
        have hKu_nn : 0 ≤ 3 * ((T : ℝ) * ((S u).driftLip : ℝ) ^ 2 +
            (m : ℝ) * ((S u).diffLip : ℝ) ^ 2) := by positivity
        have hexp := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hKu_le T.coe_nonneg)
        have hprod := mul_le_mul (mul_le_mul_of_nonneg_right hKu_le T.coe_nonneg) hexp
          (Real.exp_nonneg _) (mul_nonneg hK_nn T.coe_nonneg)
        linarith
      rw [Real.sq_sqrt (by positivity : 0 ≤ 3 * (1 + K * (T : ℝ) * Real.exp (K * (T : ℝ))))]
      exact hL2.trans (mul_le_mul_of_nonneg_right hfac (sq_nonneg _))
    have hdiff_mem : MemLp (fun ω ↦ ‖X x₁ u t ω - X x₂ u t ω‖) 2 μ := by
      have h1 : MemLp (fun ω ↦ X x₁ u t ω) 2 μ :=
        (multiItoProcess_memLp hW T (memLp_const x₁) (bZ x₁ u) (HZ x₁ u) ht).ae_eq
          ((hX x₁ u).equation.mono fun ω hω ↦ (hω t ht).symm)
      have h2 : MemLp (fun ω ↦ X x₂ u t ω) 2 μ :=
        (multiItoProcess_memLp hW T (memLp_const x₂) (bZ x₂ u) (HZ x₂ u) ht).ae_eq
          ((hX x₂ u).equation.mono fun ω hω ↦ (hω t ht).symm)
      exact (h1.sub h2).norm
    refine ⟨hdiff_mem.integrable one_le_two, ?_⟩
    have hcs : (∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ∂μ) ^ 2 ≤
        ∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ^ 2 ∂μ := by
      have hv := variance_nonneg (fun ω ↦ ‖X x₁ u t ω - X x₂ u t ω‖) μ
      rw [variance_eq_integral hdiff_mem.aemeasurable] at hv
      have hsq : ∫ ω, (‖X x₁ u t ω - X x₂ u t ω‖ -
            ∫ ω', ‖X x₁ u t ω' - X x₂ u t ω'‖ ∂μ) ^ 2 ∂μ =
          (∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ^ 2 ∂μ) -
            (∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ∂μ) ^ 2 := by
        set m1 : ℝ := ∫ ω', ‖X x₁ u t ω' - X x₂ u t ω'‖ ∂μ
        have h1 := hdiff_mem.integrable one_le_two
        have h2 := hdiff_mem.integrable_sq
        have hrew : (fun ω ↦ (‖X x₁ u t ω - X x₂ u t ω‖ - m1) ^ 2) =
            fun ω ↦ ‖X x₁ u t ω - X x₂ u t ω‖ ^ 2 -
              2 * m1 * ‖X x₁ u t ω - X x₂ u t ω‖ + m1 ^ 2 := by ext ω; ring
        have h12_i : Integrable (fun ω ↦ ‖X x₁ u t ω - X x₂ u t ω‖ ^ 2 -
            2 * m1 * ‖X x₁ u t ω - X x₂ u t ω‖) μ := h2.sub (h1.const_mul _)
        rw [hrew, integral_add h12_i (integrable_const _),
          integral_sub h2 (h1.const_mul _), integral_const_mul, integral_const]
        simp only [probReal_univ, one_smul]
        ring
      linarith
    have hsq_le : (∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ∂μ) ^ 2 ≤ (C * ‖x₁ - x₂‖) ^ 2 := by
      rw [mul_pow]; exact hcs.trans hL2_K
    have hnn_l : 0 ≤ ∫ ω, ‖X x₁ u t ω - X x₂ u t ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    nlinarith [mul_nonneg hC_nn (norm_nonneg (x₁ - x₂))]
  let B : ℝ := (L_g + L_ℓ * (T : ℝ)) * C * ‖x₁ - x₂‖
  have hcost : ∀ u : Adm, |J x₁ u - J x₂ u| ≤ B := fun u ↦ by
    rw [hJ_def x₁ u, hJ_def x₂ u]
    have hg_d : |(∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ| ≤
        L_g * C * ‖x₁ - x₂‖ := by
      rw [← integral_sub (hg_int x₁ u) (hg_int x₂ u)]
      have ⟨hiT, hsT⟩ := hstab1 u T le_rfl
      calc |∫ ω, (g (X x₁ u T ω) - g (X x₂ u T ω)) ∂μ|
          ≤ ∫ ω, |g (X x₁ u T ω) - g (X x₂ u T ω)| ∂μ := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun ω ↦ g (X x₁ u T ω) - g (X x₂ u T ω))
        _ ≤ ∫ ω, L_g * ‖X x₁ u T ω - X x₂ u T ω‖ ∂μ :=
            integral_mono ((hg_int x₁ u).sub (hg_int x₂ u)).norm (hiT.const_mul L_g)
              fun ω ↦ hg_lip _ _
        _ = L_g * ∫ ω, ‖X x₁ u T ω - X x₂ u T ω‖ ∂μ := integral_const_mul _ _
        _ ≤ L_g * (C * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hsT hL_g
        _ = L_g * C * ‖x₁ - x₂‖ := by ring
    have hℓ_d : |(∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ ∂timeMeasure) -
          ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ ∂timeMeasure| ≤
        L_ℓ * (T : ℝ) * C * ‖x₁ - x₂‖ := by
      rw [← integral_sub (hℓ_s_int x₁ u) (hℓ_s_int x₂ u)]
      have hpt : ∀ s ∈ Set.Ioc (0 : ℝ≥0) T,
          |(∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) - ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ| ≤
            L_ℓ * C * ‖x₁ - x₂‖ := fun s hs ↦ by
        rw [← integral_sub (hℓ_int x₁ u s hs) (hℓ_int x₂ u s hs)]
        have ⟨hiS, hsS⟩ := hstab1 u s hs.2
        calc |∫ ω, (ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω) ∂μ|
            ≤ ∫ ω, |ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω| ∂μ := by
              simpa only [Real.norm_eq_abs] using
                norm_integral_le_integral_norm
                  (fun ω ↦ ℓ s (X x₁ u s ω) u ω - ℓ s (X x₂ u s ω) u ω)
          _ ≤ ∫ ω, L_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ∂μ :=
              integral_mono ((hℓ_int x₁ u s hs).sub (hℓ_int x₂ u s hs)).norm (hiS.const_mul L_ℓ)
                fun ω ↦ hℓ_lip s hs _ _ u ω
          _ = L_ℓ * ∫ ω, ‖X x₁ u s ω - X x₂ u s ω‖ ∂μ := integral_const_mul _ _
          _ ≤ L_ℓ * (C * ‖x₁ - x₂‖) := mul_le_mul_of_nonneg_left hsS hL_ℓ
          _ = L_ℓ * C * ‖x₁ - x₂‖ := by ring
      calc |∫ s in Set.Ioc (0 : ℝ≥0) T,
              ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) - ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) ∂timeMeasure|
          ≤ ∫ s in Set.Ioc (0 : ℝ≥0) T,
              |(∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) -
                ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ| ∂timeMeasure := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun s : ℝ≥0 ↦
                (∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) - ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ)
        _ ≤ ∫ _ in Set.Ioc (0 : ℝ≥0) T, (L_ℓ * C * ‖x₁ - x₂‖) ∂timeMeasure :=
            integral_mono_ae ((hℓ_s_int x₁ u).sub (hℓ_s_int x₂ u)).norm
              (integrableOn_const (hs := by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
              (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hpt s hs)
        _ = L_ℓ * (T : ℝ) * C * ‖x₁ - x₂‖ := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
              ENNReal.toReal_ofReal T.coe_nonneg]; ring
    have htri := abs_add_le
      ((∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ)
      ((∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ ∂timeMeasure) -
        ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ ∂timeMeasure)
    have hrew : ((∫ ω, g (X x₁ u T ω) ∂μ) +
          ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ ∂timeMeasure) -
        ((∫ ω, g (X x₂ u T ω) ∂μ) +
          ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ ∂timeMeasure) =
        ((∫ ω, g (X x₁ u T ω) ∂μ) - ∫ ω, g (X x₂ u T ω) ∂μ) +
        ((∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ ∂timeMeasure) -
          ∫ s in Set.Ioc (0 : ℝ≥0) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ ∂timeMeasure) := by ring
    rw [hrew]; dsimp only [B]; linarith
  have h12 : sInf (range (J x₁)) ≤ sInf (range (J x₂)) + B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : Nonempty Adm := hAdm_ne
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (J x₂)) (lt_add_of_pos_right (sInf (range (J x₂))) hε)
    have hcs := csInf_le (hbdd x₁) ⟨u, rfl⟩
    have hd := (le_abs_self _).trans (hcost u)
    linarith
  have h21 : sInf (range (J x₂)) ≤ sInf (range (J x₁)) + B := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have : Nonempty Adm := hAdm_ne
    obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
      (Set.range_nonempty (J x₁)) (lt_add_of_pos_right (sInf (range (J x₁))) hε)
    have hcs := csInf_le (hbdd x₂) ⟨u, rfl⟩
    have hd := (neg_le_abs _).trans (hcost u)
    linarith
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- **16.11 Global midpoint semiconcavity of the multidimensional stochastic value function.**
If controlled trajectories are affine in the initial state
(`X((x₁+x₂)/2) = (X(x₁)+X(x₂))/2` a.s.), satisfy the `L²` difference estimate
`𝔼[‖X₁(t) - X₂(t)‖²] ≤ exp(2 L_s t) ‖x₁ - x₂‖²`, and costs
`(ℓ, g)` are semiconcave with constants `(c_ℓ, c_g)`, then `V(x) = inf_u J(x, u)` is globally
midpoint semiconcave on `MultiState d`. -/
theorem multi_hjb_value_semiconcave {Adm : Type*} {T L_s c_ℓ c_g : ℝ}
    (hT : 0 ≤ T) (hL_s : 0 ≤ L_s) (hc_ℓ : 0 ≤ c_ℓ) (hc_g : 0 ≤ c_g)
    (X : MultiState d → Adm → ℝ → Ω → MultiState d)
    (ℓ : ℝ → MultiState d → Adm → Ω → ℝ)
    (g : MultiState d → ℝ)
    (J : MultiState d → Adm → ℝ)
    (hJ_def : ∀ x u, J x u = (∫ ω, g (X x u T ω) ∂μ) +
      ∫ s in Ioc (0 : ℝ) T, (∫ ω, ℓ s (X x u s ω) u ω ∂μ))
    (haff : ∀ x₁ x₂ u s, ∀ᵐ ω ∂μ,
      X ((1 / 2 : ℝ) • (x₁ + x₂)) u s ω =
        (1 / 2 : ℝ) • (X x₁ u s ω + X x₂ u s ω))
    (hstab2 : ∀ x₁ x₂ u, ∀ s ∈ Ioc (0 : ℝ) T,
      ∫ ω, ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2 ∂μ ≤
        Real.exp (2 * L_s * s) * ‖x₁ - x₂‖ ^ 2)
    (hstab2T : ∀ x₁ x₂ u,
      ∫ ω, ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2 ∂μ ≤
        Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2)
    (hℓ_sc : ∀ s ∈ Ioc (0 : ℝ) T, ∀ y₁ y₂ u ω,
      (ℓ s y₁ u ω + ℓ s y₂ u ω) / 2 - c_ℓ * ‖y₁ - y₂‖ ^ 2 ≤
        ℓ s ((1 / 2 : ℝ) • (y₁ + y₂)) u ω)
    (hg_sc : ∀ y₁ y₂,
      (g y₁ + g y₂) / 2 - c_g * ‖y₁ - y₂‖ ^ 2 ≤ g ((1 / 2 : ℝ) • (y₁ + y₂)))
    (hg_int : ∀ x u, Integrable (fun ω ↦ g (X x u T ω)) μ)
    (hX2_int : ∀ x₁ x₂ u, ∀ s ∈ Ioc (0 : ℝ) T,
      Integrable (fun ω ↦ ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2) μ)
    (hX2T_int : ∀ x₁ x₂ u, Integrable (fun ω ↦ ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2) μ)
    (hℓ_int : ∀ x u, ∀ s ∈ Ioc (0 : ℝ) T,
      Integrable (fun ω ↦ ℓ s (X x u s ω) u ω) μ)
    (hℓ_s_int : ∀ x u,
      Integrable (fun s ↦ ∫ ω, ℓ s (X x u s ω) u ω ∂μ) (volume.restrict (Ioc 0 T)))
    (hAdm_ne : Nonempty Adm) (hbdd : ∀ x, BddBelow (range (J x)))
    (x₁ x₂ : MultiState d) :
    (sInf (range (J x₁)) + sInf (range (J x₂))) / 2 -
        (c_g + c_ℓ * T) * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2 ≤
      sInf (range (J ((1 / 2 : ℝ) • (x₁ + x₂)))) := by
  let xm : MultiState d := (1 / 2 : ℝ) • (x₁ + x₂)
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have : Nonempty Adm := hAdm_ne
  obtain ⟨_, ⟨u, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt
    (Set.range_nonempty (J xm))
    (lt_add_of_pos_right (sInf (range (J xm))) hε)
  have hg_le : ((∫ ω, g (X x₁ u T ω) ∂μ) + ∫ ω, g (X x₂ u T ω) ∂μ) / 2 -
      c_g * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2 ≤ ∫ ω, g (X xm u T ω) ∂μ := by
    have hi_lhs : Integrable (fun ω ↦ (g (X x₁ u T ω) + g (X x₂ u T ω)) / 2 -
        c_g * ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2) μ :=
      (((hg_int x₁ u).add (hg_int x₂ u)).div_const 2).sub ((hX2T_int x₁ x₂ u).const_mul c_g)
    have hm : ∫ ω, ((g (X x₁ u T ω) + g (X x₂ u T ω)) / 2 -
        c_g * ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2) ∂μ ≤ ∫ ω, g (X xm u T ω) ∂μ := by
      refine integral_mono_ae hi_lhs (hg_int xm u) ?_
      filter_upwards [haff x₁ x₂ u T] with ω hω
      rw [show X xm u T ω = (1 / 2 : ℝ) • (X x₁ u T ω + X x₂ u T ω) from hω]
      exact hg_sc _ _
    have hm_eq : ∫ ω, ((g (X x₁ u T ω) + g (X x₂ u T ω)) / 2 -
        c_g * ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2) ∂μ =
        ((∫ ω, g (X x₁ u T ω) ∂μ) + ∫ ω, g (X x₂ u T ω) ∂μ) / 2 -
          c_g * ∫ ω, ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2 ∂μ := by
      have hi1 : Integrable (fun ω ↦ (g (X x₁ u T ω) + g (X x₂ u T ω)) / 2) μ :=
        ((hg_int x₁ u).add (hg_int x₂ u)).div_const 2
      have hi2 : Integrable (fun ω ↦ c_g * ‖X x₁ u T ω - X x₂ u T ω‖ ^ 2) μ :=
        (hX2T_int x₁ x₂ u).const_mul c_g
      rw [integral_sub hi1 hi2, integral_div, integral_add (hg_int x₁ u) (hg_int x₂ u),
        integral_const_mul]
    rw [hm_eq] at hm
    have hs := mul_le_mul_of_nonneg_left (hstab2T x₁ x₂ u) hc_g
    linarith
  have hℓ_le : ((∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
        ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
      c_ℓ * T * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2 ≤
      ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X xm u s ω) u ω ∂μ := by
    have hpt : ∀ s ∈ Ioc (0 : ℝ) T,
        ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
            ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
          c_ℓ * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2 ≤
          ∫ ω, ℓ s (X xm u s ω) u ω ∂μ := fun s hs ↦ by
      have hi_lhs : Integrable
          (fun ω ↦ (ℓ s (X x₁ u s ω) u ω + ℓ s (X x₂ u s ω) u ω) / 2 -
            c_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2) μ :=
        (((hℓ_int x₁ u s hs).add (hℓ_int x₂ u s hs)).div_const 2).sub
          ((hX2_int x₁ x₂ u s hs).const_mul c_ℓ)
      have hm : ∫ ω, ((ℓ s (X x₁ u s ω) u ω + ℓ s (X x₂ u s ω) u ω) / 2 -
          c_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2) ∂μ ≤
          ∫ ω, ℓ s (X xm u s ω) u ω ∂μ := by
        refine integral_mono_ae hi_lhs (hℓ_int xm u s hs) ?_
        filter_upwards [haff x₁ x₂ u s] with ω hω
        rw [show X xm u s ω = (1 / 2 : ℝ) • (X x₁ u s ω + X x₂ u s ω) from hω]
        exact hℓ_sc s hs _ _ u ω
      have hm_eq : ∫ ω, ((ℓ s (X x₁ u s ω) u ω + ℓ s (X x₂ u s ω) u ω) / 2 -
          c_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2) ∂μ =
          ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
            ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
            c_ℓ * ∫ ω, ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2 ∂μ := by
        have hi1 : Integrable
            (fun ω ↦ (ℓ s (X x₁ u s ω) u ω + ℓ s (X x₂ u s ω) u ω) / 2) μ :=
          ((hℓ_int x₁ u s hs).add (hℓ_int x₂ u s hs)).div_const 2
        have hi2 : Integrable (fun ω ↦ c_ℓ * ‖X x₁ u s ω - X x₂ u s ω‖ ^ 2) μ :=
          (hX2_int x₁ x₂ u s hs).const_mul c_ℓ
        rw [integral_sub hi1 hi2, integral_div,
          integral_add (hℓ_int x₁ u s hs) (hℓ_int x₂ u s hs), integral_const_mul]
      rw [hm_eq] at hm
      have hs1 := mul_le_mul_of_nonneg_left (hstab2 x₁ x₂ u s hs) hc_ℓ
      have hs2 : Real.exp (2 * L_s * s) ≤ Real.exp (2 * L_s * T) :=
        Real.exp_le_exp.mpr (by nlinarith [hs.2, hL_s])
      have hs3 := mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖x₁ - x₂‖)
      have hs4 := mul_le_mul_of_nonneg_left hs3 hc_ℓ
      linarith
    have hi_s : IntegrableOn (fun s ↦
        ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
            ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
          c_ℓ * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2) (Ioc 0 T) :=
      (((hℓ_s_int x₁ u).add (hℓ_s_int x₂ u)).div_const 2).sub
        (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    have hm := integral_mono_ae hi_s (hℓ_s_int xm u)
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hpt s hs)
    have hm_eq : ∫ s in Ioc (0 : ℝ) T,
        (((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
            ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
          c_ℓ * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2) =
        ((∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
          ∫ s in Ioc (0 : ℝ) T, ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2 -
          T * (c_ℓ * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2) := by
      have hi1 : Integrable (fun s ↦
          ((∫ ω, ℓ s (X x₁ u s ω) u ω ∂μ) +
            ∫ ω, ℓ s (X x₂ u s ω) u ω ∂μ) / 2)
          (volume.restrict (Ioc 0 T)) :=
        ((hℓ_s_int x₁ u).add (hℓ_s_int x₂ u)).div_const 2
      have hi2 : Integrable (fun _ : ℝ ↦ c_ℓ * Real.exp (2 * L_s * T) * ‖x₁ - x₂‖ ^ 2)
          (volume.restrict (Ioc 0 T)) :=
        integrableOn_const (hs := measure_Ioc_lt_top.ne)
      rw [integral_sub hi1 hi2, integral_div, integral_add (hℓ_s_int x₁ u) (hℓ_s_int x₂ u),
        setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc, sub_zero,
        ENNReal.toReal_ofReal hT]
    rw [hm_eq] at hm
    linarith
  have h1 : sInf (range (J x₁)) ≤ J x₁ u := csInf_le (hbdd x₁) ⟨u, rfl⟩
  have h2 : sInf (range (J x₂)) ≤ J x₂ u := csInf_le (hbdd x₂) ⟨u, rfl⟩
  rw [hJ_def x₁ u] at h1
  rw [hJ_def x₂ u] at h2
  rw [hJ_def xm u] at hlt
  linarith

end ValueRegularity

end MultiHJB

end OptimizationDynamics.OptimalControl.Stochastic
