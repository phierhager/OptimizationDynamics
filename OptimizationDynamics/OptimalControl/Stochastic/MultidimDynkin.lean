/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledSDE
public import OptimizationDynamics.Probability.Multidim.ItoFormula
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional Controlled Dynkin Formula and Viscosity DPP (`16.09`)

This module lifts the scalar stochastic dynamic programming derivation (`16.09`) to arbitrary
Euclidean dimension `d : ℕ` and arbitrary driving Brownian dimension `m : ℕ`:

1. `multidimControlledGenerator`: the multidimensional controlled elliptic diffusion generator
   `L^a φ(t, x) = ⟨∇φ(t, x), b(t, x, a)⟩ + ½ Tr(D²φ(t, x) · σ(t, x, a) σ(t, x, a)ᵀ)`.
2. `multidim_controlled_dynkin_td`: exact time-dependent controlled Itô–Dynkin expectation formula
   over arbitrary subintervals `[t₀, t₁] ⊆ [0, T]` and `C^{1,2}` test functions.
3. `multidimHJBHamiltonian`, `IsMultidimViscositySubsolution`, `IsMultidimViscositySupersolution`,
   and `IsMultidimViscositySolution`: multidimensional parabolic Crandall–Lions second-order
   viscosity formulation matching the sign convention of `GeneratorHJB.lean`.
4. `multidim_dpp_implies_viscosity_subsolution`, `multidim_dpp_implies_viscosity_supersolution`,
   and `multidim_dpp_implies_viscosity_solution`: non-smooth derivation of the multidimensional
   second-order HJB viscosity solution property directly from the two-sided dynamic programming
   principle, without assuming differentiability of the value function `V`.
5. `multidim_viscosity_classical_hjb`: when `V` is `C^{1,2}`, being a viscosity solution yields
   the exact pointwise backward stochastic HJB PDE `-∂_t V - H(t, x, ∇V, D²V) = 0`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

section GeneratorAndDynkin

variable {d m : ℕ} {U : Type*}

/-- Multidimensional controlled elliptic diffusion generator
`L^a φ(t, x) = ∑_i ∂_i φ · b_i(t, x, a) + ½ ∑_j ∑_{i,k} ∂²_{ik} φ · σ_{ij}(t, x, a) σ_{kj}(t, x, a)`
acting on first and second Fréchet derivatives `(p, Q)`. -/
def multidimControlledGenerator
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (t : ℝ) (x : MultiState d) (a : U)
    (p : MultiState d →L[ℝ] ℝ)
    (Q : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ)) : ℝ :=
  (∑ i : Fin d, p (basisVec d i) * b t x a i) +
    (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
      Q (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k

/-- Coordinate diffusion matrix `σ(t, x, a) ∈ ℝ^{d × m}` for deterministic coefficients. -/
def detDiffMatrix
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (t : ℝ) (x : MultiState d) (a : U) : Matrix (Fin d) (Fin m) ℝ :=
  Matrix.of fun i j ↦ σ t x a j i

/-- Trace equivalence rewriting `multidimControlledGenerator` via `Tr(D²f · (σ σᵀ))`. -/
lemma multidimControlledGenerator_eq_trace
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (F : MultiItoSmoothData d) (t : ℝ) (x : MultiState d) (a : U) :
    multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) =
      (∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i) +
        (1 / 2 : ℝ) * Matrix.trace (F.hessianMatrix t x *
          (detDiffMatrix σ t x a * (detDiffMatrix σ t x a)ᵀ)) := by
  unfold multidimControlledGenerator MultiItoSmoothData.hessianMatrix detDiffMatrix
  congr 1; congr 1
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.of_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

/-- Multidimensional backward stochastic HJB Hamiltonian
`H(t, x, p, Q) = inf_{a ∈ U_set} (L^a φ(t, x) + ℓ(t, x, a))`. -/
def multidimHJBHamiltonian
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (t : ℝ) (x : MultiState d)
    (p : MultiState d →L[ℝ] ℝ)
    (Q : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ)) : ℝ :=
  sInf ((fun a ↦ multidimControlledGenerator b σ t x a p Q + ℓ t x a) '' U_set)

lemma continuous_multidimControlledGenerator_action [TopologicalSpace U]
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (t : ℝ) (x : MultiState d)
    (hb_cont : Continuous (fun a ↦ b t x a))
    (hσ_cont : ∀ j, Continuous (fun a ↦ σ t x a j))
    (p : MultiState d →L[ℝ] ℝ)
    (Q : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ)) :
    Continuous (fun a : U ↦ multidimControlledGenerator b σ t x a p Q) := by
  unfold multidimControlledGenerator
  refine (continuous_finsetSum Finset.univ fun i _ ↦
    continuous_const.mul ((continuous_apply i).comp
      ((PiLp.continuous_ofLp 2 _).comp hb_cont))).add
    (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
      continuous_finsetSum Finset.univ fun i _ ↦
        continuous_finsetSum Finset.univ fun k _ ↦
          (continuous_const.mul ((continuous_apply i).comp
            ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))).mul
          ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))))

lemma multidimHJBHamiltonian_le [TopologicalSpace U]
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUc : IsCompact U_set)
    (t : ℝ) (x : MultiState d)
    (hb_cont : Continuous (fun a ↦ b t x a))
    (hσ_cont : ∀ j, Continuous (fun a ↦ σ t x a j))
    (hℓ_cont : Continuous (fun a ↦ ℓ t x a))
    {a : U} (ha : a ∈ U_set)
    (p : MultiState d →L[ℝ] ℝ)
    (Q : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ)) :
    multidimHJBHamiltonian b σ ℓ U_set t x p Q ≤
      multidimControlledGenerator b σ t x a p Q + ℓ t x a :=
  csInf_le
    ((hUc.image ((continuous_multidimControlledGenerator_action b σ t x hb_cont hσ_cont p Q).add
      hℓ_cont)).bddBelow)
    ⟨a, ha, rfl⟩

/-- Degenerate ellipticity of the multidimensional controlled HJB Hamiltonian: if `Q₁ ≤ Q₂` on
every rank-one positive semidefinite outer product `v ⊗ v`, then `H(t, x, p, Q₁) ≤ H(t, x, p, Q₂)`.
-/
theorem multidimHJBHamiltonian_degenerateElliptic [TopologicalSpace U]
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUne : U_set.Nonempty) (hUc : IsCompact U_set)
    (t : ℝ) (x : MultiState d)
    (hb_cont : Continuous (fun a ↦ b t x a))
    (hσ_cont : ∀ j, Continuous (fun a ↦ σ t x a j))
    (hℓ_cont : Continuous (fun a ↦ ℓ t x a))
    (p : MultiState d →L[ℝ] ℝ)
    (Q₁ Q₂ : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ))
    (hQ : ∀ v : MultiState d, Q₁ v v ≤ Q₂ v v) :
    multidimHJBHamiltonian b σ ℓ U_set t x p Q₁ ≤
      multidimHJBHamiltonian b σ ℓ U_set t x p Q₂ := by
  have hbilin (Q : MultiState d →L[ℝ] (MultiState d →L[ℝ] ℝ)) (v : MultiState d) :
      ∑ i : Fin d, ∑ k : Fin d, Q (basisVec d i) (basisVec d k) * v i * v k = Q v v := by
    have hv : v = ∑ i : Fin d, v i • basisVec d i := by
      ext r
      change v.ofLp r = (∑ i : Fin d, v.ofLp i • basisVec d i).ofLp r
      simp [basisVec, Pi.single_apply, Finset.sum_ite_eq]
    have h1 : Q v v = ∑ i : Fin d, ∑ k : Fin d,
        Q (basisVec d i) (basisVec d k) * v i * v k := by
      conv_lhs => rw [hv]
      rw [map_sum]
      simp only [sum_apply, map_sum, map_smul, smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
    exact h1.symm
  refine le_csInf (hUne.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  refine (multidimHJBHamiltonian_le b σ ℓ hUc t x hb_cont hσ_cont hℓ_cont ha p Q₁).trans ?_
  unfold multidimControlledGenerator
  have h2 : ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        Q₁ (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k ≤
      ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        Q₂ (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k :=
    Finset.sum_le_sum fun j _ ↦ by
      rw [hbilin Q₁ (σ t x a j), hbilin Q₂ (σ t x a j)]
      exact hQ (σ t x a j)
  linarith

private lemma ae_slice_of_ae_trim {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} (T : ℝ≥0)
    {f g : ℝ≥0 × Ω → ℝ}
    (hf : StronglyMeasurable[ℱ.predictable] f) (hg : StronglyMeasurable[ℱ.predictable] g)
    (hae : f =ᵐ[trimMeasureT (μ := μ) T ℱ] g) :
    ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T), f (s, ω) = g (s, ω) := by
  have hset : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | f z ≠ g z} :=
    (measurableSet_eq_fun hf.measurable hg.measurable).compl
  have hprod : f =ᵐ[(timeMeasureT T).prod μ] g := by
    rw [Filter.EventuallyEq, ae_iff]
    change (timeMeasureT T).prod μ {z | f z ≠ g z} = 0
    rw [← trim_measurableSet_eq ℱ.predictable_le_prod hset]
    exact ae_iff.mp hae
  have hswap : (fun p : Ω × ℝ≥0 ↦ f (p.2, p.1)) =ᵐ[μ.prod (timeMeasureT T)]
      fun p : Ω × ℝ≥0 ↦ g (p.2, p.1) :=
    (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T))
      |>.quasiMeasurePreserving.ae_eq_comp hprod
  exact Measure.ae_ae_of_ae_prod hswap

lemma basisVec_norm_eq_one (i : Fin d) : ‖basisVec d i‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [basisVec]

private lemma integrable_clm_mul_l2 {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsFiniteMeasure ν] {c g : α → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hc_m : AEStronglyMeasurable c ν) (hc_bd : ∀ a, |c a| ≤ B)
    (hg : MemLp g 2 ν) : Integrable (fun a ↦ c a * g a) ν := by
  refine ((hg.integrable one_le_two).norm.const_mul B).mono'
    (hc_m.mul hg.aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul]
  exact mul_le_mul_of_nonneg_right (hc_bd a) (abs_nonneg _)

private lemma integrable_clm_mul_l2_pair {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {c g₁ g₂ : α → ℝ} {B : ℝ} (_hB : 0 ≤ B)
    (hc_m : AEStronglyMeasurable c ν) (hc_bd : ∀ a, |c a| ≤ B)
    (hg₁ : MemLp g₁ 2 ν) (hg₂ : MemLp g₂ 2 ν) :
    Integrable (fun a ↦ c a * g₁ a * g₂ a) ν := by
  have hp : Integrable (fun a ↦ g₁ a * g₂ a) ν := hg₁.integrable_mul hg₂
  refine (hp.norm.const_mul B).mono' ((hc_m.mul hg₁.aestronglyMeasurable).mul
    hg₂.aestronglyMeasurable) (ae_of_all _ fun a ↦ ?_)
  rw [Real.norm_eq_abs, mul_assoc, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc_bd a) (abs_nonneg _)

/-- **Time-dependent multidimensional controlled Itô–Dynkin expectation formula (`16.09`):**
for any orthogonal filtered Brownian system `(W, ℱ, μ)` in arbitrary dimensions `(d, m)`, any
`t₀ ≤ t₁ ≤ T`, any `C^{1,2}` test function `F : MultiItoSmoothData d`, any controlled predictable
SDE data `C` with admissible control `u`, and any strong solution `X` starting from `X₀ ∈ L²(ℱ₀)`,
`𝔼[F(t₁, X_{t₁}) - F(t₀, X_{t₀})] = 𝔼[∫_{t₀}^{t₁} (∂_t F + L^{u_s} F)(s, X_s) ds]`.

Adapted from [yongzhou1999]: differs from Chapter 4 by formulating the expectation identity for
`MultiItoSmoothData` test functions over arbitrary predictable `L²` controlled SDE solutions. -/
@[main_result, cite yongzhou1999 "Chapter 4, Section 2, multidimensional Dynkin formula"
  (relation := adapted)]
theorem multidim_controlled_dynkin_td
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (F : MultiItoSmoothData d)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {constraint : ℝ≥0 → Ω → Set U} (u : AdmissibleControl ℱ U constraint)
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ T} {HZ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW T (C.toNonautonomousData u.predictable) X₀ X bZ HZ)
    {t₀ t₁ : ℝ≥0} (h01 : t₀ ≤ t₁) (h1T : t₁ ≤ T) :
    ∫ ω, (F.f (t₁ : ℝ) (X t₁ ω) - F.f (t₀ : ℝ) (X t₀ ω)) ∂μ =
      ∫ ω, ∫ s in Set.Ioc t₀ t₁,
        (F.ft (s : ℝ) (X s ω) +
          (∑ a : Fin d, F.fx (s : ℝ) (X s ω) (basisVec d a) *
            C.drift s ω (X s ω) (u.control s ω) a) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
              C.diff s ω (X s ω) (u.control s ω) j a *
              C.diff s ω (X s ω) (u.control s ω) j b') ∂timeMeasure ∂μ := by
  have h0T : t₀ ≤ T := h01.trans h1T
  let Y := multiItoProcess hW T X₀ bZ HZ
  have hXY : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = Y t ω := hX.equation
  have h_b_slice (a : Fin d) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T),
      ⇑(bZ a) (s, ω) = C.drift s ω (X s ω) (u.control s ω) a :=
    ae_slice_of_ae_trim T (Lp.stronglyMeasurable (bZ a))
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (C.drift_predictable hX.predictable u.predictable))
      (hX.drift_ae a)
  have h_H_slice (a : Fin d) (j : Fin m) : ∀ᵐ ω ∂μ, ∀ᵐ s ∂(timeMeasureT T),
      ⇑(HZ a j) (s, ω) = C.diff s ω (X s ω) (u.control s ω) j a :=
    ae_slice_of_ae_trim T (Lp.stronglyMeasurable (HZ a j))
      (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).comp_stronglyMeasurable
        (C.diff_predictable hX.predictable u.predictable j))
      (hX.diff_ae a j)
  have h_bZ_lp : ∀ᵐ ω ∂μ, ∀ a : Fin d, MemLp (fun s ↦ ⇑(bZ a) (s, ω)) 2 (timeMeasureT T) :=
    ae_all_iff.mpr fun a ↦ by
      have hp := memLp_prod_of_lp T ℱ (bZ a)
      filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
        with ω hm hi
      exact (memLp_two_iff_integrable_sq hm).mpr hi
  have h_HZ_lp : ∀ᵐ ω ∂μ, ∀ a : Fin d, ∀ j : Fin m,
      MemLp (fun s ↦ ⇑(HZ a j) (s, ω)) 2 (timeMeasureT T) :=
    ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦ by
      have hp := memLp_prod_of_lp T ℱ (HZ a j)
      filter_upwards [hp.aestronglyMeasurable.prodMk_right, hp.integrable_sq.prod_left_ae]
        with ω hm hi
      exact (memLp_two_iff_integrable_sq hm).mpr hi
  have h_Y_cont : ∀ᵐ ω ∂μ, ContinuousOn (fun t : ℝ≥0 ↦ Y t ω) (Set.Icc 0 T) :=
    multiItoProcess_continuousOn hW T X₀ bZ HZ
  -- Define the combined integrand in terms of `Y, bZ, HZ` so it matches `multi_ito_formula`
  let G (s : ℝ≥0) (ω : Ω) : ℝ :=
    F.ft (s : ℝ) (Y s ω) +
      (∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω)) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω)
  let GX (s : ℝ≥0) (ω : Ω) : ℝ :=
    F.ft (s : ℝ) (X s ω) +
      (∑ a : Fin d, F.fx (s : ℝ) (X s ω) (basisVec d a) *
        C.drift s ω (X s ω) (u.control s ω) a) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (X s ω) (basisVec d a) (basisVec d b') *
          C.diff s ω (X s ω) (u.control s ω) j a *
          C.diff s ω (X s ω) (u.control s ω) j b'
  have h_exp_eq (t : ℝ≥0) (htT : t ≤ T) :
      ∫ ω, F.f (t : ℝ) (Y t ω) ∂μ = ∫ ω, F.f 0 (X₀ ω) ∂μ +
        ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) t, G s ω ∂timeMeasure ∂μ := by
    have he := multi_ito_formula_expectation_of_memLp hW T F hX₀ hX₀_mem bZ HZ htT
    dsimp only at he
    rw [he]
    congr 1
    refine integral_congr_ae ?_
    filter_upwards [h_Y_cont, h_bZ_lp, h_HZ_lp] with ω hYc hbω hHω
    have hsub : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right htT
    have hft_i : Integrable (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω))
        (timeMeasure.restrict (Set.Ioc 0 t)) := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω)) (Set.Icc 0 T) :=
        F.continuous_ft.comp_continuousOn (NNReal.continuous_coe.continuousOn.prodMk hYc)
      exact (hc.integrableOn_compact isCompact_Icc).mono_set
        (hsub.trans Set.Ioc_subset_Icc_self)
    have hfx_i (a : Fin d) : Integrable (fun s : ℝ≥0 ↦
        F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω))
        (timeMeasure.restrict (Set.Ioc 0 t)) := by
      have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)) :=
        ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.fx (s : ℝ) (Y s ω) (basisVec d a)) (Set.Icc 0 T) :=
        (F.continuous_fx.comp_continuousOn
          (NNReal.continuous_coe.continuousOn.prodMk hYc)).clm_apply continuousOn_const
      refine integrable_clm_mul_l2 F.bound_nonneg
        ((hc.mono (hsub.trans Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        (fun s ↦ by
          have := ContinuousLinearMap.le_opNorm (F.fx (s : ℝ) (Y s ω)) (basisVec d a)
          rw [basisVec_norm_eq_one, mul_one] at this
          exact this.trans (F.fx_bound _ _))
        ((hbω a).mono_measure (Measure.restrict_mono hsub le_rfl))
    have hfxx_i (j : Fin m) (a b' : Fin d) : Integrable (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω))
        (timeMeasure.restrict (Set.Ioc 0 t)) := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b')) (Set.Icc 0 T) :=
        ((F.continuous_fxx.comp_continuousOn
          (NNReal.continuous_coe.continuousOn.prodMk hYc)).clm_apply
            continuousOn_const).clm_apply continuousOn_const
      refine integrable_clm_mul_l2_pair F.bound_nonneg
        ((hc.mono (hsub.trans Set.Ioc_subset_Icc_self)).aestronglyMeasurable measurableSet_Ioc)
        (fun s ↦ by
          have h1 := ContinuousLinearMap.le_opNorm
            (F.fxx (s : ℝ) (Y s ω) (basisVec d a)) (basisVec d b')
          have h2 := ContinuousLinearMap.le_opNorm (F.fxx (s : ℝ) (Y s ω)) (basisVec d a)
          rw [basisVec_norm_eq_one, mul_one] at h1 h2
          exact (h1.trans h2).trans (F.fxx_bound _ _))
        ((hHω a j).mono_measure (Measure.restrict_mono hsub le_rfl))
        ((hHω b' j).mono_measure (Measure.restrict_mono hsub le_rfl))
    dsimp only [G, Y]
    symm
    have hsum_b : Integrable (fun s : ℝ≥0 ↦ ∑ a : Fin d,
        F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω))
        (timeMeasure.restrict (Set.Ioc 0 t)) :=
      integrable_finsetSum Finset.univ fun a _ ↦ hfx_i a
    have hsum_H : Integrable (fun s : ℝ≥0 ↦ ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω))
        (timeMeasure.restrict (Set.Ioc 0 t)) :=
      integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_i j a b'
    have hs1 : ∫ s in Set.Ioc (0 : ℝ≥0) t,
        ((F.ft (s : ℝ) (Y s ω) +
          ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω)) +
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω)) ∂timeMeasure =
        (∫ s in Set.Ioc (0 : ℝ≥0) t, (F.ft (s : ℝ) (Y s ω) +
          ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω)) ∂timeMeasure) +
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          (1 / 2 : ℝ) * ∑ j : Fin m, ∑ a : Fin d, ∑ b' : Fin d,
            F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
              ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω) ∂timeMeasure :=
      integral_add (hft_i.add hsum_b) (hsum_H.const_mul (1 / 2 : ℝ))
    have hs2 : ∫ s in Set.Ioc (0 : ℝ≥0) t, (F.ft (s : ℝ) (Y s ω) +
          ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω)) ∂timeMeasure =
        (∫ s in Set.Ioc (0 : ℝ≥0) t, F.ft (s : ℝ) (Y s ω) ∂timeMeasure) +
        ∫ s in Set.Ioc (0 : ℝ≥0) t,
          ∑ a : Fin d, F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω) ∂timeMeasure :=
      integral_add hft_i hsum_b
    rw [hs1, hs2,
      integral_finsetSum Finset.univ fun a _ ↦ hfx_i a,
      integral_const_mul,
      integral_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_i j a b']
    congr 1; congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum Finset.univ fun a _ ↦
      integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_i j a b']
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    exact integral_finsetSum Finset.univ fun b' _ ↦ hfxx_i j a b'
  have hG_int (t : ℝ≥0) (htT : t ≤ T) :
      Integrable (fun ω ↦ ∫ s in Set.Ioc (0 : ℝ≥0) t, G s ω ∂timeMeasure) μ := by
    have hsub : Set.Ioc (0 : ℝ≥0) t ⊆ Set.Ioc (0 : ℝ≥0) T := Set.Ioc_subset_Ioc_right htT
    let μt : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) t)
    have : IsFiniteMeasure μt :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have hνt_le : μt.prod μ ≤ (timeMeasureT T).prod μ :=
      Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl
    have hY_sm : StronglyMeasurable[ℱ.predictable] (Function.uncurry Y) :=
      multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ
    have hY_m : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ (z.1 : ℝ)) (μt.prod μ) :=
      (NNReal.continuous_coe.measurable.comp measurable_fst).aestronglyMeasurable
    have hY_am : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦ Y z.1 z.2) (μt.prod μ) :=
      (hY_sm.mono ℱ.predictable_le_prod).aestronglyMeasurable
    have hft_prod : Integrable (fun z : ℝ≥0 × Ω ↦ F.ft (z.1 : ℝ) (Y z.1 z.2)) (μt.prod μ) :=
      Integrable.of_bound
        (F.continuous_ft.comp_aestronglyMeasurable (hY_m.prodMk hY_am))
        F.bound (ae_of_all _ fun z ↦ (Real.norm_eq_abs _).trans_le (F.ft_bound _ _))
    have hfx_i (a : Fin d) : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) * ⇑(bZ a) z) (μt.prod μ) := by
      have hcm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a)) (μt.prod μ) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec d a)).continuous.comp_aestronglyMeasurable
          (F.continuous_fx.comp_aestronglyMeasurable (hY_m.prodMk hY_am))
      refine integrable_clm_mul_l2 F.bound_nonneg hcm (fun z ↦ ?_)
        ((memLp_prod_of_lp T ℱ (bZ a)).mono_measure hνt_le)
      have := ContinuousLinearMap.le_opNorm (F.fx (z.1 : ℝ) (Y z.1 z.2)) (basisVec d a)
      rw [basisVec_norm_eq_one, mul_one] at this
      exact this.trans (F.fx_bound _ _)
    have hfxx_prod (j : Fin m) (a b' : Fin d) : Integrable (fun z : ℝ≥0 × Ω ↦
        F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b') *
          ⇑(HZ a j) z * ⇑(HZ b' j) z) (μt.prod μ) := by
      have hcm1 : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a)) (μt.prod μ) :=
        (ContinuousLinearMap.apply ℝ (MultiState d →L[ℝ] ℝ)
          (basisVec d a)).continuous.comp_aestronglyMeasurable
            (F.continuous_fxx.comp_aestronglyMeasurable (hY_m.prodMk hY_am))
      have hcm : AEStronglyMeasurable (fun z : ℝ≥0 × Ω ↦
          F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a) (basisVec d b')) (μt.prod μ) :=
        (ContinuousLinearMap.apply ℝ ℝ (basisVec d b')).continuous.comp_aestronglyMeasurable hcm1
      refine integrable_clm_mul_l2_pair F.bound_nonneg hcm (fun z ↦ ?_)
        ((memLp_prod_of_lp T ℱ (HZ a j)).mono_measure hνt_le)
        ((memLp_prod_of_lp T ℱ (HZ b' j)).mono_measure hνt_le)
      have h1 := ContinuousLinearMap.le_opNorm
        (F.fxx (z.1 : ℝ) (Y z.1 z.2) (basisVec d a)) (basisVec d b')
      have h2 := ContinuousLinearMap.le_opNorm (F.fxx (z.1 : ℝ) (Y z.1 z.2)) (basisVec d a)
      rw [basisVec_norm_eq_one, mul_one] at h1 h2
      exact (h1.trans h2).trans (F.fxx_bound _ _)
    have hG_prod : Integrable (fun z : ℝ≥0 × Ω ↦ G z.1 z.2) (μt.prod μ) :=
      (hft_prod.add (integrable_finsetSum Finset.univ fun a _ ↦ hfx_i a)).add
        ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_prod j a b').const_mul (1 / 2 : ℝ))
    exact hG_prod.integral_prod_right
  have h_sub_lhs :
      ∫ ω, (F.f (t₁ : ℝ) (X t₁ ω) - F.f (t₀ : ℝ) (X t₀ ω)) ∂μ =
        ∫ ω, F.f (t₁ : ℝ) (Y t₁ ω) ∂μ - ∫ ω, F.f (t₀ : ℝ) (Y t₀ ω) ∂μ := by
    have hf_lip (t : ℝ) (x y : MultiState d) : |F.f t x - F.f t y| ≤ F.bound * ‖x - y‖ := by
      have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := fun z ↦ F.f t z) (f' := fun z ↦ F.fx t z) (s := Set.univ) (C := F.bound)
        (fun z _ ↦ (F.hasFDerivAt_x t z).hasFDerivWithinAt)
        (fun z _ ↦ F.fx_bound t z) convex_univ (mem_univ y) (mem_univ x)
      simpa [Real.norm_eq_abs] using this
    have hf0 : Integrable (fun ω ↦ F.f 0 (X₀ ω)) μ := by
      have hsm : StronglyMeasurable (fun ω ↦ F.f 0 (X₀ ω)) :=
        (F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
          (hX₀.mono (ℱ.le 0))
      refine ((integrable_const |F.f 0 0|).add
        ((hX₀_mem.integrable one_le_two).norm.const_mul F.bound)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          have h1 := hf_lip 0 (X₀ ω) 0; simp only [sub_zero] at h1
          have h2 : |F.f 0 (X₀ ω)| ≤ |F.f 0 0| + |F.f 0 (X₀ ω) - F.f 0 0| := by
            have := abs_add_le (F.f 0 0) (F.f 0 (X₀ ω) - F.f 0 0)
            simpa only [add_sub_cancel] using this
          exact h2.trans (add_le_add le_rfl h1))
    have hiY (t : ℝ≥0) (htT : t ≤ T) : Integrable (fun ω ↦ F.f (t : ℝ) (Y t ω)) μ := by
      have hY_mem : MemLp (Y t) 2 μ := multiItoProcess_memLp hW T hX₀_mem bZ HZ htT
      have hsm : StronglyMeasurable (fun ω ↦ F.f (t : ℝ) (Y t ω)) :=
        (F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
          (((multiItoProcess_isStronglyPredictable hW T hX₀ bZ HZ).mono
            ℱ.predictable_le_prod).comp_measurable (measurable_prodMk_left (x := t)))
      refine ((integrable_const |F.f (t : ℝ) 0|).add
        ((hY_mem.integrable one_le_two).norm.const_mul F.bound)).mono' hsm.aestronglyMeasurable
        (ae_of_all _ fun ω ↦ by
          rw [Real.norm_eq_abs]
          have h1 := hf_lip (t : ℝ) (Y t ω) 0; simp only [sub_zero] at h1
          have h2 : |F.f (t : ℝ) (Y t ω)| ≤
              |F.f (t : ℝ) 0| + |F.f (t : ℝ) (Y t ω) - F.f (t : ℝ) 0| := by
            have := abs_add_le (F.f (t : ℝ) 0) (F.f (t : ℝ) (Y t ω) - F.f (t : ℝ) 0)
            simpa only [add_sub_cancel] using this
          exact h2.trans (add_le_add le_rfl h1))
    rw [integral_congr_ae (hXY.mono fun ω hω ↦ by rw [hω t₁ h1T, hω t₀ h0T]),
      integral_sub (hiY t₁ h1T) (hiY t₀ h0T)]
  rw [h_sub_lhs, h_exp_eq t₁ h1T, h_exp_eq t₀ h0T]
  have hcancel : (∫ ω, F.f 0 (X₀ ω) ∂μ + ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) t₁, G s ω ∂timeMeasure ∂μ) -
      (∫ ω, F.f 0 (X₀ ω) ∂μ + ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) t₀, G s ω ∂timeMeasure ∂μ) =
      ∫ ω, (∫ s in Set.Ioc (0 : ℝ≥0) t₁, G s ω ∂timeMeasure -
        ∫ s in Set.Ioc (0 : ℝ≥0) t₀, G s ω ∂timeMeasure) ∂μ := by
    rw [integral_sub (hG_int t₁ h1T) (hG_int t₀ h0T)]; ring
  rw [hcancel]
  refine integral_congr_ae ?_
  have h_sb := ae_all_iff.mpr h_b_slice
  have h_sH := ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (h_H_slice a)
  filter_upwards [hXY, h_Y_cont, h_bZ_lp, h_HZ_lp, h_sb, h_sH] with ω hω hYc hbω hHω hωb hωH
  have hGi (sset : Set ℝ≥0) (hsub : sset ⊆ Set.Ioc (0 : ℝ≥0) T) (hm : MeasurableSet sset) :
      Integrable (fun s : ℝ≥0 ↦ G s ω) (timeMeasure.restrict sset) := by
    have hft_i : Integrable (fun s : ℝ≥0 ↦ F.ft (s : ℝ) (Y s ω)) (timeMeasure.restrict sset) :=
      ((F.continuous_ft.comp_continuousOn
        (NNReal.continuous_coe.continuousOn.prodMk hYc)).integrableOn_compact
        isCompact_Icc).mono_set (hsub.trans Set.Ioc_subset_Icc_self)
    have hfx_i (a : Fin d) : Integrable (fun s : ℝ≥0 ↦
        F.fx (s : ℝ) (Y s ω) (basisVec d a) * ⇑(bZ a) (s, ω)) (timeMeasure.restrict sset) := by
      have : IsFiniteMeasure (timeMeasure.restrict sset) :=
        ⟨by
          rw [Measure.restrict_apply_univ]
          exact lt_of_le_of_lt (measure_mono hsub)
            (by rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top)⟩
      have hc : ContinuousOn (fun s : ℝ≥0 ↦ F.fx (s : ℝ) (Y s ω) (basisVec d a)) (Set.Icc 0 T) :=
        (F.continuous_fx.comp_continuousOn
          (NNReal.continuous_coe.continuousOn.prodMk hYc)).clm_apply continuousOn_const
      refine integrable_clm_mul_l2 F.bound_nonneg
        ((hc.mono (hsub.trans Set.Ioc_subset_Icc_self)).aestronglyMeasurable hm)
        (fun s ↦ by
          have := ContinuousLinearMap.le_opNorm (F.fx (s : ℝ) (Y s ω)) (basisVec d a)
          rw [basisVec_norm_eq_one, mul_one] at this
          exact this.trans (F.fx_bound _ _))
        ((hbω a).mono_measure (Measure.restrict_mono hsub le_rfl))
    have hfxx_i (j : Fin m) (a b' : Fin d) : Integrable (fun s : ℝ≥0 ↦
        F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b') *
          ⇑(HZ a j) (s, ω) * ⇑(HZ b' j) (s, ω)) (timeMeasure.restrict sset) := by
      have hc : ContinuousOn (fun s : ℝ≥0 ↦
          F.fxx (s : ℝ) (Y s ω) (basisVec d a) (basisVec d b')) (Set.Icc 0 T) :=
        ((F.continuous_fxx.comp_continuousOn
          (NNReal.continuous_coe.continuousOn.prodMk hYc)).clm_apply
            continuousOn_const).clm_apply continuousOn_const
      refine integrable_clm_mul_l2_pair F.bound_nonneg
        ((hc.mono (hsub.trans Set.Ioc_subset_Icc_self)).aestronglyMeasurable hm)
        (fun s ↦ by
          have h1 := ContinuousLinearMap.le_opNorm
            (F.fxx (s : ℝ) (Y s ω) (basisVec d a)) (basisVec d b')
          have h2 := ContinuousLinearMap.le_opNorm (F.fxx (s : ℝ) (Y s ω)) (basisVec d a)
          rw [basisVec_norm_eq_one, mul_one] at h1 h2
          exact (h1.trans h2).trans (F.fxx_bound _ _))
        ((hHω a j).mono_measure (Measure.restrict_mono hsub le_rfl))
        ((hHω b' j).mono_measure (Measure.restrict_mono hsub le_rfl))
    exact (hft_i.add (integrable_finsetSum Finset.univ fun a _ ↦ hfx_i a)).add
      ((integrable_finsetSum Finset.univ fun j _ ↦ integrable_finsetSum Finset.univ fun a _ ↦
        integrable_finsetSum Finset.univ fun b' _ ↦ hfxx_i j a b').const_mul (1 / 2 : ℝ))
  have hunion : Set.Ioc (0 : ℝ≥0) t₀ ∪ Set.Ioc t₀ t₁ = Set.Ioc (0 : ℝ≥0) t₁ :=
    Set.Ioc_union_Ioc_eq_Ioc zero_le h01
  have hsub01 : Set.Ioc t₀ t₁ ⊆ Set.Ioc (0 : ℝ≥0) T := fun s hs ↦
    ⟨lt_of_le_of_lt zero_le hs.1, hs.2.trans h1T⟩
  have hsplit : ∫ s in Set.Ioc (0 : ℝ≥0) t₁, G s ω ∂timeMeasure =
      ∫ s in Set.Ioc (0 : ℝ≥0) t₀, G s ω ∂timeMeasure +
      ∫ s in Set.Ioc t₀ t₁, G s ω ∂timeMeasure := by
    rw [← hunion]
    exact MeasureTheory.setIntegral_union (Set.Ioc_disjoint_Ioc_of_le le_rfl) measurableSet_Ioc
      (hGi _ (Set.Ioc_subset_Ioc_right h0T) measurableSet_Ioc)
      (hGi _ hsub01 measurableSet_Ioc)
  rw [hsplit, add_sub_cancel_left]
  refine integral_congr_ae ?_
  have hb_sub (a : Fin d) : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc t₀ t₁)),
      ⇑(bZ a) (s, ω) = C.drift s ω (X s ω) (u.control s ω) a :=
    ae_restrict_of_ae_restrict_of_subset hsub01 (hωb a)
  have hH_sub (a : Fin d) (j : Fin m) : ∀ᵐ s ∂(timeMeasure.restrict (Set.Ioc t₀ t₁)),
      ⇑(HZ a j) (s, ω) = C.diff s ω (X s ω) (u.control s ω) j a :=
    ae_restrict_of_ae_restrict_of_subset hsub01 (hωH a j)
  filter_upwards [ae_restrict_mem measurableSet_Ioc,
    ae_all_iff.mpr hb_sub, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (hH_sub a)] with s hs hb hH
  dsimp only [G, GX]
  rw [← hω s (hs.2.trans h1T)]
  simp only [hb, hH]

/-! ### Deterministic controlled multidimensional SDE data and uniform short-time `L²` exit -/

/-- Shifted deterministic controlled Lipschitz SDE data on `[0, h]` corresponding to running
`(b, σ)` starting at time `t₀`. -/
def shiftedDetControlledData
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0}
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    {M₀ : ℝ}
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ M₀)
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ M₀)
    (t₀ : ℝ) : ControlledMultiSDEData ℱ μ d m U where
  drift s _ x a := b (t₀ + (s : ℝ)) x a
  diff s _ x a j := σ (t₀ + (s : ℝ)) x a j
  driftLip := Lb
  diffLip := Lσ
  drift_lipschitz s _ a := hb_lip (t₀ + (s : ℝ)) a
  diff_lipschitz s _ a j := hσ_lip (t₀ + (s : ℝ)) a j
  drift_predictable hX hu :=
    hb_cont.comp_stronglyMeasurable
      (((stronglyMeasurable_const.add (continuous_fst_stronglyPredictable ℱ)).prodMk
        hX).prodMk hu)
  diff_predictable hX hu j :=
    (hσ_cont j).comp_stronglyMeasurable
      (((stronglyMeasurable_const.add (continuous_fst_stronglyPredictable ℱ)).prodMk
        hX).prodMk hu)
  drift_zero_memLp T {u} hu := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ b (t₀ + (z.1 : ℝ)) 0 (u z.1 z.2)) :=
      hb_cont.comp_stronglyMeasurable
        (((stronglyMeasurable_const.add (continuous_fst_stronglyPredictable ℱ)).prodMk
          stronglyMeasurable_const).prodMk hu)
    exact MemLp.of_bound hsm.aestronglyMeasurable M₀ (ae_of_all _ fun z ↦ hb_bd _ _)
  diff_zero_memLp T {u} hu j := by
    have hsm : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ σ (t₀ + (z.1 : ℝ)) 0 (u z.1 z.2) j) :=
      (hσ_cont j).comp_stronglyMeasurable
        (((stronglyMeasurable_const.add (continuous_fst_stronglyPredictable ℱ)).prodMk
          stronglyMeasurable_const).prodMk hu)
    exact MemLp.of_bound hsm.aestronglyMeasurable M₀ (ae_of_all _ fun z ↦ hσ_bd _ _ j)

/-- **Uniform short-time `L²` exit bound:** for any admissible control `u` and any strong solution
`X` of `shiftedDetControlledData` starting deterministically at `x₀` on `[0, h]` (`h ≤ h_max`),
`𝔼‖X_s - x₀‖² ≤ C_exit * s` with a constant `C_exit` independent of `u`, `h`, and `s`. -/
lemma multidim_short_time_l2_exit_bound
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    {Lb Lσ : ℝ≥0}
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    {M₀ : ℝ} (_hM₀ : 0 ≤ M₀)
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ M₀)
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ M₀)
    (t₀ : ℝ) (x₀ : MultiState d) (h_max : ℝ≥0) :
    ∃ C_exit : ℝ, 0 ≤ C_exit ∧
      ∀ (h : ℝ≥0), h ≤ h_max →
      ∀ {constraint : ℝ≥0 → Ω → Set U} (u : AdmissibleControl ℱ U constraint)
        {X : ℝ≥0 → Ω → MultiState d}
        {bZ : Fin d → PredictableL2 μ ℱ h} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h},
      IsMultiSDESolution hW h
        ((shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
          (ℱ := ℱ) (μ := μ)).toNonautonomousData u.predictable)
        (fun _ ↦ x₀) X bZ HZ →
      ∀ s ≤ h, ∫ ω, ‖X s ω - x₀‖ ^ 2 ∂μ ≤ C_exit * (s : ℝ) := by
  let M_state : ℝ := (3 * ‖x₀‖ ^ 2 + 6 * (((h_max : ℝ) ^ 2 + (m : ℝ) * (h_max : ℝ)) * M₀ ^ 2)) *
    Real.exp (6 * ((h_max : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (h_max : ℝ))
  have hM_nn : 0 ≤ M_state := by positivity
  let C_exit : ℝ :=
    2 * ((h_max : ℝ) * (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2) +
      (m : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2))
  refine ⟨C_exit, by positivity, fun h hhmax {constraint} u {X bZ HZ} hX s hs ↦ ?_⟩
  let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
    (ℱ := ℱ) (μ := μ)
  have hX0_m : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x₀) := stronglyMeasurable_const
  have hX0_lp : MemLp (fun _ : Ω ↦ x₀) 2 μ := memLp_const x₀
  -- Step 1: Uniform L² bound on X_r for r ≤ h
  have h_X_mom (r : ℝ≥0) (hr : r ≤ h) : ∫ ω, ‖X r ω‖ ^ 2 ∂μ ≤ M_state := by
    have hmb := multi_sde_l2_moment_bound hW h (C.toNonautonomousData u.predictable) hX0_m hX0_lp
      hX r hr
    have hb0 : ∫ z, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) ≤
        M₀ ^ 2 * (h : ℝ) := by
      have h1 : ∀ z : ℝ≥0 × Ω, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2 ≤ M₀ ^ 2 := fun z ↦
        pow_le_pow_left₀ (norm_nonneg _) (hb_bd _ _) 2
      have h_int := ((C.drift_zero_memLp h u.predictable).norm.integrable_sq)
      calc ∫ z, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ)
          ≤ ∫ _z, M₀ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) :=
            integral_mono h_int (integrable_const _) h1
        _ = M₀ ^ 2 * (h : ℝ) := by
            rw [integral_const, smul_eq_mul, Measure.real, trimMeasureT,
              trim_measurableSet_eq ℱ.predictable_le_prod MeasurableSet.univ,
              ← Set.univ_prod_univ, Measure.prod_prod, timeMeasureT, Measure.restrict_apply_univ,
              MathFin.ItoIntegralL2.timeMeasure_Ioc, measure_univ, mul_one,
              NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal h.coe_nonneg, mul_comm]
    have hσ0 (j : Fin m) :
        ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) ≤
          M₀ ^ 2 * (h : ℝ) := by
      have h1 : ∀ z : ℝ≥0 × Ω, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2 ≤ M₀ ^ 2 := fun z ↦
        pow_le_pow_left₀ (norm_nonneg _) (hσ_bd _ _ j) 2
      have h_int := ((C.diff_zero_memLp h u.predictable j).norm.integrable_sq)
      calc ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ)
          ≤ ∫ _z, M₀ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) :=
            integral_mono h_int (integrable_const _) h1
        _ = M₀ ^ 2 * (h : ℝ) := by
            rw [integral_const, smul_eq_mul, Measure.real, trimMeasureT,
              trim_measurableSet_eq ℱ.predictable_le_prod MeasurableSet.univ,
              ← Set.univ_prod_univ, Measure.prod_prod, timeMeasureT, Measure.restrict_apply_univ,
              MathFin.ItoIntegralL2.timeMeasure_Ioc, measure_univ, mul_one,
              NNReal.coe_zero, sub_zero, ENNReal.toReal_ofReal h.coe_nonneg, mul_comm]
    have hsum_σ : ∑ j : Fin m,
        ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) ≤
        (m : ℝ) * (M₀ ^ 2 * (h : ℝ)) := by
      calc _ ≤ ∑ _j : Fin m, M₀ ^ 2 * (h : ℝ) := Finset.sum_le_sum fun j _ ↦ hσ0 j
        _ = (m : ℝ) * (M₀ ^ 2 * (h : ℝ)) := by simp
    have hh_r : (h : ℝ) ≤ (h_max : ℝ) := hhmax
    have hr_r : (r : ℝ) ≤ (h_max : ℝ) := hr.trans hhmax
    refine hmb.trans ?_
    simp only [integral_const, probReal_univ, one_smul]
    have hbase : 3 * ‖x₀‖ ^ 2 +
        6 * ((h : ℝ) * ∫ z, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2
            ∂(trimMeasureT (μ := μ) h ℱ) +
          ∑ j : Fin m, ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2
            ∂(trimMeasureT (μ := μ) h ℱ)) ≤
        3 * ‖x₀‖ ^ 2 + 6 * (((h_max : ℝ) ^ 2 + (m : ℝ) * (h_max : ℝ)) * M₀ ^ 2) := by
      have hb_h : (h : ℝ) * ∫ z, ‖C.drift z.1 z.2 0 (u.control z.1 z.2)‖ ^ 2
          ∂(trimMeasureT (μ := μ) h ℱ) ≤ (h_max : ℝ) ^ 2 * M₀ ^ 2 := by
        calc _ ≤ (h : ℝ) * (M₀ ^ 2 * (h : ℝ)) := mul_le_mul_of_nonneg_left hb0 h.coe_nonneg
          _ = (h : ℝ) ^ 2 * M₀ ^ 2 := by ring
          _ ≤ (h_max : ℝ) ^ 2 * M₀ ^ 2 :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h.coe_nonneg hh_r 2) (sq_nonneg M₀)
      have hs_h : ∑ j : Fin m, ∫ z, ‖C.diff z.1 z.2 0 (u.control z.1 z.2) j‖ ^ 2
          ∂(trimMeasureT (μ := μ) h ℱ) ≤ (m : ℝ) * (h_max : ℝ) * M₀ ^ 2 := by
        refine hsum_σ.trans ?_
        have := mul_le_mul_of_nonneg_left hh_r (show 0 ≤ (m : ℝ) * M₀ ^ 2 by positivity)
        linarith
      linarith
    have hexp : Real.exp (6 * ((h : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (r : ℝ)) ≤
        Real.exp (6 * ((h_max : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2) * (h_max : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      have h1 : (h : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2 ≤
          (h_max : ℝ) * (Lb : ℝ) ^ 2 + (m : ℝ) * (Lσ : ℝ) ^ 2 := by nlinarith
      nlinarith [mul_le_mul h1 hr_r (by positivity) (by positivity)]
    exact mul_le_mul hbase hexp (Real.exp_pos _).le (by positivity)
  -- Step 2: Increment bound E‖X_s - x₀‖² ≤ 2 E‖drift‖² + 2 E‖ito‖²
  have h_diff_ae : (fun ω ↦ X s ω - x₀) =ᵐ[μ] fun ω ↦
      multiDriftProcess h ℱ bZ s ω + multiItoIntegralAt hW h HZ s ω := by
    filter_upwards [hX.equation] with ω hω
    have hs_eq := hω s hs
    change X s ω = x₀ + multiDriftProcess h ℱ bZ s ω + multiItoIntegralAt hW h HZ s ω at hs_eq
    rw [hs_eq]; abel
  have hd_mem := multiDriftProcess_memLp_sub h ℱ bZ (zero_le (a := s)) hs
  simp only [multiDriftProcess_zero, sub_zero] at hd_mem
  have hi_mem := multiItoIntegralAt_memLp hW h HZ hs
  have h_split : ∫ ω, ‖X s ω - x₀‖ ^ 2 ∂μ ≤
      2 * (∫ ω, ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 ∂μ) +
      2 * (∫ ω, ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2 ∂μ) := by
    have hae_sq : (fun ω ↦ ‖X s ω - x₀‖ ^ 2) =ᵐ[μ]
        fun ω ↦ ‖multiDriftProcess h ℱ bZ s ω + multiItoIntegralAt hW h HZ s ω‖ ^ 2 :=
      h_diff_ae.mono fun ω hω ↦ congrArg (fun v : MultiState d ↦ ‖v‖ ^ 2) hω
    rw [integral_congr_ae hae_sq]
    have hpt (ω : Ω) : ‖multiDriftProcess h ℱ bZ s ω + multiItoIntegralAt hW h HZ s ω‖ ^ 2 ≤
        2 * ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 + 2 * ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2 := by
      have htri := norm_add_le (multiDriftProcess h ℱ bZ s ω) (multiItoIntegralAt hW h HZ s ω)
      have h1 : 0 ≤ ‖multiDriftProcess h ℱ bZ s ω‖ := norm_nonneg _
      have h2 : 0 ≤ ‖multiItoIntegralAt hW h HZ s ω‖ := norm_nonneg _
      have hsq : (‖multiDriftProcess h ℱ bZ s ω‖ + ‖multiItoIntegralAt hW h HZ s ω‖) ^ 2 ≤
          2 * ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 + 2 * ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2 := by
        nlinarith [sq_nonneg (‖multiDriftProcess h ℱ bZ s ω‖ -
          ‖multiItoIntegralAt hW h HZ s ω‖)]
      exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans hsq
    have h_di : Integrable (fun ω ↦ ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2) μ :=
      hd_mem.norm.integrable_sq
    have h_ii : Integrable (fun ω ↦ ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2) μ :=
      hi_mem.norm.integrable_sq
    have h1 : ∫ ω, ‖multiDriftProcess h ℱ bZ s ω + multiItoIntegralAt hW h HZ s ω‖ ^ 2 ∂μ ≤
        ∫ ω, (2 * ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 +
          2 * ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2) ∂μ :=
      integral_mono ((hd_mem.add hi_mem).norm.integrable_sq)
        ((h_di.const_mul 2).add (h_ii.const_mul 2)) hpt
    have hadd_i : ∫ ω, (2 * ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 +
          2 * ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2) ∂μ =
        2 * (∫ ω, ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 ∂μ) +
        2 * (∫ ω, ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2 ∂μ) := by
      rw [integral_add (h_di.const_mul 2) (h_ii.const_mul 2), integral_const_mul,
        integral_const_mul]
    exact h1.trans_eq hadd_i
  -- Coordinate drift L² bound via `multiDriftProcess_norm_sq_sub_le`
  have h_drift_bd : ∫ ω, ‖multiDriftProcess h ℱ bZ s ω‖ ^ 2 ∂μ ≤
      (s : ℝ) * ((h_max : ℝ) * (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2)) := by
    have h0 := multiDriftProcess_norm_sq_sub_le h ℱ bZ (zero_le (a := s)) hs
    simp only [multiDriftProcess_zero, sub_zero, NNReal.coe_zero] at h0
    refine h0.trans ?_
    have h_b_sum : ∑ a : Fin d,
          ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ, (⇑(bZ a) z) ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) =
        ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ,
          ‖C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2)‖ ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) := by
      have hi_a (a : Fin d) : IntegrableOn (fun z : ℝ≥0 × Ω ↦ (⇑(bZ a) z) ^ 2)
          (Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ) (trimMeasureT (μ := μ) h ℱ) :=
        ((Lp.memLp (bZ a)).norm.integrable_sq.congr
          (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])).integrableOn
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_a a]
      refine integral_congr_ae ?_
      have h_all : ∀ᵐ z ∂(trimMeasureT (μ := μ) h ℱ),
          ∀ a : Fin d, ⇑(bZ a) z = C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) a :=
        ae_all_iff.mpr fun a ↦ hX.drift_ae a
      filter_upwards [ae_restrict_of_ae h_all] with z hz
      rw [EuclideanSpace.norm_sq_eq]
      exact Finset.sum_congr rfl fun a _ ↦ by simp [hz a, Real.norm_eq_abs]
    rw [h_b_sum]
    have h_sub_trim : (trimMeasureT (μ := μ) h ℱ).restrict (Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ) =
        trimMeasureT (μ := μ) s ℱ := (trimMeasureT_eq_restrict_of_le hs).symm
    rw [h_sub_trim]
    have h_eq_prod :
        ∫ z, ‖C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2)‖ ^ 2 ∂(trimMeasureT (μ := μ) s ℱ) =
        ∫ r in Set.Ioc (0 : ℝ≥0) s, ∫ ω, ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ∂μ
          ∂timeMeasure := by
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun z : ℝ≥0 × Ω ↦ ‖C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2)‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable
          (C.drift_predictable hX.predictable u.predictable)
      have htrim := integral_trim (μ := (timeMeasureT s).prod μ) ℱ.predictable_le_prod hsm
      have h_all : ∀ᵐ z ∂((timeMeasureT s).prod μ),
          ∑ a : Fin d, (⇑(bZ a) z) ^ 2 =
            ‖C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2)‖ ^ 2 := by
        have h_ae : ∀ᵐ z ∂((timeMeasureT h).prod μ),
            ∀ a : Fin d, ⇑(bZ a) z = C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) a :=
          ae_all_iff.mpr fun a ↦ by
            have hset : MeasurableSet[ℱ.predictable]
                {z : ℝ≥0 × Ω | ⇑(bZ a) z ≠ C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) a} :=
              (measurableSet_eq_fun (Lp.stronglyMeasurable (bZ a)).measurable
                (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
                  (C.drift_predictable hX.predictable u.predictable).measurable)).compl
            rw [ae_iff, ← trim_measurableSet_eq ℱ.predictable_le_prod hset]
            exact ae_iff.mp (hX.drift_ae a)
        have hle : (timeMeasureT s).prod μ ≤ (timeMeasureT h).prod μ :=
          Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl
        filter_upwards [ae_mono hle h_ae] with z hz
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [hz a, Real.norm_eq_abs]
      have h_sum_int : Integrable (fun z : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(bZ a) z) ^ 2)
          ((timeMeasureT s).prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          ((memLp_prod_of_lp h ℱ (bZ a)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl)
              le_rfl)).norm.integrable_sq.congr (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])
      rw [trimMeasureT, ← htrim]
      exact MeasureTheory.integral_prod _ (h_sum_int.congr h_all)
    rw [h_eq_prod]
    have hpt_bd (r : ℝ≥0) (hr : r ≤ h) :
        ∫ ω, ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ∂μ ≤
          2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2 := by
      have h_le (ω : Ω) : ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ≤
          2 * (Lb : ℝ) ^ 2 * ‖X r ω‖ ^ 2 + 2 * M₀ ^ 2 := by
        have hlip := (hb_lip (t₀ + (r : ℝ)) (u.control r ω)).dist_le_mul (X r ω) 0
        rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
        have hb0 := hb_bd (t₀ + (r : ℝ)) (u.control r ω)
        have htri : ‖C.drift r ω (X r ω) (u.control r ω)‖ ≤ (Lb : ℝ) * ‖X r ω‖ + M₀ := by
          have h := norm_add_le (C.drift r ω (X r ω) (u.control r ω) -
            C.drift r ω 0 (u.control r ω)) (C.drift r ω 0 (u.control r ω))
          rw [sub_add_cancel] at h
          exact h.trans (add_le_add hlip hb0)
        nlinarith [sq_nonneg ((Lb : ℝ) * ‖X r ω‖ - M₀), norm_nonneg (X r ω),
          norm_nonneg (C.drift r ω (X r ω) (u.control r ω))]
      have hX_r_int : Integrable (fun ω ↦ ‖X r ω‖ ^ 2) μ := by
        have h_eq : (fun ω ↦ ‖X r ω‖ ^ 2) =ᵐ[μ]
            fun ω ↦ ‖multiItoProcess hW h (fun _ ↦ x₀) bZ HZ r ω‖ ^ 2 :=
          hX.equation.mono fun ω hω ↦ by simp [multiItoProcess, hω r hr]
        exact (multiItoProcess_memLp hW h hX0_lp bZ HZ hr).norm.integrable_sq.congr h_eq.symm
      have hsm_r : StronglyMeasurable
          (fun ω ↦ ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable
          (((C.drift_predictable hX.predictable u.predictable).mono
            ℱ.predictable_le_prod).comp_measurable (measurable_prodMk_left (x := r)))
      have hb_r_int : Integrable (fun ω ↦ ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2) μ :=
        ((hX_r_int.const_mul (2 * (Lb : ℝ) ^ 2)).add (integrable_const (2 * M₀ ^ 2))).mono'
          hsm_r.aestronglyMeasurable
          (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_le ω)
      calc ∫ ω, ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ∂μ
          ≤ ∫ ω, (2 * (Lb : ℝ) ^ 2 * ‖X r ω‖ ^ 2 + 2 * M₀ ^ 2) ∂μ :=
            integral_mono hb_r_int ((hX_r_int.const_mul _).add (integrable_const _)) h_le
        _ = 2 * (Lb : ℝ) ^ 2 * (∫ ω, ‖X r ω‖ ^ 2 ∂μ) + 2 * M₀ ^ 2 := by
            rw [integral_add (hX_r_int.const_mul _) (integrable_const _),
              integral_const_mul, integral_const, probReal_univ, one_smul]
        _ ≤ 2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2 := by nlinarith [h_X_mom r hr]
    have h_int_drift : Integrable (fun r : ℝ≥0 ↦
        ∫ ω, ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ∂μ)
        (timeMeasure.restrict (Set.Ioc 0 s)) := by
      have h_all : ∀ᵐ z ∂((timeMeasureT s).prod μ),
          ∑ a : Fin d, (⇑(bZ a) z) ^ 2 =
            ‖C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2)‖ ^ 2 := by
        have h_ae : ∀ᵐ z ∂((timeMeasureT h).prod μ),
            ∀ a : Fin d, ⇑(bZ a) z = C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) a :=
          ae_all_iff.mpr fun a ↦ by
            have hset : MeasurableSet[ℱ.predictable]
                {z : ℝ≥0 × Ω | ⇑(bZ a) z ≠ C.drift z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) a} :=
              (measurableSet_eq_fun (Lp.stronglyMeasurable (bZ a)).measurable
                (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
                  (C.drift_predictable hX.predictable u.predictable).measurable)).compl
            rw [ae_iff, ← trim_measurableSet_eq ℱ.predictable_le_prod hset]
            exact ae_iff.mp (hX.drift_ae a)
        have hle : (timeMeasureT s).prod μ ≤ (timeMeasureT h).prod μ :=
          Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl
        filter_upwards [ae_mono hle h_ae] with z hz
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [hz a, Real.norm_eq_abs]
      have h_sum_int : Integrable (fun z : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(bZ a) z) ^ 2)
          ((timeMeasureT s).prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          ((memLp_prod_of_lp h ℱ (bZ a)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl)
              le_rfl)).norm.integrable_sq.congr (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])
      refine h_sum_int.integral_prod_left.congr ?_
      filter_upwards [Measure.ae_ae_of_ae_prod h_all] with r hr
      exact integral_congr_ae hr
    have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)) :=
      ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
          exact ENNReal.ofReal_lt_top⟩
    have h_bd := integral_mono_ae h_int_drift
      (integrable_const (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2))
      ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hpt_bd r (hr.2.trans hs))
    rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
      MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
      ENNReal.toReal_ofReal s.coe_nonneg] at h_bd
    have hs_le : (s : ℝ) ≤ (h_max : ℝ) := hs.trans hhmax
    have hK_nn : 0 ≤ 2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2 := by positivity
    calc (s : ℝ) * ∫ r in Set.Ioc (0 : ℝ≥0) s, ∫ ω, ‖C.drift r ω (X r ω) (u.control r ω)‖ ^ 2 ∂μ
          ∂timeMeasure
        ≤ (s : ℝ) * ((s : ℝ) * (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left h_bd s.coe_nonneg
      _ ≤ (s : ℝ) * ((h_max : ℝ) * (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs_le hK_nn) s.coe_nonneg
  -- Coordinate Itô isometry L² bound via `multiItoIntegralAt_isometry`
  have h_ito_bd : ∫ ω, ‖multiItoIntegralAt hW h HZ s ω‖ ^ 2 ∂μ ≤
      (s : ℝ) * ((m : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2)) := by
    rw [multiItoIntegralAt_isometry hW h HZ hs, Finset.sum_comm]
    have h_each_j (j : Fin m) :
        ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ,
            (⇑(HZ a j) z) ^ 2 ∂(trimMeasureT (μ := μ) h ℱ) ≤
          (s : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2) := by
      have hi_a (a : Fin d) : IntegrableOn (fun z : ℝ≥0 × Ω ↦ (⇑(HZ a j) z) ^ 2)
          (Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ) (trimMeasureT (μ := μ) h ℱ) :=
        ((Lp.memLp (HZ a j)).norm.integrable_sq.congr
          (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])).integrableOn
      rw [← integral_finsetSum Finset.univ fun a _ ↦ hi_a a]
      have h_all : ∀ᵐ z ∂(trimMeasureT (μ := μ) h ℱ),
          ∀ a : Fin d, ⇑(HZ a j) z = C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j a :=
        ae_all_iff.mpr fun a ↦ hX.diff_ae a j
      have h_eq_norm :
          ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ, ∑ a : Fin d, (⇑(HZ a j) z) ^ 2
            ∂(trimMeasureT (μ := μ) h ℱ) =
          ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ,
            ‖C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j‖ ^ 2
            ∂(trimMeasureT (μ := μ) h ℱ) :=
        integral_congr_ae ((ae_restrict_of_ae h_all).mono fun z hz ↦ by
          dsimp only
          rw [EuclideanSpace.norm_sq_eq]
          exact Finset.sum_congr rfl fun a _ ↦ by simp [hz a, Real.norm_eq_abs])
      rw [h_eq_norm]
      rw [(trimMeasureT_eq_restrict_of_le hs).symm]
      have hsm : StronglyMeasurable[ℱ.predictable]
          (fun z : ℝ≥0 × Ω ↦ ‖C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j‖ ^ 2) :=
        (continuous_norm.pow 2).comp_stronglyMeasurable
          (C.diff_predictable hX.predictable u.predictable j)
      have htrim := integral_trim (μ := (timeMeasureT s).prod μ) ℱ.predictable_le_prod hsm
      have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) s)) :=
        ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
            exact ENNReal.ofReal_lt_top⟩
      have h_ae_prod : ∀ᵐ z ∂((timeMeasureT s).prod μ),
          ∑ a : Fin d, (⇑(HZ a j) z) ^ 2 =
            ‖C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j‖ ^ 2 := by
        have h_ae : ∀ᵐ z ∂((timeMeasureT h).prod μ),
            ∀ a : Fin d, ⇑(HZ a j) z = C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j a :=
          ae_all_iff.mpr fun a ↦ by
            have hset : MeasurableSet[ℱ.predictable]
                {z : ℝ≥0 × Ω | ⇑(HZ a j) z ≠ C.diff z.1 z.2 (X z.1 z.2) (u.control z.1 z.2) j a} :=
              (measurableSet_eq_fun (Lp.stronglyMeasurable (HZ a j)).measurable
                (((continuous_apply a).comp (PiLp.continuous_ofLp 2 _)).measurable.comp
                  (C.diff_predictable hX.predictable u.predictable j).measurable)).compl
            rw [ae_iff, ← trim_measurableSet_eq ℱ.predictable_le_prod hset]
            exact ae_iff.mp (hX.diff_ae a j)
        have hle : (timeMeasureT s).prod μ ≤ (timeMeasureT h).prod μ :=
          Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl) le_rfl
        filter_upwards [ae_mono hle h_ae] with z hz
        rw [EuclideanSpace.norm_sq_eq]
        exact Finset.sum_congr rfl fun a _ ↦ by simp [hz a, Real.norm_eq_abs]
      have h_sum_int : Integrable (fun z : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(HZ a j) z) ^ 2)
          ((timeMeasureT s).prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          ((memLp_prod_of_lp h ℱ (HZ a j)).mono_measure
            (Measure.prod_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hs) le_rfl)
              le_rfl)).norm.integrable_sq.congr (ae_of_all _ fun z ↦ by simp [Real.norm_eq_abs])
      rw [trimMeasureT, ← htrim, MeasureTheory.integral_prod _ (h_sum_int.congr h_ae_prod)]
      have h_int_d : Integrable (fun r : ℝ≥0 ↦
          ∫ ω, ‖C.diff r ω (X r ω) (u.control r ω) j‖ ^ 2 ∂μ)
          (timeMeasure.restrict (Set.Ioc 0 s)) := by
        refine h_sum_int.integral_prod_left.congr ?_
        filter_upwards [Measure.ae_ae_of_ae_prod h_ae_prod] with r hr
        exact integral_congr_ae hr
      have hpt (r : ℝ≥0) (hr : r ≤ h) :
          ∫ ω, ‖C.diff r ω (X r ω) (u.control r ω) j‖ ^ 2 ∂μ ≤
            2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2 := by
        have h_le (ω : Ω) : ‖C.diff r ω (X r ω) (u.control r ω) j‖ ^ 2 ≤
            2 * (Lσ : ℝ) ^ 2 * ‖X r ω‖ ^ 2 + 2 * M₀ ^ 2 := by
          have hlip := (hσ_lip (t₀ + (r : ℝ)) (u.control r ω) j).dist_le_mul (X r ω) 0
          rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
          have hσ0 := hσ_bd (t₀ + (r : ℝ)) (u.control r ω) j
          have htri : ‖C.diff r ω (X r ω) (u.control r ω) j‖ ≤ (Lσ : ℝ) * ‖X r ω‖ + M₀ := by
            have h := norm_add_le (C.diff r ω (X r ω) (u.control r ω) j -
              C.diff r ω 0 (u.control r ω) j) (C.diff r ω 0 (u.control r ω) j)
            rw [sub_add_cancel] at h
            exact h.trans (add_le_add hlip hσ0)
          nlinarith [sq_nonneg ((Lσ : ℝ) * ‖X r ω‖ - M₀), norm_nonneg (X r ω),
            norm_nonneg (C.diff r ω (X r ω) (u.control r ω) j)]
        have hX_r_int : Integrable (fun ω ↦ ‖X r ω‖ ^ 2) μ := by
          have h_eq : (fun ω ↦ ‖X r ω‖ ^ 2) =ᵐ[μ]
              fun ω ↦ ‖multiItoProcess hW h (fun _ ↦ x₀) bZ HZ r ω‖ ^ 2 :=
            hX.equation.mono fun ω hω ↦ by simp [multiItoProcess, hω r hr]
          exact (multiItoProcess_memLp hW h hX0_lp bZ HZ hr).norm.integrable_sq.congr h_eq.symm
        have hσ_r_int : Integrable (fun ω ↦ ‖C.diff r ω (X r ω) (u.control r ω) j‖ ^ 2) μ :=
          ((hX_r_int.const_mul (2 * (Lσ : ℝ) ^ 2)).add (integrable_const (2 * M₀ ^ 2))).mono'
            ((continuous_norm.pow 2).comp_stronglyMeasurable
              (((C.diff_predictable hX.predictable u.predictable j).mono
                ℱ.predictable_le_prod).comp_measurable
                  (measurable_prodMk_left (x := r)))).aestronglyMeasurable
            (ae_of_all _ fun ω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact h_le ω)
        calc ∫ ω, ‖C.diff r ω (X r ω) (u.control r ω) j‖ ^ 2 ∂μ
            ≤ ∫ ω, (2 * (Lσ : ℝ) ^ 2 * ‖X r ω‖ ^ 2 + 2 * M₀ ^ 2) ∂μ :=
              integral_mono hσ_r_int ((hX_r_int.const_mul _).add (integrable_const _)) h_le
          _ = 2 * (Lσ : ℝ) ^ 2 * (∫ ω, ‖X r ω‖ ^ 2 ∂μ) + 2 * M₀ ^ 2 := by
              rw [integral_add (hX_r_int.const_mul _) (integrable_const _),
                integral_const_mul, integral_const, probReal_univ, one_smul]
          _ ≤ 2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2 := by nlinarith [h_X_mom r hr]
      have h_bd := integral_mono_ae h_int_d
        (integrable_const (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2))
        ((ae_restrict_mem measurableSet_Ioc).mono fun r hr ↦ hpt r (hr.2.trans hs))
      rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
        MathFin.ItoIntegralL2.timeMeasure_Ioc, NNReal.coe_zero, sub_zero,
        ENNReal.toReal_ofReal s.coe_nonneg] at h_bd
      exact h_bd
    calc ∑ j : Fin m, ∑ a : Fin d, ∫ z in Set.Ioc (0 : ℝ≥0) s ×ˢ Set.univ,
            (⇑(HZ a j) z) ^ 2 ∂(trimMeasureT (μ := μ) h ℱ)
        ≤ ∑ _j : Fin m, (s : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2) :=
          Finset.sum_le_sum fun j _ ↦ h_each_j j
      _ = (s : ℝ) * ((m : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2)) := by simp; ring
  calc ∫ ω, ‖X s ω - x₀‖ ^ 2 ∂μ
      ≤ 2 * ((s : ℝ) * ((h_max : ℝ) * (2 * (Lb : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2))) +
        2 * ((s : ℝ) * ((m : ℝ) * (2 * (Lσ : ℝ) ^ 2 * M_state + 2 * M₀ ^ 2))) := by
          linarith [h_split, h_drift_bd, h_ito_bd]
    _ = C_exit * (s : ℝ) := by dsimp [C_exit]; ring

/-- Uniform quadratic growth bound for `∂_t F + L^a F + ℓ` over all `(t, x, a)`. -/
lemma multidim_generator_plus_cost_bound
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {Lb Lσ M₀ Cℓ : ℝ≥0}
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ (M₀ : ℝ))
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ (M₀ : ℝ))
    (hℓ_grow : ∀ t x a, |ℓ t x a| ≤ (Cℓ : ℝ) * (1 + ‖x‖ ^ 2))
    (F : MultiItoSmoothData d) (t : ℝ) (x : MultiState d) (a : U) :
    |F.ft t x + multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a| ≤
      (F.bound + (d : ℝ) * F.bound * ((Lb : ℝ) + (M₀ : ℝ)) +
        (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 * F.bound * (2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) +
        (Cℓ : ℝ)) * (1 + ‖x‖ ^ 2) := by
  have h1 : |F.ft t x| ≤ F.bound := F.ft_bound t x
  have h2 : |∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i| ≤
      (d : ℝ) * F.bound * ((Lb : ℝ) + (M₀ : ℝ)) * (1 + ‖x‖ ^ 2) := by
    calc |∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i|
        ≤ ∑ i : Fin d, |F.fx t x (basisVec d i)| * |b t x a i| :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦ (abs_mul _ _).le)
      _ ≤ ∑ _i : Fin d, F.bound * (((Lb : ℝ) + (M₀ : ℝ)) * (1 + ‖x‖ ^ 2)) := by
          refine Finset.sum_le_sum fun i _ ↦ mul_le_mul ?_ ?_ (abs_nonneg _) F.bound_nonneg
          · have := ContinuousLinearMap.le_opNorm (F.fx t x) (basisVec d i)
            rw [basisVec_norm_eq_one, mul_one] at this; exact this.trans (F.fx_bound t x)
          · have hbi : |b t x a i| ≤ ‖b t x a‖ := by
              have := PiLp.norm_apply_le (b t x a) i; simpa [Real.norm_eq_abs] using this
            have hlip := (hb_lip t a).dist_le_mul x 0
            rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
            have htri : ‖b t x a‖ ≤ (Lb : ℝ) * ‖x‖ + (M₀ : ℝ) := by
              have h := norm_add_le (b t x a - b t 0 a) (b t 0 a); rw [sub_add_cancel] at h
              exact h.trans (add_le_add hlip (hb_bd t a))
            nlinarith [sq_nonneg (‖x‖ - 1), norm_nonneg x, Lb.coe_nonneg, M₀.coe_nonneg]
      _ = _ := by simp; ring
  have h3 : |(1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        F.fxx t x (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k| ≤
      (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 * F.bound *
        (2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2) := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
    have hσ_sq (j : Fin m) : ‖σ t x a j‖ ^ 2 ≤
        (2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2) := by
      have hlip := (hσ_lip t a j).dist_le_mul x 0
      rw [dist_eq_norm, dist_eq_norm, sub_zero] at hlip
      have htri : ‖σ t x a j‖ ≤ (Lσ : ℝ) * ‖x‖ + (M₀ : ℝ) := by
        have h := norm_add_le (σ t x a j - σ t 0 a j) (σ t 0 a j); rw [sub_add_cancel] at h
        exact h.trans (add_le_add hlip (hσ_bd t a j))
      nlinarith [sq_nonneg ((Lσ : ℝ) * ‖x‖ - (M₀ : ℝ)), norm_nonneg x, norm_nonneg (σ t x a j)]
    have hs : |∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
          F.fxx t x (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k| ≤
        (m : ℝ) * (d : ℝ) ^ 2 * F.bound *
          ((2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2)) := by
      calc _ ≤ ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
            |F.fxx t x (basisVec d i) (basisVec d k)| * |σ t x a j i| * |σ t x a j k| :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
              (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ ↦
                (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ by
                  simp only [abs_mul, le_refl])))
        _ ≤ ∑ j : Fin m, ∑ _i : Fin d, ∑ _k : Fin d, F.bound * ‖σ t x a j‖ ^ 2 := by
            refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun i _ ↦
              Finset.sum_le_sum fun k _ ↦ ?_
            have hQ : |F.fxx t x (basisVec d i) (basisVec d k)| ≤ F.bound := by
              have h1 := ContinuousLinearMap.le_opNorm
                (F.fxx t x (basisVec d i)) (basisVec d k)
              have h2 := ContinuousLinearMap.le_opNorm (F.fxx t x) (basisVec d i)
              rw [basisVec_norm_eq_one, mul_one] at h1 h2
              exact (h1.trans h2).trans (F.fxx_bound t x)
            have hsi : |σ t x a j i| ≤ ‖σ t x a j‖ := by
              have := PiLp.norm_apply_le (σ t x a j) i; simpa [Real.norm_eq_abs] using this
            have hsk : |σ t x a j k| ≤ ‖σ t x a j‖ := by
              have := PiLp.norm_apply_le (σ t x a j) k; simpa [Real.norm_eq_abs] using this
            rw [mul_assoc]
            exact mul_le_mul hQ (by
              rw [sq]; exact mul_le_mul hsi hsk (abs_nonneg _) (norm_nonneg _))
              (by positivity) F.bound_nonneg
        _ ≤ ∑ _j : Fin m, (d : ℝ) ^ 2 * (F.bound *
            ((2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) * (1 + ‖x‖ ^ 2))) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            nlinarith [mul_le_mul_of_nonneg_left (hσ_sq j) F.bound_nonneg]
        _ = _ := by simp; ring
    linarith
  have h4 := hℓ_grow t x a
  have h1_le : F.bound ≤ F.bound * (1 + ‖x‖ ^ 2) := by nlinarith [F.bound_nonneg, sq_nonneg ‖x‖]
  dsimp only [multidimControlledGenerator]
  linarith [abs_add_le (F.ft t x + ((∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        F.fxx t x (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k)) (ℓ t x a),
    abs_add_le (F.ft t x) ((∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i) +
      (1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        F.fxx t x (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k),
    abs_add_le (∑ i : Fin d, F.fx t x (basisVec d i) * b t x a i)
      ((1 / 2 : ℝ) * ∑ j : Fin m, ∑ i : Fin d, ∑ k : Fin d,
        F.fxx t x (basisVec d i) (basisVec d k) * σ t x a j i * σ t x a j k)]

end GeneratorAndDynkin

end OptimizationDynamics.OptimalControl.Stochastic
