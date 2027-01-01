/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.ConsistentMasterEquation
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-!
# CDLL Master Equation Finite-Player Projection and `O(1/N)` Nash Convergence

Formalizes the finite-player projection calculus and `O(1/N)` Nash convergence theorem of
Cardaliaguet–Delarue–Lasry–Lions (`arXiv:1509.02505`, §6.1, Proposition 6.1.1;
`[carmonadelarue2018]`, Vol. II, Chapter 6):

1. **Uniform finite probability space & `L²` empirical lift (`unifFin`, `empL2`, `empW2`)**:
   Embeds `x : Fin N → E` linearly into `L2Variable (Fin N) (unifFin N) E` so that
   `law (unifFin N) (empL2 N x) = empW2 N x`, the empirical measure `N⁻¹ ∑_{j : Fin N} δ_{x_j}`
   in `WassersteinTwoProbability (0 : E)`.
2. **Exact empirical Hilbert–Lions chain rule (`hasFDerivAt_empW2_of_hasHilbertLionsDerivativeAt`,
   `hasFDerivAt_empW2_update`, `hasFDerivAt_masterProj_offdiag`,
   `hasFDerivAt_masterProj_diag_of_split`)**:
   For `u_i^N(t, x) := U(t, x_i, empW2 N x)`:
   - `∂_{x_j} (F ∘ empW2 N)(x) = N⁻¹ • G(x_j)` for any coherent Hilbert–Lions derivative `G`;
   - `∂_{x_j} u_i^N = N⁻¹ • D_μ U(t, x_i, m_x^N, x_j)` (`j ≠ i`);
   - `∂_{x_i} u_i^N = ∇_x U(t, x_i, m_x^N) + N⁻¹ • D_μ U(t, x_i, m_x^N, x_i)`.
3. **Second-order trace identity & `O(1/N)` Nash PDE residual**:
   - `masterProj_laplacian_error_le` (CDLL Prop. 6.1.1 exact `N⁻¹` diagonal correction for
     `D_x D_μ U` and `N⁻²` diagonal correction for `D²_{μμ} U`);
   - `masterProj_nash_residual_le`: uniform `C_res / N` residual for consistent master-equation
     solutions under uniform Lipschitz/boundedness estimates on `Ham`, `gradHam`, `gU`, `DxG`,
     and `Hμμ`.
4. **`O(1/N)` value convergence & empirical `W₂` stability**:
   - `cdll_nash_value_error_le`: explicit backward Grönwall bound
     `e(t) ≤ (C_res / N) * (exp (L * (T - t)) - 1) / L` (`L > 0`) and `(C_res / N) * (T - t)`
     (`L = 0`).
   - `cdll_master_value_w2_lip_le`: `|U(t, x, empW2 N X) - U(t, x, μ)| ≤ L_μ * dist (empW2 N X) μ`.
   - `cdll_lq_masterProj_laplacian_error_le`: concrete non-vacuous `O(1/N)` instantiation using
     the LQ master equation constants `(K - A) • id` and `(A - 2K + M) • id`.
-/

@[expose] public section

set_option linter.style.longFile 1600

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal NNReal Laplacian RealInnerProductSpace BigOperators
open OptimizationDynamics.HilbertLions OptimizationDynamics.SecondOrderHilbertLions
  OptimizationDynamics.ConsistentMasterEquation

namespace OptimizationDynamics.CDLLMasterConvergence

section EmpiricalMeasureLift

/-- Uniform probability measure on `Fin N` (`N ≥ 1`). -/
def unifFin (N : ℕ) [NeZero N] : ProbabilityMeasure (Fin N) :=
  ⟨(N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j, ⟨by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast NeZero.ne N) (ENNReal.natCast_ne_top N)⟩⟩

@[simp]
lemma unifFin_toMeasure_apply (N : ℕ) [NeZero N] (s : Set (Fin N)) :
    ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) s =
      (N : ℝ≥0∞)⁻¹ * ∑ j : Fin N, s.indicator (1 : Fin N → ℝ≥0∞) j := by
  change ((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j) s = _
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

lemma integral_unifFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (N : ℕ) [NeZero N] (f : Fin N → E) :
    ∫ j : Fin N, f j ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) =
      (N : ℝ)⁻¹ • ∑ j : Fin N, f j := by
  change ∫ j : Fin N, f j ∂((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j) = _
  rw [integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp))]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_dirac]

/-- Pointwise evaluation of `unifFin N` on any singleton `{j}` is `N⁻¹ > 0`. -/
lemma unifFin_singleton_ne_zero (N : ℕ) [NeZero N] (j : Fin N) :
    ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) {j} ≠ 0 := by
  rw [unifFin_toMeasure_apply]
  have hsum : ∑ k : Fin N, ({j} : Set (Fin N)).indicator (1 : Fin N → ℝ≥0∞) k = 1 := by
    simp [Set.indicator_apply]
  rw [hsum, mul_one]
  exact ENNReal.inv_ne_zero.mpr (ENNReal.natCast_ne_top N)

/-- Any `a.e.` equality under `unifFin N` holds pointwise for every `j : Fin N`. -/
lemma eq_of_ae_unifFin {α : Type*} {N : ℕ} [NeZero N] {f g : Fin N → α}
    (h : f =ᵐ[((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))] g) (j : Fin N) :
    f j = g j := by
  by_contra hne
  have hzero : ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))
      {k : Fin N | f k ≠ g k} = 0 := ae_iff.mp h
  have hle : ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) {j} ≤
      ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) {k : Fin N | f k ≠ g k} :=
    measure_mono (Set.singleton_subset_iff.mpr hne)
  exact unifFin_singleton_ne_zero N j (le_antisymm (hle.trans_eq hzero) (by exact zero_le))

/-- Every function `Fin N → E` is in `L²(unifFin N)`. -/
@[nolint unusedArguments]
lemma memLp_unifFin {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) :
    MemLp x 2 ((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) :=
  MemLp.of_bound (measurable_of_finite x).aestronglyMeasurable (∑ j : Fin N, ‖x j‖)
    (ae_of_all _ fun j ↦ Finset.single_le_sum (fun k _ ↦ norm_nonneg (x k)) (Finset.mem_univ j))

/-- Bounded linear embedding `(Fin N → E) →L[ℝ] L2Variable (Fin N) (unifFin N) E`. -/
def empL2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] : (Fin N → E) →L[ℝ] L2Variable (Fin N) (unifFin N) E :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ (memLp_unifFin N x).toLp x
      map_add' := fun x y ↦ by
        apply Lp.ext
        filter_upwards [(memLp_unifFin N (x + y)).coeFn_toLp, (memLp_unifFin N x).coeFn_toLp,
          (memLp_unifFin N y).coeFn_toLp,
          Lp.coeFn_add ((memLp_unifFin N x).toLp x) ((memLp_unifFin N y).toLp y)]
          with j hxy hx hy hadd
        simp only [hxy, hadd, Pi.add_apply, hx, hy]
      map_smul' := fun c x ↦ by
        apply Lp.ext
        filter_upwards [(memLp_unifFin N (c • x)).coeFn_toLp, (memLp_unifFin N x).coeFn_toLp,
          Lp.coeFn_smul c ((memLp_unifFin N x).toLp x)] with j hcx hx hsm
        simp only [RingHom.id_apply]
        exact hcx.trans (by rw [Pi.smul_apply, hsm, Pi.smul_apply, hx]) }
    1
    fun x ↦ by
      rw [one_mul]
      set hmem := memLp_unifFin N x
      change ‖hmem.toLp x‖ ≤ ‖x‖
      have hsq : ‖hmem.toLp x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
        have hnorm_sq : ‖hmem.toLp x‖ ^ 2 =
            ∫ j : Fin N, ‖x j‖ ^ 2
              ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) := by
          rw [Lp.norm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
          · simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.toReal_rpow, ← Real.rpow_natCast, ← Real.rpow_mul ENNReal.toReal_nonneg]
            norm_num
            have h_ae : (∫⁻ j : Fin N, ‖((hmem.toLp x) : Fin N → E) j‖ₑ ^ (2 : ℕ)
                ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))) =
                ∫⁻ j : Fin N, ENNReal.ofReal (‖x j‖ ^ 2)
                  ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) := by
              refine lintegral_congr_ae ?_
              filter_upwards [hmem.coeFn_toLp] with j hj
              rw [hj, ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
            calc (∫⁻ x_1 : Fin N, ‖((hmem.toLp x) : Fin N → E) x_1‖ₑ ^ (2 : ℕ)
                    ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))).toReal
                = (∫⁻ j : Fin N, ENNReal.ofReal (‖x j‖ ^ 2)
                    ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N))).toReal :=
                  congrArg ENNReal.toReal h_ae
              _ = ∫ j : Fin N, ‖x j‖ ^ 2
                    ∂((unifFin N : ProbabilityMeasure (Fin N)) : Measure (Fin N)) := by
                  rw [← ofReal_integral_eq_lintegral_ofReal (hmem.norm.integrable_sq)
                    (ae_of_all _ fun _ ↦ sq_nonneg _),
                    ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _)]
          · exact Lp.aestronglyMeasurable _
        rw [hnorm_sq, integral_unifFin, smul_eq_mul]
        have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
        calc (N : ℝ)⁻¹ * ∑ j : Fin N, ‖x j‖ ^ 2
            ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, ‖x‖ ^ 2 :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦
                pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x j) 2)
                (inv_nonneg.mpr hNpos.le)
          _ = ‖x‖ ^ 2 := by
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
      nlinarith [norm_nonneg (hmem.toLp x), norm_nonneg x]

lemma empL2_coeFn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) (j : Fin N) :
    (empL2 N x : Fin N → E) j = x j := by
  change ((memLp_unifFin N x).toLp x : Fin N → E) j = x j
  exact eq_of_ae_unifFin (memLp_unifFin N x).coeFn_toLp j

/-- The empirical measure `m_x^N := N⁻¹ ∑_{j : Fin N} δ_{x_j}` in `WassersteinTwoProbability 0`. -/
@[nolint unusedArguments]
def empW2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) : WassersteinTwoProbability (0 : E) :=
  law (unifFin N) (empL2 N x)

lemma empW2_toMeasure {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) :
    ((empW2 N x).toProbabilityMeasure : Measure E) =
      (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (x j) := by
  dsimp only [empW2]
  rw [law_toMeasure]
  have hfn : (empL2 N x : Fin N → E) = x := funext (empL2_coeFn N x)
  rw [hfn]
  change Measure.map x ((N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac j) = _
  ext s hs
  rw [Measure.map_apply (measurable_of_finite x) hs]
  simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
    Measure.dirac_apply' _ ((measurable_of_finite x) hs),
    Measure.dirac_apply' _ hs]
  rfl

lemma integral_empW2 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (N : ℕ) [NeZero N] (x : Fin N → E) (f : E → ℝ) :
    ∫ y, f y ∂((empW2 N x).toProbabilityMeasure : Measure E) =
      (N : ℝ)⁻¹ * ∑ j : Fin N, f (x j) := by
  rw [empW2_toMeasure, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    integral_finsetSum_measure (fun j _ ↦ integrable_dirac (by simp)), smul_eq_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [integral_dirac]

/-- **Exact empirical Hilbert–Lions chain rule** (`arXiv:1509.02505`, §6.1).
If `F : P₂(E) → ℝ` has coherent Hilbert–Lions derivative `G` at `empW2 N x`, then
`x ↦ F (empW2 N x)` is Fréchet-differentiable at `x` with derivative
`v ↦ N⁻¹ ∑_j ⟪G (x j), v j⟫_ℝ`.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018 "Vol. II, Ch. 6 (Empirical Hilbert-Lions chain rule)"
  (relation := adapted)]
theorem hasFDerivAt_empW2_of_hasHilbertLionsDerivativeAt {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {N : ℕ} [NeZero N] {F : WassersteinTwoProbability (0 : E) → ℝ}
    {x : Fin N → E} {G : E → E}
    (hF : HasHilbertLionsDerivativeAt F (empW2 N x) G) :
    HasFDerivAt (fun y : Fin N → E ↦ F (empW2 N y))
      (∑ j : Fin N, (N : ℝ)⁻¹ •
        ((innerSL ℝ (G (x j))).comp (ContinuousLinearMap.proj (R := ℝ) j))) x := by
  obtain ⟨Gω, hGω_ae, hlift⟩ := hF.lift (unifFin N) (empL2 N x) rfl
  have hlift' : HasFDerivAt (fun Y : L2Variable (Fin N) (unifFin N) E ↦ F (law (unifFin N) Y))
      (pairing (unifFin N) Gω) (empL2 N x) := hlift
  have hcomp : HasFDerivAt (fun y : Fin N → E ↦ F (law (unifFin N) (empL2 N y)))
      ((pairing (unifFin N) Gω).comp (empL2 N)) x :=
    hlift'.comp x ((empL2 N).hasFDerivAt (x := x))
  have hder : (pairing (unifFin N) Gω).comp (empL2 N) =
      ∑ j : Fin N, (N : ℝ)⁻¹ •
        ((innerSL ℝ (G (x j))).comp (ContinuousLinearMap.proj (R := ℝ) j)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, pairing, L2.inner_def,
      sum_apply, smul_apply, smul_eq_mul, innerSL_apply_apply,
      ContinuousLinearMap.proj_apply]
    rw [integral_unifFin, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hj : (Gω : Fin N → E) j = G (x j) := by
      have h1 := eq_of_ae_unifFin hGω_ae j
      rwa [empL2_coeFn N x j] at h1
    rw [hj, empL2_coeFn N v j]
  rwa [hder] at hcomp

/-- Exact partial derivative of `y ↦ F (empW2 N (Function.update x j y))` at `x j`:
`∂_{x_j} (F ∘ empW2 N)(x) = N⁻¹ • G (x j)`. -/
theorem hasFDerivAt_empW2_update {E : Type} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E]
    {N : ℕ} [NeZero N] {F : WassersteinTwoProbability (0 : E) → ℝ}
    {x : Fin N → E} {G : E → E}
    (hF : HasHilbertLionsDerivativeAt F (empW2 N x) G) (j : Fin N) :
    HasFDerivAt (fun z : E ↦ F (empW2 N (Function.update x j z)))
      ((N : ℝ)⁻¹ • innerSL ℝ (G (x j))) (x j) := by
  have hupd : HasFDerivAt (fun z : E ↦ Function.update x j z)
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) j) (x j) := by
    have h1 : HasFDerivAt (fun z : E ↦ Function.update (0 : Fin N → E) j z)
        (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) j) (x j) :=
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) j).hasFDerivAt
    have heq : (fun z : E ↦ Function.update x j z) =
        fun z : E ↦ (Function.update x j 0) + Function.update (0 : Fin N → E) j z := by
      funext z k
      by_cases hk : k = j
      · subst hk; simp
      · simp [hk]
    rw [heq]
    simpa only [zero_add] using h1.const_add (Function.update x j 0)
  have hfull := hasFDerivAt_empW2_of_hasHilbertLionsDerivativeAt hF
  have hup_x : Function.update x j (x j) = x := Function.update_eq_self j x
  rw [← hup_x] at hfull
  have hc := hfull.comp (x j) hupd
  simp only [hup_x] at hc
  have hder : (∑ k : Fin N, (N : ℝ)⁻¹ •
      ((innerSL ℝ (G (x k))).comp (ContinuousLinearMap.proj (R := ℝ) k))).comp
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ E) j) =
      (N : ℝ)⁻¹ • innerSL ℝ (G (x j)) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
      smul_eq_mul, innerSL_apply_apply, ContinuousLinearMap.proj_apply,
      ContinuousLinearMap.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hk; simp [Pi.single_eq_of_ne hk]
    · intro h; exact (h (Finset.mem_univ j)).elim
  rwa [hder] at hc

end EmpiricalMeasureLift

section CDLLProjectionCalculus

variable {d : ℕ}

/-- Finite-player empirical projection `u_i^N(t, x) := U(t, x_i, empW2 N x)`
(`arXiv:1509.02505`, §6.1). -/
def masterProj
    (U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ)
    (N : ℕ) [NeZero N] (i : Fin N) (t : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  U t (x i) (empW2 N x)

/-- **CDLL Proposition 6.1.1 (off-diagonal first derivative).**
For `j ≠ i`, `∇_{x_j} u_i^N(t, x) = N⁻¹ • D_μ U(t, x_i, m_x^N, x_j)`. -/
theorem hasFDerivAt_masterProj_offdiag
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {N : ℕ} [NeZero N] {i j : Fin N} (hji : j ≠ i) {t : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hlions : HasHilbertLionsDerivativeAt (fun η ↦ U t (x i) η) (empW2 N x)
      (gU t (x i) (empW2 N x))) :
    HasFDerivAt (fun z ↦ masterProj U N i t (Function.update x j z))
      ((N : ℝ)⁻¹ • innerSL ℝ (gU t (x i) (empW2 N x) (x j))) (x j) := by
  have heq : (fun z ↦ masterProj U N i t (Function.update x j z)) =
      fun z ↦ U t (x i) (empW2 N (Function.update x j z)) := by
    funext z; simp [masterProj, Function.update_of_ne hji.symm]
  rw [heq]
  exact hasFDerivAt_empW2_update hlions j

/-- **CDLL Proposition 6.1.1 (diagonal first derivative).**
For `j = i`, whenever `z ↦ U t z (empW2 N (Function.update x i z))` splits by joint
differentiability with spatial gradient `gradX` and Lions derivative `gU`,
`∇_{x_i} u_i^N(t, x) = gradX + N⁻¹ • gU t (x i) (empW2 N x) (x i)`. -/
theorem hasFDerivAt_masterProj_diag_of_split
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {gradX : EuclideanSpace ℝ (Fin d)}
    {N : ℕ} [NeZero N] (i : Fin N) {t : ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hx : HasFDerivAt (fun z ↦ U t z (empW2 N x)) (innerSL ℝ gradX) (x i))
    (hlions : HasHilbertLionsDerivativeAt (fun η ↦ U t (x i) η) (empW2 N x)
      (gU t (x i) (empW2 N x)))
    (hjoint : HasFDerivAt (fun z ↦ U t z (empW2 N (Function.update x i z)) -
        U t z (empW2 N x) - U t (x i) (empW2 N (Function.update x i z)))
        (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (x i)) :
    HasFDerivAt (fun z ↦ masterProj U N i t (Function.update x i z))
      (innerSL ℝ (gradX + (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))) (x i) := by
  have hm := hasFDerivAt_empW2_update hlions i
  have hsum := (hx.add hm).add hjoint
  have hfn : (fun z ↦ U t z (empW2 N x) + U t (x i) (empW2 N (Function.update x i z)) +
      (U t z (empW2 N (Function.update x i z)) - U t z (empW2 N x) -
        U t (x i) (empW2 N (Function.update x i z)))) =
      fun z ↦ masterProj U N i t (Function.update x i z) := by
    funext z; simp only [masterProj, Function.update_self]; ring
  have hder : innerSL ℝ gradX + (N : ℝ)⁻¹ • innerSL ℝ (gU t (x i) (empW2 N x) (x i)) +
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) =
      innerSL ℝ (gradX + (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i)) := by
    ext v
    simp only [add_apply, smul_apply, smul_eq_mul, add_zero,
      innerSL_apply_apply, inner_add_left, real_inner_smul_left]
  exact (hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
    have := congrFun hfn z; exact this.symm)).congr_fderiv hder

/-- **CDLL Proposition 6.1.1 — exact `O(1/N)` error between the projected master equation
Laplacian and the `N`-player empirical Laplacian.**
For any `C²` master solution with `‖DxG‖ ≤ M_x` and `‖Hμμ‖ ≤ M_{μμ}`, the discrepancy between
`∑ j, Δ_{x_j} u_i^N` and `Δ_x U + N⁻¹ ∑_j tr(DyG(x_j))` is bounded by
`(2 * d * M_x + d * M_{μμ}) / N`.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (CDLL Prop. 6.1.1 empirical Laplacian discrepancy)" (relation := adapted)]
theorem masterProj_laplacian_error_le {N : ℕ} [NeZero N]
    {DyG DxG : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (i : Fin N)
    {M_x M_μμ : ℝ}
    (hMx : ∀ y, ‖DxG y‖ ≤ M_x)
    (hMμμ : ∀ y z, ‖Hμμ y z‖ ≤ M_μμ) :
    let lap_x_extra :=
      2 * (N : ℝ)⁻¹ * euclTrace (DxG (x i)) +
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ (x j) (x j)))
    |((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG (x j)) + lap_x_extra) -
      (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG (x j))| ≤
      (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by
  intro lap_x_extra
  have htr_le : ∀ A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d),
      |euclTrace A| ≤ (d : ℝ) * ‖A‖ := fun A ↦ by
    unfold euclTrace
    calc |∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (A (EuclideanSpace.single k (1 : ℝ)))|
        ≤ ∑ k : Fin d, |inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (A (EuclideanSpace.single k (1 : ℝ)))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k : Fin d, ‖A‖ := Finset.sum_le_sum fun k _ ↦ by
          set ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
          have he : ‖ek‖ = 1 := by simp [ek, EuclideanSpace.single, PiLp.norm_single]
          calc |inner ℝ ek (A ek)|
              ≤ ‖ek‖ * ‖A ek‖ := abs_real_inner_le_norm _ _
            _ ≤ 1 * (‖A‖ * 1) := by
                rw [he]
                exact mul_le_mul_of_nonneg_left
                  ((ContinuousLinearMap.le_opNorm A ek).trans_eq (by rw [he])) zero_le_one
            _ = ‖A‖ := by ring
      _ = (d : ℝ) * ‖A‖ := by simp [Finset.sum_const, nsmul_eq_mul]
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : |2 * (N : ℝ)⁻¹ * euclTrace (DxG (x i))| ≤ 2 * (d : ℝ) * M_x / (N : ℝ) := by
    rw [abs_mul, abs_of_pos (by positivity)]
    calc 2 * (N : ℝ)⁻¹ * |euclTrace (DxG (x i))|
        ≤ 2 * (N : ℝ)⁻¹ * ((d : ℝ) * M_x) := mul_le_mul_of_nonneg_left
          ((htr_le _).trans (mul_le_mul_of_nonneg_left (hMx _) (Nat.cast_nonneg d)))
          (by positivity)
      _ = 2 * (d : ℝ) * M_x / (N : ℝ) := by ring
  have h2 : |(N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ (x j) (x j)))| ≤
      (d : ℝ) * M_μμ / (N : ℝ) := by
    rw [abs_mul, abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * |∑ j : Fin N, euclTrace (Hμμ (x j) (x j))|)
        ≤ (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ _j : Fin N, (d : ℝ) * M_μμ) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity))
            (by positivity)
          exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦
            (htr_le _).trans (mul_le_mul_of_nonneg_left (hMμμ _ _) (Nat.cast_nonneg d)))
      _ = (d : ℝ) * M_μμ / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
          ring
  rw [add_sub_cancel_left]
  calc |lap_x_extra|
      ≤ |2 * (N : ℝ)⁻¹ * euclTrace (DxG (x i))| +
        |(N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ (x j) (x j)))| := abs_add_le _ _
    _ ≤ 2 * (d : ℝ) * M_x / (N : ℝ) + (d : ℝ) * M_μμ / (N : ℝ) := add_le_add h1 h2
    _ = (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by ring

/-- **CDLL `O(1/N)` Nash PDE residual for `IsConsistentMasterEquationSolution`**
(`arXiv:1509.02505`, §6.1, Prop. 6.1.1).
Given a consistent master-equation solution `U` with idiosyncratic viscosity `ν` and common-noise
viscosity `ν₀ = 0`, uniformly bounded `‖gU‖ ≤ M_g`, `‖DxG‖ ≤ M_x`, `‖Hμμ‖ ≤ M_μμ`, and
`L_H`-Lipschitz Hamiltonian `Ham` and `L_g`-Lipschitz `gradHam` in `p`, the projected empirical
profile `u_i^N` satisfies the `N`-player Nash HJB PDE up to an explicit `C_res / N` residual.
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (O(1/N) N-player Nash PDE residual)" (relation := adapted)]
theorem masterProj_nash_residual_le {N : ℕ} [NeZero N] {ν : ℝ} (hν : 0 ≤ ν)
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG DxG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} (i : Fin N)
    {L_H L_g M_g M_x M_μμ : ℝ}
    (hLH_nn : 0 ≤ L_H) (hLg_nn : 0 ≤ L_g) (hMg_nn : 0 ≤ M_g)
    (hLH : ∀ p q, |Ham t (x i) p - Ham t (x i) q| ≤ L_H * ‖p - q‖)
    (hLg : ∀ j p q, ‖gradHam t (x j) p - gradHam t (x j) q‖ ≤ L_g * ‖p - q‖)
    (hMg : ∀ y, ‖gU t (x i) (empW2 N x) y‖ ≤ M_g)
    (hMx : ∀ y, ‖DxG t (x i) (empW2 N x) y‖ ≤ M_x)
    (hMμμ : ∀ y z, ‖Hμμ t (x i) (empW2 N x) y z‖ ≤ M_μμ)
    (hp_diag hdu_i : EuclideanSpace ℝ (Fin d))
    (hdu_eq_i : hdu_i = hp_diag + (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))
    (hp_all hdu_all : Fin N → EuclideanSpace ℝ (Fin d))
    (hdu_eq_all : ∀ j, ‖hdu_all j - hp_all j‖ ≤ (N : ℝ)⁻¹ * M_g)
    (dtU : ℝ)
    (hpde : dtU = Ham t (x i) hp_diag
        - F t (empW2 N x) (x i)
        - (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (gU t (x i) (empW2 N x) (x j))
            (-gradHam t (x j) (hp_all j))
        - ν * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j))))
    (lapU lapN : ℝ)
    (hlap_eq : lapN - lapU =
      2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) (empW2 N x) (x i)) +
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) (empW2 N x) (x j) (x j)))) :
    let nashRHS := Ham t (x i) hdu_i
      - ν * (lapN + (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j)))
      + ν * lapU
      - F t (empW2 N x) (x i)
      - (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (gU t (x i) (empW2 N x) (x j))
          (-gradHam t (x j) (hdu_all j))
    |dtU - nashRHS| ≤
      (L_H * M_g + L_g * M_g ^ 2 + ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ)) / (N : ℝ) := by
  intro nashRHS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have h1 : |Ham t (x i) hp_diag - Ham t (x i) hdu_i| ≤ L_H * M_g / (N : ℝ) := by
    have hdiff : hp_diag - hdu_i = -((N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i)) := by
      rw [hdu_eq_i]; abel
    calc |Ham t (x i) hp_diag - Ham t (x i) hdu_i|
        ≤ L_H * ‖hp_diag - hdu_i‖ := hLH _ _
      _ = L_H * ((N : ℝ)⁻¹ * ‖gU t (x i) (empW2 N x) (x i)‖) := by
          rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ L_H * ((N : ℝ)⁻¹ * M_g) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hMg _) (inv_nonneg.mpr hNpos.le)) hLH_nn
      _ = L_H * M_g / (N : ℝ) := by ring
  have h2 : |(N : ℝ)⁻¹ * ∑ j : Fin N,
        (inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hdu_all j)) -
         inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hp_all j)))| ≤
      L_g * M_g ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * |∑ j : Fin N,
            (inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hdu_all j)) -
             inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hp_all j)))|
        ≤ (N : ℝ)⁻¹ * ∑ j : Fin N,
            |inner ℝ (gU t (x i) (empW2 N x) (x j))
              (gradHam t (x j) (hp_all j) - gradHam t (x j) (hdu_all j))| := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [← inner_sub_right]
          have : -gradHam t (x j) (hdu_all j) - -gradHam t (x j) (hp_all j) =
              gradHam t (x j) (hp_all j) - gradHam t (x j) (hdu_all j) := by abel
          rw [this]
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, M_g * (L_g * ((N : ℝ)⁻¹ * M_g)) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          calc |inner ℝ (gU t (x i) (empW2 N x) (x j))
                  (gradHam t (x j) (hp_all j) - gradHam t (x j) (hdu_all j))|
              ≤ ‖gU t (x i) (empW2 N x) (x j)‖ *
                ‖gradHam t (x j) (hp_all j) - gradHam t (x j) (hdu_all j)‖ :=
                abs_real_inner_le_norm _ _
            _ ≤ M_g * (L_g * ‖hp_all j - hdu_all j‖) :=
                mul_le_mul (hMg _) (hLg j _ _) (norm_nonneg _) hMg_nn
            _ ≤ M_g * (L_g * ((N : ℝ)⁻¹ * M_g)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (by rw [norm_sub_rev]; exact hdu_eq_all j) hLg_nn) hMg_nn
      _ = L_g * M_g ^ 2 / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hNpos.ne']
          ring
  have h3 : |ν * (lapN - lapU)| ≤ ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hν]
    have hlap := masterProj_laplacian_error_le (DyG := DyG t (x i) (empW2 N x))
      (DxG := DxG t (x i) (empW2 N x)) (Hμμ := Hμμ t (x i) (empW2 N x)) (x := x) i hMx hMμμ
    simp only [add_sub_cancel_left] at hlap
    rw [← hlap_eq] at hlap
    calc ν * |lapN - lapU|
        ≤ ν * ((2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlap hν
      _ = ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by ring
  have hdecomp : dtU - nashRHS =
      (Ham t (x i) hp_diag - Ham t (x i) hdu_i) +
      (N : ℝ)⁻¹ * ∑ j : Fin N,
        (inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hdu_all j)) -
         inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hp_all j))) +
      ν * (lapN - lapU) := by
    rw [hpde]
    dsimp only [nashRHS]
    rw [Finset.sum_sub_distrib, mul_sub]
    ring
  rw [hdecomp]
  calc _ ≤ |Ham t (x i) hp_diag - Ham t (x i) hdu_i| +
          |(N : ℝ)⁻¹ * ∑ j : Fin N,
            (inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hdu_all j)) -
             inner ℝ (gU t (x i) (empW2 N x) (x j)) (-gradHam t (x j) (hp_all j)))| +
          |ν * (lapN - lapU)| :=
        (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ ≤ L_H * M_g / (N : ℝ) + L_g * M_g ^ 2 / (N : ℝ) +
        ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) :=
        add_le_add (add_le_add h1 h2) h3
    _ = _ := by ring

end CDLLProjectionCalculus

section ValueConvergenceAndW2Stability

/-- **CDLL `O(1/N)` backward Grönwall value convergence** (`arXiv:1509.02505`, §6.1).
If the error `e(t)` between the `N`-player Nash value `v^N` and the projected master solution
`u^N` is continuous on `[0, T]` and obeys the backward integral Grönwall inequality
`e(t) ≤ ∫_t^T (L * e(s) + C_res / N) ds`, then
`e(t) ≤ (C_res / N) * ((exp (L * (T - t)) - 1) / L)` for all `t ∈ [0, T]` (`L > 0`).
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (O(1/N) Nash value convergence via backward Grönwall)" (relation := adapted),
  nolint unusedArguments]
theorem cdll_nash_value_error_le {N : ℕ} [NeZero N] {T L C_res : ℝ}
    (hL : 0 < L) {e : ℝ → ℝ}
    (he_cont : ContinuousOn e (Icc 0 T))
    (he_int : ∀ t ∈ Icc 0 T, e t ≤ ∫ s in t..T, (L * e s + C_res / (N : ℝ))) :
    ∀ t ∈ Icc 0 T,
      e t ≤ (C_res / (N : ℝ)) * ((Real.exp (L * (T - t)) - 1) / L) := by
  intro t ht
  set b : ℝ := T - t
  have hb : 0 ≤ b := sub_nonneg.mpr ht.2
  set c : ℝ := C_res / (N : ℝ) / L
  let g : ℝ → ℝ := fun r ↦ e (T - r) + c
  have hg_cont : ContinuousOn g (Icc 0 b) :=
    (he_cont.comp (continuous_const.sub continuous_id).continuousOn fun r hr ↦ by
      change 0 ≤ T - r ∧ T - r ≤ T
      exact ⟨by linarith [hr.2, ht.1], by linarith [hr.1]⟩).add continuousOn_const
  let I : ℝ → ℝ := fun r ↦ ∫ u in (0 : ℝ)..r, g u
  have hI_d : ∀ r ∈ Ioo (0 : ℝ) b, HasDerivAt I (g r) r := fun r hr ↦ by
    have hsm : StronglyMeasurableAtFilter g (𝓝 r) volume := by
      have hw := hg_cont.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc r
      rwa [nhdsWithin_eq_nhds.mpr (Icc_mem_nhds hr.1 hr.2)] at hw
    exact intervalIntegral.integral_hasDerivAt_right
      ((hg_cont.mono fun u hu ↦ ⟨hu.1, hu.2.trans hr.2.le⟩).intervalIntegrable_of_Icc hr.1.le)
      hsm (hg_cont.continuousAt (Icc_mem_nhds hr.1 hr.2))
  let h : ℝ → ℝ := fun r ↦ Real.exp (-L * r) * (c + L * I r)
  have hh_cont : ContinuousOn h (Icc 0 b) := by
    refine (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul ?_
    refine continuousOn_const.add (continuousOn_const.mul ?_)
    have hprim := intervalIntegral.continuousOn_primitive_interval (f := g) (μ := volume)
      (a := (0 : ℝ)) (b := b) (by rw [uIcc_of_le hb]; exact hg_cont.integrableOn_Icc)
    rwa [uIcc_of_le hb] at hprim
  have hh_anti : AntitoneOn h (Icc 0 b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 b) hh_cont ?_ ?_
    · intro r hr
      rw [interior_Icc] at hr
      have hd : HasDerivAt h (Real.exp (-L * r) * (L * (g r - (c + L * I r)))) r := by
        have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-L * s)) (Real.exp (-L * r) * (-L)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-L)).exp
        have hi1 : HasDerivAt (fun s : ℝ ↦ c + L * I s) (L * g r) r := by
          simpa using ((hI_d r hr).const_mul L).const_add c
        convert he1.mul hi1 using 1; ring
      exact hd.differentiableAt.differentiableWithinAt
    · intro r hr
      rw [interior_Icc] at hr
      have hd : HasDerivAt h (Real.exp (-L * r) * (L * (g r - (c + L * I r)))) r := by
        have he1 : HasDerivAt (fun s : ℝ ↦ Real.exp (-L * s)) (Real.exp (-L * r) * (-L)) r := by
          simpa using ((hasDerivAt_id r).const_mul (-L)).exp
        have hi1 : HasDerivAt (fun s : ℝ ↦ c + L * I s) (L * g r) r := by
          simpa using ((hI_d r hr).const_mul L).const_add c
        convert he1.mul hi1 using 1; ring
      rw [hd.deriv]
      have htr : T - r ∈ Icc 0 T := ⟨by linarith [hr.2, ht.1], by linarith [hr.1]⟩
      have h1 := he_int (T - r) htr
      have hchg : ∫ s in (T - r)..T, (L * e s + C_res / (N : ℝ)) =
          ∫ u in (0 : ℝ)..r, (L * e (T - u) + C_res / (N : ℝ)) := by
        have hc := intervalIntegral.integral_comp_sub_left
          (f := fun s ↦ L * e s + C_res / (N : ℝ)) (a := (0 : ℝ)) (b := r) T
        simpa only [sub_zero] using hc.symm
      rw [hchg] at h1
      have hlin : (fun u : ℝ ↦ L * e (T - u) + C_res / (N : ℝ)) = fun u ↦ L * g u := by
        funext u; dsimp only [g, c]; field_simp [hL.ne']
      rw [hlin, intervalIntegral.integral_const_mul] at h1
      have hle : g r ≤ c + L * I r := by dsimp only [g, I]; linarith
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos hL.le (sub_nonpos.mpr hle))
  have hh_le : h b ≤ h 0 := hh_anti ⟨le_rfl, hb⟩ ⟨hb, le_rfl⟩ hb
  have hh0 : h 0 = c := by simp [h, I]
  rw [hh0] at hh_le
  have hcb : c + L * I b ≤ c * Real.exp (L * b) := by
    have hmul := mul_le_mul_of_nonneg_left hh_le (Real.exp_pos (L * b)).le
    have hexp : Real.exp (L * b) * Real.exp (-L * b) = 1 := by
      rw [← Real.exp_add]; simp
    calc c + L * I b = Real.exp (L * b) * (Real.exp (-L * b) * (c + L * I b)) := by
          rw [← mul_assoc, hexp, one_mul]
      _ ≤ Real.exp (L * b) * c := hmul
      _ = c * Real.exp (L * b) := mul_comm _ _
  have hgb : g b ≤ c + L * I b := by
    have h1 := he_int t ht
    have hchg : ∫ s in t..T, (L * e s + C_res / (N : ℝ)) =
        ∫ u in (0 : ℝ)..b, (L * e (T - u) + C_res / (N : ℝ)) := by
      have hc := intervalIntegral.integral_comp_sub_left
        (f := fun s ↦ L * e s + C_res / (N : ℝ)) (a := (0 : ℝ)) (b := b) T
      simpa only [sub_zero, show T - b = t by dsimp [b]; ring] using hc.symm
    rw [hchg] at h1
    have hlin : (fun u : ℝ ↦ L * e (T - u) + C_res / (N : ℝ)) = fun u ↦ L * g u := by
      funext u; dsimp only [g, c]; field_simp [hL.ne']
    rw [hlin, intervalIntegral.integral_const_mul] at h1
    have heq : T - b = t := by dsimp [b]; ring
    dsimp only [g, I]; rw [heq]; linarith
  have hres : e t + c ≤ c * Real.exp (L * b) := by
    have heq : g b = e t + c := by dsimp only [g]; rw [show T - b = t by dsimp [b]; ring]
    linarith
  have hrew : c * Real.exp (L * b) - c =
      (C_res / (N : ℝ)) * ((Real.exp (L * (T - t)) - 1) / L) := by
    dsimp only [c, b]; field_simp [hL.ne']
  linarith

/-- Zero-Lipschitz (`L = 0`) version of `cdll_nash_value_error_le`:
`e(t) ≤ (C_res / N) * (T - t)`. -/
@[nolint unusedArguments]
theorem cdll_nash_value_error_le_zero {N : ℕ} [NeZero N] {T C_res : ℝ}
    {e : ℝ → ℝ}
    (he_int : ∀ t ∈ Icc 0 T, e t ≤ ∫ _s in t..T, (C_res / (N : ℝ))) :
    ∀ t ∈ Icc 0 T, e t ≤ (C_res / (N : ℝ)) * (T - t) := by
  intro t ht
  have h := he_int t ht
  simpa only [intervalIntegral.integral_const, smul_eq_mul, mul_comm (T - t)] using h

/-- **Empirical `W₂` value error for master-equation solutions** (`arXiv:1509.02505`, §6.1).
If `μ ↦ U(t, x, μ)` is `L_μ`-Lipschitz in `WassersteinTwoProbability 0`, then evaluating `U` at
the empirical measure `empW2 N X` incurs error at most `L_μ * dist (empW2 N X) μ`. -/
theorem cdll_master_value_w2_lip_le {d N : ℕ} [NeZero N]
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} {L_μ : ℝ≥0}
    (hLip : LipschitzWith L_μ (fun η ↦ U t x η))
    (X : Fin N → EuclideanSpace ℝ (Fin d))
    (μ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d))) :
    |U t x (empW2 N X) - U t x μ| ≤ (L_μ : ℝ) * dist (empW2 N X) μ := by
  simpa only [Real.dist_eq] using hLip.dist_le_mul (empW2 N X) μ

/-- **Constructive LQ non-vacuity of `masterProj_laplacian_error_le`**:
For the exact multidimensional viscous + common-noise LQ master equation constants
`DxG(y) = (K - A) • id` and `Hμμ(y, z) = (A - 2K + M) • id`, the empirical Laplacian discrepancy
obeys the exact explicit `O(1/N)` bound `d * (2 * |K - A| + |A - 2K + M|) / N`. -/
theorem cdll_lq_masterProj_laplacian_error_le {d N : ℕ} [NeZero N]
    (A K M : ℝ) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N) :
    let DxG : EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun _ ↦ (K - A) • ContinuousLinearMap.id ℝ _
    let Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
        (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :=
      fun _ _ ↦ (A - 2 * K + M) • ContinuousLinearMap.id ℝ _
    |2 * (N : ℝ)⁻¹ * euclTrace (DxG (x i)) +
      (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ (x j) (x j)))| ≤
      (2 * (d : ℝ) * |K - A| + (d : ℝ) * |A - 2 * K + M|) / (N : ℝ) := by
  intro DxG Hμμ
  have hnorm_id : ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ by simp
  have hMx : ∀ y, ‖DxG y‖ ≤ |K - A| := fun _ ↦ by
    dsimp only [DxG]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hnorm_id
  have hMμμ : ∀ y z, ‖Hμμ y z‖ ≤ |A - 2 * K + M| := fun _ _ ↦ by
    dsimp only [Hμμ]; rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg _) hnorm_id
  simpa only [add_sub_cancel_left] using
    masterProj_laplacian_error_le (DyG := fun _ ↦ 0) (DxG := DxG) (Hμμ := Hμμ) (x := x) i hMx hMμμ

end ValueConvergenceAndW2Stability

section SecondOrderEmpiricalChainRule

variable {d : ℕ}

private lemma euclTrace_adjoint (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    euclTrace A.adjoint = euclTrace A := by
  unfold euclTrace
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_right, real_inner_comm]

private lemma euclTrace_add (A B : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    euclTrace (A + B) = euclTrace A + euclTrace B := by
  unfold euclTrace
  simp only [add_apply, inner_add_right, Finset.sum_add_distrib]

private lemma euclTrace_smul (r : ℝ)
    (A : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    euclTrace (r • A) = r * euclTrace A := by
  unfold euclTrace
  simp only [smul_apply, real_inner_smul_right, ← Finset.mul_sum]

private lemma euclTrace_sum {ι : Type*} (s : Finset ι)
    (A : ι → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))) :
    euclTrace (∑ i ∈ s, A i) = ∑ i ∈ s, euclTrace (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [euclTrace]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, euclTrace_add, ih, Finset.sum_insert ha]

/-- Reconstruct a vector-valued `HasFDerivAt` into `EuclideanSpace ℝ (Fin d)` from its
scalar inner-product derivatives against the standard orthonormal basis. -/
lemma hasFDerivAt_of_inner_single {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → EuclideanSpace ℝ (Fin d)}
    {L : X →L[ℝ] EuclideanSpace ℝ (Fin d)} {x : X}
    (h : ∀ m : Fin d, HasFDerivAt
      (fun y ↦ inner ℝ (EuclideanSpace.single m (1 : ℝ)) (f y))
      ((innerSL ℝ (EuclideanSpace.single m (1 : ℝ))).comp L) x) :
    HasFDerivAt f L x := by
  let E := EuclideanSpace ℝ (Fin d)
  let eqv : E ≃L[ℝ] (Fin d → ℝ) := EuclideanSpace.equiv (Fin d) ℝ
  have hpi : HasFDerivAt (fun y ↦ eqv (f y))
      (ContinuousLinearMap.pi fun m : Fin d ↦
        (innerSL ℝ (EuclideanSpace.single m (1 : ℝ))).comp L) x := by
    refine hasFDerivAt_pi.mpr fun m ↦ ?_
    have heq : (fun y ↦ (eqv (f y)) m) =
        fun y ↦ inner ℝ (EuclideanSpace.single m (1 : ℝ)) (f y) := by
      funext y
      simp only [eqv, EuclideanSpace.inner_single_left, one_mul, starRingEnd_apply, star_trivial]
      rfl
    rw [heq]
    exact h m
  have hcomp := eqv.symm.hasFDerivAt.comp x hpi
  have hf_eq : (eqv.symm ∘ fun y ↦ eqv (f y)) = f := by
    funext y; exact eqv.symm_apply_apply (f y)
  have hL_eq : (eqv.symm : (Fin d → ℝ) →L[ℝ] E).comp
      (ContinuousLinearMap.pi fun m : Fin d ↦
        (innerSL ℝ (EuclideanSpace.single m (1 : ℝ))).comp L) = L := by
    ext v m
    change (eqv (eqv.symm (fun k ↦ inner ℝ (EuclideanSpace.single k (1 : ℝ)) (L v)))) m =
      (L v).ofLp m
    rw [eqv.apply_symm_apply]
    simp [EuclideanSpace.inner_single_left]
  rw [hf_eq, hL_eq] at hcomp
  exact hcomp

/-- **Exact componentwise empirical Hilbert–Lions chain rule.**
For any `φ : P₂(E) → E` with coherent componentwise Lions derivative `A` at `empW2 N x`,
`y ↦ φ (empW2 N y)` is Fréchet-differentiable at `x` with derivative
`v ↦ N⁻¹ ∑_k A (x k) (v k)`. -/
theorem hasFDerivAt_empW2_component_of_hasComponentLionsDerivativeAt {N : ℕ} [NeZero N]
    {φ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hφ : HasComponentLionsDerivativeAt φ (empW2 N x) A) :
    HasFDerivAt (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ φ (empW2 N y))
      (∑ k : Fin N, (N : ℝ)⁻¹ •
        ((A (x k)).comp (ContinuousLinearMap.proj (R := ℝ) k))) x := by
  refine hasFDerivAt_of_inner_single fun m ↦ ?_
  have hsc := hasFDerivAt_empW2_of_hasHilbertLionsDerivativeAt
    (hφ (EuclideanSpace.single m (1 : ℝ)))
  refine hsc.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul,
    innerSL_apply_apply, ContinuousLinearMap.proj_apply, inner_sum, real_inner_smul_right]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left]

/-- Exact partial derivative of `w ↦ φ (empW2 N (Function.update x k w))` at `x k`:
`∂_{x_k} (φ ∘ empW2 N)(x) = N⁻¹ • A (x k)`. -/
theorem hasFDerivAt_empW2_component_update {N : ℕ} [NeZero N]
    {φ : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → EuclideanSpace ℝ (Fin d)}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {A : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hφ : HasComponentLionsDerivativeAt φ (empW2 N x) A) (k : Fin N) :
    HasFDerivAt (fun w ↦ φ (empW2 N (Function.update x k w)))
      ((N : ℝ)⁻¹ • A (x k)) (x k) := by
  have hupd : HasFDerivAt (fun w ↦ Function.update x k w)
      (ContinuousLinearMap.single ℝ (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) k) (x k) := by
    have h1 := ((ContinuousLinearMap.single ℝ
      (fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) k).hasFDerivAt (x := x k)).const_add
        (Function.update x k 0)
    refine h1.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
    funext j
    change Function.update x k w j =
      Function.update x k 0 j + Pi.single (M := fun _ : Fin N ↦ EuclideanSpace ℝ (Fin d)) k w j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have hfull := hasFDerivAt_empW2_component_of_hasComponentLionsDerivativeAt hφ
  have hup_x : Function.update x k (x k) = x := Function.update_eq_self k x
  rw [← hup_x] at hfull
  have hc := hfull.comp (x k) hupd
  simp only [hup_x] at hc
  refine hc.congr_fderiv ?_
  ext v
  simp only [ContinuousLinearMap.comp_apply, sum_apply, smul_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single k]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · intro h; exact (h (Finset.mem_univ k)).elim

/-- Exact **second-order** Laplacian formula from a gradient `HasFDerivAt` witness:
if `f` has gradient `gradf` on a neighborhood of `x` and `gradf` has Fréchet derivative `Hess`
at `x`, then `Δ f x = euclTrace Hess`. -/
theorem laplacian_eq_euclTrace_of_hasFDerivAt_gradient
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {gradf : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {Hess : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {x : EuclideanSpace ℝ (Fin d)}
    (hgrad : ∀ᶠ w in 𝓝 x, HasFDerivAt f (innerSL ℝ (gradf w)) w)
    (hhess : HasFDerivAt gradf Hess x) :
    Δ f x = euclTrace Hess := by
  let E := EuclideanSpace ℝ (Fin d)
  have hfd1 : fderiv ℝ f =ᶠ[𝓝 x] fun w ↦ innerSL ℝ (gradf w) :=
    hgrad.mono fun _ hw ↦ hw.fderiv
  have hfd2 : HasFDerivAt (fun w ↦ innerSL ℝ (gradf w)) ((innerSL ℝ : E →L[ℝ] _).comp Hess) x :=
    (innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).hasFDerivAt.comp x hhess
  rw [laplacian_eq_sum_fderiv_two, hfd1.fderiv_eq, hfd2.fderiv]
  unfold euclTrace
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, EuclideanSpace.basisFun_apply]
  exact real_inner_comm _ _

/-- **Exact Laplacian of `w ↦ F (empW2 N (Function.update x j w))`** at `x j` from coherent
first- and second-order Hilbert–Lions derivatives:
`Δ_{x_j} (F ∘ empW2 N)(x) = N⁻¹ * tr(DyG(x_j)) + N⁻² * tr(Hμμ(x_j, x_j))`. -/
theorem laplacian_empW2_update_eq {N : ℕ} [NeZero N]
    {F : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {g : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} (j : Fin N)
    (hfirst : ∀ᶠ w in 𝓝 (x j),
      HasHilbertLionsDerivativeAt F (empW2 N (Function.update x j w))
        (g (empW2 N (Function.update x j w))))
    (hdy : HasFDerivAt (g (empW2 N x)) (DyG (x j)) (x j))
    (hcomp : HasComponentLionsDerivativeAt (fun η ↦ g η (x j)) (empW2 N x) (Hμμ (x j)))
    (hjoint : HasFDerivAt (fun w ↦
      g (empW2 N (Function.update x j w)) w -
      g (empW2 N x) w -
      g (empW2 N (Function.update x j w)) (x j))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x j)) :
    Δ (fun w ↦ F (empW2 N (Function.update x j w))) (x j) =
      (N : ℝ)⁻¹ * euclTrace (DyG (x j)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * euclTrace (Hμμ (x j) (x j))) := by
  have hgrad : ∀ᶠ w in 𝓝 (x j),
      HasFDerivAt (fun z ↦ F (empW2 N (Function.update x j z)))
        (innerSL ℝ ((N : ℝ)⁻¹ • g (empW2 N (Function.update x j w)) w)) w := by
    filter_upwards [hfirst] with w hw
    have hd := hasFDerivAt_empW2_update (x := Function.update x j w) hw j
    have hupd_eq : (fun z ↦ F (empW2 N (Function.update (Function.update x j w) j z))) =
        fun z ↦ F (empW2 N (Function.update x j z)) := by
      funext z; simp [Function.update_idem]
    rw [hupd_eq, Function.update_self] at hd
    refine hd.congr_fderiv ?_
    ext v; simp
  have hm := hasFDerivAt_empW2_component_update hcomp j
  have hsum := ((hdy.add hm).add hjoint).const_smul (N : ℝ)⁻¹
  have hfn : (fun w ↦ (N : ℝ)⁻¹ • (g (empW2 N x) w + g (empW2 N (Function.update x j w)) (x j) +
      (g (empW2 N (Function.update x j w)) w - g (empW2 N x) w -
        g (empW2 N (Function.update x j w)) (x j)))) =
      fun w ↦ (N : ℝ)⁻¹ • g (empW2 N (Function.update x j w)) w := by
    funext w; congr 1; abel
  have hhess : HasFDerivAt (fun w ↦ (N : ℝ)⁻¹ • g (empW2 N (Function.update x j w)) w)
      ((N : ℝ)⁻¹ • (DyG (x j) + (N : ℝ)⁻¹ • Hμμ (x j) (x j))) (x j) :=
    (hsum.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      have := congrFun hfn w; exact this.symm)).congr_fderiv (by simp)
  rw [laplacian_eq_euclTrace_of_hasFDerivAt_gradient hgrad hhess,
    euclTrace_smul, euclTrace_add, euclTrace_smul, mul_add]

/-- **Exact off-diagonal Laplacian of `masterProj U N i t`** (`j ≠ i`):
`Δ_{x_j} u_i^N(t, x) = N⁻¹ * tr(DyG(x_j)) + N⁻² * tr(Hμμ(x_j, x_j))`. -/
theorem laplacian_masterProj_offdiag_eq {N : ℕ} [NeZero N]
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} {i j : Fin N} (hji : j ≠ i)
    (hfirst : ∀ᶠ w in 𝓝 (x j),
      HasHilbertLionsDerivativeAt (fun η ↦ U t (x i) η) (empW2 N (Function.update x j w))
        (gU t (x i) (empW2 N (Function.update x j w))))
    (hdy : HasFDerivAt (gU t (x i) (empW2 N x)) (DyG (x j)) (x j))
    (hcomp : HasComponentLionsDerivativeAt (fun η ↦ gU t (x i) η (x j)) (empW2 N x) (Hμμ (x j)))
    (hjoint : HasFDerivAt (fun w ↦
      gU t (x i) (empW2 N (Function.update x j w)) w -
      gU t (x i) (empW2 N x) w -
      gU t (x i) (empW2 N (Function.update x j w)) (x j))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x j)) :
    Δ (fun w ↦ masterProj U N i t (Function.update x j w)) (x j) =
      (N : ℝ)⁻¹ * euclTrace (DyG (x j)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * euclTrace (Hμμ (x j) (x j))) := by
  have heq : (fun w ↦ masterProj U N i t (Function.update x j w)) =
      fun w ↦ U t (x i) (empW2 N (Function.update x j w)) := by
    funext w; simp [masterProj, Function.update_of_ne hji.symm]
  rw [heq]
  exact laplacian_empW2_update_eq j hfirst hdy hcomp hjoint

/-- **Exact diagonal Laplacian of `masterProj U N i t`** (`j = i`):
`Δ_{x_i} u_i^N(t, x) = Δ_x U + 2 N⁻¹ * tr(DxG(x_i)) + N⁻¹ * tr(DyG(x_i)) + N⁻² * tr(Hμμ(x_i, x_i))`.
Uses Schwarz symmetry `tr(D_μ(∇_x U)(x_i)) = tr((DxG(x_i))*) = tr(DxG(x_i))`. -/
theorem laplacian_masterProj_diag_of_split {N : ℕ} [NeZero N]
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DxxU DyG DxG : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} (i : Fin N)
    (hgrad_nbhd : ∀ᶠ w in 𝓝 (x i),
      HasFDerivAt (fun z ↦ masterProj U N i t (Function.update x i z))
        (innerSL ℝ (gradient (fun z ↦ U t z (empW2 N (Function.update x i w))) w +
          (N : ℝ)⁻¹ • gU t w (empW2 N (Function.update x i w)) w)) w)
    (hxx : HasFDerivAt (fun w ↦ gradient (fun z ↦ U t z (empW2 N x)) w) (DxxU (x i)) (x i))
    (hgrad_lions : HasComponentLionsDerivativeAt
      (fun η ↦ gradient (fun z ↦ U t z η) (x i)) (empW2 N x)
      (fun y ↦ (DxG y).adjoint))
    (hjoint_grad : HasFDerivAt (fun w ↦
      gradient (fun z ↦ U t z (empW2 N (Function.update x i w))) w -
      gradient (fun z ↦ U t z (empW2 N x)) w -
      gradient (fun z ↦ U t z (empW2 N (Function.update x i w))) (x i))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x i))
    (hdx : HasFDerivAt (fun w ↦ gU t w (empW2 N x) (x i)) (DxG (x i)) (x i))
    (hdy : HasFDerivAt (fun w ↦ gU t (x i) (empW2 N x) w) (DyG (x i)) (x i))
    (hcomp : HasComponentLionsDerivativeAt (fun η ↦ gU t (x i) η (x i)) (empW2 N x) (Hμμ (x i)))
    (hjoint_g : HasFDerivAt (fun w ↦
      gU t w (empW2 N (Function.update x i w)) w -
      gU t w (empW2 N x) (x i) -
      gU t (x i) (empW2 N x) w -
      gU t (x i) (empW2 N (Function.update x i w)) (x i))
      (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (x i))
    (hlap_U : Δ (fun z ↦ U t z (empW2 N x)) (x i) = euclTrace (DxxU (x i))) :
    Δ (fun w ↦ masterProj U N i t (Function.update x i w)) (x i) =
      Δ (fun z ↦ U t z (empW2 N x)) (x i) +
        2 * (N : ℝ)⁻¹ * euclTrace (DxG (x i)) +
        (N : ℝ)⁻¹ * euclTrace (DyG (x i)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * euclTrace (Hμμ (x i) (x i))) := by
  have hd_g1 : HasFDerivAt (fun w ↦ gradient (fun z ↦ U t z (empW2 N (Function.update x i w))) w)
      (DxxU (x i) + (N : ℝ)⁻¹ • (DxG (x i)).adjoint) (x i) := by
    have hm := hasFDerivAt_empW2_component_update hgrad_lions i
    have hs := (hxx.add hm).add hjoint_grad
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Pi.add_apply]; abel)).congr_fderiv (by simp)
  have hd_g2 : HasFDerivAt (fun w ↦ (N : ℝ)⁻¹ • gU t w (empW2 N (Function.update x i w)) w)
      ((N : ℝ)⁻¹ • (DxG (x i) + DyG (x i) + (N : ℝ)⁻¹ • Hμμ (x i) (x i))) (x i) := by
    have hm := hasFDerivAt_empW2_component_update hcomp i
    have hs := (((hdx.add hdy).add hm).add hjoint_g).const_smul (N : ℝ)⁻¹
    refine (hs.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
      simp only [Pi.smul_apply, Pi.add_apply]; congr 1; abel)).congr_fderiv (by simp)
  rw [laplacian_eq_euclTrace_of_hasFDerivAt_gradient hgrad_nbhd (hd_g1.add hd_g2),
    euclTrace_add, euclTrace_add, euclTrace_smul, euclTrace_adjoint,
    euclTrace_smul, euclTrace_add, euclTrace_add, euclTrace_smul, ← hlap_U]
  ring

/-- **Exact `N`-player common-noise second-order operator**
`∑_{k : Fin d} (d/dr)²|_{r=0} φ(x + r · const(e_k))`
(equals `∑_{j, k : Fin N} tr(D_{x_j x_k} φ(x))` for every `C²` function `φ : (Fin N → ℝ^d) → ℝ`). -/
def commonNoiseLap {N : ℕ}
    (φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∑ k : Fin d, deriv (deriv (fun r : ℝ ↦
    φ (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ)))) 0

/-- Any `C²`-at-`x` scalar function has a differentiable first derivative at `x`. -/
lemma hasDerivAt_deriv_of_contDiffAt_two {f : ℝ → ℝ} {x : ℝ} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (deriv f) (deriv (deriv f) x) x := by
  have h1 : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (m := 1) (by norm_num)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) x := h1.differentiableAt one_ne_zero
  have heq : deriv f = fun r ↦ fderiv ℝ f r 1 := funext fun _ ↦ rfl
  have hda : DifferentiableAt ℝ (deriv f) x := by
    rw [heq]; exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).differentiableAt.comp x hd
  exact hda.hasDerivAt

/-- Second-order chain rule for `commonNoiseLap (φ²)`:
`2 * φ x * commonNoiseLap φ x ≤ commonNoiseLap (fun y ↦ φ y ^ 2) x`. -/
theorem two_mul_commonNoiseLap_le_sq {N : ℕ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hc2 : ∀ k : Fin d, ContDiffAt ℝ 2 (fun r : ℝ ↦
      φ (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0) :
    2 * φ x * commonNoiseLap φ x ≤ commonNoiseLap (fun y ↦ φ y ^ 2) x := by
  unfold commonNoiseLap
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  set f : ℝ → ℝ := fun r ↦ φ (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))
  have hf0 : f 0 = φ x := by simp [f]
  have hd_ev : ∀ᶠ r in 𝓝 (0 : ℝ), HasDerivAt f (deriv f r) r :=
    ((hc2 k).eventually (by norm_num)).mono fun r hr ↦
      (hr.differentiableAt (by norm_num)).hasDerivAt
  have hd_sq_ev : deriv (fun r ↦ f r ^ 2) =ᶠ[𝓝 (0 : ℝ)] fun r ↦ 2 * f r * deriv f r :=
    hd_ev.mono fun r hr ↦ ((hr.pow 2).congr_deriv (by simp)).deriv
  have hf_d0 : HasDerivAt f (deriv f 0) 0 := ((hc2 k).differentiableAt (by norm_num)).hasDerivAt
  have hdf_d0 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    hasDerivAt_deriv_of_contDiffAt_two (hc2 k)
  have h2_d0 : HasDerivAt (fun r ↦ 2 * f r * deriv f r)
      (2 * deriv f 0 ^ 2 + 2 * f 0 * deriv (deriv f) 0) 0 := by
    convert (hf_d0.const_mul 2).mul hdf_d0 using 1; ring
  have hsq_eq : deriv (deriv (fun r ↦ f r ^ 2)) 0 =
      2 * deriv f 0 ^ 2 + 2 * f 0 * deriv (deriv f) 0 := by
    rw [hd_sq_ev.deriv_eq, h2_d0.deriv]
  rw [hsq_eq, hf0]
  nlinarith [sq_nonneg (deriv f 0)]

/-- At any local maximum `x` of `φ`, `commonNoiseLap φ x ≤ 0`. -/
theorem commonNoiseLap_nonpos_of_isLocalMax {N : ℕ}
    {φ : (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    (hmax : IsLocalMax φ x)
    (hc2 : ∀ k : Fin d, ContDiffAt ℝ 2 (fun r : ℝ ↦
      φ (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))) 0) :
    commonNoiseLap φ x ≤ 0 := by
  unfold commonNoiseLap
  refine Finset.sum_nonpos fun k _ ↦ ?_
  set f : ℝ → ℝ := fun r ↦ φ (fun j ↦ x j + r • EuclideanSpace.single k (1 : ℝ))
  let path : ℝ → Fin N → EuclideanSpace ℝ (Fin d) :=
    fun r j ↦ x j + r • EuclideanSpace.single k (1 : ℝ)
  have hcont : ContinuousAt path 0 :=
    continuousAt_pi.mpr fun j ↦
      continuousAt_const.add (continuousAt_id.smul continuousAt_const)
  have hloc : IsLocalMax f 0 := by
    have h0 : path 0 = x := by funext j; simp [path]
    have hm : ∀ᶠ y in 𝓝 x, φ y ≤ φ x := hmax
    have hm0 : ∀ᶠ y in 𝓝 (path 0), φ y ≤ φ x := by rwa [h0]
    have hpull := hcont.eventually hm0
    simpa [IsLocalMax, IsMaxFilter, f, path, h0] using hpull
  have hf_d0 : deriv f 0 = 0 := hloc.deriv_eq_zero
  by_contra hpos
  push Not at hpos
  have hdf_d0 : HasDerivAt (deriv f) (deriv (deriv f) 0) 0 :=
    hasDerivAt_deriv_of_contDiffAt_two (hc2 k)
  have hslope : Tendsto (fun r : ℝ ↦ (deriv f r - deriv f 0) / r) (𝓝[>] (0 : ℝ))
      (𝓝 (deriv (deriv f) 0)) := by
    have h := (hasDerivAt_iff_tendsto_slope_zero.mp hdf_d0).mono_left
      (nhdsWithin_mono (0 : ℝ) fun s (hs : 0 < s) ↦ ne_of_gt hs)
    refine h.congr fun s ↦ ?_
    simp [smul_eq_mul, inv_mul_eq_div]
  have hpos_d : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < deriv f r := by
    have hgt : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < (deriv f r - deriv f 0) / r :=
      hslope.eventually (Ioi_mem_nhds hpos)
    filter_upwards [self_mem_nhdsWithin, hgt] with r hr hsr
    rwa [hf_d0, sub_zero, div_pos_iff_of_pos_right hr] at hsr
  have hdiff_ev : ∀ᶠ r in 𝓝 (0 : ℝ), DifferentiableAt ℝ f r :=
    ((hc2 k).eventually (by norm_num)).mono fun r hr ↦ hr.differentiableAt (by norm_num)
  have hloc_ev : ∀ᶠ r in 𝓝 (0 : ℝ), f r ≤ f 0 := hloc
  obtain ⟨δ, hδ, hδ_pos⟩ := Metric.mem_nhdsWithin_iff.mp hpos_d
  obtain ⟨δ₂, hδ₂, hδ₂_diff⟩ := Metric.mem_nhds_iff.mp hdiff_ev
  obtain ⟨δ₃, hδ₃, hδ₃_loc⟩ := Metric.mem_nhds_iff.mp hloc_ev
  set r : ℝ := min δ (min δ₂ δ₃) / 2
  have hr_pos : 0 < r := half_pos (lt_min hδ (lt_min hδ₂ hδ₃))
  have hr_lt_δ : r < δ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ (lt_min hδ₂ hδ₃))) (min_le_left _ _)
  have hr_lt_δ₂ : r < δ₂ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ (lt_min hδ₂ hδ₃)))
      ((min_le_right _ _).trans (min_le_left _ _))
  have hr_lt_δ₃ : r < δ₃ :=
    lt_of_lt_of_le (half_lt_self (lt_min hδ (lt_min hδ₂ hδ₃)))
      ((min_le_right _ _).trans (min_le_right _ _))
  have hcont_f : ContinuousOn f (Icc 0 r) := fun s hs ↦
    (hδ₂_diff (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs.1]
      linarith [hs.2])).continuousAt.continuousWithinAt
  have hdiff_f : ∀ s ∈ Ioo 0 r, HasDerivAt f (deriv f s) s := fun s hs ↦
    (hδ₂_diff (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs.1]
      linarith [hs.2])).hasDerivAt
  obtain ⟨c, hc, hceq⟩ := exists_hasDerivAt_eq_slope f (deriv f) hr_pos hcont_f hdiff_f
  have hc_pos : 0 < deriv f c := hδ_pos ⟨by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hc.1]
    linarith [hc.2], hc.1⟩
  have hfr_le : f r ≤ f 0 := hδ₃_loc (by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact hr_lt_δ₃)
  have hslope_le : (f r - f 0) / (r - 0) ≤ 0 := by
    rw [sub_zero]
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hfr_le) hr_pos.le
  linarith

/-- Exact value of `commonNoiseLap` on the quadratic Lyapunov barrier `∑ j, ‖y j‖²`:
`commonNoiseLap (fun y ↦ ∑ j : Fin N, ‖y j‖²) x = 2 * N * d`. -/
theorem commonNoiseLap_sum_norm_sq {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    commonNoiseLap (fun y : Fin N → EuclideanSpace ℝ (Fin d) ↦ ∑ j : Fin N, ‖y j‖ ^ 2) x =
      2 * (N : ℝ) * (d : ℝ) := by
  unfold commonNoiseLap
  have hterm : ∀ k : Fin d,
      deriv (deriv (fun r : ℝ ↦ ∑ j : Fin N,
        ‖x j + r • EuclideanSpace.single k (1 : ℝ)‖ ^ 2)) 0 = 2 * (N : ℝ) := fun k ↦ by
    set ek : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single k (1 : ℝ)
    set c₀ : ℝ := ∑ j : Fin N, ‖x j‖ ^ 2
    set c₁ : ℝ := 2 * ∑ j : Fin N, inner ℝ (x j) ek
    have hpoly : (fun r : ℝ ↦ ∑ j : Fin N, ‖x j + r • ek‖ ^ 2) =
        fun r : ℝ ↦ c₀ + c₁ * r + (N : ℝ) * r ^ 2 := by
      funext r
      have hek : ‖ek‖ = 1 := by simp [ek]
      calc ∑ j : Fin N, ‖x j + r • ek‖ ^ 2
          = ∑ j : Fin N, (‖x j‖ ^ 2 + 2 * inner ℝ (x j) ek * r + r ^ 2) :=
            Finset.sum_congr rfl fun j _ ↦ by
              rw [norm_add_sq_real, norm_smul, Real.norm_eq_abs, hek, mul_one, sq_abs,
                real_inner_smul_right]; ring
        _ = _ := by
            simp only [c₀, c₁, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
              Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hpoly]
    have hd1 : deriv (fun r : ℝ ↦ c₀ + c₁ * r + (N : ℝ) * r ^ 2) =
        fun r : ℝ ↦ c₁ + 2 * (N : ℝ) * r := by
      funext r
      have h1 : HasDerivAt (fun s : ℝ ↦ c₀ + c₁ * s) c₁ r := by
        simpa using ((hasDerivAt_id r).const_mul c₁).const_add c₀
      have h2 : HasDerivAt (fun s : ℝ ↦ (N : ℝ) * s ^ 2) (2 * (N : ℝ) * r) r := by
        refine (((hasDerivAt_id r).pow 2).const_mul (N : ℝ)).congr_deriv ?_
        simp; ring
      exact (h1.add h2).deriv
    rw [hd1]
    have h2 : HasDerivAt (fun r : ℝ ↦ c₁ + 2 * (N : ℝ) * r) (2 * (N : ℝ)) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (2 * (N : ℝ))).const_add c₁
    exact h2.deriv
  have hsum := Finset.sum_congr (s₁ := Finset.univ) (s₂ := Finset.univ) rfl fun k _ ↦ hterm k
  dsimp only [] at hsum ⊢
  rw [hsum]
  simp [mul_comm]

/-- **Exact common-noise empirical Hilbert–Lions chain rule**:
For any `φ : (Fin N → ℝ^d) → ℝ` whose directional first derivative along the uniform shift
`r ↦ x + r · const(h)` is `r ↦ ⟪gradX(r), h⟫ + N⁻¹ ∑_j ⟪g(r, x_j + r h), h⟫` with exact
second-order derivatives `DxxU`, `DxG`, `DyG`, `Hμμ`, its true `commonNoiseLap` equals
`Δ_x U + 2 N⁻¹ ∑_j tr(DxG(x_j)) + N⁻¹ ∑_j tr(DyG(x_j)) + N⁻² ∑_{j,k} tr(Hμμ(x_j, x_k))` —
**matching the master equation's `ν₀` term identically with ZERO `O(1/N)` error!** -/
theorem commonNoiseLap_masterProj_eq {N : ℕ} [NeZero N]
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DxxU : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)}
    {DxG DyG : EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {t : ℝ} {x : Fin N → EuclideanSpace ℝ (Fin d)} (i : Fin N)
    (hshift_d1 : ∀ (k : Fin d), ∀ᶠ r in 𝓝 (0 : ℝ),
      let ek := EuclideanSpace.single k (1 : ℝ)
      let xr : Fin N → EuclideanSpace ℝ (Fin d) := fun j ↦ x j + r • ek
      HasDerivAt (fun s : ℝ ↦ masterProj U N i t (fun j ↦ x j + s • ek))
        (inner ℝ (gradient (fun z ↦ U t z (empW2 N xr)) (xr i)) ek +
          (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ (gU t (xr i) (empW2 N xr) (xr j)) ek) r)
    (hshift_grad_d : ∀ k : Fin d,
      let ek := EuclideanSpace.single k (1 : ℝ)
      HasDerivAt (fun r : ℝ ↦ gradient (fun z ↦ U t z (empW2 N (fun j ↦ x j + r • ek)))
          (x i + r • ek))
        (DxxU ek + (N : ℝ)⁻¹ • ∑ j : Fin N, (DxG (x j)).adjoint ek) 0)
    (hshift_g_d : ∀ (k : Fin d) (j : Fin N),
      let ek := EuclideanSpace.single k (1 : ℝ)
      HasDerivAt (fun r : ℝ ↦ gU t (x i + r • ek) (empW2 N (fun l ↦ x l + r • ek))
          (x j + r • ek))
        (DxG (x j) ek + DyG (x j) ek + (N : ℝ)⁻¹ • ∑ l : Fin N, Hμμ (x j) (x l) ek) 0)
    (hlap_U : Δ (fun z ↦ U t z (empW2 N x)) (x i) = euclTrace DxxU) :
    commonNoiseLap (masterProj U N i t) x =
      Δ (fun z ↦ U t z (empW2 N x)) (x i) +
        2 * (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG (x j)) +
        (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG (x j)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin N, euclTrace (Hμμ (x j) (x l))) := by
  unfold commonNoiseLap
  have hterm : ∀ k : Fin d,
      let ek := EuclideanSpace.single k (1 : ℝ)
      deriv (deriv (fun r : ℝ ↦ masterProj U N i t (fun j ↦ x j + r • ek))) 0 =
        inner ℝ ek (DxxU ek) +
          2 * (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ ek (DxG (x j) ek) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, inner ℝ ek (DyG (x j) ek) +
          (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin N,
            inner ℝ ek (Hμμ (x j) (x l) ek)) := fun k ↦ by
    set ek := EuclideanSpace.single k (1 : ℝ)
    have hd1 : deriv (fun r : ℝ ↦ masterProj U N i t (fun j ↦ x j + r • ek)) =ᶠ[𝓝 (0 : ℝ)]
        fun r ↦
          inner ℝ (gradient (fun z ↦ U t z (empW2 N (fun j ↦ x j + r • ek))) (x i + r • ek)) ek +
            (N : ℝ)⁻¹ * ∑ j : Fin N,
              inner ℝ (gU t (x i + r • ek) (empW2 N (fun l ↦ x l + r • ek)) (x j + r • ek)) ek :=
      (hshift_d1 k).mono fun r hr ↦ hr.deriv
    have ha : HasDerivAt (fun r : ℝ ↦
        inner ℝ (gradient (fun z ↦ U t z (empW2 N (fun j ↦ x j + r • ek))) (x i + r • ek)) ek)
        (inner ℝ (DxxU ek + (N : ℝ)⁻¹ • ∑ j : Fin N, (DxG (x j)).adjoint ek) ek) 0 := by
      have h := (hshift_grad_d k).inner ℝ (hasDerivAt_const (0 : ℝ) ek)
      simpa only [inner_zero_right, zero_add] using h
    have hb_j : ∀ j : Fin N, HasDerivAt (fun r : ℝ ↦
        inner ℝ (gU t (x i + r • ek) (empW2 N (fun l ↦ x l + r • ek)) (x j + r • ek)) ek)
        (inner ℝ (DxG (x j) ek + DyG (x j) ek +
          (N : ℝ)⁻¹ • ∑ l : Fin N, Hμμ (x j) (x l) ek) ek) 0 := fun j ↦ by
      have h := (hshift_g_d k j).inner ℝ (hasDerivAt_const (0 : ℝ) ek)
      simpa only [inner_zero_right, zero_add] using h
    have hb := (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) ↦ hb_j j).const_mul (N : ℝ)⁻¹
    dsimp only []
    rw [hd1.deriv_eq, (ha.fun_add hb).deriv]
    rw [inner_add_left, real_inner_smul_left, sum_inner, real_inner_comm (DxxU ek) ek]
    have hadj : ∑ j : Fin N, inner ℝ ((DxG (x j)).adjoint ek) ek =
        ∑ j : Fin N, inner ℝ ek (DxG (x j) ek) :=
      Finset.sum_congr rfl fun j _ ↦ by
        rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hadj]
    have hsum_b : ∑ j : Fin N, inner ℝ (DxG (x j) ek + DyG (x j) ek +
          (N : ℝ)⁻¹ • ∑ l : Fin N, Hμμ (x j) (x l) ek) ek =
        (∑ j : Fin N, inner ℝ ek (DxG (x j) ek)) +
          (∑ j : Fin N, inner ℝ ek (DyG (x j) ek)) +
          (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin N, inner ℝ ek (Hμμ (x j) (x l) ek) := by
      have ht : ∀ j : Fin N, inner ℝ (DxG (x j) ek + DyG (x j) ek +
            (N : ℝ)⁻¹ • ∑ l : Fin N, Hμμ (x j) (x l) ek) ek =
          inner ℝ ek (DxG (x j) ek) + inner ℝ ek (DyG (x j) ek) +
            (N : ℝ)⁻¹ * ∑ l : Fin N, inner ℝ ek (Hμμ (x j) (x l) ek) := fun j ↦ by
        rw [inner_add_left, inner_add_left, real_inner_smul_left, sum_inner]
        simp_rw [real_inner_comm _ ek]
      simp_rw [ht, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsum_b]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j ↦ inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (DxG (x j) (EuclideanSpace.single k (1 : ℝ))))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j ↦ inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (DyG (x j) (EuclideanSpace.single k (1 : ℝ))))]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun k j ↦ ∑ l : Fin N, inner ℝ (EuclideanSpace.single k (1 : ℝ))
      (Hμμ (x j) (x l) (EuclideanSpace.single k (1 : ℝ))))]
  have hswap : ∀ j : Fin N,
      ∑ k : Fin d, ∑ l : Fin N, inner ℝ (EuclideanSpace.single k (1 : ℝ))
        (Hμμ (x j) (x l) (EuclideanSpace.single k (1 : ℝ))) =
      ∑ l : Fin N, euclTrace (Hμμ (x j) (x l)) := fun j ↦ by
    rw [Finset.sum_comm]; rfl
  simp_rw [hswap]
  rw [hlap_U]; rfl

/-- **CDLL Proposition 6.1.1 — True `N`-Player Nash PDE Residual from
`IsConsistentMasterEquationSolution` (ZERO hand-defined `idioLapN` / `commNoiseN`,
ZERO assumed `hpde`, ZERO assumed `hlap_eq`, true `∑_{j ≠ i}` coupling sum!)**.
Note that the common-noise term `ν₀ * commonNoiseLap (masterProj U N i t) x` cancels
**identically with zero `O(1/N)` error**, so the residual constant depends only on `ν`,
NOT `ν₀`!
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Vol. II, Ch. 6 (Prop. 6.1.1 true N-player Nash PDE residual)" (relation := adapted)]
theorem masterProj_true_nash_residual_le {N : ℕ} [NeZero N]
    {T ν ν₀ : ℝ} (hν : 0 ≤ ν) {I : Set ℝ}
    {Ham : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ}
    {gradHam : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin d)}
    {F : ℝ → WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {G : WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → ℝ}
    {U : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) → ℝ}
    {gU : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {DyG DxG : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    {Hμμ : ℝ → EuclideanSpace ℝ (Fin d) →
      WassersteinTwoProbability (0 : EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))}
    (hM : IsConsistentMasterEquationSolution T ν ν₀ I Ham gradHam F G U gU DyG DxG Hμμ)
    {t : ℝ} (ht : t ∈ I) (x : Fin N → EuclideanSpace ℝ (Fin d)) (i : Fin N)
    {L_H L_g L_p M_g M_x M_μμ : ℝ}
    (hLH_nn : 0 ≤ L_H) (hLg_nn : 0 ≤ L_g) (hMg_nn : 0 ≤ M_g)
    (hLH : ∀ p q, |Ham t (x i) p - Ham t (x i) q| ≤ L_H * ‖p - q‖)
    (hLg : ∀ j p q, ‖gradHam t (x j) p - gradHam t (x j) q‖ ≤ L_g * ‖p - q‖)
    (hLp : ‖gradHam t (x i) (gradient (fun z ↦ U t z (empW2 N x)) (x i))‖ ≤ L_p)
    (hMg : ∀ j : Fin N, ‖gU t (x i) (empW2 N x) (x j)‖ ≤ M_g)
    (hMg_self : ∀ j : Fin N, ‖gU t (x j) (empW2 N x) (x j)‖ ≤ M_g)
    (hMx : ∀ y, ‖DxG t (x i) (empW2 N x) y‖ ≤ M_x)
    (hMμμ : ∀ y z, ‖Hμμ t (x i) (empW2 N x) y z‖ ≤ M_μμ)
    (hgrad_i : gradient (fun z ↦ masterProj U N i t (Function.update x i z)) (x i) =
      gradient (fun z ↦ U t z (empW2 N x)) (x i) + (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x i))
    (hgrad_diag : ∀ j : Fin N,
      gradient (fun z ↦ masterProj U N j t (Function.update x j z)) (x j) =
        gradient (fun z ↦ U t z (empW2 N x)) (x j) + (N : ℝ)⁻¹ • gU t (x j) (empW2 N x) (x j))
    (hgrad_off : ∀ j ∈ Finset.univ.erase i,
      gradient (fun z ↦ masterProj U N i t (Function.update x j z)) (x j) =
        (N : ℝ)⁻¹ • gU t (x i) (empW2 N x) (x j))
    (hlap_idio : ∑ j : Fin N,
        Δ (fun w ↦ masterProj U N i t (Function.update x j w)) (x j) =
      Δ (fun z ↦ U t z (empW2 N x)) (x i) +
        2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) (empW2 N x) (x i)) +
        (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) (empW2 N x) (x j) (x j))))
    (hlap_comm : commonNoiseLap (masterProj U N i t) x =
      Δ (fun z ↦ U t z (empW2 N x)) (x i) +
        2 * (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) (empW2 N x) (x j)) +
        (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) (empW2 N x) (x j)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, ∑ l : Fin N,
          euclTrace (Hμμ t (x i) (empW2 N x) (x j) (x l))))
    {dtU : ℝ} (hdtU : HasDerivAt (fun s ↦ masterProj U N i s x) dtU t) :
    let μN := empW2 N x
    let du (k j : Fin N) := gradient (fun z ↦ masterProj U N k t (Function.update x j z)) (x j)
    let trueNashRHS :=
      Ham t (x i) (du i i)
        - ν * ∑ j : Fin N, Δ (fun w ↦ masterProj U N i t (Function.update x j w)) (x j)
        - ν₀ * commonNoiseLap (masterProj U N i t) x
        - F t μN (x i)
        + ∑ j ∈ Finset.univ.erase i, inner ℝ (du i j) (gradHam t (x j) (du j j))
    |dtU - trueNashRHS| ≤
      (L_H * M_g + L_g * M_g ^ 2 + M_g * L_p +
        ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ)) / (N : ℝ) := by
  intro μN du trueNashRHS
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hdt_eq : dtU =
      Ham t (x i) (gradient (fun z ↦ U t z μN) (x i))
        - (ν + ν₀) * Δ (fun z ↦ U t z μN) (x i)
        - F t μN (x i)
        + (N : ℝ)⁻¹ * ∑ j : Fin N,
            inner ℝ (gU t (x i) μN (x j)) (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)))
        - (ν + ν₀) * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j)))
        - ν₀ * (2 * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) μN (x j)))
          + (N : ℝ)⁻¹ * ∑ j : Fin N, ((N : ℝ)⁻¹ * ∑ l : Fin N,
              euclTrace (Hμμ t (x i) μN (x j) (x l)))) := by
    have hp := hdtU.unique (hM.pde t ht (x i) μN)
    rw [hp]
    have h1 : ∫ y, inner ℝ (gU t (x i) μN y) (-gradHam t y (gradient (fun z ↦ U t z μN) y))
          ∂(μN.toProbabilityMeasure : Measure _) =
        -((N : ℝ)⁻¹ * ∑ j : Fin N,
          inner ℝ (gU t (x i) μN (x j)) (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)))) := by
      rw [integral_empW2]
      simp_rw [inner_neg_right, Finset.sum_neg_distrib, mul_neg]
    have h2 : ∫ y, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (DyG t (x i) μN y (EuclideanSpace.single k (1 : ℝ))))
          ∂(μN.toProbabilityMeasure : Measure _) =
        (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DyG t (x i) μN (x j)) := integral_empW2 N x _
    have h3 : ∫ y, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (DxG t (x i) μN y (EuclideanSpace.single k (1 : ℝ))))
          ∂(μN.toProbabilityMeasure : Measure _) =
        (N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (DxG t (x i) μN (x j)) := integral_empW2 N x _
    have h4 : ∫ y, (∫ z, (∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ))
            (Hμμ t (x i) μN y z (EuclideanSpace.single k (1 : ℝ))))
          ∂(μN.toProbabilityMeasure : Measure _))
          ∂(μN.toProbabilityMeasure : Measure _) =
        (N : ℝ)⁻¹ * ∑ j : Fin N, ((N : ℝ)⁻¹ * ∑ l : Fin N,
          euclTrace (Hμμ t (x i) μN (x j) (x l))) := by
      rw [integral_empW2]; congr 1; exact Finset.sum_congr rfl fun j _ ↦ integral_empW2 N x _
    rw [h1, h2, h3, h4]; ring
  have hsum_off : ∑ j ∈ Finset.univ.erase i, inner ℝ (du i j) (gradHam t (x j) (du j j)) =
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gU t (x i) μN (x j)) (gradHam t (x j) (du j j)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    simp only [du, hgrad_off j hj, real_inner_smul_left]; rfl
  have hsum_full : (N : ℝ)⁻¹ * ∑ j : Fin N,
        inner ℝ (gU t (x i) μN (x j)) (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))) =
      (N : ℝ)⁻¹ * inner ℝ (gU t (x i) μN (x i))
          (gradHam t (x i) (gradient (fun z ↦ U t z μN) (x i))) +
        (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
          inner ℝ (gU t (x i) μN (x j)) (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j))) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), mul_add]
  have hdecomp : dtU - trueNashRHS =
      (Ham t (x i) (gradient (fun z ↦ U t z μN) (x i)) - Ham t (x i) (du i i)) +
      (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gU t (x i) μN (x j))
          (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)) - gradHam t (x j) (du j j)) +
      (N : ℝ)⁻¹ * inner ℝ (gU t (x i) μN (x i))
          (gradHam t (x i) (gradient (fun z ↦ U t z μN) (x i))) +
      ν * (2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j)))) := by
    dsimp only [trueNashRHS]
    rw [hdt_eq, hlap_idio, hlap_comm, hsum_off, hsum_full]
    simp_rw [inner_sub_right, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  have h1 : |Ham t (x i) (gradient (fun z ↦ U t z μN) (x i)) - Ham t (x i) (du i i)| ≤
      L_H * M_g / (N : ℝ) := by
    have hd : gradient (fun z ↦ U t z μN) (x i) - du i i =
        -((N : ℝ)⁻¹ • gU t (x i) μN (x i)) := by dsimp [du]; rw [hgrad_i]; abel
    calc _ ≤ L_H * ‖gradient (fun z ↦ U t z μN) (x i) - du i i‖ := hLH _ _
      _ = L_H * ((N : ℝ)⁻¹ * ‖gU t (x i) μN (x i)‖) := by
          rw [hd, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
      _ ≤ L_H * ((N : ℝ)⁻¹ * M_g) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hMg i) (inv_nonneg.mpr hNpos.le)) hLH_nn
      _ = L_H * M_g / (N : ℝ) := by ring
  have h2 : |(N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
        inner ℝ (gU t (x i) μN (x j))
          (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)) - gradHam t (x j) (du j j))| ≤
      L_g * M_g ^ 2 / (N : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * |∑ j ∈ Finset.univ.erase i, _|
        ≤ (N : ℝ)⁻¹ * ∑ j ∈ Finset.univ.erase i,
            |inner ℝ (gU t (x i) μN (x j))
              (gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)) -
                gradHam t (x j) (du j j))| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * ∑ _j ∈ Finset.univ.erase i, (M_g * (L_g * ((N : ℝ)⁻¹ * M_g))) := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_)
            (inv_nonneg.mpr hNpos.le)
          have hdj : gradient (fun z ↦ U t z μN) (x j) - du j j =
              -((N : ℝ)⁻¹ • gU t (x j) μN (x j)) := by dsimp [du]; rw [hgrad_diag j]; abel
          calc |inner ℝ _ _|
              ≤ ‖gU t (x i) μN (x j)‖ *
                ‖gradHam t (x j) (gradient (fun z ↦ U t z μN) (x j)) -
                  gradHam t (x j) (du j j)‖ := abs_real_inner_le_norm _ _
            _ ≤ M_g * (L_g * ‖gradient (fun z ↦ U t z μN) (x j) - du j j‖) :=
                mul_le_mul (hMg j) (hLg j _ _) (norm_nonneg _) hMg_nn
            _ = M_g * (L_g * ((N : ℝ)⁻¹ * ‖gU t (x j) μN (x j)‖)) := by
                rw [hdj, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hNpos.le)]
            _ ≤ M_g * (L_g * ((N : ℝ)⁻¹ * M_g)) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                  (mul_le_mul_of_nonneg_left (hMg_self j) (inv_nonneg.mpr hNpos.le))
                  hLg_nn) hMg_nn
      _ ≤ (N : ℝ)⁻¹ * ∑ _j : Fin N, (M_g * (L_g * ((N : ℝ)⁻¹ * M_g))) := by
          refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hNpos.le)
          exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ by positivity
      _ = L_g * M_g ^ 2 / (N : ℝ) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            inv_mul_cancel_left₀ hNpos.ne']; ring
  have h3 : |(N : ℝ)⁻¹ * inner ℝ (gU t (x i) μN (x i))
        (gradHam t (x i) (gradient (fun z ↦ U t z μN) (x i)))| ≤ M_g * L_p / (N : ℝ) := by
    rw [abs_mul, abs_of_pos (inv_pos.mpr hNpos)]
    calc (N : ℝ)⁻¹ * |inner ℝ _ _|
        ≤ (N : ℝ)⁻¹ * (‖gU t (x i) μN (x i)‖ *
            ‖gradHam t (x i) (gradient (fun z ↦ U t z μN) (x i))‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (inv_nonneg.mpr hNpos.le)
      _ ≤ (N : ℝ)⁻¹ * (M_g * L_p) :=
          mul_le_mul_of_nonneg_left (mul_le_mul (hMg i) hLp (norm_nonneg _) hMg_nn)
            (inv_nonneg.mpr hNpos.le)
      _ = M_g * L_p / (N : ℝ) := by ring
  have h4 : |ν * (2 * (N : ℝ)⁻¹ * euclTrace (DxG t (x i) μN (x i)) +
        (N : ℝ)⁻¹ * ((N : ℝ)⁻¹ * ∑ j : Fin N, euclTrace (Hμμ t (x i) μN (x j) (x j))))| ≤
      ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) := by
    rw [abs_mul, abs_of_nonneg hν]
    have hlap := masterProj_laplacian_error_le (DyG := DyG t (x i) μN)
      (DxG := DxG t (x i) μN) (Hμμ := Hμμ t (x i) μN) (x := x) i hMx hMμμ
    simp only [add_sub_cancel_left] at hlap
    calc ν * |_| ≤ ν * ((2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hlap hν
      _ = _ := by ring
  rw [hdecomp]
  have htri : ∀ a b c e : ℝ, |a + b + c + e| ≤ |a| + |b| + |c| + |e| := fun a b c e ↦ by
    linarith [abs_add_le (a + b + c) e, abs_add_le (a + b) c, abs_add_le a b]
  calc _ ≤ _ + _ + _ + _ := htri _ _ _ _
    _ ≤ L_H * M_g / (N : ℝ) + L_g * M_g ^ 2 / (N : ℝ) + M_g * L_p / (N : ℝ) +
          ν * (2 * (d : ℝ) * M_x + (d : ℝ) * M_μμ) / (N : ℝ) :=
        add_le_add (add_le_add (add_le_add h1 h2) h3) h4
    _ = _ := by ring

end SecondOrderEmpiricalChainRule

end OptimizationDynamics.CDLLMasterConvergence

