/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Equilibrium
public import OptimizationDynamics.Game.Transport.MeasureFieldVI
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.Integral.Pi
import OptimizationDynamics.Meta.Provenance

/-!
# Native finite-population mean-field approximation

The original finite game charges each player a continuous state cost and a
pairwise interaction with the actual self-inclusive empirical probability.
Native independent product laws define its original mixed expected losses.
Native coordinate and pair integration derive the exact diagonal correction
under unilateral mixed deviations. A compact-state kernel VI constructs a
single population law whose homogeneous mixed profiles are approximate Nash
for every finite population, with error at most `4 * ‖k‖ / N`.

The actual empirical measure has the original population mean and observable
variance `Var[f; μ] / N`. Native Chebyshev bounds give convergence in probability
of each original continuous observable as the number of players grows. These
are static independent action profiles; no interacting dynamics or propagation
of chaos is asserted.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal
namespace OptimizationDynamics.MeanFieldPopulation
variable {I X : Type*} [Fintype I] [Nonempty I] [MetricSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
private theorem card_pos : (0 : ℝ) < Fintype.card I := by exact_mod_cast Fintype.card_pos

/-- The actual independent native product law of the original mixed strategies. -/
def profileLaw (π : I → ProbabilityMeasure X) : Measure (I → X) :=
  Measure.pi (fun i ↦ (π i : Measure X))

/-- The native independent product of original probability strategies has total mass one. -/
@[folklore]
instance profileLaw_isProbabilityMeasure (π : I → ProbabilityMeasure X) :
    IsProbabilityMeasure (profileLaw π) := by
  unfold profileLaw
  infer_instance

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [Nonempty I] in
/-- Each native product-law coordinate has exactly its original mixed strategy as marginal. -/
@[folklore]
theorem map_coordinate (π : I → ProbabilityMeasure X) (i : I) :
    (profileLaw π).map (Function.eval i) = (π i : Measure X) :=
  (measurePreserving_eval (fun i ↦ (π i : Measure X)) i).map_eq

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] [Nonempty I] in
/-- Distinct original coordinates have the native product of their original mixed strategies
as joint law. -/
@[folklore]
theorem map_pair (π : I → ProbabilityMeasure X) (i j : I) (hij : i ≠ j) :
    (profileLaw π).map (fun a ↦ (a i, a j)) = (π i : Measure X).prod (π j : Measure X) := by
  have hi : iIndepFun (fun i (a : I → X) ↦ a i) (profileLaw π) :=
    iIndepFun_pi (μ := fun i ↦ (π i : Measure X)) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id.aemeasurable)
  have hp : IndepFun (Function.eval i) (Function.eval j) (profileLaw π) := hi.indepFun hij
  rw [hp.map_prod_eq_prod_map_map (measurable_pi_apply i).aemeasurable
    (measurable_pi_apply j).aemeasurable, map_coordinate, map_coordinate]

omit [CompactSpace X] [Nonempty I] in
/-- Native integration of a coordinate cost recovers its original marginal integral. -/
@[folklore]
theorem integral_coordinate (π : I → ProbabilityMeasure X) (i : I) (V : C(X, ℝ)) :
    (∫ a, V (a i) ∂profileLaw π) = ∫ x, V x ∂(π i : Measure X) := by
  exact integral_comp_eval V.continuous.aestronglyMeasurable

omit [Nonempty I] in
/-- Native integration of distinct coordinate interactions equals the original iterated
mixed strategy integral. -/
@[folklore]
theorem integral_pair (π : I → ProbabilityMeasure X) (i j : I) (hij : i ≠ j)
    (k : C(X × X, ℝ)) :
    (∫ a, k (a i, a j) ∂profileLaw π) =
      ∫ x, ∫ y, k (x, y) ∂(π j : Measure X) ∂(π i : Measure X) := by
  have hk : Integrable k ((π i : Measure X).prod (π j : Measure X)) :=
    (BoundedContinuousFunction.mkOfCompact k).integrable _
  calc
    _ = ∫ z, k z ∂(profileLaw π).map (fun a ↦ (a i, a j)) :=
      (integral_map (by fun_prop) k.continuous.aestronglyMeasurable).symm
    _ = _ := by rw [map_pair π i j hij]; exact integral_prod _ hk

omit [MetricSpace X] [CompactSpace X] [BorelSpace X] in
/-- The actual self-inclusive empirical native probability of a nonempty finite profile. Its
mass one proof is derived from the number of players. -/
def empirical (a : I → X) : ProbabilityMeasure X :=
  ⟨ENNReal.ofReal ((Fintype.card I : ℝ)⁻¹) • ∑ i, Measure.dirac (a i), by
    constructor
    simp only [Measure.smul_apply, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, smul_eq_mul]
    rw [ENNReal.ofReal_inv_of_pos card_pos, ENNReal.ofReal_natCast]
    exact ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_ne_zero)
      (ENNReal.natCast_ne_top _)⟩

omit [CompactSpace X] in
/-- The actual native empirical integral is the finite average of the original observations. -/
@[folklore]
theorem integral_empirical (a : I → X) (f : C(X, ℝ)) :
    (∫ x, f x ∂(empirical a : Measure X)) =
      (Fintype.card I : ℝ)⁻¹ * ∑ i, f (a i) := by
  change (∫ x, f x ∂(ENNReal.ofReal _ • ∑ i, Measure.dirac (a i))) = _
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr card_pos.le)]
  simp only [smul_eq_mul]
  congr 1
  rw [integral_finsetSum_measure]
  · simp
  · intro i _
    exact integrable_dirac (by simp)

/-- The actual empirical native probability varies continuously with the original finite
profile, in the native weak topology. -/
@[folklore]
theorem continuous_empirical : Continuous (empirical (I := I) (X := X)) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mpr
  intro f
  simp_rw [integral_empirical]
  fun_prop

private theorem integrable_cost {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] (μ : Measure Y) [IsFiniteMeasure μ] (f : C(Y, ℝ)) :
    Integrable f μ := (BoundedContinuousFunction.mkOfCompact f).integrable _

private def observable (f : C(X, ℝ)) : C((I → X), ℝ) :=
  ⟨fun a ↦ (Fintype.card I : ℝ)⁻¹ * ∑ i, f (a i), by fun_prop⟩

/-- The actual empirical observable has exactly the original population expectation under
the native homogeneous product law. -/
@[folklore]
theorem integral_empirical_mean (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    (∫ a, ∫ x, f x ∂(empirical a : Measure X) ∂profileLaw (fun _ : I ↦ μ)) =
      ∫ x, f x ∂(μ : Measure X) := by
  simp_rw [integral_empirical]
  rw [integral_const_mul, integral_finsetSum]
  · simp only [integral_coordinate, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro i _
    exact integrable_cost _ ⟨_, f.continuous.comp (continuous_apply i)⟩

/-- The actual empirical observable has native variance equal to the original population
variance divided by the number of players. -/
@[folklore]
theorem empirical_variance (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    variance (fun a : I → X ↦ ∫ x, f x ∂(empirical a : Measure X))
      (profileLaw (fun _ ↦ μ)) = variance f (μ : Measure X) / Fintype.card I := by
  simp_rw [integral_empirical]
  rw [variance_const_mul]
  have hf : MemLp f 2 (μ : Measure X) :=
    memLp_of_bounded (Filter.Eventually.of_forall fun x ↦
      ⟨f.neg_norm_le_apply x, f.apply_le_norm x⟩) f.continuous.aestronglyMeasurable 2
  have hv := variance_sum_pi (μ := fun _ : I ↦ (μ : Measure X)) (X := fun _ ↦ f)
    (fun _ ↦ hf)
  change variance (∑ i : I, fun a : I → X ↦ f (a i))
    (profileLaw (fun _ ↦ μ)) = _ at hv
  have hsum : (∑ i : I, fun a : I → X ↦ f (a i)) =
      (fun a : I → X ↦ ∑ i, f (a i)) := by
    funext a
    exact Finset.sum_apply a Finset.univ (fun i (a : I → X) ↦ f (a i))
  rw [hsum] at hv
  rw [hv]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

/-- The actual native empirical observable has mean squared error exactly the original
population variance divided by the number of players. -/
@[folklore, main_result]
theorem empirical_mean_sq_error (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    (∫ a : I → X, ((∫ x, f x ∂(empirical a : Measure X)) -
      ∫ x, f x ∂(μ : Measure X)) ^ 2 ∂profileLaw (fun _ ↦ μ)) =
      variance f (μ : Measure X) / Fintype.card I := by
  rw [← empirical_variance (I := I) μ f, variance_eq_integral]
  · rw [integral_empirical_mean]
  · have hc : Continuous (fun a : I → X ↦ ∫ x, f x ∂(empirical a : Measure X)) := by
      simpa only [integral_empirical] using (show Continuous (fun a : I → X ↦
        (Fintype.card I : ℝ)⁻¹ * ∑ i, f (a i)) from (observable (I := I) f).continuous)
    exact hc.measurable.aemeasurable

private theorem variance_bound (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    variance f (μ : Measure X) ≤ ‖f‖ ^ 2 := by
  refine (variance_le_expectation_sq f.continuous.aestronglyMeasurable).trans ?_
  have hs : Integrable (fun x ↦ f x ^ 2) (μ : Measure X) :=
    integrable_cost _ ⟨_, f.continuous.pow 2⟩
  have hb : (∫ x, f x ^ 2 ∂(μ : Measure X)) ≤ ∫ _x, ‖f‖ ^ 2 ∂(μ : Measure X) := by
    apply integral_mono hs (integrable_const _)
    intro x
    have hh := f.norm_coe_le_norm x
    rw [Real.norm_eq_abs] at hh
    exact sq_le_sq' (neg_le_of_abs_le hh) (le_of_abs_le hh)
  simpa using hb

/-- The actual empirical observable has mean squared error at most the squared uniform
norm of the original observation divided by the number of players. -/
@[folklore]
theorem empirical_mean_sq_error_le (μ : ProbabilityMeasure X) (f : C(X, ℝ)) :
    (∫ a : I → X, ((∫ x, f x ∂(empirical a : Measure X)) -
      ∫ x, f x ∂(μ : Measure X)) ^ 2 ∂profileLaw (fun _ ↦ μ)) ≤
      ‖f‖ ^ 2 / Fintype.card I := by
  rw [empirical_mean_sq_error]
  exact div_le_div_of_nonneg_right (variance_bound μ f) card_pos.le

/-- Native Chebyshev gives an explicit deviation probability for the actual empirical
integral of every original continuous observable. -/
@[folklore]
theorem empirical_deviation_bound (μ : ProbabilityMeasure X) (f : C(X, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    profileLaw (fun _ : I ↦ μ)
      {a | ε ≤ |(∫ x, f x ∂(empirical a : Measure X)) - ∫ x, f x ∂(μ : Measure X)|} ≤
      ENNReal.ofReal (‖f‖ ^ 2 / ((Fintype.card I : ℝ) * ε ^ 2)) := by
  have hf : MemLp (fun a : I → X ↦ ∫ x, f x ∂(empirical a : Measure X)) 2
      (profileLaw (fun _ ↦ μ)) := by
    have hm : MemLp (observable (I := I) f) 2 (profileLaw (fun _ ↦ μ)) :=
      memLp_of_bounded (Filter.Eventually.of_forall fun x ↦
        ⟨(observable f).neg_norm_le_apply x, (observable f).apply_le_norm x⟩)
        (observable f).continuous.aestronglyMeasurable 2
    simpa only [integral_empirical] using (show MemLp (fun a : I → X ↦
      (Fintype.card I : ℝ)⁻¹ * ∑ i, f (a i)) 2 (profileLaw (fun _ ↦ μ)) from hm)
  calc
    _ ≤ ENNReal.ofReal ((variance f (μ : Measure X) / Fintype.card I) / ε ^ 2) := by
      simpa only [integral_empirical_mean, empirical_variance] using
        meas_ge_le_variance_div_sq hf hε
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by
      rw [div_div]
      exact div_le_div_of_nonneg_right (variance_bound μ f) (by positivity))

/-- The original pure finite-player cost, evaluated against the actual empirical probability
including the player itself. -/
def pureCost (V : C(X, ℝ)) (k : C(X × X, ℝ)) (i : I) (a : I → X) : ℝ :=
  V (a i) + ∫ y, k (a i, y) ∂(empirical a : Measure X)

omit [CompactSpace X] in
/-- The original empirical-measure pure cost equals the actual finite pairwise average,
including the diagonal term. -/
@[folklore]
theorem pureCost_eq (V : C(X, ℝ)) (k : C(X × X, ℝ)) (i : I) (a : I → X) :
    pureCost V k i a = V (a i) + (Fintype.card I : ℝ)⁻¹ * ∑ j, k (a i, a j) := by
  change V (a i) + (∫ y, (⟨fun y ↦ k (a i, y), by fun_prop⟩ : C(X, ℝ)) y
    ∂(empirical a : Measure X)) = _
  rw [integral_empirical]
  rfl

omit [CompactSpace X] in
/-- Original continuous state and interaction costs derive continuity of the actual finite
profile cost. -/
@[folklore]
theorem continuous_pureCost (V : C(X, ℝ)) (k : C(X × X, ℝ)) (i : I) :
    Continuous (pureCost V k i) := by
  change Continuous (fun a ↦ pureCost V k i a)
  simp_rw [pureCost_eq]
  fun_prop

/-- The original mixed extension: every native probability is an admissible strategy, and
losses are actual pure-cost expectations under the native product law. -/
def mixedGame (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    Game I (fun _ ↦ ProbabilityMeasure X) where
  strategies _ := univ
  loss i π := ∫ a, pureCost V k i a ∂profileLaw π

private def diagonal (k : C(X × X, ℝ)) : C(X, ℝ) :=
  ⟨fun x ↦ k (x, x), by fun_prop⟩

private def row (k : C(X × X, ℝ)) (μ : ProbabilityMeasure X) : C(X, ℝ) :=
  MeasureVI.kernelField 0 k μ

private theorem row_apply (k : C(X × X, ℝ)) (μ : ProbabilityMeasure X) (x : X) :
    row k μ x = ∫ y, k (x, y) ∂(μ : Measure X) := by
  rw [row, MeasureVI.kernelField_apply]
  simp

/-- The original diagonal interaction minus the independent population interaction,
integrated against the deviating native law. -/
def selfInteractionCorrection (k : C(X × X, ℝ)) (μ ν : ProbabilityMeasure X) : ℝ :=
  ∫ x, (k (x, x) - ∫ y, k (x, y) ∂(μ : Measure X)) ∂(ν : Measure X)

variable [DecidableEq I]

/-- The original native mixed loss under any unilateral native mixed deviation is the frozen
mean-field cost plus its exact self-interaction correction divided by the number of
players. -/
@[folklore]
theorem loss_deviate (V : C(X, ℝ)) (k : C(X × X, ℝ))
    (μ ν : ProbabilityMeasure X) (i : I) :
    (mixedGame (I := I) V k).loss i (Game.deviate (fun _ ↦ μ) i ν) =
      (∫ x, MeasureVI.kernelField V k μ x ∂(ν : Measure X)) +
      (Fintype.card I : ℝ)⁻¹ * selfInteractionCorrection k μ ν := by
  classical
  let π : I → ProbabilityMeasure X := Game.deviate (fun _ ↦ μ) i ν
  have hπi : π i = ν := by simp [π, Game.deviate]
  have hπj (j : I) (hj : j ≠ i) : π j = μ := by simp [π, Game.deviate, hj]
  have hp (j : I) : (∫ a, k (a i, a j) ∂profileLaw π) =
      (∫ x, row k μ x ∂(ν : Measure X)) +
        if j = i then (∫ x, diagonal k x ∂(ν : Measure X)) -
          (∫ x, row k μ x ∂(ν : Measure X)) else 0 := by
    by_cases hj : j = i
    · subst j
      rw [ite_eq_left rfl]
      change (∫ a, diagonal k (a i) ∂profileLaw π) = _
      rw [integral_coordinate, hπi]
      ring
    · rw [ite_eq_right hj, add_zero, integral_pair π i j (Ne.symm hj), hπi, hπj j hj]
      simp only [row_apply]
  change (∫ a, pureCost V k i a ∂profileLaw π) = _
  simp_rw [pureCost_eq]
  rw [integral_add, integral_const_mul, integral_finsetSum]
  · rw [integral_coordinate, hπi]
    simp_rw [hp]
    rw [Finset.sum_add_distrib]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]
    have hF : (∫ x, MeasureVI.kernelField V k μ x ∂(ν : Measure X)) =
        (∫ x, V x ∂(ν : Measure X)) + ∫ x, row k μ x ∂(ν : Measure X) := by
      simp_rw [MeasureVI.kernelField_apply V k μ, ← row_apply]
      exact integral_add (integrable_cost _ V) (integrable_cost _ (row k μ))
    have hC : selfInteractionCorrection k μ ν =
        (∫ x, diagonal k x ∂(ν : Measure X)) - ∫ x, row k μ x ∂(ν : Measure X) := by
      unfold selfInteractionCorrection
      simp_rw [← row_apply]
      exact integral_sub (integrable_cost _ (diagonal k)) (integrable_cost _ (row k μ))
    rw [hF, hC]
    field_simp
    ring
  · intro j _
    exact integrable_cost _ ⟨_, k.continuous.comp ((continuous_apply i).prodMk
      (continuous_apply j))⟩
  · exact integrable_cost _ ⟨_, V.continuous.comp (continuous_apply i)⟩
  · apply Integrable.const_mul
    apply integrable_finsetSum
    intro j _
    exact integrable_cost _ ⟨_, k.continuous.comp ((continuous_apply i).prodMk
      (continuous_apply j))⟩

omit [BorelSpace X] in
/-- The absolute original self-interaction correction is at most twice the uniform norm of
the original kernel, for all native population and deviation laws. -/
@[folklore]
theorem selfInteractionCorrection_bound (k : C(X × X, ℝ))
    (μ ν : ProbabilityMeasure X) : |selfInteractionCorrection k μ ν| ≤ 2 * ‖k‖ := by
  have hr (x : X) : |∫ y, k (x, y) ∂(μ : Measure X)| ≤ ‖k‖ := by
    simpa only [Real.norm_eq_abs, measureReal_def, measure_univ, ENNReal.toReal_one, mul_one] using
      (norm_integral_le_of_norm_le_const (μ := (μ : Measure X))
        (Filter.Eventually.of_forall fun y ↦ k.norm_coe_le_norm (x, y)))
  have hb (x : X) : ‖k (x, x) - ∫ y, k (x, y) ∂(μ : Measure X)‖ ≤ 2 * ‖k‖ := by
    calc
      _ ≤ ‖k (x, x)‖ + ‖∫ y, k (x, y) ∂(μ : Measure X)‖ := norm_sub_le _ _
      _ ≤ ‖k‖ + ‖k‖ := add_le_add (k.norm_coe_le_norm (x, x)) (hr x)
      _ = _ := by ring
  exact (show ‖selfInteractionCorrection k μ ν‖ ≤ 2 * ‖k‖ by
    simpa only [selfInteractionCorrection, measureReal_def, measure_univ,
      ENNReal.toReal_one, mul_one] using
      norm_integral_le_of_norm_le_const (μ := (ν : Measure X)) (Filter.Eventually.of_forall hb))

/-- Every original native kernel-VI solution gives an actual finite-player mixed approximate
Nash equilibrium with error at most four kernel norms divided by the number of players. -/
@[folklore, main_result]
theorem approx_nash (V : C(X, ℝ)) (k : C(X × X, ℝ)) (μ : ProbabilityMeasure X)
    (hμ : MeasureVI.IsFieldSolution (MeasureVI.kernelField V k) μ) :
    (mixedGame (I := I) V k).IsApproxNashEquilibrium
      (4 * ‖k‖ / Fintype.card I) (fun _ ↦ μ) := by
  classical
  refine ⟨?_, ?_⟩
  · exact (Game.mem_profiles (mixedGame V k)).mpr (fun _ ↦ mem_univ _)
  · intro i ν _
    have hself := loss_deviate (I := I) V k μ μ i
    rw [Game.deviate_self] at hself
    rw [hself, loss_deviate]
    have h1 := (abs_le.mp (selfInteractionCorrection_bound k μ μ)).2
    have h2 := (abs_le.mp (selfInteractionCorrection_bound k μ ν)).1
    have h := hμ ν
    have hc : 0 ≤ (Fintype.card I : ℝ)⁻¹ := inv_nonneg.mpr card_pos.le
    have hh := mul_le_mul_of_nonneg_left (by linarith :
      selfInteractionCorrection k μ μ ≤ selfInteractionCorrection k μ ν + 4 * ‖k‖) hc
    rw [div_eq_mul_inv]
    nlinarith only [h, hh]

omit [MeasurableSpace X] [BorelSpace X] in
/-- The proved native finite-player Nash error tends to zero as the number of players grows. -/
@[folklore]
theorem nash_error_tendsto_zero (k : C(X × X, ℝ)) :
    Filter.Tendsto (fun n : ℕ ↦ 4 * ‖k‖ / (n + 1 : ℕ)) Filter.atTop (nhds 0) := by
  exact (tendsto_const_div_atTop_nhds_zero_nat (4 * ‖k‖)).comp
    (Filter.tendsto_add_atTop_nat 1)

/-- For the actual native homogeneous product laws of increasing finite populations, every
original continuous empirical observable converges in probability to its population
integral. -/
@[folklore, main_result]
theorem empirical_deviation_tendsto_zero (μ : ProbabilityMeasure X) (f : C(X, ℝ))
    {ε : ℝ} (hε : 0 < ε) :
    Filter.Tendsto (fun n : ℕ ↦ profileLaw (fun _ : Fin (n + 1) ↦ μ)
      {a | ε ≤ |(∫ x, f x ∂(empirical a : Measure X)) - ∫ x, f x ∂(μ : Measure X)|})
      Filter.atTop (nhds 0) := by
  have hb := (tendsto_const_div_atTop_nhds_zero_nat (‖f‖ ^ 2 / ε ^ 2)).comp
    (Filter.tendsto_add_atTop_nat 1)
  have hb' : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (‖f‖ ^ 2 / ((n + 1 : ℕ) * ε ^ 2)))
      Filter.atTop (nhds 0) := by
    have hb0 : Filter.Tendsto (fun n : ℕ ↦
        ENNReal.ofReal ((‖f‖ ^ 2 / ε ^ 2) / (n + 1 : ℕ))) Filter.atTop (nhds 0) := by
      simpa only [Function.comp_apply, ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hb
    convert hb0 using 1
    ext n
    congr 1
    ring
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hb'
    (fun _ ↦ bot_le) (fun n ↦ ?_)
  simpa only [Fintype.card_fin] using
    empirical_deviation_bound (I := Fin (n + 1)) μ f hε

variable [Nonempty X]

/-- Original compact continuous cost data construct a native mean-field solution and an
actual approximate Nash profile for any given nonempty finite set of players. -/
@[folklore]
theorem exists_approx_nash (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    ∃ μ : ProbabilityMeasure X, MeasureVI.IsFieldSolution (MeasureVI.kernelField V k) μ ∧
      (mixedGame (I := I) V k).IsApproxNashEquilibrium
        (4 * ‖k‖ / Fintype.card I) (fun _ ↦ μ) := by
  obtain ⟨μ, hμ⟩ := MeasureVI.exists_kernel_solution V k
  exact ⟨μ, hμ, approx_nash V k μ hμ⟩

/-- Original compact continuous cost data construct one native mean-field law whose actual
mixed profiles are approximate Nash for every positive finite population size. -/
@[folklore, main_result]
theorem exists_approx_nash_family (V : C(X, ℝ)) (k : C(X × X, ℝ)) :
    ∃ μ : ProbabilityMeasure X, MeasureVI.IsFieldSolution (MeasureVI.kernelField V k) μ ∧
      ∀ n : ℕ, (mixedGame (I := Fin (n + 1)) V k).IsApproxNashEquilibrium
        (4 * ‖k‖ / (n + 1 : ℕ)) (fun _ ↦ μ) := by
  obtain ⟨μ, hμ⟩ := MeasureVI.exists_kernel_solution V k
  refine ⟨μ, hμ, fun n ↦ ?_⟩
  simpa only [Fintype.card_fin] using approx_nash (I := Fin (n + 1)) V k μ hμ

end OptimizationDynamics.MeanFieldPopulation
