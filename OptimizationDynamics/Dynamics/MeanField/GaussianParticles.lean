/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FinitePopulation
public import OptimizationDynamics.Probability.StrongMarkov
public import OptimizationDynamics.Foundations.Probability.Kernel.RandomMap
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Def
import OptimizationDynamics.Dynamics.Sampling.GaussianGibbs
import OptimizationDynamics.Probability.MarkovMarginal
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Original Gaussian mean-feedback particles

A finite nonempty real population evolves by empirical-mean feedback with fresh
independent Gaussian noise. Its initial law is the original Gaussian product;
its later actual native path marginals are derived without assuming independent
particles. An exact intertwining with a common-shift construction identifies the
full finite-particle mixture law, its coordinate variances and distinct-particle
covariances. The original law-dependent population update preserves the given
Gaussian, and original finite-particle rows use its actual empirical probability.

Native product integration, Gaussian convolution, moments and Ionescu–Tulcea
consistency supply these classical identities. Real states are unbounded; no
compact-state assumption or supplied law, moment or coupling certificate is used.
This is a discrete, scalar, mean-feedback model with stationary population initial
law. General state feedback, nonlinear or controlled interactions and continuous
time require further results. Quantitative chaos is proved in the convergence module.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory ProbabilityTheory.Kernel Function Set Filter
open scoped ENNReal NNReal Topology BigOperators

namespace OptimizationDynamics.GaussianParticles

variable {I : Type*} [Fintype I]

/-- The original independent Gaussian population law, used for initial particles and fresh noise. -/
def product (m : ℝ) (s : ℝ≥0) : Measure (I → ℝ) := Measure.pi (fun _ : I ↦ gaussianReal m (s ^ 2))

/-- The given native product Gaussian law has total mass one. -/
@[folklore]
instance product_probability (m : ℝ) (s : ℝ≥0) : IsProbabilityMeasure (product (I := I) m s) := by
  unfold product; infer_instance

/-- The self-inclusive finite population mean. Nonempty populations have positive cardinality. -/
def average (x : I → ℝ) : ℝ := (Fintype.card I : ℝ)⁻¹ * ∑ i, x i

/-- The finite empirical mean is measurable on the original real population space. -/
@[folklore]
theorem average_measurable : Measurable (average : (I → ℝ) → ℝ) := by
  unfold average; fun_prop

/-- Each original product-law coordinate has the prescribed native Gaussian distribution. -/
@[folklore]
theorem coordinate_law (m : ℝ) (s : ℝ≥0) (i : I) :
    HasLaw (fun y : I → ℝ ↦ y i) (gaussianReal m (s ^ 2)) (product m s) where
  aemeasurable := (measurable_pi_apply i).aemeasurable
  map_eq := (measurePreserving_eval (fun _ : I ↦ gaussianReal m (s ^ 2)) i).map_eq

/-- The original empirical mean is Gaussian, by native independence of product coordinates. -/
@[folklore]
theorem average_gaussian (m : ℝ) (s : ℝ≥0) :
    HasGaussianLaw (average : (I → ℝ) → ℝ) (product m s) := by
  have hi : iIndepFun (fun i (y : I → ℝ) ↦ y i) (product m s) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (μ := fun _ : I ↦ gaussianReal m (s ^ 2))
      (fun _ ↦ measurable_id.aemeasurable)
  have hsum := hi.hasGaussianLaw_fun_sum (fun i ↦ (coordinate_law m s i).hasGaussianLaw)
  convert! hsum.fun_smul (Fintype.card I : ℝ)⁻¹ using 1

/-- Native Gaussian moments derive square integrability of each original coordinate. -/
@[folklore]
theorem coordinate_memLp (m : ℝ) (s : ℝ≥0) (i : I) : MemLp (fun y : I → ℝ ↦ y i) 2 (product m s) :=
  (coordinate_law m s i).hasGaussianLaw.memLp_two

variable [Nonempty I]

/-- The original empirical mean has expectation equal to the prescribed population mean. -/
@[folklore]
theorem average_mean (m : ℝ) (s : ℝ≥0) : (∫ y, average y ∂product (I := I) m s) = m := by
  have hi (i : I) : (∫ y : I → ℝ, y i ∂product m s) = m := by
    have h := integral_comp_eval (μ := fun _ : I ↦ gaussianReal m (s ^ 2))
      (i := i) (f := id) aestronglyMeasurable_id
    simpa [product] using h.trans integral_id_gaussianReal
  unfold average
  rw [integral_const_mul, integral_finsetSum Finset.univ
    (fun i _ ↦ (coordinate_memLp m s i).integrable (by norm_num))]
  simp_rw [hi]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The original empirical mean has native variance `s²/N`, including degenerate Gaussians.
No compactness or supplied moment certificate is needed. -/
@[folklore]
theorem average_variance (m : ℝ) (s : ℝ≥0) :
    Var[average; product (I := I) m s] = (s : ℝ) ^ 2 / Fintype.card I := by
  have hv := variance_sum_pi (μ := fun _ : I ↦ gaussianReal m (s ^ 2)) (X := fun _ ↦ id)
    (fun _ ↦ memLp_id_gaussianReal' (μ := m) (v := s ^ 2) 2 (by norm_num))
  have hsum : (∑ i : I, fun y : I → ℝ ↦ y i) = (fun y : I → ℝ ↦ ∑ i, y i) := by
    funext y
    exact Finset.sum_apply y Finset.univ (fun i (y : I → ℝ) ↦ y i)
  simp only [id_eq] at hv
  rw [hsum] at hv
  unfold average
  rw [variance_const_mul]
  change _ * Var[(fun y : I → ℝ ↦ ∑ i, y i); Measure.pi _] = _
  rw [hv]
  simp only [variance_id_gaussianReal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    NNReal.coe_pow]
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The actual unbounded Gaussian empirical mean has exactly the native law `N(m,s²/N)`. -/
@[folklore]
theorem average_law (m : ℝ) (s : ℝ≥0) :
    (product (I := I) m s).map average = gaussianReal m (s ^ 2 / Fintype.card I) := by
  rw [(average_gaussian m s).map_eq_gaussianReal, average_mean, average_variance]
  congr 1
  apply NNReal.coe_injective
  simp only [Real.coe_toNNReal', NNReal.coe_div, NNReal.coe_pow, NNReal.coe_natCast]
  exact max_eq_left (by positivity)

/-- A native random-map transition computes a function of the old state and replaces
the second coordinate by independent fresh noise. Its actual pushed law is a product. -/
@[folklore]
theorem fresh_pair_comp {S N T : Type*} [MeasurableSpace S] [MeasurableSpace N] [MeasurableSpace T]
    (ρ : Measure S) [SFinite ρ] (ν : ProbabilityMeasure N) (f : S → T) (hf : Measurable f) :
    randomMap ν (fun p : S × N ↦ (f p.1, p.2)) ∘ₘ ρ = (ρ.map f).prod (ν : Measure N) := by
  have hm : Measurable (fun p : S × N ↦ (f p.1, p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  rw [randomMap, ← Measure.map_comp _ _ hm, ← Measure.compProd_eq_comp_prod,
    Measure.compProd_const]
  have he : (fun p : S × N ↦ (f p.1, p.2)) = Prod.map f id := by
    funext p
    rcases p with ⟨x, y⟩
    rfl
  rw [he]
  simpa only [Measure.map_id] using (Measure.map_prod_map ρ (ν : Measure N) hf measurable_id).symm

/-- The centered original empirical mean has native Gaussian law `N(0,s²/N)`. -/
@[folklore]
theorem centered_average_law (m : ℝ) (s : ℝ≥0) :
    (product (I := I) m s).map (fun y ↦ average y - m) =
      gaussianReal 0 (s ^ 2 / Fintype.card I) := by
  have he : (fun y : I → ℝ ↦ average y - m) = (fun x : ℝ ↦ x + (-m)) ∘ average := by
    funext y; simp [sub_eq_add_neg]
  rw [he, ← Measure.map_map (by fun_prop) average_measurable, average_law,
    gaussianReal_map_add_const]
  simp

/-- A common shift of all particles shifts the original empirical mean by the same amount. -/
@[folklore]
theorem average_shift (d : ℝ) (y : I → ℝ) : average (fun i ↦ d + y i) = d + average y := by
  unfold average
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  field_simp

/-- The prescribed native probability of the full fresh Gaussian noise vector. -/
def noise (m : ℝ) (s : ℝ≥0) : ProbabilityMeasure (I → ℝ) := (product m s).toProbabilityMeasure

/-- The original empirical-mean feedback update: `Xᵢ′ = b(average X-m)+ζᵢ`.
The fresh coordinates have law `N(m,s²)`; the interacting particles need not be independent. -/
def particleUpdate (m : ℝ) (b : ℝ≥0) (p : (I → ℝ) × (I → ℝ)) : I → ℝ :=
  fun i ↦ b * (average p.1 - m) + p.2 i

/-- The actual interacting finite-population transition, constructed from fresh product noise. -/
def particleKernel (m : ℝ) (s b : ℝ≥0) : Kernel (I → ℝ) (I → ℝ) :=
  randomMap (noise m s) (particleUpdate m b)

omit [Nonempty I] in
/-- The original interacting update is jointly measurable in population and noise. -/
@[folklore]
theorem measurable_particleUpdate (m : ℝ) (b : ℝ≥0) :
    Measurable (particleUpdate (I := I) m b) := by
  unfold particleUpdate average
  fun_prop

/-- The original interacting transition has probability rows. -/
@[folklore]
instance particleKernel_markov (m : ℝ) (s b : ℝ≥0) :
    IsMarkovKernel (particleKernel (I := I) m s b) :=
  isMarkovKernel_randomMap _ (measurable_particleUpdate m b)

/-- The common-shift update in the synchronous construction, before the fresh vector is drawn. -/
def errorUpdate (m : ℝ) (b : ℝ≥0) (z : ℝ × (I → ℝ)) : ℝ := b * (z.1 + average z.2 - m)

/-- The native common-shift and fresh-reference-vector transition. Its projection to
the original particles is proved below, rather than assumed as a law certificate. -/
def coupledKernel (m : ℝ) (s b : ℝ≥0) : Kernel (ℝ × (I → ℝ)) (ℝ × (I → ℝ)) :=
  randomMap (noise m s) (fun p ↦ (errorUpdate m b p.1, p.2))

omit [Nonempty I] in
/-- The common-shift update is measurable in the actual coupled state. -/
@[folklore]
theorem measurable_errorUpdate (m : ℝ) (b : ℝ≥0) : Measurable (errorUpdate (I := I) m b) := by
  unfold errorUpdate average
  fun_prop

/-- The coupled common-shift construction has probability rows. -/
@[folklore]
instance coupledKernel_markov (m : ℝ) (s b : ℝ≥0) : IsMarkovKernel (coupledKernel (I := I) m s b) :=
  isMarkovKernel_randomMap _
    ((measurable_errorUpdate m b).comp measurable_fst |>.prodMk measurable_snd)

/-- The original particle population obtained by adding the common shift to the reference vector. -/
def project (z : ℝ × (I → ℝ)) : I → ℝ := fun i ↦ z.1 + z.2 i

omit [Fintype I] [Nonempty I] in
/-- The common-shift projection to the original population is measurable. -/
@[folklore]
theorem measurable_project : Measurable (project : (ℝ × (I → ℝ)) → (I → ℝ)) := by
  unfold project; fun_prop

/-- Independent native Gaussian convolution computes the next common-shift law
with variance `b²(v+s²/N)` from the actual product state. -/
@[folklore]
theorem error_map (m : ℝ) (s b v : ℝ≥0) :
    ((gaussianReal 0 v).prod (product (I := I) m s)).map (errorUpdate m b) =
      gaussianReal 0 (b ^ 2 * (v + s ^ 2 / Fintype.card I)) := by
  have hcenter : Measurable (fun y : I → ℝ ↦ average y - m) := average_measurable.sub_const m
  have hp := Measure.map_prod_map (gaussianReal 0 v) (product (I := I) m s)
    measurable_id hcenter
  simp only [Measure.map_id] at hp
  calc
    _ = (((gaussianReal 0 v).prod (product (I := I) m s)).map
        (Prod.map id (fun y ↦ average y - m))).map
        (fun p : ℝ × ℝ ↦ (b : ℝ) * (p.1 + p.2)) := by
      rw [Measure.map_map (by fun_prop) (measurable_id.prodMap hcenter)]
      congr 1
      funext z
      simp only [Function.comp_def, Prod.map_fst, Prod.map_snd, id_eq, errorUpdate]
      ring
    _ = ((gaussianReal 0 v).prod (gaussianReal 0 (s ^ 2 / Fintype.card I))).map
        (fun p : ℝ × ℝ ↦ (b : ℝ) * (p.1 + p.2)) := by rw [← hp, centered_average_law]
    _ = ((gaussianReal 0 v) ∗ gaussianReal 0 (s ^ 2 / Fintype.card I)).map
        (fun x : ℝ ↦ (b : ℝ) * x) := by
      rw [Measure.conv, Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = _ := by
      rw [gaussianReal_conv_gaussianReal, gaussianReal_map_const_mul]
      simp only [zero_add, mul_zero]
      congr 1

/-- The original coupled transition derives the next centered Gaussian error law
and its independence from the newly sampled reference vector. -/
@[folklore]
theorem coupled_push (m : ℝ) (s b v : ℝ≥0) :
    coupledKernel (I := I) m s b ∘ₘ ((gaussianReal 0 v).prod (product m s)) =
      (gaussianReal 0 (b ^ 2 * (v + s ^ 2 / Fintype.card I))).prod (product m s) := by
  rw [coupledKernel, fresh_pair_comp _ _ _ (measurable_errorUpdate m b), error_map,
    noise, Measure.coe_toProbabilityMeasure]

/-- The actual coupled kernel intertwines exactly with the original interacting
particle kernel under the common-shift projection. -/
@[folklore]
theorem coupled_map_project (m : ℝ) (s b : ℝ≥0) :
    (coupledKernel (I := I) m s b).map project =
      (particleKernel m s b).comap project measurable_project := by
  have hF : Measurable (fun p : (ℝ × (I → ℝ)) × (I → ℝ) ↦ (errorUpdate m b p.1, p.2)) :=
    ((measurable_errorUpdate m b).comp measurable_fst).prodMk measurable_snd
  ext1 z
  rw [Kernel.map_apply _ measurable_project, coupledKernel,
    randomMap_apply _ hF,
    Kernel.comap_apply, particleKernel, randomMap_apply _ (measurable_particleUpdate m b)]
  have hFz : Measurable (fun ξ : I → ℝ ↦ (errorUpdate m b z, ξ)) :=
    measurable_const.prodMk measurable_id
  rw [Measure.map_map measurable_project hFz]
  congr 1
  funext ξ
  funext i
  dsimp [project, errorUpdate, particleUpdate]
  change (b : ℝ) * (z.1 + average z.2 - m) + ξ i =
    (b : ℝ) * (average (fun j ↦ z.1 + z.2 j) - m) + ξ i
  rw [average_shift]

/-- Projecting an actual coupled-law push equals applying the original particle
transition to the projected law. -/
@[folklore]
theorem projection_comp (m : ℝ) (s b : ℝ≥0) (ρ : Measure (ℝ × (I → ℝ))) :
    (coupledKernel m s b ∘ₘ ρ).map project = particleKernel m s b ∘ₘ ρ.map project := by
  rw [Measure.map_comp _ _ measurable_project, coupled_map_project,
    ← Kernel.comp_deterministic_eq_comap _ measurable_project, ← Measure.comp_assoc,
    Measure.deterministic_comp_eq_map measurable_project]

/-- The explicit scalar variance sequence. Its identification with the actual original
particle error is a proved consequence of native path consistency and Gaussian convolution. -/
def errorVariance (s b : ℝ≥0) : ℕ → ℝ≥0
  | 0 => 0
  | n + 1 => b ^ 2 * (errorVariance s b n + s ^ 2 / Fintype.card I)

/-- The original coupled initial law: zero common shift and the given independent population. -/
def initial (m : ℝ) (s : ℝ≥0) : Measure (ℝ × (I → ℝ)) :=
  (Measure.dirac 0).prod (product m s)

/-- The original coupled initial law is a native probability. -/
@[folklore]
instance initial_probability (m : ℝ) (s : ℝ≥0) : IsProbabilityMeasure (initial (I := I) m s) := by
  unfold initial
  infer_instance

/-- The actual time marginal of the native infinite trajectory of the original interacting
particle kernel, starting from the prescribed independent Gaussian population. -/
def particleLaw (m : ℝ) (s b : ℝ≥0) (n : ℕ) : Measure (I → ℝ) :=
  (markovTrajectoryMeasure (particleKernel m s b) (product m s)).map (fun ω ↦ ω n)

/-- Every actual original interacting-particle time marginal has total mass one. -/
@[folklore]
instance particleLaw_probability (m : ℝ) (s b : ℝ≥0) (n : ℕ) :
    IsProbabilityMeasure (particleLaw (I := I) m s b n) := by
  unfold particleLaw; infer_instance

/-- The actual time marginal of the constructed native coupled trajectory. -/
def coupledLaw (m : ℝ) (s b : ℝ≥0) (n : ℕ) : Measure (ℝ × (I → ℝ)) :=
  (markovTrajectoryMeasure (coupledKernel m s b) (initial m s)).map (fun ω ↦ ω n)

/-- Every actual coupled marginal is the computed centered Gaussian shift times
the original reference product law. The independence and recurrence are derived. -/
@[folklore]
theorem coupled_law (m : ℝ) (s b : ℝ≥0) (n : ℕ) :
    coupledLaw (I := I) m s b n =
      (gaussianReal 0 (errorVariance (I := I) s b n)).prod (product m s) := by
  induction n with
  | zero =>
    unfold coupledLaw
    rw [markovTrajectoryMeasure_initial]
    simp only [errorVariance, gaussianReal_zero_var, initial]
  | succ n ih =>
    unfold coupledLaw
    rw [markovTrajectoryMeasure_marginal_succ]
    change coupledKernel m s b ∘ₘ coupledLaw m s b n = _
    rw [ih, coupled_push]
    rfl

omit [Nonempty I] in
/-- The original coupled initial law projects to the prescribed particle initial law. -/
@[folklore]
theorem initial_projection (m : ℝ) (s : ℝ≥0) :
    (initial (I := I) m s).map project = product m s := by
  rw [initial, Measure.dirac_prod, Measure.map_map measurable_project measurable_prodMk_left]
  have he : (project : (ℝ × (I → ℝ)) → (I → ℝ)) ∘ (fun y ↦ (0, y)) = id := by
    funext y
    funext i
    simp [project]
  rw [he, Measure.map_id]

/-- Native finite-prefix consistency and exact kernel intertwining identify every
actual original interacting-particle marginal with the projected coupled marginal. -/
@[folklore]
theorem particle_law_projection (m : ℝ) (s b : ℝ≥0) (n : ℕ) :
    particleLaw (I := I) m s b n = (coupledLaw m s b n).map project := by
  induction n with
  | zero =>
    unfold particleLaw coupledLaw
    rw [markovTrajectoryMeasure_initial, markovTrajectoryMeasure_initial, initial_projection]
  | succ n ih =>
    have hx : particleLaw (I := I) m s b (n + 1) = particleKernel m s b ∘ₘ particleLaw m s b n :=
      markovTrajectoryMeasure_marginal_succ _ _ n
    have hz : coupledLaw (I := I) m s b (n + 1) = coupledKernel m s b ∘ₘ coupledLaw m s b n :=
      markovTrajectoryMeasure_marginal_succ _ _ n
    rw [hx, hz, projection_comp, ih]

/-- Every actual original particle marginal is the common-shift mixture of the
computed centered Gaussian with the prescribed product population. No Gaussian marginal,
independence of interacting particles, coupling or recurrence certificate is supplied. -/
@[folklore, main_result]
theorem particle_law (m : ℝ) (s b : ℝ≥0) (n : ℕ) :
    particleLaw (I := I) m s b n =
      ((gaussianReal 0 (errorVariance (I := I) s b n)).prod (product m s)).map project := by
  rw [particle_law_projection, coupled_law]

/-- Strict empirical-mean feedback bounds the computed actual common-shift
variance uniformly in time by `b²s²/(N(1-b²))`. -/
@[folklore]
theorem errorVariance_bound (s b : ℝ≥0) (hb : b < 1) (n : ℕ) :
    errorVariance (I := I) s b n ≤ b ^ 2 * (s ^ 2 / Fintype.card I) / (1 - b ^ 2) := by
  have hb2 : b ^ 2 < 1 := pow_lt_one₀ (by positivity) hb (by norm_num)
  have hfix : b ^ 2 * (b ^ 2 * (s ^ 2 / Fintype.card I) / (1 - b ^ 2) +
      s ^ 2 / Fintype.card I) = b ^ 2 * (s ^ 2 / Fintype.card I) / (1 - b ^ 2) := by
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_div, NNReal.coe_pow,
      NNReal.coe_sub hb2.le, NNReal.coe_one, NNReal.coe_natCast]
    have hb2R : (b : ℝ) ^ 2 < 1 := by exact_mod_cast hb2
    have hdenR : (1 : ℝ) - (b : ℝ) ^ 2 ≠ 0 := by linarith
    field_simp
    ring
  induction n with
  | zero => exact zero_le
  | succ n ih =>
    change b ^ 2 * (errorVariance (I := I) s b n + s ^ 2 / Fintype.card I) ≤ _
    calc
      _ ≤ b ^ 2 * (b ^ 2 * (s ^ 2 / Fintype.card I) / (1 - b ^ 2) +
          s ^ 2 / Fintype.card I) :=
        mul_le_mul_of_nonneg_left (_root_.add_le_add ih le_rfl) (by positivity)
      _ = _ := hfix

omit [Nonempty I] in
/-- At unit feedback, the actual common-shift variance grows as `n s²/N`.
This identity concerns the variance already identified with the original particle laws. -/
@[folklore]
theorem errorVariance_critical (s : ℝ≥0) (n : ℕ) :
    errorVariance (I := I) s 1 n = n * (s ^ 2 / Fintype.card I) := by
  induction n with
  | zero => simp [errorVariance]
  | succ n ih => simp [errorVariance, ih, Nat.cast_add, add_mul]

omit [Fintype I] [Nonempty I] in
/-- Native Gaussian second moments and nonnegative variance bound the centered
Gaussian absolute first moment by the square root of its variance. -/
@[folklore]
theorem gaussian_abs_moment_le (v : ℝ≥0) :
    (∫ x : ℝ, |x| ∂gaussianReal 0 v) ≤ Real.sqrt v := by
  have hM : MemLp (fun x : ℝ ↦ |x|) 2 (gaussianReal 0 v) := by
    simpa only [Real.norm_eq_abs, id_eq] using
      (memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)).norm
  have hv := variance_eq_sub hM
  have hn := variance_nonneg (fun x : ℝ ↦ |x|) (gaussianReal 0 v)
  have hi : 0 ≤ ∫ x : ℝ, |x| ∂gaussianReal 0 v := integral_nonneg (fun _ ↦ abs_nonneg _)
  simp only [Pi.pow_apply, sq_abs, Transport.Gaussian.gaussian_secondMoment, zero_pow,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_add] at hv
  have hsq := Real.sq_sqrt v.coe_nonneg
  have hs := Real.sqrt_nonneg (v : ℝ)
  nlinarith

variable {J : Type*} [Fintype J]

omit [Nonempty I] in
/-- Any injection of a finite coordinate set preserves the prescribed product
population law. Native product independence derives the projected joint distribution. -/
@[folklore]
theorem product_projection (m : ℝ) (s : ℝ≥0) (e : J ↪ I) :
    (product (I := I) m s).map (fun y j ↦ y (e j)) = product (I := J) m s := by
  have hi : iIndepFun (fun i (y : I → ℝ) ↦ y i) (product m s) :=
    iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (μ := fun _ : I ↦ gaussianReal m (s ^ 2))
      (fun _ ↦ measurable_id.aemeasurable)
  have hp := (hi.precomp e.injective).map_fun_eq_pi_map
    (fun j ↦ (measurable_pi_apply (e j)).aemeasurable)
  change (product m s).map (fun y j ↦ y (e j)) = _ at hp
  rw [hp]
  congr 1
  funext j
  exact (coordinate_law m s (e j)).map_eq

/-- The first fixed `k` coordinates of a population with `k+N+1` particles. -/
def firstCoordinates (k N : ℕ) : Fin k ↪ Fin (k + N + 1) :=
  Fin.castLEEmb (by omega)

omit [Fintype I] [Nonempty I] in
/-- The original nonlinear population row uses the current law's own mean and
fresh centered Gaussian noise. The update ignores the current individual state. -/
def populationKernel (m : ℝ) (s b : ℝ≥0) (μ : Measure ℝ) : Kernel ℝ ℝ :=
  randomMap (gaussianReal 0 (s ^ 2)).toProbabilityMeasure
    (fun p : ℝ × ℝ ↦ m + b * ((∫ x, x ∂μ) - m) + p.2)

omit [Fintype I] [Nonempty I] in
/-- Applying the original law-dependent population kernel to its given Gaussian
input derives the actual nonlinear next law, with mean `m+b(a-m)` and variance `s²`. -/
@[folklore]
theorem population_gaussian_push (m a : ℝ) (s b v : ℝ≥0) :
    populationKernel m s b (gaussianReal a v) ∘ₘ gaussianReal a v =
      gaussianReal (m + b * (a - m)) (s ^ 2) := by
  have he : (fun p : ℝ × ℝ ↦ m + b * ((∫ x, x ∂gaussianReal a v) - m) + p.2) =
      (fun p : ℝ × ℝ ↦ Transport.Gaussian.affine 0 (m + b * (a - m)) p.1 + p.2) := by
    funext p
    simp [Transport.Gaussian.affine, integral_id_gaussianReal]
  rw [populationKernel, he, GaussianSampling.gaussian_affine_noise_comp]
  simp

omit [Fintype I] [Nonempty I] in
/-- The prescribed Gaussian is self-consistent for the original population row
defined using that same law's mean. Invariance is derived from the original data. -/
@[folklore]
theorem population_selfconsistent (m : ℝ) (s b : ℝ≥0) :
    (populationKernel m s b (gaussianReal m (s ^ 2))).Invariant (gaussianReal m (s ^ 2)) := by
  change populationKernel m s b (gaussianReal m (s ^ 2)) ∘ₘ gaussianReal m (s ^ 2) = _
  rw [population_gaussian_push]
  simp

/-- Every actual interacting-particle coordinate has native Gaussian law
`N(m,s²+vₙ)`, including time zero and zero variance. -/
@[folklore, main_result]
theorem particle_coordinate_gaussian (m : ℝ) (s b : ℝ≥0) (n : ℕ) (i : I) :
    (particleLaw (I := I) m s b n).map (fun x ↦ x i) =
      gaussianReal m (s ^ 2 + errorVariance (I := I) s b n) := by
  rw [particle_law, Measure.map_map (measurable_pi_apply i) measurable_project]
  let v := errorVariance (I := I) s b n
  have hp := Measure.map_prod_map (gaussianReal 0 v) (product (I := I) m s)
    measurable_id (measurable_pi_apply i)
  rw [Measure.map_id, (coordinate_law m s i).map_eq] at hp
  calc
    _ = (((gaussianReal 0 v).prod (product (I := I) m s)).map
        (Prod.map id (fun y ↦ y i))).map (fun p : ℝ × ℝ ↦ p.1 + p.2) := by
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      rfl
    _ = (gaussianReal 0 v) ∗ gaussianReal m (s ^ 2) := by rw [← hp]; rfl
    _ = _ := by rw [gaussianReal_conv_gaussianReal, zero_add, add_comm]

/-- Every pair of distinct actual interacting particles has native covariance
equal to the computed common-shift variance. Finite-particle independence is not assumed. -/
@[folklore, main_result]
theorem particle_covariance (m : ℝ) (s b : ℝ≥0) (n : ℕ) (i j : I) (hij : i ≠ j) :
    cov[(fun x ↦ x i), (fun x ↦ x j); particleLaw (I := I) m s b n] =
      errorVariance (I := I) s b n := by
  rw [particle_law, covariance_map_fun (measurable_pi_apply i).aestronglyMeasurable
    (measurable_pi_apply j).aestronglyMeasurable measurable_project.aemeasurable]
  let v := errorVariance (I := I) s b n
  let ρ := (gaussianReal 0 v).prod (product (I := I) m s)
  have hM := memLp_id_gaussianReal' (μ := 0) (v := v) 2 (by norm_num)
  have hD : MemLp (fun z : ℝ × (I → ℝ) ↦ z.1) 2 ρ := hM.comp_fst _
  have hYi : MemLp (fun z : ℝ × (I → ℝ) ↦ z.2 i) 2 ρ := (coordinate_memLp m s i).comp_snd _
  have hYj : MemLp (fun z : ℝ × (I → ℝ) ↦ z.2 j) 2 ρ := (coordinate_memLp m s j).comp_snd _
  have hdY (a : I) : cov[(fun z : ℝ × (I → ℝ) ↦ z.1), (fun z ↦ z.2 a); ρ] = 0 :=
    covariance_fst_snd_prod hM (coordinate_memLp m s a)
  have hdD : cov[(fun z : ℝ × (I → ℝ) ↦ z.1), (fun z ↦ z.1); ρ] = v := by
    rw [covariance_self hD.aemeasurable]
    exact (measurePreserving_fst.variance_fun_comp hM.aemeasurable).trans variance_id_gaussianReal
  have hyy : cov[(fun z : ℝ × (I → ℝ) ↦ z.2 i), (fun z ↦ z.2 j); ρ] = 0 := by
    have hi : iIndepFun (fun a (y : I → ℝ) ↦ y a) (product m s) :=
      iIndepFun_pi (X := fun _ (x : ℝ) ↦ x) (μ := fun _ : I ↦ gaussianReal m (s ^ 2))
        (fun _ ↦ measurable_id.aemeasurable)
    have hc := covariance_map_fun (μ := ρ) (Z := Prod.snd)
      (X := fun y : I → ℝ ↦ y i) (Y := fun y : I → ℝ ↦ y j)
      (measurable_pi_apply i).aestronglyMeasurable
      (measurable_pi_apply j).aestronglyMeasurable measurable_snd.aemeasurable
    rw [Measure.map_snd_prod] at hc
    simp only [measure_univ, one_smul] at hc
    exact hc.symm.trans ((hi.indepFun hij).covariance_eq_zero
      (coordinate_memLp m s i) (coordinate_memLp m s j))
  change cov[(fun z ↦ z.1) + (fun z ↦ z.2 i),
    (fun z ↦ z.1) + (fun z ↦ z.2 j); ρ] = _
  rw [covariance_add_left hD hYi (hD.add hYj), covariance_add_right hD hD hYj,
    covariance_add_right hYi hD hYj, hdD, hdY j,
    covariance_comm (fun z : ℝ × (I → ℝ) ↦ z.2 i), hdY i, hyy]
  simp [v]

/-- The finite average in the original particle update is exactly the mean of
the existing native self-inclusive empirical probability, without compactness. -/
@[folklore]
theorem average_empirical (x : I → ℝ) :
    (∫ z, z ∂(MeanFieldPopulation.empirical x : Measure ℝ)) = average x := by
  exact MeanFieldPopulation.integral_empirical x (ContinuousMap.id ℝ)

omit [Fintype I] [Nonempty I] in
/-- Every original law-dependent population row has the computed native
Gaussian law determined by that law's own mean. -/
@[folklore]
theorem population_apply (m x : ℝ) (s b : ℝ≥0) (μ : Measure ℝ) :
    populationKernel m s b μ x = gaussianReal (m + b * ((∫ z, z ∂μ) - m)) (s ^ 2) := by
  rw [populationKernel, randomMap_apply _ (by fun_prop)]
  simpa only [Measure.coe_toProbabilityMeasure, zero_add] using
    gaussianReal_map_const_add (μ := 0) (v := s ^ 2) (m + b * ((∫ z, z ∂μ) - m))

omit [Nonempty I] in
/-- Each original interacting transition coordinate has the Gaussian law
determined by the actual current empirical mean. -/
@[folklore]
theorem particle_coordinate_row (m : ℝ) (s b : ℝ≥0) (x : I → ℝ) (i : I) :
    (particleKernel m s b x).map (fun y ↦ y i) =
      gaussianReal (m + b * (average x - m)) (s ^ 2) := by
  have hx : Measurable (fun ξ : I → ℝ ↦ particleUpdate m b (x, ξ)) := by
    unfold particleUpdate average; fun_prop
  rw [particleKernel, randomMap_apply _ (measurable_particleUpdate m b),
    Measure.map_map (measurable_pi_apply i) hx]
  change (↑(noise (I := I) m s) : Measure (I → ℝ)).map
    ((fun z : ℝ ↦ b * (average x - m) + z) ∘ (fun y : I → ℝ ↦ y i)) = _
  rw [noise, Measure.coe_toProbabilityMeasure,
    ← Measure.map_map (g := fun z : ℝ ↦ (b : ℝ) * (average x - m) + z)
      (f := fun y : I → ℝ ↦ y i) (by fun_prop) (measurable_pi_apply i),
    (coordinate_law m s i).map_eq, gaussianReal_map_const_add]

/-- Every original particle transition coordinate is exactly the original
law-dependent population row evaluated at the existing native empirical probability. -/
@[folklore]
theorem particle_empirical_row (m : ℝ) (s b : ℝ≥0) (x : I → ℝ) (i : I) :
    (particleKernel m s b x).map (fun y ↦ y i) =
      populationKernel m s b (MeanFieldPopulation.empirical x : Measure ℝ) (x i) := by
  rw [particle_coordinate_row, population_apply, average_empirical]

omit [Fintype I] [Nonempty I] in
/-- The original nonlinear population-law update obtained by applying its own
law-dependent kernel, rather than a supplied comparison-law sequence. -/
def populationStep (m : ℝ) (s b : ℝ≥0) (μ : Measure ℝ) : Measure ℝ := populationKernel m s b μ ∘ₘ μ

omit [Fintype I] [Nonempty I] in
/-- Every original nonlinear population iterate from the prescribed Gaussian
is that same law. Thus the product target in the chaos theorem comes from the
original law-dependent dynamics at its stationary initial population. -/
@[folklore, main_result]
theorem population_iterates (m : ℝ) (s b : ℝ≥0) (n : ℕ) :
    (populationStep m s b)^[n] (gaussianReal m (s ^ 2)) = gaussianReal m (s ^ 2) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih]
    exact population_selfconsistent m s b

end OptimizationDynamics.GaussianParticles
