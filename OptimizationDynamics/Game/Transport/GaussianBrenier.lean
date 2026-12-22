/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Two
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.Gradient.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Original native real Gaussian Brenier transport

The source and target are given native Gaussian probabilities with original
means and standard deviations. Positive source variance derives absolute
continuity. The original affine map pushes the source to the given target and
is the native gradient of a constructed convex quadratic potential.

Every original native coupling has derived square-integrable coordinates and
finite quadratic cost. Exact native marginal integration gives a squared graph
defect identity, proving global optimality and full joint-law uniqueness. The
actual original extended quadratic transport infimum equals the classical
Gaussian formula. Every optimal measurable transport map agrees almost
everywhere with the constructed convex gradient. Zero target variance is
included through an actual Dirac-marginal argument.

These are classical one-dimensional Gaussian results. General absolutely
continuous source laws, arbitrary target laws and higher-dimensional Brenier
existence are separate scope.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal
namespace OptimizationDynamics.Transport.Gaussian

/-- The actual real affine transport function. -/
def affine (r b x : ℝ) : ℝ := r * x + b

/-- Original means and standard deviations derive the actual affine push-forward from the
given native source Gaussian to the given native target. Zero target variance is
allowed. -/
@[folklore]
theorem gaussian_affine_map (m₁ m₂ : ℝ) (s t : ℝ≥0) (hs : s ≠ 0) :
    (gaussianReal m₁ (s ^ 2)).map (affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁)) =
      gaussianReal m₂ (t ^ 2) := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have hf : affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) =
      (fun x : ℝ ↦ x + (m₂ - (t : ℝ) / s * m₁)) ∘ (fun x : ℝ ↦ (t : ℝ) / s * x) := rfl
  rw [hf, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]
  congr 1
  · ring
  · apply NNReal.coe_injective
    simp only [NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_mk]
    field_simp

/-- Nonzero original source standard deviation derives native absolute continuity with
respect to Lebesgue measure. -/
@[folklore]
theorem gaussian_source_ac (m : ℝ) (s : ℝ≥0) (hs : s ≠ 0) :
    gaussianReal m (s ^ 2) ≪ volume := gaussianReal_absolutelyContinuous m (pow_ne_zero 2 hs)

/-- The actual native affine graph law couples the two originally given Gaussian
probabilities. No transport plan is supplied. -/
@[folklore]
theorem gaussian_graph_coupling (m₁ m₂ : ℝ) (s t : ℝ≥0) (hs : s ≠ 0) :
    IsCoupling ((gaussianReal m₁ (s ^ 2)).map
      (fun x ↦ (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x)))
      (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) := by
  have h := isCoupling_map_prodMk (gaussianReal m₁ (s ^ 2))
    (T := affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁))
    (by
      change AEMeasurable (fun x : ℝ ↦ (t : ℝ) / s * x + (m₂ - (t : ℝ) / s * m₁))
        (gaussianReal m₁ (s ^ 2))
      fun_prop)
  rw [gaussian_affine_map m₁ m₂ s t hs] at h
  exact h

/-- The original left quadratic Kantorovich potential for an affine graph. -/
def leftPotential (r b x : ℝ) : ℝ := (1 - r) * x ^ 2 - 2 * b * x
/-- The original right quadratic Kantorovich potential for a positive affine slope. -/
def rightPotential (r b y : ℝ) : ℝ := (1 - 1 / r) * y ^ 2 + 2 * b / r * y - b ^ 2 / r

/-- The original squared transport displacement is the signed dual-potential sum plus the
exact squared affine-graph defect. -/
@[folklore]
theorem pointwise_gap {r : ℝ} (hr : r ≠ 0) (b x y : ℝ) :
    (x - y) ^ 2 = leftPotential r b x + rightPotential r b y +
      (1 / r) * (y - affine r b x) ^ 2 := by
  unfold leftPotential rightPotential affine
  field_simp
  ring

/-- Positive affine slope makes the original dual potentials pointwise feasible for the
original quadratic transport cost. -/
@[folklore]
theorem pointwise_dual_bound {r : ℝ} (hr : 0 < r) (b x y : ℝ) :
    leftPotential r b x + rightPotential r b y ≤ (x - y) ^ 2 := by
  rw [pointwise_gap hr.ne' b x y]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _))

/-- The actual quadratic potential whose native gradient is the affine transport. -/
def convexPotential (r b x : ℝ) : ℝ := r / 2 * x ^ 2 + b * x

/-- The actual quadratic potential has the original affine function as its native scalar
derivative. -/
@[folklore]
theorem hasDerivAt_potential (r b x : ℝ) :
    HasDerivAt (convexPotential r b) (affine r b x) x := by
  convert (((hasDerivAt_id x).pow 2).const_mul (r / 2)).add
    ((hasDerivAt_id x).const_mul b) using 1
  · funext y
    change r / 2 * y ^ 2 + b * y = _
    dsimp
  · dsimp [affine]
    ring

/-- The actual quadratic potential has the original affine transport as its native real
Hilbert gradient. -/
@[folklore]
theorem hasGradientAt_potential (r b x : ℝ) :
    HasGradientAt (convexPotential r b) (affine r b x) x := by
  simpa using (hasDerivAt_potential r b x).hasGradientAt

/-- Nonnegative original affine slope makes the actual quadratic potential convex on the
entire real line. -/
@[folklore]
theorem convex_potential {r : ℝ} (hr : 0 ≤ r) (b : ℝ) :
    ConvexOn ℝ univ (convexPotential r b) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a c ha hc hac
  simp only [convexPotential, smul_eq_mul]
  have h := mul_nonneg (mul_nonneg (mul_nonneg hr ha) hc) (sq_nonneg (x - y))
  have hcEq : c = 1 - a := by linarith
  rw [hcEq] at h ⊢
  nlinarith only [h]

/-- The actual native Gaussian second moment is derived from its original mean and standard
deviation. -/
@[folklore]
theorem gaussian_integral_sq (m : ℝ) (s : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal m (s ^ 2)) = m ^ 2 + (s : ℝ) ^ 2 := by
  have h := variance_eq_sub (X := id) (memLp_id_gaussianReal' (μ := m) (v := s ^ 2)
    2 (by norm_num))
  simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply,
    id_eq, NNReal.coe_pow] at h
  linarith

variable {m₁ m₂ : ℝ} {s t : ℝ≥0} {π : Measure (ℝ × ℝ)}

/-- Every original native coupling of the given Gaussian laws has square-integrable original
coordinates. All moment hypotheses are derived. -/
@[folklore]
theorem memLp_coordinates (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) :
    MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 π ∧ MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 π := by
  constructor
  · exact (memLp_id_gaussianReal' (μ := m₁) (v := s ^ 2) 2 (by norm_num)).comp_measurePreserving
      ⟨measurable_fst, hπ.map_fst⟩
  · exact (memLp_id_gaussianReal' (μ := m₂) (v := t ^ 2) 2 (by norm_num)).comp_measurePreserving
      ⟨measurable_snd, hπ.map_snd⟩

/-- Actual integration of an original first-coordinate observable agrees with integration
against the given native source marginal. -/
@[folklore]
theorem integral_fst (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ p, f p.1 ∂π) = ∫ x, f x ∂gaussianReal m₁ (s ^ 2) := by
  rw [← hπ.map_fst, integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]

/-- Actual integration of an original second-coordinate observable agrees with integration
against the given native target marginal. -/
@[folklore]
theorem integral_snd (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (f : ℝ → ℝ) (hf : Measurable f) :
    (∫ p, f p.2 ∂π) = ∫ y, f y ∂gaussianReal m₂ (t ^ 2) := by
  rw [← hπ.map_snd, integral_map measurable_snd.aemeasurable hf.aestronglyMeasurable]

/-- Every original native coupling of the given Gaussian endpoints has an integrable actual
quadratic displacement cost. -/
@[folklore]
theorem integrable_cost (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) : Integrable (fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2) π :=
  ((memLp_coordinates hπ).1.sub (memLp_coordinates hπ).2).integrable_sq

/-- Every original native Gaussian coupling has an integrable squared affine-graph defect,
derived from its original coordinate moments. -/
@[folklore]
theorem integrable_defect (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (r b : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ (p.2 - affine r b p.1) ^ 2) π := by
  let := hπ.isProbabilityMeasure
  exact ((memLp_coordinates hπ).2.sub
    (((memLp_coordinates hπ).1.const_mul r).add (memLp_const b))).integrable_sq

/-- Original native source moments compute the actual left dual-potential integral for every
original coupling. -/
@[folklore]
theorem integral_leftPotential (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (r b : ℝ) :
    (∫ p, leftPotential r b p.1 ∂π) =
      (1 - r) * (m₁ ^ 2 + (s : ℝ) ^ 2) - 2 * b * m₁ := by
  let := hπ.isProbabilityMeasure
  have hx := (memLp_coordinates hπ).1
  unfold leftPotential
  rw [integral_sub (hx.integrable_sq.const_mul _) ((hx.integrable (by norm_num)).const_mul _),
    integral_const_mul, integral_const_mul, integral_fst hπ (fun x : ℝ ↦ x ^ 2) (by fun_prop),
    integral_fst hπ (fun x : ℝ ↦ x) measurable_id, gaussian_integral_sq, integral_id_gaussianReal]

/-- Original native target moments compute the actual right dual-potential integral for
every original coupling. -/
@[folklore]
theorem integral_rightPotential (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (r b : ℝ) :
    (∫ p, rightPotential r b p.2 ∂π) =
      (1 - 1 / r) * (m₂ ^ 2 + (t : ℝ) ^ 2) + 2 * b / r * m₂ - b ^ 2 / r := by
  let := hπ.isProbabilityMeasure
  have hy := (memLp_coordinates hπ).2
  unfold rightPotential
  rw [integral_sub (f := fun p : ℝ × ℝ ↦
      (1 - 1 / r) * p.2 ^ 2 + 2 * b / r * p.2)
      ((hy.integrable_sq.const_mul _).add
      ((hy.integrable (by norm_num)).const_mul _)) (integrable_const _),
    integral_add (hy.integrable_sq.const_mul _) ((hy.integrable (by norm_num)).const_mul _),
    integral_const_mul, integral_const_mul, integral_snd hπ (fun y : ℝ ↦ y ^ 2) (by fun_prop),
    integral_snd hπ (fun y : ℝ ↦ y) measurable_id, gaussian_integral_sq, integral_id_gaussianReal]
  simp

/-- Every original native coupling of nondegenerate given Gaussians satisfies the exact
actual quadratic-cost gap identity. The defect is integrated against that same original
coupling; no optimality or gap certificate is supplied. -/
@[folklore, main_result]
theorem integral_gap (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (hs : s ≠ 0) (ht : t ≠ 0) :
    (∫ p, (p.1 - p.2) ^ 2 ∂π) =
      (m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2 + (s : ℝ) / t *
        ∫ p, (p.2 - affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) p.1) ^ 2 ∂π := by
  let := hπ.isProbabilityMeasure
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  have htR : (t : ℝ) ≠ 0 := by exact_mod_cast ht
  let r : ℝ := (t : ℝ) / s
  let b : ℝ := m₂ - r * m₁
  have hr : r ≠ 0 := div_ne_zero htR hsR
  have hx := (memLp_coordinates hπ).1
  have hy := (memLp_coordinates hπ).2
  have hL : Integrable (fun p : ℝ × ℝ ↦ leftPotential r b p.1) π :=
    (hx.integrable_sq.const_mul _).sub ((hx.integrable (by norm_num)).const_mul _)
  have hR : Integrable (fun p : ℝ × ℝ ↦ rightPotential r b p.2) π :=
    ((hy.integrable_sq.const_mul _).add ((hy.integrable (by norm_num)).const_mul _)).sub
      (integrable_const _)
  have he := integral_congr_ae (μ := π) (Filter.Eventually.of_forall fun p : ℝ × ℝ ↦
    pointwise_gap hr b p.1 p.2)
  rw [integral_add (f := fun p : ℝ × ℝ ↦ leftPotential r b p.1 + rightPotential r b p.2)
      (hL.add hR) ((integrable_defect hπ r b).const_mul _),
    integral_add hL hR, integral_const_mul, integral_leftPotential hπ r b,
    integral_rightPotential hπ r b] at he
  rw [he]
  dsimp [r, b]
  field_simp
  ring

/-- The actual second moment of every native real Gaussian follows from its native mean and
variance, including zero variance. -/
@[folklore]
theorem gaussian_secondMoment (m : ℝ) (v : ℝ≥0) :
    (∫ x, x ^ 2 ∂gaussianReal m v) = m ^ 2 + v := by
  have h := variance_eq_sub (X := id) (memLp_id_gaussianReal' (μ := m) (v := v)
    2 (by norm_num))
  simp only [variance_id_gaussianReal, integral_id_gaussianReal, Pi.pow_apply, id_eq] at h
  linarith

/-- The original affine transport function is measurable. -/
@[folklore]
theorem measurable_affine (r b : ℝ) : Measurable (affine r b) := by
  change Measurable (fun x : ℝ ↦ r * x + b)
  fun_prop

/-- Native Gaussian affine mapping is derived for arbitrary original real slope and
intercept, including negative and zero slopes. -/
@[folklore]
theorem map_affine (m : ℝ) (v : ℝ≥0) (r b : ℝ) :
    (gaussianReal m v).map (affine r b) =
      gaussianReal (r * m + b) (NNReal.mk (r ^ 2) (sq_nonneg r) * v) := by
  have he : affine r b = (fun x : ℝ ↦ x + b) ∘ (fun x : ℝ ↦ r * x) := rfl
  rw [he, ← Measure.map_map (by fun_prop) (by fun_prop), gaussianReal_map_const_mul,
    gaussianReal_map_add_const]

/-- The actual squared affine observable integral is computed from the original native
Gaussian parameters, allowing either sign of the slope. -/
@[folklore]
theorem integral_affine_sq (m : ℝ) (s : ℝ≥0) (r b : ℝ) :
    (∫ x, (r * x + b) ^ 2 ∂gaussianReal m (s ^ 2)) =
      (r * m + b) ^ 2 + r ^ 2 * (s : ℝ) ^ 2 := by
  calc
    _ = ∫ y, y ^ 2 ∂(gaussianReal m (s ^ 2)).map (affine r b) :=
      (integral_map (measurable_affine r b).aemeasurable (by fun_prop)).symm
    _ = _ := by rw [map_affine, gaussian_secondMoment]; rfl

/-- The actual original native affine graph law attains the classical Gaussian
quadratic-cost value, including a zero-variance target. -/
@[folklore]
theorem graph_cost (hs : s ≠ 0) :
    (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂(gaussianReal m₁ (s ^ 2)).map
      (fun x ↦ (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x))) =
      (m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2 := by
  have hsR : (s : ℝ) ≠ 0 := by exact_mod_cast hs
  rw [integral_map (φ := fun x : ℝ ↦
      (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x))
    (f := fun p : ℝ × ℝ ↦ (p.1 - p.2) ^ 2)
    (measurable_id.prodMk (measurable_affine _ _)).aemeasurable (by fun_prop)]
  have he : (fun x : ℝ ↦ (x - affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x) ^ 2) =
      (fun x : ℝ ↦ ((1 - (t : ℝ) / s) * x + (-(m₂ - (t : ℝ) / s * m₁))) ^ 2) := by
    funext x
    unfold affine
    ring
  change (∫ x, (x - affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x) ^ 2
    ∂gaussianReal m₁ (s ^ 2)) = _
  rw [he, integral_affine_sq]
  field_simp
  ring

/-- An original coupling supported almost everywhere on the actual affine graph equals the
original native source push-forward graph law. -/
@[folklore]
theorem eq_graph_of_ae (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (r b : ℝ)
    (ha : ∀ᵐ p ∂π, p.2 = affine r b p.1) :
    π = (gaussianReal m₁ (s ^ 2)).map (fun x ↦ (x, affine r b x)) := by
  calc
    π = π.map id := Measure.map_id.symm
    _ = π.map (fun p : ℝ × ℝ ↦ (p.1, affine r b p.1)) := by
      apply Measure.map_congr
      filter_upwards [ha] with p hp
      exact Prod.ext rfl hp
    _ = (π.map Prod.fst).map (fun x ↦ (x, affine r b x)) :=
      (Measure.map_map (measurable_id.prodMk (measurable_affine r b)) measurable_fst).symm
    _ = _ := by rw [hπ.map_fst]

/-- Every original native coupling to a zero-variance Gaussian is concentrated at the actual
target value in its second coordinate. -/
@[folklore]
theorem zero_target_ae (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ ((0 : ℝ≥0) ^ 2))) : ∀ᵐ p ∂π, p.2 = m₂ := by
  let := hπ.isProbabilityMeasure
  have hi := ((memLp_coordinates hπ).2.sub (memLp_const m₂)).integrable_sq
  have hz : (∫ p : ℝ × ℝ, (p.2 - m₂) ^ 2 ∂π) = 0 := by
    rw [integral_snd hπ (fun y : ℝ ↦ (y - m₂) ^ 2) (by fun_prop)]
    simp
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hi).mp hz
  filter_upwards [ha] with p hp
  simpa only [Pi.zero_apply, sq_eq_zero_iff, Pi.sub_apply, sub_eq_zero] using hp

/-- The original Gaussian quadratic-cost value bounds every original native competing
coupling, with no finite-cost assumption supplied. -/
@[folklore]
theorem cost_lower_bound (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (hs : s ≠ 0) :
    (m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2 ≤ ∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π := by
  by_cases ht : t = 0
  · subst t
    have ha : ∀ᵐ p ∂π, p.2 = affine ((0 : ℝ≥0) / s) (m₂ - (0 : ℝ≥0) / s * m₁) p.1 := by
      simpa [affine] using zero_target_ae hπ
    rw [eq_graph_of_ae hπ _ _ ha, graph_cost hs]
  rw [integral_gap hπ hs ht]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _))

/-- Equality in the original Gaussian transport bound forces the same original coupling onto
the actual affine graph almost everywhere. -/
@[folklore]
theorem optimal_ae_graph (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (hs : s ≠ 0)
    (heq : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π) =
      (m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2) :
    ∀ᵐ p ∂π, p.2 = affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) p.1 := by
  by_cases ht : t = 0
  · subst t
    simpa [affine] using zero_target_ae hπ
  have hg := integral_gap hπ hs ht
  rw [heq] at hg
  have hst : (s : ℝ) / t ≠ 0 := div_ne_zero (by exact_mod_cast hs) (by exact_mod_cast ht)
  have hz : (∫ p : ℝ × ℝ,
      (p.2 - affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) p.1) ^ 2 ∂π) = 0 :=
    (mul_eq_zero.mp (by linarith : (s : ℝ) / t * (∫ p : ℝ × ℝ,
      (p.2 - affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) p.1) ^ 2 ∂π) = 0)).resolve_left hst
  have ha := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
    (integrable_defect hπ ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁))).mp hz
  filter_upwards [ha] with p hp
  simpa only [Pi.zero_apply, sq_eq_zero_iff, sub_eq_zero] using hp

/-- Every original native coupling attaining the Gaussian quadratic-cost value equals the
constructed full native graph law. -/
@[folklore]
theorem optimal_plan_unique (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (hs : s ≠ 0)
    (heq : (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π) =
      (m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2) :
    π = (gaussianReal m₁ (s ^ 2)).map
      (fun x ↦ (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x)) :=
  eq_graph_of_ae hπ _ _ (optimal_ae_graph hπ hs heq)

/-- For every original Gaussian coupling, the original extended quadratic cost equals the
finite actual nonnegative real integral. Integrability is derived. -/
@[folklore]
theorem lintegral_cost (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) :
    (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂π) =
      ENNReal.ofReal (∫ p : ℝ × ℝ, (p.1 - p.2) ^ 2 ∂π) := by
  have he (p : ℝ × ℝ) : edist p.1 p.2 ^ 2 = ENNReal.ofReal ((p.1 - p.2) ^ 2) := by
    rw [edist_dist, ← ENNReal.ofReal_pow dist_nonneg, Real.dist_eq, sq_abs]
  simp_rw [he]
  exact (ofReal_integral_eq_lintegral_ofReal (integrable_cost hπ)
    (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)).symm

/-- The original native quadratic Wasserstein infimum over every original coupling is
exactly the classical value computed from the given Gaussian parameters. -/
@[folklore, main_result]
theorem wassersteinTwoCost_gaussian (hs : s ≠ 0) :
    wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) =
      ENNReal.ofReal ((m₁ - m₂) ^ 2 + ((s : ℝ) - t) ^ 2) := by
  apply le_antisymm
  · have hc := gaussian_graph_coupling m₁ m₂ s t hs
    exact (wassersteinTwoCost_le_lintegral hc).trans_eq (by
      rw [lintegral_cost hc, graph_cost hs])
  · apply le_iInf₂
    intro ρ hρ
    rw [lintegral_cost hρ]
    exact ENNReal.ofReal_le_ofReal (cost_lower_bound hρ hs)

/-- A given original native Gaussian coupling attains the original quadratic transport
infimum exactly when it is the constructed affine graph law. -/
@[folklore]
theorem optimal_plan_iff (hπ : IsCoupling π (gaussianReal m₁ (s ^ 2))
    (gaussianReal m₂ (t ^ 2))) (hs : s ≠ 0) :
    (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂π) =
      wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) ↔
    π = (gaussianReal m₁ (s ^ 2)).map
      (fun x ↦ (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x)) := by
  constructor
  · intro he
    rw [lintegral_cost hπ, wassersteinTwoCost_gaussian hs] at he
    have hv := congrArg ENNReal.toReal he
    rw [ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (add_nonneg (sq_nonneg _) (sq_nonneg _))] at hv
    exact optimal_plan_unique hπ hs hv
  · intro he
    rw [lintegral_cost hπ, wassersteinTwoCost_gaussian hs, he, graph_cost hs]

/-- The given native Gaussian endpoints construct a unique original native quadratic-optimal
coupling. The target may have zero variance. -/
@[folklore, main_result]
theorem existsUnique_optimal_plan (m₁ m₂ : ℝ) (s t : ℝ≥0) (hs : s ≠ 0) :
    ∃! π : Measure (ℝ × ℝ), IsCoupling π (gaussianReal m₁ (s ^ 2))
      (gaussianReal m₂ (t ^ 2)) ∧ (∫⁻ p, edist p.1 p.2 ^ 2 ∂π) =
        wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) := by
  let π : Measure (ℝ × ℝ) := (gaussianReal m₁ (s ^ 2)).map
    (fun x ↦ (x, affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) x))
  have hc : IsCoupling π (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) :=
    gaussian_graph_coupling m₁ m₂ s t hs
  refine ⟨π, ⟨hc, (optimal_plan_iff hc hs).mpr rfl⟩, ?_⟩
  intro ρ hρ
  exact (optimal_plan_iff hρ.1 hs).mp hρ.2

/-- Original given real Gaussian endpoints construct a native absolutely continuous source,
continuous convex-gradient transport, actual target push-forward, original Monge and
Kantorovich attainment, and full optimal-coupling uniqueness. No map, potential,
target-map identity or optimizer is supplied. -/
@[folklore, main_result]
theorem exists_brenier (m₁ m₂ : ℝ) (s t : ℝ≥0) (hs : s ≠ 0) :
    ∃ (T Φ : ℝ → ℝ),
      gaussianReal m₁ (s ^ 2) ≪ volume ∧ Continuous T ∧ ConvexOn ℝ univ Φ ∧
      (∀ x, HasGradientAt Φ (T x) x) ∧
      (gaussianReal m₁ (s ^ 2)).map T = gaussianReal m₂ (t ^ 2) ∧
      (∫⁻ x, edist x (T x) ^ 2 ∂gaussianReal m₁ (s ^ 2)) =
        wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) ∧
      (∀ π : Measure (ℝ × ℝ), IsCoupling π (gaussianReal m₁ (s ^ 2))
        (gaussianReal m₂ (t ^ 2)) →
        ((∫⁻ p, edist p.1 p.2 ^ 2 ∂π) =
          wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2)) ↔
          π = (gaussianReal m₁ (s ^ 2)).map (fun x ↦ (x, T x)))) := by
  let r : ℝ := (t : ℝ) / s
  let b : ℝ := m₂ - r * m₁
  have hc := gaussian_graph_coupling m₁ m₂ s t hs
  refine ⟨affine r b, convexPotential r b, gaussian_source_ac m₁ s hs, ?_,
    convex_potential (by positivity) b, hasGradientAt_potential r b,
    gaussian_affine_map m₁ m₂ s t hs,
    ?_, fun π hπ ↦ optimal_plan_iff hπ hs⟩
  · change Continuous (fun x : ℝ ↦ r * x + b)
    fun_prop
  · have he := (optimal_plan_iff hc hs).mpr rfl
    change (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2
      ∂(gaussianReal m₁ (s ^ 2)).map (fun x ↦ (x, affine r b x))) = _ at he
    rw [lintegral_map (f := fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ 2)
      (g := fun x : ℝ ↦ (x, affine r b x)) (by fun_prop)
      (measurable_id.prodMk (measurable_affine r b))] at he
    exact he

/-- Every original measurable map with the given Gaussian target and original optimal
quadratic cost agrees almost everywhere with the constructed convex gradient. -/
@[folklore]
theorem optimal_map_unique_ae (S : ℝ → ℝ) (hS : Measurable S)
    (hs : s ≠ 0) (hmap : (gaussianReal m₁ (s ^ 2)).map S = gaussianReal m₂ (t ^ 2))
    (hcost : (∫⁻ x, edist x (S x) ^ 2 ∂gaussianReal m₁ (s ^ 2)) =
      wassersteinTwoCost (gaussianReal m₁ (s ^ 2)) (gaussianReal m₂ (t ^ 2))) :
    S =ᵐ[gaussianReal m₁ (s ^ 2)] affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁) := by
  let T := affine ((t : ℝ) / s) (m₂ - (t : ℝ) / s * m₁)
  have hc := isCoupling_map_prodMk (gaussianReal m₁ (s ^ 2)) hS.aemeasurable
  rw [hmap] at hc
  have he : (∫⁻ p : ℝ × ℝ, edist p.1 p.2 ^ 2 ∂(gaussianReal m₁ (s ^ 2)).map
      (fun x ↦ (x, S x))) = wassersteinTwoCost (gaussianReal m₁ (s ^ 2))
        (gaussianReal m₂ (t ^ 2)) := by
    rw [lintegral_map (f := fun p : ℝ × ℝ ↦ edist p.1 p.2 ^ 2)
      (g := fun x : ℝ ↦ (x, S x)) (by fun_prop) (measurable_id.prodMk hS)]
    exact hcost
  have hplan := (optimal_plan_iff hc hs).mp he
  have ha : ∀ᵐ p ∂(gaussianReal m₁ (s ^ 2)).map (fun x ↦ (x, T x)), p.2 = T p.1 := by
    apply (ae_map_iff
      (measurable_id.prodMk (measurable_affine _ _)).aemeasurable ?_).mpr
    · exact Filter.Eventually.of_forall (fun _ ↦ rfl)
    · exact measurableSet_eq_fun measurable_snd
        ((measurable_affine _ _).comp measurable_fst)
  have haS : ∀ᵐ p ∂(gaussianReal m₁ (s ^ 2)).map (fun x ↦ (x, S x)), p.2 = T p.1 := by
    rw [hplan]
    exact ha
  exact ae_of_ae_map (measurable_id.prodMk hS).aemeasurable haS

end OptimizationDynamics.Transport.Gaussian
