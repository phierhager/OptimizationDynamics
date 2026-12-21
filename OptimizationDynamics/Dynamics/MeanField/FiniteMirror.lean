/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.FiniteExistence
public import OptimizationDynamics.Prox.WellPosed
public import OptimizationDynamics.Dynamics.MirrorDescent.On
public import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
import OptimizationDynamics.DecisionProcess.Finite.OccupancyGeometry
import Mathlib.Analysis.Calculus.FDeriv.Pow
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed quartic mirror descent for original discounted mean-field games

A genuine scalar quartic potential defines a non-Euclidean Bregman geometry on the
existing maximum-norm occupancy space. Its native derivative, exact nonnegative
remainder and quadratic coercivity are proved. The existing compact prox engine
constructs the actual constrained updates on the original discounted flow polytope;
the existing mirror dynamics construct every iterate. Original frozen population
costs drive these updates, and the original occupancy reconstruction supplies
actual policies with exactly those discounted populations and preserved mass.

No prox, optimizer, trajectory or convergence certificate is supplied. These are
finite discounted models with population-independent transitions and the original
unnormalized discounted population convention. Solver indices are not physical
population time. Quantitative learning results are in the convergence module.
-/

@[expose] public section

noncomputable section

open Set Filter Topology
open scoped BigOperators NNReal

namespace OptimizationDynamics.FiniteMeanFieldGame

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]

/-- The original separable quartic occupancy potential `Σ(x²/2+x⁴/4)` on the
existing finite dependent-function state-action space with its native maximum norm. -/
def occupancyMirrorPotential (x : (s : S) → A s → ℝ) : ℝ :=
  ∑ s, ∑ a, (x s a ^ 2 / 2 + x s a ^ 4 / 4)

/-- The continuous-dual gradient of the original quartic occupancy potential.
No Hilbert-space instance is imposed on the native maximum-norm occupancy space. -/
def occupancyMirrorGradient (x : (s : S) → A s → ℝ) : StrongDual ℝ ((s : S) → A s → ℝ) :=
  ∑ s, ∑ a, (x s a + x s a ^ 3) •
    ((ContinuousLinearMap.proj a : (A s → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj s : ((s : S) → A s → ℝ) →L[ℝ] (A s → ℝ)))

/-- Applying the original quartic gradient gives the finite coordinate pairing. -/
@[folklore]
theorem occupancyMirrorGradient_apply (x h : (s : S) → A s → ℝ) :
    occupancyMirrorGradient x h = ∑ s, ∑ a, (x s a + x s a ^ 3) * h s a := by
  simp [occupancyMirrorGradient]

/-- The original quartic Bregman remainder has this exact nonnegative
coordinate factorization, including zero occupancy coordinates. -/
@[folklore]
theorem occupancyMirror_divergence_eq (x y : (s : S) → A s → ℝ) :
    occupancyMirrorPotential x - occupancyMirrorPotential y - occupancyMirrorGradient y (x - y) =
      ∑ s, ∑ a, ((x s a - y s a) ^ 2 / 2 +
        (x s a - y s a) ^ 2 * ((x s a + y s a) ^ 2 + 2 * y s a ^ 2) / 4) := by
  rw [occupancyMirrorGradient_apply]
  unfold occupancyMirrorPotential
  simp only [Pi.sub_apply, ← Finset.sum_sub_distrib]
  congr 1
  funext s
  congr 1
  funext a
  ring

/-- The computed quartic remainder is nonnegative on the original full occupancy space. -/
@[folklore]
theorem occupancyMirror_divergence_nonneg (x y : (s : S) → A s → ℝ) :
    0 ≤ occupancyMirrorPotential x - occupancyMirrorPotential y -
      occupancyMirrorGradient y (x - y) := by
  rw [occupancyMirror_divergence_eq]
  exact Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ by positivity

/-- The actual quartic Bregman regularizer, with its gradient inequality
derived from the original scalar coordinate potential. -/
def occupancyMirrorRegularizer : BregmanRegularizer ((s : S) → A s → ℝ) where
  potential := occupancyMirrorPotential
  gradient := occupancyMirrorGradient
  divergence_nonneg' := occupancyMirror_divergence_nonneg

/-- The designated original quartic gradient is the actual native Fréchet derivative. -/
@[folklore]
theorem hasFDerivAt_occupancyMirrorPotential (x : (s : S) → A s → ℝ) :
    HasFDerivAt occupancyMirrorPotential (occupancyMirrorGradient x) x := by
  unfold occupancyMirrorPotential occupancyMirrorGradient
  refine HasFDerivAt.fun_sum fun s _ ↦ HasFDerivAt.fun_sum fun a _ ↦ ?_
  let e : ((s : S) → A s → ℝ) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj a : (A s → ℝ) →L[ℝ] ℝ).comp
      (ContinuousLinearMap.proj s : ((s : S) → A s → ℝ) →L[ℝ] (A s → ℝ))
  have he := e.hasFDerivAt (x := x)
  convert! ((he.pow 2).mul_const (2 : ℝ)⁻¹).add ((he.pow 4).mul_const (4 : ℝ)⁻¹) using 1
  ext h
  simp [e]
  ring

/-- The original quartic occupancy potential is continuous, including the boundary. -/
@[folklore]
theorem continuous_occupancyMirrorPotential :
    Continuous (occupancyMirrorPotential : ((s : S) → A s → ℝ) → ℝ) := by
  unfold occupancyMirrorPotential
  fun_prop

/-- The native dependent-function maximum norm is bounded by the coordinate
quadratic sum. This includes empty finite index sets and needs no inner product. -/
@[folklore]
theorem occupancy_norm_sq_le_sum (x : (s : S) → A s → ℝ) : ‖x‖ ^ 2 ≤ ∑ s, ∑ a, x s a ^ 2 := by
  have hn : 0 ≤ ∑ s, ∑ a, x s a ^ 2 :=
    Finset.sum_nonneg fun s _ ↦ Finset.sum_nonneg fun a _ ↦ sq_nonneg _
  have hnorm : ‖x‖ ≤ Real.sqrt (∑ s, ∑ a, x s a ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun s ↦ ?_
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun a ↦ ?_
    have hsa : x s a ^ 2 ≤ ∑ s, ∑ a, x s a ^ 2 := by
      exact (Finset.single_le_sum (fun a _ ↦ sq_nonneg (x s a)) (Finset.mem_univ a)).trans
        (Finset.single_le_sum (f := fun s ↦ ∑ a, x s a ^ 2)
          (fun s _ ↦ Finset.sum_nonneg (fun a _ ↦ sq_nonneg (x s a)))
          (Finset.mem_univ s))
    rw [Real.norm_eq_abs]
    exact Real.abs_le_sqrt hsa
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (Real.sq_sqrt hn)

/-- The original quartic Bregman remainder controls half the squared native
maximum-norm distance on occupancy vectors. -/
@[folklore]
theorem occupancyMirror_divergence_ge (x y : (s : S) → A s → ℝ) :
    ‖x - y‖ ^ 2 / 2 ≤ occupancyMirrorRegularizer.divergence x y := by
  have hh := occupancy_norm_sq_le_sum (x - y)
  change _ ≤ occupancyMirrorPotential x - occupancyMirrorPotential y -
    occupancyMirrorGradient y (x - y)
  rw [occupancyMirror_divergence_eq]
  have hsum : (∑ s, ∑ a, (x s a - y s a) ^ 2) / 2 ≤
      ∑ s, ∑ a, ((x s a - y s a) ^ 2 / 2 +
        (x s a - y s a) ^ 2 * ((x s a + y s a) ^ 2 + 2 * y s a ^ 2) / 4) := by
    simp only [Finset.sum_div]
    exact Finset.sum_le_sum fun s _ ↦ Finset.sum_le_sum fun a _ ↦
      le_add_of_nonneg_right (by positivity)
  simp only [Pi.sub_apply] at hh
  exact (div_le_div_of_nonneg_right hh (by norm_num)).trans hsum

variable [∀ s, Nonempty (A s)]

/-- The actual quartic prox on the original discounted occupancy polytope.
Native compact attainment constructs its minimizers from the original MDP data;
neither a prox map nor an optimizer certificate is an input. -/
def mirrorDescentOracle (G : FiniteMeanFieldGame S A) (μ : S → ℝ) :
    ProxOracle ((s : S) → A s → ℝ) :=
  ProxOracle.ofMinimizers {x | G.base.IsOccupancy μ x} occupancyMirrorRegularizer
    (BregmanRegularizer.hasProxMinimizersOn_of_isCompact
      (by exact G.base.isCompact_setOf_isOccupancy μ)
      continuous_occupancyMirrorPotential.continuousOn)

omit [∀ s, Nonempty (A s)] in
/-- The constructed original occupancy prox satisfies first-order optimality,
by the computed native derivative and convex discounted flow constraints. -/
@[folklore]
theorem mirrorDescentOracle_firstOrderOptimal (G : FiniteMeanFieldGame S A) (μ : S → ℝ) :
    (mirrorDescentOracle G μ).FirstOrderOptimal :=
  ProxOracle.firstOrderOptimal_ofMinimizers_of_hasFDerivWithinAt _
    (G.base.convex_setOf_isOccupancy μ)
    (fun x _ ↦ (hasFDerivAt_occupancyMirrorPotential x).hasFDerivWithinAt)

omit [∀ s, Nonempty (A s)] in
/-- A feasible candidate satisfying the original quartic first-order condition
is exactly the constructed prox. The proved quadratic remainder rules out a
distinct minimizer; the main construction does not assume this candidate condition. -/
@[folklore]
theorem mirrorDescentOracle_prox_eq_of_condition (G : FiniteMeanFieldGame S A) (μ : S → ℝ)
    {x y : (s : S) → A s → ℝ} (hx : G.base.IsOccupancy μ x)
    (hy : G.base.IsOccupancy μ y) (g : StrongDual ℝ ((s : S) → A s → ℝ))
    (hfo : ∀ u, G.base.IsOccupancy μ u →
      0 ≤ (g + occupancyMirrorGradient y - occupancyMirrorGradient x) (u - y)) :
    (mirrorDescentOracle G μ).prox x g = y := by
  let z := (mirrorDescentOracle G μ).prox x g
  have hz : G.base.IsOccupancy μ z := (mirrorDescentOracle G μ).prox_mem hx g
  have hzfo := (mirrorDescentOracle_firstOrderOptimal G μ) hx g hy
  change 0 ≤ (g + occupancyMirrorGradient z - occupancyMirrorGradient x) (y - z) at hzfo
  have hyfo := hfo z hz
  have hsym := occupancyMirrorRegularizer.divergence_add_divergence_swap z y
  change occupancyMirrorRegularizer.divergence z y + occupancyMirrorRegularizer.divergence y z =
    (occupancyMirrorGradient z - occupancyMirrorGradient y) (z - y) at hsym
  simp only [add_apply, sub_apply, map_sub] at hzfo hyfo hsym
  have hb := occupancyMirror_divergence_ge z y
  have hnn := occupancyMirrorRegularizer.divergence_nonneg y z
  have hnorm : ‖z - y‖ = 0 := by nlinarith only [hzfo, hyfo, hsym, hb, hnn, sq_nonneg ‖z - y‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm)

/-- The actual quartic mirror trajectory on original discounted occupancies.
Each dual input is the original representative-agent cost frozen at the current
discounted population; each prox is constructed by native compact minimization. -/
def mirrorDescent (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    (x₀ : (s : S) → A s → ℝ) : ℕ → (s : S) → A s → ℝ :=
  mirrorDescentOn (mirrorDescentOracle G μ).toOn (fun _ x ↦ G.objectiveFunctional (population x))
    (fun _ ↦ η) x₀

omit [∀ s, Nonempty (A s)] in
/-- Every actual mirror iterate satisfies the original nonnegative discounted
flow constraints when its prescribed initial occupancy does. -/
@[folklore]
theorem mirrorDescent_feasible (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) :
    G.base.IsOccupancy μ (mirrorDescent G μ η x₀ n) := by
  change mirrorDescentOn (mirrorDescentOracle G μ).toOn
    (fun _ x ↦ G.objectiveFunctional (population x)) (fun _ ↦ η) x₀ n ∈
      (mirrorDescentOracle G μ).toOn.domain
  exact mirrorDescentOn_mem (P := (mirrorDescentOracle G μ).toOn) hx₀ n

omit [∀ s, Nonempty (A s)] in
/-- Every actual mirror update minimizes the original frozen representative-agent
occupancy cost times the step size plus the original quartic Bregman distance,
over every original feasible discounted occupancy. -/
@[folklore, main_result]
theorem mirrorDescent_step_minimizes (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ)
    {y : (s : S) → A s → ℝ} (hy : G.base.IsOccupancy μ y) :
    η * G.objective (population (mirrorDescent G μ η x₀ n)) (mirrorDescent G μ η x₀ (n + 1)) +
        occupancyMirrorRegularizer.divergence
          (mirrorDescent G μ η x₀ (n + 1)) (mirrorDescent G μ η x₀ n) ≤
      η * G.objective (population (mirrorDescent G μ η x₀ n)) y +
        occupancyMirrorRegularizer.divergence y (mirrorDescent G μ η x₀ n) := by
  have h := (mirrorDescentOracle G μ).prox_le (mirrorDescent_feasible G μ η hx₀ n)
    (η • G.objectiveFunctional (population (mirrorDescent G μ η x₀ n))) hy
  simpa only [smul_apply, smul_eq_mul, G.objectiveFunctional_apply, mirrorDescent,
    mirrorDescentOn_succ, ProxOracle.toOn, mirrorDescentOracle,
    ProxOracle.ofMinimizers_regularizer] using h

/-- The actual stationary policy reconstructed from an original feasible mirror
occupancy. Solver iteration is not physical-time population evolution. -/
def mirrorDescentPolicy (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) : StationaryPolicy S A :=
  G.base.policyOfOccupancy (mirrorDescent_feasible G μ η hx₀ n)

/-- The reconstructed actual policy has exactly the original mirror occupancy
for the given initial probability vector. -/
@[folklore, main_result]
theorem mirrorDescentPolicy_occupancy (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    (hμ : μ ∈ simplex S) {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) :
    G.base.occupancy (mirrorDescentPolicy G μ η hx₀ n) μ = mirrorDescent G μ η x₀ n :=
  G.base.occupancy_policyOfOccupancy hμ _

omit [∀ s, Nonempty (A s)] in
/-- Every actual mirror population retains discounted mass `1/(1-discount)`;
these original population vectors are not asserted to have unit mass. -/
@[folklore]
theorem mirrorDescent_population_mass (G : FiniteMeanFieldGame S A) (μ : S → ℝ) (η : ℝ)
    (hμ : μ ∈ simplex S) {x₀ : (s : S) → A s → ℝ} (hx₀ : G.base.IsOccupancy μ x₀) (n : ℕ) :
    (∑ s, population (mirrorDescent G μ η x₀ n) s) = 1 / (1 - G.base.discount) := by
  simpa only [population, hμ.2] using (mirrorDescent_feasible G μ η hx₀ n).total_mass G.base

end OptimizationDynamics.FiniteMeanFieldGame
