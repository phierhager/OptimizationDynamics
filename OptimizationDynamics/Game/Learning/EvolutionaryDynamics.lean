/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.PopulationDynamics
public import Mathlib.Dynamics.Flow
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial
import OptimizationDynamics.Foundations.Topology.FixedPoint.FiniteDimensional

/-!
# General Evolutionary Dynamics, ESS, Replicator–Mutator, Stochastic Replicator, and Harmonic Flows

Definitions and structural properties for Section `11.17`–`11.21`:
* `11.17` Payoff-monotonic (`IsPayoffMonotoneField`) and payoff-positive (`IsPayoffPositiveGrowth`)
  evolutionary dynamics on the simplex (`[hofbauer1998]`).
* `11.18` Evolutionarily stable strategies (`IsESS`) and symmetric Nash reduction (`[maynard1973]`).
* `11.19` Replicator–mutator dynamics (`replicatorMutatorField`), simplex invariance,
  stationary-point existence via Brouwer, and interior positivity (`[hofbauer1998]`,
  `[komarova2004]`).
* `11.20` Log-odds parameterization (`logit`, `sigmoid`), global Lipschitz drift
  (`stochasticReplicatorDrift`), and `C^2` Lyapunov generators for stochastic replicator diffusions
  (`11.20`, `[fudenberg1992]`, `[imhof2005]`).
* `11.21` Skew-symmetric linear harmonic flows (`skewLinearFlow`, orthogonal volume preservation)
  and compact KL sublevels (`harmonicKLSublevel`) for harmonic games (`[legacci2024]`,
  `[mertikopoulos2018]`).
-/

@[expose] public section

open Finset Set Filter MeasureTheory Topology
open scoped NNReal InnerProductSpace

namespace OptimizationDynamics.Game

section PayoffMonotone

variable {ι : Type*} [Fintype ι]

/-- **Payoff-monotonic evolutionary vector field (`11.17`).** A field `F` on `simplex ι` vanishes
on absent strategies, preserves total probability mass (`∑ i, F p i = 0`), and orders per-capita
growth rates `F p i / p i` monotonically with payoffs `v p i` across active strategies. -/
structure IsPayoffMonotoneField (v F : (ι → ℝ) → ι → ℝ) : Prop where
  vanish_zero : ∀ p ∈ simplex ι, ∀ i, p i = 0 → F p i = 0
  sum_zero : ∀ p ∈ simplex ι, ∑ i, F p i = 0
  growth_le_iff : ∀ p ∈ simplex ι, ∀ i j, 0 < p i → 0 < p j →
    (F p i / p i ≤ F p j / p j ↔ v p i ≤ v p j)

/-- **Payoff-positive growth rate (`11.17`).** A regular growth-rate map `g` generating
`F p i = p i * g p i` has zero average growth `∑ i, p i * g p i = 0`, orders strategies
monotonically with `v p`, and assigns strictly positive growth to any strategy outperforming the
population average `∑ j, p j * v p j`. -/
structure IsPayoffPositiveGrowth (v g : (ι → ℝ) → ι → ℝ) : Prop where
  avg_zero : ∀ p ∈ simplex ι, ∑ i, p i * g p i = 0
  order_lt : ∀ p ∈ simplex ι, ∀ i j, g p i < g p j ↔ v p i < v p j
  pos_above_avg : ∀ p ∈ simplex ι, ∀ i, ∑ j, p j * v p j < v p i → 0 < g p i

/-- The canonical replicator growth rate `g p i = v p i - ∑ j, p j * v p j`. -/
def replicatorGrowth (v : (ι → ℝ) → ι → ℝ) (p : ι → ℝ) (i : ι) : ℝ :=
  v p i - ∑ j, p j * v p j

/-- The standard replicator field `p i * (v p i - ∑ j, p j * v p j)` is payoff-monotonic. -/
theorem replicatorField_isPayoffMonotone (v : (ι → ℝ) → ι → ℝ) :
    IsPayoffMonotoneField v (fun p i ↦ p i * replicatorGrowth v p i) where
  vanish_zero p _ i hi := by simp [hi]
  sum_zero p hp := by
    simp only [replicatorGrowth, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_self]
  growth_le_iff p _ i j hi hj := by
    rw [mul_div_cancel_left₀ _ hi.ne', mul_div_cancel_left₀ _ hj.ne']
    simp [replicatorGrowth]

/-- The standard replicator growth rate is payoff-positive. -/
theorem replicatorGrowth_isPayoffPositive (v : (ι → ℝ) → ι → ℝ) :
    IsPayoffPositiveGrowth v (replicatorGrowth v) where
  avg_zero p hp := by
    simp only [replicatorGrowth, mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_self]
  order_lt p _ i j := by simp [replicatorGrowth]
  pos_above_avg p _ i h := by simpa [replicatorGrowth] using h

end PayoffMonotone

section ESS

variable {ι : Type*} [Fintype ι]

/-- Symmetric bilinear expected payoff `pᵀ A q = ∑ i, ∑ j, p i * A i j * q j` against a mixed
opponent profile `q`. -/
def symmetricExpectedPayoff (A : Matrix ι ι ℝ) (p q : ι → ℝ) : ℝ :=
  ∑ i, ∑ j, p i * A i j * q j

theorem symmetricExpectedPayoff_apply (A : Matrix ι ι ℝ) (p q : ι → ℝ) :
    symmetricExpectedPayoff A p q = ∑ i, ∑ j, p i * A i j * q j := rfl

theorem symmetricExpectedPayoff_sub_right (A : Matrix ι ι ℝ) (p q r : ι → ℝ) :
    symmetricExpectedPayoff A p q - symmetricExpectedPayoff A p r =
      ∑ i, ∑ j, p i * A i j * (q j - r j) := by
  simp only [symmetricExpectedPayoff, ← sum_sub_distrib, ← mul_sub]

theorem symmetricExpectedPayoff_sub_left (A : Matrix ι ι ℝ) (p q r : ι → ℝ) :
    symmetricExpectedPayoff A p r - symmetricExpectedPayoff A q r =
      ∑ i, (p i - q i) * (∑ j, A i j * r j) := by
  symm
  simp only [symmetricExpectedPayoff, sub_mul, mul_sum, sum_sub_distrib]
  refine congrArg₂ (· - ·) ?_ ?_ <;> refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring

/-- **Evolutionarily stable strategy (ESS, `11.18`).** A mixed strategy `p ∈ simplex ι` is an ESS
for the symmetric matrix game `A` if it is a Nash equilibrium (`qᵀ A p ≤ pᵀ A p` for all
`q ∈ simplex ι`) and strictly outperforms any alternative best reply `q ≠ p` against `q` itself
(`qᵀ A q < pᵀ A q`). -/
def IsESS (A : Matrix ι ι ℝ) (p : ι → ℝ) : Prop :=
  p ∈ simplex ι ∧
    ∀ q ∈ simplex ι, q ≠ p →
      symmetricExpectedPayoff A q p ≤ symmetricExpectedPayoff A p p ∧
        (symmetricExpectedPayoff A q p = symmetricExpectedPayoff A p p →
          symmetricExpectedPayoff A q q < symmetricExpectedPayoff A p q)

/-- Every ESS `p` is a population Nash equilibrium for the symmetric payoff field
`v p i = ∑ j, A i j * p j`. -/
theorem IsESS.isPopulationNash {A : Matrix ι ι ℝ} {p : ι → ℝ} (hp : IsESS A p) :
    IsPopulationNash (fun x i ↦ ∑ j, A i j * x j) p := by
  refine ⟨hp.1, fun q hq ↦ ?_⟩
  have hle : symmetricExpectedPayoff A q p ≤ symmetricExpectedPayoff A p p := by
    by_cases hqp : q = p
    · subst hqp; rfl
    · exact (hp.2 q hq hqp).1
  simpa only [symmetricExpectedPayoff, mul_sum, mul_assoc] using hle

end ESS

section ReplicatorMutator

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Additive replicator–mutator vector field (`11.19`).** Combines replicator selection under
payoff field `v` with mutation rate `μ ≥ 0` and row-stochastic mutation kernel `Q`:
`F p i = p i * (v p i - ∑ j, p j * v p j) + μ * ((∑ j, p j * Q j i) - p i)`. -/
def replicatorMutatorField (v : (ι → ℝ) → ι → ℝ) (Q : ι → ι → ℝ) (μ : ℝ)
    (p : ι → ℝ) (i : ι) : ℝ :=
  p i * (v p i - ∑ j, p j * v p j) + μ * ((∑ j, p j * Q j i) - p i)

omit [Nonempty ι] in
/-- The replicator–mutator field preserves total probability mass whenever `Q` is row-stochastic
and `p ∈ simplex ι`. -/
theorem sum_replicatorMutatorField_eq_zero (v : (ι → ℝ) → ι → ℝ) (Q : ι → ι → ℝ)
    (hQ : ∀ i, Q i ∈ simplex ι) (μ : ℝ) {p : ι → ℝ} (hp : p ∈ simplex ι) :
    ∑ i, replicatorMutatorField v Q μ p i = 0 := by
  simp only [replicatorMutatorField, sum_add_distrib]
  have hrep : ∑ i, p i * (v p i - ∑ j, p j * v p j) = 0 := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp.2, one_mul, sub_self]
  have hmut : ∑ i, μ * ((∑ j, p j * Q j i) - p i) = 0 := by
    rw [← mul_sum, sum_sub_distrib, sum_comm]
    have hsumQ : (∑ j, ∑ i, p j * Q j i) = ∑ j, p j :=
      sum_congr rfl fun j _ ↦ by rw [← mul_sum, (hQ j).2, mul_one]
    rw [hsumQ, hp.2, sub_self, mul_zero]
  rw [hrep, hmut, add_zero]

omit [Nonempty ι] in
/-- At any boundary face `p i = 0`, the replicator–mutator drift points into the simplex whenever
`μ ≥ 0` and `Q` is nonnegative. -/
theorem replicatorMutatorField_nonneg_of_eq_zero (v : (ι → ℝ) → ι → ℝ) {Q : ι → ι → ℝ}
    (hQ : ∀ j i, 0 ≤ Q j i) {μ : ℝ} (hμ : 0 ≤ μ) {p : ι → ℝ} (hp : ∀ j, 0 ≤ p j)
    {i : ι} (hi : p i = 0) :
    0 ≤ replicatorMutatorField v Q μ p i := by
  simp only [replicatorMutatorField, hi, zero_mul, sub_zero, zero_add]
  exact mul_nonneg hμ (sum_nonneg fun j _ ↦ mul_nonneg (hp j) (hQ j i))

/-- **Existence of a stationary replicator–mutator equilibrium (`11.19`).** For any continuous
payoff field `v`, row-stochastic mutation kernel `Q`, and mutation rate `μ ≥ 0`, Brouwer's
fixed-point theorem on `simplex ι` yields a stationary distribution `p* ∈ simplex ι` with
`replicatorMutatorField v Q μ p* = 0`. -/
theorem exists_stationary_replicatorMutator (v : (ι → ℝ) → ι → ℝ) (hv : Continuous v)
    (Q : ι → ι → ℝ) (hQ : ∀ i, Q i ∈ simplex ι) {μ : ℝ} (hμ : 0 ≤ μ) :
    ∃ p ∈ simplex ι, replicatorMutatorField v Q μ p = 0 := by
  have hcomp : IsCompact (simplex ι) := isCompact_simplex
  let f : (ι → ℝ) → ℝ := fun p ↦ ∑ j, |v p j|
  have hf_cont : Continuous f :=
    continuous_finsetSum _ fun j _ ↦ continuous_abs.comp ((continuous_apply j).comp hv)
  obtain ⟨pM, _, hM⟩ := hcomp.exists_isMaxOn ⟨simplexBarycenter ι, simplexBarycenter_mem_simplex⟩
    hf_cont.continuousOn
  let B : ℝ := max (f pM) 0
  have hB : 0 ≤ B := le_max_right _ _
  have hv_bound : ∀ p ∈ simplex ι, ∀ i, -(2 * B) ≤ v p i - ∑ j, p j * v p j := fun p hp i ↦ by
    have hfp : f p ≤ B := (hM hp).trans (le_max_left _ _)
    have h1 : -B ≤ v p i := by
      have hi : |v p i| ≤ f p := single_le_sum (fun j _ ↦ abs_nonneg (v p j)) (mem_univ i)
      linarith [neg_abs_le (v p i)]
    have h2 : ∑ j, p j * v p j ≤ B := by
      calc ∑ j, p j * v p j ≤ ∑ j, p j * B := by
            refine sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hp.1 j)
            exact (le_abs_self (v p j)).trans
              ((single_le_sum (fun k _ ↦ abs_nonneg (v p k)) (mem_univ j)).trans hfp)
        _ = B := by rw [← sum_mul, hp.2, one_mul]
    linarith
  let h : ℝ := (2 * B + μ + 1)⁻¹
  have hh_pos : 0 < h := by positivity
  let T : (ι → ℝ) → (ι → ℝ) := fun p i ↦ p i + h * replicatorMutatorField v Q μ p i
  have hmaps : MapsTo T (simplex ι) (simplex ι) := fun p hp ↦ by
    refine mem_simplex.mpr ⟨fun i ↦ ?_, ?_⟩
    · have hlow : 1 + h * ((v p i - ∑ j, p j * v p j) - μ) ≥ 0 := by
        have hlin : (v p i - ∑ j, p j * v p j) - μ ≥ -(2 * B + μ) := by linarith [hv_bound p hp i]
        have hm := mul_le_mul_of_nonneg_left hlin hh_pos.le
        have hinv : h * -(2 * B + μ) = -((2 * B + μ) / (2 * B + μ + 1)) := by simp [h]; ring
        have hlt1 : (2 * B + μ) / (2 * B + μ + 1) ≤ 1 := by
          rw [div_le_one (by positivity)]; linarith
        linarith
      have hmut : 0 ≤ h * μ * ∑ j, p j * Q j i :=
        mul_nonneg (mul_nonneg hh_pos.le hμ)
          (sum_nonneg fun j _ ↦ mul_nonneg (hp.1 j) ((hQ j).1 i))
      have heq : T p i =
          p i * (1 + h * ((v p i - ∑ j, p j * v p j) - μ)) + h * μ * ∑ j, p j * Q j i := by
        simp only [T, replicatorMutatorField]; ring
      rw [heq]
      exact add_nonneg (mul_nonneg (hp.1 i) hlow) hmut
    · calc ∑ i, T p i = (∑ i, p i) + h * ∑ i, replicatorMutatorField v Q μ p i := by
            simp only [T, sum_add_distrib, ← mul_sum]
        _ = 1 := by rw [hp.2, sum_replicatorMutatorField_eq_zero v Q hQ μ hp, mul_zero, add_zero]
  have hcontT : Continuous T := by
    refine continuous_pi fun i ↦ (continuous_apply i).add (continuous_const.mul ?_)
    have hvi : Continuous (fun p : ι → ℝ ↦ v p i) := (continuous_apply i).comp hv
    have havg : Continuous (fun p : ι → ℝ ↦ ∑ j, p j * v p j) :=
      continuous_finsetSum univ fun j _ ↦ (continuous_apply j).mul ((continuous_apply j).comp hv)
    have hmut : Continuous (fun p : ι → ℝ ↦ μ * ((∑ j, p j * Q j i) - p i)) :=
      continuous_const.mul
        ((continuous_finsetSum univ fun j _ ↦ (continuous_apply j).mul continuous_const).sub
          (continuous_apply i))
    exact ((continuous_apply i).mul (hvi.sub havg)).add hmut
  obtain ⟨p, hp, hfix⟩ := OptimizationDynamics.brouwer_fixedPoint (s := simplex ι)
    convex_simplex isCompact_simplex ⟨simplexBarycenter ι, simplexBarycenter_mem_simplex⟩
    hmaps hcontT.continuousOn
  refine ⟨p, hp, funext fun i ↦ ?_⟩
  have hi : p i + h * replicatorMutatorField v Q μ p i = p i := congr_fun hfix i
  have hmul : h * replicatorMutatorField v Q μ p i = 0 := by linarith
  exact (mul_eq_zero.mp hmul).resolve_left hh_pos.ne'

omit [Nonempty ι] in
/-- Any stationary point of the replicator–mutator field with `μ > 0` and strictly positive
mutation kernel `∀ j i, 0 < Q j i` lies in the strict interior `positiveSimplex ι`. -/
theorem replicatorMutatorStationary_mem_positiveSimplex (v : (ι → ℝ) → ι → ℝ) {Q : ι → ι → ℝ}
    (hQpos : ∀ j i, 0 < Q j i) {μ : ℝ} (hμ : 0 < μ) {p : ι → ℝ} (hp : p ∈ simplex ι)
    (hstat : replicatorMutatorField v Q μ p = 0) :
    p ∈ positiveSimplex ι := by
  refine ⟨fun i ↦ ?_, hp.2⟩
  by_contra hle
  push Not at hle
  have hpi0 : p i = 0 := le_antisymm hle (hp.1 i)
  have hi0 := congr_fun hstat i
  simp only [replicatorMutatorField, Pi.zero_apply, hpi0, zero_mul, sub_zero, zero_add] at hi0
  have hsum : 0 < ∑ j, p j * Q j i := by
    obtain ⟨j₀, hj₀⟩ : ∃ j₀, 0 < p j₀ := by
      by_contra hnone
      push Not at hnone
      have hle0 : ∑ j, p j ≤ 0 := sum_nonpos fun j _ ↦ hnone j
      linarith [hp.2]
    exact sum_pos' (fun j _ ↦ mul_nonneg (hp.1 j) (hQpos j i).le)
      ⟨j₀, mem_univ j₀, mul_pos hj₀ (hQpos j₀ i)⟩
  linarith [mul_pos hμ hsum]

end ReplicatorMutator

section StochasticReplicator

/-- The two-strategy log-odds map `logit p = log (p / (1 - p))` on `(0, 1)`. -/
noncomputable def logit (p : ℝ) : ℝ :=
  Real.log (p / (1 - p))

/-- The logistic inverse `sigmoid z = (1 + exp (-z))⁻¹`, mapping `ℝ` onto `(0, 1)`. -/
noncomputable def sigmoid (z : ℝ) : ℝ :=
  (1 + Real.exp (-z))⁻¹

theorem sigmoid_pos (z : ℝ) : 0 < sigmoid z := by
  unfold sigmoid
  positivity

theorem sigmoid_lt_one (z : ℝ) : sigmoid z < 1 := by
  unfold sigmoid
  rw [inv_lt_one_iff₀]
  right
  linarith [Real.exp_pos (-z)]

theorem one_sub_sigmoid (z : ℝ) : 1 - sigmoid z = Real.exp (-z) * sigmoid z := by
  unfold sigmoid
  have hden : (1 + Real.exp (-z)) ≠ 0 := by positivity
  field_simp
  ring

theorem sigmoid_neg (z : ℝ) : sigmoid (-z) = 1 - sigmoid z := by
  unfold sigmoid
  have h1 : (1 + Real.exp (- -z)) ≠ 0 := by positivity
  have h2 : (1 + Real.exp (-z)) ≠ 0 := by positivity
  rw [neg_neg]
  field_simp
  have hmul : Real.exp z * Real.exp (-z) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  linarith

theorem logit_sigmoid (z : ℝ) : logit (sigmoid z) = z := by
  unfold logit
  have hpos := sigmoid_pos z
  rw [one_sub_sigmoid z, div_mul_cancel_right₀ hpos.ne', Real.log_inv, Real.log_exp, neg_neg]

theorem sigmoid_logit {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : sigmoid (logit p) = p := by
  unfold sigmoid logit
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  rw [Real.exp_neg, Real.exp_log (div_pos hp0 h1p), inv_div]
  field_simp
  ring

theorem hasDerivAt_sigmoid (z : ℝ) :
    HasDerivAt sigmoid (sigmoid z * (1 - sigmoid z)) z := by
  have hden : 1 + Real.exp (-z) ≠ 0 := by positivity
  have hexp : HasDerivAt (fun x ↦ 1 + Real.exp (-x)) (-Real.exp (-z)) z :=
    ((hasDerivAt_const z (1 : ℝ)).add ((Real.hasDerivAt_exp (-z)).comp z
      (hasDerivAt_neg z))).congr_deriv (by ring)
  have hinv := hexp.inv hden
  refine hinv.congr_deriv ?_
  rw [one_sub_sigmoid z]
  unfold sigmoid
  rw [neg_neg]
  field_simp

theorem deriv_sigmoid_bounds (z : ℝ) :
    0 ≤ sigmoid z * (1 - sigmoid z) ∧ sigmoid z * (1 - sigmoid z) ≤ 1 / 4 := by
  have h0 := (sigmoid_pos z).le
  have h1 := (sub_pos.mpr (sigmoid_lt_one z)).le
  refine ⟨mul_nonneg h0 h1, ?_⟩
  nlinarith [sq_nonneg (sigmoid z - 1 / 2)]

theorem lipschitzWith_sigmoid : LipschitzWith (1 / 4 : ℝ≥0) sigmoid := by
  refine lipschitzWith_of_nnnorm_deriv_le
    (fun z ↦ (hasDerivAt_sigmoid z).differentiableAt) fun z ↦ ?_
  have hd : deriv sigmoid z = sigmoid z * (1 - sigmoid z) := (hasDerivAt_sigmoid z).deriv
  have hb := deriv_sigmoid_bounds z
  rw [← NNReal.coe_le_coe, coe_nnnorm, hd, Real.norm_of_nonneg hb.1]
  exact_mod_cast hb.2

/-- Log-odds drift `b(z) = a(sigmoid z) - noiseBias` for the 2-strategy stochastic replicator SDE
`dZ_t = b(Z_t) dt + σ dW_t` (`11.20`). -/
noncomputable def stochasticReplicatorDrift (a : ℝ → ℝ) (noiseBias : ℝ) (z : ℝ) : ℝ :=
  a (sigmoid z) - noiseBias

theorem lipschitzWith_stochasticReplicatorDrift {a : ℝ → ℝ} {La : ℝ≥0}
    (ha : LipschitzWith La a) (noiseBias : ℝ) :
    LipschitzWith (La * (1 / 4)) (stochasticReplicatorDrift a noiseBias) := by
  intro z w
  change edist (a (sigmoid z) - noiseBias) (a (sigmoid w) - noiseBias) ≤
    ↑(La * (1 / 4)) * edist z w
  rw [edist_sub_right]
  exact (ha.comp lipschitzWith_sigmoid) z w

/-- Bounded `C²` sigmoid Lyapunov function `V(z) = sigmoid (α * z)` used for dominance extinction
estimates (`11.20`). -/
noncomputable def stochasticDominanceLyapunov (α z : ℝ) : ℝ :=
  sigmoid (α * z)

theorem stochasticDominanceLyapunov_bounds (α z : ℝ) :
    0 ≤ stochasticDominanceLyapunov α z ∧ stochasticDominanceLyapunov α z ≤ 1 :=
  ⟨(sigmoid_pos _).le, (sigmoid_lt_one _).le⟩

theorem hasDerivAt_stochasticDominanceLyapunov (α z : ℝ) :
    HasDerivAt (stochasticDominanceLyapunov α)
      (α * sigmoid (α * z) * (1 - sigmoid (α * z))) z := by
  have hmul : HasDerivAt (fun x ↦ α * x) α z :=
    ((hasDerivAt_id z).const_mul α).congr_deriv (by ring)
  exact ((hasDerivAt_sigmoid (α * z)).comp z hmul).congr_deriv (by ring)

theorem hasDerivAt_stochasticDominanceLyapunov_deriv (α z : ℝ) :
    HasDerivAt (fun x ↦ α * sigmoid (α * x) * (1 - sigmoid (α * x)))
      (α ^ 2 * sigmoid (α * z) * (1 - sigmoid (α * z)) * (1 - 2 * sigmoid (α * z))) z := by
  have hs : HasDerivAt (fun x ↦ sigmoid (α * x))
      (α * sigmoid (α * z) * (1 - sigmoid (α * z))) z :=
    hasDerivAt_stochasticDominanceLyapunov α z
  have h1s : HasDerivAt (fun x ↦ 1 - sigmoid (α * x))
      (-(α * sigmoid (α * z) * (1 - sigmoid (α * z)))) z :=
    ((hasDerivAt_const z (1 : ℝ)).sub hs).congr_deriv (by ring)
  have hprod := (hs.const_mul α).mul h1s
  refine hprod.congr_deriv ?_
  ring

theorem stochasticDominanceLyapunov_deriv_abs_le {α : ℝ} (hα : 0 ≤ α) (z : ℝ) :
    |α * sigmoid (α * z) * (1 - sigmoid (α * z))| ≤ α / 4 := by
  have hb := deriv_sigmoid_bounds (α * z)
  rw [mul_assoc, abs_of_nonneg (mul_nonneg hα hb.1)]
  nlinarith

theorem stochasticDominanceLyapunov_secondDeriv_abs_le (α z : ℝ) :
    |α ^ 2 * sigmoid (α * z) * (1 - sigmoid (α * z)) * (1 - 2 * sigmoid (α * z))| ≤
      α ^ 2 := by
  have hb := deriv_sigmoid_bounds (α * z)
  have hs0 := (sigmoid_pos (α * z)).le
  have hs1 := (sigmoid_lt_one (α * z)).le
  have habs1 : |1 - 2 * sigmoid (α * z)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hfac : α ^ 2 * sigmoid (α * z) * (1 - sigmoid (α * z)) * (1 - 2 * sigmoid (α * z)) =
      (α ^ 2 * (sigmoid (α * z) * (1 - sigmoid (α * z)))) * (1 - 2 * sigmoid (α * z)) := by ring
  calc |α ^ 2 * sigmoid (α * z) * (1 - sigmoid (α * z)) * (1 - 2 * sigmoid (α * z))|
      = α ^ 2 * (sigmoid (α * z) * (1 - sigmoid (α * z))) * |1 - 2 * sigmoid (α * z)| := by
        rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ α ^ 2 * (1 / 4) * 1 := by
        gcongr
        exact hb.2
    _ ≤ α ^ 2 := by nlinarith [sq_nonneg α]

/-- Smooth coercive Lyapunov potential `V(z) = √(1 + z²) - 1` (`V ≥ 0`, `V 0 = 0`, bounded `V'`,
`V''`) for stochastic coexistence and bounded-drift confinement (`11.20`). -/
noncomputable def coexistenceLyapunov (z : ℝ) : ℝ :=
  Real.sqrt (1 + z ^ 2) - 1

theorem coexistenceLyapunov_nonneg (z : ℝ) : 0 ≤ coexistenceLyapunov z := by
  unfold coexistenceLyapunov
  linarith [Real.sqrt_one ▸ Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 1 + z ^ 2 by nlinarith [sq_nonneg z])]

theorem coexistenceLyapunov_zero : coexistenceLyapunov 0 = 0 := by
  simp [coexistenceLyapunov]

theorem hasDerivAt_coexistenceLyapunov (z : ℝ) :
    HasDerivAt coexistenceLyapunov (z / Real.sqrt (1 + z ^ 2)) z := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z :=
    ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  have hr : HasDerivAt (fun x ↦ Real.sqrt (1 + x ^ 2))
      (2 * z / (2 * Real.sqrt (1 + z ^ 2))) z := hsq.sqrt hpos.ne'
  have hsub := hr.sub_const 1
  refine hsub.congr_deriv ?_
  field_simp

theorem hasDerivAt_coexistenceLyapunov_deriv (z : ℝ) :
    HasDerivAt (fun x ↦ x / Real.sqrt (1 + x ^ 2))
      ((Real.sqrt (1 + z ^ 2) ^ 3)⁻¹) z := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hrpos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr hpos
  have hsq : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * z) z :=
    ((hasDerivAt_const z (1 : ℝ)).add (hasDerivAt_pow 2 z)).congr_deriv (by ring)
  have hr : HasDerivAt (fun x ↦ Real.sqrt (1 + x ^ 2))
      (z / Real.sqrt (1 + z ^ 2)) z := by
    refine (hsq.sqrt hpos.ne').congr_deriv ?_
    field_simp
  have hdiv := (hasDerivAt_id z).div hr hrpos.ne'
  refine hdiv.congr_deriv ?_
  have hrsq : Real.sqrt (1 + z ^ 2) ^ 2 = 1 + z ^ 2 := Real.sq_sqrt hpos.le
  simp only [id_eq]
  field_simp
  nlinarith [Real.mul_self_sqrt hpos.le]

theorem coexistenceLyapunov_deriv_abs_le (z : ℝ) :
    |z / Real.sqrt (1 + z ^ 2)| ≤ 1 := by
  have hpos : 0 < 1 + z ^ 2 := by positivity
  have hrpos : 0 < Real.sqrt (1 + z ^ 2) := Real.sqrt_pos.mpr hpos
  rw [abs_div, abs_of_pos hrpos, div_le_one hrpos, ← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith)

theorem coexistenceLyapunov_secondDeriv_abs_le (z : ℝ) :
    |(Real.sqrt (1 + z ^ 2) ^ 3)⁻¹| ≤ 1 := by
  have hrge : 1 ≤ Real.sqrt (1 + z ^ 2) :=
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + z ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg z])
  rw [abs_of_nonneg (by positivity)]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ hrge)

end StochasticReplicator

section HarmonicFlows

/-- A continuous linear operator `J` on a real inner product space `E` is skew-symmetric
(harmonic) when `⟪x, J x⟫_ℝ = 0` for all `x` (`11.21`). -/
def IsSkewHarmonicOperator {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (J : E →L[ℝ] E) : Prop :=
  ∀ x, ⟪x, J x⟫_ℝ = 0

/-- The global continuous linear flow generated by `J`, `φ t x = exp (t • J) x` on a complete
real inner product space (`11.21`). -/
noncomputable def skewLinearFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : E →L[ℝ] E) : Flow ℝ E where
  toFun t x := (NormedSpace.exp (t • J)) x
  cont' := by
    let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hexp : Continuous (fun t : ℝ ↦ NormedSpace.exp (t • J)) :=
      (differentiable_exp_smul_const ℝ J).continuous
    exact (hexp.comp continuous_fst).clm_apply continuous_snd
  map_add' t s x := by
    let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
    have hcomm : Commute (t • J) (s • J) := by
      change (t • J) * (s • J) = (s • J) * (t • J)
      ext y
      simp [ContinuousLinearMap.mul_def, smul_comm s t]
    rw [add_smul, NormedSpace.exp_add_of_commute hcomm]
    rfl
  map_zero' x := by simp

theorem hasDerivAt_skewLinearFlow {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (J : E →L[ℝ] E) (t : ℝ) (x : E) :
    HasDerivAt (fun s ↦ skewLinearFlow J s x) (J (skewLinearFlow J t x)) t := by
  let _ : NormedAlgebra ℚ (E →L[ℝ] E) := NormedAlgebra.restrictScalars ℚ ℝ _
  have hexp : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • J))
      (J * NormedSpace.exp (t • J)) t :=
    hasDerivAt_exp_smul_const' J t
  simpa [skewLinearFlow] using hexp.clm_apply (hasDerivAt_const t x)

theorem skewLinearFlow_norm_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {J : E →L[ℝ] E} (hJ : IsSkewHarmonicOperator J) (t : ℝ) (x : E) :
    ‖skewLinearFlow J t x‖ = ‖x‖ := by
  let f : ℝ → ℝ := fun s ↦ ‖skewLinearFlow J s x‖ ^ 2
  have hdf : ∀ s : ℝ, HasDerivAt f 0 s := fun s ↦ by
    have hd := (hasDerivAt_skewLinearFlow J s x).inner ℝ (hasDerivAt_skewLinearFlow J s x)
    have h1 : ⟪skewLinearFlow J s x, J (skewLinearFlow J s x)⟫_ℝ = 0 := hJ _
    have h2 : ⟪J (skewLinearFlow J s x), skewLinearFlow J s x⟫_ℝ = 0 := by
      rw [real_inner_comm]
      exact hJ _
    simpa [f, real_inner_self_eq_norm_sq, h1, h2] using hd
  have hf_const : f t = f 0 := is_const_of_deriv_eq_zero (fun s ↦ (hdf s).differentiableAt)
    (fun s ↦ (hdf s).deriv) t 0
  have hsq : ‖skewLinearFlow J t x‖ ^ 2 = ‖x‖ ^ 2 := by simpa [f, skewLinearFlow] using hf_const
  nlinarith [norm_nonneg (skewLinearFlow J t x), norm_nonneg x]

/-- **Linear isometry flow preserves Haar/volume measure** on any finite-dimensional real inner
product space (`11.21`). -/
theorem skewLinearFlow_measurePreserving {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {J : E →L[ℝ] E} (hJ : IsSkewHarmonicOperator J) (h : ℝ) :
    MeasurePreserving (skewLinearFlow J h) volume volume := by
  let e : E ≃ₗᵢ[ℝ] E :=
    { toLinearEquiv :=
        { toFun := skewLinearFlow J h
          map_add' := fun x y ↦ (NormedSpace.exp (h • J)).map_add x y
          map_smul' := fun c x ↦ (NormedSpace.exp (h • J)).map_smul c x
          invFun := skewLinearFlow J (-h)
          left_inv := fun x ↦ by
            rw [← (skewLinearFlow J).map_add, neg_add_cancel, (skewLinearFlow J).map_zero']
          right_inv := fun x ↦ by
            rw [← (skewLinearFlow J).map_add, add_neg_cancel, (skewLinearFlow J).map_zero'] }
      norm_map' := fun x ↦ skewLinearFlow_norm_eq hJ h x }
  let b := stdOrthonormalBasis ℝ E
  have h1 := (b.map e.symm).measurePreserving_repr
  have h2 := b.measurePreserving_repr_symm
  have hcomp := h2.comp h1
  convert hcomp using 1
  ext x
  apply b.repr.injective
  ext i
  simp only [Function.comp_apply, LinearIsometryEquiv.apply_symm_apply,
    OrthonormalBasis.repr_apply_apply, OrthonormalBasis.coe_map]
  change ⟪b i, e x⟫_ℝ = ⟪e.symm (b i), x⟫_ℝ
  simpa only [LinearIsometryEquiv.apply_symm_apply] using e.inner_map_map (e.symm (b i)) x

/-- Restricting volume to a closed ball gives a finite `skewLinearFlow`-invariant measure
for Poincaré recurrence (`11.21`). -/
theorem skewLinearFlow_measurePreserving_closedBall {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {J : E →L[ℝ] E} (hJ : IsSkewHarmonicOperator J) (h : ℝ) (R : ℝ) :
    MeasurePreserving (skewLinearFlow J h)
      (volume.restrict (Metric.closedBall (0 : E) R))
      (volume.restrict (Metric.closedBall (0 : E) R)) := by
  have hmp := skewLinearFlow_measurePreserving hJ h
  have hpre : skewLinearFlow J h ⁻¹' Metric.closedBall (0 : E) R =
      Metric.closedBall (0 : E) R := by
    ext x
    simp [Metric.mem_closedBall, dist_zero_right, skewLinearFlow_norm_eq hJ h x]
  refine ⟨hmp.measurable, ?_⟩
  conv_lhs => rw [← hpre]
  rw [← Measure.restrict_map hmp.measurable measurableSet_closedBall, hmp.map_eq]

/-- Compact zero-sum score sublevel set `K_C` for the weighted relative entropy Lyapunov function
of a harmonic game `IsHarmonicFor ℓ m q` (`11.21`). -/
def harmonicKLSublevel {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] (m : ι → ℝ) (q : ∀ i, A i → ℝ) (C : ℝ) :
    Set (∀ i, A i → ℝ) :=
  {y | (∀ i, ∑ a, y i a = 0) ∧ ∑ i, m i * relativeEntropy (q i) (softmax (y i)) ≤ C}

theorem continuous_relativeEntropy_softmax {α : Type*} [Fintype α] [Nonempty α] (q : α → ℝ) :
    Continuous (fun z : α → ℝ ↦ relativeEntropy q (softmax z)) := by
  have heq : (fun z : α → ℝ ↦ relativeEntropy q (softmax z)) =
      fun z ↦ ∑ a, q a * (Real.log (q a) - (z a - logSumExp z)) := by
    funext z
    refine sum_congr rfl fun a _ ↦ ?_
    rw [log_softmax]
  rw [heq]
  have hlse : Continuous (fun z : α → ℝ ↦ logSumExp z) :=
    Continuous.log (continuous_finsetSum univ fun a _ ↦
      Real.continuous_exp.comp (continuous_apply a)) (fun z ↦ (sum_exp_pos z).ne')
  refine continuous_finsetSum univ fun a _ ↦ ?_
  exact continuous_const.mul (continuous_const.sub ((continuous_apply a).sub hlse))

theorem isClosed_harmonicKLSublevel {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (m : ι → ℝ) (q : ∀ i, A i → ℝ) (C : ℝ) :
    IsClosed (harmonicKLSublevel m q C) := by
  have h1 : IsClosed {y : ∀ i, A i → ℝ | ∀ i, ∑ a, y i a = 0} := by
    rw [show {y : ∀ i, A i → ℝ | ∀ i, ∑ a, y i a = 0} =
        ⋂ i, {y : ∀ i, A i → ℝ | ∑ a, y i a = 0} by ext y; simp]
    refine isClosed_iInter fun i ↦ isClosed_eq ?_ continuous_const
    exact continuous_finsetSum _ fun a _ ↦ (continuous_apply a).comp (continuous_apply i)
  have h2 : IsClosed {y : ∀ i, A i → ℝ |
      ∑ i, m i * relativeEntropy (q i) (softmax (y i)) ≤ C} := by
    refine isClosed_le ?_ continuous_const
    exact continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((continuous_relativeEntropy_softmax (q i)).comp (continuous_apply i))
  exact h1.inter h2

theorem measurableSet_harmonicKLSublevel {ι : Type*} [Fintype ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    (m : ι → ℝ) (q : ∀ i, A i → ℝ) (C : ℝ) :
    MeasurableSet (harmonicKLSublevel m q C) :=
  (isClosed_harmonicKLSublevel m q C).measurableSet

theorem harmonicKLSublevel_bounded {ι : Type*} [Fintype ι] [Nonempty ι] {A : ι → Type*}
    [∀ i, Fintype (A i)] [∀ i, Nonempty (A i)]
    {m : ι → ℝ} (hm : ∀ i, 0 < m i) {q : ∀ i, A i → ℝ}
    (hq : ∀ i, q i ∈ positiveSimplex (A i)) (C : ℝ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ y ∈ harmonicKLSublevel m q C, ‖y‖ ≤ R := by
  let qmin (i : ι) : ℝ := Finset.univ.inf' Finset.univ_nonempty (q i)
  have hqmin_pos (i : ι) : 0 < qmin i :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ (hq i).1 a
  have hqmin_le (i : ι) (a : A i) : qmin i ≤ q i a := Finset.inf'_le _ (mem_univ a)
  let M (i : ι) : ℝ :=
    (max C 0 / m i + ∑ b, |q i b * Real.log (q i b)|) / qmin i
  have hM_nonneg (i : ι) : 0 ≤ M i :=
    div_nonneg (add_nonneg (div_nonneg (le_max_right _ _) (hm i).le)
      (sum_nonneg fun _ _ ↦ abs_nonneg _)) (hqmin_pos i).le
  let R : ℝ := Finset.univ.sup' Finset.univ_nonempty M
  refine ⟨max R 0, le_max_right _ _, fun y ⟨hy0, hyC⟩ ↦ ?_⟩
  rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro i
  rw [pi_norm_le_iff_of_nonneg (le_max_right _ _)]
  intro a
  have hterm_nonneg (j : ι) : 0 ≤ m j * relativeEntropy (q j) (softmax (y j)) :=
    mul_nonneg (hm j).le
      (relativeEntropy_nonneg_of_mem (positiveSimplex_subset_simplex (hq j))
        (softmax_mem_positiveSimplex (y j)))
  have hkl_i : relativeEntropy (q i) (softmax (y i)) ≤ max C 0 / m i := by
    have hle_sum : m i * relativeEntropy (q i) (softmax (y i)) ≤
        ∑ j, m j * relativeEntropy (q j) (softmax (y j)) :=
      single_le_sum (fun j _ ↦ hterm_nonneg j) (mem_univ i)
    rw [mul_comm] at hle_sum
    exact (le_div_iff₀ (hm i)).mpr (hle_sum.trans (hyC.trans (le_max_left C 0)))
  have hlog_bound (b : A i) :
      -(q i b * Real.log (softmax (y i) b)) ≤ max C 0 / m i + ∑ c, |q i c * Real.log (q i c)| := by
    have hnonneg_c (c : A i) : 0 ≤ -(q i c * Real.log (softmax (y i) c)) := by
      have hpos := softmax_pos (y i) c
      have hle1 : softmax (y i) c ≤ 1 := by
        calc softmax (y i) c ≤ ∑ d, softmax (y i) d :=
              single_le_sum (fun d _ ↦ softmax_nonneg (y i) d) (mem_univ c)
          _ = 1 := sum_softmax (y i)
      have hlog_le : Real.log (softmax (y i) c) ≤ 0 := Real.log_nonpos hpos.le hle1
      exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos ((hq i).1 c).le hlog_le)
    have hsingle : -(q i b * Real.log (softmax (y i) b)) ≤
        ∑ c, -(q i c * Real.log (softmax (y i) c)) :=
      single_le_sum (fun c _ ↦ hnonneg_c c) (mem_univ b)
    have hrel_eq : ∑ c, -(q i c * Real.log (softmax (y i) c)) =
        relativeEntropy (q i) (softmax (y i)) - ∑ c, q i c * Real.log (q i c) := by
      simp only [relativeEntropy, mul_sub, sum_sub_distrib]
      rw [sum_neg_distrib]
      ring
    have habs_sum : -(∑ c, q i c * Real.log (q i c)) ≤ ∑ c, |q i c * Real.log (q i c)| := by
      rw [← sum_neg_distrib]
      exact sum_le_sum fun c _ ↦ neg_le_abs _
    linarith
  have hy_diff (b c : A i) : y i b - y i c ≤ M i := by
    have hlog_c : -(Real.log (softmax (y i) c)) ≤ M i := by
      have hb := hlog_bound c
      have hdiv := div_le_div_of_nonneg_right hb (hqmin_pos i).le
      have h1 : -(Real.log (softmax (y i) c)) ≤
          -(q i c * Real.log (softmax (y i) c)) / qmin i := by
        have hle1 : softmax (y i) c ≤ 1 := by
          calc softmax (y i) c ≤ ∑ d, softmax (y i) d :=
                single_le_sum (fun d _ ↦ softmax_nonneg (y i) d) (mem_univ c)
            _ = 1 := sum_softmax (y i)
        have hneg_log : 0 ≤ -(Real.log (softmax (y i) c)) :=
          neg_nonneg.mpr (Real.log_nonpos (softmax_pos (y i) c).le hle1)
        have hmul : qmin i * -(Real.log (softmax (y i) c)) ≤
            q i c * -(Real.log (softmax (y i) c)) :=
          mul_le_mul_of_nonneg_right (hqmin_le i c) hneg_log
        rw [le_div_iff₀ (hqmin_pos i)]
        linarith
      exact h1.trans (hdiv.trans_eq rfl)
    have hlog_b : Real.log (softmax (y i) b) ≤ 0 := by
      have hle1 : softmax (y i) b ≤ 1 := by
        calc softmax (y i) b ≤ ∑ d, softmax (y i) d :=
              single_le_sum (fun d _ ↦ softmax_nonneg (y i) d) (mem_univ b)
          _ = 1 := sum_softmax (y i)
      exact Real.log_nonpos (softmax_pos (y i) b).le hle1
    have hdiff_eq : y i b - y i c = Real.log (softmax (y i) b) - Real.log (softmax (y i) c) := by
      rw [log_softmax, log_softmax]; ring
    linarith
  have hy_bound : |y i a| ≤ M i := by
    obtain ⟨bpos, _, hbpos⟩ : ∃ b ∈ (univ : Finset (A i)), 0 ≤ y i b := by
      by_contra hnone
      push Not at hnone
      have hlt : ∑ b, y i b < 0 := sum_neg (fun b hb ↦ hnone b hb) Finset.univ_nonempty
      linarith [hy0 i]
    obtain ⟨bneg, _, hbneg⟩ : ∃ c ∈ (univ : Finset (A i)), y i c ≤ 0 := by
      by_contra hnone
      push Not at hnone
      have hgt : 0 < ∑ c, y i c :=
        sum_pos (fun c hc ↦ hnone c hc) Finset.univ_nonempty
      linarith [hy0 i]
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · linarith [hy_diff bpos a]
    · linarith [hy_diff a bneg]
  exact hy_bound.trans ((Finset.le_sup' M (mem_univ i)).trans (le_max_left R 0))

end HarmonicFlows

end OptimizationDynamics.Game
