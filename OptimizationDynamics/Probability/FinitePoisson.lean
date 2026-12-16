/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.FiniteInvariant
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Analysis.Normed.Ring.Lemmas
import Mathlib.Logic.Equiv.PartialEquiv
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Algebra.Order.Field.Power
import Mathlib.Analysis.SpecificLimits.Basic
import OptimizationDynamics.Probability.FiniteMarkovKernel
import OptimizationDynamics.Meta.Provenance

/-!
# Poisson equations for uniformly mixing finite Markov chains

The Markov operator acts on observables, dual to `mix` on probability vectors. Under a common
minorization of positive mass, the centered Green series is absolutely summable and constructs
a centered solution of `b - K b = f - π(f)`. The invariant distribution and the solution are
both obtained from the transition law; neither is an input certificate of existence.
-/

@[expose] public section

open Finset Function Filter Topology

namespace OptimizationDynamics.FiniteProbability

variable {S : Type*} [Fintype S]

/-- Pull back a finite observable by a transition matrix. -/
def markovOperator (K : S → S → ℝ) (f : S → ℝ) : S → ℝ :=
  fun s ↦ expectation (K s) f

theorem markovOperator_sub (K : S → S → ℝ) (f g : S → ℝ) :
    markovOperator K (f - g) = markovOperator K f - markovOperator K g := by
  funext s
  exact expectation_sub _ _ _

theorem expectation_markovOperator_iterate (K : S → S → ℝ) (p f : S → ℝ) (n : ℕ) :
    expectation p ((markovOperator K)^[n] f) = expectation ((fun μ ↦ mix μ K)^[n] p) f := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', iterate_succ_apply]
    change expectation p (fun s ↦ expectation (K s) ((markovOperator K)^[n] f)) = _
    rw [← expectation_mix, ih]

theorem IsInvariant.expectation_markovOperator_iterate {K : S → S → ℝ} {π : S → ℝ}
    (hπ : IsInvariant K π) (f : S → ℝ) (n : ℕ) :
    expectation π ((markovOperator K)^[n] f) = expectation π f := by
  rw [FiniteProbability.expectation_markovOperator_iterate]
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', ih, hπ.2]

variable {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
  {ν : S → ℝ} (hν : ν ∈ simplex S) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
  (hminor : ∀ s t, δ * ν t ≤ K s t)

include hK hν hδ1 hminor

/-- Uniform geometric control of centered observables. -/
theorem abs_markovOperator_iterate_sub_mean_le {π : S → ℝ} (hπ : IsInvariant K π)
    (f : S → ℝ) (n : ℕ) (s : S) :
    |(markovOperator K)^[n] f s - expectation π f| ≤ 2 * ‖f‖ * (1 - δ) ^ n := by
  classical
  have hdecay (p : S → ℝ) (hp : p ∈ simplex S) (n : ℕ) :
      l1Distance ((fun μ ↦ mix μ K)^[n] p) π ≤ (1 - δ) ^ n * l1Distance p π := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [iterate_succ_apply']
      calc
        l1Distance (mix ((fun μ ↦ mix μ K)^[n] p) K) π =
            l1Distance (mix ((fun μ ↦ mix μ K)^[n] p) K) (mix π K) := by rw [hπ.2]
        _ ≤ (1 - δ) * l1Distance ((fun μ ↦ mix μ K)^[n] p) π :=
          l1Distance_mix_le_of_minorization hK hν hminor (iterate_mem_simplex hK hp n) hπ.1
        _ ≤ (1 - δ) * ((1 - δ) ^ n * l1Distance p π) :=
          mul_le_mul_of_nonneg_left ih (sub_nonneg.mpr hδ1)
        _ = _ := by ring
  have hs : expectation (Pi.single s 1) ((markovOperator K)^[n] f) =
      (markovOperator K)^[n] f s := by simp [expectation, Pi.single_apply]
  rw [← hs, expectation_markovOperator_iterate]
  calc
    |expectation ((fun μ ↦ mix μ K)^[n] (Pi.single s 1)) f - expectation π f| ≤
        ‖f‖ * l1Distance ((fun μ ↦ mix μ K)^[n] (Pi.single s 1)) π :=
      abs_expectation_sub_le_l1Distance _ _ _
    _ ≤ ‖f‖ * ((1 - δ) ^ n * l1Distance (Pi.single s 1) π) :=
      mul_le_mul_of_nonneg_left (hdecay _ (single_mem_simplex s) n) (norm_nonneg _)
    _ ≤ ‖f‖ * ((1 - δ) ^ n * 2) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (l1Distance_le_two (single_mem_simplex s) hπ.1)
        (pow_nonneg (sub_nonneg.mpr hδ1) _)) (norm_nonneg _)
    _ = _ := by ring

include hδ

theorem summable_centered_markovOperator {π : S → ℝ} (hπ : IsInvariant K π)
    (f : S → ℝ) (s : S) :
    Summable (fun n ↦ (markovOperator K)^[n] f s - expectation π f) := by
  apply ((summable_geometric_of_lt_one (sub_nonneg.mpr hδ1)
    (show 1 - δ < 1 by linarith)).mul_left (2 * ‖f‖)).of_norm_bounded
  intro n
  simpa only [Real.norm_eq_abs] using
    abs_markovOperator_iterate_sub_mean_le hK hν hδ1 hminor hπ f n s

omit hK hν hδ hδ1 hminor in
/-- The centered Green series; its summability is proved under a positive minorization. -/
noncomputable def poissonBias (K : S → S → ℝ) (π f : S → ℝ) : S → ℝ :=
  fun s ↦ ∑' n, ((markovOperator K)^[n] f s - expectation π f)

/-- The original minorization gives a uniform norm bound on the constructed
Poisson solution, including the case of full one-step minorization. -/
theorem poissonBias_norm_le {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    ‖poissonBias K π f‖ ≤ 2 * ‖f‖ / δ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).2
  intro s
  change ‖∑' n, ((markovOperator K)^[n] f s - expectation π f)‖ ≤ _
  have hgeom := (hasSum_geometric_of_lt_one (sub_nonneg.mpr hδ1)
    (show 1 - δ < 1 by linarith)).mul_left (2 * ‖f‖)
  have hbound := tsum_of_norm_bounded
    (f := fun n ↦ (markovOperator K)^[n] f s - expectation π f) hgeom (fun n ↦
    (by simpa only [Real.norm_eq_abs] using
      abs_markovOperator_iterate_sub_mean_le hK hν hδ1 hminor hπ f n s))
  simpa only [sub_sub_cancel, ← div_eq_mul_inv] using hbound

/-- The constructed Green series satisfies the Poisson equation. -/
theorem poissonBias_equation {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    poissonBias K π f - markovOperator K (poissonBias K π f) =
      f - fun _ ↦ expectation π f := by
  have hs := summable_centered_markovOperator hK hν hδ hδ1 hminor hπ f
  have htail (s : S) : markovOperator K (poissonBias K π f) s =
      ∑' n, ((markovOperator K)^[n + 1] f s - expectation π f) := by
    calc
      markovOperator K (poissonBias K π f) s =
          ∑ t, ∑' n, K s t * ((markovOperator K)^[n] f t - expectation π f) := by
        simp only [markovOperator, expectation, poissonBias, tsum_mul_left]
      _ = ∑' n, ∑ t, K s t * ((markovOperator K)^[n] f t - expectation π f) :=
        (Summable.tsum_finsetSum (fun t _ ↦ (hs t).mul_left (K s t))).symm
      _ = _ := by
        apply tsum_congr
        intro n
        rw [iterate_succ_apply']
        change expectation (K s) ((markovOperator K)^[n] f - fun _ ↦ expectation π f) = _
        rw [expectation_sub, expectation_const (hK s)]
        rfl
  funext s
  have hsplit := tsum_eq_zero_add' ((summable_nat_add_iff 1).2 (hs s))
  change poissonBias K π f s - markovOperator K (poissonBias K π f) s = f s - _
  rw [htail, poissonBias, hsplit]
  simp

/-- The constructed solution has zero invariant expectation. -/
theorem expectation_poissonBias {π : S → ℝ} (hπ : IsInvariant K π) (f : S → ℝ) :
    expectation π (poissonBias K π f) = 0 := by
  have hs := summable_centered_markovOperator hK hν hδ hδ1 hminor hπ f
  calc
    expectation π (poissonBias K π f) =
        ∑ s, ∑' n, π s * ((markovOperator K)^[n] f s - expectation π f) := by
      simp only [expectation, poissonBias, tsum_mul_left]
    _ = ∑' n, expectation π ((markovOperator K)^[n] f - fun _ ↦ expectation π f) :=
      (Summable.tsum_finsetSum (fun s _ ↦ (hs s).mul_left (π s))).symm
    _ = 0 := by
      simp only [expectation_sub, hπ.expectation_markovOperator_iterate,
        expectation_const hπ.1, sub_self, tsum_zero]

omit hK hν hδ hδ1 hminor in
/-- A solution of the Poisson equation gives an exact telescoping identity for the bias of
finite expected occupation sums under any initial probability vector. -/
theorem poisson_expected_sum_identity {K : S → S → ℝ} (hK : ∀ s, K s ∈ simplex S)
    {π p f b : S → ℝ} (hp : p ∈ simplex S)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f) (N : ℕ) :
    (∑ n ∈ range N, expectation ((fun μ ↦ mix μ K)^[n] p) f) - N * expectation π f =
      expectation p b - expectation ((fun μ ↦ mix μ K)^[N] p) b := by
  have hstep (n : ℕ) : expectation ((fun μ ↦ mix μ K)^[n] p) f - expectation π f =
      expectation ((fun μ ↦ mix μ K)^[n] p) b -
        expectation ((fun μ ↦ mix μ K)^[n + 1] p) b := by
    rw [iterate_succ_apply', expectation_mix]
    change _ = expectation ((fun μ ↦ mix μ K)^[n] p) b -
      expectation ((fun μ ↦ mix μ K)^[n] p) (markovOperator K b)
    rw [← expectation_sub, hb, expectation_sub,
      expectation_const (iterate_mem_simplex hK hp n)]
  calc
    _ = ∑ n ∈ range N, (expectation ((fun μ ↦ mix μ K)^[n] p) f - expectation π f) := by
      rw [sum_sub_distrib]
      simp
    _ = ∑ n ∈ range N, (expectation ((fun μ ↦ mix μ K)^[n] p) b -
        expectation ((fun μ ↦ mix μ K)^[n + 1] p) b) :=
      sum_congr rfl fun n _ ↦ hstep n
    _ = _ := by
      induction N with
      | zero => simp
      | succ N ih => rw [sum_range_succ, ih]; ring

/-- Centering removes the additive-constant ambiguity in the Poisson equation. -/
theorem poisson_solution_unique {π f b c : S → ℝ} (hπ : IsInvariant K π)
    (hb : b - markovOperator K b = f - fun _ ↦ expectation π f)
    (hc : c - markovOperator K c = f - fun _ ↦ expectation π f)
    (hb0 : expectation π b = 0) (hc0 : expectation π c = 0) : b = c := by
  have hmean : expectation π (b - c) = 0 := by rw [expectation_sub, hb0, hc0, sub_self]
  have hfix : markovOperator K (b - c) = b - c := by
    rw [markovOperator_sub]
    funext s
    have hbs := congrFun hb s
    have hcs := congrFun hc s
    change b s - markovOperator K b s = f s - expectation π f at hbs
    change c s - markovOperator K c s = f s - expectation π f at hcs
    change markovOperator K b s - markovOperator K c s = b s - c s
    linarith
  have hit (n : ℕ) : (markovOperator K)^[n] (b - c) = b - c := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', ih, hfix]
  have hlim : Tendsto (fun n : ℕ ↦ 2 * ‖b - c‖ * (1 - δ) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr hδ1)
        (show 1 - δ < 1 by linarith)).const_mul (2 * ‖b - c‖)
  funext s
  have hle (n : ℕ) : |b s - c s| ≤ 2 * ‖b - c‖ * (1 - δ) ^ n := by
    simpa only [hit, hmean, sub_zero, Pi.sub_apply] using
      abs_markovOperator_iterate_sub_mean_le hK hν hδ1 hminor hπ (b - c) n s
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
    (ge_of_tendsto hlim (Eventually.of_forall hle)) (abs_nonneg _)))

/-- Every finite Markov chain with a positive common minorization has an invariant law and
a unique centered solution of the Poisson equation for each observable. -/
@[main_result, folklore]
theorem exists_invariant_and_unique_poisson_solution [Nonempty S] (f : S → ℝ) :
    ∃ π, IsInvariant K π ∧ ∃! b : S → ℝ,
      expectation π b = 0 ∧
        b - markovOperator K b = f - fun _ ↦ expectation π f := by
  obtain ⟨π, hπ⟩ := exists_invariant_distribution hK
  refine ⟨π, hπ, poissonBias K π f,
    ⟨expectation_poissonBias hK hν hδ hδ1 hminor hπ f,
      poissonBias_equation hK hν hδ hδ1 hminor hπ f⟩, ?_⟩
  intro b hb
  exact poisson_solution_unique hK hν hδ hδ1 hminor hπ hb.2
    (poissonBias_equation hK hν hδ hδ1 hminor hπ f) hb.1
    (expectation_poissonBias hK hν hδ hδ1 hminor hπ f)

end OptimizationDynamics.FiniteProbability
