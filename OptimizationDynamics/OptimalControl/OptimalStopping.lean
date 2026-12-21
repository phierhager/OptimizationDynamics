/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Probability.Martingale.OptionalStopping
import OptimizationDynamics.Meta.Provenance
import Mathlib.Tactic.Positivity.Finset
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

/-!
# Optimal stopping, Snell envelopes, and free-boundary verification

Discrete-time finite-horizon optimal stopping via the Snell envelope on an arbitrary filtered
probability space, together with continuous-time variational-inequality and free-boundary
verification theorems.

## Main definitions

* `OptimizationDynamics.OptimalControl.snellEnvelope`: backward dynamic-programming recursion
  `V_N = g_N` and `V_n = max (g_n, E[V_{n+1} | ℱ_n])` for `n < N`.
* `OptimizationDynamics.OptimalControl.snellOptimalStop`: first hitting time of the stopping region
  `{V_n = g_n}` capped at the horizon `N`.
* `OptimizationDynamics.OptimalControl.freeBoundaryCandidate`: one-dimensional piecewise candidate
  gluing a continuation solution `u` on `(-∞, b)` to a payoff `g` on `[b, ∞)`.

## Main results

* `OptimizationDynamics.OptimalControl.snell_envelope_supermartingale`: the horizon-truncated Snell
  envelope is a supermartingale dominating the payoff process.
* `OptimizationDynamics.OptimalControl.snell_envelope_least_supermartingale`: the Snell envelope is
  the least supermartingale (almost surely) dominating the payoff process on `0, …, N`.
* `OptimizationDynamics.OptimalControl.snell_envelope_stopped_martingale`: stopped at
  `snellOptimalStop`, the Snell envelope is a true martingale satisfying the Bellman equality.
* `OptimizationDynamics.OptimalControl.snell_envelope_optimal_stopping_attainment`:
  `snellOptimalStop` attains the supremum of `E[g_σ]` over all bounded `ℱ`-stopping times `σ ≤ N`.
* `OptimizationDynamics.OptimalControl.snell_envelope_condexp_optimality`: conditional optimality
  `E[g_σ | ℱ_0] ≤ᵐ V_0 =ᵐ E[g_{τ*} | ℱ_0]` for every bounded stopping time `σ ≤ N`.
* `OptimizationDynamics.OptimalControl.continuous_time_vi_verification`: Dynkin-generator
  variational-inequality verification theorem for continuous-time optimal stopping.
* `OptimizationDynamics.OptimalControl.continuous_time_vi_verification_of_supermartingale`:
  martingale-theoretic continuous-time optimal stopping verification theorem.
* `OptimizationDynamics.OptimalControl.free_boundary_smooth_fit_vi`: global `C¹` smooth fit and
  variational-inequality verification for a one-dimensional free-boundary candidate.

## References

* G. Peskir and A. Shiryaev, *Optimal Stopping and Free-Boundary Problems*, Birkhäuser (2006)
  `[peskir2006]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped NNReal Topology

namespace OptimizationDynamics
namespace OptimalControl

section DiscreteSnell

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}
  (μ : Measure Ω) (ℱ : Filtration ℕ mΩ)

/-- Discrete-time finite-horizon Snell envelope defined by backward recursion:
`V_N = g_N` and `V_n = max (g_n, E[V_{n+1} | ℱ_n])` for `n < N`. -/
def snellEnvelope (N : ℕ) (g : ℕ → Ω → ℝ) : ℕ → Ω → ℝ
  | n =>
    if h : n < N then
      fun ω ↦ max (g n ω) (μ[snellEnvelope N g (n + 1) | ℱ n] ω)
    else
      g N
termination_by n => N - n

/-- The truncated Snell envelope `n ↦ V (min n N)`, defined on all of `ℕ` for compatibility with
Mathlib's `Supermartingale`. -/
def snellEnvelopeTrunc (N : ℕ) (g : ℕ → Ω → ℝ) (n : ℕ) : Ω → ℝ :=
  snellEnvelope μ ℱ N g (min n N)

theorem snellEnvelope_of_ge (N : ℕ) (g : ℕ → Ω → ℝ) {n : ℕ} (hn : N ≤ n) :
    snellEnvelope μ ℱ N g n = g N := by
  rw [snellEnvelope]
  simp [not_lt.mpr hn]

@[simp]
theorem snellEnvelope_terminal (N : ℕ) (g : ℕ → Ω → ℝ) :
    snellEnvelope μ ℱ N g N = g N :=
  snellEnvelope_of_ge μ ℱ N g le_rfl

theorem snellEnvelope_step (N : ℕ) (g : ℕ → Ω → ℝ) {n : ℕ} (hn : n < N) :
    snellEnvelope μ ℱ N g n =
      fun ω ↦ max (g n ω) (μ[snellEnvelope μ ℱ N g (n + 1) | ℱ n] ω) := by
  rw [snellEnvelope]
  simp [hn]

theorem snellEnvelope_ge_payoff (N : ℕ) (g : ℕ → Ω → ℝ) {n : ℕ} (hn : n ≤ N) (ω : Ω) :
    g n ω ≤ snellEnvelope μ ℱ N g n ω := by
  rcases eq_or_lt_of_le hn with rfl | hlt
  · simp [snellEnvelope_terminal]
  · rw [snellEnvelope_step μ ℱ N g hlt]
    exact le_max_left _ _

theorem snellEnvelope_ge_condExp (N : ℕ) (g : ℕ → Ω → ℝ) {n : ℕ} (hn : n < N) (ω : Ω) :
    μ[snellEnvelope μ ℱ N g (n + 1) | ℱ n] ω ≤ snellEnvelope μ ℱ N g n ω := by
  rw [snellEnvelope_step μ ℱ N g hn]
  exact le_max_right _ _

theorem integrable_snellEnvelope (N : ℕ) {g : ℕ → Ω → ℝ}
    (hg : ∀ n ≤ N, Integrable (g n) μ) :
    ∀ n ≤ N, Integrable (snellEnvelope μ ℱ N g n) μ := by
  intro n hn
  induction h : N - n generalizing n with
  | zero =>
    have hnN : n = N := le_antisymm hn (Nat.le_of_sub_eq_zero h)
    rw [hnN, snellEnvelope_terminal]
    exact hg N le_rfl
  | succ k ih =>
    have hlt : n < N := by omega
    rw [snellEnvelope_step μ ℱ N g hlt]
    have hnext : Integrable (snellEnvelope μ ℱ N g (n + 1)) μ :=
      ih (n + 1) (by omega) (by omega)
    exact (hg n hn).sup integrable_condExp

theorem stronglyMeasurable_snellEnvelope (N : ℕ) {g : ℕ → Ω → ℝ}
    (hg : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n)) :
    ∀ n ≤ N, StronglyMeasurable[ℱ n] (snellEnvelope μ ℱ N g n) := by
  intro n hn
  rcases eq_or_lt_of_le hn with rfl | hlt
  · rw [snellEnvelope_terminal]
    exact hg n le_rfl
  · rw [snellEnvelope_step μ ℱ N g hlt]
    exact continuous_max.comp_stronglyMeasurable
      ((hg n hn).prodMk (stronglyMeasurable_condExp (m := ℱ n) (μ := μ)
        (f := snellEnvelope μ ℱ N g (n + 1))))

theorem stronglyAdapted_snellEnvelopeTrunc (N : ℕ) {g : ℕ → Ω → ℝ}
    (hg : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n)) :
    StronglyAdapted ℱ (snellEnvelopeTrunc μ ℱ N g) := by
  intro n
  exact (stronglyMeasurable_snellEnvelope μ ℱ N hg (min n N) (min_le_right _ _)).mono
    (ℱ.mono (min_le_left _ _))

/-- **Supermartingale characterization of the discrete-time Snell envelope.** On any filtered
probability space, the horizon-truncated Snell envelope `n ↦ V (min n N)` is an `ℱ`-supermartingale
dominating the payoff process `g` on `0, …, N` (adapted from [peskir2006], Theorem 1.2). This
differs from the infinite-horizon formulation by truncating at the finite horizon `N`. -/
@[main_result, cite peskir2006 "Theorem 1.2" (relation := adapted)]
theorem snell_envelope_supermartingale [IsProbabilityMeasure μ] (N : ℕ) {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n))
    (hint : ∀ n ≤ N, Integrable (g n) μ) :
    Supermartingale (snellEnvelopeTrunc μ ℱ N g) ℱ μ ∧
      ∀ n ≤ N, ∀ ω, g n ω ≤ snellEnvelopeTrunc μ ℱ N g n ω := by
  have hadap := stronglyAdapted_snellEnvelopeTrunc μ ℱ N hmeas
  have hsup_int : ∀ n ≤ N, Integrable (snellEnvelope μ ℱ N g n) μ :=
    integrable_snellEnvelope μ ℱ N hint
  have hstep : ∀ n, μ[snellEnvelopeTrunc μ ℱ N g (n + 1) | ℱ n] ≤ᵐ[μ]
      snellEnvelopeTrunc μ ℱ N g n := by
    intro n
    by_cases hn : n < N
    · have hmin1 : min (n + 1) N = n + 1 := min_eq_left (by omega)
      have hmin0 : min n N = n := min_eq_left (by omega)
      simp only [snellEnvelopeTrunc, hmin1, hmin0]
      exact Eventually.of_forall (snellEnvelope_ge_condExp μ ℱ N g hn)
    · have hmin1 : min (n + 1) N = N := min_eq_right (by omega)
      have hmin0 : min n N = N := min_eq_right (by omega)
      simp only [snellEnvelopeTrunc, hmin1, hmin0, snellEnvelope_terminal]
      have hsm : StronglyMeasurable[ℱ n] (g N) :=
        (hmeas N le_rfl).mono (ℱ.mono (by omega))
      exact EventuallyEq.le (EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le n) hsm (hint N le_rfl)))
  refine ⟨?_, fun n hn ω ↦ ?_⟩
  · have hsub : Submartingale (-snellEnvelopeTrunc μ ℱ N g) ℱ μ := by
      refine submartingale_nat (fun n ↦ (hadap n).neg)
        (fun n ↦ (hsup_int (min n N) (min_le_right _ _)).neg) fun n ↦ ?_
      have hneg := condExp_neg (snellEnvelopeTrunc μ ℱ N g (n + 1)) (ℱ n) (μ := μ)
      filter_upwards [hstep n, hneg] with ω h1 h2
      change -snellEnvelopeTrunc μ ℱ N g n ω ≤
        μ[-(snellEnvelopeTrunc μ ℱ N g (n + 1)) | ℱ n] ω
      rw [h2]
      exact neg_le_neg h1
    simpa [neg_neg] using hsub.neg
  · simp only [snellEnvelopeTrunc, min_eq_left hn]
    exact snellEnvelope_ge_payoff μ ℱ N g hn ω

/-- **Supermartingale minimality of the Snell envelope.** Any `ℱ`-supermartingale `W` that almost
surely dominates `g` on `0, …, N` also almost surely dominates the Snell envelope on `0, …, N`
(adapted from [peskir2006], Theorem 1.2). This differs from the infinite-horizon characterization
by restricting the comparison to the finite horizon `0, …, N`. -/
@[main_result, cite peskir2006 "Theorem 1.2" (relation := adapted)]
theorem snell_envelope_least_supermartingale (N : ℕ)
    {g W : ℕ → Ω → ℝ}
    (hint : ∀ n ≤ N, Integrable (g n) μ)
    (hW : Supermartingale W ℱ μ)
    (hdom : ∀ n ≤ N, g n ≤ᵐ[μ] W n) :
    ∀ n ≤ N, snellEnvelope μ ℱ N g n ≤ᵐ[μ] W n := by
  intro n hn
  induction h : N - n generalizing n with
  | zero =>
    have hnN : n = N := le_antisymm hn (Nat.le_of_sub_eq_zero h)
    rw [hnN, snellEnvelope_terminal]
    exact hdom N le_rfl
  | succ k ih =>
    have hlt : n < N := by omega
    rw [snellEnvelope_step μ ℱ N g hlt]
    have hnext : snellEnvelope μ ℱ N g (n + 1) ≤ᵐ[μ] W (n + 1) :=
      ih (n + 1) (by omega) (by omega)
    have hce_mono : μ[snellEnvelope μ ℱ N g (n + 1) | ℱ n] ≤ᵐ[μ] μ[W (n + 1) | ℱ n] :=
      condExp_mono (integrable_snellEnvelope μ ℱ N hint (n + 1) (by omega))
        (hW.integrable (n + 1)) hnext
    have hW_step : μ[W (n + 1) | ℱ n] ≤ᵐ[μ] W n := hW.condExp_ae_le (Nat.le_succ n)
    filter_upwards [hdom n hn, hce_mono, hW_step] with ω h1 h2 h3
    exact max_le h1 (h2.trans h3)

/-- Recursive first hitting time of the stopping region `{V_j = g_j}` starting from `n`, capped at
the finite horizon `N`. -/
def snellHitFrom (V g : ℕ → Ω → ℝ) (N : ℕ) : ℕ → Ω → ℕ
  | n, ω =>
    if n < N then
      if V n ω = g n ω then n else snellHitFrom V g N (n + 1) ω
    else N
termination_by n _ => N - n

theorem snellHitFrom_le (V g : ℕ → Ω → ℝ) (N : ℕ) :
    ∀ n, n ≤ N → ∀ ω, snellHitFrom V g N n ω ≤ N := by
  intro n hn ω
  induction h : N - n generalizing n with
  | zero =>
    rw [snellHitFrom]
    have : ¬ n < N := by omega
    simp [this]
  | succ k ih =>
    have hlt : n < N := by omega
    rw [snellHitFrom]
    simp only [hlt, ite_true]
    split_ifs
    · exact hn
    · exact ih (n + 1) (by omega) (by omega)

theorem snellHitFrom_ge (V g : ℕ → Ω → ℝ) (N : ℕ) :
    ∀ n, n ≤ N → ∀ ω, n ≤ snellHitFrom V g N n ω := by
  intro n hn ω
  induction h : N - n generalizing n with
  | zero =>
    rw [snellHitFrom]
    have : ¬ n < N := by omega
    simp [this, hn]
  | succ k ih =>
    have hlt : n < N := by omega
    rw [snellHitFrom]
    simp only [hlt, ite_true]
    split_ifs
    · exact le_rfl
    · exact le_trans (Nat.le_succ n) (ih (n + 1) (by omega) (by omega))

theorem snellHitFrom_le_iff (V g : ℕ → Ω → ℝ) (N : ℕ) :
    ∀ n k, n ≤ k → k < N → ∀ ω,
      snellHitFrom V g N n ω ≤ k ↔ ∃ j, n ≤ j ∧ j ≤ k ∧ V j ω = g j ω := by
  intro n k hnk hkN ω
  induction h : k - n generalizing n with
  | zero =>
    have hne : n = k := le_antisymm hnk (Nat.le_of_sub_eq_zero h)
    subst hne
    rw [snellHitFrom]
    simp only [hkN, ite_true]
    split_ifs with heq
    · exact ⟨fun _ ↦ ⟨n, le_rfl, le_rfl, heq⟩, fun _ ↦ le_rfl⟩
    · constructor
      · intro hle
        have hge := snellHitFrom_ge V g N (n + 1) (by omega) ω
        omega
      · rintro ⟨j, hnj, hjn, hjeq⟩
        have : j = n := le_antisymm hjn hnj
        subst this
        exact absurd hjeq heq
  | succ m ih =>
    have hlt : n < k := by omega
    have hnN : n < N := by omega
    rw [snellHitFrom]
    simp only [hnN, ite_true]
    split_ifs with heq
    · exact ⟨fun _ ↦ ⟨n, le_rfl, hnk, heq⟩, fun _ ↦ hnk⟩
    · rw [ih (n + 1) (by omega) (by omega)]
      constructor
      · rintro ⟨j, h1, h2, hj⟩
        exact ⟨j, by omega, h2, hj⟩
      · rintro ⟨j, h1, h2, hj⟩
        have hne : j ≠ n := by
          intro hjn
          subst hjn
          exact heq hj
        exact ⟨j, by omega, h2, hj⟩

theorem snellHitFrom_eq_payoff (V g : ℕ → Ω → ℝ) (N : ℕ) (hN : V N = g N) :
    ∀ n, n ≤ N → ∀ ω, V (snellHitFrom V g N n ω) ω = g (snellHitFrom V g N n ω) ω := by
  intro n hn ω
  induction h : N - n generalizing n with
  | zero =>
    rw [snellHitFrom]
    have : ¬ n < N := by omega
    simp [this, hN]
  | succ k ih =>
    have hlt : n < N := by omega
    rw [snellHitFrom]
    simp only [hlt, ite_true]
    split_ifs with heq
    · exact heq
    · exact ih (n + 1) (by omega) (by omega)

/-- Optimal stopping time for the finite-horizon discrete-time Snell envelope: the first time
`n ≤ N` at which `V_n = g_n`. -/
def snellOptimalStop (N : ℕ) (g : ℕ → Ω → ℝ) (ω : Ω) : ℕ :=
  snellHitFrom (snellEnvelope μ ℱ N g) g N 0 ω

theorem snellOptimalStop_le (N : ℕ) (g : ℕ → Ω → ℝ) (ω : Ω) :
    snellOptimalStop μ ℱ N g ω ≤ N :=
  snellHitFrom_le _ _ N 0 (Nat.zero_le N) ω

theorem snellOptimalStop_eq_payoff (N : ℕ) (g : ℕ → Ω → ℝ) (ω : Ω) :
    snellEnvelope μ ℱ N g (snellOptimalStop μ ℱ N g ω) ω =
      g (snellOptimalStop μ ℱ N g ω) ω :=
  snellHitFrom_eq_payoff _ _ N (snellEnvelope_terminal μ ℱ N g) 0 (Nat.zero_le N) ω

theorem isStoppingTime_snellOptimalStop (N : ℕ) {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n)) :
    IsStoppingTime ℱ (fun ω ↦ (snellOptimalStop μ ℱ N g ω : WithTop ℕ)) := by
  intro k
  by_cases hk : k < N
  · have hset : {ω | (snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ k} =
        ⋃ j ∈ Finset.range (k + 1), {ω | snellEnvelope μ ℱ N g j ω = g j ω} := by
      ext ω
      simp only [mem_ofPred_eq, mem_iUnion, Finset.mem_range, Nat.lt_succ_iff]
      have h1 : ((snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ (k : WithTop ℕ)) ↔
          snellOptimalStop μ ℱ N g ω ≤ k := WithTop.coe_le_coe
      rw [h1, snellOptimalStop, snellHitFrom_le_iff _ _ N 0 k (Nat.zero_le k) hk ω]
      constructor
      · rintro ⟨j, _, hj, heq⟩; exact ⟨j, hj, heq⟩
      · rintro ⟨j, hj, heq⟩; exact ⟨j, Nat.zero_le j, hj, heq⟩
    change MeasurableSet[ℱ k] {ω | (snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ k}
    rw [hset]
    refine Finset.measurableSet_biUnion _ fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjN : j ≤ N := le_trans hjk (le_of_lt hk)
    have hV : StronglyMeasurable[ℱ k] (snellEnvelope μ ℱ N g j) :=
      (stronglyMeasurable_snellEnvelope μ ℱ N hmeas j hjN).mono (ℱ.mono hjk)
    have hg : StronglyMeasurable[ℱ k] (g j) := (hmeas j hjN).mono (ℱ.mono hjk)
    exact measurableSet_eq_fun hV.measurable hg.measurable
  · have hset : {ω | (snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ k} = univ := by
      ext ω
      simp only [mem_ofPred_eq, mem_univ, iff_true]
      exact WithTop.coe_le_coe.mpr (le_trans (snellOptimalStop_le μ ℱ N g ω) (not_lt.mp hk))
    change MeasurableSet[ℱ k] {ω | (snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ k}
    rw [hset]
    exact MeasurableSet.univ

theorem snellOptimalStop_lt_iff_hitFrom_eq (N : ℕ) (g : ℕ → Ω → ℝ) {n : ℕ} (ω : Ω) :
    n < snellOptimalStop μ ℱ N g ω →
      snellEnvelope μ ℱ N g n ω =
        μ[snellEnvelope μ ℱ N g (n + 1) | ℱ n] ω := by
  intro hlt
  have hnN : n < N := lt_of_lt_of_le hlt (snellOptimalStop_le μ ℱ N g ω)
  have hne : snellEnvelope μ ℱ N g n ω ≠ g n ω := by
    intro heq
    have hle : snellOptimalStop μ ℱ N g ω ≤ n :=
      (snellHitFrom_le_iff _ _ N 0 n (Nat.zero_le n) hnN ω).mpr ⟨n, Nat.zero_le n, le_rfl, heq⟩
    omega
  rw [snellEnvelope_step μ ℱ N g hnN]
  rcases max_choice (g n ω) (μ[snellEnvelope μ ℱ N g (n + 1) | ℱ n] ω) with h1 | h2
  · rw [snellEnvelope_step μ ℱ N g hnN] at hne
    exact absurd h1 hne
  · exact h2

theorem measurableSet_snellOptimalStop_gt (N : ℕ) {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n)) (n : ℕ) :
    MeasurableSet[ℱ n] {ω | n < snellOptimalStop μ ℱ N g ω} := by
  have hτ := isStoppingTime_snellOptimalStop μ ℱ N hmeas
  have hcompl : {ω | n < snellOptimalStop μ ℱ N g ω} =
      {ω | (snellOptimalStop μ ℱ N g ω : WithTop ℕ) ≤ n}ᶜ := by
    ext ω
    simp [not_le]
  rw [hcompl]
  exact (hτ n).compl

/-- **Martingale property of the stopped Snell envelope.** Stopped at `snellOptimalStop`, the
Snell envelope satisfies the one-step martingale identity
`E[V_{min(n+1, τ*)} | ℱ_n] =ᵐ V_{min(n, τ*)}` for every `n : ℕ` (adapted from [peskir2006],
Theorem 1.2). This differs from the infinite-horizon statement by capping both the horizon and
the stopping time at `N`. -/
@[main_result, cite peskir2006 "Theorem 1.2" (relation := adapted)]
theorem snell_envelope_stopped_martingale [IsProbabilityMeasure μ] (N : ℕ) {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n))
    (hint : ∀ n ≤ N, Integrable (g n) μ) (n : ℕ) :
    μ[fun ω ↦ snellEnvelope μ ℱ N g (min (n + 1) (snellOptimalStop μ ℱ N g ω)) ω | ℱ n] =ᵐ[μ]
      fun ω ↦ snellEnvelope μ ℱ N g (min n (snellOptimalStop μ ℱ N g ω)) ω := by
  let V := snellEnvelope μ ℱ N g
  let τ := snellOptimalStop μ ℱ N g
  let A : Set Ω := {ω | n < τ ω}
  have hA : MeasurableSet[ℱ n] A := measurableSet_snellOptimalStop_gt μ ℱ N hmeas n
  have hV_int : ∀ k ≤ N, Integrable (V k) μ := integrable_snellEnvelope μ ℱ N hint
  have hV_sm : ∀ k ≤ N, StronglyMeasurable[ℱ k] (V k) :=
    stronglyMeasurable_snellEnvelope μ ℱ N hmeas
  have hstop_int : ∀ m, Integrable (fun ω ↦ V (min m (τ ω)) ω) μ := by
    intro m
    let B : ℕ → Set Ω := fun k ↦ {ω | min m (τ ω) = k}
    have hsum : (fun ω ↦ V (min m (τ ω)) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (N + 1), (B k).indicator (V k) ω := by
      funext ω
      have hle : min m (τ ω) ≤ N := le_trans (min_le_right _ _) (snellOptimalStop_le μ ℱ N g ω)
      rw [Finset.sum_eq_single (min m (τ ω))]
      · simp [B]
      · intro k _ hk
        simp [B, hk.symm]
      · intro hnot
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    rw [hsum]
    refine integrable_finsetSum _ fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine (hV_int k hkN).indicator ?_
    have hτ := isStoppingTime_snellOptimalStop μ ℱ N hmeas
    have hBk : MeasurableSet (B k) := by
      by_cases hkm : k < m
      · have heq : B k = {ω | (τ ω : WithTop ℕ) = k} := by
          ext ω
          simp only [B, mem_ofPred_eq]
          constructor
          · intro h
            have hτk : τ ω = k := by
              by_contra hne
              have hmk : m = k := by
                rcases min_choice m (τ ω) with hm | hτw
                · rw [hm] at h; exact h
                · rw [hτw] at h; exact absurd h hne
              omega
            exact congrArg (Nat.cast : ℕ → WithTop ℕ) hτk
          · intro h
            have hτk : τ ω = k := WithTop.coe_eq_coe.mp h
            rw [hτk, min_eq_right (le_of_lt hkm)]
        rw [heq]
        exact ℱ.le k _ (hτ.measurableSet_eq k)
      · by_cases hkeq : k = m
        · subst hkeq
          have heq : B k = {ω | k ≤ τ ω} := by
            ext ω; simp only [B, mem_ofPred_eq, min_eq_left_iff]
          rw [heq]
          by_cases hk0 : k = 0
          · subst hk0; simp
          · have : {ω | k ≤ τ ω} = {ω | (τ ω : WithTop ℕ) ≤ ((k - 1 : ℕ) : WithTop ℕ)}ᶜ := by
              ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
              constructor
              · intro h
                exact WithTop.coe_lt_coe.mpr
                  (lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) h)
              · intro h
                have hlt' : k - 1 < τ ω := WithTop.coe_lt_coe.mp h
                omega
            rw [this]
            exact ℱ.le (k - 1) _ (hτ (k - 1)).compl
        · have heq : B k = ∅ := by
            ext ω; simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false]
            intro h
            have : k ≤ m := h ▸ min_le_left m (τ ω)
            omega
          rw [heq]
          exact MeasurableSet.empty
    exact hBk
  have hstop_sm : StronglyMeasurable[ℱ n] (fun ω ↦ V (min n (τ ω)) ω) := by
    let B : ℕ → Set Ω := fun k ↦ {ω | min n (τ ω) = k}
    have hsum : (fun ω ↦ V (min n (τ ω)) ω) =
        fun ω ↦ ∑ k ∈ Finset.range (n + 1), (B k).indicator (V k) ω := by
      funext ω
      have hle : min n (τ ω) ≤ n := min_le_left _ _
      rw [Finset.sum_eq_single (min n (τ ω))]
      · simp [B]
      · intro k _ hk; simp [B, hk.symm]
      · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hle)) hnot
    rw [hsum]
    refine Finset.stronglyMeasurable_fun_sum _ fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkN : k ≤ N
    · refine StronglyMeasurable.indicator ((hV_sm k hkN).mono (ℱ.mono hkn)) ?_
      have hτ := isStoppingTime_snellOptimalStop μ ℱ N hmeas
      by_cases hlt : k < n
      · have heq : B k = {ω | (τ ω : WithTop ℕ) = k} := by
          ext ω
          simp only [B, mem_ofPred_eq]
          constructor
          · intro h
            have hτk : τ ω = k := by
              by_contra hne
              have hnk : n = k := by
                rcases min_choice n (τ ω) with hn' | hτw
                · rw [hn'] at h; exact h
                · rw [hτw] at h; exact absurd h hne
              omega
            exact congrArg (Nat.cast : ℕ → WithTop ℕ) hτk
          · intro h
            have hτk : τ ω = k := WithTop.coe_eq_coe.mp h
            rw [hτk, min_eq_right (le_of_lt hlt)]
        rw [heq]
        exact ℱ.mono hkn _ (hτ.measurableSet_eq k)
      · have hkeq : k = n := le_antisymm hkn (not_lt.mp hlt)
        subst hkeq
        have heq : B k = {ω | k ≤ τ ω} := by
          ext ω; simp only [B, mem_ofPred_eq, min_eq_left_iff]
        rw [heq]
        by_cases hk0 : k = 0
        · subst hk0; simp
        · have : {ω | k ≤ τ ω} = {ω | (τ ω : WithTop ℕ) ≤ ((k - 1 : ℕ) : WithTop ℕ)}ᶜ := by
            ext ω; simp only [mem_ofPred_eq, mem_compl_iff, not_le]
            constructor
            · intro h
              exact WithTop.coe_lt_coe.mpr
                (lt_of_lt_of_le (Nat.sub_lt (Nat.pos_of_ne_zero hk0) Nat.one_pos) h)
            · intro h
              have hlt' : k - 1 < τ ω := WithTop.coe_lt_coe.mp h
              omega
          rw [this]
          exact ℱ.mono (Nat.sub_le k 1) _ (hτ (k - 1)).compl
    · have heq : B k = ∅ := by
        ext ω
        have : τ ω ≤ N := snellOptimalStop_le μ ℱ N g ω
        simp only [B, mem_ofPred_eq, mem_empty_iff_false, iff_false]
        intro h
        have : k ≤ τ ω := h ▸ min_le_right n (τ ω)
        omega
      rw [heq]
      simp [stronglyMeasurable_const]
  by_cases hnN : n < N
  · have hdecomp : (fun ω ↦ V (min (n + 1) (τ ω)) ω) =
        fun ω ↦ A.indicator (V (n + 1)) ω + Aᶜ.indicator (fun ω' ↦ V (min n (τ ω')) ω') ω := by
      funext ω
      by_cases hω : ω ∈ A
      · have hgt : n < τ ω := hω
        have h1 : min (n + 1) (τ ω) = n + 1 := min_eq_left (by omega)
        have hnot : ω ∉ Aᶜ := fun h ↦ h hω
        rw [indicator_of_mem hω, indicator_of_notMem hnot, add_zero, h1]
      · have hle : τ ω ≤ n := not_lt.mp hω
        have h1 : min (n + 1) (τ ω) = τ ω := min_eq_right (by omega)
        have h2 : min n (τ ω) = τ ω := min_eq_right hle
        rw [indicator_of_notMem hω, indicator_of_mem (show ω ∈ Aᶜ from hω), zero_add, h1, h2]
    rw [hdecomp]
    have h1_int : Integrable (A.indicator (V (n + 1))) μ := (hV_int (n + 1) (by omega)).indicator
      (ℱ.le n _ hA)
    have h2_int : Integrable (Aᶜ.indicator (fun ω' ↦ V (min n (τ ω')) ω')) μ :=
      (hstop_int n).indicator (ℱ.le n _ hA.compl)
    have hadd := condExp_add h1_int h2_int (ℱ n)
    have hc1 := condExp_indicator (hV_int (n + 1) (by omega)) hA
    have hc2 := condExp_indicator (hstop_int n) hA.compl
    have hfix : μ[fun ω' ↦ V (min n (τ ω')) ω' | ℱ n] =ᵐ[μ]
        fun ω' ↦ V (min n (τ ω')) ω' :=
      EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n) hstop_sm (hstop_int n))
    have hadd' : μ[fun ω ↦ A.indicator (V (n + 1)) ω +
        Aᶜ.indicator (fun ω' ↦ V (min n (τ ω')) ω') ω | ℱ n] =ᵐ[μ]
        μ[A.indicator (V (n + 1)) | ℱ n] +
          μ[Aᶜ.indicator (fun ω' ↦ V (min n (τ ω')) ω') | ℱ n] := hadd
    filter_upwards [hadd', hc1, hc2, hfix] with ω haddω hc1ω hc2ω hfixω
    rw [haddω]
    change μ[A.indicator (V (n + 1)) | ℱ n] ω +
      μ[Aᶜ.indicator (fun ω' ↦ V (min n (τ ω')) ω') | ℱ n] ω = _
    rw [hc1ω, hc2ω]
    by_cases hω : ω ∈ A
    · have hgt : n < τ ω := hω
      have hnot : ω ∉ Aᶜ := fun h ↦ h hω
      simp only [indicator_of_mem hω, indicator_of_notMem hnot, add_zero]
      rw [min_eq_left (le_of_lt hgt)]
      exact (snellOptimalStop_lt_iff_hitFrom_eq μ ℱ N g ω hgt).symm
    · simp only [indicator_of_notMem hω, indicator_of_mem (show ω ∈ Aᶜ from hω), zero_add]
      exact hfixω
  · have hsame : (fun ω ↦ V (min (n + 1) (τ ω)) ω) = fun ω ↦ V (min n (τ ω)) ω := by
      funext ω
      have hle : τ ω ≤ N := snellOptimalStop_le μ ℱ N g ω
      have h1 : min (n + 1) (τ ω) = τ ω := min_eq_right (by omega)
      have h2 : min n (τ ω) = τ ω := min_eq_right (by omega)
      simp [h1, h2]
    rw [hsame]
    exact EventuallyEq.of_eq (condExp_of_stronglyMeasurable (ℱ.le n) hstop_sm (hstop_int n))

/-- **Optimal stopping attainment for the discrete-time Snell envelope.** On an arbitrary filtered
probability space, the first hitting time `snellOptimalStop` achieves `E[g_{τ*}] = E[V_0]`, and
every bounded `ℱ`-stopping time `σ ≤ N` satisfies `E[g_σ] ≤ E[V_0]` (adapted from [peskir2006],
Theorem 1.2). This differs from the infinite-horizon statement by capping all stopping times at
the finite horizon `N`. -/
@[main_result, cite peskir2006 "Theorem 1.2" (relation := adapted)]
theorem snell_envelope_optimal_stopping_attainment [IsProbabilityMeasure μ] (N : ℕ)
    {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n))
    (hint : ∀ n ≤ N, Integrable (g n) μ) :
    (∫ ω, g (snellOptimalStop μ ℱ N g ω) ω ∂μ = ∫ ω, snellEnvelope μ ℱ N g 0 ω ∂μ) ∧
      ∀ (σ : Ω → WithTop ℕ), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ N) →
        ∫ ω, stoppedValue g σ ω ∂μ ≤ ∫ ω, snellEnvelope μ ℱ N g 0 ω ∂μ := by
  let V := snellEnvelope μ ℱ N g
  let τ := snellOptimalStop μ ℱ N g
  have hsuper := (snell_envelope_supermartingale μ ℱ N hmeas hint).1
  have hV_int : ∀ k ≤ N, Integrable (V k) μ := integrable_snellEnvelope μ ℱ N hint
  -- Step 1: exact attainment E[V_{min(n, τ)}] = E[V_0] by induction on n.
  have hmart_int : ∀ n, ∫ ω, V (min n (τ ω)) ω ∂μ = ∫ ω, V 0 ω ∂μ := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      have hce := snell_envelope_stopped_martingale μ ℱ N hmeas hint k
      calc ∫ ω, V (min (k + 1) (τ ω)) ω ∂μ
          = ∫ ω, μ[fun ω' ↦ V (min (k + 1) (τ ω')) ω' | ℱ k] ω ∂μ :=
            (integral_condExp (ℱ.le k)).symm
        _ = ∫ ω, V (min k (τ ω)) ω ∂μ := integral_congr_ae hce
        _ = ∫ ω, V 0 ω ∂μ := ih
  have hattain : ∫ ω, g (τ ω) ω ∂μ = ∫ ω, V 0 ω ∂μ := by
    have heq : (fun ω ↦ g (τ ω) ω) = fun ω ↦ V (min N (τ ω)) ω := by
      funext ω
      rw [min_eq_right (snellOptimalStop_le μ ℱ N g ω)]
      exact (snellOptimalStop_eq_payoff μ ℱ N g ω).symm
    rw [heq]
    exact hmart_int N
  refine ⟨hattain, ?_⟩
  -- Step 2: upper bound via Mathlib optional stopping on the submartingale `-V_trunc`.
  intro σ hσ hσN
  have hsub : Submartingale (fun n ω ↦ -snellEnvelopeTrunc μ ℱ N g n ω) ℱ μ := hsuper.neg
  have hopt := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hσ
    (fun _ ↦ bot_le) (fun ω ↦ hσN ω)
  have h0 : (∫ ω, stoppedValue (fun n ω' ↦ -snellEnvelopeTrunc μ ℱ N g n ω')
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ) = -∫ ω, V 0 ω ∂μ := by
    simp [stoppedValue, snellEnvelopeTrunc, V, integral_neg]
  have hσ_eq : (∫ ω, stoppedValue (fun n ω' ↦ -snellEnvelopeTrunc μ ℱ N g n ω') σ ω ∂μ) =
      -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ := by
    simp [stoppedValue, integral_neg]
  have hopt' : -∫ ω, V 0 ω ∂μ ≤ -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ := by
    calc -∫ ω, V 0 ω ∂μ
        = ∫ ω, stoppedValue (fun n ω' ↦ -snellEnvelopeTrunc μ ℱ N g n ω')
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ := h0.symm
      _ ≤ ∫ ω, stoppedValue (fun n ω' ↦ -snellEnvelopeTrunc μ ℱ N g n ω') σ ω ∂μ := hopt
      _ = -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ := hσ_eq
  have hV_le : ∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ ≤ ∫ ω, V 0 ω ∂μ := by
    linarith
  have hint_stop_aux : ∀ (f : ℕ → Ω → ℝ), (∀ k ≤ N, Integrable (f k) μ) →
      ∀ (σ : Ω → WithTop ℕ), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ N) →
        Integrable (stoppedValue f σ) μ := by
    intro f hf σ hσ hσN
    let B : ℕ → Set Ω := fun k ↦ {ω | σ ω = k}
    have hsum : stoppedValue f σ =
        fun ω ↦ ∑ k ∈ Finset.range (N + 1), (B k).indicator (f k) ω := by
      funext ω
      have hle : σ ω ≤ N := hσN ω
      cases hk : σ ω with
      | top => rw [hk] at hle; exact absurd hle (by simp)
      | coe k =>
        have hkN : k ≤ N := by rw [hk] at hle; exact WithTop.coe_le_coe.mp hle
        rw [Finset.sum_eq_single k]
        · have hmem : ω ∈ B k := hk
          rw [indicator_of_mem hmem]
          simp only [stoppedValue, hk]
          rfl
        · intro j _ hj
          have hnot : ω ∉ B j := fun h ↦ by
            have : (k : WithTop ℕ) = (j : WithTop ℕ) := hk.symm.trans h
            exact hj (WithTop.coe_eq_coe.mp this).symm
          exact indicator_of_notMem hnot _
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) hnot
    rw [hsum]
    refine integrable_finsetSum _ fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hf k hkN).indicator (ℱ.le k _ (hσ.measurableSet_eq k))
  have hg_int : Integrable (stoppedValue g σ) μ := hint_stop_aux g hint σ hσ hσN
  have hVstop_int : Integrable (stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ) μ :=
    hint_stop_aux (snellEnvelopeTrunc μ ℱ N g)
      (fun k hk ↦ by simpa [snellEnvelopeTrunc, min_eq_left hk] using hV_int k hk) σ hσ hσN
  have hpw : ∀ ω, stoppedValue g σ ω ≤ stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω := by
    intro ω
    have hle : σ ω ≤ N := hσN ω
    cases hk : σ ω with
    | top => rw [hk] at hle; exact absurd hle (by simp)
    | coe k =>
      have hkN : k ≤ N := by rw [hk] at hle; exact WithTop.coe_le_coe.mp hle
      have heq_g : stoppedValue g σ ω = g k ω := by
        simp only [stoppedValue, hk]
        rfl
      have heq_V : stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω = V k ω := by
        simp only [stoppedValue, hk, snellEnvelopeTrunc, V]
        exact congrArg (fun j ↦ snellEnvelope μ ℱ N g j ω) (min_eq_left hkN)
      rw [heq_g, heq_V]
      exact snellEnvelope_ge_payoff μ ℱ N g hkN ω
  exact le_trans (integral_mono hg_int hVstop_int hpw) hV_le

/-- **Conditional-expectation optimality of the Snell envelope.** For every `ℱ`-stopping time
`σ ≤ N`, `E[g_σ | ℱ_0] ≤ᵐ V_0`, while `E[g_{τ*} | ℱ_0] =ᵐ V_0` (adapted from [peskir2006],
Theorem 1.2). This differs from the general formulation by restricting to stopping times bounded
by `N`. -/
@[main_result, cite peskir2006 "Theorem 1.2" (relation := adapted)]
theorem snell_envelope_condexp_optimality [IsProbabilityMeasure μ] (N : ℕ)
    {g : ℕ → Ω → ℝ}
    (hmeas : ∀ n ≤ N, StronglyMeasurable[ℱ n] (g n))
    (hint : ∀ n ≤ N, Integrable (g n) μ) :
    μ[fun ω ↦ g (snellOptimalStop μ ℱ N g ω) ω | ℱ 0] =ᵐ[μ] snellEnvelope μ ℱ N g 0 ∧
      ∀ (σ : Ω → WithTop ℕ), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ N) →
        μ[stoppedValue g σ | ℱ 0] ≤ᵐ[μ] snellEnvelope μ ℱ N g 0 := by
  let V := snellEnvelope μ ℱ N g
  let τ := snellOptimalStop μ ℱ N g
  have hV_int : ∀ k ≤ N, Integrable (V k) μ := integrable_snellEnvelope μ ℱ N hint
  -- Step 1: exact conditional equality for τ* via tower property.
  have hmart_ce : ∀ n, μ[fun ω ↦ V (min n (τ ω)) ω | ℱ 0] =ᵐ[μ] V 0 := by
    intro n
    induction n with
    | zero =>
      simp only [Nat.zero_min]
      exact EventuallyEq.of_eq
        (condExp_of_stronglyMeasurable (ℱ.le 0)
          (stronglyMeasurable_snellEnvelope μ ℱ N hmeas 0 (Nat.zero_le N))
          (hV_int 0 (Nat.zero_le N)))
    | succ k ih =>
      have hstep := snell_envelope_stopped_martingale μ ℱ N hmeas hint k
      have htower := condExp_condExp_of_le (μ := μ) (ℱ.mono (Nat.zero_le k)) (ℱ.le k)
        (f := fun ω ↦ V (min (k + 1) (τ ω)) ω)
      exact (htower.symm.trans (condExp_congr_ae hstep)).trans ih
  have hattain_ce : μ[fun ω ↦ g (τ ω) ω | ℱ 0] =ᵐ[μ] V 0 := by
    have heq : (fun ω ↦ g (τ ω) ω) = fun ω ↦ V (min N (τ ω)) ω := by
      funext ω
      rw [min_eq_right (snellOptimalStop_le μ ℱ N g ω)]
      exact (snellOptimalStop_eq_payoff μ ℱ N g ω).symm
    rw [heq]
    exact hmart_ce N
  refine ⟨hattain_ce, ?_⟩
  -- Step 2: upper bound via indicator restriction onto any A ∈ ℱ_0.
  intro σ hσ hσN
  have hint_stop_aux : ∀ (f : ℕ → Ω → ℝ), (∀ k ≤ N, Integrable (f k) μ) →
      ∀ (τ' : Ω → WithTop ℕ), IsStoppingTime ℱ τ' → (∀ ω, τ' ω ≤ N) →
        Integrable (stoppedValue f τ') μ := by
    intro f hf τ' hτ' hτ'N
    let B : ℕ → Set Ω := fun k ↦ {ω | τ' ω = k}
    have hsum : stoppedValue f τ' =
        fun ω ↦ ∑ k ∈ Finset.range (N + 1), (B k).indicator (f k) ω := by
      funext ω
      have hle : τ' ω ≤ N := hτ'N ω
      cases hk : τ' ω with
      | top => rw [hk] at hle; exact absurd hle (by simp)
      | coe k =>
        have hkN : k ≤ N := by rw [hk] at hle; exact WithTop.coe_le_coe.mp hle
        rw [Finset.sum_eq_single k]
        · have hmem : ω ∈ B k := hk
          rw [indicator_of_mem hmem]
          simp only [stoppedValue, hk]
          rfl
        · intro j _ hj
          have hnot : ω ∉ B j := fun h ↦ by
            have : (k : WithTop ℕ) = (j : WithTop ℕ) := hk.symm.trans h
            exact hj (WithTop.coe_eq_coe.mp this).symm
          exact indicator_of_notMem hnot _
        · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_of_le hkN)) hnot
    rw [hsum]
    refine integrable_finsetSum _ fun k hk ↦ ?_
    have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact (hf k hkN).indicator (ℱ.le k _ (hτ'.measurableSet_eq k))
  have hg_int : Integrable (stoppedValue g σ) μ := hint_stop_aux g hint σ hσ hσN
  have hVstop_int : Integrable (stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ) μ :=
    hint_stop_aux (snellEnvelopeTrunc μ ℱ N g)
      (fun k hk ↦ by simpa [snellEnvelopeTrunc, min_eq_left hk] using hV_int k hk) σ hσ hσN
  have hsuper := (snell_envelope_supermartingale μ ℱ N hmeas hint).1
  have hce_sm : StronglyMeasurable[ℱ 0] (μ[stoppedValue g σ | ℱ 0]) :=
    stronglyMeasurable_condExp
  have hV0_sm : StronglyMeasurable[ℱ 0] (V 0) :=
    stronglyMeasurable_snellEnvelope μ ℱ N hmeas 0 (Nat.zero_le N)
  have hce_int_trim : Integrable (μ[stoppedValue g σ | ℱ 0]) (μ.trim (ℱ.le 0)) :=
    integrable_condExp.trim (ℱ.le 0) hce_sm
  have hV0_int_trim : Integrable (V 0) (μ.trim (ℱ.le 0)) :=
    (hV_int 0 (Nat.zero_le N)).trim (ℱ.le 0) hV0_sm
  refine ae_le_of_ae_le_trim (hm := ℱ.le 0) ?_
  refine ae_le_of_forall_setIntegral_le hce_int_trim hV0_int_trim ?_
  intro s hs _
  classical
  rw [← setIntegral_trim (ℱ.le 0) hce_sm hs, ← setIntegral_trim (ℱ.le 0) hV0_sm hs]
  rw [setIntegral_condExp (ℱ.le 0) hg_int hs]
  let σs : Ω → WithTop ℕ := fun ω ↦ if ω ∈ s then σ ω else 0
  have hσs : IsStoppingTime ℱ σs := by
    intro k
    have heq : {ω | σs ω ≤ k} = (s ∩ {ω | σ ω ≤ k}) ∪ sᶜ := by
      ext ω
      by_cases hω : ω ∈ s
      · simp [σs, hω]
      · simp [σs, hω]
    change MeasurableSet[ℱ k] {ω | σs ω ≤ k}
    rw [heq]
    exact ((ℱ.mono (Nat.zero_le k) _ hs).inter (hσ k)).union
      (ℱ.mono (Nat.zero_le k) _ hs.compl)
  have hσsN : ∀ ω, σs ω ≤ N := fun ω ↦ by
    by_cases hω : ω ∈ s
    · simp [σs, hω, hσN ω]
    · simp [σs, hω]
  have hsub : Submartingale (-snellEnvelopeTrunc μ ℱ N g) ℱ μ := hsuper.neg
  have hopt := hsub.expected_stoppedValue_mono (isStoppingTime_const ℱ (0 : ℕ)) hσs
    (fun _ ↦ bot_le) (fun ω ↦ hσsN ω)
  have h0 : (∫ ω, stoppedValue (-snellEnvelopeTrunc μ ℱ N g)
      (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ) = -∫ ω, V 0 ω ∂μ := by
    simp [stoppedValue, snellEnvelopeTrunc, V, integral_neg]
  have hσ_eq : (∫ ω, stoppedValue (-snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ) =
      -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ := by
    simp [stoppedValue, integral_neg]
  have hopt' : -∫ ω, V 0 ω ∂μ ≤ -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ := by
    calc -∫ ω, V 0 ω ∂μ
        = ∫ ω, stoppedValue (-snellEnvelopeTrunc μ ℱ N g)
            (fun _ ↦ ((0 : ℕ) : WithTop ℕ)) ω ∂μ := h0.symm
      _ ≤ ∫ ω, stoppedValue (-snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ := hopt
      _ = -∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ := hσ_eq
  have hsplit1 : ∫ ω, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σs ω ∂μ =
      (∫ ω in s, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ) +
        ∫ ω in sᶜ, V 0 ω ∂μ := by
    have hfun : stoppedValue (snellEnvelopeTrunc μ ℱ N g) σs =
        fun ω ↦ s.indicator (stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ) ω +
          sᶜ.indicator (V 0) ω := by
      funext ω
      by_cases hω : ω ∈ s
      · have hnot : ω ∉ sᶜ := fun h ↦ h hω
        rw [indicator_of_mem hω, indicator_of_notMem hnot, add_zero]
        simp only [stoppedValue, σs, hω, ↓reduceIte]
      · rw [indicator_of_notMem hω, indicator_of_mem (show ω ∈ sᶜ from hω), zero_add]
        simp only [stoppedValue, σs, hω, ↓reduceIte, snellEnvelopeTrunc, V]
        have : ((0 : WithTop ℕ).untopA : ℕ) = 0 := rfl
        rw [this, Nat.zero_min]
    rw [hfun, integral_add (hVstop_int.indicator (ℱ.le 0 _ hs))
      ((hV_int 0 (Nat.zero_le N)).indicator (ℱ.le 0 _ hs.compl)),
      integral_indicator (ℱ.le 0 _ hs), integral_indicator (ℱ.le 0 _ hs.compl)]
  have hsplit2 : ∫ ω, V 0 ω ∂μ = (∫ ω in s, V 0 ω ∂μ) + ∫ ω in sᶜ, V 0 ω ∂μ := by
    rw [← integral_add_compl (ℱ.le 0 _ hs) (hV_int 0 (Nat.zero_le N))]
  have hV_s : ∫ ω in s, stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω ∂μ ≤
      ∫ ω in s, V 0 ω ∂μ := by linarith
  have hpw : ∀ ω, stoppedValue g σ ω ≤ stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω := by
    intro ω
    have hle : σ ω ≤ N := hσN ω
    cases hk : σ ω with
    | top => rw [hk] at hle; exact absurd hle (by simp)
    | coe k =>
      have hkN : k ≤ N := by rw [hk] at hle; exact WithTop.coe_le_coe.mp hle
      have heq_g : stoppedValue g σ ω = g k ω := by
        simp only [stoppedValue, hk]
        rfl
      have heq_V : stoppedValue (snellEnvelopeTrunc μ ℱ N g) σ ω = V k ω := by
        simp only [stoppedValue, hk, snellEnvelopeTrunc, V]
        exact congrArg (fun j ↦ snellEnvelope μ ℱ N g j ω) (min_eq_left hkN)
      rw [heq_g, heq_V]
      exact snellEnvelope_ge_payoff μ ℱ N g hkN ω
  exact le_trans (setIntegral_mono hg_int.integrableOn hVstop_int.integrableOn hpw) hV_s

end DiscreteSnell

section ContinuousTimeVerification

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}

/-- **Continuous-time variational-inequality verification theorem via Dynkin's formula.**
Suppose `V` dominates the reward `g`, satisfies the superharmonic inequality `ℒV - r V ≤ 0`
everywhere, and satisfies `ℒV - r V = 0` on the continuation region `C` and `V = g` on its
complement. If `σ` is any stopping time in a family `𝒜` for which the discounted Dynkin identity
holds, then `E[e^{-r σ} g(σ, X_σ)] ≤ E[V(0, X_0)]`; moreover, any stopping time `τ* ∈ 𝒜` that stays
in `C` strictly before `τ*` and enters `Cᶜ` at `τ*` attains equality (adapted from [peskir2006],
Theorem 2.4). This differs from the Markov diffusion statement by taking the Dynkin identity as an
abstract generator hypothesis so it applies to any continuous-time process satisfying it. -/
@[main_result, cite peskir2006 "Theorem 2.4" (relation := adapted)]
theorem continuous_time_vi_verification
    (μ : Measure Ω) (r : ℝ)
    (X : ℝ≥0 → Ω → E) (V g LV : ℝ≥0 → E → ℝ) (C : Set (ℝ≥0 × E))
    (𝒜 : Set (Ω → ℝ≥0))
    (hdom : ∀ t x, g t x ≤ V t x)
    (hsuper : ∀ t x, LV t x - r * V t x ≤ 0)
    (hcont : ∀ t x, (t, x) ∈ C → LV t x - r * V t x = 0)
    (hstop : ∀ t x, (t, x) ∉ C → V t x = g t x)
    (hdynkin : ∀ σ ∈ 𝒜,
      ∫ ω, Real.exp (-r * (σ ω : ℝ)) * V (σ ω) (X (σ ω) ω) ∂μ =
        (∫ ω, V 0 (X 0 ω) ∂μ) +
          ∫ ω, (∫ s in Ico (0 : ℝ) (σ ω : ℝ),
            Real.exp (-r * s) * (LV (Real.toNNReal s) (X (Real.toNNReal s) ω) -
              r * V (Real.toNNReal s) (X (Real.toNNReal s) ω))) ∂μ)
    (hint_g : ∀ σ ∈ 𝒜, Integrable (fun ω ↦ Real.exp (-r * (σ ω : ℝ)) * g (σ ω) (X (σ ω) ω)) μ)
    (hint_V : ∀ σ ∈ 𝒜, Integrable (fun ω ↦ Real.exp (-r * (σ ω : ℝ)) * V (σ ω) (X (σ ω) ω)) μ)
    {τ : Ω → ℝ≥0} (hτ : τ ∈ 𝒜)
    (hτ_cont : ∀ ω (s : ℝ), s ∈ Ico (0 : ℝ) (τ ω : ℝ) →
      (Real.toNNReal s, X (Real.toNNReal s) ω) ∈ C)
    (hτ_stop : ∀ ω, (τ ω, X (τ ω) ω) ∉ C) :
    (∫ ω, Real.exp (-r * (τ ω : ℝ)) * g (τ ω) (X (τ ω) ω) ∂μ = ∫ ω, V 0 (X 0 ω) ∂μ) ∧
      ∀ σ ∈ 𝒜,
        ∫ ω, Real.exp (-r * (σ ω : ℝ)) * g (σ ω) (X (σ ω) ω) ∂μ ≤ ∫ ω, V 0 (X 0 ω) ∂μ := by
  constructor
  · have hVeq : (fun ω ↦ Real.exp (-r * (τ ω : ℝ)) * g (τ ω) (X (τ ω) ω)) =
        fun ω ↦ Real.exp (-r * (τ ω : ℝ)) * V (τ ω) (X (τ ω) ω) := by
      funext ω
      rw [hstop (τ ω) (X (τ ω) ω) (hτ_stop ω)]
    rw [hVeq, hdynkin τ hτ]
    have hzero : ∀ ω, (∫ s in Ico (0 : ℝ) (τ ω : ℝ),
        Real.exp (-r * s) * (LV (Real.toNNReal s) (X (Real.toNNReal s) ω) -
          r * V (Real.toNNReal s) (X (Real.toNNReal s) ω))) = 0 := by
      intro ω
      refine setIntegral_eq_zero_of_forall_eq_zero fun s hs ↦ ?_
      rw [hcont _ _ (hτ_cont ω s hs), mul_zero]
    rw [show (fun ω ↦ ∫ s in Ico (0 : ℝ) (τ ω : ℝ),
        Real.exp (-r * s) * (LV (Real.toNNReal s) (X (Real.toNNReal s) ω) -
          r * V (Real.toNNReal s) (X (Real.toNNReal s) ω))) = fun _ ↦ (0 : ℝ) from
      funext hzero, integral_zero, add_zero]
  · intro σ hσ
    have hle1 : ∫ ω, Real.exp (-r * (σ ω : ℝ)) * g (σ ω) (X (σ ω) ω) ∂μ ≤
        ∫ ω, Real.exp (-r * (σ ω : ℝ)) * V (σ ω) (X (σ ω) ω) ∂μ := by
      refine integral_mono (hint_g σ hσ) (hint_V σ hσ) fun ω ↦ ?_
      exact mul_le_mul_of_nonneg_left (hdom (σ ω) (X (σ ω) ω)) (Real.exp_nonneg _)
    have hgen_nonpos : ∫ ω, (∫ s in Ico (0 : ℝ) (σ ω : ℝ),
        Real.exp (-r * s) * (LV (Real.toNNReal s) (X (Real.toNNReal s) ω) -
          r * V (Real.toNNReal s) (X (Real.toNNReal s) ω))) ∂μ ≤ 0 := by
      refine integral_nonpos fun ω ↦ setIntegral_nonpos measurableSet_Ico fun s _ ↦ ?_
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_nonneg _) (hsuper _ _)
    rw [hdynkin σ hσ] at hle1
    linarith

/-- **Continuous-time martingale verification theorem for optimal stopping.** If the discounted
candidate value process `Z_t = e^{-r t} V_t` satisfies the optional-sampling supermartingale
inequality `E[Z_σ] ≤ E[Z_0]` for all bounded stopping times `σ ≤ T`, dominates the discounted payoff
`G_t = e^{-r t} g_t`, and stopping at `τ*` preserves expectation (`E[Z_{τ*}] = E[Z_0]`) while
landing in the stopping region (`Z_{τ*} = G_{τ*}`), then `τ*` maximizes `E[G_σ]` over all bounded
stopping times `σ ≤ T` (adapted from [peskir2006], Theorem 2.2). This differs from the general
continuous-time theorem by taking the bounded optional-sampling inequality as a hypothesis and
restricting to `σ ≤ T`. -/
@[main_result, cite peskir2006 "Theorem 2.2" (relation := adapted)]
theorem continuous_time_vi_verification_of_supermartingale
    (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ)
    (T : ℝ≥0) (Z G : ℝ≥0 → Ω → ℝ)
    (hopt : ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ T) →
      ∫ ω, stoppedValue Z σ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ)
    (hdom : ∀ t ω, G t ω ≤ Z t ω)
    (hG_int : ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ T) →
      Integrable (stoppedValue G σ) μ)
    (hZ_int : ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ T) →
      Integrable (stoppedValue Z σ) μ)
    {τ : Ω → WithTop ℝ≥0} (hτ_mart : ∫ ω, stoppedValue Z τ ω ∂μ = ∫ ω, Z 0 ω ∂μ)
    (hτ_stop : ∀ ω, stoppedValue Z τ ω = stoppedValue G τ ω) :
    (∫ ω, stoppedValue G τ ω ∂μ = ∫ ω, Z 0 ω ∂μ) ∧
      ∀ (σ : Ω → WithTop ℝ≥0), IsStoppingTime ℱ σ → (∀ ω, σ ω ≤ T) →
        ∫ ω, stoppedValue G σ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := by
  constructor
  · have : stoppedValue G τ = stoppedValue Z τ := funext fun ω ↦ (hτ_stop ω).symm
    rw [this, hτ_mart]
  · intro σ hσ hσT
    have hZ_le : ∫ ω, stoppedValue Z σ ω ∂μ ≤ ∫ ω, Z 0 ω ∂μ := hopt σ hσ hσT
    have hpw : ∀ ω, stoppedValue G σ ω ≤ stoppedValue Z σ ω := by
      intro ω
      cases h : σ ω with
      | top =>
        have hle := hσT ω
        rw [h] at hle
        exact absurd hle (not_le_of_gt (WithTop.coe_lt_top T))
      | coe t =>
        change G (σ ω).untopA ω ≤ Z (σ ω).untopA ω
        rw [h]
        exact hdom t ω
    exact le_trans (integral_mono (hG_int σ hσ hσT) (hZ_int σ hσ hσT) hpw) hZ_le

/-- One-dimensional free-boundary candidate gluing a continuation function `u` on `(-∞, b)` to a
payoff function `g` on `[b, ∞)`. -/
def freeBoundaryCandidate (b : ℝ) (u g : ℝ → ℝ) (x : ℝ) : ℝ :=
  if x < b then u x else g x

/-- **One-dimensional smooth-fit and variational-inequality verification.** Suppose `u` solves the
continuation ODE `½ σ² u'' + μ_d u' - r u = 0` on `(-∞, b)` with `u ≥ g`, matches the payoff at `b`
with smooth fit (`u b = g b` and `u' b = g' b`), and the payoff satisfies the superharmonic obstacle
inequality `½ σ² g'' + μ_d g' - r g ≤ 0` on `(b, ∞)`. Then `V = freeBoundaryCandidate b u g` is
globally differentiable with continuous derivative across `b`, dominates `g` everywhere, and
satisfies the variational inequality `min(r V - ℒV, V - g) = 0` on `ℝ \ {b}` (adapted from
[peskir2006], Section 9). This differs from the specific Brownian examples by stating the result
for arbitrary drift `μ_d`, volatility `σ`, discount rate `r`, and payoff `g`. -/
@[main_result, cite peskir2006 "Section 9" (relation := adapted)]
theorem free_boundary_smooth_fit_vi
    (b r μ_d σ : ℝ) (u g u' g' u'' g'' : ℝ → ℝ)
    (hu_d1 : ∀ x, HasDerivAt u (u' x) x)
    (hg_d1 : ∀ x, HasDerivAt g (g' x) x)
    (hu_d2 : ∀ x < b, HasDerivAt u' (u'' x) x)
    (hg_d2 : ∀ x > b, HasDerivAt g' (g'' x) x)
    (hmatch : u b = g b)
    (hsmooth : u' b = g' b)
    (hdom_cont : ∀ x < b, g x ≤ u x)
    (hode_cont : ∀ x < b, (σ ^ 2 / 2) * u'' x + μ_d * u' x - r * u x = 0)
    (hvi_stop : ∀ x > b, (σ ^ 2 / 2) * g'' x + μ_d * g' x - r * g x ≤ 0) :
    let V := freeBoundaryCandidate b u g
    (∀ x, HasDerivAt V (if x < b then u' x else g' x) x) ∧
      (∀ x, g x ≤ V x) ∧
      (∀ x ≠ b, min (r * V x - ((σ ^ 2 / 2) * (if x < b then u'' x else g'' x) +
        μ_d * (if x < b then u' x else g' x))) (V x - g x) = 0) := by
  intro V
  have hd : ∀ x, HasDerivAt V (if x < b then u' x else g' x) x := by
    intro x
    rcases lt_trichotomy x b with hlt | rfl | hgt
    · have hev : V =ᶠ[𝓝 x] u := by
        filter_upwards [Iio_mem_nhds hlt] with y hy
        simp [V, freeBoundaryCandidate, mem_Iio.mp hy]
      simpa [hlt] using (hu_d1 x).congr_of_eventuallyEq hev
    · have hleft : HasDerivWithinAt V (g' x) (Iic x) x := by
        have heq : EqOn V u (Iic x) := fun y hy ↦ by
          rcases eq_or_lt_of_le (mem_Iic.mp hy) with rfl | hylt
          · simp [V, freeBoundaryCandidate, hmatch]
          · simp [V, freeBoundaryCandidate, hylt]
        rw [← hsmooth]
        exact (hu_d1 x).hasDerivWithinAt.congr heq (by simp [V, freeBoundaryCandidate, hmatch])
      have hright : HasDerivWithinAt V (g' x) (Ici x) x := by
        have heq : EqOn V g (Ici x) := fun y hy ↦ by
          simp [V, freeBoundaryCandidate, not_lt.mpr (mem_Ici.mp hy)]
        exact (hg_d1 x).hasDerivWithinAt.congr heq (by simp [V, freeBoundaryCandidate])
      have hunion : HasDerivWithinAt V (g' x) (Iic x ∪ Ici x) x := hleft.union hright
      rw [Iic_union_Ici, hasDerivWithinAt_univ] at hunion
      simpa using hunion
    · have hev : V =ᶠ[𝓝 x] g := by
        filter_upwards [Ioi_mem_nhds hgt] with y hy
        simp [V, freeBoundaryCandidate, not_lt.mpr (le_of_lt (mem_Ioi.mp hy))]
      simpa [not_lt.mpr (le_of_lt hgt)] using (hg_d1 x).congr_of_eventuallyEq hev
  have hge : ∀ x, g x ≤ V x := by
    intro x
    by_cases hlt : x < b
    · simpa [V, freeBoundaryCandidate, hlt] using hdom_cont x hlt
    · simp [V, freeBoundaryCandidate, hlt]
  have hvi : ∀ x ≠ b, min (r * V x - ((σ ^ 2 / 2) * (if x < b then u'' x else g'' x) +
      μ_d * (if x < b then u' x else g' x))) (V x - g x) = 0 := by
    intro x hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h0 : r * u x - ((σ ^ 2 / 2) * u'' x + μ_d * u' x) = 0 := by
        linarith [hode_cont x hlt]
      have hnn : 0 ≤ u x - g x := sub_nonneg.mpr (hdom_cont x hlt)
      simp [V, freeBoundaryCandidate, hlt, h0, hnn]
    · have hnlt : ¬ x < b := not_lt.mpr (le_of_lt hgt)
      have hnn : 0 ≤ r * g x - ((σ ^ 2 / 2) * g'' x + μ_d * g' x) := by
        linarith [hvi_stop x hgt]
      simp [V, freeBoundaryCandidate, hnlt, hnn]
  exact ⟨hd, hge, hvi⟩

end ContinuousTimeVerification

end OptimalControl
end OptimizationDynamics
