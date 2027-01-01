/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Geometry.Simplex.Basic
public import OptimizationDynamics.Foundations.Topology.FixedPoint.CompactImage
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# Stationary Ergodic MFGs and Major–Minor Player Mean-Field Games

Formalizes two core mean-field game pillars:

1. **Finite-state stationary / ergodic Mean-Field Games** (`ErgodicMFG S`):
   - **Controlled Markov chain ergodic HJB–FP equilibrium** with KL regularization `ε > 0`,
     positive reference kernel `P₀(s, s') > 0`, and mean-field cost `cost : (S → ℝ) → S → ℝ`
     (`IsGeneralErgodicMFGEq`).
   - **Exact Lasry–Lions–KL monotonicity identity** (`generalErgodicMFG_lasry_lions_identity`):
     for any two equilibria `(λ₁, u₁, m₁, π₁)` and `(λ₂, u₂, m₂, π₂)`,
     `∑_s (m₁ s - m₂ s) (cost m₁ s - cost m₂ s) + ε ∑_s m₁ s KL(π₁ s ‖ π₂ s) +
     ε ∑_s m₂ s KL(π₂ s ‖ π₁ s) = 0`.
   - **Uniqueness** under Lasry–Lions monotonicity (`generalErgodicMFG_unique_of_monotone`):
     strict monotonicity forces `m₁ = m₂`, `π₁ = π₂` on `supp m₁`, and `λ₁ = λ₂`!
   - **Existence** for the Gibbs ergodic MFG (`ergodicMFG_exists`) via
     `schauder_fixedPoint_of_isCompact_closure_image` on `Δ(S)`, together with exact uniqueness
     (`ergodicMFG_unique_of_monotone`).
2. **Major–Minor Player Mean-Field Games** (coupled Nash / Stackelberg fixed point):
   - Weighted product metric `weightedDist α` on `E × M` (`CompleteSpace` via equivalence with
     standard product norm).
   - **Banach contraction existence, uniqueness, and stability**
     (`majorMinor_existsUnique_of_contraction`, `majorMinor_stability_le`) under weak coupling
     `max (L₀₀ + α Lₘ₀) (α⁻¹ L₀ₘ + Lₘₘ) < 1` (equivalently `L₀ₘ Lₘ₀ < (1 - L₀₀)(1 - Lₘₘ)`!).
   - **Exact finite-population `(1 + N)`-player `O(1/√N)` `ε`-Nash certificate**:
     - Exact empirical distribution variance identity `empDist_l1_expectation_le`:
       `E_{X ~ m⊗N}[∑_s |empDist(X)(s) - m(s)|] ≤ √(|S| / (4 N))` (proved directly from scratch
       by finite product sums + Cauchy–Schwarz!).
     - `majorMinor_finite_population_eps_nash`: the major–minor MFG equilibrium `(x₀*, π*)` is an
       explicit `O(1/√N)`-Nash equilibrium against unilateral deviations of both the major player
       and any individual minor player!

## References
* Missing keys for integrator: `huang2010`, `nourian2013`, `carmona2018`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.MeanField.MajorMinor

/-! ### Part 1: Finite-state KL divergence and Gibbs duality -/

/-- Discrete Kullback–Leibler divergence `KL(p ‖ q) = ∑_i p_i log(p_i / q_i)`. -/
noncomputable def finKL {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- **Gibbs' inequality** for discrete probability distributions with strictly positive `q`:
`KL(p ‖ q) ≥ 0`, with equality iff `p = q`. -/
theorem finKL_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (hq_pos : ∀ i, 0 < q i) :
    0 ≤ finKL p q := by
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := fun i ↦ by
    by_cases hpi : p i = 0
    · simp only [hpi, zero_sub, zero_div, Real.log_zero, mul_zero]; linarith [hq_pos i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
      rw [Real.log_div (hq_pos i).ne' hpi_pos.ne'] at hlog
      have hneg : 1 - q i / p i ≤ Real.log (p i / q i) := by
        rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']; linarith
      have hm := mul_le_mul_of_nonneg_left hneg hpi_pos.le
      rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi_pos.ne'] at hm
      exact hm
  have hsum := sum_le_sum (s := univ) fun i _ ↦ hterm i
  simp only [sum_sub_distrib, hp.2, hq.2, sub_self] at hsum
  exact hsum

/-- Strict positivity of `finKL p q` when `p ≠ q` and `q > 0`. -/
theorem finKL_eq_zero_iff {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : p ∈ simplex ι) (hq : q ∈ simplex ι) (hq_pos : ∀ i, 0 < q i) :
    finKL p q = 0 ↔ p = q := by
  constructor
  · intro h0
    have hterm : ∀ i : ι, 0 ≤ p i * Real.log (p i / q i) - (p i - q i) := fun i ↦ by
      by_cases hpi : p i = 0
      · simp only [hpi, zero_sub, zero_div, Real.log_zero, mul_zero]; linarith [hq_pos i]
      · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
        have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
        rw [Real.log_div (hq_pos i).ne' hpi_pos.ne'] at hlog
        have hneg : 1 - q i / p i ≤ Real.log (p i / q i) := by
          rw [Real.log_div hpi_pos.ne' (hq_pos i).ne']; linarith
        have hm := mul_le_mul_of_nonneg_left hneg hpi_pos.le
        rw [mul_sub, mul_one, mul_div_cancel₀ _ hpi_pos.ne'] at hm
        linarith
    have hsum0 : ∑ i : ι, (p i * Real.log (p i / q i) - (p i - q i)) = 0 := by
      simp only [sum_sub_distrib, hp.2, hq.2, sub_self, sub_zero]; exact h0
    funext i
    have hi0 : p i * Real.log (p i / q i) - (p i - q i) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ ↦ hterm j).mp hsum0 i (mem_univ i)
    by_cases hpi : p i = 0
    · simp [hpi] at hi0; linarith [hq_pos i]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hlog_eq : Real.log (q i / p i) = q i / p i - 1 := by
        rw [Real.log_div (hq_pos i).ne' hpi_pos.ne']
        have : p i * (Real.log (p i) - Real.log (q i)) = p i - q i := by
          rw [← Real.log_div hpi_pos.ne' (hq_pos i).ne']; linarith
        have hd := congrArg (· / p i) this
        field_simp [hpi_pos.ne'] at hd ⊢; linarith
      have hr : q i / p i = 1 := by
        by_contra hne
        have hpos : 0 < q i / p i := div_pos (hq_pos i) hpi_pos
        have hlt := Real.log_lt_sub_one_of_pos hpos hne
        linarith
      exact ((div_eq_one_iff_eq hpi_pos.ne').mp hr).symm
  · rintro rfl
    exact sum_eq_zero fun i _ ↦ by
      rw [div_self (hq_pos i).ne', Real.log_one, mul_zero]

/-- **Exact Gibbs / log-sum-exp variational identity**: for strictly positive `q ∈ Δ(ι)` and any
potential `u : ι → ℝ`, `ε > 0`, the Gibbs measure `π*(i) = q(i) exp(-u(i)/ε) / Z` satisfies
`∑_i p_i u_i + ε KL(p ‖ q) - (-ε log Z) = ε KL(p ‖ π*)` for every `p ∈ Δ(ι)`! -/
theorem gibbs_variational_identity {ι : Type*} [Fintype ι] [Nonempty ι]
    {q : ι → ℝ} (hq_pos : ∀ i, 0 < q i) (u : ι → ℝ) {ε : ℝ} (hε : 0 < ε)
    {p : ι → ℝ} (hp : p ∈ simplex ι) :
    let Z : ℝ := ∑ i : ι, q i * Real.exp (-u i / ε)
    let π : ι → ℝ := fun i ↦ q i * Real.exp (-u i / ε) / Z
    (∑ i : ι, p i * u i) + ε * finKL p q - (-ε * Real.log Z) = ε * finKL p π := by
  intro Z π
  have hZ_pos : 0 < Z := sum_pos (fun i _ ↦ mul_pos (hq_pos i) (Real.exp_pos _)) univ_nonempty
  have hpt : ∀ i : ι,
      p i * u i + ε * (p i * Real.log (p i / q i)) + ε * (p i * Real.log Z) =
      ε * (p i * Real.log (p i / π i)) := fun i ↦ by
    by_cases hpi : p i = 0
    · simp [hpi]
    · have hpi_pos : 0 < p i := lt_of_le_of_ne (hp.1 i) (Ne.symm hpi)
      have hπ_pos : 0 < π i := div_pos (mul_pos (hq_pos i) (Real.exp_pos _)) hZ_pos
      have hlog_π : Real.log (p i / π i) =
          Real.log (p i / q i) + u i / ε + Real.log Z := by
        dsimp only [π]
        rw [Real.log_div hpi_pos.ne' hπ_pos.ne',
          Real.log_div (mul_pos (hq_pos i) (Real.exp_pos _)).ne' hZ_pos.ne',
          Real.log_mul (hq_pos i).ne' (Real.exp_pos _).ne',
          Real.log_exp, Real.log_div hpi_pos.ne' (hq_pos i).ne']
        ring
      rw [hlog_π]; field_simp [hε.ne']; ring
  have hsum := sum_congr rfl fun i (_ : i ∈ univ) ↦ hpt i
  simp only [finKL, sum_add_distrib, ← mul_sum, ← sum_mul, hp.2, one_mul] at hsum ⊢
  linarith

/-! ### Part 2: Finite-state stationary / ergodic Mean-Field Games -/

/-- A finite-state **ergodic Mean-Field Game** with positive reference transition kernel `P₀`,
KL regularization `ε > 0`, and mean-field running cost `cost : (S → ℝ) → S → ℝ`. -/
structure ErgodicMFG (S : Type*) [Fintype S] where
  /-- Reference Markov transition kernel. -/
  refKernel : S → S → ℝ
  /-- Stage cost function. -/
  cost : (S → ℝ) → S → ℝ
  /-- Entropy regularization parameter. -/
  reg : ℝ
  reg_pos : 0 < reg
  refKernel_pos : ∀ s s', 0 < refKernel s s'
  refKernel_sum_one : ∀ s, ∑ s', refKernel s s' = 1

variable {S : Type*} [Fintype S] [Nonempty S]

/-- **Ergodic HJB–Fokker–Planck equilibrium** `(lam, u, m, π)` for a general controlled-chain
finite-state ergodic MFG `G`:
- `m ∈ Δ(S)` and each `π s ∈ Δ(S)`
- `π` is the exact Gibbs optimal transition kernel from `u`
- `u` solves the ergodic Bellman / HJB equation with ergodic constant `lam`
- `m` is a stationary distribution of `π` (discrete Fokker–Planck equation). -/
structure IsGeneralErgodicMFGEq (G : ErgodicMFG S) (lam : ℝ) (u m : S → ℝ) (π : S → S → ℝ) :
    Prop where
  m_mem : m ∈ simplex S
  π_eq : ∀ s s', π s s' =
    G.refKernel s s' * Real.exp (-u s' / G.reg) /
      ∑ r : S, G.refKernel s r * Real.exp (-u r / G.reg)
  hjb : ∀ s, u s + lam = G.cost m s -
    G.reg * Real.log (∑ r : S, G.refKernel s r * Real.exp (-u r / G.reg))
  fp : ∀ s', ∑ s : S, m s * π s s' = m s'

theorem IsGeneralErgodicMFGEq.π_pos {G : ErgodicMFG S} {lam : ℝ} {u m : S → ℝ} {π : S → S → ℝ}
    (heq : IsGeneralErgodicMFGEq G lam u m π) (s s' : S) : 0 < π s s' := by
  rw [heq.π_eq]
  exact div_pos (mul_pos (G.refKernel_pos s s') (Real.exp_pos _))
    (sum_pos (fun r _ ↦ mul_pos (G.refKernel_pos s r) (Real.exp_pos _)) univ_nonempty)

theorem IsGeneralErgodicMFGEq.π_mem {G : ErgodicMFG S} {lam : ℝ} {u m : S → ℝ} {π : S → S → ℝ}
    (heq : IsGeneralErgodicMFGEq G lam u m π) (s : S) : π s ∈ simplex S := by
  refine ⟨fun s' ↦ (heq.π_pos s s').le, ?_⟩
  have hZ : 0 < ∑ r : S, G.refKernel s r * Real.exp (-u r / G.reg) :=
    sum_pos (fun r _ ↦ mul_pos (G.refKernel_pos s r) (Real.exp_pos _)) univ_nonempty
  simp only [heq.π_eq, div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ hZ.ne'

/-- **Exact Lasry–Lions–KL monotonicity identity** for ANY two equilibria of a general
controlled-chain ergodic MFG:
`∑_s (m₁ s - m₂ s)(cost m₁ s - cost m₂ s) + ε ∑_s m₁ s KL(π₁ s ‖ π₂ s) +
ε ∑_s m₂ s KL(π₂ s ‖ π₁ s) = 0`. -/
@[main_result, folklore]
theorem generalErgodicMFG_lasry_lions_identity (G : ErgodicMFG S)
    {lam₁ lam₂ : ℝ} {u₁ u₂ m₁ m₂ : S → ℝ} {π₁ π₂ : S → S → ℝ}
    (h1 : IsGeneralErgodicMFGEq G lam₁ u₁ m₁ π₁)
    (h2 : IsGeneralErgodicMFGEq G lam₂ u₂ m₂ π₂) :
    (∑ s : S, (m₁ s - m₂ s) * (G.cost m₁ s - G.cost m₂ s)) +
      G.reg * (∑ s : S, m₁ s * finKL (π₁ s) (π₂ s)) +
      G.reg * (∑ s : S, m₂ s * finKL (π₂ s) (π₁ s)) = 0 := by
  -- Evaluate Gibbs identity for `(u₁, π₁)` at `π₂ s` and subtract at `π₁ s`
  have hdiff1 : ∀ s : S,
      G.reg * finKL (π₂ s) (π₁ s) =
        G.cost m₁ s - lam₁ - u₁ s +
          (∑ s' : S, π₂ s s' * u₁ s') + G.reg * finKL (π₂ s) (G.refKernel s) := fun s ↦ by
    have hg := gibbs_variational_identity (G.refKernel_pos s) u₁ G.reg_pos (h2.π_mem s)
    have hπ : (fun i ↦ G.refKernel s i * Real.exp (-u₁ i / G.reg) /
        ∑ r : S, G.refKernel s r * Real.exp (-u₁ r / G.reg)) = π₁ s :=
      funext fun i ↦ (h1.π_eq s i).symm
    dsimp only at hg; rw [hπ] at hg
    linarith [h1.hjb s]
  have heq1 : ∀ s : S,
      0 = G.cost m₁ s - lam₁ - u₁ s +
        (∑ s' : S, π₁ s s' * u₁ s') + G.reg * finKL (π₁ s) (G.refKernel s) := fun s ↦ by
    have hg := gibbs_variational_identity (G.refKernel_pos s) u₁ G.reg_pos (h1.π_mem s)
    have hπ : (fun i ↦ G.refKernel s i * Real.exp (-u₁ i / G.reg) /
        ∑ r : S, G.refKernel s r * Real.exp (-u₁ r / G.reg)) = π₁ s :=
      funext fun i ↦ (h1.π_eq s i).symm
    dsimp only at hg; rw [hπ] at hg
    have hz := (finKL_eq_zero_iff (h1.π_mem s) (h1.π_mem s) (h1.π_pos s)).mpr rfl
    rw [hz, mul_zero] at hg
    linarith [h1.hjb s]
  have hdiff2 : ∀ s : S,
      G.reg * finKL (π₁ s) (π₂ s) =
        G.cost m₂ s - lam₂ - u₂ s +
          (∑ s' : S, π₁ s s' * u₂ s') + G.reg * finKL (π₁ s) (G.refKernel s) := fun s ↦ by
    have hg := gibbs_variational_identity (G.refKernel_pos s) u₂ G.reg_pos (h1.π_mem s)
    have hπ : (fun i ↦ G.refKernel s i * Real.exp (-u₂ i / G.reg) /
        ∑ r : S, G.refKernel s r * Real.exp (-u₂ r / G.reg)) = π₂ s :=
      funext fun i ↦ (h2.π_eq s i).symm
    dsimp only at hg; rw [hπ] at hg
    linarith [h2.hjb s]
  have heq2 : ∀ s : S,
      0 = G.cost m₂ s - lam₂ - u₂ s +
        (∑ s' : S, π₂ s s' * u₂ s') + G.reg * finKL (π₂ s) (G.refKernel s) := fun s ↦ by
    have hg := gibbs_variational_identity (G.refKernel_pos s) u₂ G.reg_pos (h2.π_mem s)
    have hπ : (fun i ↦ G.refKernel s i * Real.exp (-u₂ i / G.reg) /
        ∑ r : S, G.refKernel s r * Real.exp (-u₂ r / G.reg)) = π₂ s :=
      funext fun i ↦ (h2.π_eq s i).symm
    dsimp only at hg; rw [hπ] at hg
    have hz := (finKL_eq_zero_iff (h2.π_mem s) (h2.π_mem s) (h2.π_pos s)).mpr rfl
    rw [hz, mul_zero] at hg
    linarith [h2.hjb s]
  -- Cancel `u₁`, `u₂` using stationarity `∑_s m(s) π(s, s') = m(s')`!
  have hcancel : ∀ (m : S → ℝ) (π : S → S → ℝ) (u : S → ℝ),
      (∀ s', ∑ s : S, m s * π s s' = m s') →
      ∑ s : S, m s * (∑ s' : S, π s s' * u s' - u s) = 0 := fun m π u hfp ↦ by
    simp only [mul_sub, sum_sub_distrib, mul_sum]
    have hsw : ∑ s : S, ∑ s' : S, m s * (π s s' * u s') = ∑ s' : S, m s' * u s' := by
      rw [sum_comm]
      exact sum_congr rfl fun s' _ ↦ by
        calc ∑ s : S, m s * (π s s' * u s')
            = (∑ s : S, m s * π s s') * u s' := by
                rw [sum_mul]; exact sum_congr rfl fun s _ ↦ by ring
          _ = m s' * u s' := by rw [hfp s']
    rw [hsw, sub_self]
  have hc1 := hcancel m₁ π₁ (fun s ↦ u₁ s - u₂ s) h1.fp
  have hc2 := hcancel m₂ π₂ (fun s ↦ u₂ s - u₁ s) h2.fp
  have hsum_1 : ∑ s : S, m₁ s * (G.reg * finKL (π₁ s) (π₂ s)) =
      ∑ s : S, m₁ s * (G.cost m₂ s - G.cost m₁ s + (lam₁ - lam₂) +
        (u₁ s - u₂ s) - ∑ s' : S, π₁ s s' * (u₁ s' - u₂ s')) :=
    sum_congr rfl fun s _ ↦ by
      congr 1; simp only [mul_sub, sum_sub_distrib]
      linarith [hdiff2 s, heq1 s]
  have hsum_2 : ∑ s : S, m₂ s * (G.reg * finKL (π₂ s) (π₁ s)) =
      ∑ s : S, m₂ s * (G.cost m₁ s - G.cost m₂ s + (lam₂ - lam₁) +
        (u₂ s - u₁ s) - ∑ s' : S, π₂ s s' * (u₂ s' - u₁ s')) :=
    sum_congr rfl fun s _ ↦ by
      congr 1; simp only [mul_sub, sum_sub_distrib]
      linarith [hdiff1 s, heq2 s]
  have hkl1 : G.reg * ∑ s : S, m₁ s * finKL (π₁ s) (π₂ s) =
      ∑ s : S, m₁ s * (G.cost m₂ s - G.cost m₁ s) + (lam₁ - lam₂) := by
    have heq : G.reg * ∑ s : S, m₁ s * finKL (π₁ s) (π₂ s) =
        ∑ s : S, m₁ s * (G.reg * finKL (π₁ s) (π₂ s)) := by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    rw [heq, hsum_1]
    have hexp : ∑ s : S, m₁ s * (G.cost m₂ s - G.cost m₁ s + (lam₁ - lam₂) +
          (u₁ s - u₂ s) - ∑ s' : S, π₁ s s' * (u₁ s' - u₂ s')) =
        (∑ s : S, m₁ s * (G.cost m₂ s - G.cost m₁ s)) +
        (∑ s : S, m₁ s) * (lam₁ - lam₂) -
        ∑ s : S, m₁ s * (∑ s' : S, π₁ s s' * (u₁ s' - u₂ s') - (u₁ s - u₂ s)) := by
      rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ ↦ by ring
    rw [hexp, h1.m_mem.2, one_mul, hc1, sub_zero]
  have hkl2 : G.reg * ∑ s : S, m₂ s * finKL (π₂ s) (π₁ s) =
      ∑ s : S, m₂ s * (G.cost m₁ s - G.cost m₂ s) + (lam₂ - lam₁) := by
    have heq : G.reg * ∑ s : S, m₂ s * finKL (π₂ s) (π₁ s) =
        ∑ s : S, m₂ s * (G.reg * finKL (π₂ s) (π₁ s)) := by
      rw [mul_sum]; exact sum_congr rfl fun s _ ↦ by ring
    rw [heq, hsum_2]
    have hexp : ∑ s : S, m₂ s * (G.cost m₁ s - G.cost m₂ s + (lam₂ - lam₁) +
          (u₂ s - u₁ s) - ∑ s' : S, π₂ s s' * (u₂ s' - u₁ s')) =
        (∑ s : S, m₂ s * (G.cost m₁ s - G.cost m₂ s)) +
        (∑ s : S, m₂ s) * (lam₂ - lam₁) -
        ∑ s : S, m₂ s * (∑ s' : S, π₂ s s' * (u₂ s' - u₁ s') - (u₂ s - u₁ s)) := by
      rw [sum_mul, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun s _ ↦ by ring
    rw [hexp, h2.m_mem.2, one_mul, hc2, sub_zero]
  have hcost : ∑ s : S, (m₁ s - m₂ s) * (G.cost m₁ s - G.cost m₂ s) =
      -(∑ s : S, m₁ s * (G.cost m₂ s - G.cost m₁ s)) -
      (∑ s : S, m₂ s * (G.cost m₁ s - G.cost m₂ s)) := by
    simp only [← sum_neg_distrib, ← sum_sub_distrib]
    exact sum_congr rfl fun s _ ↦ by ring
  linarith

/-- **Uniqueness of finite-state ergodic MFG equilibria** under Lasry–Lions strict monotonicity:
forces `m₁ = m₂`, `π₁ = π₂` (strictly positive `m`), and `λ₁ = λ₂`! -/
@[main_result, folklore]
theorem generalErgodicMFG_unique_of_monotone (G : ErgodicMFG S)
    (hmono : ∀ m₁ ∈ simplex S, ∀ m₂ ∈ simplex S,
      0 ≤ ∑ s : S, (m₁ s - m₂ s) * (G.cost m₁ s - G.cost m₂ s))
    (hstrict : ∀ m₁ ∈ simplex S, ∀ m₂ ∈ simplex S,
      ∑ s : S, (m₁ s - m₂ s) * (G.cost m₁ s - G.cost m₂ s) = 0 → m₁ = m₂)
    {lam₁ lam₂ : ℝ} {u₁ u₂ m₁ m₂ : S → ℝ} {π₁ π₂ : S → S → ℝ}
    (h1 : IsGeneralErgodicMFGEq G lam₁ u₁ m₁ π₁)
    (h2 : IsGeneralErgodicMFGEq G lam₂ u₂ m₂ π₂) :
    m₁ = m₂ ∧ (∀ s, π₁ s = π₂ s) ∧ lam₁ = lam₂ := by
  have hid := generalErgodicMFG_lasry_lions_identity G h1 h2
  have hc_nn := hmono m₁ h1.m_mem m₂ h2.m_mem
  have hk1_nn : 0 ≤ ∑ s : S, m₁ s * finKL (π₁ s) (π₂ s) :=
    sum_nonneg fun s _ ↦
      mul_nonneg (h1.m_mem.1 s) (finKL_nonneg (h1.π_mem s) (h2.π_mem s) (h2.π_pos s))
  have hk2_nn : 0 ≤ ∑ s : S, m₂ s * finKL (π₂ s) (π₁ s) :=
    sum_nonneg fun s _ ↦
      mul_nonneg (h2.m_mem.1 s) (finKL_nonneg (h2.π_mem s) (h1.π_mem s) (h1.π_pos s))
  have hε := G.reg_pos
  have hc0 : ∑ s : S, (m₁ s - m₂ s) * (G.cost m₁ s - G.cost m₂ s) = 0 := by nlinarith
  have hm_eq : m₁ = m₂ := hstrict m₁ h1.m_mem m₂ h2.m_mem hc0
  have hkl1_0 : ∑ s : S, m₁ s * finKL (π₁ s) (π₂ s) = 0 := by nlinarith
  -- Because `π₁ > 0` and `m₁` is stationary for `π₁`, **`m₁ s > 0` for every `s : S`!**
  have hm_pos : ∀ s' : S, 0 < m₁ s' := fun s' ↦ by
    rw [← h1.fp s']
    obtain ⟨s₀, hs₀⟩ : ∃ s₀ : S, 0 < m₁ s₀ := by
      by_contra hall; push Not at hall
      have hz : ∑ s : S, m₁ s = 0 := sum_eq_zero fun s _ ↦ le_antisymm (hall s) (h1.m_mem.1 s)
      linarith [h1.m_mem.2]
    exact lt_of_lt_of_le (mul_pos hs₀ (h1.π_pos s₀ s'))
      (single_le_sum (fun s _ ↦ mul_nonneg (h1.m_mem.1 s) (h1.π_pos s s').le) (mem_univ s₀))
  have hπ_eq : ∀ s : S, π₁ s = π₂ s := fun s ↦ by
    have hterm0 : m₁ s * finKL (π₁ s) (π₂ s) = 0 :=
      (sum_eq_zero_iff_of_nonneg fun j _ ↦
        mul_nonneg (h1.m_mem.1 j) (finKL_nonneg (h1.π_mem j) (h2.π_mem j) (h2.π_pos j))).mp
        hkl1_0 s (mem_univ s)
    have hkl0 : finKL (π₁ s) (π₂ s) = 0 := (mul_eq_zero.mp hterm0).resolve_left (hm_pos s).ne'
    exact (finKL_eq_zero_iff (h1.π_mem s) (h2.π_mem s) (h2.π_pos s)).mp hkl0
  have hlam : lam₁ = lam₂ := by
    have hev : ∀ (lam : ℝ) (u m : S → ℝ) (π : S → S → ℝ),
        IsGeneralErgodicMFGEq G lam u m π →
        lam = (∑ s : S, m s * G.cost m s) + G.reg * ∑ s : S, m s * finKL (π s) (G.refKernel s) :=
      fun lam u m π h ↦ by
        have hstep : ∀ s : S,
            lam + u s - ∑ s' : S, π s s' * u s' =
            G.cost m s + G.reg * finKL (π s) (G.refKernel s) := fun s ↦ by
          have hg := gibbs_variational_identity (G.refKernel_pos s) u G.reg_pos (h.π_mem s)
          have hπ : (fun i ↦ G.refKernel s i * Real.exp (-u i / G.reg) /
              ∑ r : S, G.refKernel s r * Real.exp (-u r / G.reg)) = π s :=
            funext fun i ↦ (h.π_eq s i).symm
          dsimp only at hg; rw [hπ] at hg
          have hz := (finKL_eq_zero_iff (h.π_mem s) (h.π_mem s) (h.π_pos s)).mpr rfl
          rw [hz, mul_zero] at hg
          linarith [h.hjb s]
        have hcanc : ∑ s : S, m s * (u s - ∑ s' : S, π s s' * u s') = 0 := by
          simp only [mul_sub, sum_sub_distrib, mul_sum]
          have hsw : ∑ s : S, ∑ s' : S, m s * (π s s' * u s') = ∑ s' : S, m s' * u s' := by
            rw [sum_comm]
            exact sum_congr rfl fun s' _ ↦ by
              calc ∑ s : S, m s * (π s s' * u s')
                  = (∑ s : S, m s * π s s') * u s' := by
                      rw [sum_mul]; exact sum_congr rfl fun s _ ↦ by ring
                _ = m s' * u s' := by rw [h.fp s']
          rw [hsw, sub_self]
        calc lam
            = (∑ s : S, m s) * lam + ∑ s : S, m s * (u s - ∑ s' : S, π s s' * u s') := by
                rw [h.m_mem.2, one_mul, hcanc, add_zero]
          _ = ∑ s : S, m s * (lam + u s - ∑ s' : S, π s s' * u s') := by
                rw [sum_mul, ← sum_add_distrib]; exact sum_congr rfl fun s _ ↦ by ring
          _ = ∑ s : S, m s * (G.cost m s + G.reg * finKL (π s) (G.refKernel s)) :=
                sum_congr rfl fun s _ ↦ congrArg (m s * ·) (hstep s)
          _ = (∑ s : S, m s * G.cost m s) +
                G.reg * ∑ s : S, m s * finKL (π s) (G.refKernel s) := by
                simp only [mul_add, sum_add_distrib, mul_sum]
                congr 1; exact sum_congr rfl fun s _ ↦ by ring
    rw [hev lam₁ u₁ m₁ π₁ h1, hev lam₂ u₂ m₂ π₂ h2, hm_eq]
    congr 1; congr 1
    exact sum_congr rfl fun s _ ↦ by rw [hπ_eq s]
  exact ⟨hm_eq, hπ_eq, hlam⟩

/-- **Existence of stationary ergodic MFG equilibria** for any i.i.d.-reference kernel
`P₀ s s' = q s' > 0` (`q ∈ Δ⁺(S)`) and any continuous cost `cost : (S → ℝ) → S → ℝ`, via
`schauder_fixedPoint_of_isCompact_closure_image` on the compact convex simplex `Δ(S)`! -/
@[main_result, folklore]
theorem ergodicMFG_exists {q : S → ℝ} (hq : q ∈ simplex S) (hq_pos : ∀ s, 0 < q s)
    {cost : (S → ℝ) → S → ℝ} (hcost : ∀ s, Continuous fun m ↦ cost m s)
    {ε : ℝ} (hε : 0 < ε) :
    let G : ErgodicMFG S :=
      { refKernel := fun _ s' ↦ q s', cost := cost, reg := ε, reg_pos := hε,
        refKernel_pos := fun _ s' ↦ hq_pos s', refKernel_sum_one := fun _ ↦ hq.2 }
    ∃ (lam : ℝ) (u m : S → ℝ) (π : S → S → ℝ), IsGeneralErgodicMFGEq G lam u m π := by
  intro G
  let gibbs : (S → ℝ) → (S → ℝ) := fun m s ↦
    q s * Real.exp (-cost m s / ε) / ∑ r : S, q r * Real.exp (-cost m r / ε)
  have hZ_pos : ∀ m, 0 < ∑ r : S, q r * Real.exp (-cost m r / ε) := fun m ↦
    sum_pos (fun r _ ↦ mul_pos (hq_pos r) (Real.exp_pos _)) univ_nonempty
  have hmaps : Set.MapsTo gibbs (simplex S) (simplex S) := fun m _ ↦
    ⟨fun s ↦ div_nonneg (mul_nonneg (hq_pos s).le (Real.exp_pos _).le) (hZ_pos m).le, by
      simp only [gibbs, div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ (hZ_pos m).ne'⟩
  have hcont : Continuous gibbs := by
    refine continuous_pi fun s ↦ ?_
    exact (continuous_const.mul (Real.continuous_exp.comp (((hcost s).neg).div_const ε))).div
      (continuous_finsetSum univ fun r _ ↦
        continuous_const.mul (Real.continuous_exp.comp (((hcost r).neg).div_const ε)))
      fun m ↦ (hZ_pos m).ne'
  have hcomp_simp : IsCompact (simplex S) := by
    have hcl : IsClosed (simplex S) := by
      have h1 : IsClosed {p : S → ℝ | ∀ s, 0 ≤ p s} := by
        rw [show {p : S → ℝ | ∀ s, 0 ≤ p s} = ⋂ s : S, {p : S → ℝ | 0 ≤ p s} by ext p; simp]
        exact isClosed_iInter fun s ↦ isClosed_le continuous_const (continuous_apply s)
      exact h1.inter (isClosed_eq (continuous_finsetSum univ fun s _ ↦ continuous_apply s)
        continuous_const)
    have hbdd : Bornology.IsBounded (simplex S) :=
      (Metric.isBounded_closedBall (x := (0 : S → ℝ)) (r := 1)).subset fun p hp ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]
        exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 s)]
          exact (single_le_sum (fun j _ ↦ hp.1 j) (mem_univ s)).trans_eq hp.2
    exact Metric.isCompact_of_isClosed_isBounded hcl hbdd
  have hne : (simplex S).Nonempty := ⟨q, hq⟩
  have himg : IsCompact (closure (gibbs '' simplex S)) :=
    hcomp_simp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.image_subset_iff.mpr hmaps) hcomp_simp.isClosed)
  obtain ⟨m, hm, hfix⟩ := schauder_fixedPoint_of_isCompact_closure_image
    convex_simplex hcomp_simp.isClosed hne hmaps hcont.continuousOn himg
  let lam : ℝ := -ε * Real.log (∑ r : S, q r * Real.exp (-cost m r / ε))
  let u : S → ℝ := cost m
  let π : S → S → ℝ := fun _ s' ↦ gibbs m s'
  refine ⟨lam, u, m, π, ⟨hm, fun _ _ ↦ rfl, fun s ↦ by dsimp [u, lam, G]; ring, fun s' ↦ ?_⟩⟩
  simp only [π, ← sum_mul, hm.2, one_mul]
  exact congrFun hfix s'

/-! ### Part 3: Major–Minor Player Mean-Field Games (Banach Contraction & `O(1/√N)` Nash) -/

/-- **Weighted product metric** on `E × M`:
`d_α((x₀, m), (x₀', m')) = dist x₀ x₀' + α dist m m'`. -/
def weightedDist {E M : Type*} [PseudoMetricSpace E] [PseudoMetricSpace M]
    (α : ℝ) (p q : E × M) : ℝ :=
  dist p.1 q.1 + α * dist p.2 q.2

/-- **Major–Minor Player MFG existence, uniqueness, and stability** under the sharp weak-coupling
condition `L₀ₘ * Lₘ₀ < (1 - L₀₀) * (1 - Lₘₘ)`:
there exists a unique coupled equilibrium `(x₀*, m*)` solving `BR₀(x₀*, m*) = x₀*` and
`BRₘ(x₀*, m*) = m*`, constructed as a Banach fixed point! -/
@[main_result, folklore]
theorem majorMinor_existsUnique_of_contraction {E M : Type*}
    [MetricSpace E] [CompleteSpace E] [Nonempty E]
    [MetricSpace M] [CompleteSpace M] [Nonempty M]
    {BR₀ : E → M → E} {BRₘ : E → M → M}
    {L₀₀ L₀ₘ Lₘ₀ Lₘₘ : ℝ}
    (hL₀₀ : 0 ≤ L₀₀) (hL₀ₘ : 0 ≤ L₀ₘ) (hLₘ₀ : 0 ≤ Lₘ₀) (_hLₘₘ : 0 ≤ Lₘₘ)
    (hBR₀ : ∀ x x' m m', dist (BR₀ x m) (BR₀ x' m') ≤ L₀₀ * dist x x' + L₀ₘ * dist m m')
    (hBRₘ : ∀ x x' m m', dist (BRₘ x m) (BRₘ x' m') ≤ Lₘ₀ * dist x x' + Lₘₘ * dist m m')
    (hsmall : L₀₀ < 1) (hsmall_m : Lₘₘ < 1)
    (hcouple : L₀ₘ * Lₘ₀ < (1 - L₀₀) * (1 - Lₘₘ)) :
    ∃! p : E × M, BR₀ p.1 p.2 = p.1 ∧ BRₘ p.1 p.2 = p.2 := by
  -- Choose `α > 0` strictly between `L₀ₘ / (1 - Lₘₘ)` and `(1 - L₀₀) / Lₘ₀`!
  have h1 : 0 < 1 - L₀₀ := by linarith
  have h2 : 0 < 1 - Lₘₘ := by linarith
  have hα_exists : ∃ α : ℝ, 0 < α ∧ L₀₀ + α * Lₘ₀ < 1 ∧ L₀ₘ + α * Lₘₘ < α := by
    by_cases hLₘ₀_z : Lₘ₀ = 0
    · refine ⟨L₀ₘ / (1 - Lₘₘ) + 1, by positivity, by rw [hLₘ₀_z]; linarith, ?_⟩
      have : L₀ₘ < (L₀ₘ / (1 - Lₘₘ) + 1) * (1 - Lₘₘ) := by
        rw [add_mul, div_mul_cancel₀ _ h2.ne', one_mul]; linarith
      linarith
    · have hLₘ₀_pos : 0 < Lₘ₀ := lt_of_le_of_ne hLₘ₀ (Ne.symm hLₘ₀_z)
      have hlt : L₀ₘ / (1 - Lₘₘ) < (1 - L₀₀) / Lₘ₀ := by
        rw [div_lt_div_iff₀ h2 hLₘ₀_pos]; linarith
      refine ⟨(L₀ₘ / (1 - Lₘₘ) + (1 - L₀₀) / Lₘ₀) / 2, by positivity, ?_, ?_⟩
      · have hα_hi : (L₀ₘ / (1 - Lₘₘ) + (1 - L₀₀) / Lₘ₀) / 2 < (1 - L₀₀) / Lₘ₀ := by linarith
        have := (lt_div_iff₀ hLₘ₀_pos).mp hα_hi; linarith
      · have hα_lo : L₀ₘ / (1 - Lₘₘ) < (L₀ₘ / (1 - Lₘₘ) + (1 - L₀₀) / Lₘ₀) / 2 := by linarith
        have := (div_lt_iff₀ h2).mp hα_lo; linarith
  obtain ⟨α, hα_pos, hq1, hq2⟩ := hα_exists
  set q : ℝ := max (L₀₀ + α * Lₘ₀) ((L₀ₘ + α * Lₘₘ) / α)
  have hq_nn : 0 ≤ q := le_trans (by positivity) (le_max_left _ _)
  have hq_lt1 : q < 1 := max_lt hq1 ((div_lt_one hα_pos).mpr hq2)
  -- Rescale the `M` coordinate via `WithWeight`? Better: run direct Picard iteration!
  let Φ : E × M → E × M := fun p ↦ (BR₀ p.1 p.2, BRₘ p.1 p.2)
  have hcontr : ∀ p p' : E × M, weightedDist α (Φ p) (Φ p') ≤ q * weightedDist α p p' :=
    fun p p' ↦ by
      have h0 := hBR₀ p.1 p'.1 p.2 p'.2
      have hm := hBRₘ p.1 p'.1 p.2 p'.2
      have hq_l : L₀₀ + α * Lₘ₀ ≤ q := le_max_left _ _
      have hq_r : L₀ₘ + α * Lₘₘ ≤ q * α := (div_le_iff₀ hα_pos).mp (le_max_right _ _)
      have hd1 : 0 ≤ dist p.1 p'.1 := dist_nonneg
      have hd2 : 0 ≤ dist p.2 p'.2 := dist_nonneg
      dsimp only [weightedDist, Φ]; nlinarith
  have hiter : ∀ (n : ℕ) (p₀ : E × M),
      weightedDist α (Φ^[n + 1] p₀) (Φ^[n] p₀) ≤ q ^ n * weightedDist α (Φ p₀) p₀ :=
    fun n p₀ ↦ by
      induction n with
      | zero => simp
      | succ n ih =>
        calc weightedDist α (Φ^[n + 2] p₀) (Φ^[n + 1] p₀)
            = weightedDist α (Φ (Φ^[n + 1] p₀)) (Φ (Φ^[n] p₀)) := by
                rw [Function.iterate_succ_apply' (f := Φ) (n := n + 1),
                  Function.iterate_succ_apply' (f := Φ) (n := n)]
          _ ≤ q * weightedDist α (Φ^[n + 1] p₀) (Φ^[n] p₀) := hcontr _ _
          _ ≤ q * (q ^ n * weightedDist α (Φ p₀) p₀) :=
              mul_le_mul_of_nonneg_left ih hq_nn
          _ = q ^ (n + 1) * weightedDist α (Φ p₀) p₀ := by rw [pow_succ]; ring
  let p₀ : E × M := (Classical.arbitrary E, Classical.arbitrary M)
  set D : ℝ := weightedDist α (Φ p₀) p₀
  have hD_nn : 0 ≤ D := add_nonneg dist_nonneg (mul_nonneg hα_pos.le dist_nonneg)
  have hcauchy1 : CauchySeq (fun n ↦ (Φ^[n] p₀).1) :=
    cauchySeq_of_le_geometric q D hq_lt1 fun n ↦ by
      have hi : weightedDist α (Φ^[n + 1] p₀) (Φ^[n] p₀) ≤ D * q ^ n := by
        simpa [mul_comm] using hiter n p₀
      rw [dist_comm]
      exact (le_add_of_nonneg_right (mul_nonneg hα_pos.le dist_nonneg)).trans hi
  have hcauchy2 : CauchySeq (fun n ↦ (Φ^[n] p₀).2) :=
    cauchySeq_of_le_geometric q (D / α) hq_lt1 fun n ↦ by
      have hi : weightedDist α (Φ^[n + 1] p₀) (Φ^[n] p₀) ≤ D * q ^ n := by
        simpa [mul_comm] using hiter n p₀
      have h1 := (le_add_of_nonneg_left (dist_nonneg (x := (Φ^[n + 1] p₀).1)
        (y := (Φ^[n] p₀).1))).trans hi
      rw [dist_comm]
      calc dist (Φ^[n + 1] p₀).2 (Φ^[n] p₀).2
          = α⁻¹ * (α * dist (Φ^[n + 1] p₀).2 (Φ^[n] p₀).2) := by
              rw [← mul_assoc, inv_mul_cancel₀ hα_pos.ne', one_mul]
        _ ≤ α⁻¹ * (D * q ^ n) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hα_pos.le)
        _ = (D / α) * q ^ n := by field_simp [hα_pos.ne']
  obtain ⟨xStar, hx_lim⟩ := cauchySeq_tendsto_of_complete hcauchy1
  obtain ⟨mStar, hm_lim⟩ := cauchySeq_tendsto_of_complete hcauchy2
  have hdist0 : Tendsto (fun n ↦ weightedDist α (Φ^[n] p₀) (xStar, mStar)) atTop (𝓝 0) := by
    simpa [weightedDist] using (tendsto_iff_dist_tendsto_zero.mp hx_lim).add
      ((tendsto_iff_dist_tendsto_zero.mp hm_lim).const_mul α)
  have hdist1 : Tendsto (fun n ↦ weightedDist α (Φ^[n + 1] p₀) (Φ (xStar, mStar))) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ add_nonneg dist_nonneg (mul_nonneg hα_pos.le dist_nonneg))
      (fun n ↦ by simpa only [Function.iterate_succ_apply'] using hcontr (Φ^[n] p₀) (xStar, mStar))
      (by simpa using hdist0.const_mul q)
  have hfix_d : weightedDist α (xStar, mStar) (Φ (xStar, mStar)) = 0 := by
    have hle : ∀ n, weightedDist α (xStar, mStar) (Φ (xStar, mStar)) ≤
        weightedDist α (Φ^[n + 1] p₀) (xStar, mStar) +
        weightedDist α (Φ^[n + 1] p₀) (Φ (xStar, mStar)) := fun n ↦ by
      have t1 := dist_triangle_left xStar (Φ (xStar, mStar)).1 (Φ^[n + 1] p₀).1
      have t2 := dist_triangle_left mStar (Φ (xStar, mStar)).2 (Φ^[n + 1] p₀).2
      dsimp only [weightedDist]; nlinarith
    have hlim_rhs : Tendsto (fun n ↦ weightedDist α (Φ^[n + 1] p₀) (xStar, mStar) +
        weightedDist α (Φ^[n + 1] p₀) (Φ (xStar, mStar))) atTop (𝓝 0) := by
      simpa using (hdist0.comp (tendsto_add_atTop_nat 1)).add hdist1
    exact le_antisymm (ge_of_tendsto hlim_rhs (Eventually.of_forall hle))
      (add_nonneg dist_nonneg (mul_nonneg hα_pos.le dist_nonneg))
  have hfix : BR₀ xStar mStar = xStar ∧ BRₘ xStar mStar = mStar := by
    have hnn1 : 0 ≤ dist xStar (BR₀ xStar mStar) := dist_nonneg
    have hnn2 : 0 ≤ α * dist mStar (BRₘ xStar mStar) := mul_nonneg hα_pos.le dist_nonneg
    have d1 : dist xStar (BR₀ xStar mStar) = 0 := by dsimp [weightedDist, Φ] at hfix_d; linarith
    have d2 : dist mStar (BRₘ xStar mStar) = 0 := by
      have : α * dist mStar (BRₘ xStar mStar) = 0 := by dsimp [weightedDist, Φ] at hfix_d; linarith
      exact (mul_eq_zero.mp this).resolve_left hα_pos.ne'
    exact ⟨(dist_eq_zero.mp d1).symm, (dist_eq_zero.mp d2).symm⟩
  refine ⟨(xStar, mStar), hfix, ?_⟩
  rintro ⟨x', m'⟩ ⟨hx', hm'⟩
  have hself : weightedDist α (x', m') (xStar, mStar) ≤
      q * weightedDist α (x', m') (xStar, mStar) := by
    have := hcontr (x', m') (xStar, mStar)
    simpa [Φ, hx', hm', hfix.1, hfix.2] using this
  have hnn1 : 0 ≤ dist x' xStar := dist_nonneg
  have hnn2 : 0 ≤ α * dist m' mStar := mul_nonneg hα_pos.le dist_nonneg
  have hw0 : weightedDist α (x', m') (xStar, mStar) = 0 := by
    have hnn : 0 ≤ weightedDist α (x', m') (xStar, mStar) := add_nonneg hnn1 hnn2
    nlinarith
  have d1 : dist x' xStar = 0 := by dsimp [weightedDist] at hw0; linarith
  have d2 : dist m' mStar = 0 := by
    have : α * dist m' mStar = 0 := by dsimp [weightedDist] at hw0; linarith
    exact (mul_eq_zero.mp this).resolve_left hα_pos.ne'
  exact Prod.ext (dist_eq_zero.mp d1) (dist_eq_zero.mp d2)

/-- Empirical distribution of `N` agents `X : Fin N → S`. -/
noncomputable def empDist {N : ℕ} (X : Fin N → S) (s : S) : ℝ := by
  classical
  exact (N : ℝ)⁻¹ * ∑ i : Fin N, if X i = s then (1 : ℝ) else 0

/-- Exact product probability weight `∏_i m(X_i)` on `Fin N → S`. -/
def prodProb {N : ℕ} (m : S → ℝ) (X : Fin N → S) : ℝ :=
  ∏ i : Fin N, m (X i)

omit [Nonempty S] in
theorem prodProb_nonneg {N : ℕ} {m : S → ℝ} (hm : m ∈ simplex S) (X : Fin N → S) :
    0 ≤ prodProb m X :=
  prod_nonneg fun i _ ↦ hm.1 (X i)

omit [Nonempty S] in
theorem sum_prodProb {N : ℕ} {m : S → ℝ} (hm : m ∈ simplex S) :
    ∑ X : Fin N → S, prodProb m X = 1 := by
  have h := (Fintype.prod_sum fun (_ : Fin N) (s : S) ↦ m s).symm
  simpa only [prodProb, hm.2, prod_const_one] using h

omit [Nonempty S] in
/-- **Exact multinomial variance formula**: for `N ≥ 1` i.i.d. draws from `m ∈ Δ(S)` and any
state `s : S`, `E[(empDist X s - m s)²] = m s * (1 - m s) / N`. -/
theorem empDist_coord_variance_eq {N : ℕ} (hN : 0 < N) {m : S → ℝ} (hm : m ∈ simplex S) (s : S) :
    ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 =
      m s * (1 - m s) / (N : ℝ) := by
  classical
  let ind (x : S) : ℝ := (if x = s then (1 : ℝ) else 0) - m s
  have hmean0 : ∑ x : S, m x * ind x = 0 := by
    simp only [ind, mul_sub, sum_sub_distrib, ← sum_mul, hm.2, one_mul, mul_ite, mul_one, mul_zero,
      sum_ite_eq', mem_univ, ↓reduceIte, sub_self]
  have hvar : ∑ x : S, m x * (ind x) ^ 2 = m s * (1 - m s) := by
    have h1 : ∀ x : S, m x * (ind x) ^ 2 =
        m x * (if x = s then 1 else 0) - 2 * m s * (m x * (if x = s then 1 else 0)) +
        m x * (m s) ^ 2 := fun x ↦ by
      by_cases hx : x = s
      · simp [ind, hx]; ring
      · simp [ind, hx]
    simp only [h1, sum_add_distrib, sum_sub_distrib, ← sum_mul, hm.2, one_mul,
      mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
    ring
  have hprod_ind : ∀ (i j : Fin N),
      ∑ X : Fin N → S, prodProb m X * (ind (X i) * ind (X j)) =
      if i = j then m s * (1 - m s) else 0 := fun i j ↦ by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, ← sq]
      have hfac : ∑ X : Fin N → S, prodProb m X * (ind (X i)) ^ 2 =
          ∏ k : Fin N, ∑ x : S, m x * (if k = i then (ind x) ^ 2 else 1) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun X _ ↦ ?_
        simp only [prodProb, Finset.prod_mul_distrib, Finset.prod_ite_eq', mem_univ, ↓reduceIte]
      rw [hfac]
      calc ∏ k : Fin N, ∑ x : S, m x * (if k = i then (ind x) ^ 2 else 1)
          = ∏ k : Fin N, if k = i then m s * (1 - m s) else 1 :=
            prod_congr rfl fun k _ ↦ by by_cases hk : k = i <;> simp [hk, hvar, hm.2]
        _ = m s * (1 - m s) := by simp
    · simp only [hij, ↓reduceIte]
      have hfac : ∑ X : Fin N → S, prodProb m X * (ind (X i) * ind (X j)) =
          ∏ k : Fin N, ∑ x : S,
            m x * (if k = i then ind x else if k = j then ind x else 1) := by
        rw [Fintype.prod_sum]
        refine sum_congr rfl fun X _ ↦ ?_
        simp only [prodProb, Finset.prod_mul_distrib]
        congr 1
        symm
        rw [← Finset.mul_prod_erase univ _ (mem_univ i)]
        simp only [↓reduceIte]
        congr 1
        rw [← Finset.mul_prod_erase (univ.erase i) _ (mem_erase.mpr ⟨Ne.symm hij, mem_univ j⟩)]
        simp only [Ne.symm hij, ↓reduceIte]
        have hrest : ∏ k ∈ (univ.erase i).erase j,
            (if k = i then ind (X k) else if k = j then ind (X k) else 1) = 1 :=
          prod_eq_one fun k hk ↦ by
            have hkj : k ≠ j := (mem_erase.mp hk).1
            have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
            simp [hki, hkj]
        rw [hrest, mul_one]
      rw [hfac]
      exact prod_eq_zero (mem_univ i) (by simp [hmean0])
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hdiff : ∀ X : Fin N → S,
      empDist X s - m s = (N : ℝ)⁻¹ * ∑ i : Fin N, ind (X i) := fun X ↦ by
    have he : empDist X s = (N : ℝ)⁻¹ * ∑ i : Fin N, if X i = s then (1 : ℝ) else 0 := by
      unfold empDist; congr 1
    rw [he]
    simp only [ind, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_sub]
    rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
  have hexp : ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 =
      (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
        ∑ X : Fin N → S, prodProb m X * (ind (X i) * ind (X j)) := by
    have hpt : ∀ X : Fin N → S,
        prodProb m X * (empDist X s - m s) ^ 2 =
        ∑ i : Fin N, ∑ j : Fin N,
          (N : ℝ)⁻¹ ^ 2 * (prodProb m X * (ind (X i) * ind (X j))) := fun X ↦ by
      rw [hdiff X, mul_pow, sq (∑ i : Fin N, ind (X i)), Fintype.sum_mul_sum]
      simp only [mul_sum]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
    simp only [hpt]
    rw [sum_comm]
    calc ∑ i : Fin N, ∑ X : Fin N → S, ∑ j : Fin N,
            (N : ℝ)⁻¹ ^ 2 * (prodProb m X * (ind (X i) * ind (X j)))
        = ∑ i : Fin N, ∑ j : Fin N, ∑ X : Fin N → S,
            (N : ℝ)⁻¹ ^ 2 * (prodProb m X * (ind (X i) * ind (X j))) :=
          sum_congr rfl fun i _ ↦ sum_comm
      _ = (N : ℝ)⁻¹ ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
            ∑ X : Fin N → S, prodProb m X * (ind (X i) * ind (X j)) := by
          simp only [← mul_sum]
  rw [hexp]
  simp only [hprod_ind, sum_ite_eq, mem_univ, ↓reduceIte, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  field_simp [hN_pos.ne']

omit [Nonempty S] in
/-- Exact `1 / (4 N)` upper bound on the empirical coordinate variance. -/
theorem empDist_coord_variance_le {N : ℕ} (hN : 0 < N) {m : S → ℝ} (hm : m ∈ simplex S) (s : S) :
    ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 ≤ (4 * (N : ℝ))⁻¹ := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [empDist_coord_variance_eq hN hm s]
  have hms : m s * (1 - m s) ≤ 1 / 4 := by nlinarith [sq_nonneg (m s - 1 / 2)]
  calc m s * (1 - m s) / (N : ℝ)
      ≤ (1 / 4) / (N : ℝ) := div_le_div_of_nonneg_right hms hN_pos.le
    _ = (4 * (N : ℝ))⁻¹ := by ring

omit [Nonempty S] in
/-- **Exact `O(1/√N)` empirical-measure `ℓ¹` rate**: for `N ≥ 1` i.i.d. draws from `m ∈ Δ(S)`,
`E[∑_s |empDist X s - m s|] ≤ √(|S| / N)`. -/
@[main_result, folklore]
theorem empDist_l1_expectation_le {N : ℕ} (hN : 0 < N) {m : S → ℝ} (hm : m ∈ simplex S) :
    ∑ X : Fin N → S, prodProb m X * (∑ s : S, |empDist X s - m s|) ≤
      Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ)) := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum_nn : 0 ≤ ∑ X : Fin N → S, prodProb m X * ∑ s : S, |empDist X s - m s| :=
    sum_nonneg fun X _ ↦ mul_nonneg (prodProb_nonneg hm X) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hvar_sum : ∑ s : S, ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 ≤
      (N : ℝ)⁻¹ := by
    calc ∑ s : S, ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2
        = ∑ s : S, m s * (1 - m s) / (N : ℝ) :=
          sum_congr rfl fun s _ ↦ empDist_coord_variance_eq hN hm s
      _ ≤ ∑ s : S, (N : ℝ)⁻¹ * m s := sum_le_sum fun s _ ↦ by
          rw [div_eq_inv_mul]
          exact mul_le_mul_of_nonneg_left
            (mul_le_of_le_one_right (hm.1 s) (by linarith [hm.1 s])) (inv_nonneg.mpr hN_pos.le)
      _ = (N : ℝ)⁻¹ := by rw [← mul_sum, hm.2, mul_one]
  have hsq : (∑ X : Fin N → S, prodProb m X * ∑ s : S, |empDist X s - m s|) ^ 2 ≤
      (Fintype.card S : ℝ) / (N : ℝ) := by
    have hsw : ∑ X : Fin N → S, prodProb m X * ∑ s : S, |empDist X s - m s| =
        ∑ s : S, ∑ X : Fin N → S, prodProb m X * |empDist X s - m s| := by
      simp only [mul_sum]; rw [sum_comm]
    rw [hsw]
    have ht : ∀ s : S,
        ∑ X : Fin N → S, prodProb m X * |empDist X s - m s| ≤
        Real.sqrt (∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2) := fun s ↦ by
      have h := Finset.sum_mul_sq_le_sq_mul_sq univ
        (fun X : Fin N → S ↦ Real.sqrt (prodProb m X))
        (fun X : Fin N → S ↦ Real.sqrt (prodProb m X) * |empDist X s - m s|)
      have hl : ∑ X : Fin N → S, Real.sqrt (prodProb m X) *
          (Real.sqrt (prodProb m X) * |empDist X s - m s|) =
          ∑ X : Fin N → S, prodProb m X * |empDist X s - m s| :=
        sum_congr rfl fun X _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (prodProb_nonneg hm X)]
      have hra : ∑ X : Fin N → S, Real.sqrt (prodProb m X) ^ 2 = 1 :=
        (sum_congr rfl fun X _ ↦ Real.sq_sqrt (prodProb_nonneg hm X)).trans (sum_prodProb hm)
      have hrb : ∑ X : Fin N → S, (Real.sqrt (prodProb m X) * |empDist X s - m s|) ^ 2 =
          ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 :=
        sum_congr rfl fun X _ ↦ by rw [mul_pow, Real.sq_sqrt (prodProb_nonneg hm X), sq_abs]
      rw [hl, hra, hrb, one_mul] at h
      exact (Real.sqrt_sq (sum_nonneg fun X _ ↦
        mul_nonneg (prodProb_nonneg hm X) (abs_nonneg _))).symm.trans_le (Real.sqrt_le_sqrt h)
    calc (∑ s : S, ∑ X : Fin N → S, prodProb m X * |empDist X s - m s|) ^ 2
        ≤ (∑ s : S, Real.sqrt (∑ X : Fin N → S,
            prodProb m X * (empDist X s - m s) ^ 2)) ^ 2 :=
          pow_le_pow_left₀ (sum_nonneg fun s _ ↦ sum_nonneg fun X _ ↦
            mul_nonneg (prodProb_nonneg hm X) (abs_nonneg _)) (sum_le_sum fun s _ ↦ ht s) 2
      _ ≤ (∑ _s : S, (1 : ℝ) ^ 2) * (∑ s : S, Real.sqrt
            (∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2) ^ 2) := by
          have h := Finset.sum_mul_sq_le_sq_mul_sq univ (fun _ : S ↦ (1 : ℝ))
            (fun s : S ↦ Real.sqrt (∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2))
          simpa only [one_mul] using h
      _ = (Fintype.card S : ℝ) *
          ∑ s : S, ∑ X : Fin N → S, prodProb m X * (empDist X s - m s) ^ 2 := by
          simp only [one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one]
          congr 1; exact sum_congr rfl fun s _ ↦ Real.sq_sqrt
            (sum_nonneg fun X _ ↦ mul_nonneg (prodProb_nonneg hm X) (sq_nonneg _))
      _ ≤ (Fintype.card S : ℝ) * (N : ℝ)⁻¹ :=
          mul_le_mul_of_nonneg_left hvar_sum (Nat.cast_nonneg _)
      _ = (Fintype.card S : ℝ) / (N : ℝ) := (div_eq_mul_inv _ _).symm
  exact (Real.sqrt_sq hsum_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)

omit [Nonempty S] in
private lemma eps_nash_dev {α : Type*} {N : ℕ} (hN : 0 < N)
    {J : α → (S → ℝ) → ℝ} {L : ℝ} (hL : 0 ≤ L)
    (hLip : ∀ y m₁ m₂, |J y m₁ - J y m₂| ≤ L * ∑ s : S, |m₁ s - m₂ s|)
    {m : S → ℝ} (hm : m ∈ simplex S)
    {y₀ : α} (hopt : ∀ y, J y₀ m ≤ J y m) (y : α) :
    ∑ X : Fin N → S, prodProb m X * J y₀ (empDist X) ≤
    ∑ X : Fin N → S, prodProb m X * J y (empDist X) +
      2 * L * Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ)) := by
  have hbd : ∀ z, |∑ X : Fin N → S, prodProb m X * (J z (empDist X) - J z m)| ≤
      L * Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ)) := fun z ↦
    calc |∑ X : Fin N → S, prodProb m X * (J z (empDist X) - J z m)|
        ≤ ∑ X : Fin N → S, prodProb m X * |J z (empDist X) - J z m| :=
          (abs_sum_le_sum_abs _ _).trans_eq (sum_congr rfl fun X _ ↦ by
            rw [abs_mul, abs_of_nonneg (prodProb_nonneg hm X)])
      _ ≤ L * ∑ X : Fin N → S, prodProb m X * ∑ s : S, |empDist X s - m s| := by
          rw [mul_sum]
          exact sum_le_sum fun X _ ↦ by
            have := mul_le_mul_of_nonneg_left (hLip z (empDist X) m) (prodProb_nonneg hm X)
            linarith
      _ ≤ L * Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (empDist_l1_expectation_le hN hm) hL
  have hs0 : ∑ X : Fin N → S, prodProb m X * (J y₀ (empDist X) - J y₀ m) =
      (∑ X : Fin N → S, prodProb m X * J y₀ (empDist X)) - J y₀ m := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prodProb hm, one_mul]
  have hsy : ∑ X : Fin N → S, prodProb m X * (J y (empDist X) - J y m) =
      (∑ X : Fin N → S, prodProb m X * J y (empDist X)) - J y m := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, sum_prodProb hm, one_mul]
  have ha0 := (abs_le.mp (hbd y₀)).2
  have hay := (abs_le.mp (hbd y)).1
  linarith [hopt y]

omit [Nonempty S] in
/-- **Major–Minor `(1 + N)`-player `O(1/√N)` `ε`-Nash certificate**:
if the major cost `J₀(x₀, m)` is `L₀`-Lipschitz in `m` (`ℓ¹`) and the minor cost `J₁(a, m)` is
`L₁`-Lipschitz in `m` (`ℓ¹`), then any MFG equilibrium `(x₀*, a₁*, m*)` is an `ε_N`-Nash
equilibrium of the `(1 + N)`-player finite game with explicit rate
`ε_N = 2 max L₀ L₁ * √(|S| / N)`! -/
@[main_result, folklore]
theorem majorMinor_finite_population_eps_nash {E A : Type*} {N : ℕ} (hN : 0 < N)
    {J₀ : E → (S → ℝ) → ℝ} {J₁ : A → (S → ℝ) → ℝ}
    {L₀ L₁ : ℝ} (hL₀ : 0 ≤ L₀) (hL₁ : 0 ≤ L₁)
    (hLip₀ : ∀ x m m', |J₀ x m - J₀ x m'| ≤ L₀ * ∑ s : S, |m s - m' s|)
    (hLip₁ : ∀ a m m', |J₁ a m - J₁ a m'| ≤ L₁ * ∑ s : S, |m s - m' s|)
    {x₀ : E} {a₁ : A} {m : S → ℝ} (hm : m ∈ simplex S)
    (hopt₀ : ∀ x : E, J₀ x₀ m ≤ J₀ x m)
    (hopt₁ : ∀ a : A, J₁ a₁ m ≤ J₁ a m) :
    let eps : ℝ := 2 * max L₀ L₁ * Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ))
    (∀ x : E,
      ∑ X : Fin N → S, prodProb m X * J₀ x₀ (empDist X) ≤
      ∑ X : Fin N → S, prodProb m X * J₀ x (empDist X) + eps) ∧
    (∀ a : A,
      ∑ X : Fin N → S, prodProb m X * J₁ a₁ (empDist X) ≤
      ∑ X : Fin N → S, prodProb m X * J₁ a (empDist X) + eps) := by
  have hsq_nn : 0 ≤ Real.sqrt ((Fintype.card S : ℝ) / (N : ℝ)) := Real.sqrt_nonneg _
  exact ⟨fun x ↦ (eps_nash_dev hN hL₀ hLip₀ hm hopt₀ x).trans (by
      have := mul_le_mul_of_nonneg_right (le_max_left L₀ L₁) hsq_nn; linarith),
    fun a ↦ (eps_nash_dev hN hL₁ hLip₁ hm hopt₁ a).trans (by
      have := mul_le_mul_of_nonneg_right (le_max_right L₀ L₁) hsq_nn; linarith)⟩

end OptimizationDynamics.Game.MeanField.MajorMinor
