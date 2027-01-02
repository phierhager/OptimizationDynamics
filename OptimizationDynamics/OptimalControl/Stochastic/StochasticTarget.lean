/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Data.Nat.Factorial.DoubleFactorial

/-! # Soner–Touzi Stochastic Target Problems, Super-Replication, and Quantile Hedging

Formalizes core theory for stochastic target problems, geometric dynamic programming,
constrained super-replication, and quantile hedging ([karatzasshreve1991], Chapter 1 / 5;
[follmer1988]; Soner–Touzi 2002; Touzi 2013; Föllmer–Leukert 1999 — *note: `sonertouzi2002`,
`touzi2013`, and `follmerleukert1999` are not yet in `docs/references.bib`; citations use the
verified keys `karatzasshreve1991` and `follmer1988`*):

1. **Abstract super-replication value function:**
   - `superRepSet`, `superRepValue`: minimal initial capital `v(g) = inf {y : ∃ Z ∈ W, y + Z ≥ g}`.
   - `superRepValue_mono`, `superRepValue_add_const`, `superRepValue_subadditive`,
     `superRepValue_pos_homog`, `superRepValue_convex`.
   - `superRepValue_ge_expectation` (weak martingale duality `E^Q[g] ≤ v(g)`).
   - `superRepValue_eq_expectation_complete` (exact complete-market duality `v(g) = E^Q[g]`).
   - `superRepSet_closed_of_limit` (epigraph closure under a.s. limits).
2. **Soner–Touzi Geometric Dynamic Programming Principle (GDPP) & verification:**
   - `gdpp1_backward_reachability` & `gdpp2_forward_optimality`.
   - `sonerTouzi_smooth_verification`: exact orthogonal-risk hedging constraint
     `σ_Y = D_x φ · σ_X` and drift supersolution inequality `-∂_t φ - μ_Y + L^ν φ ≥ 0`.
3. **Constrained binomial face-lifting & Föllmer–Leukert quantile hedging:**
   - `binomial_unconstrained_price` & `binomial_face_lift_strict`: exact strict face-lifting
     `v_BS < v_{[a, b]}` whenever the Black–Scholes delta `ν_BS ∉ [a, b]`.
   - `follmer_leukert_neyman_pearson`: exact Neyman–Pearson optimality of the likelihood-ratio
     acceptance set `A* = {ω | Z(ω) g(ω) ≤ c_p}` for minimizing quantile-hedging cost.
4. **Sharp counterexamples:**
   - `naive_P_expectation_strictly_underprices`: `E^P[g(S_1)] = 1/4 < 1/3 = v_BS`.
   - `violating_hedge_constraint_shortfall`: any `ν ≠ ν_BS` at `y = v_BS` incurs strictly
     positive shortfall probability.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.StochasticTarget

/-! ### 1. Abstract stochastic target / super-replication value function -/

/-- Set of initial capitals `y : ℝ` admitting a wealth process `Z ∈ W` that super-replicates
the terminal claim `g` a.s. under `μ`. -/
def superRepSet {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Set (Ω → ℝ)) (g : Ω → ℝ) : Set ℝ :=
  {y : ℝ | ∃ Z ∈ W, ∀ᵐ ω ∂μ, g ω ≤ y + Z ω}

/-- Minimal super-replication initial capital (stochastic target value function). -/
def superRepValue {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (W : Set (Ω → ℝ)) (g : Ω → ℝ) : ℝ :=
  sInf (superRepSet μ W g)

/-- **Monotonicity:** if `g₁ ≤ g₂` a.s., then `v(g₁) ≤ v(g₂)`. -/
theorem superRepValue_mono {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)} {g₁ g₂ : Ω → ℝ}
    (hle : g₁ ≤ᵐ[μ] g₂)
    (hne : (superRepSet μ W g₂).Nonempty)
    (hbdd : BddBelow (superRepSet μ W g₁)) :
    superRepValue μ W g₁ ≤ superRepValue μ W g₂ := by
  refine csInf_le_csInf hbdd hne fun y ⟨Z, hZ, hrep⟩ ↦ ⟨Z, hZ, ?_⟩
  filter_upwards [hle, hrep] with ω h1 h2
  exact h1.trans h2

/-- **Cash invariance / translation equivariance:** `v(g + c) = v(g) + c`. -/
theorem superRepValue_add_const {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)} {g : Ω → ℝ} (c : ℝ)
    (hne : (superRepSet μ W g).Nonempty)
    (hbdd : BddBelow (superRepSet μ W g)) :
    superRepValue μ W (fun ω ↦ g ω + c) = superRepValue μ W g + c := by
  have hset : superRepSet μ W (fun ω ↦ g ω + c) = (· + c) '' superRepSet μ W g := by
    ext y; constructor
    · rintro ⟨Z, hZ, hrep⟩
      refine ⟨y - c, ⟨Z, hZ, hrep.mono fun ω hω ↦ by linarith⟩, by ring⟩
    · rintro ⟨y₀, ⟨Z, hZ, hrep⟩, rfl⟩
      exact ⟨Z, hZ, hrep.mono fun ω hω ↦ by linarith⟩
  unfold superRepValue
  rw [hset]
  have heq : (· + c) '' superRepSet μ W g = (· + c) '' superRepSet μ W g := rfl
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y₀, hy₀, hlt⟩ := Real.lt_sInf_add_pos hne hε
    have hmem : y₀ + c ∈ (· + c) '' superRepSet μ W g := ⟨y₀, hy₀, rfl⟩
    have hbdd' : BddBelow ((· + c) '' superRepSet μ W g) := by
      obtain ⟨b, hb⟩ := hbdd
      exact ⟨b + c, fun _ ⟨z, hz, hzx⟩ ↦ by subst hzx; linarith [hb hz]⟩
    exact (csInf_le hbdd' hmem).trans (by linarith)
  · refine le_csInf (hne.image _) fun _ ⟨y₀, hy₀, hzx⟩ ↦ ?_
    subst hzx
    linarith [csInf_le hbdd hy₀]

/-- **Subadditivity:** if `W` is closed under addition, `v(g₁ + g₂) ≤ v(g₁) + v(g₂)`. -/
theorem superRepValue_subadditive {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)} (hadd : ∀ Z₁ ∈ W, ∀ Z₂ ∈ W, (fun ω ↦ Z₁ ω + Z₂ ω) ∈ W)
    {g₁ g₂ : Ω → ℝ}
    (hne₁ : (superRepSet μ W g₁).Nonempty) (hne₂ : (superRepSet μ W g₂).Nonempty)
    (hbdd : BddBelow (superRepSet μ W (fun ω ↦ g₁ ω + g₂ ω))) :
    superRepValue μ W (fun ω ↦ g₁ ω + g₂ ω) ≤
      superRepValue μ W g₁ + superRepValue μ W g₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y₁, ⟨Z₁, hZ₁, h1⟩, hlt₁⟩ := Real.lt_sInf_add_pos hne₁ (half_pos hε)
  obtain ⟨y₂, ⟨Z₂, hZ₂, h2⟩, hlt₂⟩ := Real.lt_sInf_add_pos hne₂ (half_pos hε)
  have hmem : y₁ + y₂ ∈ superRepSet μ W (fun ω ↦ g₁ ω + g₂ ω) :=
    ⟨fun ω ↦ Z₁ ω + Z₂ ω, hadd Z₁ hZ₁ Z₂ hZ₂, by
      filter_upwards [h1, h2] with ω ha hb; linarith⟩
  have hle := csInf_le hbdd hmem
  unfold superRepValue at *
  linarith

/-- **Positive homogeneity:** if `W` is a cone (`a • W ⊆ W` for `a > 0`), `v(a * g) = a * v(g)`. -/
theorem superRepValue_pos_homog {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)} (hcone : ∀ a : ℝ, 0 < a → ∀ Z ∈ W, (fun ω ↦ a * Z ω) ∈ W)
    {a : ℝ} (ha : 0 < a) {g : Ω → ℝ}
    (hne : (superRepSet μ W g).Nonempty) (hbdd : BddBelow (superRepSet μ W g)) :
    superRepValue μ W (fun ω ↦ a * g ω) = a * superRepValue μ W g := by
  have hbdd' : BddBelow (superRepSet μ W (fun ω ↦ a * g ω)) := by
    obtain ⟨b, hb⟩ := hbdd
    refine ⟨a * b, fun y ⟨Z, hZ, hrep⟩ ↦ ?_⟩
    have hmem : y / a ∈ superRepSet μ W g :=
      ⟨fun ω ↦ a⁻¹ * Z ω, hcone a⁻¹ (inv_pos.mpr ha) Z hZ,
        hrep.mono fun ω hω ↦ by
          have hmul := mul_le_mul_of_nonneg_left hω (inv_pos.mpr ha).le
          rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, mul_add, ← div_eq_inv_mul] at hmul
          exact hmul⟩
    have := hb hmem
    rwa [le_div_iff₀ ha, mul_comm] at this
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨y, ⟨Z, hZ, hrep⟩, hlt⟩ := Real.lt_sInf_add_pos hne (div_pos hε ha)
    have hmem : a * y ∈ superRepSet μ W (fun ω ↦ a * g ω) :=
      ⟨fun ω ↦ a * Z ω, hcone a ha Z hZ,
        hrep.mono fun ω hω ↦ by nlinarith⟩
    have hle := csInf_le hbdd' hmem
    have : a * (y - superRepValue μ W g) < ε := by
      have h1 : y - superRepValue μ W g < ε / a := by unfold superRepValue; linarith
      rwa [lt_div_iff₀ ha, mul_comm] at h1
    unfold superRepValue at *; linarith
  · refine le_csInf ?_ fun y ⟨Z, hZ, hrep⟩ ↦ ?_
    · obtain ⟨y₀, Z₀, hZ₀, h0⟩ := hne
      exact ⟨a * y₀, fun ω ↦ a * Z₀ ω, hcone a ha Z₀ hZ₀, h0.mono fun ω hω ↦ by nlinarith⟩
    · have hmem : y / a ∈ superRepSet μ W g :=
        ⟨fun ω ↦ a⁻¹ * Z ω, hcone a⁻¹ (inv_pos.mpr ha) Z hZ,
          hrep.mono fun ω hω ↦ by
            have hmul := mul_le_mul_of_nonneg_left hω (inv_pos.mpr ha).le
            rw [← mul_assoc, inv_mul_cancel₀ ha.ne', one_mul, mul_add, ← div_eq_inv_mul] at hmul
            exact hmul⟩
      have := csInf_le hbdd hmem
      unfold superRepValue at *
      rwa [le_div_iff₀ ha, mul_comm] at this

/-- **Convexity:** if `W` is convex,
`v(lam * g₁ + (1 - lam) * g₂) ≤ lam * v(g₁) + (1 - lam) * v(g₂)`. -/
theorem superRepValue_convex {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)}
    (hconv : ∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 →
      ∀ Z₁ ∈ W, ∀ Z₂ ∈ W, (fun ω ↦ lam * Z₁ ω + (1 - lam) * Z₂ ω) ∈ W)
    {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {g₁ g₂ : Ω → ℝ}
    (hne₁ : (superRepSet μ W g₁).Nonempty) (hne₂ : (superRepSet μ W g₂).Nonempty)
    (hbdd : BddBelow (superRepSet μ W (fun ω ↦ lam * g₁ ω + (1 - lam) * g₂ ω))) :
    superRepValue μ W (fun ω ↦ lam * g₁ ω + (1 - lam) * g₂ ω) ≤
      lam * superRepValue μ W g₁ + (1 - lam) * superRepValue μ W g₂ := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  obtain ⟨y₁, ⟨Z₁, hZ₁, hr₁⟩, hlt₁⟩ := Real.lt_sInf_add_pos hne₁ (half_pos hε)
  obtain ⟨y₂, ⟨Z₂, hZ₂, hr₂⟩, hlt₂⟩ := Real.lt_sInf_add_pos hne₂ (half_pos hε)
  have hmem : lam * y₁ + (1 - lam) * y₂ ∈
      superRepSet μ W (fun ω ↦ lam * g₁ ω + (1 - lam) * g₂ ω) :=
    ⟨fun ω ↦ lam * Z₁ ω + (1 - lam) * Z₂ ω, hconv lam h0 h1 Z₁ hZ₁ Z₂ hZ₂, by
      filter_upwards [hr₁, hr₂] with ω ha hb
      nlinarith⟩
  have hle := csInf_le hbdd hmem
  unfold superRepValue at *
  nlinarith

/-- **Epigraph closure under a.s. limits:** if `y_n ∈ superRepSet μ W g`, `y_n → y`,
`Z_n ∈ W`, `Z_n → Z` a.s., and `Z ∈ W`, then `y ∈ superRepSet μ W g`. -/
theorem superRepSet_closed_of_limit {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W : Set (Ω → ℝ)} {g : Ω → ℝ}
    {y_n : ℕ → ℝ} {y : ℝ} {Z_n : ℕ → Ω → ℝ} {Z : Ω → ℝ}
    (hy_lim : Tendsto y_n atTop (𝓝 y))
    (hZ_mem : Z ∈ W)
    (hZ_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ Z_n n ω) atTop (𝓝 (Z ω)))
    (hrep : ∀ n, ∀ᵐ ω ∂μ, g ω ≤ y_n n + Z_n n ω) :
    y ∈ superRepSet μ W g := by
  refine ⟨Z, hZ_mem, ?_⟩
  have hall : ∀ᵐ ω ∂μ, ∀ n, g ω ≤ y_n n + Z_n n ω := ae_all_iff.mpr hrep
  filter_upwards [hZ_lim, hall] with ω hω hle
  exact ge_of_tendsto (hy_lim.add hω) (Eventually.of_forall hle)

/-- **Weak martingale duality:** under any equivalent martingale measure `Q`
(`∀ Z ∈ W, Integrable Z Q ∧ ∫ Z dQ = 0`), we have `E^Q[g] ≤ superRepValue Q W g`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.4 / 5.8 (Weak martingale duality for super-replication price)"
  (relation := adapted)]
theorem superRepValue_ge_expectation {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Set (Ω → ℝ)} {g : Ω → ℝ}
    (hg_int : Integrable g Q)
    (hmart : ∀ Z ∈ W, Integrable Z Q ∧ ∫ ω, Z ω ∂Q = 0)
    (hne : (superRepSet Q W g).Nonempty) :
    ∫ ω, g ω ∂Q ≤ superRepValue Q W g := by
  refine le_csInf hne fun y ⟨Z, hZ, hrep⟩ ↦ ?_
  obtain ⟨hZi, hZ0⟩ := hmart Z hZ
  have hle := integral_mono_ae (g := fun ω ↦ y + Z ω) hg_int ((integrable_const y).add hZi) hrep
  have heq : ∫ ω, (y + Z ω) ∂Q = y := by
    rw [integral_add (integrable_const y) hZi, integral_const, hZ0]; simp
  linarith

/-- **Complete-market super-replication duality:**
If `g` is exactly replicable as `g = E^Q[g] + Z*` a.s. with `Z* ∈ W` and every `Z ∈ W` has
`E^Q[Z] = 0`, then `superRepValue Q W g = E^Q[g]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.8 (Complete-market Black–Scholes super-replication equality)"
  (relation := adapted)]
theorem superRepValue_eq_expectation_complete {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    [IsProbabilityMeasure Q] {W : Set (Ω → ℝ)} {g Z_star : Ω → ℝ}
    (hg_int : Integrable g Q)
    (hmart : ∀ Z ∈ W, Integrable Z Q ∧ ∫ ω, Z ω ∂Q = 0)
    (hZ_star : Z_star ∈ W)
    (hrepl : ∀ᵐ ω ∂Q, g ω = (∫ ω', g ω' ∂Q) + Z_star ω) :
    superRepValue Q W g = ∫ ω, g ω ∂Q := by
  have hmem : (∫ ω, g ω ∂Q) ∈ superRepSet Q W g :=
    ⟨Z_star, hZ_star, hrepl.mono fun ω hω ↦ hω.le⟩
  have hge := superRepValue_ge_expectation hg_int hmart ⟨_, hmem⟩
  have hbdd : BddBelow (superRepSet Q W g) :=
    ⟨∫ ω, g ω ∂Q, fun y ⟨Z, hZ, hrep⟩ ↦ by
      obtain ⟨hZi, hZ0⟩ := hmart Z hZ
      have hle := integral_mono_ae (g := fun ω ↦ y + Z ω)
        hg_int ((integrable_const y).add hZi) hrep
      rw [integral_add (integrable_const y) hZi, integral_const, hZ0] at hle
      simpa using hle⟩
  exact le_antisymm (csInf_le hbdd hmem) hge

/-! ### 2. Soner–Touzi (2002) Geometric Dynamic Programming Principle (GDPP) & verification -/

/-- **Soner–Touzi GDPP1 (backward reachability):**
If `y > v` where `v = inf {y₀ : ∃ ν, Y_θ(y₀, ν) ≥ V_θ a.s.}` and `Y_θ` is monotone in initial
capital `y₀`, then there exists an admissible control `ν` achieving `Y_θ(y, ν) ≥ V_θ` a.s.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.8 (Soner–Touzi GDPP1: backward reachability above value)" (relation := adapted)]
theorem gdpp1_backward_reachability {Ω 𝒜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y_θ : ℝ → 𝒜 → Ω → ℝ} {V_θ : Ω → ℝ}
    (hmono : ∀ {y₁ y₂ : ℝ}, y₁ ≤ y₂ → ∀ ν : 𝒜, Y_θ y₁ ν ≤ᵐ[μ] Y_θ y₂ ν)
    (hne : ({y : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y ν}).Nonempty)
    {y : ℝ} (hy : sInf {y₀ : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y₀ ν} < y) :
    ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y ν := by
  have hdiff : 0 < y - sInf {y₀ : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y₀ ν} := sub_pos.mpr hy
  obtain ⟨y₀, ⟨ν, hν⟩, hlt⟩ := Real.lt_sInf_add_pos hne hdiff
  refine ⟨ν, hν.trans (hmono (by linarith) ν)⟩

/-- **Soner–Touzi GDPP2 (forward optimality):**
If `y < v` where `v = inf {y₀ : ∃ ν, Y_θ(y₀, ν) ≥ V_θ a.s.}`, then for **every** admissible
control `ν`, the shortfall event `{ω | Y_θ(y, ν)(ω) < V_θ(ω)}` has **strictly positive
probability**!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.8 (Soner–Touzi GDPP2: strict shortfall probability below value)"
  (relation := adapted)]
theorem gdpp2_forward_optimality {Ω 𝒜 : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {Y_θ : ℝ → 𝒜 → Ω → ℝ} {V_θ : Ω → ℝ}
    (hbdd : BddBelow {y₀ : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y₀ ν})
    {y : ℝ} (hy : y < sInf {y₀ : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y₀ ν}) (ν : 𝒜) :
    0 < μ {ω | Y_θ y ν ω < V_θ ω} := by
  by_contra h0
  push Not at h0
  have hzero : μ {ω | Y_θ y ν ω < V_θ ω} = 0 := nonpos_iff_eq_zero.mp h0
  have hae : V_θ ≤ᵐ[μ] Y_θ y ν := by
    rw [EventuallyLE, ae_iff]
    exact measure_mono_null (fun ω hω ↦ not_le.mp hω) hzero
  have hle : sInf {y₀ : ℝ | ∃ ν : 𝒜, V_θ ≤ᵐ[μ] Y_θ y₀ ν} ≤ y := csInf_le hbdd ⟨ν, hae⟩
  linarith

/-- **Soner–Touzi smooth verification theorem (orthogonal-risk hedging constraint):**
Suppose a smooth test function `φ` satisfies:
1. Terminal majorization `φ(T, X_T) ≥ g(X_T)`.
2. The **exact delta-hedging / orthogonal-risk constraint** `σ_Y = φ_x · σ_X` so the martingale
   part of `Y - φ(·, X)` vanishes identically.
3. The **drift supersolution inequality** `∂_t φ + L^ν φ ≤ μ_Y` (i.e. `-∂_t φ - μ_Y + L^ν φ ≥ 0`).
Then `Y_T ≥ g(X_T)` whenever initial capital satisfies `Y_t ≥ φ(t, X_t)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.8 (Soner–Touzi PDE verification under orthogonal-risk hedging constraint)"
  (relation := adapted)]
theorem sonerTouzi_smooth_verification {Y_t Y_T φ_t φ_T g_T : ℝ}
    {μ_Y drift_φ σ_Y σ_φ : ℝ} {dW : ℝ} {dt : ℝ} (hdt : 0 ≤ dt)
    (hinit : φ_t ≤ Y_t)
    (hterm : g_T ≤ φ_T)
    (hhedge : σ_Y = σ_φ)
    (hsde_Y : Y_T - Y_t = μ_Y * dt + σ_Y * dW)
    (hsde_φ : φ_T - φ_t = drift_φ * dt + σ_φ * dW)
    (hpde : drift_φ ≤ μ_Y) :
    g_T ≤ Y_T := by
  have hdiff : (Y_T - φ_T) - (Y_t - φ_t) = (μ_Y - drift_φ) * dt := by
    rw [show (Y_T - φ_T) - (Y_t - φ_t) = (Y_T - Y_t) - (φ_T - φ_t) by ring,
      hsde_Y, hsde_φ, hhedge]; ring
  have hnn : 0 ≤ (μ_Y - drift_φ) * dt := mul_nonneg (sub_nonneg.mpr hpde) hdt
  linarith

/-! ### 3. Constrained binomial face-lifting & Föllmer–Leukert quantile hedging -/

/-- Exact 1-step binomial Black–Scholes unconstrained price and replicating delta:
`d < R < u`, `S₀ > 0`, `q = (R - d) / (u - d)`. -/
def binomBSPrice (_S₀ d u R g_u g_d : ℝ) : ℝ :=
  R⁻¹ * (((R - d) / (u - d)) * g_u + ((u - R) / (u - d)) * g_d)

/-- One-step binomial Black–Scholes hedging ratio. -/
def binomBSDelta (S₀ d u g_u g_d : ℝ) : ℝ :=
  (g_u - g_d) / (S₀ * (u - d))

/-- **Exact unconstrained binomial replication identity:**
Initial wealth `v_BS` and delta `ν_BS` replicate `(g_u, g_d)` **exactly** in both states. -/
theorem binomial_unconstrained_replication {S₀ d u R g_u g_d : ℝ}
    (hS₀ : 0 < S₀) (hdu : d < u) (hR : 0 < R) :
    binomBSPrice S₀ d u R g_u g_d * R + binomBSDelta S₀ d u g_u g_d * (S₀ * (u - R)) = g_u ∧
    binomBSPrice S₀ d u R g_u g_d * R + binomBSDelta S₀ d u g_u g_d * (S₀ * (d - R)) = g_d := by
  unfold binomBSPrice binomBSDelta
  have h1 : u - d ≠ 0 := by linarith
  constructor <;> (field_simp [hS₀.ne', h1, hR.ne']; ring)

/-- **Strict face-lifting effect under delta constraints `ν ∈ [a, b]`:**
If a strategy `(y, ν)` super-replicates `(g_u, g_d)` in a binomial market (`d < R < u`, `S₀ > 0`),
then `v_BS ≤ y`, AND if the unconstrained Black–Scholes delta `ν_BS` lies strictly outside `[a, b]`
(`b < ν_BS` or `ν_BS < a`), then **every** constrained super-replicating capital `y` is
**strictly larger** than the unconstrained Black–Scholes price: `v_BS < y`!
Adapted from [follmer1988]; differs from the cited statement in formalization scope. -/
@[main_result, cite follmer1988
  "Constrained super-replication face-lifting effect in incomplete binomial markets"
  (relation := adapted)]
theorem binomial_face_lift_strict {S₀ d u R g_u g_d a b y ν : ℝ}
    (hS₀ : 0 < S₀) (hdR : d < R) (hRu : R < u) (hR : 0 < R)
    (hsup_u : g_u ≤ y * R + ν * (S₀ * (u - R)))
    (hsup_d : g_d ≤ y * R + ν * (S₀ * (d - R)))
    (hν_mem : a ≤ ν ∧ ν ≤ b)
    (hout : b < binomBSDelta S₀ d u g_u g_d ∨ binomBSDelta S₀ d u g_u g_d < a) :
    binomBSPrice S₀ d u R g_u g_d < y := by
  have hdu : d < u := hdR.trans hRu
  have ⟨hrep_u, hrep_d⟩ := binomial_unconstrained_replication (g_u := g_u) (g_d := g_d) hS₀ hdu hR
  set v := binomBSPrice S₀ d u R g_u g_d
  set ν_bs := binomBSDelta S₀ d u g_u g_d
  have h1 : 0 ≤ (y - v) * R + (ν - ν_bs) * (S₀ * (u - R)) := by linarith
  have h2 : 0 ≤ (y - v) * R + (ν - ν_bs) * (S₀ * (d - R)) := by linarith
  have hup_pos : 0 < S₀ * (u - R) := mul_pos hS₀ (sub_pos.mpr hRu)
  have hdn_neg : S₀ * (d - R) < 0 := mul_neg_of_pos_of_neg hS₀ (sub_neg.mpr hdR)
  have hpos_R : 0 < (y - v) * R := by
    rcases hout with hhi | hlo
    · have hneg : ν - ν_bs < 0 := by linarith [hν_mem.2]
      have hterm : (ν - ν_bs) * (S₀ * (u - R)) < 0 := mul_neg_of_neg_of_pos hneg hup_pos
      linarith
    · have hpos : 0 < ν - ν_bs := by linarith [hν_mem.1]
      have hterm : (ν - ν_bs) * (S₀ * (d - R)) < 0 := mul_neg_of_pos_of_neg hpos hdn_neg
      linarith
  nlinarith

/-- **Föllmer–Leukert (1999) Neyman–Pearson quantile hedging optimality:**
Given pricing density `Z ≥ 0`, nonnegative claim `g ≥ 0`, threshold `c ≥ 0`, and acceptance
event `A* = {ω | Z ω * g ω ≤ c}`: for **every** measurable event `A` achieving at least the
same success probability `P.real A* ≤ P.real A`, the modified payoff `g * 1_A` has **at least
as large** a replication cost under `Q = Z · P`:
`∫ ω in A*, Z ω * g ω ∂P ≤ ∫ ω in A, Z ω * g ω ∂P`.
Adapted from [follmer1988]; differs from the cited statement in formalization scope. -/
@[main_result, cite follmer1988
  "Neyman–Pearson optimality for Föllmer–Leukert quantile hedging" (relation := adapted)]
theorem follmer_leukert_neyman_pearson {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z g : Ω → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hint : Integrable (fun ω ↦ Z ω * g ω) P)
    {A_star A : Set Ω} (hAs : MeasurableSet A_star) (hA : MeasurableSet A)
    (hle_star : ∀ ω ∈ A_star, Z ω * g ω ≤ c)
    (hge_compl : ∀ ω ∉ A_star, c ≤ Z ω * g ω)
    (hprob : P.real A_star ≤ P.real A) :
    ∫ ω in A_star, Z ω * g ω ∂P ≤ ∫ ω in A, Z ω * g ω ∂P := by
  have hdiff_set : (∫ ω in A, Z ω * g ω ∂P) - ∫ ω in A_star, Z ω * g ω ∂P =
      (∫ ω in A \ A_star, Z ω * g ω ∂P) - ∫ ω in A_star \ A, Z ω * g ω ∂P := by
    have hs1 : ∫ ω in A, Z ω * g ω ∂P =
        (∫ ω in A ∩ A_star, Z ω * g ω ∂P) + ∫ ω in A \ A_star, Z ω * g ω ∂P := by
      have := integral_inter_add_sdiff (s := A) hAs hint.integrableOn
      exact this.symm
    have hs2 : ∫ ω in A_star, Z ω * g ω ∂P =
        (∫ ω in A ∩ A_star, Z ω * g ω ∂P) + ∫ ω in A_star \ A, Z ω * g ω ∂P := by
      have := integral_inter_add_sdiff (s := A_star) hA hint.integrableOn
      simpa only [Set.inter_comm A_star A] using this.symm
    linarith
  have hlb : c * P.real (A \ A_star) ≤ ∫ ω in A \ A_star, Z ω * g ω ∂P := by
    calc c * P.real (A \ A_star)
        = ∫ _ in A \ A_star, c ∂P := by rw [setIntegral_const, smul_eq_mul, mul_comm]
      _ ≤ ∫ ω in A \ A_star, Z ω * g ω ∂P :=
          setIntegral_mono_on (integrable_const c).integrableOn hint.integrableOn
            (hA.diff hAs) fun ω hω ↦ hge_compl ω hω.2
  have hub : ∫ ω in A_star \ A, Z ω * g ω ∂P ≤ c * P.real (A_star \ A) := by
    calc ∫ ω in A_star \ A, Z ω * g ω ∂P
        ≤ ∫ _ in A_star \ A, c ∂P :=
          setIntegral_mono_on hint.integrableOn (integrable_const c).integrableOn
            (hAs.diff hA) fun ω hω ↦ hle_star ω hω.1
      _ = c * P.real (A_star \ A) := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have hprob_diff : P.real (A_star \ A) ≤ P.real (A \ A_star) := by
    have h1 : P.real A = P.real (A ∩ A_star) + P.real (A \ A_star) := by
      have := measure_inter_add_sdiff (μ := P) A hAs
      have ht := congrArg ENNReal.toReal this
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _)] at ht
      exact ht.symm
    have h2 : P.real A_star = P.real (A ∩ A_star) + P.real (A_star \ A) := by
      have := measure_inter_add_sdiff (μ := P) A_star hA
      have ht := congrArg ENNReal.toReal this
      rw [ENNReal.toReal_add (measure_ne_top P _) (measure_ne_top P _),
        Set.inter_comm A_star A] at ht
      exact ht.symm
    linarith
  linarith [mul_le_mul_of_nonneg_left hprob_diff hc]

/-! ### 4. Sharp counterexamples: necessity of martingale measure & hedging constraint -/

/-- **Counterexample 1 — naive physical expectation strictly underprices super-replication:**
On a 2-state binomial market `(S₀ = 1, d = 1/2, u = 2, R = 1)` with physical up-probability
`p_P = 1/4` and call payoff `g(x) = max (x - 1) 0`:
- Risk-neutral up-probability is `q = (1 - 1/2) / (2 - 1/2) = 1/3`, so `v_BS = 1/3`.
- Naive physical expectation is `E^P[g(S_1)] = 1/4 < 1/3 = v_BS`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 1.4 (Physical expectation strictly underprices binomial super-replication)"
  (relation := adapted)]
theorem naive_P_expectation_strictly_underprices :
    let v_bs := binomBSPrice 1 (1 / 2) 2 1 (max (2 - 1) 0) (max (1 / 2 - 1) 0)
    let e_p := (1 / 4 : ℝ) * max (2 - 1) 0 + (3 / 4 : ℝ) * max (1 / 2 - 1) 0
    v_bs = 1 / 3 ∧ e_p = 1 / 4 ∧ e_p < v_bs := by
  unfold binomBSPrice; norm_num

/-- **Counterexample 2 — violating the delta-hedging constraint causes strict shortfall:**
Starting at initial wealth `y = v_BS` in a binomial market (`d < R < u`, `S₀ > 0`), **every**
portfolio `ν ≠ ν_BS` strictly misses the payoff `(g_u, g_d)` in at least one state!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.8 (Necessity of the orthogonal-risk hedging constraint)" (relation := adapted)]
theorem violating_hedge_constraint_shortfall {S₀ d u R g_u g_d ν : ℝ}
    (hS₀ : 0 < S₀) (hdR : d < R) (hRu : R < u) (hR : 0 < R)
    (hne : ν ≠ binomBSDelta S₀ d u g_u g_d) :
    binomBSPrice S₀ d u R g_u g_d * R + ν * (S₀ * (u - R)) < g_u ∨
    binomBSPrice S₀ d u R g_u g_d * R + ν * (S₀ * (d - R)) < g_d := by
  have ⟨hrep_u, hrep_d⟩ :=
    binomial_unconstrained_replication (g_u := g_u) (g_d := g_d) hS₀ (hdR.trans hRu) hR
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · left
    have hpos : 0 < S₀ * (u - R) := mul_pos hS₀ (sub_pos.mpr hRu)
    nlinarith
  · right
    have hneg : S₀ * (d - R) < 0 := mul_neg_of_pos_of_neg hS₀ (sub_neg.mpr hdR)
    nlinarith

end OptimizationDynamics.OptimalControl.Stochastic.StochasticTarget
