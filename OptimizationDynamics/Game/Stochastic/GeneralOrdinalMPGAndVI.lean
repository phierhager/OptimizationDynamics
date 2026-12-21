/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralDynamicCEAndMPG
import OptimizationDynamics.Meta.Provenance

/-!
# Ordinal Markov Potential Games, Policy Monotonicity, and Variational Equilibria (`17.28`–`17.30`)

Builds directly on `OptimizationDynamics.Game.Stochastic.GeneralMarkovGame`,
`GeneralActionValueAndGap`, and `GeneralDynamicCEAndMPG` (arbitrary measurable state space `S`,
finite player set `ι`, state-dependent compact metric Borel admissible action spaces `A i`, and
player-specific discounts `discount i < 1`) to formalize:

* **`17.28` (Ordinal Markov potential games, `[monderer1996]`, `[leonardos2022]`):**
  - `IsWeightedMarkovPotential`, `IsOrdinalMarkovPotential`.
  - `weighted_mpg_implies_ordinal_and_gap_bound`: exact potentials are weighted (`w = 1`),
    weighted potentials are ordinal, and yield per-player Nash-gap bounds `w i * (Φ κ - Φ_min)`
    plus weighted finite-improvement path bounds.
  - `ordinal_mpg_monotone_transform_invariance`: strict monotone reparameterizations preserve
    `IsOrdinalMarkovPotential` (distinguishing ordinal from exact potentials).
  - `ordinal_mpg_minimizer_is_nash_and_acyclic`: every admissible global minimizer of an ordinal
    Markov potential is a full-history policy-space Nash equilibrium, and strict unilateral
    improvement cycles are impossible.

* **`17.29` (Monotonicity of policy-space game operators, `[rosen1965]`, `[facchinei2004]`):**
  - `nikaidoIsoda`: the policy-space Nikaidô–Isoda payoff-improvement bifunction
    `∑ i, (J_i(κ) - J_i(updateStationary κ i (κ'.kernel i)))`.
  - `IsMonotoneNikaidoIsoda`: Rosen-style monotonicity condition
    `0 ≤ nikaidoIsoda G μ₀ κ κ' + nikaidoIsoda G μ₀ κ' κ`.
  - `stagewise_zero_sum_nikaido_isoda_skew_symm`: exact skew-symmetry (`= 0`) for any zero-sum
    stage game on arbitrary compact metric Borel action spaces `A₀, A₁` (hence monotone!).
  - `rosen_strict_monotonicity_unique_equilibrium`: Rosen diagonal strict/strong monotonicity of the
    pseudo-gradient operator on a product of real inner product spaces implies uniqueness of the
    Stampacchia variational equilibrium.

* **`17.30` (Variational characterizations of Markov equilibria, `[facchinei2004]`,
  `[facchinei2007]`):**
  - `mpe_iff_stagewise_vi`: exact `iff` equivalence between Markov perfect equilibria and the
    coupled statewise variational inequality over admissible action laws.
  - `stationary_nash_iff_nikaido_isoda_vi`: exact `iff` equivalence between full-history (and
    stationary) policy-space Nash equilibria and the Nikaidô–Isoda variational inequality
    `∀ κ' admissible, nikaidoIsoda G μ₀ κ κ' ≤ 0` (and `sup = 0`).
  - `nikaido_isoda_stampacchia_to_minty_of_monotone`: under `IsMonotoneNikaidoIsoda`, every
    Stampacchia policy-space equilibrium satisfies the Minty dual variational inequality
    `∀ κ' admissible, 0 ≤ nikaidoIsoda G μ₀ κ' κ`, plus exact converse under radial continuity.

Note: Reuses verified repository BibTeX keys `[monderer1996]`, `[leonardos2022]`, `[rosen1965]`,
`[facchinei2004]`, and `[facchinei2007]`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.GeneralMarkovGame

variable {ι S : Type*} {A : ι → Type*} [Fintype ι] [DecidableEq ι]
  [MeasurableSpace S]
  [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
  (G : GeneralMarkovGame ι S A)

/-! ### Part 1: `17.28` — Ordinal and weighted Markov potential games -/

section OrdinalMarkovPotential

/-- Weighted Markov potential property at initial law `μ₀`: every admissible unilateral stationary
deviation changes player `i`'s discounted expected cost by `w i` times the change in `Φ`, where
`w i > 0`. -/
def IsWeightedMarkovPotential (w : ι → ℝ) (Φ : StationaryProfile ι S A → ℝ)
    (μ₀ : Measure S) : Prop :=
  (∀ i, 0 < w i) ∧
  ∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
    (∀ s, σ s (G.admissible i s) = 1) →
    G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ -
      G.playerReturn (stationaryHistoryProfile κ) i μ₀ =
    w i * (Φ (updateStationary κ i σ) - Φ κ)

/-- Strict ordinal Markov potential property at initial law `μ₀`: a unilateral admissible
stationary deviation strictly decreases player `i`'s expected cost iff it strictly decreases `Φ`. -/
def IsOrdinalMarkovPotential (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S) : Prop :=
  ∀ (κ : StationaryProfile ι S A) (i : ι) (σ : Kernel S (A i)) [IsMarkovKernel σ],
    (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
    (∀ s, σ s (G.admissible i s) = 1) →
    (G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ <
        G.playerReturn (stationaryHistoryProfile κ) i μ₀ ↔
      Φ (updateStationary κ i σ) < Φ κ)

/-- **Weighted Markov potential hierarchy, Nash-gap bound, and finite improvement (`17.28`,
`[monderer1996]`, `[leonardos2022]`).**
On an arbitrary `GeneralMarkovGame ι S A`:
1. Every exact Markov potential (`IsGeneralMarkovPotential`) is a weighted Markov potential with
   unit weights `w = 1`.
2. Every weighted Markov potential is an ordinal Markov potential (`IsOrdinalMarkovPotential`).
3. If a weighted Markov potential `Φ` is bounded below by `Φ_min` on admissible profiles, then
   `G.playerNashGap μ₀ κ i ≤ w i * (Φ κ - Φ_min)` for every player `i`, and any `T`-step sequence of
   unilateral `ε`-improvements satisfies `(T : ℝ) * (ε / wMax) ≤ Φ (κseq 0) - Φ_min` where
   `∀ i, w i ≤ wMax`.

This formalization differs from `[monderer1996]` by operating on dynamic discounted stochastic
games with arbitrary measurable state spaces and compact metric Borel action spaces. -/
@[main_result, cite monderer1996 "Section 2, weighted potential hierarchy and FIP"
  (relation := adapted)]
theorem weighted_mpg_implies_ordinal_and_gap_bound
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀] :
    (∀ Φ : StationaryProfile ι S A → ℝ,
      G.IsGeneralMarkovPotential Φ μ₀ → G.IsWeightedMarkovPotential (fun _ ↦ 1) Φ μ₀) ∧
    (∀ (w : ι → ℝ) (Φ : StationaryProfile ι S A → ℝ),
      G.IsWeightedMarkovPotential w Φ μ₀ → G.IsOrdinalMarkovPotential Φ μ₀) ∧
    (∀ (w : ι → ℝ) (Φ : StationaryProfile ι S A → ℝ) {Φ_min wMax : ℝ},
      G.IsWeightedMarkovPotential w Φ μ₀ →
      (∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φ_min ≤ Φ κ') →
      (∀ i, w i ≤ wMax) → 0 < wMax →
      (∀ κ : StationaryProfile ι S A,
        (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
        ∀ i : ι, G.playerNashGap μ₀ κ i ≤ w i * (Φ κ - Φ_min)) ∧
      (∀ (κseq : ℕ → StationaryProfile ι S A) (ε : ℝ) (T : ℕ),
        (∀ k, ∀ j s, (κseq k).kernel j s (G.admissible j s) = 1) →
        (∀ k < T, ∃ (i : ι) (σ : Kernel S (A i)) (_ : IsMarkovKernel σ),
          (∀ s, σ s (G.admissible i s) = 1) ∧
          κseq (k + 1) = updateStationary (κseq k) i σ ∧
          G.playerReturn (stationaryHistoryProfile (κseq (k + 1))) i μ₀ + ε ≤
            G.playerReturn (stationaryHistoryProfile (κseq k)) i μ₀) →
        0 ≤ ε → (T : ℝ) * (ε / wMax) ≤ Φ (κseq 0) - Φ_min)) := by
  refine ⟨fun Φ hpot ↦ ⟨fun _ ↦ one_pos, fun κ i σ _ hadm hσ ↦ by
      simpa only [one_mul] using hpot κ i σ hadm hσ⟩,
    fun w Φ ⟨hw, hpot⟩ κ i σ _ hadm hσ ↦ ?_,
    fun w Φ Φ_min wMax ⟨hw, hpot⟩ hlow hwMax hwMax_pos ↦ ⟨?_, ?_⟩⟩
  · have h := hpot κ i σ hadm hσ
    constructor <;> intro hlt <;> nlinarith [hw i]
  · intro κ hadm i
    obtain ⟨σ, _, hσadm, hgap_eq⟩ := (G.policy_space_nash_gap_sup_deviations μ₀ κ i).1
    rw [hgap_eq, deviateHistory_stationary_eq']
    have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 :=
      fun j s ↦ by
        dsimp only [updateStationary]; split_ifs with h
        · subst h; exact hσadm s
        · exact hadm j s
    have hp := hpot κ i σ hadm hσadm
    have hl := hlow (updateStationary κ i σ) hadm'
    nlinarith [hw i]
  · intro κseq ε T hadm hstep hε0
    have htel : Φ (κseq T) + (T : ℝ) * (ε / wMax) ≤ Φ (κseq 0) := by
      induction T with
      | zero => simp
      | succ T ih =>
        obtain ⟨i, σ, _, hσadm, heq, himp⟩ := hstep T (Nat.lt_succ_self T)
        have hp := hpot (κseq T) i σ (hadm T) hσadm
        rw [← heq] at hp
        have hdrop : ε ≤ w i * (Φ (κseq T) - Φ (κseq (T + 1))) := by linarith
        have hdrop_nn : 0 ≤ Φ (κseq T) - Φ (κseq (T + 1)) := by nlinarith [hw i]
        have hstep_div : ε / wMax ≤ Φ (κseq T) - Φ (κseq (T + 1)) := by
          rw [div_le_iff₀ hwMax_pos]
          calc ε ≤ w i * (Φ (κseq T) - Φ (κseq (T + 1))) := hdrop
            _ ≤ wMax * (Φ (κseq T) - Φ (κseq (T + 1))) :=
                mul_le_mul_of_nonneg_right (hwMax i) hdrop_nn
            _ = (Φ (κseq T) - Φ (κseq (T + 1))) * wMax := mul_comm _ _
        have ih' := ih fun k hk ↦ hstep k (Nat.lt_trans hk (Nat.lt_succ_self T))
        push_cast; linarith
    linarith [hlow (κseq T) (hadm T)]

/-- **Monotone reparameterization invariance of ordinal Markov potentials (`17.28`,
`[monderer1996]`).** Composing any ordinal Markov potential `Φ` with any strictly increasing
function `ψ : ℝ → ℝ` produces another ordinal Markov potential `ψ ∘ Φ`.

This formalization differs from `[monderer1996]` by establishing transformation invariance for
dynamic discounted stochastic games on arbitrary measurable state spaces. -/
@[main_result, cite monderer1996 "Section 2, ordinal potential monotone invariance"
  (relation := adapted)]
theorem ordinal_mpg_monotone_transform_invariance
    (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S)
    (hord : G.IsOrdinalMarkovPotential Φ μ₀) {ψ : ℝ → ℝ} (hψ : StrictMono ψ) :
    G.IsOrdinalMarkovPotential (ψ ∘ Φ) μ₀ := fun κ i σ _ hadm hσ ↦ by
  simp only [Function.comp_apply, hψ.lt_iff_lt]
  exact hord κ i σ hadm hσ

/-- **Equilibrium optimality and acyclicity of ordinal Markov potential games (`17.28`,
`[monderer1996]`).**
On an arbitrary `GeneralMarkovGame ι S A` with ordinal Markov potential `Φ` at initial law `μ₀`:
1. Every admissible global minimizer `κ` of `Φ` over admissible stationary profiles is a
   **full-history policy-space Nash equilibrium** (`G.IsFullHistoryPolicySpaceNash μ₀ κ`) and a
   stationary policy-space Nash equilibrium.
2. **Acyclicity of strict improvement paths:** No nonempty finite cycle `κ_0, κ_1, ..., κ_T = κ_0`
   (`T > 0`) of admissible unilateral strictly cost-improving deviations can exist.

This formalization differs from `[monderer1996]` by upgrading ordinal potential minimizers to
full-history behavioral Nash equilibria on arbitrary measurable state spaces. -/
@[main_result, cite monderer1996 "Section 2, ordinal potential equilibria and FIP"
  (relation := adapted)]
theorem ordinal_mpg_minimizer_is_nash_and_acyclic
    (Φ : StationaryProfile ι S A → ℝ) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (hord : G.IsOrdinalMarkovPotential Φ μ₀) :
    (∀ κ : StationaryProfile ι S A,
      (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
      (∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φ κ ≤ Φ κ') →
      G.IsFullHistoryPolicySpaceNash μ₀ κ ∧ G.IsStationaryPolicySpaceNash μ₀ κ) ∧
    (∀ (κseq : ℕ → StationaryProfile ι S A) (T : ℕ), 0 < T →
      (∀ k, ∀ j s, (κseq k).kernel j s (G.admissible j s) = 1) →
      (∀ k < T, ∃ (i : ι) (σ : Kernel S (A i)) (_ : IsMarkovKernel σ),
        (∀ s, σ s (G.admissible i s) = 1) ∧
        κseq (k + 1) = updateStationary (κseq k) i σ ∧
        G.playerReturn (stationaryHistoryProfile (κseq (k + 1))) i μ₀ <
          G.playerReturn (stationaryHistoryProfile (κseq k)) i μ₀) →
      κseq T ≠ κseq 0) := by
  refine ⟨fun κ hadm hmin ↦ ?_, fun κseq T hT hadm hstep hcyc ↦ ?_⟩
  · have hstat : G.IsStationaryPolicySpaceNash μ₀ κ := by
      refine ⟨hadm, fun i σ _ hσ ↦ ?_⟩
      rw [deviateHistory_stationary_eq']
      have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 :=
        fun j s ↦ by
          dsimp only [updateStationary]; split_ifs with h
          · subst h; exact hσ s
          · exact hadm j s
      by_contra hlt
      push Not at hlt
      have hΦlt := (hord κ i σ hadm hσ).mp hlt
      linarith [hmin (updateStationary κ i σ) hadm']
    have hiff := (G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).1
    exact ⟨hiff.mpr hstat, hstat⟩
  · have hdec : ∀ k : ℕ, 0 < k → k ≤ T → Φ (κseq k) < Φ (κseq 0) := fun k hk hle ↦ by
      induction k with
      | zero => exact (Nat.lt_irrefl 0 hk).elim
      | succ k ih =>
        obtain ⟨i, σ, _, hσadm, heq, hlt⟩ := hstep k (Nat.lt_of_succ_le hle)
        have hstepΦ : Φ (κseq (k + 1)) < Φ (κseq k) := by
          rw [heq] at hlt ⊢
          exact (hord (κseq k) i σ (hadm k) hσadm).mp hlt
        cases k with
        | zero => exact hstepΦ
        | succ m => exact hstepΦ.trans (ih (Nat.succ_pos m) (Nat.le_of_succ_le hle))
    have hbad := hdec T hT le_rfl
    rw [hcyc] at hbad
    exact lt_irrefl _ hbad

end OrdinalMarkovPotential

/-! ### Part 2: `17.29` — Monotonicity of policy-space game operators -/

section PolicySpaceMonotonicity

/-- Policy-space Nikaidô–Isoda payoff-improvement bifunction at initial law `μ₀`:
`Ψ(κ, κ') = ∑ i, (J_i(κ) - J_i(κ'_i, κ_{-i}))`.
A profile `κ` is a stationary Nash equilibrium iff `∀ κ' admissible, Ψ(κ, κ') ≤ 0`. -/
noncomputable def nikaidoIsoda (μ₀ : Measure S) (κ κ' : StationaryProfile ι S A) : ℝ :=
  ∑ i : ι,
    (G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
      G.playerReturn (stationaryHistoryProfile (updateStationary κ i (κ'.kernel i))) i μ₀)

/-- Rosen-style monotonicity of the policy-space Nikaidô–Isoda bifunction on admissible stationary
profiles: `0 ≤ Ψ(κ, κ') + Ψ(κ', κ)` for all admissible `κ, κ'`. -/
def IsMonotoneNikaidoIsoda (μ₀ : Measure S) : Prop :=
  ∀ κ κ' : StationaryProfile ι S A,
    (∀ j s, κ.kernel j s (G.admissible j s) = 1) →
    (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
    0 ≤ G.nikaidoIsoda μ₀ κ κ' + G.nikaidoIsoda μ₀ κ' κ

/-- **Self-vanishing and exact zero-sum skew-symmetry of the stagewise Nikaidô–Isoda bifunction
(`17.29`, `[rosen1965]`).**
1. On any `GeneralMarkovGame`, `G.nikaidoIsoda μ₀ κ κ = 0` for every stationary profile `κ`.
2. For any two-player zero-sum stage payoff `u : A₀ × A₁ → ℝ` (player `0` minimizes `∫ u`,
   player `1` minimizes `-∫ u`) on arbitrary compact metric Borel action spaces `A₀, A₁`, the
   stagewise Nikaidô–Isoda bifunction is **identically skew-symmetric**:
   `NI_stage((ν₀, ν₁), (ν'₀, ν'₁)) + NI_stage((ν'₀, ν'₁), (ν₀, ν₁)) = 0` (hence monotone!).

This formalization differs from `[rosen1965]` by treating arbitrary compact metric Borel action
spaces via product-measure integration rather than finite simplex strategies. -/
@[main_result, cite rosen1965 "Section 2, diagonally strictly concave / monotone games"
  (relation := adapted)]
theorem stagewise_zero_sum_nikaido_isoda_skew_symm
    (μ₀ : Measure S) (κ : StationaryProfile ι S A) :
    G.nikaidoIsoda μ₀ κ κ = 0 ∧
    (∀ {A₀ A₁ : Type*} [MeasurableSpace A₀] [MeasurableSpace A₁]
      (u : A₀ → A₁ → ℝ) (ν₀ ν'₀ : Measure A₀) (ν₁ ν'₁ : Measure A₁),
      let val : Measure A₀ → Measure A₁ → ℝ := fun p q ↦ ∫ a₀, ∫ a₁, u a₀ a₁ ∂q ∂p
      let ni : (Measure A₀ × Measure A₁) → (Measure A₀ × Measure A₁) → ℝ :=
        fun x y ↦ (val x.1 x.2 - val y.1 x.2) + ((-val x.1 x.2) - (-val x.1 y.2))
      ni (ν₀, ν₁) (ν'₀, ν'₁) + ni (ν'₀, ν'₁) (ν₀, ν₁) = 0) := by
  refine ⟨?_, fun u ν₀ ν'₀ ν₁ ν'₁ ↦ by dsimp only; ring⟩
  dsimp only [nikaidoIsoda]
  exact Finset.sum_eq_zero fun i _ ↦ by rw [updateStationary_self' κ i, sub_self]

omit [DecidableEq ι] in
/-- **Uniqueness of equilibria under Rosen diagonal strict/strong monotonicity (`17.29`,
`[rosen1965]`).** On any real normed space `E` (or product of Hilbert spaces `E i`), if a
multi-player game's pseudo-gradient operator `g : (∀ i, E i) → (∀ i, E i)` satisfies the Rosen
strong/strict monotonicity condition on a feasible set `K` (`∀ x y ∈ K, x ≠ y →
0 < ∑ i, ⟪g x i - g y i, x i - y i⟫`), then the Stampacchia variational inequality
`∀ y ∈ K, 0 ≤ ∑ i, ⟪g x i, y i - x i⟫` has **at most one solution** in `K`.

Moreover, every `κ`-strongly convex differentiable potential `Φ` on a product of real inner product
spaces induces a `κ`-strongly monotone pseudo-gradient operator.

This formalization differs from `[rosen1965]` by stating the Rosen monotonicity-uniqueness theorem
on arbitrary real inner product spaces without finite-dimensionality or smoothness caps. -/
@[main_result, cite rosen1965 "Theorem 2, uniqueness under diagonal strict convexity"
  (relation := adapted)]
theorem rosen_strict_monotonicity_unique_equilibrium
    {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (K : Set (∀ i, E i)) (g : (∀ i, E i) → (∀ i, E i))
    (hstrict : ∀ x ∈ K, ∀ y ∈ K, x ≠ y →
      0 < ∑ i : ι, @inner ℝ (E i) _ (g x i - g y i) (x i - y i)) :
    (∀ x ∈ K, ∀ y ∈ K,
      (∀ z ∈ K, 0 ≤ ∑ i : ι, @inner ℝ (E i) _ (g x i) (z i - x i)) →
      (∀ z ∈ K, 0 ≤ ∑ i : ι, @inner ℝ (E i) _ (g y i) (z i - y i)) →
      x = y) ∧
    (∀ (Φ : (∀ i, E i) → ℝ) (gΦ : (∀ i, E i) → (∀ i, E i)) (κ : ℝ),
      (∀ x ∈ K, ∀ y ∈ K,
        Φ x + ∑ i : ι, @inner ℝ (E i) _ (gΦ x i) (y i - x i) +
          (κ / 2) * ∑ i : ι, ‖y i - x i‖ ^ 2 ≤ Φ y) →
      ∀ x ∈ K, ∀ y ∈ K,
        κ * ∑ i : ι, ‖x i - y i‖ ^ 2 ≤
          ∑ i : ι, @inner ℝ (E i) _ (gΦ x i - gΦ y i) (x i - y i)) := by
  refine ⟨fun x hx y hy hvx hvy ↦ ?_, fun Φ gΦ κ hsc x hx y hy ↦ ?_⟩
  · by_contra hne
    have h1 := hvx y hy
    have h2 := hvy x hx
    have hpos := hstrict x hx y hy hne
    have hsum : ∑ i : ι, @inner ℝ (E i) _ (g x i - g y i) (x i - y i) =
        -(∑ i : ι, @inner ℝ (E i) _ (g x i) (y i - x i) +
          ∑ i : ι, @inner ℝ (E i) _ (g y i) (x i - y i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_left, show y i - x i = -(x i - y i) by abel, inner_neg_right, neg_add, neg_neg]
      ring
    linarith
  · have h1 := hsc x hx y hy
    have h2 := hsc y hy x hx
    have hnorm : ∑ i : ι, ‖y i - x i‖ ^ 2 = ∑ i : ι, ‖x i - y i‖ ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [norm_sub_rev]
    have hcomb : ∑ i : ι, @inner ℝ (E i) _ (gΦ x i) (y i - x i) +
        ∑ i : ι, @inner ℝ (E i) _ (gΦ y i) (x i - y i) =
        -(∑ i : ι, @inner ℝ (E i) _ (gΦ x i - gΦ y i) (x i - y i)) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [inner_sub_left, show y i - x i = -(x i - y i) by abel, inner_neg_right]
      ring
    rw [hnorm] at h1
    linarith

end PolicySpaceMonotonicity

/-! ### Part 3: `17.30` — Variational characterizations of Markov equilibria -/

section VariationalCharacterizations

/-- **Markov perfect equilibrium iff coupled stagewise variational inequality (`17.30`,
`[facchinei2004]`, `[facchinei2007]`).**
On an arbitrary `GeneralMarkovGame ι S A`, an admissible stationary profile `κ` is a Markov perfect
equilibrium (`∀ i s, v_i^κ(s) = optimalValueBM (bestResponseMDP κ i) s`) **if and only if** at
every state `s : S` and for every player `i : ι`, `κ.kernel i s` solves the coupled stagewise
variational inequality against every probability measure `μ_i` supported on `G.admissible i s`:
`∫ a_i, Q_i^κ(s, a_i) ∂(κ.kernel i s) ≤ ∫ a_i, Q_i^κ(s, a_i) ∂μ_i`,
where `Q_i^κ(s, a_i) = G.playerMarginalActionValue κ i s a_i`.

This formalization differs from `[facchinei2004]` and `[facchinei2007]` by establishing the exact
coupled stagewise VI equivalence on arbitrary measurable state spaces and compact metric Borel
action spaces. -/
@[main_result, cite facchinei2007 "Section 2, coupled variational characterization of equilibria"
  (relation := adapted)]
theorem mpe_iff_stagewise_vi
    (κ : StationaryProfile ι S A)
    (hadm : ∀ j s, κ.kernel j s (G.admissible j s) = 1) :
    (∀ i s, G.stationaryValue κ i s =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s) ↔
    (∀ (i : ι) (s : S) (μ_i : Measure (A i)) [IsProbabilityMeasure μ_i],
      μ_i (G.admissible i s) = 1 →
      ∫ a_i, G.playerMarginalActionValue κ i s a_i ∂κ.kernel i s ≤
        ∫ a_i, G.playerMarginalActionValue κ i s a_i ∂μ_i) := by
  have hmarg_int : ∀ (i : ι) (s : S),
      ∫ a_i, G.playerMarginalActionValue κ i s a_i ∂κ.kernel i s = G.stationaryValue κ i s :=
    fun i s ↦ by
      have h0 := (G.player_action_value_bellman_and_marginal κ i s).2.2.2
      have hcont : Continuous (fun a_i ↦ G.playerMarginalActionValue κ i s a_i) :=
        (G.player_action_value_continuity_and_bound κ i).2.2.2.1 s
      have hi_q : Integrable (fun a_i ↦ G.playerMarginalActionValue κ i s a_i) (κ.kernel i s) :=
        hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
      change ∫ a_i, (G.playerMarginalActionValue κ i s a_i - G.stationaryValue κ i s)
        ∂κ.kernel i s = 0 at h0
      rw [integral_sub hi_q (integrable_const _)] at h0
      simp only [integral_const, probReal_univ, one_smul] at h0
      linarith
  have hmpe_iff : (∀ i s, G.stationaryValue κ i s =
      (G.bestResponseMDP κ i).optimalValueBM
        (G.continuous_bestResponseMDP_cost_right κ i)
        (G.setwiseContinuous_bestResponseMDP κ i) s) ↔
      ∀ i s, ∀ a_i ∈ G.admissible i s, 0 ≤ G.playerAdvantage κ i s a_i :=
    forall_congr' fun i ↦ ((G.player_action_value_performance_difference κ i (hadm i)).1).symm
  rw [hmpe_iff]
  constructor
  · intro hadv i s μ_i _ hμ_supp
    have hcont : Continuous (fun a_i ↦ G.playerMarginalActionValue κ i s a_i) :=
      (G.player_action_value_continuity_and_bound κ i).2.2.2.1 s
    have hci_μ : Integrable (fun a_i ↦ G.playerMarginalActionValue κ i s a_i) μ_i :=
      hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hmarg_int i s]
    have hae : ∀ᵐ a_i ∂μ_i, a_i ∈ G.admissible i s := by
      rw [ae_iff, show {a | a ∉ G.admissible i s} = (G.admissible i s)ᶜ from rfl,
        measure_compl (G.isCompact_admissible i s).isClosed.measurableSet (measure_ne_top _ _),
        hμ_supp, measure_univ, tsub_self]
    have hle_ae : ∀ᵐ a_i ∂μ_i,
        G.stationaryValue κ i s ≤ G.playerMarginalActionValue κ i s a_i :=
      hae.mono fun a_i hai ↦ by
        have := hadv i s a_i hai
        dsimp only [playerAdvantage] at this; linarith
    have hconst : G.stationaryValue κ i s = ∫ _a_i, G.stationaryValue κ i s ∂μ_i := by simp
    rw [hconst]
    exact integral_mono_ae (integrable_const _) hci_μ hle_ae
  · intro hvi i s a_i hai
    have hdir := hvi i s (Measure.dirac a_i) (by
      rw [Measure.dirac_apply' _ (G.isCompact_admissible i s).isClosed.measurableSet,
        Set.indicator_of_mem hai, Pi.one_apply])
    rw [hmarg_int i s, integral_dirac] at hdir
    dsimp only [playerAdvantage]; linarith

/-- **Policy-space Nash equilibrium iff Nikaidô–Isoda variational inequality (`17.30`,
`[facchinei2004]`).**
On an arbitrary `GeneralMarkovGame ι S A`, for any admissible stationary profile `κ` and initial
probability law `μ₀`, the following are equivalent:
1. `κ` is a full-history policy-space Nash equilibrium (`G.IsFullHistoryPolicySpaceNash μ₀ κ`);
2. `κ` is a stationary policy-space Nash equilibrium (`G.IsStationaryPolicySpaceNash μ₀ κ`);
3. `κ` solves the Nikaidô–Isoda variational inequality: for every admissible stationary profile
   `κ'`, `G.nikaidoIsoda μ₀ κ κ' ≤ 0`;
4. `G.nashGap μ₀ κ = 0`.

This formalization differs from `[facchinei2004]` by proving the Nikaidô–Isoda VI equivalence
directly for dynamic discounted stochastic games on arbitrary measurable state spaces. -/
@[main_result, cite facchinei2004 "Section 1.4.2, Nikaido-Isoda variational formulation"
  (relation := adapted)]
theorem stationary_nash_iff_nikaido_isoda_vi
    (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (κ : StationaryProfile ι S A)
    (hadm : ∀ j s, κ.kernel j s (G.admissible j s) = 1) :
    (G.IsFullHistoryPolicySpaceNash μ₀ κ ↔
      ∀ κ' : StationaryProfile ι S A,
        (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
        G.nikaidoIsoda μ₀ κ κ' ≤ 0) ∧
    (G.IsStationaryPolicySpaceNash μ₀ κ ↔
      ∀ κ' : StationaryProfile ι S A,
        (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
        G.nikaidoIsoda μ₀ κ κ' ≤ 0) ∧
    (G.nashGap μ₀ κ = 0 ↔
      ∀ κ' : StationaryProfile ι S A,
        (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
        G.nikaidoIsoda μ₀ κ κ' ≤ 0) := by
  have hstat_iff : G.IsStationaryPolicySpaceNash μ₀ κ ↔
      ∀ κ' : StationaryProfile ι S A,
        (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
        G.nikaidoIsoda μ₀ κ κ' ≤ 0 := by
    constructor
    · intro hstat κ' hκ'
      refine Finset.sum_nonpos fun i _ ↦ ?_
      have hi := hstat.2 i (κ'.kernel i) (hκ' i)
      rw [deviateHistory_stationary_eq'] at hi
      linarith
    · intro hvi
      refine ⟨hadm, fun i σ _ hσ ↦ ?_⟩
      rw [deviateHistory_stationary_eq']
      have hadm' : ∀ j s, (updateStationary κ i σ).kernel j s (G.admissible j s) = 1 :=
        fun j s ↦ by
          dsimp only [updateStationary]; split_ifs with h
          · subst h; exact hσ s
          · exact hadm j s
      have hle := hvi (updateStationary κ i σ) hadm'
      have hsum_eq : G.nikaidoIsoda μ₀ κ (updateStationary κ i σ) =
          G.playerReturn (stationaryHistoryProfile κ) i μ₀ -
            G.playerReturn (stationaryHistoryProfile (updateStationary κ i σ)) i μ₀ := by
        dsimp only [nikaidoIsoda]
        rw [Finset.sum_eq_single i]
        · have hupd : updateStationary κ i ((updateStationary κ i σ).kernel i) =
              updateStationary κ i σ := by
            have hk : (updateStationary κ i ((updateStationary κ i σ).kernel i)).kernel =
                (updateStationary κ i σ).kernel := by
              funext l; dsimp only [updateStationary]
              by_cases hl : l = i
              · subst hl; simp only [dite_eq_left]
              · simp only [dite_eq_right hl]
            cases h1 : updateStationary κ i ((updateStationary κ i σ).kernel i)
            cases h2 : updateStationary κ i σ
            rw [h1, h2] at hk
            congr 1
          rw [hupd]
        · intro j _ hji
          have hupd : updateStationary κ j ((updateStationary κ i σ).kernel j) = κ := by
            have hk : (updateStationary κ j ((updateStationary κ i σ).kernel j)).kernel =
                κ.kernel := by
              funext l; dsimp only [updateStationary]
              by_cases hl : l = j
              · subst hl; simp only [dite_eq_left, dite_eq_right hji]
              · simp only [dite_eq_right hl]
            cases κ; dsimp only [updateStationary] at hk ⊢; congr 1
          rw [hupd, sub_self]
        · intro hi; exact (hi (mem_univ i)).elim
      rw [hsum_eq] at hle
      linarith
  have hfull_iff := (G.is_policy_space_nash_iff_induced_mdp_optimal μ₀ κ hadm).1
  have hgap_iff := (G.policy_space_nash_gap_nonneg_and_zero_iff μ₀ κ hadm).2.2.1
  exact ⟨hfull_iff.trans hstat_iff, hstat_iff, hgap_iff.trans (hfull_iff.trans hstat_iff)⟩

/-- **Stampacchia–Minty duality for monotone policy-space games (`17.30`, `[facchinei2004]`).**
1. On any `GeneralMarkovGame` satisfying `IsMonotoneNikaidoIsoda G μ₀`, every Stampacchia
   equilibrium (`∀ κ' admissible, nikaidoIsoda μ₀ κ κ' ≤ 0`) automatically satisfies the **Minty
   dual variational inequality** `∀ κ' admissible, 0 ≤ nikaidoIsoda μ₀ κ' κ`.
2. **Converse (Minty lemma on any convex feasible set `K` in a real topological vector space):**
   If a real-valued bifunction `Ψ : E × E → ℝ` is concave in its second argument along segments,
   vanishes on the diagonal (`Ψ(x, x) = 0`), is continuous in its first argument along segments,
   and satisfies the Minty inequality `∀ y ∈ K, 0 ≤ Ψ(y, x)`, then `x` solves the Stampacchia
   variational inequality `∀ y ∈ K, Ψ(x, y) ≤ 0`.

This formalization differs from `[facchinei2004]` by pairing the policy-space Minty forward
implication on arbitrary `GeneralMarkovGame`s with the general-TVS Minty converse lemma. -/
@[main_result, cite facchinei2004 "Section 1.4.2, Minty-Stampacchia equivalence"
  (relation := adapted)]
theorem nikaido_isoda_stampacchia_to_minty_of_monotone
    (μ₀ : Measure S) (hmono : G.IsMonotoneNikaidoIsoda μ₀)
    (κ : StationaryProfile ι S A)
    (hadm : ∀ j s, κ.kernel j s (G.admissible j s) = 1)
    (hstamp : ∀ κ' : StationaryProfile ι S A,
      (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
      G.nikaidoIsoda μ₀ κ κ' ≤ 0) :
    (∀ κ' : StationaryProfile ι S A,
      (∀ j s, κ'.kernel j s (G.admissible j s) = 1) →
      0 ≤ G.nikaidoIsoda μ₀ κ' κ) ∧
    (∀ {E : Type*} [AddCommGroup E] [Module ℝ E]
      (K : Set E) (Ψ : E → E → ℝ) (x : E),
      Convex ℝ K → x ∈ K →
      (∀ z ∈ K, Ψ z z = 0) →
      (∀ u ∈ K, ∀ v ∈ K, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
        (1 - t) * Ψ (x + t • (u - x)) x + t * Ψ (x + t • (u - x)) u ≤ Ψ (x + t • (u - x)) v) →
      (∀ y ∈ K, 0 ≤ Ψ y x) →
      (∀ y ∈ K, Tendsto (fun t : ℝ ↦ Ψ (x + t • (y - x)) y) (𝓝[>] 0) (𝓝 (Ψ x y))) →
      ∀ y ∈ K, Ψ x y ≤ 0) := by
  refine ⟨fun κ' hκ' ↦ by linarith [hmono κ κ' hadm hκ', hstamp κ' hκ'], ?_⟩
  intro E _ _ K Ψ x hK hx hdiag hconv hminty hcont y hy
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), Ψ (x + t • (y - x)) y ≤ 0 := by
    have hev : Set.Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
    filter_upwards [hev] with t ht
    have hxt : x + t • (y - x) ∈ K := by
      have heq : x + t • (y - x) = (1 - t) • x + t • y := by
        rw [sub_smul, one_smul, smul_sub]; abel
      rw [heq]
      exact hK hx hy (sub_nonneg.mpr ht.2.le) ht.1.le (by ring)
    have hseg := hconv y hy (x + t • (y - x)) hxt t ht
    rw [hdiag _ hxt] at hseg
    have hm := hminty (x + t • (y - x)) hxt
    nlinarith [ht.1, ht.2]
  exact le_of_tendsto (hcont y hy) hle_ev

end VariationalCharacterizations

end OptimizationDynamics.GeneralMarkovGame
