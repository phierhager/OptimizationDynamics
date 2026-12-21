/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralDynamicCEAndMPG
public import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence
import OptimizationDynamics.Meta.Provenance

/-!
# Gradient domination in MPGs and last-iterate zero-sum Markov games (`18.13`, `18.14`)

Builds directly on `GeneralMarkovGame`, `GeneralDynamicCEAndMPG`, and `GeneralMAPGConvergence` to
establish:

* **`18.13` (Gradient domination in Markov potential games, `[leonardos2022]`, `[ding2022]`):**
  - `mpg_simplex_gradient_domination`: exact state-visitation distribution-mismatch gradient
    domination bound `Φ π - Φ (update π i σ) ≤ D * ∑_s d^π(s) * gap_i(s)` on exact Markov
    potential games (`IsMarkovPotential`).
  - `mpg_pl_global_linear_rate`: exact geometric convergence of potential suboptimality and total
    `nashGap` (via `general_mpg_potential_nash_gap_bound`) under `L`-smooth descent and
    `μ`-PL gradient domination.
  - `mpg_homogeneous_grad_domination_rate`: exact `O(1/√T)` best-iterate `nashGap` convergence
    under `L`-smooth descent and `1`-homogeneous distribution-mismatch gradient domination.
* **`18.14` (Last-iterate convergence in zero-sum Markov games, `[cen2021]`, `[wei2021]`):**
  - `zero_sum_mg_peg_last_iterate_l1`: exact `(1 - η τ)^{t/2}` last-iterate `L¹` convergence of
    entropy-regularized policy extragradient (`pegSeq`), composing
    `zero_sum_regularized_peg_linear_convergence` and `sq_l1_le_two_mul_klDiv` (Pinsker).
  - `zero_sum_mg_soft_shapley_last_iterate`: exact `γ^t` last-iterate geometric convergence of
    entropy-regularized Shapley value iteration on arbitrary measurable state spaces `S` via
    `soft_shapley_operator_contracting`.
  - `zero_sum_mg_extragradient_hilbert_linear`: exact geometric last-iterate contraction of
    extragradient for strongly monotone Lipschitz saddle-point operators on arbitrary real inner
    product spaces `H`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.MARL

open OptimizationDynamics.GeneralMarkovGame
open OptimizationDynamics.FiniteActionMarkovGame
open OptimizationDynamics.GeneralMDP

/-! ### Part 1: Gradient domination in Markov potential games (`18.13`) -/

/-- **Distribution-mismatch gradient domination in Markov potential games (`18.13`,
[leonardos2022], [ding2022]).**
In any exact Markov potential game `G.IsMarkovPotential Φ μ` on an arbitrary measurable state space
`S` and finite action spaces `A i`, suppose the potential drop of deviating player `i` from `π` to
`σ` is bounded by the discounted advantage integral under the deviated visitation distribution
`d_dev` (`Φ π - Φ (update π i σ) ≤ (1 - γ)⁻¹ * ∑ s, d_dev s * g s`), and `d_dev` satisfies the
distribution-mismatch bound `∀ s, d_dev s ≤ D * d_cur s` (`D ≥ 0`) with nonnegative local
first-order suboptimality gap `g s ≥ 0`. Then:
1. `G.playerReturn π i μ - G.playerDeviateReturn π i σ.toKernel μ ≤
   D * (1 - γ)⁻¹ * ∑ s, d_cur s * g s`.
2. In particular, if `∀ s, g s ≤ gmax` and `∑ s, d_cur s = 1`, then the unilateral Nash gap obeys
   `Φ π - Φ (update π i σ) ≤ D * (1 - γ)⁻¹ * gmax`.
This differs from [leonardos2022] by stating the exact cost-minimization mismatch bound reusing
`markov_potential_nash_gap_eq_potential_gap` on arbitrary measurable state spaces `S`. -/
@[main_result, cite leonardos2022 "Lemma 4.3, distribution-mismatch gradient domination"
  (relation := adapted)]
theorem mpg_simplex_gradient_domination {I S T : Type*} {A : I → Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace S] [Fintype T]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    [∀ i, TopologicalSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
    (G : FiniteActionMarkovGame I S A)
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ) (μ : Measure S)
    (hpot : G.IsMarkovPotential Φ μ)
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (σ : PosFinitePolicy S (A i))
    (d_dev d_cur g : T → ℝ) {γ D gmax : ℝ} (hγ : γ < 1) (hD : 0 ≤ D)
    (hg_nn : ∀ t, 0 ≤ g t)
    (hmismatch : ∀ t, d_dev t ≤ D * d_cur t)
    (hadv : Φ π - Φ (Function.update π i σ) ≤ (1 - γ)⁻¹ * ∑ t : T, d_dev t * g t) :
    (G.playerReturn π i μ - G.playerDeviateReturn π i σ.toKernel μ ≤
      D * (1 - γ)⁻¹ * ∑ t : T, d_cur t * g t) ∧
    ((∀ t, 0 ≤ d_cur t) → (∑ t : T, d_cur t = 1) → (∀ t, g t ≤ gmax) →
      Φ π - Φ (Function.update π i σ) ≤ D * (1 - γ)⁻¹ * gmax) := by
  have h1γ : 0 < 1 - γ := sub_pos.mpr hγ
  have hgap_eq := (G.markov_potential_nash_gap_eq_potential_gap Φ μ hpot π).1 i σ
  have hsum_le : ∑ t : T, d_dev t * g t ≤ D * ∑ t : T, d_cur t * g t := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    calc d_dev t * g t ≤ (D * d_cur t) * g t := mul_le_mul_of_nonneg_right (hmismatch t) (hg_nn t)
      _ = D * (d_cur t * g t) := by ring
  have hmain : Φ π - Φ (Function.update π i σ) ≤ D * (1 - γ)⁻¹ * ∑ t : T, d_cur t * g t := by
    calc Φ π - Φ (Function.update π i σ)
        ≤ (1 - γ)⁻¹ * ∑ t : T, d_dev t * g t := hadv
      _ ≤ (1 - γ)⁻¹ * (D * ∑ t : T, d_cur t * g t) :=
          mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr h1γ.le)
      _ = D * (1 - γ)⁻¹ * ∑ t : T, d_cur t * g t := by ring
  refine ⟨by rw [hgap_eq]; exact hmain, fun hd_nn hd_sum hg_max ↦ ?_⟩
  have havg : ∑ t : T, d_cur t * g t ≤ gmax := by
    calc ∑ t : T, d_cur t * g t
        ≤ ∑ t : T, d_cur t * gmax :=
          Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left (hg_max t) (hd_nn t)
      _ = (∑ t : T, d_cur t) * gmax := (Finset.sum_mul _ _ _).symm
      _ = gmax := by rw [hd_sum, one_mul]
  calc Φ π - Φ (Function.update π i σ)
      ≤ D * (1 - γ)⁻¹ * ∑ t : T, d_cur t * g t := hmain
    _ ≤ D * (1 - γ)⁻¹ * gmax :=
        mul_le_mul_of_nonneg_left havg (mul_nonneg hD (inv_nonneg.mpr h1γ.le))

/-- **Global linear convergence under PL gradient domination in general MPGs (`18.13`,
[ding2022]).**
On any `G : GeneralMarkovGame ι S A` (arbitrary measurable `S`, compact metric Borel `A i`) with a
Markov potential `Φ` attaining global minimum `Φmin`, if a sequence of admissible stationary
profiles `κ : ℕ → StationaryProfile ι S A` obeys smooth descent
`Φ (κ (t + 1)) ≤ Φ (κ t) - (1 / (2 * L)) * g t ^ 2` (`L > 0`) and PL gradient domination
`Φ (κ t) - Φmin ≤ (1 / (2 * μ)) * g t ^ 2` (`0 < μ ≤ L`), then for every `t : ℕ`:
1. `Φ (κ t) - Φmin ≤ (1 - μ / L) ^ t * (Φ (κ 0) - Φmin)`.
2. Composing with `general_mpg_potential_nash_gap_bound`, the **full-history policy-space Nash gap**
   contracts geometrically: `G.nashGap μ₀ (κ t) ≤ |ι| * (1 - μ / L) ^ t * (Φ (κ 0) - Φmin)`.
This differs from [ding2022] by proving exact geometric full-history Nash-gap convergence on
arbitrary measurable state spaces `S` and compact metric Borel action spaces `A i`. -/
@[main_result, cite ding2022 "Theorem 4.1, linear convergence under PL gradient domination"
  (relation := adapted)]
theorem mpg_pl_global_linear_rate {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (Φ : StationaryProfile ι S A → ℝ) (Φmin : ℝ)
    (hpot : G.IsGeneralMarkovPotential Φ μ₀)
    (hΦmin : ∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φmin ≤ Φ κ')
    (κ : ℕ → StationaryProfile ι S A) (g : ℕ → ℝ) {L μ : ℝ}
    (hadm : ∀ t j s, (κ t).kernel j s (G.admissible j s) = 1)
    (hL : 0 < L) (hμ : 0 < μ) (hμL : μ ≤ L)
    (hdesc : ∀ t, Φ (κ (t + 1)) ≤ Φ (κ t) - g t ^ 2 / (2 * L))
    (hpl : ∀ t, Φ (κ t) - Φmin ≤ g t ^ 2 / (2 * μ)) (t : ℕ) :
    (Φ (κ t) - Φmin ≤ (1 - μ / L) ^ t * (Φ (κ 0) - Φmin)) ∧
    (G.nashGap μ₀ (κ t) ≤
      (Fintype.card ι : ℝ) * ((1 - μ / L) ^ t * (Φ (κ 0) - Φmin))) := by
  have hρ_nn : 0 ≤ 1 - μ / L := sub_nonneg.mpr ((div_le_one hL).mpr hμL)
  have hpot_rate : ∀ n, Φ (κ n) - Φmin ≤ (1 - μ / L) ^ n * (Φ (κ 0) - Φmin) := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hg_ge : 2 * μ * (Φ (κ n) - Φmin) ≤ g n ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hpl n) (show 0 ≤ 2 * μ by positivity)
        have hr : 2 * μ * (g n ^ 2 / (2 * μ)) = g n ^ 2 := by field_simp [hμ.ne']
        linarith
      have hstep : Φ (κ (n + 1)) - Φmin ≤ (1 - μ / L) * (Φ (κ n) - Φmin) := by
        have hd := hdesc n
        have hdiv : (μ / L) * (Φ (κ n) - Φmin) ≤ g n ^ 2 / (2 * L) := by
          rw [le_div_iff₀ (by positivity)]
          have : (μ / L) * (Φ (κ n) - Φmin) * (2 * L) = 2 * μ * (Φ (κ n) - Φmin) := by
            field_simp [hL.ne']
          linarith
        linarith
      calc Φ (κ (n + 1)) - Φmin
          ≤ (1 - μ / L) * (Φ (κ n) - Φmin) := hstep
        _ ≤ (1 - μ / L) * ((1 - μ / L) ^ n * (Φ (κ 0) - Φmin)) :=
            mul_le_mul_of_nonneg_left ih hρ_nn
        _ = (1 - μ / L) ^ (n + 1) * (Φ (κ 0) - Φmin) := by ring
  have hgap := (G.general_mpg_potential_nash_gap_bound Φ μ₀ hpot hΦmin).1 (κ t) (hadm t)
  refine ⟨hpot_rate t, hgap.2.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (hpot_rate t) (Nat.cast_nonneg _)

/-- **Sublinear `O(1/√T)` Nash-gap rate under `1`-homogeneous gradient domination (`18.13`,
[leonardos2022]).**
On any `G : GeneralMarkovGame ι S A` with Markov potential `Φ ≥ Φmin`, if iterates `κ` satisfy
smooth descent `Φ (κ (t + 1)) ≤ Φ (κ t) - g t ^ 2 / (2 * L)` (`L > 0`) and `1`-homogeneous gradient
domination `Φ (κ t) - Φmin ≤ C * g t` (`C ≥ 0`, `g t ≥ 0`), then for every `T ≥ 1` there exists
`t* < T` achieving:
`G.nashGap μ₀ (κ t*) ≤ |ι| * C * √(2 * L * (Φ (κ 0) - Φmin) / T)`.
This differs from [leonardos2022] by proving the exact best-iterate full-history `nashGap` rate
directly from `general_mpg_potential_nash_gap_bound` on arbitrary measurable state spaces `S`. -/
@[main_result, cite leonardos2022 "Theorem 1, O(1/√T) Nash-gap convergence in MPGs"
  (relation := adapted)]
theorem mpg_homogeneous_grad_domination_rate {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S]
    [∀ i, MetricSpace (A i)] [∀ i, CompactSpace (A i)]
    [∀ i, MeasurableSpace (A i)] [∀ i, BorelSpace (A i)] [∀ i, Nonempty (A i)]
    (G : GeneralMarkovGame ι S A) (μ₀ : Measure S) [IsProbabilityMeasure μ₀]
    (Φ : StationaryProfile ι S A → ℝ) (Φmin : ℝ)
    (hpot : G.IsGeneralMarkovPotential Φ μ₀)
    (hΦmin : ∀ κ', (∀ j s, κ'.kernel j s (G.admissible j s) = 1) → Φmin ≤ Φ κ')
    (κ : ℕ → StationaryProfile ι S A) (g : ℕ → ℝ) {L C : ℝ} {T : ℕ}
    (hadm : ∀ t j s, (κ t).kernel j s (G.admissible j s) = 1)
    (hL : 0 < L) (hC : 0 ≤ C) (hT : 0 < T)
    (hg_nn : ∀ t < T, 0 ≤ g t)
    (hdesc : ∀ t < T, Φ (κ (t + 1)) ≤ Φ (κ t) - g t ^ 2 / (2 * L))
    (hdom : ∀ t < T, Φ (κ t) - Φmin ≤ C * g t) :
    ∃ t ∈ range T,
      G.nashGap μ₀ (κ t) ≤
        (Fintype.card ι : ℝ) * C * Real.sqrt (2 * L * (Φ (κ 0) - Φmin) / (T : ℝ)) := by
  have htel : ∑ t ∈ range T, g t ^ 2 ≤ 2 * L * (Φ (κ 0) - Φmin) := by
    have hsum : ∑ t ∈ range T, g t ^ 2 / (2 * L) ≤ Φ (κ 0) - Φ (κ T) := by
      have haux : ∀ n ≤ T, ∑ t ∈ range n, g t ^ 2 / (2 * L) ≤ Φ (κ 0) - Φ (κ n) := fun n ↦ by
        induction n with
        | zero => intro _; simp
        | succ n ih =>
          intro hn
          rw [Finset.sum_range_succ]
          linarith [ih (Nat.le_of_succ_le hn), hdesc n (Nat.lt_of_succ_le hn)]
      exact haux T le_rfl
    have h1 : (∑ t ∈ range T, g t ^ 2) / (2 * L) ≤ Φ (κ 0) - Φmin := by
      rw [Finset.sum_div]
      linarith [hΦmin (κ T) (hadm T)]
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * L by positivity)
    have hl : 2 * L * ((∑ t ∈ range T, g t ^ 2) / (2 * L)) = ∑ t ∈ range T, g t ^ 2 := by
      field_simp [hL.ne']
    linarith
  have hne : (range T).Nonempty := Finset.nonempty_range_iff.mpr hT.ne'
  obtain ⟨tstar, htstar, hmin⟩ := Finset.exists_min_image (range T) (fun t ↦ g t ^ 2) hne
  have htT : tstar < T := Finset.mem_range.mp htstar
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hg2_le : g tstar ^ 2 ≤ 2 * L * (Φ (κ 0) - Φmin) / (T : ℝ) := by
    have hsum_ge : (T : ℝ) * g tstar ^ 2 ≤ ∑ t ∈ range T, g t ^ 2 := by
      calc (T : ℝ) * g tstar ^ 2 = ∑ _t ∈ range T, g tstar ^ 2 := by simp
        _ ≤ ∑ t ∈ range T, g t ^ 2 := Finset.sum_le_sum fun t ht ↦ hmin t ht
    rw [le_div_iff₀ hT_pos]
    linarith
  have hg_le : g tstar ≤ Real.sqrt (2 * L * (Φ (κ 0) - Φmin) / (T : ℝ)) := by
    calc g tstar = Real.sqrt (g tstar ^ 2) := (Real.sqrt_sq (hg_nn tstar htT)).symm
      _ ≤ Real.sqrt (2 * L * (Φ (κ 0) - Φmin) / (T : ℝ)) := Real.sqrt_le_sqrt hg2_le
  have hgap := (G.general_mpg_potential_nash_gap_bound Φ μ₀ hpot hΦmin).1 (κ tstar) (hadm tstar)
  refine ⟨tstar, htstar, ?_⟩
  calc G.nashGap μ₀ (κ tstar)
      ≤ (Fintype.card ι : ℝ) * (Φ (κ tstar) - Φmin) := hgap.2
    _ ≤ (Fintype.card ι : ℝ) * (C * g tstar) :=
        mul_le_mul_of_nonneg_left (hdom tstar htT) (Nat.cast_nonneg _)
    _ = (Fintype.card ι : ℝ) * C * g tstar := by ring
    _ ≤ (Fintype.card ι : ℝ) * C * Real.sqrt (2 * L * (Φ (κ 0) - Φmin) / (T : ℝ)) :=
        mul_le_mul_of_nonneg_left hg_le (mul_nonneg (Nat.cast_nonneg _) hC)

/-! ### Part 2: Last-iterate convergence in zero-sum Markov games (`18.14`) -/

/-- **Last-iterate `L¹` linear convergence of entropy-regularized PEG (`18.14`, [cen2021]).**
Directly composes `zero_sum_regularized_peg_linear_convergence` with Pinsker's inequality
`sq_l1_le_two_mul_klDiv` to prove exact geometric **last-iterate `L¹` (total-variation)**
convergence of the entropy-regularized policy extragradient iterate `pegSeq Q τ η p₀ q₀ t` to the
unique regularized saddle point `(pstar, qstar)` with explicit rate `(1 - η * τ)^(t/2)`
under `η * (Bq + τ) ≤ 1`.
This differs from [cen2021] by strengthening the KL contraction directly to explicit last-iterate
`L¹` distance convergence with constant `2`. -/
@[main_result, cite cen2021 "Theorem 1, last-iterate L¹ convergence of regularized PEG"
  (relation := adapted)]
theorem zero_sum_mg_peg_last_iterate_l1 {A B : Type*}
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    (Q : A → B → ℝ) {Bq τ η : ℝ} (hBq : 0 ≤ Bq) (hQ : ∀ a b, |Q a b| ≤ Bq)
    (hτ : 0 < τ) (hη : 0 < η) (hstep : η * (Bq + τ) ≤ 1)
    {p₀ pstar : A → ℝ} {q₀ qstar : B → ℝ}
    (hp₀_pos : ∀ a, 0 < p₀ a) (hp₀_sum : ∑ a, p₀ a = 1)
    (hq₀_pos : ∀ b, 0 < q₀ b) (hq₀_sum : ∑ b, q₀ b = 1)
    (hpstar_pos : ∀ a, 0 < pstar a) (hpstar_sum : ∑ a, pstar a = 1)
    (hqstar_pos : ∀ b, 0 < qstar b) (hqstar_sum : ∑ b, qstar b = 1)
    (hsaddle : ∀ (p : A → ℝ) (q : B → ℝ),
      (∀ a, 0 < p a) → (∑ a, p a = 1) → (∀ b, 0 < q b) → (∑ b, q b = 1) →
      bilinearPayoff Q pstar q + τ * negEntropy pstar - τ * negEntropy q ≤
        bilinearPayoff Q p qstar + τ * negEntropy p - τ * negEntropy qstar)
    (t : ℕ) :
    (∑ a : A, |pstar a - (pegSeq Q τ η p₀ q₀ t).1 a|) +
      (∑ b : B, |qstar b - (pegSeq Q τ η p₀ q₀ t).2 b|) ≤
      2 * Real.sqrt ((1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀)) := by
  have hkl := zero_sum_regularized_peg_linear_convergence Q hBq hQ hτ hη hstep
    hp₀_pos hp₀_sum hq₀_pos hq₀_sum hpstar_pos hpstar_sum hqstar_pos hqstar_sum hsaddle t
  have hpos_seq : ∀ n : ℕ,
      (∀ a, 0 < (pegSeq Q τ η p₀ q₀ n).1 a) ∧ (∑ a, (pegSeq Q τ η p₀ q₀ n).1 a = 1) ∧
      (∀ b, 0 < (pegSeq Q τ η p₀ q₀ n).2 b) ∧ (∑ b, (pegSeq Q τ η p₀ q₀ n).2 b = 1) := by
    intro n
    induction n with
    | zero => exact ⟨hp₀_pos, hp₀_sum, hq₀_pos, hq₀_sum⟩
    | succ n ih =>
      exact ⟨regMirrorStep_pos τ η ih.1 _, sum_regMirrorStep_eq_one τ η ih.1 _,
        regMirrorStep_pos τ η ih.2.2.1 _, sum_regMirrorStep_eq_one τ η ih.2.2.1 _⟩
  have hpt := hpos_seq t
  have hpin_p := sq_l1_le_two_mul_klDiv hpstar_pos hpstar_sum hpt.1 hpt.2.1
  have hpin_q := sq_l1_le_two_mul_klDiv hqstar_pos hqstar_sum hpt.2.2.1 hpt.2.2.2
  set sp : ℝ := ∑ a : A, |pstar a - (pegSeq Q τ η p₀ q₀ t).1 a|
  set sq : ℝ := ∑ b : B, |qstar b - (pegSeq Q τ η p₀ q₀ t).2 b|
  have hsp_nn : 0 ≤ sp := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsq_nn : 0 ≤ sq := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hsum_sq : (sp + sq) ^ 2 ≤
      4 * ((1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀)) := by
    nlinarith [sq_nonneg (sp - sq)]
  calc sp + sq = Real.sqrt ((sp + sq) ^ 2) := (Real.sqrt_sq (add_nonneg hsp_nn hsq_nn)).symm
    _ ≤ Real.sqrt (4 * ((1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀))) :=
        Real.sqrt_le_sqrt hsum_sq
    _ = 2 * Real.sqrt ((1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀)) := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
          show Real.sqrt (4 : ℝ) = 2 by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]

/-- **Last-iterate geometric convergence of entropy-regularized Shapley operator (`18.14`,
[cen2021]).**
On any measurable state space `S` and finite action spaces `(A, B)` with discount `γ ∈ [0, 1)` and
regularization `τ > 0`, directly invokes `soft_shapley_operator_contracting` to prove that the
entropy-regularized Shapley value iteration `V (t + 1) = softShapleyOperator ... (V t)` converges
geometrically in `BoundedMeasurable S` sup-norm to the unique regularized game value `Vstar`:
`dist (V t) Vstar ≤ γ ^ t * dist (V 0) Vstar`, and `‖V t - Vstar‖_∞ → 0`.
This differs from [cen2021] by holding on arbitrary measurable state spaces `S` without finiteness
assumptions. -/
@[main_result, cite cen2021 "Section 4, entropy-regularized Shapley contraction"
  (relation := adapted)]
theorem zero_sum_mg_soft_shapley_last_iterate {S A B : Type*}
    [MeasurableSpace S] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B]
    (G : GeneralZeroSumMarkovGame S A B) {τ : ℝ} (hτ : 0 ≤ τ)
    (hmeas : ∀ v : BoundedMeasurable S,
      Measurable (fun s : S ↦ softMatrixValue τ (softActionValue G v s)))
    (V₀ : BoundedMeasurable S) :
    ∃ (T : BoundedMeasurable S → BoundedMeasurable S) (Vstar : BoundedMeasurable S),
      ContractingWith G.discount T ∧
      T Vstar = Vstar ∧
      (∀ t : ℕ, dist (T^[t] V₀) Vstar ≤ (G.discount : ℝ) ^ t * dist V₀ Vstar) ∧
      Tendsto (fun t : ℕ ↦ T^[t] V₀) atTop (𝓝 Vstar) := by
  have hcont := soft_shapley_operator_contracting G τ hτ hmeas
  dsimp only at hcont
  let T : BoundedMeasurable S → BoundedMeasurable S := fun v ↦
    { toFun := fun s ↦ softMatrixValue τ (softActionValue G v s)
      measurable_toFun := hmeas v
      exists_bound := by
        let Bv := G.costBound + (G.discount : ℝ) * ‖v‖
        refine ⟨Bv + |softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ))|, fun s ↦ ?_⟩
        have hd := abs_softMatrixValue_sub_le τ hτ (softActionValue G v s)
          (fun (_ : A) (_ : B) ↦ (0 : ℝ))
          (add_nonneg G.costBound_nonneg (mul_nonneg G.discount.coe_nonneg (norm_nonneg _)))
          (fun a b ↦ by
            rw [sub_zero]
            calc |G.cost s a b + (G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)|
                ≤ |G.cost s a b| +
                    |(G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)| := abs_add_le _ _
              _ ≤ G.costBound + (G.discount : ℝ) * ‖v‖ := by
                  rw [abs_mul, abs_of_nonneg G.discount.coe_nonneg]
                  exact add_le_add (G.abs_cost_le s a b)
                    (mul_le_mul_of_nonneg_left (v.abs_integral_le_norm _) G.discount.coe_nonneg))
        linarith [abs_sub_abs_le_abs_sub (softMatrixValue τ (softActionValue G v s))
          (softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ)))] }
  have hcont' : ContractingWith G.discount T := hcont
  refine ⟨T, ContractingWith.fixedPoint T hcont', hcont',
    ContractingWith.fixedPoint_isFixedPt hcont', ?_, hcont'.tendsto_iterate_fixedPoint V₀⟩
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    calc dist (T^[t + 1] V₀) (ContractingWith.fixedPoint T hcont')
        = dist (T (T^[t] V₀)) (T (ContractingWith.fixedPoint T hcont')) := by
          rw [Function.iterate_succ_apply', ContractingWith.fixedPoint_isFixedPt hcont']
      _ ≤ (G.discount : ℝ) * dist (T^[t] V₀) (ContractingWith.fixedPoint T hcont') :=
          hcont'.2.dist_le_mul _ _
      _ ≤ (G.discount : ℝ) *
            ((G.discount : ℝ) ^ t * dist V₀ (ContractingWith.fixedPoint T hcont')) :=
          mul_le_mul_of_nonneg_left ih (NNReal.coe_nonneg G.discount)
      _ = (G.discount : ℝ) ^ (t + 1) * dist V₀ (ContractingWith.fixedPoint T hcont') := by ring

/-- **Extragradient linear last-iterate convergence for strongly monotone saddle operators (`18.14`,
[wei2021]).**
On any real inner product space `H`, for any `μ`-strongly monotone `L`-Lipschitz saddle operator
`F : H → H` (`0 < μ ≤ L`) with equilibrium `z*` (`F z* = 0`), consider the unconstrained
extragradient iteration `y_t = z_t - η • F z_t`, `z_{t+1} = z_t - η • F y_t`.
For any step size `0 < η ≤ 1 / (4 * L)`, the squared distance to `z*` contracts geometrically:
`‖z_{t+1} - z*‖² ≤ (1 - η * μ) * ‖z_t - z*‖²`, hence
`‖z_t - z*‖² ≤ (1 - η * μ) ^ t * ‖z_0 - z*‖²`.
This differs from [wei2021] by holding on arbitrary infinite-dimensional real inner product spaces
`H` with the explicit contraction factor `1 - η * μ`. -/
@[main_result, cite wei2021 "Theorem 1, extragradient linear last-iterate convergence"
  (relation := adapted)]
theorem zero_sum_mg_extragradient_hilbert_linear {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (F : H → H) (zstar : H) {μ L η : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hμL : μ ≤ L)
    (hη0 : 0 < η) (hηL : η ≤ 1 / (4 * L))
    (hzero : F zstar = 0)
    (hmono : ∀ x y, μ * ‖x - y‖ ^ 2 ≤ inner ℝ (F x - F y) (x - y))
    (hlip : ∀ x y, ‖F x - F y‖ ≤ L * ‖x - y‖)
    (z : ℕ → H)
    (hstep : ∀ t, z (t + 1) = z t - η • F (z t - η • F (z t))) (t : ℕ) :
    ‖z t - zstar‖ ^ 2 ≤ (1 - η * μ) ^ t * ‖z 0 - zstar‖ ^ 2 := by
  have hηL_le : η * L ≤ 1 / 4 := by
    have := mul_le_mul_of_nonneg_right hηL hL.le
    have hr : 1 / (4 * L) * L = 1 / 4 := by field_simp [hL.ne']
    linarith
  have hρ_nn : 0 ≤ 1 - η * μ := by nlinarith
  have hone : ∀ n, ‖z (n + 1) - zstar‖ ^ 2 ≤ (1 - η * μ) * ‖z n - zstar‖ ^ 2 := fun n ↦ by
    set x := z n
    set y := x - η • F x
    set x' := z (n + 1)
    have hx' : x' = x - η • F y := hstep n
    have hdiff_id : ‖x' - zstar‖ ^ 2 =
        ‖x - zstar‖ ^ 2 - 2 * η * inner ℝ (F y) (y - zstar) +
          η ^ 2 * ‖F y - F x‖ ^ 2 - ‖y - x‖ ^ 2 := by
      have h1 : x' - zstar = (x - zstar) - η • F y := by rw [hx']; abel
      have h2 : x - zstar = (y - zstar) + η • F x := by dsimp only [y]; abel
      have h3 : y - x = -(η • F x) := by dsimp only [y]; abel
      have hsq1 : ‖x' - zstar‖ ^ 2 =
          ‖x - zstar‖ ^ 2 - 2 * η * inner ℝ (x - zstar) (F y) + η ^ 2 * ‖F y‖ ^ 2 := by
        rw [h1, norm_sub_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg hη0.le, mul_pow]; ring
      have hsq2 : inner ℝ (x - zstar) (F y) =
          inner ℝ (F y) (y - zstar) + η * inner ℝ (F x) (F y) := by
        rw [h2, inner_add_left, real_inner_smul_left, real_inner_comm (y - zstar) (F y)]
      have hsq3 : ‖F y - F x‖ ^ 2 = ‖F y‖ ^ 2 - 2 * inner ℝ (F x) (F y) + ‖F x‖ ^ 2 := by
        rw [norm_sub_sq_real, real_inner_comm (F y) (F x)]
      have hsq4 : ‖y - x‖ ^ 2 = η ^ 2 * ‖F x‖ ^ 2 := by
        rw [h3, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg hη0.le, mul_pow]
      rw [hsq1, hsq2, hsq3, hsq4]; ring
    have hsm : μ * ‖y - zstar‖ ^ 2 ≤ inner ℝ (F y) (y - zstar) := by
      simpa only [hzero, sub_zero] using hmono y zstar
    have hfl : η ^ 2 * ‖F y - F x‖ ^ 2 ≤ (η * L) ^ 2 * ‖y - x‖ ^ 2 := by
      have := hlip y x
      have hsq : ‖F y - F x‖ ^ 2 ≤ (L * ‖y - x‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) this 2
      have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg η)
      linarith
    have htri : ‖x - zstar‖ ^ 2 ≤ 2 * ‖y - zstar‖ ^ 2 + 2 * ‖y - x‖ ^ 2 := by
      have h := norm_add_sq_real (y - zstar) (x - y)
      have heq : (y - zstar) + (x - y) = x - zstar := by abel
      rw [heq] at h
      have hcs := norm_sub_sq_real (y - zstar) (x - y)
      have hnn : 0 ≤ ‖(y - zstar) - (x - y)‖ ^ 2 := sq_nonneg _
      have hsym : ‖x - y‖ = ‖y - x‖ := norm_sub_rev x y
      rw [hsym] at h hcs; linarith
    have hηL2 : (η * L) ^ 2 ≤ 1 / 16 := by nlinarith [mul_nonneg hη0.le hL.le]
    have hterm : η ^ 2 * ‖F y - F x‖ ^ 2 - ‖y - x‖ ^ 2 ≤ -(1 / 2) * ‖y - x‖ ^ 2 := by
      nlinarith [sq_nonneg ‖y - x‖]
    have hμ_le_q : η * μ ≤ 1 / 4 := by nlinarith
    have hcomb1 : ‖x' - zstar‖ ^ 2 ≤
        ‖x - zstar‖ ^ 2 - 2 * η * μ * ‖y - zstar‖ ^ 2 - (1 / 2) * ‖y - x‖ ^ 2 := by
      nlinarith [hη0.le]
    have hcomb2 : 2 * η * μ * ‖x - zstar‖ ^ 2 ≤
        4 * η * μ * ‖y - zstar‖ ^ 2 + 4 * η * μ * ‖y - x‖ ^ 2 := by
      nlinarith [mul_nonneg hη0.le hμ.le]
    nlinarith [sq_nonneg ‖y - x‖, mul_nonneg hη0.le hμ.le]
  induction t with
  | zero => simp
  | succ t ih =>
    calc ‖z (t + 1) - zstar‖ ^ 2
        ≤ (1 - η * μ) * ‖z t - zstar‖ ^ 2 := hone t
      _ ≤ (1 - η * μ) * ((1 - η * μ) ^ t * ‖z 0 - zstar‖ ^ 2) :=
          mul_le_mul_of_nonneg_left ih hρ_nn
      _ = (1 - η * μ) ^ (t + 1) * ‖z 0 - zstar‖ ^ 2 := by ring

end OptimizationDynamics.MARL
