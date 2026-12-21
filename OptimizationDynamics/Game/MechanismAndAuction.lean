/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Mechanism design and auction theory

This module formalizes core results in mechanism design (`10.24`) and auction theory (`10.25`):

1. **Revelation principle (`10.24`)**: general mechanisms `Mechanism`, dominant-strategy
   incentive compatibility (`IsDSIC`, `revelationPrinciple_dsic`), and Bayes–Nash incentive
   compatibility (`IsBIC`, `revelationPrinciple_bic`).
2. **VCG and Clarke pivot (`10.24`)**: efficient Groves mechanisms (`groves_dsic`), Clarke pivot
   no-positive-transfers (`clarke_noPositiveTransfers`), and Clarke individual rationality
   (`clarke_individuallyRational`).
3. **Myerson's lemma (`10.24`)**: exact single-parameter characterization via allocation
   monotonicity and the integral payment identity (`myerson_ic_iff_monotone_and_integral`),
   proved without differentiability assumptions on the allocation rule, together with the virtual
   surplus revenue formula (`myerson_expectedPayment_eq_virtualSurplus`).
4. **Auction theory (`10.25`)**: Vickrey second-price auction (`vickrey_dsic_efficient_ir`),
   the Revenue Equivalence Theorem (`revenue_equivalence`), and explicit equality of expected
   revenue `1 / 3` between first-price and second-price auctions for two i.i.d. `Uniform[0, 1]`
   bidders (`uniform_twoBidder_first_eq_second_revenue`).
-/

@[expose] public section

open Finset Set MeasureTheory

namespace OptimizationDynamics.Game

section RevelationPrinciple

/-- A general game-form mechanism mapping message profiles `m : ∀ i, M i` to outcomes `O`. -/
structure Mechanism (ι : Type*) (M : ι → Type*) (O : Type*) where
  /-- Outcome rule. -/
  outcome : (∀ i, M i) → O

/-- A direct mechanism whose message space for player `i` is player `i`'s type space `Θ i`. -/
abbrev DirectMechanism (ι : Type*) (Θ : ι → Type*) (O : Type*) :=
  Mechanism ι Θ O

variable {ι : Type*} {Θ M : ι → Type*} {O : Type*}

/-- A strategy profile `s` is a dominant-strategy equilibrium of `mech` under utilities `u` if,
for every agent `i`, every true type `θi`, and every opponent message profile `m`, playing
`s i θi` maximizes `i`'s utility over all messages `mi' : M i`. -/
def IsDominantStrategyEquilibrium [DecidableEq ι] (mech : Mechanism ι M O)
    (u : ∀ i, Θ i → O → ℝ) (s : ∀ i, Θ i → M i) : Prop :=
  ∀ (i : ι) (θi : Θ i) (m : ∀ j, M j) (mi' : M i),
    u i θi (mech.outcome (Function.update m i mi')) ≤
      u i θi (mech.outcome (Function.update m i (s i θi)))

/-- A direct mechanism is dominant-strategy incentive compatible (DSIC) if truth-telling is a
dominant-strategy equilibrium. -/
def IsDSIC [DecidableEq ι] (mech : DirectMechanism ι Θ O) (u : ∀ i, Θ i → O → ℝ) : Prop :=
  IsDominantStrategyEquilibrium mech u (fun _ θ ↦ θ)

/-- **Revelation principle for dominant-strategy implementation (`10.24`, Gibbard–Myerson).** If
a strategy profile `s` is a dominant-strategy equilibrium of `mech`, then the induced direct
mechanism `θ ↦ mech.outcome (fun j ↦ s j (θ j))` is DSIC and implements the exact same outcome for
every type profile. -/
@[main_result, folklore]
theorem revelationPrinciple_dsic [DecidableEq ι] (mech : Mechanism ι M O)
    (u : ∀ i, Θ i → O → ℝ) {s : ∀ i, Θ i → M i}
    (hs : IsDominantStrategyEquilibrium mech u s) :
    let dmech : DirectMechanism ι Θ O := ⟨fun θ ↦ mech.outcome (fun j ↦ s j (θ j))⟩
    IsDSIC dmech u ∧ ∀ θ, dmech.outcome θ = mech.outcome (fun j ↦ s j (θ j)) := by
  refine ⟨fun i θi θ θi' ↦ ?_, fun _ ↦ rfl⟩
  have h1 : (fun j ↦ s j (Function.update θ i θi' j)) =
      Function.update (fun j ↦ s j (θ j)) i (s i θi') := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  have h2 : (fun j ↦ s j (Function.update θ i θi j)) =
      Function.update (fun j ↦ s j (θ j)) i (s i θi) := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj]
  change u i θi (mech.outcome (fun j ↦ s j (Function.update θ i θi' j))) ≤
    u i θi (mech.outcome (fun j ↦ s j (Function.update θ i θi j)))
  rw [h1, h2]
  exact hs i θi (fun j ↦ s j (θ j)) (s i θi')

/-- A strategy profile `s` is a Bayes–Nash equilibrium of `mech` under finite-support common type
prior `π` if reporting `s i θi` maximizes player `i`'s interim expected utility given `θi`. -/
def IsBayesNashEquilibrium [Fintype ι] [DecidableEq ι] [∀ j, Fintype (Θ j)]
    [∀ j, DecidableEq (Θ j)]
    (mech : Mechanism ι M O) (π : (∀ j, Θ j) → ℝ)
    (u : ∀ i, Θ i → O → ℝ) (s : ∀ i, Θ i → M i) : Prop :=
  ∀ (i : ι) (θi : Θ i) (mi' : M i),
    (∑ θ : ∀ j, Θ j, if θ i = θi then
        π θ * u i θi (mech.outcome (Function.update (fun j ↦ s j (θ j)) i mi')) else 0) ≤
      ∑ θ : ∀ j, Θ j, if θ i = θi then
        π θ * u i θi (mech.outcome (fun j ↦ s j (θ j))) else 0

/-- A direct mechanism is Bayesian incentive compatible (BIC) under prior `π` if truth-telling
is a Bayes–Nash equilibrium. -/
def IsBIC [Fintype ι] [DecidableEq ι] [∀ j, Fintype (Θ j)] [∀ j, DecidableEq (Θ j)]
    (mech : DirectMechanism ι Θ O) (π : (∀ j, Θ j) → ℝ) (u : ∀ i, Θ i → O → ℝ) : Prop :=
  IsBayesNashEquilibrium mech π u (fun _ θ ↦ θ)

/-- **Revelation principle for Bayes–Nash implementation (`10.24`, Myerson).** If `s` is a
Bayes–Nash equilibrium of `mech` under prior `π`, then the direct mechanism
`θ ↦ mech.outcome (fun j ↦ s j (θ j))` is BIC and achieves the identical outcome distribution. -/
@[main_result, folklore]
theorem revelationPrinciple_bic [Fintype ι] [DecidableEq ι] [∀ j, Fintype (Θ j)]
    [∀ j, DecidableEq (Θ j)]
    (mech : Mechanism ι M O) (π : (∀ j, Θ j) → ℝ) (u : ∀ i, Θ i → O → ℝ)
    {s : ∀ i, Θ i → M i} (hs : IsBayesNashEquilibrium mech π u s) :
    let dmech : DirectMechanism ι Θ O := ⟨fun θ ↦ mech.outcome (fun j ↦ s j (θ j))⟩
    IsBIC dmech π u ∧ ∀ θ, dmech.outcome θ = mech.outcome (fun j ↦ s j (θ j)) := by
  refine ⟨fun i θi θi' ↦ ?_, fun _ ↦ rfl⟩
  dsimp only [IsBIC, IsBayesNashEquilibrium]
  have hL : (∑ θ : ∀ j, Θ j, if θ i = θi then
        π θ * u i θi (mech.outcome (fun j ↦ s j (Function.update θ i θi' j))) else 0) =
      ∑ θ : ∀ j, Θ j, if θ i = θi then
        π θ * u i θi (mech.outcome (Function.update (fun j ↦ s j (θ j)) i (s i θi'))) else 0 := by
    refine sum_congr rfl fun θ _ ↦ ?_
    split_ifs
    · have hfn : (fun j ↦ s j (Function.update θ i θi' j)) =
          Function.update (fun j ↦ s j (θ j)) i (s i θi') := by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [hj]
      rw [hfn]
    · rfl
  rw [hL]
  exact hs i θi (s i θi')

end RevelationPrinciple

section VCGAndClarke

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {Θ : ι → Type*} {A : Type*}

/-- Quasilinear mechanism design environment with allocation rule `alloc` into alternatives `A`,
payment rule `pay`, and private valuation functions `val i θi a`. -/
structure QuasilinearEnv (ι : Type*) (Θ : ι → Type*) (A : Type*) where
  /-- Agent valuations over outcomes. -/
  val : ∀ i, Θ i → A → ℝ
  /-- Social choice allocation function. -/
  alloc : (∀ i, Θ i) → A
  /-- Monetary transfer charged to each agent. -/
  pay : ι → (∀ i, Θ i) → ℝ

/-- Quasilinear utility of agent `i` with true type `θi` when reported profile is `θ`. -/
def QuasilinearEnv.util (env : QuasilinearEnv ι Θ A) (i : ι) (θi : Θ i) (θ : ∀ j, Θ j) : ℝ :=
  env.val i θi (env.alloc θ) - env.pay i θ

/-- Allocation rule `alloc` is socially efficient if it maximizes total reported welfare. -/
def QuasilinearEnv.IsEfficient (env : QuasilinearEnv ι Θ A) : Prop :=
  ∀ (θ : ∀ j, Θ j) (a : A), ∑ j, env.val j (θ j) a ≤ ∑ j, env.val j (θ j) (env.alloc θ)

/-- Payment rule `pay` is a Groves payment rule if each agent pays a type-independent pivot term
minus the total reported welfare of all other agents. -/
def QuasilinearEnv.IsGroves (env : QuasilinearEnv ι Θ A) : Prop :=
  ∃ h : ∀ i, (∀ j : {j // j ≠ i}, Θ j) → ℝ, ∀ i θ,
    env.pay i θ = h i (fun j ↦ θ j.1) - ∑ j ∈ Finset.univ.erase i, env.val j (θ j) (env.alloc θ)

/-- **Vickrey–Clarke–Groves (VCG) truthfulness theorem (`10.24`).** Every efficient Groves
mechanism is dominant-strategy incentive compatible (`IsDSIC`) in quasilinear utilities. -/
@[main_result, folklore]
theorem groves_dsic (env : QuasilinearEnv ι Θ A) (heff : env.IsEfficient)
    (hgroves : env.IsGroves) :
    ∀ (i : ι) (θi : Θ i) (θ : ∀ j, Θ j) (θi' : Θ i),
      env.util i θi (Function.update θ i θi') ≤ env.util i θi (Function.update θ i θi) := by
  rcases hgroves with ⟨h, hpay⟩
  intro i θi θ θi'
  let θ' := Function.update θ i θi'
  let θ'' := Function.update θ i θi
  have hθ_eq : (fun j : {j // j ≠ i} ↦ θ' j.1) = fun j : {j // j ≠ i} ↦ θ'' j.1 := by
    funext j; simp [θ', θ'', j.2]
  have hL : env.util i θi θ' =
      (env.val i θi (env.alloc θ') + ∑ j ∈ Finset.univ.erase i, env.val j (θ' j) (env.alloc θ')) -
        h i (fun j ↦ θ' j.1) := by
    simp only [QuasilinearEnv.util, hpay]; ring
  have hR : env.util i θi θ'' =
      (env.val i θi (env.alloc θ'') +
          ∑ j ∈ Finset.univ.erase i, env.val j (θ'' j) (env.alloc θ'')) -
        h i (fun j ↦ θ'' j.1) := by
    simp only [QuasilinearEnv.util, hpay]; ring
  have hsumL : env.val i θi (env.alloc θ') +
        ∑ j ∈ Finset.univ.erase i, env.val j (θ' j) (env.alloc θ') =
      ∑ j, env.val j (θ'' j) (env.alloc θ') := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    congr 1
    · simp [θ'']
    · refine sum_congr rfl fun j hj ↦ ?_
      have hne := ne_of_mem_erase hj
      simp [θ', θ'', hne]
  have hsumR : env.val i θi (env.alloc θ'') +
        ∑ j ∈ Finset.univ.erase i, env.val j (θ'' j) (env.alloc θ'') =
      ∑ j, env.val j (θ'' j) (env.alloc θ'') := by
    rw [← Finset.add_sum_erase _ _ (mem_univ i)]
    simp [θ'']
  rw [hL, hR, hsumL, hsumR, hθ_eq]
  exact sub_le_sub_right (heff θ'' (env.alloc θ')) _

/-- Clarke pivot rule over a finite nonempty alternative set `A`:
`h_i(θ_{-i}) = max_{a ∈ A} ∑_{j ≠ i} val j (θ j) a`. -/
noncomputable def clarkePivot [Fintype A] [Nonempty A]
    (val : ∀ i, Θ i → A → ℝ) (i : ι) (θ : ∀ j, Θ j) : ℝ :=
  let aStar := Classical.choose (exists_max_image univ
    (fun a : A ↦ ∑ j ∈ univ.erase i, val j (θ j) a) univ_nonempty)
  ∑ j ∈ univ.erase i, val j (θ j) aStar

/-- Clarke payment charged to agent `i`: the pivot externality minus other agents' realized
welfare. -/
noncomputable def clarkePay [Fintype A] [Nonempty A]
    (val : ∀ i, Θ i → A → ℝ) (alloc : (∀ i, Θ i) → A) (i : ι) (θ : ∀ j, Θ j) : ℝ :=
  clarkePivot val i θ - ∑ j ∈ univ.erase i, val j (θ j) (alloc θ)

/-- **Clarke no-positive-transfers property (`10.24`).** Under the Clarke pivot rule, every agent's
payment is always nonnegative (`0 ≤ clarkePay val alloc i θ`). -/
@[main_result, folklore]
theorem clarke_noPositiveTransfers [Fintype A] [Nonempty A]
    (val : ∀ i, Θ i → A → ℝ) (alloc : (∀ i, Θ i) → A) (i : ι) (θ : ∀ j, Θ j) :
    0 ≤ clarkePay val alloc i θ := by
  classical
  have hmax := (Classical.choose_spec (exists_max_image univ
    (fun a : A ↦ ∑ j ∈ univ.erase i, val j (θ j) a) univ_nonempty)).2 (alloc θ) (mem_univ _)
  exact sub_nonneg.mpr hmax

/-- **Clarke individual rationality (`10.24`).** In an efficient VCG mechanism with the Clarke
pivot rule and nonnegative valuations (`0 ≤ val i θi a`), every truthful agent achieves
nonnegative utility (`0 ≤ val i (θ i) (alloc θ) - clarkePay val alloc i θ`). -/
@[main_result, folklore]
theorem clarke_individuallyRational [Fintype A] [Nonempty A]
    (val : ∀ i, Θ i → A → ℝ) (alloc : (∀ i, Θ i) → A)
    (heff : ∀ (θ : ∀ j, Θ j) (a : A), ∑ j, val j (θ j) a ≤ ∑ j, val j (θ j) (alloc θ))
    {i : ι} {θ : ∀ j, Θ j} (hnn : ∀ a : A, 0 ≤ val i (θ i) a) :
    0 ≤ val i (θ i) (alloc θ) - clarkePay val alloc i θ := by
  let aStar := Classical.choose (exists_max_image univ
    (fun a : A ↦ ∑ j ∈ univ.erase i, val j (θ j) a) univ_nonempty)
  have heff_aStar := heff θ aStar
  rw [← Finset.add_sum_erase _ _ (mem_univ i),
    ← Finset.add_sum_erase _ (fun j ↦ val j (θ j) (alloc θ)) (mem_univ i)] at heff_aStar
  have hrew : val i (θ i) (alloc θ) - clarkePay val alloc i θ =
      (val i (θ i) (alloc θ) + ∑ j ∈ univ.erase i, val j (θ j) (alloc θ)) -
        clarkePivot val i θ := by
    simp only [clarkePay]; ring
  rw [hrew]
  change 0 ≤ (val i (θ i) (alloc θ) + ∑ j ∈ univ.erase i, val j (θ j) (alloc θ)) -
    ∑ j ∈ univ.erase i, val j (θ j) aStar
  linarith [hnn aStar]

end VCGAndClarke

section MyersonLemma

/-- Single-parameter incentive compatibility on interval `[a, b]`: reporting true type `θ`
maximizes `θ * x θ' - p θ'` among all reports `θ' ∈ [a, b]`. -/
def IsSingleParamIC (x p : ℝ → ℝ) (a b : ℝ) : Prop :=
  ∀ θ ∈ Icc a b, ∀ θ' ∈ Icc a b, θ * x θ' - p θ' ≤ θ * x θ - p θ

lemma monotoneOn_of_isSingleParamIC {x p : ℝ → ℝ} {a b : ℝ} (hic : IsSingleParamIC x p a b) :
    MonotoneOn x (Icc a b) := by
  intro s hs t ht hst
  have h1 := hic t ht s hs
  have h2 := hic s hs t ht
  have hmul : 0 ≤ (t - s) * (x t - x s) := by linarith
  rcases eq_or_lt_of_le hst with rfl | hlt
  · exact le_rfl
  · exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hmul (sub_pos.mpr hlt))

private lemma util_diff_bounds_of_isSingleParamIC {x p : ℝ → ℝ} {a b : ℝ}
    (hic : IsSingleParamIC x p a b) {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    (t - s) * x s ≤ (t * x t - p t) - (s * x s - p s) ∧
      (t * x t - p t) - (s * x s - p s) ≤ (t - s) * x t := by
  have h1 := hic t ht s hs
  have h2 := hic s hs t ht
  constructor <;> linarith

private lemma monotoneOn_intervalIntegrable_of_mem {x : ℝ → ℝ} {a b u v : ℝ}
    (hmon : MonotoneOn x (Icc a b)) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    IntervalIntegrable x volume u v :=
  (hmon.mono (uIcc_subset_Icc hu hv)).intervalIntegrable

private lemma myerson_util_eq_integral {x p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hic : IsSingleParamIC x p a b) {θ : ℝ} (hθ : θ ∈ Icc a b) :
    (θ * x θ - p θ) - (a * x a - p a) = ∫ t in a..θ, x t := by
  have hmon : MonotoneOn x (Icc a b) := monotoneOn_of_isSingleParamIC hic
  have haθ : a ≤ θ := hθ.1
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hint : IntervalIntegrable x volume a θ :=
    monotoneOn_intervalIntegrable_of_mem hmon ha_mem hθ
  let u : ℝ → ℝ := fun t ↦ t * x t - p t
  let F : ℝ → ℝ := fun t ↦ ∫ r in a..t, x r
  have hstep_bound : ∀ n : ℕ, 0 < n →
      |(u θ - u a) - F θ| ≤ (θ - a) / n * (x θ - x a) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    let grid : ℕ → ℝ := fun k ↦ a + (k : ℝ) * ((θ - a) / n)
    have hgrid_mem : ∀ k ≤ n, grid k ∈ Icc a b := fun k hk ↦ by
      have hk_nn : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr hk
      have hdiv_nn : 0 ≤ (θ - a) / n := div_nonneg (sub_nonneg.mpr haθ) hn_pos.le
      refine ⟨le_add_of_nonneg_right (mul_nonneg hk_nn hdiv_nn), ?_⟩
      calc grid k = a + ((k : ℝ) / n) * (θ - a) := by simp only [grid]; ring
        _ ≤ a + 1 * (θ - a) := add_le_add le_rfl (mul_le_mul_of_nonneg_right
            ((div_le_one hn_pos).mpr hk_le) (sub_nonneg.mpr haθ))
        _ = θ := by ring
        _ ≤ b := hθ.2
    have hgrid_le : ∀ k : ℕ, grid k ≤ grid (k + 1) := fun k ↦ by
      have hdiv_nn : 0 ≤ (θ - a) / n := div_nonneg (sub_nonneg.mpr haθ) hn_pos.le
      simp only [grid, Nat.cast_succ]
      nlinarith
    have hgrid0 : grid 0 = a := by simp [grid]
    have hgridn : grid n = θ := by
      simp only [grid]
      field_simp [hn_pos.ne']
      ring
    have hF_diff : ∀ k < n, F (grid (k + 1)) - F (grid k) = ∫ r in grid k..grid (k + 1), x r := by
      intro k hk
      have hint1 : IntervalIntegrable x volume a (grid k) :=
        monotoneOn_intervalIntegrable_of_mem hmon ha_mem (hgrid_mem k hk.le)
      have hint2 : IntervalIntegrable x volume (grid k) (grid (k + 1)) :=
        monotoneOn_intervalIntegrable_of_mem hmon (hgrid_mem k hk.le) (hgrid_mem (k + 1) hk)
      exact sub_eq_iff_eq_add'.mpr
        (intervalIntegral.integral_add_adjacent_intervals hint1 hint2).symm
    have hcell : ∀ k < n,
        |(u (grid (k + 1)) - u (grid k)) - (F (grid (k + 1)) - F (grid k))| ≤
          ((θ - a) / n) * (x (grid (k + 1)) - x (grid k)) := by
      intro k hk
      have hk1 := hgrid_mem (k + 1) hk
      have hk0 := hgrid_mem k hk.le
      have hkle := hgrid_le k
      have hu_bds := util_diff_bounds_of_isSingleParamIC hic hk0 hk1
      have hint_sub : IntervalIntegrable x volume (grid k) (grid (k + 1)) :=
        monotoneOn_intervalIntegrable_of_mem hmon hk0 hk1
      have hF_lo : (grid (k + 1) - grid k) * x (grid k) ≤ ∫ r in grid k..grid (k + 1), x r := by
        calc (grid (k + 1) - grid k) * x (grid k)
            = ∫ _ in grid k..grid (k + 1), x (grid k) := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ r in grid k..grid (k + 1), x r :=
              intervalIntegral.integral_mono_on hkle intervalIntegrable_const hint_sub
                fun r hr ↦ hmon hk0 ⟨hk0.1.trans hr.1, hr.2.trans hk1.2⟩ hr.1
      have hF_hi :
          ∫ r in grid k..grid (k + 1), x r ≤ (grid (k + 1) - grid k) * x (grid (k + 1)) := by
        calc ∫ r in grid k..grid (k + 1), x r
            ≤ ∫ _ in grid k..grid (k + 1), x (grid (k + 1)) :=
              intervalIntegral.integral_mono_on hkle hint_sub intervalIntegrable_const
                fun r hr ↦ hmon ⟨hk0.1.trans hr.1, hr.2.trans hk1.2⟩ hk1 hr.2
          _ = (grid (k + 1) - grid k) * x (grid (k + 1)) := by
              rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [hF_diff k hk]
      have hstep_len : grid (k + 1) - grid k = (θ - a) / n := by
        simp only [grid, Nat.cast_succ]; ring
      rw [hstep_len] at hu_bds hF_lo hF_hi
      rw [abs_le]
      constructor <;> linarith [hu_bds.1, hu_bds.2, hF_lo, hF_hi]
    have htele_u : ∑ k ∈ range n, (u (grid (k + 1)) - u (grid k)) = u (grid n) - u (grid 0) :=
      Finset.sum_range_sub (fun k ↦ u (grid k)) n
    have htele_F : ∑ k ∈ range n, (F (grid (k + 1)) - F (grid k)) = F (grid n) - F (grid 0) :=
      Finset.sum_range_sub (fun k ↦ F (grid k)) n
    have htele_x : ∑ k ∈ range n, (x (grid (k + 1)) - x (grid k)) = x (grid n) - x (grid 0) :=
      Finset.sum_range_sub (fun k ↦ x (grid k)) n
    have hF0 : F a = 0 := by simp [F]
    calc |(u θ - u a) - F θ|
        = |∑ k ∈ range n, ((u (grid (k + 1)) - u (grid k)) - (F (grid (k + 1)) - F (grid k)))| := by
            rw [Finset.sum_sub_distrib, htele_u, htele_F, hgrid0, hgridn, hF0, sub_zero]
      _ ≤ ∑ k ∈ range n, |(u (grid (k + 1)) - u (grid k)) - (F (grid (k + 1)) - F (grid k))| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range n, ((θ - a) / n) * (x (grid (k + 1)) - x (grid k)) :=
            Finset.sum_le_sum fun k hk ↦ hcell k (Finset.mem_range.mp hk)
      _ = ((θ - a) / n) * (x θ - x a) := by
            rw [← Finset.mul_sum, htele_x, hgrid0, hgridn]
  have hzero : |(u θ - u a) - F θ| = 0 := by
    refine le_antisymm ?_ (abs_nonneg _)
    by_contra hpos
    push Not at hpos
    have hlim : Filter.Tendsto (fun n : ℕ ↦ (θ - a) / n * (x θ - x a)) Filter.atTop (nhds 0) := by
      have hdiv : Filter.Tendsto (fun n : ℕ ↦ (θ - a) / (n : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      simpa using hdiv.mul_const (x θ - x a)
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
      ((Metric.tendsto_nhds.mp hlim) |(u θ - u a) - F θ| hpos)
    have h1 := hstep_bound (max N 1) (Nat.lt_of_lt_of_le Nat.zero_lt_one (le_max_right N 1))
    have h2 := hN (max N 1) (le_max_left N 1)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (div_nonneg (sub_nonneg.mpr haθ)
      (Nat.cast_nonneg _)) (sub_nonneg.mpr (hmon ⟨le_rfl, hab⟩ hθ haθ)))] at h2
    linarith
  exact sub_eq_zero.mp (abs_eq_zero.mp hzero)

/-- **Myerson's Lemma (`10.24`, Myerson 1981).** On any compact interval `[a, b]`, a
single-parameter mechanism `(x, p)` is incentive compatible if and only if the allocation rule `x`
is monotone nondecreasing on `[a, b]` and the payment satisfies Myerson's integral identity
`p θ = p a + θ * x θ - a * x a - ∫ t in a..θ, x t` for every `θ ∈ [a, b]`. -/
@[main_result, folklore]
theorem myerson_ic_iff_monotone_and_integral {x p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b) :
    IsSingleParamIC x p a b ↔
      MonotoneOn x (Icc a b) ∧
        ∀ θ ∈ Icc a b, p θ = p a + θ * x θ - a * x a - ∫ t in a..θ, x t := by
  constructor
  · intro hic
    refine ⟨monotoneOn_of_isSingleParamIC hic, fun θ hθ ↦ ?_⟩
    have hu := myerson_util_eq_integral hab hic hθ
    linarith
  · rintro ⟨hmon, hp⟩ θ hθ θ' hθ'
    have hpθ := hp θ hθ
    have hpθ' := hp θ' hθ'
    have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
    have hintθ' : IntervalIntegrable x volume a θ' :=
      monotoneOn_intervalIntegrable_of_mem hmon ha_mem hθ'
    have hint_θ'θ : IntervalIntegrable x volume θ' θ :=
      monotoneOn_intervalIntegrable_of_mem hmon hθ' hθ
    have hadj : (∫ t in a..θ, x t) - (∫ t in a..θ', x t) = ∫ t in θ'..θ, x t :=
      sub_eq_iff_eq_add'.mpr (intervalIntegral.integral_add_adjacent_intervals hintθ' hint_θ'θ).symm
    have hdiff : (θ * x θ - p θ) - (θ * x θ' - p θ') =
        (∫ t in θ'..θ, x t) - (θ - θ') * x θ' := by
      rw [hpθ, hpθ']
      linarith [hadj]
    rcases le_total θ' θ with hle | hge
    · have hint_sub : IntervalIntegrable x volume θ' θ := hint_θ'θ
      have hlo : (θ - θ') * x θ' ≤ ∫ t in θ'..θ, x t := by
        calc (θ - θ') * x θ' = ∫ _ in θ'..θ, x θ' := by
                rw [intervalIntegral.integral_const, smul_eq_mul]
          _ ≤ ∫ t in θ'..θ, x t :=
              intervalIntegral.integral_mono_on hle intervalIntegrable_const hint_sub
                fun t ht ↦ hmon hθ' ⟨hθ'.1.trans ht.1, ht.2.trans hθ.2⟩ ht.1
      linarith
    · have hint_sub : IntervalIntegrable x volume θ θ' :=
        monotoneOn_intervalIntegrable_of_mem hmon hθ hθ'
      have hhi : ∫ t in θ..θ', x t ≤ (θ' - θ) * x θ' := by
        calc ∫ t in θ..θ', x t ≤ ∫ _ in θ..θ', x θ' :=
              intervalIntegral.integral_mono_on hge hint_sub intervalIntegrable_const
                fun t ht ↦ hmon ⟨hθ.1.trans ht.1, ht.2.trans hθ'.2⟩ hθ' ht.2
          _ = (θ' - θ) * x θ' := by rw [intervalIntegral.integral_const, smul_eq_mul]
      rw [intervalIntegral.integral_symm θ' θ] at hhi
      linarith

/-- **Myerson virtual-surplus expected payment formula (`10.24`, Myerson 1981).** In any
single-parameter IC mechanism `(x, p)` on `[a, b]` where types follow a distribution with CDF
`F` (`F a = 0`, `F b = 1`) and continuous density `f` (`HasDerivAt F (f v) v`), the expected
payment equals the initial rent `p a - a * x a` plus the expected virtual valuation weighted by
allocation `∫ v in a..b, (v * f v - (1 - F v)) * x v`. -/
@[main_result, folklore]
theorem myerson_expectedPayment_eq_virtualSurplus {x p F f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hic : IsSingleParamIC x p a b)
    (hF_deriv : ∀ v ∈ Icc a b, HasDerivAt F (f v) v) (hf_cont : ContinuousOn f (Icc a b))
    (hFa : F a = 0) (hFb : F b = 1) :
    ∫ v in a..b, p v * f v =
      (p a - a * x a) + ∫ v in a..b, (v * f v - (1 - F v)) * x v := by
  obtain ⟨hmon, hp⟩ := (myerson_ic_iff_monotone_and_integral hab).mp hic
  have ha_mem : a ∈ Icc a b := ⟨le_rfl, hab⟩
  have hb_mem : b ∈ Icc a b := ⟨hab, le_rfl⟩
  have hint_x : IntervalIntegrable x volume a b :=
    monotoneOn_intervalIntegrable_of_mem hmon ha_mem hb_mem
  have hint_f : IntervalIntegrable f volume a b :=
    hf_cont.intervalIntegrable_of_Icc hab
  have hf_int_on : IntegrableOn f (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_f
  have hx_int_on : IntegrableOn x (Ioc a b) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hint_x
  have hprod_int : Integrable (fun z : ℝ × ℝ ↦ f z.1 * x z.2)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    hf_int_on.mul_prod hx_int_on
  let S : Set (ℝ × ℝ) := {z : ℝ × ℝ | z.2 ≤ z.1}
  have hS_meas : MeasurableSet S :=
    (isClosed_le continuous_snd continuous_fst).measurableSet
  let g : ℝ → ℝ → ℝ := fun v t ↦ S.indicator (fun z : ℝ × ℝ ↦ f z.1 * x z.2) (v, t)
  have hg_int : Integrable (Function.uncurry g)
      ((volume.restrict (Ioc a b)).prod (volume.restrict (Ioc a b))) :=
    hprod_int.indicator hS_meas
  have hswap := MeasureTheory.integral_integral_swap hg_int
  have hLHS_rew : ∫ v : ℝ, (∫ t : ℝ, g v t
        ∂(volume.restrict (Ioc a b))) ∂(volume.restrict (Ioc a b)) =
      ∫ v in a..b, f v * ∫ t in a..v, x t := by
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
    have hsplit : ∫ t in Ioc a b, g v t =
        ∫ t in Ioc a b, (Ioc a v).indicator (fun t ↦ f v * x t) t := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
      by_cases htv : t ≤ v
      · have hS_mem : (v, t) ∈ S := htv
        have ht_av : t ∈ Ioc a v := ⟨ht.1, htv⟩
        simp [g, S, hS_mem, ht_av]
      · have hS_nmem : (v, t) ∉ S := htv
        have ht_av : t ∉ Ioc a v := fun h ↦ htv h.2
        simp [g, S, hS_nmem, ht_av]
    rw [hsplit, MeasureTheory.setIntegral_indicator measurableSet_Ioc,
      inter_eq_right.mpr (Ioc_subset_Ioc_right hv.2),
      MeasureTheory.integral_const_mul, intervalIntegral.integral_of_le hv.1.le]
  have hRHS_rew : ∫ t : ℝ, (∫ v : ℝ, g v t
        ∂(volume.restrict (Ioc a b))) ∂(volume.restrict (Ioc a b)) =
      ∫ t in a..b, (1 - F t) * x t := by
    rw [intervalIntegral.integral_of_le hab]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t ht ↦ ?_
    have hsplit : ∫ v in Ioc a b, g v t =
        ∫ v in Ioc a b, (Icc t b).indicator (fun v ↦ f v * x t) v := by
      refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun v hv ↦ ?_
      by_cases htv : t ≤ v
      · have hS_mem : (v, t) ∈ S := htv
        have hv_tb : v ∈ Icc t b := ⟨htv, hv.2⟩
        simp [g, S, hS_mem, hv_tb]
      · have hS_nmem : (v, t) ∉ S := htv
        have hv_tb : v ∉ Icc t b := fun h ↦ htv h.1
        simp [g, S, hS_nmem, hv_tb]
    have hint_ft : ∫ v in t..b, f v = 1 - F t := by
      have hf_sub : IntervalIntegrable f volume t b :=
        (hf_cont.mono (Icc_subset_Icc ht.1.le le_rfl)).intervalIntegrable_of_Icc ht.2
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv ↦ hF_deriv v (by
          rw [uIcc_of_le ht.2] at hv; exact ⟨ht.1.le.trans hv.1, hv.2⟩)) hf_sub, hFb]
    rw [hsplit, MeasureTheory.setIntegral_indicator measurableSet_Icc,
      inter_eq_right.mpr (Icc_subset_Ioc_left ht.1), MeasureTheory.integral_Icc_eq_integral_Ioc,
      MeasureTheory.integral_mul_const, ← intervalIntegral.integral_of_le ht.2, hint_ft]
  have hfubini : ∫ v in a..b, f v * ∫ t in a..v, x t = ∫ t in a..b, (1 - F t) * x t := by
    rw [← hLHS_rew, hswap, hRHS_rew]
  have hF_cont : ContinuousOn F (Icc a b) := fun v hv ↦
    (hF_deriv v hv).continuousAt.continuousWithinAt
  have hI1 : IntervalIntegrable (fun v ↦ (p a - a * x a) * f v) volume a b :=
    hint_f.const_mul _
  have hI2 : IntervalIntegrable (fun v ↦ v * f v * x v) volume a b :=
    hint_x.continuousOn_mul (by
      rw [uIcc_of_le hab]
      exact continuousOn_id.mul hf_cont)
  have hx_bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc a b, ‖x t‖ ≤ C := by
    refine ⟨max |x a| |x b|, le_max_of_le_left (abs_nonneg _), fun t ht ↦ ?_⟩
    have hax : x a ≤ x t := hmon ha_mem ht ht.1
    have hxb : x t ≤ x b := hmon ht hb_mem ht.2
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [neg_abs_le (x a), le_max_left |x a| |x b|]
    · linarith [le_abs_self (x b), le_max_right |x a| |x b|]
  have hG_cont : ContinuousOn (fun v ↦ ∫ t in a..v, x t) (uIcc a b) := by
    rw [uIcc_of_le hab, Metric.continuousOn_iff]
    obtain ⟨C, hC_nn, hC⟩ := hx_bound
    intro v hv ε hε
    let δ := ε / (C + 1)
    have hC1 : 0 < C + 1 := by linarith
    refine ⟨δ, div_pos hε hC1, fun w hw hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hint_av : IntervalIntegrable x volume a v :=
      monotoneOn_intervalIntegrable_of_mem hmon ha_mem hv
    have hint_vw : IntervalIntegrable x volume v w :=
      monotoneOn_intervalIntegrable_of_mem hmon hv hw
    have hadj : (∫ t in a..w, x t) - (∫ t in a..v, x t) = ∫ t in v..w, x t := by
      have hsum := intervalIntegral.integral_add_adjacent_intervals hint_av hint_vw
      linarith
    rw [hadj]
    have hbound : ‖∫ t in v..w, x t‖ ≤ C * |w - v| :=
      intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦
        hC t (by
          rcases le_total v w with h | h
          · rw [uIoc_of_le h] at ht; exact ⟨hv.1.trans ht.1.le, ht.2.trans hw.2⟩
          · rw [uIoc_of_ge h] at ht; exact ⟨hw.1.trans ht.1.le, ht.2.trans hv.2⟩)
    rw [Real.norm_eq_abs] at hbound
    calc |∫ t in v..w, x t| ≤ C * |w - v| := hbound
      _ ≤ C * δ := mul_le_mul_of_nonneg_left hdist.le hC_nn
      _ = C / (C + 1) * ε := by simp only [δ]; ring
      _ < 1 * ε := mul_lt_mul_of_pos_right ((div_lt_one hC1).mpr (by linarith)) hε
      _ = ε := one_mul ε
  have hI3 : IntervalIntegrable (fun v ↦ f v * ∫ t in a..v, x t) volume a b :=
    hint_f.mul_continuousOn hG_cont
  have hI4 : IntervalIntegrable (fun v ↦ (1 - F v) * x v) volume a b :=
    hint_x.continuousOn_mul (by
      rw [uIcc_of_le hab]
      exact continuousOn_const.sub hF_cont)
  have hcong : ∫ v in a..b, p v * f v =
      ∫ v in a..b, ((p a - a * x a) * f v + (v * f v * x v - f v * ∫ t in a..v, x t)) := by
    refine intervalIntegral.integral_congr fun v hv ↦ ?_
    rw [uIcc_of_le hab] at hv
    rw [hp v hv]
    ring
  have hf_int_val : ∫ v in a..b, f v = 1 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun v hv ↦ hF_deriv v (by rwa [uIcc_of_le hab] at hv)) hint_f, hFb, hFa, sub_zero]
  rw [hcong, intervalIntegral.integral_add hI1 (hI2.sub hI3),
    intervalIntegral.integral_sub hI2 hI3, intervalIntegral.integral_const_mul,
    hf_int_val, mul_one, hfubini, ← intervalIntegral.integral_sub hI2 hI4]
  congr 1
  refine intervalIntegral.integral_congr fun v _ ↦ ?_
  ring

end MyersonLemma

section AuctionTheory

/-! ### Single-item second-price (Vickrey) auction and Revenue Equivalence (`10.25`) -/

/-- Highest bid among all bidders other than `i` (equal to `0` if `i` is the unique bidder). -/
noncomputable def otherMaxBid {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) : ℝ :=
  if h : (univ.erase i).Nonempty then (univ.erase i).sup' h b else 0

/-- Second-price (Vickrey) payment rule for any tie-breaking winner selector `winner`:
only the winner pays, and pays `otherMaxBid b (winner b)`. -/
noncomputable def vickreyPay {ι : Type*} [Fintype ι] [DecidableEq ι]
    (winner : (ι → ℝ) → ι) (b : ι → ℝ) (i : ι) : ℝ :=
  if winner b = i then otherMaxBid b i else 0

/-- Utility of bidder `i` with true value `vi` under Vickrey auction with bid profile `b`. -/
noncomputable def vickreyUtil {ι : Type*} [Fintype ι] [DecidableEq ι]
    (winner : (ι → ℝ) → ι) (i : ι) (vi : ℝ) (b : ι → ℝ) : ℝ :=
  (if winner b = i then vi else 0) - vickreyPay winner b i

private lemma otherMaxBid_update_self {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : ι → ℝ) (i : ι) (bi' : ℝ) :
    otherMaxBid (Function.update b i bi') i = otherMaxBid b i := by
  dsimp only [otherMaxBid]
  split_ifs with h
  · refine Finset.sup'_congr h rfl fun j hj ↦ ?_
    exact Function.update_of_ne (Finset.ne_of_mem_erase hj) _ _
  · rfl

/-- **Vickrey second-price auction theorem (`10.25`, Vickrey 1961).** For any finite
bidder set and any maximal-bid tie-breaking rule `winner` (`∀ b j, b j ≤ b (winner b)`):
1. **DSIC**: truthful bidding `b_i = v_i` is a dominant strategy for every bidder `i`;
2. **Efficiency**: truthful bidding allocates the item to a maximum-value bidder;
3. **No positive transfers & IR**: payments are nonnegative when bids are nonnegative, and
   truthful utility is always nonnegative (`0 ≤ vickreyUtil`). -/
@[main_result, folklore]
theorem vickrey_dsic_efficient_ir {ι : Type*} [Fintype ι] [DecidableEq ι]
    (winner : (ι → ℝ) → ι) (hwinner : ∀ (b : ι → ℝ) (j : ι), b j ≤ b (winner b)) :
    (∀ (i : ι) (vi : ℝ) (b : ι → ℝ) (bi' : ℝ),
      vickreyUtil winner i vi (Function.update b i bi') ≤
        vickreyUtil winner i vi (Function.update b i vi)) ∧
    (∀ (v : ι → ℝ) (j : ι), v j ≤ v (winner v)) ∧
    (∀ (b : ι → ℝ), (∀ j, 0 ≤ b j) → ∀ i, 0 ≤ vickreyPay winner b i) ∧
    (∀ (i : ι) (vi : ℝ), 0 ≤ vi → ∀ (b : ι → ℝ),
      0 ≤ vickreyUtil winner i vi (Function.update b i vi)) := by
  have hdsic : ∀ (i : ι) (vi : ℝ) (b : ι → ℝ) (bi' : ℝ),
      vickreyUtil winner i vi (Function.update b i bi') ≤
        vickreyUtil winner i vi (Function.update b i vi) := by
    intro i vi b bi'
    dsimp only [vickreyUtil, vickreyPay]
    rw [otherMaxBid_update_self, otherMaxBid_update_self]
    by_cases hne : (univ.erase i).Nonempty
    · have hle_max : ∀ c : ℝ,
          ((if winner (Function.update b i c) = i then vi else 0) -
            if winner (Function.update b i c) = i then otherMaxBid b i else 0) ≤
            max (vi - otherMaxBid b i) 0 := fun c ↦ by
        split_ifs
        · exact le_max_left _ _
        · simp
      have htruth : ((if winner (Function.update b i vi) = i then vi else 0) -
            if winner (Function.update b i vi) = i then otherMaxBid b i else 0) =
            max (vi - otherMaxBid b i) 0 := by
        by_cases hwin : winner (Function.update b i vi) = i
        · simp only [hwin, ↓reduceIte]
          have hge : otherMaxBid b i ≤ vi := by
            simp only [otherMaxBid, hne, ↓reduceDIte, Finset.sup'_le_iff]
            intro j hj
            have hmax := hwinner (Function.update b i vi) j
            rwa [hwin, Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
              at hmax
          exact (max_eq_left (sub_nonneg.mpr hge)).symm
        · simp only [hwin, ↓reduceIte, sub_self]
          have hle : vi ≤ otherMaxBid b i := by
            let w := winner (Function.update b i vi)
            have hw_ne : w ≠ i := hwin
            have hw_mem : w ∈ univ.erase i := mem_erase.mpr ⟨hw_ne, mem_univ w⟩
            have hmax := hwinner (Function.update b i vi) i
            rw [Function.update_self, Function.update_of_ne hw_ne] at hmax
            simp only [otherMaxBid, hne, ↓reduceDIte]
            exact le_trans hmax (Finset.le_sup' b hw_mem)
          exact (max_eq_right (sub_nonpos.mpr hle)).symm
      exact (hle_max bi').trans_eq htruth.symm
    · have hw1 : winner (Function.update b i bi') = i := by
        by_contra hne_w
        exact hne ⟨winner (Function.update b i bi'), mem_erase.mpr ⟨hne_w, mem_univ _⟩⟩
      have hw2 : winner (Function.update b i vi) = i := by
        by_contra hne_w
        exact hne ⟨winner (Function.update b i vi), mem_erase.mpr ⟨hne_w, mem_univ _⟩⟩
      simp [hw1, hw2]
  refine ⟨hdsic, fun v j ↦ hwinner v j, fun b hb i ↦ ?_, fun i vi hvi b ↦ ?_⟩
  · dsimp only [vickreyPay, otherMaxBid]
    split_ifs with hwin hne
    · exact le_trans (hb _) (Finset.le_sup' b hne.choose_spec)
    · exact le_rfl
    · exact le_rfl
  · dsimp only [vickreyUtil, vickreyPay]
    by_cases hwin : winner (Function.update b i vi) = i
    · simp only [hwin, ↓reduceIte, otherMaxBid_update_self]
      by_cases hne : (univ.erase i).Nonempty
      · have hge : otherMaxBid b i ≤ vi := by
          simp only [otherMaxBid, hne, ↓reduceDIte, Finset.sup'_le_iff]
          intro j hj
          have hmax := hwinner (Function.update b i vi) j
          rwa [hwin, Function.update_self, Function.update_of_ne (Finset.ne_of_mem_erase hj)]
            at hmax
        linarith
      · simp only [otherMaxBid, hne, ↓reduceDIte, sub_zero]
        exact hvi
    · simp [hwin]

/-- **Revenue Equivalence Theorem (`10.25`, Vickrey 1961 / Myerson 1981).** Any two
incentive-compatible single-parameter mechanisms `(x₁, p₁)` and `(x₂, p₂)` on `[a, b]` with
identical allocation rule on `[a, b]` (`∀ θ ∈ Icc a b, x₁ θ = x₂ θ`) and identical lowest-type
payment `p₁ a = p₂ a` charge identical payments `p₁ θ = p₂ θ` everywhere on `[a, b]`, and hence
yield the exact same expected revenue against any type density `f`. -/
@[main_result, folklore]
theorem revenue_equivalence {x₁ p₁ x₂ p₂ f : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hic₁ : IsSingleParamIC x₁ p₁ a b) (hic₂ : IsSingleParamIC x₂ p₂ a b)
    (hx_eq : ∀ θ ∈ Icc a b, x₁ θ = x₂ θ) (hp_a : p₁ a = p₂ a) :
    (∀ θ ∈ Icc a b, p₁ θ = p₂ θ) ∧
      (∫ θ in a..b, p₁ θ * f θ = ∫ θ in a..b, p₂ θ * f θ) := by
  have hp₁ := ((myerson_ic_iff_monotone_and_integral hab).mp hic₁).2
  have hp₂ := ((myerson_ic_iff_monotone_and_integral hab).mp hic₂).2
  have hpeq : ∀ θ ∈ Icc a b, p₁ θ = p₂ θ := fun θ hθ ↦ by
    rw [hp₁ θ hθ, hp₂ θ hθ, hp_a, hx_eq a ⟨le_rfl, hab⟩, hx_eq θ hθ]
    have hint : ∫ t in a..θ, x₁ t = ∫ t in a..θ, x₂ t :=
      intervalIntegral.integral_congr fun t ht ↦ by
        rw [uIcc_of_le hθ.1] at ht
        exact hx_eq t ⟨ht.1, ht.2.trans hθ.2⟩
    rw [hint]
  refine ⟨hpeq, intervalIntegral.integral_congr fun θ hθ ↦ ?_⟩
  rw [uIcc_of_le hab] at hθ
  rw [hpeq θ hθ]

/-- **Two-bidder `Uniform[0, 1]` first-price vs. second-price revenue equivalence (`10.25`).**
In a two-bidder symmetric `Uniform[0, 1]` private-value auction, both the first-price equilibrium
payment rule `p_FP(v) = v * (v / 2)` (bidding `v / 2` and winning with probability `v`) and the
second-price Vickrey payment rule `p_SP(v) = ∫ t in 0..v, t` (`= v^2 / 2`) are incentive
compatible for the efficient allocation `x(v) = v`, and both yield exact expected total revenue
`2 * (1 / 6) = 1 / 3`. -/
@[main_result, folklore]
theorem uniform_twoBidder_first_eq_second_revenue :
    let x : ℝ → ℝ := fun v ↦ v
    let pFP : ℝ → ℝ := fun v ↦ v * (v / 2)
    let pSP : ℝ → ℝ := fun v ↦ ∫ t in (0 : ℝ)..v, t
    IsSingleParamIC x pFP 0 1 ∧
      IsSingleParamIC x pSP 0 1 ∧
      (2 * ∫ v in (0 : ℝ)..1, pFP v = 1 / 3) ∧
      (2 * ∫ v in (0 : ℝ)..1, pSP v = 1 / 3) := by
  intro x pFP pSP
  have hx_mon : MonotoneOn x (Icc 0 1) := fun _ _ _ _ hst ↦ hst
  have hpSP_eq : ∀ v : ℝ, pSP v = v ^ 2 / 2 := fun v ↦ by
    simp only [pSP]
    rw [integral_id]
    ring
  have hpFP_eq : ∀ v : ℝ, pFP v = v ^ 2 / 2 := fun v ↦ by
    simp only [pFP]; ring
  have hicFP : IsSingleParamIC x pFP 0 1 := by
    rw [myerson_ic_iff_monotone_and_integral zero_le_one]
    refine ⟨hx_mon, fun θ _ ↦ ?_⟩
    simp only [pFP, x, mul_zero, sub_zero, zero_mul]
    rw [integral_id]
    ring
  have hicSP : IsSingleParamIC x pSP 0 1 := by
    rw [myerson_ic_iff_monotone_and_integral zero_le_one]
    refine ⟨hx_mon, fun θ _ ↦ ?_⟩
    simp only [pSP, x, mul_zero, sub_zero, intervalIntegral.integral_same]
    rw [integral_id]
    ring
  have hrevSP : 2 * ∫ v in (0 : ℝ)..1, pSP v = 1 / 3 := by
    have hcon : ∫ v in (0 : ℝ)..1, pSP v = ∫ v in (0 : ℝ)..1, (v ^ 2 / 2) :=
      intervalIntegral.integral_congr fun v _ ↦ hpSP_eq v
    rw [hcon, intervalIntegral.integral_div, integral_pow]
    norm_num
  have hrevFP : 2 * ∫ v in (0 : ℝ)..1, pFP v = 1 / 3 := by
    have hcon : ∫ v in (0 : ℝ)..1, pFP v = ∫ v in (0 : ℝ)..1, pSP v :=
      intervalIntegral.integral_congr fun v _ ↦ (hpFP_eq v).trans (hpSP_eq v).symm
    rw [hcon, hrevSP]
  exact ⟨hicFP, hicSP, hrevFP, hrevSP⟩

end AuctionTheory

end OptimizationDynamics.Game
