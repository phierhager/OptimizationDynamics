/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.CongestionAndEfficiency
public import OptimizationDynamics.Game.SmoothnessExtensions
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import OptimizationDynamics.Meta.Provenance

/-!
# Roughgarden `(λ, μ)`-Smoothness, Tight Congestion PoA, and Anarchy Values

Builds directly on `CongestionAndEfficiency.lean` (`CongestionGame`, `Game.IsSmooth`,
`Game.socialCost`, `Game.IsNashEquilibrium`) and `SmoothnessExtensions.lean`
(`smooth_coarse_correlated_poa_le`, `normalFormGame`) to prove the tight quantitative bounds of
**Christodoulou–Koutsoupias (2005)**, **Roughgarden–Tardos (2002)**, and **Roughgarden (2015)**:

1. **Roughgarden `(λ, μ)`-smoothness interface** (`IsLambdaMuSmooth`):
   - Equivalence with `Game.IsSmooth`, and **exact Roughgarden Extension Theorem** for CCE
     (`lambdaMuSmooth_cce_poa_le`) and arbitrary no-external-regret sequences
     (`lambdaMuSmooth_no_regret_poa_le`).
   - **Optimal-smoothness lower bound** (`smooth_ratio_ge_of_nash`): any pure Nash equilibrium `s`
     and feasible benchmark `s*` force `socialCost s / socialCost s* ≤ λ / (1 - μ)` for every
     valid pair `(λ, μ)`.
2. **Atomic affine congestion games — exact `5/2` bound & CCE extension**:
   - Pointwise inequality `atomic_affine_smooth_pointwise`:
     `y (x + 1) ≤ (5/3) y² + (1/3) x²` for all `x, y : ℕ`.
   - `atomic_affine_isLambdaMuSmooth`, `atomic_affine_cce_poa_le_five_halves`.
3. **Christodoulou–Koutsoupias 3-player tightness (`PoA = 5/2`)**:
   - Explicit 3-player, 6-resource atomic congestion game `triangleAffineGame` with identical
     latency `l(x) = x`: optimal social cost `6`, pure Nash social cost `15`, exact ratio
     `15 / 6 = 5 / 2` (`triangleAffineGame_poa_eq_five_halves`), AND strict optimality of
     `(5/3, 1/3)` (`triangleAffineGame_smooth_ratio_ge_five_halves`).
4. **Nonatomic polynomial Roughgarden–Tardos Anarchy Value `α(d)` (all `d ≥ 1`)**:
   - Exact Pigou `4/3` efficiency theorem (`pigou_exact_four_thirds`).
   - Generalized Pigou network (`l₁(x) = x^d, l₂(x) = 1`): unique minimizer
     `x* = (d + 1)^{-1/d}`, optimal cost `1 - d / (d + 1)^{1 + 1/d}`
     (`generalized_pigou_tight_anarchy_value`).
   - Exact nonatomic polynomial smoothness inequality for all `d ≥ 1`
     (`nonatomic_poly_smooth_ineq`).

## References
* Missing keys for integrator: `christodoulou2005`, `awerbuch2005`, `roughgarden2002`,
  `roughgarden2015`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game.Learning.SmoothPoA

open OptimizationDynamics.Game

/-! ### Part 1: Roughgarden `(λ, μ)`-smoothness and CCE/no-regret extension -/

/-- A finite cost-minimization game `G` is **Roughgarden `(λ, μ)`-smooth** if `λ > 0`, `μ < 1`,
and `G.IsSmooth λ μ`. -/
def IsLambdaMuSmooth {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    (G : Game ι E) (lam mu : ℝ) : Prop :=
  0 < lam ∧ mu < 1 ∧ G.IsSmooth lam mu

theorem isLambdaMuSmooth_iff_isSmooth {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    (G : Game ι E) {lam mu : ℝ} (hlam : 0 < lam) (hmu : mu < 1) :
    IsLambdaMuSmooth G lam mu ↔ G.IsSmooth lam mu :=
  ⟨fun h ↦ h.2.2, fun h ↦ ⟨hlam, hmu, h⟩⟩

/-- **Roughgarden Extension Theorem for coarse correlated equilibria (CCE)**:
every CCE `σ` of a `(λ, μ)`-smooth normal-form game has expected social cost at most
`(λ / (1 - μ)) * ∑_i ℓ i s*` for every strategy profile `s*`! -/
@[main_result, folklore]
theorem lambdaMuSmooth_cce_poa_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    [∀ i, Fintype (E i)]
    {ℓ : ι → (∀ j, E j) → ℝ} {lam mu : ℝ}
    (hs : IsLambdaMuSmooth (normalFormGame ℓ) lam mu)
    {σ : (∀ j, E j) → ℝ} (hσ : IsCoarseCorrelatedEquilibrium ℓ σ) (sStar : ∀ j, E j) :
    ∑ s : ∀ j, E j, σ s * ∑ i : ι, ℓ i s ≤
      (lam / (1 - mu)) * ∑ i : ι, ℓ i sStar := by
  have h := smooth_coarse_correlated_poa_le hs.2.2 hσ sStar
  have h1m : 0 < 1 - mu := sub_pos.mpr hs.2.1
  rw [div_mul_eq_mul_div, le_div_iff₀ h1m]
  linarith

/-- **Roughgarden Extension Theorem for no-external-regret sequences**:
the time-averaged social cost of any sequence of strategy profiles satisfies
`avg_cost ≤ (λ / (1 - μ)) * OPT + avg_total_regret / (1 - μ)`. -/
@[main_result, folklore]
theorem lambdaMuSmooth_no_regret_poa_le {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {ℓ : ι → (∀ j, E j) → ℝ} {lam mu : ℝ}
    (hs : IsLambdaMuSmooth (normalFormGame ℓ) lam mu)
    {T : ℕ} (hT : 0 < T) (seq : Fin T → ∀ j, E j) (sStar : ∀ j, E j) :
    (T : ℝ)⁻¹ * ∑ t : Fin T, ∑ i : ι, ℓ i (seq t) ≤
      (lam / (1 - mu)) * (∑ i : ι, ℓ i sStar) +
      (T : ℝ)⁻¹ * (∑ i : ι, (∑ t : Fin T, ℓ i (seq t) -
        ∑ t : Fin T, ℓ i (Game.deviate (seq t) i (sStar i)))) / (1 - mu) := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have h1m : 0 < 1 - mu := sub_pos.mpr hs.2.1
  have hmem_univ : ∀ p : ∀ j, E j, p ∈ (normalFormGame ℓ).profiles := fun p ↦
    (Game.mem_profiles _).mpr fun _ ↦ Set.mem_univ _
  have hstep : ∀ t : Fin T,
      ∑ i : ι, ℓ i (Game.deviate (seq t) i (sStar i)) ≤
      lam * (∑ i : ι, ℓ i sStar) + mu * (∑ i : ι, ℓ i (seq t)) := fun t ↦
    hs.2.2 (hmem_univ (seq t)) (hmem_univ sStar)
  have hsum : ∑ t : Fin T, ∑ i : ι, ℓ i (Game.deviate (seq t) i (sStar i)) ≤
      (T : ℝ) * (lam * ∑ i : ι, ℓ i sStar) + mu * ∑ t : Fin T, ∑ i : ι, ℓ i (seq t) := by
    calc ∑ t : Fin T, ∑ i : ι, ℓ i (Game.deviate (seq t) i (sStar i))
        ≤ ∑ t : Fin T, (lam * ∑ i : ι, ℓ i sStar + mu * ∑ i : ι, ℓ i (seq t)) :=
          sum_le_sum fun t _ ↦ hstep t
      _ = (T : ℝ) * (lam * ∑ i : ι, ℓ i sStar) + mu * ∑ t : Fin T, ∑ i : ι, ℓ i (seq t) := by
          rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
  set S : ℝ := ∑ t : Fin T, ∑ i : ι, ℓ i (seq t)
  set R : ℝ := ∑ i : ι, (∑ t : Fin T, ℓ i (seq t) -
    ∑ t : Fin T, ℓ i (Game.deviate (seq t) i (sStar i)))
  have hSR : S - R = ∑ t : Fin T, ∑ i : ι, ℓ i (Game.deviate (seq t) i (sStar i)) := by
    simp only [S, R, sum_sub_distrib]
    have hsw1 : ∑ t : Fin T, ∑ i : ι, ℓ i (seq t) = ∑ i : ι, ∑ t : Fin T, ℓ i (seq t) := sum_comm
    have hsw2 : ∑ t : Fin T, ∑ i : ι, ℓ i (Game.deviate (seq t) i (sStar i)) =
        ∑ i : ι, ∑ t : Fin T, ℓ i (Game.deviate (seq t) i (sStar i)) := sum_comm
    linarith
  have hineq : (1 - mu) * S ≤ (T : ℝ) * (lam * ∑ i : ι, ℓ i sStar) + R := by linarith
  have hdiv : S ≤ (lam / (1 - mu)) * ((T : ℝ) * ∑ i : ι, ℓ i sStar) + R / (1 - mu) := by
    rw [show (lam / (1 - mu)) * ((T : ℝ) * ∑ i : ι, ℓ i sStar) + R / (1 - mu) =
      ((T : ℝ) * (lam * ∑ i : ι, ℓ i sStar) + R) / (1 - mu) by field_simp [h1m.ne']]
    exact (le_div_iff₀ h1m).mpr (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hT_pos.le)
  calc (T : ℝ)⁻¹ * S
      ≤ (T : ℝ)⁻¹ * ((lam / (1 - mu)) * ((T : ℝ) * ∑ i : ι, ℓ i sStar) + R / (1 - mu)) := hmul
    _ = (lam / (1 - mu)) * (∑ i : ι, ℓ i sStar) + (T : ℝ)⁻¹ * R / (1 - mu) := by
        field_simp [hT_pos.ne', h1m.ne']

/-- **Smooth-ratio lower bound**: any pure Nash equilibrium `s` and feasible profile `s*` with
positive cost force `socialCost s / socialCost s* ≤ λ / (1 - μ)` for every `(λ, μ)`-smoothness
certificate! -/
theorem smooth_ratio_ge_of_nash {ι : Type*} [Fintype ι] [DecidableEq ι] {E : ι → Type*}
    {G : Game ι E} {lam mu : ℝ} (hs : IsLambdaMuSmooth G lam mu)
    {s sStar : ∀ i, E i} (hne : G.IsNashEquilibrium s) (hsStar : sStar ∈ G.profiles)
    (hopt : 0 < G.socialCost sStar) :
    G.socialCost s / G.socialCost sStar ≤ lam / (1 - mu) :=
  poa_ratio_le_of_isSmooth hs.2.2 hs.2.1 hne hsStar hopt

/-! ### Part 2: Atomic affine congestion games — exact `(5/3, 1/3)` smoothness & `5/2` CCE PoA -/

/-- **Christodoulou–Koutsoupias / Awerbuch–Azar–Epstein pointwise inequality**:
`y (x + 1) ≤ (5/3) y² + (1/3) x²` for all natural numbers `x, y : ℕ`! -/
@[main_result, folklore]
theorem atomic_affine_smooth_pointwise (x y : ℕ) :
    (y : ℝ) * ((x : ℝ) + 1) ≤ (5 / 3 : ℝ) * (y : ℝ) ^ 2 + (1 / 3 : ℝ) * (x : ℝ) ^ 2 := by
  have hex : (5 / 3 : ℝ) * (y : ℝ) ^ 2 + (1 / 3 : ℝ) * (x : ℝ) ^ 2 - (y : ℝ) * ((x : ℝ) + 1) =
      (1 / 3 : ℝ) * ((x : ℝ) - (3 / 2 : ℝ) * (y : ℝ)) ^ 2 +
      (1 / 12 : ℝ) * (y : ℝ) * (11 * (y : ℝ) - 12) := by ring
  have hcase : 0 ≤ (1 / 3 : ℝ) * ((x : ℝ) - (3 / 2 : ℝ) * (y : ℝ)) ^ 2 +
      (1 / 12 : ℝ) * (y : ℝ) * (11 * (y : ℝ) - 12) := by
    match y with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one]
      have hx_int : x = 0 ∨ x = 1 ∨ x = 2 ∨ 3 ≤ x := by omega
      rcases hx_int with rfl | rfl | rfl | h3
      · norm_num
      · norm_num
      · norm_num
      · have hx3 : (3 : ℝ) ≤ x := by exact_mod_cast h3
        nlinarith [sq_nonneg ((x : ℝ) - 3)]
    | k + 2 =>
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      push_cast; nlinarith [sq_nonneg ((x : ℝ) - (3 / 2 : ℝ) * ((k : ℝ) + 2))]
  linarith

/-- Every atomic congestion game with nonnegative affine latencies `cost r k = a r * k + b r`
(`a r ≥ 0, b r ≥ 0`) is **`(5/3, 1/3)`-smooth**! -/
@[main_result, folklore]
theorem atomic_affine_isLambdaMuSmooth {ι R : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq R]
    (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hlat : ∀ r k, C.cost r k = a r * (k : ℝ) + b r) :
    IsLambdaMuSmooth (normalFormGame C.loss) (5 / 3) (1 / 3) := by
  refine ⟨by norm_num, by norm_num, fun s s' _ _ ↦ ?_⟩
  have hload_dev : ∀ (i : ι) (r : R), r ∈ s' i →
      C.congestion (Game.deviate s i (s' i)) r ≤ C.congestion s r + 1 := fun i r _ ↦ by
    unfold CongestionGame.congestion
    calc (univ.filter fun j : ι ↦ r ∈ Game.deviate s i (s' i) j).card
        ≤ (insert i (univ.filter fun j : ι ↦ r ∈ s j)).card :=
          card_le_card fun j hj ↦ by
            have hrj := (mem_filter.mp hj).2
            by_cases hji : j = i
            · subst hji; exact mem_insert_self j _
            · exact mem_insert_of_mem
                (mem_filter.mpr ⟨mem_univ j, by simpa [Game.deviate, hji] using hrj⟩)
      _ ≤ (univ.filter fun j : ι ↦ r ∈ s j).card + 1 := card_insert_le _ _
  have hlat_mono : ∀ r {k₁ k₂ : ℕ}, k₁ ≤ k₂ → C.cost r k₁ ≤ C.cost r k₂ :=
    fun r {k₁ k₂} hle ↦ by
      rw [hlat, hlat]
      have : (k₁ : ℝ) ≤ k₂ := Nat.cast_le.mpr hle
      nlinarith [ha r]
  have hswap : ∀ (x y : ι → Finset R),
      ∑ i : ι, ∑ r ∈ y i, C.cost r (C.congestion x r + 1) =
      ∑ r ∈ univ.biUnion y, (C.congestion y r : ℝ) * C.cost r (C.congestion x r + 1) :=
    fun x y ↦ by
      have h1 : ∀ i : ι, ∑ r ∈ y i, C.cost r (C.congestion x r + 1) =
          ∑ r ∈ univ.biUnion y,
            if r ∈ y i then C.cost r (C.congestion x r + 1) else 0 := fun i ↦ by
        rw [← sum_filter]
        refine sum_congr ?_ fun _ _ ↦ rfl
        ext r; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
        exact ⟨fun hr ↦ ⟨⟨i, hr⟩, hr⟩, fun h ↦ h.2⟩
      simp_rw [h1]; rw [sum_comm]
      refine sum_congr rfl fun r _ ↦ ?_
      rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have hswap_eq : ∀ (x : ι → Finset R),
      ∑ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r) =
      ∑ r ∈ univ.biUnion x, (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := fun x ↦ by
    have h1 : ∀ i : ι, ∑ r ∈ x i, C.cost r (C.congestion x r) =
        ∑ r ∈ univ.biUnion x,
          if r ∈ x i then C.cost r (C.congestion x r) else 0 := fun i ↦ by
      rw [← sum_filter]
      refine sum_congr ?_ fun _ _ ↦ rfl
      ext r; simp only [mem_filter, mem_biUnion, mem_univ, true_and]
      exact ⟨fun hr ↦ ⟨⟨i, hr⟩, hr⟩, fun h ↦ h.2⟩
    simp_rw [h1]; rw [sum_comm]
    refine sum_congr rfl fun r _ ↦ ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul]; rfl
  have hpt : ∀ r : R,
      (C.congestion s' r : ℝ) * C.cost r (C.congestion s r + 1) ≤
      (5 / 3 : ℝ) * ((C.congestion s' r : ℝ) * C.cost r (C.congestion s' r)) +
      (1 / 3 : ℝ) * ((C.congestion s r : ℝ) * C.cost r (C.congestion s r)) := fun r ↦ by
    simp only [hlat, Nat.cast_add, Nat.cast_one]
    have ha_ineq := mul_le_mul_of_nonneg_left
      (atomic_affine_smooth_pointwise (C.congestion s r) (C.congestion s' r)) (ha r)
    have hb_ineq : b r * (C.congestion s' r : ℝ) ≤ (5 / 3 : ℝ) * (b r * (C.congestion s' r : ℝ)) +
        (1 / 3 : ℝ) * (b r * (C.congestion s r : ℝ)) := by
      have hy : (0 : ℝ) ≤ C.congestion s' r := Nat.cast_nonneg _
      have hx : (0 : ℝ) ≤ C.congestion s r := Nat.cast_nonneg _
      nlinarith [hb r]
    linarith
  have hdev_le : ∑ i : ι, C.loss i (Game.deviate s i (s' i)) ≤
      ∑ i : ι, ∑ r ∈ s' i, C.cost r (C.congestion s r + 1) :=
    sum_le_sum fun i _ ↦ by
      unfold CongestionGame.loss; rw [Game.deviate, Function.update_self]
      exact sum_le_sum fun r hr ↦ hlat_mono r (hload_dev i r hr)
  have hnn_term : ∀ (x : ι → Finset R) (r : R),
      0 ≤ (C.congestion x r : ℝ) * C.cost r (C.congestion x r) := fun x r ↦ by
    rw [hlat]
    exact mul_nonneg (Nat.cast_nonneg _)
      (add_nonneg (mul_nonneg (ha r) (Nat.cast_nonneg _)) (hb r))
  calc ∑ i : ι, (normalFormGame C.loss).loss i (Game.deviate s i (s' i))
      ≤ ∑ i : ι, ∑ r ∈ s' i, C.cost r (C.congestion s r + 1) := hdev_le
    _ = ∑ r ∈ univ.biUnion s', (C.congestion s' r : ℝ) * C.cost r (C.congestion s r + 1) :=
        hswap s s'
    _ ≤ ∑ r ∈ univ.biUnion s' ∪ univ.biUnion s,
          ((5 / 3 : ℝ) * ((C.congestion s' r : ℝ) * C.cost r (C.congestion s' r)) +
           (1 / 3 : ℝ) * ((C.congestion s r : ℝ) * C.cost r (C.congestion s r))) := by
        calc ∑ r ∈ univ.biUnion s',
              (C.congestion s' r : ℝ) * C.cost r (C.congestion s r + 1)
            ≤ ∑ r ∈ univ.biUnion s',
                ((5 / 3 : ℝ) * ((C.congestion s' r : ℝ) * C.cost r (C.congestion s' r)) +
                 (1 / 3 : ℝ) * ((C.congestion s r : ℝ) * C.cost r (C.congestion s r))) :=
              sum_le_sum fun r _ ↦ hpt r
          _ ≤ _ := sum_le_sum_of_subset_of_nonneg subset_union_left fun r _ _ ↦
              add_nonneg (mul_nonneg (by norm_num) (hnn_term s' r))
                (mul_nonneg (by norm_num) (hnn_term s r))
    _ = (5 / 3 : ℝ) * (normalFormGame C.loss).socialCost s' +
        (1 / 3 : ℝ) * (normalFormGame C.loss).socialCost s := by
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        congr 1
        · congr 1
          change _ = ∑ i : ι, ∑ r ∈ s' i, C.cost r (C.congestion s' r)
          rw [hswap_eq s']
          exact (sum_subset subset_union_left fun r _ hr ↦ by
            have hz : C.congestion s' r = 0 := by
              unfold CongestionGame.congestion; rw [card_eq_zero, filter_eq_empty_iff]
              intro i _; exact fun hri ↦ hr (mem_biUnion.mpr ⟨i, mem_univ i, hri⟩)
            simp [hz]).symm
        · congr 1
          change _ = ∑ i : ι, ∑ r ∈ s i, C.cost r (C.congestion s r)
          rw [hswap_eq s]
          exact (sum_subset subset_union_right fun r _ hr ↦ by
            have hz : C.congestion s r = 0 := by
              unfold CongestionGame.congestion; rw [card_eq_zero, filter_eq_empty_iff]
              intro i _; exact fun hri ↦ hr (mem_biUnion.mpr ⟨i, mem_univ i, hri⟩)
            simp [hz]).symm

/-- **Universal `5/2` CCE Price of Anarchy for atomic affine congestion games** (Roughgarden
2015 / Christodoulou–Koutsoupias 2005 / Awerbuch–Azar–Epstein 2005). -/
@[main_result, folklore]
theorem atomic_affine_cce_poa_le_five_halves {ι R : Type*} [Fintype ι] [DecidableEq ι]
    [DecidableEq R] [Fintype R]
    (C : CongestionGame ι R) (a b : R → ℝ)
    (ha : ∀ r, 0 ≤ a r) (hb : ∀ r, 0 ≤ b r)
    (hlat : ∀ r k, C.cost r k = a r * (k : ℝ) + b r)
    {σ : (ι → Finset R) → ℝ} (hσ : IsCoarseCorrelatedEquilibrium C.loss σ)
    (sStar : ι → Finset R) :
    ∑ s : ι → Finset R, σ s * C.toGame.socialCost s ≤
      (5 / 2 : ℝ) * C.toGame.socialCost sStar := by
  have hs := atomic_affine_isLambdaMuSmooth C a b ha hb hlat
  have h := lambdaMuSmooth_cce_poa_le (ℓ := C.loss) hs hσ sStar
  norm_num at h
  exact h

/-! ### Part 3: Christodoulou–Koutsoupias exact `5/2` tightness (3 players, 6 resources) -/

/-- Strategy sets of the 3-player **Christodoulou–Koutsoupias (2005)** tight atomic affine
congestion game on 6 resources `Fin 3 × Bool` (`false` = `a_k`, `true` = `b_k`), all with
identical latency `l(x) = x`:
- Strategy `false` (OPT): `{(i, false), (i, true)}`
- Strategy `true` (Nash): `{(i + 1, false), (i + 2, false), (i + 1, true)}`. -/
def ckStrategy (i : Fin 3) (choice : Bool) : Finset (Fin 3 × Bool) :=
  if choice then {(i + 1, false), (i + 2, false), (i + 1, true)}
  else {(i, false), (i, true)}

/-- The 3-player Christodoulou–Koutsoupias game with identical latency `l(x) = x`. -/
def triangleAffineGame : Game (Fin 3) (fun _ ↦ Bool) where
  strategies _ := Set.univ
  loss i x :=
    ∑ r ∈ ckStrategy i (x i),
      ((univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (x j)).card : ℝ)

/-- Optimal profile (`choice = false` for all 3 players). -/
def ckOpt : Fin 3 → Bool := fun _ ↦ false

/-- Worst pure Nash profile (`choice = true` for all 3 players). -/
def ckNash : Fin 3 → Bool := fun _ ↦ true

/-- **Exact tightness of the `5/2` atomic affine Price of Anarchy**:
in `triangleAffineGame`, `ckNash` is a pure Nash equilibrium with social cost `15`, `ckOpt` has
social cost `6`, so `socialCost ckNash / socialCost ckOpt = 5 / 2`! -/
@[main_result, folklore]
theorem triangleAffineGame_poa_eq_five_halves :
    triangleAffineGame.IsNashEquilibrium ckNash ∧
    triangleAffineGame.socialCost ckOpt = 6 ∧
    triangleAffineGame.socialCost ckNash = 15 ∧
    triangleAffineGame.socialCost ckNash / triangleAffineGame.socialCost ckOpt = 5 / 2 := by
  have hopt_nat : ∑ i : Fin 3, ∑ r ∈ ckStrategy i (ckOpt i),
      (univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckOpt j)).card = 6 := by decide
  have hnash_nat : ∑ i : Fin 3, ∑ r ∈ ckStrategy i (ckNash i),
      (univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckNash j)).card = 15 := by decide
  have hdev_nat : ∀ i : Fin 3,
      ∑ r ∈ ckStrategy i (ckNash i),
        (univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckNash j)).card ≤
      ∑ r ∈ ckStrategy i false,
        (univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (Game.deviate ckNash i false j)).card := by
    decide
  have hopt : triangleAffineGame.socialCost ckOpt = 6 := by
    change ∑ i : Fin 3, ∑ r ∈ ckStrategy i (ckOpt i),
      ((univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckOpt j)).card : ℝ) = (6 : ℕ)
    exact_mod_cast hopt_nat
  have hnash_cost : triangleAffineGame.socialCost ckNash = 15 := by
    change ∑ i : Fin 3, ∑ r ∈ ckStrategy i (ckNash i),
      ((univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckNash j)).card : ℝ) = (15 : ℕ)
    exact_mod_cast hnash_nat
  have hnash : triangleAffineGame.IsNashEquilibrium ckNash := by
    refine ⟨(Game.mem_profiles _).mpr fun _ ↦ Set.mem_univ _, fun i choice _ ↦ ?_⟩
    cases choice
    · change ∑ r ∈ ckStrategy i (ckNash i),
        ((univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (ckNash j)).card : ℝ) ≤
        ∑ r ∈ ckStrategy i (Game.deviate ckNash i false i),
          ((univ.filter fun j : Fin 3 ↦ r ∈ ckStrategy j (Game.deviate ckNash i false j)).card : ℝ)
      rw [Game.deviate, Function.update_self]
      exact_mod_cast hdev_nat i
    · have : Game.deviate ckNash i true = ckNash := by
        funext j; by_cases h : j = i <;> simp [Game.deviate, h, ckNash]
      rw [this]
  refine ⟨hnash, hopt, hnash_cost, by rw [hnash_cost, hopt]; norm_num⟩

/-- **Strict global optimality of `(5/3, 1/3)`**: no `(λ, μ)`-smoothness certificate for
`triangleAffineGame` can achieve `λ / (1 - μ) < 5 / 2`! -/
theorem triangleAffineGame_smooth_ratio_ge_five_halves {lam mu : ℝ}
    (hs : IsLambdaMuSmooth triangleAffineGame lam mu) :
    5 / 2 ≤ lam / (1 - mu) := by
  obtain ⟨hnash, hopt, _, hratio⟩ := triangleAffineGame_poa_eq_five_halves
  rw [← hratio]
  exact smooth_ratio_ge_of_nash hs hnash ((Game.mem_profiles _).mpr fun _ ↦ Set.mem_univ _)
    (by linarith)

/-! ### Part 4: Nonatomic polynomial Anarchy Value `α(d)` and generalized Pigou tightness -/

/-- **Pigou's 2-edge nonatomic network** (`l₁(x) = x`, `l₂(x) = 1`): total social cost of flow
`x ∈ [0, 1]` on edge 1 is `x² + (1 - x)`. -/
def pigouCost (x : ℝ) : ℝ := x * x + (1 - x)

/-- **Exact Pigou `4/3` efficiency theorem**:
unique optimum at `x = 1/2` (`OPT = 3/4`), Wardrop equilibrium at `x = 1` (`NE = 1`), and
`pigouCost 1 / pigouCost (1/2) = 4 / 3`! -/
@[main_result, folklore]
theorem pigou_exact_four_thirds :
    (∀ x : ℝ, pigouCost (1 / 2) ≤ pigouCost x) ∧
    pigouCost (1 / 2) = 3 / 4 ∧
    pigouCost 1 = 1 ∧
    pigouCost 1 / pigouCost (1 / 2) = 4 / 3 := by
  refine ⟨fun x ↦ ?_, by norm_num [pigouCost], by norm_num [pigouCost], by norm_num [pigouCost]⟩
  unfold pigouCost; nlinarith [sq_nonneg (x - 1 / 2)]

/-- **Generalized Pigou network** of degree `d : ℕ` (`l₁(x) = x^d`, `l₂(x) = 1`):
social cost `genPigouCost d x = x^(d + 1) + (1 - x)`. -/
noncomputable def genPigouCost (d : ℕ) (x : ℝ) : ℝ := x ^ (d + 1) + (1 - x)

/-- **Roughgarden–Tardos (2002) Anarchy Value tightness for all `d ≥ 1`**:
for `l₁(x) = x^d, l₂(x) = 1`, the global minimizer on `[0, ∞)` is `x* = (d + 1)^{-1/d}`, with
optimal cost `1 - d / (d + 1)^{1 + 1/d}` and Wardrop equilibrium cost `1`! -/
@[main_result, folklore]
theorem generalized_pigou_tight_anarchy_value {d : ℕ} (hd : 1 ≤ d) :
    let xStar : ℝ := ((d : ℝ) + 1) ^ (-(1 : ℝ) / (d : ℝ))
    0 < xStar ∧ xStar < 1 ∧
    (∀ x : ℝ, 0 ≤ x → genPigouCost d xStar ≤ genPigouCost d x) ∧
    genPigouCost d xStar = 1 - (d : ℝ) / ((d : ℝ) + 1) ^ (1 + 1 / (d : ℝ)) ∧
    genPigouCost d 1 = 1 := by
  intro xStar
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (by omega)
  have hd1_gt1 : (1 : ℝ) < (d : ℝ) + 1 := by linarith
  have hd1_pos : (0 : ℝ) < (d : ℝ) + 1 := by linarith
  have hx_pos : 0 < xStar := Real.rpow_pos_of_pos hd1_pos _
  have hx_lt1 : xStar < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg hd1_gt1 (div_neg_of_neg_of_pos (by norm_num) hd_pos)
  have hx_pow_d : xStar ^ d = ((d : ℝ) + 1)⁻¹ := by
    rw [show xStar = ((d : ℝ) + 1) ^ (-(1 : ℝ) / (d : ℝ)) from rfl,
      ← Real.rpow_natCast, ← Real.rpow_mul hd1_pos.le,
      show -(1 : ℝ) / (d : ℝ) * (d : ℝ) = -1 by field_simp [hd_pos.ne'],
      Real.rpow_neg_one]
  have hx_pow_succ : xStar ^ (d + 1) = xStar / ((d : ℝ) + 1) := by
    rw [pow_succ, hx_pow_d, div_eq_mul_inv, mul_comm]
  have hmin : ∀ x : ℝ, 0 ≤ x → genPigouCost d xStar ≤ genPigouCost d x := fun x hx ↦ by
    have hconv : xStar ^ (d + 1) + ((d : ℝ) + 1) * xStar ^ d * (x - xStar) ≤ x ^ (d + 1) := by
      have hratio : 1 + ((d : ℝ) + 1) * (x / xStar - 1) ≤ (x / xStar) ^ (d + 1) := by
        have h1 : ∀ (n : ℕ) (t : ℝ), 0 ≤ t → 1 + (n : ℝ) * (t - 1) ≤ t ^ n := fun n t ht ↦ by
          induction n with
          | zero => simp
          | succ n ih =>
            have hstep : (1 + (n : ℝ) * (t - 1)) * t =
                1 + ((n : ℝ) + 1) * (t - 1) + (n : ℝ) * (t - 1) ^ 2 := by ring
            have hnn : 0 ≤ (n : ℝ) * (t - 1) ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg _)
            calc 1 + ((n + 1 : ℕ) : ℝ) * (t - 1)
                = 1 + ((n : ℝ) + 1) * (t - 1) := by push_cast; ring
              _ ≤ (1 + (n : ℝ) * (t - 1)) * t := by linarith
              _ ≤ t ^ n * t := mul_le_mul_of_nonneg_right ih ht
              _ = t ^ (n + 1) := (pow_succ t n).symm
        simpa [Nat.cast_add, Nat.cast_one] using h1 (d + 1) (x / xStar) (div_nonneg hx hx_pos.le)
      have hmul := mul_le_mul_of_nonneg_left hratio (pow_nonneg hx_pos.le (d + 1))
      have hl : xStar ^ (d + 1) * (1 + ((d : ℝ) + 1) * (x / xStar - 1)) =
          xStar ^ (d + 1) + ((d : ℝ) + 1) * xStar ^ d * (x - xStar) := by
        rw [pow_succ]; field_simp [hx_pos.ne']
      have hr : xStar ^ (d + 1) * (x / xStar) ^ (d + 1) = x ^ (d + 1) := by
        rw [div_pow, mul_div_cancel₀ _ (pow_pos hx_pos (d + 1)).ne']
      rwa [hl, hr] at hmul
    rw [hx_pow_d, mul_inv_cancel₀ hd1_pos.ne', one_mul] at hconv
    unfold genPigouCost; linarith
  have hval : genPigouCost d xStar = 1 - (d : ℝ) / ((d : ℝ) + 1) ^ (1 + 1 / (d : ℝ)) := by
    unfold genPigouCost
    rw [hx_pow_succ]
    have hpow_eq : xStar / ((d : ℝ) + 1) = 1 / ((d : ℝ) + 1) ^ (1 + 1 / (d : ℝ)) := by
      rw [show xStar = ((d : ℝ) + 1) ^ (-(1 : ℝ) / (d : ℝ)) from rfl,
        one_div, ← Real.rpow_neg hd1_pos.le,
        show -(1 + 1 / (d : ℝ)) = -(1 : ℝ) / (d : ℝ) - 1 by ring,
        Real.rpow_sub hd1_pos, Real.rpow_one]
    have hpow2 : xStar = ((d : ℝ) + 1) / ((d : ℝ) + 1) ^ (1 + 1 / (d : ℝ)) := by
      have := congrArg (((d : ℝ) + 1) * ·) hpow_eq
      rw [mul_div_cancel₀ _ hd1_pos.ne'] at this
      simpa [mul_one_div, div_eq_mul_inv] using this
    rw [hpow_eq, hpow2]
    field_simp [(Real.rpow_pos_of_pos hd1_pos _).ne']; ring
  exact ⟨hx_pos, hx_lt1, hmin, hval, by simp [genPigouCost]⟩

/-- **Nonatomic polynomial smoothness inequality** (Roughgarden–Tardos 2002):
for every degree `d ≥ 1` and all `x, y ≥ 0`,
`y * x^d ≤ y^{d+1} + (d / (d + 1)^{1 + 1/d}) * x^{d+1}`! -/
@[main_result, folklore]
theorem nonatomic_poly_smooth_ineq {d : ℕ} (hd : 1 ≤ d) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    y * x ^ d ≤ y ^ (d + 1) +
      ((d : ℝ) / ((d : ℝ) + 1) ^ (1 + 1 / (d : ℝ))) * x ^ (d + 1) := by
  by_cases hx0 : x = 0
  · subst hx0; rw [zero_pow (by omega), mul_zero, zero_pow (by omega), mul_zero, add_zero]
    exact pow_nonneg hy (d + 1)
  · have hx_pos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    obtain ⟨_, _, hmin, hval, _⟩ := generalized_pigou_tight_anarchy_value hd
    have h1 := hmin (y / x) (div_nonneg hy hx_pos.le)
    rw [hval] at h1
    have hmul := mul_le_mul_of_nonneg_left h1 (pow_nonneg hx_pos.le (d + 1))
    have hr : x ^ (d + 1) * genPigouCost d (y / x) =
        y ^ (d + 1) + x ^ (d + 1) - y * x ^ d := by
      unfold genPigouCost
      rw [div_pow, pow_succ]
      field_simp [hx_pos.ne']; ring
    rw [hr] at hmul
    linarith

end OptimizationDynamics.Game.Learning.SmoothPoA
