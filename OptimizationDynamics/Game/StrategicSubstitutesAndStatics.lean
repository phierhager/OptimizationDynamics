/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Supermodular
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.Layercake

/-!
# Multi-Player Strategic Substitutes, Distributional FOSD, and Ordered Banach Games (`10.18`)

Extends `OptimizationDynamics.Game.Supermodular` with:

1. **Multi-player aggregative games with strategic substitutes** (arbitrary `|ι|`, no two-player
   restriction; `[topkis1998]`):
   - `multiplayer_aggregative_substitutes_exists_unique`: continuous nonincreasing inclusive
     best-response functions `r i : ℝ → ℝ` into `Icc (a i) (b i)` yield a unique aggregate
     equilibrium `A*` and unique pure Nash profile `x* i = r i A*` via the Intermediate Value
     Theorem.
   - `multiplayer_aggregative_substitutes_comparative_statics`: parameter shocks raising each
     `r i θ A` raise the unique aggregate equilibrium `A*(θ)` monotonically across all players.
2. **Mixed-strategy / distributional increasing differences under FOSD** (`[milgrom1990]`,
   `[topkis1998]`):
   - `increasing_differences_finset_fosd`: Abel summation by parts preserves increasing
     differences under discrete First-Order Stochastic Dominance
     (`∑_{j ≥ k} p₁ j ≤ ∑_{j ≥ k} p₂ j`).
   - `increasing_differences_integral_fosd`: layer-cake / Fubini proof preserving increasing
     differences under First-Order Stochastic Dominance for arbitrary probability measures on `ℝ`
     (`∀ t, μ₁ (Ici t) ≤ μ₂ (Ici t)`).
3. **Ordered normed / Banach space strategic complements**:
   - `ordered_normed_increasing_differences_of_fderiv`: antitone Fréchet derivatives along
     nonnegative directions imply `HasIncreasingDifferences` on arbitrary real normed spaces via
     the Mean Value Theorem.
-/

@[expose] public section

open Finset MeasureTheory Set

namespace OptimizationDynamics.Game

section AggregativeSubstitutes

variable {ι : Type*} [Fintype ι]

/-- **Existence and uniqueness of aggregate equilibrium in multi-player strategic-substitutes
games** (`[topkis1998]`): for an arbitrary finite set of players `ι` (NO two-player restriction!)
with compact interval strategies `Icc (a i) (b i)` and continuous nonincreasing inclusive
best-response functions `r i : ℝ → ℝ` mapping into `Icc (a i) (b i)`, there exists a **UNIQUE**
aggregate level `A* ∈ Icc (∑ i, a i) (∑ i, b i)` such that `A* = ∑ i, r i A*`, and `x* i = r i A*`
is a fixed-point profile of all players' best responses simultaneously.
This statement differs from `[topkis1998]` by proving uniqueness and existence directly via the
Intermediate Value Theorem on the aggregate fixed-point map for arbitrary `|ι|`. -/
@[main_result, cite topkis1998 "Section 4.3, multi-player aggregative strategic substitutes"
  (relation := adapted)]
theorem multiplayer_aggregative_substitutes_exists_unique {a b : ι → ℝ} {r : ι → ℝ → ℝ}
    (hab : ∀ i, a i ≤ b i)
    (hcont : ∀ i, Continuous (r i))
    (hanti : ∀ i, Antitone (r i))
    (hmem : ∀ i A, r i A ∈ Icc (a i) (b i)) :
    ∃! AStar : ℝ, AStar ∈ Icc (∑ i : ι, a i) (∑ i : ι, b i) ∧ ∑ i : ι, r i AStar = AStar := by
  set lo : ℝ := ∑ i : ι, a i
  set hi : ℝ := ∑ i : ι, b i
  have hlohi : lo ≤ hi := Finset.sum_le_sum fun i _ ↦ hab i
  let g : ℝ → ℝ := fun A ↦ (∑ i : ι, r i A) - A
  have hg_cont : ContinuousOn g (Icc lo hi) :=
    ((continuous_finsetSum univ fun i _ ↦ hcont i).sub continuous_id).continuousOn
  have hlo_nn : 0 ≤ g lo := by
    dsimp only [g, lo]
    have := Finset.sum_le_sum (s := univ) fun i _ ↦ (hmem i lo).1
    linarith
  have hhi_np : g hi ≤ 0 := by
    dsimp only [g, hi]
    have := Finset.sum_le_sum (s := univ) fun i _ ↦ (hmem i hi).2
    linarith
  have h0_mem : (0 : ℝ) ∈ Icc (g hi) (g lo) := ⟨hhi_np, hlo_nn⟩
  obtain ⟨AStar, hAStar_mem, hAStar_zero⟩ := intermediate_value_Icc' hlohi hg_cont h0_mem
  have hfix : ∑ i : ι, r i AStar = AStar := by dsimp only [g] at hAStar_zero; linarith
  refine ⟨AStar, ⟨hAStar_mem, hfix⟩, ?_⟩
  rintro A' ⟨_, hA'_fix⟩
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle : ∑ i : ι, r i AStar ≤ ∑ i : ι, r i A' :=
      Finset.sum_le_sum fun i _ ↦ hanti i hlt.le
    linarith
  · have hle : ∑ i : ι, r i A' ≤ ∑ i : ι, r i AStar :=
      Finset.sum_le_sum fun i _ ↦ hanti i hgt.le
    linarith

/-- **Monotone comparative statics for multi-player strategic-substitutes aggregative games**
(`[topkis1998]`): if each player's continuous inclusive best response `r θ i A` is nonincreasing in
the aggregate `A` (strategic substitutes) and nondecreasing in an external parameter `θ`, then the
unique aggregate equilibrium `A*(θ)` shifts monotonically upward (`θ₁ ≤ θ₂ → A*(θ₁) ≤ A*(θ₂)`)
across all `|ι|` players.
This statement differs from `[topkis1998]` by proving global aggregate comparative statics directly
from the unique fixed point of `A ↦ ∑ i, r θ i A`. -/
@[main_result, cite topkis1998 "Section 4.3, aggregative substitutes comparative statics"
  (relation := adapted)]
theorem multiplayer_aggregative_substitutes_comparative_statics {Θ : Type*} [Preorder Θ]
    {r : Θ → ι → ℝ → ℝ}
    (hanti : ∀ θ i, Antitone (r θ i))
    (hmono : ∀ ⦃θ₁ θ₂ : Θ⦄, θ₁ ≤ θ₂ → ∀ i A, r θ₁ i A ≤ r θ₂ i A)
    {θ₁ θ₂ : Θ} (hθ : θ₁ ≤ θ₂) {A₁ A₂ : ℝ}
    (hfix₁ : ∑ i : ι, r θ₁ i A₁ = A₁)
    (hfix₂ : ∑ i : ι, r θ₂ i A₂ = A₂) :
    A₁ ≤ A₂ := by
  by_contra hlt
  push Not at hlt
  have h1 : ∑ i : ι, r θ₁ i A₁ ≤ ∑ i : ι, r θ₁ i A₂ :=
    Finset.sum_le_sum fun i _ ↦ hanti θ₁ i hlt.le
  have h2 : ∑ i : ι, r θ₁ i A₂ ≤ ∑ i : ι, r θ₂ i A₂ :=
    Finset.sum_le_sum fun i _ ↦ hmono hθ i A₂
  linarith

end AggregativeSubstitutes

section DistributionalFOSD

/-- **Discrete Abel-summation FOSD preservation of increasing differences** (`[milgrom1990]`):
over any finite linearly ordered state/opponent-action set `Fin (n + 1)`, if
`u : A → Fin (n + 1) → ℝ`
has increasing differences in `(a, s)` and `p₂` first-order stochastically dominates `p₁`
(`∀ k, ∑_{j ≥ k} p₁ j ≤ ∑_{j ≥ k} p₂ j` with equal total mass `∑ j, p₁ j = ∑ j, p₂ j`), then the
expected utility `a ↦ ∑ j, p j * u a j` has increasing differences in `(a, p)`.
This statement differs from `[milgrom1990]` by giving the exact discrete Abel-summation identity
for finite-support mixed strategies and lotteries. -/
@[main_result, cite milgrom1990 "Section 2, FOSD preservation of increasing differences"
  (relation := adapted)]
theorem increasing_differences_finset_fosd {α : Type*} {n : ℕ}
    {u : α → Fin (n + 1) → ℝ} {p₁ p₂ : Fin (n + 1) → ℝ} {a b : α}
    (hinc : Monotone (fun s : Fin (n + 1) ↦ u b s - u a s))
    (hmass : ∑ j : Fin (n + 1), p₁ j = ∑ j : Fin (n + 1), p₂ j)
    (hfosd : ∀ k : Fin (n + 1),
      ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j), p₁ j ≤
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j), p₂ j) :
    ∑ j : Fin (n + 1), p₁ j * u a j - ∑ j : Fin (n + 1), p₁ j * u b j ≥
      ∑ j : Fin (n + 1), p₂ j * u a j - ∑ j : Fin (n + 1), p₂ j * u b j := by
  let g : Fin (n + 1) → ℝ := fun s ↦ u b s - u a s
  let w : Fin (n + 1) → ℝ := fun s ↦ p₂ s - p₁ s
  suffices h : 0 ≤ ∑ j : Fin (n + 1), w j * g j by
    have heq : ∑ j : Fin (n + 1), w j * g j =
        (∑ j : Fin (n + 1), p₂ j * u b j - ∑ j : Fin (n + 1), p₂ j * u a j) -
        (∑ j : Fin (n + 1), p₁ j * u b j - ∑ j : Fin (n + 1), p₁ j * u a j) := by
      simp only [w, g, sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    linarith
  have hw_sum : ∑ j : Fin (n + 1), w j = 0 := by
    simp only [w, Finset.sum_sub_distrib]; linarith
  have hw_tail : ∀ k : Fin (n + 1),
      0 ≤ ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k ≤ j), w j := fun k ↦ by
    simp only [w, Finset.sum_sub_distrib]; linarith [hfosd k]
  -- Telescoping representation:
  -- `g j = g 0 + ∑_{k < n} (if k.succ ≤ j then g k.succ - g k.castSucc else 0)`.
  have hg_tel : ∀ j : Fin (n + 1),
      g j = g 0 + ∑ k : Fin n, if k.succ ≤ j then g k.succ - g k.castSucc else 0 := by
    intro j
    obtain ⟨m, hm⟩ := j
    induction m with
    | zero =>
      simp only [Fin.zero_eta, left_eq_add]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnot : ¬ k.succ ≤ (0 : Fin (n + 1)) := by
        simp
      exact ite_eq_right hnot
    | succ r ih =>
      have hr : r < n + 1 := Nat.lt_of_succ_lt hm
      have ih_r := ih hr
      have hr_n : r < n := Nat.lt_of_succ_lt_succ hm
      have hdiff : ∑ k : Fin n,
          (if k.succ ≤ ⟨r + 1, hm⟩ then g k.succ - g k.castSucc else 0) -
          ∑ k : Fin n, (if k.succ ≤ ⟨r, hr⟩ then g k.succ - g k.castSucc else 0) =
          g ⟨r + 1, hm⟩ - g ⟨r, hr⟩ := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single ⟨r, hr_n⟩]
        · have h1 : (⟨r, hr_n⟩ : Fin n).succ ≤ ⟨r + 1, hm⟩ := by simp
          have h2 : ¬ (⟨r, hr_n⟩ : Fin n).succ ≤ ⟨r, hr⟩ := by simp [Fin.le_def]
          rw [ite_eq_left h1, ite_eq_right h2, sub_zero]
          rfl
        · intro k _ hk
          have hiff : (k.succ ≤ ⟨r + 1, hm⟩) ↔ (k.succ ≤ ⟨r, hr⟩) := by
            simp only [Fin.le_def, Fin.val_succ]
            have hne : k.1 ≠ r := fun h ↦ hk (Fin.ext h)
            omega
          by_cases h : k.succ ≤ ⟨r, hr⟩
          · rw [ite_eq_left (hiff.mpr h), ite_eq_left h, sub_self]
          · rw [ite_eq_right (mt hiff.mp h), ite_eq_right h, sub_self]
        · intro h; exact absurd (Finset.mem_univ _) h
      linarith
  calc 0 ≤ ∑ k : Fin n, (g k.succ - g k.castSucc) *
          ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) ↦ k.succ ≤ j), w j :=
        Finset.sum_nonneg fun k _ ↦
          mul_nonneg (sub_nonneg.mpr (hinc (by simp [Fin.le_def]))) (hw_tail k.succ)
    _ = ∑ k : Fin n, ∑ j : Fin (n + 1),
          w j * (if k.succ ≤ j then g k.succ - g k.castSucc else 0) := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_filter]
        exact Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    _ = ∑ j : Fin (n + 1), w j * ∑ k : Fin n,
          (if k.succ ≤ j then g k.succ - g k.castSucc else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ j : Fin (n + 1), w j * g j := by
        have h0 : ∑ j : Fin (n + 1), w j * g 0 = 0 := by rw [← Finset.sum_mul, hw_sum, zero_mul]
        have heq : ∑ j : Fin (n + 1), w j * g j =
            ∑ j : Fin (n + 1), w j * g 0 +
            ∑ j : Fin (n + 1), w j * ∑ k : Fin n,
              (if k.succ ≤ j then g k.succ - g k.castSucc else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← mul_add, ← hg_tel j]
        linarith

/-- **Measure-theoretic FOSD integral inequality** (`[milgrom1990]`, `[topkis1998]`):
for any two finite measures `μ₁, μ₂` on `ℝ` satisfying First-Order Stochastic Dominance
`∀ t : ℝ, μ₁ (Ioi t) ≤ μ₂ (Ioi t)`, every nonnegative measurable nondecreasing function
`g : ℝ → ℝ` satisfies `∫⁻ s, ENNReal.ofReal (g s) ∂μ₁ ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ₂`.
In particular, if `u : α → ℝ → ℝ` has nonnegative increasing differences `g s = u b s - u a s`
for `a ≤ b`, then the expected payoff `∫ s, u a s ∂μ s` has increasing differences in `(a, μ)`
under First-Order Stochastic Dominance on arbitrary real distributions!
This statement differs from `[milgrom1990]` by establishing the exact layer-cake inequality for
general Borel measures on `ℝ` with no discreteness or bounded-support assumptions. -/
@[main_result, cite milgrom1990 "Section 2, distributional FOSD increasing differences"
  (relation := adapted)]
theorem increasing_differences_integral_fosd {μ₁ μ₂ : Measure ℝ} [IsFiniteMeasure μ₂]
    {g : ℝ → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ s, 0 ≤ g s) (hg_mono : Monotone g)
    (hfosd : ∀ t : ℝ, μ₁ (Ioi t) ≤ μ₂ (Ioi t)) :
    ∫⁻ s, ENNReal.ofReal (g s) ∂μ₁ ≤ ∫⁻ s, ENNReal.ofReal (g s) ∂μ₂ := by
  have hlayer₁ := MeasureTheory.lintegral_eq_lintegral_meas_lt μ₁
    (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable
  have hlayer₂ := MeasureTheory.lintegral_eq_lintegral_meas_lt μ₂
    (Filter.Eventually.of_forall hg_nn) hg_meas.aemeasurable
  rw [hlayer₁, hlayer₂]
  refine MeasureTheory.lintegral_mono_ae ?_
  filter_upwards with t
  set S : Set ℝ := {x : ℝ | t < g x}
  have hS_upper : ∀ ⦃x y : ℝ⦄, x ∈ S → x ≤ y → y ∈ S := fun x y hx hxy ↦
    lt_of_lt_of_le hx (hg_mono hxy)
  by_cases hne : S.Nonempty
  · by_cases hbdd : BddBelow S
    · set c : ℝ := sInf S
      have hc_mem_or : S = Ioi c ∨ S = Ici c := by
        by_cases hc : c ∈ S
        · right; ext y; constructor
          · exact fun hy ↦ csInf_le hbdd hy
          · exact fun hy ↦ hS_upper hc hy
        · left; ext y; constructor
          · intro hy
            exact lt_of_le_of_ne (csInf_le hbdd hy) (fun heq ↦ hc (heq ▸ hy))
          · intro hy
            obtain ⟨x, hxS, hxy⟩ := exists_lt_of_csInf_lt hne hy
            exact hS_upper hxS hxy.le
      rcases hc_mem_or with hS_eq | hS_eq
      · rw [hS_eq]; exact hfosd c
      · have hIci_inter : Ici c = ⋂ n : ℕ, Ioi (c - 1 / ((n : ℝ) + 1)) := by
          ext y; simp only [Set.mem_Ici, mem_iInter, Set.mem_Ioi]
          constructor
          · intro hy n
            have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
            linarith
          · intro hy
            by_contra hlt
            have hlt' : y < c := lt_of_not_ge hlt
            obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hlt')
            linarith [hy n]
        have hanti : Antitone (fun n : ℕ ↦ Ioi (c - 1 / ((n : ℝ) + 1))) := fun m n hmn ↦
          Ioi_subset_Ioi (by
            have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
              one_div_le_one_div_of_le (by positivity)
                (by exact_mod_cast Nat.add_le_add_right hmn 1)
            linarith)
        rw [hS_eq, hIci_inter]
        have hlim₂ := MeasureTheory.tendsto_measure_iInter_atTop
          (fun n : ℕ ↦ (isOpen_Ioi (a := c - 1 / ((n : ℝ) + 1))).measurableSet.nullMeasurableSet)
          hanti ⟨0, measure_ne_top μ₂ _⟩
        exact ge_of_tendsto hlim₂ (Filter.Eventually.of_forall fun n ↦
          (measure_mono (μ := μ₁) (Set.iInter_subset _ n)).trans (hfosd _))
    · have hS_univ : S = Set.univ := by
        ext y; simp only [Set.mem_univ, iff_true]
        by_contra hy
        have hlb : ∀ x ∈ S, y ≤ x := fun x hx ↦
          le_of_not_gt fun hxy ↦ hy (hS_upper hx hxy.le)
        exact hbdd ⟨y, hlb⟩
      rw [hS_univ]
      have huniv : (univ : Set ℝ) = ⋃ n : ℕ, Ioi (-(n : ℝ)) := by
        ext y; simp only [Set.mem_univ, mem_iUnion, Set.mem_Ioi, true_iff]
        obtain ⟨n, hn⟩ := exists_nat_gt (-y)
        exact ⟨n, by linarith⟩
      have hmono_Ioi : Monotone (fun n : ℕ ↦ Ioi (-(n : ℝ))) := fun m n hmn ↦
        Ioi_subset_Ioi (by have : (m : ℝ) ≤ n := Nat.cast_le.mpr hmn; linarith)
      rw [huniv, hmono_Ioi.measure_iUnion, hmono_Ioi.measure_iUnion]
      exact iSup_mono fun n ↦ hfosd (-(n : ℝ))
  · rw [Set.not_nonempty_iff_eq_empty.mp hne, measure_empty, measure_empty]

end DistributionalFOSD

section OrderedNormed

/-- **Ordered normed / Banach space strategic complements via Fréchet derivatives**
(`[topkis1998]`): on arbitrary real normed spaces `E i` equipped with partial orders whose positive
cone satisfies `a ≤ b → 0 ≤ b - a`, if player `i`'s loss `z ↦ G.loss i (deviate x i z)` is
differentiable along segments `[a, b]` and its directional derivative
`fderiv (fun z ↦ G.loss i (deviate x i z)) w (b - a)` is antitone in the profile `x` (i.e.,
`x ≤ x' → dLoss(x', w; b - a) ≤ dLoss(x, w; b - a)`), then
`G` has increasing differences (`HasIncreasingDifferences`).
This statement differs from `[topkis1998]` by proving the smooth increasing-differences criterion
on arbitrary (possibly infinite-dimensional) real normed spaces via the Mean Value Theorem. -/
@[main_result, cite topkis1998 "Section 2.6, smooth increasing differences characterization"
  (relation := adapted)]
theorem ordered_normed_increasing_differences_of_fderiv
    {ι : Type*} [DecidableEq ι] {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)] [∀ i, Lattice (E i)]
    (G : Game ι E)
    (hconv : ∀ i, Convex ℝ (G.strategies i))
    (hdiff : ∀ x ∈ G.profiles, ∀ i, ∀ y ∈ G.strategies i,
      DifferentiableAt ℝ (fun z ↦ G.loss i (deviate x i z)) y)
    (hanti : ∀ ⦃x x' : ∀ j, E j⦄, x ∈ G.profiles → x' ∈ G.profiles → x ≤ x' →
      ∀ i, ∀ ⦃a b : E i⦄, a ∈ G.strategies i → b ∈ G.strategies i → a ≤ b →
        ∀ t ∈ Icc (0 : ℝ) 1,
          fderiv ℝ (fun z ↦ G.loss i (deviate x' i z)) (a + t • (b - a)) (b - a) ≤
            fderiv ℝ (fun z ↦ G.loss i (deviate x i z)) (a + t • (b - a)) (b - a)) :
    G.HasIncreasingDifferences := by
  intro x x' hx hx' hxx' i a b ha hb hab
  let φ : ℝ → ℝ := fun t ↦
    G.loss i (deviate x i (a + t • (b - a))) - G.loss i (deviate x' i (a + t • (b - a)))
  have hseg : ∀ t ∈ Icc (0 : ℝ) 1, a + t • (b - a) ∈ G.strategies i := fun t ⟨ht0, ht1⟩ ↦ by
    have heq : a + t • (b - a) = (1 - t) • a + t • b := by
      rw [sub_smul, one_smul, smul_sub]; abel
    rw [heq]; exact hconv i ha hb (by linarith) ht0 (by ring)
  have hderiv : ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivAt φ
        (fderiv ℝ (fun z ↦ G.loss i (deviate x i z)) (a + t • (b - a)) (b - a) -
         fderiv ℝ (fun z ↦ G.loss i (deviate x' i z)) (a + t • (b - a)) (b - a)) t := by
    intro t ht
    have hline : HasDerivAt (fun s : ℝ ↦ a + s • (b - a)) (b - a) t := by
      simpa using ((hasDerivAt_id t).smul_const (b - a)).const_add a
    have h1 := ((hdiff x hx i _ (hseg t ht)).hasFDerivAt).comp_hasDerivAt t hline
    have h2 := ((hdiff x' hx' i _ (hseg t ht)).hasFDerivAt).comp_hasDerivAt t hline
    exact h1.sub h2
  have hmono : MonotoneOn φ (Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht ↦ (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      have ht_icc : t ∈ Icc (0 : ℝ) 1 := interior_subset ht
      rw [(hderiv t ht_icc).deriv]
      exact sub_nonneg.mpr (hanti hx hx' hxx' i ha hb hab t ht_icc)
  have h01 : φ 0 ≤ φ 1 := hmono ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  have hφ0 : φ 0 = G.loss i (deviate x i a) - G.loss i (deviate x' i a) := by simp [φ]
  have hφ1 : φ 1 = G.loss i (deviate x i b) - G.loss i (deviate x' i b) := by simp [φ]
  linarith

end OrderedNormed

end OptimizationDynamics.Game
