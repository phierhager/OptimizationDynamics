/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MatrixValue
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.Analysis.LocallyConvex.Separation
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Data.Nat.Log
import OptimizationDynamics.Meta.Provenance

/-!
# Aumann–Maschler Repeated Games with Incomplete Information on One Side

Formalizes the **Aumann–Maschler theorem** (1966 / 1995) for finite zero-sum repeated games with
incomplete information on one side and full monitoring of actions:

1. **Non-revealing one-shot value** `nrValue G p = max_{x ∈ Δ(A)} min_{y ∈ Δ(B)} xᵀ (∑_k p_k A_k) y`
   on the belief simplex `Δ(K)`, reusing `Game.matrixValue`, with uniform `ℓ¹`-Lipschitz continuity.
2. **Concavification** `concavification f` on `Δ(K)`: proved compact via Carathéodory's theorem
   (continuous image of `Δ(Fin (|K| + 2)) × Δ(K)^(|K| + 2)`), attained with at most `|K| + 2`
   support points, concave on `Δ(K)`, and admitting supporting affine vectors via
   `geometric_hahn_banach_point_closed`.
3. **Finite-horizon behavioral strategies** with full action monitoring (`BehavioralStrategy1`,
   `BehavioralStrategy2`), exact expected total payoff `expPayoff`, and average maxmin / minmax
   values `avgLowerVal`, `avgUpperVal`.
4. **Martingale belief-splitting lower bound** (`aumann_maschler_lower_bound`):
   `concavification (nrValue G) p - 2 * d * M / n ≤ avgLowerVal G n p` for `[Nontrivial A]`,
   where `d = Nat.clog |A| (|K| + 2)`.
5. **Blackwell approachability upper bound** (`aumann_maschler_upper_bound`): for every supporting
   vector `c` (`∀ q ∈ Δ(K), nrValue G q ≤ ∑_k q_k c_k`), Player 2's uninformed Blackwell response
   holds every informed Player 1 strategy `σ` to
   `expPayoff G n p σ τ* ≤ n * ∑_k p_k c_k + B_c * √(n * |K|)`.
6. **Aumann–Maschler convergence theorem** (`aumann_maschler_value_tendsto`): both
   `avgLowerVal G n p` and `avgUpperVal G n p` converge to `concavification (nrValue G) p`.

## References
* Missing keys for integrator: `aumann1995`, `sorin2002`, `blackwell1956`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.IncompleteInfo

/-! ### Part 0: Tiny finite-expectation helpers -/

private lemma exp_nonneg {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : p ∈ simplex ι)
    {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i) :
    0 ≤ FiniteProbability.expectation p f :=
  sum_nonneg fun i _ ↦ mul_nonneg (hp.1 i) (hf i)

private lemma exp_mono {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : p ∈ simplex ι)
    {f g : ι → ℝ} (hfg : ∀ i, f i ≤ g i) :
    FiniteProbability.expectation p f ≤ FiniteProbability.expectation p g :=
  sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hfg i) (hp.1 i)

private lemma exp_const {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : p ∈ simplex ι) (c : ℝ) :
    FiniteProbability.expectation p (fun _ ↦ c) = c := by
  simp [FiniteProbability.expectation, ← sum_mul, hp.2]

private lemma exp_add {ι : Type*} [Fintype ι] (p f g : ι → ℝ) :
    FiniteProbability.expectation p (fun i ↦ f i + g i) =
      FiniteProbability.expectation p f + FiniteProbability.expectation p g := by
  simp [FiniteProbability.expectation, mul_add, sum_add_distrib]

private lemma exp_sub {ι : Type*} [Fintype ι] (p f g : ι → ℝ) :
    FiniteProbability.expectation p (fun i ↦ f i - g i) =
      FiniteProbability.expectation p f - FiniteProbability.expectation p g := by
  simp [FiniteProbability.expectation, mul_sub, sum_sub_distrib]

private lemma exp_mul {ι : Type*} [Fintype ι] (p : ι → ℝ) (c : ℝ) (f : ι → ℝ) :
    FiniteProbability.expectation p (fun i ↦ c * f i) = c * FiniteProbability.expectation p f := by
  simp only [FiniteProbability.expectation, mul_sum]
  exact sum_congr rfl fun i _ ↦ by ring

private lemma abs_exp_le {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : p ∈ simplex ι)
    {f : ι → ℝ} {M : ℝ} (hf : ∀ i, |f i| ≤ M) :
    |FiniteProbability.expectation p f| ≤ M := by
  calc |∑ i, p i * f i|
      ≤ ∑ i, |p i * f i| := abs_sum_le_sum_abs _ _
    _ = ∑ i, p i * |f i| := sum_congr rfl fun i _ ↦ by rw [abs_mul, abs_of_nonneg (hp.1 i)]
    _ ≤ ∑ i, p i * M := sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hf i) (hp.1 i)
    _ = M := by rw [← sum_mul, hp.2, one_mul]

theorem dirac_mem_simplex {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι) :
    (Pi.single i₀ (1 : ℝ) : ι → ℝ) ∈ simplex ι :=
  ⟨fun i ↦ by by_cases h : i = i₀ <;> simp [h], by simp⟩

/-! ### Part 1: Incomplete-information game and non-revealing one-shot value -/

/-- A finite zero-sum game with incomplete information on one side: nature draws `k ∈ K` from a
prior `p ∈ Δ(K)`; informed Player 1 chooses `a ∈ A` to **maximize** `payoff k a b`, while
uninformed Player 2 chooses `b ∈ B` to **minimize** it. -/
structure IncompleteInfoGame (K A B : Type*) where
  /-- Stage payoff function. -/
  payoff : K → A → B → ℝ

variable {K A B : Type*} [Fintype K] [Fintype A] [Fintype B]

/-- The average payoff matrix at belief `p : K → ℝ`. -/
def avgPayoff (G : IncompleteInfoGame K A B) (p : K → ℝ) (a : A) (b : B) : ℝ :=
  ∑ k : K, p k * G.payoff k a b

/-- Expected reward under mixed actions `x ∈ Δ(A)` (max) and `y ∈ Δ(B)` (min) at belief `p`. -/
def nrPayoff (G : IncompleteInfoGame K A B) (p : K → ℝ) (x : A → ℝ) (y : B → ℝ) : ℝ :=
  FiniteProbability.expectation x fun a ↦ FiniteProbability.expectation y (avgPayoff G p a)

/-- Uniform payoff bound `M = max_{k, a, b} |payoff k a b|`. -/
noncomputable def payoffBound [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) : ℝ :=
  (univ : Finset (K × A × B)).sup' univ_nonempty fun t ↦ |G.payoff t.1 t.2.1 t.2.2|

theorem abs_payoff_le_payoffBound [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (k : K) (a : A) (b : B) :
    |G.payoff k a b| ≤ payoffBound G :=
  le_sup' (f := fun t : K × A × B ↦ |G.payoff t.1 t.2.1 t.2.2|) (mem_univ (k, a, b))

theorem payoffBound_nonneg [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) : 0 ≤ payoffBound G := by
  obtain ⟨k⟩ := ‹Nonempty K›; obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›
  exact (abs_nonneg _).trans (abs_payoff_le_payoffBound G k a b)

theorem abs_avgPayoff_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {p : K → ℝ} (hp : p ∈ simplex K) (a : A) (b : B) :
    |avgPayoff G p a b| ≤ payoffBound G :=
  abs_exp_le hp fun k ↦ abs_payoff_le_payoffBound G k a b

/-- The **non-revealing one-shot value** `u(p) = max_{x ∈ Δ(A)} min_{y ∈ Δ(B)} nrPayoff G p x y`. -/
noncomputable def nrValue [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (p : K → ℝ) : ℝ :=
  Game.matrixValue (fun b a ↦ avgPayoff G p a b)

/-- Selected optimal mixed strategy for Player 1 (maximizer) at belief `p`. -/
noncomputable def nrOptX [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (p : K → ℝ) : A → ℝ :=
  (Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)).col.1

/-- Selected optimal mixed strategy for Player 2 (minimizer) at belief `p`. -/
noncomputable def nrOptY [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (p : K → ℝ) : B → ℝ :=
  (Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)).row.1

theorem nrOptX_mem [Nonempty A] [Nonempty B] (G : IncompleteInfoGame K A B) (p : K → ℝ) :
    nrOptX G p ∈ simplex A :=
  (Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)).col.2

theorem nrOptY_mem [Nonempty A] [Nonempty B] (G : IncompleteInfoGame K A B) (p : K → ℝ) :
    nrOptY G p ∈ simplex B :=
  (Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)).row.2

private lemma matrixPayoff_flip_eq (G : IncompleteInfoGame K A B)
    (p : K → ℝ) (x : A → ℝ) (y : B → ℝ) :
    Game.matrixPayoff (fun b a ↦ avgPayoff G p a b) y x = nrPayoff G p x y := by
  simp only [Game.matrixPayoff, nrPayoff, FiniteProbability.expectation, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring

theorem nrOptX_ge [Nonempty A] [Nonempty B] (G : IncompleteInfoGame K A B) (p : K → ℝ)
    {y : B → ℝ} (hy : y ∈ simplex B) :
    nrValue G p ≤ nrPayoff G p (nrOptX G p) y := by
  let z := Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)
  have h1 := z.isSaddle y hy z.col.1 z.col.2
  have h2 := z.payoff_eq_value
  have heq := matrixPayoff_flip_eq G p z.col.1 y
  change Game.matrixValue (fun b a ↦ avgPayoff G p a b) ≤ nrPayoff G p z.col.1 y
  linarith

theorem nrOptY_le [Nonempty A] [Nonempty B] (G : IncompleteInfoGame K A B) (p : K → ℝ)
    {x : A → ℝ} (hx : x ∈ simplex A) :
    nrPayoff G p x (nrOptY G p) ≤ nrValue G p := by
  let z := Game.matrixSaddle (fun b a ↦ avgPayoff G p a b)
  have h1 := z.isSaddle z.row.1 z.row.2 x hx
  have h2 := z.payoff_eq_value
  have heq := matrixPayoff_flip_eq G p x z.row.1
  change nrPayoff G p x z.row.1 ≤ Game.matrixValue (fun b a ↦ avgPayoff G p a b)
  linarith

theorem nrOptY_pure_le [Nonempty A] [Nonempty B] (G : IncompleteInfoGame K A B) (p : K → ℝ)
    (a : A) :
    FiniteProbability.expectation (nrOptY G p) (avgPayoff G p a) ≤ nrValue G p := by
  classical
  have h := nrOptY_le G p (dirac_mem_simplex a)
  simpa [nrPayoff, FiniteProbability.expectation, Pi.single_apply] using h

theorem abs_nrValue_sub_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (p q : K → ℝ) :
    |nrValue G p - nrValue G q| ≤ payoffBound G * ∑ k : K, |p k - q k| := by
  refine Game.abs_matrixValue_sub_le fun b a ↦ ?_
  have hd : avgPayoff G p a b - avgPayoff G q a b =
      ∑ k : K, (p k - q k) * G.payoff k a b := by
    simp only [avgPayoff, sub_mul, sum_sub_distrib]
  rw [hd]
  calc |∑ k : K, (p k - q k) * G.payoff k a b|
      ≤ ∑ k : K, |(p k - q k) * G.payoff k a b| := abs_sum_le_sum_abs _ _
    _ = ∑ k : K, |p k - q k| * |G.payoff k a b| :=
        sum_congr rfl fun k _ ↦ abs_mul _ _
    _ ≤ ∑ k : K, |p k - q k| * payoffBound G :=
        sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_left (abs_payoff_le_payoffBound G k a b) (abs_nonneg _)
    _ = payoffBound G * ∑ k : K, |p k - q k| := by rw [← sum_mul, mul_comm]

theorem continuous_nrValue [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) : Continuous (nrValue G) := by
  refine continuous_iff_continuousAt.mpr fun p ↦ Metric.continuousAt_iff.mpr fun ε hε ↦ ?_
  set L : ℝ := payoffBound G * (Fintype.card K : ℝ) + 1
  have hL : 0 < L := by have := payoffBound_nonneg G; positivity
  refine ⟨ε / L, div_pos hε hL, fun q hq ↦ ?_⟩
  rw [Real.dist_eq]
  have hsum : ∑ k : K, |q k - p k| ≤ (Fintype.card K : ℝ) * dist q p := by
    calc ∑ k : K, |q k - p k|
        ≤ ∑ _k : K, dist q p := sum_le_sum fun k _ ↦ by
          rw [dist_eq_norm]
          simpa [Real.norm_eq_abs] using norm_le_pi_norm (q - p) k
      _ = (Fintype.card K : ℝ) * dist q p := by rw [sum_const, card_univ, nsmul_eq_mul]
  calc |nrValue G q - nrValue G p|
      ≤ payoffBound G * ∑ k : K, |q k - p k| := abs_nrValue_sub_le G q p
    _ ≤ payoffBound G * ((Fintype.card K : ℝ) * dist q p) :=
        mul_le_mul_of_nonneg_left hsum (payoffBound_nonneg G)
    _ = (payoffBound G * (Fintype.card K : ℝ)) * dist q p := by ring
    _ ≤ L * dist q p :=
        mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) dist_nonneg
    _ < L * (ε / L) := mul_lt_mul_of_pos_left hq hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

theorem abs_nrValue_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {p : K → ℝ} (hp : p ∈ simplex K) :
    |nrValue G p| ≤ payoffBound G := by
  have hb : |nrPayoff G p (nrOptX G p) (nrOptY G p)| ≤ payoffBound G :=
    abs_exp_le (nrOptX_mem G p) fun a ↦
      abs_exp_le (nrOptY_mem G p) fun b ↦ abs_avgPayoff_le G hp a b
  have h1 := nrOptX_ge G p (nrOptY_mem G p)
  have h2 := nrOptY_le G p (nrOptX_mem G p)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp hb).1], by linarith [(abs_le.mp hb).2]⟩

/-! ### Part 2: Concavification on `Δ(K)` via Carathéodory + Hahn–Banach -/

/-- The graph set `{(q, f q) | q ∈ Δ(K)} ⊆ (K → ℝ) × ℝ`. -/
def simplexGraph (K : Type*) [Fintype K] (f : (K → ℝ) → ℝ) : Set ((K → ℝ) × ℝ) :=
  (fun q ↦ (q, f q)) '' simplex K

/-- The convex hull of the graph `conv {(q, f q) | q ∈ Δ(K)}`. -/
def graphHull (K : Type*) [Fintype K] (f : (K → ℝ) → ℝ) : Set ((K → ℝ) × ℝ) :=
  convexHull ℝ (simplexGraph K f)

/-- The **concavification** (upper concave envelope) of `f` on `Δ(K)`. -/
noncomputable def concavification (f : (K → ℝ) → ℝ) (p : K → ℝ) : ℝ :=
  sSup {v : ℝ | (p, v) ∈ graphHull K f}

theorem isCompact_simplex (K : Type*) [Fintype K] : IsCompact (simplex K) := by
  have hclosed : IsClosed (simplex K) := by
    have h1 : IsClosed {p : K → ℝ | ∀ k, 0 ≤ p k} := by
      have heq : {p : K → ℝ | ∀ k, 0 ≤ p k} = ⋂ k : K, {p : K → ℝ | 0 ≤ p k} := by
        ext p; simp
      rw [heq]; exact isClosed_iInter fun k ↦ isClosed_le continuous_const (continuous_apply k)
    have h2 : IsClosed {p : K → ℝ | ∑ k : K, p k = 1} :=
      isClosed_eq (continuous_finsetSum univ fun k _ ↦ continuous_apply k) continuous_const
    exact h1.inter h2
  have hbdd : Bornology.IsBounded (simplex K) :=
    (Metric.isBounded_closedBall (x := (0 : K → ℝ)) (r := 1)).subset fun p hp ↦ by
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun k ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hp.1 k)]
        exact (single_le_sum (fun j _ ↦ hp.1 j) (mem_univ k)).trans_eq hp.2
  exact Metric.isCompact_of_isClosed_isBounded hclosed hbdd

/-- Explicit Carathéodory parametrization of `graphHull K f` with `m = |K| + 2` points. -/
def splitParam (K : Type*) [Fintype K] (f : (K → ℝ) → ℝ)
    (x : (Fin (Fintype.card K + 2) → ℝ) × (Fin (Fintype.card K + 2) → K → ℝ)) :
    (K → ℝ) × ℝ :=
  (∑ i : Fin (Fintype.card K + 2), x.1 i • x.2 i,
   ∑ i : Fin (Fintype.card K + 2), x.1 i * f (x.2 i))

/-- Parameter domain `Δ(Fin (|K| + 2)) × Δ(K)^(|K| + 2)` for Carathéodory splitting. -/
def splitDomain (K : Type*) [Fintype K] :
    Set ((Fin (Fintype.card K + 2) → ℝ) × (Fin (Fintype.card K + 2) → K → ℝ)) :=
  simplex (Fin (Fintype.card K + 2)) ×ˢ Set.univ.pi (fun _ ↦ simplex K)

/-- **Exact Carathéodory identity**: `graphHull K f` equals the image of the compact set
`Δ(Fin (|K| + 2)) × Δ(K)^(|K| + 2)` under `splitParam K f`. -/
theorem graphHull_eq_splitParam_image [Nonempty K] (f : (K → ℝ) → ℝ) :
    graphHull K f = splitParam K f '' splitDomain K := by
  set m := Fintype.card K + 2
  refine Set.ext fun z ↦ ⟨?_, ?_⟩
  · intro hz
    have hmem := hz
    rw [graphHull, convexHull_eq_union] at hmem
    simp only [Set.mem_iUnion] at hmem
    obtain ⟨t, ht_sub, ht_ind, hz_t⟩ := hmem
    classical
    rw [Finset.convexHull_eq] at hz_t
    rcases hz_t with ⟨w₀, hw₀_nn, hw₀_sum, hcm⟩
    have hcomb : ∑ x ∈ t, w₀ x • x = z := by
      rwa [Finset.centerMass_eq_of_sum_1 t id hw₀_sum] at hcm
    have hcard : t.card ≤ m := by
      by_cases ht_ne : t.Nonempty
      · obtain ⟨x₀, hx₀⟩ := ht_ne
        have hli : LinearIndependent ℝ (fun i : {y : t // y.1 ≠ x₀} ↦ i.1.1 - x₀) := by
          rw [Fintype.linearIndependent_iff]
          intro g hg i
          let w' : t → ℝ := fun y ↦
            if h : y.1 ≠ x₀ then g ⟨y, h⟩ else -∑ j : {y : t // y.1 ≠ x₀}, g j
          have hw'_sum : ∑ y : t, w' y = 0 := by
            have hsplit : ∑ y : t, w' y =
                (∑ y ∈ univ.filter (fun y : t ↦ y.1 ≠ x₀), w' y) +
                (∑ y ∈ univ.filter (fun y : t ↦ y.1 = x₀), w' y) := by
              rw [← sum_filter_add_sum_filter_not univ (fun y : t ↦ y.1 ≠ x₀)]
              congr 1; exact sum_congr (by ext y; simp) fun _ _ ↦ rfl
            rw [hsplit]
            have h1 : ∑ y ∈ univ.filter (fun y : t ↦ y.1 ≠ x₀), w' y =
                ∑ j : {y : t // y.1 ≠ x₀}, g j :=
              (sum_nbij (fun j : {y : t // y.1 ≠ x₀} ↦ j.1)
                (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun y hy ↦ ⟨⟨y, (mem_filter.mp hy).2⟩, mem_univ _, rfl⟩)
                (fun j _ ↦ by simp [w', j.2])).symm
            have h2 : ∑ y ∈ univ.filter (fun y : t ↦ y.1 = x₀), w' y =
                -∑ j : {y : t // y.1 ≠ x₀}, g j := by
              have hsing : univ.filter (fun y : t ↦ y.1 = x₀) = {⟨x₀, hx₀⟩} := by
                ext y; simp [Subtype.ext_iff]
              rw [hsing, sum_singleton]; simp [w']
            linarith
          have hw'_vsub : univ.weightedVSub Subtype.val w' = 0 := by
            rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw'_sum x₀]
            simp only [Finset.weightedVSubOfPoint_apply, vsub_eq_sub]
            have hsub : ∑ y : t, w' y • (y.1 - x₀) =
                ∑ j : {y : t // y.1 ≠ x₀}, g j • (j.1.1 - x₀) := by
              rw [← sum_filter_add_sum_filter_not univ (fun y : t ↦ y.1 ≠ x₀)]
              have hz : ∑ y ∈ univ.filter (fun y : t ↦ ¬y.1 ≠ x₀), w' y • (y.1 - x₀) = 0 :=
                sum_eq_zero fun y hy ↦ by
                  have := not_not.mp (mem_filter.mp hy).2; simp [this]
              rw [hz, add_zero]
              exact (sum_nbij (fun j : {y : t // y.1 ≠ x₀} ↦ j.1)
                (fun j _ ↦ mem_filter.mpr ⟨mem_univ _, j.2⟩)
                (fun _ _ _ _ h ↦ Subtype.ext h)
                (fun y hy ↦ ⟨⟨y, (mem_filter.mp hy).2⟩, mem_univ _, rfl⟩)
                (fun j _ ↦ by simp [w', j.2])).symm
            rw [hsub, hg]
          have h0 := ht_ind univ w' hw'_sum hw'_vsub i.1 (mem_univ i.1)
          simpa [w', i.2] using h0
        have hfin : Fintype.card {y : t // y.1 ≠ x₀} ≤ Module.finrank ℝ ((K → ℝ) × ℝ) :=
          hli.fintype_card_le_finrank
        have hc_eq : Fintype.card {y : t // y.1 ≠ x₀} + 1 = t.card := by
          have h1 : Fintype.card {y : t // y.1 ≠ x₀} = (univ.filter fun y : t ↦ y.1 ≠ x₀).card :=
            Fintype.card_subtype _
          have h2 : (univ.filter fun y : t ↦ ¬y.1 ≠ x₀).card = 1 := by
            have hsing : univ.filter (fun y : t ↦ ¬y.1 ≠ x₀) = {⟨x₀, hx₀⟩} := by
              ext y; simp [Subtype.ext_iff]
            rw [hsing, card_singleton]
          have hadd := card_filter_add_card_filter_not (s := (univ : Finset t))
            (p := fun y ↦ y.1 ≠ x₀)
          rw [h2, card_univ, Fintype.card_coe] at hadd; omega
        have hdim : Module.finrank ℝ ((K → ℝ) × ℝ) = Fintype.card K + 1 := by
          simp [Module.finrank_prod]
        omega
      · rw [not_nonempty_iff_eq_empty.mp ht_ne, card_empty]; omega
    let q₀ : K → ℝ := Pi.single (Classical.arbitrary K) 1
    have hq₀ : q₀ ∈ simplex K := dirac_mem_simplex _
    let e : Fin t.card ≃ t :=
      (finCongr (Fintype.card_coe t).symm).trans (Fintype.equivFin t).symm
    let w : Fin m → ℝ := fun i ↦ if h : i.1 < t.card then w₀ (e ⟨i.1, h⟩).1 else 0
    let q : Fin m → K → ℝ := fun i ↦ if h : i.1 < t.card then (e ⟨i.1, h⟩).1.1 else q₀
    have hw_nn : ∀ i, 0 ≤ w i := fun i ↦ by
      dsimp only [w]; split_ifs with h
      · exact hw₀_nn _ (e ⟨i.1, h⟩).2
      · exact le_rfl
    have hsum_cast : ∀ (g : Fin t.card → ℝ),
        ∑ i : Fin m, (if h : i.1 < t.card then g ⟨i.1, h⟩ else 0) = ∑ j : Fin t.card, g j :=
      fun g ↦ by
        let emb : Fin t.card ↪ Fin m := ⟨fun j ↦ ⟨j.1, lt_of_lt_of_le j.2 hcard⟩,
          fun j₁ j₂ heq ↦ Fin.ext (by exact congrArg (fun x : Fin m ↦ x.1) heq)⟩
        let G : Fin m → ℝ := fun i ↦ if h : i.1 < t.card then g ⟨i.1, h⟩ else 0
        symm
        calc ∑ j : Fin t.card, g j
            = ∑ j : Fin t.card, G (emb j) :=
              sum_congr rfl fun j _ ↦ by
                change g j = if h : j.1 < t.card then g ⟨j.1, h⟩ else 0
                split_ifs with h
                · rfl
                · exact absurd j.2 h
          _ = ∑ i ∈ univ.map emb, G i := (Finset.sum_map Finset.univ emb G).symm
          _ = ∑ i : Fin m, G i :=
              Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
                have hnot : ¬i.1 < t.card := fun hlt ↦
                  hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
                simp only [G, hnot, ↓reduceDIte]
    refine ⟨(w, q), ⟨⟨hw_nn, ?_⟩, fun i _ ↦ ?_⟩, ?_⟩
    · rw [show ∑ i : Fin m, w i = ∑ j : Fin t.card, w₀ (e j).1 from
          hsum_cast (fun j ↦ w₀ (e j).1),
        Equiv.sum_comp e (fun x : t ↦ w₀ x.1), Finset.sum_coe_sort t w₀, hw₀_sum]
    · dsimp only [q]; split_ifs with h
      · obtain ⟨q', hq', heq⟩ := ht_sub (e ⟨i.1, h⟩).2
        have : (e ⟨i.1, h⟩).1.1 = q' := by rw [← heq]
        rwa [this]
      · exact hq₀
    · apply Prod.ext
      · funext k
        change (∑ i : Fin m, w i • q i) k = z.1 k
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        have h1 : ∑ i : Fin m, w i * q i k =
            ∑ i : Fin m, if h : i.1 < t.card then w₀ (e ⟨i.1, h⟩).1 * (e ⟨i.1, h⟩).1.1 k else 0 :=
          sum_congr rfl fun i _ ↦ by
            by_cases h : i.1 < t.card <;> simp [w, q, h]
        rw [h1, hsum_cast (fun j ↦ w₀ (e j).1 * (e j).1.1 k),
          Equiv.sum_comp e (fun x : t ↦ w₀ x.1 * x.1.1 k),
          Finset.sum_coe_sort t fun x ↦ w₀ x * x.1 k]
        have hc1 := congrFun (congrArg Prod.fst hcomb) k
        simpa [Prod.fst_sum, Prod.smul_fst, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hc1
      · change ∑ i : Fin m, w i * f (q i) = z.2
        have h2 : ∑ i : Fin m, w i * f (q i) =
            ∑ i : Fin m, if h : i.1 < t.card then w₀ (e ⟨i.1, h⟩).1 * (e ⟨i.1, h⟩).1.2 else 0 :=
          sum_congr rfl fun i _ ↦ by
            by_cases h : i.1 < t.card
            · simp only [w, q, h, ↓reduceDIte]
              obtain ⟨q', _, heq⟩ := ht_sub (e ⟨i.1, h⟩).2
              rw [← heq]
            · simp [w, h]
        rw [h2, hsum_cast (fun j ↦ w₀ (e j).1 * (e j).1.2),
          Equiv.sum_comp e (fun x : t ↦ w₀ x.1 * x.1.2),
          Finset.sum_coe_sort t fun x ↦ w₀ x * x.2]
        have hc2 := congrArg Prod.snd hcomb
        simpa [Prod.snd_sum, Prod.smul_snd, smul_eq_mul] using hc2
  · rintro ⟨⟨w, q⟩, ⟨hw, hq⟩, rfl⟩
    have heq : splitParam K f (w, q) = ∑ i : Fin m, w i • (q i, f (q i)) := by
      apply Prod.ext
      · simp only [splitParam, Prod.fst_sum, Prod.smul_fst]; convert rfl
      · simp only [splitParam, Prod.snd_sum, Prod.smul_snd, smul_eq_mul]; convert rfl
    rw [heq]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw.1 i) hw.2 fun i _ ↦
      subset_convexHull ℝ _ ⟨q i, hq i (Set.mem_univ _), rfl⟩

theorem isCompact_graphHull [Nonempty K] {f : (K → ℝ) → ℝ} (hf : Continuous f) :
    IsCompact (graphHull K f) := by
  rw [graphHull_eq_splitParam_image]
  have hdom : IsCompact (splitDomain K) :=
    (isCompact_simplex _).prod (isCompact_univ_pi fun _ ↦ isCompact_simplex K)
  have hcont : Continuous (splitParam K f) :=
    (continuous_finsetSum univ fun i _ ↦
      ((continuous_apply i).comp continuous_fst).smul
        ((continuous_apply i).comp continuous_snd)).prodMk
      (continuous_finsetSum univ fun i _ ↦
        ((continuous_apply i).comp continuous_fst).mul
          (hf.comp ((continuous_apply i).comp continuous_snd)))
  exact hdom.image hcont

theorem le_bound_of_mem_graphHull {f : (K → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ q ∈ simplex K, f q ≤ M) {p : K → ℝ} {v : ℝ}
    (h : (p, v) ∈ graphHull K f) : v ≤ M := by
  have hconv : Convex ℝ {x : (K → ℝ) × ℝ | x.2 ≤ M} := by
    rintro a ha b hb s t hs ht hst
    change s * a.2 + t * b.2 ≤ M
    have h1 := mul_le_mul_of_nonneg_left ha hs
    have h2 := mul_le_mul_of_nonneg_left hb ht
    have h3 : (s + t) * M = M := by rw [hst, one_mul]
    linarith
  exact convexHull_min (by rintro _ ⟨q, hq, rfl⟩; exact hM q hq) hconv h

theorem mem_graphHull_self {f : (K → ℝ) → ℝ} {p : K → ℝ} (hp : p ∈ simplex K) :
    (p, f p) ∈ graphHull K f :=
  subset_convexHull ℝ _ ⟨p, hp, rfl⟩

theorem concavification_slice_bddAbove {f : (K → ℝ) → ℝ} {M : ℝ}
    (hM : ∀ q ∈ simplex K, f q ≤ M) (p : K → ℝ) :
    BddAbove {v : ℝ | (p, v) ∈ graphHull K f} :=
  ⟨M, fun _ hv ↦ le_bound_of_mem_graphHull hM hv⟩

theorem concavification_slice_nonempty {f : (K → ℝ) → ℝ} {p : K → ℝ} (hp : p ∈ simplex K) :
    {v : ℝ | (p, v) ∈ graphHull K f}.Nonempty :=
  ⟨f p, mem_graphHull_self hp⟩

theorem mem_graphHull_concavification [Nonempty K] {f : (K → ℝ) → ℝ} (hf : Continuous f)
    {p : K → ℝ} (hp : p ∈ simplex K) :
    (p, concavification f p) ∈ graphHull K f := by
  have hclosed : IsClosed {v : ℝ | (p, v) ∈ graphHull K f} :=
    (isCompact_graphHull hf).isClosed.preimage (continuous_const.prodMk continuous_id)
  have hbdd : BddAbove {v : ℝ | (p, v) ∈ graphHull K f} := by
    obtain ⟨q₀, _, hM⟩ := (isCompact_simplex K).exists_isMaxOn ⟨p, hp⟩ hf.continuousOn
    exact concavification_slice_bddAbove (fun q hq ↦ hM hq) p
  exact hclosed.csSup_mem (concavification_slice_nonempty hp) hbdd

theorem concavification_exists_caratheodory_split [Nonempty K] {f : (K → ℝ) → ℝ}
    (hf : Continuous f) {p : K → ℝ} (hp : p ∈ simplex K) :
    ∃ (w : Fin (Fintype.card K + 2) → ℝ) (q : Fin (Fintype.card K + 2) → K → ℝ),
      (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ (∀ i, q i ∈ simplex K) ∧
      (∑ i, w i • q i = p) ∧ (∑ i, w i * f (q i) = concavification f p) := by
  have hmem := mem_graphHull_concavification hf hp
  rw [graphHull_eq_splitParam_image] at hmem
  rcases hmem with ⟨⟨w, q⟩, ⟨hw, hq⟩, heq⟩
  exact ⟨w, q, hw.1, hw.2, fun i ↦ hq i (Set.mem_univ _),
    congrArg Prod.fst heq, congrArg Prod.snd heq⟩

theorem concavification_le_of_split {f : (K → ℝ) → ℝ} (hf : Continuous f)
    {m : ℕ} {w : Fin m → ℝ} {q : Fin m → K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1) (hq : ∀ i, q i ∈ simplex K)
    {p : K → ℝ} (hp : ∑ i, w i • q i = p) :
    ∑ i, w i * f (q i) ≤ concavification f p := by
  have hp_mem : p ∈ simplex K := by
    rw [← hp]
    refine ⟨fun k ↦ by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_nonneg fun i _ ↦ mul_nonneg (hw i) ((hq i).1 k), ?_⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [sum_comm]
    calc ∑ i : Fin m, ∑ k : K, w i * q i k
        = ∑ i : Fin m, w i * ∑ k : K, q i k := sum_congr rfl fun i _ ↦ (mul_sum _ _ _).symm
      _ = ∑ i : Fin m, w i * 1 := sum_congr rfl fun i _ ↦ by rw [(hq i).2]
      _ = 1 := by simp [hwsum]
  obtain ⟨q₀, _, hM⟩ := (isCompact_simplex K).exists_isMaxOn ⟨p, hp_mem⟩ hf.continuousOn
  have hmem : (p, ∑ i, w i * f (q i)) ∈ graphHull K f := by
    have hcomb : ∑ i : Fin m, w i • (q i, f (q i)) = (p, ∑ i, w i * f (q i)) :=
      Prod.ext (by simpa [Prod.fst_sum] using hp) (by simp [Prod.snd_sum, smul_eq_mul])
    rw [← hcomb]
    exact (convex_convexHull ℝ _).sum_mem (fun i _ ↦ hw i) hwsum fun i _ ↦ mem_graphHull_self (hq i)
  exact le_csSup (concavification_slice_bddAbove (fun r hr ↦ hM hr) p) hmem

/-- **Supporting affine hyperplane duality for concavification on `Δ(K)`**. -/
theorem concavification_exists_supporting_vector [Nonempty K] {f : (K → ℝ) → ℝ}
    (hf : Continuous f) {p : K → ℝ} (hp : p ∈ simplex K) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : K → ℝ,
      (∀ q ∈ simplex K, f q ≤ ∑ k : K, q k * c k) ∧
      (∑ k : K, p k * c k ≤ concavification f p + ε) := by
  have hclosed : IsClosed (graphHull K f) := (isCompact_graphHull hf).isClosed
  have hconv : Convex ℝ (graphHull K f) := convex_convexHull ℝ _
  have hp_in : (p, concavification f p) ∈ graphHull K f := mem_graphHull_concavification hf hp
  have hnot : (p, concavification f p + ε) ∉ graphHull K f := by
    intro hmem
    obtain ⟨q₀, _, hM⟩ := (isCompact_simplex K).exists_isMaxOn ⟨p, hp⟩ hf.continuousOn
    have hle := le_csSup (concavification_slice_bddAbove (fun r hr ↦ hM hr) p) hmem
    change concavification f p + ε ≤ concavification f p at hle
    linarith
  obtain ⟨L, u, hu_lt, hL_gt⟩ := geometric_hahn_banach_point_closed hconv hclosed hnot
  set β : ℝ := -L (0, 1)
  have hβ_pos : 0 < β := by
    have h1 := hL_gt (p, concavification f p) hp_in
    have hsplit : L (p, concavification f p + ε) = L (p, concavification f p) + ε * L (0, 1) := by
      have heq : ((p, concavification f p + ε) : (K → ℝ) × ℝ) =
          (p, concavification f p) + ε • (0, 1) := Prod.ext (by simp) (by simp)
      rw [heq, map_add, map_smul, smul_eq_mul]
    have : 0 < ε * β := by dsimp [β]; linarith
    exact pos_of_mul_pos_right this hε.le
  classical
  let c : K → ℝ := fun k ↦ (L (Pi.single k 1, 0) - u) / β
  have hL_eval : ∀ (q : K → ℝ) (t : ℝ),
      L (q, t) = (∑ k : K, q k * L (Pi.single k 1, 0)) - t * β := fun q t ↦ by
    have hq_eq : (q, t) = (∑ k : K, q k • ((Pi.single k 1 : K → ℝ), (0 : ℝ))) + t • (0, 1) := by
      apply Prod.ext
      · simp only [Prod.fst_add, Prod.smul_fst, smul_zero, add_zero, Prod.fst_sum]
        ext j; simp [Pi.single_apply]
      · simp [Prod.snd_add, Prod.snd_sum, smul_eq_mul]
    rw [hq_eq, map_add, map_sum, map_smul, smul_eq_mul]
    have hsum : ∑ k : K, L (q k • ((Pi.single k 1 : K → ℝ), (0 : ℝ))) =
        ∑ k : K, q k * L (Pi.single k 1, 0) :=
      sum_congr rfl fun k _ ↦ by rw [map_smul, smul_eq_mul]
    rw [hsum]; dsimp [β]; ring
  have hsum_c : ∀ q ∈ simplex K,
      ∑ k : K, q k * c k = ((∑ k : K, q k * L (Pi.single k 1, 0)) - u) / β := fun q hq ↦ by
    calc ∑ k : K, q k * c k
        = ∑ k : K, (q k * L (Pi.single k 1, 0) - q k * u) * β⁻¹ :=
          sum_congr rfl fun k _ ↦ by dsimp [c]; ring
      _ = (∑ k : K, (q k * L (Pi.single k 1, 0) - q k * u)) * β⁻¹ := (sum_mul _ _ _).symm
      _ = ((∑ k : K, q k * L (Pi.single k 1, 0)) - u) / β := by
          rw [sum_sub_distrib, ← sum_mul, hq.2, one_mul, div_eq_mul_inv]
  refine ⟨c, ?_, ?_⟩
  · intro q hq
    have h1 := hL_gt (q, f q) (mem_graphHull_self hq)
    rw [hL_eval] at h1
    rw [hsum_c q hq, le_div_iff₀ hβ_pos]; linarith
  · have h2 := hu_lt
    rw [hL_eval] at h2
    rw [hsum_c p hp, div_le_iff₀ hβ_pos]; linarith

/-! ### Part 3: Concrete finite-horizon repeated games -/

/-- Public history of length `t` recording action pairs. -/
abbrev PubHist (A B : Type*) (t : ℕ) := Fin t → A × B

/-- Behavioral strategy for the informed player (player 1). -/
structure BehavioralStrategy1 (K A B : Type*) [Fintype A] where
  /-- Action-distribution choice at stage `t` given public history. -/
  play : K → (t : ℕ) → PubHist A B t → {x : A → ℝ // x ∈ simplex A}

/-- Behavioral strategy for the uninformed player (player 2). -/
structure BehavioralStrategy2 (A B : Type*) [Fintype B] where
  /-- Action-distribution choice at stage `t` given public history. -/
  play : (t : ℕ) → PubHist A B t → {y : B → ℝ // y ∈ simplex B}

/-- Appends one action pair to a public history. -/
def snocHist {A B : Type*} {t : ℕ} (h : PubHist A B t) (ab : A × B) : PubHist A B (t + 1) :=
  Fin.snoc h ab

/-- Remaining expected payoff along a continuation play. -/
noncomputable def remPayoff (G : IncompleteInfoGame K A B)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B)
    (k : K) : ∀ (_m t : ℕ), PubHist A B t → ℝ
  | 0, _, _ => 0
  | m + 1, t, h =>
      FiniteProbability.expectation (σ.play k t h).1 fun a ↦
        FiniteProbability.expectation (τ.play t h).1 fun b ↦
          G.payoff k a b + remPayoff G σ τ k m (t + 1) (snocHist h (a, b))

/-- Total expected `n`-stage payoff under prior `p`. -/
noncomputable def expPayoff (G : IncompleteInfoGame K A B) (n : ℕ) (p : K → ℝ)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B) : ℝ :=
  ∑ k : K, p k * remPayoff G σ τ k n 0 Fin.elim0

/-- Normalized `n`-stage lower value under prior `p`. -/
noncomputable def avgLowerVal (G : IncompleteInfoGame K A B) (n : ℕ) (p : K → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sSup (Set.range fun σ : BehavioralStrategy1 K A B ↦
    sInf (Set.range fun τ : BehavioralStrategy2 A B ↦ expPayoff G n p σ τ))

/-- Normalized `n`-stage upper value under prior `p`. -/
noncomputable def avgUpperVal (G : IncompleteInfoGame K A B) (n : ℕ) (p : K → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * sInf (Set.range fun τ : BehavioralStrategy2 A B ↦
    sSup (Set.range fun σ : BehavioralStrategy1 K A B ↦ expPayoff G n p σ τ))

theorem abs_remPayoff_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B)
    (k : K) (m t : ℕ) (h : PubHist A B t) :
    |remPayoff G σ τ k m t h| ≤ (m : ℝ) * payoffBound G := by
  induction m generalizing t h with
  | zero => simp [remPayoff]
  | succ m ih =>
    simp only [remPayoff, Nat.cast_succ, add_mul, one_mul]
    refine abs_exp_le (σ.play k t h).2 fun a ↦ abs_exp_le (τ.play t h).2 fun b ↦ ?_
    exact (abs_add_le _ _).trans (by
      linarith [abs_payoff_le_payoffBound G k a b, ih (t + 1) (snocHist h (a, b))])

theorem abs_expPayoff_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (n : ℕ) {p : K → ℝ} (hp : p ∈ simplex K)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B) :
    |expPayoff G n p σ τ| ≤ (n : ℝ) * payoffBound G :=
  abs_exp_le hp fun k ↦ abs_remPayoff_le G σ τ k n 0 Fin.elim0

theorem avgLowerVal_le_avgUpperVal [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (n : ℕ) {p : K → ℝ} (hp : p ∈ simplex K) :
    avgLowerVal G n p ≤ avgUpperVal G n p := by
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (Nat.cast_nonneg n))
  obtain ⟨a₀⟩ := ‹Nonempty A›; obtain ⟨b₀⟩ := ‹Nonempty B›; classical
  have hne1 : Nonempty (BehavioralStrategy1 K A B) :=
    ⟨⟨fun _ _ _ ↦ ⟨Pi.single a₀ 1, dirac_mem_simplex a₀⟩⟩⟩
  have hne2 : Nonempty (BehavioralStrategy2 A B) :=
    ⟨⟨fun _ _ ↦ ⟨Pi.single b₀ 1, dirac_mem_simplex b₀⟩⟩⟩
  have hbd_lo : ∀ σ, BddBelow (Set.range fun τ ↦ expPayoff G n p σ τ) := fun σ ↦
    ⟨-((n : ℝ) * payoffBound G), by
      rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (abs_expPayoff_le G n hp σ τ)).1⟩
  have hbd_hi : ∀ τ, BddAbove (Set.range fun σ ↦ expPayoff G n p σ τ) := fun τ ↦
    ⟨(n : ℝ) * payoffBound G, by
      rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (abs_expPayoff_le G n hp σ τ)).2⟩
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨σ, rfl⟩
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨τ, rfl⟩
  exact (csInf_le (hbd_lo σ) ⟨τ, rfl⟩).trans (le_csSup (hbd_hi τ) ⟨σ, rfl⟩)

/-! ### Part 4: Aumann–Maschler upper bound via Blackwell approachability -/

/-- Positive-part squared-norm potential for Blackwell approachability. -/
def excessPot (s : K → ℝ) : ℝ := ∑ k : K, (max 0 (s k)) ^ 2

theorem excessPot_nonneg (s : K → ℝ) : 0 ≤ excessPot s := sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sq_max_add_le (u d : ℝ) :
    (max 0 (u + d)) ^ 2 ≤ (max 0 u) ^ 2 + 2 * max 0 u * d + d ^ 2 := by
  by_cases h : u + d ≤ 0
  · rw [max_eq_left h]; nlinarith [sq_nonneg (max 0 u + d)]
  · push Not at h; rw [max_eq_right h.le]
    have hsq := pow_le_pow_left₀ h.le (add_le_add (le_max_right 0 u) le_rfl) 2
    nlinarith

/-- Blackwell approachability strategy for the uninformed player. -/
@[nolint unusedArguments]
noncomputable def blackwellStrategy [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) (c : K → ℝ) : BehavioralStrategy2 A B where
  play t h := by
    classical
    let s : K → ℝ := fun k ↦ (∑ j : Fin t, G.payoff k (h j).1 (h j).2) - (t : ℝ) * c k
    let W : ℝ := ∑ k : K, max 0 (s k)
    by_cases hW : 0 < W
    · exact ⟨nrOptY G (fun k ↦ max 0 (s k) / W), nrOptY_mem G _⟩
    · exact ⟨Pi.single (Classical.arbitrary B) 1, dirac_mem_simplex _⟩

/-- Expected squared excess of the public running payoff vector `S_{t+m} - (t+m) c`. -/
noncomputable def remExcessPot (G : IncompleteInfoGame K A B) (c : K → ℝ)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B)
    (k : K) : ∀ (_m t : ℕ), PubHist A B t → ℝ
  | 0, t, h => excessPot fun k' ↦ (∑ j : Fin t, G.payoff k' (h j).1 (h j).2) - (t : ℝ) * c k'
  | m + 1, t, h =>
      FiniteProbability.expectation (σ.play k t h).1 fun a ↦
        FiniteProbability.expectation (τ.play t h).1 fun b ↦
          remExcessPot G c σ τ k m (t + 1) (snocHist h (a, b))

theorem remExcessPot_blackwell_le [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {c : K → ℝ}
    (hc : ∀ q ∈ simplex K, nrValue G q ≤ ∑ k : K, q k * c k)
    {B_c : ℝ} (hBc : ∀ k a b, |G.payoff k a b - c k| ≤ B_c)
    (σ : BehavioralStrategy1 K A B) (k : K) :
    ∀ (m t : ℕ) (h : PubHist A B t),
      remExcessPot G c σ (blackwellStrategy G c) k m t h ≤
        excessPot (fun k' ↦ (∑ j : Fin t, G.payoff k' (h j).1 (h j).2) - (t : ℝ) * c k') +
        (m : ℝ) * (Fintype.card K : ℝ) * B_c ^ 2 := by
  intro m; induction m with
  | zero => intro t h; simp [remExcessPot]
  | succ m ih =>
    intro t h
    set s : K → ℝ := fun k' ↦ (∑ j : Fin t, G.payoff k' (h j).1 (h j).2) - (t : ℝ) * c k'
    set y : B → ℝ := ((blackwellStrategy G c).play t h).1
    have hy_mem : y ∈ simplex B := ((blackwellStrategy G c).play t h).2
    have hstep_ih : remExcessPot G c σ (blackwellStrategy G c) k (m + 1) t h ≤
        (FiniteProbability.expectation (σ.play k t h).1 fun a ↦
          FiniteProbability.expectation y fun b ↦
            excessPot fun k' ↦ s k' + (G.payoff k' a b - c k')) +
        (m : ℝ) * (Fintype.card K : ℝ) * B_c ^ 2 := by
      rw [remExcessPot]
      have h1 : ∀ a b,
          remExcessPot G c σ (blackwellStrategy G c) k m (t + 1) (snocHist h (a, b)) ≤
          excessPot (fun k' ↦ s k' + (G.payoff k' a b - c k')) +
            (m : ℝ) * (Fintype.card K : ℝ) * B_c ^ 2 := fun a b ↦ by
        have hi := ih (t + 1) (snocHist h (a, b))
        have heq : (fun k' ↦ (∑ j : Fin (t + 1),
              G.payoff k' (snocHist h (a, b) j).1 (snocHist h (a, b) j).2) -
            ((t + 1 : ℕ) : ℝ) * c k') = fun k' ↦ s k' + (G.payoff k' a b - c k') := by
          funext k'; rw [Fin.sum_univ_castSucc]
          simp only [snocHist, Fin.snoc_castSucc, Fin.snoc_last, s, Nat.cast_succ]; ring
        rwa [heq] at hi
      have hadd := exp_mono (σ.play k t h).2 fun a ↦ exp_mono hy_mem fun b ↦ h1 a b
      have hcy : ∀ a, FiniteProbability.expectation y (fun b ↦
            excessPot (fun k' ↦ s k' + (G.payoff k' a b - c k')) +
              (m : ℝ) * (Fintype.card K : ℝ) * B_c ^ 2) =
          FiniteProbability.expectation y (fun b ↦
            excessPot (fun k' ↦ s k' + (G.payoff k' a b - c k'))) +
          (m : ℝ) * (Fintype.card K : ℝ) * B_c ^ 2 := fun a ↦ by
        rw [exp_add, exp_const hy_mem]
      simp only [hcy] at hadd
      rw [exp_add, exp_const (σ.play k t h).2] at hadd
      exact hadd
    have hblackwell_a : ∀ a : A,
        FiniteProbability.expectation y (fun b ↦
          excessPot fun k' ↦ s k' + (G.payoff k' a b - c k')) ≤
        excessPot s + (Fintype.card K : ℝ) * B_c ^ 2 := fun a ↦ by
      have hquad : ∀ b : B,
          excessPot (fun k' ↦ s k' + (G.payoff k' a b - c k')) ≤
          excessPot s + 2 * (∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) +
            (Fintype.card K : ℝ) * B_c ^ 2 := fun b ↦ by
        calc excessPot (fun k' ↦ s k' + (G.payoff k' a b - c k'))
            ≤ ∑ k' : K, ((max 0 (s k')) ^ 2 +
                2 * max 0 (s k') * (G.payoff k' a b - c k') +
                (G.payoff k' a b - c k') ^ 2) :=
              sum_le_sum fun k' _ ↦ sq_max_add_le (s k') (G.payoff k' a b - c k')
          _ = excessPot s + 2 * (∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) +
                ∑ k' : K, (G.payoff k' a b - c k') ^ 2 := by
              simp only [excessPot, sum_add_distrib, mul_sum, mul_assoc]
          _ ≤ excessPot s + 2 * (∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) +
                (Fintype.card K : ℝ) * B_c ^ 2 := by
              refine add_le_add le_rfl ?_
              calc ∑ k' : K, (G.payoff k' a b - c k') ^ 2
                  ≤ ∑ _k' : K, B_c ^ 2 := sum_le_sum fun k' _ ↦ by
                    have h := pow_le_pow_left₀ (abs_nonneg _) (hBc k' a b) 2
                    rwa [sq_abs] at h
                _ = (Fintype.card K : ℝ) * B_c ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
      have hexp := exp_mono hy_mem hquad
      have hsep : FiniteProbability.expectation y
          (fun b ↦ ∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) ≤ 0 := by
        set W : ℝ := ∑ k' : K, max 0 (s k')
        by_cases hW : 0 < W
        · let q : K → ℝ := fun k' ↦ max 0 (s k') / W
          have hq_mem : q ∈ simplex K :=
            ⟨fun k' ↦ div_nonneg (le_max_left _ _) hW.le, by
              simp only [q, div_eq_mul_inv, ← sum_mul]; exact mul_inv_cancel₀ hW.ne'⟩
          have hy_eq : y = nrOptY G q := by
            classical
            dsimp only [y, blackwellStrategy]
            rw [dite_eq_left hW]
          have hswap : FiniteProbability.expectation y
              (fun b ↦ ∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) =
              W * (FiniteProbability.expectation y (avgPayoff G q a) - ∑ k' : K, q k' * c k') := by
            have h1 : ∀ b, ∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k') =
                W * (avgPayoff G q a b - ∑ k' : K, q k' * c k') := fun b ↦ by
              simp only [avgPayoff, q, mul_sub, sum_sub_distrib, mul_sum]
              congr 1 <;> exact sum_congr rfl fun k' _ ↦ by field_simp [hW.ne']
            simp only [h1, exp_mul, exp_sub, exp_const hy_mem]
          rw [hswap, hy_eq]
          exact mul_nonpos_of_nonneg_of_nonpos hW.le
            (sub_nonpos.mpr ((nrOptY_pure_le G q a).trans (hc q hq_mem)))
        · have hall0 : ∀ k' : K, max 0 (s k') = 0 := fun k' ↦
            le_antisymm
              ((single_le_sum (fun j _ ↦ le_max_left 0 (s j)) (mem_univ k')).trans (not_lt.mp hW))
              (le_max_left 0 (s k'))
          simp [hall0, FiniteProbability.expectation]
      have hlin : FiniteProbability.expectation y
          (fun b ↦ excessPot s + 2 * (∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) +
            (Fintype.card K : ℝ) * B_c ^ 2) =
          excessPot s + 2 * FiniteProbability.expectation y
            (fun b ↦ ∑ k' : K, max 0 (s k') * (G.payoff k' a b - c k')) +
          (Fintype.card K : ℝ) * B_c ^ 2 := by
        rw [exp_add, exp_add, exp_mul, exp_const hy_mem, exp_const hy_mem]
      rw [hlin] at hexp; linarith
    have havg_a := exp_mono (σ.play k t h).2 hblackwell_a
    rw [exp_const (σ.play k t h).2] at havg_a
    have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
    rw [hcast]; linarith

private lemma remExcessPot_nonneg (G : IncompleteInfoGame K A B) (c : K → ℝ)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B) (k : K) :
    ∀ (m t : ℕ) (h : PubHist A B t), 0 ≤ remExcessPot G c σ τ k m t h
  | 0, _, _ => excessPot_nonneg _
  | m + 1, t, h =>
      exp_nonneg (σ.play k t h).2 fun a ↦
        exp_nonneg (τ.play t h).2 fun b ↦
          remExcessPot_nonneg G c σ τ k m (t + 1) (snocHist h (a, b))

private lemma exp_sqrt_le_sqrt_exp {ι : Type*} [Fintype ι] {w : ι → ℝ} (hw : w ∈ simplex ι)
    {u : ι → ℝ} (hu : ∀ i, 0 ≤ u i) :
    FiniteProbability.expectation w (fun i ↦ Real.sqrt (u i)) ≤
      Real.sqrt (FiniteProbability.expectation w u) := by
  have hsq : (∑ i, w i * Real.sqrt (u i)) ^ 2 ≤ (∑ i, w i) * (∑ i, w i * u i) := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq univ
      (fun i ↦ Real.sqrt (w i)) (fun i ↦ Real.sqrt (w i) * Real.sqrt (u i))
    have hlhs : ∑ i, Real.sqrt (w i) * (Real.sqrt (w i) * Real.sqrt (u i)) =
        ∑ i, w i * Real.sqrt (u i) :=
      sum_congr rfl fun i _ ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw.1 i)]
    have hrhs1 : ∑ i, Real.sqrt (w i) ^ 2 = ∑ i, w i :=
      sum_congr rfl fun i _ ↦ Real.sq_sqrt (hw.1 i)
    have hrhs2 : ∑ i, (Real.sqrt (w i) * Real.sqrt (u i)) ^ 2 = ∑ i, w i * u i :=
      sum_congr rfl fun i _ ↦ by rw [mul_pow, Real.sq_sqrt (hw.1 i), Real.sq_sqrt (hu i)]
    rwa [hlhs, hrhs1, hrhs2] at h
  rw [hw.2, one_mul] at hsq
  have he_nn : 0 ≤ ∑ i, w i * Real.sqrt (u i) :=
    sum_nonneg fun i _ ↦ mul_nonneg (hw.1 i) (Real.sqrt_nonneg _)
  exact (Real.sqrt_sq he_nn).symm.trans_le (Real.sqrt_le_sqrt hsq)

private lemma remPayoff_sub_le_sqrt_remExcessPot (G : IncompleteInfoGame K A B) (c : K → ℝ)
    (σ : BehavioralStrategy1 K A B) (τ : BehavioralStrategy2 A B) (k : K) :
    ∀ (m t : ℕ) (h : PubHist A B t),
      remPayoff G σ τ k m t h +
        ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) - ((t + m : ℕ) : ℝ) * c k) ≤
      Real.sqrt (remExcessPot G c σ τ k m t h) := by
  intro m; induction m with
  | zero =>
    intro t h
    simp only [remPayoff, add_zero, zero_add, remExcessPot]
    have h1 : (max 0 ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) - (t : ℝ) * c k)) ^ 2 ≤
        excessPot (fun k' ↦ (∑ j : Fin t, G.payoff k' (h j).1 (h j).2) - (t : ℝ) * c k') :=
      single_le_sum (f := fun k' ↦ (max 0
        ((∑ j : Fin t, G.payoff k' (h j).1 (h j).2) - (t : ℝ) * c k')) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (mem_univ k)
    exact (le_max_right 0 _).trans ((Real.sqrt_sq (le_max_left 0 _)).symm.trans_le
      (Real.sqrt_le_sqrt h1))
  | succ m ih =>
    intro t h
    have hpt : ∀ a b,
        G.payoff k a b + remPayoff G σ τ k m (t + 1) (snocHist h (a, b)) +
          ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) - ((t + (m + 1) : ℕ) : ℝ) * c k) ≤
        Real.sqrt (remExcessPot G c σ τ k m (t + 1) (snocHist h (a, b))) := fun a b ↦ by
      have hi := ih (t + 1) (snocHist h (a, b))
      have heq : (∑ j : Fin (t + 1), G.payoff k (snocHist h (a, b) j).1 (snocHist h (a, b) j).2) -
          ((t + 1 + m : ℕ) : ℝ) * c k =
          G.payoff k a b + ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) -
            ((t + (m + 1) : ℕ) : ℝ) * c k) := by
        rw [Fin.sum_univ_castSucc]
        simp only [snocHist, Fin.snoc_castSucc, Fin.snoc_last]; push_cast; ring
      linarith
    have h1 := exp_mono (σ.play k t h).2 fun a ↦ exp_mono (τ.play t h).2 fun b ↦ hpt a b
    have hadd_eq : (FiniteProbability.expectation (σ.play k t h).1 fun a ↦
        FiniteProbability.expectation (τ.play t h).1 fun b ↦
          G.payoff k a b + remPayoff G σ τ k m (t + 1) (snocHist h (a, b)) +
            ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) - ((t + (m + 1) : ℕ) : ℝ) * c k)) =
        remPayoff G σ τ k (m + 1) t h +
          ((∑ j : Fin t, G.payoff k (h j).1 (h j).2) - ((t + (m + 1) : ℕ) : ℝ) * c k) := by
      simp only [remPayoff, exp_add, exp_const (τ.play t h).2, exp_const (σ.play k t h).2]
    rw [hadd_eq] at h1
    refine h1.trans ?_
    refine (exp_mono (σ.play k t h).2 fun a ↦
      exp_sqrt_le_sqrt_exp (τ.play t h).2 fun b ↦
        remExcessPot_nonneg G c σ τ k m (t + 1) (snocHist h (a, b))).trans ?_
    exact exp_sqrt_le_sqrt_exp (σ.play k t h).2 fun a ↦
      exp_nonneg (τ.play t h).2 fun b ↦
        remExcessPot_nonneg G c σ τ k m (t + 1) (snocHist h (a, b))

/-- **Aumann–Maschler Blackwell upper bound**: Player 2's uninformed `blackwellStrategy G c` holds
every informed Player 1 strategy `σ` to at most `n * ∑_k p_k c_k + B_c * √(n * |K|)`. -/
@[main_result, folklore]
theorem aumann_maschler_upper_bound [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {p : K → ℝ} (hp : p ∈ simplex K)
    {c : K → ℝ} (hc : ∀ q ∈ simplex K, nrValue G q ≤ ∑ k : K, q k * c k)
    {B_c : ℝ} (hBc : ∀ k a b, |G.payoff k a b - c k| ≤ B_c)
    (n : ℕ) (σ : BehavioralStrategy1 K A B) :
    expPayoff G n p σ (blackwellStrategy G c) ≤
      (n : ℝ) * (∑ k : K, p k * c k) + B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) := by
  have hBc_nn : 0 ≤ B_c := by
    obtain ⟨k⟩ := ‹Nonempty K›; obtain ⟨a⟩ := ‹Nonempty A›; obtain ⟨b⟩ := ‹Nonempty B›
    exact (abs_nonneg _).trans (hBc k a b)
  have hstate : ∀ k : K,
      remPayoff G σ (blackwellStrategy G c) k n 0 Fin.elim0 ≤
        (n : ℝ) * c k + B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) := fun k ↦ by
    have h1 := remPayoff_sub_le_sqrt_remExcessPot G c σ (blackwellStrategy G c) k n 0 Fin.elim0
    simp only [Finset.univ_eq_empty, sum_empty, zero_add, zero_sub] at h1
    have h2 := remExcessPot_blackwell_le G hc hBc σ k n 0 Fin.elim0
    simp only [Finset.univ_eq_empty, sum_empty, Nat.cast_zero, zero_mul, sub_self, excessPot,
      max_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sum_const_zero,
      zero_add] at h2
    have h3 : Real.sqrt (remExcessPot G c σ (blackwellStrategy G c) k n 0 Fin.elim0) ≤
        B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) :=
      (Real.sqrt_le_sqrt h2).trans_eq <| by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hBc_nn, mul_comm]
    linarith
  calc expPayoff G n p σ (blackwellStrategy G c)
      ≤ ∑ k : K, p k * ((n : ℝ) * c k + B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ))) :=
        sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hstate k) (hp.1 k)
    _ = (n : ℝ) * (∑ k : K, p k * c k) + B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) := by
        simp only [mul_add, sum_add_distrib, ← sum_mul, hp.2, one_mul, mul_sum]
        congr 1; exact sum_congr rfl fun k _ ↦ by ring

theorem avgUpperVal_le_supporting [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {n : ℕ} (hn : 0 < n) {p : K → ℝ} (hp : p ∈ simplex K)
    {c : K → ℝ} (hc : ∀ q ∈ simplex K, nrValue G q ≤ ∑ k : K, q k * c k)
    {B_c : ℝ} (hBc : ∀ k a b, |G.payoff k a b - c k| ≤ B_c) :
    avgUpperVal G n p ≤
      (∑ k : K, p k * c k) + B_c * Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  obtain ⟨a₀⟩ := ‹Nonempty A›; classical
  let σ₀ : BehavioralStrategy1 K A B := ⟨fun _ _ _ ↦ ⟨Pi.single a₀ 1, dirac_mem_simplex a₀⟩⟩
  have hbd_tau : BddBelow (Set.range fun τ : BehavioralStrategy2 A B ↦
      sSup (Set.range fun σ : BehavioralStrategy1 K A B ↦ expPayoff G n p σ τ)) := by
    refine ⟨-((n : ℝ) * payoffBound G), ?_⟩
    rintro _ ⟨τ, rfl⟩
    exact (abs_le.mp (abs_expPayoff_le G n hp σ₀ τ)).1.trans
      (le_csSup ⟨(n : ℝ) * payoffBound G, by
        rintro _ ⟨σ, rfl⟩; exact (abs_le.mp (abs_expPayoff_le G n hp σ τ)).2⟩ ⟨σ₀, rfl⟩)
  have hsup_le : sSup (Set.range fun σ : BehavioralStrategy1 K A B ↦
      expPayoff G n p σ (blackwellStrategy G c)) ≤
      (n : ℝ) * (∑ k : K, p k * c k) + B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) :=
    csSup_le ⟨_, ⟨σ₀, rfl⟩⟩
      (by rintro _ ⟨σ, rfl⟩; exact aumann_maschler_upper_bound G hp hc hBc n σ)
  have hinf_le := (csInf_le hbd_tau ⟨blackwellStrategy G c, rfl⟩).trans hsup_le
  have hmul := mul_le_mul_of_nonneg_left hinf_le (inv_nonneg.mpr hn_pos.le)
  have hsqrt_eq : (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ)) =
      Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ)) := by
    have hs : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
    calc (n : ℝ)⁻¹ * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ))
        = (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ))⁻¹ *
            (Real.sqrt (n : ℝ) * Real.sqrt (Fintype.card K : ℝ)) := by
          rw [Real.mul_self_sqrt hn_pos.le, Real.sqrt_mul hn_pos.le]
      _ = Real.sqrt (Fintype.card K : ℝ) / Real.sqrt (n : ℝ) := by field_simp [hs.ne']
      _ = Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ)) :=
          (Real.sqrt_div (Nat.cast_nonneg _) _).symm
  calc avgUpperVal G n p
      ≤ (n : ℝ)⁻¹ * ((n : ℝ) * (∑ k : K, p k * c k) +
          B_c * Real.sqrt ((n : ℝ) * (Fintype.card K : ℝ))) := hmul
    _ = (∑ k : K, p k * c k) + B_c * Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ)) := by
        rw [mul_add, ← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul, mul_left_comm, hsqrt_eq]

/-! ### Part 5: Aumann–Maschler martingale belief-splitting lower bound -/

/-- Conditional posterior weights for an Aumann–Maschler belief split. -/
noncomputable def splitCond (m : ℕ) (w : Fin m → ℝ) (q : Fin m → K → ℝ) (p : K → ℝ)
    (i₀ : Fin m) (k : K) (i : Fin m) : ℝ :=
  if 0 < p k then w i * q i k / p k else if i = i₀ then 1 else 0

theorem splitCond_mem_simplex {m : ℕ} {w : Fin m → ℝ} {q : Fin m → K → ℝ} {p : K → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hq : ∀ i, q i ∈ simplex K) (hp_eq : ∑ i, w i • q i = p)
    (i₀ : Fin m) (k : K) :
    splitCond m w q p i₀ k ∈ simplex (Fin m) := by
  by_cases hpk : 0 < p k
  · refine ⟨fun i ↦ by
      simp only [splitCond, hpk, ↓reduceIte]
      exact div_nonneg (mul_nonneg (hw i) ((hq i).1 k)) hpk.le, ?_⟩
    simp only [splitCond, hpk, ↓reduceIte, div_eq_mul_inv, ← sum_mul]
    have hnum : ∑ i : Fin m, w i * q i k = p k := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hp_eq k
    rw [hnum, mul_inv_cancel₀ hpk.ne']
  · refine ⟨fun i ↦ by
      simp only [splitCond, hpk, ↓reduceIte]
      by_cases hi : i = i₀ <;> simp [hi], ?_⟩
    simp [splitCond, hpk]

/-- Behavioral strategy realizing a martingale splitting `(w, q)` in `d` signaling stages using
an injection `code : Fin m → Fin d → A`, then playing `nrOptX G (q i)` i.i.d. forever. -/
noncomputable def exactSplitStrategy [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {m d : ℕ} (hm : 0 < m)
    (code : Fin m → Fin d → A)
    (w : Fin m → ℝ) (q : Fin m → K → ℝ) (p : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (_hwsum : ∑ i, w i = 1)
    (hq : ∀ i, q i ∈ simplex K) (hp_eq : ∑ i, w i • q i = p) :
    BehavioralStrategy1 K A B where
  play k t h := by
    classical
    let i₀ : Fin m := ⟨0, hm⟩
    let μ : Fin m → ℝ := splitCond m w q p i₀ k
    have hμ : μ ∈ simplex (Fin m) := splitCond_mem_simplex hw hq hp_eq i₀ k
    by_cases ht : t < d
    · let matchP (i : Fin m) : Prop := ∀ j : Fin t, code i ⟨j.1, j.2.trans ht⟩ = (h j).1
      let denom : ℝ := ∑ i ∈ univ.filter matchP, μ i
      by_cases hden : 0 < denom
      · refine ⟨fun a ↦ (∑ i ∈ univ.filter (fun i ↦ matchP i ∧ code i ⟨t, ht⟩ = a), μ i) / denom,
          ⟨fun a ↦ div_nonneg (sum_nonneg fun i _ ↦ hμ.1 i) hden.le, ?_⟩⟩
        simp only [div_eq_mul_inv, ← sum_mul]
        have hpart : ∑ a : A, ∑ i ∈ univ.filter (fun i ↦ matchP i ∧ code i ⟨t, ht⟩ = a), μ i =
            denom := by
          simp only [denom, sum_filter]
          rw [sum_comm]
          refine sum_congr rfl fun i _ ↦ ?_
          by_cases hm_i : matchP i <;> simp [hm_i]
        rw [hpart, mul_inv_cancel₀ hden.ne']
      · exact ⟨Pi.single (Classical.arbitrary A) 1, dirac_mem_simplex _⟩
    · let pref : Fin d → A := fun j ↦ (h ⟨j.1, by omega⟩).1
      by_cases hex : ∃ i : Fin m, code i = pref
      · exact ⟨nrOptX G (q (Classical.choose hex)), nrOptX_mem G _⟩
      · exact ⟨Pi.single (Classical.arbitrary A) 1, dirac_mem_simplex _⟩

private lemma remPayoff_post_signal_ge [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {m d : ℕ}
    (code : Fin m → Fin d → A) (hcode_inj : Function.Injective code)
    (w : Fin m → ℝ) (q : Fin m → K → ℝ) (p : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hq : ∀ i, q i ∈ simplex K) (hp_eq : ∑ i, w i • q i = p)
    (hm : 0 < m) (τ : BehavioralStrategy2 A B) (i : Fin m) :
    ∀ (r t : ℕ) (h : PubHist A B t) (ht : d ≤ t),
      (∀ j : Fin d, (h ⟨j.1, by omega⟩).1 = code i j) →
      (r : ℝ) * nrValue G (q i) ≤
        ∑ k : K, q i k * remPayoff G
          (exactSplitStrategy G hm code w q p hw hwsum hq hp_eq) τ k r t h := by
  intro r; induction r with
  | zero => intro t h _ _; simp [remPayoff]
  | succ r ih =>
    intro t h ht hpref
    let σ := exactSplitStrategy G hm code w q p hw hwsum hq hp_eq
    have hplay_eq : ∀ k : K, (σ.play k t h).1 = nrOptX G (q i) := fun k ↦ by
      classical
      have hnot_lt : ¬t < d := not_lt.mpr ht
      have hex : ∃ i' : Fin m, code i' = fun j : Fin d ↦ (h ⟨j.1, by omega⟩).1 :=
        ⟨i, funext fun j ↦ (hpref j).symm⟩
      have hch : Classical.choose hex = i :=
        hcode_inj ((Classical.choose_spec hex).trans (funext fun j ↦ hpref j))
      change ((exactSplitStrategy G hm code w q p hw hwsum hq hp_eq).play k t h).1 = _
      dsimp only [exactSplitStrategy]
      rw [dite_eq_right hnot_lt, dite_eq_left hex]
      change nrOptX G (q (Classical.choose hex)) = nrOptX G (q i)
      rw [hch]
    have hswap : ∑ k : K, q i k * remPayoff G σ τ k (r + 1) t h =
        FiniteProbability.expectation (nrOptX G (q i)) fun a ↦
          FiniteProbability.expectation (τ.play t h).1 fun b ↦
            avgPayoff G (q i) a b +
              ∑ k : K, q i k * remPayoff G σ τ k r (t + 1) (snocHist h (a, b)) := by
      simp only [remPayoff, hplay_eq, FiniteProbability.expectation, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun a _ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun b _ ↦ ?_
      simp only [avgPayoff, mul_add, sum_add_distrib, mul_sum]
      congr 1 <;> exact sum_congr rfl fun k _ ↦ by ring
    rw [hswap, Nat.cast_succ, add_mul, one_mul]
    have hstep_ih : ∀ a b,
        avgPayoff G (q i) a b + (r : ℝ) * nrValue G (q i) ≤
        avgPayoff G (q i) a b +
          ∑ k : K, q i k * remPayoff G σ τ k r (t + 1) (snocHist h (a, b)) :=
      fun a b ↦ add_le_add le_rfl <| ih (t + 1) (snocHist h (a, b)) (by omega) fun j ↦ by
        have hj : (j.1 : ℕ) < t := lt_of_lt_of_le j.2 ht
        change (Fin.snoc (α := fun _ ↦ A × B) h (a, b) (Fin.castSucc ⟨j.1, hj⟩)).1 = code i j
        rw [Fin.snoc_castSucc]; exact hpref j
    have hmono := exp_mono (nrOptX_mem G (q i)) fun a ↦ exp_mono (τ.play t h).2 fun b ↦ hstep_ih a b
    have hlin : (FiniteProbability.expectation (nrOptX G (q i)) fun a ↦
        FiniteProbability.expectation (τ.play t h).1 fun b ↦
          avgPayoff G (q i) a b + (r : ℝ) * nrValue G (q i)) =
        nrPayoff G (q i) (nrOptX G (q i)) (τ.play t h).1 + (r : ℝ) * nrValue G (q i) := by
      simp only [nrPayoff, exp_add, exp_const (τ.play t h).2, exp_const (nrOptX_mem G (q i))]
    rw [hlin] at hmono
    linarith [nrOptX_ge G (q i) (τ.play t h).2]

private lemma signaling_phase_ge [Nonempty K] [Nonempty A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {m d : ℕ} (hm : 0 < m)
    (code : Fin m → Fin d → A) (hcode_inj : Function.Injective code)
    (w : Fin m → ℝ) (q : Fin m → K → ℝ) (p : K → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hwsum : ∑ i, w i = 1)
    (hq : ∀ i, q i ∈ simplex K) (hp_eq : ∑ i, w i • q i = p)
    (τ : BehavioralStrategy2 A B) {n : ℕ} (hdn : d ≤ n) :
    ((n - d : ℕ) : ℝ) * (∑ i : Fin m, w i * nrValue G (q i)) - (d : ℝ) * payoffBound G ≤
      expPayoff G n p (exactSplitStrategy G hm code w q p hw hwsum hq hp_eq) τ := by
  classical
  let σ := exactSplitStrategy G hm code w q p hw hwsum hq hp_eq
  let i₀ : Fin m := ⟨0, hm⟩
  have hmatch_ind : ∀ (s t : ℕ) (ht : t + s = d) (h : PubHist A B t),
      let S_m : Finset (Fin m) :=
        univ.filter fun i ↦ ∀ j : Fin t, code i ⟨j.1, by omega⟩ = (h j).1
      ∑ i ∈ S_m, w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - (s : ℝ) * payoffBound G) ≤
      ∑ k : K, ∑ i ∈ S_m, w i * q i k * remPayoff G σ τ k (n - t) t h := by
    intro s; induction s with
    | zero =>
      intro t ht h S_m
      have htd : t = d := by omega
      subst htd
      simp only [Nat.cast_zero, zero_mul, sub_zero]
      rw [sum_comm]
      refine sum_le_sum fun i hi ↦ ?_
      have hpref : ∀ j : Fin t, (h j).1 = code i j := fun j ↦ ((mem_filter.mp hi).2 j).symm
      have hbase := remPayoff_post_signal_ge G code hcode_inj w q p hw hwsum hq hp_eq hm τ i
        (n - t) t h le_rfl hpref
      have hm_le := mul_le_mul_of_nonneg_left hbase (hw i)
      simpa only [mul_sum, mul_assoc] using hm_le
    | succ s ih =>
      intro t ht h S_m
      have hlt : t < d := by omega
      have hnt : n - t = (n - (t + 1)) + 1 := by omega
      have hkey : ∀ (k : K) (a : A),
          (∑ i ∈ S_m, w i * q i k) * (σ.play k t h).1 a =
          ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a), w i * q i k := by
        intro k a
        by_cases hpk : 0 < p k
        · have hden_eq : (∑ i ∈ S_m, splitCond m w q p i₀ k i) * p k =
              ∑ i ∈ S_m, w i * q i k := by
            rw [sum_mul]; exact sum_congr rfl fun i _ ↦ by
              simp only [splitCond, hpk, ↓reduceIte]; exact div_mul_cancel₀ _ hpk.ne'
          by_cases hden : 0 < ∑ i ∈ S_m, splitCond m w q p i₀ k i
          · have hplay_a : (σ.play k t h).1 a =
                (∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a), splitCond m w q p i₀ k i) /
                (∑ i ∈ S_m, splitCond m w q p i₀ k i) := by
              change ((exactSplitStrategy G hm code w q p hw hwsum hq hp_eq).play k t h).1 a = _
              dsimp only [exactSplitStrategy]
              rw [dite_eq_left hlt, dite_eq_left hden]
              simp only [S_m, filter_filter, i₀]
            rw [hplay_a, ← hden_eq, mul_comm _ (p k), mul_assoc,
              mul_div_cancel₀ _ hden.ne', mul_sum]
            exact sum_congr rfl fun i _ ↦ by
              simp only [splitCond, hpk, ↓reduceIte]; exact mul_div_cancel₀ _ hpk.ne'
          · have hzero : ∀ i ∈ S_m, w i * q i k = 0 := fun i hi ↦ by
              have hμ := splitCond_mem_simplex hw hq hp_eq i₀ k
              have h0 : splitCond m w q p i₀ k i = 0 :=
                le_antisymm ((single_le_sum (fun j _ ↦ hμ.1 j) hi).trans (not_lt.mp hden)) (hμ.1 i)
              simp only [splitCond, hpk, ↓reduceIte, div_eq_zero_iff] at h0
              exact h0.resolve_right hpk.ne'
            have hs1 : ∑ i ∈ S_m, w i * q i k = 0 := sum_eq_zero hzero
            have hs2 : ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a), w i * q i k = 0 :=
              sum_eq_zero fun i hi ↦ hzero i (mem_filter.mp hi).1
            simp [hs1, hs2]
        · have hpk0 : p k = 0 := le_antisymm (not_lt.mp hpk) (by
            rw [← congrFun hp_eq k]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
            exact sum_nonneg fun i _ ↦ mul_nonneg (hw i) ((hq i).1 k))
          have hzero : ∀ i : Fin m, w i * q i k = 0 := fun i ↦
            le_antisymm
              ((single_le_sum (fun j _ ↦ mul_nonneg (hw j) ((hq j).1 k)) (mem_univ i)).trans_eq
                (by simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using
                  (congrFun hp_eq k).trans hpk0))
              (mul_nonneg (hw i) ((hq i).1 k))
          simp [hzero]
      have hstep_eq :
          ∑ k : K, ∑ i ∈ S_m, w i * q i k * remPayoff G σ τ k (n - t) t h =
          ∑ a : A, ∑ b : B, (τ.play t h).1 b *
            ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * (G.payoff k a b +
                remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) := by
        calc ∑ k : K, ∑ i ∈ S_m, w i * q i k * remPayoff G σ τ k (n - t) t h
            = ∑ k : K, (∑ i ∈ S_m, w i * q i k) * remPayoff G σ τ k ((n - (t + 1)) + 1) t h :=
              sum_congr rfl fun k _ ↦ by rw [← sum_mul, hnt]
          _ = ∑ k : K, ∑ a : A, ((∑ i ∈ S_m, w i * q i k) * (σ.play k t h).1 a) *
                ∑ b : B, (τ.play t h).1 b * (G.payoff k a b +
                  remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) :=
              sum_congr rfl fun k _ ↦ by
                simp only [remPayoff, FiniteProbability.expectation, mul_sum]
                exact sum_congr rfl fun a _ ↦ sum_congr rfl fun b _ ↦ by ring
          _ = ∑ k : K, ∑ a : A, ∑ b : B, (τ.play t h).1 b *
                ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
                  w i * q i k * (G.payoff k a b +
                    remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) :=
              sum_congr rfl fun k _ ↦ sum_congr rfl fun a _ ↦ by
                rw [hkey k a, mul_sum]
                exact sum_congr rfl fun b _ ↦ by
                  rw [sum_mul, mul_sum]
                  exact sum_congr rfl fun i _ ↦ by ring
          _ = ∑ a : A, ∑ b : B, (τ.play t h).1 b *
                ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
                  w i * q i k * (G.payoff k a b +
                    remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) := by
              rw [sum_comm]
              refine sum_congr rfl fun a _ ↦ ?_
              rw [sum_comm]
              exact sum_congr rfl fun b _ ↦ (mul_sum _ _ _).symm
      rw [hstep_eq]
      have hsub_ge : ∀ a b,
          (∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
            w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - ((s + 1 : ℕ) : ℝ) * payoffBound G)) ≤
          ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
            w i * q i k * (G.payoff k a b +
              remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) := fun a b ↦ by
        have hfeq : univ.filter (fun i : Fin m ↦
            ∀ j : Fin (t + 1), code i ⟨j.1, by omega⟩ = (snocHist h (a, b) j).1) =
            S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a) := by
          ext i; simp only [mem_filter, mem_univ, true_and, S_m]
          constructor
          · intro hall
            exact ⟨fun j ↦ by simpa [snocHist, Fin.snoc_castSucc] using hall (Fin.castSucc j),
                   by simpa [snocHist, Fin.snoc_last] using hall (Fin.last t)⟩
          · rintro ⟨hm_i, hlast⟩ j
            refine Fin.lastCases ?_ ?_ j
            · simpa [snocHist, Fin.snoc_last] using hlast
            · intro j'; simpa [snocHist, Fin.snoc_castSucc] using hm_i j'
        have hi := ih (t + 1) (by omega) (snocHist h (a, b))
        rw [hfeq] at hi
        have hstage : ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a), w i * (-payoffBound G) ≤
            ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * G.payoff k a b := by
          rw [sum_comm]
          refine sum_le_sum fun i _ ↦ ?_
          calc w i * (-payoffBound G)
              = w i * ∑ k : K, q i k * (-payoffBound G) := by
                  rw [← sum_mul, (hq i).2, one_mul]
            _ = ∑ k : K, w i * q i k * (-payoffBound G) := by
                  rw [mul_sum]; exact sum_congr rfl fun k _ ↦ by ring
            _ ≤ ∑ k : K, w i * q i k * G.payoff k a b :=
                sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left
                  (abs_le.mp (abs_payoff_le_payoffBound G k a b)).1
                  (mul_nonneg (hw i) ((hq i).1 k))
        have hsplit_rhs : ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * (G.payoff k a b +
                remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) =
            (∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * G.payoff k a b) +
            (∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) := by
          simp only [mul_add, sum_add_distrib]
        rw [hsplit_rhs]
        have hsplit_lhs : ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
            w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - ((s + 1 : ℕ) : ℝ) * payoffBound G) =
            (∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a), w i * (-payoffBound G)) +
            (∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - (s : ℝ) * payoffBound G)) := by
          rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ by push_cast; ring
        rw [hsplit_lhs]; exact add_le_add hstage hi
      have havg_b : ∀ a : A,
          ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
            w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - ((s + 1 : ℕ) : ℝ) * payoffBound G) ≤
          ∑ b : B, (τ.play t h).1 b *
            ∑ k : K, ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
              w i * q i k * (G.payoff k a b +
                remPayoff G σ τ k (n - (t + 1)) (t + 1) (snocHist h (a, b))) := fun a ↦ by
        calc _ = ∑ b : B, (τ.play t h).1 b *
                ∑ i ∈ S_m.filter (fun i ↦ code i ⟨t, hlt⟩ = a),
                  w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) -
                    ((s + 1 : ℕ) : ℝ) * payoffBound G) := by
              rw [← sum_mul, (τ.play t h).2.2, one_mul]
          _ ≤ _ := sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hsub_ge a b) ((τ.play t h).2.1 b)
      refine le_trans ?_ (sum_le_sum fun a _ ↦ havg_b a)
      simp only [sum_filter]; rw [sum_comm]
      exact le_of_eq (sum_congr rfl fun i _ ↦ by
        by_cases hm_i : ∀ j : Fin t, code i ⟨j.1, by omega⟩ = (h j).1
        · simp
        · simp)
  have h0 := hmatch_ind d 0 (by omega) Fin.elim0
  have huniv : (univ.filter fun i : Fin m ↦
      ∀ j : Fin 0, code i ⟨j.1, by omega⟩ = ((Fin.elim0 (α := A × B)) j).1) = univ := by
    ext i; simp
  dsimp only at h0; rw [huniv] at h0
  have hlhs : ∑ i : Fin m, w i * (((n - d : ℕ) : ℝ) * nrValue G (q i) - (d : ℝ) * payoffBound G) =
      ((n - d : ℕ) : ℝ) * (∑ i : Fin m, w i * nrValue G (q i)) - (d : ℝ) * payoffBound G := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hwsum, one_mul, mul_sum]
    congr 1; exact sum_congr rfl fun i _ ↦ by ring
  have hrhs : ∑ k : K, ∑ i : Fin m, w i * q i k * remPayoff G σ τ k (n - 0) 0 Fin.elim0 =
      expPayoff G n p σ τ := by
    simp only [Nat.sub_zero, expPayoff]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [← sum_mul]; congr 1
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hp_eq k
  linarith

/-- **Aumann–Maschler martingale-splitting lower bound**: for any `[Nontrivial A]`, Player 1
guarantees `concavification (nrValue G) p - 2 * d * M / n` where `d = Nat.clog |A| (|K| + 2)`. -/
@[main_result, folklore]
theorem aumann_maschler_lower_bound [Nonempty K] [Nontrivial A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {p : K → ℝ} (hp : p ∈ simplex K)
    {n : ℕ} (hn : 0 < n) :
    let d : ℕ := Nat.clog (Fintype.card A) (Fintype.card K + 2)
    concavification (nrValue G) p - 2 * (d : ℝ) * payoffBound G / (n : ℝ) ≤
      avgLowerVal G n p := by
  intro d
  set m := Fintype.card K + 2
  obtain ⟨w, q, hw, hwsum, hq, hp_eq, hval_eq⟩ :=
    concavification_exists_caratheodory_split (continuous_nrValue G) hp
  have hm_pos : 0 < m := by omega
  have hA_gt1 : 1 < Fintype.card A := Fintype.one_lt_card
  have hm_pow : m ≤ Fintype.card A ^ d := Nat.le_pow_clog hA_gt1 m
  obtain ⟨code⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin m) ≤ Fintype.card (Fin d → A) by simpa [Fintype.card_fun] using hm_pow)
  let σ := exactSplitStrategy G hm_pos code w q p hw hwsum hq hp_eq
  have hM_nn : 0 ≤ payoffBound G := payoffBound_nonneg G
  have hcav_le : concavification (nrValue G) p ≤ payoffBound G := by
    rw [← hval_eq]
    calc ∑ i : Fin m, w i * nrValue G (q i)
        ≤ ∑ i : Fin m, w i * payoffBound G :=
          sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (abs_le.mp (abs_nrValue_le G (hq i))).2 (hw i)
      _ = payoffBound G := by rw [← sum_mul, hwsum, one_mul]
  obtain ⟨b₀⟩ := ‹Nonempty B›; classical
  let τ₀ : BehavioralStrategy2 A B := ⟨fun _ _ ↦ ⟨Pi.single b₀ 1, dirac_mem_simplex b₀⟩⟩
  have hbd_sup : BddAbove (Set.range fun σ' : BehavioralStrategy1 K A B ↦
      sInf (Set.range fun τ : BehavioralStrategy2 A B ↦ expPayoff G n p σ' τ)) :=
    ⟨(n : ℝ) * payoffBound G, by
      rintro _ ⟨σ', rfl⟩
      have hlo : BddBelow (Set.range fun τ : BehavioralStrategy2 A B ↦ expPayoff G n p σ' τ) :=
        ⟨-((n : ℝ) * payoffBound G), by
          rintro _ ⟨τ, rfl⟩; exact (abs_le.mp (abs_expPayoff_le G n hp σ' τ)).1⟩
      exact (csInf_le hlo ⟨τ₀, rfl⟩).trans (abs_le.mp (abs_expPayoff_le G n hp σ' τ₀)).2⟩
  have hinf_ge : (n : ℝ) * concavification (nrValue G) p - 2 * (d : ℝ) * payoffBound G ≤
      sInf (Set.range fun τ : BehavioralStrategy2 A B ↦ expPayoff G n p σ τ) := by
    refine le_csInf ⟨expPayoff G n p σ τ₀, ⟨τ₀, rfl⟩⟩ ?_
    rintro _ ⟨τ, rfl⟩
    by_cases hdn : d ≤ n
    · have hs := signaling_phase_ge G hm_pos code code.injective w q p hw hwsum hq hp_eq τ hdn
      rw [hval_eq, Nat.cast_sub hdn] at hs
      nlinarith
    · push Not at hdn
      have htriv := (abs_le.mp (abs_expPayoff_le G n hp σ τ)).1
      have hdn_r : (n : ℝ) ≤ (d : ℝ) := Nat.cast_le.mpr hdn.le
      nlinarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have h1 := mul_le_mul_of_nonneg_left (hinf_ge.trans (le_csSup hbd_sup ⟨σ, rfl⟩))
    (inv_nonneg.mpr hn_pos.le)
  calc concavification (nrValue G) p - 2 * (d : ℝ) * payoffBound G / (n : ℝ)
      = (n : ℝ)⁻¹ * ((n : ℝ) * concavification (nrValue G) p - 2 * (d : ℝ) * payoffBound G) := by
          field_simp [hn_pos.ne']
    _ ≤ avgLowerVal G n p := h1

/-! ### Part 6: The Aumann–Maschler Value Convergence Theorem -/

/-- **Aumann–Maschler Theorem** (1966 / 1995): in any finite zero-sum repeated game with
incomplete information on one side (with `[Nontrivial A]`), both `avgLowerVal G n p` and
`avgUpperVal G n p` converge to `concavification (nrValue G) p` as `n → ∞`. -/
@[main_result, folklore]
theorem aumann_maschler_value_tendsto [Nonempty K] [Nontrivial A] [Nonempty B]
    (G : IncompleteInfoGame K A B) {p : K → ℝ} (hp : p ∈ simplex K) :
    Tendsto (fun n : ℕ ↦ avgLowerVal G n p) atTop (𝓝 (concavification (nrValue G) p)) ∧
    Tendsto (fun n : ℕ ↦ avgUpperVal G n p) atTop (𝓝 (concavification (nrValue G) p)) := by
  set d : ℕ := Nat.clog (Fintype.card A) (Fintype.card K + 2)
  set cav : ℝ := concavification (nrValue G) p
  have hlow_ev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, cav - ε < avgLowerVal G n p := fun ε hε ↦ by
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * (d : ℝ) * payoffBound G / ε)
    refine eventually_atTop.mpr ⟨max N 1, fun n hn ↦ ?_⟩
    have hn_pos : 0 < n := lt_of_lt_of_le Nat.one_pos ((le_max_right N 1).trans hn)
    have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hlt : 2 * (d : ℝ) * payoffBound G / (n : ℝ) < ε := by
      have hb : 2 * (d : ℝ) * payoffBound G / ε < n :=
        lt_of_lt_of_le hN (Nat.cast_le.mpr ((le_max_left N 1).trans hn))
      rw [div_lt_iff₀ hn_pos_r]; rw [div_lt_iff₀ hε] at hb; linarith
    linarith [aumann_maschler_lower_bound G hp hn_pos]
  have hhi_ev : ∀ ε > 0, ∀ᶠ n : ℕ in atTop, avgUpperVal G n p < cav + ε := fun ε hε ↦ by
    obtain ⟨c, hc_maj, hc_p⟩ :=
      concavification_exists_supporting_vector (continuous_nrValue G) hp (half_pos hε)
    set B_c : ℝ := payoffBound G + (univ : Finset K).sup' univ_nonempty fun k ↦ |c k|
    have hBc : ∀ k a b, |G.payoff k a b - c k| ≤ B_c := fun k a b ↦
      (abs_sub _ _).trans (add_le_add (abs_payoff_le_payoffBound G k a b)
        (le_sup' (f := fun j : K ↦ |c j|) (mem_univ k)))
    have hlim0 : Tendsto (fun n : ℕ ↦ B_c * Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ)))
        atTop (𝓝 0) := by
      have hdiv : Tendsto (fun n : ℕ ↦ (Fintype.card K : ℝ) / (n : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (Fintype.card K : ℝ))).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have hsq : Tendsto (fun n : ℕ ↦ Real.sqrt ((Fintype.card K : ℝ) / (n : ℝ))) atTop (𝓝 0) := by
        simpa using hdiv.sqrt
      simpa using hsq.const_mul B_c
    filter_upwards [eventually_ge_atTop 1, hlim0.eventually (gt_mem_nhds (half_pos hε))]
      with n hn hlt
    linarith [avgUpperVal_le_supporting G hn hp hc_maj hBc]
  constructor
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_ge_atTop 1, hlow_ev ε hε, hhi_ev ε hε] with n _ hlo hhi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith [avgLowerVal_le_avgUpperVal G n hp]⟩
  · rw [Metric.tendsto_nhds]; intro ε hε
    filter_upwards [eventually_ge_atTop 1, hlow_ev ε hε, hhi_ev ε hε] with n _ hlo hhi
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith [avgLowerVal_le_avgUpperVal G n hp], by linarith⟩

end OptimizationDynamics.Game.IncompleteInfo
