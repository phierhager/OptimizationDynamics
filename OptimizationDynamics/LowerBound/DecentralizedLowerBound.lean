/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Distributed.CommunicationGraph
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import OptimizationDynamics.Meta.Provenance

/-!
# Decentralized Optimization Lower Bounds (`9.17`)

This module formalizes decentralized first-order oracle and communication-round lower bounds
over graph-coupled agents on arbitrary real vector / Hilbert spaces:

1. **Decentralized graph-local black-box trajectories (`IsDecentralizedSpanTrajectory`):**
   At each round `t`, every agent `v : V` updates its local vector into the linear span of its own
   past iterates, its own past local gradients, and past iterates of its graph neighbors.
2. **Propagation delay on the path graph `P_n` (`pathGraph n`):**
   - `decentralized_zero_chain_propagation_delay`: splitting a chain gradient by parity between
     endpoints `0` and `n - 1` prevents any agent at round `t` from reaching coordinates outside
     `coordPrefix d (if t = 0 then 0 else t / (n - 1) + 1)`.
   - `decentralized_smooth_convex_lower_bound`: `Ω(L R² / (d * (T / (n - 1) + 3)))` (and
     `Ω(L R² / (T / (n - 1) + 3)²)` at `d = T / (n - 1) + 3`) suboptimality lower bound for
     the scaled Dirichlet zero-chain objective on `P_n`.
   - `decentralized_strongly_convex_lower_bound`: exact geometric tail lower bound
     `q ^ (2 * (T / (n - 1) + 2)) * ∑_{i < d - m} q^(2*(i+1))` (`q = (√κ - 1) / (√κ + 1)`) for
     strongly convex decentralized optimization on `P_n`.
3. **Laplacian spectral gap bounds (reusing `CommunicationGraph.algebraicConnectivity`):**
   - `path_graph_laplacian_spectral_gap_upper_bound`: exact two-sided spectral gap sandwich
     `2 / n² ≤ algebraicConnectivity (pathGraph n) ≤ 2 * (1 - cos(π / n)) ≤ π² / n²`.
   - `decentralized_spectral_gap_round_lower_bound`: combines the strong-convexity and
     spectral-gap bounds to yield `Ω((√κ / √γ) * log(1 / ε))` communication rounds on `P_n`.
-/

@[expose] public section

open Finset OptimizationDynamics.Distributed
open scoped BigOperators InnerProductSpace Matrix

namespace OptimizationDynamics.LowerBound

section PathGraph

/-- The undirected path graph `P_n` on `Fin n` with edges `{i, i + 1}`. -/
def pathGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i.1 + 1 = j.1 ∨ j.1 + 1 = i.1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by omega⟩

instance (n : ℕ) : DecidableRel (pathGraph n).Adj :=
  fun i j ↦ show Decidable (i.1 + 1 = j.1 ∨ j.1 + 1 = i.1) from inferInstance

private lemma pathGraph_adj_diff_le_one {n : ℕ} {i j : Fin n} (h : (pathGraph n).Adj i j) :
    (i.1 : ℤ) - j.1 ≤ 1 ∧ (j.1 : ℤ) - i.1 ≤ 1 := by
  change i.1 + 1 = j.1 ∨ j.1 + 1 = i.1 at h
  rcases h with h | h <;> constructor <;> omega

private lemma pathGraph_connected {n : ℕ} (hn : 1 ≤ n) : (pathGraph n).Connected := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨fun i j ↦ ?_⟩
  have hreach : ∀ k (hk : k < n), (pathGraph n).Reachable ⟨0, by omega⟩ ⟨k, hk⟩ := by
    intro k
    induction k with
    | zero => intro _; exact SimpleGraph.Reachable.refl _
    | succ k ih =>
      intro hk
      have hadj : (pathGraph n).Adj ⟨k, by omega⟩ ⟨k + 1, hk⟩ := Or.inl rfl
      exact (ih (by omega)).trans hadj.reachable
  exact (hreach i.1 i.2).symm.trans (hreach j.1 j.2)

end PathGraph

section DecentralizedSpan

variable {V E : Type*} [AddCommGroup E] [Module ℝ E]

/-- A decentralized local black-box trajectory over graph `G` with per-agent gradient maps
`grad : V → E → E`: agents start at `0` and in each round update into the linear span of past
local iterates, past local gradients at those iterates, and past neighbor iterates. -/
def IsDecentralizedSpanTrajectory (G : SimpleGraph V) (grad : V → E → E) (x : ℕ → V → E) :
    Prop :=
  (∀ v, x 0 v = 0) ∧
    ∀ t v, x (t + 1) v ∈ Submodule.span ℝ
      ({z | ∃ s ≤ t, z = x s v} ∪
        {z | ∃ s ≤ t, z = grad v (x s v)} ∪
        {z | ∃ s ≤ t, ∃ u, G.Adj u v ∧ z = x s u})

/-- Coordinate-prefix subspace in `Fin d → ℝ`: vectors vanishing on coordinates `≥ m`. -/
def coordPrefix (d m : ℕ) : Submodule ℝ (Fin d → ℝ) where
  carrier := {x | ∀ i : Fin d, m ≤ i.1 → x i = 0}
  zero_mem' _ _ := rfl
  add_mem' {x y} hx hy i hi := by change x i + y i = 0; rw [hx i hi, hy i hi, add_zero]
  smul_mem' c x hx i hi := by change c * x i = 0; rw [hx i hi, mul_zero]

theorem coordPrefix_mono (d : ℕ) : Monotone (coordPrefix d) :=
  fun _ _ hmn _ hx i hi ↦ hx i (hmn.trans hi)

/-- Alternating parity split of a tridiagonal chain gradient across endpoints `0` and `n - 1`
of `pathGraph n`: even coordinates are updated at node `0`, odd coordinates at node `n - 1`, and
interior nodes carry `0` local gradient. -/
def splitChainGrad (n d : ℕ) (g : (Fin d → ℝ) → (Fin d → ℝ)) (v : Fin n) (x : Fin d → ℝ) :
    Fin d → ℝ :=
  if v.1 = 0 then fun i ↦ if i.1 % 2 = 0 then g x i else 0
  else if v.1 = n - 1 then fun i ↦ if i.1 % 2 = 1 then g x i else 0
  else 0

/-- **Zero-chain propagation delay on the path graph (`9.17`, [nesterov2018]).**
Suppose a local gradient field `g : (Fin d → ℝ) → (Fin d → ℝ)` increases the active coordinate
prefix by at most `1` (`x ∈ coordPrefix d m → g x ∈ coordPrefix d (m + 1)`) and is split by
parity between endpoints `0` and `n - 1` of `pathGraph n` (`n ≥ 2`). Then every decentralized
black-box trajectory `x` satisfies `x t v ∈ coordPrefix d (if t = 0 then 0 else t / (n - 1) + 1)`
for all rounds `t` and all agents `v : Fin n`. This differs from [nesterov2018] by incorporating
the exact `(n - 1)`-hop parity propagation delay across arbitrary local gradient/gossip
interleaving. -/
@[main_result, cite nesterov2018 "Zero-chain propagation delay in decentralized optimization"
  (relation := adapted)]
theorem decentralized_zero_chain_propagation_delay {n d : ℕ} (hn : 2 ≤ n)
    {g : (Fin d → ℝ) → (Fin d → ℝ)}
    (hstep : ∀ m z, z ∈ coordPrefix d m → g z ∈ coordPrefix d (m + 1))
    {x : ℕ → Fin n → (Fin d → ℝ)}
    (hx : IsDecentralizedSpanTrajectory (pathGraph n) (splitChainGrad n d g) x) :
    ∀ t (v : Fin n),
      x t v ∈ coordPrefix d (if t = 0 then 0 else t / (n - 1) + 1) := by
  let unlocked (t : ℕ) (v : Fin n) (k : ℕ) : Prop :=
    if k % 2 = 0 then k * (n - 1) + 1 + v.1 ≤ t
    else k * (n - 1) + 1 + (n - 1 - v.1) ≤ t
  have hunlock_mono : ∀ {s t : ℕ} {v : Fin n} {k : ℕ}, s ≤ t → unlocked s v k → unlocked t v k := by
    intro s t v k hst hu
    simp only [unlocked] at hu ⊢
    split_ifs at hu ⊢ <;> omega
  have hunlock_adj : ∀ {t : ℕ} {u v : Fin n} {k : ℕ},
      (pathGraph n).Adj u v → unlocked t u k → unlocked (t + 1) v k := by
    intro t u v k hadj hu
    have hdiff := pathGraph_adj_diff_le_one hadj
    simp only [unlocked] at hu ⊢
    split_ifs at hu ⊢ <;> omega
  have hmain : ∀ t (v : Fin n) (i : Fin d), ¬ unlocked t v i.1 → x t v i = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      cases t with
      | zero =>
        intro v i _
        simp [hx.1 v]
      | succ t =>
        intro v i hnu
        let S : Submodule ℝ (Fin d → ℝ) :=
          { carrier := {z | z i = 0}
            zero_mem' := rfl
            add_mem' := fun {a b} ha hb ↦ by change a i + b i = 0; rw [ha, hb, add_zero]
            smul_mem' := fun c a ha ↦ by change c * a i = 0; rw [ha, mul_zero] }
        suffices hmem : x (t + 1) v ∈ S from hmem
        refine (Submodule.span_le.mpr ?_) (hx.2 t v)
        rintro z ((⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩) | ⟨s, hs, u, hadj, rfl⟩)
        · exact ih s (by omega) v i (fun hu ↦ hnu (hunlock_mono (by omega) hu))
        · change splitChainGrad n d g v (x s v) i = 0
          simp only [splitChainGrad]
          split_ifs with hv0 hvlast
          · -- v.1 = 0
            dsimp only
            split_ifs with hpar
            · have hi_pos : 0 < i.1 := by
                by_contra h0
                have : i.1 = 0 := by omega
                apply hnu
                simp only [unlocked, this, Nat.zero_mod, ↓reduceIte, hv0, zero_mul, add_zero]
                omega
              have hpre : x s v ∈ coordPrefix d (i.1 - 1) := by
                intro j hj
                refine ih s (by omega) v j fun huj ↦ hnu ?_
                simp only [unlocked, hv0, hpar, ↓reduceIte, add_zero] at huj ⊢
                split_ifs at huj with hjpar
                · have hji : i.1 ≤ j.1 := by omega
                  have hmul : i.1 * (n - 1) ≤ j.1 * (n - 1) := Nat.mul_le_mul_right _ hji
                  omega
                · have hji : i.1 ≤ j.1 + 1 := by omega
                  have hmul : i.1 * (n - 1) ≤ (j.1 + 1) * (n - 1) := Nat.mul_le_mul_right _ hji
                  have hrew : (j.1 + 1) * (n - 1) = j.1 * (n - 1) + (n - 1) := Nat.succ_mul _ _
                  omega
              exact hstep (i.1 - 1) (x s v) hpre i (by omega)
            · rfl
          · -- v.1 = n - 1
            dsimp only
            split_ifs with hpar'
            · have hpre : x s v ∈ coordPrefix d (i.1 - 1) := by
                intro j hj
                refine ih s (by omega) v j fun huj ↦ hnu ?_
                simp only [unlocked, hvlast, hpar', show ¬ (1 = 0) by norm_num, ↓reduceIte,
                  Nat.sub_self, add_zero] at huj ⊢
                split_ifs at huj with hjpar
                · have hji : i.1 ≤ j.1 + 1 := by omega
                  have hmul : i.1 * (n - 1) ≤ (j.1 + 1) * (n - 1) := Nat.mul_le_mul_right _ hji
                  have hrew : j.1 * (n - 1) + 1 + (n - 1) = (j.1 + 1) * (n - 1) + 1 := by ring
                  omega
                · have hji : i.1 ≤ j.1 := by omega
                  have hmul : i.1 * (n - 1) ≤ j.1 * (n - 1) := Nat.mul_le_mul_right _ hji
                  omega
              exact hstep (i.1 - 1) (x s v) hpre i (by omega)
            · rfl
          · rfl
        · exact ih s (by omega) u i (fun hu ↦ hnu (hunlock_adj hadj (hunlock_mono hs hu)))
  intro t v i hi
  cases t with
  | zero => simp [hx.1 v]
  | succ t =>
    refine hmain (t + 1) v i fun hu ↦ ?_
    simp only [unlocked] at hu
    have hlo : i.1 * (n - 1) + 1 ≤ t + 1 := by split_ifs at hu <;> omega
    have hge : (t + 1) / (n - 1) + 1 ≤ i.1 := by simpa using hi
    have hmul : ((t + 1) / (n - 1) + 1) * (n - 1) ≤ i.1 * (n - 1) :=
      Nat.mul_le_mul_right _ hge
    have hdiv := Nat.lt_div_mul_add (a := t + 1) (b := n - 1) (by omega)
    have hrew : ((t + 1) / (n - 1) + 1) * (n - 1) = (t + 1) / (n - 1) * (n - 1) + (n - 1) := by ring
    omega

/-- Finite-dimensional Dirichlet chain energy on `Fin d → ℝ` (`d ≥ 1`):
`(x 0 - 1)² / 2 + (1 / 2) ∑_{j < d - 1} (x (j + 1) - x j)²`. -/
noncomputable def chainDirichlet {d : ℕ} (x : Fin d → ℝ) : ℝ :=
  if h : 0 < d then
    ((x ⟨0, h⟩ - 1) ^ 2 +
      ∑ j : Fin (d - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2) / 2
  else 0

/-- Exact prefix lower bound on `chainDirichlet`: any vector vanishing on coordinates `≥ m`
(with `m < d`) has energy at least `1 / (2 * (m + 1))`. -/
theorem chainDirichlet_lower_bound {d m : ℕ} (hm : m < d)
    {x : Fin d → ℝ} (hsupp : ∀ i : Fin d, m ≤ i.1 → x i = 0) :
    1 / (2 * ((m : ℝ) + 1)) ≤ chainDirichlet x := by
  have hd : 0 < d := by omega
  let r : ℕ → ℝ := fun j ↦
    if h0 : j = 0 then x ⟨0, hd⟩ - 1
    else if hj : j < d then x ⟨j, hj⟩ - x ⟨j - 1, by omega⟩
    else 0
  have htel : ∀ k : ℕ, (hk : k < d) → ∑ j ∈ range (k + 1), r j = x ⟨k, hk⟩ - 1 := by
    intro k
    induction k with
    | zero => intro hk; simp [r]
    | succ k ih =>
      intro hk
      rw [sum_range_succ, ih (by omega)]
      simp only [r, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, hk,
        Nat.add_sub_cancel]
      ring
  have hxm : x ⟨m, hm⟩ = 0 := hsupp ⟨m, hm⟩ le_rfl
  have hcs := sum_mul_sq_le_sq_mul_sq (range (m + 1)) (fun _ ↦ (1 : ℝ)) r
  have hsum_r : ∑ j ∈ range (m + 1), (1 : ℝ) * r j = -1 := by
    simp only [one_mul, htel m hm, hxm, zero_sub]
  rw [hsum_r] at hcs
  norm_num [card_range, nsmul_eq_mul] at hcs
  have hsplit : (∑ j ∈ range (m + 1), r j ^ 2) ≤
      (x ⟨0, hd⟩ - 1) ^ 2 +
        ∑ j : Fin (d - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 := by
    have hfull : (∑ j ∈ range d, r j ^ 2) =
        (x ⟨0, hd⟩ - 1) ^ 2 +
          ∑ j : Fin (d - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 := by
      have hd_eq : d = (d - 1) + 1 := by omega
      conv_lhs => rw [hd_eq, sum_range_succ']
      rw [add_comm]
      refine congrArg₂ (· + ·) (by simp [r]) ?_
      rw [← Fin.sum_univ_eq_sum_range]
      refine sum_congr rfl fun j _ ↦ ?_
      have hlt : j.1 + 1 < d := by omega
      simp [r, hlt]
    calc ∑ j ∈ range (m + 1), r j ^ 2
        ≤ ∑ j ∈ range d, r j ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun j _ _ ↦ sq_nonneg _
      _ = _ := hfull
  have hmul : 1 ≤ ((m : ℝ) + 1) * (∑ j ∈ range (m + 1), r j ^ 2) := by linarith
  simp only [chainDirichlet, hd, ↓reduceDIte]
  rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < 2 * ((m : ℝ) + 1)) (by norm_num : (0 : ℝ) < 2)]
  have hle_sum : (∑ j ∈ range (m + 1), r j ^ 2) ≤
      (x ⟨0, hd⟩ - 1) ^ 2 +
        ∑ j : Fin (d - 1), (x ⟨j.1 + 1, by omega⟩ - x ⟨j.1, by omega⟩) ^ 2 := hsplit
  nlinarith

/-- **Smooth convex decentralized optimization lower bound (`9.17`, [nesterov2018]).**
On the path graph `P_n` (`n ≥ 2`), for any `L > 0`, `R > 0`, horizon `T`, and dimension
`d ≥ T / (n - 1) + 2`, the rescaled Dirichlet chain `f z := (L α² / 4) * chainDirichlet (α⁻¹ • z)`
with `α := R / √d` satisfies `f x⋆ = 0` at `x⋆ = α • 1` (`‖x⋆‖₂ = R`) and
`L * R² / (8 * d * (m + 1)) ≤ f x` for every vector `x` supported in the first
`m := T / (n - 1) + 1` coordinates (hence `L * R² / (8 * (m + 1)²)` when `d = m + 1`). This
differs from [nesterov2018] by expressing the lower bound directly in terms of the path-graph
hop diameter `n - 1`. -/
@[main_result, cite nesterov2018 "Smooth convex lower bound for decentralized methods"
  (relation := adapted)]
theorem decentralized_smooth_convex_lower_bound {n d T : ℕ} (_hn : 2 ≤ n)
    (hTd : T / (n - 1) + 2 ≤ d) {L R : ℝ} (hL : 0 < L) (hR : 0 < R)
    {x : Fin d → ℝ} (hsupp : ∀ i : Fin d, T / (n - 1) + 1 ≤ i.1 → x i = 0) :
    let m := T / (n - 1) + 1
    let α : ℝ := R / Real.sqrt d
    let f (z : Fin d → ℝ) : ℝ := (L * α ^ 2 / 4) * chainDirichlet (α⁻¹ • z)
    f (fun _ ↦ α) = 0 ∧
      L * R ^ 2 / (8 * (d : ℝ) * ((m : ℝ) + 1)) ≤ f x := by
  intro m α f
  have hd_pos : 0 < d := lt_of_lt_of_le (Nat.succ_pos _) hTd
  have hα_pos : 0 < α := div_pos hR (Real.sqrt_pos.mpr (by positivity))
  refine ⟨?_, ?_⟩
  · simp only [f, chainDirichlet, hd_pos, ↓reduceDIte]
    have hsm : α⁻¹ • (fun _ : Fin d ↦ α) = fun _ : Fin d ↦ (1 : ℝ) := by
      funext _; simp [inv_mul_cancel₀ hα_pos.ne']
    rw [hsm]; simp
  · have hm_lt : m < d := by omega
    have hysupp : ∀ i : Fin d, m ≤ i.1 → (α⁻¹ • x) i = 0 := fun i hi ↦ by
      simp [hsupp i hi]
    have hlb := chainDirichlet_lower_bound hm_lt hysupp
    have hα_sq : α ^ 2 = R ^ 2 / (d : ℝ) := by
      simp only [α, div_pow]; rw [Real.sq_sqrt (Nat.cast_nonneg d)]
    calc L * R ^ 2 / (8 * (d : ℝ) * ((m : ℝ) + 1))
        = (L * α ^ 2 / 4) * (1 / (2 * ((m : ℝ) + 1))) := by
            rw [hα_sq]; field_simp [show (d : ℝ) ≠ 0 by positivity]; ring
      _ ≤ (L * α ^ 2 / 4) * chainDirichlet (α⁻¹ • x) :=
            mul_le_mul_of_nonneg_left hlb (by positivity)

/-- **Strongly convex decentralized optimization lower bound (`9.17`, [nesterov2018]).**
For condition number `κ > 1` and contraction factor `q := (√κ - 1) / (√κ + 1) ∈ (0, 1)`, the
geometric equilibrium profile `x⋆ i = q ^ (i + 1)` on `Fin d` satisfies: for any vector `x`
vanishing on coordinates `≥ m := T / (n - 1) + 1`,
`q ^ (2 * m) * ∑_{i < d - m} q^(2*(i+1)) ≤ ∑_i (x i - x⋆ i)²`. This differs from [nesterov2018]
by giving the exact finite-dimensional geometric tail identity indexed by the path-graph delay
`T / (n - 1) + 1`. -/
@[main_result, cite nesterov2018 "Strongly convex lower bound for decentralized methods"
  (relation := adapted)]
theorem decentralized_strongly_convex_lower_bound {n d T : ℕ} (_hn : 2 ≤ n)
    {κ : ℝ} (_hκ : 1 < κ) {x : Fin d → ℝ}
    (hsupp : ∀ i : Fin d, T / (n - 1) + 1 ≤ i.1 → x i = 0) :
    let q : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
    let xStar (i : Fin d) : ℝ := q ^ (i.1 + 1)
    let m := T / (n - 1) + 1
    q ^ (2 * m) * (∑ i : Fin (d - m), (q ^ (i.1 + 1)) ^ 2) ≤
      ∑ i : Fin d, (x i - xStar i) ^ 2 := by
  intro q xStar m
  calc q ^ (2 * m) * (∑ i : Fin (d - m), (q ^ (i.1 + 1)) ^ 2)
      = ∑ i : Fin (d - m), (xStar ⟨i.1 + m, by omega⟩) ^ 2 := by
          rw [mul_sum]
          refine sum_congr rfl fun i _ ↦ ?_
          simp only [xStar]
          rw [show i.1 + m + 1 = m + (i.1 + 1) by omega, pow_add, mul_pow, ← pow_mul]
          ring
    _ = ∑ i : Fin (d - m), (x ⟨i.1 + m, by omega⟩ - xStar ⟨i.1 + m, by omega⟩) ^ 2 := by
          refine sum_congr rfl fun i _ ↦ ?_
          rw [hsupp ⟨i.1 + m, by omega⟩ (Nat.le_add_left m i.1), zero_sub, neg_sq]
    _ ≤ ∑ j : Fin d, (x j - xStar j) ^ 2 := by
          let f : Fin (d - m) ↪ Fin d :=
            ⟨fun i ↦ ⟨i.1 + m, by omega⟩, fun a b h ↦ Fin.ext (by
              have := congrArg Fin.val h; dsimp at this; omega)⟩
          calc ∑ i : Fin (d - m), (x (f i) - xStar (f i)) ^ 2
              = ∑ j ∈ univ.map f, (x j - xStar j) ^ 2 :=
                  (sum_map univ f fun j ↦ (x j - xStar j) ^ 2).symm
            _ ≤ ∑ j : Fin d, (x j - xStar j) ^ 2 :=
                sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _

/-- Quadratic form of the path-graph Laplacian:
`xᵀ L(P_n) x = ∑_{k < n - 1} (x (k + 1) - x k)²`. -/
private lemma pathGraph_lapMatrix_quadForm {n : ℕ} (x : Fin n → ℝ) :
    dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x) =
      ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
  have hmul : ∀ i : Fin n, ((pathGraph n).lapMatrix ℝ *ᵥ x) i =
      ∑ j : Fin n, if (pathGraph n).Adj i j then (x i - x j) else 0 := fun i ↦ by
    rw [SimpleGraph.lapMatrix_mulVec_apply', (pathGraph n).neighborFinset_eq_filter, sum_filter]
  have hsym_quad : dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x) =
      (∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then (x i - x j) ^ 2 else 0) / 2 := by
    simp only [dotProduct, hmul, mul_sum]
    have hswap : (∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then x i * (x i - x j) else 0)
        = ∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then x j * (x j - x i) else 0 := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by
        simp only [SimpleGraph.adj_comm]
    have hlhs : (∑ i : Fin n, ∑ j : Fin n, x i * if (pathGraph n).Adj i j then x i - x j else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then x i * (x i - x j) else 0 :=
      sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    rw [hlhs]
    have hadd : 2 * (∑ i : Fin n, ∑ j : Fin n,
        if (pathGraph n).Adj i j then x i * (x i - x j) else 0) =
        ∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then (x i - x j) ^ 2 else 0 := by
      rw [two_mul]; nth_rw 2 [hswap]
      simp_rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by split_ifs <;> ring
    linarith
  rw [hsym_quad]
  have hdir : (∑ i : Fin n, ∑ j : Fin n, if (pathGraph n).Adj i j then (x i - x j) ^ 2 else 0) =
      (∑ i : Fin n, ∑ j : Fin n, if i.1 + 1 = j.1 then (x i - x j) ^ 2 else 0) +
      (∑ i : Fin n, ∑ j : Fin n, if j.1 + 1 = i.1 then (x i - x j) ^ 2 else 0) := by
    simp_rw [← sum_add_distrib]
    refine sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ ?_
    simp only [pathGraph]
    by_cases h1 : i.1 + 1 = j.1
    · have h2 : ¬ (j.1 + 1 = i.1) := by omega
      simp [h1, h2]
    · by_cases h2 : j.1 + 1 = i.1 <;> simp [h1, h2]
  have hpart : (∑ i : Fin n, ∑ j : Fin n, if i.1 + 1 = j.1 then (x i - x j) ^ 2 else 0) =
      ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
    by_cases hn0 : n = 0
    · subst hn0; simp
    · let f : Fin (n - 1) → ℝ := fun k ↦ (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2
      have hterm : ∀ i : Fin n,
          (∑ j : Fin n, if i.1 + 1 = j.1 then (x i - x j) ^ 2 else 0) =
            if h : i.1 < n - 1 then f ⟨i.1, h⟩ else 0 := fun i ↦ by
        by_cases h : i.1 < n - 1
        · have heq : ∀ j : Fin n, i.1 + 1 = j.1 ↔ j = ⟨i.1 + 1, by omega⟩ := fun j ↦ by
            simp only [Fin.ext_iff]; omega
          simp only [heq, sum_ite_eq', mem_univ, ↓reduceIte, h, ↓reduceDIte, f]
          ring
        · have hnone : ∀ j : Fin n, ¬ (i.1 + 1 = j.1) := fun j ↦ by omega
          simp [h, hnone]
      simp_rw [hterm]
      rw [← sum_subset (subset_univ (univ.filter fun i : Fin n ↦ i.1 < n - 1)) fun i _ hi ↦ by
        simp only [mem_filter, mem_univ, true_and] at hi; simp [hi]]
      refine sum_bij (fun i hi ↦ ⟨i.1, by simpa using hi⟩)
        (fun _ _ ↦ mem_univ _)
        (fun a _ b _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
        (fun k _ ↦ ⟨⟨k.1, by omega⟩, by simp [k.2], by ext; rfl⟩)
        (fun i hi ↦ by
          have hi' : i.1 < n - 1 := by simpa using hi
          simp only [hi', ↓reduceDIte, f])
  have hpart2 : (∑ i : Fin n, ∑ j : Fin n, if j.1 + 1 = i.1 then (x i - x j) ^ 2 else 0) =
      ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
    rw [sum_comm]
    calc ∑ j : Fin n, ∑ i : Fin n, (if j.1 + 1 = i.1 then (x i - x j) ^ 2 else 0)
        = ∑ j : Fin n, ∑ i : Fin n, (if j.1 + 1 = i.1 then (x j - x i) ^ 2 else 0) :=
          sum_congr rfl fun j _ ↦ sum_congr rfl fun i _ ↦ by split_ifs <;> ring
      _ = _ := hpart
  rw [hdir, hpart, hpart2]; ring

/-- Discrete Poincaré inequality on `pathGraph n`: for any mean-zero `x : Fin n → ℝ`,
`2 * (∑ i, x i ^ 2) ≤ n ^ 2 * (xᵀ L(P_n) x)`. -/
private lemma pathGraph_discrete_poincare {n : ℕ} (hn : 2 ≤ n) {x : Fin n → ℝ}
    (hsum : ∑ i : Fin n, x i = 0) :
    2 * (∑ i : Fin n, x i ^ 2) ≤ (n : ℝ) ^ 2 * dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x) := by
  have hpair : ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2 = 2 * (n : ℝ) * ∑ i : Fin n, x i ^ 2 := by
    have hexp : ∀ i j : Fin n, (x i - x j) ^ 2 = x i ^ 2 + x j ^ 2 - (2 * x i) * x j := fun _ _ ↦ by
      ring
    simp_rw [hexp, sum_sub_distrib, sum_add_distrib, ← mul_sum, hsum, mul_zero, sum_const_zero,
      sub_zero, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_sum]; ring
  have htel_sq : ∀ i j : Fin n,
      (x i - x j) ^ 2 ≤ (n : ℝ) * dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x) := by
    intro i j
    rw [pathGraph_lapMatrix_quadForm]
    have hdiff_le : ∀ a b : Fin n, a.1 ≤ b.1 →
        (x b - x a) ^ 2 ≤ ((n - 1 : ℕ) : ℝ) *
          ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
      intro a b hab
      have htel : x b - x a =
          ∑ k ∈ Ico a.1 b.1,
            if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0 := by
        have hind : ∀ m : ℕ, a.1 ≤ m → (hm : m < n) →
            x ⟨m, hm⟩ - x a =
              ∑ k ∈ Ico a.1 m,
                if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0 := by
          intro m ham hm
          induction m, ham using Nat.le_induction with
          | base => simp
          | succ m ham ih =>
            rw [sum_Ico_succ_top ham, ← ih (by omega)]
            have hm1 : m < n - 1 := by omega
            simp only [hm1, ↓reduceDIte]; ring
        exact hind b.1 hab b.2
      have hcs := sum_mul_sq_le_sq_mul_sq (Ico a.1 b.1) (fun _ ↦ (1 : ℝ))
        (fun k ↦ if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0)
      simp only [one_mul, ← htel, one_pow, sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one] at hcs
      have hcard : ((b.1 - a.1 : ℕ) : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
      have hsub_le : (∑ k ∈ Ico a.1 b.1,
          (if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0) ^ 2) ≤
          ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
        calc ∑ k ∈ Ico a.1 b.1,
              (if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0) ^ 2
            ≤ ∑ k ∈ range (n - 1),
                (if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0) ^ 2 := by
              refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
              intro k hk; simp only [mem_Ico] at hk; exact mem_range.mpr (by omega)
          _ = ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 := by
              rw [← Fin.sum_univ_eq_sum_range]
              exact sum_congr rfl fun k _ ↦ by simp [k.2]
      calc (x b - x a) ^ 2
          ≤ ((b.1 - a.1 : ℕ) : ℝ) * ∑ k ∈ Ico a.1 b.1,
              (if h : k < n - 1 then x ⟨k + 1, by omega⟩ - x ⟨k, by omega⟩ else 0) ^ 2 := hcs
        _ ≤ ((n - 1 : ℕ) : ℝ) *
              ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 :=
            mul_le_mul hcard hsub_le (sum_nonneg fun _ _ ↦ sq_nonneg _) (Nat.cast_nonneg _)
    have hq_nn : 0 ≤ ∑ k : Fin (n - 1), (x ⟨k.1 + 1, by omega⟩ - x ⟨k.1, by omega⟩) ^ 2 :=
      sum_nonneg fun _ _ ↦ sq_nonneg _
    have hn_le : ((n - 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega)
    rcases le_total i.1 j.1 with hij | hji
    · have h := hdiff_le i j hij
      rw [show (x i - x j) ^ 2 = (x j - x i) ^ 2 by ring]
      exact h.trans (mul_le_mul_of_nonneg_right hn_le hq_nn)
    · exact (hdiff_le j i hji).trans (mul_le_mul_of_nonneg_right hn_le hq_nn)
  have hsum_le : 2 * (n : ℝ) * ∑ i : Fin n, x i ^ 2 ≤
      (n : ℝ) ^ 2 * ((n : ℝ) * dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x)) := by
    rw [← hpair]
    calc ∑ i : Fin n, ∑ j : Fin n, (x i - x j) ^ 2
        ≤ ∑ _i : Fin n, ∑ _j : Fin n, ((n : ℝ) * dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x)) :=
          sum_le_sum fun i _ ↦ sum_le_sum fun j _ ↦ htel_sq i j
      _ = (n : ℝ) ^ 2 * ((n : ℝ) * dotProduct x ((pathGraph n).lapMatrix ℝ *ᵥ x)) := by
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  have hn_pos : (0 : ℝ) < n := by positivity
  nlinarith

/-- **Two-sided spectral gap bound for the path graph Laplacian (`9.17`, [tsitsiklis1986]).**
For every `n ≥ 2`, the algebraic connectivity (Fiedler value `λ₂`) of `pathGraph n` satisfies
`2 / n² ≤ algebraicConnectivity (pathGraph n) ≤ 2 * (1 - cos(π / n)) ≤ π² / n²`.
This differs from [tsitsiklis1986] by combining an elementary discrete Poincaré lower bound with
the exact cosine-eigenvector upper bound via `laplacian_rayleigh_quotient_lower_bound`. -/
@[main_result, cite tsitsiklis1986 "Laplacian spectral gap bounds on path graphs"
  (relation := adapted)]
theorem path_graph_laplacian_spectral_gap_upper_bound {n : ℕ} (hn : 2 ≤ n) :
    2 / (n : ℝ) ^ 2 ≤ algebraicConnectivity (pathGraph n) ∧
    algebraicConnectivity (pathGraph n) ≤
      2 * (1 - Real.cos (Real.pi / n)) ∧
    2 * (1 - Real.cos (Real.pi / n)) ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  have hn_pos : (0 : ℝ) < n := by positivity
  -- Lower bound `2 / n² ≤ λ₂` from the Fiedler eigenvector + discrete Poincaré inequality.
  have hlower : 2 / (n : ℝ) ^ 2 ≤ algebraicConnectivity (pathGraph n) := by
    let hL := (pathGraph n).isHermitian_lapMatrix (R := ℝ)
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let k1 : Fin (Fintype.card (Fin n)) := ⟨Fintype.card (Fin n) - 2, by simp; omega⟩
    let v : Fin n → ℝ := (hL.eigenvectorBasis (e k1)).ofLp
    have hγ_eq : algebraicConnectivity (pathGraph n) = hL.eigenvalues (e k1) := by
      simp only [algebraicConnectivity, Fintype.card_fin, hn, ↓reduceDIte,
        laplacianEigenvaluesAsc, Matrix.IsHermitian.eigenvalues]
      congr 1; rw [Equiv.symm_apply_apply]; apply Fin.ext; simp [k1]; omega
    have hconn := pathGraph_connected (by omega : 1 ≤ n)
    have hv_eig : (pathGraph n).lapMatrix ℝ *ᵥ v = hL.eigenvalues (e k1) • v := by
      have := hL.mulVec_eigenvectorBasis (e k1)
      simpa [v] using this
    have hγ_pos : 0 < hL.eigenvalues (e k1) := by
      rw [← hγ_eq]
      exact (algebraic_connectivity_pos_iff_connected (pathGraph n) (by simpa using hn)).mpr hconn
    have hv_sum : ∑ i : Fin n, v i = 0 := by
      have hquad0 : dotProduct (fun _ : Fin n ↦ (1 : ℝ)) ((pathGraph n).lapMatrix ℝ *ᵥ v) = 0 := by
        rw [Matrix.dotProduct_mulVec]
        have hvm : (fun _ : Fin n ↦ (1 : ℝ)) ᵥ* (pathGraph n).lapMatrix ℝ = 0 := by
          ext j
          have hsym : ∀ i : Fin n,
              (pathGraph n).lapMatrix ℝ i j = (pathGraph n).lapMatrix ℝ j i := fun i ↦ by
            simpa using congrFun (congrFun hL.eq j) i
          calc ∑ i : Fin n, (1 : ℝ) * (pathGraph n).lapMatrix ℝ i j
              = ∑ i : Fin n, (pathGraph n).lapMatrix ℝ j i * 1 :=
                sum_congr rfl fun i _ ↦ by rw [hsym i]; ring
            _ = ((pathGraph n).lapMatrix ℝ *ᵥ 1) j := rfl
            _ = 0 := congrFun ((pathGraph n).lapMatrix_mulVec_one_eq_zero ℝ) j
        rw [hvm, zero_dotProduct]
      rw [hv_eig, dotProduct_smul, smul_eq_mul] at hquad0
      have hdot : dotProduct (fun _ : Fin n ↦ (1 : ℝ)) v = 0 :=
        (mul_eq_zero.mp hquad0).resolve_left hγ_pos.ne'
      simpa [dotProduct] using hdot
    have hv_norm : ∑ i : Fin n, v i ^ 2 = 1 := by
      have h := hL.eigenvectorBasis.orthonormal.1 (e k1)
      have hsq : ‖hL.eigenvectorBasis (e k1)‖ ^ 2 = 1 := by rw [h, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [v, Real.norm_eq_abs, sq_abs] using hsq
    have hpoinc := pathGraph_discrete_poincare hn hv_sum
    have hquad_v : dotProduct v ((pathGraph n).lapMatrix ℝ *ᵥ v) = hL.eigenvalues (e k1) := by
      rw [hv_eig, dotProduct_smul, smul_eq_mul]
      have : dotProduct v v = ∑ i : Fin n, v i ^ 2 := by
        simp [dotProduct, sq]
      rw [this, hv_norm, mul_one]
    rw [hv_norm, mul_one, hquad_v] at hpoinc
    rw [hγ_eq, div_le_iff₀ (sq_pos_of_pos hn_pos)]
    linarith
  -- Upper bound `λ₂ ≤ 2 * (1 - cos(π / n)) ≤ π² / n²` from exact cosine eigenvector.
  let θ : ℝ := Real.pi / n
  let w : Fin n → ℝ := fun i ↦ Real.cos (θ * ((i.1 : ℝ) + 1 / 2))
  have hw_antisym : ∀ i : Fin n, w ⟨n - 1 - i.1, by omega⟩ = -w i := by
    intro i; simp only [w]
    have harg : θ * (((n - 1 - i.1 : ℕ) : ℝ) + 1 / 2) =
        Real.pi - θ * ((i.1 : ℝ) + 1 / 2) := by
      have hcast : ((n - 1 - i.1 : ℕ) : ℝ) = (n : ℝ) - 1 - (i.1 : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one]
      rw [hcast]; simp only [θ]; field_simp [hn_pos.ne']; ring
    rw [harg, Real.cos_pi_sub]
  have hw_sum : ∑ i : Fin n, w i = 0 := by
    let rev : Fin n ≃ Fin n :=
      { toFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
        invFun := fun i ↦ ⟨n - 1 - i.1, by omega⟩
        left_inv := fun i ↦ Fin.ext (by dsimp; omega)
        right_inv := fun i ↦ Fin.ext (by dsimp; omega) }
    have hneg : ∑ i : Fin n, w i = -(∑ i : Fin n, w i) := by
      conv_lhs => rw [← Fintype.sum_equiv rev (fun i ↦ w (rev i)) w (fun _ ↦ rfl)]
      simp_rw [rev, Equiv.coe_fn_mk, hw_antisym, sum_neg_distrib]
    linarith
  have hw_pos : 0 < ∑ i : Fin n, w i ^ 2 := by
    have h0_pos : 0 < w ⟨0, by omega⟩ := by
      simp only [w, Nat.cast_zero, zero_add, θ]
      apply Real.cos_pos_of_mem_Ioo
      constructor
      · have : 0 < Real.pi / (n : ℝ) * (1 / 2) := by positivity
        linarith [Real.pi_pos]
      · have : (2 : ℝ) ≤ n := by exact_mod_cast hn
        have : Real.pi / (n : ℝ) * (1 / 2) ≤ Real.pi / 4 := by
          rw [show Real.pi / (n : ℝ) * (1 / 2) = Real.pi / (2 * (n : ℝ)) by ring]
          exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
        linarith [Real.pi_pos]
    exact lt_of_lt_of_le (sq_pos_of_pos h0_pos)
      (single_le_sum (fun i _ ↦ sq_nonneg (w i)) (mem_univ (⟨0, by omega⟩ : Fin n)))
  have heig : ∀ i : Fin n, ((pathGraph n).lapMatrix ℝ *ᵥ w) i = 2 * (1 - Real.cos θ) * w i := by
    intro i
    have hsum_adj : ((pathGraph n).lapMatrix ℝ *ᵥ w) i =
        ∑ j : Fin n, if (pathGraph n).Adj i j then (w i - w j) else 0 := by
      rw [SimpleGraph.lapMatrix_mulVec_apply', (pathGraph n).neighborFinset_eq_filter, sum_filter]
    rw [hsum_adj]
    by_cases hi0 : i.1 = 0
    · have huniq : ∀ j : Fin n, (pathGraph n).Adj i j ↔ j = ⟨1, by omega⟩ := fun j ↦ by
        simp only [pathGraph, Fin.ext_iff]; omega
      simp only [huniq, sum_ite_eq', mem_univ, ↓reduceIte, w, hi0, Nat.cast_zero, zero_add,
        Nat.cast_one]
      have hcos : Real.cos (θ * (1 + 1 / 2)) =
          2 * Real.cos θ * Real.cos (θ * (1 / 2)) - Real.cos (θ * (1 / 2)) := by
        have h1 := Real.cos_add θ (θ * (1 / 2))
        have h2 := Real.cos_sub θ (θ * (1 / 2))
        have ha : θ + θ * (1 / 2) = θ * (1 + 1 / 2) := by ring
        have hb : θ - θ * (1 / 2) = θ * (1 / 2) := by ring
        rw [ha] at h1; rw [hb] at h2; linarith
      rw [hcos]; ring
    · by_cases hin : i.1 = n - 1
      · have huniq : ∀ j : Fin n, (pathGraph n).Adj i j ↔ j = ⟨n - 2, by omega⟩ := fun j ↦ by
          simp only [pathGraph, Fin.ext_iff]; omega
        simp only [huniq, sum_ite_eq', mem_univ, ↓reduceIte, w, hin]
        have hcast1 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hcast2 : ((n - 2 : ℕ) : ℝ) = (n : ℝ) - 2 := by
          rw [Nat.cast_sub (by omega)]; norm_num
        rw [hcast1, hcast2]
        have hcos : Real.cos (θ * ((n : ℝ) - 2 + 1 / 2)) =
            2 * Real.cos θ * Real.cos (θ * ((n : ℝ) - 1 + 1 / 2)) -
              Real.cos (θ * ((n : ℝ) - 1 + 1 / 2)) := by
          have h1 := Real.cos_add (θ * ((n : ℝ) - 1 + 1 / 2)) θ
          have h2 := Real.cos_sub (θ * ((n : ℝ) - 1 + 1 / 2)) θ
          have ha : θ * ((n : ℝ) - 1 + 1 / 2) + θ =
              2 * Real.pi - (θ * ((n : ℝ) - 1 + 1 / 2)) := by
            simp only [θ]; field_simp [hn_pos.ne']; ring
          have hb : θ * ((n : ℝ) - 1 + 1 / 2) - θ = θ * ((n : ℝ) - 2 + 1 / 2) := by ring
          rw [ha, Real.cos_two_pi_sub] at h1
          rw [hb] at h2; linarith
        rw [hcos]; ring
      · let jl : Fin n := ⟨i.1 - 1, by omega⟩
        let jr : Fin n := ⟨i.1 + 1, by omega⟩
        have hne_lr : jl ≠ jr := by simp [jl, jr, Fin.ext_iff]
        have hpair : ∀ j : Fin n, (pathGraph n).Adj i j ↔ j = jl ∨ j = jr := fun j ↦ by
          simp only [pathGraph, jl, jr, Fin.ext_iff]; omega
        have hsum2 : (∑ j : Fin n, if (pathGraph n).Adj i j then (w i - w j) else 0) =
            (w i - w jl) + (w i - w jr) := by
          rw [← sum_filter]
          have hf : univ.filter (fun j : Fin n ↦ (pathGraph n).Adj i j) = {jl, jr} := by
            ext j; simp [hpair j]
          rw [hf, sum_pair hne_lr]
        rw [hsum2]; simp only [w, jl, jr]
        have hcastl : ((i.1 - 1 : ℕ) : ℝ) = (i.1 : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hcastr : ((i.1 + 1 : ℕ) : ℝ) = (i.1 : ℝ) + 1 := by push_cast; rfl
        rw [hcastl, hcastr]
        have h1 := Real.cos_add (θ * ((i.1 : ℝ) + 1 / 2)) θ
        have h2 := Real.cos_sub (θ * ((i.1 : ℝ) + 1 / 2)) θ
        have ha : θ * ((i.1 : ℝ) + 1 / 2) + θ = θ * ((i.1 : ℝ) + 1 + 1 / 2) := by ring
        have hb : θ * ((i.1 : ℝ) + 1 / 2) - θ = θ * ((i.1 : ℝ) - 1 + 1 / 2) := by ring
        rw [ha] at h1; rw [hb] at h2; linarith
  have hray := laplacian_rayleigh_quotient_lower_bound (pathGraph n) hw_sum
  have hquad : dotProduct w ((pathGraph n).lapMatrix ℝ *ᵥ w) =
      2 * (1 - Real.cos θ) * ∑ i : Fin n, w i ^ 2 := by
    simp only [dotProduct, heig, mul_sum]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hquad] at hray
  have hgap : algebraicConnectivity (pathGraph n) ≤
      2 * (1 - Real.cos θ) :=
    le_of_mul_le_mul_right hray hw_pos
  have htrig : 2 * (1 - Real.cos θ) ≤ Real.pi ^ 2 / (n : ℝ) ^ 2 := by
    have hcos_eq : 1 - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by
      have := Real.cos_two_mul (θ / 2)
      have hsq := Real.sin_sq_add_cos_sq (θ / 2)
      have htwo : 2 * (θ / 2) = θ := by ring
      rw [htwo] at this; linarith
    have hsin_sq : Real.sin (θ / 2) ^ 2 ≤ (θ / 2) ^ 2 :=
      sq_le_sq.mpr (by simpa using Real.abs_sin_sub_sin_le (θ / 2) 0)
    rw [hcos_eq]
    calc 2 * (2 * Real.sin (θ / 2) ^ 2) ≤ 4 * (θ / 2) ^ 2 := by linarith
      _ = Real.pi ^ 2 / (n : ℝ) ^ 2 := by simp only [θ]; ring
  exact ⟨hlower, hgap, htrig⟩

/-- **Spectral-gap communication round lower bound (`9.17`, [tsitsiklis1986]).**
On the path graph `P_n` (`n ≥ 2`) with spectral gap `γ := algebraicConnectivity (pathGraph n)`
and condition number `κ > 1` (`q := (√κ - 1) / (√κ + 1)`), any horizon `T` achieving
`q ^ (2 * (T / (n - 1) + 1)) ≤ ε` (`ε > 0`) satisfies the explicit Scaman-type lower bound
`(√κ - 1) * log (1 / ε) * √2 / (4 * √γ) ≤ (T / (n - 1) + 1) * n` (hence
`T = Ω((√κ / √γ) * log (1 / ε))`). This differs from [tsitsiklis1986] by combining the exact
discrete Poincaré lower bound on `λ₂(L(P_n))` with the geometric contraction rate on `P_n`. -/
@[main_result, cite tsitsiklis1986 "Decentralized spectral-gap communication round lower bound"
  (relation := adapted)]
theorem decentralized_spectral_gap_round_lower_bound {n T : ℕ} (hn : 2 ≤ n)
    {κ ε : ℝ} (hκ : 1 < κ) (hε0 : 0 < ε)
    (hrate : ((Real.sqrt κ - 1) / (Real.sqrt κ + 1)) ^ (2 * (T / (n - 1) + 1)) ≤ ε) :
    let γ := algebraicConnectivity (pathGraph n)
    0 < γ ∧
      (Real.sqrt κ - 1) * Real.log (1 / ε) * Real.sqrt 2 / (4 * Real.sqrt γ) ≤
        ((T / (n - 1) + 1 : ℕ) : ℝ) * (n : ℝ) := by
  intro γ
  have hγ_lo : 2 / (n : ℝ) ^ 2 ≤ γ := (path_graph_laplacian_spectral_gap_upper_bound hn).1
  have hn_pos : (0 : ℝ) < n := by positivity
  have hγ_pos : 0 < γ := lt_of_lt_of_le (by positivity) hγ_lo
  have hsqrt_le_n : Real.sqrt 2 / Real.sqrt γ ≤ (n : ℝ) := by
    have hs : Real.sqrt 2 / (n : ℝ) ≤ Real.sqrt γ := by
      rw [← Real.sqrt_sq hn_pos.le, ← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_le_sqrt hγ_lo
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hγ_pos)]
    have := mul_le_mul_of_nonneg_left hs hn_pos.le
    rw [mul_div_cancel₀ _ hn_pos.ne'] at this
    exact this
  have hsqκ : 1 < Real.sqrt κ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hκ
  let q : ℝ := (Real.sqrt κ - 1) / (Real.sqrt κ + 1)
  have hq_pos : 0 < q := div_pos (by linarith) (by linarith)
  have hinv_q : q⁻¹ = 1 + 2 / (Real.sqrt κ - 1) := by
    simp only [q, inv_div]; field_simp [show Real.sqrt κ - 1 ≠ 0 by linarith]; ring
  have hlog_inv_q : Real.log (q⁻¹) ≤ 2 / (Real.sqrt κ - 1) := by
    rw [hinv_q]
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 2 / (Real.sqrt κ - 1) by positivity)]
  have hlog_eps : Real.log (1 / ε) ≤ ((2 * (T / (n - 1) + 1) : ℕ) : ℝ) * Real.log (q⁻¹) := by
    have h1 : 1 / ε ≤ (q⁻¹) ^ (2 * (T / (n - 1) + 1)) := by
      rw [inv_pow, one_div]; exact inv_anti₀ (pow_pos hq_pos _) hrate
    calc Real.log (1 / ε)
        ≤ Real.log ((q⁻¹) ^ (2 * (T / (n - 1) + 1))) :=
          Real.log_le_log (one_div_pos.mpr hε0) h1
      _ = ((2 * (T / (n - 1) + 1) : ℕ) : ℝ) * Real.log (q⁻¹) := Real.log_pow _ _
  have hround : (Real.sqrt κ - 1) * Real.log (1 / ε) / 4 ≤ ((T / (n - 1) + 1 : ℕ) : ℝ) := by
    have h1 : Real.log (1 / ε) ≤
        ((2 * (T / (n - 1) + 1) : ℕ) : ℝ) * (2 / (Real.sqrt κ - 1)) :=
      hlog_eps.trans (mul_le_mul_of_nonneg_left hlog_inv_q (Nat.cast_nonneg _))
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ Real.sqrt κ - 1 by linarith)
    have hsimp : (Real.sqrt κ - 1) *
        (((2 * (T / (n - 1) + 1) : ℕ) : ℝ) * (2 / (Real.sqrt κ - 1))) =
        4 * ((T / (n - 1) + 1 : ℕ) : ℝ) := by
      push_cast; field_simp [show Real.sqrt κ - 1 ≠ 0 by linarith]; ring
    linarith
  refine ⟨hγ_pos, ?_⟩
  calc (Real.sqrt κ - 1) * Real.log (1 / ε) * Real.sqrt 2 / (4 * Real.sqrt γ)
      = ((Real.sqrt κ - 1) * Real.log (1 / ε) / 4) * (Real.sqrt 2 / Real.sqrt γ) := by ring
    _ ≤ ((T / (n - 1) + 1 : ℕ) : ℝ) * (Real.sqrt 2 / Real.sqrt γ) :=
        mul_le_mul_of_nonneg_right hround (by positivity)
    _ ≤ ((T / (n - 1) + 1 : ℕ) : ℝ) * (n : ℝ) :=
        mul_le_mul_of_nonneg_left hsqrt_le_n (Nat.cast_nonneg _)

end DecentralizedSpan

end OptimizationDynamics.LowerBound
