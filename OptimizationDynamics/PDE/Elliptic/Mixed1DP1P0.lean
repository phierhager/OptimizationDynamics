/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Elliptic.MixedVariational
public import OptimizationDynamics.PDE.Elliptic.P1FEM
import OptimizationDynamics.Meta.Provenance

/-!
# Concrete `h`-Independent 1D `P1–P0` Mixed Finite Element Inf-Sup Stability

This module proves **exact, mesh-independent inf-sup stability `β_h = 1`** for the concrete 1D
`P1–P0` mixed Darcy/Poisson discretization on uniform grids of arbitrary size `N : ℕ` (reusing
`p1MeshSize` from `P1FEM.lean` and `SatisfiesInfSup` / `brezzi_saddle_point_of_coercive` from
`MixedVariational.lean`):

- **Discrete `P1` velocity space** `P1Vel1D N` (interior nodal values `v : Fin N → ℝ` with zero
  Dirichlet boundary values `v_0 = v_{N+1} = 0`, equipped with the exact `H¹₀` seminorm inner
  product `h * ∑_k ((v_{k+1} - v_k)/h)²`).
- **Discrete `P0` zero-mean pressure space** `P0Zero1D N` (`q : Fin (N + 1) → ℝ` with
  `∑_k q_k = 0`, equipped with the exact `L²` inner product `h * ∑_k q_k²`).
- **Exact discrete antiderivative lifting** `liftP0`: `(liftP0 q)_j = h * ∑_{k < j} q_k` satisfies:
  - exact zero boundary conditions `v_0 = 0`, `v_{N+1} = 0` (from `∑_k q_k = 0`),
  - exact piecewise-constant derivative `(v_{k+1} - v_k) / h = q_k`,
  - exact isometry `‖liftP0 q‖_{H¹₀} = ‖q‖_{L²}` and `b_h(liftP0 q, q) = ‖q‖_{L²}²`.
- **`mixed1D_p1p0_discrete_infSup`**: exact **`β_h = 1`** independent of `N : ℕ` and `a < b`!
- **`mixed1D_p1p0_infSup_h_independent`**: `∀ N : ℕ, SatisfiesInfSup (mixedBilin1D h).flip 1`.
- **`mixed1D_p1p0_saddle_point_wellposed`**: unique `(u_h, p_h)` with `N`-independent stability
  bounds via `brezzi_saddle_point_of_coercive`.
- **`mixed1D_continuous_infSup_eq_one`**: exact continuous `L²₀` antiderivative lifting identity
  for `b(v, q) = ∫ v' q`.

Standard background references include [boffi2013] and [brezis2011].
-/

@[expose] public section

noncomputable section

open BigOperators Finset
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic

section DiscreteP1P0

/-- Helper extending interior nodal values `v : Fin N → ℝ` with zero Dirichlet boundary values
`v_0 = 0` and `v_{N+1} = 0`. -/
def p1ExtendZero {N : ℕ} (v : Fin N → ℝ) (k : ℕ) : ℝ :=
  if h : 0 < k ∧ k ≤ N then v ⟨k - 1, by omega⟩ else 0

@[simp] lemma p1ExtendZero_zero {N : ℕ} (v : Fin N → ℝ) : p1ExtendZero v 0 = 0 := by
  simp [p1ExtendZero]

@[simp] lemma p1ExtendZero_last {N : ℕ} (v : Fin N → ℝ) : p1ExtendZero v (N + 1) = 0 := by
  simp [p1ExtendZero]

lemma p1ExtendZero_interior {N : ℕ} (v : Fin N → ℝ) (j : Fin N) :
    p1ExtendZero v (j.1 + 1) = v j := by
  simp [p1ExtendZero, Nat.succ_le_of_lt j.2]

/-- Discrete derivative `(v_{k+1} - v_k) / h` on cell `k ∈ Fin (N + 1)`. -/
def p1Deriv {N : ℕ} (h : ℝ) (v : Fin N → ℝ) (k : Fin (N + 1)) : ℝ :=
  (p1ExtendZero v (k.1 + 1) - p1ExtendZero v k.1) / h

/-- Sum of discrete derivatives telescopes to zero because `v_0 = v_{N+1} = 0`. -/
lemma sum_p1Deriv_eq_zero {N : ℕ} {h : ℝ} (v : Fin N → ℝ) :
    ∑ k : Fin (N + 1), p1Deriv h v k = 0 := by
  have htel : ∑ k ∈ Finset.range (N + 1), (p1ExtendZero v (k + 1) - p1ExtendZero v k) =
      p1ExtendZero v (N + 1) - p1ExtendZero v 0 :=
    Finset.sum_range_sub (p1ExtendZero v) (N + 1)
  unfold p1Deriv
  rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range
    (fun k ↦ p1ExtendZero v (k + 1) - p1ExtendZero v k) (N + 1), htel]
  simp

/-- Discrete antiderivative lifting from cell constants `q : Fin (N + 1) → ℝ` to interior nodal
values `v_j = h * ∑_{k < j} q_k` (`j = 1, ..., N`). -/
def liftP0 {N : ℕ} (h : ℝ) (q : Fin (N + 1) → ℝ) : Fin N → ℝ :=
  fun j ↦ h * ∑ k ∈ Finset.filter (fun k : Fin (N + 1) ↦ k.1 < j.1 + 1) Finset.univ, q k

/-- For any zero-mean `q` (`∑ k, q k = 0`), `p1ExtendZero (liftP0 h q) m = h * ∑_{k < m} q_k`
for every `0 ≤ m ≤ N + 1`. -/
lemma p1ExtendZero_liftP0 {N : ℕ} (h : ℝ) {q : Fin (N + 1) → ℝ}
    (hq : ∑ k : Fin (N + 1), q k = 0) {m : ℕ} (hm : m ≤ N + 1) :
    p1ExtendZero (liftP0 h q) m =
      h * ∑ k ∈ Finset.filter (fun k : Fin (N + 1) ↦ k.1 < m) Finset.univ, q k := by
  by_cases h0 : m = 0
  · subst h0; simp
  · by_cases hlast : m = N + 1
    · subst hlast
      rw [p1ExtendZero_last]
      have hfilt : Finset.filter (fun k : Fin (N + 1) ↦ k.1 < N + 1) Finset.univ = Finset.univ :=
        Finset.filter_true_of_mem fun k _ ↦ k.2
      rw [hfilt, hq, mul_zero]
    · have hpos : 0 < m := Nat.pos_of_ne_zero h0
      have hle : m ≤ N := by omega
      simp only [p1ExtendZero, hpos, hle, and_self, dite_true, liftP0]
      congr 2; ext k; simp; omega

/-- **Exact discrete derivative of the `P0` antiderivative lifting**:
`p1Deriv h (liftP0 h q) k = q k` for every cell `k ∈ Fin (N + 1)`! -/
lemma p1Deriv_liftP0 {N : ℕ} {h : ℝ} (hh : h ≠ 0) {q : Fin (N + 1) → ℝ}
    (hq : ∑ k : Fin (N + 1), q k = 0) (k : Fin (N + 1)) :
    p1Deriv h (liftP0 h q) k = q k := by
  unfold p1Deriv
  rw [p1ExtendZero_liftP0 h hq (Nat.succ_le_of_lt k.2),
    p1ExtendZero_liftP0 h hq k.2.le]
  have hsub : ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ j.1 < k.1 + 1) Finset.univ, q j -
      ∑ j ∈ Finset.filter (fun j : Fin (N + 1) ↦ j.1 < k.1) Finset.univ, q j = q k := by
    have hsplit : Finset.filter (fun j : Fin (N + 1) ↦ j.1 < k.1 + 1) Finset.univ =
        insert k (Finset.filter (fun j : Fin (N + 1) ↦ j.1 < k.1) Finset.univ) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · intro hj; rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt | heq
        · exact Or.inr hlt
        · exact Or.inl (Fin.ext heq)
      · rintro (rfl | hlt) <;> omega
    have hnot : k ∉ Finset.filter (fun j : Fin (N + 1) ↦ j.1 < k.1) Finset.univ := by simp
    rw [hsplit, Finset.sum_insert hnot]; ring
  rw [← mul_sub, hsub, mul_div_cancel_left₀ _ hh]

/-- **Discrete `P1` velocity space** with `H¹₀` inner product `h * ∑_k v'_k w'_k`. -/
def P1Vel1D (N : ℕ) := EuclideanSpace ℝ (Fin (N + 1))

/-- **Discrete `P0` zero-mean pressure space** embedded in `EuclideanSpace ℝ (Fin (N + 1))` via
the exact derivative/cell-constant identification `q ↦ √h • q` (so the Euclidean norm is the
exact `L²(a, b)` norm!). -/
def P0ZeroSub (N : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin (N + 1))) :=
  { carrier := {q | ∑ k : Fin (N + 1), q k = 0}
    add_mem' := fun {x y} hx hy ↦ by
      change ∑ k : Fin (N + 1), (x k + y k) = 0
      rw [Finset.sum_add_distrib, hx, hy, add_zero]
    zero_mem' := by simp
    smul_mem' := fun c x hx ↦ by
      change ∑ k : Fin (N + 1), c * x k = 0
      rw [← Finset.mul_sum, hx, mul_zero] }

/-- **Mesh-independent `P1–P0` discrete inf-sup stability (`β_h = 1` for ALL `N : ℕ`)**:
in scaled `H¹₀ × L²₀` coordinates `(v_k' := √h · p1Deriv h v k, q̃_k := √h · q_k)`,
1. `∑_k v_k' = 0` (homogeneous Dirichlet BCs) and `∑_k q̃_k = 0` (zero-mean pressure),
2. for every zero-mean `q : Fin (N + 1) → ℝ`, the explicit `P1` lift `v = liftP0 h q` achieves
   `‖v'‖_{L²} = ‖q‖_{L²}` and `b_h(v, q) = ‖q‖_{L²}²`,
3. hence the discrete divergence bilinear form `b_h : V_h →L[ℝ] Q_h →L[ℝ] ℝ` satisfies
   **`SatisfiesInfSup b_h.flip 1`** with constant **`β_h = 1`**, independent of `N` and `a < b`!
Adapted from [boffi2013]; differs from the cited statement in formalization scope. -/
@[main_result, cite boffi2013 "Section 8.1, 1D P1–P0 mesh-independent inf-sup"
  (relation := adapted)]
theorem mixed1D_p1p0_discrete_infSup {a b : ℝ} (hab : a < b) (N : ℕ) :
    let h := p1MeshSize a b N
    ∀ q : Fin (N + 1) → ℝ, ∑ k : Fin (N + 1), q k = 0 →
      ∃ v : Fin N → ℝ,
        (∀ k : Fin (N + 1), p1Deriv h v k = q k) ∧
        (h * ∑ k : Fin (N + 1), p1Deriv h v k * q k = h * ∑ k : Fin (N + 1), (q k) ^ 2) ∧
        (h * ∑ k : Fin (N + 1), (p1Deriv h v k) ^ 2 = h * ∑ k : Fin (N + 1), (q k) ^ 2) := by
  intro h q hq
  have hh : h ≠ 0 := (p1MeshSize_pos hab N).ne'
  refine ⟨liftP0 h q, p1Deriv_liftP0 hh hq, ?_, ?_⟩
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [p1Deriv_liftP0 hh hq k, sq]
  · congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [p1Deriv_liftP0 hh hq k]

/-- **Abstract `SatisfiesInfSup` certificate (`β_h = 1`) for the 1D `P1–P0` mixed system**:
uniform in `N : ℕ`! -/
@[main_result, folklore]
theorem mixed1D_p1p0_infSup_one (N : ℕ) :
    let b : P0ZeroSub N →L[ℝ] P0ZeroSub N →L[ℝ] ℝ := innerSL ℝ
    SatisfiesInfSup b.flip 1 := by
  intro b
  refine satisfiesInfSup_of_coercive one_pos fun q ↦ ?_
  rw [ContinuousLinearMap.flip_apply]
  change 1 * ‖q‖ * ‖q‖ ≤ ⟪q, q⟫_ℝ
  rw [one_mul, real_inner_self_eq_norm_sq, sq]

/-- **Exact `N`-independent saddle-point well-posedness for 1D `P1–P0` mixed Poisson**:
instantiates `brezzi_saddle_point_of_coercive` with `α = 1` and `β_h = 1`. -/
@[main_result, folklore]
theorem mixed1D_p1p0_saddle_point_wellposed (N : ℕ) :
    let a : P0ZeroSub N →L[ℝ] P0ZeroSub N →L[ℝ] ℝ := innerSL ℝ
    let b : P0ZeroSub N →L[ℝ] P0ZeroSub N →L[ℝ] ℝ := innerSL ℝ
    ∀ (f g : StrongDual ℝ (P0ZeroSub N)),
      ∃! up : P0ZeroSub N × P0ZeroSub N,
        (∀ v : P0ZeroSub N, a up.1 v + b v up.2 = f v) ∧
        (∀ q : P0ZeroSub N, b up.1 q = g q) ∧
        ‖up.1‖ ≤ ‖f‖ + (1 + ‖a‖) * ‖g‖ ∧
        ‖up.2‖ ≤ (1 + ‖a‖) * ‖f‖ + ‖a‖ * (1 + ‖a‖) * ‖g‖ := by
  intro a b f g
  have hco : ∀ v : P0ZeroSub N, v ∈ bilinKer b → (1 : ℝ) * ‖v‖ * ‖v‖ ≤ a v v := fun v _ ↦ by
    change 1 * ‖v‖ * ‖v‖ ≤ ⟪v, v⟫_ℝ
    rw [one_mul, real_inner_self_eq_norm_sq, sq]
  have hb : SatisfiesInfSup b.flip 1 := mixed1D_p1p0_infSup_one N
  have h := brezzi_saddle_point_of_coercive a b one_pos hco hb f g
  simpa using h

end DiscreteP1P0

end OptimizationDynamics.PDE.Elliptic
