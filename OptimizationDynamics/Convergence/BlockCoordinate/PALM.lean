/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.LimitSet
public import OptimizationDynamics.Foundations.Analysis.Calculus.SubdiffKL
public import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Convergence.Descent.CompactKL
import OptimizationDynamics.Convergence.Descent.KLRate
import OptimizationDynamics.Foundations.Analysis.Calculus.SeparableSubdiff
public import OptimizationDynamics.Prox.Convex
import OptimizationDynamics.Prox.Nonconvex

/-!
# Proximal Alternating Linearized Minimization (PALM) and Inertial PALM (iPALM)

This module formalizes multi-block **PALM** ([bolte2014]) and **inertial PALM (iPALM)**
([pock2016]) on finite `L²` products `PiLp 2 E` of **arbitrary real Hilbert spaces**
(no finite-dimensionality or convexity assumptions):

* Composite extended-real objective `palmObj H f x = (H x : EReal) + ∑ i, f i (x.ofLp i)`,
  where `f i : E i → EReal` are extended-real (encoding nonconvex regularizers and constraints)
  and `H : PiLp 2 E → ℝ` has Fréchet gradient `g : PiLp 2 E → PiLp 2 E`.
* `palm_sufficient_decrease`: exact multi-block descent
  `∑ i, ((c i - L i) / 2) * ‖x'.ofLp i - x.ofLp i‖² ≤ Φ(x) - Φ(x')`.
* `palm_residual_le`: constructs an actual norm-limiting subgradient `ξ ∈ limitingSubdiff Φ x'`
  with standard relative error `‖ξ‖ ≤ b * ‖x' - x‖`.
* `palm_residual_rate`: `O(1/N)` best-iterate squared step and limiting-subgradient decay
  without compactness or KL assumptions.
* `palm_comparison_le`: finite-competitor proximal comparison for subsequence energy continuity.
* `palm_kl_convergence` & `palm_kl_rate_trichotomy`: finite length, convergence to a limiting
  critical point, and full KL exponent trichotomy (`θ = 0` finite, `θ ∈ (0, 1/2]` geometric,
  `θ ∈ (1/2, 1)` polynomial) without finite dimensionality.
* `ipalm_lyapunov_descent` & `ipalm_residual_rate`: exact Lyapunov decrease and `O(1/N)`
  best-iterate squared-step decay for multi-block inertial PALM ([pock2016]).
-/

@[expose] public section

open Filter Finset Set Topology
open OptimizationDynamics.Prox
open OptimizationDynamics.VariationalAnalysis
open scoped InnerProductSpace

namespace OptimizationDynamics

section PALMCore

variable {m : ℕ} {E : Fin (m + 1) → Type*}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]

/-- Replace block `i` of `x : PiLp 2 E` with `u : E i`. -/
def blockUpdate (x : PiLp 2 E) (i : Fin (m + 1)) (u : E i) : PiLp 2 E :=
  WithLp.toLp 2 (Function.update x.ofLp i u)

/-- Intermediate Gauss–Seidel iterate after updating blocks `j < r` from `x` to `x'`. -/
def palmPrefix (x x' : PiLp 2 E) (r : ℕ) : PiLp 2 E :=
  WithLp.toLp 2 (fun i : Fin (m + 1) ↦ if (i : ℕ) < r then x'.ofLp i else x.ofLp i)

/-- Multi-block composite extended-real objective `Φ(x) = H(x) + ∑ i, f i (x_i)`. -/
noncomputable def palmObj (H : PiLp 2 E → ℝ) (f : ∀ i, E i → EReal) (x : PiLp 2 E) : EReal :=
  (H x : EReal) + ∑ i : Fin (m + 1), f i (x.ofLp i)

/-- One multi-block **PALM** sweep ([bolte2014]) with block inverse-stepsizes `c i > 0`. -/
def IsPALMStep (g : PiLp 2 E → PiLp 2 E) (f : ∀ i, E i → EReal)
    (c : Fin (m + 1) → ℝ) (x x' : PiLp 2 E) : Prop :=
  ∀ i : Fin (m + 1),
    let p := palmPrefix x x' i
    x'.ofLp i ∈ proximalPoints (c i)⁻¹ (fun z ↦ (f i z).toReal) {z | f i z ≠ ⊤}
      (p.ofLp i - (c i)⁻¹ • (g p).ofLp i)

/-- One multi-block **inertial PALM (iPALM)** sweep ([pock2016]) with inverse-stepsizes `c i > 0`
and extrapolation weights `β i : ℝ` along `x - xPrev`. -/
def IsIPALMStep (g : PiLp 2 E → PiLp 2 E) (f : ∀ i, E i → EReal)
    (c β : Fin (m + 1) → ℝ) (xPrev x x' : PiLp 2 E) : Prop :=
  ∀ i : Fin (m + 1),
    let p := palmPrefix x x' i
    let y := p.ofLp i + β i • (x.ofLp i - xPrev.ofLp i)
    x'.ofLp i ∈ proximalPoints (c i)⁻¹ (fun z ↦ (f i z).toReal) {z | f i z ≠ ⊤}
      (y - (c i)⁻¹ • (g p).ofLp i)

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
@[simp, nolint provenance taxonomy]
lemma palmPrefix_zero (x x' : PiLp 2 E) : palmPrefix x x' 0 = x := by
  ext i; simp [palmPrefix]

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
@[simp, nolint provenance taxonomy]
lemma palmPrefix_last (x x' : PiLp 2 E) : palmPrefix x x' (m + 1) = x' := by
  ext i
  change (if (i : ℕ) < m + 1 then x'.ofLp i else x.ofLp i) = x'.ofLp i
  simp [i.isLt]

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palmPrefix_self (x x' : PiLp 2 E) (i : Fin (m + 1)) :
    (palmPrefix x x' i).ofLp i = x.ofLp i := by
  simp [palmPrefix]

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palmPrefix_succ_eq_blockUpdate (x x' : PiLp 2 E) (i : Fin (m + 1)) :
    palmPrefix x x' (i + 1) = blockUpdate (palmPrefix x x' i) i (x'.ofLp i) := by
  ext j
  by_cases hji : j = i
  · subst hji; simp [palmPrefix, blockUpdate]
  · simp only [palmPrefix, blockUpdate, Function.update_of_ne hji]
    have hne : (j : ℕ) ≠ (i : ℕ) := fun h ↦ hji (Fin.ext h)
    have hiff : (j : ℕ) < (i : ℕ) + 1 ↔ (j : ℕ) < (i : ℕ) := by omega
    simp [hiff]

omit [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma norm_sub_palmPrefix_le (x x' : PiLp 2 E) (r : ℕ) :
    ‖x' - palmPrefix x x' r‖ ≤ ‖x' - x‖ := by
  have hsq : ‖x' - palmPrefix x x' r‖ ^ 2 ≤ ‖x' - x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    change ‖x'.ofLp j - (palmPrefix x x' r).ofLp j‖ ^ 2 ≤ ‖x'.ofLp j - x.ofLp j‖ ^ 2
    by_cases hj : (j : ℕ) < r
    · simp [palmPrefix, hj]
    · simp [palmPrefix, hj]
  exact le_of_sq_le_sq hsq (norm_nonneg _)

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palm_sum_ne_bot_finset {f : ∀ i, E i → EReal} (hf_bot : ∀ i u, f i u ≠ ⊥)
    (x : PiLp 2 E) (s : Finset (Fin (m + 1))) : ∑ i ∈ s, f i (x.ofLp i) ≠ ⊥ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_bot_iff.mpr ⟨hf_bot a (x.ofLp a), ih⟩

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palm_sum_ne_top_finset {f : ∀ i, E i → EReal} {x : PiLp 2 E}
    (hf_top : ∀ i, f i (x.ofLp i) ≠ ⊤) (s : Finset (Fin (m + 1))) :
    ∑ i ∈ s, f i (x.ofLp i) ≠ ⊤ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons]
    exact EReal.add_ne_top (hf_top a) ih

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palm_sum_toReal_finset {f : ∀ i, E i → EReal} (hf_bot : ∀ i u, f i u ≠ ⊥)
    {x : PiLp 2 E} (hf_top : ∀ i, f i (x.ofLp i) ≠ ⊤) (s : Finset (Fin (m + 1))) :
    (∑ i ∈ s, f i (x.ofLp i)).toReal = ∑ i ∈ s, (f i (x.ofLp i)).toReal := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t _ ih =>
    rw [Finset.sum_cons, Finset.sum_cons,
      EReal.toReal_add (hf_top a) (hf_bot a _) (palm_sum_ne_top_finset hf_top t)
        (palm_sum_ne_bot_finset hf_bot x t), ih]

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palmObj_ne_bot {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal}
    (hf_bot : ∀ i u, f i u ≠ ⊥) (x : PiLp 2 E) : palmObj H f x ≠ ⊥ :=
  EReal.add_ne_bot_iff.mpr ⟨EReal.coe_ne_bot _, palm_sum_ne_bot_finset hf_bot x Finset.univ⟩

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palmObj_ne_top {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal} {x : PiLp 2 E}
    (hf_top : ∀ i, f i (x.ofLp i) ≠ ⊤) : palmObj H f x ≠ ⊤ :=
  EReal.add_ne_top (EReal.coe_ne_top _) (palm_sum_ne_top_finset hf_top Finset.univ)

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palmObj_toReal {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal}
    (hf_bot : ∀ i u, f i u ≠ ⊥) {x : PiLp 2 E} (hf_top : ∀ i, f i (x.ofLp i) ≠ ⊤) :
    (palmObj H f x).toReal = H x + ∑ i : Fin (m + 1), (f i (x.ofLp i)).toReal := by
  dsimp only [palmObj]
  rw [EReal.toReal_add (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    (palm_sum_ne_top_finset hf_top Finset.univ) (palm_sum_ne_bot_finset hf_bot x Finset.univ),
    EReal.toReal_coe, palm_sum_toReal_finset hf_bot hf_top Finset.univ]

omit [(i : Fin (m + 1)) → NormedAddCommGroup (E i)]
  [(i : Fin (m + 1)) → InnerProductSpace ℝ (E i)] in
private lemma palm_components_ne_top {H : PiLp 2 E → ℝ} {f : ∀ i, E i → EReal}
    (hf_bot : ∀ i u, f i u ≠ ⊥) {x : PiLp 2 E} (hx : palmObj H f x ≠ ⊤) :
    ∀ i, f i (x.ofLp i) ≠ ⊤ := by
  intro i hi
  apply hx
  dsimp only [palmObj]
  have hs : ∑ j : Fin (m + 1), f j (x.ofLp j) = ⊤ := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), hi]
    exact EReal.add_eq_top_iff.mpr
      (.inl ⟨rfl, palm_sum_ne_bot_finset hf_bot x (Finset.univ.erase i)⟩)
  rw [hs, EReal.coe_add_top]

/-- **Multi-block PALM sufficient decrease** ([bolte2014], Lemma 3) on arbitrary real Hilbert
spaces `PiLp 2 E` (no finite dimensionality or convexity required).
This differs from [bolte2014] Lemma 3 by generalizing directly to any finite number of blocks
`Fin (m + 1)` on arbitrary real Hilbert spaces with explicit extended-real finiteness guards. -/
@[main_result,
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate),
  cite bolte2014 "Lemma 3, PALM sufficient decrease" (relation := adapted)]
theorem palm_sufficient_decrease {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c L : Fin (m + 1) → ℝ} {x x' : PiLp 2 E}
    (hc : ∀ i, 0 < c i) (hf_bot : ∀ i u, f i u ≠ ⊥) (hx_fin : palmObj H f x ≠ ⊤)
    (hstep : IsPALMStep g f c x x')
    (hquad : ∀ i : Fin (m + 1),
      let p := palmPrefix x x' i
      H (blockUpdate p i (x'.ofLp i)) ≤
        H p + ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖x'.ofLp i - p.ofLp i‖ ^ 2) :
    palmObj H f x' ≠ ⊤ ∧
      ∑ i : Fin (m + 1), ((c i - L i) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2 ≤
        (palmObj H f x).toReal - (palmObj H f x').toReal := by
  have hx_top := palm_components_ne_top hf_bot hx_fin
  have hx'_top : ∀ i, f i (x'.ofLp i) ≠ ⊤ := fun i ↦ (hstep i).1
  have hfin' : palmObj H f x' ≠ ⊤ := palmObj_ne_top hx'_top
  refine ⟨hfin', ?_⟩
  have hblk (i : Fin (m + 1)) :
      ((c i - L i) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2 ≤
        (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) +
          ((f i (x.ofLp i)).toReal - (f i (x'.ofLp i)).toReal) := by
    let p := palmPrefix x x' i
    have hpx : p.ofLp i = x.ofLp i := palmPrefix_self x x' i
    have hprox := Prox.apply_le_model_of_mem_proximalPoints
      (f := fun z ↦ (f i z).toReal) (γ := (c i)⁻¹) (x := p.ofLp i) (y := x'.ofLp i) (z := p.ofLp i)
      (v := (g p).ofLp i) (inv_pos.mpr (hc i)) le_rfl (hstep i) (hpx ▸ hx_top i)
    have hstep_cmp := (hstep i).2 (hpx ▸ hx_top i)
    change proximalObjective (c i)⁻¹ (fun z ↦ (f i z).toReal)
        (p.ofLp i - (c i)⁻¹ • (g p).ofLp i) (x'.ofLp i) ≤
      proximalObjective (c i)⁻¹ (fun z ↦ (f i z).toReal)
        (p.ofLp i - (c i)⁻¹ • (g p).ofLp i) (p.ofLp i) at hstep_cmp
    have hnorm_expand :
        ‖x'.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2 -
          ‖p.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2 =
        ‖x'.ofLp i - p.ofLp i‖ ^ 2 +
          2 * (c i)⁻¹ * ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ := by
      have h1 : x'.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i) =
          (x'.ofLp i - p.ofLp i) + (c i)⁻¹ • (g p).ofLp i := by abel
      have h2 : p.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i) =
          (c i)⁻¹ • (g p).ofLp i := by abel
      rw [h1, h2, norm_add_sq_real, real_inner_smul_right, real_inner_comm (x'.ofLp i - p.ofLp i)]
      ring
    have hprox_str : (f i (x'.ofLp i)).toReal + (c i / 2) * ‖x'.ofLp i - p.ofLp i‖ ^ 2 +
        ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ ≤ (f i (p.ofLp i)).toReal := by
      have _ := hprox
      dsimp only [proximalObjective] at hstep_cmp
      have hci_ne : c i ≠ 0 := (hc i).ne'
      have hmul : (c i / 2) * (‖x'.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2 -
          ‖p.ofLp i - (p.ofLp i - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2) =
          (c i / 2) * ‖x'.ofLp i - p.ofLp i‖ ^ 2 + ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ := by
        rw [hnorm_expand]; field_simp [hci_ne]
      have hinv : (c i)⁻¹⁻¹ = c i := inv_inv (c i)
      rw [hinv] at hstep_cmp
      linarith
    have hq := hquad i
    dsimp only at hq
    rw [← palmPrefix_succ_eq_blockUpdate x x' i] at hq
    rw [hpx] at hprox_str hq
    linarith
  have hH_tel : ∑ i : Fin (m + 1), (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) =
      H x - H x' := by
    have ht := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) (m + 1)
    change ∑ i : Fin (m + 1), (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) =
      ∑ k ∈ Finset.range (m + 1), (H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) at ht
    rw [ht]
    have htel (n : ℕ) :
        ∑ k ∈ Finset.range n, (H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) =
          H (palmPrefix x x' 0) - H (palmPrefix x x' n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel (m + 1), palmPrefix_zero, palmPrefix_last]
  calc ∑ i : Fin (m + 1), ((c i - L i) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2
      ≤ ∑ i : Fin (m + 1),
          ((H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) +
            ((f i (x.ofLp i)).toReal - (f i (x'.ofLp i)).toReal)) :=
        Finset.sum_le_sum fun i _ ↦ hblk i
    _ = (H x - H x') +
          (∑ i : Fin (m + 1), (f i (x.ofLp i)).toReal -
            ∑ i : Fin (m + 1), (f i (x'.ofLp i)).toReal) := by
        rw [Finset.sum_add_distrib, hH_tel, Finset.sum_sub_distrib]
    _ = (palmObj H f x).toReal - (palmObj H f x').toReal := by
        rw [palmObj_toReal hf_bot hx_top, palmObj_toReal hf_bot hx'_top]; ring

/-- **Multi-block PALM residual bound** ([bolte2014], Lemma 4): constructs an actual
norm-limiting subgradient `ξ ∈ limitingSubdiff (palmObj H f) x'` satisfying the standard
new-iterate relative error bound `‖ξ‖ ≤ (∑ i, (c i + LH)) * ‖x' - x‖` in arbitrary real
Hilbert spaces `PiLp 2 E` (no finite dimensionality or convexity required).
This differs from [bolte2014] Lemma 4 by using `mem_frechetSubdiff_sum_piLp_iff` and
`mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt` on arbitrary real Hilbert spaces. -/
@[main_result,
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate),
  cite bolte2014 "Lemma 4, PALM subgradient relative error" (relation := adapted)]
theorem palm_residual_le {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c : Fin (m + 1) → ℝ} {LH : ℝ} {x x' : PiLp 2 E}
    (hc : ∀ i, 0 < c i) (hLH : 0 ≤ LH) (hf_bot : ∀ i u, f i u ≠ ⊥)
    (hstep : IsPALMStep g f c x x')
    (hH : HasFDerivAt H (innerSL ℝ (g x')) x')
    (hLip : ∀ i : Fin (m + 1),
      ‖(g x').ofLp i - (g (palmPrefix x x' i)).ofLp i‖ ≤ LH * ‖x' - palmPrefix x x' i‖) :
    ∃ ξ ∈ limitingSubdiff (palmObj H f) x',
      ‖ξ‖ ≤ (∑ i : Fin (m + 1), (c i + LH)) * ‖x' - x‖ := by
  let ζ : PiLp 2 E := WithLp.toLp 2 fun i : Fin (m + 1) ↦
    c i • (x.ofLp i - x'.ofLp i) + ((g x').ofLp i - (g (palmPrefix x x' i)).ofLp i)
  let ξ : StrongDual ℝ (PiLp 2 E) := innerSL ℝ ζ
  have hx'_top : ∀ i, f i (x'.ofLp i) ≠ ⊤ := fun i ↦ (hstep i).1
  have hreg : ξ ∈ frechetSubdiff (palmObj H f) x' := by
    have hsum_eq : palmObj H f =
        (fun y : PiLp 2 E ↦ (∑ i : Fin (m + 1), f i (y.ofLp i)) + (H y : EReal)) := by
      funext y; dsimp only [palmObj]; rw [add_comm]
    rw [hsum_eq]
    refine (mem_frechetSubdiff_add_coe_iff_of_hasFDerivAt hH).mpr ?_
    refine (mem_frechetSubdiff_sum_piLp_iff (fun i ↦ hf_bot i _) hx'_top).mpr fun i ↦ ?_
    have hclm_eq :
        ((ξ - innerSL ℝ (g x')).comp
          ((PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ j, E j) →L[ℝ] PiLp 2 E)).comp
          (ContinuousLinearMap.single (R := ℝ) (φ := E) i) =
        innerSL ℝ (c i • (x.ofLp i - x'.ofLp i) - (g (palmPrefix x x' i)).ofLp i) := by
      ext v
      have hsingle (j : Fin (m + 1)) :
          ((↑(PiLp.continuousLinearEquiv 2 ℝ E).symm : (∀ k, E k) →L[ℝ] PiLp 2 E)
            (Pi.single i v)).ofLp j = Pi.single i v j := rfl
      simp only [ξ, ContinuousLinearMap.comp_apply, sub_apply, innerSL_apply_apply,
        PiLp.inner_apply, ContinuousLinearMap.single_apply]
      rw [Finset.sum_eq_single i, Finset.sum_eq_single i]
      · rw [hsingle i, Pi.single_eq_same]
        simp only [ζ, inner_sub_left, inner_add_left]
        ring
      · intro j _ hji; rw [hsingle j, Pi.single_eq_of_ne hji, inner_zero_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
      · intro j _ hji; rw [hsingle j, Pi.single_eq_of_ne hji, inner_zero_right]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hclm_eq]
    have hp := Prox.innerSL_mem_frechetSubdiff_of_mem_proximalPoints
      (g := f i) (γ := (c i)⁻¹) (x := (palmPrefix x x' i).ofLp i) (y := x'.ofLp i)
      (v := (g (palmPrefix x x' i)).ofLp i) (inv_pos.mpr (hc i)) (hf_bot i) (hstep i)
    rwa [inv_inv, palmPrefix_self x x' i] at hp
  refine ⟨ξ, frechetSubdiff_subset_limitingSubdiff _ _ hreg, ?_⟩
  rw [innerSL_apply_norm]
  have hnorm_sum : ‖ζ‖ ≤ ∑ i : Fin (m + 1), ‖ζ.ofLp i‖ := by
    have hsq : ‖ζ‖ ^ 2 ≤ (∑ i : Fin (m + 1), ‖ζ.ofLp i‖) ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun i _ ↦ norm_nonneg _
    exact le_of_sq_le_sq hsq (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcomp (i : Fin (m + 1)) : ‖ζ.ofLp i‖ ≤ (c i + LH) * ‖x' - x‖ := by
    have hi_le : ‖x'.ofLp i - x.ofLp i‖ ≤ ‖x' - x‖ := by
      have hsq : ‖x'.ofLp i - x.ofLp i‖ ^ 2 ≤ ‖x' - x‖ ^ 2 := by
        rw [PiLp.norm_sq_eq_of_L2]
        exact Finset.single_le_sum (fun j _ ↦ sq_nonneg ‖x'.ofLp j - x.ofLp j‖) (Finset.mem_univ i)
      exact le_of_sq_le_sq hsq (norm_nonneg _)
    calc ‖ζ.ofLp i‖
        ≤ ‖c i • (x.ofLp i - x'.ofLp i)‖ +
            ‖(g x').ofLp i - (g (palmPrefix x x' i)).ofLp i‖ := norm_add_le _ _
      _ ≤ c i * ‖x'.ofLp i - x.ofLp i‖ + LH * ‖x' - palmPrefix x x' i‖ := by
          rw [norm_smul, Real.norm_of_nonneg (hc i).le, norm_sub_rev]
          exact add_le_add le_rfl (hLip i)
      _ ≤ c i * ‖x' - x‖ + LH * ‖x' - x‖ :=
          add_le_add (mul_le_mul_of_nonneg_left hi_le (hc i).le)
            (mul_le_mul_of_nonneg_left (norm_sub_palmPrefix_le x x' i) hLH)
      _ = (c i + LH) * ‖x' - x‖ := by ring
  calc ‖ζ‖ ≤ ∑ i : Fin (m + 1), ‖ζ.ofLp i‖ := hnorm_sum
    _ ≤ ∑ i : Fin (m + 1), (c i + LH) * ‖x' - x‖ := Finset.sum_le_sum fun i _ ↦ hcomp i
    _ = (∑ i : Fin (m + 1), (c i + LH)) * ‖x' - x‖ := (Finset.sum_mul ..).symm

/-- **Finite-competitor proximal comparison for PALM**: bounds `(palmObj H f x').toReal` against
any finite competitor `z` without continuity assumptions on `f i`. -/
@[convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate),
  folklore]
theorem palm_comparison_le {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c L : Fin (m + 1) → ℝ} {x x' z : PiLp 2 E}
    (hc : ∀ i, 0 < c i) (hf_bot : ∀ i u, f i u ≠ ⊥) (hz_fin : palmObj H f z ≠ ⊤)
    (hstep : IsPALMStep g f c x x')
    (hquad : ∀ i : Fin (m + 1),
      let p := palmPrefix x x' i
      H (blockUpdate p i (x'.ofLp i)) ≤
        H p + ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖x'.ofLp i - p.ofLp i‖ ^ 2) :
    (palmObj H f x').toReal ≤
      H x' + ∑ i : Fin (m + 1), (f i (z.ofLp i)).toReal +
        ∑ i : Fin (m + 1), ⟪(g (palmPrefix x x' i)).ofLp i, z.ofLp i - x'.ofLp i⟫_ℝ +
        ∑ i : Fin (m + 1), (c i / 2) * ‖z.ofLp i - x.ofLp i‖ ^ 2 :=
  by
  have _ := hquad
  have hx'_top : ∀ i, f i (x'.ofLp i) ≠ ⊤ := fun i ↦ (hstep i).1
  have hz_top := palm_components_ne_top hf_bot hz_fin
  have hblk (i : Fin (m + 1)) :
      (f i (x'.ofLp i)).toReal ≤
        (f i (z.ofLp i)).toReal + ⟪(g (palmPrefix x x' i)).ofLp i, z.ofLp i - x'.ofLp i⟫_ℝ +
          (c i / 2) * ‖z.ofLp i - x.ofLp i‖ ^ 2 := by
    have hprox := Prox.apply_le_model_of_mem_proximalPoints
      (f := fun z ↦ (f i z).toReal) (γ := (c i)⁻¹) (x := (palmPrefix x x' i).ofLp i)
      (y := x'.ofLp i) (z := z.ofLp i)
      (v := (g (palmPrefix x x' i)).ofLp i) (inv_pos.mpr (hc i)) le_rfl (hstep i) (hz_top i)
    rw [inv_inv, palmPrefix_self x x' i] at hprox
    exact hprox
  rw [palmObj_toReal hf_bot hx'_top]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hblk i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hsum
  linarith

/-- **`O(1/N)` best-iterate residual rate for PALM** without compactness or KL assumptions, on
arbitrary real Hilbert spaces `PiLp 2 E`. This differs from [bolte2014] Section 3.1 by deriving the
rate directly for multi-block extended-real objectives on arbitrary real Hilbert spaces. -/
@[convergence (problem := general) (algorithm := proximalAlternating) (mode := bestIterate)
    (rate := "O(1/N)"),
  cite bolte2014 "Section 3.1, O(1/N) squared-step rate" (relation := adapted)]
theorem palm_residual_rate {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c L : Fin (m + 1) → ℝ} {a lb : ℝ} {x : ℕ → PiLp 2 E} {N : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hc : ∀ i, 0 < c i) (hgap : ∀ i, a ≤ (c i - L i) / 2)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hx0 : palmObj H f (x 0) ≠ ⊤)
    (hlb : ∀ n, lb ≤ (palmObj H f (x n)).toReal)
    (hstep : ∀ n, IsPALMStep g f c (x n) (x (n + 1)))
    (hquad : ∀ n (i : Fin (m + 1)),
      let p := palmPrefix (x n) (x (n + 1)) i
      H (blockUpdate p i ((x (n + 1)).ofLp i)) ≤
        H p + ⟪(g p).ofLp i, (x (n + 1)).ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖(x (n + 1)).ofLp i - p.ofLp i‖ ^ 2) :
    ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤ ((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)) := by
  have hfin : ∀ n, palmObj H f (x n) ≠ ⊤ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih => exact (palm_sufficient_decrease hc hf_bot ih (hstep n) (hquad n)).1
  have hdec (n : ℕ) : a * ‖x (n + 1) - x n‖ ^ 2 ≤
      (palmObj H f (x n)).toReal - (palmObj H f (x (n + 1))).toReal := by
    have hs := (palm_sufficient_decrease hc hf_bot (hfin n) (hstep n) (hquad n)).2
    have hlo : a * ‖x (n + 1) - x n‖ ^ 2 ≤
        ∑ i : Fin (m + 1), ((c i - L i) / 2) * ‖(x (n + 1)).ofLp i - (x n).ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg _)
    exact hlo.trans hs
  have hsum : a * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      (palmObj H f (x 0)).toReal - lb := by
    rw [Finset.mul_sum]
    have htel (n : ℕ) : ∑ k ∈ Finset.range n,
        ((palmObj H f (x k)).toReal - (palmObj H f (x (k + 1))).toReal) =
        (palmObj H f (x 0)).toReal - (palmObj H f (x n)).toReal := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N,
            ((palmObj H f (x k)).toReal - (palmObj H f (x (k + 1))).toReal) :=
          Finset.sum_le_sum fun k _ ↦ hdec k
      _ = (palmObj H f (x 0)).toReal - (palmObj H f (x N)).toReal := htel N
      _ ≤ (palmObj H f (x 0)).toReal - lb := sub_le_sub_left (hlb N) _
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range N, ((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt ha
  have hcancel : a * ((N : ℝ) * (((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)))) =
      (palmObj H f (x 0)).toReal - lb := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [ha.ne', hNne]
  linarith

/-- **Global KL convergence of multi-block PALM** ([bolte2014], Theorem 1) on arbitrary real
Hilbert spaces `PiLp 2 E` (no finite dimensionality or convexity required).
This differs from [bolte2014] Theorem 1 by working on any finite number of blocks over arbitrary
real Hilbert spaces via the shared `subdiffKL_critical_convergence_of_compact_descent` engine. -/
@[main_result,
  convergence (problem := kurdykaLojasiewicz) (algorithm := proximalAlternating)
    (mode := lastIterate),
  cite bolte2014 "Theorem 1, global KL convergence of PALM" (relation := adapted)]
theorem palm_kl_convergence {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c L : Fin (m + 1) → ℝ} {a LH : ℝ} {K : Set (PiLp 2 E)}
    {x : ℕ → PiLp 2 E}
    (ha : 0 < a) (hLH : 0 ≤ LH) (hc : ∀ i, 0 < c i) (hgap : ∀ i, a ≤ (c i - L i) / 2)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hx0 : palmObj H f (x 0) ≠ ⊤)
    (hK : IsCompact K) (hxK : ∀ᶠ n in atTop, x n ∈ K)
    (hstep : ∀ n, IsPALMStep g f c (x n) (x (n + 1)))
    (hH : ∀ n, HasFDerivAt H (innerSL ℝ (g (x n))) (x n))
    (hquad : ∀ n (i : Fin (m + 1)),
      let p := palmPrefix (x n) (x (n + 1)) i
      H (blockUpdate p i ((x (n + 1)).ofLp i)) ≤
        H p + ⟪(g p).ofLp i, (x (n + 1)).ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖(x (n + 1)).ofLp i - p.ofLp i‖ ^ 2)
    (hLip : ∀ n (i : Fin (m + 1)),
      ‖(g (x (n + 1))).ofLp i - (g (palmPrefix (x n) (x (n + 1)) i)).ofLp i‖ ≤
        LH * ‖x (n + 1) - palmPrefix (x n) (x (n + 1)) i‖)
    (hseq : ∀ (z : PiLp 2 E) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j ↦ x (σ j + 1)) atTop (𝓝 z) →
      palmObj H f z ≠ ⊥ ∧ palmObj H f z ≠ ⊤ ∧
        Tendsto (fun j ↦ (palmObj H f (x (σ j + 1))).toReal) atTop (𝓝 (palmObj H f z).toReal))
    (hkl : ∀ z, (0 : StrongDual ℝ (PiLp 2 E)) ∈ limitingSubdiff (palmObj H f) z →
      HasLocalSubdiffKLAt (palmObj H f) z) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ trajectoryLimitSet atTop (fun n ↦ x (n + 1)),
        Tendsto x atTop (𝓝 z) ∧
        (0 : StrongDual ℝ (PiLp 2 E)) ∈ limitingSubdiff (palmObj H f) z ∧
        Tendsto (fun n ↦ (palmObj H f (x n)).toReal) atTop (𝓝 (palmObj H f z).toReal) := by
  have hfin : ∀ n, palmObj H f (x n) ≠ ⊤ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih => exact (palm_sufficient_decrease hc hf_bot ih (hstep n) (hquad n)).1
  have hdec (n : ℕ) :
      a * dist (x n) (x (n + 1)) ^ 2 ≤
        (palmObj H f (x n)).toReal - (palmObj H f (x (n + 1))).toReal := by
    have hs := (palm_sufficient_decrease hc hf_bot (hfin n) (hstep n) (hquad n)).2
    have hlo : a * ‖x (n + 1) - x n‖ ^ 2 ≤
        ∑ i : Fin (m + 1), ((c i - L i) / 2) * ‖(x (n + 1)).ofLp i - (x n).ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg _)
    have hdist : dist (x n) (x (n + 1)) = ‖x (n + 1) - x n‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist]
    exact hlo.trans hs
  let b : ℝ := ∑ i : Fin (m + 1), (c i + LH)
  have hb : 0 < b := Finset.sum_pos (fun i _ ↦ add_pos_of_pos_of_nonneg (hc i) hLH)
    ⟨0, Finset.mem_univ 0⟩
  choose ξ hξ_mem hξ_norm using fun n ↦
    palm_residual_le hc hLH hf_bot (hstep n) (hH (n + 1)) (hLip n)
  let u : ℕ → PiLp 2 E := fun n ↦ x (n + 1)
  have huK : ∀ᶠ n in atTop, u n ∈ K := (tendsto_add_atTop_nat 1).eventually hxK
  obtain ⟨⟨cLim, hcLim, hconst⟩, _, hsum_u, z, hz, hlim_u, hcrit⟩ :=
    subdiffKL_critical_convergence_of_compact_descent
      (φ := palmObj H f) (x := u) (ξ := ξ) hK huK ha hb hξ_mem
      (fun n ↦ hdec (n + 1))
      (fun n ↦ by
        have h := hξ_norm (n + 1)
        change ‖ξ (n + 1)‖ ≤ b * ‖x (n + 2) - x (n + 1)‖ at h
        rwa [← dist_eq_norm, dist_comm] at h)
      hseq hkl
  have hlim : Tendsto x atTop (𝓝 z) := (tendsto_add_atTop_iff_nat 1).mp hlim_u
  have hsum : Summable (fun n ↦ dist (x n) (x (n + 1))) := (summable_nat_add_iff 1).mp hsum_u
  have hcEq : cLim = (palmObj H f z).toReal := by rw [hconst z hz, EReal.toReal_coe]
  refine ⟨hsum, z, hz, hlim, hcrit, ?_⟩
  rw [← hcEq]
  exact (tendsto_add_atTop_iff_nat 1).mp hcLim

/-- **KL exponent rate trichotomy for multi-block PALM** ([bolte2014], Theorem 1 & Section 3)
on arbitrary real Hilbert spaces `PiLp 2 E`: finite termination at `θ = 0`, geometric distance
decay for `θ ∈ (0, 1/2]`, and polynomial `O(n^{-(1-θ)/(2θ-1)})` decay for `θ ∈ (1/2, 1)`.
This differs from [bolte2014] by delegating directly to
`subdiffKL_critical_rate_trichotomy_of_local_compact` on arbitrary real Hilbert spaces. -/
@[main_result,
  convergence (problem := kurdykaLojasiewicz) (algorithm := proximalAlternating)
    (mode := lastIterate),
  cite bolte2014 "Theorem 1, PALM KL exponent convergence rates" (relation := adapted)]
theorem palm_kl_rate_trichotomy {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c L : Fin (m + 1) → ℝ} {a LH θ : ℝ} {K : Set (PiLp 2 E)}
    {x : ℕ → PiLp 2 E}
    (ha : 0 < a) (hLH : 0 ≤ LH) (hc : ∀ i, 0 < c i) (hgap : ∀ i, a ≤ (c i - L i) / 2)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hx0 : palmObj H f (x 0) ≠ ⊤)
    (hK : IsCompact K) (hxK : ∀ᶠ n in atTop, x n ∈ K)
    (hstep : ∀ n, IsPALMStep g f c (x n) (x (n + 1)))
    (hH : ∀ n, HasFDerivAt H (innerSL ℝ (g (x n))) (x n))
    (hquad : ∀ n (i : Fin (m + 1)),
      let p := palmPrefix (x n) (x (n + 1)) i
      H (blockUpdate p i ((x (n + 1)).ofLp i)) ≤
        H p + ⟪(g p).ofLp i, (x (n + 1)).ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖(x (n + 1)).ofLp i - p.ofLp i‖ ^ 2)
    (hLip : ∀ n (i : Fin (m + 1)),
      ‖(g (x (n + 1))).ofLp i - (g (palmPrefix (x n) (x (n + 1)) i)).ofLp i‖ ≤
        LH * ‖x (n + 1) - palmPrefix (x n) (x (n + 1)) i‖)
    (hseq : ∀ (z : PiLp 2 E) (σ : ℕ → ℕ), StrictMono σ →
      Tendsto (fun j ↦ x (σ j + 1)) atTop (𝓝 z) →
      palmObj H f z ≠ ⊥ ∧ palmObj H f z ≠ ⊤ ∧
        Tendsto (fun j ↦ (palmObj H f (x (σ j + 1))).toReal) atTop (𝓝 (palmObj H f z).toReal))
    (hθ : θ ∈ Set.Ico 0 1)
    (hpower : ∀ z, (0 : StrongDual ℝ (PiLp 2 E)) ∈ limitingSubdiff (palmObj H f) z →
      ∃ U ∈ 𝓝 z, ∃ η A, 0 < A ∧
        SatisfiesSubdiffKLOn (palmObj H f) U (palmObj H f z).toReal η (lojasiewiczProfile A θ)) :
    Summable (fun n ↦ dist (x n) (x (n + 1))) ∧
      ∃ z ∈ trajectoryLimitSet atTop (fun n ↦ x (n + 1)),
        Tendsto x atTop (𝓝 z) ∧
        (0 : StrongDual ℝ (PiLp 2 E)) ∈ limitingSubdiff (palmObj H f) z ∧
        (θ = 0 → ∃ N, ∀ n, x (N + n) = z) ∧
        (θ ∈ Set.Ioc 0 (1 / 2) → ∃ q ∈ Set.Ioo (0 : ℝ) 1, ∃ M > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ M * q ^ n) ∧
        (θ ∈ Set.Ioo (1 / 2) 1 → ∃ M > (0 : ℝ), ∃ N,
          ∀ n, dist (x (N + n)) z ≤ M * ((n : ℝ) + 1) ^ (-((1 - θ) / (2 * θ - 1)))) := by
  have hlocal : ∀ z, (0 : StrongDual ℝ (PiLp 2 E)) ∈ limitingSubdiff (palmObj H f) z →
      HasLocalSubdiffKLAt (palmObj H f) z := fun z hz ↦ by
    obtain ⟨U, hU, η, A, _, hkl⟩ := hpower z hz
    exact ⟨ne_bot_of_mem_limitingSubdiff hz, ne_top_of_mem_limitingSubdiff hz,
      U, hU, η, lojasiewiczProfile A θ, hkl⟩
  obtain ⟨hsum, z, hz, hlim, hcrit, hcost⟩ := palm_kl_convergence ha hLH hc hgap hf_bot hx0
    hK hxK hstep hH hquad hLip hseq hlocal
  have hfin : ∀ n, palmObj H f (x n) ≠ ⊤ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih => exact (palm_sufficient_decrease hc hf_bot ih (hstep n) (hquad n)).1
  let b : ℝ := ∑ i : Fin (m + 1), (c i + LH)
  have hb : 0 < b := Finset.sum_pos (fun i _ ↦ add_pos_of_pos_of_nonneg (hc i) hLH)
    ⟨0, Finset.mem_univ 0⟩
  choose ξ hξ_mem hξ_norm using fun n ↦
    palm_residual_le hc hLH hf_bot (hstep n) (hH (n + 1)) (hLip n)
  let cVal : ℝ := (palmObj H f z).toReal
  have hdec (n : ℕ) :
      a * dist (x n) (x (n + 1)) ^ 2 ≤
        (palmObj H f (x n)).toReal - (palmObj H f (x (n + 1))).toReal := by
    have hs := (palm_sufficient_decrease hc hf_bot (hfin n) (hstep n) (hquad n)).2
    have hlo : a * ‖x (n + 1) - x n‖ ^ 2 ≤
        ∑ i : Fin (m + 1), ((c i - L i) / 2) * ‖(x (n + 1)).ofLp i - (x n).ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg _)
    have hdist : dist (x n) (x (n + 1)) = ‖x (n + 1) - x n‖ := by rw [dist_comm, dist_eq_norm]
    rw [hdist]
    exact hlo.trans hs
  have hanti : Antitone (fun n ↦ (palmObj H f (x n)).toReal) := antitone_nat_of_succ_le fun n ↦
    sub_nonneg.mp ((mul_nonneg ha.le (sq_nonneg _)).trans (hdec n))
  let Eseq : ℕ → ℝ := fun n ↦ (palmObj H f (x n)).toReal - cVal
  have hE0 : ∀ n, 0 ≤ Eseq n := fun n ↦ sub_nonneg.mpr (le_of_tendsto hcost
    ((eventually_ge_atTop n).mono fun _ hk ↦ hanti hk))
  have hElim : Tendsto Eseq atTop (𝓝 0) := by
    simpa only [Eseq, cVal, sub_self] using hcost.sub_const cVal
  obtain ⟨U, hU, η, A, hA, hKL⟩ := hpower z hcrit
  have htail : ∀ᶠ n in atTop, Eseq (n + 1) < η ∧
      (0 < Eseq (n + 1) → 1 ≤ deriv (lojasiewiczProfile A θ) (Eseq (n + 1)) * ‖ξ n‖) := by
    have hnear := (hlim.comp (tendsto_add_atTop_nat 1)).eventually hU
    have hval := (hcost.comp (tendsto_add_atTop_nat 1)).eventually
      (eventually_lt_nhds (lt_add_of_pos_right cVal hKL.1.eta_pos))
    filter_upwards [hnear, hval] with n hn hv
    change x (n + 1) ∈ U at hn
    change (palmObj H f (x (n + 1))).toReal < cVal + η at hv
    refine ⟨by dsimp [Eseq]; linarith, fun hp ↦ ?_⟩
    exact hKL.2 (x (n + 1)) hn (palmObj_ne_bot hf_bot _) (hfin (n + 1))
      ⟨by dsimp [Eseq] at hp; linarith, hv⟩ (ξ n) (hξ_mem n)
  let slope : ℕ → ℝ := fun n ↦ match n with | 0 => 0 | k + 1 => ‖ξ k‖
  have hrates := kurdykaLojasiewicz_rate_trichotomy (x := x) (z := z) (E := Eseq) (slope := slope)
    ha hb hA hθ hE0 hElim (fun n ↦ by simpa only [Eseq, sub_sub_sub_cancel_right] using hdec n)
    (fun n ↦ by
      have h := hξ_norm n
      change ‖ξ n‖ ≤ b * ‖x (n + 1) - x n‖ at h
      rwa [← dist_eq_norm, dist_comm] at h) hlim
    (htail.mono fun n hn ↦ ⟨hn.1, fun hp ↦ by simpa only [slope] using hn.2 hp⟩)
  exact ⟨hsum, z, hz, hlim, hcrit, hrates⟩

/-- **Inertial PALM (iPALM) Lyapunov descent** ([pock2016], Lemma 3.1) on arbitrary real Hilbert
spaces `PiLp 2 E`. For `Ψ(x, xPrev) := (palmObj H f x).toReal + ∑ i, (δ i / 2) * ‖x_i - xPrev_i‖²`
with `δ i ≥ c i * |β i| / 2`, every sweep satisfies:
`∑ i, ((c i - L i - c i * |β i|) / 2 - δ i / 2) ... ≤ Ψ(x, xPrev) - Ψ(x', x)`.
More sharply, `∑ i, (c i / 2 - L i / 2 - c i * |β i| / 2) * ‖x'_i - x_i‖² + ...` gives the
exact Pock–Sabach descent condition when `c i > L i + 2 * c i * |β i|`.
This differs from [pock2016] Lemma 3.1 by working on any finite number of blocks over arbitrary
real Hilbert spaces without finite dimensionality. -/
@[main_result,
  convergence (problem := general) (algorithm := proximalAlternating) (mode := lastIterate),
  cite pock2016 "Lemma 3.1, iPALM Lyapunov decrease" (relation := adapted)]
theorem ipalm_lyapunov_descent {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c β L : Fin (m + 1) → ℝ} {xPrev x x' : PiLp 2 E}
    (hc : ∀ i, 0 < c i) (hf_bot : ∀ i u, f i u ≠ ⊥) (hx_fin : palmObj H f x ≠ ⊤)
    (hstep : IsIPALMStep g f c β xPrev x x')
    (hquad : ∀ i : Fin (m + 1),
      let p := palmPrefix x x' i
      H (blockUpdate p i (x'.ofLp i)) ≤
        H p + ⟪(g p).ofLp i, x'.ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖x'.ofLp i - p.ofLp i‖ ^ 2) :
    palmObj H f x' ≠ ⊤ ∧
      let lyap (u v : PiLp 2 E) :=
        (palmObj H f u).toReal +
          ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖u.ofLp i - v.ofLp i‖ ^ 2
      ∑ i : Fin (m + 1), ((c i - L i - 2 * c i * |β i|) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2 ≤
        lyap x xPrev - lyap x' x := by
  have hx_top := palm_components_ne_top hf_bot hx_fin
  have hx'_top : ∀ i, f i (x'.ofLp i) ≠ ⊤ := fun i ↦ (hstep i).1
  have hfin' : palmObj H f x' ≠ ⊤ := palmObj_ne_top hx'_top
  refine ⟨hfin', ?_⟩
  have hblk (i : Fin (m + 1)) :
      ((c i - L i - 2 * c i * |β i|) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2 ≤
        (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) +
          ((f i (x.ofLp i)).toReal - (f i (x'.ofLp i)).toReal) +
          ((c i * |β i| / 2) * ‖x.ofLp i - xPrev.ofLp i‖ ^ 2 -
            (c i * |β i| / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2) := by
    let p := palmPrefix x x' i
    have hpx : p.ofLp i = x.ofLp i := palmPrefix_self x x' i
    let y : E i := x.ofLp i + β i • (x.ofLp i - xPrev.ofLp i)
    have hstep_i : x'.ofLp i ∈ proximalPoints (c i)⁻¹ (fun z ↦ (f i z).toReal) {z | f i z ≠ ⊤}
        (y - (c i)⁻¹ • (g p).ofLp i) := by
      have hi := hstep i
      change x'.ofLp i ∈ proximalPoints (c i)⁻¹ (fun z ↦ (f i z).toReal) {z | f i z ≠ ⊤}
        (p.ofLp i + β i • (x.ofLp i - xPrev.ofLp i) - (c i)⁻¹ • (g p).ofLp i) at hi
      rwa [hpx] at hi
    have hstep_cmp := hstep_i.2 (hx_top i)
    change proximalObjective (c i)⁻¹ (fun z ↦ (f i z).toReal)
        (y - (c i)⁻¹ • (g p).ofLp i) (x'.ofLp i) ≤
      proximalObjective (c i)⁻¹ (fun z ↦ (f i z).toReal)
        (y - (c i)⁻¹ • (g p).ofLp i) (x.ofLp i) at hstep_cmp
    have hprox : (f i (x'.ofLp i)).toReal +
        (c i / 2) * (‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2) ≤
        (f i (x.ofLp i)).toReal + ⟪(g p).ofLp i, x.ofLp i - x'.ofLp i⟫_ℝ := by
      dsimp only [proximalObjective] at hstep_cmp
      rw [inv_inv] at hstep_cmp
      have h1 : x'.ofLp i - (y - (c i)⁻¹ • (g p).ofLp i) =
          (x'.ofLp i - y) + (c i)⁻¹ • (g p).ofLp i := by abel
      have h2 : x.ofLp i - (y - (c i)⁻¹ • (g p).ofLp i) =
          (x.ofLp i - y) + (c i)⁻¹ • (g p).ofLp i := by abel
      have hex : (c i / 2) * (‖x'.ofLp i - (y - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2 -
            ‖x.ofLp i - (y - (c i)⁻¹ • (g p).ofLp i)‖ ^ 2) =
          (c i / 2) * (‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2) +
            ⟪(g p).ofLp i, x'.ofLp i - x.ofLp i⟫_ℝ := by
        rw [h1, h2, norm_add_sq_real, norm_add_sq_real, real_inner_smul_right,
          real_inner_smul_right]
        have hip : ⟪x'.ofLp i - y, (g p).ofLp i⟫_ℝ - ⟪x.ofLp i - y, (g p).ofLp i⟫_ℝ =
            ⟪(g p).ofLp i, x'.ofLp i - x.ofLp i⟫_ℝ := by
          rw [← inner_sub_left, real_inner_comm]; congr 1; abel
        have hci_ne : c i ≠ 0 := (hc i).ne'
        calc (c i / 2) * ((‖x'.ofLp i - y‖ ^ 2 + 2 * ((c i)⁻¹ * ⟪x'.ofLp i - y, (g p).ofLp i⟫_ℝ) +
                ‖(c i)⁻¹ • (g p).ofLp i‖ ^ 2) -
              (‖x.ofLp i - y‖ ^ 2 + 2 * ((c i)⁻¹ * ⟪x.ofLp i - y, (g p).ofLp i⟫_ℝ) +
                ‖(c i)⁻¹ • (g p).ofLp i‖ ^ 2))
            = (c i / 2) * (‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2) +
                (c i * (c i)⁻¹) * (⟪x'.ofLp i - y, (g p).ofLp i⟫_ℝ -
                  ⟪x.ofLp i - y, (g p).ofLp i⟫_ℝ) := by ring
          _ = (c i / 2) * (‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2) +
                ⟪(g p).ofLp i, x'.ofLp i - x.ofLp i⟫_ℝ := by
              rw [mul_inv_cancel₀ hci_ne, one_mul, hip]
      have hip_rev : ⟪(g p).ofLp i, x.ofLp i - x'.ofLp i⟫_ℝ =
          -⟪(g p).ofLp i, x'.ofLp i - x.ofLp i⟫_ℝ := by
        rw [← inner_neg_right]; congr 1; abel
      linarith
    have _ : ‖x.ofLp i - y‖ ^ 2 = (β i) ^ 2 * ‖x.ofLp i - xPrev.ofLp i‖ ^ 2 := by
      have : x.ofLp i - y = -(β i • (x.ofLp i - xPrev.ofLp i)) := by dsimp [y]; abel
      rw [this, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hq := hquad i
    dsimp only at hq
    rw [← palmPrefix_succ_eq_blockUpdate x x' i, hpx] at hq
    -- Expand `‖x' - y‖² - ‖x - y‖² = ‖x' - x‖² - 2 β ⟪x' - x, x - xPrev⟫`.
    have hexp : ‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2 =
        ‖x'.ofLp i - x.ofLp i‖ ^ 2 - 2 * β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ :=
      by
      have hsub : x'.ofLp i - y = (x'.ofLp i - x.ofLp i) - β i • (x.ofLp i - xPrev.ofLp i) := by
        dsimp [y]; abel
      have hsub0 : x.ofLp i - y = -(β i • (x.ofLp i - xPrev.ofLp i)) := by dsimp [y]; abel
      rw [hsub, hsub0, norm_sub_sq_real, norm_neg, real_inner_smul_right]
      ring
    have hcs : β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ ≤
        |β i| * (‖x'.ofLp i - x.ofLp i‖ * ‖x.ofLp i - xPrev.ofLp i‖) := by
      calc β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ
          ≤ |β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ| := le_abs_self _
        _ = |β i| * |⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ| := abs_mul _ _
        _ ≤ |β i| * (‖x'.ofLp i - x.ofLp i‖ * ‖x.ofLp i - xPrev.ofLp i‖) :=
            mul_le_mul_of_nonneg_left (abs_real_inner_le_norm _ _) (abs_nonneg _)
    have ham : 2 * (‖x'.ofLp i - x.ofLp i‖ * ‖x.ofLp i - xPrev.ofLp i‖) ≤
        ‖x'.ofLp i - x.ofLp i‖ ^ 2 + ‖x.ofLp i - xPrev.ofLp i‖ ^ 2 := by
      nlinarith [sq_nonneg (‖x'.ofLp i - x.ofLp i‖ - ‖x.ofLp i - xPrev.ofLp i‖)]
    have hcross : 2 * β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ ≤
        |β i| * (‖x'.ofLp i - x.ofLp i‖ ^ 2 + ‖x.ofLp i - xPrev.ofLp i‖ ^ 2) := by
      calc 2 * β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ
          = 2 * (β i * ⟪x'.ofLp i - x.ofLp i, x.ofLp i - xPrev.ofLp i⟫_ℝ) := by ring
        _ ≤ 2 * (|β i| * (‖x'.ofLp i - x.ofLp i‖ * ‖x.ofLp i - xPrev.ofLp i‖)) := by linarith
        _ = |β i| * (2 * (‖x'.ofLp i - x.ofLp i‖ * ‖x.ofLp i - xPrev.ofLp i‖)) := by ring
        _ ≤ |β i| * (‖x'.ofLp i - x.ofLp i‖ ^ 2 + ‖x.ofLp i - xPrev.ofLp i‖ ^ 2) :=
            mul_le_mul_of_nonneg_left ham (abs_nonneg _)
    have hnorm_lb : (c i / 2) * (‖x'.ofLp i - x.ofLp i‖ ^ 2 -
        |β i| * (‖x'.ofLp i - x.ofLp i‖ ^ 2 + ‖x.ofLp i - xPrev.ofLp i‖ ^ 2)) ≤
        (c i / 2) * (‖x'.ofLp i - y‖ ^ 2 - ‖x.ofLp i - y‖ ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hexp, hcross]) (half_pos (hc i)).le
    have hip_rev : ⟪(g p).ofLp i, x.ofLp i - x'.ofLp i⟫_ℝ =
        -⟪(g p).ofLp i, x'.ofLp i - x.ofLp i⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    linarith [hprox, hq, hnorm_lb, hip_rev]
  have hH_tel : ∑ i : Fin (m + 1), (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) =
      H x - H x' := by
    have ht := Fin.sum_univ_eq_sum_range
      (fun k : ℕ ↦ H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) (m + 1)
    change ∑ i : Fin (m + 1), (H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) =
      ∑ k ∈ Finset.range (m + 1), (H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) at ht
    rw [ht]
    have htel (n : ℕ) :
        ∑ k ∈ Finset.range n, (H (palmPrefix x x' k) - H (palmPrefix x x' (k + 1))) =
          H (palmPrefix x x' 0) - H (palmPrefix x x' n) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    rw [htel (m + 1), palmPrefix_zero, palmPrefix_last]
  dsimp only
  calc ∑ i : Fin (m + 1), ((c i - L i - 2 * c i * |β i|) / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2
      ≤ ∑ i : Fin (m + 1),
          ((H (palmPrefix x x' i) - H (palmPrefix x x' (i + 1))) +
            ((f i (x.ofLp i)).toReal - (f i (x'.ofLp i)).toReal) +
            ((c i * |β i| / 2) * ‖x.ofLp i - xPrev.ofLp i‖ ^ 2 -
              (c i * |β i| / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hblk i
    _ = ((H x - H x') +
          (∑ i : Fin (m + 1), (f i (x.ofLp i)).toReal -
            ∑ i : Fin (m + 1), (f i (x'.ofLp i)).toReal)) +
          (∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖x.ofLp i - xPrev.ofLp i‖ ^ 2 -
            ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hH_tel, Finset.sum_sub_distrib,
          Finset.sum_sub_distrib]
    _ = ((palmObj H f x).toReal +
          ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖x.ofLp i - xPrev.ofLp i‖ ^ 2) -
        ((palmObj H f x').toReal +
          ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖x'.ofLp i - x.ofLp i‖ ^ 2) := by
        rw [palmObj_toReal hf_bot hx_top, palmObj_toReal hf_bot hx'_top]; ring

/-- **`O(1/N)` best-iterate squared-step rate for iPALM** ([pock2016]) on arbitrary real Hilbert
spaces `PiLp 2 E`. This differs from [pock2016] Section 3 by proving the bound for multi-block
extended-real objectives on arbitrary real Hilbert spaces. -/
@[convergence (problem := general) (algorithm := proximalAlternating) (mode := bestIterate)
    (rate := "O(1/N)"),
  cite pock2016 "Section 3, iPALM squared-step rate" (relation := adapted)]
theorem ipalm_residual_rate {H : PiLp 2 E → ℝ} {g : PiLp 2 E → PiLp 2 E}
    {f : ∀ i, E i → EReal} {c β L : Fin (m + 1) → ℝ} {a lb : ℝ} {x : ℕ → PiLp 2 E} {N : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hc : ∀ i, 0 < c i)
    (hgap : ∀ i, a ≤ (c i - L i - 2 * c i * |β i|) / 2)
    (hf_bot : ∀ i u, f i u ≠ ⊥) (hx0 : palmObj H f (x 0) ≠ ⊤)
    (hlb : ∀ n, lb ≤ (palmObj H f (x n)).toReal)
    (hstep : ∀ n, IsIPALMStep g f c β (match n with | 0 => x 0 | k + 1 => x k) (x n) (x (n + 1)))
    (hquad : ∀ n (i : Fin (m + 1)),
      let p := palmPrefix (x n) (x (n + 1)) i
      H (blockUpdate p i ((x (n + 1)).ofLp i)) ≤
        H p + ⟪(g p).ofLp i, (x (n + 1)).ofLp i - p.ofLp i⟫_ℝ +
          (L i / 2) * ‖(x (n + 1)).ofLp i - p.ofLp i‖ ^ 2) :
    ∃ k < N, ‖x (k + 1) - x k‖ ^ 2 ≤ ((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)) := by
  let xPrev : ℕ → PiLp 2 E := fun n ↦ match n with | 0 => x 0 | k + 1 => x k
  let lyap : ℕ → ℝ := fun n ↦
    (palmObj H f (x n)).toReal +
      ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖(x n).ofLp i - (xPrev n).ofLp i‖ ^ 2
  have hfin : ∀ n, palmObj H f (x n) ≠ ⊤ := fun n ↦ by
    induction n with
    | zero => exact hx0
    | succ n ih => exact (ipalm_lyapunov_descent hc hf_bot ih (hstep n) (hquad n)).1
  have hdec (n : ℕ) : a * ‖x (n + 1) - x n‖ ^ 2 ≤ lyap n - lyap (n + 1) := by
    have hs := (ipalm_lyapunov_descent hc hf_bot (hfin n) (hstep n) (hquad n)).2
    have hlo : a * ‖x (n + 1) - x n‖ ^ 2 ≤
        ∑ i : Fin (m + 1),
          ((c i - L i - 2 * c i * |β i|) / 2) * ‖(x (n + 1)).ofLp i - (x n).ofLp i‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hgap i) (sq_nonneg _)
    exact hlo.trans hs
  have hlyap0 : lyap 0 = (palmObj H f (x 0)).toReal := by simp [lyap, xPrev]
  have hlyapN : lb ≤ lyap N := by
    have hnn : 0 ≤ ∑ i : Fin (m + 1), (c i * |β i| / 2) * ‖(x N).ofLp i - (xPrev N).ofLp i‖ ^ 2 :=
      Finset.sum_nonneg fun i _ ↦ by
        exact mul_nonneg (div_nonneg (mul_nonneg (hc i).le (abs_nonneg _)) two_pos.le) (sq_nonneg _)
    linarith [hlb N]
  have hsum : a * ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 ≤
      (palmObj H f (x 0)).toReal - lb := by
    rw [Finset.mul_sum]
    have htel (n : ℕ) : ∑ k ∈ Finset.range n, (lyap k - lyap (k + 1)) = lyap 0 - lyap n := by
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    calc ∑ k ∈ Finset.range N, a * ‖x (k + 1) - x k‖ ^ 2
        ≤ ∑ k ∈ Finset.range N, (lyap k - lyap (k + 1)) := Finset.sum_le_sum fun k _ ↦ hdec k
      _ = lyap 0 - lyap N := htel N
      _ ≤ (palmObj H f (x 0)).toReal - lb := by linarith
  by_contra hno
  push Not at hno
  have hgt : ∑ _ ∈ Finset.range N, ((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)) <
      ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hN⟩ fun k hk ↦
      hno k (Finset.mem_range.mp hk)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have hmul := mul_lt_mul_of_pos_left hgt ha
  have hcancel : a * ((N : ℝ) * (((palmObj H f (x 0)).toReal - lb) / (a * (N : ℝ)))) =
      (palmObj H f (x 0)).toReal - lb := by
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
    field_simp [ha.ne', hNne]
  linarith

end PALMCore

end OptimizationDynamics
