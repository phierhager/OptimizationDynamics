/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Convex.Cone.Dual
public import Mathlib.Analysis.Normed.Algebra.GelfandFormula
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative
public import OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import OptimizationDynamics.Meta.Provenance

/-!
# Krein–Rutman Theorems (Weak and Strong) for Compact Positive Operators

Formalizes the Banach-space Krein–Rutman theory (Krein–Rutman 1948, Bonsall 1958, Jentzsch 1912)
for an arbitrary real Banach space `E` and an arbitrary salient proper (closed, convex, pointed)
cone `K : ProperCone ℝ E`, reusing Mathlib's `ProperCone`, `ProperCone.hyperplane_separation_point`,
`spectrum.gelfand_formula`, `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`, and
`RieszSchauderFredholm` (`isCompactOperator_dualMap`, `finrank_ker_eq_finrank_ker_dual`):

1. **Dual Cone and Interior Domination**: `dualCone K`, `exists_dualCone_pos_of_ne_zero`,
   `salient_dualCone`, `dual_eigenvec_strictly_pos`.
2. **Spectral Radius and Positive Neumann Resolvent**: `opSpecRadius T`,
   `tendsto_pow_norm_rpow_inv` (Fekete's limit), `hasSum_neumann_resolvent`, `resolvent_mem_cone`,
   and `resolvent_anti_cone`.
3. **Weak Krein–Rutman Theorem (`krein_rutman_weak`)**: via an isometric complexification
   `Complexification E` with the Taylor norm `⨆ θ : ℝ, ‖cos θ • x - sin θ • y‖`, giving
   `‖(complexifyCLM T) ^ n‖ = ‖T ^ n‖` and
   `spectralRadius ℂ (complexifyCLM T) = ENNReal.ofReal (opSpecRadius T)`. Requires no normality
   assumption on `K`, and yields both a primal eigenvector `v ∈ K \ {0}` and a dual eigenvector
   `φ ∈ dualCone K \ {0}`.
4. **Strong Krein–Rutman Theorem (`krein_rutman_pos_radius`, `krein_rutman_strong`)**:
   positivity of `r := opSpecRadius T`, eigenvector `v ∈ interior (K : Set E)`, simplicity
   (`finrank ker (r • 1 - T) = 1`), strictly positive dual eigenvector with
   `finrank ker (r • 1 - T*) = 1` (via `finrank_ker_eq_finrank_ker_dual`), and uniqueness of
   the positive eigenpair up to positive scaling.

Note on citations: [brezis2011] and [evans2010] provide the Banach-space functional-analytic and
compact-operator spectral framework adapted here to positive operators on proper cones.
-/

@[expose] public section

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal NNReal

namespace OptimizationDynamics.Foundations.Analysis.Normed.KreinRutmanTheorem

open OptimizationDynamics.Foundations.Analysis.Normed.RieszSchauderFredholm

private lemma tendsto_inv_nat_add_one :
    Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).congr fun n ↦ by simp

/-! ### Section 1: Dual cone and interior geometry -/

section DualCone

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The topological dual cone `K* = {φ : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ φ x}` as a
`ProperCone ℝ (StrongDual ℝ E)`. -/
def dualCone (K : ProperCone ℝ E) : ProperCone ℝ (StrongDual ℝ E) where
  carrier := {φ : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ φ x}
  add_mem' hφ hψ x hx := add_nonneg (hφ x hx) (hψ x hx)
  zero_mem' _ _ := le_rfl
  smul_mem' c _ hφ x hx := mul_nonneg c.2 (hφ x hx)
  isClosed' := by
    have : {φ : StrongDual ℝ E | ∀ x ∈ K, 0 ≤ φ x} =
        ⋂ x ∈ (K : Set E), {φ : StrongDual ℝ E | 0 ≤ φ x} := by ext φ; simp
    rw [this]
    exact isClosed_biInter fun x _ ↦
      isClosed_Ici.preimage (ContinuousLinearMap.apply ℝ ℝ x).continuous

@[simp]
lemma mem_dualCone {K : ProperCone ℝ E} {φ : StrongDual ℝ E} :
    φ ∈ dualCone K ↔ ∀ x ∈ K, 0 ≤ φ x := .rfl

/-- For a salient proper cone `K` and any nonzero `x ∈ K`, there exists `φ ∈ dualCone K` with
`0 < φ x`. -/
lemma exists_dualCone_pos_of_ne_zero {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {x : E} (hx : x ∈ K) (hx0 : x ≠ 0) :
    ∃ φ ∈ dualCone K, 0 < φ x := by
  obtain ⟨φ, hφ_nn, hφ_neg⟩ := ProperCone.hyperplane_separation_point K (hsal x hx hx0)
  exact ⟨φ, hφ_nn, by simpa using hφ_neg⟩

/-- If `K` is a proper cone with nonempty interior, then `dualCone K` is salient. -/
lemma salient_dualCone {K : ProperCone ℝ E} (hsolid : (interior (K : Set E)).Nonempty) :
    ((dualCone K : ConvexCone ℝ (StrongDual ℝ E))).Salient := by
  intro φ hφ hφ0 hneg
  apply hφ0
  obtain ⟨u, hu⟩ := hsolid
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  ext x
  change φ x = 0
  have hzero : ∀ y ∈ K, φ y = 0 := fun y hy ↦
    le_antisymm (by simpa using hneg y hy) (hφ y hy)
  by_cases hx0 : x = 0
  · simp [hx0]
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  set t : ℝ := δ / (2 * ‖x‖)
  have ht_pos : 0 < t := by positivity
  have hmem : u + t • x ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos ht_pos]
    dsimp [t]; field_simp; linarith
  have h1 := hzero u (interior_subset hu)
  have h2 := hzero (u + t • x) hmem
  rw [map_add, map_smul, smul_eq_mul, h1, zero_add] at h2
  exact (mul_eq_zero.mp h2).resolve_left ht_pos.ne'

/-- If `closedBall u δ ⊆ K` (`δ > 0`), then `t • u - x ∈ K` whenever `‖x‖ ≤ δ * t` (`0 ≤ t`). -/
lemma smul_sub_mem_of_closedBall_subset {K : ProperCone ℝ E} {u x : E} {δ t : ℝ}
    (hδ : 0 < δ) (hball : closedBall u δ ⊆ (K : Set E)) (ht : 0 ≤ t) (hx : ‖x‖ ≤ δ * t) :
    t • u - x ∈ K := by
  rcases eq_or_lt_of_le ht with rfl | ht_pos
  · have hx0 : x = 0 := norm_le_zero_iff.mp (by simpa using hx)
    simp [hx0]
  · have hmem : u - t⁻¹ • x ∈ K := hball <| by
      rw [mem_closedBall, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos)]
      calc t⁻¹ * ‖x‖ ≤ t⁻¹ * (δ * t) := mul_le_mul_of_nonneg_left hx (inv_nonneg.mpr ht)
        _ = δ := by field_simp
    have hscaled := K.smul_mem hmem ht_pos.le
    have heq : t • (u - t⁻¹ • x) = t • u - x := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ ht_pos.ne', one_smul]
    rwa [heq] at hscaled

/-- If `closedBall u δ ⊆ K` (`δ > 0`), then `|φ x| ≤ δ⁻¹ * ‖x‖ * φ u` for every `φ ∈ dualCone K`
and every `x : E`. -/
lemma abs_apply_le_of_closedBall_subset {K : ProperCone ℝ E} {u : E} {δ : ℝ}
    (hδ : 0 < δ) (hball : closedBall u δ ⊆ (K : Set E))
    {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K) (x : E) :
    |φ x| ≤ δ⁻¹ * ‖x‖ * φ u := by
  set t : ℝ := δ⁻¹ * ‖x‖
  have ht : 0 ≤ t := by positivity
  have hnorm : ‖x‖ ≤ δ * t := by dsimp [t]; field_simp; rfl
  have h1 : 0 ≤ φ (t • u - x) := hφ _ (smul_sub_mem_of_closedBall_subset hδ hball ht hnorm)
  have h2 : 0 ≤ φ (t • u + x) := by
    have := hφ _ (smul_sub_mem_of_closedBall_subset hδ hball ht (x := -x) (by simpa using hnorm))
    simpa [sub_neg_eq_add] using this
  rw [map_sub, map_smul, smul_eq_mul] at h1
  rw [map_add, map_smul, smul_eq_mul] at h2
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In a nontrivial space with a salient cone `K`, `0 ∉ interior K`. -/
lemma zero_not_mem_interior_of_salient [Nontrivial E] {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) : (0 : E) ∉ interior (K : Set E) := by
  intro h0
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior 0 h0
  obtain ⟨y, hy0⟩ := exists_ne (0 : E)
  have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  set t : ℝ := δ / (2 * ‖y‖)
  have ht_pos : 0 < t := by positivity
  have hty_ne : t • y ≠ 0 := smul_ne_zero ht_pos.ne' hy0
  have hmem1 : t • y ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp [t]; field_simp; linarith
  have hmem2 : -(t • y) ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_zero_right, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht_pos]
    dsimp [t]; field_simp; linarith
  exact hsal (t • y) hmem1 hty_ne hmem2

/-- Positive scaling preserves membership in `interior (K : Set E)`. -/
lemma mem_interior_of_smul_mem_interior {K : ProperCone ℝ E} {r : ℝ} {x : E}
    (hr : 0 < r) (hx : r • x ∈ interior (K : Set E)) : x ∈ interior (K : Set E) := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior (r • x) hx
  refine mem_interior_iff_mem_nhds.mpr <|
    Metric.mem_nhds_iff.mpr ⟨δ / r, div_pos hδ_pos hr, fun y hy ↦ ?_⟩
  have hry : r • y ∈ K := interior_subset <| hball <| by
    rw [mem_ball, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
    rw [mem_ball, dist_eq_norm] at hy
    calc r * ‖y - x‖ < r * (δ / r) := mul_lt_mul_of_pos_left hy hr
      _ = δ := by field_simp
  have hscaled := K.smul_mem hry (inv_nonneg.mpr hr.le)
  rwa [smul_smul, inv_mul_cancel₀ hr.ne', one_smul] at hscaled

/-- If `z ∈ interior (K : Set E)`, then `z - ε • v ∈ K` for sufficiently small `ε > 0`. -/
lemma exists_pos_sub_smul_mem {K : ProperCone ℝ E} {z : E} (hz : z ∈ interior (K : Set E))
    (v : E) : ∃ ε : ℝ, 0 < ε ∧ z - ε • v ∈ K := by
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  by_cases hv : v = 0
  · exact ⟨1, zero_lt_one, by simpa [hv] using interior_subset hz⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  refine ⟨δ / (2 * ‖v‖), by positivity, interior_subset <| hball ?_⟩
  rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs,
    abs_of_pos (by positivity)]
  field_simp; linarith

/-- Any nonzero positive eigenvector of `clmDual T` for a strongly positive operator `T` is
strictly positive on `K \ {0}`. -/
lemma dual_eigenvec_strictly_pos {K : ProperCone ℝ E} {T : E →L[ℝ] E} {r : ℝ}
    (hr : 0 < r) (hstr : ∀ x ∈ K, x ≠ 0 → T x ∈ interior (K : Set E))
    {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K) (hφ0 : φ ≠ 0)
    (heig : clmDual T φ = r • φ) :
    ∀ x ∈ K, x ≠ 0 → 0 < φ x := by
  intro x hx hx0
  have hTx_int : T x ∈ interior (K : Set E) := hstr x hx hx0
  have hpick : ∃ y : E, 0 < φ y := by
    by_contra h
    push Not at h
    apply hφ0; ext y
    exact le_antisymm (h y) (by simpa using h (-y))
  obtain ⟨y, hy_pos⟩ := hpick
  obtain ⟨ε, hε_pos, hsub⟩ := exists_pos_sub_smul_mem hTx_int y
  have hge : ε * φ y ≤ φ (T x) := by
    have := hφ _ hsub
    rw [map_sub, map_smul, smul_eq_mul] at this
    linarith
  have hTeq : φ (T x) = r * φ x := by
    have := congrArg (fun ψ : StrongDual ℝ E ↦ ψ x) heig
    simpa [clmDual_apply] using this
  have hpos : 0 < r * φ x := lt_of_lt_of_le (mul_pos hε_pos hy_pos) (hge.trans_eq hTeq)
  exact pos_of_mul_pos_right hpos hr.le

end DualCone

/-! ### Section 2: Spectral radius and positive Neumann resolvent -/

section SpectralRadius

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Gelfand spectral radius of a bounded real linear operator `T : E →L[ℝ] E`. -/
def opSpecRadius (T : E →L[ℝ] E) : ℝ :=
  ⨅ n : ℕ, ‖T ^ (n + 1)‖ ^ ((n + 1 : ℝ)⁻¹)

omit [CompleteSpace E] in
lemma opSpecRadius_nonneg (T : E →L[ℝ] E) : 0 ≤ opSpecRadius T :=
  Real.iInf_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _

omit [CompleteSpace E] in
lemma opSpecRadius_bddBelow (T : E →L[ℝ] E) :
    BddBelow (range fun n : ℕ ↦ ‖T ^ (n + 1)‖ ^ ((n + 1 : ℝ)⁻¹)) :=
  ⟨0, by rintro _ ⟨_, rfl⟩; exact Real.rpow_nonneg (norm_nonneg _) _⟩

omit [CompleteSpace E] in
lemma opSpecRadius_le_pow_norm_inv (T : E →L[ℝ] E) (n : ℕ) :
    opSpecRadius T ≤ ‖T ^ (n + 1)‖ ^ ((n + 1 : ℝ)⁻¹) :=
  ciInf_le (opSpecRadius_bddBelow T) n

omit [CompleteSpace E] in
lemma opSpecRadius_le_norm (T : E →L[ℝ] E) : opSpecRadius T ≤ ‖T‖ := by
  simpa using opSpecRadius_le_pow_norm_inv T 0

omit [CompleteSpace E] in
private lemma norm_pow_le_pow_norm (T : E →L[ℝ] E) (m : ℕ) : ‖T ^ m‖ ≤ ‖T‖ ^ m := by
  induction m with
  | zero =>
    rw [pow_zero, pow_zero]
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
  | succ m ih =>
    rw [pow_succ, pow_succ]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ih (norm_nonneg _))

omit [CompleteSpace E] in
/-- Fekete's submultiplicative limit theorem for operator norms:
`‖T ^ (n + 1)‖ ^ (1 / (n + 1)) → opSpecRadius T`. -/
theorem tendsto_pow_norm_rpow_inv (T : E →L[ℝ] E) :
    Tendsto (fun n : ℕ ↦ ‖T ^ (n + 1)‖ ^ ((n + 1 : ℝ)⁻¹)) atTop (𝓝 (opSpecRadius T)) := by
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun n ↦ ha.trans_le (opSpecRadius_le_pow_norm_inv T n)
  · intro b hb
    obtain ⟨k, hk⟩ := exists_lt_of_ciInf_lt hb
    set p : ℕ := k + 1
    have hp_pos : 0 < p := Nat.succ_pos k
    have hp_rpos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_pos
    set c : ℝ := ‖T ^ p‖ ^ ((p : ℝ)⁻¹)
    have hc_pow : ‖T ^ p‖ = c ^ p := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _),
        inv_mul_cancel₀ hp_rpos.ne', Real.rpow_one]
    by_cases hzero : ‖T ^ p‖ = 0
    · filter_upwards [eventually_ge_atTop k] with n hn
      have hsub : n + 1 = p + (n + 1 - p) := by omega
      have hTm : ‖T ^ (n + 1)‖ = 0 := by
        refine le_antisymm ?_ (norm_nonneg _)
        rw [hsub, pow_add]
        calc ‖T ^ p * T ^ (n + 1 - p)‖
            ≤ ‖T ^ p‖ * ‖T ^ (n + 1 - p)‖ := ContinuousLinearMap.opNorm_comp_le _ _
          _ = 0 := by rw [hzero, zero_mul]
      rw [hTm, Real.zero_rpow (inv_ne_zero (by positivity))]
      exact lt_of_le_of_lt (opSpecRadius_nonneg T) hb
    · have hc_pos : 0 < c :=
        Real.rpow_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)) _
      set M : ℝ := max 1 (∑ r ∈ Finset.range p, ‖T‖ ^ r)
      have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hM_ge : ∀ r < p, ‖T‖ ^ r ≤ M := fun r hr ↦
        (Finset.single_le_sum (fun i _ ↦ pow_nonneg (norm_nonneg T) i)
          (Finset.mem_range.mpr hr)).trans (le_max_right _ _)
      have hbound : ∀ n : ℕ,
          ‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹) ≤
            c * (M * max 1 c⁻¹ ^ p) ^ (((n : ℝ) + 1)⁻¹) := by
        intro n
        set m : ℕ := n + 1
        have hm_cast : (m : ℝ) = (n : ℝ) + 1 := by simp [m]
        have hm_pos : (0 : ℝ) < m := by positivity
        set q : ℕ := m / p
        set r : ℕ := m % p
        have hdecomp : m = p * q + r := (Nat.div_add_mod m p).symm
        have hr_lt : r < p := Nat.mod_lt m hp_pos
        have hpow_le : ‖T ^ m‖ ≤ c ^ (p * q) * M := by
          rw [hdecomp, pow_add, pow_mul]
          calc ‖(T ^ p) ^ q * T ^ r‖
              ≤ ‖(T ^ p) ^ q‖ * ‖T ^ r‖ := ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖T ^ p‖ ^ q * M :=
                mul_le_mul (norm_pow_le_pow_norm (T ^ p) q)
                  ((norm_pow_le_pow_norm T r).trans (hM_ge r hr_lt))
                  (norm_nonneg _) (pow_nonneg (norm_nonneg _) q)
            _ = c ^ (p * q) * M := by rw [hc_pow, pow_mul]
        have hcpq : c ^ (p * q) ≤ c ^ m * max 1 c⁻¹ ^ p := by
          have h1 : c ^ (p * q) = c ^ m * (c⁻¹) ^ r := by
            rw [hdecomp, pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hc_pos.ne', one_pow,
              mul_one]
          rw [h1]
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc_pos.le m)
          calc (c⁻¹) ^ r ≤ max 1 c⁻¹ ^ r := pow_le_pow_left₀ (by positivity) (le_max_right _ _) r
            _ ≤ max 1 c⁻¹ ^ p := pow_le_pow_right₀ (le_max_left _ _) hr_lt.le
        have hTm_le : ‖T ^ m‖ ≤ c ^ m * (M * max 1 c⁻¹ ^ p) := by
          calc ‖T ^ m‖ ≤ c ^ (p * q) * M := hpow_le
            _ ≤ (c ^ m * max 1 c⁻¹ ^ p) * M := mul_le_mul_of_nonneg_right hcpq hM_pos.le
            _ = c ^ m * (M * max 1 c⁻¹ ^ p) := by ring
        rw [← hm_cast]
        calc ‖T ^ m‖ ^ ((m : ℝ)⁻¹)
            ≤ (c ^ m * (M * max 1 c⁻¹ ^ p)) ^ ((m : ℝ)⁻¹) :=
              Real.rpow_le_rpow (norm_nonneg _) hTm_le (by positivity)
          _ = (c ^ m) ^ ((m : ℝ)⁻¹) * (M * max 1 c⁻¹ ^ p) ^ ((m : ℝ)⁻¹) :=
              Real.mul_rpow (pow_nonneg hc_pos.le m) (by positivity)
          _ = c * (M * max 1 c⁻¹ ^ p) ^ ((m : ℝ)⁻¹) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul hc_pos.le,
                mul_inv_cancel₀ hm_pos.ne', Real.rpow_one]
      have hK_pos : 0 < M * max 1 c⁻¹ ^ p := by positivity
      have hlim : Tendsto (fun n : ℕ ↦ c * (M * max 1 c⁻¹ ^ p) ^ (((n : ℝ) + 1)⁻¹))
          atTop (𝓝 c) := by
        simpa [Function.comp_def, Real.rpow_zero] using tendsto_const_nhds.mul
          (((Real.continuous_const_rpow hK_pos.ne').tendsto 0).comp tendsto_inv_nat_add_one)
      have hk' : c < b := by
        dsimp only [c, p]
        rwa [← show (k : ℝ) + 1 = ((k + 1 : ℕ) : ℝ) by push_cast; rfl]
      filter_upwards [hlim.eventually (gt_mem_nhds hk')] with n hn
      exact (hbound n).trans_lt hn

omit [CompleteSpace E] in
/-- The Neumann series `∑' n, (lam ^ (n + 1))⁻¹ • T ^ n` converges absolutely whenever
`opSpecRadius T < lam`. -/
lemma summable_neumann [CompleteSpace E] {T : E →L[ℝ] E} {lam : ℝ}
    (hlam : opSpecRadius T < lam) :
    Summable (fun n : ℕ ↦ (lam ^ (n + 1))⁻¹ • T ^ n) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (opSpecRadius_nonneg T) hlam
  set q : ℝ := (opSpecRadius T + lam) / 2
  have hq_gt : opSpecRadius T < q := by dsimp [q]; linarith
  have hq_lt : q < lam := by dsimp [q]; linarith
  have hq_pos : 0 < q := lt_of_le_of_lt (opSpecRadius_nonneg T) hq_gt
  have hev : ∀ᶠ n : ℕ in atTop, ‖T ^ (n + 1)‖ ^ ((n + 1 : ℝ)⁻¹) < q :=
    (tendsto_pow_norm_rpow_inv T).eventually (gt_mem_nhds hq_gt)
  rw [eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  have hterm : ∀ n : ℕ, N + 1 ≤ n → ‖(lam ^ (n + 1))⁻¹ • T ^ n‖ ≤ q⁻¹ * (q / lam) ^ n := by
    intro n hn
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hlt := hN m (by omega)
    have hm_rpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hpow : ‖T ^ (m + 1)‖ ≤ q ^ (m + 1) := by
      have h1 := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) hlt.le hm_rpos.le
      rw [← Real.rpow_mul (norm_nonneg _), inv_mul_cancel₀ hm_rpos.ne', Real.rpow_one] at h1
      rw [show (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) by push_cast; rfl, Real.rpow_natCast] at h1
      exact h1
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (pow_pos hlam_pos _))]
    calc (lam ^ (m + 2))⁻¹ * ‖T ^ (m + 1)‖
        ≤ (lam ^ (m + 2))⁻¹ * q ^ (m + 1) :=
          mul_le_mul_of_nonneg_left hpow (inv_nonneg.mpr (pow_nonneg hlam_pos.le _))
      _ = lam⁻¹ * (q / lam) ^ (m + 1) := by
          rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ, mul_inv,
            mul_comm ((lam ^ (m + 1))⁻¹), mul_assoc, ← inv_pow, ← mul_pow,
            div_eq_mul_inv, mul_comm q]
      _ ≤ q⁻¹ * (q / lam) ^ (m + 1) :=
          mul_le_mul_of_nonneg_right (inv_anti₀ hq_pos hq_lt.le) (by positivity)
  have hnsum : Summable (fun n : ℕ ↦ ‖(lam ^ (n + 1))⁻¹ • T ^ n‖) := by
    rw [← summable_nat_add_iff (N + 1)]
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun n ↦ hterm (n + (N + 1)) (by omega)) ?_
    exact ((summable_geometric_of_lt_one (by positivity)
      ((div_lt_one hlam_pos).mpr hq_lt)).comp_injective (add_left_injective (N + 1))).mul_left q⁻¹
  exact Summable.of_norm hnsum

/-- For `lam > opSpecRadius T`, `lam • 1 - T` is a unit with inverse given by the Neumann series
`∑' n, (lam ^ (n + 1))⁻¹ • T ^ n`. Note: adapts the standard Banach-algebra Neumann series in
[brezis2011] to the real operator spectral radius `opSpecRadius T`. -/
@[main_result, cite brezis2011 "Ch. 6 (Resolvent and Neumann series)" (relation := adapted)]
theorem hasSum_neumann_resolvent {T : E →L[ℝ] E} {lam : ℝ} (hlam : opSpecRadius T < lam) :
    IsUnit (lam • (1 : E →L[ℝ] E) - T) ∧
      HasSum (fun n : ℕ ↦ (lam ^ (n + 1))⁻¹ • T ^ n)
        (Ring.inverse (lam • (1 : E →L[ℝ] E) - T)) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (opSpecRadius_nonneg T) hlam
  have hsum := summable_neumann hlam
  set R : E →L[ℝ] E := ∑' n : ℕ, (lam ^ (n + 1))⁻¹ • T ^ n
  have hstep : ∀ n : ℕ, (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n) =
      (lam ^ n)⁻¹ • T ^ n - (lam ^ (n + 1))⁻¹ • T ^ (n + 1) := fun n ↦ by
    rw [sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_smul, ← pow_succ']
    have hcoef : lam * (lam ^ (n + 1))⁻¹ = (lam ^ n)⁻¹ := by
      rw [pow_succ', mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam_pos.ne', one_mul]
    rw [hcoef]
  have hmul_left : (lam • (1 : E →L[ℝ] E) - T) * R = 1 := by
    have hL : HasSum (fun n : ℕ ↦ (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n))
        ((lam • (1 : E →L[ℝ] E) - T) * R) :=
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (lam • 1 - T)).hasSum hsum.hasSum
    have htel : ∀ N : ℕ,
        ∑ n ∈ Finset.range (N + 1),
          (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n) =
        1 - (lam ^ (N + 1))⁻¹ • T ^ (N + 1) := by
      intro N
      induction N with
      | zero => rw [Finset.sum_range_one, hstep 0]; simp
      | succ N ih => rw [Finset.sum_range_succ, ih, hstep (N + 1)]; abel
    have htail : Tendsto (fun N : ℕ ↦ (lam ^ (N + 1))⁻¹ • T ^ (N + 1)) atTop (𝓝 0) := by
      have h2 := hsum.tendsto_atTop_zero.comp (tendsto_add_atTop_nat 1)
      have heq : (fun N : ℕ ↦ (lam ^ (N + 1))⁻¹ • T ^ (N + 1)) =
          fun N : ℕ ↦ lam • ((lam ^ (N + 1 + 1))⁻¹ • T ^ (N + 1)) := by
        ext N x
        rw [smul_smul, pow_succ' lam (N + 1), mul_inv, ← mul_assoc,
          mul_inv_cancel₀ hlam_pos.ne', one_mul]
      rw [heq]
      simpa using h2.const_smul lam
    have htend : Tendsto (fun N : ℕ ↦ ∑ n ∈ Finset.range (N + 1),
        (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n)) atTop (𝓝 1) := by
      simp_rw [htel]
      simpa using tendsto_const_nhds.sub htail
    exact tendsto_nhds_unique (hL.tendsto_sum_nat.comp (tendsto_add_atTop_nat 1)) htend
  have hmul_right : R * (lam • (1 : E →L[ℝ] E) - T) = 1 := by
    have hR : HasSum (fun n : ℕ ↦ ((lam ^ (n + 1))⁻¹ • T ^ n) * (lam • (1 : E →L[ℝ] E) - T))
        (R * (lam • (1 : E →L[ℝ] E) - T)) :=
      ((ContinuousLinearMap.mul ℝ (E →L[ℝ] E)).flip (lam • 1 - T)).hasSum hsum.hasSum
    have hL : HasSum (fun n : ℕ ↦ (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n))
        ((lam • (1 : E →L[ℝ] E) - T) * R) :=
      (ContinuousLinearMap.mul ℝ (E →L[ℝ] E) (lam • 1 - T)).hasSum hsum.hasSum
    have hcomm : ∀ n : ℕ, ((lam ^ (n + 1))⁻¹ • T ^ n) * (lam • (1 : E →L[ℝ] E) - T) =
        (lam • (1 : E →L[ℝ] E) - T) * ((lam ^ (n + 1))⁻¹ • T ^ n) := fun n ↦ by
      simp only [mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
        ← pow_succ, ← pow_succ']
      rw [smul_comm, smul_sub]
    simp_rw [hcomm] at hR
    rw [hR.unique hL, hmul_left]
  let u : (E →L[ℝ] E)ˣ := ⟨lam • 1 - T, R, hmul_left, hmul_right⟩
  refine ⟨⟨u, rfl⟩, ?_⟩
  rw [show lam • (1 : E →L[ℝ] E) - T = (u : E →L[ℝ] E) from rfl, Ring.inverse_unit u]
  exact hsum.hasSum

lemma isUnit_smul_one_sub_of_gt {T : E →L[ℝ] E} {lam : ℝ} (hlam : opSpecRadius T < lam) :
    IsUnit (lam • (1 : E →L[ℝ] E) - T) :=
  (hasSum_neumann_resolvent hlam).1

omit [CompleteSpace E] in
/-- Applying a positive operator's powers preserves the cone `K`. -/
lemma pow_mem_cone {K : ProperCone ℝ E} {T : E →L[ℝ] E}
    (hpos : ∀ x ∈ K, T x ∈ K) (n : ℕ) {x : E} (hx : x ∈ K) : (T ^ n) x ∈ K := by
  induction n with
  | zero => simpa using hx
  | succ n ih => rw [pow_succ']; exact hpos _ ih

/-- **Resolvent positivity**: for a positive operator `T` (`T(K) ⊆ K`) and any
`lam > opSpecRadius T`, the resolvent `(lam • 1 - T)⁻¹` maps `K` into `K`. Adapts the Neumann
series positivity principle ([brezis2011], Ch. 6) to proper cones in Banach spaces. -/
@[main_result, cite brezis2011 "Ch. 6 (Positive resolvent)" (relation := adapted)]
theorem resolvent_mem_cone {K : ProperCone ℝ E} {T : E →L[ℝ] E}
    (hpos : ∀ x ∈ K, T x ∈ K) {lam : ℝ} (hlam : opSpecRadius T < lam)
    {x : E} (hx : x ∈ K) :
    Ring.inverse (lam • (1 : E →L[ℝ] E) - T) x ∈ K := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (opSpecRadius_nonneg T) hlam
  let f : ℕ → E := fun n ↦ (ContinuousLinearMap.apply ℝ E x) ((lam ^ (n + 1))⁻¹ • T ^ n)
  have hsum : HasSum f (Ring.inverse (lam • (1 : E →L[ℝ] E) - T) x) :=
    (ContinuousLinearMap.apply ℝ E x).hasSum (hasSum_neumann_resolvent hlam).2
  have hpartial : ∀ N : ℕ, ∑ n ∈ Finset.range N, f n ∈ K := fun N ↦ by
    induction N with
    | zero => exact K.zero_mem
    | succ N ih =>
      rw [Finset.sum_range_succ]
      have hterm : f N ∈ K := by
        change (lam ^ (N + 1))⁻¹ • (T ^ N) x ∈ K
        exact K.smul_mem (pow_mem_cone hpos N hx) (inv_nonneg.mpr (pow_nonneg hlam_pos.le _))
      exact K.add_mem ih hterm
  exact K.isClosed.mem_of_tendsto hsum.tendsto_sum_nat (Eventually.of_forall hpartial)

/-- **Resolvent antitonicity (monotonicity on `K`)**: for a positive operator `T` and
`opSpecRadius T < lam₁ ≤ lam₂`, `((lam₁ • 1 - T)⁻¹ x - (lam₂ • 1 - T)⁻¹ x) ∈ K` for `x ∈ K`. -/
theorem resolvent_anti_cone {K : ProperCone ℝ E} {T : E →L[ℝ] E}
    (hpos : ∀ x ∈ K, T x ∈ K) {lam₁ lam₂ : ℝ}
    (hlam₁ : opSpecRadius T < lam₁) (hle : lam₁ ≤ lam₂) {x : E} (hx : x ∈ K) :
    Ring.inverse (lam₁ • (1 : E →L[ℝ] E) - T) x -
      Ring.inverse (lam₂ • (1 : E →L[ℝ] E) - T) x ∈ K := by
  have hlam₂ : opSpecRadius T < lam₂ := hlam₁.trans_le hle
  have hlam₁_pos : 0 < lam₁ := lt_of_le_of_lt (opSpecRadius_nonneg T) hlam₁
  have h1 := (ContinuousLinearMap.apply ℝ E x).hasSum (hasSum_neumann_resolvent hlam₁).2
  have h2 := (ContinuousLinearMap.apply ℝ E x).hasSum (hasSum_neumann_resolvent hlam₂).2
  refine K.isClosed.mem_of_tendsto (h1.sub h2).tendsto_sum_nat (Eventually.of_forall fun N ↦ ?_)
  induction N with
  | zero => exact K.zero_mem
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hcoef : 0 ≤ (lam₁ ^ (N + 1))⁻¹ - (lam₂ ^ (N + 1))⁻¹ := by
      have := inv_anti₀ (pow_pos hlam₁_pos (N + 1)) (pow_le_pow_left₀ hlam₁_pos.le hle (N + 1))
      linarith
    have hterm : ((ContinuousLinearMap.apply ℝ E x) ((lam₁ ^ (N + 1))⁻¹ • T ^ N) -
        (ContinuousLinearMap.apply ℝ E x) ((lam₂ ^ (N + 1))⁻¹ • T ^ N)) =
        ((lam₁ ^ (N + 1))⁻¹ - (lam₂ ^ (N + 1))⁻¹) • (T ^ N) x := by
      change (lam₁ ^ (N + 1))⁻¹ • (T ^ N) x - (lam₂ ^ (N + 1))⁻¹ • (T ^ N) x = _
      rw [sub_smul]
    exact K.add_mem ih (hterm ▸ K.smul_mem (pow_mem_cone hpos N hx) hcoef)

/-- The transpose of `(lam • 1 - T)⁻¹` equals `(lam • 1 - clmDual T)⁻¹`. -/
lemma clmDual_resolvent {T : E →L[ℝ] E} {lam : ℝ} (hlam : opSpecRadius T < lam) :
    clmDual (Ring.inverse (lam • (1 : E →L[ℝ] E) - T)) =
      Ring.inverse (lam • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) := by
  obtain ⟨u, hu⟩ := isUnit_smul_one_sub_of_gt hlam
  have hmul : ∀ A B : E →L[ℝ] E, clmDual (A * B) = clmDual B * clmDual A := fun _ _ ↦ by
    ext φ x; rfl
  have hdual : lam • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T =
      clmDual (u : E →L[ℝ] E) := by ext φ x; simp [hu]
  let u' : (StrongDual ℝ E →L[ℝ] StrongDual ℝ E)ˣ :=
    ⟨lam • 1 - clmDual T, clmDual (↑u⁻¹ : E →L[ℝ] E),
      by rw [hdual, ← hmul, u.inv_mul, clmDual_one],
      by rw [hdual, ← hmul, u.mul_inv, clmDual_one]⟩
  rw [← hu, Ring.inverse_unit u]
  exact (Ring.inverse_unit u').symm

/-- For `lam > opSpecRadius T` and `T(K) ⊆ K`, the dual resolvent preserves `dualCone K`. -/
lemma dual_resolvent_mem_dualCone {K : ProperCone ℝ E} {T : E →L[ℝ] E}
    (hpos : ∀ x ∈ K, T x ∈ K) {lam : ℝ} (hlam : opSpecRadius T < lam)
    {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K) :
    Ring.inverse (lam • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) φ ∈
      dualCone K := by
  rw [← clmDual_resolvent hlam]
  intro x hx
  exact hφ _ (resolvent_mem_cone hpos hlam hx)

/-- Scalar finite-sum lower bound for the Neumann series evaluated against `φ ∈ dualCone K`. -/
lemma sum_neumann_le_dual_resolvent {K : ProperCone ℝ E} {T : E →L[ℝ] E}
    (hpos : ∀ x ∈ K, T x ∈ K) {lam : ℝ} (hlam : opSpecRadius T < lam)
    {φ : StrongDual ℝ E} (hφ : φ ∈ dualCone K) {u : E} (hu : u ∈ K) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (lam ^ (n + 1))⁻¹ * φ ((T ^ n) u) ≤
      φ (Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u) := by
  have hlam_pos : 0 < lam := lt_of_le_of_lt (opSpecRadius_nonneg T) hlam
  have h1 := (ContinuousLinearMap.apply ℝ E u).hasSum (hasSum_neumann_resolvent hlam).2
  have hsum : HasSum (fun n : ℕ ↦ (lam ^ (n + 1))⁻¹ * φ ((T ^ n) u))
      (φ (Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u)) :=
    (φ.hasSum h1).congr_fun fun n ↦ by
      symm
      change φ ((lam ^ (n + 1))⁻¹ • (T ^ n) u) = _
      rw [map_smul, smul_eq_mul]
  exact (hsum.summable.sum_le_tsum (Finset.range (N + 1))
    (fun n _ ↦ mul_nonneg (by positivity) (hφ _ (pow_mem_cone hpos n hu)))).trans_eq hsum.tsum_eq

/-- If `T v = r • v` and `lam > opSpecRadius T`, then `(lam • 1 - T)⁻¹ v = (lam - r)⁻¹ • v`. -/
lemma resolvent_apply_eigenvec {T : E →L[ℝ] E} {lam r : ℝ} (hlam : opSpecRadius T < lam)
    {v : E} (heig : T v = r • v) (hne : lam - r ≠ 0) :
    Ring.inverse (lam • (1 : E →L[ℝ] E) - T) v = (lam - r)⁻¹ • v := by
  obtain ⟨u, hu⟩ := isUnit_smul_one_sub_of_gt hlam
  have hact : (u : E →L[ℝ] E) v = (lam - r) • v := by rw [hu]; simp [heig, sub_smul]
  have hinv : (↑u⁻¹ : E →L[ℝ] E) ((u : E →L[ℝ] E) v) = v := by
    have := congrArg (fun S : E →L[ℝ] E ↦ S v) u.inv_mul
    exact this
  rw [← hu, Ring.inverse_unit u]
  calc (↑u⁻¹ : E →L[ℝ] E) v
      = (lam - r)⁻¹ • (↑u⁻¹ : E →L[ℝ] E) ((lam - r) • v) := by
          rw [map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
    _ = (lam - r)⁻¹ • (↑u⁻¹ : E →L[ℝ] E) ((u : E →L[ℝ] E) v) := by rw [hact]
    _ = (lam - r)⁻¹ • v := by rw [hinv]

end SpectralRadius

/-! ### Section 3: Isometric complexification (Taylor norm) -/

section Complexification

/-- Complexification `E ⊕ i E` of a real normed space `E`, equipped with the Taylor norm
`‖(x, y)‖ = ⨆ θ : ℝ, ‖cos θ • x - sin θ • y‖`, giving a complex Banach space with exact
norm preservation `‖(complexifyCLM T) ^ n‖ = ‖T ^ n‖`. -/
@[ext]
structure Complexification (E : Type*) where
  /-- Real part. -/
  re : E
  /-- Imaginary part. -/
  im : E

namespace Complexification

variable {E : Type*}

instance [Zero E] : Zero (Complexification E) := ⟨⟨0, 0⟩⟩
instance [Add E] : Add (Complexification E) := ⟨fun v w ↦ ⟨v.re + w.re, v.im + w.im⟩⟩
instance [Neg E] : Neg (Complexification E) := ⟨fun v ↦ ⟨-v.re, -v.im⟩⟩
instance [Sub E] : Sub (Complexification E) := ⟨fun v w ↦ ⟨v.re - w.re, v.im - w.im⟩⟩

@[simp] lemma zero_re [Zero E] : (0 : Complexification E).re = 0 := rfl
@[simp] lemma zero_im [Zero E] : (0 : Complexification E).im = 0 := rfl
@[simp] lemma add_re [Add E] (v w : Complexification E) : (v + w).re = v.re + w.re := rfl
@[simp] lemma add_im [Add E] (v w : Complexification E) : (v + w).im = v.im + w.im := rfl
@[simp] lemma neg_re [Neg E] (v : Complexification E) : (-v).re = -v.re := rfl
@[simp] lemma neg_im [Neg E] (v : Complexification E) : (-v).im = -v.im := rfl
@[simp] lemma sub_re [Sub E] (v w : Complexification E) : (v - w).re = v.re - w.re := rfl
@[simp] lemma sub_im [Sub E] (v w : Complexification E) : (v - w).im = v.im - w.im := rfl

instance [AddCommGroup E] : AddCommGroup (Complexification E) where
  add_assoc _ _ _ := by ext <;> exact add_assoc _ _ _
  zero_add _ := by ext <;> exact zero_add _
  add_zero _ := by ext <;> exact add_zero _
  neg_add_cancel _ := by ext <;> exact neg_add_cancel _
  add_comm _ _ := by ext <;> exact add_comm _ _
  sub_eq_add_neg _ _ := by ext <;> exact sub_eq_add_neg _ _
  nsmul n v := ⟨n • v.re, n • v.im⟩
  nsmul_zero v := by ext <;> exact zero_nsmul _
  nsmul_succ n v := by ext <;> exact succ_nsmul _ _
  zsmul n v := ⟨n • v.re, n • v.im⟩
  zsmul_zero' v := by ext <;> exact zero_zsmul _
  zsmul_succ' n v := by ext <;> exact SubNegMonoid.zsmul_succ' _ _
  zsmul_neg' n v := by ext <;> exact SubNegMonoid.zsmul_neg' _ _

instance [AddCommGroup E] [Module ℝ E] : SMul ℂ (Complexification E) :=
  ⟨fun z v ↦ ⟨z.re • v.re - z.im • v.im, z.im • v.re + z.re • v.im⟩⟩

@[simp] lemma smul_re [AddCommGroup E] [Module ℝ E] (z : ℂ) (v : Complexification E) :
    (z • v).re = z.re • v.re - z.im • v.im := rfl

@[simp] lemma smul_im [AddCommGroup E] [Module ℝ E] (z : ℂ) (v : Complexification E) :
    (z • v).im = z.im • v.re + z.re • v.im := rfl

instance [AddCommGroup E] [Module ℝ E] : Module ℂ (Complexification E) where
  one_smul _ := by ext <;> simp
  mul_smul _ _ _ := by
    ext <;> simp [Complex.mul_re, Complex.mul_im, smul_add, smul_sub, smul_smul] <;> module
  smul_zero _ := by ext <;> simp
  smul_add _ _ _ := by ext <;> simp [smul_add] <;> module
  add_smul _ _ _ := by ext <;> simp [add_smul] <;> module
  zero_smul _ := by ext <;> simp [smul_re, smul_im]

instance [Zero E] [Nontrivial E] : Nontrivial (Complexification E) := by
  obtain ⟨x, y, hxy⟩ := exists_pair_ne E
  exact ⟨⟨x, 0⟩, ⟨y, 0⟩, fun h ↦ hxy (congrArg re h)⟩

section Normed

variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Taylor norm `⨆ θ : ℝ, ‖cos θ • v.re - sin θ • v.im‖`. -/
def taylorNorm (v : Complexification E) : ℝ :=
  ⨆ θ : ℝ, ‖Real.cos θ • v.re - Real.sin θ • v.im‖

instance : Norm (Complexification E) := ⟨taylorNorm⟩

lemma norm_def (v : Complexification E) :
    ‖v‖ = ⨆ θ : ℝ, ‖Real.cos θ • v.re - Real.sin θ • v.im‖ := rfl

private lemma taylorNorm_bddAbove (v : Complexification E) :
    BddAbove (range fun θ : ℝ ↦ ‖Real.cos θ • v.re - Real.sin θ • v.im‖) := by
  refine ⟨‖v.re‖ + ‖v.im‖, ?_⟩
  rintro _ ⟨θ, rfl⟩
  calc ‖Real.cos θ • v.re - Real.sin θ • v.im‖
      ≤ ‖Real.cos θ • v.re‖ + ‖Real.sin θ • v.im‖ := norm_sub_le _ _
    _ = |Real.cos θ| * ‖v.re‖ + |Real.sin θ| * ‖v.im‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖v.re‖ + 1 * ‖v.im‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖v.re‖ + ‖v.im‖ := by ring

lemma norm_re_le (v : Complexification E) : ‖v.re‖ ≤ ‖v‖ := by
  simpa [norm_def, taylorNorm] using le_ciSup (taylorNorm_bddAbove v) 0

lemma norm_im_le (v : Complexification E) : ‖v.im‖ ≤ ‖v‖ := by
  simpa [norm_def, taylorNorm, Real.cos_neg, Real.sin_neg] using
    le_ciSup (taylorNorm_bddAbove v) (-(Real.pi / 2))

lemma norm_le_add (v : Complexification E) : ‖v‖ ≤ ‖v.re‖ + ‖v.im‖ := by
  refine ciSup_le fun θ ↦ ?_
  calc ‖Real.cos θ • v.re - Real.sin θ • v.im‖
      ≤ ‖Real.cos θ • v.re‖ + ‖Real.sin θ • v.im‖ := norm_sub_le _ _
    _ = |Real.cos θ| * ‖v.re‖ + |Real.sin θ| * ‖v.im‖ := by
        simp [norm_smul, Real.norm_eq_abs]
    _ ≤ 1 * ‖v.re‖ + 1 * ‖v.im‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (Real.abs_cos_le_one θ) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (Real.abs_sin_le_one θ) (norm_nonneg _))
    _ = ‖v.re‖ + ‖v.im‖ := by ring

private lemma taylorCore_norm_smul (z : ℂ) (v : Complexification E) :
    ‖z • v‖ = ‖z‖ * ‖v‖ := by
  by_cases hz : z = 0
  · subst hz
    rw [zero_smul ℂ v, norm_zero, zero_mul]
    exact le_antisymm (by simpa using norm_le_add (0 : Complexification E))
      ((norm_nonneg (0 : E)).trans (norm_re_le (0 : Complexification E)))
  have hr_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  set φ : ℝ := Complex.arg z
  have hre : z.re = ‖z‖ * Real.cos φ := (Complex.norm_mul_cos_arg z).symm
  have him : z.im = ‖z‖ * Real.sin φ := (Complex.norm_mul_sin_arg z).symm
  have hshift : ∀ θ : ℝ, Real.cos θ • (z • v).re - Real.sin θ • (z • v).im =
      ‖z‖ • (Real.cos (θ + φ) • v.re - Real.sin (θ + φ) • v.im) := fun θ ↦ by
    simp only [smul_re, smul_im, hre, him, Real.cos_add, Real.sin_add]
    module
  refine le_antisymm ?_ ?_
  · refine ciSup_le fun θ ↦ ?_
    rw [hshift θ, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos]
    exact mul_le_mul_of_nonneg_left (le_ciSup (taylorNorm_bddAbove v) (θ + φ)) hr_pos.le
  · refine (le_div_iff₀' hr_pos).mp (ciSup_le fun θ ↦ (le_div_iff₀' hr_pos).mpr ?_)
    have := le_ciSup (taylorNorm_bddAbove (z • v)) (θ - φ)
    rw [hshift (θ - φ), sub_add_cancel, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos] at this
    exact this

theorem taylorCore : NormedSpace.Core ℂ (Complexification E) where
  norm_nonneg v := (norm_nonneg v.re).trans (norm_re_le v)
  norm_smul := taylorCore_norm_smul
  norm_triangle v w := by
    refine ciSup_le fun θ ↦ ?_
    have heq : Real.cos θ • (v.re + w.re) - Real.sin θ • (v.im + w.im) =
        (Real.cos θ • v.re - Real.sin θ • v.im) +
          (Real.cos θ • w.re - Real.sin θ • w.im) := by
      simp [smul_add]; abel
    change ‖Real.cos θ • (v.re + w.re) - Real.sin θ • (v.im + w.im)‖ ≤ ‖v‖ + ‖w‖
    rw [heq]
    exact (norm_add_le _ _).trans
      (add_le_add (le_ciSup (taylorNorm_bddAbove v) θ) (le_ciSup (taylorNorm_bddAbove w) θ))
  norm_eq_zero_iff v := by
    constructor
    · intro h
      ext
      · exact norm_le_zero_iff.mp ((norm_re_le v).trans_eq h)
      · exact norm_le_zero_iff.mp ((norm_im_le v).trans_eq h)
    · rintro rfl
      exact le_antisymm (by simpa using norm_le_add (0 : Complexification E))
        ((norm_nonneg (0 : E)).trans (norm_re_le (0 : Complexification E)))

instance : NormedAddCommGroup (Complexification E) :=
  NormedAddCommGroup.ofCore taylorCore

instance : NormedSpace ℂ (Complexification E) :=
  NormedSpace.ofCore taylorCore

lemma norm_ofReal (x : E) : ‖(⟨x, 0⟩ : Complexification E)‖ = ‖x‖ := by
  refine le_antisymm ?_ (norm_re_le ⟨x, 0⟩)
  refine ciSup_le fun θ ↦ ?_
  simp only [smul_zero, sub_zero, norm_smul, Real.norm_eq_abs]
  exact mul_le_of_le_one_left (norm_nonneg x) (Real.abs_cos_le_one θ)

instance [CompleteSpace E] : CompleteSpace (Complexification E) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hre : CauchySeq (fun n ↦ (u n).re) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact (norm_re_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  have him : CauchySeq (fun n ↦ (u n).im) := by
    rw [Metric.cauchySeq_iff] at hu ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hu ε hε
    exact ⟨N, fun m hm n hn ↦ by
      rw [dist_eq_norm]
      exact (norm_im_le (u m - u n)).trans_lt (by simpa [dist_eq_norm] using hN m hm n hn)⟩
  obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hre
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete him
  refine ⟨⟨x, y⟩, ?_⟩
  rw [Metric.tendsto_atTop] at hx hy ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := hx (ε / 2) (by positivity)
  obtain ⟨N₂, hN₂⟩ := hy (ε / 2) (by positivity)
  refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
  rw [dist_eq_norm]
  calc ‖u n - ⟨x, y⟩‖ ≤ ‖(u n).re - x‖ + ‖(u n).im - y‖ := norm_le_add _
    _ < ε / 2 + ε / 2 := add_lt_add
        (by simpa [dist_eq_norm] using hN₁ n (le_trans (le_max_left _ _) hn))
        (by simpa [dist_eq_norm] using hN₂ n (le_trans (le_max_right _ _) hn))
    _ = ε := add_halves ε

/-- Complexification of a bounded real linear operator `T : E →L[ℝ] E`. -/
def complexifyCLM (T : E →L[ℝ] E) : Complexification E →L[ℂ] Complexification E :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨T v.re, T v.im⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp [map_sub, map_add, map_smul] }
    ‖T‖ fun v ↦ by
      refine ciSup_le fun θ ↦ ?_
      have heq : Real.cos θ • T v.re - Real.sin θ • T v.im =
          T (Real.cos θ • v.re - Real.sin θ • v.im) := by simp [map_sub, map_smul]
      change ‖Real.cos θ • T v.re - Real.sin θ • T v.im‖ ≤ ‖T‖ * ‖v‖
      rw [heq]
      exact (T.le_opNorm _).trans
        (mul_le_mul_of_nonneg_left (le_ciSup (taylorNorm_bddAbove v) θ) (norm_nonneg T))

@[simp] lemma complexifyCLM_re (T : E →L[ℝ] E) (v : Complexification E) :
    (complexifyCLM T v).re = T v.re := rfl

@[simp] lemma complexifyCLM_im (T : E →L[ℝ] E) (v : Complexification E) :
    (complexifyCLM T v).im = T v.im := rfl

lemma complexifyCLM_pow (T : E →L[ℝ] E) (n : ℕ) :
    (complexifyCLM T) ^ n = complexifyCLM (T ^ n) := by
  induction n with
  | zero => ext v <;> rfl
  | succ n ih => rw [pow_succ', ih, pow_succ']; ext v <;> rfl

lemma norm_complexifyCLM (T : E →L[ℝ] E) : ‖complexifyCLM T‖ = ‖T‖ := by
  refine le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg T) _) ?_
  refine ContinuousLinearMap.opNorm_le_bound T (norm_nonneg _) fun x ↦ ?_
  have h := (complexifyCLM T).le_opNorm ⟨x, 0⟩
  have heq : complexifyCLM T ⟨x, 0⟩ = ⟨T x, 0⟩ := by ext <;> simp
  rw [heq] at h
  simpa [norm_ofReal] using h

lemma norm_complexifyCLM_pow (T : E →L[ℝ] E) (n : ℕ) :
    ‖(complexifyCLM T) ^ n‖ = ‖T ^ n‖ := by
  rw [complexifyCLM_pow, norm_complexifyCLM]

/-- `complexifyCLM T` is compact whenever `T` is compact. -/
lemma isCompactOperator_complexifyCLM {T : E →L[ℝ] E} (hT : IsCompactOperator T) :
    IsCompactOperator (complexifyCLM T) := by
  have hKc : IsCompact (closure (T '' closedBall (0 : E) 1)) :=
    hT.isCompact_closure_image_closedBall 1
  have hcont : Continuous (fun p : E × E ↦ (⟨p.1, p.2⟩ : Complexification E)) := by
    refine Metric.continuous_iff.mpr fun p ε hε ↦ ⟨ε / 2, by positivity, fun q hq ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hq
    rw [dist_eq_norm]
    have h1 : ‖q.1 - p.1‖ < ε / 2 := by simpa [dist_eq_norm] using hq.1
    have h2 : ‖q.2 - p.2‖ < ε / 2 := by simpa [dist_eq_norm] using hq.2
    calc ‖(⟨q.1, q.2⟩ : Complexification E) - ⟨p.1, p.2⟩‖
        ≤ ‖q.1 - p.1‖ + ‖q.2 - p.2‖ := norm_le_add _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  set S : Set (Complexification E) :=
    (fun p : E × E ↦ (⟨p.1, p.2⟩ : Complexification E)) ''
      (closure (T '' closedBall (0 : E) 1) ×ˢ closure (T '' closedBall (0 : E) 1))
  refine ⟨S, (hKc.prod hKc).image hcont, ?_⟩
  refine mem_of_superset (closedBall_mem_nhds (0 : Complexification E) zero_lt_one) ?_
  intro v hv
  have hv1 : ‖v‖ ≤ 1 := by simpa [mem_closedBall, dist_zero_right] using hv
  have hre_mem : v.re ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right]; exact (norm_re_le v).trans hv1
  have him_mem : v.im ∈ closedBall (0 : E) 1 := by
    rw [mem_closedBall, dist_zero_right]; exact (norm_im_le v).trans hv1
  exact ⟨(T v.re, T v.im),
    ⟨subset_closure ⟨v.re, hre_mem, rfl⟩, subset_closure ⟨v.im, him_mem, rfl⟩⟩, rfl⟩

/-- Complexification of a continuous real linear functional `φ : StrongDual ℝ E`. -/
def complexifyDual (φ : StrongDual ℝ E) : Complexification E → ℂ :=
  fun v ↦ ⟨φ v.re, φ v.im⟩

@[simp] lemma complexifyDual_re (φ : StrongDual ℝ E) (v : Complexification E) :
    (complexifyDual φ v).re = φ v.re := rfl

@[simp] lemma complexifyDual_im (φ : StrongDual ℝ E) (v : Complexification E) :
    (complexifyDual φ v).im = φ v.im := rfl

lemma complexifyDual_smul (φ : StrongDual ℝ E) (z : ℂ) (v : Complexification E) :
    complexifyDual φ (z • v) = z * complexifyDual φ v := by
  apply Complex.ext
  · simp [complexifyDual, Complex.mul_re, map_sub, map_smul]
  · simp [complexifyDual, Complex.mul_im, map_add, map_smul]; ring

/-- Exact equality between `spectralRadius ℂ (complexifyCLM T)` and `opSpecRadius T`. -/
lemma spectralRadius_complexifyCLM [CompleteSpace E] (T : E →L[ℝ] E) :
    spectralRadius ℂ (complexifyCLM T) = ENNReal.ofReal (opSpecRadius T) := by
  have h1 := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius (complexifyCLM T)
  have h2 := (h1.comp (tendsto_add_atTop_nat 1)).congr fun n ↦ by
    change ENNReal.ofReal (‖complexifyCLM T ^ (n + 1)‖ ^ (1 / ((n + 1 : ℕ) : ℝ))) =
      ENNReal.ofReal (‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹))
    rw [norm_complexifyCLM_pow, one_div]; push_cast; rfl
  have h3 : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹)))
      atTop (𝓝 (ENNReal.ofReal (opSpecRadius T))) :=
    (ENNReal.continuous_ofReal.tendsto (opSpecRadius T)).comp (tendsto_pow_norm_rpow_inv T)
  exact tendsto_nhds_unique h2 h3

end Normed

end Complexification

end Complexification

/-! ### Section 4: Weak Krein–Rutman Theorem (primal and dual) -/

section WeakKreinRutman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Key unboundedness lemma: for a compact positive operator `T` on a solid salient proper cone `K`
with `r := opSpecRadius T > 0` and any `u ∈ interior K`, the resolvent values
`Ring.inverse (lam • 1 - T) u` are unbounded as `lam ↓ r`. -/
lemma unbounded_resolvent_on_interior {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    {u : E} (hu : u ∈ interior (K : Set E))
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : ∀ x ∈ K, T x ∈ K)
    (hr : 0 < opSpecRadius T) :
    ¬ ∃ M : ℝ, ∀ lam ∈ Ioc (opSpecRadius T) (opSpecRadius T + 1),
      ‖Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u‖ ≤ M := by
  rintro ⟨M, hM⟩
  set r : ℝ := opSpecRadius T
  have : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    have hT0 : T = 0 := Subsingleton.elim _ _
    exact hr.ne' (le_antisymm
      (by simpa [r, hT0] using opSpecRadius_le_norm T) (opSpecRadius_nonneg T))
  set Tℂ := Complexification.complexifyCLM T
  obtain ⟨z₀, hz₀_spec, hz₀_norm_enn⟩ := spectrum.exists_nnnorm_eq_spectralRadius Tℂ
  rw [Complexification.spectralRadius_complexifyCLM T] at hz₀_norm_enn
  have hz₀_norm : ‖z₀‖ = r := by
    have := congrArg ENNReal.toReal hz₀_norm_enn
    rwa [ENNReal.toReal_ofReal hr.le] at this
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hr.ne' (by simpa [h] using hz₀_norm.symm)
  have hTℂ_comp : IsCompactOperator Tℂ := Complexification.isCompactOperator_complexifyCLM hT
  have heig_z₀ : Module.End.HasEigenvalue (Tℂ : Module.End ℂ (Complexification E)) z₀ :=
    (hTℂ_comp.hasEigenvalue_iff_mem_spectrum hz₀_ne).mpr hz₀_spec
  obtain ⟨w₀, hw₀_eig⟩ := heig_z₀.exists_hasEigenvector
  have hw₀_ne : w₀ ≠ 0 := hw₀_eig.2
  have hw₀_eq : Tℂ w₀ = z₀ • w₀ := by
    have := hw₀_eig.1; rwa [Module.End.mem_genEigenspace_one] at this
  have hex_w1 : ∃ w₁ : Complexification E, w₁ ≠ 0 ∧ Tℂ w₁ = z₀ • w₁ ∧ -w₁.re ∉ K := by
    by_cases hre : w₀.re ≠ 0
    · by_cases hmem : -w₀.re ∈ K
      · refine ⟨-w₀, neg_ne_zero.mpr hw₀_ne, by simp [hw₀_eq], fun hpos_mem ↦
          hsal w₀.re (by simpa using hpos_mem) hre hmem⟩
      · exact ⟨w₀, hw₀_ne, hw₀_eq, hmem⟩
    · push Not at hre
      have him : w₀.im ≠ 0 := fun h ↦ hw₀_ne (by ext <;> simp [hre, h])
      set w' : Complexification E := (-Complex.I) • w₀
      have hw'_re : w'.re = w₀.im := by simp [w']
      have hw'_ne : w' ≠ 0 := fun h ↦ him (by rw [← hw'_re, h]; rfl)
      have hw'_eq : Tℂ w' = z₀ • w' := by dsimp [w']; rw [map_smul, hw₀_eq, smul_comm]
      by_cases hmem : -w'.re ∈ K
      · refine ⟨-w', neg_ne_zero.mpr hw'_ne, by simp [hw'_eq], fun hpos_mem ↦
          hsal w'.re (by simpa using hpos_mem) (by rwa [hw'_re]) hmem⟩
      · exact ⟨w', hw'_ne, hw'_eq, hmem⟩
  obtain ⟨w₁, _, hw₁_eq, hw₁_not⟩ := hex_w1
  obtain ⟨φ, hφ_cone, hφ_neg⟩ := ProperCone.hyperplane_separation_point K hw₁_not
  have hφ_pos : 0 < φ w₁.re := by simpa using hφ_neg
  have hφℂ_pos : 0 < ‖Complexification.complexifyDual φ w₁‖ :=
    lt_of_lt_of_le hφ_pos (by
      simpa [Complexification.complexifyDual_re, abs_of_pos hφ_pos] using
        Complex.abs_re_le_norm (Complexification.complexifyDual φ w₁))
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp isOpen_interior u hu
  have hcb : closedBall u (δ / 2) ⊆ (K : Set E) :=
    (closedBall_subset_ball (by linarith)).trans (hball.trans interior_subset)
  have hterm_le : ∀ n : ℕ,
      r ^ n * ‖Complexification.complexifyDual φ w₁‖ ≤
        (δ / 2)⁻¹ * ‖w₁‖ * φ ((T ^ n) u) := by
    intro n
    have hpow_eig : (Tℂ ^ n) w₁ = z₀ ^ n • w₁ := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ']
        change Tℂ ((Tℂ ^ n) w₁) = z₀ ^ (n + 1) • w₁
        rw [ih, map_smul, hw₁_eq, smul_smul, ← pow_succ]
    set ζ : ℂ := Complexification.complexifyDual φ ((Tℂ ^ n) w₁)
    have hζ_norm : ‖ζ‖ = r ^ n * ‖Complexification.complexifyDual φ w₁‖ := by
      dsimp [ζ]; rw [hpow_eig, Complexification.complexifyDual_smul, norm_mul, norm_pow, hz₀_norm]
    rw [← hζ_norm]
    by_cases hζ0 : ζ = 0
    · rw [hζ0, norm_zero]
      exact mul_nonneg (by positivity) (hφ_cone _ (pow_mem_cone hpos n (interior_subset hu)))
    · set α : ℂ := ⟨ζ.re / ‖ζ‖, -(ζ.im / ‖ζ‖)⟩
      have hpos_ζ : 0 < ‖ζ‖ := norm_pos_iff.mpr hζ0
      have hns : ζ.re ^ 2 + ζ.im ^ 2 = ‖ζ‖ ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      have hα_norm : ‖α‖ = 1 := by
        have hsq : α.re ^ 2 + α.im ^ 2 = 1 := by dsimp [α]; field_simp; linarith
        have := congrArg Real.sqrt hsq
        rw [Real.sqrt_one] at this
        simpa [Complex.norm_def, Complex.normSq_apply, sq] using this
      have hαζ_re : (α * ζ).re = ‖ζ‖ := by simp only [α, Complex.mul_re]; field_simp; linarith
      set v_n : Complexification E := α • w₁
      have hv_re_norm : ‖v_n.re‖ ≤ ‖w₁‖ := by
        calc ‖v_n.re‖ ≤ ‖v_n‖ := Complexification.norm_re_le v_n
          _ ≤ ‖α‖ * ‖w₁‖ := norm_smul_le α w₁
          _ = ‖w₁‖ := by rw [hα_norm, one_mul]
      have hdom : φ ((T ^ n) v_n.re) ≤ (δ / 2)⁻¹ * ‖w₁‖ * φ ((T ^ n) u) := by
        have hmem := smul_sub_mem_of_closedBall_subset (by positivity) hcb (x := v_n.re)
          (t := (δ / 2)⁻¹ * ‖w₁‖) (by positivity) (by
            have heq : δ / 2 * ((δ / 2)⁻¹ * ‖w₁‖) = ‖w₁‖ := by field_simp
            linarith)
        have hge := hφ_cone _ (pow_mem_cone hpos n hmem)
        rw [map_sub, map_smul, map_sub, map_smul, smul_eq_mul] at hge
        linarith
      have heq_lhs : ‖ζ‖ = φ ((T ^ n) v_n.re) := by
        rw [← hαζ_re]
        dsimp [ζ, v_n]
        rw [← Complexification.complexifyDual_smul, ← map_smul, Complexification.complexifyCLM_pow]
        rfl
      linarith
  have hsum_le : ∀ N : ℕ,
      ∑ n ∈ Finset.range (N + 1), (r ^ (n + 1))⁻¹ * φ ((T ^ n) u) ≤ ‖φ‖ * M := by
    intro N
    have hfor : ∀ lam ∈ Ioc r (r + 1),
        ∑ n ∈ Finset.range (N + 1), (lam ^ (n + 1))⁻¹ * φ ((T ^ n) u) ≤ ‖φ‖ * M := fun lam hlam ↦
      calc ∑ n ∈ Finset.range (N + 1), (lam ^ (n + 1))⁻¹ * φ ((T ^ n) u)
          ≤ φ (Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u) :=
            sum_neumann_le_dual_resolvent hpos hlam.1 hφ_cone (interior_subset hu) N
        _ ≤ ‖φ (Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * M := mul_le_mul_of_nonneg_left (hM lam hlam) (norm_nonneg φ)
    let f : ℝ → ℝ := fun lam ↦ ∑ n ∈ Finset.range (N + 1), (lam ^ (n + 1))⁻¹ * φ ((T ^ n) u)
    have hf_cont : ContinuousAt f r :=
      tendsto_finsetSum _ fun n _ ↦
        ((continuousAt_id.pow (n + 1)).inv₀ (pow_ne_zero _ hr.ne')).mul continuousAt_const
    let seq : ℕ → ℝ := fun k ↦ r + ((k : ℝ) + 1)⁻¹
    have hseq_mem : ∀ k : ℕ, seq k ∈ Ioc r (r + 1) := fun k ↦
      ⟨by dsimp [seq]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity], by
        dsimp [seq]
        have : ((k : ℝ) + 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k])
        linarith⟩
    have hseq_lim : Tendsto seq atTop (𝓝 r) := by
      simpa [seq] using tendsto_const_nhds.add tendsto_inv_nat_add_one
    exact le_of_tendsto (hf_cont.tendsto.comp hseq_lim)
      (Eventually.of_forall fun k ↦ hfor _ (hseq_mem k))
  have hlower : ∀ N : ℕ,
      (N + 1 : ℝ) * (r⁻¹ * ‖Complexification.complexifyDual φ w₁‖) ≤
        (δ / 2)⁻¹ * ‖w₁‖ * (‖φ‖ * M) := fun N ↦
    calc (N + 1 : ℝ) * (r⁻¹ * ‖Complexification.complexifyDual φ w₁‖)
        = ∑ n ∈ Finset.range (N + 1),
            (r ^ (n + 1))⁻¹ * (r ^ n * ‖Complexification.complexifyDual φ w₁‖) := by
          have heq : ∀ n : ℕ,
              (r ^ (n + 1))⁻¹ * (r ^ n * ‖Complexification.complexifyDual φ w₁‖) =
              r⁻¹ * ‖Complexification.complexifyDual φ w₁‖ := fun n ↦ by
            rw [pow_succ', mul_inv]; field_simp
          simp [heq]
      _ ≤ ∑ n ∈ Finset.range (N + 1),
            (r ^ (n + 1))⁻¹ * ((δ / 2)⁻¹ * ‖w₁‖ * φ ((T ^ n) u)) :=
          Finset.sum_le_sum fun n _ ↦ mul_le_mul_of_nonneg_left (hterm_le n) (by positivity)
      _ = (δ / 2)⁻¹ * ‖w₁‖ *
            ∑ n ∈ Finset.range (N + 1), (r ^ (n + 1))⁻¹ * φ ((T ^ n) u) := by
          rw [Finset.mul_sum]; congr 1; ext n; ring
      _ ≤ (δ / 2)⁻¹ * ‖w₁‖ * (‖φ‖ * M) :=
          mul_le_mul_of_nonneg_left (hsum_le N) (by positivity)
  have hc_pos : 0 < r⁻¹ * ‖Complexification.complexifyDual φ w₁‖ := by positivity
  obtain ⟨N, hN⟩ := exists_nat_gt
    (((δ / 2)⁻¹ * ‖w₁‖ * (‖φ‖ * M)) / (r⁻¹ * ‖Complexification.complexifyDual φ w₁‖))
  have := hlower N
  have hlt := (div_lt_iff₀ hc_pos).mp hN
  linarith

/-- Extraction helper: given a compact operator `S`, a closed cone `C`, `lam_k → r > 0`, and unit
vectors `y_k ∈ C` with `(lam_k • 1 - S) y_k → 0`, yields `v ∈ C \ {0}` with `S v = r • v`. -/
private lemma exists_cone_eigenvec_of_approx {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {C : ProperCone ℝ F} {S : F →L[ℝ] F} (hS : IsCompactOperator S)
    {r : ℝ} (hr : 0 < r) {lam : ℕ → ℝ} (hlam : Tendsto lam atTop (𝓝 r))
    {y : ℕ → F} (hy_mem : ∀ k, y k ∈ C) (hy_norm : ∀ k, ‖y k‖ = 1)
    (hres : Tendsto (fun k ↦ (lam k • (1 : F →L[ℝ] F) - S) (y k)) atTop (𝓝 0)) :
    ∃ v ∈ C, v ≠ 0 ∧ S v = r • v := by
  obtain ⟨Kc, hKc, hKc_sub⟩ := hS.image_closedBall_subset_compact 1
  obtain ⟨w, _, σ, hσ_mono, hw_lim⟩ :=
    hKc.tendsto_subseq (x := fun k ↦ S (y k)) (fun k ↦
      hKc_sub ⟨y k, by simp [mem_closedBall, dist_zero_right, hy_norm k], rfl⟩)
  have hlam_sub : Tendsto (fun k ↦ lam (σ k)) atTop (𝓝 r) := hlam.comp hσ_mono.tendsto_atTop
  have hres_sub : Tendsto (fun k ↦ lam (σ k) • y (σ k) - S (y (σ k))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using hres.comp hσ_mono.tendsto_atTop
  have hly_lim : Tendsto (fun k ↦ lam (σ k) • y (σ k)) atTop (𝓝 w) := by
    simpa [sub_add_cancel] using hres_sub.add hw_lim
  set v : F := r⁻¹ • w
  have hy_lim : Tendsto (fun k ↦ y (σ k)) atTop (𝓝 v) := by
    have hprod := (hlam_sub.inv₀ hr.ne').smul hly_lim
    refine hprod.congr' ?_
    filter_upwards [hlam_sub.eventually (lt_mem_nhds hr)] with k hk
    rw [smul_smul, inv_mul_cancel₀ hk.ne', one_smul]
  have hv_mem : v ∈ C :=
    C.isClosed.mem_of_tendsto hy_lim (Eventually.of_forall fun k ↦ hy_mem (σ k))
  have hv_norm : ‖v‖ = 1 :=
    tendsto_nhds_unique hy_lim.norm (by simp_rw [hy_norm]; exact tendsto_const_nhds)
  have hv_ne : v ≠ 0 := fun h ↦ by simp [h] at hv_norm
  have hSv : S v = r • v := by
    have h2 : S v = w := tendsto_nhds_unique (S.continuous.continuousAt.tendsto.comp hy_lim) hw_lim
    rw [h2]; dsimp [v]; rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  exact ⟨v, hv_mem, hv_ne, hSv⟩

/-- **Weak Krein–Rutman Theorem (Krein–Rutman 1948 / Bonsall 1958)**: for any compact positive
operator `T` on a real Banach space `E` preserving a salient proper cone `K` with nonempty interior
and `0 < opSpecRadius T`, `opSpecRadius T` is an eigenvalue admitting both a nonzero primal
eigenvector `v ∈ K` and a nonzero dual eigenvector `φ ∈ dualCone K` of `clmDual T`, with no
normality assumption on `K`. Adapts the compact-operator spectral framework of [brezis2011] and
[evans2010] to proper cones. -/
@[main_result, cite brezis2011 "Ch. 6 (Compact positive operators)" (relation := adapted)]
theorem krein_rutman_weak {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    (hsolid : (interior (K : Set E)).Nonempty)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : ∀ x ∈ K, T x ∈ K)
    (hr : 0 < opSpecRadius T) :
    (∃ v ∈ K, v ≠ 0 ∧ T v = opSpecRadius T • v) ∧
      (∃ φ ∈ dualCone K, φ ≠ 0 ∧ clmDual T φ = opSpecRadius T • φ) := by
  set r : ℝ := opSpecRadius T
  obtain ⟨u, hu⟩ := hsolid
  have hpick : ∀ k : ℕ, ∃ lam ∈ Ioc r (r + ((k : ℝ) + 1)⁻¹),
      ((k : ℝ) + 1) < ‖Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u‖ := by
    intro k
    by_contra h
    push Not at h
    have hcont : ContinuousOn (fun lam : ℝ ↦ ‖Ring.inverse (lam • (1 : E →L[ℝ] E) - T) u‖)
        (Icc (r + ((k : ℝ) + 1)⁻¹) (r + 1)) := fun lam hlam ↦ by
      have hpos_k : (0 : ℝ) < ((k : ℝ) + 1)⁻¹ := by positivity
      have hlam_gt : r < lam := lt_of_lt_of_le (by linarith) hlam.1
      have hunit : IsUnit (lam • (1 : E →L[ℝ] E) - T) := isUnit_smul_one_sub_of_gt hlam_gt
      have hlin : ContinuousAt (fun t : ℝ ↦ t • (1 : E →L[ℝ] E) - T) lam := by fun_prop
      have hinv : ContinuousAt (fun t : ℝ ↦ Ring.inverse (t • (1 : E →L[ℝ] E) - T)) lam := by
        have hri : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → (E →L[ℝ] E))
            (lam • (1 : E →L[ℝ] E) - T) := by
          rw [← hunit.unit_spec]
          exact (hasFDerivAt_ringInverse (𝕜 := ℝ) hunit.unit).continuousAt
        exact hri.comp (f := fun t : ℝ ↦ t • (1 : E →L[ℝ] E) - T) hlin
      exact ((ContinuousLinearMap.apply ℝ E u).continuous.continuousAt.comp hinv).norm
        |>.continuousWithinAt
    obtain ⟨M₂, hM₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    apply unbounded_resolvent_on_interior hsal hu hT hpos hr
    refine ⟨max ((k : ℝ) + 1) M₂, fun lam hlam ↦ ?_⟩
    by_cases hle : lam ≤ r + ((k : ℝ) + 1)⁻¹
    · exact (h lam ⟨hlam.1, hle⟩).trans (le_max_left _ _)
    · push Not at hle
      exact (le_abs_self _).trans
        ((by simpa using hM₂ lam ⟨hle.le, hlam.2⟩ : |‖_‖| ≤ M₂).trans (le_max_right _ _))
  choose lam hlam_mem hlam_big using hpick
  have hlam_lim : Tendsto lam atTop (𝓝 r) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using tendsto_const_nhds.add tendsto_inv_nat_add_one)
      (fun k ↦ (hlam_mem k).1.le) (fun k ↦ (hlam_mem k).2)
  let y : ℕ → E := fun k ↦
    ‖Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) u‖⁻¹ •
      Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) u
  have hy_pos_norm : ∀ k, 0 < ‖Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) u‖ := fun k ↦
    lt_trans (by positivity) (hlam_big k)
  have hy_mem : ∀ k, y k ∈ K := fun k ↦
    K.smul_mem (resolvent_mem_cone hpos (hlam_mem k).1 (interior_subset hu))
      (inv_nonneg.mpr (hy_pos_norm k).le)
  have hy_norm : ∀ k, ‖y k‖ = 1 := fun k ↦ by
    dsimp [y]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hy_pos_norm k)),
      inv_mul_cancel₀ (hy_pos_norm k).ne']
  have hres_lim : Tendsto (fun k ↦ (lam k • (1 : E →L[ℝ] E) - T) (y k)) atTop (𝓝 0) := by
    have heq : (fun k ↦ (lam k • (1 : E →L[ℝ] E) - T) (y k)) =
        fun k ↦ ‖Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) u‖⁻¹ • u := by
      ext k; dsimp [y]; rw [map_smul]
      obtain ⟨uk, huk⟩ := isUnit_smul_one_sub_of_gt (hlam_mem k).1
      rw [← huk, Ring.inverse_unit uk]
      congr 1
      exact congrArg (fun S : E →L[ℝ] E ↦ S u) uk.mul_inv
    rw [heq]
    have hnorm_zero : Tendsto (fun k ↦ ‖Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) u‖⁻¹)
        atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ inv_nonneg.mpr (hy_pos_norm k).le)
        (fun k ↦ inv_anti₀ (by positivity) (hlam_big k).le) tendsto_inv_nat_add_one
    simpa using hnorm_zero.smul_const u
  obtain ⟨v, hv_mem, hv_ne, hv_eig⟩ :=
    exists_cone_eigenvec_of_approx hT hr hlam_lim hy_mem hy_norm hres_lim
  -- Dual eigenvector via `isCompactOperator_dualMap` and the dual resolvent on `φ₀ ∈ dualCone K`.
  obtain ⟨φ₀, hφ₀_mem, hφ₀_pos⟩ := exists_dualCone_pos_of_ne_zero hsal hv_mem hv_ne
  let μ : ℕ → ℝ := fun k ↦ r + ((k : ℝ) + 1)⁻¹
  have hμ_gt : ∀ k, r < μ k := fun k ↦ by
    dsimp [μ]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
  have hμ_lim : Tendsto μ atTop (𝓝 r) := by
    simpa [μ] using tendsto_const_nhds.add tendsto_inv_nat_add_one
  let ψ_raw : ℕ → StrongDual ℝ E := fun k ↦
    Ring.inverse (μ k • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) φ₀
  have hψ_lower : ∀ k : ℕ, (((k : ℝ) + 1) * φ₀ v) / ‖v‖ ≤ ‖ψ_raw k‖ := fun k ↦ by
    have hne : μ k - r ≠ 0 := by
      dsimp [μ]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
    have hval : ψ_raw k v = ((k : ℝ) + 1) * φ₀ v := by
      dsimp [ψ_raw]
      rw [← clmDual_resolvent (hμ_gt k), clmDual_apply,
        resolvent_apply_eigenvec (hμ_gt k) hv_eig hne]
      simp [μ, map_smul, smul_eq_mul]
    refine (div_le_iff₀ (norm_pos_iff.mpr hv_ne)).mpr ?_
    calc ((k : ℝ) + 1) * φ₀ v = ψ_raw k v := hval.symm
      _ ≤ ‖ψ_raw k v‖ := le_abs_self _
      _ ≤ ‖ψ_raw k‖ * ‖v‖ := (ψ_raw k).le_opNorm v
  have hψ_pos : ∀ k : ℕ, 0 < ‖ψ_raw k‖ := fun k ↦
    lt_of_lt_of_le (div_pos (mul_pos (by positivity) hφ₀_pos) (norm_pos_iff.mpr hv_ne))
      (hψ_lower k)
  let ψ : ℕ → StrongDual ℝ E := fun k ↦ ‖ψ_raw k‖⁻¹ • ψ_raw k
  have hψ_mem : ∀ k, ψ k ∈ dualCone K := fun k ↦
    (dualCone K).smul_mem (dual_resolvent_mem_dualCone hpos (hμ_gt k) hφ₀_mem)
      (inv_nonneg.mpr (hψ_pos k).le)
  have hψ_norm : ∀ k, ‖ψ k‖ = 1 := fun k ↦ by
    dsimp [ψ]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hψ_pos k)),
      inv_mul_cancel₀ (hψ_pos k).ne']
  have hψ_res : Tendsto (fun k ↦
      (μ k • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) (ψ k)) atTop (𝓝 0) := by
    have heq : (fun k ↦
        (μ k • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) (ψ k)) =
        fun k ↦ ‖ψ_raw k‖⁻¹ • φ₀ := by
      ext k; dsimp [ψ, ψ_raw]; rw [map_smul]
      obtain ⟨uk, huk⟩ := isUnit_smul_one_sub_of_gt (hμ_gt k)
      have hmul : ∀ A B : E →L[ℝ] E, clmDual (A * B) = clmDual B * clmDual A := fun _ _ ↦ by
        ext φ x; rfl
      have hdual_eq : μ k • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T =
          clmDual (uk : E →L[ℝ] E) := by ext φ x; simp [huk]
      rw [← clmDual_resolvent (hμ_gt k), ← huk, Ring.inverse_unit uk, hdual_eq]
      congr 1; congr 1
      change (clmDual (uk : E →L[ℝ] E) * clmDual (↑uk⁻¹ : E →L[ℝ] E)) φ₀ = φ₀
      rw [← hmul, uk.inv_mul, clmDual_one, one_apply_eq_self]
    rw [heq]
    set c₀ : ℝ := φ₀ v / ‖v‖
    have hc₀_pos : 0 < c₀ := div_pos hφ₀_pos (norm_pos_iff.mpr hv_ne)
    have hinv_zero : Tendsto (fun k ↦ ‖ψ_raw k‖⁻¹) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ inv_nonneg.mpr (hψ_pos k).le)
        (fun k ↦ by
          have hk_le : ((k : ℝ) + 1) * c₀ ≤ ‖ψ_raw k‖ := by
            simpa [c₀, mul_div_assoc] using hψ_lower k
          calc ‖ψ_raw k‖⁻¹ ≤ (((k : ℝ) + 1) * c₀)⁻¹ := inv_anti₀ (by positivity) hk_le
            _ = ((k : ℝ) + 1)⁻¹ * c₀⁻¹ := mul_inv _ _)
        (by simpa using tendsto_inv_nat_add_one.mul_const c₀⁻¹)
    simpa using hinv_zero.smul_const φ₀
  obtain ⟨φ, hφ_mem, hφ_ne, hφ_eig⟩ :=
    exists_cone_eigenvec_of_approx (isCompactOperator_dualMap hT) hr hμ_lim hψ_mem hψ_norm hψ_res
  exact ⟨⟨v, hv_mem, hv_ne, hv_eig⟩, ⟨φ, hφ_mem, hφ_ne, hφ_eig⟩⟩

end WeakKreinRutman

/-! ### Section 5: Strong Krein–Rutman Theorem (Jentzsch 1912 / Krein–Rutman 1948) -/

section StrongKreinRutman

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

omit [CompleteSpace E] in
/-- **Positive spectral radius** for a strongly positive operator on a nontrivial salient proper
cone: `0 < opSpecRadius T`. Adapts the cone-order growth argument for strongly positive operators
([brezis2011], Ch. 6). -/
@[main_result, cite brezis2011 "Ch. 6 (Strongly positive operators)" (relation := adapted)]
theorem krein_rutman_pos_radius {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    (hK_ne : ∃ x ∈ K, x ≠ 0)
    {T : E →L[ℝ] E} (hstr : ∀ x ∈ K, x ≠ 0 → T x ∈ interior (K : Set E)) :
    0 < opSpecRadius T := by
  obtain ⟨x, hx, hx0⟩ := hK_ne
  have : Nontrivial E := ⟨x, 0, hx0⟩
  have hpos : ∀ y ∈ K, T y ∈ K := fun y hy ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact interior_subset (hstr y hy hy0)
  set u₀ : E := T x
  have hu₀_int : u₀ ∈ interior (K : Set E) := hstr x hx hx0
  have hu₀_mem : u₀ ∈ K := interior_subset hu₀_int
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ zero_not_mem_interior_of_salient hsal (h ▸ hu₀_int)
  obtain ⟨c, hc_pos, hTu₀_sub⟩ := exists_pos_sub_smul_mem (hstr u₀ hu₀_mem hu₀_ne) u₀
  have hiter : ∀ n : ℕ, (T ^ n) u₀ - c ^ n • u₀ ∈ K := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have heq : (T ^ (n + 1)) u₀ - c ^ (n + 1) • u₀ =
          T ((T ^ n) u₀ - c ^ n • u₀) + c ^ n • (T u₀ - c • u₀) := by
        rw [pow_succ']
        change T ((T ^ n) u₀) - c ^ (n + 1) • u₀ = _
        rw [map_sub, map_smul, smul_sub, smul_smul, pow_succ]; abel
      rw [heq]
      exact K.add_mem (hpos _ ih) (K.smul_mem hTu₀_sub (pow_nonneg hc_pos.le n))
  obtain ⟨φ, hφ_mem, hφ_pos⟩ := exists_dualCone_pos_of_ne_zero hsal hu₀_mem hu₀_ne
  have hbd : ∀ n : ℕ, c ≤ (‖φ‖ * ‖u₀‖ / φ u₀) ^ (((n : ℝ) + 1)⁻¹) *
      ‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹) := fun n ↦ by
    have hge : c ^ (n + 1) * φ u₀ ≤ φ ((T ^ (n + 1)) u₀) := by
      have := hφ_mem _ (hiter (n + 1))
      rw [map_sub, map_smul, smul_eq_mul] at this
      linarith
    have hle : φ ((T ^ (n + 1)) u₀) ≤ ‖φ‖ * ‖u₀‖ * ‖T ^ (n + 1)‖ := by
      calc φ ((T ^ (n + 1)) u₀) ≤ ‖φ ((T ^ (n + 1)) u₀)‖ := le_abs_self _
        _ ≤ ‖φ‖ * ‖(T ^ (n + 1)) u₀‖ := φ.le_opNorm _
        _ ≤ ‖φ‖ * (‖T ^ (n + 1)‖ * ‖u₀‖) :=
            mul_le_mul_of_nonneg_left ((T ^ (n + 1)).le_opNorm u₀) (norm_nonneg φ)
        _ = ‖φ‖ * ‖u₀‖ * ‖T ^ (n + 1)‖ := by ring
    have hcomb : c ^ (n + 1) ≤ (‖φ‖ * ‖u₀‖ / φ u₀) * ‖T ^ (n + 1)‖ := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hφ_pos]; exact hge.trans hle
    have hr_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    calc c = (c ^ (n + 1)) ^ (((n : ℝ) + 1)⁻¹) := by
            rw [← Real.rpow_natCast, show ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 by simp,
              ← Real.rpow_mul hc_pos.le, mul_inv_cancel₀ hr_pos.ne', Real.rpow_one]
      _ ≤ ((‖φ‖ * ‖u₀‖ / φ u₀) * ‖T ^ (n + 1)‖) ^ (((n : ℝ) + 1)⁻¹) :=
            Real.rpow_le_rpow (pow_nonneg hc_pos.le _) hcomb (by positivity)
      _ = (‖φ‖ * ‖u₀‖ / φ u₀) ^ (((n : ℝ) + 1)⁻¹) * ‖T ^ (n + 1)‖ ^ (((n : ℝ) + 1)⁻¹) :=
            Real.mul_rpow (by positivity) (norm_nonneg _)
  have hK_pos : 0 < ‖φ‖ * ‖u₀‖ / φ u₀ :=
    div_pos (mul_pos (norm_pos_iff.mpr fun h ↦ by simp [h] at hφ_pos) (norm_pos_iff.mpr hu₀_ne))
      hφ_pos
  have h1 : Tendsto (fun n : ℕ ↦ (‖φ‖ * ‖u₀‖ / φ u₀) ^ (((n : ℝ) + 1)⁻¹)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.rpow_zero] using
      ((Real.continuous_const_rpow hK_pos.ne').tendsto 0).comp tendsto_inv_nat_add_one
  exact lt_of_lt_of_le hc_pos
    (ge_of_tendsto (by simpa using h1.mul (tendsto_pow_norm_rpow_inv T)) (Eventually.of_forall hbd))

/-- **Strong Krein–Rutman Theorem (Krein–Rutman 1948 / Jentzsch 1912)**:
for a compact strongly positive operator `T` (`∀ x ∈ K, x ≠ 0 → T x ∈ interior (K : Set E)`) on a
real Banach space `E` with a salient proper cone `K` containing a nonzero element, writing
`r := opSpecRadius T`:
1. `0 < r`.
2. There exists a strictly positive eigenvector `v ∈ interior (K : Set E)` with `T v = r • v`.
3. `r` is a simple eigenvalue: `Module.finrank ℝ (LinearMap.ker (r • 1 - T).toLinearMap) = 1`.
4. There exists a strictly positive dual eigenvector `φ ∈ dualCone K`
   (`∀ x ∈ K, x ≠ 0 → 0 < φ x`) with `clmDual T φ = r • φ`, and
   `Module.finrank ℝ (LinearMap.ker (r • 1 - clmDual T).toLinearMap) = 1`
   (reusing `RieszSchauderFredholm.finrank_ker_eq_finrank_ker_dual`).
5. Uniqueness of positive eigenpair: for any `w ∈ K`, `w ≠ 0`, and `μ : ℝ` with `T w = μ • w`,
   we have `μ = r` and `∃ c : ℝ, 0 < c ∧ w = c • v`.

Adapts the compact-operator spectral theory of [brezis2011] and [evans2010] to strongly positive
operators on proper cones. -/
@[main_result, cite brezis2011 "Ch. 6 (Strongly positive compact operators)" (relation := adapted)]
theorem krein_rutman_strong {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    (hK_ne : ∃ x ∈ K, x ≠ 0)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T)
    (hstr : ∀ x ∈ K, x ≠ 0 → T x ∈ interior (K : Set E)) :
    let r := opSpecRadius T
    0 < r ∧
      ∃ v ∈ interior (K : Set E),
        T v = r • v ∧
        Module.finrank ℝ (LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap) = 1 ∧
        (∃ φ ∈ dualCone K,
          (∀ x ∈ K, x ≠ 0 → 0 < φ x) ∧
          clmDual T φ = r • φ ∧
          Module.finrank ℝ
            (LinearMap.ker
              (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) = 1) ∧
        (∀ w ∈ K, w ≠ 0 → ∀ μ : ℝ, T w = μ • w → μ = r ∧ ∃ c : ℝ, 0 < c ∧ w = c • v) := by
  intro r
  have hr : 0 < r := krein_rutman_pos_radius hsal hK_ne hstr
  have hpos : ∀ y ∈ K, T y ∈ K := fun y hy ↦ by
    by_cases hy0 : y = 0
    · simp [hy0]
    · exact interior_subset (hstr y hy hy0)
  have hsolid : (interior (K : Set E)).Nonempty := by
    obtain ⟨x, hx, hx0⟩ := hK_ne; exact ⟨T x, hstr x hx hx0⟩
  obtain ⟨⟨v, hv_mem, hv_ne, hv_eig⟩, ⟨φ, hφ_mem, hφ_ne, hφ_eig⟩⟩ :=
    krein_rutman_weak hsal hsolid hT hpos hr
  have hv_int : v ∈ interior (K : Set E) :=
    mem_interior_of_smul_mem_interior hr (hv_eig ▸ hstr v hv_mem hv_ne)
  have hker_eq : LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap = ℝ ∙ v := by
    refine le_antisymm (fun w hw ↦ ?_) (Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_)
    · have hw_eig : T w = r • w :=
        (sub_eq_zero.mp (by simpa using (hw : (r • (1 : E →L[ℝ] E) - T) w = 0))).symm
      set S : Set ℝ := {t : ℝ | w - t • v ∈ K}
      have hS_ne : S.Nonempty := by
        obtain ⟨ε, hε_pos, hsub⟩ := exists_pos_sub_smul_mem hv_int (-w)
        refine ⟨-ε⁻¹, ?_⟩
        change w - (-ε⁻¹) • v ∈ K
        convert K.smul_mem hsub (inv_nonneg.mpr hε_pos.le) using 1
        simp only [smul_neg, neg_smul, sub_neg_eq_add]
        rw [smul_add, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
        abel
      have hS_bdd : BddAbove S := by
        by_contra hnb
        rw [not_bddAbove_iff] at hnb
        choose t ht_mem ht_big using fun k : ℕ ↦ hnb ((k : ℝ) + 1)
        have hseq_mem : ∀ k : ℕ, (t k)⁻¹ • w - v ∈ K := fun k ↦ by
          have ht_pos : 0 < t k := lt_trans (by positivity) (ht_big k)
          have hsc := K.smul_mem (ht_mem k) (inv_nonneg.mpr ht_pos.le)
          have heq : (t k)⁻¹ • (w - t k • v) = (t k)⁻¹ • w - v := by
            rw [smul_sub, smul_smul, inv_mul_cancel₀ ht_pos.ne', one_smul]
          rwa [heq] at hsc
        have hinv_zero : Tendsto (fun k : ℕ ↦ (t k)⁻¹) atTop (𝓝 0) :=
          squeeze_zero (fun k ↦ inv_nonneg.mpr (lt_trans (by positivity) (ht_big k)).le)
            (fun k ↦ inv_anti₀ (by positivity) (ht_big k).le) tendsto_inv_nat_add_one
        have hlim : Tendsto (fun k : ℕ ↦ (t k)⁻¹ • w - v) atTop (𝓝 (-v)) := by
          simpa using (hinv_zero.smul_const w).sub tendsto_const_nhds
        exact hsal v hv_mem hv_ne (K.isClosed.mem_of_tendsto hlim (Eventually.of_forall hseq_mem))
      have hS_closed : IsClosed S :=
        K.isClosed.preimage (continuous_const.sub (continuous_id.smul continuous_const))
      set t₀ : ℝ := sSup S
      set z : E := w - t₀ • v
      have hz_mem : z ∈ K := hS_closed.csSup_mem hS_ne hS_bdd
      have hz_zero : z = 0 := by
        by_contra hz_ne
        have hz_eig : T z = r • z := by
          dsimp [z]; rw [map_sub, map_smul, hw_eig, hv_eig, smul_sub, smul_comm]
        obtain ⟨ε, hε_pos, hsub⟩ :=
          exists_pos_sub_smul_mem (mem_interior_of_smul_mem_interior hr
            (hz_eig ▸ hstr z hz_mem hz_ne)) v
        have hmem' : t₀ + ε ∈ S := by
          change w - (t₀ + ε) • v ∈ K
          have heq : w - (t₀ + ε) • v = z - ε • v := by dsimp [z]; rw [add_smul]; abel
          rwa [heq]
        linarith [le_csSup hS_bdd hmem']
      exact Submodule.mem_span_singleton.mpr ⟨t₀, (sub_eq_zero.mp hz_zero).symm⟩
    · change (r • (1 : E →L[ℝ] E) - T) v = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, hv_eig, sub_self]
  have hfin : Module.finrank ℝ (LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap) = 1 := by
    rw [hker_eq, finrank_span_singleton hv_ne]
  have hφ_strict : ∀ x ∈ K, x ≠ 0 → 0 < φ x :=
    dual_eigenvec_strictly_pos hr hstr hφ_mem hφ_ne hφ_eig
  have hfin_dual : Module.finrank ℝ
      (LinearMap.ker
        (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) = 1 := by
    have hcomp_s : IsCompactOperator (r⁻¹ • T) := hT.smul r⁻¹
    have hfred := finrank_ker_eq_finrank_ker_dual (T := r⁻¹ • T) hcomp_s
    have hker1 : LinearMap.ker ((1 : E →L[ℝ] E) - r⁻¹ • T).toLinearMap =
        LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap := by
      ext x
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self, sub_eq_zero]
      exact ⟨fun h ↦ by calc r • x = r • (r⁻¹ • T x) := by rw [← h]
          _ = T x := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
        fun h ↦ by calc x = r⁻¹ • (r • x) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          _ = r⁻¹ • T x := by rw [h]⟩
    have hker2 : LinearMap.ker
        ((1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual (r⁻¹ • T)).toLinearMap =
        LinearMap.ker
          (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap := by
      ext ψ
      have hds : clmDual (r⁻¹ • T) = r⁻¹ • clmDual T := by ext η x; simp [clmDual_apply]
      rw [hds]
      simp only [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, sub_apply, smul_apply,
        one_apply_eq_self, sub_eq_zero]
      exact ⟨fun h ↦ by calc r • ψ = r • (r⁻¹ • clmDual T ψ) := by rw [← h]
          _ = clmDual T ψ := by rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul],
        fun h ↦ by calc ψ = r⁻¹ • (r • ψ) := by rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
          _ = r⁻¹ • clmDual T ψ := by rw [h]⟩
    rw [hker1, hker2] at hfred
    rw [← hfred, hfin]
  have huniq : ∀ w ∈ K, w ≠ 0 → ∀ μ : ℝ, T w = μ • w → μ = r ∧ ∃ c : ℝ, 0 < c ∧ w = c • v := by
    intro w hw hw0 μ hwe
    have hφw_pos : 0 < φ w := hφ_strict w hw hw0
    have hμ : μ = r := mul_right_cancel₀ hφw_pos.ne' <| by
      calc μ * φ w = φ (T w) := by rw [hwe, map_smul, smul_eq_mul]
        _ = r * φ w := by simpa [clmDual_apply] using congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) hφ_eig
    have hw_ker : w ∈ LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap := by
      change (r • (1 : E →L[ℝ] E) - T) w = 0
      simp [hwe, hμ]
    rw [hker_eq, Submodule.mem_span_singleton] at hw_ker
    obtain ⟨c, hc_eq⟩ := hw_ker
    have hc_pos : 0 < c := pos_of_mul_pos_left
      (by rwa [← smul_eq_mul, ← map_smul, hc_eq]) (hφ_strict v hv_mem hv_ne).le
    exact ⟨hμ, c, hc_pos, hc_eq.symm⟩
  exact ⟨hr, v, hv_int, hv_eig, hfin, ⟨φ, hφ_mem, hφ_strict, hφ_eig, hfin_dual⟩, huniq⟩

end StrongKreinRutman

end OptimizationDynamics.Foundations.Analysis.Normed.KreinRutmanTheorem
