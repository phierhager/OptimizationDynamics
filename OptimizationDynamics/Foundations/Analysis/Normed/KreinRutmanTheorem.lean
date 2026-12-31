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
import Mathlib.Analysis.Normed.Module.RieszLemma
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
`spectrum.gelfand_formula`, `IsCompactOperator.hasEigenvalue_iff_mem_spectrum`,
`riesz_lemma_of_lt_one`, and `RieszSchauderFredholm` (`isCompactOperator_dualMap`,
`finrank_ker_eq_finrank_ker_dual`, `finite_non_injective_eigenvals`):

1. **Dual Cone and Interior Domination**: `dualCone K`, `exists_dualCone_pos_of_ne_zero`,
   `salient_dualCone`, `dual_eigenvec_strictly_pos`.
2. **Spectral Radius and Positive Neumann Resolvent**: `opSpecRadius T`,
   `tendsto_pow_norm_rpow_inv` (Fekete's limit), `hasSum_neumann_resolvent`, `resolvent_mem_cone`,
   and `resolvent_anti_cone`.
3. **Weak Krein–Rutman Theorem (`krein_rutman_weak`)**: for any salient **total** proper cone
   `closure ((K : Set E) - (K : Set E)) = Set.univ` (covering `L^p₊`, `ℓ^p₊`, `c₀₊` where
   `interior K = ∅`), via isometric complexification `Complexification E`, Riesz finite-ascent
   decomposition on `{|z| = r}`, and leading-pole comparison on `(lam - r)^m • R(lam)`. Requires no
   normality or solidness assumption on `K`, and yields both a primal eigenvector `v ∈ K \ {0}` and
   a dual eigenvector `φ ∈ dualCone K \ {0}`. `krein_rutman_weak_of_solid` is retained as a
   corollary.
4. **Strong Krein–Rutman Theorem (`krein_rutman_pos_radius`, `krein_rutman_strong`)**:
   positivity of `r := opSpecRadius T`, eigenvector `v ∈ interior (K : Set E)`, geometric AND
   algebraic simplicity (`finrank ker (r • 1 - T) = 1` and `ker ((r • 1 - T)^2) = ker (r • 1 - T)`),
   strictly positive dual eigenvector with geometric and algebraic simplicity (via
   `finrank_ker_eq_finrank_ker_dual`), and uniqueness of the positive eigenpair up to positive
   scaling.

Note on citations: [brezis2011] and [evans2010] provide the Banach-space functional-analytic and
compact-operator spectral framework adapted here to positive operators on proper cones (primary
references Krein–Rutman 1948 / Deimling 1985 Ch. 19 are not yet in `docs/references.bib`).
-/

@[expose] public section

set_option linter.style.longFile 2800

noncomputable section

open Metric Set Filter Topology Module
open scoped BigOperators ENNReal NNReal Pointwise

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

/-! #### Riesz finite-ascent decomposition and leading-pole limit for compact operators -/

section RieszAscent

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

omit [CompleteSpace F] in
private lemma exists_compact_pow_id_sub {S : F →L[ℂ] F} (hS : IsCompactOperator S) :
    ∀ m : ℕ, ∃ K : F →L[ℂ] F, IsCompactOperator K ∧
      ((1 : F →L[ℂ] F) - S) ^ m = 1 - K
  | 0 => ⟨0, isCompactOperator_zero, by simp⟩
  | m + 1 => by
    obtain ⟨K, hK, hpow⟩ := exists_compact_pow_id_sub hS m
    refine ⟨K + S - K * S, (hK.add hS).sub (hK.comp_clm S), ?_⟩
    rw [pow_succ, hpow]
    noncomm_ring

omit [CompleteSpace F] in
private lemma exists_compact_pow_sub {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (m : ℕ) :
    ∃ K : F →L[ℂ] F, IsCompactOperator K ∧
      (z₀ • (1 : F →L[ℂ] F) - S) ^ m = z₀ ^ m • ((1 : F →L[ℂ] F) - K) := by
  have heq : z₀ • (1 : F →L[ℂ] F) - S = z₀ • ((1 : F →L[ℂ] F) - z₀⁻¹ • S) := by
    rw [smul_sub, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
  obtain ⟨K, hK, hpow⟩ := exists_compact_pow_id_sub (S := z₀⁻¹ • S) (hS.smul z₀⁻¹) m
  refine ⟨K, hK, ?_⟩
  rw [heq, smul_pow, hpow]

omit [CompleteSpace F] in
private lemma isClosed_ker_pow (A : F →L[ℂ] F) (n : ℕ) :
    IsClosed (LinearMap.ker (A ^ n).toLinearMap : Set F) := by
  change IsClosed ((A ^ n) ⁻¹' {0})
  exact isClosed_singleton.preimage (A ^ n).continuous

omit [CompleteSpace F] in
private lemma exists_finite_ascent {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ∃ m : ℕ, LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ (m + 1)).toLinearMap =
      LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ m).toLinearMap := by
  set A : F →L[ℂ] F := z₀ • (1 : F →L[ℂ] F) - S
  by_contra hall
  push Not at hall
  have hpick : ∀ n : ℕ, ∃ x : F, x ∈ LinearMap.ker (A ^ (n + 1)).toLinearMap ∧
      ‖x‖ = 1 ∧ ∀ y ∈ LinearMap.ker (A ^ n).toLinearMap, (1 / 2 : ℝ) ≤ ‖x - y‖ := fun n ↦ by
    let M₁ : Submodule ℂ F := LinearMap.ker (A ^ (n + 1)).toLinearMap
    let M₀ : Submodule ℂ F := LinearMap.ker (A ^ n).toLinearMap
    have hsub : M₀ ≤ M₁ := fun x hx ↦ by
      change (A ^ (n + 1)) x = 0
      rw [pow_succ']
      change A ((A ^ n) x) = 0
      rw [show (A ^ n) x = 0 from hx, map_zero]
    have hne : M₀ ≠ M₁ := (hall n).symm
    have hnot : ∃ x : M₁, x ∉ M₀.comap M₁.subtype := by
      by_contra h; push Not at h
      exact hne (le_antisymm hsub fun x hx ↦ h ⟨x, hx⟩)
    have hcl : IsClosed (M₀.comap M₁.subtype : Set M₁) :=
      (isClosed_ker_pow A n).preimage continuous_subtype_val
    obtain ⟨⟨x, hx1⟩, _, hxnorm, hdist⟩ :=
      riesz_lemma_of_lt_one hcl hnot (show (1 / 2 : ℝ) < 1 by norm_num)
    exact ⟨x, hx1, hxnorm, fun y hy ↦ hdist ⟨y, hsub hy⟩ hy⟩
  choose x hx_ker hx_norm hx_dist using hpick
  obtain ⟨Kc, hKc, hKc_sub⟩ := hS.image_closedBall_subset_compact 1
  obtain ⟨w, _, σ, hσ_mono, hw_lim⟩ :=
    hKc.tendsto_subseq (x := fun n ↦ S (x n)) fun n ↦
      hKc_sub ⟨x n, by simp [mem_closedBall, dist_zero_right, hx_norm n], rfl⟩
  have hsep : ∀ k l : ℕ, k < l → ‖z₀‖ / 2 ≤ ‖S (x (σ l)) - S (x (σ k))‖ := fun k l hkl ↦ by
    set n := σ l
    set j := σ k
    have hjn : j < n := hσ_mono hkl
    have hAxn : A (x n) ∈ LinearMap.ker (A ^ n).toLinearMap := by
      change (A ^ n) (A (x n)) = 0
      have : (A ^ n) (A (x n)) = (A ^ (n + 1)) (x n) := by rw [pow_succ]; rfl
      rw [this]; exact hx_ker n
    have hxj : x j ∈ LinearMap.ker (A ^ n).toLinearMap := by
      have hle : j + 1 ≤ n := hjn
      have : ∀ t : ℕ, x j ∈ LinearMap.ker (A ^ (j + 1 + t)).toLinearMap := fun t ↦ by
        induction t with
        | zero => simpa using hx_ker j
        | succ t iht =>
          change (A ^ (j + 1 + t + 1)) (x j) = 0
          rw [pow_succ']
          change A ((A ^ (j + 1 + t)) (x j)) = 0
          rw [show (A ^ (j + 1 + t)) (x j) = 0 from iht, map_zero]
      have h := this (n - (j + 1))
      rwa [Nat.add_sub_cancel' hle] at h
    have hAxj : A (x j) ∈ LinearMap.ker (A ^ n).toLinearMap := by
      change (A ^ n) (A (x j)) = 0
      have : (A ^ n) (A (x j)) = (A ^ (n + 1)) (x j) := by rw [pow_succ]; rfl
      rw [this]
      change (A ^ (n + 1)) (x j) = 0
      rw [pow_succ']
      change A ((A ^ n) (x j)) = 0
      rw [show (A ^ n) (x j) = 0 from hxj, map_zero]
    let y : F := x j + z₀⁻¹ • A (x n) - z₀⁻¹ • A (x j)
    have hy_mem : y ∈ LinearMap.ker (A ^ n).toLinearMap :=
      (LinearMap.ker (A ^ n).toLinearMap).sub_mem
        ((LinearMap.ker (A ^ n).toLinearMap).add_mem hxj (Submodule.smul_mem _ _ hAxn))
        (Submodule.smul_mem _ _ hAxj)
    have heq : S (x n) - S (x j) = z₀ • (x n - y) := by
      dsimp [y, A]
      simp only [sub_apply, smul_apply, one_apply_eq_self, smul_sub, smul_add, smul_smul,
        inv_mul_cancel₀ hz₀, mul_inv_cancel₀ hz₀, one_smul]
      abel
    rw [heq, norm_smul]
    calc ‖z₀‖ / 2 = ‖z₀‖ * (1 / 2) := by ring
      _ ≤ ‖z₀‖ * ‖x n - y‖ := mul_le_mul_of_nonneg_left (hx_dist n y hy_mem) (norm_nonneg z₀)
  have hz_pos : 0 < ‖z₀‖ / 2 := by positivity
  have hcauchy : ∀ᶠ k in atTop, ‖S (x (σ k)) - w‖ < ‖z₀‖ / 4 := by
    have := Metric.tendsto_atTop.mp hw_lim (‖z₀‖ / 4) (by positivity)
    exact Filter.eventually_atTop.mpr (let ⟨N, hN⟩ := this; ⟨N, fun k hk ↦ by
      simpa [dist_eq_norm] using hN k hk⟩)
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp hcauchy
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  have htri : ‖S (x (σ (N + 1))) - S (x (σ N))‖ < ‖z₀‖ / 2 :=
    calc ‖S (x (σ (N + 1))) - S (x (σ N))‖
        = ‖(S (x (σ (N + 1))) - w) - (S (x (σ N)) - w)‖ := by congr 1; abel
      _ ≤ ‖S (x (σ (N + 1))) - w‖ + ‖S (x (σ N)) - w‖ := norm_sub_le _ _
      _ < ‖z₀‖ / 4 + ‖z₀‖ / 4 := add_lt_add h2 h1
      _ = ‖z₀‖ / 2 := by ring
  linarith [hsep N (N + 1) (Nat.lt_succ_self N)]

private def specAscent {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) : ℕ := by
  classical
  exact Nat.find (exists_finite_ascent hS hz₀)

omit [CompleteSpace F] in
private lemma specAscent_spec {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    let m := specAscent hS hz₀
    LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ (m + 1)).toLinearMap =
      LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ m).toLinearMap := by
  classical
  exact Nat.find_spec (exists_finite_ascent hS hz₀)

omit [CompleteSpace F] in
private lemma specAscent_ker_pow_eq {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (k : ℕ) :
    LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ (specAscent hS hz₀ + k)).toLinearMap =
      LinearMap.ker ((z₀ • (1 : F →L[ℂ] F) - S) ^ specAscent hS hz₀).toLinearMap := by
  set A : F →L[ℂ] F := z₀ • (1 : F →L[ℂ] F) - S
  set m := specAscent hS hz₀
  induction k with
  | zero => simp
  | succ k ih =>
    ext x
    have hstep : x ∈ LinearMap.ker (A ^ (m + k + 1)).toLinearMap ↔
        x ∈ LinearMap.ker (A ^ (m + k)).toLinearMap := by
      constructor
      · intro hx
        have hx' : (A ^ k) x ∈ LinearMap.ker (A ^ (m + 1)).toLinearMap := by
          change (A ^ (m + 1)) ((A ^ k) x) = 0
          rw [show (A ^ (m + 1)) ((A ^ k) x) = (A ^ (m + 1) * A ^ k) x from rfl,
            ← pow_add, show m + 1 + k = m + k + 1 by omega]
          exact hx
        rw [specAscent_spec hS hz₀] at hx'
        change (A ^ (m + k)) x = 0
        rw [show (A ^ (m + k)) x = (A ^ m) ((A ^ k) x) by rw [pow_add]; rfl]
        exact hx'
      · intro hx
        change (A ^ (m + k + 1)) x = 0
        rw [pow_succ']
        change A ((A ^ (m + k)) x) = 0
        rw [show (A ^ (m + k)) x = 0 from hx, map_zero]
    exact hstep.trans (SetLike.ext_iff.mp ih x)

private lemma specAscent_pos_of_mem_spectrum {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (hmem : z₀ ∈ spectrum ℂ S) :
    1 ≤ specAscent hS hz₀ := by
  by_contra h0
  have hm0 : specAscent hS hz₀ = 0 := by omega
  have hker := specAscent_spec hS hz₀
  dsimp only at hker
  rw [hm0, zero_add, pow_one, pow_zero] at hker
  have hinj : Function.Injective (z₀ • (1 : F →L[ℂ] F) - S) := by
    rw [show Function.Injective (z₀ • (1 : F →L[ℂ] F) - S) ↔
      LinearMap.ker (z₀ • (1 : F →L[ℂ] F) - S).toLinearMap = ⊥ from LinearMap.ker_eq_bot.symm]
    exact hker.trans (by ext x; simp [LinearMap.mem_ker])
  have hinj' : Function.Injective ((1 : F →L[ℂ] F) - z₀⁻¹ • S) := fun x y hxy ↦
    hinj <| by
      have := congrArg (fun v : F ↦ z₀ • v) hxy
      simpa [smul_sub, smul_smul, mul_inv_cancel₀ hz₀] using this
  have hunit' : IsUnit ((1 : F →L[ℂ] F) - z₀⁻¹ • S) :=
    (isUnit_iff_injective_id_sub (hS.smul z₀⁻¹)).mpr hinj'
  have hunit : IsUnit (z₀ • (1 : F →L[ℂ] F) - S) := by
    have heq : z₀ • (1 : F →L[ℂ] F) - S = z₀ • ((1 : F →L[ℂ] F) - z₀⁻¹ • S) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
    rw [heq]
    exact (Ne.isUnit hz₀).map (algebraMap ℂ (F →L[ℂ] F)) |>.mul hunit'
  exact hmem (spectrum.mem_resolventSet_iff.mpr
    (by simpa [Algebra.algebraMap_eq_smul_one] using hunit))

private lemma riesz_pole_limit {S : F →L[ℂ] F} (hS : IsCompactOperator S)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) {k : ℕ} (hk_pos : 1 ≤ k) (hk : specAscent hS hz₀ ≤ k) :
    ∃ P : F →L[ℂ] F,
      (∀ (seq : ℕ → ℂ), Tendsto seq atTop (𝓝 z₀) →
        (∀ n, seq n ≠ z₀ ∧ IsUnit (seq n • (1 : F →L[ℂ] F) - S)) →
        Tendsto (fun n ↦ (seq n - z₀) ^ k • Ring.inverse (seq n • (1 : F →L[ℂ] F) - S))
          atTop (𝓝 P)) ∧
      (specAscent hS hz₀ < k → P = 0) ∧
      (1 ≤ specAscent hS hz₀ → k = specAscent hS hz₀ → P ≠ 0) := by
  set A : F →L[ℂ] F := z₀ • (1 : F →L[ℂ] F) - S
  set m : ℕ := specAscent hS hz₀
  set M : Submodule ℂ F := LinearMap.ker (A ^ m).toLinearMap
  set N : Submodule ℂ F := LinearMap.range (A ^ m).toLinearMap
  obtain ⟨K, hK, hAm_eq⟩ := exists_compact_pow_sub hS hz₀ m
  have hM_cl : IsClosed (M : Set F) := isClosed_ker_pow A m
  have hN_cl : IsClosed (N : Set F) := by
    have heq : (N : Set F) = LinearMap.range ((1 : F →L[ℂ] F) - K).toLinearMap := by
      ext y; constructor
      · rintro ⟨x, hx⟩
        refine ⟨z₀ ^ m • x, ?_⟩
        change ((1 : F →L[ℂ] F) - K) (z₀ ^ m • x) = y
        rw [map_smul, ← show (z₀ ^ m • ((1 : F →L[ℂ] F) - K)) x = y by rw [← hAm_eq]; exact hx]
        rfl
      · rintro ⟨x, hx⟩
        refine ⟨(z₀ ^ m)⁻¹ • x, ?_⟩
        change (A ^ m) ((z₀ ^ m)⁻¹ • x) = y
        rw [hAm_eq, map_smul]
        change (z₀ ^ m)⁻¹ • (z₀ ^ m • ((1 : F →L[ℂ] F) - K) x) = y
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero m hz₀), one_smul]
        exact hx
    rw [heq]
    exact isClosed_range_id_sub hK
  have : CompleteSpace M := hM_cl.completeSpace_coe
  have : CompleteSpace N := hN_cl.completeSpace_coe
  have hA_M : ∀ x ∈ M, A x ∈ M := fun x hx ↦ by
    change (A ^ m) (A x) = 0
    have : (A ^ m) (A x) = A ((A ^ m) x) := by
      change (A ^ m * A) x = (A * A ^ m) x; rw [← pow_succ, pow_succ']
    rw [this, show (A ^ m) x = 0 from hx, map_zero]
  have hA_N : ∀ y ∈ N, A y ∈ N := fun y ⟨x, hx⟩ ↦
    ⟨A x, by
      change (A ^ m) (A x) = A y
      rw [← hx]
      change (A ^ m * A) x = (A * A ^ m) x; rw [← pow_succ, pow_succ']⟩
  have hK_N : ∀ y ∈ N, K y ∈ N := fun y hy ↦ by
    have hAm_y : (A ^ m) y ∈ N := ⟨y, rfl⟩
    have heq : (z₀ ^ m) • (y - K y) = (A ^ m) y := by rw [hAm_eq]; rfl
    have hsub : y - K y ∈ N := by
      have h1 : (z₀ ^ m)⁻¹ • (z₀ ^ m • (y - K y)) = y - K y := by
        rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero m hz₀), one_smul]
      rw [← h1, heq]
      exact N.smul_mem (z₀ ^ m)⁻¹ hAm_y
    have : K y = y - (y - K y) := by abel
    rw [this]; exact N.sub_mem hy hsub
  let KN : N →L[ℂ] N := LinearMap.mkContinuous
    { toFun := fun y : N ↦ ⟨K y.1, hK_N y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add K _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    ‖K‖ fun y ↦ K.le_opNorm y.1
  have hK_res_c : IsCompactOperator KN := by
    obtain ⟨Kc, hKc, hKc_sub⟩ := hK.image_closedBall_subset_compact 1
    refine ⟨((↑) : N → F) ⁻¹' Kc, hN_cl.isClosedEmbedding_subtypeVal.isCompact_preimage hKc, ?_⟩
    exact mem_of_superset (closedBall_mem_nhds (0 : N) zero_lt_one) fun y hy ↦
      hKc_sub ⟨y.1, by simpa [mem_closedBall, dist_zero_right] using hy, rfl⟩
  have hdisj : M ⊓ N = ⊥ := eq_bot_iff.mpr fun y ⟨hyM, x, hx⟩ ↦ by
    have hx_ker : x ∈ LinearMap.ker (A ^ (m + m)).toLinearMap := by
      change (A ^ (m + m)) x = 0
      rw [pow_add]
      change (A ^ m) ((A ^ m) x) = 0
      have hxy : (A ^ m) x = y := hx
      rw [hxy]; exact hyM
    rw [specAscent_ker_pow_eq hS hz₀ m] at hx_ker
    change y = 0; rw [← hx]; exact hx_ker
  have hAm_N_surj : Function.Surjective ((1 : N →L[ℂ] N) - KN) := by
    refine (injective_iff_surjective_id_sub hK_res_c).mp fun y₁ y₂ h ↦ Subtype.ext ?_
    have h0 : ((1 : N →L[ℂ] N) - KN) (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
    have hAm0 : (A ^ m) (y₁.1 - y₂.1) = 0 := by
      rw [hAm_eq]
      change z₀ ^ m • (((1 : N →L[ℂ] N) - KN) (y₁ - y₂)).1 = 0
      rw [h0]; simp
    have hmem : y₁.1 - y₂.1 ∈ M ⊓ N := ⟨hAm0, N.sub_mem y₁.2 y₂.2⟩
    rw [hdisj] at hmem
    exact sub_eq_zero.mp hmem
  have hcompl : IsCompl M N := by
    refine ⟨disjoint_iff.mpr hdisj, codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
    obtain ⟨y, hy⟩ := hAm_N_surj ⟨(z₀ ^ m)⁻¹ • (A ^ m) x, N.smul_mem _ ⟨x, rfl⟩⟩
    have hAmy : (A ^ m) y.1 = (A ^ m) x :=
      calc (A ^ m) y.1
          = (z₀ ^ m • ((1 : F →L[ℂ] F) - K)) y.1 := by rw [hAm_eq]
        _ = z₀ ^ m • (((1 : N →L[ℂ] N) - KN) y).1 := rfl
        _ = z₀ ^ m • ((z₀ ^ m)⁻¹ • (A ^ m) x) := by rw [hy]
        _ = (A ^ m) x := by rw [smul_smul, mul_inv_cancel₀ (pow_ne_zero m hz₀), one_smul]
    have hx_sub : x - y.1 ∈ M := by
      change (A ^ m) (x - y.1) = 0; rw [map_sub, hAmy, sub_self]
    have : x = (x - y.1) + y.1 := by abel
    rw [this]; exact Submodule.add_mem_sup hx_sub y.2
  -- Continuous projection `Q` onto `M` along `N` via Open Mapping Theorem.
  let addMap : (M × N) →L[ℂ] F := M.subtypeL.coprod N.subtypeL
  have hker_add : addMap.ker = ⊥ := eq_bot_iff.mpr fun ⟨u, v⟩ huv ↦ by
    have h0 : u.1 + v.1 = 0 := huv
    have hu_eq : u.1 = -v.1 := eq_neg_of_add_eq_zero_left h0
    have hmem : u.1 ∈ M ⊓ N := ⟨u.2, hu_eq ▸ N.neg_mem v.2⟩
    rw [hdisj] at hmem
    have hu0 : u.1 = 0 := hmem
    have hv0 : v.1 = 0 := by rwa [hu0, zero_add] at h0
    exact Prod.ext (Subtype.ext hu0) (Subtype.ext hv0)
  have hsurj_add : addMap.range = ⊤ := eq_top_iff.mpr fun x _ ↦ by
    have hx : x ∈ M ⊔ N := hcompl.codisjoint.eq_top ▸ trivial
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp hx
    exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  let eMN : (M × N) ≃L[ℂ] F := ContinuousLinearEquiv.ofBijective addMap hker_add hsurj_add
  let Q : F →L[ℂ] F :=
    M.subtypeL.comp ((ContinuousLinearMap.fst ℂ M N).comp eMN.symm.toContinuousLinearMap)
  have hQ_mem : ∀ x : F, Q x ∈ M := fun x ↦ (eMN.symm x).1.2
  have h1Q_mem : ∀ x : F, x - Q x ∈ N := fun x ↦ by
    have hsum : (eMN.symm x).1.1 + (eMN.symm x).2.1 = x := eMN.apply_symm_apply x
    have hsub : x - Q x = (eMN.symm x).2.1 := by
      have : Q x = (eMN.symm x).1.1 := rfl
      rw [this]; exact (eq_sub_of_add_eq' hsum).symm
    rw [hsub]; exact (eMN.symm x).2.2
  have hQ_eq_self : ∀ x ∈ M, Q x = x := fun x hx ↦ by
    have h : eMN (⟨x, hx⟩, 0) = x := by simp [eMN, addMap]
    change (eMN.symm x).1.1 = x
    calc (eMN.symm x).1.1
        = (eMN.symm (eMN (⟨x, hx⟩, 0))).1.1 := by rw [h]
      _ = x := by rw [eMN.symm_apply_apply]
  have hQ_eq_zero : ∀ y ∈ N, Q y = 0 := fun y hy ↦ by
    have h : eMN (0, ⟨y, hy⟩) = y := by simp [eMN, addMap]
    change (eMN.symm y).1.1 = 0
    calc (eMN.symm y).1.1
        = (eMN.symm (eMN (0, ⟨y, hy⟩))).1.1 := by rw [h]
      _ = 0 := by rw [eMN.symm_apply_apply]; rfl
  -- Invertibility of `A|_N : N →L[ℂ] N`.
  have hSN : ∀ y ∈ N, S y ∈ N := fun y hy ↦ by
    have : S y = z₀ • y - A y := by
      dsimp [A]; rw [sub_apply, smul_apply, one_apply_eq_self]; abel
    rw [this]; exact N.sub_mem (N.smul_mem z₀ hy) (hA_N y hy)
  let SN : N →L[ℂ] N := LinearMap.mkContinuous
    { toFun := fun y : N ↦ ⟨S y.1, hSN y.1 y.2⟩
      map_add' := fun _ _ ↦ Subtype.ext (map_add S _ _)
      map_smul' := fun _ _ ↦ Subtype.ext (by simp) }
    ‖S‖ fun y ↦ S.le_opNorm y.1
  have hSN_c : IsCompactOperator SN := by
    obtain ⟨Kc, hKc, hKc_sub⟩ := hS.image_closedBall_subset_compact 1
    refine ⟨((↑) : N → F) ⁻¹' Kc, hN_cl.isClosedEmbedding_subtypeVal.isCompact_preimage hKc, ?_⟩
    exact mem_of_superset (closedBall_mem_nhds (0 : N) zero_lt_one) fun y hy ↦
      hKc_sub ⟨y.1, by simpa [mem_closedBall, dist_zero_right] using hy, rfl⟩
  let AN : N →L[ℂ] N := z₀ • (1 : N →L[ℂ] N) - SN
  have hAN_inj : Function.Injective AN := fun y₁ y₂ h ↦ Subtype.ext <| by
    have h0 : A (y₁.1 - y₂.1) = 0 := by
      have : AN (y₁ - y₂) = 0 := by rw [map_sub, h, sub_self]
      exact congrArg Subtype.val this
    obtain ⟨x, hx⟩ := N.sub_mem y₁.2 y₂.2
    have hxy : (A ^ m) x = y₁.1 - y₂.1 := hx
    have hx_ker : x ∈ LinearMap.ker (A ^ (m + 1)).toLinearMap := by
      change (A ^ (m + 1)) x = 0; rw [pow_succ']
      change A ((A ^ m) x) = 0; rw [hxy, h0]
    rw [specAscent_spec hS hz₀] at hx_ker
    have : y₁.1 - y₂.1 = 0 := by rw [← hxy]; exact hx_ker
    exact sub_eq_zero.mp this
  have hAN_unit : IsUnit AN := by
    have heq : AN = z₀ • ((1 : N →L[ℂ] N) - z₀⁻¹ • SN) := by
      rw [smul_sub, smul_smul, mul_inv_cancel₀ hz₀, one_smul]
    rw [heq]
    have hinj' : Function.Injective ((1 : N →L[ℂ] N) - z₀⁻¹ • SN) := fun y₁ y₂ h ↦
      hAN_inj (by
        have := congrArg (fun v : N ↦ z₀ • v) h
        simpa [AN, smul_sub, smul_smul, mul_inv_cancel₀ hz₀] using this)
    exact ((Ne.isUnit hz₀).map (algebraMap ℂ (N →L[ℂ] N))).mul
      ((isUnit_iff_injective_id_sub (hSN_c.smul z₀⁻¹)).mpr hinj')
  obtain ⟨uN, huN⟩ := hAN_unit
  let P : F →L[ℂ] F :=
    if k = m then (-1 : ℂ) ^ (m - 1) • (A ^ (m - 1) * Q) else 0
  refine ⟨P, ?_, ?_, ?_⟩
  · intro seq hseq hseq_ok
    have hM_part : ∀ (z : ℂ), z ≠ z₀ → IsUnit (z • (1 : F →L[ℂ] F) - S) →
        (z - z₀) ^ k • (Ring.inverse (z • (1 : F →L[ℂ] F) - S) * Q) =
          ∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ j * (z - z₀) ^ (k - 1 - j)) • (A ^ j * Q) := by
      intro z hz hu
      obtain ⟨uz, huz⟩ := hu
      let B : F →L[ℂ] F :=
        ∑ j ∈ Finset.range m, ((-1 : ℂ) ^ j * ((z - z₀) ^ (j + 1))⁻¹) • (A ^ j * Q)
      have hmul_B : (z • (1 : F →L[ℂ] F) - S) * B = Q := by
        have hstep : z • (1 : F →L[ℂ] F) - S = (z - z₀) • 1 + A := by
          dsimp [A]; rw [sub_smul]; abel
        rw [hstep, add_mul, Finset.mul_sum, Finset.mul_sum]
        have h1 : ∑ j ∈ Finset.range m,
            ((z - z₀) • (1 : F →L[ℂ] F)) *
              (((-1 : ℂ) ^ j * ((z - z₀) ^ (j + 1))⁻¹) • (A ^ j * Q)) =
            ∑ j ∈ Finset.range m,
              ((-1 : ℂ) ^ j * ((z - z₀) ^ j)⁻¹) • (A ^ j * Q) :=
          Finset.sum_congr rfl fun j _ ↦ by
            have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
            rw [smul_mul_smul_comm, one_mul]
            congr 1; rw [pow_succ', mul_inv]; field_simp [hne]
        have h2 : ∑ j ∈ Finset.range m,
            A * (((-1 : ℂ) ^ j * ((z - z₀) ^ (j + 1))⁻¹) • (A ^ j * Q)) =
            -∑ j ∈ Finset.range m,
              ((-1 : ℂ) ^ (j + 1) * ((z - z₀) ^ (j + 1))⁻¹) • (A ^ (j + 1) * Q) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [mul_smul_comm, ← mul_assoc, ← pow_succ', pow_succ (-1 : ℂ) j]
          ext x; simp [mul_comm]
        rw [h1, h2, ← sub_eq_add_neg]
        by_cases hm0 : m = 0
        · rw [hm0]; simp only [Finset.range_zero, Finset.sum_empty, sub_self]
          ext x; symm
          have hxm : Q x ∈ M := hQ_mem x
          rw [show M = LinearMap.ker (A ^ 0).toLinearMap by dsimp [M]; rw [hm0]] at hxm
          exact hxm
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          rw [hm', Finset.sum_range_succ' _ m', Finset.sum_range_succ _ m']
          have hAmQ : A ^ (m' + 1) * Q = 0 := by
            ext x
            have hxm : Q x ∈ M := hQ_mem x
            rw [show M = LinearMap.ker (A ^ (m' + 1)).toLinearMap by dsimp [M]; rw [hm']] at hxm
            exact hxm
          simp [hAmQ, pow_zero]
      have hRQ : Ring.inverse (z • (1 : F →L[ℂ] F) - S) * Q = B := by
        calc Ring.inverse (z • (1 : F →L[ℂ] F) - S) * Q
            = Ring.inverse (z • (1 : F →L[ℂ] F) - S) *
                ((z • (1 : F →L[ℂ] F) - S) * B) := by rw [hmul_B]
          _ = (Ring.inverse (z • (1 : F →L[ℂ] F) - S) *
                (z • (1 : F →L[ℂ] F) - S)) * B := (mul_assoc _ _ _).symm
          _ = B := by rw [← huz, Ring.inverse_unit uz, uz.inv_mul, one_mul]
      rw [hRQ, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < m := Finset.mem_range.mp hj
      have hne : z - z₀ ≠ 0 := sub_ne_zero.mpr hz
      rw [smul_smul]
      congr 1
      have hpow_split : (z - z₀) ^ k = (z - z₀) ^ (k - 1 - j) * (z - z₀) ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow_split]; field_simp [hne]
    have hM_lim : Tendsto (fun n ↦
        (seq n - z₀) ^ k • (Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) * Q))
        atTop (𝓝 P) := by
      have heq : (fun n ↦
          (seq n - z₀) ^ k • (Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) * Q)) =
          fun n ↦ ∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ j * (seq n - z₀) ^ (k - 1 - j)) • (A ^ j * Q) :=
        funext fun n ↦ hM_part (seq n) (hseq_ok n).1 (hseq_ok n).2
      rw [heq]
      have hsub_zero : Tendsto (fun n ↦ seq n - z₀) atTop (𝓝 0) := by
        have h := hseq.sub (tendsto_const_nhds (x := z₀))
        rwa [sub_self] at h
      by_cases hkm : k = m
      · by_cases hm0 : m = 0
        · exfalso; omega
        · obtain ⟨m', hm'⟩ := Nat.exists_eq_succ_of_ne_zero hm0
          have hsum_t : Tendsto (fun n ↦ ∑ j ∈ Finset.range m,
              ((-1 : ℂ) ^ j * (seq n - z₀) ^ (k - 1 - j)) • (A ^ j * Q))
              atTop (𝓝 (∑ j ∈ Finset.range m,
                if j = m' then (-1 : ℂ) ^ m' • (A ^ m' * Q) else 0)) :=
            tendsto_finsetSum _ fun j hj ↦ by
              by_cases hjm : j = m'
              · rw [hjm]
                have hexp : k - 1 - m' = 0 := by omega
                simp [hexp]
              · have hpos : 0 < k - 1 - j := by
                  have := Finset.mem_range.mp hj; omega
                have ht := (hsub_zero.pow (k - 1 - j)).const_mul ((-1 : ℂ) ^ j)
                rw [zero_pow (by omega), mul_zero] at ht
                simpa [hjm] using ht.smul_const (A ^ j * Q)
          have hsum_val : (∑ j ∈ Finset.range m,
              if j = m' then (-1 : ℂ) ^ m' • (A ^ m' * Q) else 0) = P := by
            dsimp only [P]
            rw [ite_eq_left hkm, Finset.sum_ite_eq',
              ite_eq_left (Finset.mem_range.mpr (by omega)),
              show m - 1 = m' by omega]
          rwa [hsum_val] at hsum_t
      · have hsum_t : Tendsto (fun n ↦ ∑ j ∈ Finset.range m,
            ((-1 : ℂ) ^ j * (seq n - z₀) ^ (k - 1 - j)) • (A ^ j * Q))
            atTop (𝓝 (∑ _ ∈ Finset.range m, (0 : F →L[ℂ] F))) :=
          tendsto_finsetSum _ fun j hj ↦ by
            have hjlt : j < m := Finset.mem_range.mp hj
            have hpos : 0 < k - 1 - j := by omega
            have ht := (hsub_zero.pow (k - 1 - j)).const_mul ((-1 : ℂ) ^ j)
            rw [zero_pow (by omega), mul_zero] at ht
            simpa using ht.smul_const (A ^ j * Q)
        simpa [P, hkm] using hsum_t
    have hN_lim : Tendsto (fun n ↦
        (seq n - z₀) ^ k • (Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) * (1 - Q)))
        atTop (𝓝 0) := by
      set RN : N →L[ℂ] N := ↑uN⁻¹
      have hbd_ev : ∀ᶠ n in atTop,
          ‖seq n - z₀‖ * ‖RN‖ ≤ 1 / 2 := by
        have hlt : Tendsto (fun n ↦ ‖seq n - z₀‖ * ‖RN‖) atTop (𝓝 0) := by
          simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hseq).mul_const ‖RN‖
        exact hlt.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))
      have hnorm_ev : ∀ᶠ n in atTop,
          ‖(seq n - z₀) ^ k • (Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) * (1 - Q))‖ ≤
            ‖seq n - z₀‖ ^ k * (2 * ‖RN‖ * ‖(1 : F →L[ℂ] F) - Q‖) := by
        filter_upwards [hbd_ev] with n hbn
        have hpert_lt : ‖(-(seq n - z₀)) • RN‖ < 1 := by
          rw [norm_smul, norm_neg]; linarith
        let uP : (N →L[ℂ] N)ˣ := Units.oneSub (-(seq n - z₀) • RN) hpert_lt
        have hinv_le : ‖(↑uP⁻¹ : N →L[ℂ] N)‖ ≤ 2 := by
          have h1 : ‖(↑uP⁻¹ : N →L[ℂ] N)‖ ≤ (1 - ‖(-(seq n - z₀)) • RN‖)⁻¹ := by
            have hne : (1 : ℝ) - ‖(-(seq n - z₀)) • RN‖ > 0 := by linarith
            have heq : (↑uP⁻¹ : N →L[ℂ] N) =
                1 + (-(seq n - z₀) • RN) * (↑uP⁻¹ : N →L[ℂ] N) := by
              have h := uP.mul_inv
              change ((1 : N →L[ℂ] N) - (-(seq n - z₀) • RN)) * ↑uP⁻¹ = 1 at h
              rw [sub_mul, one_mul] at h
              have h' := congrArg (fun L : N →L[ℂ] N ↦ L + (-(seq n - z₀) • RN) * ↑uP⁻¹) h
              simpa [add_comm] using h'
            have hone_le : ‖(1 : N →L[ℂ] N)‖ ≤ 1 :=
              ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp
            have hle : ‖(↑uP⁻¹ : N →L[ℂ] N)‖ ≤
                1 + ‖(-(seq n - z₀)) • RN‖ * ‖(↑uP⁻¹ : N →L[ℂ] N)‖ := by
              calc ‖(↑uP⁻¹ : N →L[ℂ] N)‖
                  = ‖1 + (-(seq n - z₀) • RN) * (↑uP⁻¹ : N →L[ℂ] N)‖ := by rw [← heq]
                _ ≤ ‖(1 : N →L[ℂ] N)‖ + ‖(-(seq n - z₀) • RN) * (↑uP⁻¹ : N →L[ℂ] N)‖ :=
                    norm_add_le _ _
                _ ≤ 1 + ‖(-(seq n - z₀)) • RN‖ * ‖(↑uP⁻¹ : N →L[ℂ] N)‖ :=
                    add_le_add hone_le (norm_mul_le _ _)
            have hmul_le : (1 - ‖(-(seq n - z₀)) • RN‖) * ‖(↑uP⁻¹ : N →L[ℂ] N)‖ ≤ 1 := by linarith
            calc ‖(↑uP⁻¹ : N →L[ℂ] N)‖
                = (1 - ‖(-(seq n - z₀)) • RN‖)⁻¹ *
                    ((1 - ‖(-(seq n - z₀)) • RN‖) * ‖(↑uP⁻¹ : N →L[ℂ] N)‖) := by
                  rw [← mul_assoc, inv_mul_cancel₀ hne.ne', one_mul]
              _ ≤ (1 - ‖(-(seq n - z₀)) • RN‖)⁻¹ * 1 :=
                  mul_le_mul_of_nonneg_left hmul_le (by positivity)
              _ = (1 - ‖(-(seq n - z₀)) • RN‖)⁻¹ := mul_one _
          exact h1.trans (by
            have h12 : (1 / 2 : ℝ) ≤ 1 - ‖(-(seq n - z₀)) • RN‖ := by
              rw [norm_smul, norm_neg]; linarith
            calc (1 - ‖(-(seq n - z₀)) • RN‖)⁻¹ ≤ (1 / 2 : ℝ)⁻¹ :=
                  inv_anti₀ (by norm_num) h12
              _ = 2 := by norm_num)
        have hstep_inv : ∀ x : F,
            Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) (((1 : F →L[ℂ] F) - Q) x) =
              ((RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩).1 := fun x ↦ by
          obtain ⟨uz, huz⟩ := (hseq_ok n).2
          have hmul_eq : (seq n • (1 : F →L[ℂ] F) - S)
              (((RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩).1) = x - Q x := by
            let yN : N := (↑uP⁻¹ : N →L[ℂ] N) ⟨x - Q x, h1Q_mem x⟩
            have hAN_RN : AN (RN yN) = yN := by
              have hmul : AN * RN = 1 := by
                change AN * ↑uN⁻¹ = 1; rw [← huN]; exact uN.mul_inv
              exact congrArg (fun L : N →L[ℂ] N ↦ L yN) hmul
            have hseq_N : seq n • (1 : N →L[ℂ] N) - SN = (seq n - z₀) • 1 + AN := by
              dsimp [AN]; rw [sub_smul]; abel
            have h1 : (seq n • (1 : N →L[ℂ] N) - SN) (RN yN) =
                ((1 : N →L[ℂ] N) - (-(seq n - z₀) • RN)) yN := by
              rw [hseq_N, add_apply, smul_apply, one_apply_eq_self, hAN_RN,
                sub_apply, one_apply_eq_self, smul_apply, neg_smul, sub_neg_eq_add, add_comm]
            have h2 : ((1 : N →L[ℂ] N) - (-(seq n - z₀) • RN)) yN = ⟨x - Q x, h1Q_mem x⟩ :=
              congrArg (fun L : N →L[ℂ] N ↦ L ⟨x - Q x, h1Q_mem x⟩) uP.mul_inv
            exact congrArg Subtype.val (h1.trans h2)
          have hres := congrArg (fun w : F ↦ Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) w)
            hmul_eq
          have hleft : Ring.inverse (seq n • (1 : F →L[ℂ] F) - S)
              ((seq n • (1 : F →L[ℂ] F) - S)
                (((RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩).1)) =
              ((RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩).1 := by
            rw [← huz, Ring.inverse_unit uz]
            exact congrArg (fun L : F →L[ℂ] F ↦ L _) uz.inv_mul
          exact hres.symm.trans hleft
        rw [norm_smul, norm_pow]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
        change ‖Ring.inverse (seq n • (1 : F →L[ℂ] F) - S) (((1 : F →L[ℂ] F) - Q) x)‖ ≤ _
        rw [hstep_inv x]
        calc ‖((RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩).1‖
            = ‖(RN * (↑uP⁻¹ : N →L[ℂ] N)) ⟨x - Q x, h1Q_mem x⟩‖ := rfl
          _ ≤ ‖RN * (↑uP⁻¹ : N →L[ℂ] N)‖ * ‖(⟨x - Q x, h1Q_mem x⟩ : N)‖ :=
              (RN * (↑uP⁻¹ : N →L[ℂ] N)).le_opNorm _
          _ ≤ (‖RN‖ * ‖(↑uP⁻¹ : N →L[ℂ] N)‖) * ‖((1 : F →L[ℂ] F) - Q) x‖ :=
              mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
          _ ≤ (‖RN‖ * 2) * (‖(1 : F →L[ℂ] F) - Q‖ * ‖x‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinv_le (norm_nonneg RN))
                (((1 : F →L[ℂ] F) - Q).le_opNorm x) (norm_nonneg _) (by positivity)
          _ = 2 * ‖RN‖ * ‖(1 : F →L[ℂ] F) - Q‖ * ‖x‖ := by ring
      have hzero_r : Tendsto (fun n ↦ ‖seq n - z₀‖ ^ k * (2 * ‖RN‖ * ‖(1 : F →L[ℂ] F) - Q‖))
          atTop (𝓝 0) := by
        have hkpos : k ≠ 0 := by omega
        have ht := ((tendsto_iff_norm_sub_tendsto_zero.mp hseq).pow k).mul_const
          (2 * ‖RN‖ * ‖(1 : F →L[ℂ] F) - Q‖)
        rwa [zero_pow hkpos, zero_mul] at ht
      exact tendsto_zero_iff_norm_tendsto_zero.mpr <|
        squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) hnorm_ev hzero_r
    have hcomb := hM_lim.add hN_lim
    rw [add_zero] at hcomb
    exact hcomb.congr fun n ↦ by
      rw [← smul_add, ← mul_add, add_sub_cancel, mul_one]
  · intro hlt; simp [P, ne_of_gt hlt]
  · intro hm1 hkm hP0
    have hne_prev : LinearMap.ker (A ^ (m - 1)).toLinearMap ≠
        LinearMap.ker (A ^ m).toLinearMap := by
      intro heq
      have hmin := Nat.find_min (exists_finite_ascent hS hz₀) (show m - 1 < m by omega)
      have heq' : LinearMap.ker (A ^ (m - 1 + 1)).toLinearMap =
          LinearMap.ker (A ^ (m - 1)).toLinearMap := by
        rw [Nat.sub_add_cancel hm1]; exact heq.symm
      exact hmin heq'
    have hsub : LinearMap.ker (A ^ (m - 1)).toLinearMap ≤ M := fun x hx ↦ by
      change (A ^ m) x = 0
      rw [show m = (m - 1) + 1 by omega, pow_succ']
      change A ((A ^ (m - 1)) x) = 0
      rw [show (A ^ (m - 1)) x = 0 from hx, map_zero]
    have hex : ∃ x ∈ M, x ∉ LinearMap.ker (A ^ (m - 1)).toLinearMap := by
      by_contra h; push Not at h
      exact hne_prev (le_antisymm hsub h)
    obtain ⟨x, hxM, hxnot⟩ := hex
    have hPx : P x = (-1 : ℂ) ^ (m - 1) • (A ^ (m - 1)) x := by
      simp only [P, hkm, ite_true, smul_apply]
      change (-1 : ℂ) ^ (m - 1) • (A ^ (m - 1)) (Q x) = _
      rw [hQ_eq_self x hxM]
    rw [hP0, zero_apply] at hPx
    exact hxnot ((smul_eq_zero.mp hPx.symm).resolve_left (pow_ne_zero _ (by norm_num)))

end RieszAscent

omit [CompleteSpace E] in
private lemma complexifyCLM_mul {A B : E →L[ℝ] E} :
    Complexification.complexifyCLM (A * B) =
      Complexification.complexifyCLM A * Complexification.complexifyCLM B := by
  ext v <;> rfl

private lemma hasSum_neumann_complex {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    [CompleteSpace F] {S : F →L[ℂ] F} {z : ℂ}
    (hz : spectralRadius ℂ S < ENNReal.ofReal ‖z‖) :
    IsUnit (z • (1 : F →L[ℂ] F) - S) ∧
    HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ n)
      (Ring.inverse (z • (1 : F →L[ℂ] F) - S)) := by
  have hz_pos : 0 < ‖z‖ := by
    by_contra h; push Not at h
    have h0 : ‖z‖ = 0 := le_antisymm h (norm_nonneg z)
    rw [h0, ENNReal.ofReal_zero] at hz
    exact absurd hz not_lt_bot
  have hz_ne : z ≠ 0 := norm_pos_iff.mp hz_pos
  have hnorm_sum : Summable (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ n) := by
    have hlt_r : (spectralRadius ℂ S).toReal < ‖z‖ := by
      have hne_top : spectralRadius ℂ S ≠ ⊤ := ne_top_of_lt hz
      exact (ENNReal.ofReal_lt_ofReal_iff hz_pos).mp (by rwa [ENNReal.ofReal_toReal hne_top])
    set ρ : ℝ := ((spectralRadius ℂ S).toReal + ‖z‖) / 2
    have hρ_gt : (spectralRadius ℂ S).toReal < ρ := by dsimp [ρ]; linarith
    have hρ_lt : ρ < ‖z‖ := by dsimp [ρ]; linarith
    have hρ_pos : 0 < ρ := lt_of_le_of_lt ENNReal.toReal_nonneg hρ_gt
    have hgf := spectrum.pow_norm_pow_one_div_tendsto_nhds_spectralRadius S
    have hev : ∀ᶠ n : ℕ in atTop, ‖S ^ n‖ ^ (1 / (n : ℝ)) < ρ := by
      have hlt_enn : spectralRadius ℂ S < ENNReal.ofReal ρ := by
        have hne_top : spectralRadius ℂ S ≠ ⊤ := ne_top_of_lt hz
        rw [← ENNReal.ofReal_toReal hne_top]
        exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mpr hρ_gt
      filter_upwards [hgf.eventually (gt_mem_nhds hlt_enn), eventually_ge_atTop 1] with n hn _
      exact (ENNReal.ofReal_lt_ofReal_iff hρ_pos).mp hn
    have hpow_le : ∀ᶠ n : ℕ in atTop, ‖S ^ n‖ ≤ ρ ^ n := by
      filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
      have hpos_n : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn1
      calc ‖S ^ n‖ = (‖S ^ n‖ ^ (1 / (n : ℝ))) ^ (n : ℝ) := by
              rw [← Real.rpow_mul (norm_nonneg _), one_div_mul_cancel hpos_n.ne', Real.rpow_one]
        _ ≤ ρ ^ (n : ℝ) := Real.rpow_le_rpow (by positivity) hn.le hpos_n.le
        _ = ρ ^ n := Real.rpow_natCast ρ n
    have hq_lt : ρ / ‖z‖ < 1 := (div_lt_one hz_pos).mpr hρ_lt
    have hgeom : Summable (fun n : ℕ ↦ ‖z‖⁻¹ * (ρ / ‖z‖) ^ n) :=
      (summable_geometric_of_lt_one (by positivity) hq_lt).mul_left ‖z‖⁻¹
    refine hgeom.of_norm_bounded_eventually ?_
    rw [← Nat.cofinite_eq_atTop] at hpow_le
    filter_upwards [hpow_le] with n hn
    rw [norm_smul, norm_inv, norm_pow, pow_succ', mul_inv, div_pow]
    calc ‖z‖⁻¹ * (‖z‖ ^ n)⁻¹ * ‖S ^ n‖
        ≤ ‖z‖⁻¹ * (‖z‖ ^ n)⁻¹ * ρ ^ n := mul_le_mul_of_nonneg_left hn (by positivity)
      _ = ‖z‖⁻¹ * (ρ ^ n / ‖z‖ ^ n) := by ring
  set R : F →L[ℂ] F := ∑' n : ℕ, (z ^ (n + 1))⁻¹ • S ^ n
  have hhas : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ n) R := hnorm_sum.hasSum
  have hleft : (z • (1 : F →L[ℂ] F) - S) * R = 1 := by
    have h1 : HasSum (fun n : ℕ ↦ (z • (1 : F →L[ℂ] F)) * ((z ^ (n + 1))⁻¹ • S ^ n))
        ((z • (1 : F →L[ℂ] F)) * R) :=
      hhas.map (ContinuousLinearMap.mul ℂ (F →L[ℂ] F) (z • 1))
        (ContinuousLinearMap.mul ℂ (F →L[ℂ] F) (z • 1)).continuous
    have h2 : HasSum (fun n : ℕ ↦ S * ((z ^ (n + 1))⁻¹ • S ^ n)) (S * R) :=
      hhas.map (ContinuousLinearMap.mul ℂ (F →L[ℂ] F) S)
        (ContinuousLinearMap.mul ℂ (F →L[ℂ] F) S).continuous
    have h1' : HasSum (fun n : ℕ ↦ (z ^ n)⁻¹ • S ^ n) ((z • (1 : F →L[ℂ] F)) * R) :=
      h1.congr_fun fun n ↦ by
        rw [smul_mul_smul_comm, one_mul]; congr 1
        rw [pow_succ', mul_inv]; field_simp [hz_ne]
    have h2' : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ (n + 1)) (S * R) :=
      h2.congr_fun fun n ↦ by rw [mul_smul_comm, ← pow_succ']
    have hshift : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ (n + 1))
        ((z • (1 : F →L[ℂ] F)) * R - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr h1'
    have heq : S * R = (z • (1 : F →L[ℂ] F)) * R - 1 := h2'.unique hshift
    rw [sub_mul, heq]; abel
  have hright : R * (z • (1 : F →L[ℂ] F) - S) = 1 := by
    have h1 : HasSum (fun n : ℕ ↦ ((z ^ (n + 1))⁻¹ • S ^ n) * (z • (1 : F →L[ℂ] F)))
        (R * (z • (1 : F →L[ℂ] F))) :=
      hhas.map ((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip (z • 1))
        ((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip (z • 1)).continuous
    have h2 : HasSum (fun n : ℕ ↦ ((z ^ (n + 1))⁻¹ • S ^ n) * S) (R * S) :=
      hhas.map ((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip S)
        ((ContinuousLinearMap.mul ℂ (F →L[ℂ] F)).flip S).continuous
    have h1' : HasSum (fun n : ℕ ↦ (z ^ n)⁻¹ • S ^ n) (R * (z • (1 : F →L[ℂ] F))) :=
      h1.congr_fun fun n ↦ by
        rw [smul_mul_smul_comm, mul_one]; congr 1
        rw [pow_succ', mul_inv]; field_simp [hz_ne]
    have h2' : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ (n + 1)) (R * S) :=
      h2.congr_fun fun n ↦ by rw [smul_mul_assoc, ← pow_succ]
    have hshift : HasSum (fun n : ℕ ↦ (z ^ (n + 1))⁻¹ • S ^ (n + 1))
        (R * (z • (1 : F →L[ℂ] F)) - 1) := by
      simpa using (hasSum_nat_add_iff' 1).mpr h1'
    have heq : R * S = R * (z • (1 : F →L[ℂ] F)) - 1 := h2'.unique hshift
    rw [mul_sub, heq]; abel
  let u : (F →L[ℂ] F)ˣ := ⟨z • (1 : F →L[ℂ] F) - S, R, hleft, hright⟩
  have hinv : Ring.inverse (z • (1 : F →L[ℂ] F) - S) = R := Ring.inverse_unit u
  exact ⟨⟨u, rfl⟩, hinv ▸ hhas⟩

omit [CompleteSpace E] in
/-- Point separation by the dual cone of a salient proper cone. -/
private lemma eq_zero_of_dualCone_eq_zero {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient) {y : E}
    (hy : ∀ φ ∈ dualCone K, φ y = 0) : y = 0 := by
  by_contra hy0
  have hmem : y ∈ K := by
    by_contra hnot
    obtain ⟨φ, hφ_cone, hφ_neg⟩ := ProperCone.hyperplane_separation_point K hnot
    have hφ_mem : φ ∈ dualCone K := fun x hx ↦ hφ_cone x hx
    linarith [hy φ hφ_mem]
  have hneg : -y ∈ K := by
    by_contra hnot
    obtain ⟨φ, hφ_cone, hφ_neg⟩ := ProperCone.hyperplane_separation_point K hnot
    have hφ_mem : φ ∈ dualCone K := fun x hx ↦ hφ_cone x hx
    have h0 := hy φ hφ_mem
    rw [map_neg] at hφ_neg
    linarith
  exact hsal y hmem hy0 hneg

/-- **Weak Krein–Rutman Theorem (Krein–Rutman 1948, Theorem 6.1)**: for any compact positive
operator `T` on a real Banach space `E` preserving a salient **total** proper cone `K`
(`closure ((K : Set E) - (K : Set E)) = Set.univ`, covering `L^p₊`, `ℓ^p₊`, `c₀₊` where
`interior K = ∅`) and `0 < opSpecRadius T`, `opSpecRadius T` is an eigenvalue admitting both a
nonzero primal eigenvector `v ∈ K` and a nonzero dual eigenvector `φ ∈ dualCone K` of `clmDual T`,
with no normality or solidness assumption on `K`. Adapts the compact-operator spectral framework
of [brezis2011] and [evans2010] to proper cones (primary source: Krein–Rutman 1948). -/
@[main_result, cite brezis2011 "Ch. 6 (Compact positive operators)" (relation := adapted)]
theorem krein_rutman_weak {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    (htotal : closure ((K : Set E) - (K : Set E)) = Set.univ)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : ∀ x ∈ K, T x ∈ K)
    (hr : 0 < opSpecRadius T) :
    (∃ v ∈ K, v ≠ 0 ∧ T v = opSpecRadius T • v) ∧
      (∃ φ ∈ dualCone K, φ ≠ 0 ∧ clmDual T φ = opSpecRadius T • φ) := by
  set r : ℝ := opSpecRadius T
  have : Nontrivial E := by
    by_contra h
    have : Subsingleton E := not_nontrivial_iff_subsingleton.mp h
    have hT0 : T = 0 := Subsingleton.elim _ _
    exact hr.ne' (le_antisymm
      (by simpa [r, hT0] using opSpecRadius_le_norm T) (opSpecRadius_nonneg T))
  have : Nontrivial (Complexification E) := by
    obtain ⟨x, y, hxy⟩ := exists_pair_ne E
    exact ⟨⟨x, 0⟩, ⟨y, 0⟩, fun h ↦ hxy (congrArg Complexification.re h)⟩
  set S : Complexification E →L[ℂ] Complexification E := Complexification.complexifyCLM T
  have hS_c : IsCompactOperator S := Complexification.isCompactOperator_complexifyCLM hT
  have hrad : spectralRadius ℂ S = ENNReal.ofReal r :=
    Complexification.spectralRadius_complexifyCLM T
  have hunit_gt : ∀ z : ℂ, r < ‖z‖ → IsUnit (z • (1 : Complexification E →L[ℂ]
      Complexification E) - S) := fun z hz ↦ by
    have hlt : spectralRadius ℂ S < ENNReal.ofReal ‖z‖ := by
      rw [hrad]; exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr hz)).mpr hz
    exact (hasSum_neumann_complex hlt).1
  -- The peripheral spectrum `Λ = {z ∈ spectrum ℂ S | ‖z‖ = r}` is nonempty and finite.
  set Λ : Set ℂ := {z : ℂ | ‖z‖ = r ∧ z ∈ spectrum ℂ S}
  have hΛ_ne : Λ.Nonempty := by
    obtain ⟨z₀, hz₀_s, hz₀_n⟩ := spectrum.exists_nnnorm_eq_spectralRadius S
    rw [hrad] at hz₀_n
    have hn : ‖z₀‖ = r := by
      have := congrArg ENNReal.toReal hz₀_n
      rwa [ENNReal.toReal_ofReal hr.le] at this
    exact ⟨z₀, hn, hz₀_s⟩
  have hΛ_fin : Λ.Finite := by
    have hfin_ev : {μ : ℂ | r / 2 ≤ ‖μ‖ ∧
        ¬ Function.Injective (μ • (1 : Complexification E →L[ℂ] Complexification E) - S)}.Finite :=
      finite_non_injective_eigenvals hS_c (by positivity : 0 < r / 2)
    refine hfin_ev.subset fun z ⟨hzn, hzs⟩ ↦ ⟨by linarith, fun hinj ↦ ?_⟩
    have hz_ne : z ≠ 0 := fun h ↦ hr.ne' (by simpa [h] using hzn.symm)
    obtain ⟨w, hw_ne, hw_eq⟩ := (mem_spectrum_iff_eigenvalue_of_ne_zero hS_c hz_ne).mp hzs
    have hw0 : (z • (1 : Complexification E →L[ℂ] Complexification E) - S) w = 0 := by
      simp [hw_eq]
    exact hw_ne (hinj (by simpa using hw0))
  -- Pick `z₀ ∈ Λ` maximizing `specAscent hS_c`.
  have hΛ_fs_ne : hΛ_fin.toFinset.Nonempty := hΛ_fin.toFinset_nonempty.mpr hΛ_ne
  obtain ⟨z₀, hz₀_fs, hz₀_max⟩ := hΛ_fin.toFinset.exists_max_image
    (fun z : ℂ ↦ if hz : z ≠ 0 then specAscent hS_c hz else 0) hΛ_fs_ne
  have hz₀_mem : z₀ ∈ Λ := hΛ_fin.mem_toFinset.mp hz₀_fs
  have hz₀_ne : z₀ ≠ 0 := fun h ↦ hr.ne' (by simpa [h] using hz₀_mem.1.symm)
  set m : ℕ := specAscent hS_c hz₀_ne
  have hm_pos : 1 ≤ m := specAscent_pos_of_mem_spectrum hS_c hz₀_ne hz₀_mem.2
  -- Leading-pole limit `P₁ ≠ 0` along `lam_k * (z₀ / r)` as `lam_k ↓ r`.
  let lam : ℕ → ℝ := fun k ↦ r + ((k : ℝ) + 1)⁻¹
  have hlam_gt : ∀ k : ℕ, r < lam k := fun k ↦ by
    dsimp [lam]; linarith [show (0 : ℝ) < ((k : ℝ) + 1)⁻¹ by positivity]
  have hlam_lim : Tendsto lam atTop (𝓝 r) := by
    simpa [lam] using tendsto_const_nhds.add tendsto_inv_nat_add_one
  set u₀ : ℂ := ((r⁻¹ : ℝ) : ℂ) * z₀
  have hu₀_norm : ‖u₀‖ = 1 := by
    dsimp [u₀]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hr.le),
      hz₀_mem.1, inv_mul_cancel₀ hr.ne']
  have hu₀_ne : u₀ ≠ 0 := fun h ↦ by simp [h] at hu₀_norm
  have hzu_eq : ∀ k : ℕ, (lam k : ℂ) * u₀ - z₀ = ((lam k - r : ℝ) : ℂ) * u₀ := fun k ↦ by
    have : z₀ = (r : ℂ) * u₀ := by
      dsimp [u₀]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
        Complex.ofReal_one, one_mul]
    conv_lhs => rw [this]
    rw [Complex.ofReal_sub]; ring
  obtain ⟨P₁_raw, hP₁_lim, _, hP₁_ne⟩ := riesz_pole_limit hS_c hz₀_ne hm_pos (le_refl m)
  have hP₁_seq : Tendsto (fun k ↦ ((lam k : ℂ) * u₀ - z₀) ^ m •
      Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ] Complexification E) - S))
      atTop (𝓝 P₁_raw) :=
    hP₁_lim (fun k ↦ (lam k : ℂ) * u₀)
      (by
        have h : Tendsto (fun k ↦ (lam k : ℂ) * u₀) atTop (𝓝 ((r : ℂ) * u₀)) :=
          (Complex.continuous_ofReal.tendsto r |>.comp hlam_lim).mul_const u₀
        have heq : (r : ℂ) * u₀ = z₀ := by
          dsimp [u₀]; rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hr.ne',
            Complex.ofReal_one, one_mul]
        rwa [heq] at h)
      (fun k ↦ ⟨by
          rw [sub_ne_zero.symm, hzu_eq k]
          exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr (hlam_gt k).ne')) hu₀_ne,
        hunit_gt _ (by
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le,
            hu₀_norm, mul_one]
          exact hlam_gt k)⟩)
  set P₁ : Complexification E →L[ℂ] Complexification E := (u₀ ^ m)⁻¹ • P₁_raw
  have hP₁_nz : P₁ ≠ 0 := smul_ne_zero (inv_ne_zero (pow_ne_zero m hu₀_ne)) (hP₁_ne hm_pos rfl)
  have hP₁_tend : Tendsto (fun k ↦ ((lam k - r : ℝ) : ℂ) ^ m •
      Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ] Complexification E) - S))
      atTop (𝓝 P₁) := by
    refine (hP₁_seq.const_smul (u₀ ^ m)⁻¹).congr fun k ↦ ?_
    rw [hzu_eq k, smul_smul]
    congr 1
    rw [mul_pow ((lam k - r : ℝ) : ℂ) u₀ m, mul_comm (((lam k - r : ℝ) : ℂ) ^ m), ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero m hu₀_ne), one_mul]
  -- Prove that `r` is in the spectrum with maximal ascent `m`!
  have hinv_comm_lam : ∀ k : ℕ,
      Complexification.complexifyCLM (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) =
      Ring.inverse ((lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S) := by
    intro k
    obtain ⟨uk, huk⟩ := isUnit_smul_one_sub_of_gt (hlam_gt k)
    obtain ⟨uCk, huCk⟩ := hunit_gt (lam k : ℂ) (by
      rw [Complex.norm_real, Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le]; exact hlam_gt k)
    have hmul : ((lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S) *
        Complexification.complexifyCLM (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) = 1 := by
      have heq : (lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S =
          Complexification.complexifyCLM (lam k • (1 : E →L[ℝ] E) - T) := by
        apply ContinuousLinearMap.ext; intro v
        ext
        · change (((lam k : ℂ) • v).re - T v.re) = lam k • v.re - T v.re
          rw [Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
        · change (((lam k : ℂ) • v).im - T v.im) = lam k • v.im - T v.im
          rw [Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
      rw [heq, ← complexifyCLM_mul, ← huk, Ring.inverse_unit uk, uk.mul_inv]
      apply ContinuousLinearMap.ext; intro v; ext <;> rfl
    calc Complexification.complexifyCLM (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T))
        = (Ring.inverse ((lam k : ℂ) • 1 - S) * ((lam k : ℂ) • 1 - S)) *
            Complexification.complexifyCLM (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) := by
          rw [← huCk, Ring.inverse_unit uCk, uCk.inv_mul, one_mul]
      _ = Ring.inverse ((lam k : ℂ) • 1 - S) * 1 := by rw [mul_assoc, hmul]
      _ = Ring.inverse ((lam k : ℂ) • 1 - S) := mul_one _
  have hr_spec_and_m :
      (r : ℂ) ∈ spectrum ℂ S ∧ specAscent hS_c (Complex.ofReal_ne_zero.mpr hr.ne') = m := by
    have hr_ne_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
    have hle_m : (r : ℂ) ∈ spectrum ℂ S → specAscent hS_c hr_ne_c ≤ m := fun hrs ↦ by
      have hrm : (r : ℂ) ∈ Λ := ⟨by rw [Complex.norm_real, Real.norm_of_nonneg hr.le], hrs⟩
      have h := hz₀_max (r : ℂ) (hΛ_fin.mem_toFinset.mpr hrm)
      simpa [hr_ne_c, hz₀_ne, m] using h
    by_contra hnot
    have hreal_zero : Tendsto (fun k ↦ ((lam k - r) ^ m) •
        Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) atTop (𝓝 0) := by
      have hcomp_zero : Tendsto (fun k ↦ ((lam k - r : ℝ) : ℂ) ^ m •
          Ring.inverse ((lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S))
          atTop (𝓝 0) := by
        by_cases hrs : (r : ℂ) ∈ spectrum ℂ S
        · have hlt : specAscent hS_c hr_ne_c < m :=
            lt_of_le_of_ne (hle_m hrs) (fun heq ↦ hnot ⟨hrs, heq⟩)
          obtain ⟨P₀, hP₀_lim, hP₀_zero, _⟩ := riesz_pole_limit hS_c hr_ne_c hm_pos (k := m) hlt.le
          have h := hP₀_lim (fun k ↦ (lam k : ℂ))
            (Complex.continuous_ofReal.tendsto r |>.comp hlam_lim)
            (fun k ↦ ⟨fun heq ↦ (hlam_gt k).ne' (Complex.ofReal_injective heq),
              hunit_gt _ (by
                rw [Complex.norm_real, Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le]
                exact hlam_gt k)⟩)
          have hP₀0 : P₀ = 0 := hP₀_zero hlt
          rw [hP₀0] at h
          exact h.congr fun k ↦ by rw [Complex.ofReal_sub]
        · have hu : IsUnit ((r : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S) := by
            have hnot_u := mt spectrum.mem_iff.mpr hrs
            push Not at hnot_u
            rwa [Algebra.algebraMap_eq_smul_one] at hnot_u
          have hcont : ContinuousAt
              (fun z : ℂ ↦ Ring.inverse (z • (1 : Complexification E →L[ℂ]
                Complexification E) - S)) (r : ℂ) := by
            have hri : ContinuousAt
                (Ring.inverse : (Complexification E →L[ℂ] Complexification E) → _)
                ((r : ℂ) • 1 - S) := by
              rw [← hu.unit_spec]
              exact (hasFDerivAt_ringInverse (𝕜 := ℂ) hu.unit).continuousAt
            have hlin : ContinuousAt
                (fun z : ℂ ↦ z • (1 : Complexification E →L[ℂ] Complexification E) - S) (r : ℂ) :=
              (continuousAt_id.smul continuousAt_const).sub continuousAt_const
            exact ContinuousAt.comp (g := Ring.inverse)
              (f := fun z : ℂ ↦ z • (1 : Complexification E →L[ℂ] Complexification E) - S)
              hri hlin
          have hR_t := hcont.tendsto.comp (Complex.continuous_ofReal.tendsto r |>.comp hlam_lim)
          have hc_t : Tendsto (fun k ↦ ((lam k - r : ℝ) : ℂ) ^ m) atTop (𝓝 0) := by
            have hsub : Tendsto (fun k ↦ lam k - r) atTop (𝓝 0) := by
              have h := hlam_lim.sub (tendsto_const_nhds (x := r))
              rwa [sub_self] at h
            have ht := ((Complex.continuous_ofReal.tendsto 0).comp hsub).pow m
            rwa [Complex.ofReal_zero, zero_pow (by omega)] at ht
          simpa using hc_t.smul hR_t
      refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
      refine (tendsto_zero_iff_norm_tendsto_zero.mp hcomp_zero).congr fun k ↦ ?_
      rw [norm_smul, norm_smul, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (by linarith [hlam_gt k]),
        ← hinv_comm_lam k, Complexification.norm_complexifyCLM]
    -- Show `φℂ (P₁ ⟨x, 0⟩) = 0` for all `x ∈ K` and `φ ∈ dualCone K`.
    have hP₁_vanish_K : ∀ x ∈ K, ∀ φ ∈ dualCone K,
        Complexification.complexifyDual φ (P₁ ⟨x, 0⟩) = 0 := fun x hx φ hφ ↦ by
      let evφ : Complexification E →+ ℂ :=
        { toFun := fun w : Complexification E ↦ Complexification.complexifyDual φ w
          map_zero' := Complex.ext (map_zero φ) (map_zero φ)
          map_add' := fun _ _ ↦ Complex.ext (map_add φ _ _) (map_add φ _ _) }
      have hevφ_cont : Continuous evφ := by
        refine Metric.continuous_iff.mpr fun w₀ ε hε ↦ ?_
        refine ⟨ε / (2 * ‖φ‖ + 1), by positivity, fun w hw ↦ ?_⟩
        rw [dist_eq_norm, ← map_sub]
        rw [dist_eq_norm] at hw
        have h1 : ‖evφ (w - w₀)‖ ≤ (2 * ‖φ‖) * ‖w - w₀‖ := by
          have ha := φ.le_opNorm (w - w₀).re
          have hb := φ.le_opNorm (w - w₀).im
          calc ‖Complexification.complexifyDual φ (w - w₀)‖
              ≤ |φ (w - w₀).re| + |φ (w - w₀).im| := Complex.norm_le_abs_re_add_abs_im _
            _ ≤ ‖φ‖ * ‖(w - w₀).re‖ + ‖φ‖ * ‖(w - w₀).im‖ := add_le_add ha hb
            _ = ‖φ‖ * (‖(w - w₀).re‖ + ‖(w - w₀).im‖) := by ring
            _ ≤ ‖φ‖ * (2 * ‖w - w₀‖) := by
                gcongr
                linarith [Complexification.norm_re_le (w - w₀),
                  Complexification.norm_im_le (w - w₀)]
            _ = (2 * ‖φ‖) * ‖w - w₀‖ := by ring
        calc ‖evφ (w - w₀)‖ ≤ (2 * ‖φ‖) * ‖w - w₀‖ := h1
          _ ≤ (2 * ‖φ‖ + 1) * ‖w - w₀‖ := by nlinarith [norm_nonneg (w - w₀)]
          _ < (2 * ‖φ‖ + 1) * (ε / (2 * ‖φ‖ + 1)) :=
              mul_lt_mul_of_pos_left hw (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)
      have hbd : ∀ k : ℕ, ‖evφ ((((lam k - r : ℝ) : ℂ) ^ m •
          Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
            Complexification E) - S)) ⟨x, 0⟩)‖ ≤
          ‖φ‖ * ‖((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)‖ * ‖x‖ := by
        intro k
        have hlt_k : spectralRadius ℂ S < ENNReal.ofReal ‖(lam k : ℂ) * u₀‖ := by
          rw [hrad, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le, hu₀_norm, mul_one]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_trans hr (hlam_gt k))).mpr (hlam_gt k)
        have hhasC := (hasSum_neumann_complex hlt_k).2
        have hhasR := (hasSum_neumann_resolvent (T := T) (hlam_gt k)).2
        let evalX : (Complexification E →L[ℂ] Complexification E) →+ ℂ :=
          { toFun := fun L ↦ evφ (L (⟨x, 0⟩ : Complexification E))
            map_zero' := map_zero evφ
            map_add' := fun L₁ L₂ ↦ map_add evφ _ _ }
        have hevalX_cont : Continuous evalX :=
          hevφ_cont.comp (ContinuousLinearMap.apply ℂ (Complexification E)
            (⟨x, 0⟩ : Complexification E)).continuous
        have hsum_eval : HasSum (fun n : ℕ ↦
            (((lam k : ℂ) * u₀) ^ (n + 1))⁻¹ * Complexification.complexifyDual φ ((S ^ n) ⟨x, 0⟩))
            (evφ (Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
              Complexification E) - S) ⟨x, 0⟩)) :=
          (hhasC.map evalX hevalX_cont).congr_fun fun n ↦ by
            change (((lam k : ℂ) * u₀) ^ (n + 1))⁻¹ * _ =
              Complexification.complexifyDual φ ((((lam k : ℂ) * u₀) ^ (n + 1))⁻¹ • (S ^ n) ⟨x, 0⟩)
            rw [Complexification.complexifyDual_smul]
        have hR_sum : HasSum (fun n : ℕ ↦ (lam k ^ (n + 1))⁻¹ * φ ((T ^ n) x))
            (φ (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) x)) :=
          (hhasR.map (φ.comp (ContinuousLinearMap.apply ℝ E x))
            (φ.comp (ContinuousLinearMap.apply ℝ E x)).continuous).congr_fun fun n ↦ by
            simp [map_smul, smul_eq_mul]
        have hnn : ∀ n : ℕ, 0 ≤ φ ((T ^ n) x) := fun n ↦ hφ _ (pow_mem_cone hpos n hx)
        have hnorm_sum_le :
            ‖evφ (Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
              Complexification E) - S) ⟨x, 0⟩)‖ ≤
            φ (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) x) := by
          refine le_of_tendsto_of_tendsto
            (hsum_eval.norm) hR_sum (Eventually.of_forall fun t ↦ ?_)
          refine (norm_sum_le t _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
          have hSn : (S ^ n) ⟨x, 0⟩ = ⟨(T ^ n) x, 0⟩ := by
            rw [Complexification.complexifyCLM_pow]; ext <;> simp
          have hdual : Complexification.complexifyDual φ ⟨(T ^ n) x, 0⟩ =
              (φ ((T ^ n) x) : ℂ) :=
            Complex.ext (by simp [Complexification.complexifyDual])
              (by simp [Complexification.complexifyDual])
          rw [hSn, hdual, norm_mul, norm_inv, norm_pow, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le, hu₀_norm,
            mul_one, Complex.norm_real, Real.norm_of_nonneg (hnn n)]
        have hpos_k : 0 ≤ (lam k - r) ^ m := pow_nonneg (by linarith [hlam_gt k]) m
        have hlhs_eq :
            ‖evφ ((((lam k - r : ℝ) : ℂ) ^ m •
              Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
                Complexification E) - S)) ⟨x, 0⟩)‖ =
            (lam k - r) ^ m *
              ‖evφ (Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
                Complexification E) - S) ⟨x, 0⟩)‖ := by
          change ‖Complexification.complexifyDual φ
            ((((lam k - r : ℝ) : ℂ) ^ m) • _)‖ = _
          rw [Complexification.complexifyDual_smul, norm_mul, norm_pow, Complex.norm_real,
            Real.norm_of_nonneg (by linarith [hlam_gt k])]
          rfl
        rw [hlhs_eq]
        calc (lam k - r) ^ m *
              ‖evφ (Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
                Complexification E) - S) ⟨x, 0⟩)‖
            ≤ (lam k - r) ^ m * φ (Ring.inverse (lam k • (1 : E →L[ℝ] E) - T) x) :=
              mul_le_mul_of_nonneg_left hnorm_sum_le hpos_k
          _ = φ ((((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) x) := by
              simp [map_smul, smul_eq_mul]
          _ ≤ ‖φ ((((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) x)‖ :=
              le_abs_self _
          _ ≤ ‖φ‖ * ‖(((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)) x‖ :=
              φ.le_opNorm _
          _ ≤ ‖φ‖ * (‖((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)‖ * ‖x‖) :=
              mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ x) (norm_nonneg φ)
          _ = ‖φ‖ * ‖((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)‖ * ‖x‖ := by
              ring
      have ht_lhs : Tendsto (fun k ↦ ‖evφ ((((lam k - r : ℝ) : ℂ) ^ m •
          Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
            Complexification E) - S)) ⟨x, 0⟩)‖) atTop (𝓝 ‖evφ (P₁ ⟨x, 0⟩)‖) := by
        let xC : Complexification E := ⟨x, 0⟩
        have happ : Tendsto (fun k ↦ ((((lam k - r : ℝ) : ℂ) ^ m •
            Ring.inverse (((lam k : ℂ) * u₀) • (1 : Complexification E →L[ℂ]
              Complexification E) - S)) xC)) atTop (𝓝 (P₁ xC)) :=
          ((ContinuousLinearMap.apply ℂ (Complexification E) xC).continuous.tendsto P₁).comp
            hP₁_tend
        exact (hevφ_cont.tendsto _ |>.comp happ).norm
      have ht_rhs : Tendsto (fun k ↦
          ‖φ‖ * ‖((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)‖ * ‖x‖)
          atTop (𝓝 0) := by
        have ht := ((tendsto_zero_iff_norm_tendsto_zero.mp hreal_zero).const_mul ‖φ‖).mul_const ‖x‖
        simpa using ht
      have hle0 : ‖evφ (P₁ ⟨x, 0⟩)‖ ≤ 0 := le_of_tendsto_of_tendsto ht_lhs ht_rhs
        (Eventually.of_forall hbd)
      exact norm_eq_zero.mp (le_antisymm hle0 (norm_nonneg _))
    exfalso; apply hP₁_nz
    apply ContinuousLinearMap.ext; intro v
    have hre_zero : ∀ x : E, P₁ ⟨x, 0⟩ = 0 := fun x ↦ by
      have hsub_zero : ∀ z ∈ (K : Set E) - (K : Set E), P₁ ⟨z, 0⟩ = 0 := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        have ha0 : P₁ ⟨a, 0⟩ = 0 := by
          ext
          · exact eq_zero_of_dualCone_eq_zero hsal fun φ hφ ↦ by
              simpa [Complexification.complexifyDual_re] using
                congrArg Complex.re (hP₁_vanish_K a ha φ hφ)
          · exact eq_zero_of_dualCone_eq_zero hsal fun φ hφ ↦ by
              simpa [Complexification.complexifyDual_im] using
                congrArg Complex.im (hP₁_vanish_K a ha φ hφ)
        have hb0 : P₁ ⟨b, 0⟩ = 0 := by
          ext
          · exact eq_zero_of_dualCone_eq_zero hsal fun φ hφ ↦ by
              simpa [Complexification.complexifyDual_re] using
                congrArg Complex.re (hP₁_vanish_K b hb φ hφ)
          · exact eq_zero_of_dualCone_eq_zero hsal fun φ hφ ↦ by
              simpa [Complexification.complexifyDual_im] using
                congrArg Complex.im (hP₁_vanish_K b hb φ hφ)
        have heq : (⟨a - b, 0⟩ : Complexification E) = ⟨a, 0⟩ - ⟨b, 0⟩ := by ext <;> simp
        rw [heq, map_sub, ha0, hb0, sub_self]
      have hcl : IsClosed {z : E | P₁ ⟨z, 0⟩ = 0} :=
        isClosed_singleton.preimage (P₁.continuous.comp
          (Metric.continuous_iff.mpr fun z ε hε ↦ ⟨ε, hε, fun z' hz' ↦ by
            rw [dist_eq_norm] at hz' ⊢
            have hsub_eq : (⟨z', 0⟩ : Complexification E) - ⟨z, 0⟩ = ⟨z' - z, 0⟩ := by
              ext <;> simp
            rw [hsub_eq, Complexification.norm_ofReal]
            exact hz'⟩))
      have hsub_cl : closure ((K : Set E) - (K : Set E)) ⊆ {z : E | P₁ ⟨z, 0⟩ = 0} :=
        closure_minimal hsub_zero hcl
      rw [htotal] at hsub_cl
      exact hsub_cl trivial
    have hsplit : v = ⟨v.re, 0⟩ + Complex.I • ⟨v.im, 0⟩ := by
      ext <;> simp
    rw [hsplit, map_add, map_smul, hre_zero v.re, hre_zero v.im, smul_zero, add_zero]
    exact rfl
  -- Now extract `P₀ ≠ 0` as the real leading-pole limit at `r`!
  have hr_ne_c : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr.ne'
  obtain ⟨P₀ℂ, hP₀_lim, _, hP₀_ne⟩ :=
    riesz_pole_limit hS_c hr_ne_c hm_pos (le_of_eq hr_spec_and_m.2)
  have hP₀_tend_C : Tendsto (fun k ↦ ((lam k - r : ℝ) : ℂ) ^ m •
      Ring.inverse ((lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S))
      atTop (𝓝 P₀ℂ) :=
    (hP₀_lim (fun k ↦ (lam k : ℂ))
      (Complex.continuous_ofReal.tendsto r |>.comp hlam_lim)
      (fun k ↦ ⟨fun heq ↦ (hlam_gt k).ne' (Complex.ofReal_injective heq),
        hunit_gt _ (by
          rw [Complex.norm_real, Real.norm_of_nonneg (lt_trans hr (hlam_gt k)).le]
          exact hlam_gt k)⟩)).congr fun k ↦ by rw [Complex.ofReal_sub]
  have hP₀_nz : P₀ℂ ≠ 0 := hP₀_ne (hr_spec_and_m.2 ▸ hm_pos) hr_spec_and_m.2.symm
  -- Real operator `P₀ x := (P₀ℂ ⟨x, 0⟩).re` obtained as the operator-norm limit!
  let Pseq : ℕ → E →L[ℝ] E := fun k ↦
    ((lam k - r) ^ m) • Ring.inverse (lam k • (1 : E →L[ℝ] E) - T)
  have hPseq_comm : ∀ k : ℕ, Complexification.complexifyCLM (Pseq k) =
      ((lam k - r : ℝ) : ℂ) ^ m •
        Ring.inverse ((lam k : ℂ) • (1 : Complexification E →L[ℂ] Complexification E) - S) := by
    intro k
    rw [← hinv_comm_lam k]
    apply ContinuousLinearMap.ext; intro v
    have hc : ((lam k - r : ℝ) : ℂ) ^ m = (((lam k - r) ^ m : ℝ) : ℂ) :=
      (Complex.ofReal_pow (lam k - r) m).symm
    ext
    · simp only [smul_apply, Complexification.complexifyCLM_re, Pseq, hc,
        Complexification.smul_re, Complex.ofReal_re, Complex.ofReal_im, zero_smul, sub_zero]
    · simp only [smul_apply, Complexification.complexifyCLM_im, Pseq, hc,
        Complexification.smul_im, Complex.ofReal_re, Complex.ofReal_im, zero_smul, zero_add]
  have hPseq_cauchy : CauchySeq Pseq := by
    have hCcauchy := hP₀_tend_C.cauchySeq
    rw [Metric.cauchySeq_iff] at hCcauchy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hCcauchy ε hε
    refine ⟨N, fun k hk l hl ↦ ?_⟩
    have h := hN k hk l hl
    rw [dist_eq_norm, ← hPseq_comm k, ← hPseq_comm l,
      show Complexification.complexifyCLM (Pseq k) - Complexification.complexifyCLM (Pseq l) =
        Complexification.complexifyCLM (Pseq k - Pseq l) by ext v <;> simp,
      Complexification.norm_complexifyCLM] at h
    rwa [dist_eq_norm]
  obtain ⟨P₀, hP₀_lim_R⟩ := cauchySeq_tendsto_of_complete hPseq_cauchy
  have hP₀_comp_eq : Complexification.complexifyCLM P₀ = P₀ℂ := by
    have ht : Tendsto (fun k ↦ Complexification.complexifyCLM (Pseq k)) atTop
        (𝓝 (Complexification.complexifyCLM P₀)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero] at hP₀_lim_R ⊢
      refine hP₀_lim_R.congr fun k ↦ ?_
      rw [show Complexification.complexifyCLM (Pseq k) - Complexification.complexifyCLM P₀ =
        Complexification.complexifyCLM (Pseq k - P₀) by ext v <;> simp,
        Complexification.norm_complexifyCLM]
    exact tendsto_nhds_unique (ht.congr fun k ↦ hPseq_comm k) hP₀_tend_C
  have hP₀_ne_R : P₀ ≠ 0 := fun h ↦ hP₀_nz (by rw [← hP₀_comp_eq, h]; ext v <;> simp)
  have hP₀_pos : ∀ x ∈ K, P₀ x ∈ K := fun x hx ↦
    K.isClosed.mem_of_tendsto
      (((ContinuousLinearMap.apply ℝ E x).continuous.continuousAt.tendsto).comp hP₀_lim_R)
      (Eventually.of_forall fun k ↦
        K.smul_mem (resolvent_mem_cone hpos (hlam_gt k) hx)
          (pow_nonneg (by linarith [hlam_gt k]) m))
  have hP₀_eq_left : (r • (1 : E →L[ℝ] E) - T) * P₀ = 0 := by
    have h1 : Tendsto (fun k ↦ (lam k • (1 : E →L[ℝ] E) - T) * Pseq k) atTop
        (𝓝 ((r • (1 : E →L[ℝ] E) - T) * P₀)) :=
      ((hlam_lim.smul_const (1 : E →L[ℝ] E)).sub tendsto_const_nhds).mul hP₀_lim_R
    have h2 : Tendsto (fun k ↦ (lam k • (1 : E →L[ℝ] E) - T) * Pseq k) atTop (𝓝 0) := by
      have heq : (fun k ↦ (lam k • (1 : E →L[ℝ] E) - T) * Pseq k) =
          fun k ↦ ((lam k - r) ^ m) • (1 : E →L[ℝ] E) := funext fun k ↦ by
        obtain ⟨uk, huk⟩ := isUnit_smul_one_sub_of_gt (hlam_gt k)
        dsimp [Pseq]; rw [mul_smul_comm, ← huk, Ring.inverse_unit uk, uk.mul_inv]
      rw [heq]
      have ht : Tendsto (fun k ↦ (lam k - r) ^ m) atTop (𝓝 0) := by
        have h := (hlam_lim.sub (tendsto_const_nhds (x := r))).pow m
        rwa [sub_self, zero_pow (by omega : m ≠ 0)] at h
      simpa using ht.smul_const (1 : E →L[ℝ] E)
    exact tendsto_nhds_unique h1 h2
  have hP₀_eq_right : P₀ * (r • (1 : E →L[ℝ] E) - T) = 0 := by
    have h1 : Tendsto (fun k ↦ Pseq k * (lam k • (1 : E →L[ℝ] E) - T)) atTop
        (𝓝 (P₀ * (r • (1 : E →L[ℝ] E) - T))) :=
      hP₀_lim_R.mul ((hlam_lim.smul_const (1 : E →L[ℝ] E)).sub tendsto_const_nhds)
    have h2 : Tendsto (fun k ↦ Pseq k * (lam k • (1 : E →L[ℝ] E) - T)) atTop (𝓝 0) := by
      have heq : (fun k ↦ Pseq k * (lam k • (1 : E →L[ℝ] E) - T)) =
          fun k ↦ ((lam k - r) ^ m) • (1 : E →L[ℝ] E) := funext fun k ↦ by
        obtain ⟨uk, huk⟩ := isUnit_smul_one_sub_of_gt (hlam_gt k)
        dsimp [Pseq]; rw [smul_mul_assoc, ← huk, Ring.inverse_unit uk, uk.inv_mul]
      rw [heq]
      have ht : Tendsto (fun k ↦ (lam k - r) ^ m) atTop (𝓝 0) := by
        have h := (hlam_lim.sub (tendsto_const_nhds (x := r))).pow m
        rwa [sub_self, zero_pow (by omega : m ≠ 0)] at h
      simpa using ht.smul_const (1 : E →L[ℝ] E)
    exact tendsto_nhds_unique h1 h2
  -- Since `P₀ ≠ 0` and `closure (K - K) = univ`, pick `u ∈ K` with `v := P₀ u ≠ 0`.
  have hex_u : ∃ u ∈ K, P₀ u ≠ 0 := by
    by_contra h; push Not at h
    apply hP₀_ne_R; ext x
    have hsub : (K : Set E) - (K : Set E) ⊆ {z : E | P₀ z = 0} := by
      rintro _ ⟨a, ha, b, hb, rfl⟩; simp [map_sub, h a ha, h b hb]
    have hcl : closure ((K : Set E) - (K : Set E)) ⊆ {z : E | P₀ z = 0} :=
      closure_minimal hsub (isClosed_singleton.preimage P₀.continuous)
    rw [htotal] at hcl
    exact hcl trivial
  obtain ⟨u, hu_mem, hv_ne⟩ := hex_u
  set v : E := P₀ u
  have hv_mem : v ∈ K := hP₀_pos u hu_mem
  have hv_eig : T v = r • v := by
    have h0 : ((r • (1 : E →L[ℝ] E) - T) * P₀) u = 0 := by rw [hP₀_eq_left]; rfl
    exact (sub_eq_zero.mp (by simpa [v] using h0)).symm
  -- Dual eigenvector `φ := clmDual P₀ φ₀` where `φ₀ ∈ dualCone K` separates `v ≠ 0`!
  obtain ⟨φ₀, hφ₀_mem, hφ₀_pos⟩ := exists_dualCone_pos_of_ne_zero hsal hv_mem hv_ne
  set φ : StrongDual ℝ E := clmDual P₀ φ₀
  have hφ_mem : φ ∈ dualCone K := fun x hx ↦ hφ₀_mem _ (hP₀_pos x hx)
  have hφ_ne : φ ≠ 0 := fun h ↦ by
    have : φ u = 0 := by simp [h]
    have : φ₀ v = 0 := by simpa [φ, clmDual_apply, v] using this
    linarith
  have hφ_eig : clmDual T φ = r • φ := by
    ext x
    have h0 : (P₀ * (r • (1 : E →L[ℝ] E) - T)) x = 0 := by rw [hP₀_eq_right]; rfl
    have h1 : P₀ (T x) = r • P₀ x :=
      (sub_eq_zero.mp (by simpa [map_sub, map_smul] using h0)).symm
    change φ₀ (P₀ (T x)) = r * φ₀ (P₀ x)
    rw [h1, map_smul, smul_eq_mul]
  exact ⟨⟨v, hv_mem, hv_ne, hv_eig⟩, ⟨φ, hφ_mem, hφ_ne, hφ_eig⟩⟩

/-- **Solid-Cone Corollary of Weak Krein–Rutman**: every solid salient proper cone
(`(interior (K : Set E)).Nonempty`) is total (`closure (K - K) = univ`), so
`krein_rutman_weak` applies directly. -/
theorem krein_rutman_weak_of_solid {K : ProperCone ℝ E}
    (hsal : (K : ConvexCone ℝ E).Salient)
    (hsolid : (interior (K : Set E)).Nonempty)
    {T : E →L[ℝ] E} (hT : IsCompactOperator T) (hpos : ∀ x ∈ K, T x ∈ K)
    (hr : 0 < opSpecRadius T) :
    (∃ v ∈ K, v ≠ 0 ∧ T v = opSpecRadius T • v) ∧
      (∃ φ ∈ dualCone K, φ ≠ 0 ∧ clmDual T φ = opSpecRadius T • φ) := by
  have htotal : closure ((K : Set E) - (K : Set E)) = Set.univ := by
    refine eq_univ_of_forall fun x ↦ subset_closure ?_
    obtain ⟨u, hu⟩ := hsolid
    obtain ⟨ε, hε_pos, hsub⟩ := exists_pos_sub_smul_mem hu (-x)
    refine ⟨ε⁻¹ • (u + ε • x), K.smul_mem (by simpa [smul_neg, sub_neg_eq_add] using hsub)
      (inv_nonneg.mpr hε_pos.le), ε⁻¹ • u, K.smul_mem (interior_subset hu)
      (inv_nonneg.mpr hε_pos.le), ?_⟩
    dsimp only
    rw [← smul_sub, add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hε_pos.ne', one_smul]
  exact krein_rutman_weak hsal htotal hT hpos hr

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
3. `r` is geometrically AND algebraically simple:
   `Module.finrank ℝ (LinearMap.ker (r • 1 - T).toLinearMap) = 1` and
   `LinearMap.ker ((r • 1 - T).toLinearMap ^ 2) = LinearMap.ker (r • 1 - T).toLinearMap`.
4. There exists a strictly positive dual eigenvector `φ ∈ dualCone K`
   (`∀ x ∈ K, x ≠ 0 → 0 < φ x`) with `clmDual T φ = r • φ`, geometrically AND algebraically
   simple (`finrank ker = 1` and `ker (· ^ 2) = ker`).
5. Uniqueness of positive eigenpair: for any `w ∈ K`, `w ≠ 0`, and `μ : ℝ` with `T w = μ • w`,
   we have `μ = r` and `∃ c : ℝ, 0 < c ∧ w = c • v`.

Adapts the compact-operator spectral theory of [brezis2011] and [evans2010] to strongly positive
operators on proper cones (primary source: Krein–Rutman 1948). -/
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
        LinearMap.ker (((r • (1 : E →L[ℝ] E) - T).toLinearMap) ^ 2) =
          LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap ∧
        (∃ φ ∈ dualCone K,
          (∀ x ∈ K, x ≠ 0 → 0 < φ x) ∧
          clmDual T φ = r • φ ∧
          Module.finrank ℝ
            (LinearMap.ker
              (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) = 1 ∧
          LinearMap.ker
            (((r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) ^ 2) =
            LinearMap.ker
              (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) ∧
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
    krein_rutman_weak_of_solid hsal hsolid hT hpos hr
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
  have hφv_pos : 0 < φ v := hφ_strict v hv_mem hv_ne
  -- Algebraic simplicity (primal): `ker ((r • 1 - T)^2) = ker (r • 1 - T)`.
  have halg : LinearMap.ker (((r • (1 : E →L[ℝ] E) - T).toLinearMap) ^ 2) =
      LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap := by
    refine le_antisymm (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · set z : E := (r • (1 : E →L[ℝ] E) - T) w
      have hz_ker : z ∈ LinearMap.ker (r • (1 : E →L[ℝ] E) - T).toLinearMap := by
        change (r • (1 : E →L[ℝ] E) - T) z = 0
        simpa [sq, z, Module.End.mul_apply] using hw
      rw [hker_eq, Submodule.mem_span_singleton] at hz_ker
      obtain ⟨c, hc⟩ := hz_ker
      have hφz : φ z = 0 := by
        dsimp [z]; rw [sub_apply, smul_apply, one_apply_eq_self, map_sub, map_smul, smul_eq_mul]
        have h := congrArg (fun ψ : StrongDual ℝ E ↦ ψ w) hφ_eig
        simp only [clmDual_apply, smul_apply, smul_eq_mul] at h
        linarith
      have hc0 : c = 0 :=
        (mul_eq_zero.mp (by rwa [← hc, map_smul, smul_eq_mul] at hφz)).resolve_right hφv_pos.ne'
      change z = 0
      rw [← hc, hc0, zero_smul]
    · change ((r • (1 : E →L[ℝ] E) - T).toLinearMap)
        (((r • (1 : E →L[ℝ] E) - T).toLinearMap) w) = 0
      rw [show ((r • (1 : E →L[ℝ] E) - T).toLinearMap) w = 0 from hw, map_zero]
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
  -- Algebraic simplicity (dual): `ker ((r • 1 - clmDual T)^2) = ker (r • 1 - clmDual T)`.
  have hker_dual_eq :
      LinearMap.ker
        (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap = ℝ ∙ φ := by
    have : FiniteDimensional ℝ
        (LinearMap.ker
          (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) :=
      Module.finite_of_finrank_pos (by omega)
    refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
    · refine Submodule.span_singleton_le_iff_mem _ _ |>.mpr ?_
      change (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) φ = 0
      rw [sub_apply, smul_apply, one_apply_eq_self, hφ_eig, sub_self]
    · rw [finrank_span_singleton hφ_ne, hfin_dual]
  have halg_dual :
      LinearMap.ker
        (((r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) ^ 2) =
      LinearMap.ker
        (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap := by
    refine le_antisymm (fun ψ hψ ↦ ?_) (fun ψ hψ ↦ ?_)
    · set η : StrongDual ℝ E :=
        (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) ψ
      have hη_ker : η ∈ LinearMap.ker
          (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap := by
        change (r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T) η = 0
        simpa [sq, η, Module.End.mul_apply] using hψ
      rw [hker_dual_eq, Submodule.mem_span_singleton] at hη_ker
      obtain ⟨c, hc⟩ := hη_ker
      have hηv : η v = 0 := by
        dsimp [η]; simp only [sub_apply, smul_apply, one_apply_eq_self, clmDual_apply,
          hv_eig, map_smul, smul_eq_mul]
        change r * ψ v - r * ψ v = 0
        ring
      have hc0 : c = 0 :=
        (mul_eq_zero.mp (by rwa [← hc, smul_apply, smul_eq_mul] at hηv)).resolve_right hφv_pos.ne'
      change η = 0
      rw [← hc, hc0, zero_smul]
    · change ((r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap)
        (((r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) ψ) = 0
      rw [show ((r • (1 : StrongDual ℝ E →L[ℝ] StrongDual ℝ E) - clmDual T).toLinearMap) ψ = 0
        from hψ, map_zero]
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
      (by rwa [← smul_eq_mul, ← map_smul, hc_eq]) hφv_pos.le
    exact ⟨hμ, c, hc_pos, hc_eq.symm⟩
  exact ⟨hr, v, hv_int, hv_eig, hfin, halg,
    ⟨φ, hφ_mem, hφ_strict, hφ_eig, hfin_dual, halg_dual⟩, huniq⟩

end StrongKreinRutman

end OptimizationDynamics.Foundations.Analysis.Normed.KreinRutmanTheorem
