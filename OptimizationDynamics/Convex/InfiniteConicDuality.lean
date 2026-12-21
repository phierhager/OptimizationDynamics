/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.RobinsonUrsescu
import OptimizationDynamics.Meta.Provenance
public import Mathlib.Topology.Algebra.Module.Spaces.ContinuousLinearMap
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Infinite-dimensional Banach conic and linear programming duality (`5.01`, `5.02`)

Proves weak duality, complementary slackness, strong duality, and dual attainment for conic
linear programs, inequality-form linear programs, and convex conic programs between arbitrary real
Banach spaces `X` and `Y` under Robinson / Zowe–Kurcyusz algebraic-interior (`core`)
qualifications — requiring neither reflexivity, finite dimensionality, surjectivity of `A`, nor
nonempty topological interior of the cone `K` (covering cones such as `ℓ²_+` and `L²_+`).

* **`banach_conic_weak_duality` / `banach_conic_complementary_slackness`**: weak duality and
  orthogonality characterization for `min { c x | x ∈ K, A x = b }`.
* **`banach_conic_strong_duality_of_core`**: dual attainment `∃ y : StrongDual ℝ Y` with
  `c - y.comp A ∈ banachDualCone K` and `p ≤ y b` under `0 ∈ core ((fun x ↦ A x - b) '' K)`.
* **`banach_conic_strong_duality_eq_of_core`**: extended-real zero duality gap with attained dual
  when finite.
* **`banach_lp_weak_duality` / `banach_lp_complementary_slackness` /
  `banach_lp_strong_duality_of_core`**: infinite-dimensional Banach LP duality for
  `min { c x | x ∈ K_X, A x - b ∈ K_Y }`.
* **`banach_conic_ineq_strong_duality_of_core`**: general Banach convex conic optimization
  `min { f x | x ∈ s, b - A x ∈ C }` with closed convex epigraph under algebraic-interior
  qualification (Lagrangian dual attainment without topological interior points).
-/

@[expose] public section

open Filter Set Topology OptimizationDynamics.ConvexAnalysis

namespace OptimizationDynamics.ConvexDuality

section BanachDualCone

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The positive dual cone `{ φ ∈ X* | ∀ x ∈ K, 0 ≤ φ x }` in `StrongDual ℝ X`. -/
def banachDualCone (K : Set X) : Set (StrongDual ℝ X) :=
  {φ | ∀ x ∈ K, 0 ≤ φ x}

@[simp]
theorem mem_banachDualCone_iff {K : Set X} {φ : StrongDual ℝ X} :
    φ ∈ banachDualCone K ↔ ∀ x ∈ K, 0 ≤ φ x :=
  Iff.rfl

theorem convex_banachDualCone (K : Set X) : Convex ℝ (banachDualCone K) := by
  intro φ₁ h₁ φ₂ h₂ a b ha hb _ x hx
  change 0 ≤ a * φ₁ x + b * φ₂ x
  exact add_nonneg (mul_nonneg ha (h₁ x hx)) (mul_nonneg hb (h₂ x hx))

theorem isClosed_banachDualCone (K : Set X) : IsClosed (banachDualCone K) := by
  have heq : banachDualCone K = ⋂ x ∈ K, {φ : StrongDual ℝ X | 0 ≤ φ x} := by
    ext φ; simp [banachDualCone]
  rw [heq]
  refine isClosed_biInter fun x _ ↦ isClosed_le continuous_const ?_
  refine (LipschitzWith.of_dist_le_mul (K := ‖x‖₊) fun φ₁ φ₂ ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  exact ((φ₁ - φ₂).le_opNorm x).trans_eq (by rw [mul_comm, coe_nnnorm])

end BanachDualCone

section CoreSeparationHelper

private lemma convex_segment_mem_interior {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Set E} (hM : Convex ℝ M) {w₁ w₀ : E} (hw₁ : w₁ ∈ M) (hw₀ : w₀ ∈ interior M)
    {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • w₁ + t • w₀ ∈ interior M := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hw₀ ⊢
  obtain ⟨ρ, hρ, hball⟩ := hw₀
  refine ⟨t * ρ, mul_pos ht0 hρ, fun z hz ↦ ?_⟩
  rw [Metric.mem_ball, dist_eq_norm] at hz
  let u : E := w₀ + t⁻¹ • (z - ((1 - t) • w₁ + t • w₀))
  have hu_mem : u ∈ Metric.ball w₀ ρ := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : u - w₀ = t⁻¹ • (z - ((1 - t) • w₁ + t • w₀)) := by simp [u]
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht0.le)]
    calc t⁻¹ * ‖z - ((1 - t) • w₁ + t • w₀)‖
        < t⁻¹ * (t * ρ) := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht0)
      _ = ρ := by field_simp [ht0.ne']
  have hz_eq : z = (1 - t) • w₁ + t • u := by
    dsimp [u]
    rw [smul_add, smul_smul, mul_inv_cancel₀ ht0.ne', one_smul]
    abel
  rw [hz_eq]
  exact hM hw₁ (hball hu_mem) (sub_nonneg.mpr ht1) ht0.le (by ring)

private lemma exists_dual_of_value_epigraph {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {M : Set (Y × ℝ)} (hM_conv : Convex ℝ M) {p s₀ : ℝ}
    (hnot : ((0 : Y), p) ∉ M) (hint : ((0 : Y), s₀) ∈ interior M)
    (hup : ∀ y r, (y, r) ∈ M → ∀ r', r ≤ r' → (y, r') ∈ M) :
    ∃ ψ : StrongDual ℝ Y, ∀ y r, (y, r) ∈ M → p ≤ r - ψ y := by
  have hnot_int : ((0 : Y), p) ∉ interior M := fun h ↦ hnot (interior_subset h)
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_point_open hM_conv.interior isOpen_interior hnot_int
  let ψ₀ : StrongDual ℝ Y := φ.comp (ContinuousLinearMap.inl ℝ Y ℝ)
  let α : ℝ := φ (0, 1)
  have hφ_split (y : Y) (r : ℝ) : φ (y, r) = ψ₀ y + α * r := by
    have heq : (y, r) = (y, (0 : ℝ)) + r • ((0 : Y), (1 : ℝ)) := by
      ext <;> simp
    rw [heq, map_add, map_smul, smul_eq_mul]
    simp [ψ₀, α, mul_comm]
  have hle_M (y : Y) (r : ℝ) (hy : (y, r) ∈ M) : α * p ≤ ψ₀ y + α * r := by
    have hstep (n : ℕ) : α * p <
        (1 - ((n : ℝ) + 1)⁻¹) * (ψ₀ y + α * r) + ((n : ℝ) + 1)⁻¹ * (α * s₀) := by
      have ht0 : (0 : ℝ) < ((n : ℝ) + 1)⁻¹ := by positivity
      have ht1 : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hmem := convex_segment_mem_interior hM_conv hy hint ht0 ht1
      have hlt := hφ _ hmem
      have hlhs : φ (0, p) = α * p := by simpa [map_zero] using hφ_split 0 p
      have hrhs : φ ((1 - ((n : ℝ) + 1)⁻¹) • (y, r) + ((n : ℝ) + 1)⁻¹ • ((0 : Y), s₀)) =
          (1 - ((n : ℝ) + 1)⁻¹) * (ψ₀ y + α * r) + ((n : ℝ) + 1)⁻¹ * (α * s₀) := by
        rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hφ_split, hφ_split]
        simp [map_zero]
      linarith
    have hlim : Tendsto (fun n : ℕ ↦
        (1 - ((n : ℝ) + 1)⁻¹) * (ψ₀ y + α * r) + ((n : ℝ) + 1)⁻¹ * (α * s₀))
        atTop (𝓝 (ψ₀ y + α * r)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (((tendsto_const_nhds (x := (1 : ℝ))).sub h0).mul_const (ψ₀ y + α * r)).add
        (h0.mul_const (α * s₀))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hstep n).le)
  have hα_nn : 0 ≤ α := by
    by_contra hneg
    push Not at hneg
    let r' : ℝ := max s₀ (p + 1) + 1
    have hmem : ((0 : Y), r') ∈ M := hup 0 s₀ (interior_subset hint) r' (by
      dsimp [r']; linarith [le_max_left s₀ (p + 1)])
    have hle := hle_M 0 r' hmem
    simp only [map_zero, zero_add] at hle
    have hgt : p < r' := by dsimp [r']; linarith [le_max_right s₀ (p + 1)]
    nlinarith
  have hα_pos : 0 < α := by
    rcases eq_or_lt_of_le hα_nn with hα0 | hαpos
    · exfalso
      have hlt := hφ _ hint
      rw [hφ_split, hφ_split, ← hα0] at hlt
      simp only [map_zero, zero_mul, add_zero] at hlt
      exact lt_irrefl 0 hlt
    · exact hαpos
  refine ⟨-(α⁻¹ • ψ₀), fun y r hy ↦ ?_⟩
  have hle := hle_M y r hy
  simp only [neg_apply, smul_apply, smul_eq_mul, sub_neg_eq_add]
  have hdiv := div_le_div_of_nonneg_right hle hα_pos.le
  rw [mul_div_cancel_left₀ p hα_pos.ne', add_div, mul_div_cancel_left₀ r hα_pos.ne'] at hdiv
  linarith [show α⁻¹ * ψ₀ y = ψ₀ y / α by rw [div_eq_inv_mul]]

end CoreSeparationHelper

section BanachConic

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Primal feasibility for the Banach standard-form conic program
`min { c x | x ∈ K, A x = b }`. -/
def IsBanachConicPrimalFeasible (K : Set X) (A : X →L[ℝ] Y) (b : Y) (x : X) : Prop :=
  x ∈ K ∧ A x = b

/-- Dual feasibility for the Banach conic dual `max { y b | c - y.comp A ∈ K^∘ }`. -/
def IsBanachConicDualFeasible (K : Set X) (A : X →L[ℝ] Y) (c : StrongDual ℝ X)
    (y : StrongDual ℝ Y) : Prop :=
  c - y.comp A ∈ banachDualCone K

/-- Extended-real primal value of `min { c x | x ∈ K, A x = b }`. -/
noncomputable def banachConicPrimalValue (K : Set X) (A : X →L[ℝ] Y) (b : Y)
    (c : StrongDual ℝ X) : EReal :=
  ⨅ x ∈ {x | IsBanachConicPrimalFeasible K A b x}, (c x : EReal)

/-- Extended-real dual value of `max { y b | c - y.comp A ∈ K^∘ }`. -/
noncomputable def banachConicDualValue (K : Set X) (A : X →L[ℝ] Y) (b : Y)
    (c : StrongDual ℝ X) : EReal :=
  ⨆ y ∈ {y | IsBanachConicDualFeasible K A c y}, (y b : EReal)

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Banach conic weak duality** between any feasible primal-dual pair. -/
@[main_result, folklore]
theorem banach_conic_weak_duality {K : Set X} {A : X →L[ℝ] Y} {b : Y} {c : StrongDual ℝ X}
    {x : X} {y : StrongDual ℝ Y}
    (hx : IsBanachConicPrimalFeasible K A b x)
    (hy : IsBanachConicDualFeasible K A c y) :
    y b ≤ c x := by
  have h0 := hy x hx.1
  change 0 ≤ c x - y (A x) at h0
  rw [hx.2] at h0
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Banach conic complementary slackness**: zero duality gap equals zero dual-slack pairing. -/
@[main_result, folklore]
theorem banach_conic_complementary_slackness {K : Set X} {A : X →L[ℝ] Y} {b : Y}
    {c : StrongDual ℝ X} {x : X} {y : StrongDual ℝ Y}
    (hx : IsBanachConicPrimalFeasible K A b x)
    (_hy : IsBanachConicDualFeasible K A c y) :
    c x = y b ↔ (c - y.comp A) x = 0 := by
  change c x = y b ↔ c x - y (A x) = 0
  rw [hx.2]
  constructor <;> intro h <;> linarith

/-- **Banach conic strong duality and dual attainment under algebraic-interior (`core`)
qualification (`5.02`).** Works on arbitrary real Banach spaces `X`, `Y` without reflexivity,
finite dimensionality, surjectivity of `A`, or nonempty topological interior of `K`.

This formalization differs from [zowe1979] Theorem 3.1 by deriving linear conic strong duality
and dual attainment for arbitrary finite lower bounds `p` (even when the primal infimum is not
attained) via the Robinson–Ursescu open mapping theorem and convex epigraph separation. -/
@[main_result, cite zowe1979
  "Section 3, conic Lagrange duality under algebraic-interior qualification"
  (relation := adapted)]
theorem banach_conic_strong_duality_of_core
    {K : Set X} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : X) ∈ K) (hK_cone : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K)
    (A : X →L[ℝ] Y) (b : Y) (c : StrongDual ℝ X)
    {x₀ : X} (hx₀ : IsBanachConicPrimalFeasible K A b x₀)
    (hcore : IsAlgebraicInterior ((fun x ↦ A x - b) '' K) 0)
    {p : ℝ} (hp : ∀ x, IsBanachConicPrimalFeasible K A b x → p ≤ c x) :
    ∃ y : StrongDual ℝ Y, IsBanachConicDualFeasible K A c y ∧ p ≤ y b := by
  classical
  let F : X → Set Y := fun x ↦ if x ∈ K then {A x - b} else ∅
  have hgraph : {q : X × Y | q.2 ∈ F q.1} = {q : X × Y | q.1 ∈ K ∧ q.2 = A q.1 - b} := by
    ext ⟨x, y⟩
    simp only [Set.mem_ofPred_eq, F]
    by_cases hx : x ∈ K <;> simp [hx]
  have hF_closed : IsClosed {q : X × Y | q.2 ∈ F q.1} := by
    rw [hgraph]
    exact (hK_closed.preimage continuous_fst).inter
      (isClosed_eq continuous_snd ((A.continuous.comp continuous_fst).sub continuous_const))
  have hF_conv : Convex ℝ {q : X × Y | q.2 ∈ F q.1} := by
    rw [hgraph]
    rintro ⟨x₁, y₁⟩ ⟨hx₁, hy₁⟩ ⟨x₂, y₂⟩ ⟨hx₂, hy₂⟩ a t ha ht hat
    refine ⟨hK_conv hx₁ hx₂ ha ht hat, ?_⟩
    change a • y₁ + t • y₂ = A (a • x₁ + t • x₂) - b
    dsimp only at hy₁ hy₂
    rw [hy₁, hy₂, map_add, map_smul, map_smul, smul_sub, smul_sub]
    have hb : a • b + t • b = b := by rw [← add_smul, hat, one_smul]
    calc a • A x₁ - a • b + (t • A x₂ - t • b)
        = (a • A x₁ + t • A x₂) - (a • b + t • b) := by abel
      _ = (a • A x₁ + t • A x₂) - b := by rw [hb]
  have hF_x₀ : (0 : Y) ∈ F x₀ := by simp [F, hx₀.1, hx₀.2]
  have hF_union : (⋃ x, F x) = (fun x ↦ A x - b) '' K := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, F]
    constructor
    · rintro ⟨x, hx⟩
      by_cases hxK : x ∈ K
      · simp only [hxK, ↓reduceIte, Set.mem_singleton_iff] at hx
        exact ⟨x, hxK, hx.symm⟩
      · simp [hxK] at hx
    · rintro ⟨x, hxK, rfl⟩
      exact ⟨x, by simp [hxK]⟩
  rw [← hF_union] at hcore
  obtain ⟨r, hr_pos, hball⟩ := robinson_ursescu_open_mapping hF_closed hF_conv hF_x₀ hcore
    (δ := 1) zero_lt_one
  let M : Set (Y × ℝ) := {w | ∃ x ∈ K, A x - b = w.1 ∧ c x < w.2}
  have hM_conv : Convex ℝ M := by
    rintro ⟨y₁, r₁⟩ ⟨x₁, hx₁, hy₁, hr₁⟩ ⟨y₂, r₂⟩ ⟨x₂, hx₂, hy₂, hr₂⟩ a t ha ht hat
    refine ⟨a • x₁ + t • x₂, hK_conv hx₁ hx₂ ha ht hat, ?_, ?_⟩
    · change A (a • x₁ + t • x₂) - b = a • y₁ + t • y₂
      dsimp only at hy₁ hy₂
      rw [← hy₁, ← hy₂, map_add, map_smul, map_smul, smul_sub, smul_sub]
      have hb : a • b + t • b = b := by rw [← add_smul, hat, one_smul]
      calc (a • A x₁ + t • A x₂) - b
          = (a • A x₁ + t • A x₂) - (a • b + t • b) := by rw [hb]
        _ = a • A x₁ - a • b + (t • A x₂ - t • b) := by abel
    · change c (a • x₁ + t • x₂) < a * r₁ + t * r₂
      rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      rcases ha.eq_or_lt with rfl | ha0
      · have ht1 : t = 1 := by linarith
        simpa [ht1] using hr₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₁ ha0)
          (mul_le_mul_of_nonneg_left hr₂.le ht)
  have hnot : ((0 : Y), p) ∉ M := by
    rintro ⟨x, hxK, hAx, hcx⟩
    have hAxb : A x = b := sub_eq_zero.mp hAx
    linarith [hp x ⟨hxK, hAxb⟩]
  let s₀ : ℝ := c x₀ + ‖c‖ + 2
  have hint : ((0 : Y), s₀) ∈ interior M := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun ⟨y, s⟩ hys ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hys
    have hy_ball : y ∈ Metric.closedBall (0 : Y) r := by
      rw [Metric.mem_closedBall]
      exact (hys.1.trans_le (min_le_left _ _)).le
    have hs_lt : |s - s₀| < 1 := by
      simpa [Real.dist_eq] using hys.2.trans_le (min_le_right _ _)
    obtain ⟨x, hx_ball, hxy⟩ := mem_iUnion₂.mp (hball hy_ball)
    have hxK : x ∈ K := by
      by_contra hnotK
      simp [F, hnotK] at hxy
    simp only [F, hxK, ↓reduceIte, Set.mem_singleton_iff] at hxy
    have hcx_le : c x ≤ c x₀ + ‖c‖ := by
      have hdist : ‖x - x₀‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm] using hx_ball
      have hsub : c x - c x₀ ≤ ‖c‖ * ‖x - x₀‖ := by
        have h1 : c (x - x₀) ≤ ‖c (x - x₀)‖ := le_abs_self _
        have h2 := h1.trans (c.le_opNorm (x - x₀))
        rwa [map_sub] at h2
      nlinarith [norm_nonneg c]
    refine ⟨x, hxK, hxy.symm, ?_⟩
    dsimp [s₀] at hs_lt
    linarith [(abs_lt.mp hs_lt).1]
  have hup : ∀ y r, (y, r) ∈ M → ∀ r', r ≤ r' → (y, r') ∈ M :=
    fun _ _ ⟨x, hxK, hAx, hcx⟩ _ hrr' ↦ ⟨x, hxK, hAx, hcx.trans_le hrr'⟩
  obtain ⟨y, hy⟩ := exists_dual_of_value_epigraph hM_conv hnot hint hup
  refine ⟨y, ?_, ?_⟩
  · intro z hzK
    change 0 ≤ c z - y (A z)
    by_contra hneg
    push Not at hneg
    have hbound (t : ℝ) (ht : 0 ≤ t) : p ≤ t * (c z - y (A z)) + y b + 1 := by
      have hmem : (A (t • z) - b, c (t • z) + 1) ∈ M :=
        ⟨t • z, hK_cone z hzK t ht, rfl, by linarith⟩
      have hle := hy _ _ hmem
      simp only [map_smul, map_sub, smul_eq_mul] at hle
      linarith
    have hpos : 0 < y (A z) - c z := by linarith
    let t : ℝ := max 0 ((y b + 1 - p + 1) / (y (A z) - c z))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hmul : y b + 1 - p + 1 ≤ t * (y (A z) - c z) := by
      calc y b + 1 - p + 1
          = ((y b + 1 - p + 1) / (y (A z) - c z)) * (y (A z) - c z) := by
            field_simp [hpos.ne']
        _ ≤ t * (y (A z) - c z) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    linarith [hbound t ht0]
  · have hstep (n : ℕ) : p ≤ ((n : ℝ) + 1)⁻¹ + y b := by
      have hmem : (A 0 - b, c 0 + ((n : ℝ) + 1)⁻¹) ∈ M :=
        ⟨0, hK_zero, rfl, by
          simp only [map_zero, zero_add]
          exact inv_pos.mpr (by positivity)⟩
      have hle := hy _ _ hmem
      simp only [map_zero, zero_sub, map_neg, sub_neg_eq_add, zero_add] at hle
      linarith
    have hlim : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹ + y b) atTop (𝓝 (y b)) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using h0.add tendsto_const_nhds
    exact ge_of_tendsto hlim (Eventually.of_forall hstep)

/-- **Extended-real Banach conic strong duality under algebraic-interior qualification (`5.02`).**
The dual supremum equals the primal infimum, and is attained whenever the primal value is
finite.

This formalization differs from [zowe1979] Section 3 by packaging both the finite attained case
and the unbounded-below (`⊥`) case into a single `EReal` equality. -/
@[main_result, cite zowe1979
  "Section 3, zero duality gap and dual attainment under core qualification"
  (relation := adapted)]
theorem banach_conic_strong_duality_eq_of_core
    {K : Set X} (hK_closed : IsClosed K) (hK_conv : Convex ℝ K)
    (hK_zero : (0 : X) ∈ K) (hK_cone : ∀ x ∈ K, ∀ t : ℝ, 0 ≤ t → t • x ∈ K)
    (A : X →L[ℝ] Y) (b : Y) (c : StrongDual ℝ X)
    {x₀ : X} (hx₀ : IsBanachConicPrimalFeasible K A b x₀)
    (hcore : IsAlgebraicInterior ((fun x ↦ A x - b) '' K) 0) :
    banachConicDualValue K A b c = banachConicPrimalValue K A b c ∧
      (banachConicPrimalValue K A b c ≠ ⊥ →
        ∃ y : StrongDual ℝ Y, IsBanachConicDualFeasible K A c y ∧
          (y b : EReal) = banachConicPrimalValue K A b c) := by
  have hweak : banachConicDualValue K A b c ≤ banachConicPrimalValue K A b c :=
    iSup₂_le fun _ hy ↦ le_iInf₂ fun _ hx ↦
      EReal.coe_le_coe_iff.mpr (banach_conic_weak_duality hx hy)
  have htop : banachConicPrimalValue K A b c ≠ ⊤ := by
    have hle : banachConicPrimalValue K A b c ≤ (c x₀ : EReal) := biInf_le _ hx₀
    exact (hle.trans_lt (EReal.coe_lt_top _)).ne
  by_cases hbot : banachConicPrimalValue K A b c = ⊥
  · refine ⟨le_antisymm hweak (by rw [hbot]; exact bot_le), fun h ↦ absurd hbot h⟩
  · let p : ℝ := (banachConicPrimalValue K A b c).toReal
    have hp_eq : (p : EReal) = banachConicPrimalValue K A b c := EReal.coe_toReal htop hbot
    have hp_le : ∀ x, IsBanachConicPrimalFeasible K A b x → p ≤ c x := by
      intro x hx
      rw [← EReal.coe_le_coe_iff, hp_eq]
      exact biInf_le _ hx
    obtain ⟨y, hy_feas, hy_ge⟩ := banach_conic_strong_duality_of_core hK_closed hK_conv hK_zero
      hK_cone A b c hx₀ hcore hp_le
    have hy_eq : (y b : EReal) = banachConicPrimalValue K A b c := by
      refine le_antisymm ?_ ?_
      · exact le_iInf₂ fun _ hx ↦ EReal.coe_le_coe_iff.mpr (banach_conic_weak_duality hx hy_feas)
      · rw [← hp_eq]; exact EReal.coe_le_coe_iff.mpr hy_ge
    refine ⟨le_antisymm hweak ?_, fun _ ↦ ⟨y, hy_feas, hy_eq⟩⟩
    rw [← hy_eq]
    exact le_biSup (f := fun y : StrongDual ℝ Y ↦ (y b : EReal)) hy_feas

end BanachConic

section BanachLP

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- Primal feasibility for the infinite-dimensional Banach LP
`min { c x | x ∈ K_X, A x - b ∈ K_Y }`. -/
def IsBanachLPPrimalFeasible (K_X : Set X) (K_Y : Set Y) (A : X →L[ℝ] Y) (b : Y) (x : X) : Prop :=
  x ∈ K_X ∧ A x - b ∈ K_Y

/-- Dual feasibility for the infinite-dimensional Banach LP dual
`max { y b | y ∈ K_Y^∘, c - y.comp A ∈ K_X^∘ }`. -/
def IsBanachLPDualFeasible (K_X : Set X) (K_Y : Set Y) (A : X →L[ℝ] Y) (c : StrongDual ℝ X)
    (y : StrongDual ℝ Y) : Prop :=
  y ∈ banachDualCone K_Y ∧ c - y.comp A ∈ banachDualCone K_X

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Infinite-dimensional Banach LP weak duality (`5.01`).** -/
@[main_result, folklore]
theorem banach_lp_weak_duality {K_X : Set X} {K_Y : Set Y} {A : X →L[ℝ] Y} {b : Y}
    {c : StrongDual ℝ X} {x : X} {y : StrongDual ℝ Y}
    (hx : IsBanachLPPrimalFeasible K_X K_Y A b x)
    (hy : IsBanachLPDualFeasible K_X K_Y A c y) :
    y b ≤ c x := by
  have h1 : 0 ≤ y (A x - b) := hy.1 (A x - b) hx.2
  have h2 : 0 ≤ c x - y (A x) := hy.2 x hx.1
  rw [map_sub] at h1
  linarith

omit [CompleteSpace X] [CompleteSpace Y] in
/-- **Infinite-dimensional Banach LP complementary slackness (`5.01`).** -/
@[main_result, folklore]
theorem banach_lp_complementary_slackness {K_X : Set X} {K_Y : Set Y} {A : X →L[ℝ] Y} {b : Y}
    {c : StrongDual ℝ X} {x : X} {y : StrongDual ℝ Y}
    (hx : IsBanachLPPrimalFeasible K_X K_Y A b x)
    (hy : IsBanachLPDualFeasible K_X K_Y A c y) :
    c x = y b ↔ (c - y.comp A) x = 0 ∧ y (A x - b) = 0 := by
  have h1 : 0 ≤ y (A x - b) := hy.1 (A x - b) hx.2
  have h2 : 0 ≤ (c - y.comp A) x := hy.2 x hx.1
  have hsum : (c - y.comp A) x + y (A x - b) = c x - y b := by
    change c x - y (A x) + y (A x - b) = c x - y b
    rw [map_sub]; ring
  constructor
  · intro heq; constructor <;> linarith
  · rintro ⟨ha, hb⟩; linarith

/-- **Infinite-dimensional Banach LP strong duality and dual attainment (`5.01`).**
Proves strong duality for `min { c x | x ∈ K_X, A x - b ∈ K_Y }` on arbitrary real Banach spaces
`X, Y` under algebraic-interior qualification (via slack reduction to
`banach_conic_strong_duality_of_core`).

This formalization differs from [zowe1979] Theorem 3.1 by reducing inequality-form Banach linear
programs to equality-form conic programs on `X × Y` and proving dual attainment for every finite
lower bound `p` without requiring primal attainment or nonempty topological interiors. -/
@[main_result, cite zowe1979
  "Section 3, infinite-dimensional linear programming strong duality"
  (relation := adapted)]
theorem banach_lp_strong_duality_of_core
    {K_X : Set X} (hKX_closed : IsClosed K_X) (hKX_conv : Convex ℝ K_X)
    (hKX_zero : (0 : X) ∈ K_X) (hKX_cone : ∀ x ∈ K_X, ∀ t : ℝ, 0 ≤ t → t • x ∈ K_X)
    {K_Y : Set Y} (hKY_closed : IsClosed K_Y) (hKY_conv : Convex ℝ K_Y)
    (hKY_zero : (0 : Y) ∈ K_Y) (hKY_cone : ∀ s ∈ K_Y, ∀ t : ℝ, 0 ≤ t → t • s ∈ K_Y)
    (A : X →L[ℝ] Y) (b : Y) (c : StrongDual ℝ X)
    {x₀ : X} (hx₀ : IsBanachLPPrimalFeasible K_X K_Y A b x₀)
    (hcore : IsAlgebraicInterior ((fun q : X × Y ↦ A q.1 - q.2 - b) '' (K_X ×ˢ K_Y)) 0)
    {p : ℝ} (hp : ∀ x, IsBanachLPPrimalFeasible K_X K_Y A b x → p ≤ c x) :
    ∃ y : StrongDual ℝ Y, IsBanachLPDualFeasible K_X K_Y A c y ∧ p ≤ y b := by
  let A' : (X × Y) →L[ℝ] Y :=
    A.comp (ContinuousLinearMap.fst ℝ X Y) - ContinuousLinearMap.snd ℝ X Y
  let c' : StrongDual ℝ (X × Y) := c.comp (ContinuousLinearMap.fst ℝ X Y)
  have hK_closed : IsClosed (K_X ×ˢ K_Y) := hKX_closed.prod hKY_closed
  have hK_conv : Convex ℝ (K_X ×ˢ K_Y) := hKX_conv.prod hKY_conv
  have hK_zero : ((0 : X), (0 : Y)) ∈ K_X ×ˢ K_Y := ⟨hKX_zero, hKY_zero⟩
  have hK_cone : ∀ q ∈ K_X ×ˢ K_Y, ∀ t : ℝ, 0 ≤ t → t • q ∈ K_X ×ˢ K_Y :=
    fun q hq t ht ↦ ⟨hKX_cone q.1 hq.1 t ht, hKY_cone q.2 hq.2 t ht⟩
  have hq₀ : IsBanachConicPrimalFeasible (K_X ×ˢ K_Y) A' b (x₀, A x₀ - b) := by
    refine ⟨⟨hx₀.1, hx₀.2⟩, ?_⟩
    change A x₀ - (A x₀ - b) = b
    abel
  have hcore' : IsAlgebraicInterior ((fun q : X × Y ↦ A' q - b) '' (K_X ×ˢ K_Y)) 0 := by
    have heq : (fun q : X × Y ↦ A' q - b) = fun q : X × Y ↦ A q.1 - q.2 - b := rfl
    rwa [heq]
  have hp' : ∀ q, IsBanachConicPrimalFeasible (K_X ×ˢ K_Y) A' b q → p ≤ c' q := by
    rintro ⟨x, s⟩ ⟨⟨hxK, hsK⟩, hEq⟩
    change A x - s = b at hEq
    have hmem : A x - b ∈ K_Y := by
      have : A x - b = s := by rw [← hEq]; abel
      rwa [this]
    exact hp x ⟨hxK, hmem⟩
  obtain ⟨y, hy_feas, hy_ge⟩ := banach_conic_strong_duality_of_core
    hK_closed hK_conv hK_zero hK_cone A' b c' hq₀ hcore' hp'
  refine ⟨y, ⟨?_, ?_⟩, hy_ge⟩
  · intro s hsK
    have h := hy_feas ((0 : X), s) ⟨hKX_zero, hsK⟩
    simpa [c', A', map_zero, map_neg] using h
  · intro x hxK
    have h := hy_feas (x, (0 : Y)) ⟨hxK, hKY_zero⟩
    simpa [c', A', map_zero, sub_zero] using h

end BanachLP

section BanachConvexConic

variable {X Y : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]

/-- **Banach convex conic strong duality and Lagrangian dual attainment under algebraic-interior
qualification (`5.02`).** For any closed convex set `s ⊆ X`, closed convex cone `C ⊆ Y`,
convex objective `f : X → ℝ` with closed epigraph on `s`, and continuous linear map `A : X →L[ℝ] Y`,
if `b - A x₀ ∈ C` and `0 ∈ core ((fun q ↦ b - A q.1 - q.2) '' (s ×ˢ C))`, then every finite lower
bound `p` on `{x ∈ s | b - A x ∈ C}` is certified by a continuous dual multiplier
`y ∈ banachDualCone C` satisfying `∀ x ∈ s, p ≤ f x - y (b - A x)`.

This formalization differs from [robinson1976] Theorem 1 by combining the Robinson–Ursescu open
mapping theorem with convex epigraph separation directly on arbitrary real Banach spaces without
assuming topological interior points of `C` or continuity of `f` on all of `X`. -/
@[main_result, cite robinson1976
  "Theorem 1, generalized-equation regularity for conic strong duality"
  (relation := adapted)]
theorem banach_conic_ineq_strong_duality_of_core
    {s : Set X} (hs_conv : Convex ℝ s)
    {C : Set Y} (hC_closed : IsClosed C) (hC_conv : Convex ℝ C)
    (hC_cone : ∀ c ∈ C, ∀ t : ℝ, 0 ≤ t → t • c ∈ C)
    {f : X → ℝ} (hf_conv : ConvexOn ℝ s f)
    (hf_epi_closed : IsClosed {q : X × ℝ | q.1 ∈ s ∧ f q.1 ≤ q.2})
    (A : X →L[ℝ] Y) (b : Y)
    {x₀ : X} (hx₀_s : x₀ ∈ s) (hx₀_C : b - A x₀ ∈ C)
    (hcore : IsAlgebraicInterior ((fun q : X × Y ↦ b - A q.1 - q.2) '' (s ×ˢ C)) 0)
    {p : ℝ} (hp : ∀ x ∈ s, b - A x ∈ C → p ≤ f x) :
    ∃ y ∈ banachDualCone C, ∀ x ∈ s, p ≤ f x - y (b - A x) := by
  classical
  let F : (X × Y × ℝ) → Set Y := fun q ↦
    if q.1 ∈ s ∧ f q.1 ≤ q.2.2 ∧ q.2.1 ∈ C then {b - A q.1 - q.2.1} else ∅
  have hgraph : {w : (X × Y × ℝ) × Y | w.2 ∈ F w.1} =
      {w | (w.1.1 ∈ s ∧ f w.1.1 ≤ w.1.2.2) ∧ w.1.2.1 ∈ C ∧ w.2 = b - A w.1.1 - w.1.2.1} := by
    ext ⟨⟨x, c, r⟩, y⟩
    simp only [Set.mem_ofPred_eq, F]
    by_cases h : x ∈ s ∧ f x ≤ r ∧ c ∈ C
    · simp [h]
    · simp only [h, ↓reduceIte, Set.mem_empty_iff_false, false_iff, not_and]
      intro h1 h2; exfalso; exact h ⟨h1.1, h1.2, h2⟩
  have hF_closed : IsClosed {w : (X × Y × ℝ) × Y | w.2 ∈ F w.1} := by
    rw [hgraph]
    have h1 : IsClosed {w : (X × Y × ℝ) × Y | w.1.1 ∈ s ∧ f w.1.1 ≤ w.1.2.2} :=
      hf_epi_closed.preimage
        ((continuous_fst.comp continuous_fst).prodMk
          (continuous_snd.comp (continuous_snd.comp continuous_fst)))
    have h2 : IsClosed {w : (X × Y × ℝ) × Y | w.1.2.1 ∈ C} :=
      hC_closed.preimage (continuous_fst.comp (continuous_snd.comp continuous_fst))
    have h3 : IsClosed {w : (X × Y × ℝ) × Y | w.2 = b - A w.1.1 - w.1.2.1} :=
      isClosed_eq continuous_snd
        ((continuous_const.sub (A.continuous.comp (continuous_fst.comp continuous_fst))).sub
          (continuous_fst.comp (continuous_snd.comp continuous_fst)))
    exact h1.inter (h2.inter h3)
  have hF_conv : Convex ℝ {w : (X × Y × ℝ) × Y | w.2 ∈ F w.1} := by
    rw [hgraph]
    rintro ⟨⟨x₁, c₁, r₁⟩, y₁⟩ ⟨⟨hx₁, hr₁⟩, hc₁, hy₁⟩
      ⟨⟨x₂, c₂, r₂⟩, y₂⟩ ⟨⟨hx₂, hr₂⟩, hc₂, hy₂⟩ a t ha ht hat
    refine ⟨⟨hs_conv hx₁ hx₂ ha ht hat, ?_⟩, hC_conv hc₁ hc₂ ha ht hat, ?_⟩
    · exact (hf_conv.2 hx₁ hx₂ ha ht hat).trans
        (add_le_add (mul_le_mul_of_nonneg_left hr₁ ha) (mul_le_mul_of_nonneg_left hr₂ ht))
    · change a • y₁ + t • y₂ = b - A (a • x₁ + t • x₂) - (a • c₁ + t • c₂)
      dsimp only at hy₁ hy₂
      rw [hy₁, hy₂, map_add, map_smul, map_smul]
      have hb : a • b + t • b = b := by rw [← add_smul, hat, one_smul]
      calc a • (b - A x₁ - c₁) + t • (b - A x₂ - c₂)
          = (a • b + t • b) - (a • A x₁ + t • A x₂) - (a • c₁ + t • c₂) := by
            simp only [smul_sub]; abel
        _ = b - (a • A x₁ + t • A x₂) - (a • c₁ + t • c₂) := by rw [hb]
  have hF_q₀ : (0 : Y) ∈ F (x₀, b - A x₀, f x₀) := by
    simp [F, hx₀_s, hx₀_C]
  have hF_union : (⋃ q, F q) = (fun q : X × Y ↦ b - A q.1 - q.2) '' (s ×ˢ C) := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_image, F]
    constructor
    · rintro ⟨⟨x, c, r⟩, h⟩
      by_cases hx : x ∈ s ∧ f x ≤ r ∧ c ∈ C
      · simp only [hx] at h
        exact ⟨(x, c), ⟨hx.1, hx.2.2⟩, h.symm⟩
      · simp [hx] at h
    · rintro ⟨⟨x, c⟩, ⟨hxs, hcC⟩, rfl⟩
      exact ⟨(x, c, f x), by simp [hxs, hcC]⟩
  rw [← hF_union] at hcore
  obtain ⟨r, hr_pos, hball⟩ := robinson_ursescu_open_mapping hF_closed hF_conv hF_q₀ hcore
    (δ := 1) zero_lt_one
  let M : Set (Y × ℝ) := {w | ∃ x ∈ s, ∃ c ∈ C, b - A x - c = w.1 ∧ f x < w.2}
  have hM_conv : Convex ℝ M := by
    rintro ⟨y₁, r₁⟩ ⟨x₁, hx₁, c₁, hc₁, hy₁, hr₁⟩ ⟨y₂, r₂⟩ ⟨x₂, hx₂, c₂, hc₂, hy₂, hr₂⟩
      a t ha ht hat
    refine ⟨a • x₁ + t • x₂, hs_conv hx₁ hx₂ ha ht hat,
      a • c₁ + t • c₂, hC_conv hc₁ hc₂ ha ht hat, ?_, ?_⟩
    · change b - A (a • x₁ + t • x₂) - (a • c₁ + t • c₂) = a • y₁ + t • y₂
      dsimp only at hy₁ hy₂
      rw [← hy₁, ← hy₂, map_add, map_smul, map_smul]
      have hb : a • b + t • b = b := by rw [← add_smul, hat, one_smul]
      calc b - (a • A x₁ + t • A x₂) - (a • c₁ + t • c₂)
          = (a • b + t • b) - (a • A x₁ + t • A x₂) - (a • c₁ + t • c₂) := by rw [hb]
        _ = a • (b - A x₁ - c₁) + t • (b - A x₂ - c₂) := by
            simp only [smul_sub]; abel
    · change f (a • x₁ + t • x₂) < a * r₁ + t * r₂
      have hf_le := hf_conv.2 hx₁ hx₂ ha ht hat
      rcases ha.eq_or_lt with rfl | ha0
      · have ht1 : t = 1 := by linarith
        simpa [ht1] using hr₂
      · exact hf_le.trans_lt (add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hr₁ ha0)
          (mul_le_mul_of_nonneg_left hr₂.le ht))
  have hnot : ((0 : Y), p) ∉ M := by
    rintro ⟨x, hxs, c, hcC, hEq, hfx⟩
    have hbc : b - A x = c := sub_eq_zero.mp hEq
    linarith [hp x hxs (hbc ▸ hcC)]
  let s₀ : ℝ := f x₀ + 2
  have hint : ((0 : Y), s₀) ∈ interior M := by
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff]
    refine ⟨min r 1, lt_min hr_pos zero_lt_one, fun ⟨y, t⟩ hyt ↦ ?_⟩
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hyt
    have hy_ball : y ∈ Metric.closedBall (0 : Y) r := by
      rw [Metric.mem_closedBall]
      exact (hyt.1.trans_le (min_le_left _ _)).le
    have ht_lt : |t - s₀| < 1 := by
      simpa [Real.dist_eq] using hyt.2.trans_le (min_le_right _ _)
    obtain ⟨⟨x, c, u⟩, hq_ball, hqy⟩ := mem_iUnion₂.mp (hball hy_ball)
    have hcond : x ∈ s ∧ f x ≤ u ∧ c ∈ C := by
      by_contra hnc; simp [F, hnc] at hqy
    simp only [F, hcond] at hqy
    have hu_le : |u - f x₀| ≤ 1 := by
      rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff] at hq_ball
      have h2 := (max_le_iff.mp hq_ball.2).2
      simpa [Real.dist_eq] using h2
    refine ⟨x, hcond.1, c, hcond.2.2, hqy.symm, ?_⟩
    dsimp [s₀] at ht_lt
    linarith [hcond.2.1, (abs_le.mp hu_le).2, (abs_lt.mp ht_lt).1]
  have hup : ∀ y r, (y, r) ∈ M → ∀ r', r ≤ r' → (y, r') ∈ M :=
    fun _ _ ⟨x, hxs, c, hcC, hEq, hfx⟩ _ hrr' ↦ ⟨x, hxs, c, hcC, hEq, hfx.trans_le hrr'⟩
  obtain ⟨y, hy⟩ := exists_dual_of_value_epigraph hM_conv hnot hint hup
  refine ⟨y, ?_, ?_⟩
  · intro c hcC
    by_contra hneg
    push Not at hneg
    have hbound (t : ℝ) (ht : 0 ≤ t) : p ≤ f x₀ + 1 - y (b - A x₀) + t * y c := by
      have hmem : (b - A x₀ - t • c, f x₀ + 1) ∈ M :=
        ⟨x₀, hx₀_s, t • c, hC_cone c hcC t ht, rfl, by linarith⟩
      have hle := hy _ _ hmem
      simp only [map_sub, map_smul, smul_eq_mul] at hle ⊢
      linarith
    have hpos : 0 < -y c := by linarith
    let K : ℝ := f x₀ + 1 - y (b - A x₀) - p + 1
    let t : ℝ := max 0 (K / (-y c))
    have ht0 : 0 ≤ t := le_max_left _ _
    have hmul : K ≤ t * (-y c) := by
      calc K = (K / (-y c)) * (-y c) := by field_simp [hpos.ne', hneg.ne]
        _ ≤ t * (-y c) := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    have hbd := hbound t ht0
    dsimp [K] at hmul
    linarith
  · intro x hxs
    have hstep (n : ℕ) : p ≤ f x + ((n : ℝ) + 1)⁻¹ - y (b - A x) := by
      have hmem : (b - A x - 0, f x + ((n : ℝ) + 1)⁻¹) ∈ M :=
        ⟨x, hxs, 0, by simpa using hC_cone (b - A x₀) hx₀_C 0 le_rfl, rfl, by
          linarith [show (0 : ℝ) < ((n : ℝ) + 1)⁻¹ by positivity]⟩
      have hle := hy _ _ hmem
      simp only [sub_zero] at hle
      exact hle
    have hlim : Tendsto (fun n : ℕ ↦ f x + ((n : ℝ) + 1)⁻¹ - y (b - A x))
        atTop (𝓝 (f x - y (b - A x))) := by
      have h0 : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      simpa using (tendsto_const_nhds.add h0).sub tendsto_const_nhds
    exact ge_of_tendsto hlim (Eventually.of_forall hstep)

end BanachConvexConic

end OptimizationDynamics.ConvexDuality
