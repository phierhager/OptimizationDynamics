/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Cone.InnerDual
public import Mathlib.Analysis.InnerProductSpace.ProdL2
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Prox.FenchelRockafellar

/-!
# Conic programming duality and self-dual cones

This module formalizes conic linear programs in real Hilbert spaces using mathlib's
`ProperCone` and `ProperCone.innerDual`:

* Self-dual cones (`IsSelfDualCone`) and closure under `WithLp 2` products, plus self-duality
  and interior characterization of the nonnegative orthant in `EuclideanSpace ℝ I`.
* Standard-form conic programs `min { ⟪c, x⟫ | x ∈ K, A x = b }` and their duals
  `max { ⟪b, y⟫ | c - A* y ∈ K* }`: weak duality, complementary slackness, strong duality and
  dual attainment under primal Slater's condition (for surjective `A` in Hilbert spaces and
  without surjectivity in finite dimensions), and strong duality + primal attainment under dual
  Slater's condition in arbitrary real Hilbert spaces.
* Inequality-form convex conic programs `min { f x | x ∈ s, b - A x ∈ C }` via
  `FenchelRockafellar`, yielding strong duality and dual attainment under Slater's condition.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.ConvexDuality

section SelfDual

variable {X Z : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- A proper cone in a real Hilbert space is self-dual if it equals its own inner dual cone. -/
def IsSelfDualCone (K : ProperCone ℝ X) : Prop :=
  ProperCone.innerDual (K : Set X) = K

theorem isSelfDualCone_iff (K : ProperCone ℝ X) :
    IsSelfDualCone K ↔ ProperCone.innerDual (K : Set X) = K := Iff.rfl

theorem IsSelfDualCone.innerDual_eq {K : ProperCone ℝ X} (hK : IsSelfDualCone K) :
    ProperCone.innerDual (K : Set X) = K := hK

theorem IsSelfDualCone.mem_innerDual_iff {K : ProperCone ℝ X} (hK : IsSelfDualCone K) {x : X} :
    x ∈ ProperCone.innerDual (K : Set X) ↔ x ∈ K := by
  rw [hK]

/-- The L² product of two proper cones in `WithLp 2 (X × Z)`. -/
def prodProperCone (K₁ : ProperCone ℝ X) (K₂ : ProperCone ℝ Z) :
    ProperCone ℝ (WithLp 2 (X × Z)) where
  carrier := {p | (WithLp.ofLp p).1 ∈ K₁ ∧ (WithLp.ofLp p).2 ∈ K₂}
  zero_mem' := ⟨K₁.zero_mem, K₂.zero_mem⟩
  add_mem' ha hb := ⟨K₁.add_mem ha.1 hb.1, K₂.add_mem ha.2 hb.2⟩
  smul_mem' c _ ha := ⟨K₁.smul_mem ha.1 c.2, K₂.smul_mem ha.2 c.2⟩
  isClosed' :=
    (K₁.isClosed.preimage (WithLp.fstL 2 ℝ X Z).continuous).inter
      (K₂.isClosed.preimage (WithLp.sndL 2 ℝ X Z).continuous)

omit [CompleteSpace X] [CompleteSpace Z] in
@[simp]
theorem mem_prodProperCone {K₁ : ProperCone ℝ X} {K₂ : ProperCone ℝ Z}
    {p : WithLp 2 (X × Z)} :
    p ∈ prodProperCone K₁ K₂ ↔ (WithLp.ofLp p).1 ∈ K₁ ∧ (WithLp.ofLp p).2 ∈ K₂ := Iff.rfl

omit [CompleteSpace X] [CompleteSpace Z] in
theorem mem_interior_prodProperCone {K₁ : ProperCone ℝ X} {K₂ : ProperCone ℝ Z}
    {p : WithLp 2 (X × Z)} (hp₁ : (WithLp.ofLp p).1 ∈ interior (K₁ : Set X))
    (hp₂ : (WithLp.ofLp p).2 ∈ interior (K₂ : Set Z)) :
    p ∈ interior (prodProperCone K₁ K₂ : Set (WithLp 2 (X × Z))) := by
  let U : Set (WithLp 2 (X × Z)) :=
    (WithLp.fstL 2 ℝ X Z) ⁻¹' interior (K₁ : Set X) ∩
      (WithLp.sndL 2 ℝ X Z) ⁻¹' interior (K₂ : Set Z)
  have hUopen : IsOpen U :=
    (isOpen_interior.preimage (WithLp.fstL 2 ℝ X Z).continuous).inter
      (isOpen_interior.preimage (WithLp.sndL 2 ℝ X Z).continuous)
  exact interior_maximal (s := (prodProperCone K₁ K₂ : Set (WithLp 2 (X × Z))))
    (fun _ hq ↦ ⟨interior_subset hq.1, interior_subset hq.2⟩) hUopen ⟨hp₁, hp₂⟩

/-- The inner dual of an L² product of proper cones is the product of their inner duals. -/
theorem innerDual_prodProperCone (K₁ : ProperCone ℝ X) (K₂ : ProperCone ℝ Z) :
    ProperCone.innerDual (prodProperCone K₁ K₂ : Set (WithLp 2 (X × Z))) =
      prodProperCone (ProperCone.innerDual (K₁ : Set X)) (ProperCone.innerDual (K₂ : Set Z)) := by
  ext p
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_prodProperCone]
  constructor
  · intro hp
    constructor
    · intro x hx
      have h := hp (x := WithLp.toLp 2 (x, (0 : Z))) ⟨hx, K₂.zero_mem⟩
      simpa [WithLp.prod_inner_apply] using h
    · intro z hz
      have h := hp (x := WithLp.toLp 2 ((0 : X), z)) ⟨K₁.zero_mem, hz⟩
      simpa [WithLp.prod_inner_apply] using h
  · rintro ⟨hp₁, hp₂⟩ q ⟨hq₁, hq₂⟩
    rw [WithLp.prod_inner_apply]
    exact add_nonneg (hp₁ hq₁) (hp₂ hq₂)

/-- Products of self-dual cones are self-dual in `WithLp 2 (X × Z)`. -/
theorem IsSelfDualCone.prod {K₁ : ProperCone ℝ X} {K₂ : ProperCone ℝ Z}
    (h₁ : IsSelfDualCone K₁) (h₂ : IsSelfDualCone K₂) :
    IsSelfDualCone (prodProperCone K₁ K₂) := by
  rw [IsSelfDualCone, innerDual_prodProperCone, h₁, h₂]

section Orthant

variable (I : Type*)

/-- The nonnegative orthant as a proper cone in `EuclideanSpace ℝ I`. -/
def nonnegOrthantCone [Fintype I] : ProperCone ℝ (EuclideanSpace ℝ I) where
  carrier := {x | ∀ i, 0 ≤ x i}
  zero_mem' _ := le_rfl
  add_mem' {a b} ha hb i := add_nonneg (ha i) (hb i)
  smul_mem' c {a} ha i := mul_nonneg c.2 (ha i)
  isClosed' := by
    classical
    have hset : {x : EuclideanSpace ℝ I | ∀ i, 0 ≤ x i} =
        ⋂ i : I, {x | 0 ≤ ⟪WithLp.toLp 2 (Pi.single i (1 : ℝ)), x⟫_ℝ} := by
      ext x
      simp [PiLp.inner_apply]
    rw [hset]
    exact isClosed_iInter fun i ↦
      isClosed_le continuous_const (continuous_const.inner continuous_id)

@[simp]
theorem mem_nonnegOrthantCone [Fintype I] {x : EuclideanSpace ℝ I} :
    x ∈ nonnegOrthantCone I ↔ ∀ i, 0 ≤ x i := Iff.rfl

/-- **Self-duality of the nonnegative orthant.** The nonnegative orthant in `EuclideanSpace ℝ I`
equals its own inner dual cone. -/
@[main_result, folklore]
theorem isSelfDualCone_nonnegOrthantCone [Fintype I] : IsSelfDualCone (nonnegOrthantCone I) := by
  classical
  ext y
  simp only [ProperCone.mem_innerDual, SetLike.mem_coe, mem_nonnegOrthantCone]
  constructor
  · intro hy i
    have h := hy (x := WithLp.toLp 2 (Pi.single i (1 : ℝ) : I → ℝ)) (fun j ↦ by
      change 0 ≤ (Pi.single i (1 : ℝ) : I → ℝ) j
      simp only [Pi.single_apply]
      split_ifs <;> norm_num)
    simpa [PiLp.inner_apply, Pi.single_apply] using h
  · intro hy x hx
    rw [PiLp.inner_apply]
    exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (hy i) (hx i)

/-- The topological interior of the nonnegative orthant consists of strictly positive vectors. -/
theorem mem_interior_nonnegOrthantCone_iff [Fintype I] {x : EuclideanSpace ℝ I} :
    x ∈ interior (nonnegOrthantCone I : Set (EuclideanSpace ℝ I)) ↔ ∀ i, 0 < x i := by
  classical
  constructor
  · intro hx i
    rw [mem_interior_iff_mem_nhds] at hx
    obtain ⟨r, hr0, hball⟩ := Metric.mem_nhds_iff.mp hx
    let d : EuclideanSpace ℝ I := WithLp.toLp 2 (Pi.single i (r / 2) : I → ℝ)
    have hd : ‖d‖ = r / 2 := by
      rw [PiLp.norm_eq_of_L2]
      simp [d, Pi.single_apply, Real.sqrt_sq (by positivity : 0 ≤ r / 2)]
    have hmem : x - d ∈ Metric.ball x r := by
      rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, hd]
      linarith
    have hle := hball hmem i
    change 0 ≤ x i - (Pi.single i (r / 2) : I → ℝ) i at hle
    simp only [Pi.single_apply, ↓reduceIte] at hle
    linarith
  · intro hx
    let U : Set (EuclideanSpace ℝ I) := {y | ∀ i, 0 < y i}
    have hopen : IsOpen U := by
      dsimp [U]
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun i ↦ isOpen_lt continuous_const (PiLp.continuous_apply 2 _ i)
    exact interior_maximal (s := (nonnegOrthantCone I : Set (EuclideanSpace ℝ I)))
      (fun _ hy i ↦ (hy i).le) hopen hx

end Orthant

end SelfDual

section ConicProgram

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Primal feasibility for the standard-form conic program `min { ⟪c, x⟫ | x ∈ K, A x = b }`. -/
def IsConicPrimalFeasible (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (x : X) : Prop :=
  x ∈ K ∧ A x = b

/-- Dual feasibility for the conic dual `max { ⟪b, y⟫ | c - A* y ∈ K* }`. -/
def IsConicDualFeasible (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (c : X) (y : Y) : Prop :=
  c - A.adjoint y ∈ ProperCone.innerDual (K : Set X)

/-- Extended-real primal value of the standard-form conic program. -/
noncomputable def conicPrimalValue (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) : EReal :=
  ⨅ x ∈ {x | IsConicPrimalFeasible K A b x}, (⟪c, x⟫_ℝ : EReal)

/-- Extended-real dual value of the standard-form conic program. -/
noncomputable def conicDualValue (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) : EReal :=
  ⨆ y ∈ {y | IsConicDualFeasible K A c y}, (⟪b, y⟫_ℝ : EReal)

/-- Primal optimality for the standard-form conic program. -/
def IsConicPrimalOptimal (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (x : X) : Prop :=
  IsConicPrimalFeasible K A b x ∧ ∀ x', IsConicPrimalFeasible K A b x' → ⟪c, x⟫_ℝ ≤ ⟪c, x'⟫_ℝ

/-- Dual optimality for the standard-form conic program. -/
def IsConicDualOptimal (K : ProperCone ℝ X) (A : X →L[ℝ] Y) (b : Y) (c : X) (y : Y) : Prop :=
  IsConicDualFeasible K A c y ∧ ∀ y', IsConicDualFeasible K A c y' → ⟪b, y'⟫_ℝ ≤ ⟪b, y⟫_ℝ

variable {K : ProperCone ℝ X} {A : X →L[ℝ] Y} {b : Y} {c : X}

/-- **Conic weak duality** at any feasible primal-dual pair. -/
@[main_result, folklore]
theorem conic_weak_duality {x : X} {y : Y} (hx : IsConicPrimalFeasible K A b x)
    (hy : IsConicDualFeasible K A c y) :
    ⟪b, y⟫_ℝ ≤ ⟪c, x⟫_ℝ := by
  have hmem := (ProperCone.mem_innerDual.mp hy) hx.1
  rw [inner_sub_right, A.adjoint_inner_right, hx.2] at hmem
  linarith [real_inner_comm x c, real_inner_comm b y]

/-- Extended-real weak duality between conic dual supremum and primal infimum. -/
theorem conicDualValue_le_conicPrimalValue :
    conicDualValue K A b c ≤ conicPrimalValue K A b c := by
  refine iSup₂_le fun _ hy ↦ le_iInf₂ fun _ hx ↦ ?_
  exact EReal.coe_le_coe_iff.mpr (conic_weak_duality hx hy)

/-- **Conic complementary slackness.** For a feasible primal-dual pair, zero duality gap is
equivalent to orthogonality of `x` and the dual slack `c - A* y`. -/
@[main_result, folklore]
theorem conic_complementary_slackness {x : X} {y : Y}
    (hx : IsConicPrimalFeasible K A b x) (_hy : IsConicDualFeasible K A c y) :
    ⟪c, x⟫_ℝ = ⟪b, y⟫_ℝ ↔ ⟪x, c - A.adjoint y⟫_ℝ = 0 := by
  rw [inner_sub_right, A.adjoint_inner_right, hx.2]
  have hc := real_inner_comm x c
  constructor <;> intro h <;> linarith

/-- Any feasible primal-dual pair satisfying complementary slackness is simultaneously optimal. -/
theorem conic_optimal_of_complementary_slackness {x : X} {y : Y}
    (hx : IsConicPrimalFeasible K A b x) (hy : IsConicDualFeasible K A c y)
    (hcs : ⟪x, c - A.adjoint y⟫_ℝ = 0) :
    IsConicPrimalOptimal K A b c x ∧ IsConicDualOptimal K A b c y := by
  have heq := (conic_complementary_slackness hx hy).mpr hcs
  refine ⟨⟨hx, fun x' hx' ↦ ?_⟩, ⟨hy, fun y' hy' ↦ ?_⟩⟩
  · exact heq ▸ conic_weak_duality hx' hy
  · exact heq ▸ conic_weak_duality hx hy'

private theorem conic_strong_duality_surjective_aux
    (hsurj : Function.Surjective A)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K : Set X)) (hAx₀ : A x₀ = b)
    {p : ℝ} (hp : ∀ x, IsConicPrimalFeasible K A b x → p ≤ ⟪c, x⟫_ℝ) :
    ∃ y : Y, IsConicDualFeasible K A c y ∧ p ≤ ⟪b, y⟫_ℝ := by
  let V : Set (ℝ × Y) :=
    {w | ∃ x ∈ interior (K : Set X), ⟪c, x⟫_ℝ < w.1 ∧ A x - b = w.2}
  have hopenA : IsOpenMap A := A.isOpenMap hsurj
  have hVopen : IsOpen V := by
    rw [isOpen_iff_forall_mem_open]
    rintro ⟨r₀, y₀⟩ ⟨x₁, hx₁, hcx₁, hAx₁⟩
    change ⟪c, x₁⟫_ℝ < r₀ at hcx₁
    change A x₁ - b = y₀ at hAx₁
    let m := (⟪c, x₁⟫_ℝ + r₀) / 2
    have hm₁ : ⟪c, x₁⟫_ℝ < m := by dsimp [m]; linarith
    have hm₂ : m < r₀ := by dsimp [m]; linarith
    let U₁ : Set X := interior (K : Set X) ∩ {x | ⟪c, x⟫_ℝ < m}
    have hU₁open : IsOpen U₁ :=
      isOpen_interior.inter (isOpen_lt (innerSL ℝ c).continuous continuous_const)
    have hx₁U₁ : x₁ ∈ U₁ := ⟨hx₁, hm₁⟩
    have hU₂open : IsOpen ((fun y ↦ y - b) '' (A '' U₁)) := by
      change IsOpen ((Homeomorph.subRight b) '' (A '' U₁))
      exact (Homeomorph.subRight b).isOpenMap (A '' U₁) (hopenA U₁ hU₁open)
    refine ⟨Ioi m ×ˢ ((fun y ↦ y - b) '' (A '' U₁)), ?_, isOpen_Ioi.prod hU₂open, ?_⟩
    · rintro ⟨r, y⟩ ⟨hr, z, ⟨x, hxU₁, rfl⟩, rfl⟩
      exact ⟨x, hxU₁.1, hxU₁.2.trans hr, rfl⟩
    · exact ⟨hm₂, A x₁, ⟨x₁, hx₁U₁, rfl⟩, hAx₁⟩
  have hVconv : Convex ℝ V := by
    rintro ⟨r₁, y₁⟩ ⟨x₁, hx₁, hcx₁, hAx₁⟩ ⟨r₂, y₂⟩ ⟨x₂, hx₂, hcx₂, hAx₂⟩ a b' ha hb' hab
    change ⟪c, x₁⟫_ℝ < r₁ at hcx₁
    change A x₁ - b = y₁ at hAx₁
    change ⟪c, x₂⟫_ℝ < r₂ at hcx₂
    change A x₂ - b = y₂ at hAx₂
    refine ⟨a • x₁ + b' • x₂, K.convex.interior hx₁ hx₂ ha hb' hab, ?_, ?_⟩
    · change ⟪c, a • x₁ + b' • x₂⟫_ℝ < a * r₁ + b' * r₂
      rw [inner_add_right, real_inner_smul_right, real_inner_smul_right]
      rcases ha.eq_or_lt with rfl | ha0
      · have hb1 : b' = 1 := by linarith
        simpa [hb1] using hcx₂
      · exact add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hcx₁ ha0)
          (mul_le_mul_of_nonneg_left hcx₂.le hb')
    · change A (a • x₁ + b' • x₂) - b = a • y₁ + b' • y₂
      rw [map_add, map_smul, map_smul, ← hAx₁, ← hAx₂]
      calc a • A x₁ + b' • A x₂ - b = a • (A x₁ - b) + b' • (A x₂ - b) + (a + b' - 1) • b := by
            module
        _ = a • (A x₁ - b) + b' • (A x₂ - b) := by rw [hab, sub_self, zero_smul, add_zero]
  have hp0 : (p, (0 : Y)) ∉ V := by
    rintro ⟨x, hx, hcx, hAx⟩
    have hfeas : IsConicPrimalFeasible K A b x := ⟨interior_subset hx, sub_eq_zero.mp hAx⟩
    linarith [hp x hfeas]
  obtain ⟨φ, hφ⟩ := geometric_hahn_banach_open_point hVconv hVopen hp0
  let L : StrongDual ℝ (ℝ × Y) := -φ
  have hL_lt_V {w : ℝ × Y} (hw : w ∈ V) : L (p, (0 : Y)) < L w := by
    have h := hφ w hw
    simp only [L, neg_apply]
    linarith
  let α : ℝ := L (1, 0)
  let v : Y := (InnerProductSpace.toDual ℝ Y).symm (L.comp (ContinuousLinearMap.inr ℝ ℝ Y))
  have hL_eq (r : ℝ) (y : Y) : L (r, y) = α * r + ⟪v, y⟫_ℝ := by
    have hsplit : (r, y) = r • ((1 : ℝ), (0 : Y)) + ((0 : ℝ), y) := by ext <;> simp
    rw [hsplit, map_add, map_smul, smul_eq_mul]
    have hv : L (0, y) = ⟪v, y⟫_ℝ := by
      change (L.comp (ContinuousLinearMap.inr ℝ ℝ Y)) y = _
      exact (InnerProductSpace.toDual_symm_apply).symm
    rw [hv, mul_comm α r]
  have hα_pos : 0 < α := by
    have hmem : (⟪c, x₀⟫_ℝ + 1, (0 : Y)) ∈ V :=
      ⟨x₀, hx₀, by linarith, sub_eq_zero.mpr hAx₀⟩
    have hp0_lt : p < ⟪c, x₀⟫_ℝ + 1 :=
      lt_of_le_of_lt (hp x₀ ⟨interior_subset hx₀, hAx₀⟩) (lt_add_one _)
    have h := hL_lt_V hmem
    rw [hL_eq, hL_eq, inner_zero_right, add_zero, add_zero] at h
    nlinarith
  have hclosure_le (x : X) (hx : x ∈ K) : α * p ≤ α * ⟪c, x⟫_ℝ + ⟪v, A x - b⟫_ℝ := by
    have hlim : Tendsto
        (fun t : ℝ ↦ (⟪c, (1 - t) • x + t • x₀⟫_ℝ + t, A ((1 - t) • x + t • x₀) - b))
        (𝓝[>] 0) (𝓝 (⟪c, x⟫_ℝ, A x - b)) := by
      have hc : Continuous (fun t : ℝ ↦ (⟪c, (1 - t) • x + t • x₀⟫_ℝ + t,
          A ((1 - t) • x + t • x₀) - b)) := by
        fun_prop
      simpa using (hc.continuousAt (x := (0 : ℝ))).continuousWithinAt.tendsto
    have hge := ge_of_tendsto (L.continuous.tendsto _ |>.comp hlim) (by
      filter_upwards [eventually_mem_nhdsWithin, Ioo_mem_nhdsGT (zero_lt_one)] with t ht0 ht01
      have hmem : ((1 - t) • x + t • x₀) ∈ interior (K : Set X) :=
        K.convex.combo_self_interior_mem_interior hx hx₀ (sub_nonneg.mpr ht01.2.le) ht01.1
          (sub_add_cancel 1 t)
      have hV : (⟪c, (1 - t) • x + t • x₀⟫_ℝ + t, A ((1 - t) • x + t • x₀) - b) ∈ V :=
        ⟨_, hmem, by linarith [show (0 : ℝ) < t from ht0], rfl⟩
      exact (hL_lt_V hV).le)
    simpa [hL_eq] using hge
  let y : Y := (-α)⁻¹ • v
  have hdual_val : p ≤ ⟪b, y⟫_ℝ := by
    have h0 := hclosure_le 0 K.zero_mem
    simp only [inner_zero_right, mul_zero, map_zero, zero_sub, inner_neg_right, zero_add] at h0
    have hyb : ⟪b, y⟫_ℝ = (-⟪v, b⟫_ℝ) / α := by
      rw [real_inner_comm, real_inner_smul_left]
      ring
    rw [hyb, le_div_iff₀ hα_pos]
    linarith
  refine ⟨y, ?_, hdual_val⟩
  change c - A.adjoint y ∈ ProperCone.innerDual (K : Set X)
  rw [ProperCone.mem_innerDual]
  intro x hx
  have hcone (t : ℝ) (ht : 0 ≤ t) : α * p + ⟪v, b⟫_ℝ ≤ t * (α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ) := by
    have h := hclosure_le (t • x) (K.smul_mem hx ht)
    rw [real_inner_smul_right, map_smul, inner_sub_right, real_inner_smul_right] at h
    nlinarith
  have hnonneg : 0 ≤ α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ := by
    by_contra! hneg
    have hden : 0 < -(α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ) := by linarith
    let t : ℝ := (|α * p + ⟪v, b⟫_ℝ| + 1) / (-(α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ))
    have ht : 0 ≤ t := by positivity
    have h := hcone t ht
    have hmul : t * (α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ) = -(|α * p + ⟪v, b⟫_ℝ| + 1) := by
      dsimp [t]
      field_simp [ne_of_lt hneg]
    linarith [neg_abs_le (α * p + ⟪v, b⟫_ℝ)]
  rw [inner_sub_right, A.adjoint_inner_right]
  have hyA : ⟪A x, y⟫_ℝ = (-α)⁻¹ * ⟪v, A x⟫_ℝ := by
    rw [real_inner_comm, real_inner_smul_left]
  rw [hyA]
  have hmul : α * (⟪c, x⟫_ℝ - (-α)⁻¹ * ⟪v, A x⟫_ℝ) = α * ⟪c, x⟫_ℝ + ⟪v, A x⟫_ℝ := by
    field_simp [hα_pos.ne']
    ring
  have hcx := real_inner_comm x c
  rw [← hcx]
  exact nonneg_of_mul_nonneg_right (hmul.symm ▸ hnonneg) hα_pos

/-- **Conic strong duality and dual attainment under primal Slater (surjective constraint).**
If `A` is surjective and there is an interior primal feasible point `x₀ ∈ interior K` with
`A x₀ = b`, then whenever the primal infimum is bounded below, an optimal dual multiplier
attains `conicPrimalValue`.

This formulation differs from [rockafellar1970b] Theorem 28.2 by working in general real Hilbert
spaces with surjectivity of `A` replacing finite-dimensional relative interiority. -/
@[main_result, cite rockafellar1970b "Theorem 28.2 / conic Slater duality" (relation := adapted)]
theorem conic_strong_duality_of_primalSlater
    (hsurj : Function.Surjective A)
    {x₀ : X} (hx₀ : x₀ ∈ interior (K : Set X)) (hAx₀ : A x₀ = b)
    (hbd : ∃ M : ℝ, ∀ x, IsConicPrimalFeasible K A b x → M ≤ ⟪c, x⟫_ℝ) :
    ∃ y : Y, IsConicDualOptimal K A b c y ∧ (⟪b, y⟫_ℝ : EReal) = conicPrimalValue K A b c ∧
      conicDualValue K A b c = conicPrimalValue K A b c := by
  have hbot : conicPrimalValue K A b c ≠ ⊥ := by
    obtain ⟨M, hM⟩ := hbd
    have hle : (M : EReal) ≤ conicPrimalValue K A b c :=
      le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (hM x hx)
    exact ((EReal.bot_lt_coe M).trans_le hle).ne'
  have htop : conicPrimalValue K A b c < ⊤ :=
    (iInf₂_le x₀ ⟨interior_subset hx₀, hAx₀⟩).trans_lt (EReal.coe_lt_top _)
  let p : ℝ := (conicPrimalValue K A b c).toReal
  have hp_eq : (p : EReal) = conicPrimalValue K A b c := EReal.coe_toReal htop.ne hbot
  have hp_le : ∀ x, IsConicPrimalFeasible K A b x → p ≤ ⟪c, x⟫_ℝ := fun x hx ↦
    EReal.coe_le_coe_iff.mp (hp_eq ▸ iInf₂_le x hx)
  obtain ⟨y, hy_feas, hpy⟩ := conic_strong_duality_surjective_aux hsurj hx₀ hAx₀ hp_le
  have hy_opt : IsConicDualOptimal K A b c y := by
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    have h1 : (⟪b, y'⟫_ℝ : EReal) ≤ conicPrimalValue K A b c :=
      le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (conic_weak_duality hx hy')
    rw [← hp_eq, EReal.coe_le_coe_iff] at h1
    exact h1.trans hpy
  have heq : (⟪b, y⟫_ℝ : EReal) = conicPrimalValue K A b c := by
    refine le_antisymm ?_ (hp_eq ▸ EReal.coe_le_coe_iff.mpr hpy)
    exact le_iInf₂ fun x hx ↦ EReal.coe_le_coe_iff.mpr (conic_weak_duality hx hy_feas)
  refine ⟨y, hy_opt, heq, le_antisymm conicDualValue_le_conicPrimalValue ?_⟩
  exact heq ▸ le_iSup₂ (f := fun z (_ : IsConicDualFeasible K A c z) ↦ (⟪b, z⟫_ℝ : EReal))
    y hy_feas

/-- **Finite-dimensional conic strong duality under primal Slater** (without surjectivity of `A`).
Restricting `Y` to `range A` yields an optimal dual multiplier in `Y`.

This statement differs from [boyd2004] Section 5.9 by treating equality constraints `A x = b`
over an infinite-dimensional Hilbert cone `K` with a finite-dimensional constraint codomain `Y`. -/
@[main_result, cite boyd2004 "Section 5.9, generalized inequalities and Slater's condition"
  (relation := adapted)]
theorem conic_strong_duality_of_primalSlater_finiteDimensional [FiniteDimensional ℝ Y]
    {x₀ : X} (hx₀ : x₀ ∈ interior (K : Set X)) (hAx₀ : A x₀ = b)
    (hbd : ∃ M : ℝ, ∀ x, IsConicPrimalFeasible K A b x → M ≤ ⟪c, x⟫_ℝ) :
    ∃ y : Y, IsConicDualOptimal K A b c y ∧ (⟪b, y⟫_ℝ : EReal) = conicPrimalValue K A b c ∧
      conicDualValue K A b c = conicPrimalValue K A b c := by
  let R : Submodule ℝ Y := LinearMap.range (A : X →ₗ[ℝ] Y)
  have : CompleteSpace ↥R := FiniteDimensional.complete ℝ ↥R
  let A₀ : X →L[ℝ] ↥R := A.codRestrict R fun x ↦ ⟨x, rfl⟩
  have hsurj₀ : Function.Surjective A₀ := by
    rintro ⟨y, x, rfl⟩
    exact ⟨x, rfl⟩
  let b₀ : ↥R := ⟨b, x₀, hAx₀⟩
  have hAx₀' : A₀ x₀ = b₀ := Subtype.ext hAx₀
  have hfeas_iff (x : X) : IsConicPrimalFeasible K A₀ b₀ x ↔ IsConicPrimalFeasible K A b x :=
    and_congr_right fun _ ↦ Subtype.ext_iff
  have hbd₀ : ∃ M : ℝ, ∀ x, IsConicPrimalFeasible K A₀ b₀ x → M ≤ ⟪c, x⟫_ℝ := by
    obtain ⟨M, hM⟩ := hbd
    exact ⟨M, fun x hx ↦ hM x ((hfeas_iff x).mp hx)⟩
  obtain ⟨y₀, hy₀_opt, hy₀_eq, _⟩ :=
    conic_strong_duality_of_primalSlater hsurj₀ hx₀ hAx₀' hbd₀
  let y : Y := y₀
  have hadj (z : ↥R) : A.adjoint (z : Y) = A₀.adjoint z := by
    apply ext_inner_right ℝ
    intro x
    rw [A.adjoint_inner_left, A₀.adjoint_inner_left]
    rfl
  have hpr_eq : conicPrimalValue K A₀ b₀ c = conicPrimalValue K A b c := by
    simp only [conicPrimalValue, hfeas_iff]
  have hy_feas : IsConicDualFeasible K A c y := by
    change c - A.adjoint (y₀ : Y) ∈ ProperCone.innerDual (K : Set X)
    rw [hadj]
    exact hy₀_opt.1
  have hy_val : ⟪b, y⟫_ℝ = ⟪b₀, y₀⟫_ℝ := rfl
  have heq : (⟪b, y⟫_ℝ : EReal) = conicPrimalValue K A b c := by
    rw [hy_val, hy₀_eq, hpr_eq]
  have hy_opt : IsConicDualOptimal K A b c y := by
    refine ⟨hy_feas, fun y' hy' ↦ ?_⟩
    exact EReal.coe_le_coe_iff.mp (heq ▸ le_iInf₂ fun x hx ↦
      EReal.coe_le_coe_iff.mpr (conic_weak_duality hx hy'))
  refine ⟨y, hy_opt, heq, le_antisymm conicDualValue_le_conicPrimalValue ?_⟩
  exact heq ▸ le_iSup₂ (f := fun z (_ : IsConicDualFeasible K A c z) ↦ (⟪b, z⟫_ℝ : EReal))
    y hy_feas

/-- **Conic strong duality and primal attainment under dual Slater** in arbitrary real Hilbert
spaces, without finite-dimensionality or surjectivity assumptions. Applying the surjective
primal-Slater theorem to the dual program with `Φ(y, s) = A* y + s` simultaneously constructs a
primal minimizer and proves zero duality gap.

This theorem differs from [rockafellar1970b] Theorem 28.2 by deriving primal attainment directly in
arbitrary Hilbert spaces via Fenchel–Rockafellar on the dual operator. -/
@[main_result, cite rockafellar1970b "Theorem 28.2 / dual Slater attainment" (relation := adapted)]
theorem conic_primal_attainment_of_dualSlater
    {x₁ : X} (hx₁ : IsConicPrimalFeasible K A b x₁)
    {y₀ : Y} (hy₀ : c - A.adjoint y₀ ∈ interior (ProperCone.innerDual (K : Set X) : Set X)) :
    ∃ x : X, IsConicPrimalOptimal K A b c x ∧ (⟪c, x⟫_ℝ : EReal) = conicDualValue K A b c ∧
      conicDualValue K A b c = conicPrimalValue K A b c := by
  let X' := WithLp 2 (Y × X)
  let K' : ProperCone ℝ X' := prodProperCone (⊤ : ProperCone ℝ Y) (ProperCone.innerDual (K : Set X))
  let Φ : X' →L[ℝ] X :=
    A.adjoint.comp (WithLp.fstL 2 ℝ Y X) + WithLp.sndL 2 ℝ Y X
  have hΦ_surj : Function.Surjective Φ := fun z ↦ ⟨WithLp.toLp 2 (0, z), by
    change A.adjoint 0 + z = z
    simp⟩
  let z₀ : X' := WithLp.toLp 2 (y₀, c - A.adjoint y₀)
  have hz₀_int : z₀ ∈ interior (K' : Set X') :=
    mem_interior_prodProperCone (by simp [z₀]) (by simpa [z₀] using hy₀)
  have hΦz₀ : Φ z₀ = c := by
    change A.adjoint y₀ + (c - A.adjoint y₀) = c
    abel
  have hdual_fin_top : conicDualValue K A b c < ⊤ := by
    have hle : conicDualValue K A b c ≤ (⟪c, x₁⟫_ℝ : EReal) :=
      iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (conic_weak_duality hx₁ hy)
    exact hle.trans_lt (EReal.coe_lt_top _)
  have hdual_fin_bot : conicDualValue K A b c ≠ ⊥ := by
    have hy₀_feas : IsConicDualFeasible K A c y₀ := interior_subset hy₀
    have hle : (⟪b, y₀⟫_ℝ : EReal) ≤ conicDualValue K A b c :=
      le_iSup₂ (f := fun z (_ : IsConicDualFeasible K A c z) ↦ (⟪b, z⟫_ℝ : EReal)) y₀ hy₀_feas
    exact ((EReal.bot_lt_coe _).trans_le hle).ne'
  let d : ℝ := (conicDualValue K A b c).toReal
  have hd_eq : (d : EReal) = conicDualValue K A b c :=
    EReal.coe_toReal hdual_fin_top.ne hdual_fin_bot
  let c' : X' := WithLp.toLp 2 (-b, (0 : X))
  have hc'_bd : ∀ z : X', IsConicPrimalFeasible K' Φ c z → (-d) ≤ ⟪c', z⟫_ℝ := by
    rintro z ⟨hzK', hzΦ⟩
    have hz_feas : IsConicDualFeasible K A c (WithLp.ofLp z).1 := by
      have hΦeq : A.adjoint (WithLp.ofLp z).1 + (WithLp.ofLp z).2 = c := hzΦ
      have heq : c - A.adjoint (WithLp.ofLp z).1 = (WithLp.ofLp z).2 :=
        sub_eq_of_eq_add' hΦeq.symm
      rw [IsConicDualFeasible, heq]
      exact hzK'.2
    have hle : (⟪b, (WithLp.ofLp z).1⟫_ℝ : EReal) ≤ conicDualValue K A b c :=
      le_iSup₂ (f := fun w (_ : IsConicDualFeasible K A c w) ↦ (⟪b, w⟫_ℝ : EReal)) _ hz_feas
    rw [← hd_eq, EReal.coe_le_coe_iff] at hle
    have hinner : ⟪c', z⟫_ℝ = -⟪b, (WithLp.ofLp z).1⟫_ℝ := by
      rw [WithLp.prod_inner_apply]
      simp [c']
    linarith
  obtain ⟨u, hu_feas, hdu⟩ :=
    conic_strong_duality_surjective_aux hΦ_surj hz₀_int hΦz₀ hc'_bd
  let x : X := -u
  have hΦadj (w : X') : ⟪Φ w, u⟫_ℝ = ⟪(WithLp.ofLp w).1, A u⟫_ℝ + ⟪(WithLp.ofLp w).2, u⟫_ℝ := by
    change ⟪A.adjoint (WithLp.ofLp w).1 + (WithLp.ofLp w).2, u⟫_ℝ = _
    rw [inner_add_left, A.adjoint_inner_left]
  have hx_mem : x ∈ K := by
    rw [← ProperCone.innerDual_innerDual K, ProperCone.mem_innerDual]
    intro s hs
    have h := (ProperCone.mem_innerDual.mp hu_feas) (x := WithLp.toLp 2 ((0 : Y), s))
      ⟨trivial, hs⟩
    rw [inner_sub_right, Φ.adjoint_inner_right, hΦadj] at h
    have hc'0 : ⟪WithLp.toLp 2 ((0 : Y), s), c'⟫_ℝ = 0 := by
      rw [WithLp.prod_inner_apply]
      simp [c']
    simp only [inner_zero_left, zero_add] at h
    rw [hc'0, zero_sub] at h
    dsimp [x]
    rw [inner_neg_right]
    exact h
  have hx_eq : A x = b := by
    apply eq_of_sub_eq_zero
    apply ext_inner_right ℝ
    intro w
    have hpos : 0 ≤ ⟪w, -b - A u⟫_ℝ := by
      have h := (ProperCone.mem_innerDual.mp hu_feas) (x := WithLp.toLp 2 (w, (0 : X)))
        ⟨trivial, (ProperCone.innerDual (K : Set X)).zero_mem⟩
      rw [inner_sub_right, Φ.adjoint_inner_right, hΦadj] at h
      have hc'w : ⟪WithLp.toLp 2 (w, (0 : X)), c'⟫_ℝ = ⟪w, -b⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp [c']
      simp only [inner_zero_left, add_zero] at h
      rw [hc'w, ← inner_sub_right] at h
      exact h
    have hneg : 0 ≤ ⟪-w, -b - A u⟫_ℝ := by
      have h := (ProperCone.mem_innerDual.mp hu_feas) (x := WithLp.toLp 2 (-w, (0 : X)))
        ⟨trivial, (ProperCone.innerDual (K : Set X)).zero_mem⟩
      rw [inner_sub_right, Φ.adjoint_inner_right, hΦadj] at h
      have hc'w : ⟪WithLp.toLp 2 (-w, (0 : X)), c'⟫_ℝ = ⟪-w, -b⟫_ℝ := by
        rw [WithLp.prod_inner_apply]
        simp [c']
      simp only [inner_zero_left, add_zero] at h
      rw [hc'w, ← inner_sub_right] at h
      exact h
    rw [inner_neg_left] at hneg
    have hzero : ⟪w, -b - A u⟫_ℝ = 0 := le_antisymm (by linarith) hpos
    have heq : A x - b = -b - A u := by simp [x, map_neg]; abel
    rw [heq, real_inner_comm, hzero, inner_zero_left]
  have hx_feas : IsConicPrimalFeasible K A b x := ⟨hx_mem, hx_eq⟩
  have hcx_le : ⟪c, x⟫_ℝ ≤ d := by
    have hcx : ⟪c, x⟫_ℝ = -⟪c, u⟫_ℝ := by simp [x]
    linarith
  have hd_le : d ≤ ⟪c, x⟫_ℝ := by
    rw [← EReal.coe_le_coe_iff, hd_eq]
    exact iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (conic_weak_duality hx_feas hy)
  have hcx_eq : (⟪c, x⟫_ℝ : EReal) = conicDualValue K A b c := by
    rw [← hd_eq, EReal.coe_eq_coe_iff]
    exact le_antisymm hcx_le hd_le
  have hx_opt : IsConicPrimalOptimal K A b c x := by
    refine ⟨hx_feas, fun x' hx' ↦ ?_⟩
    rw [← EReal.coe_le_coe_iff, hcx_eq]
    exact iSup₂_le fun y hy ↦ EReal.coe_le_coe_iff.mpr (conic_weak_duality hx' hy)
  refine ⟨x, hx_opt, hcx_eq, le_antisymm conicDualValue_le_conicPrimalValue ?_⟩
  exact hcx_eq ▸ iInf₂_le x hx_feas

end ConicProgram

section InequalityConic

variable {E Y : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- Extended-real primal value of the convex conic inequality program
`min { f x | x ∈ s, b - A x ∈ C }`. -/
noncomputable def conicIneqPrimalValue (f : E → ℝ) (s : Set E) (C : ProperCone ℝ Y)
    (A : E →L[ℝ] Y) (b : Y) : EReal :=
  ⨅ x ∈ s, ⨅ (_ : b - A x ∈ C), (f x : EReal)

/-- Extended-real Lagrangian dual value `inf_{x ∈ s} (f x + ⟪y, A x - b⟫)` for `y ∈ C*`. -/
noncomputable def conicIneqDualValue (f : E → ℝ) (s : Set E) (A : E →L[ℝ] Y) (b : Y)
    (y : Y) : EReal :=
  ⨅ x ∈ s, ((f x + ⟪y, A x - b⟫_ℝ : ℝ) : EReal)

/-- Weak duality for the conic inequality program. -/
theorem conicIneqDualValue_le_primal {f : E → ℝ} {s : Set E} {C : ProperCone ℝ Y}
    {A : E →L[ℝ] Y} {b y : Y} (hy : y ∈ ProperCone.innerDual (C : Set Y)) :
    conicIneqDualValue f s A b y ≤ conicIneqPrimalValue f s C A b := by
  refine le_iInf₂ fun x hx ↦ le_iInf fun hCx ↦ ?_
  refine (iInf₂_le x hx).trans (EReal.coe_le_coe_iff.mpr ?_)
  have h0 : 0 ≤ ⟪b - A x, y⟫_ℝ := (ProperCone.mem_innerDual.mp hy) hCx
  have h1 : ⟪y, A x - b⟫_ℝ = -⟪b - A x, y⟫_ℝ := by
    rw [← neg_sub b (A x), inner_neg_right, real_inner_comm]
  linarith

/-- **Conic inequality Slater duality via Fenchel–Rockafellar.**
For a convex objective `f` on `s` in an arbitrary real normed space `E` and a proper cone `C` in a
real Hilbert space `Y`, if there exists `x₀ ∈ s` with `b - A x₀ ∈ interior C`, then a dual
multiplier `y ∈ C*` attains the primal infimum.

This theorem differs from [rockafellar1970b] Theorem 28.2 by coupling an abstract normed domain
space `E` with a Hilbert cone space `Y` via `fenchel_rockafellar_strong_duality_interior`. -/
@[main_result, cite rockafellar1970b "Theorem 28.2 / Fenchel conic Slater duality"
  (relation := adapted)]
theorem conicIneq_strong_duality_of_slater {f : E → ℝ} {s : Set E} (hf : ConvexOn ℝ s f)
    (C : ProperCone ℝ Y) (A : E →L[ℝ] Y) (b : Y)
    {x₀ : E} (hx₀ : x₀ ∈ s) (hslater : b - A x₀ ∈ interior (C : Set Y)) :
    ∃ y ∈ ProperCone.innerDual (C : Set Y),
      conicIneqDualValue f s A b y = conicIneqPrimalValue f s C A b := by
  let t : Set Y := {z | b - z ∈ C}
  have ht_conv : Convex ℝ t := by
    intro z₁ hz₁ z₂ hz₂ a b' ha hb' hab
    change b - (a • z₁ + b' • z₂) ∈ C
    have heq : b - (a • z₁ + b' • z₂) = a • (b - z₁) + b' • (b - z₂) := by
      calc b - (a • z₁ + b' • z₂) = (a + b') • b - (a • z₁ + b' • z₂) := by rw [hab, one_smul]
        _ = a • (b - z₁) + b' • (b - z₂) := by module
    rw [heq]
    exact C.convex hz₁ hz₂ ha hb' hab
  have hg_conv : ConvexOn ℝ t (fun _ : Y ↦ (0 : ℝ)) := convexOn_const 0 ht_conv
  have hAx₀_int : A x₀ ∈ interior t := by
    have hcont : Continuous (fun z : Y ↦ b - z) := continuous_const.sub continuous_id
    have hpre : (fun z : Y ↦ b - z) ⁻¹' interior (C : Set Y) ⊆ interior t :=
      interior_maximal (s := t)
        (fun z (hz : b - z ∈ interior (C : Set Y)) ↦ (interior_subset hz : b - z ∈ C))
        (isOpen_interior.preimage hcont)
    exact hpre hslater
  obtain ⟨u, hu⟩ := exists_fenchelDualValue_eq_primal_of_continuousAt hf hg_conv A hx₀
    hAx₀_int continuousAt_const
  let y : Y := (InnerProductSpace.toDual ℝ Y).symm u
  have hu_eq (z : Y) : u z = ⟪y, z⟫_ℝ := (InnerProductSpace.toDual_symm_apply).symm
  have hp_eq : fenchelPrimalValue f s (fun _ ↦ 0) t A = conicIneqPrimalValue f s C A b := by
    simp [fenchelPrimalValue, conicIneqPrimalValue, t]
  rcases eq_bot_or_bot_lt (conicIneqPrimalValue f s C A b) with hbot | hbot
  · refine ⟨0, (ProperCone.innerDual (C : Set Y)).zero_mem, ?_⟩
    refine le_antisymm (conicIneqDualValue_le_primal (ProperCone.innerDual (C : Set Y)).zero_mem) ?_
    rw [hbot]
    exact bot_le
  have hu_ne_bot : fenchelDualValue f s (fun _ ↦ 0) t A u ≠ ⊥ := by
    rw [hu, hp_eq]
    exact hbot.ne'
  have hg_ne_top : fenchelConjugateOn (fun _ ↦ 0) t u ≠ ⊤ := by
    intro htop_g
    have hne_f : fenchelConjugateOn f s (-(u.comp A)) ≠ ⊥ := fenchelConjugateOn_ne_bot ⟨x₀, hx₀⟩ _
    have hadd_top :
        fenchelConjugateOn f s (-(u.comp A)) + fenchelConjugateOn (fun _ ↦ 0) t u = ⊤ := by
      rw [htop_g, EReal.add_top_of_ne_bot hne_f]
    have hbot' : fenchelDualValue f s (fun _ ↦ 0) t A u = ⊥ := by
      simp [fenchelDualValue, hadd_top]
    exact hu_ne_bot hbot'
  obtain ⟨M, hM⟩ : ∃ M : ℝ, fenchelConjugateOn (fun _ ↦ 0) t u ≤ (M : EReal) := by
    rcases eq_bot_or_bot_lt (fenchelConjugateOn (fun _ ↦ 0) t u) with h | h
    · exact ⟨0, h ▸ bot_le⟩
    · exact ⟨(fenchelConjugateOn (fun _ ↦ 0) t u).toReal,
        (EReal.coe_toReal hg_ne_top h.ne').symm.le⟩
  have hy_mem : y ∈ ProperCone.innerDual (C : Set Y) := by
    rw [ProperCone.mem_innerDual]
    intro w hw
    have hle_all (r : ℝ) (hr : 0 ≤ r) : ⟪y, b - r • w⟫_ℝ ≤ M := by
      have hz : b - r • w ∈ t := by
        change b - (b - r • w) ∈ C
        simpa [sub_sub_cancel] using C.smul_mem hw hr
      have h := (fenchelConjugateOn_le_coe_iff.mp hM) (b - r • w) hz
      simpa [hu_eq] using h
    by_contra! hneg
    have hneg' : ⟪y, w⟫_ℝ < 0 := by rwa [real_inner_comm]
    have hpos_den : 0 < -⟪y, w⟫_ℝ := by linarith
    let r : ℝ := (|⟪y, b⟫_ℝ - M| + 1) / (-⟪y, w⟫_ℝ)
    have hr : 0 ≤ r := by positivity
    have h := hle_all r hr
    rw [inner_sub_right, real_inner_smul_right] at h
    have hrw : r * ⟪y, w⟫_ℝ = -(|⟪y, b⟫_ℝ - M| + 1) := by
      dsimp [r]
      field_simp [hneg'.ne]
    linarith [neg_le_abs (⟪y, b⟫_ℝ - M)]
  refine ⟨y, hy_mem, le_antisymm (conicIneqDualValue_le_primal hy_mem) ?_⟩
  have hbg : fenchelConjugateOn (fun _ ↦ 0) t u = (⟪y, b⟫_ℝ : EReal) := by
    apply le_antisymm
    · apply fenchelConjugateOn_le_coe_iff.mpr
      intro z hz
      have h0 : 0 ≤ ⟪b - z, y⟫_ℝ := (ProperCone.mem_innerDual.mp hy_mem) hz
      rw [hu_eq, sub_zero, inner_sub_left, real_inner_comm b y, real_inner_comm z y] at *
      linarith
    · have hb_mem : b ∈ t := by change b - b ∈ C; rw [sub_self]; exact C.zero_mem
      have h := apply_sub_le_fenchelConjugateOn (f := fun _ : Y ↦ (0 : ℝ)) (u := u) hb_mem
      simpa [hu_eq] using h
  have hle_dual : fenchelDualValue f s (fun _ ↦ 0) t A u ≤ conicIneqDualValue f s A b y := by
    refine le_iInf₂ fun x hx ↦ ?_
    have hF := apply_sub_le_fenchelConjugateOn (f := f) (u := -(u.comp A)) hx
    have hsum := add_le_add hF hbg.ge
    have hneg := EReal.neg_le_neg_iff.mpr hsum
    refine hneg.trans_eq ?_
    simp only [neg_apply, ContinuousLinearMap.comp_apply, hu_eq,
      ← EReal.coe_add, ← EReal.coe_neg, inner_sub_right]
    congr 1
    ring
  rw [hu, hp_eq] at hle_dual
  exact hle_dual

end InequalityConic

end OptimizationDynamics.ConvexDuality
