/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.NormalCone
public import OptimizationDynamics.Dynamics.FixedPoint.Iteration
import OptimizationDynamics.Meta.Provenance

/-!
# Resolvent splitting operators

The forward–backward, reflected-resolvent, forward–backward–forward, and three-operator maps
share the set-valued resolvent. For the Douglas–Rachford and Davis–Yin maps the resolvent shadow
is the point in the original inclusion.

## References

* [lions1979], Douglas–Rachford and Peaceman–Rachford splitting.
* [tseng2000], forward–backward–forward splitting.
* [davis2017], three-operator splitting.
* [bauschke2017], forward–backward splitting.
-/

@[expose] public section

open scoped InnerProductSpace
open Function

namespace OptimizationDynamics.Splitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Forward–backward splitting with forward field `F` and backward resolvent `J`. -/
def forwardBackwardStep (γ : ℝ) (F J : H → H) (x : H) : H := J (x - γ • F x)

/-- The projected forward step for a given projection `P`. -/
def projectedGradientStep (γ : ℝ) (F P : H → H) : H → H := forwardBackwardStep γ F P

/-- Composition of two reflected resolvents, in the order `A` then `B`. -/
def peacemanRachfordStep (JA JB : H → H) : H → H := reflected JB ∘ reflected JA

/-- The Douglas–Rachford map, with `JA x` the resolvent shadow. -/
def douglasRachfordStep (JA JB : H → H) (x : H) : H := x + JB (reflected JA x) - JA x

/-- Tseng's forward–backward–forward map on the whole Hilbert space. -/
def forwardBackwardForwardStep (γ : ℝ) (F J : H → H) (x : H) : H :=
  let y := forwardBackwardStep γ F J x
  y + γ • (F x - F y)

/-- The Davis–Yin map for `A + B + C`, with `JB x` the shadow. -/
def davisYinStep (γ : ℝ) (JA JB C : H → H) (x : H) : H :=
  x + JA (reflected JB x - γ • C (JB x)) - JB x

/-- The trajectory of forward–backward splitting from `x₀`. -/
abbrev forwardBackwardIterate (γ : ℝ) (F J : H → H) (x₀ : H) (n : ℕ) : H :=
  (forwardBackwardStep γ F J)^[n] x₀

/-- The projected-gradient trajectory from `x₀`. -/
abbrev projectedGradientIterate (γ : ℝ) (F P : H → H) (x₀ : H) (n : ℕ) : H :=
  (projectedGradientStep γ F P)^[n] x₀

/-- The trajectory of Peaceman–Rachford splitting from `x₀`. -/
abbrev peacemanRachfordIterate (JA JB : H → H) (x₀ : H) (n : ℕ) : H :=
  (peacemanRachfordStep JA JB)^[n] x₀

/-- The auxiliary trajectory of Douglas–Rachford splitting from `x₀`. -/
abbrev douglasRachfordIterate (JA JB : H → H) (x₀ : H) (n : ℕ) : H :=
  (douglasRachfordStep JA JB)^[n] x₀

/-- The corrected trajectory of Tseng's forward–backward–forward method from `x₀`. -/
abbrev forwardBackwardForwardIterate (γ : ℝ) (F J : H → H) (x₀ : H) (n : ℕ) : H :=
  (forwardBackwardForwardStep γ F J)^[n] x₀

/-- The auxiliary trajectory of Davis–Yin splitting from `x₀`. -/
abbrev davisYinIterate (γ : ℝ) (JA JB C : H → H) (x₀ : H) (n : ℕ) : H :=
  (davisYinStep γ JA JB C)^[n] x₀

/-- Forward–backward iterates satisfy the update predicate. -/
theorem isIteration_forwardBackwardIterate (γ : ℝ) (F J : H → H) (x₀ : H) :
    IsIteration (fun _ ↦ forwardBackwardStep γ F J) x₀ (forwardBackwardIterate γ F J x₀) :=
  IsIteration.iterate _ _

variable {A B : SetValuedOperator H} {JA JB F C : H → H} {γ : ℝ} {x : H}

/-- With the identity resolvent, forward–backward is the ordinary forward step. -/
theorem forwardBackwardStep_id : forwardBackwardStep γ F id x = x - γ • F x := rfl

/-- The projection step for a VI is forward–backward with the normal cone as backward operator. -/
theorem projectedGradientStep_uses_normalCone {s : Set H}
    (hP : IsMetricProjection s JA) (hγ : 0 < γ) :
    (SetValuedOperator.normalCone s).IsResolvent γ JA ∧
      projectedGradientStep γ F JA = forwardBackwardStep γ F JA :=
  ⟨SetValuedOperator.isResolvent_normalCone hP hγ, rfl⟩

/-- Forward–backward fixed points are zeros of `A + F`.
See [bauschke2017] for the forward–backward fixed-point characterization. -/
@[main_result, cite bauschke2017 "Forward–backward splitting" (relation := exact)]
theorem forwardBackwardStep_eq_self_iff (hA : A.IsMonotone) (hJ : A.IsResolvent γ JA) (hγ : 0 < γ) :
    forwardBackwardStep γ F JA x = x ↔ x ∈ (A.add (SetValuedOperator.ofFunction F)).zeros := by
  have he : γ⁻¹ • (x - γ • F x - x) = -F x := by
    rw [show x - γ • F x - x = -(γ • F x) by abel, smul_neg, smul_smul,
      inv_mul_cancel₀ hγ.ne', one_smul]
  rw [forwardBackwardStep, hJ.apply_eq_iff_residual_mem hA hγ, he]
  constructor
  · intro h
    exact ⟨-F x, h, F x, rfl, neg_add_cancel _⟩
  · rintro ⟨u, hu, v, hv, e⟩
    change v = F x at hv
    subst v
    rwa [← eq_neg_of_add_eq_zero_left e]

/-- Douglas–Rachford is the half-average of the identity and Peaceman–Rachford. -/
theorem douglasRachfordStep_eq_average :
    douglasRachfordStep JA JB x = (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • peacemanRachfordStep JA JB x := by
  simp only [douglasRachfordStep, peacemanRachfordStep, Function.comp_apply, reflected]
  module

/-- Douglas–Rachford of monotone resolvents is firmly nonexpansive. -/
theorem firmlyNonexpansive_douglasRachford (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 ≤ γ) :
    FirmlyNonexpansive (douglasRachfordStep JA JB) := by
  rw [firmlyNonexpansive_iff_isAveraged_half]
  refine ⟨by norm_num, by norm_num, peacemanRachfordStep JA JB, ?_, ?_⟩
  · simpa only [peacemanRachfordStep, one_mul] using
      (firmlyNonexpansive_iff_lipschitzWith_one_reflected.mp (hJB.firmlyNonexpansive hB hγ)).comp
        (firmlyNonexpansive_iff_lipschitzWith_one_reflected.mp (hJA.firmlyNonexpansive hA hγ))
  · intro x
    rw [douglasRachfordStep_eq_average]
    norm_num

/-- At a Davis–Yin fixed point the shadow `JB x` solves the three-operator inclusion.
See [davis2017] for the fixed-point characterization. -/
@[main_result, cite davis2017 "Fixed-point characterization" (relation := specializes)]
theorem davisYin_shadow_mem_zeros (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hγ : 0 < γ) (hfix : davisYinStep γ JA JB C x = x) :
    JB x ∈ ((A.add B).add (SetValuedOperator.ofFunction C)).zeros := by
  let y := JB x
  let z := reflected JB x - γ • C y
  have h : JA z = y := by
    change x + JA z - y = x at hfix
    exact sub_eq_zero.mp (show JA z - y = 0 by
      calc JA z - y = (x + JA z - y) - x := by abel
      _ = 0 := by rw [hfix, sub_self])
  have hb := (SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJB x)
  have ha := (SetValuedOperator.mem_resolvent_iff hγ.ne').mp (hJA z)
  rw [h] at ha
  refine ⟨γ⁻¹ • (z - y) + γ⁻¹ • (x - y), ⟨_, ha, _, hb, rfl⟩, C y, rfl, ?_⟩
  have hs : γ • (γ⁻¹ • (z - y) + γ⁻¹ • (x - y) + C y) = 0 := by
    simp only [smul_add, smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
    dsimp [z, y, reflected]
    module
  exact (smul_eq_zero.mp hs).resolve_left hγ.ne'

/-- With zero explicit field, Davis–Yin gives Douglas–Rachford in the order `B` then `A`. -/
theorem davisYin_zero : davisYinStep γ JA JB (fun _ ↦ 0) = douglasRachfordStep JB JA := by
  funext x
  simp [davisYinStep, douglasRachfordStep]

/-- With the identity second resolvent, Davis–Yin gives forward–backward. -/
theorem davisYin_id : davisYinStep γ JA id C = forwardBackwardStep γ C JA := by
  funext x
  have h : reflected (id : H → H) x = x := by dsimp [reflected]; module
  simp [davisYinStep, forwardBackwardStep, h]

/-- A fixed point of Douglas–Rachford gives a zero of `A + B` at its first resolvent shadow. -/
theorem douglasRachford_shadow_mem_zeros (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB)
    (hγ : 0 < γ) (hfix : douglasRachfordStep JA JB x = x) : JA x ∈ (A.add B).zeros := by
  have h := davisYin_shadow_mem_zeros (C := fun _ ↦ 0) hJB hJA hγ (by rwa [davisYin_zero])
  obtain ⟨v, ⟨b, hb, a, ha, e⟩, w, hw, hsum⟩ := h
  change w = 0 at hw
  subst w
  refine ⟨a, ha, b, hb, ?_⟩
  rw [add_comm, e, ← add_zero v, hsum]

end OptimizationDynamics.Splitting

namespace OptimizationDynamics

export Splitting (firmlyNonexpansive_douglasRachford davisYin_shadow_mem_zeros davisYin_zero
  davisYin_id douglasRachford_shadow_mem_zeros)

@[deprecated (since := "2026-12-13")]
alias forwardBackward := Splitting.forwardBackwardStep

@[deprecated (since := "2026-12-13")]
alias projectedGradient := Splitting.projectedGradientStep

@[deprecated (since := "2026-12-13")]
alias peacemanRachford := Splitting.peacemanRachfordStep

@[deprecated (since := "2026-12-13")]
alias douglasRachford := Splitting.douglasRachfordStep

@[deprecated (since := "2026-12-13")]
alias forwardBackwardForward := Splitting.forwardBackwardForwardStep

@[deprecated (since := "2026-12-13")]
alias davisYin := Splitting.davisYinStep

@[deprecated (since := "2026-12-13")]
alias forwardBackward_id := Splitting.forwardBackwardStep_id

@[deprecated (since := "2026-12-13")]
alias projectedGradient_uses_normalCone := Splitting.projectedGradientStep_uses_normalCone

@[deprecated (since := "2026-12-13")]
alias forwardBackward_eq_self_iff := Splitting.forwardBackwardStep_eq_self_iff

@[deprecated (since := "2026-12-13")]
alias douglasRachford_eq_average := Splitting.douglasRachfordStep_eq_average

alias forwardBackward_fixedPoint_iff_zero :=
  Splitting.forwardBackwardStep_eq_self_iff

/-- The first resolvent of a Douglas–Rachford fixed point is a zero of the sum. -/
alias douglasRachford_fixedPointCharacterization :=
  Splitting.douglasRachford_shadow_mem_zeros

/-- The `J_B` shadow of a Davis–Yin fixed point is a zero of the three-operator sum. -/
alias davisYin_fixedPointCharacterization :=
  Splitting.davisYin_shadow_mem_zeros

alias Splitting.tsengForwardBackwardForwardStep := Splitting.forwardBackwardForwardStep

end OptimizationDynamics
