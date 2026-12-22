/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Resolvent
import OptimizationDynamics.Foundations.Analysis.InnerProductSpace.Kirszbraun
import OptimizationDynamics.Meta.Provenance

/-!
# Minty's surjectivity theorem

For `γ > 0`, a monotone graph on a real Hilbert space is maximal exactly when `Id + γ A` is
surjective. The parametrization `(x + γ u, x - γ u)` is nonexpansive on the graph. A one-point
extension gives a monotonically related pair over a proposed point in the range of `Id + γ A`.
Maximality puts the pair in the graph.

## References

* [minty1962]
* [bauschke2017], Minty's theorem and the resolvent correspondence.
-/

@[expose] public section

open Set
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : SetValuedOperator H} {γ : ℝ}

/-- A maximal monotone graph has a nonempty resolvent fiber at each input. -/
theorem IsMaximallyMonotone.exists_mem_resolvent (hA : A.IsMaximallyMonotone) (hγ : 0 < γ)
    (z : H) : ∃ p, p ∈ A.resolvent γ z := by
  let graph := {p : H × H | p.2 ∈ A p.1}
  let a (p : graph) := p.1.1 + γ • p.1.2
  let b (p : graph) := p.1.1 - γ • p.1.2
  have hlip (i j : graph) : ‖b i - b j‖ ≤ ‖a i - a j‖ := by
    rcases i with ⟨⟨x, u⟩, hu⟩
    rcases j with ⟨⟨y, v⟩, hv⟩
    change ‖x - γ • u - (y - γ • v)‖ ≤ ‖x + γ • u - (y + γ • v)‖
    rw [show x - γ • u - (y - γ • v) = (x - y) - γ • (u - v) by
      simp only [smul_sub]; abel,
      show x + γ • u - (y + γ • v) = (x - y) + γ • (u - v) by
        simp only [smul_sub]; abel]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right]
    rw [real_inner_comm (u - v) (x - y)]
    linarith [mul_nonneg hγ.le (hA.1 hu hv)]
  obtain ⟨w, hw⟩ := kirszbraun_onePointExtension hlip z
  let p : H := (1 / 2 : ℝ) • (z + w)
  let v : H := γ⁻¹ • ((1 / 2 : ℝ) • (z - w))
  have hv : γ • v = (1 / 2 : ℝ) • (z - w) := by
    dsimp [v]
    rw [smul_smul, mul_inv_cancel₀ hγ.ne', one_smul]
  have hplus : p + γ • v = z := by rw [hv]; dsimp [p]; module
  have hminus : p - γ • v = w := by rw [hv]; dsimp [p]; module
  refine ⟨p, v, hA.mem_of_related (u := v) ?_, hplus.symm⟩
  intro y u hu
  have h : ‖w - (y - γ • u)‖ ≤ ‖z - (y + γ • u)‖ := hw ⟨(y, u), hu⟩
  rw [← hminus, ← hplus,
    show p - γ • v - (y - γ • u) = (p - y) - γ • (v - u) by simp only [smul_sub]; abel,
    show p + γ • v - (y + γ • u) = (p - y) + γ • (v - u) by simp only [smul_sub]; abel] at h
  have hs := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr h
  simp only [norm_sub_sq_real, norm_add_sq_real, real_inner_smul_right] at hs
  rw [real_inner_comm (v - u) (p - y)] at hs
  exact nonneg_of_mul_nonneg_right (by linarith) hγ

theorem IsMaximallyMonotone.exists_isResolvent (hA : A.IsMaximallyMonotone) (hγ : 0 < γ) :
    ∃ J : H → H, A.IsResolvent γ J := by
  classical
  choose J hJ using hA.exists_mem_resolvent hγ
  exact ⟨J, hJ⟩

/-- **Minty's theorem.** A monotone graph is maximal exactly when `Id + γ A` is surjective,
for any positive `γ`.
This is the surjectivity characterization of [minty1962]. -/
@[main_result, cite minty1962 "Surjectivity of the identity plus a maximal monotone operator"
  (relation := exact)]
theorem isMaximallyMonotone_iff_iUnion_idAdd_eq_univ (hA : A.IsMonotone) (hγ : 0 < γ) :
    A.IsMaximallyMonotone ↔ (⋃ x, A.idAdd γ x) = univ := by
  constructor
  · intro hm
    exact eq_univ_of_forall fun z ↦ mem_iUnion.mpr (hm.exists_mem_resolvent hγ z)
  · intro hr
    classical
    have h (z : H) : ∃ x, z ∈ A.idAdd γ x := mem_iUnion.mp (hr.symm ▸ mem_univ z)
    choose J hJ using h
    exact hA.isMaximallyMonotone_of_isResolvent hγ hJ

/-- The everywhere-defined resolvent map of a maximal monotone operator at `γ > 0`. -/
noncomputable def IsMaximallyMonotone.resolventMap (hA : A.IsMaximallyMonotone) (hγ : 0 < γ) :
    H → H := (hA.exists_isResolvent hγ).choose

theorem IsMaximallyMonotone.isResolvent_resolventMap (hA : A.IsMaximallyMonotone) (hγ : 0 < γ) :
    A.IsResolvent γ (hA.resolventMap hγ) := (hA.exists_isResolvent hγ).choose_spec

end OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamics

alias SetValuedOperator.minty_surjectivity_iff_maximality :=
  SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ

alias SetValuedOperator.minty_surjectivity :=
  SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.mintySurjectivityTheorem :=
  SetValuedOperator.isMaximallyMonotone_iff_iUnion_idAdd_eq_univ

end OptimizationDynamics
