/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Operator.Rockafellar
import OptimizationDynamics.Operator.BrowderMinty
import OptimizationDynamics.Prox.PotentialUniqueness
import OptimizationDynamics.Prox.EnvelopeRecovery
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Mul

/-!
# Constructed convex potentials and the cyclic monotonicity distinction

The tests construct potentials on an arbitrary Hilbert space, and for graphs with empty
fibers. A planar rotation is maximal monotone but violates a three-point cyclic test.
-/

open Set OptimizationDynamics OptimizationDynamics.SetValuedOperator
open scoped InnerProductSpace

namespace OptimizationDynamicsTest.Rockafellar

-- Empty graphs still have a constructed proper closed convex supergraph.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    ∃ (f : H → ℝ) (s : Set H), ConvexOn ℝ s f ∧ s.Nonempty ∧
      IsClosed {p : H × ℝ | p.1 ∈ s ∧ f p.1 ≤ p.2} := by
  have h : IsCyclicallyMonotone (fun _ : H ↦ (∅ : Set H)) := by
    intro n x u hu
    cases n with
    | zero => simp
    | succ n => exact (hu 0).elim
  obtain ⟨f, s, hc, hne, hepi, -⟩ := h.exists_subset_subdifferentialOn
  exact ⟨f, s, hc, hne, hepi⟩

-- The identity graph constructs a full-domain potential in any real Hilbert space.
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] :
    ∃ f : H → ℝ, ConvexOn ℝ univ f ∧ IsClosed {p : H × ℝ | f p.1 ≤ p.2} ∧
      ∀ x, subdifferentialOn f univ x = {x} := by
  have hsub : ofFunction (id : H → H) ≤ subdifferentialOn (fun x ↦ ‖x‖ ^ 2 / 2) univ := by
    intro x u hu
    change u = x at hu
    subst u
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    have h := sq_nonneg ‖y - x‖
    rw [norm_sub_sq_real, real_inner_comm x y] at h
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
    linarith
  have hcyc := (isCyclicallyMonotone_subdifferentialOn
    (fun x : H ↦ ‖x‖ ^ 2 / 2) univ).mono hsub
  have hmono : (ofFunction (id : H → H)).IsMonotone := hcyc.isMonotone
  have hmax := isMaximallyMonotone_of_hemicontinuous hmono
    (ContinuousOn.isHemicontinuousOn convex_univ (by fun_prop))
  obtain ⟨f, s, hf, -, hepi, he⟩ := hmax.exists_eq_subdifferentialOn hcyc
  have hs : s = univ := eq_univ_of_forall fun x ↦ by
    have hx : x ∈ subdifferentialOn f s x := by rw [← he]; rfl
    exact hx.1
  subst s
  refine ⟨f, hf, ?_, fun x ↦ (congrFun he x).symm⟩
  simpa only [mem_univ, true_and] using hepi

-- A vertical graph at zero has empty fibers elsewhere. Its constructed domain is exactly {0}.
example : ∃ f : ℝ → ℝ, ConvexOn ℝ {0} f ∧ f 0 = 0 ∧
    (fun x : ℝ ↦ if x = 0 then univ else ∅) = subdifferentialOn f {0} := by
  let A : SetValuedOperator ℝ := fun x ↦ if x = 0 then univ else ∅
  have hcyc : A.IsCyclicallyMonotone := by
    intro n x u hu
    have hx (i) : x i = 0 := by
      by_contra h
      have hi := hu i
      simp only [A, ite_eq_right h, mem_empty_iff_false] at hi
    simp only [hx, sub_self, inner_zero_left, Finset.sum_const_zero, le_refl]
  obtain ⟨hx0, hf0, hf, hepi, hsub⟩ := hcyc.rockafellar_spec
    (show (0 : ℝ) ∈ A 0 by simp [A])
  let F := A.rockafellarFunction 0 0
  let s := {x | F x < ⊤}
  let f := fun x ↦ (F x).toReal
  have hs : s = {0} := by
    apply Subset.antisymm ?_ (singleton_subset_iff.mpr hx0)
    intro x hx
    by_contra hx0'
    have hxne : x ≠ 0 := hx0'
    have hgrad (u : ℝ) : u ∈ subdifferentialOn f s 0 := hsub 0 (by simp [A])
    have hbound (u : ℝ) := (hgrad u).2 x hx
    have hz : f 0 = 0 := hf0
    simp only [hz, Real.inner_apply, sub_zero, zero_add] at hbound
    have h := hbound ((f x + 1) / x)
    rw [div_mul_cancel₀ _ hxne] at h
    linarith
  refine ⟨f, hs ▸ hf, hf0, ?_⟩
  ext x u
  change u ∈ A x ↔ _
  rw [← hs]
  constructor
  · intro hu
    exact hsub x hu
  · intro hu
    have hx : x = 0 := by simpa only [hs, mem_singleton_iff] using hu.1
    simp [A, hx]

private def rotation (z : ℂ) : ℂ := Complex.I * z

private theorem rotation_mono : (ofFunction rotation).IsMonotone := by
  rintro x y u v rfl rfl
  simp only [rotation, Complex.inner, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.conj_re, Complex.conj_im]
  nlinarith

-- Even a maximal monotone continuous linear map can fail the cyclic test.
example : (ofFunction rotation).IsMaximallyMonotone ∧
    ¬ (ofFunction rotation).IsNCyclicallyMonotone 3 := by
  refine ⟨isMaximallyMonotone_of_hemicontinuous rotation_mono
    (ContinuousOn.isHemicontinuousOn convex_univ (by unfold rotation; fun_prop)), ?_⟩
  intro h
  have h0 : finRotate 3 0 = 1 := rfl
  have h1 : finRotate 3 1 = 2 := rfl
  have h2 : finRotate 3 2 = 0 := rfl
  have hc := @h ![1, Complex.I, -1] ![rotation 1, rotation Complex.I, rotation (-1)]
    fun i ↦ by fin_cases i <;> rfl
  norm_num [Fin.sum_univ_three, h0, h1, h2, rotation, Complex.inner, Complex.mul_re,
    Complex.mul_im] at hc

private theorem abs_convex : ConvexOn ℝ univ (fun x : ℝ ↦ |x|) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb _ ↦ ?_⟩
  change |a * x + b * y| ≤ a * |x| + b * |y|
  calc
    |a * x + b * y| ≤ |a * x| + |b * y| := abs_add_le _ _
    _ = a * |x| + b * |y| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]

private theorem abs_closed : IsClosed {p : ℝ × ℝ | p.1 ∈ univ ∧ |p.1| ≤ p.2} := by
  simpa only [mem_univ, true_and] using
    isClosed_le continuous_fst.abs continuous_snd

-- The actual chain supremum recovers a nonsmooth potential, rather than only an arbitrary one.
example (x : ℝ) :
    (subdifferentialOn (fun y : ℝ ↦ |y|) univ).rockafellarFunction 0 0 x =
      ((|x| : ℝ) : EReal) := by
  have hbase : (0 : ℝ) ∈ subdifferentialOn (fun y : ℝ ↦ |y|) univ 0 := by
    refine ⟨mem_univ _, fun y _ ↦ ?_⟩
    simp
  obtain ⟨-, hval⟩ := rockafellarFunction_subdifferentialOn abs_convex univ_nonempty
    abs_closed hbase
  simpa using hval x (mem_univ x)

-- Subgradient inclusion already forces equality of effective domains and a single constant.
example (g : ℝ → ℝ) (s : Set ℝ) (hg : ConvexOn ℝ s g) (hs : s.Nonempty)
    (hc : IsClosed {p : ℝ × ℝ | p.1 ∈ s ∧ g p.1 ≤ p.2})
    (hsub : subdifferentialOn (fun y : ℝ ↦ |y|) univ ≤ subdifferentialOn g s) :
    s = univ ∧ ∃ c : ℝ, ∀ x, g x = |x| + c := by
  obtain ⟨c, hdom, hval⟩ := Prox.exists_eq_add_const_of_subdifferentialOn_subset
    abs_convex univ_nonempty abs_closed hg hs hc hsub
  refine ⟨hdom.symm, -c, fun x ↦ ?_⟩
  have h := hval x (mem_univ x)
  linarith

private theorem inv_convex : ConvexOn ℝ (Ioi 0) (fun x : ℝ ↦ x⁻¹) := by
  simpa only [zpow_neg_one] using (convexOn_zpow (𝕜 := ℝ) (-1))

private theorem inv_closed :
    IsClosed {p : ℝ × ℝ | p.1 ∈ Ioi 0 ∧ p.1⁻¹ ≤ p.2} := by
  have he : {p : ℝ × ℝ | p.1 ∈ Ioi 0 ∧ p.1⁻¹ ≤ p.2} =
      {p : ℝ × ℝ | 0 ≤ p.1 ∧ 1 ≤ p.1 * p.2} := by
    ext p
    change (0 < p.1 ∧ p.1⁻¹ ≤ p.2) ↔ 0 ≤ p.1 ∧ 1 ≤ p.1 * p.2
    constructor
    · rintro ⟨hx, h⟩
      exact ⟨hx.le, (inv_le_iff_one_le_mul₀' hx).mp h⟩
    · rintro ⟨hx, h⟩
      have hx' : 0 < p.1 := by
        by_contra hn
        have hz : p.1 = 0 := le_antisymm (not_lt.mp hn) hx
        simp only [hz, zero_mul] at h
        norm_num at h
      exact ⟨hx', (inv_le_iff_one_le_mul₀' hx').mpr h⟩
  rw [he]
  exact (isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_const (continuous_fst.mul continuous_snd))

-- The open effective domain (0,∞) is allowed. At zero its envelopes have no finite upper bound.
example (r : ℝ) : ∃ γ : ℝ, 0 < γ ∧ r < moreauEnvelope γ (fun x : ℝ ↦ x⁻¹) (Ioi 0) 0 := by
  by_contra h
  push Not at h
  have hmem := (Prox.mem_epigraph_iff_forall_moreauEnvelope_le inv_convex
    (show (Ioi (0 : ℝ)).Nonempty from ⟨1, by norm_num⟩) inv_closed).mpr h
  exact (lt_irrefl (0 : ℝ)) hmem.1

end OptimizationDynamicsTest.Rockafellar
