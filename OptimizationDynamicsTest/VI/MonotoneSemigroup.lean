/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

import OptimizationDynamics.Dynamics.MonotoneFlow.Semigroup
import OptimizationDynamics.Operator.MaximalSum
import OptimizationDynamics.VI.NormalConeCharacterization
import Mathlib.Tactic.NormNum

/-! # An actual contraction semiflow whose paths merge at the constraint -/

noncomputable section

open Filter Function Metric Set OptimizationDynamics OptimizationDynamics.SetValuedOperator
open scoped Topology

namespace OptimizationDynamicsTest.MonotoneSemigroup

private def A : SetValuedOperator ℝ :=
  (SetValuedOperator.normalCone (Ici (0 : ℝ))).add (ofFunction fun _ ↦ 1)

private theorem maximal : A.IsMaximallyMonotone := by
  apply (isMaximallyMonotone_normalCone (nonempty_Ici : (Ici (0 : ℝ)).Nonempty)
    isClosed_Ici (convex_Ici 0)).add_of_continuous _ continuous_const
  intro x y u v hu hv
  change u = 1 at hu
  change v = 1 at hv
  subst u
  subst v
  simp

private theorem domain : A.domain = Ici 0 := by
  ext x
  constructor
  · rintro ⟨_, n, hn, _, _, _⟩
    exact hn.1
  · intro hx
    exact ⟨1, 0, ⟨hx, by simp⟩, 1, rfl, zero_add _⟩

private theorem closure_domain : closure A.domain = Ici 0 := by rw [domain, isClosed_Ici.closure_eq]

private theorem resolvent {h : ℝ} (hh : 0 < h) :
    A.IsResolvent h (fun z ↦ max (z - h) 0) := by
  intro z
  apply (mem_resolvent_iff hh.ne').mpr
  let y := max (z - h) 0
  let r := h⁻¹ * (z - y)
  refine ⟨r - 1, ⟨by exact le_max_right (z - h) (0 : ℝ), ?_⟩, 1, rfl, ?_⟩
  · apply innerSL_mem_normalCone_iff.mpr
    intro w hw
    change inner ℝ (r - 1) (w - y) ≤ 0
    rw [Real.inner_apply]
    simp only [mem_Ici] at hw
    by_cases hz : 0 ≤ z - h
    · have hy : y = z - h := max_eq_left hz
      have hr : r = 1 := by dsimp only [r]; rw [hy]; field_simp; ring
      rw [hr, sub_self, zero_mul]
    · have hy : y = 0 := max_eq_right (le_of_not_ge hz)
      have hr : r ≤ 1 := by
        dsimp only [r]
        rw [hy, sub_zero]
        have hzh : z ≤ h := by linarith
        calc h⁻¹ * z ≤ h⁻¹ * h := mul_le_mul_of_nonneg_left hzh (inv_nonneg.mpr hh.le)
          _ = 1 := inv_mul_cancel₀ hh.ne'
      rw [hy, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hr) hw
  · rw [smul_eq_mul]
    change (r - 1) + 1 = r
    ring

private theorem euler {h : ℝ} (hh : 0 < h) (z : ℝ) :
    maximal.eulerStep h z = max (z - h) 0 :=
  congrFun ((maximal.isResolvent_eulerStep hh).unique (resolvent hh) maximal.1 hh.le) z

private theorem euler_iterate {h : ℝ} (hh : 0 < h) {p : ℝ} (hp : 0 ≤ p) (n : ℕ) :
    (maximal.eulerStep h)^[n] p = max (p - n * h) 0 := by
  induction n with
  | zero => simp [max_eq_left hp]
  | succ n ih =>
    rw [iterate_succ_apply', euler hh, ih, Nat.cast_succ, add_mul, one_mul]
    by_cases hn : 0 ≤ p - (n : ℝ) * h
    · rw [max_eq_left hn]
      congr 1
      ring
    · have hnp : p - ((n : ℝ) * h + h) ≤ 0 := by linarith
      rw [max_eq_right (le_of_not_ge hn), zero_sub, max_eq_right (by linarith),
        max_eq_right hnp]

-- Every actual Euler approximant already identifies this particular evolution exactly.
private theorem actual {p t : ℝ} (hp : 0 ≤ p) (ht : 0 ≤ t) :
    maximal.mildEvolution t p = max (p - t) 0 := by
  have hpc : p ∈ closure A.domain := by rwa [closure_domain]
  rcases ht.eq_or_lt with rfl | ht
  · rw [maximal.mildEvolution_zero hpc, sub_zero, max_eq_left hp]
  · have happ (n : ℕ) :
        (maximal.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] p = max (p - t) 0 := by
      rw [euler_iterate (div_pos ht (by positivity)) hp, Nat.cast_add, Nat.cast_one,
        mul_div_cancel₀ t (by positivity : (n : ℝ) + 1 ≠ 0)]
    have hlim := maximal.nonlinearExponentialFormula hpc t
    simp_rw [happ] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds

example (p : closure A.domain) (t : NNReal) :
    (maximal.mildSemiflow t p : ℝ) = max ((p : ℝ) - t) 0 :=
  actual (by simpa only [closure_domain, mem_Ici] using p.property) t.property

-- A positive time map merges distinct initial states; the native semiflow need not be a group.
example : ¬ Injective (maximal.mildSemiflow 1) := by
  intro hi
  let p : closure A.domain := ⟨0, by simp [closure_domain]⟩
  let q : closure A.domain := ⟨1, by norm_num [closure_domain]⟩
  have heq : maximal.mildSemiflow 1 p = maximal.mildSemiflow 1 q := by
    apply Subtype.ext
    change maximal.mildEvolution 1 0 = maximal.mildEvolution 1 1
    rw [actual le_rfl zero_le_one, actual zero_le_one zero_le_one]
    norm_num
  have hbad : (0 : ℝ) = 1 := congrArg Subtype.val (hi heq)
  norm_num at hbad

-- Uniform time convergence concerns the original field, including the point where motion stops.
example {h : ℕ → ℝ} (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0))
    {p : ℝ} (hp : 0 ≤ p) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ (maximal.eulerStep (h n))^[⌊t / h n⌋₊] p)
      (fun t ↦ max (p - t) 0) atTop (Icc 0 T) := by
  have hpc : p ∈ closure A.domain := by rwa [closure_domain]
  exact (maximal.implicit_euler_uniform_convergence hpc hh hlim T).congr_right
    (fun t ht ↦ actual hp ht.1)

end OptimizationDynamicsTest.MonotoneSemigroup
