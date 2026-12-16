/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MonotoneFlow.ImplicitEuler
public import Mathlib.Dynamics.Flow
import OptimizationDynamics.Sequences.TimeMesh
import OptimizationDynamics.Meta.Provenance

/-! # Time-uniform Euler convergence and the constructed contraction semiflow

The existing maximal-monotone exponential formula supplies the actual evolution.
Its Kobayashi estimate gives a uniform error over bounded time intervals. Density
extends uniform convergence to the closure of the domain. Strong continuity and
spatial contraction bundle the actual evolution in the native `Flow NNReal` type.
-/

public section

open Filter Function Metric Set Topology

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  {A : SetValuedOperator H} (hA : A.IsMaximallyMonotone) {p : H}

/-- **Time-uniform implicit-Euler error from a graph-domain point.** The original
graph value controls every mesh point up to the requested horizon. This is the
Hilbert-space implicit discretization estimate of [brezis1973]. -/
@[main_result, cite brezis1973 "Implicit time discretization of maximal-monotone evolutions"
  (relation := specializes)]
theorem IsMaximallyMonotone.euler_time_error {v : H} (hv : v ∈ A p)
    {h T t : ℝ} (hh : 0 < h) (ht : t ∈ Icc 0 T) :
    ‖(hA.eulerStep h)^[⌊t / h⌋₊] p - hA.mildEvolution t p‖ ^ 2 ≤
      ‖v‖ ^ 2 * (h ^ 2 + T * h) := by
  have hlo := cast_floor_div_mul_le hh ht.1
  have hhi := sub_cast_floor_div_mul_lt (t := t) hh
  have hsq : ((⌊t / h⌋₊ : ℝ) * h - t) ^ 2 ≤ h ^ 2 := by
    nlinarith only [hlo, hhi, sq_nonneg (h - (t - (⌊t / h⌋₊ : ℝ) * h))]
  have hmesh : (⌊t / h⌋₊ : ℝ) * h ^ 2 ≤ T * h := by
    nlinarith only [mul_le_mul_of_nonneg_right (hlo.trans ht.2) hh.le]
  exact (hA.norm_iterate_eulerStep_sub_mildEvolution_sq_le hv hh ht.1 _).trans
    (mul_le_mul_of_nonneg_left (add_le_add hsq hmesh) (sq_nonneg ‖v‖))

private theorem uniform_euler_of_mem_domain (hp : p ∈ A.domain) {h : ℕ → ℝ}
    (hh : ∀ n, 0 < h n) (hlim : Tendsto h atTop (𝓝 0)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ (hA.eulerStep (h n))^[⌊t / h n⌋₊] p)
      (fun t ↦ hA.mildEvolution t p) atTop (Icc 0 T) := by
  obtain ⟨v, hv⟩ := hp
  have herror : Tendsto (fun n ↦ ‖v‖ ^ 2 * ((h n) ^ 2 + T * h n)) atTop (𝓝 0) := by
    simpa only [zero_pow two_ne_zero, mul_zero, add_zero] using
      ((hlim.pow 2).add (hlim.const_mul T)).const_mul (‖v‖ ^ 2)
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [herror.eventually (gt_mem_nhds (sq_pos_of_pos hε))] with n hn t ht
  rw [dist_comm, dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
  exact (hA.euler_time_error hv (hh n) ht).trans_lt hn

/-- **Uniform convergence of actual implicit-Euler paths on every bounded forward
interval.** Initial states may lie in the closure of the graph domain. The
nonlinear exponential formula of [brezis1973] is uniform in elapsed time, including zero. -/
@[main_result, cite brezis1973 "Nonlinear exponential formula on bounded time intervals"
  (relation := specializes)]
theorem IsMaximallyMonotone.implicit_euler_uniform_convergence
    (hp : p ∈ closure A.domain) {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) (T : ℝ) :
    TendstoUniformlyOn (fun n t ↦ (hA.eulerStep (h n))^[⌊t / h n⌋₊] p)
      (fun t ↦ hA.mildEvolution t p) atTop (Icc 0 T) := by
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / 3) (by positivity)
  have hq' := subset_closure hq
  have hqconv := uniform_euler_of_mem_domain hA hq hh hlim T
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hqconv (ε / 3) (by positivity)] with n hn t ht
  have hleft := hA.dist_mildEvolution_le hp hq' t
  have hright := ((hA.lipschitzWith_one_eulerStep (h n)).iterate ⌊t / h n⌋₊).dist_le_mul q p
  simp only [one_pow, NNReal.coe_one, one_mul] at hright
  rw [dist_comm q p] at hright
  have htri := dist_triangle4 (hA.mildEvolution t p) (hA.mildEvolution t q)
    ((hA.eulerStep (h n))^[⌊t / h n⌋₊] q) ((hA.eulerStep (h n))^[⌊t / h n⌋₊] p)
  exact htri.trans_lt (by linarith only [hleft, hright, hn t ht, hpq])

/-- Strong orbit continuity and spatial contraction give joint time-state continuity
of the actual evolution on the closure of the original graph domain. -/
@[folklore]
theorem IsMaximallyMonotone.continuous_mildEvolution_joint :
    Continuous (fun q : NNReal × closure A.domain ↦ hA.mildEvolution (q.1 : ℝ) (q.2 : H)) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨t, p⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  have hle (q : NNReal × closure A.domain) :
      dist (hA.mildEvolution (q.1 : ℝ) (q.2 : H)) (hA.mildEvolution (t : ℝ) (p : H)) ≤
        dist (q.2 : H) p + dist (hA.mildEvolution (q.1 : ℝ) p) (hA.mildEvolution (t : ℝ) p) :=
    (dist_triangle _ (hA.mildEvolution (q.1 : ℝ) p) _).trans
      (add_le_add (hA.dist_mildEvolution_le q.2.property p.property (q.1 : ℝ)) le_rfl)
  have hfirst : Tendsto (fun q : NNReal × closure A.domain ↦ dist (q.2 : H) p)
      (𝓝 (t, p)) (𝓝 0) := by
    have hc : Continuous (fun q : NNReal × closure A.domain ↦ dist (q.2 : H) p) := by fun_prop
    simpa only [dist_self] using (hc.continuousAt (x := (t, p))).tendsto
  have htime : Continuous (fun s : NNReal ↦ hA.mildEvolution (s : ℝ) (p : H)) :=
    (hA.continuousOn_mildEvolution p.property).comp_continuous continuous_subtype_val
      (fun s ↦ s.property)
  have hsecond : Tendsto (fun q : NNReal × closure A.domain ↦
      dist (hA.mildEvolution (q.1 : ℝ) p) (hA.mildEvolution (t : ℝ) p)) (𝓝 (t, p)) (𝓝 0) :=
    tendsto_iff_dist_tendsto_zero.mp (htime.continuousAt.comp continuous_fst.continuousAt)
  exact squeeze_zero (fun _ ↦ dist_nonneg) hle (by simpa only [zero_add] using hfirst.add hsecond)

/-- The constructed maximal-monotone evolution as a native continuous contraction
semiflow on the closure of its graph domain, as in [brezis1973]. -/
@[expose, cite brezis1973 "Contraction semigroup generated by a maximal-monotone graph"
  (relation := specializes)]
noncomputable def IsMaximallyMonotone.mildSemiflow : Flow NNReal (closure A.domain) where
  toFun t p := ⟨hA.mildEvolution (t : ℝ) (p : H),
    hA.mildEvolution_mem_closure_domain p.property t.property⟩
  cont' := hA.continuous_mildEvolution_joint.subtype_mk _
  map_add' s t p := Subtype.ext (hA.mildEvolution_add p.property s.property t.property)
  map_zero' p := Subtype.ext (hA.mildEvolution_zero p.property)

/-- The native semiflow is the actual implicit-Euler evolution. -/
theorem IsMaximallyMonotone.mildSemiflow_apply (t : NNReal) (p : closure A.domain) :
    (hA.mildSemiflow t p : H) = hA.mildEvolution (t : ℝ) (p : H) := rfl

/-- Every native semiflow time map is a contraction in the standard subtype metric. -/
theorem IsMaximallyMonotone.mildSemiflow_contraction (t : NNReal) (p q : closure A.domain) :
    dist (hA.mildSemiflow t p) (hA.mildSemiflow t q) ≤ dist p q :=
  hA.dist_mildEvolution_le p.property q.property (t : ℝ)

end OptimizationDynamics.SetValuedOperator
