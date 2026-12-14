/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Operator.Minty
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.ImplicitEuler

/-!
# Implicit Euler and maximal-monotone evolution

Two implicit-Euler trajectories with different constant steps satisfy the
Kobayashi comparison estimate. This gives the nonlinear exponential formula
on the closure of the domain of a maximal-monotone graph.
-/

@[expose] public section

open Set Filter Function Topology
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {A : SetValuedOperator H} {h k : ℝ} {J K : H → H}

private theorem norm_iterate_resolvent_sub_le (hA : A.IsMonotone) (hh : 0 < h)
    (hJ : A.IsResolvent h J) {p v : H} (hv : v ∈ A p) (n : ℕ) :
    ‖(J^[n]) p - p‖ ≤ (n : ℝ) * h * ‖v‖ := by
  have heq : J (p + h • v) = p := hA.eq_of_mem_resolvent hh.le (hJ _) ⟨v, hv, rfl⟩
  have hnon := hJ.firmlyNonexpansive hA hh.le
  have hstep : ‖J p - p‖ ≤ h * ‖v‖ := by
    have help := hnon.norm_sub_le p (p + h • v)
    rwa [heq, show p - (p + h • v) = -(h • v) by abel,
      norm_neg, norm_smul, Real.norm_of_nonneg hh.le] at help
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iterate_succ_apply', Nat.cast_succ]
    calc
      ‖J ((J^[n]) p) - p‖ ≤ ‖J ((J^[n]) p) - J p‖ + ‖J p - p‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (n : ℝ) * h * ‖v‖ + h * ‖v‖ := add_le_add ((hnon.norm_sub_le _ _).trans ih) hstep
      _ = ((n : ℝ) + 1) * h * ‖v‖ := by ring

private theorem resolvent_comparison_step (hA : A.IsMonotone) (hh : 0 < h) (hk : 0 < k)
    (hJ : A.IsResolvent h J) (hK : A.IsResolvent k K) (x y : H) :
    (h + k) * ‖J x - K y‖ ^ 2 ≤ k * ‖x - K y‖ ^ 2 + h * ‖J x - y‖ ^ 2 := by
  let d := J x - K y
  let p := x - K y
  let q := J x - y
  have hm := hA (hJ.yosida_mem hh.ne' x) (hK.yosida_mem hk.ne' y)
  change 0 ≤ ⟪h⁻¹ • (x - J x) - k⁻¹ • (y - K y), d⟫_ℝ at hm
  rw [show x - J x = p - d by dsimp [p, d]; abel,
    show y - K y = d - q by dsimp [d, q]; abel] at hm
  -- Express the two velocities relative to the difference of the trial points.
  have hpd : ⟪p - d, d⟫_ℝ = ⟪p, d⟫_ℝ - ‖d‖ ^ 2 := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  have hdq : ⟪d - q, d⟫_ℝ = ‖d‖ ^ 2 - ⟪q, d⟫_ℝ := by
    rw [inner_sub_left, real_inner_self_eq_norm_sq]
  rw [inner_sub_left, real_inner_smul_left, real_inner_smul_left, hpd, hdq] at hm
  have hhK : 0 < h * k := mul_pos hh hk
  have hw := mul_nonneg hhK.le hm
  have he : h * k * (h⁻¹ * (⟪p, d⟫_ℝ - ‖d‖ ^ 2) - k⁻¹ * (‖d‖ ^ 2 - ⟪q, d⟫_ℝ)) =
      k * (⟪p, d⟫_ℝ - ‖d‖ ^ 2) - h * (‖d‖ ^ 2 - ⟪q, d⟫_ℝ) := by
    field_simp [hh.ne', hk.ne']
  rw [he] at hw
  have hp := sq_nonneg ‖p - d‖
  have hq := sq_nonneg ‖q - d‖
  rw [norm_sub_sq_real] at hp hq
  change (h + k) * ‖d‖ ^ 2 ≤ k * ‖p‖ ^ 2 + h * ‖q‖ ^ 2
  nlinarith only [hw, mul_nonneg hk.le hp, mul_nonneg hh.le hq]

/-- Kobayashi's comparison for two implicit-Euler meshes starting at a point
with an available graph value. The squared estimate compares both the elapsed
times and the mesh sizes. See [kobayashi1975] for the difference approximation. -/
@[main_result, cite kobayashi1975 "Comparison of implicit difference approximations"
  (relation := specializes)]
theorem IsMonotone.kobayashiMeshComparison (hA : A.IsMonotone)
    (hh : 0 < h) (hk : 0 < k) (hJ : A.IsResolvent h J) (hK : A.IsResolvent k K)
    {p v : H} (hv : v ∈ A p) (i j : ℕ) :
    ‖(J^[i]) p - (K^[j]) p‖ ^ 2 ≤ ‖v‖ ^ 2 *
      (((i : ℝ) * h - (j : ℝ) * k) ^ 2 + (i : ℝ) * h ^ 2 + (j : ℝ) * k ^ 2) := by
  have hbase {a : ℝ} {M : H → H} (ha : 0 < a) (hM : A.IsResolvent a M) (n : ℕ) :
      ‖(M^[n]) p - p‖ ^ 2 ≤ ‖v‖ ^ 2 * ((n : ℝ) * a) ^ 2 := by
    have hb := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr
      (norm_iterate_resolvent_sub_le hA ha hM hv n)
    convert hb using 1
    ring
  refine le_sq_elapsedTime_add_meshError (D := fun i j ↦ ‖(J^[i]) p - (K^[j]) p‖ ^ 2)
    (sq_nonneg ‖v‖) hh hk (fun i ↦ hbase hh hJ i)
    (fun j ↦ by simpa only [iterate_zero_apply, norm_sub_rev p] using hbase hk hK j)
    (fun i j ↦ ?_) i j
  simp only [iterate_succ_apply']
  exact resolvent_comparison_step hA hh hk hJ hK ((J^[i]) p) ((K^[j]) p)

/-- Initial states where the graph admits at least one value. -/
def domain (A : SetValuedOperator H) : Set H := {x | (A x).Nonempty}

variable [CompleteSpace H]

/-- The maximal-monotone resolvent, extended by the identity at nonpositive parameters. -/
noncomputable def IsMaximallyMonotone.eulerStep (hA : A.IsMaximallyMonotone) (h : ℝ) : H → H :=
  if hh : 0 < h then hA.resolventMap hh else id

theorem IsMaximallyMonotone.isResolvent_eulerStep (hA : A.IsMaximallyMonotone) (hh : 0 < h) :
    A.IsResolvent h (hA.eulerStep h) := by
  simpa only [eulerStep, dite_eq_left hh] using hA.isResolvent_resolventMap hh

private theorem eulerStep_eq_id_of_nonpos (hA : A.IsMaximallyMonotone) (hh : h ≤ 0) :
    hA.eulerStep h = id := by
  simp only [IsMaximallyMonotone.eulerStep, dite_eq_right (not_lt.mpr hh)]

theorem IsMaximallyMonotone.lipschitzWith_one_eulerStep (hA : A.IsMaximallyMonotone) (h : ℝ) :
    LipschitzWith 1 (hA.eulerStep h) := by
  by_cases hh : 0 < h
  · exact ((hA.isResolvent_eulerStep hh).firmlyNonexpansive hA.1 hh.le).lipschitzWith_one
  · rw [eulerStep_eq_id_of_nonpos hA (le_of_not_gt hh)]
    exact LipschitzWith.id

variable (hA : A.IsMaximallyMonotone)

private theorem dist_iterate_eulerStep_le (h : ℝ) (n : ℕ) (x y : H) :
    dist ((hA.eulerStep h)^[n] x) ((hA.eulerStep h)^[n] y) ≤ dist x y := by
  simpa only [one_pow, NNReal.coe_one, one_mul] using
    ((hA.lipschitzWith_one_eulerStep h).iterate n).dist_le_mul x y

private noncomputable def meshSize (t : ℝ) (n : ℕ) : ℝ := t / ((n : ℝ) + 1)

private theorem mul_meshSize (t : ℝ) (n : ℕ) : (n + 1 : ℝ) * meshSize t n = t := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  dsimp only [meshSize]
  field_simp

private theorem tendsto_meshSize (t : ℝ) : Tendsto (meshSize t) atTop (𝓝 0) := by
  have he : meshSize t = fun n : ℕ ↦ t * (1 / ((n : ℝ) + 1)) := by
    ext n
    simp only [meshSize, div_eq_mul_inv, one_mul]
  rw [he]
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t

private theorem cauchySeq_euler_of_mem_domain {p : H} (hp : p ∈ A.domain) (t : ℝ) :
    CauchySeq (fun n : ℕ ↦ (hA.eulerStep (meshSize t n))^[n + 1] p) := by
  by_cases ht : 0 < t
  · obtain ⟨v, hv⟩ := hp
    have hpos (n : ℕ) : 0 < meshSize t n := div_pos ht (by positivity)
    have hmeshsq (n : ℕ) : ((n : ℝ) + 1) * meshSize t n ^ 2 = t * meshSize t n := by
      rw [pow_two, ← mul_assoc, mul_meshSize]
    refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
    have hsmall : Tendsto (fun n ↦ ‖v‖ ^ 2 * t * meshSize t n) atTop (𝓝 0) := by
      simpa only [mul_zero] using (tendsto_meshSize t).const_mul (‖v‖ ^ 2 * t)
    have hε' : 0 < ε ^ 2 / 2 := by positivity
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds hε'))
    refine ⟨N, fun i hi j hj ↦ ?_⟩
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    have hb := hA.1.kobayashiMeshComparison (hpos i) (hpos j)
      (hA.isResolvent_eulerStep (hpos i)) (hA.isResolvent_eulerStep (hpos j)) hv (i + 1) (j + 1)
    simp only [Nat.cast_add, Nat.cast_one, mul_meshSize, hmeshsq, sub_self, zero_pow two_ne_zero,
      zero_add] at hb
    exact hb.trans_lt (by linarith only [hN i hi, hN j hj])
  · have hnot (n : ℕ) : meshSize t n ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (le_of_not_gt ht) (by positivity)
    simp only [eulerStep_eq_id_of_nonpos hA (hnot _), iterate_id, id_eq]
    exact cauchySeq_const p

variable {p q : H}

private theorem cauchySeq_euler (hp : p ∈ closure A.domain) (t : ℝ) :
    CauchySeq (fun n : ℕ ↦ (hA.eulerStep (meshSize t n))^[n + 1] p) := by
  refine Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / 3) (by positivity)
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp (cauchySeq_euler_of_mem_domain hA hq t)
    (ε / 3) (by positivity)
  refine ⟨N, fun i hi j hj ↦ ?_⟩
  let f (n : ℕ) := (hA.eulerStep (meshSize t n))^[n + 1]
  change dist (f i p) (f j p) < ε
  have hd := dist_triangle4 (f i p) (f i q) (f j q) (f j p)
  have hl := dist_iterate_eulerStep_le hA (meshSize t i) (i + 1) p q
  have hr := dist_iterate_eulerStep_le hA (meshSize t j) (j + 1) q p
  rw [dist_comm q p] at hr
  exact hd.trans_lt (by linarith only [hl, hr, hN i hi j hj, hpq])

/-- The mild evolution at time t of a maximal-monotone operator. Its
exponential-formula characterization holds on the closure of the domain. -/
noncomputable def IsMaximallyMonotone.mildEvolution (t : ℝ) (p : H) : H :=
  limUnder atTop (fun n : ℕ ↦ (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] p)

/-- The nonlinear exponential formula, with strong convergence of the
implicit-Euler approximations, as in [brezis1973]. -/
@[main_result, cite brezis1973 "Contraction semigroups by implicit time discretization"
  (relation := exact)]
theorem IsMaximallyMonotone.nonlinearExponentialFormula
    (hp : p ∈ closure A.domain) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ (hA.eulerStep (t / ((n : ℝ) + 1)))^[n + 1] p)
      atTop (𝓝 (hA.mildEvolution t p)) :=
  (cauchySeq_euler hA hp t).tendsto_limUnder

theorem IsMaximallyMonotone.mildEvolution_zero (hp : p ∈ closure A.domain) :
    hA.mildEvolution 0 p = p := by
  have hu := hA.nonlinearExponentialFormula hp 0
  simp only [zero_div, eulerStep_eq_id_of_nonpos hA le_rfl, iterate_id, id_eq] at hu
  exact tendsto_nhds_unique hu tendsto_const_nhds

theorem IsMaximallyMonotone.dist_mildEvolution_le (hp : p ∈ closure A.domain)
    (hq : q ∈ closure A.domain) (t : ℝ) :
    dist (hA.mildEvolution t p) (hA.mildEvolution t q) ≤ dist p q := by
  have hlim := (hA.nonlinearExponentialFormula hp t).dist
    (hA.nonlinearExponentialFormula hq t)
  exact le_of_tendsto' hlim fun n ↦ dist_iterate_eulerStep_le hA (meshSize t n) (n + 1) p q

theorem IsMaximallyMonotone.mildEvolution_mem_closure_domain (hp : p ∈ closure A.domain)
    {t : ℝ} (ht : 0 ≤ t) : hA.mildEvolution t p ∈ closure A.domain := by
  rcases ht.eq_or_lt with rfl | ht
  · rwa [hA.mildEvolution_zero hp]
  · apply isClosed_closure.mem_of_tendsto (hA.nonlinearExponentialFormula hp t)
    apply Eventually.of_forall
    intro n
    rw [iterate_succ_apply']
    apply subset_closure
    have hpos : 0 < meshSize t n := div_pos ht (by positivity)
    exact ⟨_, (hA.isResolvent_eulerStep hpos).yosida_mem hpos.ne' _⟩

/-- The Kobayashi bound against the mild evolution also handles a mismatch
between the mesh's elapsed time and the target time. -/
theorem IsMaximallyMonotone.norm_iterate_eulerStep_sub_mildEvolution_sq_le {v : H} (hv : v ∈ A p)
    (hh : 0 < h) {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    ‖(hA.eulerStep h)^[m] p - hA.mildEvolution t p‖ ^ 2 ≤
      ‖v‖ ^ 2 * ((((m : ℝ) * h - t) ^ 2) + (m : ℝ) * h ^ 2) := by
  have hp : p ∈ closure A.domain := subset_closure (show p ∈ A.domain from ⟨v, hv⟩)
  rcases ht.eq_or_lt with rfl | ht
  · rw [hA.mildEvolution_zero hp, sub_zero]
    have hb := norm_iterate_resolvent_sub_le hA.1 hh (hA.isResolvent_eulerStep hh) hv m
    have hc := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr hb
    have hn : 0 ≤ ‖v‖ ^ 2 * ((m : ℝ) * h ^ 2) := by positivity
    nlinarith only [hc, hn]
  · have hpos (n : ℕ) : 0 < meshSize t n := div_pos ht (by positivity)
    have hconst : Tendsto (fun _ : ℕ ↦ (hA.eulerStep h)^[m] p) atTop
        (𝓝 ((hA.eulerStep h)^[m] p)) := tendsto_const_nhds
    have hlim := (hconst.sub (hA.nonlinearExponentialFormula hp t)).norm.pow 2
    have hR : Tendsto (fun n ↦ ‖v‖ ^ 2 * ((((m : ℝ) * h - t) ^ 2) +
        (m : ℝ) * h ^ 2 + t * meshSize t n)) atTop
        (𝓝 (‖v‖ ^ 2 * ((((m : ℝ) * h - t) ^ 2) + (m : ℝ) * h ^ 2))) := by
      have hbase : Tendsto (fun _ : ℕ ↦ ((m : ℝ) * h - t) ^ 2 + (m : ℝ) * h ^ 2) atTop
          (𝓝 (((m : ℝ) * h - t) ^ 2 + (m : ℝ) * h ^ 2)) := tendsto_const_nhds
      simpa only [mul_zero, add_zero] using
        (hbase.add ((tendsto_meshSize t).const_mul t)).const_mul (‖v‖ ^ 2)
    apply le_of_tendsto_of_tendsto' hlim hR
    intro n
    have hb := hA.1.kobayashiMeshComparison hh (hpos n) (hA.isResolvent_eulerStep hh)
      (hA.isResolvent_eulerStep (hpos n)) hv m (n + 1)
    have he : ((n : ℝ) + 1) * meshSize t n ^ 2 = t * meshSize t n := by
      rw [pow_two, ← mul_assoc, mul_meshSize]
    simp only [Nat.cast_add, Nat.cast_one, mul_meshSize, he] at hb
    change ‖(hA.eulerStep h)^[m] p - (hA.eulerStep (meshSize t n))^[n + 1] p‖ ^ 2 ≤ _
    exact hb

/-- Positive time steps tending to zero give the same mild evolution whenever
their total elapsed times converge to the prescribed time. -/
theorem IsMaximallyMonotone.tendsto_iterate_eulerStep_of_mesh
    (hp : p ∈ closure A.domain) {t : ℝ} (ht : 0 ≤ t) {s : ℕ → ℝ} {m : ℕ → ℕ}
    (hs : ∀ n, 0 < s n) (hs₀ : Tendsto s atTop (𝓝 0))
    (hm : Tendsto (fun n ↦ (m n : ℝ) * s n) atTop (𝓝 t)) :
    Tendsto (fun n ↦ (hA.eulerStep (s n))^[m n] p) atTop (𝓝 (hA.mildEvolution t p)) := by
  have hdom (q : H) (hq : q ∈ A.domain) :
      Tendsto (fun n ↦ (hA.eulerStep (s n))^[m n] q) atTop (𝓝 (hA.mildEvolution t q)) := by
    obtain ⟨v, hv⟩ := hq
    have hlim : Tendsto (fun n ↦ ‖v‖ ^ 2 * ((((m n : ℝ) * s n - t) ^ 2) +
        ((m n : ℝ) * s n) * s n)) atTop (𝓝 0) := by
      simpa only [sub_self, zero_pow two_ne_zero, mul_zero, add_zero] using
        (((hm.sub_const t).pow 2).add (hm.mul hs₀)).const_mul (‖v‖ ^ 2)
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    have he : 0 < ε ^ 2 := by positivity
    filter_upwards [hlim.eventually (gt_mem_nhds he)] with n hn
    rw [dist_eq_norm, ← sq_lt_sq₀ (norm_nonneg _) hε.le]
    have hbound := hA.norm_iterate_eulerStep_sub_mildEvolution_sq_le hv (hs n) ht (m n)
    exact hbound.trans_lt (by rwa [pow_two (s n), ← mul_assoc])
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / 3) (by positivity)
  have he : 0 < ε / 3 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp (hdom q hq) (ε / 3) he] with n hn
  let f := (hA.eulerStep (s n))^[m n]
  change dist (f p) (hA.mildEvolution t p) < ε
  have hbound := dist_triangle4 (f p) (f q) (hA.mildEvolution t q) (hA.mildEvolution t p)
  have hl := dist_iterate_eulerStep_le hA (s n) (m n) p q
  have hr := hA.dist_mildEvolution_le (subset_closure hq) hp t
  rw [dist_comm q p] at hr
  exact hbound.trans_lt (by linarith only [hn, hl, hr, hpq])

private theorem tendsto_floor_mul_meshSize {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (⌊t * ((n : ℝ) + 1)⌋₊ : ℝ) * meshSize 1 n) atTop (𝓝 t) := by
  let m (n : ℕ) := ⌊t * ((n : ℝ) + 1)⌋₊
  let E (n : ℕ) := t - (m n : ℝ) * meshSize 1 n
  have he (n : ℕ) : 0 ≤ E n ∧ E n ≤ meshSize 1 n := by
    have hmul : t * ((n : ℝ) + 1) * meshSize 1 n = t := by
      rw [mul_assoc, mul_meshSize, mul_one]
    have hpos : 0 < meshSize 1 n := by unfold meshSize; positivity
    have hl := mul_le_mul_of_nonneg_right
      (Nat.floor_le (show 0 ≤ t * ((n : ℝ) + 1) by positivity)) hpos.le
    have hu := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one (t * ((n : ℝ) + 1))) hpos
    rw [hmul] at hl hu
    exact ⟨sub_nonneg.mpr hl, by dsimp [E, m]; linarith only [hu]⟩
  have hlim : Tendsto E atTop (𝓝 0) := squeeze_zero (fun n ↦ (he n).1) (fun n ↦ (he n).2)
    (tendsto_meshSize 1)
  have h := (tendsto_const_nhds (x := t)).sub hlim
  have heq : (fun n ↦ t - E n) = fun n : ℕ ↦ (m n : ℝ) * meshSize 1 n := by
    ext n
    dsimp [E]
    ring
  simpa only [heq, sub_zero] using h

/-- The exponential formula generates a contraction semigroup on the closure
of the graph domain, as in [brezis1973]. -/
@[main_result, cite brezis1973 "Contraction semigroup generated by a maximal monotone graph"
  (relation := exact)]
theorem IsMaximallyMonotone.mildEvolution_add (hp : p ∈ closure A.domain) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    hA.mildEvolution (a + b) p = hA.mildEvolution a (hA.mildEvolution b p) := by
  let s := meshSize 1
  let i (n : ℕ) := ⌊a * ((n : ℝ) + 1)⌋₊
  let j (n : ℕ) := ⌊b * ((n : ℝ) + 1)⌋₊
  have hs (n : ℕ) : 0 < s n := div_pos one_pos (by positivity)
  have hi := tendsto_floor_mul_meshSize ha
  have hj := tendsto_floor_mul_meshSize hb
  have hpos := tendsto_meshSize 1
  have htime : Tendsto (fun n ↦ ((i n + j n : ℕ) : ℝ) * s n) atTop (𝓝 (a + b)) := by
    simpa only [Nat.cast_add, add_mul] using hi.add hj
  have hwhole := hA.tendsto_iterate_eulerStep_of_mesh hp (add_nonneg ha hb) hs hpos htime
  have hfirst := hA.tendsto_iterate_eulerStep_of_mesh (m := j) hp hb hs hpos hj
  have hsecond := hA.tendsto_iterate_eulerStep_of_mesh
    (m := i) (hA.mildEvolution_mem_closure_domain hp hb) ha hs hpos hi
  apply tendsto_nhds_unique hwhole
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  have hε' : 0 < ε / 2 := by positivity
  filter_upwards [Metric.tendsto_nhds.mp hfirst (ε / 2) hε',
    Metric.tendsto_nhds.mp hsecond (ε / 2) hε'] with n hn hn'
  rw [iterate_add_apply]
  have hD := dist_iterate_eulerStep_le hA (s n) (i n) ((hA.eulerStep (s n))^[j n] p)
    (hA.mildEvolution b p)
  exact (dist_triangle _ ((hA.eulerStep (s n))^[i n] (hA.mildEvolution b p)) _).trans_lt
    (by linarith only [hD, hn, hn'])

/-- Orbits from the graph domain have a time-Lipschitz bound in terms of any
initial graph value. -/
theorem IsMaximallyMonotone.dist_mildEvolution_le_mul {v : H} (hv : v ∈ A p)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (hA.mildEvolution a p) (hA.mildEvolution b p) ≤ (b - a) * ‖v‖ := by
  have hp := subset_closure (show p ∈ A.domain from ⟨v, hv⟩)
  have hd := hA.norm_iterate_eulerStep_sub_mildEvolution_sq_le hv one_pos (t := b - a)
    (sub_nonneg.mpr hab) 0
  simp only [iterate_zero_apply, Nat.cast_zero, zero_mul, zero_sub, neg_sq, add_zero] at hd
  have hstep : dist p (hA.mildEvolution (b - a) p) ≤ (b - a) * ‖v‖ := by
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity)]
    simpa only [mul_pow, mul_comm ((b - a) ^ 2)] using hd
  rw [← add_sub_cancel a b, hA.mildEvolution_add hp ha (sub_nonneg.mpr hab)]
  rw [add_sub_cancel_left]
  exact (hA.dist_mildEvolution_le hp
    (hA.mildEvolution_mem_closure_domain hp (sub_nonneg.mpr hab)) a).trans hstep

/-- Strong continuity of the semigroup on the closure of the graph domain. -/
theorem IsMaximallyMonotone.continuousOn_mildEvolution (hp : p ∈ closure A.domain) :
    ContinuousOn (fun t ↦ hA.mildEvolution t p) (Ici 0) := by
  intro t ht
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  obtain ⟨q, hq, hpq⟩ := Metric.mem_closure_iff.mp hp (ε / 3) (by positivity)
  have hqc := subset_closure hq
  obtain ⟨v, hv⟩ := hq
  let δ := ε / (3 * (‖v‖ + 1))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  refine ⟨δ, hδ, fun s hs hst ↦ ?_⟩
  have hl := hA.dist_mildEvolution_le hp hqc s
  have hr := hA.dist_mildEvolution_le hqc hp t
  rw [dist_comm q p] at hr
  have hm : dist (hA.mildEvolution s q) (hA.mildEvolution t q) ≤ dist s t * ‖v‖ := by
    rcases le_total s t with h | h
    · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr h), neg_sub]
      exact hA.dist_mildEvolution_le_mul hv hs h
    · rw [dist_comm (hA.mildEvolution s q), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr h)]
      exact hA.dist_mildEvolution_le_mul hv ht h
  have hb : dist s t * ‖v‖ < ε / 3 := by
    dsimp [δ] at hst
    rw [lt_div_iff₀ (by positivity)] at hst
    nlinarith only [hst, dist_nonneg (x := s) (y := t)]
  exact (dist_triangle4 _ (hA.mildEvolution s q) (hA.mildEvolution t q) _).trans_lt
    (by linarith only [hl, hr, hm, hb, hpq])

/-- A classical solution with continuous velocity agrees with the mild
evolution. The local implicit-Euler defect is bounded by the step length
times the modulus of continuity of the velocity. -/
theorem IsMaximallyMonotone.mildEvolution_eq_of_hasDerivWithinAt
    {x v : ℝ → H} (hv : ContinuousOn v (Ici 0))
    (hx : ∀ s, 0 ≤ s → v s ∈ A (x s) ∧ HasDerivWithinAt x (-v s) (Ici 0) s)
    {t : ℝ} (ht : 0 ≤ t) : hA.mildEvolution t (x 0) = x t := by
  have hp : x 0 ∈ closure A.domain := subset_closure ⟨v 0, (hx 0 le_rfl).1⟩
  rcases ht.eq_or_lt with rfl | ht
  · exact hA.mildEvolution_zero hp
  have hcont : UniformContinuousOn v (Icc 0 t) :=
    isCompact_Icc.uniformContinuousOn_of_continuous (hv.mono (fun _ hs ↦ hs.1))
  apply tendsto_nhds_unique (hA.nonlinearExponentialFormula hp t)
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  let η := ε / (t + 1)
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuousOn_iff.mp hcont η hη
  filter_upwards [(tendsto_meshSize t).eventually (gt_mem_nhds hδ)] with n hn
  let h := meshSize t n
  let J := hA.eulerStep h
  have hpos : 0 < h := div_pos ht (by positivity)
  have hmesh : ((n : ℝ) + 1) * h = t := mul_meshSize t n
  have htime {i : ℕ} (hi : i ≤ n + 1) : (i : ℝ) * h ∈ Icc 0 t := by
    refine ⟨by positivity, ?_⟩
    rw [← hmesh, ← Nat.cast_succ]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hpos.le
  have hlocal (i : ℕ) (hi : i + 1 ≤ n + 1) :
      dist (J (x ((i : ℝ) * h))) (x ((i + 1 : ℝ) * h)) ≤ η * h := by
    let a := (i : ℝ) * h
    let b := ((i : ℝ) + 1) * h
    have hab : b - a = h := by dsimp [a, b]; ring
    have hb : b ∈ Icc 0 t := by simpa only [b, Nat.cast_succ] using htime hi
    have ha := htime (show i ≤ n + 1 by omega)
    have hP : x b = J (x b + h • v b) := by
      exact hA.1.eq_of_mem_resolvent hpos.le ⟨v b, (hx b hb.1).1, rfl⟩
        (hA.isResolvent_eulerStep hpos _)
    let w (s : ℝ) := x s + s • v b
    have hw (s : ℝ) (hs : s ∈ Icc a b) :
        HasDerivWithinAt w (-v s + v b) (Icc a b) s := by
      have hlin := (hasDerivAt_id' s).smul_const (v b)
      have hh := (hx s (ha.1.trans hs.1)).2.add hlin.hasDerivWithinAt
      have heq : w = x + (fun y : ℝ ↦ y • v b) := by
        funext y
        change x y + y • v b = _
        exact (Pi.add_apply x (fun r : ℝ ↦ r • v b) y).symm
      rw [heq]
      simpa only [one_smul, id_eq] using hh.mono (fun _ hs ↦ ha.1.trans hs.1)
    have hlim (s : ℝ) (hs : s ∈ Ico a b) : ‖-v s + v b‖ ≤ η := by
      have hnear : dist b s < δ := by
        rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.2.le)]
        exact (sub_le_sub_left hs.1 b).trans_lt (by rwa [hab])
      have hh := hmod b hb s ⟨ha.1.trans hs.1, hs.2.le.trans hb.2⟩ hnear
      rw [dist_eq_norm, sub_eq_neg_add] at hh
      simpa only [add_comm] using hh.le
    have hwbound := norm_image_sub_le_of_norm_deriv_le_segment' hw hlim b
      (right_mem_Icc.mpr (sub_nonneg.mp (hab.trans_ge hpos.le)))
    have hwEq : w b - w a = x b + h • v b - x a := by
      dsimp [w]
      rw [← hab]
      module
    rw [hwEq, hab, norm_sub_rev] at hwbound
    calc
      _ = dist (J (x a)) (J (x b + h • v b)) := congrArg (dist _) hP
      _ ≤ dist (x a) (x b + h • v b) := by
        simpa only [J, NNReal.coe_one, one_mul] using
          (hA.lipschitzWith_one_eulerStep h).dist_le_mul (x a) (x b + h • v b)
      _ ≤ η * h := by rwa [dist_eq_norm]
  have hglobal (i : ℕ) (hi : i ≤ n + 1) :
      dist (J^[i] (x 0)) (x ((i : ℝ) * h)) ≤ (i : ℝ) * (η * h) := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [iterate_succ_apply', Nat.cast_succ]
      have htri := dist_triangle (J (J^[i] (x 0))) (J (x ((i : ℝ) * h))) (x (((i : ℝ) + 1) * h))
      have hnon := dist_iterate_eulerStep_le hA h 1 (J^[i] (x 0)) (x ((i : ℝ) * h))
      simp only [iterate_one] at hnon
      linarith only [htri, hnon, hlocal i hi, ih (by omega)]
  have hbound := hglobal (n + 1) le_rfl
  change dist (J^[n + 1] (x 0)) (x t) < ε
  simp only [Nat.cast_add, Nat.cast_one, hmesh] at hbound
  have heq : ((n : ℝ) + 1) * (η * h) = η * t := by
    rw [show ((n : ℝ) + 1) * (η * h) = η * (((n : ℝ) + 1) * h) by ring, hmesh]
  rw [heq] at hbound
  apply hbound.trans_lt
  dsimp [η]
  rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
  nlinarith only [hε]

end OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMaximallyMonotone.tendsto_iterate_resolvent_to_mildEvolution :=
  OptimizationDynamics.SetValuedOperator.IsMaximallyMonotone.nonlinearExponentialFormula

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMonotone.norm_iterate_resolvent_sub_sq_le :=
  OptimizationDynamics.SetValuedOperator.IsMonotone.kobayashiMeshComparison

end OptimizationDynamics
