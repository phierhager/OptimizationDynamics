/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.MonotoneFlow.ImplicitEuler
import Mathlib.Analysis.InnerProductSpace.Calculus
import OptimizationDynamics.Foundations.Analysis.Calculus.HilbertRademacher
public import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Sequences.TimeMesh

/-!
# Integral solutions of maximal-monotone evolutions

A graph test `v ∈ A z` bounds the change of squared distance to `z`. The
implicit-Euler construction satisfies this integral inequality on the
closure of the domain. At times of differentiability, maximality identifies
the derivative with a negative graph value.
-/

@[expose] public section

open Set Filter Function Topology MeasureTheory
open scoped InnerProductSpace

namespace OptimizationDynamics.SetValuedOperator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {A : SetValuedOperator H}

/-- The Hilbert-space integral solution inequality, tested against every
point of the graph. -/
def IsMonotoneIntegralSolution (A : SetValuedOperator H) (u : ℝ → H) : Prop :=
  ContinuousOn u (Ici 0) ∧
    ∀ ⦃a b : ℝ⦄, 0 ≤ a → a ≤ b → ∀ ⦃z v : H⦄, v ∈ A z →
      (‖u b - z‖ ^ 2 - ‖u a - z‖ ^ 2) / 2 ≤ ∫ s in a..b, -⟪v, u s - z⟫_ℝ

private theorem resolvent_test_inequality {J : H → H} {h : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent h J) (hh : 0 < h) {z v : H} (hv : v ∈ A z)
    (x : H) :
    (‖J x - z‖ ^ 2 - ‖x - z‖ ^ 2) / 2 ≤ h * (-⟪v, J x - z⟫_ℝ) := by
  have hm := hA (hJ.yosida_mem hh.ne' x) hv
  change 0 ≤ ⟪h⁻¹ • (x - J x) - v, J x - z⟫_ℝ at hm
  rw [inner_sub_left, real_inner_smul_left] at hm
  have hscaled := mul_nonneg hh.le hm
  rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hh.ne', one_mul] at hscaled
  have hnorm : ‖x - z‖ ^ 2 = ‖x - J x‖ ^ 2 + 2 * ⟪x - J x, J x - z⟫_ℝ + ‖J x - z‖ ^ 2 := by
    conv_lhs => rw [show x - z = (x - J x) + (J x - z) by abel, norm_add_sq_real]
  linarith only [hnorm, hscaled, sq_nonneg ‖x - J x‖]

variable [CompleteSpace H] (hA : A.IsMaximallyMonotone) {p : H}

/-- A trajectory from a point in the graph domain is Lipschitz in time with
constant bounded by the norm of any graph value at the start. -/
theorem IsMaximallyMonotone.lipschitzOnWith_mildEvolution {w : H} (hw : w ∈ A p) :
    LipschitzOnWith ‖w‖₊ (fun t ↦ hA.mildEvolution t p) (Ici 0) := by
  apply LipschitzOnWith.of_dist_le_mul
  intro a ha b hb
  change dist (hA.mildEvolution a p) (hA.mildEvolution b p) ≤ ‖w‖ * dist a b
  rcases le_total a b with hab | hba
  · rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub, mul_comm]
    exact hA.dist_mildEvolution_le_mul hw ha hab
  · rw [dist_comm (hA.mildEvolution a p), Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hba),
      mul_comm]
    exact hA.dist_mildEvolution_le_mul hw hb hba

/-- Trajectories starting in the graph domain are absolutely continuous on
every bounded nonnegative time interval. -/
theorem IsMaximallyMonotone.absolutelyContinuousOnInterval_mildEvolution
    (hp : p ∈ A.domain) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    AbsolutelyContinuousOnInterval (fun t ↦ hA.mildEvolution t p) a b := by
  obtain ⟨w, hw⟩ := hp
  exact ((hA.lipschitzOnWith_mildEvolution hw).mono
    (fun _ ht ↦ (le_min ha hb).trans ht.1)).absolutelyContinuousOnInterval

private theorem integral_of_mem_domain {w : H} (hw : w ∈ A p) {a b : ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) {z v : H} (hv : v ∈ A z) :
    (‖hA.mildEvolution b p - z‖ ^ 2 - ‖hA.mildEvolution a p - z‖ ^ 2) / 2 ≤
      ∫ s in a..b, -⟪v, hA.mildEvolution s p - z⟫_ℝ := by
  rcases (ha.trans hab).eq_or_lt with rfl | hb
  · have ea : a = 0 := le_antisymm hab ha
    subst a
    simp
  let U (t : ℝ) := hA.mildEvolution t p
  let h := uniformTimeStep b
  let t (n j : ℕ) := (j : ℝ) * h n
  let q (n j : ℕ) := (hA.eulerStep (h n))^[j] p
  let V (n j : ℕ) := ‖q n j - z‖ ^ 2 / 2
  let g (s : ℝ) := -⟪v, U s - z⟫_ℝ
  let D (n : ℕ) := ‖w‖ * (Real.sqrt (b * h n) + h n)
  have hpos (n : ℕ) : 0 < h n := uniformTimeStep_pos hb n
  have htend (n : ℕ) : t n (n + 1) = b := by
    simp only [t, h, Nat.cast_add, Nat.cast_one, mul_uniformTimeStep]
  have htime (n j : ℕ) (hj : j ≤ n + 1) : t n j ∈ Icc 0 b :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (hpos _).le, (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr hj) (hpos n).le).trans_eq (htend n)⟩
  have hU := hA.lipschitzOnWith_mildEvolution hw
  have hDlim : Tendsto D atTop (𝓝 0) := by
    have ht := tendsto_uniformTimeStep b
    simpa only [D, h, mul_zero, Real.sqrt_zero, zero_add] using
      (((ht.const_mul b).sqrt).add ht).const_mul ‖w‖
  have hdistq (n j : ℕ) (hj : j ≤ n + 1) :
      dist (q n j) (U (t n j)) ≤ ‖w‖ * Real.sqrt (b * h n) := by
    have hh := hA.norm_iterate_eulerStep_sub_mildEvolution_sq_le hw (hpos n)
      (htime n j hj).1 j
    change ‖q n j - U (t n j)‖ ^ 2 ≤ ‖w‖ ^ 2 * ((t n j - t n j) ^ 2 + (j : ℝ) * h n ^ 2) at hh
    simp only [sub_self, zero_pow two_ne_zero, zero_add] at hh
    rw [dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
      Real.sq_sqrt (mul_nonneg hb.le (hpos n).le)]
    exact hh.trans (mul_le_mul_of_nonneg_left
      (by rw [pow_two, ← mul_assoc]; exact mul_le_mul_of_nonneg_right (htime n j hj).2 (hpos n).le)
      (sq_nonneg _))
  have hg : ContinuousOn g (Ici 0) :=
    (continuousOn_const.inner (hU.continuousOn.sub continuousOn_const)).neg
  have hA' : Tendsto (fun n ↦ q n ⌊a / h n⌋₊) atTop (𝓝 (U a)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hDlim
    let j := ⌊a / h n⌋₊
    have hj := floor_div_uniformTimeStep_le hb hab n
    have htj : t n j ≤ a := cast_floor_div_mul_le (hpos n) ha
    have hlag : dist (t n j) a ≤ h n := by
      rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr htj), neg_sub]
      exact (sub_cast_floor_div_mul_lt (t := a) (hpos n)).le
    have hh := (hU.dist_le_mul (t n j) (htime n j hj).1 a ha).trans
      (mul_le_mul_of_nonneg_left hlag (norm_nonneg w))
    change dist (q n j) (U a) ≤ D n
    change dist (U (t n j)) (U a) ≤ ‖w‖ * h n at hh
    exact (dist_triangle _ (U (t n j)) _).trans
      (by dsimp only [D]; linarith only [hdistq n j hj, hh])
  have hp : p ∈ closure A.domain := subset_closure ⟨w, hw⟩
  have hB : Tendsto (fun n ↦ q n (n + 1)) atTop (𝓝 (U b)) :=
    hA.nonlinearExponentialFormula hp b
  let err (n : ℕ) := ‖v‖ * D n
  have hErr : Tendsto err atTop (𝓝 0) := by
    simpa only [err, mul_zero] using hDlim.const_mul ‖v‖
  have hcell (n j : ℕ) (hj : j < n + 1) :
      V n (j + 1) - V n j ≤ (∫ s in t n j..t n (j + 1), g s) + h n * err n := by
    have hj' : j + 1 ≤ n + 1 := Nat.succ_le_of_lt hj
    have ht : t n (j + 1) = t n j + h n := by
      dsimp only [t]
      rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hle : t n j ≤ t n (j + 1) := by rw [ht]; exact le_add_of_nonneg_right (hpos n).le
    let c := -⟪v, q n (j + 1) - z⟫_ℝ
    have hV : V n (j + 1) - V n j ≤ h n * c := by
      have hh := resolvent_test_inequality hA.1 (hA.isResolvent_eulerStep (hpos n))
        (hpos n) hv (q n j)
      simpa only [q, V, c, iterate_succ_apply', ← sub_div] using hh
    have hcompar (s : ℝ) (hsc : s ∈ Icc (t n j) (t n (j + 1))) : c ≤ g s + err n := by
      have hs' : 0 ≤ s := (htime n j hj.le).1.trans hsc.1
      have hlag : dist s (t n (j + 1)) ≤ h n := by
        rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hsc.2), neg_sub, ht]
        linarith only [hsc.1]
      have hnear : dist (U s) (q n (j + 1)) ≤ D n := by
        have hh := hdistq n (j + 1) hj'
        rw [dist_comm] at hh
        have hh' := (hU.dist_le_mul s hs' (t n (j + 1)) (htime n _ hj').1).trans
          (mul_le_mul_of_nonneg_left hlag (norm_nonneg w))
        change dist (U s) (U (t n (j + 1))) ≤ ‖w‖ * h n at hh'
        exact (dist_triangle _ (U (t n (j + 1))) _).trans
          (by dsimp only [D]; linarith only [hh, hh'])
      have heq : c - g s = ⟪v, U s - q n (j + 1)⟫_ℝ := by
        dsimp only [c, g]
        simp only [inner_sub_right]
        ring
      rw [← sub_le_iff_le_add', heq]
      exact (real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (by rwa [dist_eq_norm] at hnear) (norm_nonneg _))
    have hint : IntervalIntegrable g volume (t n j) (t n (j + 1)) :=
      (hg.mono (fun _ hs ↦ (htime n j hj.le).1.trans hs.1)).intervalIntegrable_of_Icc hle
    have hc := intervalIntegral.integral_mono_on hle intervalIntegrable_const
      (hint.add (intervalIntegrable_const (c := err n))) hcompar
    rw [intervalIntegral.integral_add hint intervalIntegrable_const,
      intervalIntegral.integral_const, intervalIntegral.integral_const, ht, add_sub_cancel_left,
      smul_eq_mul, smul_eq_mul] at hc
    exact hV.trans (by rwa [ht])
  have hvA := ((hA'.sub_const z).norm.pow 2).div_const 2
  have hvB := ((hB.sub_const z).norm.pow 2).div_const 2
  have hh := sub_le_intervalIntegral_of_mesh ha hab hb
    (hg.mono (fun _ hs ↦ hs.1)) (V := V) (e := err) hvA hvB hErr
    (fun n j hj ↦ by simpa only [t, h, Nat.cast_add, Nat.cast_one] using hcell n j hj)
  simpa only [g, ← sub_div] using hh

/-- The maximal-monotone exponential formula gives a Hilbert-space integral
solution from every point in the closure of the domain. This is the
graph-tested form of the maximal-monotone evolution of [brezis1973]. -/
@[main_result, cite brezis1973 "Integral formulation of the maximal-monotone evolution"
  (relation := exact)]
theorem IsMaximallyMonotone.mildEvolution_isIntegralSolution (hp : p ∈ closure A.domain) :
    IsMonotoneIntegralSolution A (fun t ↦ hA.mildEvolution t p) := by
  refine ⟨hA.continuousOn_mildEvolution hp, fun {a b} ha hab {z v} hv ↦ ?_⟩
  have hseq (n : ℕ) : ∃ q ∈ A.domain, dist p q < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.mp hp _ (by positivity)
  choose q hq hdist using hseq
  have hlim : Tendsto (fun n ↦ dist (q n) p) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  let U (t : ℝ) := hA.mildEvolution t p
  let Uq (n : ℕ) (t : ℝ) := hA.mildEvolution t (q n)
  let g (t : ℝ) := -⟪v, U t - z⟫_ℝ
  have hclose (n : ℕ) (t : ℝ) : dist (Uq n t) (U t) ≤ dist (q n) p :=
    hA.dist_mildEvolution_le (subset_closure (hq n)) hp t
  have hUq (t : ℝ) : Tendsto (fun n ↦ Uq n t) atTop (𝓝 (U t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ hclose n t) hlim
  have hg : ContinuousOn g (Icc a b) := ((continuousOn_const.inner
    ((hA.continuousOn_mildEvolution hp).sub continuousOn_const)).neg).mono
      (fun _ hs ↦ ha.trans hs.1)
  have hI : IntervalIntegrable g volume a b := hg.intervalIntegrable_of_Icc hab
  have hV := ((((hUq b).sub_const z).norm.pow 2).sub
    (((hUq a).sub_const z).norm.pow 2)).div_const 2
  have hR : Tendsto (fun n ↦ (∫ t in a..b, g t) + (b - a) * (‖v‖ * dist (q n) p))
      atTop (𝓝 (∫ t in a..b, g t)) := by
    simpa only [mul_zero, add_zero] using
      ((hlim.const_mul ‖v‖).const_mul (b - a)).const_add (∫ t in a..b, g t)
  apply le_of_tendsto_of_tendsto' hV hR
  intro n
  obtain ⟨w, hw⟩ := hq n
  have hstep := integral_of_mem_domain hA hw ha hab hv
  refine hstep.trans ?_
  have hI' : IntervalIntegrable (fun t ↦ -⟪v, Uq n t - z⟫_ℝ) volume a b :=
    (((continuousOn_const.inner ((hA.continuousOn_mildEvolution (subset_closure (hq n))).sub
      continuousOn_const)).neg).mono (fun _ ht ↦ ha.trans ht.1)).intervalIntegrable_of_Icc hab
  have hbound := intervalIntegral.integral_mono_on hab hI'
    (hI.add (intervalIntegrable_const (c := ‖v‖ * dist (q n) p))) (fun t _ ↦ ?_)
  · rwa [intervalIntegral.integral_add hI intervalIntegrable_const, intervalIntegral.integral_const,
      smul_eq_mul] at hbound
  · have heq : -⟪v, Uq n t - z⟫_ℝ - g t = ⟪v, U t - Uq n t⟫_ℝ := by
      simp only [g, inner_sub_right]
      ring
    rw [← sub_le_iff_le_add', heq]
    exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      (by rw [← norm_sub_rev, ← dist_eq_norm]; exact hclose n t) (norm_nonneg _))

private theorem IsMonotoneIntegralSolution.dist_mildEvolution_le_of_mem_domain
    {u : ℝ → H} (hu : IsMonotoneIntegralSolution A u) (hA : A.IsMaximallyMonotone)
    {w : H} (hw : w ∈ A p) {b : ℝ} (hb : 0 ≤ b) :
    dist (u b) (hA.mildEvolution b p) ≤ dist (u 0) p := by
  have hp : p ∈ closure A.domain := subset_closure ⟨w, hw⟩
  rcases hb.eq_or_lt with rfl | hb
  · rw [hA.mildEvolution_zero hp]
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  have hε (ε : ℝ) (hε : 0 < ε) :
      ‖u b - hA.mildEvolution b p‖ ^ 2 ≤ ‖u 0 - p‖ ^ 2 + 2 * b * ‖w‖ * ε := by
    have hcont : ContinuousOn u (Icc 0 b) := hu.1.mono fun _ ht ↦ ht.1
    obtain ⟨δ, hδ, huc⟩ := Metric.uniformContinuousOn_iff.mp
      (isCompact_Icc.uniformContinuousOn_of_continuous hcont) ε hε
    let h := uniformTimeStep b
    let t (n j : ℕ) := (j : ℝ) * h n
    let J (n : ℕ) := hA.eulerStep (h n)
    let q (n j : ℕ) := (J n)^[j] p
    have hpos (n : ℕ) : 0 < h n := uniformTimeStep_pos hb n
    have hres (n : ℕ) := hA.isResolvent_eulerStep (hpos n)
    have hend (n : ℕ) : t n (n + 1) = b := by
      simp only [t, h, Nat.cast_add, Nat.cast_one, mul_uniformTimeStep]
    have htime (n j : ℕ) (hj : j ≤ n + 1) : t n j ∈ Icc 0 b :=
      ⟨mul_nonneg (Nat.cast_nonneg _) (hpos n).le, (mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr hj) (hpos n).le).trans_eq (hend n)⟩
    have hsucc (n j : ℕ) : t n (j + 1) = t n j + h n := by
      simp only [t, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hq (n j : ℕ) : q n (j + 1) = J n (q n j) := by
      simp only [q, iterate_succ_apply']
    have hJump (n j : ℕ) : ‖q n j - q n (j + 1)‖ ≤ h n * ‖w‖ := by
      have hnon : FirmlyNonexpansive (J n) := (hres n).firmlyNonexpansive hA.1 (hpos n).le
      induction j with
      | zero =>
        have hj : J n (p + h n • w) = p :=
          hA.1.eq_of_mem_resolvent (hpos n).le (hres n _) ⟨w, hw, rfl⟩
        have hbound := hnon.norm_sub_le (p + h n • w) p
        rw [hj, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hpos n).le] at hbound
        exact hbound
      | succ j ih =>
        simpa only [← hq] using (hnon.norm_sub_le (q n j) (q n (j + 1))).trans ih
    have hstep (n : ℕ) (hn : h n < δ) (j : ℕ) (hj : j < n + 1) :
        (‖u (t n (j + 1)) - q n (j + 1)‖ ^ 2 - ‖u (t n j) - q n j‖ ^ 2) / 2 ≤
          h n * ‖w‖ * ε := by
      let v := (h n)⁻¹ • (q n j - q n (j + 1))
      have hv : v ∈ A (q n (j + 1)) := by
        simpa only [v, hq, J, yosida] using (hres n).yosida_mem (hpos n).ne' (q n j)
      have hv' : ‖v‖ ≤ ‖w‖ := by
        dsimp only [v]
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le), ← div_eq_inv_mul]
        exact (div_le_iff₀ (hpos n)).mpr (by simpa only [mul_comm] using hJump n j)
      have hshift : h n • v = q n j - q n (j + 1) := by
        simp only [v, smul_smul, mul_inv_cancel₀ (hpos n).ne', one_smul]
      have hle : t n j ≤ t n (j + 1) := by
        rw [hsucc]
        exact le_add_of_nonneg_right (hpos n).le
      have hh := hu.2 (htime n j hj.le).1 hle hv
      let g (s : ℝ) := -⟪v, u s - q n (j + 1)⟫_ℝ
      let c := g (t n j) + ‖v‖ * ε
      have hg : IntervalIntegrable g volume (t n j) (t n (j + 1)) :=
        ((continuousOn_const.inner (hu.1.sub continuousOn_const)).neg.mono
          (fun _ hs ↦ (htime n j hj.le).1.trans hs.1)).intervalIntegrable_of_Icc hle
      have hbound := intervalIntegral.integral_mono_on hle hg
        (intervalIntegrable_const (c := c)) (fun s hs ↦ ?_)
      · rw [intervalIntegral.integral_const, hsucc, add_sub_cancel_left, smul_eq_mul] at hbound
        have he : u (t n j) - q n j = (u (t n j) - q n (j + 1)) - h n • v := by
          rw [hshift]
          abel
        rw [he, norm_sub_sq_real (u (t n j) - q n (j + 1)) (h n • v), real_inner_smul_right,
          real_inner_comm v (u (t n j) - q n (j + 1))]
        rw [← hsucc] at hbound
        dsimp only [c, g] at hbound
        nlinarith only [hh, hbound, sq_nonneg ‖h n • v‖,
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv' (hpos n).le) hε.le]
      · have htj := htime n j hj.le
        have hs' := Icc_subset_Icc htj.1 (htime n (j + 1) hj).2 hs
        have hd : dist (t n j) s < δ := by
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs.1), neg_sub]
          have hlast := hs.2
          rw [hsucc] at hlast
          linarith only [hlast, hn]
        have he : g s - g (t n j) = ⟪v, u (t n j) - u s⟫_ℝ := by
          simp only [g, inner_sub_right]
          ring
        dsimp only [c]
        rw [← sub_le_iff_le_add', he]
        exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
          (by rw [← dist_eq_norm]; exact (huc _ htj _ hs' hd).le) (norm_nonneg _))
    have hlim : Tendsto (fun n ↦ q n (n + 1)) atTop (𝓝 (hA.mildEvolution b p)) :=
      hA.nonlinearExponentialFormula hp b
    refine le_of_tendsto (((tendsto_const_nhds.sub hlim).norm).pow 2) ?_
    filter_upwards [(tendsto_uniformTimeStep b).eventually_lt_const hδ] with n hn
    have hsum (j : ℕ) (hj : j ≤ n + 1) :
        ‖u (t n j) - q n j‖ ^ 2 ≤ ‖u 0 - p‖ ^ 2 + 2 * t n j * ‖w‖ * ε := by
      induction j with
      | zero => simp [q, t]
      | succ j ih =>
        have hk := hstep n hn j hj
        nlinarith only [hk, ih (Nat.le_of_succ_le hj),
          congrArg (fun z ↦ 2 * z * ‖w‖ * ε) (hsucc n j)]
    simpa only [hend] using hsum (n + 1) le_rfl
  have hlim : Tendsto (fun n ↦ ‖u 0 - p‖ ^ 2 + 2 * b * ‖w‖ * uniformTimeStep 1 n)
      atTop (𝓝 (‖u 0 - p‖ ^ 2)) := by
    simpa only [mul_zero, add_zero] using
      ((tendsto_uniformTimeStep 1).const_mul (2 * b * ‖w‖)).const_add (‖u 0 - p‖ ^ 2)
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hlim
    (fun n ↦ hε (uniformTimeStep 1 n) (uniformTimeStep_pos one_pos n))

/-- An integral solution stays within its initial separation from the
maximal-monotone semigroup. This comparison extends the uniqueness statement
for graph-tested integral solutions in [brezis1973] to the closure of the domain. -/
@[main_result, cite brezis1973 "Uniqueness for integral solutions" (relation := exact)]
theorem IsMonotoneIntegralSolution.mildEvolution_distance_bound
    {u : ℝ → H} (hu : IsMonotoneIntegralSolution A u) (hA : A.IsMaximallyMonotone)
    (hp : p ∈ closure A.domain) {t : ℝ} (ht : 0 ≤ t) :
    dist (u t) (hA.mildEvolution t p) ≤ dist (u 0) p := by
  have hseq (n : ℕ) : ∃ q ∈ A.domain, dist p q < 1 / ((n : ℝ) + 1) :=
    Metric.mem_closure_iff.mp hp _ (by positivity)
  choose q hq hdist using hseq
  have hq' : Tendsto q atTop (𝓝 p) := by
    rw [tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ (dist_comm _ _).trans_le (hdist n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hU : Tendsto (fun n ↦ hA.mildEvolution t (q n)) atTop (𝓝 (hA.mildEvolution t p)) := by
    rw [tendsto_iff_dist_tendsto_zero] at hq' ⊢
    exact squeeze_zero (fun _ ↦ dist_nonneg)
      (fun n ↦ hA.dist_mildEvolution_le (subset_closure (hq n)) hp t) hq'
  apply le_of_tendsto_of_tendsto' (tendsto_const_nhds.dist hU) (tendsto_const_nhds.dist hq')
  intro n
  obtain ⟨w, hw⟩ := hq n
  exact hu.dist_mildEvolution_le_of_mem_domain hA hw ht

/-- The semigroup is the unique integral solution with its initial value
on the nonnegative time axis. -/
theorem IsMonotoneIntegralSolution.eq_mildEvolution
    {u : ℝ → H} (hu : IsMonotoneIntegralSolution A u) (hA : A.IsMaximallyMonotone)
    (hu₀ : u 0 ∈ closure A.domain) {t : ℝ} (ht : 0 ≤ t) :
    u t = hA.mildEvolution t (u 0) := by
  have hh := hu.mildEvolution_distance_bound hA hu₀ ht
  rwa [dist_self, dist_le_zero] at hh

omit [CompleteSpace H] in
/-- The integral inequality identifies the velocity at each differentiability
time, by testing the negative velocity for membership in the maximal graph. -/
theorem IsMonotoneIntegralSolution.neg_mem_of_hasDerivAt {u : ℝ → H}
    (hu : IsMonotoneIntegralSolution A u) (hA : A.IsMaximallyMonotone) {t : ℝ} (ht : 0 < t) {d : H}
    (hd : HasDerivAt u d t) : -d ∈ A (u t) := by
  apply hA.mem_of_related
  intro z v hv
  let g (s : ℝ) := -⟪v, u s - z⟫_ℝ
  let Q (s : ℝ) := ‖u s - z‖ ^ 2 / 2 - ∫ r in t..s, g r
  have hg : ContinuousOn g (Ioi 0) :=
    (continuousOn_const.inner ((hu.1.mono Ioi_subset_Ici_self).sub continuousOn_const)).neg
  have hi := intervalIntegral.integral_hasDerivAt_right (a := t) (b := t)
    IntervalIntegrable.refl (hg.stronglyMeasurableAtFilter isOpen_Ioi t ht)
    ((hg t ht).continuousAt (Ioi_mem_nhds ht))
  have he : HasDerivAt (fun s ↦ ‖u s - z‖ ^ 2 / 2) ⟪d, u t - z⟫_ℝ t := by
    simpa [real_inner_comm d (u t - z)] using (hd.sub_const z).norm_sq.div_const 2
  have hQ : HasDerivAt Q (⟪d, u t - z⟫_ℝ - g t) t := he.sub hi
  have hnonpos : ⟪d, u t - z⟫_ℝ - g t ≤ 0 := by
    refine le_of_tendsto hQ.tendsto_slope_zero_right ?_
    filter_upwards [self_mem_nhdsWithin] with r hr
    have hr' : 0 < r := hr
    have h := hu.2 ht.le (le_add_of_nonneg_right hr'.le) hv
    simp only [Q, intervalIntegral.integral_same, sub_zero, smul_eq_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hr'.le) (by linarith only [h])
  rw [inner_sub_left, inner_neg_left]
  dsimp only [g] at hnonpos
  linarith only [hnonpos]

/-- **Strong maximal-monotone evolution on arbitrary real Hilbert spaces.** The actual
implicit-Euler semigroup from a graph-domain point has a native derivative in the negative
graph almost everywhere, as in [brezis1973]. Hilbert-valued differentiation is derived from
constructed integral velocities and weak L² compactness, without finite dimension. -/
@[main_result, cite brezis1973 "Strong solutions from the graph domain" (relation := exact)]
theorem IsMaximallyMonotone.mildEvolution_hilbert_strong_equation
    (hp : p ∈ A.domain) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∃ d : H,
      HasDerivAt (fun s ↦ hA.mildEvolution s p) d t ∧ -d ∈ A (hA.mildEvolution t p) := by
  obtain ⟨w, hw⟩ := hp
  have hu := hA.mildEvolution_isIntegralSolution (subset_closure ⟨w, hw⟩)
  filter_upwards [(hA.lipschitzOnWith_mildEvolution hw).ae_hasDerivAt_hilbert_Ioi,
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with t hd ht
  exact ⟨_, hd, hu.neg_mem_of_hasDerivAt hA ht hd⟩

/-- In finite dimensions the maximal-monotone semigroup from a domain point
solves `u' + A u ∋ 0` almost everywhere. Together with absolute continuity
this gives the strong evolution of [brezis1973] in finite dimensions. -/
@[main_result, cite brezis1973 "Strong solutions from the graph domain" (relation := specializes)]
theorem IsMaximallyMonotone.mildEvolution_isStrongSolution_ae [FiniteDimensional ℝ H]
    (hp : p ∈ A.domain) :
    ∀ᵐ t : ℝ ∂volume.restrict (Ioi 0), ∃ d : H,
      HasDerivAt (fun s ↦ hA.mildEvolution s p) d t ∧ -d ∈ A (hA.mildEvolution t p) := by
  obtain ⟨w, hw⟩ := hp
  have hu := hA.mildEvolution_isIntegralSolution (subset_closure ⟨w, hw⟩)
  have hLip := (hA.lipschitzOnWith_mildEvolution hw).mono Ioi_subset_Ici_self
  filter_upwards [hLip.ae_differentiableWithinAt_real measurableSet_Ioi,
    ae_restrict_mem (μ := volume) measurableSet_Ioi] with t hd ht
  have hd' := (hd.differentiableAt (isOpen_Ioi.mem_nhds ht)).hasDerivAt
  exact ⟨_, hd', hu.neg_mem_of_hasDerivAt hA ht hd'⟩

end OptimizationDynamics.SetValuedOperator

namespace OptimizationDynamics

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMaximallyMonotone.isMonotoneIntegralSolution_mildEvolution :=
  SetValuedOperator.IsMaximallyMonotone.mildEvolution_isIntegralSolution

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMaximallyMonotone.ae_hasDerivAt_mildEvolution_and_neg_mem :=
  SetValuedOperator.IsMaximallyMonotone.mildEvolution_isStrongSolution_ae

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMonotoneIntegralSolution.dist_mildEvolution_le :=
  OptimizationDynamics.SetValuedOperator.IsMonotoneIntegralSolution.mildEvolution_distance_bound

@[deprecated (since := "2026-12-13")]
alias SetValuedOperator.IsMonotoneIntegralSolution.mildEvolution_distanceBound :=
  OptimizationDynamics.SetValuedOperator.IsMonotoneIntegralSolution.mildEvolution_distance_bound

end OptimizationDynamics
