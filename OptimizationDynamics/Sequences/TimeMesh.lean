/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Integrating estimates on a uniform time mesh

An inequality on each cell with a uniform vanishing error can be added over
the cells and passed to the limit at any pair of physical times.
-/

public section

open Set Filter Topology MeasureTheory

namespace OptimizationDynamics

/-- Step length on the mesh of `n + 1` cells over time `t`. -/
@[expose] noncomputable def uniformTimeStep (t : ℝ) (n : ℕ) : ℝ := t / ((n : ℝ) + 1)

theorem uniformTimeStep_pos {t : ℝ} (ht : 0 < t) (n : ℕ) : 0 < uniformTimeStep t n :=
  div_pos ht (by positivity)

theorem mul_uniformTimeStep (t : ℝ) (n : ℕ) : ((n : ℝ) + 1) * uniformTimeStep t n = t := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  dsimp only [uniformTimeStep]
  field_simp

theorem tendsto_uniformTimeStep (t : ℝ) : Tendsto (uniformTimeStep t) atTop (𝓝 0) := by
  have he : uniformTimeStep t = fun n : ℕ ↦ t * (1 / ((n : ℝ) + 1)) := by
    funext n
    simp only [uniformTimeStep, div_eq_mul_inv, one_mul]
  rw [he]
  simpa only [mul_zero] using tendsto_one_div_add_atTop_nhds_zero_nat.const_mul t

theorem cast_floor_div_mul_le {h t : ℝ} (hh : 0 < h) (ht : 0 ≤ t) :
    (⌊t / h⌋₊ : ℝ) * h ≤ t :=
  (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg ht hh.le))

theorem sub_cast_floor_div_mul_lt {h t : ℝ} (hh : 0 < h) :
    t - (⌊t / h⌋₊ : ℝ) * h < h := by
  have h := (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one (t / h))
  rw [add_mul, one_mul] at h
  linarith only [h]

theorem tendsto_cast_floor_div_mul {h : ℕ → ℝ} (hh : ∀ n, 0 < h n)
    (hlim : Tendsto h atTop (𝓝 0)) {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n ↦ (⌊t / h n⌋₊ : ℝ) * h n) atTop (𝓝 t) := by
  have he : Tendsto (fun n ↦ t - (⌊t / h n⌋₊ : ℝ) * h n) atTop (𝓝 0) :=
    squeeze_zero (fun n ↦ sub_nonneg.mpr (cast_floor_div_mul_le (hh n) ht))
      (fun n ↦ (sub_cast_floor_div_mul_lt (t := t) (hh n)).le) hlim
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := t)).sub he

theorem floor_div_uniformTimeStep_le {a b : ℝ} (hb : 0 < b) (hab : a ≤ b) (n : ℕ) :
    ⌊a / uniformTimeStep b n⌋₊ ≤ n + 1 := by
  apply Nat.floor_le_of_le
  rw [div_le_iff₀ (uniformTimeStep_pos hb n), Nat.cast_add, Nat.cast_one, mul_uniformTimeStep]
  exact hab

/-- Telescoping and passing to the limit in uniform-mesh interval inequalities.
The left endpoint is taken at the last full grid time at or before `a`. -/
theorem sub_le_intervalIntegral_of_mesh
    {a b A B : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : 0 < b) {V : ℕ → ℕ → ℝ} {e : ℕ → ℝ}
    {g : ℝ → ℝ} (hg : ContinuousOn g (Icc 0 b))
    (hV₀ : Tendsto (fun n ↦ V n ⌊a / uniformTimeStep b n⌋₊) atTop (𝓝 A))
    (hV₁ : Tendsto (fun n ↦ V n (n + 1)) atTop (𝓝 B))
    (he : Tendsto e atTop (𝓝 0))
    (hstep : ∀ (n j : ℕ), j < n + 1 →
      V n (j + 1) - V n j ≤ (∫ t in ((j : ℝ) * uniformTimeStep b n)..(((j : ℝ) + 1) *
        uniformTimeStep b n), g t) + uniformTimeStep b n * e n) :
    B - A ≤ ∫ t in a..b, g t := by
  let k (n : ℕ) := ⌊a / uniformTimeStep b n⌋₊
  let u (n : ℕ) := (k n : ℝ) * uniformTimeStep b n
  have hstay (n : ℕ) : u n ∈ Icc 0 b :=
    ⟨mul_nonneg (Nat.cast_nonneg _) (uniformTimeStep_pos hb _).le,
      (cast_floor_div_mul_le (uniformTimeStep_pos hb _) ha).trans hab⟩
  have hu : Tendsto u atTop (𝓝 a) :=
    tendsto_cast_floor_div_mul (uniformTimeStep_pos hb) (tendsto_uniformTimeStep b) ha
  have hc : ContinuousOn (fun c ↦ ∫ t in c..b, g t) (Icc 0 b) := by
    have hg' : IntegrableOn g (uIcc 0 b) := by
      rw [uIcc_of_le hb.le]
      exact hg.integrableOn_Icc
    simpa only [uIcc_of_le hb.le] using
      intervalIntegral.continuousOn_primitive_interval_left hg'
  have hu' := tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu
    (Eventually.of_forall hstay)
  have hlim := (hc a ⟨ha, hab⟩).tendsto.comp hu'
  have hpert := (tendsto_const_nhds (x := b)).sub hu |>.mul he
  have hR : Tendsto (fun n ↦ (∫ t in u n..b, g t) + (b - u n) * e n)
      atTop (𝓝 (∫ t in a..b, g t)) := by
    simpa only [Function.comp_apply, mul_zero, add_zero] using hlim.add hpert
  apply le_of_tendsto_of_tendsto' (hV₁.sub hV₀) hR
  intro n
  let τ := uniformTimeStep b n
  let t (j : ℕ) := (j : ℝ) * τ
  have hτ : 0 < τ := uniformTimeStep_pos hb n
  have htend : t (n + 1) = b := by
    dsimp only [t, τ]
    rw [Nat.cast_add, Nat.cast_one, mul_uniformTimeStep]
  have htm : Monotone t := fun _ _ h ↦ mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hτ.le
  have hi {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n + 1) :
      IntervalIntegrable g volume (t i) (t j) := by
    have hpos : 0 ≤ t i := mul_nonneg (Nat.cast_nonneg _) hτ.le
    exact (hg.mono (Icc_subset_Icc hpos ((htm hj).trans_eq htend)))
      |>.intervalIntegrable_of_Icc (htm hij)
  have hsum (j : ℕ) (hj : k n ≤ j) (hj' : j ≤ n + 1) :
      V n j - V n (k n) ≤ (∫ r in u n..t j, g r) + (t j - u n) * e n := by
    induction j, hj using Nat.le_induction with
    | base => simp [u, t, τ]
    | succ j hk ih =>
      have h := hstep n j (by omega)
      have ht : t (j + 1) = t j + τ := by dsimp [t]; rw [Nat.cast_succ, add_mul, one_mul]
      have hcell : V n (j + 1) - V n j ≤ (∫ r in t j..t (j + 1), g r) + τ * e n := by
        simpa only [t, τ, Nat.cast_add, Nat.cast_one] using h
      have hI := intervalIntegral.integral_add_adjacent_intervals (hi hk (by omega))
        (hi (Nat.le_succ j) hj')
      change (∫ r in u n..t j, g r) + (∫ r in t j..t (j + 1), g r) =
        ∫ r in u n..t (j + 1), g r at hI
      nlinarith only [ih (by omega), hcell, hI, congrArg (· * e n) ht]
  have hs := hsum (n + 1) (floor_div_uniformTimeStep_le hb hab n) le_rfl
  rwa [htend] at hs

end OptimizationDynamics
