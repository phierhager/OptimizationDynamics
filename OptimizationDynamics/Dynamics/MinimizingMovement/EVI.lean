/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.ODE.Gronwall
import OptimizationDynamics.Meta.Provenance

/-!
# Metric evolution variational inequalities

The integrated EVI tests a continuous trajectory against each fixed feasible
comparator. Applying the inequality to each flow separately and then taking
right slopes gives the metric contraction estimate.
-/

@[expose] public section

open Set Filter MeasureTheory Topology

namespace OptimizationDynamics

variable {Z : Type*} [MetricSpace Z]

/-- A metric trajectory satisfying the integrated EVI with curvature `κ`.
The energy is finite on its effective domain `S` and continuous along the
trajectory, including at the initial time. -/
structure IsMetricEVI (φ : Z → ℝ) (S : Set Z) (κ : ℝ) (u : ℝ → Z) : Prop where
  continuousOn : ContinuousOn u (Ici 0)
  energyContinuousOn : ContinuousOn (fun t ↦ φ (u t)) (Ici 0)
  mem (t : ℝ) (ht : 0 ≤ t) : u t ∈ S
  evolution {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) {z : Z} (hz : z ∈ S) :
    (dist (u b) z ^ 2 - dist (u a) z ^ 2) / 2 ≤
      ∫ t in a..b, φ z - φ (u t) - κ / 2 * dist (u t) z ^ 2

variable {φ : Z → ℝ} {S : Set Z} {κ : ℝ} {u v : ℝ → Z}

private theorem continuousOn_dist_apply {X : Type*} [TopologicalSpace X] {D : Set X}
    {f g : X → Z} (hf : ContinuousOn f D) (hg : ContinuousOn g D) :
    ContinuousOn (fun x ↦ dist (f x) (g x)) D :=
  fun x hx ↦ Filter.Tendsto.dist (hf x hx) (hg x hx)

private theorem IsMetricEVI.frequently_sqDist_slope_lt (hu : IsMetricEVI φ S κ u)
    (hv : IsMetricEVI φ S κ v) {t r : ℝ} (ht : 0 ≤ t) (hr : -2 * κ * dist (u t) (v t) ^ 2 < r) :
    ∃ᶠ z in 𝓝[>] t, (z - t)⁻¹ * (dist (u z) (v z) ^ 2 - dist (u t) (v t) ^ 2) < r := by
  let G (s : ℝ × ℝ) := (φ (v s.2) - φ (u s.1) - κ / 2 * dist (u s.1) (v s.2) ^ 2) +
    (φ (u t) - φ (v s.1) - κ / 2 * dist (v s.1) (u t) ^ 2)
  let A : Set (ℝ × ℝ) := Ici 0 ×ˢ Ici 0
  have hf₁ (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
      ContinuousOn (fun s : ℝ × ℝ ↦ f s.1) A :=
    hf.comp continuous_fst.continuousOn (fun _ hs ↦ hs.1)
  have hf₂ (f : ℝ → ℝ) (hf : ContinuousOn f (Ici 0)) :
      ContinuousOn (fun s : ℝ × ℝ ↦ f s.2) A :=
    hf.comp continuous_snd.continuousOn (fun _ hs ↦ hs.2)
  have hU : ContinuousOn (fun s : ℝ × ℝ ↦ u s.1) A :=
    hu.continuousOn.comp continuous_fst.continuousOn (fun _ hs ↦ hs.1)
  have hV : ContinuousOn (fun s : ℝ × ℝ ↦ v s.1) A :=
    hv.continuousOn.comp continuous_fst.continuousOn (fun _ hs ↦ hs.1)
  have hV' : ContinuousOn (fun s : ℝ × ℝ ↦ v s.2) A :=
    hv.continuousOn.comp continuous_snd.continuousOn (fun _ hs ↦ hs.2)
  have hG : ContinuousOn G A := by
    exact (((hf₂ _ hv.energyContinuousOn).sub (hf₁ _ hu.energyContinuousOn)).sub
      (continuousOn_const.mul ((continuousOn_dist_apply hU hV').pow 2))).add
      ((continuousOn_const.sub (hf₁ _ hv.energyContinuousOn)).sub
        (continuousOn_const.mul ((continuousOn_dist_apply hV continuousOn_const).pow 2)))
  have hdiag : G (t, t) = -κ * dist (u t) (v t) ^ 2 := by
    simp only [G, dist_comm (v t) (u t)]
    ring
  let ε := (r - (-2 * κ * dist (u t) (v t) ^ 2)) / 4
  have hε : 0 < ε := div_pos (sub_pos.mpr hr) (by norm_num)
  obtain ⟨δ, hδ, hnear⟩ := Metric.continuousWithinAt_iff.mp (hG (t, t) ⟨ht, ht⟩) ε hε
  apply Eventually.frequently
  filter_upwards [eventually_mem_nhdsWithin,
    nhdsWithin_le_nhds (Metric.ball_mem_nhds t hδ)] with z hz hzδ
  have htz : t < z := hz
  have hclose : dist z t < δ := hzδ
  have hC₁ : ContinuousOn (fun s ↦ φ (v z) - φ (u s) - κ / 2 * dist (u s) (v z) ^ 2)
      (Icc t z) := by
    apply ContinuousOn.mono _ (show Icc t z ⊆ Ici 0 from fun _ hs ↦ ht.trans hs.1)
    exact (continuousOn_const.sub hu.energyContinuousOn).sub
      (continuousOn_const.mul ((continuousOn_dist_apply hu.continuousOn continuousOn_const).pow 2))
  have hC₂ : ContinuousOn (fun s ↦ φ (u t) - φ (v s) - κ / 2 * dist (v s) (u t) ^ 2)
      (Icc t z) := by
    apply ContinuousOn.mono _ (show Icc t z ⊆ Ici 0 from fun _ hs ↦ ht.trans hs.1)
    exact (continuousOn_const.sub hv.energyContinuousOn).sub
      (continuousOn_const.mul ((continuousOn_dist_apply hv.continuousOn continuousOn_const).pow 2))
  have hI₁ := hC₁.intervalIntegrable_of_Icc (μ := volume) htz.le
  have hI₂ := hC₂.intervalIntegrable_of_Icc (μ := volume) htz.le
  have hE₁ := hu.evolution ht htz.le (hv.mem z (ht.trans htz.le))
  have hE₂ := hv.evolution ht htz.le (hu.mem t ht)
  rw [dist_comm (v z) (u t), dist_comm (v t) (u t)] at hE₂
  have hI : (dist (u z) (v z) ^ 2 - dist (u t) (v t) ^ 2) / 2 ≤
      ∫ s in t..z, G (s, z) := by
    dsimp only [G]
    rw [intervalIntegral.integral_add hI₁ hI₂]
    linarith only [hE₁, hE₂]
  have hM : (∫ s in t..z, G (s, z)) ≤ (z - t) * (G (t, t) + ε) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on htz.le (hI₁.add hI₂) intervalIntegrable_const
    intro s hs
    have hs' : dist s t ≤ dist z t := by
      rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hs.1),
        abs_of_nonneg (sub_nonneg.mpr htz.le)]
      exact sub_le_sub_right hs.2 _
    have hprod : dist (s, z) (t, t) < δ := by
      change max (dist s t) (dist z t) < δ
      exact max_lt (hs'.trans_lt hclose) hclose
    have hval := hnear (show (s, z) ∈ A from ⟨ht.trans hs.1, ht.trans htz.le⟩) hprod
    rw [Real.dist_eq] at hval
    change G (s, z) ≤ G (t, t) + ε
    linarith only [(le_abs_self _).trans_lt hval]
  rw [← div_eq_inv_mul, div_lt_iff₀ (sub_pos.mpr htz)]
  rw [hdiag] at hM
  have hr' : 2 * (-κ * dist (u t) (v t) ^ 2 + ε) < r := by dsimp [ε]; linarith only [hr]
  nlinarith only [hI.trans hM, mul_lt_mul_of_pos_left hr' (sub_pos.mpr htz)]

/-- Square distances between two EVI trajectories contract by
`exp(-2κ(b-a))`, yielding uniqueness from a common initial state. This is the
metric contraction principle in [ambrosio2008]. -/
@[main_result, cite ambrosio2008 "Contraction and uniqueness of evolution variational inequalities"
  (relation := specializes)]
theorem IsMetricEVI.exponential_contraction (hu : IsMetricEVI φ S κ u) (hv : IsMetricEVI φ S κ v)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    dist (u b) (v b) ^ 2 ≤ Real.exp (-2 * κ * (b - a)) * dist (u a) (v a) ^ 2 := by
  let D (t : ℝ) := dist (u t) (v t) ^ 2
  have hcont : ContinuousOn D (Icc a b) :=
    ((continuousOn_dist_apply hu.continuousOn hv.continuousOn).pow 2).mono
      (fun _ ht ↦ ha.trans ht.1)
  have hbound := le_gronwallBound_of_liminf_deriv_right_le
    (f' := fun t ↦ -2 * κ * D t) (K := -2 * κ) (ε := 0)
    hcont (fun t ht _ hr ↦ hu.frequently_sqDist_slope_lt hv (ha.trans ht.1) hr) le_rfl
    (fun _ _ ↦ by rw [add_zero]) b ⟨hab, le_rfl⟩
  simpa only [D, gronwallBound_ε0, mul_comm (dist (u a) (v a) ^ 2)] using hbound

@[deprecated (since := "2026-12-13")]
alias IsMetricEVI.dist_sq_le_exp := OptimizationDynamics.IsMetricEVI.exponential_contraction

@[deprecated (since := "2026-12-13")]
alias IsMetricEVI.exponentialContraction := OptimizationDynamics.IsMetricEVI.exponential_contraction

end OptimizationDynamics
