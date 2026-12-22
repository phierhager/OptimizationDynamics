/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt

/-!
# Differentiation of a parameter-dependent cutoff integral

A derivative of the parameterized integrand contributes the integral term.
Motion of the lower limit contributes the boundary term.
-/

public section

namespace intervalIntegral

open Set Filter Topology

section CutoffLeibniz

variable {F Fz : ℝ → ℝ → ℝ}

/-- On a compact box, a jointly continuous function is bounded. -/
private theorem exists_bound_box (hG : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (a₁ a₂ b₁ b₂ : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ z ∈ Icc a₁ a₂, ∀ s ∈ Icc b₁ b₂, |F z s| ≤ K := by
  obtain ⟨K, hK⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    hG.continuousOn
  refine ⟨max K 0, le_max_right _ _, fun z hz s hs ↦ ?_⟩
  have := hK (z, s) ⟨hz, hs⟩
  rw [Real.norm_eq_abs] at this
  exact this.trans (le_max_left _ _)

/-- A function with price derivative bounded by `K` on a price interval is
`K`-Lipschitz in the price there. -/
private theorem abs_sub_le_of_deriv_bound
    (hderiv : ∀ z s, HasDerivAt (fun w ↦ F w s) (Fz z s) z)
    {a₁ a₂ K s : ℝ} (hK : ∀ z ∈ Icc a₁ a₂, |Fz z s| ≤ K)
    {z z' : ℝ} (hz : z ∈ Icc a₁ a₂) (hz' : z' ∈ Icc a₁ a₂) :
    |F z s - F z' s| ≤ K * |z - z'| := by
  have := (convex_Icc a₁ a₂).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w ↦ F w s) (f' := fun w ↦ Fz w s)
    (fun w _ ↦ (hderiv w s).hasDerivWithinAt)
    (fun w hw ↦ by rw [Real.norm_eq_abs]; exact hK w hw) hz' hz
  simpa [Real.norm_eq_abs] using this

/-- **Leibniz rule for a cutoff integral.**  If `F` and its price derivative
`Fz` are jointly continuous and the implied-type map `x` has derivative `x′`
at `z₀` with `x(z₀) = c`, then

  `d/dz ∫_{x(z)}^b F(z,s) ds = ∫_c^b Fz(z₀,s) ds − F(z₀,c)·x′`  at `z₀`. -/
theorem hasDerivAt_cutoffIntegral
    (hF : Continuous fun p : ℝ × ℝ ↦ F p.1 p.2)
    (hFz : Continuous fun p : ℝ × ℝ ↦ Fz p.1 p.2)
    (hderiv : ∀ z s, HasDerivAt (fun w ↦ F w s) (Fz z s) z)
    {x : ℝ → ℝ} {x' z₀ c : ℝ} (b : ℝ) (hx : HasDerivAt x x' z₀) (hxc : x z₀ = c) :
    HasDerivAt (fun z ↦ ∫ s in x z..b, F z s)
      ((∫ s in c..b, Fz z₀ s) - F z₀ c * x') z₀ := by
  have hFs : ∀ z, Continuous fun s ↦ F z s := fun z ↦
    hF.comp (continuous_const.prodMk continuous_id)
  have hFzs : ∀ z, Continuous fun s ↦ Fz z s := fun z ↦
    hFz.comp (continuous_const.prodMk continuous_id)
  -- One compact box carries every bound we need.
  set s₁ := min (c - 1) b
  set s₂ := max (c + 1) b
  obtain ⟨K, hK0, hK⟩ := exists_bound_box hFz (z₀ - 1) (z₀ + 1) s₁ s₂
  have hbox_z : ∀ z ∈ Metric.ball z₀ 1, z ∈ Icc (z₀ - 1) (z₀ + 1) := by
    intro z hz
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hz
    constructor <;> linarith
  have hz₀box : z₀ ∈ Icc (z₀ - 1) (z₀ + 1) := ⟨by linarith, by linarith⟩
  -- Split off the fixed-limit part: `∫_{x z}^b = ∫_c^b − ∫_c^{x z}`.
  have hsplit : (fun z ↦ ∫ s in x z..b, F z s)
      = fun z ↦ (∫ s in c..b, F z s) - ∫ s in c..x z, F z s := by
    funext z
    rw [integral_interval_sub_left ((hFs z).intervalIntegrable _ _)
      ((hFs z).intervalIntegrable _ _)]
  rw [hsplit]
  -- The fixed-limit part: differentiation under the integral sign.
  have hP : HasDerivAt (fun z ↦ ∫ s in c..b, F z s) (∫ s in c..b, Fz z₀ s) z₀ := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun _ ↦ K)
      (Metric.ball_mem_nhds z₀ one_pos)
      (Eventually.of_forall fun z ↦ (hFs z).aestronglyMeasurable)
      ((hFs z₀).intervalIntegrable _ _) (hFzs z₀).aestronglyMeasurable ?_
      _root_.intervalIntegrable_const ?_).2
    · refine Eventually.of_forall fun s hs z hz ↦ ?_
      rw [Real.norm_eq_abs]
      refine hK z (hbox_z z hz) s ?_
      have hs' := Set.uIoc_subset_uIcc hs
      rw [Set.mem_uIcc] at hs'
      constructor
      · rcases hs' with h | h
        · exact (min_le_left _ _).trans (by linarith [h.1])
        · exact (min_le_right _ _).trans h.1
      · rcases hs' with h | h
        · exact h.2.trans (le_max_right _ _)
        · exact h.2.trans (by linarith [le_max_left (c + 1) b])
    · exact Eventually.of_forall fun s _ z _ ↦ hderiv z s
  -- The moving-limit part, frozen at `z₀`: FTC composed with `x`.
  have hQ₁ : HasDerivAt (fun z ↦ ∫ s in c..x z, F z₀ s) (F z₀ c * x') z₀ := by
    have hftc : HasDerivAt (fun u ↦ ∫ s in c..u, F z₀ s) (F z₀ (x z₀)) (x z₀) :=
      integral_hasDerivAt_right ((hFs z₀).intervalIntegrable _ _)
        ((hFs z₀).stronglyMeasurableAtFilter _ _) (hFs z₀).continuousAt
    have := hftc.comp z₀ hx
    rw [hxc] at this
    simpa [Function.comp_def] using this
  -- The remainder `∫_c^{x z} (F z − F z₀)` is `o(z − z₀)`.
  have hQ₂ : HasDerivAt (fun z ↦ ∫ s in c..x z, (F z s - F z₀ s)) 0 z₀ := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro ε hε
    have hxcont : Tendsto x (𝓝 z₀) (𝓝 c) := hxc ▸ hx.continuousAt.tendsto
    have hnear : ∀ᶠ z in 𝓝 z₀, |x z - c| < min 1 (ε / (K + 1)) := by
      have :=
      hxcont (Metric.ball_mem_nhds c (lt_min one_pos (div_pos hε (by linarith : (0:ℝ) < K + 1))))
      filter_upwards [this] with z hz
      rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hz
      exact hz
    filter_upwards [hnear, Metric.ball_mem_nhds z₀ one_pos] with z hz hzball
    have hzbox := hbox_z z hzball
    have hxz1 : |x z - c| < 1 := hz.trans_le (min_le_left _ _)
    have hxzε : |x z - c| ≤ ε / (K + 1) := hz.le.trans (min_le_right _ _)
    -- On the integration range the integrand is `K|z − z₀|`-small.
    have hbound : ∀ s ∈ Set.uIoc c (x z), ‖F z s - F z₀ s‖ ≤ K * |z - z₀| := by
      intro s hs
      rw [Real.norm_eq_abs]
      have hs' := Set.uIoc_subset_uIcc hs
      rw [Set.mem_uIcc] at hs'
      rw [abs_lt] at hxz1
      have hsbox : s ∈ Icc s₁ s₂ := by
        rcases hs' with h | h
        · exact ⟨(min_le_left _ _).trans (by linarith [h.1]),
            (by linarith [h.2] : s ≤ c + 1).trans (le_max_left _ _)⟩
        · exact ⟨(min_le_left _ _).trans (by linarith [h.1]),
            (by linarith [h.2] : s ≤ c + 1).trans (le_max_left _ _)⟩
      exact abs_sub_le_of_deriv_bound hderiv (fun w hw ↦ hK w hw s hsbox) hzbox hz₀box
    have hint := norm_integral_le_of_norm_le_const hbound
    simp only [hxc, sub_self, integral_same, smul_zero, sub_zero, Real.norm_eq_abs] at hint ⊢
    calc |∫ s in c..x z, (F z s - F z₀ s)|
        ≤ K * |z - z₀| * |x z - c| := hint
      _ ≤ K * |z - z₀| * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_left hxzε (mul_nonneg hK0 (abs_nonneg _))
      _ ≤ ε * |z - z₀| := by
          have hK1 : 0 < K + 1 := by linarith
          rw [show K * |z - z₀| * (ε / (K + 1)) = (K / (K + 1)) * (ε * |z - z₀|) by
            field_simp]
          have : K / (K + 1) ≤ 1 := (div_le_one hK1).2 (by linarith)
          exact mul_le_of_le_one_left (mul_nonneg hε.le (abs_nonneg _)) this
  -- Assemble.
  have hQ : HasDerivAt (fun z ↦ ∫ s in c..x z, F z s) (F z₀ c * x') z₀ := by
    have hsum := hQ₁.add hQ₂
    rw [add_zero] at hsum
    refine hsum.congr_of_eventuallyEq (Eventually.of_forall fun z ↦ ?_)
    change ∫ s in c..x z, F z s
      = (∫ s in c..x z, F z₀ s) + ∫ s in c..x z, (F z s - F z₀ s)
    rw [← integral_add (f := F z₀) (g := fun s ↦ F z s - F z₀ s)
      ((hFs z₀).intervalIntegrable _ _) (((hFs z).sub (hFs z₀)).intervalIntegrable _ _)]
    congr 1
    funext s
    ring
  exact hP.sub hQ

end CutoffLeibniz

end intervalIntegral
