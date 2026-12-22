/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Filtration
import OptimizationDynamics.Foundations.Probability.Martingale.ENNRealVille
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Sharp one-sided Freedman and Bernstein inequalities

On an arbitrary filtered probability space, martingale differences satisfying only a *one-sided*
upper bound `d n ≤ M` a.s. (no lower bound required) and `MemLp (d n) 2 μ` obey the exact
classical Bennett–Freedman [bennett1962] and Bernstein–Freedman inequalities with sharp constants:

* **Bennett–Freedman**:
  `P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-(v / M²) · h(M t / v))`,
  where `h(u) = (1 + u) log(1 + u) - u`.
* **Sharp Bernstein–Freedman**:
  `P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-t² / (2 (v + M t / 3)))`.
* **Sharp one-sided finite-horizon Bernstein**:
  when `E[d_k² | ℱ_k] ≤ v_k` a.s., `P(t ≤ ∑_{k<N} d_k) ≤ exp(-t² / (2 (∑ v_k + M t / 3)))`.
* **Sharp two-sided Bernstein and Freedman** when `|d_k| ≤ M` a.s. (prefactor `2`).

Here `V_N = ∑_{k<N} E[d_k² | ℱ_k]` is the actual predictable quadratic variation. Zero variance
budgets, zero upper bounds, and zero thresholds are all handled cleanly.

## References

* Freedman, *On Tail Probabilities for Martingales*, Ann. Probab. 3(1), 1975.
* Bennett, *Probability Inequalities for the Sum of Independent Random Variables*, JASA 57, 1962.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal ENNReal

namespace OptimizationDynamics

/-- The Bennett–Freedman function `h(u) = (1 + u) log(1 + u) - u`. -/
noncomputable def bennettH (u : ℝ) : ℝ := (1 + u) * Real.log (1 + u) - u

/-- The normalized exponential remainder `φ(u) = (exp u - 1 - u) / u²` with `φ(0) = 1/2`. -/
noncomputable def freedmanPhi (u : ℝ) : ℝ :=
  if u = 0 then 1 / 2 else (Real.exp u - 1 - u) / u ^ 2

/-- Elementary Bernstein polynomial bound: for `0 ≤ c < 3`,
`exp c - 1 - c ≤ c² / (2 (1 - c / 3))`. -/
theorem exp_sub_one_sub_le_bernstein {c : ℝ} (hc0 : 0 ≤ c) (hc3 : c < 3) :
    Real.exp c - 1 - c ≤ c ^ 2 / (2 * (1 - c / 3)) := by
  have hden : 0 < 1 - c / 3 := by linarith
  suffices h : (Real.exp c - 1 - c) * (1 - c / 3) ≤ c ^ 2 / 2 by
    rw [le_div_iff₀ (by positivity)]
    linarith
  let p : ℝ → ℝ := fun x ↦ 1 + 2 / 3 * x + 1 / 6 * x ^ 2 - Real.exp x * (1 - x / 3)
  let p1 : ℝ → ℝ := fun x ↦ 2 / 3 + 1 / 3 * x - Real.exp x * (2 / 3 - x / 3)
  let p2 : ℝ → ℝ := fun x ↦ 1 / 3 * (1 - Real.exp x * (1 - x))
  let p3 : ℝ → ℝ := fun x ↦ 1 / 3 * (x * Real.exp x)
  have hp2_deriv : ∀ x, HasDerivAt p2 (p3 x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y) (-1) x := by
      simpa [sub_eq_add_neg] using (hasDerivAt_id x).neg.const_add (1 : ℝ)
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y * (1 - y))
        (Real.exp x * (1 - x) + Real.exp x * (-1)) x :=
      (Real.hasDerivAt_exp x).mul hsub
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 / 3 * (1 - Real.exp y * (1 - y)))
        (1 / 3 * (0 - (Real.exp x * (1 - x) + Real.exp x * (-1)))) x :=
      ((hasDerivAt_const x (1 : ℝ)).sub h1).const_mul (1 / 3)
    exact (h2.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv
      (by dsimp only [p3]; ring)
  have hp2_mono : MonotoneOn p2 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hp2_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hp2_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hp2_deriv x).deriv]
        have hx0 : 0 ≤ x := mem_Ici.mp (interior_subset hx)
        dsimp only [p3]; positivity)
  have hp2_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ p2 x := fun x hx ↦ by
    have h0 : p2 0 = 0 := by simp [p2]
    simpa [h0] using hp2_mono (mem_Ici.mpr le_rfl) hx hx
  have hp1_deriv : ∀ x, HasDerivAt p1 (p2 x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ 2 / 3 - y / 3) (-1 / 3) x := by
      have h := (hasDerivAt_const x (2 / 3 : ℝ)).sub ((hasDerivAt_id x).div_const 3)
      exact (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y * (2 / 3 - y / 3))
        (Real.exp x * (2 / 3 - x / 3) + Real.exp x * (-1 / 3)) x :=
      (Real.hasDerivAt_exp x).mul hsub
    have h2 : HasDerivAt p1
        ((0 + 1 / 3 * 1) - (Real.exp x * (2 / 3 - x / 3) + Real.exp x * (-1 / 3))) x :=
      ((hasDerivAt_const x (2 / 3 : ℝ)).add ((hasDerivAt_id x).const_mul (1 / 3))).sub h1
    exact h2.congr_deriv (by dsimp only [p2]; ring)
  have hp1_mono : MonotoneOn p1 (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hp1_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hp1_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hp1_deriv x).deriv]
        exact hp2_nn x (interior_subset hx))
  have hp1_nn : ∀ x ∈ Ici (0 : ℝ), 0 ≤ p1 x := fun x hx ↦ by
    have h0 : p1 0 = 0 := by simp [p1]
    simpa [h0] using hp1_mono (mem_Ici.mpr le_rfl) hx hx
  have hp_deriv : ∀ x, HasDerivAt p (p1 x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ 1 - y / 3) (-1 / 3) x := by
      have h := (hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_id x).div_const 3)
      exact (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have h1 : HasDerivAt (fun y : ℝ ↦ Real.exp y * (1 - y / 3))
        (Real.exp x * (1 - x / 3) + Real.exp x * (-1 / 3)) x :=
      (Real.hasDerivAt_exp x).mul hsub
    have hpow : HasDerivAt (fun y : ℝ ↦ 1 / 6 * y ^ 2) (1 / 6 * (2 * x)) x := by
      simpa using (hasDerivAt_pow 2 x).const_mul (1 / 6 : ℝ)
    have h2 : HasDerivAt (fun y : ℝ ↦ 1 + 2 / 3 * y + 1 / 6 * y ^ 2)
        ((0 + 2 / 3 * 1) + 1 / 6 * (2 * x)) x :=
      ((hasDerivAt_const x (1 : ℝ)).add ((hasDerivAt_id x).const_mul (2 / 3))).add hpow
    exact (h2.sub h1).congr_deriv (by dsimp only [p1]; ring)
  have hp_mono : MonotoneOn p (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ ↦ (hp_deriv x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hp_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hp_deriv x).deriv]
        exact hp1_nn x (interior_subset hx))
  have hp_nn : 0 ≤ p c := by
    have h0 : p 0 = 0 := by simp [p]
    simpa [h0] using hp_mono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hc0) hc0
  dsimp only [p] at hp_nn
  linarith

/-- For `0 < c < 3`, `freedmanPhi c ≤ 1 / (2 (1 - c / 3))`. -/
theorem freedmanPhi_le_bernstein {c : ℝ} (hc0 : 0 < c) (hc3 : c < 3) :
    freedmanPhi c ≤ 1 / (2 * (1 - c / 3)) := by
  simp only [freedmanPhi, hc0.ne', ↓reduceIte]
  rw [div_le_div_iff₀ (sq_pos_of_pos hc0) (by linarith : 0 < 2 * (1 - c / 3))]
  have h := exp_sub_one_sub_le_bernstein hc0.le hc3
  rw [le_div_iff₀ (by linarith : 0 < 2 * (1 - c / 3))] at h
  linarith

/-- The auxiliary function `u ↦ exp u * (u - 2) + u + 2` has the same sign as `u`. -/
private theorem exp_mul_sub_two_sign (u : ℝ) :
    (0 < u → 0 < Real.exp u * (u - 2) + u + 2) ∧
    (u < 0 → Real.exp u * (u - 2) + u + 2 < 0) := by
  let h : ℝ → ℝ := fun x ↦ Real.exp x * (x - 2) + x + 2
  let h1 : ℝ → ℝ := fun x ↦ Real.exp x * (x - 1) + 1
  let h2 : ℝ → ℝ := fun x ↦ x * Real.exp x
  have hh1_d : ∀ x, HasDerivAt h1 (h2 x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 1) 1 x := by
      have h := (hasDerivAt_id x).sub (hasDerivAt_const x (1 : ℝ))
      exact (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have h' := ((Real.hasDerivAt_exp x).mul hsub).add (hasDerivAt_const x (1 : ℝ))
    exact (h'.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [h2]; ring)
  have hh_d : ∀ x, HasDerivAt h (h1 x) x := by
    intro x
    have hsub : HasDerivAt (fun y : ℝ ↦ y - 2) 1 x := by
      have h' := (hasDerivAt_id x).sub (hasDerivAt_const x (2 : ℝ))
      exact (h'.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by norm_num)
    have h' := (((Real.hasDerivAt_exp x).mul hsub).add (hasDerivAt_id x)).add (hasDerivAt_const x 2)
    exact (h'.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by dsimp only [h1]; ring)
  have hh1_pos : ∀ x ≠ 0, 0 < h1 x := by
    intro x hx
    rcases lt_or_gt_of_ne hx with hneg | hpos
    · have hanti : StrictAntiOn h1 (Iic 0) :=
        strictAntiOn_of_deriv_neg (convex_Iic 0)
          (fun y _ ↦ (hh1_d y).continuousAt.continuousWithinAt)
          (fun y hy ↦ by
            rw [(hh1_d y).deriv]
            have hy' : y < 0 := by simpa [interior_Iic] using hy
            exact mul_neg_of_neg_of_pos hy' (Real.exp_pos y))
      have h0 : h1 0 = 0 := by simp [h1]
      simpa [h0] using hanti (mem_Iic.mpr hneg.le) (mem_Iic.mpr le_rfl) hneg
    · have hmono : StrictMonoOn h1 (Ici 0) :=
        strictMonoOn_of_deriv_pos (convex_Ici 0)
          (fun y _ ↦ (hh1_d y).continuousAt.continuousWithinAt)
          (fun y hy ↦ by
            rw [(hh1_d y).deriv]
            have hy' : 0 < y := by simpa [interior_Ici] using hy
            exact mul_pos hy' (Real.exp_pos y))
      have h0 : h1 0 = 0 := by simp [h1]
      simpa [h0] using hmono (mem_Ici.mpr le_rfl) (mem_Ici.mpr hpos.le) hpos
  have hh_strictMono_pos : StrictMonoOn h (Ici 0) :=
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (fun x _ ↦ (hh_d x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [(hh_d x).deriv]
        have hx' : 0 < x := by simpa [interior_Ici] using hx
        exact hh1_pos x hx'.ne')
  have hh_strictMono_neg : StrictMonoOn h (Iic 0) :=
    strictMonoOn_of_deriv_pos (convex_Iic 0)
      (fun x _ ↦ (hh_d x).continuousAt.continuousWithinAt)
      (fun x hx ↦ by
        rw [(hh_d x).deriv]
        have hx' : x < 0 := by simpa [interior_Iic] using hx
        exact hh1_pos x hx'.ne)
  have hh0 : h 0 = 0 := by simp [h]
  exact ⟨fun hu ↦ by
           simpa [hh0] using hh_strictMono_pos (mem_Ici.mpr le_rfl) (mem_Ici.mpr hu.le) hu,
         fun hu ↦ by
           simpa [hh0] using hh_strictMono_neg (mem_Iic.mpr hu.le) (mem_Iic.mpr le_rfl) hu⟩

/-- **Freedman's exponential inequality.** For all `x ≤ c` with `c > 0`,
`exp x - 1 - x ≤ freedmanPhi c * x²`. -/
theorem exp_sub_one_sub_le_freedmanPhi {x c : ℝ} (hc : 0 < c) (hxc : x ≤ c) :
    Real.exp x - 1 - x ≤ freedmanPhi c * x ^ 2 := by
  by_cases hx0 : x = 0
  · simp [hx0]
  have hphi_d : ∀ u ≠ 0,
      HasDerivAt (fun t : ℝ ↦ (Real.exp t - 1 - t) / t ^ 2)
        ((Real.exp u * (u - 2) + u + 2) / u ^ 3) u := by
    intro u hu
    have hnum : HasDerivAt (fun t : ℝ ↦ Real.exp t - 1 - t) (Real.exp u - 1) u := by
      have h := ((Real.hasDerivAt_exp u).sub (hasDerivAt_const u (1 : ℝ))).sub (hasDerivAt_id u)
      exact (h.congr_of_eventuallyEq (.of_forall fun _ ↦ rfl)).congr_deriv (by ring)
    have hden : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * u) u := by
      simpa using hasDerivAt_pow 2 u
    exact (hnum.div hden (pow_ne_zero 2 hu)).congr_deriv (by field_simp [hu]; ring)
  have hmono_pos : MonotoneOn (fun t : ℝ ↦ (Real.exp t - 1 - t) / t ^ 2) (Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun u hu ↦ (hphi_d u (ne_of_gt hu)).continuousAt.continuousWithinAt)
      (fun u hu ↦
        (hphi_d u (ne_of_gt (interior_subset hu))).differentiableAt.differentiableWithinAt)
      (fun u hu ↦ by
        have hu' : 0 < u := interior_subset hu
        rw [(hphi_d u hu'.ne').deriv]
        exact div_nonneg ((exp_mul_sub_two_sign u).1 hu').le (pow_nonneg hu'.le 3))
  have hle : (Real.exp x - 1 - x) / x ^ 2 ≤ freedmanPhi c := by
    simp only [freedmanPhi, hc.ne', ↓reduceIte]
    rcases lt_or_gt_of_ne hx0 with hxneg | hxpos
    · have hhalf_le_c : (1 / 2 : ℝ) ≤ (Real.exp c - 1 - c) / c ^ 2 := by
        rw [div_le_div_iff₀ (by norm_num) (sq_pos_of_pos hc)]
        have h : 0 ≤ Real.exp c - 1 - c - c ^ 2 / 2 := by
          let q : ℝ → ℝ := fun t ↦ Real.exp t - 1 - t - t ^ 2 / 2
          have hq_d : ∀ t, HasDerivAt q (Real.exp t - 1 - t) t := fun t ↦ by
            have h1 :=
              ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
            have h2 := (hasDerivAt_pow 2 t).div_const 2
            exact (h1.sub h2).congr_deriv (by ring)
          have hq_m : MonotoneOn q (Ici 0) :=
            monotoneOn_of_deriv_nonneg (convex_Ici 0)
              (fun t _ ↦ (hq_d t).continuousAt.continuousWithinAt)
              (fun t _ ↦ (hq_d t).differentiableAt.differentiableWithinAt)
              (fun t _ ↦ by
                rw [(hq_d t).deriv]
                linarith [Real.add_one_le_exp t])
          simpa [q] using hq_m (mem_Ici.mpr le_rfl) (mem_Ici.mpr hc.le) hc.le
        linarith
      have hx_le_half : (Real.exp x - 1 - x) / x ^ 2 ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_neg hxneg) (by norm_num)]
        let q : ℝ → ℝ := fun t ↦ t ^ 2 / 2 - (Real.exp t - 1 - t)
        have hq_d : ∀ t, HasDerivAt q (t - (Real.exp t - 1)) t := fun t ↦ by
          have h1 := (hasDerivAt_pow 2 t).div_const 2
          have h2 :=
            ((Real.hasDerivAt_exp t).sub (hasDerivAt_const t (1 : ℝ))).sub (hasDerivAt_id t)
          exact (h1.sub h2).congr_deriv (by ring)
        have hq_a : AntitoneOn q (Iic 0) :=
          antitoneOn_of_deriv_nonpos (convex_Iic 0)
            (fun t _ ↦ (hq_d t).continuousAt.continuousWithinAt)
            (fun t _ ↦ (hq_d t).differentiableAt.differentiableWithinAt)
            (fun t _ ↦ by
              rw [(hq_d t).deriv]
              linarith [Real.add_one_le_exp t])
        have h0 : q 0 = 0 := by simp [q]
        have hx0' : 0 ≤ q x := by
          simpa [h0] using hq_a (mem_Iic.mpr hxneg.le) (mem_Iic.mpr le_rfl) hxneg.le
        dsimp only [q] at hx0'
        linarith
      exact hx_le_half.trans hhalf_le_c
    · exact hmono_pos (mem_Ioi.mpr hxpos) (mem_Ioi.mpr hc) hxc
  have hsq : 0 < x ^ 2 := sq_pos_of_ne_zero hx0
  exact (div_le_iff₀ hsq).mp hle

/-- Helper: if `d` is `L²`, conditionally centered, and `d ≤ M` a.s. with `M > 0`,
then for every `λ ≥ 0`, `exp(λ d)` is integrable and
`μ[exp(λ d) | m] ≤ exp(freedmanPhi (λ M) * λ² * μ[d² | m])` a.s. -/
theorem condExp_exp_mul_le_freedmanPhi {Ω : Type*} {m mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (hm : m ≤ mΩ)
    {d : Ω → ℝ} (hd : AEStronglyMeasurable[mΩ] d μ)
    (hL2 : MemLp d 2 μ) (hc : μ[d | m] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 < M) (hup : ∀ᵐ ω ∂μ, d ω ≤ M)
    {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun ω ↦ Real.exp (t * d ω)) μ ∧
      μ[fun ω ↦ Real.exp (t * d ω) | m] ≤ᵐ[μ]
        fun ω ↦ Real.exp (freedmanPhi (t * M) * t ^ 2 * μ[fun ω' ↦ (d ω') ^ 2 | m] ω) := by
  have hint_d : Integrable d μ := hL2.integrable one_le_two
  have hint_sq : Integrable (fun ω ↦ (d ω) ^ 2) μ := hL2.integrable_sq
  have hint_exp : Integrable (fun ω ↦ Real.exp (t * d ω)) μ := by
    refine Integrable.of_bound
      ((Real.continuous_exp.comp_aestronglyMeasurable (hd.const_mul t)))
      (Real.exp (t * M)) ?_
    filter_upwards [hup] with ω hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω ht)
  refine ⟨hint_exp, ?_⟩
  by_cases ht0 : t = 0
  · subst ht0
    have hconst := condExp_const (μ := μ) hm (1 : ℝ)
    filter_upwards with ω
    simp [hconst]
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  let c : ℝ := freedmanPhi (t * M) * t ^ 2
  have hpoint : (fun ω ↦ Real.exp (t * d ω)) ≤ᵐ[μ]
      fun ω ↦ 1 + t * d ω + c * (d ω) ^ 2 := by
    filter_upwards [hup] with ω hω
    have h := exp_sub_one_sub_le_freedmanPhi (mul_pos htpos hM)
      (mul_le_mul_of_nonneg_left hω ht)
    dsimp only [c]
    linarith [show (t * d ω) ^ 2 = t ^ 2 * (d ω) ^ 2 by ring]
  have hadd1 := condExp_add ((integrable_const (1 : ℝ)).add (hint_d.const_mul t))
    (hint_sq.const_mul c) m
  have hadd2 := condExp_add (integrable_const (1 : ℝ)) (hint_d.const_mul t) m
  have hs1 := condExp_smul (μ := μ) t d m
  have hs2 := condExp_smul (μ := μ) c (fun ω ↦ (d ω) ^ 2) m
  have hone := condExp_const (μ := μ) hm (1 : ℝ)
  have hmono := condExp_mono (m := m) hint_exp
    (((integrable_const (1 : ℝ)).add (hint_d.const_mul t)).add (hint_sq.const_mul c)) hpoint
  filter_upwards [hmono, hadd1, hadd2, hs1, hs2, hc] with ω hω ha hb hsm1 hsm2 hcω
  change μ[fun ω' ↦ Real.exp (t * d ω') | m] ω ≤
    μ[fun ω' ↦ 1 + t * d ω' + c * (d ω') ^ 2 | m] ω at hω
  change μ[fun ω' ↦ 1 + t * d ω' + c * (d ω') ^ 2 | m] ω =
    μ[fun ω' ↦ 1 + t * d ω' | m] ω + μ[fun ω' ↦ c * (d ω') ^ 2 | m] ω at ha
  change μ[fun ω' ↦ 1 + t * d ω' | m] ω =
    μ[fun _ ↦ (1 : ℝ) | m] ω + μ[fun ω' ↦ t * d ω' | m] ω at hb
  change μ[fun ω' ↦ t * d ω' | m] ω = t * μ[d | m] ω at hsm1
  change μ[fun ω' ↦ c * (d ω') ^ 2 | m] ω =
    c * μ[fun ω' ↦ (d ω') ^ 2 | m] ω at hsm2
  rw [ha, hb, hone, hsm1, hsm2, hcω] at hω
  simp only [Pi.zero_apply, mul_zero, add_zero] at hω
  exact hω.trans (by linarith [Real.add_one_le_exp (c * μ[fun ω' ↦ (d ω') ^ 2 | m] ω)])

/-- The actual predictable quadratic variation `∑_{k<n} μ[d k² | ℱ k]`. -/
noncomputable def predictableVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  ∑ k ∈ range n, μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω

private theorem predictableVar_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ) (ω : Ω) :
    predictableVar μ ℱ d 0 ω = 0 := by simp [predictableVar]

private theorem predictableVar_succ {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :
    predictableVar μ ℱ d (n + 1) ω =
      predictableVar μ ℱ d n ω + μ[fun ω' ↦ (d n ω') ^ 2 | ℱ n] ω := by
  simp [predictableVar, sum_range_succ]

private theorem measurable_predictableVar {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (μ : Measure Ω) (ℱ : Filtration ℕ mΩ) (d : ℕ → Ω → ℝ) (n : ℕ) :
    Measurable[ℱ n] (predictableVar μ ℱ d n) :=
  Finset.measurable_sum (range n) fun k hk ↦
    (stronglyMeasurable_condExp (μ := μ) (m := ℱ k) (f := fun ω' ↦ (d k ω') ^ 2)).measurable.mono
      (ℱ.mono (Nat.le_of_lt (mem_range.mp hk))) le_rfl

/-- Helper: if `d k ∈ L²`, `μ[d k² | ℱ k] ≤ 0` on an `ℱ k`-measurable set `A`,
then `d k = 0` a.e. on `A`. -/
private theorem ae_eq_zero_on_of_condExp_sq_le_zero {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {d : Ω → ℝ} (hL2 : MemLp d 2 μ) {A : Set Ω} (hA : MeasurableSet[m] A)
    (hle : ∀ ω ∈ A, μ[fun ω' ↦ (d ω') ^ 2 | m] ω ≤ 0) :
    ∀ᵐ ω ∂μ, ω ∈ A → d ω = 0 := by
  have hint_sq : Integrable (fun ω ↦ (d ω) ^ 2) μ := hL2.integrable_sq
  have hI0 : ∫ ω in A, (d ω) ^ 2 ∂μ = 0 := by
    refine le_antisymm ?_ (setIntegral_nonneg (hm A hA) fun ω _ ↦ sq_nonneg (d ω))
    rw [← setIntegral_condExp hm hint_sq hA]
    exact setIntegral_nonpos (hm A hA) hle
  have hsq0 : (fun ω ↦ (d ω) ^ 2) =ᵐ[μ.restrict A] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun ω ↦ sq_nonneg (d ω)) hint_sq.integrableOn).mp hI0
  rw [Filter.EventuallyEq, ae_restrict_iff' (hm A hA)] at hsq0
  filter_upwards [hsq0] with ω hω hωA
  exact sq_eq_zero_iff.mp (hω hωA)

/-- General exponential Freedman bound with one-sided upper bound `d_k ≤ M` a.s. -/
theorem one_sided_freedman_exponential {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hL2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 < M) (hup : ∀ n, ∀ᵐ ω ∂μ, d n ω ≤ M)
    (v t lam : ℝ) (hlam : 0 ≤ lam) :
    μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ≤
      Real.exp (-lam * t + freedmanPhi (lam * M) * lam ^ 2 * v) := by
  let c : ℝ := freedmanPhi (lam * M) * lam ^ 2
  let Z : ℕ → Ω → ℝ≥0∞ := fun n ω ↦
    ENNReal.ofReal (Real.exp (lam * ∑ k ∈ range n, d k ω - c * predictableVar μ ℱ d n ω))
  have hZm : ∀ n, Measurable[ℱ n] (Z n) := fun n ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((measurable_const.mul (Finset.measurable_sum (range n) fun k hk ↦
        (hd k).measurable.mono (ℱ.mono (mem_range.mp hk)) le_rfl)).sub
        (measurable_const.mul (measurable_predictableVar μ ℱ d n))))
  have hZsuper : ∀ n (A : Set Ω), MeasurableSet[ℱ n] A →
      ∫⁻ ω in A, Z (n + 1) ω ∂μ ≤ ∫⁻ ω in A, Z n ω ∂μ := by
    intro n A hA
    obtain ⟨hint, hce⟩ := condExp_exp_mul_le_freedmanPhi (ℱ.le n)
      ((hd n).mono (ℱ.le (n + 1))).aestronglyMeasurable (hL2 n) (hc n) hM (hup n) hlam
    refine lintegral_set_exp_step_le (w := fun k ω ↦ c * μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω)
      (hZm n) (fun ω ↦ ?_)
      (measurable_const.mul (stronglyMeasurable_condExp (μ := μ) (m := ℱ n)
        (f := fun ω' ↦ (d n ω') ^ 2)).measurable)
      hint (hce.mono fun ω hω ↦ by simpa only [c, mul_assoc] using hω) hA
    dsimp only [Z]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, sum_range_succ,
      predictableVar_succ]
    congr 2
    ring
  have hinit : ∫⁻ ω, Z 0 ω ∂μ ≤ 1 := by
    simp [Z, predictableVar_zero]
  let a : ℝ := Real.exp (lam * t - c * v)
  have hville := ennreal_supermartingale_ville_real hZm hZsuper hinit (a := a) (Real.exp_pos _)
  rw [show a⁻¹ = Real.exp (-(lam * t - c * v)) from (Real.exp_neg _).symm] at hville
  have hsub : {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ⊆
      {ω | ∃ N, ENNReal.ofReal a ≤ Z N ω} := by
    intro ω ⟨N, hS, hV⟩
    refine ⟨N, ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)⟩
    have hc_nn : 0 ≤ c := by
      dsimp only [c]
      refine mul_nonneg ?_ (sq_nonneg lam)
      by_cases h0 : lam * M = 0
      · simp [freedmanPhi, h0]
      · simp only [freedmanPhi, h0, ↓reduceIte]
        exact div_nonneg (by linarith [Real.add_one_le_exp (lam * M)]) (sq_nonneg _)
    nlinarith [mul_le_mul_of_nonneg_left hS hlam, mul_le_mul_of_nonneg_left hV hc_nn]
  refine (measureReal_mono hsub).trans (hville.trans_eq ?_)
  congr 1
  dsimp only [c]
  ring

/-- **Sharp Bennett–Freedman inequality.** On any filtered probability space, martingale
differences with one-sided upper bound `d_k ≤ M` a.s. (`M > 0`) and `d_k ∈ L²` satisfy
`P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-(v / M²) · h(M t / v))`. -/
@[main_result, folklore]
theorem one_sided_bennett_freedman {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hL2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 < M) (hup : ∀ n, ∀ᵐ ω ∂μ, d n ω ≤ M)
    {v t : ℝ} (hv : 0 < v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ≤
      Real.exp (-(v / M ^ 2) * bennettH (M * t / v)) := by
  let u : ℝ := M * t / v
  have hu : 0 ≤ u := by positivity
  let lam : ℝ := Real.log (1 + u) / M
  have hlam : 0 ≤ lam := div_nonneg (Real.log_nonneg (by linarith)) hM.le
  have h := one_sided_freedman_exponential hd hL2 hc hM hup v t lam hlam
  refine h.trans_eq ?_
  congr 1
  by_cases ht0 : t = 0
  · subst ht0
    simp [u, lam, bennettH]
  have hlamM : lam * M = Real.log (1 + u) := div_mul_cancel₀ _ hM.ne'
  have hlog_pos : 0 < Real.log (1 + u) := Real.log_pos (by
    have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
    have : 0 < u := by dsimp [u]; positivity
    linarith)
  rw [hlamM]
  simp only [freedmanPhi, hlog_pos.ne', ↓reduceIte]
  rw [Real.exp_log (by linarith : 0 < 1 + u)]
  have hlog_ne : Real.log (1 + u) ≠ 0 := hlog_pos.ne'
  dsimp only [lam, u]
  have hval : -(Real.log (1 + M * t / v) / M) * t +
      (1 + M * t / v - 1 - Real.log (1 + M * t / v)) / Real.log (1 + M * t / v) ^ 2 *
        (Real.log (1 + M * t / v) / M) ^ 2 * v =
      -(v / M ^ 2) * bennettH (M * t / v) := by
    have hstep1 : (1 + M * t / v - 1 - Real.log (1 + M * t / v)) / Real.log (1 + M * t / v) ^ 2 *
        (Real.log (1 + M * t / v) / M) ^ 2 * v =
        (M * t / v - Real.log (1 + M * t / v)) * v / M ^ 2 := by
      have hL : Real.log (1 + M * t / v) ≠ 0 := hlog_ne
      set L := Real.log (1 + M * t / v)
      rw [show 1 + M * t / v - 1 - L = M * t / v - L by ring]
      field_simp [hM.ne', hL]
    rw [hstep1]
    dsimp only [bennettH]
    set L := Real.log (1 + M * t / v)
    field_simp [hM.ne', hv.ne']
    ring
  exact hval

/-- **Sharp one-sided Freedman inequality with exact classical constant `1/3`.**
For any filtered probability space, martingale differences with `d_k ≤ M` a.s. (`M ≥ 0`)
and `d_k ∈ L²` satisfy, for all `v ≥ 0` and `t ≥ 0`,
`P(∃ N, t ≤ ∑_{k<N} d_k ∧ V_N ≤ v) ≤ exp(-t² / (2 (v + M t / 3)))`. -/
@[main_result, folklore]
theorem one_sided_freedman_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hL2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 ≤ M) (hup : ∀ n, ∀ᵐ ω ∂μ, d n ω ≤ M)
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ≤
      Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp
  have htpos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
  -- If `v = 0`, then `V_N ≤ 0` forces every `d_k = 0` a.e. for `k < N`, so the event is null.
  by_cases hv0 : v = 0
  · subst hv0
    have hq_nn (k : ℕ) : ∀ᵐ ω ∂μ, 0 ≤ μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω :=
      condExp_nonneg (.of_forall fun ω ↦ sq_nonneg (d k ω))
    have hnull : μ {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ 0} = 0 := by
      refine measure_mono_null
        (t := (⋃ k : ℕ, {ω | μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω < 0}) ∪
              (⋃ k : ℕ, {ω | μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω ≤ 0 ∧ d k ω ≠ 0}))
        ?_ (measure_union_null ?_ ?_)
      · intro ω ⟨N, hS, hV⟩
        by_contra hnot
        simp only [mem_union, mem_iUnion, mem_ofPred_eq, not_or, not_exists, not_lt,
          not_and, not_not] at hnot
        have hsum_zero : ∑ k ∈ range N, μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω = 0 :=
          le_antisymm hV (sum_nonneg fun k _ ↦ hnot.1 k)
        have hterms_zero : ∀ k ∈ range N, μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω = 0 :=
          (sum_eq_zero_iff_of_nonneg fun k _ ↦ hnot.1 k).mp hsum_zero
        have hd_zero : ∑ k ∈ range N, d k ω = 0 :=
          sum_eq_zero fun k hk ↦ hnot.2 k (hterms_zero k hk).le
        linarith
      · exact measure_iUnion_null fun k ↦ by
          have h := ae_iff.mp (hq_nn k)
          simpa only [not_le] using h
      · refine measure_iUnion_null fun k ↦ ?_
        have hA : MeasurableSet[ℱ k] {ω | μ[fun ω' ↦ (d k ω') ^ 2 | ℱ k] ω ≤ 0} :=
          measurableSet_le (stronglyMeasurable_condExp (μ := μ) (m := ℱ k)
            (f := fun ω' ↦ (d k ω') ^ 2)).measurable measurable_const
        have h := ae_eq_zero_on_of_condExp_sq_le_zero (ℱ.le k) (hL2 k) hA (fun _ hω ↦ hω)
        have h' := ae_iff.mp h
        refine measure_mono_null (fun ω hω ↦ ?_) h'
        exact fun hcond ↦ hω.2 (hcond hω.1)
    simp [measureReal_def, hnull, (Real.exp_pos _).le]
  have hvpos : 0 < v := lt_of_le_of_ne hv (Ne.symm hv0)
  by_cases hM0 : M = 0
  · subst hM0
    have hzero (k : ℕ) : d k =ᵐ[μ] 0 := by
      have hint_neg : ∫ ω, d k ω ∂μ = 0 := by
        rw [← integral_condExp (ℱ.le k), integral_congr_ae (hc k)]; simp
      have hnonpos : ∀ᵐ ω ∂μ, 0 ≤ -d k ω := (hup k).mono fun ω hω ↦ by linarith
      have hneg0 : (fun ω ↦ -d k ω) =ᵐ[μ] 0 :=
        (integral_eq_zero_iff_of_nonneg_ae hnonpos ((hL2 k).integrable one_le_two).neg).mp
          (by rw [integral_neg, hint_neg, neg_zero])
      exact hneg0.mono fun ω hω ↦ neg_eq_zero.mp hω
    have hnull : μ {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} = 0 := by
      refine measure_mono_null (t := ⋃ k : ℕ, {ω | d k ω ≠ 0}) ?_ ?_
      · intro ω ⟨N, hS, _⟩
        by_contra hnot
        simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_not] at hnot
        have : ∑ k ∈ range N, d k ω = 0 := sum_eq_zero fun k _ ↦ hnot k
        linarith
      · exact measure_iUnion_null fun k ↦ ae_iff.mp (hzero k)
    simp [measureReal_def, hnull, (Real.exp_pos _).le]
  have hMpos : 0 < M := lt_of_le_of_ne hM (Ne.symm hM0)
  let D : ℝ := v + M * t / 3
  have hDpos : 0 < D := by dsimp [D]; positivity
  let lam : ℝ := t / D
  have hlam : 0 ≤ lam := div_nonneg ht hDpos.le
  have hlamM_pos : 0 < lam * M := by dsimp [lam]; positivity
  have hlamM_lt : lam * M < 3 := by
    dsimp only [lam, D]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hDpos]
    change t * M < 3 * (v + M * t / 3)
    linarith [hvpos]
  have h := one_sided_freedman_exponential hd hL2 hc hMpos hup v t lam hlam
  refine h.trans (Real.exp_le_exp.mpr ?_)
  have hphi := freedmanPhi_le_bernstein hlamM_pos hlamM_lt
  have h1 : freedmanPhi (lam * M) * lam ^ 2 * v ≤
      1 / (2 * (1 - lam * M / 3)) * lam ^ 2 * v := by
    gcongr
  have h2 : -lam * t + 1 / (2 * (1 - lam * M / 3)) * lam ^ 2 * v =
      -t ^ 2 / (2 * D) := by
    have hden : 1 - lam * M / 3 = v / D := by
      dsimp only [lam, D]
      field_simp [hDpos.ne']
      ring
    rw [hden]
    dsimp only [lam]
    field_simp [hDpos.ne', hvpos.ne']
    ring
  linarith

/-- **Sharp one-sided finite-horizon Bernstein inequality.**
If `d_k ≤ M` a.s. (`M ≥ 0`), `d_k ∈ L²`, `μ[d_k | ℱ_k] = 0` a.s., and
`μ[d_k² | ℱ_k] ≤ v_k` a.s., then
`P(t ≤ ∑_{k<N} d_k) ≤ exp(-t² / (2 (∑_{k<N} v_k + M t / 3)))`. -/
@[main_result, folklore]
theorem one_sided_bernstein_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hL2 : ∀ n, MemLp (d n) 2 μ)
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 ≤ M) (hup : ∀ n, ∀ᵐ ω ∂μ, d n ω ≤ M)
    (v : ℕ → ℝ) (hv_nn : ∀ n, 0 ≤ v n)
    (hv : ∀ n, μ[fun ω' ↦ (d n ω') ^ 2 | ℱ n] ≤ᵐ[μ] fun _ ↦ v n)
    (N : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ k ∈ range N, d k ω} ≤
      Real.exp (-t ^ 2 / (2 * ((∑ k ∈ range N, v k) + M * t / 3))) := by
  let V : ℝ := ∑ k ∈ range N, v k
  have hV_nn : 0 ≤ V := sum_nonneg fun k _ ↦ hv_nn k
  have hae_le : ∀ᵐ ω ∂μ, predictableVar μ ℱ d N ω ≤ V := by
    filter_upwards [ae_all_iff.mpr hv] with ω hω
    exact sum_le_sum fun k _ ↦ hω k
  have hle_prob : μ.real {ω | t ≤ ∑ k ∈ range N, d k ω} ≤
      μ.real {ω | ∃ n, t ≤ ∑ k ∈ range n, d k ω ∧ predictableVar μ ℱ d n ω ≤ V} := by
    have hsub : {ω | t ≤ ∑ k ∈ range N, d k ω} ∩ {ω | predictableVar μ ℱ d N ω ≤ V} ⊆
        {ω | ∃ n, t ≤ ∑ k ∈ range n, d k ω ∧ predictableVar μ ℱ d n ω ≤ V} :=
      fun ω ⟨hS, hV⟩ ↦ ⟨N, hS, hV⟩
    have hae_eq : ({ω | t ≤ ∑ k ∈ range N, d k ω} : Set Ω) =ᵐ[μ]
        ({ω | t ≤ ∑ k ∈ range N, d k ω} ∩ {ω | predictableVar μ ℱ d N ω ≤ V}) := by
      filter_upwards [hae_le] with ω hω
      simp [hω]
    rw [measureReal_congr hae_eq]
    exact measureReal_mono hsub
  exact hle_prob.trans (one_sided_freedman_sharp hd hL2 hc hM hup hV_nn ht)

/-- **Sharp two-sided Freedman inequality.** When `|d_k| ≤ M` a.s.,
`P(∃ N, t ≤ |∑_{k<N} d_k| ∧ V_N ≤ v) ≤ 2 exp(-t² / (2 (v + M t / 3)))`. -/
@[main_result, folklore]
theorem two_sided_freedman_sharp {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℕ mΩ} {d : ℕ → Ω → ℝ}
    (hd : ∀ n, StronglyMeasurable[ℱ (n + 1)] (d n))
    (hc : ∀ n, μ[d n | ℱ n] =ᵐ[μ] 0)
    {M : ℝ} (hM : 0 ≤ M) (hb : ∀ n, ∀ᵐ ω ∂μ, |d n ω| ≤ M)
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    μ.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableVar μ ℱ d N ω ≤ v} ≤
      2 * Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := by
  have hL2 (n : ℕ) : MemLp (d n) 2 μ :=
    MemLp.of_bound ((hd n).mono (ℱ.le (n + 1))).aestronglyMeasurable M
      ((hb n).mono fun ω hω ↦ by simpa [Real.norm_eq_abs] using hω)
  have hcneg (n : ℕ) : μ[fun ω ↦ -d n ω | ℱ n] =ᵐ[μ] 0 := by
    filter_upwards [condExp_neg (μ := μ) (d n) (ℱ n), hc n] with ω h1 h2
    change μ[fun ω ↦ -d n ω | ℱ n] ω = 0
    change μ[fun ω ↦ -d n ω | ℱ n] ω = -μ[d n | ℱ n] ω at h1
    rw [h1, h2]; simp
  have hpos := one_sided_freedman_sharp hd hL2 hc hM
    (fun n ↦ (hb n).mono fun ω hω ↦ (abs_le.mp hω).2) hv ht
  have hneg := one_sided_freedman_sharp (d := fun n ω ↦ -d n ω)
    (fun n ↦ (hd n).neg) (fun n ↦ (hL2 n).neg) hcneg hM
    (fun n ↦ (hb n).mono fun ω hω ↦ by linarith [(abs_le.mp hω).1]) hv ht
  have hVneg (N : ℕ) (ω : Ω) :
      predictableVar μ ℱ (fun n ω ↦ -d n ω) N ω = predictableVar μ ℱ d N ω := by
    simp [predictableVar]
  have hsub : {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableVar μ ℱ d N ω ≤ v} ⊆
      {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ∪
      {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧
        predictableVar μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v} := by
    intro ω ⟨N, hS, hV⟩
    rcases le_abs.mp hS with h | h
    · exact Or.inl ⟨N, h, hV⟩
    · exact Or.inr ⟨N, by simpa only [sum_neg_distrib] using h, by simpa only [hVneg] using hV⟩
  calc
    μ.real {ω | ∃ N, t ≤ |∑ k ∈ range N, d k ω| ∧ predictableVar μ ℱ d N ω ≤ v}
        ≤ μ.real ({ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} ∪
          {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧
            predictableVar μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v}) := measureReal_mono hsub
    _ ≤ μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, d k ω ∧ predictableVar μ ℱ d N ω ≤ v} +
        μ.real {ω | ∃ N, t ≤ ∑ k ∈ range N, -d k ω ∧
          predictableVar μ ℱ (fun n ω ↦ -d n ω) N ω ≤ v} := measureReal_union_le _ _
    _ ≤ Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) +
        Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := add_le_add hpos hneg
    _ = 2 * Real.exp (-t ^ 2 / (2 * (v + M * t / 3))) := by ring

end OptimizationDynamics
