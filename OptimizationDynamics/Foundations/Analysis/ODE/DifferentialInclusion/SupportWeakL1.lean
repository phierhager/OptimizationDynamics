/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Selection
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.MeasureTheory.Function.L2Space
import OptimizationDynamics.Foundations.Analysis.Normed.Module.EberleinSmulian
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.Castaing

/-!
# Support functions, Reverse Fatou, and Hilbert weak `L¹` compactness

Reusable analytic infrastructure for time-measurable differential inclusions and nonautonomous
Filippov systems:
1. Support-function calculus (`ODE.supportFun`), Hahn–Banach membership via dense dual subsets,
   upper semicontinuity under `UpperHemicontinuous`, and measurability via Castaing sequences.
2. `L¹`-dominated Reverse Fatou bound (`ODE.limsup_integral_le_integral_limsup`).
3. Weak `L¹` sequential compactness in arbitrary real Hilbert spaces
   (`ODE.exists_subseq_weakL1_hilbert`) via truncation `S_K = {t | m t ≤ K}`, Hilbert `L²`
   reflexivity, Cantor diagonalization, and an `ε / 3` tail argument.
-/

@[expose] public section

open Bornology Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal NNReal RealInnerProductSpace

namespace ODE

section SupportFunction

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Support function `σ(S, p) := sup_{v ∈ S} p(v)` of a set `S ⊆ E` at `p ∈ StrongDual ℝ E`. -/
noncomputable def supportFun (S : Set E) (p : StrongDual ℝ E) : ℝ :=
  sSup ((fun v ↦ p v) '' S)

lemma le_supportFun {S : Set E} {p : StrongDual ℝ E} {v : E} (hbdd : IsBounded S) (hv : v ∈ S) :
    p v ≤ supportFun S p := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  refine le_csSup ⟨‖p‖ * max R 0, ?_⟩ ⟨v, hv, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  have hwn : ‖w‖ ≤ max R 0 := by
    have := mem_closedBall.mp (hR hw)
    rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  exact (le_abs_self _).trans ((p.le_opNorm w).trans
    (mul_le_mul_of_nonneg_left hwn (norm_nonneg _)))

lemma supportFun_le_of_norm_le {S : Set E} (hne : S.Nonempty) {p : StrongDual ℝ E} {M : ℝ}
    (hM : ∀ v ∈ S, ‖v‖ ≤ M) : supportFun S p ≤ ‖p‖ * M := by
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  exact (le_abs_self _).trans ((p.le_opNorm v).trans (mul_le_mul_of_nonneg_left (hM v hv)
    (norm_nonneg _)))

lemma abs_supportFun_le_of_norm_le {S : Set E} (hne : S.Nonempty) {p : StrongDual ℝ E} {M : ℝ}
    (hM : ∀ v ∈ S, ‖v‖ ≤ M) : |supportFun S p| ≤ ‖p‖ * M := by
  obtain ⟨v₀, hv₀⟩ := hne
  have hbdd : IsBounded S := isBounded_closedBall.subset fun v hv ↦
    mem_closedBall.mpr (by rw [dist_zero_right]; exact hM v hv)
  have hhi : supportFun S p ≤ ‖p‖ * M := supportFun_le_of_norm_le ⟨v₀, hv₀⟩ hM
  have hlo : -(‖p‖ * M) ≤ supportFun S p := by
    have h1 : -(‖p‖ * M) ≤ p v₀ := by
      have := p.le_opNorm v₀
      have h2 := mul_le_mul_of_nonneg_left (hM v₀ hv₀) (norm_nonneg p)
      linarith [(abs_le.mp (this.trans h2)).1]
    exact h1.trans (le_supportFun hbdd hv₀)
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Hahn–Banach membership criterion for nonempty closed bounded convex sets via `supportFun`. -/
lemma mem_of_forall_le_supportFun {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (_hbdd : IsBounded S) {v : E}
    (h : ∀ p : StrongDual ℝ E, p v ≤ supportFun S p) : v ∈ S := by
  by_contra hnot
  obtain ⟨p, α, hα_gt, hα_lt⟩ := geometric_hahn_banach_closed_point hconv hclosed hnot
  have hsup : supportFun S p ≤ α := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    exact (hα_gt w hw).le
  linarith [h p]

/-- Hahn–Banach membership criterion testing only a dense subset of `StrongDual ℝ E`. -/
lemma mem_of_forall_dense_le_supportFun {S : Set E} (hne : S.Nonempty) (hclosed : IsClosed S)
    (hconv : Convex ℝ S) (hbdd : IsBounded S) {D : Set (StrongDual ℝ E)} (hD : Dense D)
    {v : E} (h : ∀ p ∈ D, p v ≤ supportFun S p) : v ∈ S := by
  refine mem_of_forall_le_supportFun hne hclosed hconv hbdd fun p ↦ ?_
  by_contra hgt
  push Not at hgt
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  let L : ℝ := max R 0 + ‖v‖ + 1
  have hL : 0 < L := by positivity
  let ε : ℝ := (p v - supportFun S p) / (2 * L)
  have hε : 0 < ε := div_pos (sub_pos.mpr hgt) (by positivity)
  obtain ⟨q, hqD, hqp⟩ := Metric.dense_iff.mp hD p ε hε
  have hdist : ‖q - p‖ < ε := by rwa [Metric.mem_ball, dist_eq_norm] at hqD
  have hM_le : ∀ w ∈ S, ‖w‖ ≤ max R 0 := fun w hw ↦ by
    have := mem_closedBall.mp (hR hw); rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hsup_diff : supportFun S q ≤ supportFun S p + max R 0 * ‖q - p‖ := by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨w, hw, rfl⟩
    have hdiff : q w - p w ≤ max R 0 * ‖q - p‖ := by
      calc q w - p w = (q - p) w := rfl
        _ ≤ |(q - p) w| := le_abs_self _
        _ ≤ ‖q - p‖ * ‖w‖ := (q - p).le_opNorm w
        _ ≤ ‖q - p‖ * max R 0 := mul_le_mul_of_nonneg_left (hM_le w hw) (norm_nonneg _)
        _ = max R 0 * ‖q - p‖ := mul_comm _ _
    linarith [le_supportFun hbdd hw (p := p)]
  have hv_diff : p v - q v ≤ ‖v‖ * ‖q - p‖ := by
    calc p v - q v = (p - q) v := rfl
      _ ≤ |(p - q) v| := le_abs_self _
      _ ≤ ‖p - q‖ * ‖v‖ := (p - q).le_opNorm v
      _ = ‖v‖ * ‖q - p‖ := by rw [norm_sub_rev]; ring
  have h_sum_lt : (max R 0 + ‖v‖) * ‖q - p‖ < p v - supportFun S p := by
    calc (max R 0 + ‖v‖) * ‖q - p‖
        ≤ L * ‖q - p‖ := mul_le_mul_of_nonneg_right (by dsimp only [L]; linarith) (norm_nonneg _)
      _ < L * ε := mul_lt_mul_of_pos_left hdist hL
      _ = (p v - supportFun S p) / 2 := by dsimp only [ε]; field_simp [hL.ne']
      _ < p v - supportFun S p := by linarith
  linarith [h q hqp]

/-- Upper hemicontinuity with compact values implies upper semicontinuity of `supportFun`. -/
lemma limsup_supportFun_le_of_upperHemicontinuous {F : E → Set E}
    (hUHC : UpperHemicontinuous F) (hcomp : ∀ x, IsCompact (F x)) (hne : ∀ x, (F x).Nonempty)
    {x : E} {u : ℕ → E} (hu : Tendsto u atTop (𝓝 x)) (p : StrongDual ℝ E)
    (h_lo : ∃ c : ℝ, ∀ᶠ n in atTop, c ≤ supportFun (F (u n)) p) :
    limsup (fun n ↦ supportFun (F (u n)) p) atTop ≤ supportFun (F x) p := by
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let U : Set E := {v : E | p v < supportFun (F x) p + ε}
  have hU_open : IsOpen U := isOpen_lt p.continuous continuous_const
  have hsub : F x ⊆ U := fun v hv ↦ by
    have := le_supportFun (hcomp x).isBounded hv (p := p)
    change p v < supportFun (F x) p + ε
    linarith
  have hev_F : ∀ᶠ n in atTop, F (u n) ⊆ U :=
    (hu.eventually ((upperHemicontinuous_iff.mp hUHC x) U (hU_open.mem_nhdsSet.mpr hsub))).mono
      fun _ h ↦ subset_of_mem_nhdsSet h
  have hev_le : ∀ᶠ n in atTop, supportFun (F (u n)) p ≤ supportFun (F x) p + ε :=
    hev_F.mono fun n hn ↦ csSup_le ((hne (u n)).image _) fun _ ⟨v, hv, heq⟩ ↦
      heq ▸ (hn hv).le
  obtain ⟨c, hc⟩ := h_lo
  have h_cb : IsCoboundedUnder (· ≤ ·) atTop (fun n ↦ supportFun (F (u n)) p) :=
    (show IsBoundedUnder (· ≥ ·) atTop (fun n ↦ supportFun (F (u n)) p) from
      ⟨c, by simpa only [eventually_map] using hc⟩).isCoboundedUnder_le
  exact limsup_le_of_le h_cb hev_le

/-- `supportFun (M t) p` equals the pointwise supremum over a Castaing sequence when `M t` is
bounded. -/
lemma supportFun_eq_iSup_of_castaing {Ω : Type*} {M : Ω → Set E} {c : ℕ → Ω → E} {t : Ω}
    (hne : (M t).Nonempty) (hbdd : IsBounded (M t))
    (hc_mem : ∀ n, c n t ∈ M t) (hc_dense : M t = closure (range fun n ↦ c n t))
    (p : StrongDual ℝ E) : supportFun (M t) p = ⨆ n : ℕ, p (c n t) := by
  obtain ⟨R, hR⟩ := hbdd.subset_closedBall 0
  have hM : ∀ v ∈ M t, ‖v‖ ≤ max R 0 := fun v hv ↦ by
    have := mem_closedBall.mp (hR hv); rw [dist_zero_right] at this
    exact this.trans (le_max_left _ _)
  have hbdd_range : BddAbove (range fun n : ℕ ↦ p (c n t)) := by
    refine ⟨‖p‖ * max R 0, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact (le_abs_self _).trans ((p.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM _ (hc_mem n)) (norm_nonneg _)))
  have hbdd_img : BddAbove ((fun v ↦ p v) '' M t) := by
    refine ⟨‖p‖ * max R 0, ?_⟩
    rintro _ ⟨v, hv, rfl⟩
    exact (le_abs_self _).trans ((p.le_opNorm _).trans
      (mul_le_mul_of_nonneg_left (hM v hv) (norm_nonneg _)))
  refine le_antisymm ?_ (ciSup_le fun n ↦ le_csSup hbdd_img ⟨c n t, hc_mem n, rfl⟩)
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨v, hv, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hv_cl : v ∈ closure (range fun n ↦ c n t) := hc_dense ▸ hv
  obtain ⟨_, ⟨n, rfl⟩, hdist⟩ := Metric.mem_closure_iff.mp hv_cl (ε / (‖p‖ + 1))
    (div_pos hε (by positivity))
  have hdiff : p v - p (c n t) ≤ ε := by
    calc p v - p (c n t) = p (v - c n t) := by rw [map_sub]
      _ ≤ |p (v - c n t)| := le_abs_self _
      _ ≤ ‖p‖ * ‖v - c n t‖ := p.le_opNorm _
      _ ≤ (‖p‖ + 1) * dist v (c n t) := by
          rw [dist_eq_norm]; nlinarith [norm_nonneg p, norm_nonneg (v - c n t)]
      _ ≤ (‖p‖ + 1) * (ε / (‖p‖ + 1)) := mul_le_mul_of_nonneg_left hdist.le (by positivity)
      _ = ε := mul_div_cancel₀ _ (by positivity)
  linarith [le_ciSup hbdd_range n]

/-- `IsEffrosMeasurable` with a.e. boundedness implies `AEMeasurable` of `t ↦ supportFun (M t) p`
via a Castaing representation. -/
lemma aemeasurable_supportFun_of_isEffrosMeasurable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [MeasurableSpace E] [BorelSpace E] [TopologicalSpace.SeparableSpace E]
    [CompleteSpace E] {M : Ω → Set E}
    (hne : ∀ t, (M t).Nonempty) (hclosed : ∀ t, IsClosed (M t))
    (heff : OptimizationDynamics.Correspondence.IsEffrosMeasurable M)
    (hbdd : ∀ᵐ t ∂μ, IsBounded (M t)) (p : StrongDual ℝ E) :
    AEMeasurable (fun t ↦ supportFun (M t) p) μ := by
  obtain ⟨c, hc_meas, hc_mem, hc_dense⟩ :=
    OptimizationDynamics.Correspondence.exists_castaing_seq hne hclosed heff
  have h_ae : (fun t ↦ supportFun (M t) p) =ᵐ[μ] (fun t ↦ ⨆ n : ℕ, p (c n t)) := by
    filter_upwards [hbdd] with t ht
    exact supportFun_eq_iSup_of_castaing (hne t) ht (fun n ↦ hc_mem n t) (hc_dense t) p
  exact (Measurable.iSup fun n ↦ p.continuous.measurable.comp (hc_meas n)).aemeasurable.congr
    h_ae.symm

end SupportFunction

section ReverseFatou

private lemma liminf_const_sub_eq {a : ℕ → ℝ} {c M : ℝ} (hbd : ∀ n, |a n| ≤ M) :
    liminf (fun n ↦ c - a n) atTop = c - limsup a atTop := by
  have h1 : IsBoundedUnder (· ≤ ·) atTop a :=
    ⟨M, by simpa only [eventually_map] using Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).2⟩
  have h2 : IsBoundedUnder (· ≥ ·) atTop a :=
    ⟨-M, by simpa only [eventually_map] using Eventually.of_forall fun n ↦ (abs_le.mp (hbd n)).1⟩
  have h3 : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ c - a n) :=
    ⟨c + M, by simpa only [eventually_map] using
      Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (hbd n)).1]⟩
  have h4 : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ c - a n) :=
    ⟨c - M, by simpa only [eventually_map] using
      Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (hbd n)).2]⟩
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hfreq : ∃ᶠ n in atTop, limsup a atTop - ε < a n := by
      by_contra hnot
      rw [Filter.not_frequently] at hnot
      push Not at hnot
      have hle := limsup_le_of_le h2.isCoboundedUnder_le hnot
      linarith
    have hfreq' : ∃ᶠ n in atTop, c - a n < c - limsup a atTop + ε :=
      hfreq.mono fun n hn ↦ by linarith
    exact liminf_le_of_frequently_le (hfreq'.mono fun _ h ↦ h.le) h4
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hev : ∀ᶠ n in atTop, a n < limsup a atTop + ε :=
      eventually_lt_of_limsup_lt (by linarith) h1
    have hev' : ∀ᶠ n in atTop, c - limsup a atTop - ε ≤ c - a n :=
      hev.mono fun n hn ↦ by linarith
    linarith [le_liminf_of_le h3.isCoboundedUnder_ge hev']

/-- Real-valued Reverse Fatou inequality for `L¹`-dominated sequences `|f n t| ≤ B t`. -/
lemma limsup_integral_le_integral_limsup {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} {B : Ω → ℝ} (hB : Integrable B μ)
    (hf_int : ∀ n, Integrable (f n) μ)
    (hf_bd : ∀ n, ∀ᵐ t ∂μ, |f n t| ≤ B t) :
    limsup (fun n ↦ ∫ t, f n t ∂μ) atTop ≤ ∫ t, limsup (fun n ↦ f n t) atTop ∂μ := by
  let g : Ω → ℝ := fun t ↦ limsup (fun n ↦ f n t) atTop
  have hB_nn : ∀ᵐ t ∂μ, 0 ≤ B t := (hf_bd 0).mono fun t ht ↦ (abs_nonneg _).trans ht
  have hg_meas : AEStronglyMeasurable g μ :=
    (AEMeasurable.limsup fun n ↦ (hf_int n).aestronglyMeasurable.aemeasurable).aestronglyMeasurable
  have hg_bd : ∀ᵐ t ∂μ, |g t| ≤ B t := by
    filter_upwards [ae_all_iff.mpr hf_bd] with t ht
    have hhi_b : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ f n t) :=
      ⟨-B t, by simpa only [eventually_map] using
        Eventually.of_forall fun n ↦ (abs_le.mp (ht n)).1⟩
    have hlo_b : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ f n t) :=
      ⟨B t, by simpa only [eventually_map] using
        Eventually.of_forall fun n ↦ (abs_le.mp (ht n)).2⟩
    have hhi : g t ≤ B t :=
      limsup_le_of_le hhi_b.isCoboundedUnder_le (Eventually.of_forall fun n ↦ (abs_le.mp (ht n)).2)
    have hlo : -B t ≤ g t :=
      le_limsup_of_frequently_le (Frequently.of_forall fun n ↦ (abs_le.mp (ht n)).1) hlo_b
    exact abs_le.mpr ⟨hlo, hhi⟩
  have hg_int : Integrable g μ := Integrable.mono hB hg_meas (by
    filter_upwards [hg_bd, hB_nn] with t ht hnn; rwa [Real.norm_eq_abs, Real.norm_of_nonneg hnn])
  have h_nn_n : ∀ n, ∀ᵐ t ∂μ, 0 ≤ B t - f n t := fun n ↦
    (hf_bd n).mono fun t ht ↦ by linarith [(abs_le.mp ht).2]
  have h_nn_g : ∀ᵐ t ∂μ, 0 ≤ B t - g t := hg_bd.mono fun t ht ↦ by linarith [(abs_le.mp ht).2]
  have h_lint : ∫⁻ t, ENNReal.ofReal (B t - g t) ∂μ ≤
      liminf (fun n ↦ ∫⁻ t, ENNReal.ofReal (B t - f n t) ∂μ) atTop := by
    have h_ae_eq : ∀ᵐ t ∂μ, ENNReal.ofReal (B t - g t) =
        liminf (fun n ↦ ENNReal.ofReal (B t - f n t)) atTop := by
      filter_upwards [ae_all_iff.mpr hf_bd] with t ht
      have h_eq : B t - g t = liminf (fun n ↦ B t - f n t) atTop :=
        (liminf_const_sub_eq (a := fun n ↦ f n t) (c := B t) (M := B t) ht).symm
      rw [h_eq]
      have h_b_lo : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ B t - f n t) :=
        ⟨0, by simpa only [eventually_map] using
          Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (ht n)).2]⟩
      have h_b_hi : IsBoundedUnder (· ≤ ·) atTop (fun n ↦ B t - f n t) :=
        ⟨2 * B t, by simpa only [eventually_map] using
          Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (ht n)).1]⟩
      refine le_antisymm ?_ ?_
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, hr1, hr2⟩ := exists_between hlt
        have h_pos_r : 0 < liminf (fun n ↦ B t - f n t) atTop := by
          by_contra h0; push Not at h0
          rw [ENNReal.ofReal_of_nonpos h0] at hr2; exact not_lt_zero hr2
        have hr_ne : r ≠ ⊤ := hr2.ne_top
        have h_lt : r.toReal < liminf (fun n ↦ B t - f n t) atTop := by
          have := (ENNReal.ofReal_toReal hr_ne).symm ▸ hr2
          exact (ENNReal.ofReal_lt_ofReal_iff h_pos_r).mp this
        have hev := eventually_lt_of_lt_liminf h_lt h_b_lo
        have hev' : ∀ᶠ n in atTop, r ≤ ENNReal.ofReal (B t - f n t) :=
          hev.mono fun n hn ↦ (ENNReal.ofReal_toReal hr_ne).symm ▸ ENNReal.ofReal_le_ofReal hn.le
        have h_cb : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ENNReal.ofReal (B t - f n t)) :=
          (show IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ENNReal.ofReal (B t - f n t)) from
            ⟨⊤, by simpa only [eventually_map] using
              Eventually.of_forall fun _ ↦ le_top⟩).isCoboundedUnder_ge
        exact not_le.mpr hr1 (le_liminf_of_le h_cb hev')
      · by_contra hlt
        push Not at hlt
        obtain ⟨r, hr1, hr2⟩ := exists_between hlt
        have hr_ne : r ≠ ⊤ := hr2.ne_top
        have h_r_lt : liminf (fun n ↦ B t - f n t) atTop < r.toReal := by
          have hr' : ENNReal.ofReal (liminf (fun n ↦ B t - f n t) atTop) <
              ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hr_ne).symm ▸ hr1
          exact (ENNReal.ofReal_lt_ofReal_iff_of_nonneg
            (le_liminf_of_le h_b_hi.isCoboundedUnder_ge
              (Eventually.of_forall fun n ↦ by linarith [(abs_le.mp (ht n)).2]))).mp hr'
        have hfreq : ∃ᶠ n in atTop, B t - f n t < r.toReal :=
          frequently_lt_of_liminf_lt h_b_hi.isCoboundedUnder_ge h_r_lt
        have hfreq' : ∃ᶠ n in atTop, ENNReal.ofReal (B t - f n t) ≤ r :=
          hfreq.mono fun n hn ↦ (ENNReal.ofReal_toReal hr_ne).symm ▸ ENNReal.ofReal_le_ofReal hn.le
        exact not_le.mpr hr2 (liminf_le_of_frequently_le hfreq')
    rw [lintegral_congr_ae h_ae_eq]
    exact MeasureTheory.lintegral_liminf_le' fun n ↦
      (hB.aestronglyMeasurable.sub (hf_int n).aestronglyMeasurable).aemeasurable.ennreal_ofReal
  have h_eq_g : ∫⁻ t, ENNReal.ofReal (B t - g t) ∂μ = ENNReal.ofReal (∫ t, (B t - g t) ∂μ) :=
    (ofReal_integral_eq_lintegral_ofReal (hB.sub hg_int) h_nn_g).symm
  have h_eq_n : ∀ n, ∫⁻ t, ENNReal.ofReal (B t - f n t) ∂μ =
      ENNReal.ofReal (∫ t, (B t - f n t) ∂μ) := fun n ↦
    (ofReal_integral_eq_lintegral_ofReal (hB.sub (hf_int n)) (h_nn_n n)).symm
  rw [h_eq_g] at h_lint
  simp_rw [h_eq_n] at h_lint
  have h_bd_int : ∀ n, |∫ t, f n t ∂μ| ≤ ∫ t, B t ∂μ := fun n ↦
    (norm_integral_le_integral_norm _).trans (integral_mono_ae (hf_int n).norm hB (hf_bd n))
  have h_real : ∫ t, (B t - g t) ∂μ ≤ liminf (fun n ↦ ∫ t, (B t - f n t) ∂μ) atTop := by
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have h_ev : ∀ᶠ n in atTop, ∫ t, (B t - g t) ∂μ - ε ≤ ∫ t, (B t - f n t) ∂μ := by
      by_cases h0 : ∫ t, (B t - g t) ∂μ - ε ≤ 0
      · exact Eventually.of_forall fun n ↦ h0.trans (integral_nonneg_of_ae (h_nn_n n))
      · push Not at h0
        have hlt : ENNReal.ofReal (∫ t, (B t - g t) ∂μ - ε) <
            liminf (fun n ↦ ENNReal.ofReal (∫ t, (B t - f n t) ∂μ)) atTop :=
          ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)).trans_le h_lint
        exact (eventually_lt_of_lt_liminf hlt).mono fun n hn ↦
          ((ENNReal.ofReal_lt_ofReal_iff_of_nonneg h0.le).mp hn).le
    have h_ub_n : ∀ n, ∫ t, (B t - f n t) ∂μ ≤ 2 * ∫ t, B t ∂μ := fun n ↦ by
      rw [integral_sub hB (hf_int n)]; linarith [(abs_le.mp (h_bd_int n)).1]
    have h_cb : IsCoboundedUnder (· ≥ ·) atTop (fun n ↦ ∫ t, (B t - f n t) ∂μ) :=
      (show IsBoundedUnder (· ≤ ·) atTop (fun n ↦ ∫ t, (B t - f n t) ∂μ) from
        ⟨2 * ∫ t, B t ∂μ, by simpa only [eventually_map] using Eventually.of_forall h_ub_n⟩
      ).isCoboundedUnder_ge
    linarith [le_liminf_of_le h_cb h_ev]
  rw [integral_sub hB hg_int] at h_real
  simp_rw [integral_sub hB (hf_int _)] at h_real
  rw [liminf_const_sub_eq (a := fun n ↦ ∫ t, f n t ∂μ) (c := ∫ t, B t ∂μ)
    (M := ∫ t, B t ∂μ) h_bd_int] at h_real
  linarith

end ReverseFatou

section WeakL1Compactness

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak `L¹` sequential compactness in real Hilbert spaces** for uniformly `L¹`-dominated
sequences `‖v n t‖ ≤ m t` on `[a, b]`. Proved by truncation `S_K = {t | m t ≤ K}`, Hilbert `L²`
reflexivity (`NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence`), Cantor
diagonalization, and an `ε / 3` tail argument. -/
lemma exists_subseq_weakL1_hilbert {a b : ℝ} (hab : a ≤ b) {m : ℝ → ℝ}
    (hm_int : IntegrableOn m (Icc a b)) (hm_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ m t)
    {v : ℕ → ℝ → H}
    (hv_meas : ∀ n, AEStronglyMeasurable (v n) (volume.restrict (Icc a b)))
    (hv_bd : ∀ n, ∀ᵐ t ∂volume.restrict (Icc a b), ‖v n t‖ ≤ m t) :
    ∃ (w : ℝ → H) (φ : ℕ → ℕ), StrictMono φ ∧
      IntegrableOn w (Icc a b) ∧
      (∀ᵐ t ∂volume.restrict (Icc a b), ‖w t‖ ≤ m t) ∧
      ∀ (g : ℝ → H), AEStronglyMeasurable g (volume.restrict (Icc a b)) →
        (∃ C : ℝ, ∀ᵐ t ∂volume.restrict (Icc a b), ‖g t‖ ≤ C) →
        Tendsto (fun j ↦ ∫ t in a..b, ⟪g t, v (φ j) t⟫) atTop
          (𝓝 (∫ t in a..b, ⟪g t, w t⟫)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  have : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by simp)
  let S : ℕ → Set ℝ := fun K ↦ {t : ℝ | m t ≤ (K : ℝ)}
  have hS_meas : ∀ K, NullMeasurableSet (S K) μ := fun K ↦
    hm_int.aestronglyMeasurable.aemeasurable.nullMeasurable measurableSet_Iic
  have htrunc_mem : ∀ (K n : ℕ), MemLp ((S K).indicator (v n)) 2 μ := fun K n ↦ by
    refine MemLp.of_bound ((hv_meas n).indicator₀ (hS_meas K)) (K : ℝ) ?_
    filter_upwards [hv_bd n] with t ht
    by_cases htS : t ∈ S K
    · rw [indicator_of_mem htS]; exact ht.trans htS
    · rw [indicator_of_notMem htS, norm_zero]; positivity
  let trunc : ℕ → ℕ → Lp H 2 μ := fun K n ↦ (htrunc_mem K n).toLp ((S K).indicator (v n))
  have hstep : ∀ K (φ : ℕ → ℕ), StrictMono φ →
      ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∃ L_K : Lp H 2 μ,
        Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) (trunc K (φ (ψ j)))) atTop
          (𝓝 (toWeakSpace ℝ (Lp H 2 μ) L_K)) := by
    intro K φ _
    have hbdd : IsBounded (range fun n ↦ trunc K (φ n)) := by
      refine (isBounded_closedBall (x := (0 : Lp H 2 μ))
        (r := (K : ℝ) * (μ univ).toReal ^ ((1 : ℝ) / 2))).subset ?_
      rintro _ ⟨n, rfl⟩
      rw [mem_closedBall, dist_zero_right, Lp.norm_def]
      have h_e : eLpNorm (trunc K (φ n)) 2 μ ≤
          ENNReal.ofReal (K : ℝ) * μ univ ^ ((1 : ℝ) / 2) := by
        have h1 := eLpNorm_le_of_ae_bound (p := 2) (μ := μ)
          ((hv_meas (φ n)).indicator₀ (hS_meas K)) (C := (K : ℝ)) (by
            filter_upwards [hv_bd (φ n)] with t ht
            by_cases htS : t ∈ S K
            · rw [indicator_of_mem htS]; exact ht.trans htS
            · rw [indicator_of_notMem htS, norm_zero]; positivity)
        have h2 : eLpNorm (trunc K (φ n)) 2 μ = eLpNorm ((S K).indicator (v (φ n))) 2 μ :=
          eLpNorm_congr_ae (htrunc_mem K (φ n)).coeFn_toLp
        rw [h2, mul_comm]
        simpa using h1
      have h_fin : ENNReal.ofReal (K : ℝ) * μ univ ^ ((1 : ℝ) / 2) ≠ ⊤ :=
        ENNReal.mul_ne_top ENNReal.ofReal_ne_top
          (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top μ univ))
      calc (eLpNorm (trunc K (φ n)) 2 μ).toReal
          ≤ (ENNReal.ofReal (K : ℝ) * μ univ ^ ((1 : ℝ) / 2)).toReal :=
            ENNReal.toReal_mono h_fin h_e
        _ = (K : ℝ) * (μ univ).toReal ^ ((1 : ℝ) / 2) := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_rpow]
    obtain ⟨L_K, ψ, hψ, hlim⟩ :=
      NormedSpace.IsReflexive.boundedSequence_weakly_convergent_subsequence hbdd
    exact ⟨ψ, hψ, L_K, hlim⟩
  obtain ⟨φ, hφ, hweak_ex⟩ : ∃ (φ : ℕ → ℕ), StrictMono φ ∧ ∀ K : ℕ, ∃ L_K : Lp H 2 μ,
      Tendsto (fun j ↦ toWeakSpace ℝ (Lp H 2 μ) (trunc K (φ j))) atTop
        (𝓝 (toWeakSpace ℝ (Lp H 2 μ) L_K)) := by
    classical
    let stepFn : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} → {ρ : ℕ → ℕ // StrictMono ρ} := fun K prev ↦
      let h := hstep K prev.1 prev.2
      ⟨prev.1 ∘ h.choose, prev.2.comp h.choose_spec.1⟩
    let seq : ℕ → {ψ : ℕ → ℕ // StrictMono ψ} := Nat.rec ⟨id, strictMono_id⟩ stepFn
    let φ : ℕ → ℕ := fun n ↦ (seq (n + 1)).1 n
    have hφ_strict : StrictMono φ := by
      refine strictMono_nat_of_lt_succ fun n ↦ ?_
      let ψ' := (hstep (n + 1) (seq (n + 1)).1 (seq (n + 1)).2).choose
      have hψ' : StrictMono ψ' := (hstep (n + 1) (seq (n + 1)).1 (seq (n + 1)).2).choose_spec.1
      change (seq (n + 1)).1 n < (seq (n + 1)).1 (ψ' (n + 1))
      exact (seq (n + 1)).2 (lt_of_lt_of_le (Nat.lt_succ_self n) (hψ'.id_le (n + 1)))
    have hseq_sub : ∀ k m, k ≤ m → ∃ ρ : ℕ → ℕ, StrictMono ρ ∧ (seq m).1 = (seq k).1 ∘ ρ := by
      intro k m hkm
      induction hkm with
      | refl => exact ⟨id, strictMono_id, rfl⟩
      | @step m _ ih =>
        obtain ⟨ρ, hρ, heq⟩ := ih
        let ψ' := (hstep m (seq m).1 (seq m).2).choose
        have hψ' : StrictMono ψ' := (hstep m (seq m).1 (seq m).2).choose_spec.1
        exact ⟨ρ ∘ ψ', hρ.comp hψ', by
          change (seq m).1 ∘ ψ' = (seq k).1 ∘ (ρ ∘ ψ'); rw [heq]; rfl⟩
    refine ⟨φ, hφ_strict, fun K ↦ ?_⟩
    obtain ⟨L_K, hL_K⟩ := (hstep K (seq K).1 (seq K).2).choose_spec.2
    refine ⟨L_K, ?_⟩
    rw [tendsto_toWeakSpace_iff] at hL_K ⊢
    intro f
    have hLf := hL_K f
    rw [Metric.tendsto_atTop] at hLf ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hLf ε hε
    refine ⟨max N K, fun n hn ↦ ?_⟩
    have hnK : K ≤ n := (le_max_right N K).trans hn
    have hnN : N ≤ n := (le_max_left N K).trans hn
    obtain ⟨ρ, hρ, heq⟩ := hseq_sub (K + 1) (n + 1) (by omega)
    have hφn : φ n = (seq (K + 1)).1 (ρ n) := by
      change (seq (n + 1)).1 n = (seq (K + 1)).1 (ρ n); rw [heq]; rfl
    rw [hφn]
    exact hN (ρ n) (hnN.trans (hρ.id_le n))
  choose L hL using hweak_ex
  have hL_inner : ∀ K (g : Lp H 2 μ),
      Tendsto (fun j ↦ ∫ t, ⟪g t, (S K).indicator (v (φ j)) t⟫ ∂μ) atTop
        (𝓝 (∫ t, ⟪g t, L K t⟫ ∂μ)) := by
    intro K g
    have h := (tendsto_toWeakSpace_iff.mp (hL K)) (InnerProductSpace.toDual ℝ (Lp H 2 μ) g)
    have h_eq_j : ∀ j, (InnerProductSpace.toDual ℝ (Lp H 2 μ) g) (trunc K (φ j)) =
        ∫ t, ⟪g t, (S K).indicator (v (φ j)) t⟫ ∂μ := fun j ↦ by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [(htrunc_mem K (φ j)).coeFn_toLp] with t ht; rw [ht]
    have h_eq_L : (InnerProductSpace.toDual ℝ (Lp H 2 μ) g) (L K) =
        ∫ t, ⟪g t, L K t⟫ ∂μ := by
      rw [InnerProductSpace.toDual_apply_apply, L2.inner_def]
    simpa only [h_eq_j, h_eq_L] using h
  have hL_bd : ∀ K : ℕ, ∀ᵐ t ∂μ, ‖L K t‖ ≤ (S K).indicator m t := by
    intro K
    let B : Set (Lp H 2 μ) := {u | ∀ᵐ t ∂μ, ‖u t‖ ≤ (S K).indicator m t}
    have hB_conv : Convex ℝ B := fun u₁ hu₁ u₂ hu₂ α β hα hβ hsum ↦ by
      change ∀ᵐ t ∂μ, ‖(α • u₁ + β • u₂) t‖ ≤ (S K).indicator m t
      filter_upwards [Lp.coeFn_add (α • u₁) (β • u₂), Lp.coeFn_smul α u₁,
        Lp.coeFn_smul β u₂, hu₁, hu₂] with t hadd hsm₁ hsm₂ h1 h2
      rw [hadd, Pi.add_apply, hsm₁, hsm₂, Pi.smul_apply, Pi.smul_apply]
      calc ‖α • u₁ t + β • u₂ t‖ ≤ ‖α • u₁ t‖ + ‖β • u₂ t‖ := norm_add_le _ _
        _ = α * ‖u₁ t‖ + β * ‖u₂ t‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ]
        _ ≤ α * (S K).indicator m t + β * (S K).indicator m t := by nlinarith
        _ = (S K).indicator m t := by rw [← add_mul, hsum, one_mul]
    have hB_cl : IsClosed B := by
      refine isSeqClosed_iff_isClosed.mp fun u u₀ hu hlim ↦ ?_
      have hmeas_lim := MeasureTheory.tendstoInMeasure_of_tendsto_Lp hlim
      obtain ⟨ψ, _, hae⟩ := hmeas_lim.exists_seq_tendsto_ae
      filter_upwards [hae, ae_all_iff.mpr fun k ↦ hu (ψ k)] with t ht hbd_k
      exact le_of_tendsto ht.norm (Eventually.of_forall hbd_k)
    have hmem : ∀ j, trunc K (φ j) ∈ B := fun j ↦ by
      filter_upwards [(htrunc_mem K (φ j)).coeFn_toLp, hv_bd (φ j)] with t ht hbd
      rw [ht]; by_cases htS : t ∈ S K <;> simp [htS, hbd]
    exact hB_conv.mem_of_tendsto_toWeakSpace hB_cl (Eventually.of_forall hmem) (hL K)
  have hL_compat : ∀ K₁ K₂ : ℕ, K₁ ≤ K₂ →
      ∀ᵐ t ∂μ, t ∈ S K₁ → L K₁ t = L K₂ t := by
    intro K₁ K₂ h12
    have hsub : S K₁ ⊆ S K₂ := fun t (ht : m t ≤ K₁) ↦
      show m t ≤ K₂ from ht.trans (Nat.cast_le.mpr h12)
    have hg_mem : MemLp ((S K₁).indicator (fun s ↦ L K₁ s - L K₂ s)) 2 μ :=
      ((Lp.memLp (L K₁)).sub (Lp.memLp (L K₂))).mono
        (((Lp.aestronglyMeasurable (L K₁)).sub (Lp.aestronglyMeasurable (L K₂))).indicator₀
          (hS_meas K₁))
        (Eventually.of_forall fun t ↦ by by_cases ht : t ∈ S K₁ <;> simp [ht])
    let g : Lp H 2 μ := hg_mem.toLp _
    have h_eq : ∀ j, ∫ t, ⟪g t, (S K₁).indicator (v (φ j)) t⟫ ∂μ =
        ∫ t, ⟪g t, (S K₂).indicator (v (φ j)) t⟫ ∂μ := fun j ↦ by
      refine integral_congr_ae ?_
      filter_upwards [hg_mem.coeFn_toLp] with t ht
      rw [ht]
      by_cases htS : t ∈ S K₁
      · simp [htS, hsub htS]
      · simp [htS]
    have h_lim_eq : ∫ t, ⟪g t, L K₁ t⟫ ∂μ = ∫ t, ⟪g t, L K₂ t⟫ ∂μ :=
      tendsto_nhds_unique (hL_inner K₁ g) (by simpa only [h_eq] using hL_inner K₂ g)
    have h_norm_int : ∫ t, ‖(S K₁).indicator (fun s ↦ L K₁ s - L K₂ s) t‖ ^ 2 ∂μ = 0 := by
      have h_i1 : Integrable (fun t ↦ ⟪g t, L K₁ t⟫) μ := L2.integrable_inner g (L K₁)
      have h_i2 : Integrable (fun t ↦ ⟪g t, L K₂ t⟫) μ := L2.integrable_inner g (L K₂)
      have h_congr : ∫ t, ‖(S K₁).indicator (fun s ↦ L K₁ s - L K₂ s) t‖ ^ 2 ∂μ =
          ∫ t, ⟪g t, L K₁ t - L K₂ t⟫ ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp] with t ht
        rw [ht]; by_cases htS : t ∈ S K₁ <;> simp [htS]
      rw [h_congr, show (fun t ↦ ⟪g t, L K₁ t - L K₂ t⟫) =
        fun t ↦ ⟪g t, L K₁ t⟫ - ⟪g t, L K₂ t⟫ by ext t; rw [inner_sub_right],
        integral_sub h_i1 h_i2, h_lim_eq, sub_self]
    have h_int_sq : Integrable (fun t ↦ ‖(S K₁).indicator (fun s ↦ L K₁ s - L K₂ s) t‖ ^ 2) μ :=
      hg_mem.norm.integrable_sq
    have h_ae_zero := (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) h_int_sq).mp h_norm_int
    filter_upwards [h_ae_zero] with t ht htS
    simp only [indicator_of_mem htS, Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at ht
    exact sub_eq_zero.mp ht
  let w : ℝ → H := fun t ↦ L ⌈m t⌉₊ t
  have hw_eq : ∀ K : ℕ, ∀ᵐ t ∂μ, t ∈ S K → w t = L K t := fun K ↦ by
    filter_upwards [ae_all_iff.mpr fun K₁ ↦ ae_all_iff.mpr fun K₂ ↦
      ae_all_iff.mpr fun h ↦ hL_compat K₁ K₂ h] with t ht htS
    exact ht ⌈m t⌉₊ K (Nat.ceil_le.mpr htS) (Nat.le_ceil (m t))
  have hw_meas : AEStronglyMeasurable w μ := by
    let D : ℕ → Set ℝ := fun K ↦ {t : ℝ | ⌈m t⌉₊ = K}
    have hD_meas : ∀ K, NullMeasurableSet (D K) μ := fun K ↦
      ((Monotone.measurable (fun _ _ h ↦ Nat.ceil_mono h)).comp_aemeasurable
        hm_int.aestronglyMeasurable.aemeasurable).nullMeasurable (measurableSet_singleton K)
    have h_part : ∀ n : ℕ, AEStronglyMeasurable
        (fun t ↦ ∑ K ∈ Finset.range n, (D K).indicator (L K) t) μ := fun n ↦
      Finset.aestronglyMeasurable_fun_sum _ fun K _ ↦
        (Lp.aestronglyMeasurable (L K)).indicator₀ (hD_meas K)
    refine aestronglyMeasurable_of_tendsto_ae atTop h_part (Eventually.of_forall fun t ↦ ?_)
    refine tendsto_atTop_of_eventually_const (i₀ := ⌈m t⌉₊ + 1) fun n hn ↦ ?_
    rw [Finset.sum_eq_single ⌈m t⌉₊]
    · simp [w, D]
    · intro K _ hK; simp [D, Ne.symm hK]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  have hw_bd : ∀ᵐ t ∂μ, ‖w t‖ ≤ m t := by
    filter_upwards [ae_all_iff.mpr hw_eq, ae_all_iff.mpr hL_bd] with t ht hbd
    rw [ht ⌈m t⌉₊ (Nat.le_ceil (m t))]
    simpa [S, Nat.le_ceil (m t)] using hbd ⌈m t⌉₊
  have hw_int : IntegrableOn w (Icc a b) := Integrable.mono hm_int hw_meas (by
    filter_upwards [hw_bd, hm_nn] with t ht hnn; rwa [Real.norm_of_nonneg hnn])
  refine ⟨w, φ, hφ, hw_int, hw_bd, fun g hg ⟨C, hC⟩ ↦ ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  let C' : ℝ := max C 0
  have hC' : 0 ≤ C' := le_max_right _ _
  have hC_pos : 0 < C' + 1 := by positivity
  have htail_tend : Tendsto (fun K : ℕ ↦ ∫ t, (S K)ᶜ.indicator m t ∂μ) atTop (𝓝 0) := by
    rw [show (0 : ℝ) = ∫ _t, (0 : ℝ) ∂μ by simp]
    refine tendsto_integral_of_dominated_convergence m
      (fun K ↦ hm_int.aestronglyMeasurable.indicator₀ (hS_meas K).compl) hm_int
      (fun K ↦ by
        filter_upwards [hm_nn] with t hnn
        by_cases htS : t ∈ (S K)ᶜ
        · simp [htS, abs_of_nonneg hnn]
        · simp [htS, hnn])
      (Eventually.of_forall fun t ↦
        tendsto_atTop_of_eventually_const (i₀ := ⌈m t⌉₊) fun K hK ↦ by
          have htS : t ∈ S K := (Nat.le_ceil (m t)).trans (by exact_mod_cast hK)
          simp [htS])
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / (3 * (C' + 1)))
    (div_pos hε (by positivity))
  have hK_tail : ∫ t, (S K)ᶜ.indicator m t ∂μ < ε / (3 * (C' + 1)) := by
    have hnn : 0 ≤ ∫ t, (S K)ᶜ.indicator m t ∂μ := integral_nonneg_of_ae (by
      filter_upwards [hm_nn] with t h0; by_cases htS : t ∈ (S K)ᶜ <;> simp [htS, h0])
    simpa [Real.dist_eq, abs_of_nonneg hnn] using hK K le_rfl
  have hgK_mem : MemLp ((S K).indicator g) 2 μ := by
    refine MemLp.of_bound (hg.indicator₀ (hS_meas K)) C' ?_
    filter_upwards [hC] with t ht
    by_cases htS : t ∈ S K
    · rw [indicator_of_mem htS]; exact ht.trans (le_max_left _ _)
    · rw [indicator_of_notMem htS, norm_zero]; exact hC'
  let gK : Lp H 2 μ := hgK_mem.toLp ((S K).indicator g)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hL_inner K gK) (ε / 3) (by positivity)
  refine ⟨N, fun j hj ↦ ?_⟩
  have h_mid_j : |∫ t, ⟪gK t, (S K).indicator (v (φ j)) t⟫ ∂μ - ∫ t, ⟪gK t, L K t⟫ ∂μ| < ε / 3 := by
    simpa [Real.dist_eq] using hN j hj
  have h_eq_j_in : ∫ t, ⟪gK t, (S K).indicator (v (φ j)) t⟫ ∂μ =
      ∫ t, (S K).indicator (fun s ↦ ⟪g s, v (φ j) s⟫) t ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgK_mem.coeFn_toLp] with t ht
    rw [ht]; by_cases htS : t ∈ S K <;> simp [htS]
  have h_eq_w_in : ∫ t, ⟪gK t, L K t⟫ ∂μ =
      ∫ t, (S K).indicator (fun s ↦ ⟪g s, w s⟫) t ∂μ := by
    refine integral_congr_ae ?_
    filter_upwards [hgK_mem.coeFn_toLp, hw_eq K] with t ht heq
    rw [ht]; by_cases htS : t ∈ S K <;> simp [htS, heq]
  have h_int_j : Integrable (fun t ↦ ⟪g t, v (φ j) t⟫) μ :=
    Integrable.mono (hm_int.const_mul C') (hg.inner (hv_meas (φ j))) (by
      filter_upwards [hC, hv_bd (φ j), hm_nn] with t hgt hvt hnn
      calc ‖⟪g t, v (φ j) t⟫‖ ≤ ‖g t‖ * ‖v (φ j) t‖ := norm_inner_le_norm _ _
        _ ≤ C' * m t := mul_le_mul (hgt.trans (le_max_left _ _)) hvt (norm_nonneg _) hC'
        _ = ‖C' * m t‖ := (Real.norm_of_nonneg (mul_nonneg hC' hnn)).symm)
  have h_int_w : Integrable (fun t ↦ ⟪g t, w t⟫) μ :=
    Integrable.mono (hm_int.const_mul C') (hg.inner hw_meas) (by
      filter_upwards [hC, hw_bd, hm_nn] with t hgt hwt hnn
      calc ‖⟪g t, w t⟫‖ ≤ ‖g t‖ * ‖w t‖ := norm_inner_le_norm _ _
        _ ≤ C' * m t := mul_le_mul (hgt.trans (le_max_left _ _)) hwt (norm_nonneg _) hC'
        _ = ‖C' * m t‖ := (Real.norm_of_nonneg (mul_nonneg hC' hnn)).symm)
  have h_tail_bound : ∀ {u : ℝ → H}, Integrable (fun t ↦ ⟪g t, u t⟫) μ →
      (∀ᵐ t ∂μ, ‖u t‖ ≤ m t) →
      |∫ t, (S K)ᶜ.indicator (fun s ↦ ⟪g s, u s⟫) t ∂μ| < ε / 3 := fun {u} h_int h_bd ↦ by
    calc |∫ t, (S K)ᶜ.indicator (fun s ↦ ⟪g s, u s⟫) t ∂μ|
        ≤ ∫ t, ‖(S K)ᶜ.indicator (fun s ↦ ⟪g s, u s⟫) t‖ ∂μ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ t, C' * (S K)ᶜ.indicator m t ∂μ :=
          integral_mono_ae (h_int.indicator₀ (hS_meas K).compl).norm
            ((hm_int.indicator₀ (hS_meas K).compl).const_mul C') (by
              filter_upwards [hC, h_bd] with t hgt hut
              by_cases htS : t ∈ (S K)ᶜ
              · simp only [indicator_of_mem htS]
                exact (norm_inner_le_norm _ _).trans
                  (mul_le_mul (hgt.trans (le_max_left _ _)) hut (norm_nonneg _) hC')
              · simp [htS])
      _ = C' * ∫ t, (S K)ᶜ.indicator m t ∂μ := integral_const_mul _ _
      _ ≤ (C' + 1) * ∫ t, (S K)ᶜ.indicator m t ∂μ :=
          mul_le_mul_of_nonneg_right (by linarith) (integral_nonneg_of_ae (by
            filter_upwards [hm_nn] with t h0; by_cases htS : t ∈ (S K)ᶜ <;> simp [htS, h0]))
      _ < (C' + 1) * (ε / (3 * (C' + 1))) := mul_lt_mul_of_pos_left hK_tail hC_pos
      _ = ε / 3 := by field_simp [hC_pos.ne']
  have h_split : ∀ {u : ℝ → H}, Integrable (fun t ↦ ⟪g t, u t⟫) μ →
      ∫ t, ⟪g t, u t⟫ ∂μ =
      (∫ t, (S K).indicator (fun s ↦ ⟪g s, u s⟫) t ∂μ) +
      (∫ t, (S K)ᶜ.indicator (fun s ↦ ⟪g s, u s⟫) t ∂μ) := fun {u} h_int ↦ by
    rw [← integral_add (h_int.indicator₀ (hS_meas K)) (h_int.indicator₀ (hS_meas K).compl)]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases htS : t ∈ S K <;> simp [htS]
  have h_int_eq_j : ∫ t in a..b, ⟪g t, v (φ j) t⟫ = ∫ t, ⟪g t, v (φ j) t⟫ ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  have h_int_eq_w : ∫ t in a..b, ⟪g t, w t⟫ = ∫ t, ⟪g t, w t⟫ ∂μ := by
    rw [intervalIntegral.integral_of_le hab, MeasureTheory.integral_Icc_eq_integral_Ioc]
  rw [Real.dist_eq, h_int_eq_j, h_int_eq_w, h_split h_int_j, h_split h_int_w]
  rw [h_eq_j_in, h_eq_w_in] at h_mid_j
  have h1 := abs_lt.mp h_mid_j
  have h2 := abs_lt.mp (h_tail_bound h_int_j (hv_bd (φ j)))
  have h3 := abs_lt.mp (h_tail_bound h_int_w hw_bd)
  rw [abs_lt]; constructor <;> linarith

end WeakL1Compactness

end ODE
