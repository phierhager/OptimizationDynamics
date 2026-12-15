/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Local weighted Minty failure for fractional-linear fields

The construction uses coefficient and stationary-profile assumptions only;
auction distributions, bidder counts, and equilibrium specializations are absent.

Mathematical source: Bichler, Hierhager and Höhener,
Global Last-Iterate Convergence of Symmetric Gradient Play in Möbius Pricing Games,
local weighted Minty obstruction. Ported from the companion development.
-/

@[expose] public section

namespace OptimizationDynamics.Game.MobiusPricing

open Set Filter MeasureTheory intervalIntegral Metric
open scoped Topology

/-- The domain on which the local weight in the procurement obstruction is specified. -/
def mintyWeightDomain : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Ioo (0 : ℝ) 1 ∧ p.1 < p.2 ∧ p.2 < 1}

private noncomputable def mintyBump : ContDiffBump (1 / 2 : ℝ) where
  rIn := 1 / 8
  rOut := 1 / 4
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

private theorem mintyBump_support : tsupport (mintyBump : ℝ → ℝ) ⊆ Ioo 0 1 := by
  rw [mintyBump.tsupport_eq]
  intro x hx
  change dist x (1 / 2 : ℝ) ≤ 1 / 4 at hx
  rw [Real.dist_eq, abs_le] at hx
  exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

private theorem mintyBump_one : mintyBump (1 / 2) = 1 := by
  apply mintyBump.one_of_mem_closedBall
  change dist (1 / 2 : ℝ) (1 / 2) ≤ 1 / 8
  norm_num

private theorem zero_and_deriv_zero_of_notMem_tsupport {g : ℝ → ℝ} {x : ℝ}
    (hx : x ∉ tsupport g) : g x = 0 ∧ deriv g x = 0 := by
  have he : g =ᶠ[𝓝 x] fun _ ↦ 0 := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
    by_contra h
    exact hy (subset_closure h)
  exact ⟨he.eq_of_nhds, by simpa using he.deriv_eq⟩

/-- A nonnegative smooth bump of any prescribed small slope, with a point at
which both its height and the magnitude of its slope are positive. -/
private theorem exists_mintyBump {r : ℝ} (hr : 0 < r) :
    ∃ φ : ℝ → ℝ, ContDiff ℝ 1 φ ∧ (∀ x, 0 ≤ φ x) ∧
      (∀ x, φ x ≤ 1) ∧ (∀ x, |deriv φ x| ≤ r) ∧
      (∀ x ∉ Ioo (0 : ℝ) 1, φ x = 0 ∧ deriv φ x = 0) ∧
      ∃ x ∈ Ioo (0 : ℝ) 1, 0 < φ x ∧ deriv φ x ≠ 0 := by
  have hb : ContDiff ℝ 1 (mintyBump : ℝ → ℝ) := mintyBump.contDiff
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (f := deriv (mintyBump : ℝ → ℝ)) (s := Icc (0 : ℝ) 1)
    (hb.continuous_deriv (by simp)).continuousOn
  let k := min 1 (r / (max M 0 + 1))
  have hK : 0 < max M 0 + 1 := by positivity
  have hk : 0 < k := lt_min one_pos (div_pos hr hK)
  have hk1 : k ≤ 1 := min_le_left _ _
  let φ : ℝ → ℝ := fun x ↦ k * mintyBump x
  have hc : ContDiff ℝ 1 φ := contDiff_const.mul hb
  have hd (x : ℝ) : deriv φ x = k * deriv (mintyBump : ℝ → ℝ) x :=
    ((hb.differentiable (by simp) x).hasDerivAt.const_mul k).deriv
  have hzero : ∀ x ∉ Ioo (0 : ℝ) 1, φ x = 0 ∧ deriv φ x = 0 := by
    intro x hx
    obtain ⟨hz, hz'⟩ := zero_and_deriv_zero_of_notMem_tsupport
      (fun h ↦ hx (mintyBump_support h))
    simp [φ, hz, hd, hz']
  refine ⟨φ, hc, fun x ↦ mul_nonneg hk.le mintyBump.nonneg, ?_, ?_, hzero, ?_⟩
  · intro x
    exact (mul_le_of_le_one_right hk.le mintyBump.le_one).trans hk1
  · intro x
    by_cases hx : x ∈ Ioo (0 : ℝ) 1
    · have hbd := hM x (Ioo_subset_Icc_self hx)
      rw [Real.norm_eq_abs] at hbd
      have hkK : k * (max M 0 + 1) ≤ r :=
        (le_div_iff₀ hK).mp (min_le_right _ _)
      rw [hd, abs_mul, abs_of_pos hk]
      exact (mul_le_mul_of_nonneg_left (hbd.trans (by linarith [le_max_left M 0])) hk.le).trans hkK
    · simpa [(hzero x hx).2] using hr.le
  · have hhalf : φ (1 / 2) = k := by
      change k * mintyBump (1 / 2) = k
      rw [mintyBump_one, mul_one]
    have h1 := (hzero 1 (by simp)).1
    obtain ⟨x, hx, hx'⟩ := exists_deriv_eq_slope φ (show (1 / 2 : ℝ) < 1 by norm_num)
      hc.continuous.continuousOn (hc.differentiable (by simp)).differentiableOn
    have hdx : deriv φ x ≠ 0 := by
      rw [hx', h1, hhalf, zero_sub]
      exact div_ne_zero (neg_ne_zero.mpr hk.ne') (by norm_num)
    have hφx : 0 < φ x := by
      by_contra! hle
      have hmin : IsMinOn φ univ x := fun y _ ↦ hle.trans (mul_nonneg hk.le mintyBump.nonneg)
      exact hdx (hmin.isLocalMin (by simp)).deriv_eq_zero
    exact ⟨x, ⟨by linarith [hx.1], hx.2⟩, hφx, hdx⟩

/-- At the frozen coefficients, the `φ φ'` term integrates to zero. The
remaining term has strictly positive integral. -/
private theorem minty_frozen_integral_pos {φ : ℝ → ℝ} {s : ℝ} (hs : 0 < s)
    (hφ : ContDiff ℝ 1 φ) (hφnn : ∀ x, 0 ≤ φ x) (h0 : φ 0 = 0) (h1 : φ 1 = 0)
    (hsmall : ∀ x ∈ Icc (0 : ℝ) 1, deriv φ x < s)
    (hne : ∃ x ∈ Icc (0 : ℝ) 1, 0 < φ x ∧ deriv φ x ≠ 0) :
    0 < ∫ x in (0 : ℝ)..1, φ x * deriv φ x / (s - deriv φ x) := by
  have hc := hφ.continuous_deriv (by simp)
  have hden : ContinuousOn (fun x ↦ s - deriv φ x) (Icc 0 1) :=
    (continuous_const.sub hc).continuousOn
  have hd (x : ℝ) (hx : x ∈ Icc 0 1) : 0 < s - deriv φ x := sub_pos.mpr (hsmall x hx)
  have hi : (∫ x in (0 : ℝ)..1, φ x * deriv φ x) = 0 := by
    have he (x : ℝ) : HasDerivAt (fun y ↦ φ y ^ 2 / 2) (φ x * deriv φ x) x := by
      apply (((hφ.differentiable one_ne_zero x).hasDerivAt.pow 2).div_const 2).congr_deriv
      simp
      ring
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ he x)
      ((hφ.continuous.mul hc).intervalIntegrable 0 1)
    simpa [h0, h1] using hFTC
  let P : ℝ → ℝ := fun x ↦ φ x * (deriv φ x)^2 / (s - deriv φ x)
  have hPc : ContinuousOn P (Icc 0 1) :=
    ((hφ.continuous.mul (hc.pow 2)).continuousOn).div hden (fun x hx ↦ (hd x hx).ne')
  have hP : 0 < ∫ x in (0 : ℝ)..1, P x := by
    apply intervalIntegral.integral_pos zero_lt_one hPc
    · intro x hx
      exact div_nonneg (mul_nonneg (hφnn x) (sq_nonneg _)) (hd x ⟨hx.1.le, hx.2⟩).le
    · obtain ⟨x, hx, hp, hn⟩ := hne
      exact ⟨x, hx, div_pos (mul_pos hp (sq_pos_of_ne_zero hn)) (hd x hx)⟩
  have hId : (∫ x in (0 : ℝ)..1, φ x * deriv φ x / (s - deriv φ x)) =
      ∫ x in (0 : ℝ)..1, (1 / s) * (φ x * deriv φ x + P x) := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le zero_le_one] at hx
    dsimp [P]
    field_simp [hs.ne', (hd x hx).ne']
    ring
  have hadd : (∫ x in (0 : ℝ)..1, φ x * deriv φ x + P x) =
      (∫ x in (0 : ℝ)..1, φ x * deriv φ x) + ∫ x in (0 : ℝ)..1, P x := by
    simpa only [Pi.add_apply, Pi.mul_apply] using intervalIntegral.integral_add
      ((hφ.continuous.mul hc).intervalIntegrable 0 1 :
        IntervalIntegrable (fun x ↦ φ x * deriv φ x) volume 0 1)
      ((by rwa [uIcc_of_le zero_le_one] : ContinuousOn P (uIcc 0 1)).intervalIntegrable)
  rw [hId, intervalIntegral.integral_const_mul, hadd, hi, zero_add]
  positivity

/-- Use constant extensions of the inputs on the two sides of the compact rectangle. -/
private theorem continuousOn_integral_unit {d : ℝ} (hd : 0 ≤ d)
    {f : ℝ → ℝ → ℝ} (hf : ContinuousOn (Function.uncurry f) (Icc 0 d ×ˢ Icc 0 1)) :
    ContinuousOn (fun δ ↦ ∫ x in (0 : ℝ)..1, f δ x) (Icc 0 d) := by
  let E : ℝ → ℝ → ℝ := fun δ x ↦ f (projIcc 0 d hd δ) (projIcc 0 1 zero_le_one x)
  have he : Continuous (Function.uncurry E) :=
    hf.comp_continuous (f := fun p : ℝ × ℝ ↦
      ((projIcc 0 d hd p.1 : ℝ), (projIcc 0 1 zero_le_one p.2 : ℝ)))
      ((continuous_subtype_val.comp ((continuous_projIcc (h := hd)).comp continuous_fst)).prodMk
        (continuous_subtype_val.comp
          ((continuous_projIcc (h := (zero_le_one : (0 : ℝ) ≤ 1))).comp continuous_snd)))
      (fun p ↦ ⟨(projIcc 0 d hd p.1).2, (projIcc 0 1 zero_le_one p.2).2⟩)
  have h := (continuous_parametric_integral_of_continuous (μ := volume) he
    (s := Icc (0 : ℝ) 1) isCompact_Icc).continuousOn (s := Icc 0 d)
  apply h.congr
  intro δ hδ
  change (∫ x in (0 : ℝ)..1, f δ x) = ∫ x in Icc (0 : ℝ) 1, E δ x
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc]
  apply setIntegral_congr_fun measurableSet_Icc
  intro x hx
  simp [E, projIcc_of_mem hd hδ, projIcc_of_mem zero_le_one hx]

/-- The extension by zero of the weighted field at the two endpoint types. -/
noncomputable def localWeightedField (A B : ℝ → ℝ) (ω : ℝ × ℝ → ℝ)
    (β : ℝ → ℝ) (c : ℝ) : ℝ :=
  if c ∈ Ioo (0 : ℝ) 1 then ω (c, β c) * (A c - B c * (β c - c) / deriv β c) else 0

private theorem integral_of_support_interval {f : ℝ → ℝ} (hf : Continuous f)
    {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1)
    (hz : ∀ x ∉ Ioo a b, f x = 0) :
    (∫ x in (0 : ℝ)..1, f x) = ∫ x in a..b, f x := by
  have h1 : (∫ x in (0 : ℝ)..a, f x) = 0 := by
    trans (∫ _x in (0 : ℝ)..a, (0 : ℝ))
    swap
    · simp
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le ha] at hx
    exact hz x (fun h ↦ not_lt_of_ge hx.2 h.1)
  have h2 : (∫ x in b..(1 : ℝ), f x) = 0 := by
    trans (∫ _x in b..(1 : ℝ), (0 : ℝ))
    swap
    · simp
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le hb] at hx
    exact hz x (fun h ↦ not_lt_of_ge hx.1 h.2)
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hf.intervalIntegrable 0 b) (hf.intervalIntegrable b 1), h2, add_zero,
    ← intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable 0 a) (hf.intervalIntegrable a b), h1, zero_add]

/-- A witness to the local failure of the weighted Minty inequality.
The two uniform error bounds imply a strict bound by `ε` in the `C¹` norm. -/
def LocalWeightedMintyWitness (A B b : ℝ → ℝ) (ω : ℝ × ℝ → ℝ) (ε : ℝ) : Prop :=
    ∃ (β y : ℝ → ℝ) (δ : ℝ), 0 < δ ∧ (1 / 2 : ℝ) + δ < 1 ∧
      β = (fun c ↦ b c + y c) ∧ ContDiff ℝ 1 y ∧
      (∀ c ∉ Ioo (1 / 2 : ℝ) (1 / 2 + δ), y c = 0) ∧
      (∀ c, |y c| ≤ ε / 4) ∧ (∀ c, |deriv y c| ≤ ε / 4) ∧
      ContinuousOn β (Icc 0 1) ∧ StrictMonoOn β (Icc 0 1) ∧
      (∀ c ∈ Icc (0 : ℝ) 1, c ≤ β c ∧ β c ≤ 1) ∧
      (∀ c ∈ Ioo (0 : ℝ) 1, 0 < deriv β c) ∧
      Continuous (localWeightedField A B ω β) ∧
      tsupport (localWeightedField A B ω β) ⊆ Icc (1 / 2) (1 / 2 + δ) ∧
      (∀ q : ENNReal, MemLp (localWeightedField A B ω β) q volume) ∧
      0 < ∫ c in (0 : ℝ)..1, localWeightedField A B ω β c * (β c - b c)

/-- A local weighted Minty counterexample for any increasing interior rest profile
with a positive gap above cost. The construction uses only continuity of the
weight on the open type/action strip. The stationary assumptions are stated directly,
as in the local construction of the manuscript’s weighted Minty obstruction. -/
@[main_result, original]
theorem local_weighted_minty_failure {A B b s : ℝ → ℝ} {ω : ℝ × ℝ → ℝ}
    (hA : ContinuousOn A (Ioo 0 1)) (hB : ContinuousOn B (Ioo 0 1))
    (hbc : ContinuousOn b (Icc 0 1)) (hs : ContinuousOn s (Ioo 0 1))
    (hder : ∀ c ∈ Ioo (0 : ℝ) 1, HasDerivAt b (s c) c)
    (hspos : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < s c)
    (hApos : ∀ c ∈ Ioo (0 : ℝ) 1, 0 < A c)
    (hgap : ∀ c ∈ Ioo (0 : ℝ) 1, c < b c ∧ b c < 1)
    (hbnds : ∀ c ∈ Icc (0 : ℝ) 1, c ≤ b c ∧ b c ≤ 1)
    (hid : ∀ c ∈ Ioo (0 : ℝ) 1, A c * s c = B c * (b c - c))
    (hω : ContinuousOn ω mintyWeightDomain) (hωpos : ∀ p ∈ mintyWeightDomain, 0 < ω p)
    {ε : ℝ} (hε : 0 < ε) :
    LocalWeightedMintyWitness A B b ω ε := by
  let a : ℝ := 1 / 2
  have ha : a ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num [a]
  have hs₀ := hspos a ha
  have hm₀ : 0 < b a - a := sub_pos.mpr (hgap a ha).1
  let r := min (s a / 4) (ε / 4)
  have hr : 0 < r := lt_min (by positivity) (by positivity)
  obtain ⟨φ, hφc, hφnn, hφle, hφd, hφzero, x₀, hx₀, hφx₀, hdφx₀⟩ := exists_mintyBump hr
  have hslo : r ≤ s a / 4 := min_le_left _ _
  have hεlo : r ≤ ε / 4 := min_le_right _ _
  have hsc : ContinuousAt s a := (hs a ha).continuousAt (Ioo_mem_nhds ha.1 ha.2)
  have hba := (hbc a (Ioo_subset_Icc_self ha)).continuousAt
    (mem_of_superset (Ioo_mem_nhds ha.1 ha.2) Ioo_subset_Icc_self)
  have hgapc : ContinuousAt (fun c ↦ b c - c) a := hba.sub continuousAt_id
  have hnear : {c | c ∈ Ioo (0 : ℝ) 1 ∧ s a / 2 < s c ∧ (b a - a) / 2 < b c - c} ∈ 𝓝 a := by
    filter_upwards [Ioo_mem_nhds ha.1 ha.2,
      hsc.preimage_mem_nhds (Ioi_mem_nhds (show s a / 2 < s a by linarith)),
      hgapc.preimage_mem_nhds (Ioi_mem_nhds (half_lt_self hm₀))] with c hc hc' hc''
    exact ⟨hc, hc', hc''⟩
  obtain ⟨ρ, hρ, hρball⟩ := Metric.mem_nhds_iff.mp hnear
  let d := min (ρ / 2) (min ((b a - a) / 4) (ε / 4))
  have hd : 0 < d := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  have hdρ : d ≤ ρ / 2 := min_le_left _ _
  have hdm : d ≤ (b a - a) / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hdε : d ≤ ε / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hclose (δ x : ℝ) (hδ : δ ∈ Icc 0 d) (hx : x ∈ Icc 0 1) :
      a + δ * x ∈ Ioo (0 : ℝ) 1 ∧ s a / 2 < s (a + δ * x) ∧
        (b a - a) / 2 < b (a + δ * x) - (a + δ * x) := by
    apply hρball
    have hl := mul_nonneg hδ.1 hx.1
    have hu := mul_le_of_le_one_right hδ.1 hx.2
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hl]
    linarith [hδ.2]
  let U := Icc (0 : ℝ) d ×ˢ Icc (0 : ℝ) 1
  let c : ℝ × ℝ → ℝ := fun p ↦ a + p.1 * p.2
  let z : ℝ × ℝ → ℝ := fun p ↦ b (c p) - p.1 * φ p.2
  have hc : Continuous c := by unfold c; fun_prop
  have hci : MapsTo c U (Ioo 0 1) := fun p hp ↦ (hclose p.1 p.2 hp.1 hp.2).1
  have hz : ContinuousOn z U := ((hbc.comp hc.continuousOn (fun p hp ↦
    Ioo_subset_Icc_self (hci hp))).sub (continuous_fst.mul
      (hφc.continuous.comp continuous_snd)).continuousOn)
  have hzone : MapsTo (fun p ↦ (c p, z p)) U mintyWeightDomain := by
    intro p hp
    have hp' : p.1 ∈ Icc 0 d := hp.1
    have hh := hclose p.1 p.2 hp.1 hp.2
    have hδφ := mul_nonneg hp'.1 (hφnn p.2)
    have hδφ' := mul_le_of_le_one_right hp'.1 (hφle p.2)
    have hmul : p.1 * φ p.2 < b (c p) - c p :=
      (hδφ'.trans (hp'.2.trans hdm)).trans_lt
        ((div_lt_div_of_pos_left hm₀ (by norm_num) (by norm_num : (2 : ℝ) < 4)).trans hh.2.2)
    exact ⟨hh.1, lt_sub_comm.mp hmul, (sub_le_self _ hδφ).trans_lt (hgap _ hh.1).2⟩
  have hden (p : ℝ × ℝ) (hp : p ∈ U) : 0 < s (c p) - deriv φ p.2 := by
    have hh := (hclose p.1 p.2 hp.1 hp.2).2.1
    have hsmall := (le_abs_self (deriv φ p.2)).trans ((hφd p.2).trans hslo)
    dsimp [c]
    linarith
  let K : ℝ → ℝ → ℝ := fun δ x ↦ ω (c (δ,x), z (δ,x)) *
    (A (c (δ,x)) * φ x * deriv φ x - δ * B (c (δ,x)) * φ x ^ 2) /
      (s (c (δ,x)) - deriv φ x)
  have hK : ContinuousOn (Function.uncurry K) U := by
    have hcA := hA.comp hc.continuousOn hci
    have hcB := hB.comp hc.continuousOn hci
    have hcs := hs.comp hc.continuousOn hci
    have hωc := hω.comp (hc.continuousOn.prodMk hz) hzone
    have hφx := (hφc.continuous.comp continuous_snd).continuousOn (s := U)
    have hdx := ((hφc.continuous_deriv le_rfl).comp continuous_snd).continuousOn (s := U)
    exact (hωc.mul ((hcA.mul hφx |>.mul hdx).sub
      (continuous_fst.continuousOn.mul hcB |>.mul (hφx.pow 2)))).div (hcs.sub hdx)
        (fun p hp ↦ (hden p hp).ne')
  have hK0 : 0 < ∫ x in (0 : ℝ)..1, K 0 x := by
    have hF := minty_frozen_integral_pos hs₀ hφc hφnn (hφzero 0 (by simp)).1
      (hφzero 1 (by simp)).1 (fun x _ ↦ by linarith [le_abs_self (deriv φ x), hφd x])
      ⟨x₀, Ioo_subset_Icc_self hx₀, hφx₀, hdφx₀⟩
    have he : K 0 = fun x ↦ (ω (a, b a) * A a) * (φ x * deriv φ x / (s a - deriv φ x)) := by
      funext x
      simp [K, c, z, mul_div_assoc, mul_assoc]
    rw [he, intervalIntegral.integral_const_mul]
    exact mul_pos (mul_pos (hωpos _ ⟨ha, hgap a ha⟩) (hApos a ha)) hF
  have hi := continuousOn_integral_unit hd.le hK
  have h0 : (0 : ℝ) ∈ Icc 0 d := ⟨le_rfl, hd.le⟩
  have hev : ∀ᶠ δ in 𝓝[Icc 0 d] (0 : ℝ), 0 < ∫ x in (0 : ℝ)..1, K δ x :=
    (hi 0 h0).preimage_mem_nhdsWithin (Ioi_mem_nhds hK0)
  have hex : ∃ δ ∈ Icc (0 : ℝ) d, 0 < δ ∧ 0 < ∫ x in (0 : ℝ)..1, K δ x := by
    have hfilter : NeBot (𝓝[Ioo (0 : ℝ) d] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hd.ne]; exact h0)
    have hh := hev.filter_mono (nhdsWithin_mono _ Ioo_subset_Icc_self)
    have hm : ∀ᶠ x in 𝓝[Ioo (0 : ℝ) d] 0, x ∈ Ioo 0 d := self_mem_nhdsWithin
    obtain ⟨δ, hδ, hp⟩ := (hm.and hh).exists
    exact ⟨δ, Ioo_subset_Icc_self hδ, hδ.1, hp⟩
  obtain ⟨δ, hδ, hδpos, hKδ⟩ := hex
  have htop : a + δ < 1 := by simpa using (hclose δ 1 hδ ⟨zero_le_one, le_rfl⟩).1.2
  let v : ℝ → ℝ := fun u ↦ (u - a) / δ
  let y : ℝ → ℝ := fun u ↦ -δ * φ (v u)
  let β : ℝ → ℝ := fun u ↦ b u + y u
  have hv : ContDiff ℝ 1 v := by unfold v; fun_prop
  have hy : ContDiff ℝ 1 y := contDiff_const.mul (hφc.comp hv)
  have hyv (u : ℝ) : HasDerivAt y (-deriv φ (v u)) u := by
    have hv' : HasDerivAt v (1 / δ) u := (hasDerivAt_id u).sub_const a |>.div_const δ
    have h := (((hφc.differentiable one_ne_zero _).hasDerivAt).comp u hv').const_mul (-δ)
    have hh : -δ * (deriv φ (v u) * (1 / δ)) = -deriv φ (v u) := by
      field_simp [hδpos.ne']
    rw [← hh]
    exact h
  have hback (u : ℝ) : a + δ * v u = u := by dsimp [v]; field_simp [hδpos.ne']; ring
  have hvI (u : ℝ) : v u ∈ Ioo 0 1 ↔ u ∈ Ioo a (a + δ) := by
    dsimp [v]
    simp only [mem_Ioo, lt_div_iff₀ hδpos, div_lt_iff₀ hδpos, zero_mul, one_mul]
    constructor <;> (intro h; exact ⟨by linarith [h.1], by linarith [h.2]⟩)
  have hzero (u : ℝ) (hu : u ∉ Ioo a (a + δ)) : y u = 0 ∧ deriv y u = 0 := by
    obtain ⟨h0y, hyd⟩ := hφzero (v u) (fun h ↦ hu ((hvI u).mp h))
    exact ⟨by simp [y, h0y], by rw [(hyv u).deriv, hyd, neg_zero]⟩
  have hybd (u : ℝ) : |y u| ≤ ε / 4 := by
    rw [show |y u| = δ * φ (v u) by simp [y, abs_mul, abs_of_pos hδpos, abs_of_nonneg (hφnn _)]]
    exact (mul_le_of_le_one_right hδpos.le (hφle _)).trans (hδ.2.trans hdε)
  have hybd' (u : ℝ) : |deriv y u| ≤ ε / 4 := by
    rw [(hyv u).deriv, abs_neg]
    exact (hφd _).trans hεlo
  have hβc := hbc.add hy.continuous.continuousOn
  have hβD (u : ℝ) (hu : u ∈ Ioo 0 1) : HasDerivAt β (s u - deriv φ (v u)) u :=
    (hder u hu).add (hyv u) |>.congr_deriv (by ring)
  have hβpos (u : ℝ) (hu : u ∈ Ioo 0 1) : 0 < deriv β u := by
    rw [(hβD u hu).deriv]
    by_cases h : u ∈ Ioo a (a + δ)
    · have hp : (δ, v u) ∈ U := ⟨hδ, Ioo_subset_Icc_self ((hvI u).mpr h)⟩
      simpa only [c, hback] using hden (δ, v u) hp
    · rw [(hφzero _ (fun h' ↦ h ((hvI u).mp h'))).2, sub_zero]
      exact hspos u hu
  have hβreg : StrictMonoOn β (Icc 0 1) :=
    strictMonoOn_of_deriv_pos (convex_Icc 0 1) hβc (by rwa [interior_Icc])
  have hβb (u : ℝ) (hu : u ∈ Icc 0 1) : u ≤ β u ∧ β u ≤ 1 := by
    by_cases h : u ∈ Ioo a (a + δ)
    · have hp : (δ, v u) ∈ U := ⟨hδ, Ioo_subset_Icc_self ((hvI u).mpr h)⟩
      have hh := hzone hp
      have he : (c (δ, v u), z (δ, v u)) = (u, β u) := by
        simp [c, z, hback, β, y, sub_eq_add_neg, neg_mul]
      change (c (δ, v u), z (δ, v u)) ∈ mintyWeightDomain at hh
      rw [he] at hh
      exact ⟨hh.2.1.le, hh.2.2.le⟩
    · simpa [β, (hzero u h).1] using hbnds u hu
  have hβstrip (u : ℝ) (hu : u ∈ Ioo 0 1) : (u, β u) ∈ mintyWeightDomain := by
    by_cases h : u ∈ Ioo a (a + δ)
    · have hp : (δ, v u) ∈ U := ⟨hδ, Ioo_subset_Icc_self ((hvI u).mpr h)⟩
      simpa [c, z, hback, β, y, sub_eq_add_neg, neg_mul] using hzone hp
    · have hβu : β u = b u := by simp [β, (hzero u h).1]
      exact ⟨hu, by simpa [hβu] using hgap u hu⟩
  let F := localWeightedField A B ω β
  have hFid (u : ℝ) (hu : u ∈ Ioo 0 1) :
      F u = ω (u, β u) * ((-A u * deriv φ (v u) - B u * y u) / (s u - deriv φ (v u))) := by
    have hne := (hβpos u hu).ne'
    unfold F localWeightedField
    rw [ite_eq_left hu, (hβD u hu).deriv] at ⊢
    rw [(hβD u hu).deriv] at hne
    congr 1
    field_simp [hne]
    dsimp [β]
    linear_combination hid u hu
  have hFzero (u : ℝ) (hu : u ∉ Ioo a (a + δ)) : F u = 0 := by
    by_cases h : u ∈ Ioo 0 1
    · rw [hFid u h, (hzero u hu).1, (hφzero _ (fun h' ↦ hu ((hvI u).mp h'))).2]
      simp
    · simp [F, localWeightedField, h]
  have hFcont : Continuous F := by
    rw [continuous_iff_continuousAt]
    intro u
    by_cases hu : u ∈ Ioo (0 : ℝ) 1
    · have hβc' := hβc.mono Ioo_subset_Icc_self
      have hwc := hω.comp (continuousOn_id.prodMk hβc') (fun p hp ↦ hβstrip p hp)
      have hsc' := (hφc.continuous_deriv le_rfl).comp hv.continuous
      have hden' : ContinuousOn (fun p ↦ s p - deriv φ (v p)) (Ioo 0 1) := hs.sub hsc'.continuousOn
      have hFc := (hwc.mul (((hA.neg.mul hsc'.continuousOn).sub
        (hB.mul hy.continuous.continuousOn)).div hden' (fun x hx ↦ by
          rw [← (hβD x hx).deriv]; exact (hβpos x hx).ne'))).congr (fun x hx ↦ hFid x hx)
      exact (hFc u hu).continuousAt (Ioo_mem_nhds hu.1 hu.2)
    · have hu' : u ∉ Icc a (a + δ) := fun h ↦ hu ⟨ha.1.trans_le h.1, h.2.trans_lt htop⟩
      apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hu'] with x hx
      exact hFzero x (fun h ↦ hx (Ioo_subset_Icc_self h))
  have hFsupport : tsupport F ⊆ Icc a (a + δ) := by
    apply closure_minimal _ isClosed_Icc
    intro u hu
    by_contra! h
    exact hu (hFzero u (fun h' ↦ h (Ioo_subset_Icc_self h')))
  have hFcompact := HasCompactSupport.intro isCompact_Icc
    (fun u hu ↦ hFzero u (fun h ↦ hu (Ioo_subset_Icc_self h)))
  refine ⟨β, y, δ, hδpos, htop, rfl, hy, fun u hu ↦ (hzero u hu).1, hybd, hybd', hβc,
    hβreg, hβb, hβpos, hFcont, hFsupport, fun _ ↦ hFcont.memLp_of_hasCompactSupport hFcompact, ?_⟩
  let P : ℝ → ℝ := fun u ↦ F u * y u
  change 0 < ∫ u in (0 : ℝ)..1, F u * (β u - b u)
  simp only [β, add_sub_cancel_left]
  change 0 < ∫ u in (0 : ℝ)..1, P u
  rw [integral_of_support_interval (show Continuous P from hFcont.mul hy.continuous) ha.1.le
    htop.le (fun u hu ↦ by simp [P, hFzero u hu])]
  have hscale := intervalIntegral.integral_comp_add_mul P (a := (0 : ℝ)) (b := 1) hδpos.ne' a
  simp only [mul_zero, add_zero, mul_one, smul_eq_mul] at hscale
  have hP (x : ℝ) (hx : x ∈ uIcc (0 : ℝ) 1) : P (a + δ * x) = δ * K δ x := by
    rw [uIcc_of_le zero_le_one] at hx
    have hc' := (hclose δ x hδ hx).1
    have hv' : v (a + δ * x) = x := by dsimp [v]; field_simp [hδpos.ne']; ring
    have hz' : z (δ, x) = β (a + δ * x) := by simp [z, c, β, y, hv', sub_eq_add_neg, neg_mul]
    dsimp [P]
    rw [hFid _ hc']
    simp only [y, hv', K, c, hz']
    ring
  have hrw : (∫ x in (0 : ℝ)..1, P (a + δ * x)) = δ * ∫ x in (0 : ℝ)..1, K δ x := by
    rw [intervalIntegral.integral_congr hP, intervalIntegral.integral_const_mul]
  have hp : 0 < δ⁻¹ * ∫ u in a..a + δ, P u := by
    rw [← hscale, hrw]
    exact mul_pos hδpos hKδ
  exact pos_of_mul_pos_right hp (inv_pos.mpr hδpos).le

end OptimizationDynamics.Game.MobiusPricing
