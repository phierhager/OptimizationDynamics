/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Analysis.Calculus.ClarkeGeometry
import OptimizationDynamics.Foundations.Analysis.Calculus.TangentCone
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Invariance
import OptimizationDynamics.Foundations.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.Global

/-! # General closed-set forward invariance criteria

Nonsmooth Dini/Clarke barrier criteria for measurable-time Carathéodory ODEs and
differential inclusions on arbitrary real Banach spaces, Ekeland's variational
principle on complete metric spaces, and Bony–Brezis outer-normal, contingent-cone,
and Clarke-tangent forward invariance for Carathéodory ODEs and Lipschitz differential
inclusions on arbitrary closed sets in arbitrary real Hilbert spaces (without
properness, convexity, or finite dimension).
-/

public section

open Filter Function MeasureTheory Metric Set
open OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace

namespace ODE

/-! ### Scalar weighted barrier comparison -/

/-- **Weighted scalar barrier preservation.** Let `u : ℝ → ℝ` be absolutely continuous
on `[a, b]` and `k : ℝ → ℝ` be interval integrable on `[a, b]`. If `u a ≤ R` and
`deriv u t ≤ k t * (u t - R)` almost everywhere on `[a, b]` where `R < u t`, then
`u t ≤ R` for all `t ∈ [a, b]`. This generalizes the nonpositive-derivative barrier
criterion of [clarke1998] (differs from the constant-bound formulation by allowing
integrable time-varying growth moduli). -/
@[main_result, cite clarke1998 "Proximal invariance and Dini barrier criteria"
  (relation := adapted)]
theorem le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above
    {u k : ℝ → ℝ} {a b R : ℝ} (hab : a ≤ b)
    (hu : AbsolutelyContinuousOnInterval u a b)
    (hk : IntervalIntegrable k volume a b)
    (ha : u a ≤ R)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b), R < u t → deriv u t ≤ k t * (u t - R)) :
    ∀ t ∈ Icc a b, u t ≤ R := by
  let K : ℝ → ℝ := fun t ↦ ∫ s in a..t, k s
  have hK_ac : AbsolutelyContinuousOnInterval K a b :=
    hk.absolutelyContinuousOnInterval_intervalIntegral_banach (c := a)
      (by simpa only [uIcc_of_le hab] using left_mem_Icc.mpr hab)
  have hK_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt K (k t) t := by
    have hK_ae := IntervalIntegrable.ae_hasDerivAt_integral hk
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hK_ae] with t ht hmem
    exact ht (by rwa [uIcc_of_le hab]) a (by rw [uIcc_of_le hab]; exact left_mem_Icc.mpr hab)
  let e : ℝ → ℝ := fun t ↦ Real.exp (-K t)
  have he_ac : AbsolutelyContinuousOnInterval e a b :=
    hK_ac.neg.comp_of_contDiffAt (φ := Real.exp)
      fun _ _ ↦ Real.contDiff_exp.contDiffAt
  have hv_ac : AbsolutelyContinuousOnInterval (fun t ↦ e t * (u t - R)) a b :=
    he_ac.mul (hu.sub (LipschitzWith.const R).lipschitzOnWith.absolutelyContinuousOnInterval)
  have hbound : ∀ t ∈ Icc a b, e t * (u t - R) ≤ 0 := by
    apply le_of_absolutelyContinuousOnInterval_ae_deriv_nonpos_above hab hv_ac
    · have hKa : K a = 0 := intervalIntegral.integral_same
      have hea : e a = 1 := by simp [e, hKa]
      simpa only [hea, one_mul] using sub_nonpos.mpr ha
    · have hu_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ u t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hu.ae_differentiableAt] with t ht hmem
        exact ht (by rwa [uIcc_of_le hab])
      filter_upwards [hd, hK_deriv, hu_diff] with t hdt hKt hut hpos
      have het_pos : 0 < e t := Real.exp_pos _
      have huR_pos : 0 < u t - R := pos_of_mul_pos_right hpos het_pos.le
      have hRt : R < u t := sub_pos.mp huR_pos
      have he_der : HasDerivAt e (e t * (-k t)) t := by
        exact (hKt.neg).exp
      have hprod : HasDerivAt (fun s ↦ e s * (u s - R))
          (e t * (-k t) * (u t - R) + e t * deriv u t) t :=
        he_der.mul (hut.hasDerivAt.sub_const R)
      rw [hprod.deriv]
      have hlin : deriv u t - k t * (u t - R) ≤ 0 := sub_nonpos.mpr (hdt hRt)
      nlinarith [mul_nonpos_of_nonneg_of_nonpos het_pos.le hlin]
  intro t ht
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right (hbound t ht) (Real.exp_pos _))

/-! ### Nonsmooth Dini/Clarke barrier invariance on Banach spaces -/

private lemma deriv_comp_le_clarkeDirDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {γ : ℝ → E} {t d : ℝ} {v : E}
    (hh_loc : ∃ L : NNReal, ∃ s ∈ 𝓝 (γ t), LipschitzOnWith L h s)
    (hγ : HasDerivAt γ v t)
    (hc : HasDerivAt (fun s ↦ h (γ s)) d t) :
    ((d : ℝ) : EReal) ≤ clarkeDirDeriv h (γ t) v := by
  obtain ⟨L, s, hs, hLip⟩ := hh_loc
  have h1 : Tendsto (fun r : ℝ ↦ (h (γ (t + r)) - h (γ t)) / r) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    refine hc.tendsto_slope_zero_right.congr fun r ↦ ?_
    simp [smul_eq_mul, div_eq_inv_mul]
  have hγ_lim : Tendsto (fun r : ℝ ↦ γ (t + r)) (𝓝[>] (0 : ℝ)) (𝓝 (γ t)) := by
    have hadd : Tendsto (fun r : ℝ ↦ t + r) (𝓝[>] (0 : ℝ)) (𝓝 t) := by
      have hc : Continuous (fun r : ℝ ↦ t + r) := continuous_const.add continuous_id
      have h0 : Tendsto (fun r : ℝ ↦ t + r) (𝓝 (0 : ℝ)) (𝓝 t) := by
        simpa only [add_zero] using hc.tendsto (0 : ℝ)
      exact h0.mono_left nhdsWithin_le_nhds
    exact hγ.continuousAt.tendsto.comp hadd
  have hline_lim : Tendsto (fun r : ℝ ↦ γ t + r • v) (𝓝[>] (0 : ℝ)) (𝓝 (γ t)) := by
    have hc : Continuous (fun r : ℝ ↦ γ t + r • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    have h0 : Tendsto (fun r : ℝ ↦ γ t + r • v) (𝓝 (0 : ℝ)) (𝓝 (γ t)) := by
      simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
    exact h0.mono_left nhdsWithin_le_nhds
  have hdiff_zero : Tendsto (fun r : ℝ ↦
      (h (γ (t + r)) - h (γ t + r • v)) / r) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hslope : Tendsto (fun r : ℝ ↦ r⁻¹ • (γ (t + r) - γ t) - v) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [sub_self] using hγ.tendsto_slope_zero_right.sub_const v
    have hnorm : Tendsto (fun r : ℝ ↦ (L : ℝ) * ‖r⁻¹ • (γ (t + r) - γ t) - v‖)
        (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      simpa only [norm_zero, mul_zero] using hslope.norm.const_mul (L : ℝ)
    refine squeeze_zero_norm' ?_ hnorm
    filter_upwards [self_mem_nhdsWithin, hγ_lim.eventually hs, hline_lim.eventually hs]
      with r (hr : 0 < r) hr1 hr2
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hr]
    have hl := hLip.dist_le_mul _ hr1 _ hr2
    rw [Real.dist_eq, dist_eq_norm] at hl
    have heq : ‖γ (t + r) - (γ t + r • v)‖ / r = ‖r⁻¹ • (γ (t + r) - γ t) - v‖ := by
      have : r⁻¹ • (γ (t + r) - γ t) - v = r⁻¹ • (γ (t + r) - (γ t + r • v)) := by
        have hr0 : r ≠ 0 := hr.ne'
        calc r⁻¹ • (γ (t + r) - γ t) - v
            = r⁻¹ • (γ (t + r) - γ t) - r⁻¹ • (r • v) := by
                rw [smul_smul, inv_mul_cancel₀ hr0, one_smul]
          _ = r⁻¹ • ((γ (t + r) - γ t) - r • v) := (smul_sub _ _ _).symm
          _ = r⁻¹ • (γ (t + r) - (γ t + r • v)) := by congr 1; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hr, div_eq_inv_mul]
    calc |h (γ (t + r)) - h (γ t + r • v)| / r
        ≤ (L : ℝ) * ‖γ (t + r) - (γ t + r • v)‖ / r := by gcongr
      _ = (L : ℝ) * ‖r⁻¹ • (γ (t + r) - γ t) - v‖ := by rw [mul_div_assoc, heq]
  have hline : Tendsto (fun r : ℝ ↦ (h (γ t + r • v) - h (γ t)) / r) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
    have := h1.sub hdiff_zero
    simpa only [sub_zero] using this.congr fun r ↦ by ring
  have hlineE : Tendsto (fun r : ℝ ↦ (((h (γ t + r • v) - h (γ t)) / r : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) (𝓝 (d : EReal)) :=
    (continuous_coe_real_ereal.tendsto d).comp hline
  have hlim_le : Filter.limsup (fun r : ℝ ↦ (((h (γ t + r • v) - h (γ t)) / r : ℝ) : EReal))
      (𝓝[>] (0 : ℝ)) ≤ clarkeDirDeriv h (γ t) v := by
    rw [clarkeDirDeriv_def, Filter.limsup_eq, Filter.limsup_eq]
    refine sInf_le_sInf fun a ha ↦ ?_
    exact (tendsto_const_nhds.prodMk tendsto_id).eventually ha
  rwa [hlineE.limsup_eq] at hlim_le

/-- **Nonsmooth Dini/Clarke sublevel invariance for absolutely continuous curves.**
Let `h : E → ℝ` be locally Lipschitz on a real normed space `E`, `γ : ℝ → E` be
absolutely continuous on `[a, b]` with `h (γ a) ≤ 0`, and `m : ℝ → ℝ` be interval
integrable on `[a, b]`. If a.e. on `[a, b]` the curve has a derivative `v` satisfying
`clarkeDirDeriv h (γ t) v ≤ m t * h (γ t)` whenever `0 < h (γ t)`, then
`h (γ t) ≤ 0` for all `t ∈ [a, b]`.
Adapted from [clarke1998] (differs from the autonomous version by allowing an
interval-integrable time-varying growth modulus `m`). -/
@[main_result, cite clarke1998 "Nonsmooth Dini and Clarke barrier invariance"
  (relation := adapted)]
theorem sublevel_invariant_of_clarke_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {h : E → ℝ} {γ : ℝ → E} {m : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hh_loc : LocallyLipschitz h)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hm : IntervalIntegrable m volume a b)
    (ha : h (γ a) ≤ 0)
    (hd : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt γ v t ∧
        (0 < h (γ t) → clarkeDirDeriv h (γ t) v ≤ ((m t * h (γ t) : ℝ) : EReal))) :
    ∀ t ∈ Icc a b, h (γ t) ≤ 0 := by
  have hcomp_ac : AbsolutelyContinuousOnInterval (fun t ↦ h (γ t)) a b := by
    have hloc : LocallyLipschitzOn (γ '' uIcc a b) h := fun x _ ↦ by
      obtain ⟨L, s, hs, hLip⟩ := hh_loc x
      exact ⟨L, s, mem_nhdsWithin_of_mem_nhds hs, hLip⟩
    obtain ⟨K, hLip⟩ :=
      hloc.exists_lipschitzOnWith_of_compact (isCompact_uIcc.image_of_continuousOn hγ.continuousOn)
    exact hLip.comp_absolutelyContinuousOnInterval (mapsTo_image _ _) hγ
  apply le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above hab hcomp_ac hm ha
  have hdiff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ (fun s ↦ h (γ s)) t := by
    rw [ae_restrict_iff' measurableSet_Icc]
    filter_upwards [hcomp_ac.ae_differentiableAt] with t ht hmem
    exact ht (by rwa [uIcc_of_le hab])
  filter_upwards [hd, hdiff] with t ⟨v, hγv, hcl⟩ hdt hpos
  have hle := (deriv_comp_le_clarkeDirDeriv (hh_loc (γ t)) hγv hdt.hasDerivAt).trans (hcl hpos)
  have hle' : deriv (fun s ↦ h (γ s)) t ≤ m t * h (γ t) := EReal.coe_le_coe_iff.mp hle
  linarith

/-- **Nonsmooth Clarke barrier invariance for actual constructed Carathéodory ODEs.**
On an arbitrary real Banach space (no inner product, compactness, or finite dimension),
if a locally Lipschitz barrier `h : E → ℝ` satisfies
`clarkeDirDeriv h x (f t x) ≤ m t * h x` a.e. on the strict exterior `{x | 0 < h x}`,
then `{x | h x ≤ 0}` is forward invariant under `hf.evolution`.
Adapted from [clarke1998] (differs from the autonomous ODE statement by treating
nonautonomous Carathéodory evolutions on arbitrary real Banach spaces). -/
@[main_result, cite clarke1998 "Nonsmooth Dini and Clarke barrier invariance"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_sublevel_of_clarke_barrier
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {f : ℝ → E → E} {k m : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {h : E → ℝ} (hh_loc : LocallyLipschitz h)
    {s t : ℝ} (hst : s ≤ t)
    (hm : IntervalIntegrable m volume s t)
    (hbar : ∀ᵐ r ∂volume.restrict (Ici s), ∀ x, 0 < h x →
      clarkeDirDeriv h x (f r x) ≤ ((m r * h x : ℝ) : EReal)) :
    MapsTo (fun x ↦ hf.evolution s x t) {x | h x ≤ 0} {x | h x ≤ 0} := by
  intro x hx
  have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
  refine sublevel_invariant_of_clarke_barrier hst hh_loc
    (hf.absolutelyContinuousOnInterval_evolution s x s t) hm
    (by rw [hf.evolution_initial]; exact hx)
    ?_ t (right_mem_Icc.mpr hst)
  filter_upwards [hf.ae_hasDerivAt_evolution s x s t,
    ae_mono (Measure.restrict_mono hsub le_rfl) hbar] with r hder hr
  exact ⟨f r (hf.evolution s x r), hder, hr (hf.evolution s x r)⟩

/-! ### Ekeland's variational principle -/

/-- **Ekeland's variational principle** on a complete metric space: a continuous function
bounded below attains an `α`-slope-minimal point within distance `lam` of any approximate
minimizer. -/
theorem exists_ekeland_min {X : Type*} [MetricSpace X] [CompleteSpace X]
    {f : X → ℝ} (hf : Continuous f) {c : ℝ} (hbd : ∀ x, c ≤ f x)
    {ε lam : ℝ} (hε : 0 < ε) (hlam : 0 < lam) {x₀ : X}
    (hx₀ : ∀ x, f x₀ ≤ f x + ε) :
    ∃ p : X, f p ≤ f x₀ ∧ dist p x₀ ≤ lam ∧
      ∀ q : X, f p ≤ f q + (ε / lam) * dist q p := by
  set α : ℝ := ε / lam
  have hα : 0 < α := div_pos hε hlam
  let S (x : X) : Set X := {y | f y + α * dist y x ≤ f x}
  have hmem_self (x : X) : x ∈ S x := by simp [S]
  have hS_ne (x : X) : (S x).Nonempty := ⟨x, hmem_self x⟩
  have hS_closed (x : X) : IsClosed (S x) :=
    isClosed_le (hf.add (continuous_const.mul (continuous_id.dist continuous_const)))
      continuous_const
  have hS_bdd (x : X) : BddBelow (f '' S x) := ⟨c, fun _ ⟨y, _, hy⟩ ↦ hy ▸ hbd y⟩
  have hS_sub {x y : X} (hy : y ∈ S x) : S y ⊆ S x := by
    intro z hz
    change f z + α * dist z x ≤ f x
    have h1 : f z + α * dist z y ≤ f y := hz
    have h2 : f y + α * dist y x ≤ f x := hy
    linarith [mul_le_mul_of_nonneg_left (dist_triangle z y x) hα.le]
  have hstep (x : X) : ∃ y ∈ S x, f y ≤ (f x + sInf (f '' S x)) / 2 := by
    have hle : sInf (f '' S x) ≤ f x := csInf_le (hS_bdd x) ⟨x, hmem_self x, rfl⟩
    by_cases heq : sInf (f '' S x) = f x
    · exact ⟨x, hmem_self x, by linarith⟩
    · have hlt : sInf (f '' S x) < (f x + sInf (f '' S x)) / 2 := by
        linarith [lt_of_le_of_ne hle heq]
      obtain ⟨_, ⟨y, hy, rfl⟩, hylt⟩ := exists_lt_of_csInf_lt ((hS_ne x).image f) hlt
      exact ⟨y, hy, hylt.le⟩
  choose nxt hnxt_mem hnxt_le using hstep
  let seq : ℕ → X := Nat.rec x₀ fun _ x ↦ nxt x
  have hseq_succ (n : ℕ) : seq (n + 1) ∈ S (seq n) := hnxt_mem (seq n)
  have hseq_sub {n m : ℕ} (hnm : n ≤ m) : S (seq m) ⊆ S (seq n) := by
    induction hnm with
    | refl => exact Subset.rfl
    | @step m _ ih => exact (hS_sub (hseq_succ m)).trans ih
  have hseq_mem {n m : ℕ} (hnm : n ≤ m) : seq m ∈ S (seq n) :=
    hseq_sub hnm (hmem_self (seq m))
  have hgap_le (n : ℕ) : f (seq n) - sInf (f '' S (seq n)) ≤
      (1 / 2 : ℝ) ^ n * (f x₀ - sInf (f '' S x₀)) := by
    induction n with
    | zero => simp [seq]
    | succ n ih =>
      have hinf_mono : sInf (f '' S (seq n)) ≤ sInf (f '' S (seq (n + 1))) :=
        csInf_le_csInf (hS_bdd (seq n)) ((hS_ne (seq (n + 1))).image f)
          (image_mono (hS_sub (hseq_succ n)))
      have h1 := hnxt_le (seq n)
      change f (seq (n + 1)) ≤ (f (seq n) + sInf (f '' S (seq n))) / 2 at h1
      have hpow : (1 / 2 : ℝ) ^ (n + 1) = (1 / 2) * (1 / 2 : ℝ) ^ n := by ring
      rw [hpow]
      linarith
  have hgap_zero : Tendsto (fun n ↦ f (seq n) - sInf (f '' S (seq n))) atTop (𝓝 0) := by
    refine squeeze_zero (fun n ↦ sub_nonneg.mpr (csInf_le (hS_bdd (seq n))
      ⟨seq n, hmem_self (seq n), rfl⟩)) hgap_le ?_
    have hpow0 : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    simpa only [zero_mul] using hpow0.mul_const (f x₀ - sInf (f '' S x₀))
  have hdist_in (n : ℕ) {y : X} (hy : y ∈ S (seq n)) :
      dist y (seq n) ≤ (f (seq n) - sInf (f '' S (seq n))) / α := by
    have h1 : f y + α * dist y (seq n) ≤ f (seq n) := hy
    have h2 : sInf (f '' S (seq n)) ≤ f y := csInf_le (hS_bdd (seq n)) ⟨y, hy, rfl⟩
    rw [le_div_iff₀ hα]
    linarith
  have hCauchy : CauchySeq seq := by
    rw [Metric.cauchySeq_iff]
    intro δ hδ
    have hlim : Tendsto (fun n ↦ (f (seq n) - sInf (f '' S (seq n))) / α) atTop (𝓝 0) := by
      simpa only [zero_div] using hgap_zero.div_const α
    obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds (half_pos hδ))).exists_forall_of_atTop
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    have hm' := (hdist_in N (hseq_mem hm)).trans_lt (hN N le_rfl)
    have hn' := (hdist_in N (hseq_mem hn)).trans_lt (hN N le_rfl)
    linarith [dist_triangle (seq m) (seq N) (seq n), dist_comm (seq N) (seq n)]
  obtain ⟨p, hp⟩ := cauchySeq_tendsto_of_complete hCauchy
  have hp_mem (n : ℕ) : p ∈ S (seq n) :=
    (hS_closed (seq n)).mem_of_tendsto hp
      (eventually_atTop.mpr ⟨n, fun m hm ↦ hseq_mem hm⟩)
  have hp0 : f p + α * dist p x₀ ≤ f x₀ := hp_mem 0
  have hfxp : f p ≤ f x₀ := by linarith [mul_nonneg hα.le (dist_nonneg : 0 ≤ dist p x₀)]
  have hdistp : dist p x₀ ≤ lam := by
    have h1 : α * dist p x₀ ≤ ε := by linarith [hx₀ p]
    rw [show α = ε / lam from rfl] at h1
    have h2 := mul_le_mul_of_nonneg_left h1 hlam.le
    have h3 : lam * (ε / lam * dist p x₀) = ε * dist p x₀ := by field_simp
    rw [h3] at h2
    nlinarith
  refine ⟨p, hfxp, hdistp, fun q ↦ ?_⟩
  by_contra! hlt
  have hq_mem : q ∈ S p := by change f q + α * dist q p ≤ f p; linarith
  have hqp : dist q p = 0 := by
    have hlim : Tendsto (fun n ↦ 2 * ((f (seq n) - sInf (f '' S (seq n))) / α)) atTop (𝓝 0) := by
      have := (hgap_zero.div_const α).const_mul 2
      simpa only [zero_div, mul_zero] using this
    refine le_antisymm (ge_of_tendsto' hlim fun n ↦ ?_) dist_nonneg
    have hq' := hdist_in n (hS_sub (hp_mem n) hq_mem)
    have hp' := hdist_in n (hp_mem n)
    linarith [dist_triangle q (seq n) p, dist_comm (seq n) p]
  have hEq : q = p := dist_eq_zero.mp hqp
  rw [hEq, dist_self, mul_zero, add_zero] at hlt
  exact lt_irrefl _ hlt

/-! ### Proximal normal cone and Hilbert-space forward invariance -/

/-- The proximal (Bony–Brezis) outer normal cone to a set `K` in a real Hilbert space:
vectors `n` such that `⟪n, q - p⟫ ≤ σ * ‖q - p‖²` for some `σ ≥ 0` and all `q ∈ K`. -/
@[expose, folklore]
def proximalNormalCone {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (K : Set H) (p : H) : Set H :=
  {n : H | ∃ σ ≥ (0 : ℝ), ∀ q ∈ K, ⟪n, q - p⟫_ℝ ≤ σ * ‖q - p‖ ^ 2}

/-- A nearest point `p ∈ K` to `x` produces a proximal outer normal `x - p`. -/
theorem sub_mem_proximalNormalCone_of_dist_le
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {x p : H} (hmin : ∀ q ∈ K, ‖x - p‖ ≤ ‖x - q‖) :
    x - p ∈ proximalNormalCone K p := by
  refine ⟨1 / 2, by norm_num, fun q hq ↦ ?_⟩
  have hsq : ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 := by
    have := hmin q hq
    nlinarith [norm_nonneg (x - p), norm_nonneg (x - q)]
  have hexp : ‖x - q‖ ^ 2 = ‖x - p‖ ^ 2 - 2 * ⟪x - p, q - p⟫_ℝ + ‖q - p‖ ^ 2 := by
    rw [show x - q = (x - p) - (q - p) by abel, norm_sub_sq_real]
  linarith

/-- Every proximal outer normal pairs nonpositively with every vector in the Bouligand
contingent cone `posTangentConeAt K p`. -/
theorem inner_le_zero_of_mem_proximalNormalCone_of_mem_posTangentConeAt
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {p n w : H}
    (hn : n ∈ proximalNormalCone K p) (hw : w ∈ posTangentConeAt K p) :
    ⟪n, w⟫_ℝ ≤ 0 := by
  obtain ⟨σ, hσ, hq⟩ := hn
  obtain ⟨h, u, hh_pos, hh0, hu, huK⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
  have hlim_l : Tendsto (fun k ↦ ⟪n, u k⟫_ℝ) atTop (𝓝 ⟪n, w⟫_ℝ) :=
    tendsto_const_nhds.inner hu
  have hlim_r : Tendsto (fun k ↦ σ * (h k * ‖u k‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero] using (hh0.mul (hu.norm.pow 2)).const_mul σ
  refine le_of_tendsto_of_tendsto' hlim_l hlim_r fun k ↦ ?_
  have hk := hq (p + h k • u k) (huK k)
  rw [add_sub_cancel_left, real_inner_smul_right, norm_smul, Real.norm_of_nonneg (hh_pos k).le,
    mul_pow] at hk
  have hdiv := mul_le_mul_of_nonneg_left hk (inv_nonneg.mpr (hh_pos k).le)
  have hpos : h k ≠ 0 := (hh_pos k).ne'
  calc ⟪n, u k⟫_ℝ
      = (h k)⁻¹ * (h k * ⟪n, u k⟫_ℝ) := by field_simp
    _ ≤ (h k)⁻¹ * (σ * ((h k) ^ 2 * ‖u k‖ ^ 2)) := hdiv
    _ = σ * (h k * ‖u k‖ ^ 2) := by field_simp

private lemma ekeland_inner_tangent_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K : Set H} {x p : H} {α : ℝ} (_hα : 0 ≤ α)
    (hekel : ∀ q ∈ K, ‖x - p‖ ^ 2 ≤ ‖x - q‖ ^ 2 + α * ‖q - p‖)
    {w : H} (hw : w ∈ posTangentConeAt K p) :
    2 * ⟪x - p, w⟫_ℝ ≤ α * ‖w‖ := by
  obtain ⟨h, u, hh_pos, hh0, hu, huK⟩ := mem_posTangentConeAt_iff_exists_seq_pos.mp hw
  have hlim_l : Tendsto (fun k ↦ 2 * ⟪x - p, u k⟫_ℝ) atTop (𝓝 (2 * ⟪x - p, w⟫_ℝ)) :=
    (tendsto_const_nhds.inner hu).const_mul 2
  have hlim_r : Tendsto (fun k ↦ h k * ‖u k‖ ^ 2 + α * ‖u k‖) atTop (𝓝 (α * ‖w‖)) := by
    simpa only [zero_mul, zero_add] using
      (hh0.mul (hu.norm.pow 2)).add (hu.norm.const_mul α)
  refine le_of_tendsto_of_tendsto' hlim_l hlim_r fun k ↦ ?_
  have hk := hekel (p + h k • u k) (huK k)
  have hnorm1 : ‖x - (p + h k • u k)‖ ^ 2 =
      ‖x - p‖ ^ 2 - 2 * (h k * ⟪x - p, u k⟫_ℝ) + (h k) ^ 2 * ‖u k‖ ^ 2 := by
    rw [show x - (p + h k • u k) = (x - p) - h k • u k by abel,
      norm_sub_sq_real, real_inner_smul_right, norm_smul,
      Real.norm_of_nonneg (hh_pos k).le, mul_pow]
  have hnorm2 : ‖p + h k • u k - p‖ = h k * ‖u k‖ := by
    rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg (hh_pos k).le]
  rw [hnorm1, hnorm2] at hk
  have hineq : h k * (2 * ⟪x - p, u k⟫_ℝ) ≤ h k * (h k * ‖u k‖ ^ 2 + α * ‖u k‖) := by
    nlinarith
  exact le_of_mul_le_mul_left hineq (hh_pos k)

private lemma infDist_sq_absolutelyContinuousOnInterval
    {H : Type*} [NormedAddCommGroup H]
    {K : Set H} {γ : ℝ → H} {a b : ℝ}
    (hγ : AbsolutelyContinuousOnInterval γ a b) :
    AbsolutelyContinuousOnInterval (fun t ↦ Metric.infDist (γ t) K ^ 2) a b := by
  have hd : AbsolutelyContinuousOnInterval (fun t ↦ Metric.infDist (γ t) K) a b :=
    (Metric.lipschitz_infDist_pt K).comp_absolutelyContinuousOnInterval hγ
  exact hd.comp_of_contDiffAt (φ := fun r : ℝ ↦ r ^ 2)
    fun _ _ ↦ (contDiff_id.pow 2).contDiffAt

/-- **Infinite-dimensional closed-set forward invariance under contingent tangency.**
Let `K` be ANY closed set (no convexity, boundedness, or interior needed) in ANY real
Hilbert space `H` (no properness, separability, or finite dimension needed). If an
absolutely continuous curve `γ` starts in `K` and a.e. has derivative `v` satisfying a
Lipschitz-relative tangency bound: for every `p ∈ K` there exists `w ∈ posTangentConeAt K p`
with `‖v - w‖ ≤ k t * ‖γ t - p‖`, then `γ t ∈ K` for all `t ∈ [a, b]`.
Adapted from [clarke1998] (differs from the finite-dimensional proximal-normal proof by
using Ekeland's variational principle on arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Hilbert-space proximal and contingent invariance"
  (relation := adapted)]
theorem mem_closed_of_ac_ae_tangent_lipschitz_hilbert
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : IsClosed K)
    {γ : ℝ → H} {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hk : IntervalIntegrable k volume a b)
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (ha : γ a ∈ K)
    (htan : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∃ v, HasDerivAt γ v t ∧
        ∀ p ∈ K, ∃ w ∈ posTangentConeAt K p, ‖v - w‖ ≤ k t * ‖γ t - p‖) :
    ∀ t ∈ Icc a b, γ t ∈ K := by
  have hKne : K.Nonempty := ⟨γ a, ha⟩
  have : CompleteSpace K := hK.completeSpace_coe
  let φ : ℝ → ℝ := fun t ↦ Metric.infDist (γ t) K ^ 2
  have hφ_ac : AbsolutelyContinuousOnInterval φ a b :=
    infDist_sq_absolutelyContinuousOnInterval hγ
  have hbound : ∀ t ∈ Icc a b, φ t ≤ 0 := by
    apply le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above hab hφ_ac (hk.const_mul 2)
    · simp only [φ, Metric.infDist_zero_of_mem ha, zero_pow two_ne_zero, le_rfl]
    · have hφ_diff : ∀ᵐ t ∂volume.restrict (Icc a b), DifferentiableAt ℝ φ t := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hφ_ac.ae_differentiableAt] with t ht hmem
        exact ht (by rwa [uIcc_of_le hab])
      filter_upwards [htan, hφ_diff, hk_nn] with t ⟨v, hder, htv⟩ hφd hkt_nn hpos
      set d : ℝ := Metric.infDist (γ t) K
      have hd_pos : 0 < d := by
        by_contra hle
        push Not at hle
        have hzero : d = 0 := le_antisymm hle Metric.infDist_nonneg
        have : φ t = 0 := by simp [φ, d, hzero]
        linarith
      -- For each small `s > 0`, pick an Ekeland approximate nearest point `p_s ∈ K`.
      have hsec (s : ℝ) (hs : 0 < s) :
          (φ (t + s) - φ t) / s ≤
            2 * k t * (d + s ^ 2 + s ^ 4) ^ 2 +
            (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) +
            2 * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ +
            s * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 +
            (2 * d * s ^ 3 + s ^ 7) := by
        have hδ : 0 < s ^ 4 := by positivity
        obtain ⟨q₀, hq₀K, hq₀⟩ := (Metric.infDist_lt_iff hKne).mp
          (by linarith : d < d + s ^ 4)
        rw [dist_eq_norm] at hq₀
        let ε : ℝ := 2 * d * s ^ 4 + s ^ 8
        have hε : 0 < ε := by positivity
        have hlam : 0 < s ^ 2 := by positivity
        have happrox (q : K) : ‖γ t - q₀‖ ^ 2 ≤ ‖γ t - q.1‖ ^ 2 + ε := by
          have hdq : d ≤ ‖γ t - q.1‖ := by
            simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem q.2
          have h1 : ‖γ t - q₀‖ ^ 2 ≤ (d + s ^ 4) ^ 2 := by
            nlinarith [norm_nonneg (γ t - q₀), hd_pos, hδ]
          have h2 : d ^ 2 ≤ ‖γ t - q.1‖ ^ 2 := by
            nlinarith [norm_nonneg (γ t - q.1), hd_pos]
          dsimp only [ε]
          nlinarith
        obtain ⟨pK, hp_le, hp_dist, hekel⟩ := exists_ekeland_min
          (f := fun q : K ↦ ‖γ t - q.1‖ ^ 2)
          ((continuous_const.sub continuous_subtype_val).norm.pow 2)
          (c := 0) (fun _ ↦ sq_nonneg _) hε hlam (x₀ := ⟨q₀, hq₀K⟩) happrox
        set p : H := pK.1
        have hpK_mem : p ∈ K := pK.2
        have hdist_xp : ‖γ t - p‖ ≤ d + s ^ 2 + s ^ 4 := by
          have h1 : ‖p - q₀‖ ≤ s ^ 2 := by
            simpa only [Subtype.dist_eq, dist_eq_norm] using hp_dist
          calc ‖γ t - p‖ = ‖(γ t - q₀) - (p - q₀)‖ := by congr 1; abel
            _ ≤ ‖γ t - q₀‖ + ‖p - q₀‖ := norm_sub_le _ _
            _ ≤ (d + s ^ 4) + s ^ 2 := by linarith
            _ = d + s ^ 2 + s ^ 4 := by ring
        have hp_sq : ‖γ t - p‖ ^ 2 ≤ d ^ 2 + ε := by
          have h1 : ‖γ t - q₀‖ ^ 2 ≤ (d + s ^ 4) ^ 2 := by
            nlinarith [norm_nonneg (γ t - q₀), hd_pos, hδ]
          dsimp only [ε]
          nlinarith
        have hekel' : ∀ q ∈ K, ‖γ t - p‖ ^ 2 ≤ ‖γ t - q‖ ^ 2 + (ε / s ^ 2) * ‖q - p‖ := by
          intro q hq
          simpa only [Subtype.dist_eq, dist_eq_norm] using hekel ⟨q, hq⟩
        obtain ⟨w, hwT, hvw⟩ := htv p hpK_mem
        have hinner_w : 2 * ⟪γ t - p, w⟫_ℝ ≤ (ε / s ^ 2) * ‖w‖ :=
          ekeland_inner_tangent_bound (div_nonneg hε.le hlam.le) hekel' hwT
        have hw_norm : ‖w‖ ≤ ‖v‖ + k t * (d + s ^ 2 + s ^ 4) := by
          calc ‖w‖ = ‖v - (v - w)‖ := by congr 1; abel
            _ ≤ ‖v‖ + ‖v - w‖ := norm_sub_le _ _
            _ ≤ ‖v‖ + k t * ‖γ t - p‖ := by linarith
            _ ≤ ‖v‖ + k t * (d + s ^ 2 + s ^ 4) := by
              nlinarith [hkt_nn, hdist_xp]
        have hinner_v : 2 * ⟪γ t - p, v⟫_ℝ ≤
            2 * k t * ‖γ t - p‖ ^ 2 + (ε / s ^ 2) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) := by
          have hsplit : ⟪γ t - p, v⟫_ℝ = ⟪γ t - p, w⟫_ℝ + ⟪γ t - p, v - w⟫_ℝ := by
            rw [← inner_add_right, add_sub_cancel]
          have hcs : ⟪γ t - p, v - w⟫_ℝ ≤ k t * ‖γ t - p‖ ^ 2 := by
            calc ⟪γ t - p, v - w⟫_ℝ
                ≤ ‖γ t - p‖ * ‖v - w‖ := real_inner_le_norm _ _
              _ ≤ ‖γ t - p‖ * (k t * ‖γ t - p‖) :=
                mul_le_mul_of_nonneg_left hvw (norm_nonneg _)
              _ = k t * ‖γ t - p‖ ^ 2 := by ring
          have hαw : (ε / s ^ 2) * ‖w‖ ≤ (ε / s ^ 2) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) :=
            mul_le_mul_of_nonneg_left hw_norm (div_nonneg hε.le hlam.le)
          linarith
        have hφ_next : φ (t + s) ≤ ‖γ (t + s) - p‖ ^ 2 := by
          have hd_next : Metric.infDist (γ (t + s)) K ≤ ‖γ (t + s) - p‖ := by
            simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpK_mem
          nlinarith [Metric.infDist_nonneg (x := γ (t + s)) (s := K), norm_nonneg (γ (t + s) - p)]
        have hexp : ‖γ (t + s) - p‖ ^ 2 - ‖γ t - p‖ ^ 2 =
            2 * s * ⟪γ t - p, v⟫_ℝ +
            2 * ⟪γ t - p, γ (t + s) - γ t - s • v⟫_ℝ +
            ‖γ (t + s) - γ t‖ ^ 2 := by
          have h1 : ‖γ (t + s) - p‖ ^ 2 =
              ‖γ t - p‖ ^ 2 + 2 * ⟪γ t - p, γ (t + s) - γ t⟫_ℝ + ‖γ (t + s) - γ t‖ ^ 2 := by
            rw [show γ (t + s) - p = (γ t - p) + (γ (t + s) - γ t) by abel, norm_add_sq_real]
          have h2 : ⟪γ t - p, γ (t + s) - γ t⟫_ℝ =
              s * ⟪γ t - p, v⟫_ℝ + ⟪γ t - p, γ (t + s) - γ t - s • v⟫_ℝ := by
            have := inner_add_right (𝕜 := ℝ) (γ t - p) (s • v) (γ (t + s) - γ t - s • v)
            rw [add_sub_cancel, real_inner_smul_right] at this
            exact this
          linarith
        have herr1 : 2 * ⟪γ t - p, γ (t + s) - γ t - s • v⟫_ℝ ≤
            2 * s * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ := by
          have hnorm_eq : ‖γ (t + s) - γ t - s • v‖ = s * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ := by
            have : γ (t + s) - γ t - s • v = s • (s⁻¹ • (γ (t + s) - γ t) - v) := by
              rw [smul_sub, smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
            rw [this, norm_smul, Real.norm_of_nonneg hs.le]
          calc 2 * ⟪γ t - p, γ (t + s) - γ t - s • v⟫_ℝ
              ≤ 2 * (‖γ t - p‖ * ‖γ (t + s) - γ t - s • v‖) := by
                linarith [real_inner_le_norm (γ t - p) (γ (t + s) - γ t - s • v)]
            _ = 2 * s * ‖γ t - p‖ * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ := by rw [hnorm_eq]; ring
            _ ≤ 2 * s * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ := by
                gcongr
        have hsq_eq : ‖γ (t + s) - γ t‖ ^ 2 = s ^ 2 * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 := by
          have hmul : s • (s⁻¹ • (γ (t + s) - γ t)) = γ (t + s) - γ t := by
            rw [smul_smul, mul_inv_cancel₀ hs.ne', one_smul]
          calc ‖γ (t + s) - γ t‖ ^ 2
              = ‖s • (s⁻¹ • (γ (t + s) - γ t))‖ ^ 2 := by rw [hmul]
            _ = s ^ 2 * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 := by
                rw [norm_smul, Real.norm_of_nonneg hs.le, mul_pow]
        have hα_simp : ε / s ^ 2 = 2 * d * s ^ 2 + s ^ 6 := by
          dsimp only [ε]; field_simp
        have hε_div : ε / s = 2 * d * s ^ 3 + s ^ 7 := by
          dsimp only [ε]; field_simp
        have hxp_sq : ‖γ t - p‖ ^ 2 ≤ (d + s ^ 2 + s ^ 4) ^ 2 := by
          nlinarith [norm_nonneg (γ t - p), hd_pos, hδ, hlam]
        have hnum : φ (t + s) - φ t ≤
            2 * s * k t * (d + s ^ 2 + s ^ 4) ^ 2 +
            s * (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) +
            2 * s * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ +
            s ^ 2 * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 + ε := by
          have h1 : 2 * s * k t * ‖γ t - p‖ ^ 2 ≤ 2 * s * k t * (d + s ^ 2 + s ^ 4) ^ 2 :=
            mul_le_mul_of_nonneg_left hxp_sq (by positivity)
          rw [hα_simp] at hinner_v
          have hmul := mul_le_mul_of_nonneg_left hinner_v hs.le
          have hd_eq : φ t = d ^ 2 := rfl
          linarith
        rw [div_le_iff₀ hs]
        have hrhs_eq : (2 * k t * (d + s ^ 2 + s ^ 4) ^ 2 +
            (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) +
            2 * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ +
            s * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 +
            (2 * d * s ^ 3 + s ^ 7)) * s =
            2 * s * k t * (d + s ^ 2 + s ^ 4) ^ 2 +
            s * (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) +
            2 * s * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ +
            s ^ 2 * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 + ε := by
          dsimp only [ε]; ring
        linarith
      -- Let s → 0⁺.
      have hlhs : Tendsto (fun s : ℝ ↦ (φ (t + s) - φ t) / s) (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ t)) := by
        refine hφd.hasDerivAt.tendsto_slope_zero_right.congr fun s ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hsr : Tendsto (fun s : ℝ ↦ s) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have hslope_γ : Tendsto (fun s : ℝ ↦ s⁻¹ • (γ (t + s) - γ t)) (𝓝[>] (0 : ℝ)) (𝓝 v) :=
        hder.tendsto_slope_zero_right
      have hD : Tendsto (fun s : ℝ ↦ d + s ^ 2 + s ^ 4) (𝓝[>] (0 : ℝ)) (𝓝 d) := by
        simpa using ((tendsto_const_nhds.add (hsr.pow 2)).add (hsr.pow 4))
      have hrhs : Tendsto (fun s : ℝ ↦
          2 * k t * (d + s ^ 2 + s ^ 4) ^ 2 +
          (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)) +
          2 * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖ +
          s * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2 +
          (2 * d * s ^ 3 + s ^ 7)) (𝓝[>] (0 : ℝ)) (𝓝 (2 * k t * d ^ 2)) := by
        have ht1 : Tendsto (fun s : ℝ ↦ 2 * k t * (d + s ^ 2 + s ^ 4) ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 (2 * k t * d ^ 2)) := (hD.pow 2).const_mul (2 * k t)
        have ht2 : Tendsto (fun s : ℝ ↦ (2 * d * s ^ 2 + s ^ 6) * (‖v‖ + k t * (d + s ^ 2 + s ^ 4)))
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          have ha : Tendsto (fun s : ℝ ↦ 2 * d * s ^ 2 + s ^ 6) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
            simpa using ((hsr.pow 2).const_mul (2 * d)).add (hsr.pow 6)
          have hb : Tendsto (fun s : ℝ ↦ ‖v‖ + k t * (d + s ^ 2 + s ^ 4))
              (𝓝[>] (0 : ℝ)) (𝓝 (‖v‖ + k t * d)) :=
            tendsto_const_nhds.add (hD.const_mul (k t))
          simpa only [zero_mul] using ha.mul hb
        have ht3 : Tendsto (fun s : ℝ ↦
            2 * (d + s ^ 2 + s ^ 4) * ‖s⁻¹ • (γ (t + s) - γ t) - v‖)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [sub_self, norm_zero, mul_zero] using
            (hD.const_mul 2).mul (hslope_γ.sub_const v).norm
        have ht4 : Tendsto (fun s : ℝ ↦ s * ‖s⁻¹ • (γ (t + s) - γ t)‖ ^ 2)
            (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa only [zero_mul] using hsr.mul (hslope_γ.norm.pow 2)
        have ht5 : Tendsto (fun s : ℝ ↦ 2 * d * s ^ 3 + s ^ 7) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using ((hsr.pow 3).const_mul (2 * d)).add (hsr.pow 7)
        simpa only [add_zero] using (((ht1.add ht2).add ht3).add ht4).add ht5
      have hres := le_of_tendsto_of_tendsto hlhs hrhs
        (eventually_nhdsWithin_of_forall fun s hs ↦ hsec s hs)
      simpa only [φ, d, sub_zero] using hres
  intro t ht
  exact (hK.mem_iff_infDist_zero hKne).mpr (by
    have hsq : Metric.infDist (γ t) K ^ 2 ≤ 0 := hbound t ht
    nlinarith [Metric.infDist_nonneg (x := γ t) (s := K)])

/-- **Nonautonomous Carathéodory Nagumo invariance on arbitrary real Hilbert spaces.**
For ANY closed set `K` (nonconvex, unbounded, no interior) in ANY real Hilbert space `H`
(no properness, separability, or finite dimension), if a locally Carathéodory Lipschitz
field `f` satisfies `f r p ∈ posTangentConeAt K p` for all `p ∈ K` a.e. in forward time,
then `K` is forward invariant under the actual constructed evolution `hf.evolution`.
Adapted from [clarke1998] (differs from the autonomous finite-dimensional statement by
covering nonautonomous Carathéodory ODEs on arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Hilbert-space proximal and contingent invariance"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_tangent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {K : Set H} (hK : IsClosed K)
    {s t : ℝ} (hst : s ≤ t)
    (htan : ∀ᵐ r ∂volume.restrict (Ici s), ∀ p ∈ K, f r p ∈ posTangentConeAt K p) :
    MapsTo (fun x ↦ hf.evolution s x t) K K := by
  intro x hx
  have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
  have hk_int : IntervalIntegrable k volume s t :=
    (hf.1.integrableOn_isCompact isCompact_Icc).intervalIntegrable
  refine mem_closed_of_ac_ae_tangent_lipschitz_hilbert hK hst
    (hf.absolutelyContinuousOnInterval_evolution s x s t) hk_int (ae_restrict_of_ae hf.2.1)
    (by simpa only [hf.evolution_initial] using hx) ?_ t (right_mem_Icc.mpr hst)
  filter_upwards [hf.ae_hasDerivAt_evolution s x s t,
    ae_mono (Measure.restrict_mono hsub le_rfl) htan,
    ae_restrict_of_ae hf.2.2.2.2] with r hder hr hlip
  refine ⟨f r (hf.evolution s x r), hder, fun p hp ↦ ⟨f r p, hr p hp, ?_⟩⟩
  exact hlip (hf.evolution s x r) p

/-- **Boundary-only nonautonomous Carathéodory Nagumo invariance on arbitrary Hilbert spaces.**
Tangency needs only to be checked on `frontier K`. -/
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_frontier_tangent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {K : Set H} (hK : IsClosed K)
    {s t : ℝ} (hst : s ≤ t)
    (htan : ∀ᵐ r ∂volume.restrict (Ici s), ∀ p ∈ frontier K, f r p ∈ posTangentConeAt K p) :
    MapsTo (fun x ↦ hf.evolution s x t) K K := by
  refine hf.evolution_mapsTo_closed_of_tangent hK hst ?_
  filter_upwards [htan] with r hr p hp
  by_cases hpint : p ∈ interior K
  · rw [posTangentConeAt, tangentConeAt_of_mem_nhds (mem_interior_iff_mem_nhds.mp hpint)]
    trivial
  · exact hr p ⟨subset_closure hp, hpint⟩

/-- **Clarke tangent-cone forward invariance for Carathéodory ODEs on arbitrary Hilbert spaces.** -/
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_clarke_tangent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {K : Set H} (hK : IsClosed K)
    {s t : ℝ} (hst : s ≤ t)
    (htan : ∀ᵐ r ∂volume.restrict (Ici s), ∀ p ∈ K, f r p ∈ distClarkeTangentCone K p) :
    MapsTo (fun x ↦ hf.evolution s x t) K K := by
  refine hf.evolution_mapsTo_closed_of_tangent hK hst ?_
  filter_upwards [htan] with r hr p hp
  exact distClarkeTangentCone_subset_posTangentConeAt K p (hr p hp)

/-- **Bony–Brezis proximal outer-normal forward invariance for Carathéodory ODEs.**
Let `K` be a closed proximinal set (for instance, any closed set in a proper/finite-dimensional
Hilbert space, or any closed convex set in an arbitrary real Hilbert space). If a.e. in forward
time `⟪n, f r p⟫ ≤ 0` holds for every `p ∈ K` and every proximal outer normal
`n ∈ proximalNormalCone K p`, then `K` is forward invariant under `hf.evolution`.
Adapted from [clarke1998] (differs from the autonomous statement by treating nonautonomous
Carathéodory evolutions on closed proximinal sets in arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Bony-Brezis proximal normal invariance"
  (relation := adapted)]
theorem IsLocallyCaratheodoryLipschitz.evolution_mapsTo_closed_of_bony_brezis
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : ℝ → H → H} {k : ℝ → ℝ} (hf : IsLocallyCaratheodoryLipschitz f k)
    {K : Set H} (hK : IsClosed K)
    (hprox : ∀ x : H, K.Nonempty → ∃ p ∈ K, Metric.infDist x K = dist x p)
    {s t : ℝ} (hst : s ≤ t)
    (hnorm : ∀ᵐ r ∂volume.restrict (Ici s),
      ∀ p ∈ K, ∀ n ∈ proximalNormalCone K p, ⟪n, f r p⟫_ℝ ≤ 0) :
    MapsTo (fun x ↦ hf.evolution s x t) K K := by
  intro x hx
  have hKne : K.Nonempty := ⟨x, hx⟩
  let γ : ℝ → H := fun r ↦ hf.evolution s x r
  let φ : ℝ → ℝ := fun r ↦ Metric.infDist (γ r) K ^ 2
  have hγ_ac : AbsolutelyContinuousOnInterval γ s t :=
    hf.absolutelyContinuousOnInterval_evolution s x s t
  have hφ_ac : AbsolutelyContinuousOnInterval φ s t :=
    infDist_sq_absolutelyContinuousOnInterval hγ_ac
  have hk_int : IntervalIntegrable k volume s t :=
    (hf.1.integrableOn_isCompact isCompact_Icc).intervalIntegrable
  have hbound : ∀ r ∈ Icc s t, φ r ≤ 0 := by
    apply le_of_absolutelyContinuousOnInterval_ae_deriv_le_mul_above hst hφ_ac (hk_int.const_mul 2)
    · simp only [φ, γ, hf.evolution_initial, Metric.infDist_zero_of_mem hx,
        zero_pow two_ne_zero, le_rfl]
    · have hsub : Icc s t ⊆ Ici s := fun _ hr ↦ hr.1
      have hφ_diff : ∀ᵐ r ∂volume.restrict (Icc s t), DifferentiableAt ℝ φ r := by
        rw [ae_restrict_iff' measurableSet_Icc]
        filter_upwards [hφ_ac.ae_differentiableAt] with r hr hmem
        exact hr (by rwa [uIcc_of_le hst])
      filter_upwards [hf.ae_hasDerivAt_evolution s x s t,
        ae_mono (Measure.restrict_mono hsub le_rfl) hnorm,
        ae_restrict_of_ae hf.2.2.2.2,
        hφ_diff] with r hder hr hlip hφd _
      obtain ⟨p, hpK, hp_dist⟩ := hprox (γ r) hKne
      have hmin : ∀ q ∈ K, ‖γ r - p‖ ≤ ‖γ r - q‖ := fun q hq ↦ by
        rw [← dist_eq_norm, ← dist_eq_norm, ← hp_dist]
        exact Metric.infDist_le_dist_of_mem hq
      have hnp : γ r - p ∈ proximalNormalCone K p := sub_mem_proximalNormalCone_of_dist_le hmin
      have hinner_p : ⟪γ r - p, f r p⟫_ℝ ≤ 0 := hr p hpK (γ r - p) hnp
      have hinner_lip : ⟪γ r - p, f r (γ r) - f r p⟫_ℝ ≤ k r * ‖γ r - p‖ ^ 2 := by
        calc ⟪γ r - p, f r (γ r) - f r p⟫_ℝ
            ≤ ‖γ r - p‖ * ‖f r (γ r) - f r p‖ := real_inner_le_norm _ _
          _ ≤ ‖γ r - p‖ * (k r * ‖γ r - p‖) :=
            mul_le_mul_of_nonneg_left (hlip (γ r) p) (norm_nonneg _)
          _ = k r * ‖γ r - p‖ ^ 2 := by ring
      have hinner_tot : ⟪γ r - p, f r (γ r)⟫_ℝ ≤ k r * φ r := by
        have hsplit : ⟪γ r - p, f r (γ r)⟫_ℝ =
            ⟪γ r - p, f r p⟫_ℝ + ⟪γ r - p, f r (γ r) - f r p⟫_ℝ := by
          rw [← inner_add_right, add_sub_cancel]
        have hφ_eq : ‖γ r - p‖ ^ 2 = φ r := by
          simp only [φ, hp_dist, dist_eq_norm]
        rw [hφ_eq] at hinner_lip
        linarith
      have hsq_der : HasDerivAt (fun u ↦ ‖γ u - p‖ ^ 2) (2 * ⟪γ r - p, f r (γ r)⟫_ℝ) r :=
        (hder.sub_const p).norm_sq
      have hle_slope : ∀ᶠ u in 𝓝[>] (0 : ℝ),
          (φ (r + u) - φ r) / u ≤ (‖γ (r + u) - p‖ ^ 2 - ‖γ r - p‖ ^ 2) / u := by
        filter_upwards [self_mem_nhdsWithin] with u (hu : 0 < u)
        have hnext : φ (r + u) ≤ ‖γ (r + u) - p‖ ^ 2 := by
          have hd : Metric.infDist (γ (r + u)) K ≤ ‖γ (r + u) - p‖ := by
            simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hpK
          nlinarith [Metric.infDist_nonneg (x := γ (r + u)) (s := K), norm_nonneg (γ (r + u) - p)]
        have heq : φ r = ‖γ r - p‖ ^ 2 := by simp only [φ, hp_dist, dist_eq_norm]
        exact div_le_div_of_nonneg_right (by linarith) hu.le
      have hlhs : Tendsto (fun u : ℝ ↦ (φ (r + u) - φ r) / u) (𝓝[>] (0 : ℝ)) (𝓝 (deriv φ r)) := by
        refine hφd.hasDerivAt.tendsto_slope_zero_right.congr fun u ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hrhs : Tendsto (fun u : ℝ ↦ (‖γ (r + u) - p‖ ^ 2 - ‖γ r - p‖ ^ 2) / u)
          (𝓝[>] (0 : ℝ)) (𝓝 (2 * ⟪γ r - p, f r (γ r)⟫_ℝ)) := by
        refine hsq_der.tendsto_slope_zero_right.congr fun u ↦ ?_
        simp [smul_eq_mul, div_eq_inv_mul]
      have hres := le_of_tendsto_of_tendsto hlhs hrhs hle_slope
      linarith
  exact (hK.mem_iff_infDist_zero hKne).mpr (by
    have hsq : Metric.infDist (γ t) K ^ 2 ≤ 0 := hbound t (right_mem_Icc.mpr hst)
    nlinarith [Metric.infDist_nonneg (x := γ t) (s := K)])

/-- **Strong forward invariance for nonautonomous Lipschitz differential inclusions** on
arbitrary closed sets in arbitrary real Hilbert spaces (no properness or convexity needed). -/
theorem closed_invariant_of_lipschitz_inclusion_tangent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {K : Set H} (hK : IsClosed K)
    {F : ℝ → H → Set H} {γ : ℝ → H} {k : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hγ : AbsolutelyContinuousOnInterval γ a b)
    (hk : IntervalIntegrable k volume a b)
    (hk_nn : ∀ᵐ t ∂volume.restrict (Icc a b), 0 ≤ k t)
    (ha : γ a ∈ K)
    (hsol : ∀ᵐ t ∂volume.restrict (Icc a b), ∃ v, HasDerivAt γ v t ∧ v ∈ F t (γ t))
    (hFLip : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ x y v, v ∈ F t x → ∃ w ∈ F t y, ‖v - w‖ ≤ k t * ‖x - y‖)
    (htan : ∀ᵐ t ∂volume.restrict (Icc a b),
      ∀ p ∈ K, F t p ⊆ posTangentConeAt K p) :
    ∀ t ∈ Icc a b, γ t ∈ K := by
  refine mem_closed_of_ac_ae_tangent_lipschitz_hilbert hK hab hγ hk hk_nn ha ?_
  filter_upwards [hsol, hFLip, htan] with t ⟨v, hder, hv⟩ hlip ht
  refine ⟨v, hder, fun p hp ↦ ?_⟩
  obtain ⟨w, hwF, hvw⟩ := hlip (γ t) p v hv
  exact ⟨w, ht p hp hwF, hvw⟩

end ODE
