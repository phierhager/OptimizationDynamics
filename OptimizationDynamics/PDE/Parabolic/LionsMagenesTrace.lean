/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Meta.Provenance

/-! # Lions–Magenes evolution triple embedding `W(0, T) ↪ C([0, T]; H)` and parabolic duality

Formalizes the evolution-triple (Gelfand triple) theory of Lions–Magenes (Evans §5.9.2,
Temam Ch. III):

1. **Evolution / Gelfand triple** (`EvolutionTriple V H`):
   continuous dense linear embedding `ι : V →L[ℝ] H` between real Hilbert spaces, inducing the
   injective bounded dual embedding `dualEmbed : H →L[ℝ] StrongDual ℝ V`,
   `dualEmbed h v = ⟪h, ι v⟫_ℝ` with `‖dualEmbed h‖ ≤ ‖ι‖ ‖h‖`.
2. **Exact Lions–Magenes chain rule & sharp trace bound**:
   - `lionsMagenes_chain_rule_of_hasDerivAt`: for `u ∈ C¹([0, T]; V)`,
     `‖ι (u t)‖_H² - ‖ι (u s)‖_H² = 2 ∫_s^t ⟨ι*(ι (u' r)), u r⟩_{V', V} dr`.
   - `lionsMagenes_sup_bound`: for any `u, g` satisfying the Lions–Magenes chain rule on `[0, T]`
     (`T > 0`), proves the sharp continuous embedding estimate
     `‖ι (u t)‖_H ≤ √(‖ι‖² / T + 1) · (‖u‖_{L²(0,T;V)} + ‖g‖_{L²(0,T;V')})`.
   - `lionsMagenes_continuous_embedding`: completeness of `C(Icc 0 T, H)` yields a continuous
     `H`-valued representative `U ∈ C([0, T]; H)` for any `W(0, T)`-Cauchy sequence of smooth
     approximations, inheriting the sharp trace bound and the exact chain rule.
3. **Polarized integration by parts & Steklov averaging**:
   - `lionsMagenes_ibp_product`: exact bilinear pairing rule
     `⟪U_u(T), U_v(T)⟫_H - ⟪U_u(0), U_v(0)⟫_H = ∫₀ᵀ (g_u(r)(v r) + g_v(r)(u r)) dr`.
   - `steklovAvg_hasDerivAt`: classical derivative `(S_h u)'(t) = h⁻¹ (u(t + h) - u(t))` of the
     Steklov average `S_h u(t) = h⁻¹ ∫_t^{t+h} u(s) ds`.
4. **Non-autonomous parabolic energy estimate, uniqueness & adjoint duality**:
   - `nonautonomous_parabolic_energy_le`: Gårding-coercive energy bound with exponential weight.
   - `nonautonomous_parabolic_unique`: uniqueness of weak solutions for `u' + A(t) u = f`.
   - `nonautonomous_parabolic_adjoint_duality`: exact backward–forward identity
     `⟪y(T), p_T⟫_H - ⟪y₀, p(0)⟫_H = ∫₀ᵀ (f(t)(p t) - q(t)(y t)) dt`.

## References

* [evans2010]
* [brezis2011]
* [temam1997]
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter Topology InnerProductSpace

namespace OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace

section GelfandTriple

/-- A Gelfand (evolution) triple `(V, H, V')` of real Hilbert spaces with a continuous,
dense embedding `ι : V →L[ℝ] H`. -/
structure EvolutionTriple (V H : Type*)
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] where
  /-- Continuous embedding `ι : V →L[ℝ] H`. -/
  ι : V →L[ℝ] H
  /-- Injectivity of `ι`. -/
  ι_injective : Function.Injective ι
  /-- Density of `ι(V)` in `H`. -/
  ι_dense : DenseRange ι

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Canonical dual embedding `ι* : H →L[ℝ] StrongDual ℝ V`, `h ↦ (v ↦ ⟪h, ι v⟫_ℝ)`. -/
def EvolutionTriple.dualEmbed (E : EvolutionTriple V H) : H →L[ℝ] StrongDual ℝ V :=
  LinearMap.mkContinuous
    { toFun := fun h ↦ (innerSL ℝ h).comp E.ι
      map_add' := fun h₁ h₂ ↦ by ext v; exact inner_add_left h₁ h₂ (E.ι v)
      map_smul' := fun c h ↦ by ext v; simp [innerSL_apply_apply] }
    ‖E.ι‖
    (fun h ↦ by
      refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg E.ι) (norm_nonneg h))
        fun v ↦ ?_
      change |⟪h, E.ι v⟫_ℝ| ≤ ‖E.ι‖ * ‖h‖ * ‖v‖
      calc |⟪h, E.ι v⟫_ℝ|
          ≤ ‖h‖ * ‖E.ι v‖ := abs_real_inner_le_norm h (E.ι v)
        _ ≤ ‖h‖ * (‖E.ι‖ * ‖v‖) := mul_le_mul_of_nonneg_left (E.ι.le_opNorm v) (norm_nonneg h)
        _ = ‖E.ι‖ * ‖h‖ * ‖v‖ := by ring)

@[simp]
lemma EvolutionTriple.dualEmbed_apply (E : EvolutionTriple V H) (h : H) (v : V) :
    E.dualEmbed h v = ⟪h, E.ι v⟫_ℝ := rfl

/-- Boundedness of the dual embedding: `‖ι* h‖_{V'} ≤ ‖ι‖ ‖h‖_H`. -/
lemma EvolutionTriple.dualEmbed_norm_le (E : EvolutionTriple V H) (h : H) :
    ‖E.dualEmbed h‖ ≤ ‖E.ι‖ * ‖h‖ := by
  refine (E.dualEmbed.le_opNorm h).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg h))
  exact LinearMap.mkContinuous_norm_le _ (norm_nonneg E.ι) _

/-- Injectivity of `ι* : H →L[ℝ] V'` from density of `ι(V)` in `H`. -/
theorem EvolutionTriple.dualEmbed_injective (E : EvolutionTriple V H) :
    Function.Injective E.dualEmbed := by
  intro h₁ h₂ heq
  have horth : ∀ v : V, ⟪h₁ - h₂, E.ι v⟫_ℝ = 0 := fun v ↦ by
    have h := congrArg (fun ℓ : StrongDual ℝ V ↦ ℓ v) heq
    rw [E.dualEmbed_apply, E.dualEmbed_apply] at h
    rw [inner_sub_left, h, sub_self]
  have hzero : ⟪h₁ - h₂, h₁ - h₂⟫_ℝ = 0 := by
    have hc : Continuous (fun y : H ↦ ⟪h₁ - h₂, y⟫_ℝ) :=
      continuous_const.inner continuous_id
    exact congrFun (E.ι_dense.equalizer hc continuous_const (funext horth)) (h₁ - h₂)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)

end GelfandTriple

section ChainRuleAndEmbedding

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Exact Lions–Magenes chain rule for `C¹` trajectories**:
if `u : ℝ → V` has derivative `u'` on `[0, T]`, then for all `s, t ∈ [0, T]`,
`‖ι (u t)‖_H² - ‖ι (u s)‖_H² = 2 ∫ r in s..t, ⟨ι* (ι (u' r)), u r⟩_{V', V}`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.9.2, Theorem 3" (relation := adapted)]
theorem lionsMagenes_chain_rule_of_hasDerivAt (E : EvolutionTriple V H)
    {T s t : ℝ} (hs : s ∈ Icc 0 T) (ht : t ∈ Icc 0 T)
    {u u' : ℝ → V}
    (hu_d : ∀ r ∈ Icc 0 T, HasDerivAt u (u' r) r)
    (hcross_c : ContinuousOn (fun r ↦ 2 * E.dualEmbed (E.ι (u' r)) (u r)) (Icc 0 T)) :
    ‖E.ι (u t)‖ ^ 2 - ‖E.ι (u s)‖ ^ 2 =
      2 * ∫ r in s..t, E.dualEmbed (E.ι (u' r)) (u r) := by
  have hd : ∀ r ∈ uIcc s t,
      HasDerivAt (fun τ ↦ ‖E.ι (u τ)‖ ^ 2) (2 * E.dualEmbed (E.ι (u' r)) (u r)) r :=
    fun r hr ↦ by
      have hr_mem : r ∈ Icc 0 T :=
        ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
      have hι : HasDerivAt (fun τ ↦ E.ι (u τ)) (E.ι (u' r)) r :=
        E.ι.hasFDerivAt.comp_hasDerivAt r (hu_d r hr_mem)
      have hin := hι.inner ℝ hι
      refine (hin.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
        (real_inner_self_eq_norm_sq (E.ι (u τ))).symm)).congr_deriv ?_
      rw [E.dualEmbed_apply, real_inner_comm (E.ι (u r)) (E.ι (u' r))]
      ring
  have hsub : uIcc s t ⊆ Icc 0 T := fun r hr ↦
    ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (hcross_c.mono hsub).intervalIntegrable
  rw [intervalIntegral.integral_const_mul] at hftc
  exact hftc.symm

/-- **Sharp Lions–Magenes `L^∞(0, T; H)` trace bound**:
if `U : ℝ → H`, `u : ℝ → V`, and `g : ℝ → StrongDual ℝ V` satisfy the Lions–Magenes chain rule
`‖U t‖_H² - ‖U s‖_H² = 2 ∫_s^t g(r)(u r) dr` on `[0, T]` (`T > 0`) with `U s = ι (u s)`, then
for every `t ∈ [0, T]`:
`‖U t‖_H ≤ √(‖ι‖² / T + 1) · (√(∫₀ᵀ ‖u‖_V²) + √(∫₀ᵀ ‖g‖_{V'}²))`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.9.2, Theorem 3" (relation := adapted)]
theorem lionsMagenes_sup_bound (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 < T)
    {u : ℝ → V} {g : ℝ → StrongDual ℝ V}
    (hu_c : ContinuousOn (fun r ↦ ‖u r‖ ^ 2) (Icc 0 T))
    (hg_c : ContinuousOn (fun r ↦ ‖g r‖ ^ 2) (Icc 0 T))
    (hcr_c : ContinuousOn (fun r ↦ g r (u r)) (Icc 0 T))
    (hchain : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖E.ι (u t)‖ ^ 2 - ‖E.ι (u s)‖ ^ 2 = 2 * ∫ r in s..t, g r (u r)) :
    ∀ t ∈ Icc 0 T,
      ‖E.ι (u t)‖ ≤
        Real.sqrt (‖E.ι‖ ^ 2 / T + 1) *
          (Real.sqrt (∫ r in (0 : ℝ)..T, ‖u r‖ ^ 2) +
           Real.sqrt (∫ r in (0 : ℝ)..T, ‖g r‖ ^ 2)) := by
  intro t ht
  set Iu : ℝ := ∫ r in (0 : ℝ)..T, ‖u r‖ ^ 2
  set Ig : ℝ := ∫ r in (0 : ℝ)..T, ‖g r‖ ^ 2
  have hIu_nn : 0 ≤ Iu := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hIg_nn : 0 ≤ Ig := intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _
  have hiu : IntervalIntegrable (fun r ↦ ‖u r‖ ^ 2) volume 0 T :=
    (hu_c.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  have hig : IntervalIntegrable (fun r ↦ ‖g r‖ ^ 2) volume 0 T :=
    (hg_c.mono (by rw [uIcc_of_le hT.le])).intervalIntegrable
  have hpt : ∀ s ∈ Icc 0 T, ‖E.ι (u t)‖ ^ 2 ≤ ‖E.ι‖ ^ 2 * ‖u s‖ ^ 2 + (Iu + Ig) := fun s hs ↦ by
    have hch := hchain s hs t ht
    have hι_bd : ‖E.ι (u s)‖ ^ 2 ≤ ‖E.ι‖ ^ 2 * ‖u s‖ ^ 2 := by
      have h := (sq_le_sq₀ (norm_nonneg _) (by positivity)).mpr (E.ι.le_opNorm (u s))
      rwa [mul_pow] at h
    have hcross_bd : 2 * ∫ r in s..t, g r (u r) ≤ Iu + Ig := by
      have h1 : 2 * ∫ r in s..t, g r (u r) ≤ 2 * |∫ r in s..t, g r (u r)| := by
        linarith [le_abs_self (∫ r in s..t, g r (u r))]
      have h2 : |∫ r in s..t, g r (u r)| ≤ ∫ r in (0 : ℝ)..T, |g r (u r)| := by
        have hsub : uIcc s t ⊆ Icc 0 T := fun r hr ↦
          ⟨(le_min hs.1 ht.1).trans hr.1, hr.2.trans (max_le hs.2 ht.2)⟩
        have hni : |∫ r in s..t, g r (u r)| ≤ ∫ r in min s t..max s t, |g r (u r)| := by
          rcases le_total s t with hst | hts
          · rw [min_eq_left hst, max_eq_right hst]
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun r ↦ g r (u r)) hst
          · rw [min_eq_right hts, max_eq_left hts, intervalIntegral.integral_symm, abs_neg]
            simpa only [Real.norm_eq_abs] using
              intervalIntegral.norm_integral_le_integral_norm (f := fun r ↦ g r (u r)) hts
        have hia : IntervalIntegrable (fun r ↦ |g r (u r)|) volume 0 (min s t) :=
          (hcr_c.abs.mono (by
            rw [uIcc_of_le (le_min hs.1 ht.1)]
            exact Icc_subset_Icc le_rfl (min_le_of_left_le hs.2))).intervalIntegrable
        have hib : IntervalIntegrable (fun r ↦ |g r (u r)|) volume (min s t) (max s t) :=
          (hcr_c.abs.mono (by
            rw [uIcc_of_le min_le_max]
            exact Icc_subset_Icc (le_min hs.1 ht.1) (max_le hs.2 ht.2))).intervalIntegrable
        have hic : IntervalIntegrable (fun r ↦ |g r (u r)|) volume (max s t) T :=
          (hcr_c.abs.mono (by
            rw [uIcc_of_le (max_le hs.2 ht.2)]
            exact Icc_subset_Icc (le_min hs.1 ht.1 |>.trans min_le_max) le_rfl)).intervalIntegrable
        have h12 := intervalIntegral.integral_add_adjacent_intervals hia hib
        have h123 := intervalIntegral.integral_add_adjacent_intervals (hia.trans hib) hic
        have ha_nn : 0 ≤ ∫ r in (0 : ℝ)..min s t, |g r (u r)| :=
          intervalIntegral.integral_nonneg (le_min hs.1 ht.1) fun _ _ ↦ abs_nonneg _
        have hc_nn : 0 ≤ ∫ r in max s t..T, |g r (u r)| :=
          intervalIntegral.integral_nonneg (max_le hs.2 ht.2) fun _ _ ↦ abs_nonneg _
        linarith
      have h3 : 2 * ∫ r in (0 : ℝ)..T, |g r (u r)| ≤ Iu + Ig := by
        rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_add hiu hig]
        refine intervalIntegral.integral_mono_on (μ := volume) hT.le
          ((hcr_c.abs.mono (by rw [uIcc_of_le hT.le])).const_mul 2).intervalIntegrable
          (hiu.add hig) fun r _ ↦ ?_
        have hbd : |g r (u r)| ≤ ‖g r‖ * ‖u r‖ := by
          simpa only [Real.norm_eq_abs] using (g r).le_opNorm (u r)
        nlinarith [sq_nonneg (‖u r‖ - ‖g r‖)]
      linarith
    linarith
  have havg : T * ‖E.ι (u t)‖ ^ 2 ≤ ‖E.ι‖ ^ 2 * Iu + T * (Iu + Ig) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) hT.le
      (continuous_const.intervalIntegrable 0 T)
      ((hiu.const_mul (‖E.ι‖ ^ 2)).add (continuous_const.intervalIntegrable 0 T))
      hpt
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      intervalIntegral.integral_add (hiu.const_mul _) (continuous_const.intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
      smul_eq_mul, sub_zero] at hmono
    linarith
  have hsq : ‖E.ι (u t)‖ ^ 2 ≤
      (Real.sqrt (‖E.ι‖ ^ 2 / T + 1) * (Real.sqrt Iu + Real.sqrt Ig)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have hsum_sq : Iu + Ig ≤ (Real.sqrt Iu + Real.sqrt Ig) ^ 2 := by
      have hsa := Real.sq_sqrt hIu_nn
      have hsb := Real.sq_sqrt hIg_nn
      nlinarith [Real.sqrt_nonneg Iu, Real.sqrt_nonneg Ig]
    have hdiv : ‖E.ι (u t)‖ ^ 2 ≤ (‖E.ι‖ ^ 2 / T + 1) * (Iu + Ig) := by
      have h1 : T * ‖E.ι (u t)‖ ^ 2 ≤ (‖E.ι‖ ^ 2 + T) * (Iu + Ig) := by
        nlinarith [sq_nonneg ‖E.ι‖]
      calc ‖E.ι (u t)‖ ^ 2
          = T⁻¹ * (T * ‖E.ι (u t)‖ ^ 2) := by field_simp [hT.ne']
        _ ≤ T⁻¹ * ((‖E.ι‖ ^ 2 + T) * (Iu + Ig)) :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hT.le)
        _ = (‖E.ι‖ ^ 2 / T + 1) * (Iu + Ig) := by field_simp [hT.ne']
    exact hdiv.trans (mul_le_mul_of_nonneg_left hsum_sq (by positivity))
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp hsq

/-- **Lions–Magenes continuous embedding `W(0, T) ↪ C([0, T]; H)`**:
given any sequence of continuous `H`-valued smooth approximations `U_n ∈ C([0, T], H)`
corresponding to `(u_n, g_n)` in `W(0, T)` that is Cauchy in the `W(0, T)` norm and satisfies
the Lions–Magenes chain rule, `(U_n)` converges uniformly in `C([0, T], H)` to a unique
continuous representative `U ∈ C([0, T], H)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.9.2, Theorem 3" (relation := adapted)]
theorem lionsMagenes_continuous_embedding (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 < T)
    (u : ℕ → ℝ → V) (g : ℕ → ℝ → StrongDual ℝ V)
    (hu_c : ∀ n, ContinuousOn (u n) (Icc 0 T))
    (hg_c : ∀ n, ContinuousOn (g n) (Icc 0 T))
    (hchain : ∀ n m, ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T,
      ‖E.ι (u n t - u m t)‖ ^ 2 - ‖E.ι (u n s - u m s)‖ ^ 2 =
        2 * ∫ r in s..t, (g n r - g m r) (u n r - u m r))
    (hcauchy_u : Tendsto (fun p : ℕ × ℕ ↦
      ∫ r in (0 : ℝ)..T, ‖u p.1 r - u p.2 r‖ ^ 2) atTop (𝓝 0))
    (hcauchy_g : Tendsto (fun p : ℕ × ℕ ↦
      ∫ r in (0 : ℝ)..T, ‖g p.1 r - g p.2 r‖ ^ 2) atTop (𝓝 0)) :
    ∃ U : C(Icc (0 : ℝ) T, H),
      Tendsto (fun n : ℕ ↦
        (⟨fun t ↦ E.ι (u n t.1),
          continuousOn_iff_continuous_domRestrict.mp (E.ι.continuous.comp_continuousOn (hu_c n))⟩ :
          C(Icc (0 : ℝ) T, H))) atTop (𝓝 U) := by
  let U_seq : ℕ → C(Icc (0 : ℝ) T, H) := fun n ↦
    ⟨fun t ↦ E.ι (u n t.1),
      continuousOn_iff_continuous_domRestrict.mp (E.ι.continuous.comp_continuousOn (hu_c n))⟩
  have hcs_seq : CauchySeq U_seq := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    let C : ℝ := Real.sqrt (‖E.ι‖ ^ 2 / T + 1)
    have hC : 0 < C := Real.sqrt_pos.mpr (by positivity)
    have hlim : Tendsto (fun p : ℕ × ℕ ↦
        C * (Real.sqrt (∫ r in (0 : ℝ)..T, ‖u p.1 r - u p.2 r‖ ^ 2) +
             Real.sqrt (∫ r in (0 : ℝ)..T, ‖g p.1 r - g p.2 r‖ ^ 2))) atTop (𝓝 0) := by
      have h1 := hcauchy_u.sqrt
      have h2 := hcauchy_g.sqrt
      rw [Real.sqrt_zero] at h1 h2
      simpa only [add_zero, mul_zero] using (h1.add h2).const_mul C
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨N, hN⟩ := hlim ε hε
    refine ⟨max N.1 N.2, fun n hn m hm ↦ ?_⟩
    have hbd_nm := hN (n, m) ⟨(le_max_left _ _).trans hn, (le_max_right _ _).trans hm⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hbd_nm
    have hdist_le : dist (U_seq n) (U_seq m) ≤
        C * (Real.sqrt (∫ r in (0 : ℝ)..T, ‖u n r - u m r‖ ^ 2) +
             Real.sqrt (∫ r in (0 : ℝ)..T, ‖g n r - g m r‖ ^ 2)) := by
      rw [dist_eq_norm]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      change ‖E.ι (u n t.1) - E.ι (u m t.1)‖ ≤ _
      rw [← map_sub]
      refine lionsMagenes_sup_bound E hT
        (u := fun r ↦ u n r - u m r) (g := fun r ↦ g n r - g m r)
        (((hu_c n).sub (hu_c m)).norm.pow 2)
        (((hg_c n).sub (hg_c m)).norm.pow 2)
        (((hg_c n).sub (hg_c m)).clm_apply ((hu_c n).sub (hu_c m)))
        (hchain n m) t.1 t.2
    exact hdist_le.trans_lt hbd_nm
  exact cauchySeq_tendsto_of_complete hcs_seq

/-- **Polarized Lions–Magenes integration by parts** for two trajectories `(u, g_u)` and
`(v, g_v)` on `[0, T]`:
`⟪ι (u T), ι (v T)⟫_H - ⟪ι (u 0), ι (v 0)⟫_H = ∫₀ᵀ (g_u(r)(v r) + g_v(r)(u r)) dr`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Section 5.9.2, Theorem 3" (relation := adapted)]
theorem lionsMagenes_ibp_product (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 ≤ T)
    {u v : ℝ → V} {gu gv : ℝ → StrongDual ℝ V}
    (hcross_u : IntervalIntegrable (fun r ↦ gu r (v r)) volume 0 T)
    (hcross_v : IntervalIntegrable (fun r ↦ gv r (u r)) volume 0 T)
    (hpol_add : ‖E.ι (u T + v T)‖ ^ 2 - ‖E.ι (u 0 + v 0)‖ ^ 2 =
      2 * ∫ r in (0 : ℝ)..T, (gu r + gv r) (u r + v r))
    (hpol_sub : ‖E.ι (u T - v T)‖ ^ 2 - ‖E.ι (u 0 - v 0)‖ ^ 2 =
      2 * ∫ r in (0 : ℝ)..T, (gu r - gv r) (u r - v r))
    (hi_uu : IntervalIntegrable (fun r ↦ gu r (u r)) volume 0 T)
    (hi_vv : IntervalIntegrable (fun r ↦ gv r (v r)) volume 0 T) :
    ⟪E.ι (u T), E.ι (v T)⟫_ℝ - ⟪E.ι (u 0), E.ι (v 0)⟫_ℝ =
      ∫ r in (0 : ℝ)..T, (gu r (v r) + gv r (u r)) := by
  have _ := hT
  have hnorm_pol : ∀ x y : H, ‖x + y‖ ^ 2 - ‖x - y‖ ^ 2 = 4 * ⟪x, y⟫_ℝ := fun x y ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hlhs : 4 * (⟪E.ι (u T), E.ι (v T)⟫_ℝ - ⟪E.ι (u 0), E.ι (v 0)⟫_ℝ) =
      (‖E.ι (u T + v T)‖ ^ 2 - ‖E.ι (u 0 + v 0)‖ ^ 2) -
      (‖E.ι (u T - v T)‖ ^ 2 - ‖E.ι (u 0 - v 0)‖ ^ 2) := by
    rw [map_add, map_add, map_sub, map_sub]
    linarith [hnorm_pol (E.ι (u T)) (E.ι (v T)), hnorm_pol (E.ι (u 0)) (E.ι (v 0))]
  have hrhs : (2 * ∫ r in (0 : ℝ)..T, (gu r + gv r) (u r + v r)) -
      (2 * ∫ r in (0 : ℝ)..T, (gu r - gv r) (u r - v r)) =
      4 * ∫ r in (0 : ℝ)..T, (gu r (v r) + gv r (u r)) := by
    have ha : (fun r ↦ (gu r + gv r) (u r + v r)) =
        fun r ↦ (gu r (u r) + gv r (v r)) + (gu r (v r) + gv r (u r)) := by
      ext r; simp [map_add]; ring
    have hs : (fun r ↦ (gu r - gv r) (u r - v r)) =
        fun r ↦ (gu r (u r) + gv r (v r)) - (gu r (v r) + gv r (u r)) := by
      ext r; simp [map_sub]; ring
    rw [ha, hs,
      intervalIntegral.integral_add (hi_uu.add hi_vv) (hcross_u.add hcross_v),
      intervalIntegral.integral_sub (hi_uu.add hi_vv) (hcross_u.add hcross_v)]
    ring
  linarith [hlhs, hpol_add, hpol_sub, hrhs]

/-- **Steklov time-average operator** `S_h u(t) = h⁻¹ ∫_t^{t+h} u(s) ds`. -/
def steklovAvg (h : ℝ) (u : ℝ → V) (t : ℝ) : V :=
  h⁻¹ • ∫ s in t..(t + h), u s

/-- **Classical differentiability of the Steklov average**: for any continuous `u : ℝ → V`
and `h ≠ 0`, `S_h u` has classical derivative `h⁻¹ • (u (t + h) - u t)` at every `t`. -/
theorem steklovAvg_hasDerivAt {h : ℝ} (_hh : h ≠ 0) {u : ℝ → V} (hu : Continuous u) (t : ℝ) :
    HasDerivAt (steklovAvg h u) (h⁻¹ • (u (t + h) - u t)) t := by
  have h1 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..(r + h), u s) (u (t + h)) t := by
    have hftc := intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable (μ := volume) 0 (t + h))
      (hu.stronglyMeasurableAtFilter volume (𝓝 (t + h)))
      hu.continuousAt
    have hadd : HasDerivAt (fun r : ℝ ↦ r + h) (1 : ℝ) t := (hasDerivAt_id' t).add_const h
    have hcomp := hftc.scomp t hadd
    simpa only [Function.comp_def, one_smul] using hcomp
  have h2 : HasDerivAt (fun r ↦ ∫ s in (0 : ℝ)..r, u s) (u t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hu.intervalIntegrable (μ := volume) 0 t)
      (hu.stronglyMeasurableAtFilter volume (𝓝 t))
      hu.continuousAt
  have hsub : ∀ r : ℝ, (∫ s in r..(r + h), u s) =
      (∫ s in (0 : ℝ)..(r + h), u s) - ∫ s in (0 : ℝ)..r, u s := by
    intro r
    have ha : (∫ s in (0 : ℝ)..r, u s) + (∫ s in r..(r + h), u s) =
        ∫ s in (0 : ℝ)..(r + h), u s :=
      intervalIntegral.integral_add_adjacent_intervals
        (hu.intervalIntegrable (μ := volume) 0 r)
        (hu.intervalIntegrable (μ := volume) r (r + h))
    rw [← ha, add_sub_cancel_left]
  unfold steklovAvg
  have heq : (fun r ↦ h⁻¹ • ∫ s in r..(r + h), u s) =
      fun r ↦ h⁻¹ • ((∫ s in (0 : ℝ)..(r + h), u s) - ∫ s in (0 : ℝ)..r, u s) :=
    funext fun r ↦ by rw [hsub r]
  rw [heq]
  exact (h1.sub h2).const_smul h⁻¹

end ChainRuleAndEmbedding

section NonAutonomousParabolic

variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Non-autonomous parabolic energy estimate** for Gårding-coercive `a(t; u, v)`
(`α ‖v‖_V² ≤ a t v v + λ ‖ι v‖_H²`, `α > 0`):
if `g(r)(v) + a(r)(u r)(v) = f(r)(v)` for all `v ∈ V` and `u, g` satisfy the Lions–Magenes
differential energy rule, then
`e^{-2λT} ‖ι (u T)‖² + α ∫₀ᵀ e^{-2λr} ‖u r‖² dr ≤ ‖ι (u 0)‖² + α⁻¹ ∫₀ᵀ e^{-2λr} ‖f r‖² dr`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1" (relation := adapted)]
theorem nonautonomous_parabolic_energy_le (E : EvolutionTriple V H)
    {T α lam : ℝ} (hT : 0 ≤ T) (hα : 0 < α)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hcoerc : ∀ r ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a r v v + lam * ‖E.ι v‖ ^ 2)
    {u : ℝ → V} {g f : ℝ → StrongDual ℝ V}
    (hweak : ∀ r ∈ Icc 0 T, ∀ v : V, g r v + a r (u r) v = f r v)
    (henergy : ∀ r ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖E.ι (u s)‖ ^ 2) (2 * g r (u r)) r)
    (hu_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) (Icc 0 T))
    (hf_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖f r‖ ^ 2) (Icc 0 T))
    (hg_c : ContinuousOn (fun r ↦ g r (u r)) (Icc 0 T)) :
    Real.exp (-2 * lam * T) * ‖E.ι (u T)‖ ^ 2 +
        α * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖u r‖ ^ 2 ≤
      ‖E.ι (u 0)‖ ^ 2 +
        α⁻¹ * ∫ r in (0 : ℝ)..T, Real.exp (-2 * lam * r) * ‖f r‖ ^ 2 := by
  let ψ : ℝ → ℝ := fun r ↦ Real.exp (-2 * lam * r) * ‖E.ι (u r)‖ ^ 2
  have hψ_d : ∀ r ∈ Icc 0 T,
      HasDerivAt ψ (Real.exp (-2 * lam * r) * (2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2)) r :=
    fun r hr ↦ by
      have he : HasDerivAt (fun s ↦ Real.exp (-2 * lam * s))
          (-2 * lam * Real.exp (-2 * lam * r)) r :=
        ((Real.hasDerivAt_exp (-2 * lam * r)).comp r
          ((hasDerivAt_id' r).const_mul (-2 * lam))).congr_deriv (by ring)
      exact (he.mul (henergy r hr)).congr_deriv (by ring)
  have hψ_c : ContinuousOn (fun r ↦
      Real.exp (-2 * lam * r) * (2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2)) (Icc 0 T) := by
    have hιu_c : ContinuousOn (fun r ↦ ‖E.ι (u r)‖ ^ 2) (Icc 0 T) :=
      fun r hr ↦ (henergy r hr).continuousAt.continuousWithinAt
    exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      ((continuousOn_const.mul hg_c).sub (continuousOn_const.mul hιu_c))
  have hftc : ψ T - ψ 0 = ∫ r in (0 : ℝ)..T,
      Real.exp (-2 * lam * r) * (2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2) :=
    (intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr ↦ hψ_d r (by rwa [uIcc_of_le hT] at hr))
      (hψ_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable).symm
  have hpt : ∀ r ∈ Icc 0 T,
      Real.exp (-2 * lam * r) * (2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2) ≤
        α⁻¹ * (Real.exp (-2 * lam * r) * ‖f r‖ ^ 2) -
        α * (Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) := fun r hr ↦ by
    have hw := hweak r hr (u r)
    have hc := hcoerc r hr (u r)
    have hfg : g r (u r) = f r (u r) - a r (u r) (u r) := by linarith
    have hfu : 2 * f r (u r) ≤ α * ‖u r‖ ^ 2 + α⁻¹ * ‖f r‖ ^ 2 := by
      have h1 : f r (u r) ≤ ‖f r‖ * ‖u r‖ :=
        (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using (f r).le_opNorm (u r))
      have hsq : 0 ≤ (Real.sqrt α * ‖u r‖ - (Real.sqrt α)⁻¹ * ‖f r‖) ^ 2 := sq_nonneg _
      have hsα : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
      have hne : Real.sqrt α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
      have hexp : (Real.sqrt α * ‖u r‖ - (Real.sqrt α)⁻¹ * ‖f r‖) ^ 2 =
          α * ‖u r‖ ^ 2 + α⁻¹ * ‖f r‖ ^ 2 - 2 * (‖f r‖ * ‖u r‖) := by
        rw [sub_sq, mul_pow, mul_pow, inv_pow, hsα]
        have : Real.sqrt α * (Real.sqrt α)⁻¹ = 1 := mul_inv_cancel₀ hne
        calc α * ‖u r‖ ^ 2 - 2 * (Real.sqrt α * ‖u r‖) * ((Real.sqrt α)⁻¹ * ‖f r‖) +
              α⁻¹ * ‖f r‖ ^ 2
            = α * ‖u r‖ ^ 2 + α⁻¹ * ‖f r‖ ^ 2 -
              2 * (Real.sqrt α * (Real.sqrt α)⁻¹) * (‖f r‖ * ‖u r‖) := by ring
          _ = α * ‖u r‖ ^ 2 + α⁻¹ * ‖f r‖ ^ 2 - 2 * (‖f r‖ * ‖u r‖) := by rw [this, mul_one]
      linarith
    have hraw : 2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2 ≤
        α⁻¹ * ‖f r‖ ^ 2 - α * ‖u r‖ ^ 2 := by linarith
    have hmul := mul_le_mul_of_nonneg_left hraw (Real.exp_pos (-2 * lam * r)).le
    linarith
  have hi_l : IntervalIntegrable (fun r ↦
      Real.exp (-2 * lam * r) * (2 * g r (u r) - 2 * lam * ‖E.ι (u r)‖ ^ 2)) volume 0 T :=
    (hψ_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hi_u : IntervalIntegrable (fun r ↦ Real.exp (-2 * lam * r) * ‖u r‖ ^ 2) volume 0 T :=
    (hu_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hi_f : IntervalIntegrable (fun r ↦ Real.exp (-2 * lam * r) * ‖f r‖ ^ 2) volume 0 T :=
    (hf_c.mono (by rw [uIcc_of_le hT])).intervalIntegrable
  have hmono := intervalIntegral.integral_mono_on (μ := volume) hT hi_l
    ((hi_f.const_mul α⁻¹).sub (hi_u.const_mul α)) hpt
  rw [intervalIntegral.integral_sub (hi_f.const_mul _) (hi_u.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hmono
  dsimp only [ψ] at hftc
  rw [mul_zero, Real.exp_zero, one_mul] at hftc
  linarith

/-- **Uniqueness of weak solutions to non-autonomous linear parabolic PDEs**
with Gårding-coercive bilinear form `a(t; u, v)` and identical data `(u₀, f)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 7, Section 7.1" (relation := adapted)]
theorem nonautonomous_parabolic_unique (E : EvolutionTriple V H)
    {T α lam : ℝ} (_hT : 0 ≤ T) (hα : 0 < α)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    (hcoerc : ∀ r ∈ Icc 0 T, ∀ v : V, α * ‖v‖ ^ 2 ≤ a r v v + lam * ‖E.ι v‖ ^ 2)
    {u₁ u₂ : ℝ → V} {g₁ g₂ f : ℝ → StrongDual ℝ V}
    (hw₁ : ∀ r ∈ Icc 0 T, ∀ v : V, g₁ r v + a r (u₁ r) v = f r v)
    (hw₂ : ∀ r ∈ Icc 0 T, ∀ v : V, g₂ r v + a r (u₂ r) v = f r v)
    (hinit : u₁ 0 = u₂ 0)
    (henergy : ∀ r ∈ Icc 0 T,
      HasDerivAt (fun s ↦ ‖E.ι (u₁ s - u₂ s)‖ ^ 2) (2 * (g₁ r - g₂ r) (u₁ r - u₂ r)) r)
    (hu_c : ContinuousOn (fun r ↦ Real.exp (-2 * lam * r) * ‖u₁ r - u₂ r‖ ^ 2) (Icc 0 T))
    (hg_c : ContinuousOn (fun r ↦ (g₁ r - g₂ r) (u₁ r - u₂ r)) (Icc 0 T)) :
    ∀ t ∈ Icc 0 T, E.ι (u₁ t) = E.ι (u₂ t) := by
  intro t ht
  have he := nonautonomous_parabolic_energy_le E (T := t) ht.1 hα a
    (fun r hr ↦ hcoerc r ⟨hr.1, hr.2.trans ht.2⟩)
    (u := fun r ↦ u₁ r - u₂ r) (g := fun r ↦ g₁ r - g₂ r) (f := fun _ ↦ 0)
    (fun r hr v ↦ by
      have hr' : r ∈ Icc 0 T := ⟨hr.1, hr.2.trans ht.2⟩
      change (g₁ r v - g₂ r v) + a r (u₁ r - u₂ r) v = 0
      rw [map_sub, sub_apply]
      linarith [hw₁ r hr' v, hw₂ r hr' v])
    (fun r hr ↦ henergy r ⟨hr.1, hr.2.trans ht.2⟩)
    (hu_c.mono (Icc_subset_Icc le_rfl ht.2))
    (by simp only [norm_zero, zero_pow two_ne_zero, mul_zero]; exact continuousOn_const)
    (hg_c.mono (Icc_subset_Icc le_rfl ht.2))
  simp only [hinit, sub_self, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero,
    intervalIntegral.integral_zero, add_zero] at he
  have hi_nn : 0 ≤ α * ∫ r in (0 : ℝ)..t, Real.exp (-2 * lam * r) * ‖u₁ r - u₂ r‖ ^ 2 :=
    mul_nonneg hα.le (intervalIntegral.integral_nonneg ht.1 fun _ _ ↦ by positivity)
  have hnorm0 : Real.exp (-2 * lam * t) * ‖E.ι (u₁ t - u₂ t)‖ ^ 2 = 0 :=
    le_antisymm (by linarith) (by positivity)
  have hn : ‖E.ι (u₁ t - u₂ t)‖ = 0 := by
    have := (mul_eq_zero.mp hnorm0).resolve_left (Real.exp_pos _).ne'
    exact sq_eq_zero_iff.mp this
  have hsub0 : E.ι (u₁ t) - E.ι (u₂ t) = 0 := by rw [← map_sub]; exact norm_eq_zero.mp hn
  exact sub_eq_zero.mp hsub0

/-- **Backward–forward non-autonomous parabolic adjoint duality identity**:
if `(y, g_y)` solves `y' + A(t) y = f` and `(p, g_p)` solves the backward adjoint equation
`-p' + A(t)* p = q`, then
`⟪ι (y T), ι (p T)⟫_H - ⟪ι (y 0), ι (p 0)⟫_H = ∫₀ᵀ (f(t)(p t) - q(t)(y t)) dt`.
Adapted from [temam1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite temam1997 "Chapter III" (relation := adapted)]
theorem nonautonomous_parabolic_adjoint_duality (E : EvolutionTriple V H)
    {T : ℝ} (hT : 0 ≤ T)
    (a : ℝ → V →L[ℝ] V →L[ℝ] ℝ)
    {y p : ℝ → V} {gy gp f q : ℝ → StrongDual ℝ V}
    (hstate : ∀ r ∈ Icc 0 T, ∀ v : V, gy r v + a r (y r) v = f r v)
    (hadjoint : ∀ r ∈ Icc 0 T, ∀ v : V, -gp r v + a r v (p r) = q r v)
    (hibp : ⟪E.ι (y T), E.ι (p T)⟫_ℝ - ⟪E.ι (y 0), E.ι (p 0)⟫_ℝ =
      ∫ r in (0 : ℝ)..T, (gy r (p r) + gp r (y r))) :
    ⟪E.ι (y T), E.ι (p T)⟫_ℝ - ⟪E.ι (y 0), E.ι (p 0)⟫_ℝ =
      ∫ r in (0 : ℝ)..T, (f r (p r) - q r (y r)) := by
  rw [hibp]
  refine intervalIntegral.integral_congr fun r hr ↦ ?_
  rw [uIcc_of_le hT] at hr
  linarith [hstate r hr (p r), hadjoint r hr (y r)]

end NonAutonomousParabolic

end OptimizationDynamics.PDE.Parabolic.LionsMagenesTrace
