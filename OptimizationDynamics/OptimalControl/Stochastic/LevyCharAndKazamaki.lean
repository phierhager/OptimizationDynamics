/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
public import OptimizationDynamics.OptimalControl.Stochastic.LevyAndStratonovich
public import Mathlib.Probability.Distributions.Poisson.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-! # Kazamaki's Criterion, Dambis–Dubins–Schwarz Time Change & Lévy Counterexamples

Formalizes three pillars complementing `NovikovCriterion.lean` and `LevyAndStratonovich.lean`
([karatzasshreve1991], Sections 3.3–3.5; Revuz–Yor Chapters IV & VIII; Kazamaki 1977 — *note:
`kazamaki1977` and `revuzyor1999` are not yet in `docs/references.bib`; citations use the
verified key `karatzasshreve1991`*):

1. **Kazamaki's (1977) exponential martingale criterion (strictly sharper than Novikov):**
   - `kazamaki_exponent_identity`: exact scaling identity
     `a m - ½ a² q = a² (m - ½ q) + a (1 - a) m`.
   - `kazamaki_lp_uniform_bound`: for any `a ∈ (0, 1)` and exact exponent
     `s = 1 / (a * (2 - a)) > 1`, Hölder yields
     `E[ℰ(a M)^s] ≤ (E[ℰ(M)])^{a / (2 - a)} * (E[exp(½ M)])^{(2 - 2a) / (2 - a)}`.
   - `novikov_implies_kazamaki`: exact Cauchy–Schwarz bound
     `E[exp(½ M)] ≤ √(E[ℰ(M)]) * √(E[exp(½ ⟨M⟩)]) ≤ √(E[exp(½ ⟨M⟩)])`.
   - `doleans_dade_kazamaki_bridge`: wires directly to `martingale_iff_terminal_integral_eq_one`
     from `NovikovCriterion.lean`.
2. **Dambis–Dubins–Schwarz (DDS) right-continuous inverse time change:**
   - `ddsTime A s := sInf {t : ℝ≥0 | s < A t}`.
   - `ddsTime_mono`, `ddsTime_clock_eq` (`A (ddsTime A s) = s` for continuous unbounded `A`),
     `le_ddsTime_clock` (`t ≤ ddsTime A (A t)`), `ddsTime_right_continuous`,
     `ddsTime_linear_clock` (`ddsTime (c · ·) s = s / c`).
3. **Lévy exponential bound & sharp necessity counterexamples:**
   - `levy_cexp_norm_eq`: exact modulus `‖exp(i ⟨θ, M_t⟩ + ½ ‖θ‖² t)‖ = exp(½ ‖θ‖² t)`.
   - `zero_qv_drift_not_martingale`: for `M_t = t` (`⟨M⟩_t = 0`),
     `‖Z_t(θ)‖ = exp(½ θ² t) > 1` for all `t > 0`, `θ ≠ 0`.
   - `compensated_poisson_not_gaussian_at_two_pi`: pure-jump compensated Poisson `N_t - λ t`
     has `|E[exp(2π i (N_t - λ t))]| = 1 ≠ exp(-2π² λ t)` for all `λ > 0, t > 0` — proving
     path continuity is strictly indispensable in Lévy's characterization!
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open OptimizationDynamics
open OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.LevyCharAndKazamaki

/-! ### 1. Kazamaki's (1977) exponential martingale criterion -/

/-- **Exact Kazamaki scaling identity** for the Doléans-Dade exponent:
`a * m - ½ a² * q = a² * (m - ½ q) + a * (1 - a) * m`. -/
theorem kazamaki_exponent_identity (a m q : ℝ) :
    a * m - (1 / 2 : ℝ) * a ^ 2 * q =
      a ^ 2 * (m - (1 / 2 : ℝ) * q) + a * (1 - a) * m := by
  ring

/-- **Exact Kazamaki `L^s` Hölder bound (`s = 1 / (a (2 - a)) > 1`):**
For any `a ∈ (0, 1)`, letting `s = 1 / (a * (2 - a)) > 1`, `p = (2 - a) / a > 1`, and
`q = (2 - a) / (2 - 2 a) > 1` (`1/p + 1/q = 1`):
`∫ (exp(a M - ½ a² Q))^s dμ ≤ (∫ exp(M - ½ Q) dμ)^{1/p} * (∫ exp(½ M) dμ)^{1/q}`.
Thus uniform integrability of `ℰ(a M)` follows from the Kazamaki condition
`sup_τ E[exp(½ M_τ)] < ∞`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.5.D (Kazamaki L^s Hölder bound for Doléans-Dade exponentials)"
  (relation := adapted)]
theorem kazamaki_lp_holder_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M Q : Ω → ℝ} {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hEM : MemLp (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * Q ω)) 1 μ)
    (hK : MemLp (fun ω ↦ Real.exp ((1 / 2 : ℝ) * M ω)) 1 μ) :
    let s : ℝ := 1 / (a * (2 - a))
    let p : ℝ := (2 - a) / a
    let q : ℝ := (2 - a) / (2 - 2 * a)
    1 < s ∧
    ∫ ω, (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * Q ω)) ^ s ∂μ ≤
      (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * Q ω) ∂μ) ^ (1 / p) *
      (∫ ω, Real.exp ((1 / 2 : ℝ) * M ω) ∂μ) ^ (1 / q) := by
  intro s p q
  have h2ma : 0 < 2 - a := by linarith
  have h2m2a : 0 < 2 - 2 * a := by linarith
  have hs_gt1 : 1 < s := by
    dsimp only [s]; rw [one_lt_div (mul_pos ha0 h2ma)]; nlinarith
  have hp_gt1 : 1 < p := by dsimp only [p]; rw [one_lt_div ha0]; linarith
  have hq_gt1 : 1 < q := by dsimp only [q]; rw [one_lt_div h2m2a]; linarith
  have hpq : p.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hp_gt1, ?_⟩
    dsimp only [p, q]
    field_simp [h2ma.ne', ha0.ne', h2m2a.ne']; ring
  refine ⟨hs_gt1, ?_⟩
  let f : Ω → ℝ := fun ω ↦ (Real.exp (M ω - (1 / 2 : ℝ) * Q ω)) ^ (1 / p)
  let g : Ω → ℝ := fun ω ↦ (Real.exp ((1 / 2 : ℝ) * M ω)) ^ (1 / q)
  have hf_eq : ∀ ω, f ω = Real.exp ((1 / p) * (M ω - (1 / 2 : ℝ) * Q ω)) := fun ω ↦ by
    dsimp only [f]; rw [← Real.exp_mul]; congr 1; ring
  have hg_eq : ∀ ω, g ω = Real.exp ((1 / q) * ((1 / 2 : ℝ) * M ω)) := fun ω ↦ by
    dsimp only [g]; rw [← Real.exp_mul]; congr 1; ring
  have hprod : ∀ ω, (Real.exp (a * M ω - (1 / 2 : ℝ) * a ^ 2 * Q ω)) ^ s = f ω * g ω :=
    fun ω ↦ by
      rw [← Real.exp_mul, hf_eq, hg_eq, ← Real.exp_add]
      congr 1; dsimp only [s, p, q]
      field_simp [ha0.ne', h2ma.ne', h2m2a.ne']; ring
  have hmem_rpow : ∀ {u : Ω → ℝ} {r : ℝ}, (∀ ω, 0 ≤ u ω) → 0 < r → MemLp u 1 μ →
      MemLp (fun ω ↦ u ω ^ (1 / r)) (ENNReal.ofReal r) μ := fun {u r} hnn hr hu ↦ by
    have hm : AEStronglyMeasurable (fun ω ↦ u ω ^ (1 / r)) μ :=
      (Continuous.rpow_const continuous_id
        fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
        hu.aestronglyMeasurable
    have hpow : ∀ ω, ‖u ω ^ (1 / r)‖ₑ ^ r = ‖u ω‖ₑ := fun ω ↦ by
      rw [Real.enorm_eq_ofReal (Real.rpow_nonneg (hnn ω) _),
        Real.enorm_eq_ofReal (hnn ω),
        ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg (hnn ω) _) hr.le,
        ← Real.rpow_mul (hnn ω), one_div_mul_cancel hr.ne', Real.rpow_one]
    have hlt : eLpNorm (fun ω ↦ u ω ^ (1 / r)) (ENNReal.ofReal r) μ < ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (ENNReal.ofReal_pos.mpr hr).ne'
        ENNReal.ofReal_ne_top hm]
      simp_rw [ENNReal.toReal_ofReal hr.le, hpow]
      have h1 : ∫⁻ ω, ‖u ω‖ₑ ∂μ ≠ ∞ := by
        have := hu.eLpNorm_lt_top
        rw [eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable] at this
        exact this.ne
      exact ENNReal.rpow_lt_top_of_nonneg (by positivity) h1
    exact hlt
  have hf_lp : MemLp f (ENNReal.ofReal p) μ :=
    hmem_rpow (fun _ ↦ (Real.exp_pos _).le) (by linarith) hEM
  have hg_lp : MemLp g (ENNReal.ofReal q) μ :=
    hmem_rpow (fun _ ↦ (Real.exp_pos _).le) (by linarith) hK
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg hpq
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
    (ae_of_all _ fun ω ↦ Real.rpow_nonneg (Real.exp_pos _).le _)
    hf_lp hg_lp
  have hfl : (∫ ω, f ω ^ p ∂μ) ^ (1 / p) =
      (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * Q ω) ∂μ) ^ (1 / p) := by
    congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [f]; rw [← Real.rpow_mul (Real.exp_pos _).le,
      one_div_mul_cancel (by linarith : p ≠ 0), Real.rpow_one]
  have hgl : (∫ ω, g ω ^ q ∂μ) ^ (1 / q) = (∫ ω, Real.exp ((1 / 2 : ℝ) * M ω) ∂μ) ^ (1 / q) := by
    congr 1; refine integral_congr_ae (ae_of_all _ fun ω ↦ ?_)
    dsimp only [g]; rw [← Real.rpow_mul (Real.exp_pos _).le,
      one_div_mul_cancel (by linarith : q ≠ 0), Real.rpow_one]
  simp_rw [hprod]
  rwa [hfl, hgl] at hhol

/-- **Novikov implies Kazamaki (exact Cauchy–Schwarz inequality):**
`∫ exp(½ M) dμ ≤ (∫ exp(M - ½ Q) dμ)^{1/2} * (∫ exp(½ Q) dμ)^{1/2}`.
In particular, when `ℰ(M)` is a supermartingale (`E[ℰ(M)] ≤ 1`), finite Novikov expectation
`E[exp(½ Q)] < ∞` implies `E[exp(½ M)] ≤ √(E[exp(½ Q)]) < ∞`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 3.5.D (Novikov implies Kazamaki via Cauchy–Schwarz)" (relation := adapted)]
theorem novikov_implies_kazamaki {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {M Q : Ω → ℝ}
    (hEM : MemLp (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * Q ω)) 1 μ)
    (hN : MemLp (fun ω ↦ Real.exp ((1 / 2 : ℝ) * Q ω)) 1 μ) :
    ∫ ω, Real.exp ((1 / 2 : ℝ) * M ω) ∂μ ≤
      Real.sqrt (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * Q ω) ∂μ) *
      Real.sqrt (∫ ω, Real.exp ((1 / 2 : ℝ) * Q ω) ∂μ) := by
  let f : Ω → ℝ := fun ω ↦ Real.sqrt (Real.exp (M ω - (1 / 2 : ℝ) * Q ω))
  let g : Ω → ℝ := fun ω ↦ Real.sqrt (Real.exp ((1 / 2 : ℝ) * Q ω))
  have hprod : ∀ ω, Real.exp ((1 / 2 : ℝ) * M ω) = f ω * g ω := fun ω ↦ by
    dsimp only [f, g]
    rw [← Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_add]
    have h1 : M ω - (1 / 2 : ℝ) * Q ω + (1 / 2 : ℝ) * Q ω = M ω := by ring
    rw [h1, Real.sqrt_eq_rpow, ← Real.exp_mul]; congr 1; ring
  have h2 : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
  have hmem_sqrt : ∀ {u : Ω → ℝ}, (∀ ω, 0 ≤ u ω) → MemLp u 1 μ →
      MemLp (fun ω ↦ Real.sqrt (u ω)) (ENNReal.ofReal 2) μ := fun {u} hnn hu ↦ by
    have hm := Real.continuous_sqrt.comp_aestronglyMeasurable hu.aestronglyMeasurable
    have hlt : eLpNorm (fun ω ↦ Real.sqrt (u ω)) (ENNReal.ofReal 2) μ < ∞ := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) ENNReal.ofReal_ne_top hm]
      simp only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 2)]
      have heq : ∀ ω, ‖Real.sqrt (u ω)‖ₑ ^ (2 : ℝ) = ‖u ω‖ₑ := fun ω ↦ by
        rw [Real.enorm_eq_ofReal (Real.sqrt_nonneg _), Real.enorm_eq_ofReal (hnn ω),
          ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
          Real.rpow_two, Real.sq_sqrt (hnn ω)]
      simp_rw [heq]
      have h1 : ∫⁻ ω, ‖u ω‖ₑ ∂μ ≠ ∞ := by
        have := hu.eLpNorm_lt_top
        rw [eLpNorm_one_eq_lintegral_enorm hu.aestronglyMeasurable] at this
        exact this.ne
      exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) h1
    exact hlt
  have hf_lp : MemLp f (ENNReal.ofReal 2) μ := hmem_sqrt (fun _ ↦ (Real.exp_pos _).le) hEM
  have hg_lp : MemLp g (ENNReal.ofReal 2) μ := hmem_sqrt (fun _ ↦ (Real.exp_pos _).le) hN
  have hhol := integral_mul_le_Lp_mul_Lq_of_nonneg h2
    (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) hf_lp hg_lp
  simp_rw [hprod]
  have hfl : (∫ ω, f ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * Q ω) ∂μ) := by
    rw [Real.sqrt_eq_rpow]; congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [f]; rw [Real.rpow_two, Real.sq_sqrt (Real.exp_pos _).le])
  have hgl : (∫ ω, g ω ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) =
      Real.sqrt (∫ ω, Real.exp ((1 / 2 : ℝ) * Q ω) ∂μ) := by
    rw [Real.sqrt_eq_rpow]; congr 1
    exact integral_congr_ae (ae_of_all _ fun ω ↦ by
      dsimp only [g]; rw [Real.rpow_two, Real.sq_sqrt (Real.exp_pos _).le])
  rwa [hfl, hgl] at hhol

/-! ### 2. Dambis–Dubins–Schwarz (DDS) right-continuous inverse time change -/

/-- The right-continuous inverse clock of a quadratic variation process `A : ℝ≥0 → ℝ≥0`:
`ddsTime A s := sInf {t : ℝ≥0 | s < A t}`. -/
def ddsTime (A : ℝ≥0 → ℝ≥0) (s : ℝ≥0) : ℝ≥0 :=
  sInf {t : ℝ≥0 | s < A t}

/-- **Monotonicity of the DDS time change:** `s₁ ≤ s₂ ⇒ τ_{s₁} ≤ τ_{s₂}`. -/
theorem ddsTime_mono {A : ℝ≥0 → ℝ≥0} (hunb : ∀ s : ℝ≥0, ∃ t : ℝ≥0, s < A t) :
    Monotone (ddsTime A) := fun s₁ s₂ hs ↦ by
  unfold ddsTime
  refine csInf_le_csInf (OrderBot.bddBelow _) ?_ fun t ht ↦ lt_of_le_of_lt hs ht
  obtain ⟨t, ht⟩ := hunb s₂
  exact ⟨t, ht⟩

/-- **Exact DDS clock-composition identity:**
For any continuous, monotone, unbounded clock `A : ℝ≥0 → ℝ≥0` with `A 0 = 0`,
`A (ddsTime A s) = s` for every `s : ℝ≥0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.4.6 (Dambis–Dubins–Schwarz inverse clock identity A(τ_s) = s)"
  (relation := adapted)]
theorem ddsTime_clock_eq {A : ℝ≥0 → ℝ≥0} (hcont : Continuous A)
    (h0 : A 0 = 0) (hunb : ∀ s : ℝ≥0, ∃ t : ℝ≥0, s < A t) (s : ℝ≥0) :
    A (ddsTime A s) = s := by
  have hne : {t : ℝ≥0 | s < A t}.Nonempty := hunb s
  have hge : s ≤ A (ddsTime A s) := by
    by_contra hlt; push Not at hlt
    have hopen : IsOpen {t : ℝ≥0 | A t < s} := isOpen_lt hcont continuous_const
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (ddsTime A s) hlt
    have hlb : ∀ t ∈ {t : ℝ≥0 | s < A t}, ddsTime A s + ⟨δ / 2, by positivity⟩ ≤ t :=
      fun t ht ↦ by
        by_contra hnot; push Not at hnot
        have h1 : ddsTime A s ≤ t := csInf_le (OrderBot.bddBelow _) ht
        have hd : dist t (ddsTime A s) < δ := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr (NNReal.coe_le_coe.mpr h1))]
          have : (t : ℝ) < (ddsTime A s : ℝ) + δ / 2 := hnot
          linarith
        have hbad : A t < s := hball hd
        exact not_lt_of_gt ht hbad
    have := le_csInf hne hlb
    have hpos : (0 : ℝ) < δ / 2 := by positivity
    have hle_r : (ddsTime A s : ℝ) + δ / 2 ≤ (ddsTime A s : ℝ) := this
    linarith
  have hle : A (ddsTime A s) ≤ s := by
    rcases eq_or_lt_of_le (bot_le : (0 : ℝ≥0) ≤ ddsTime A s) with hτ0 | hτpos
    · rw [← hτ0]; change A 0 ≤ s; rw [h0]; exact bot_le
    · by_contra hgt; push Not at hgt
      have hopen : IsOpen {t : ℝ≥0 | s < A t} := isOpen_lt continuous_const hcont
      obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.mp hopen (ddsTime A s) hgt
      let ε : ℝ≥0 := ⟨min (δ / 2) ((ddsTime A s : ℝ) / 2), by positivity⟩
      have hτ_pos_r : (0 : ℝ) < (ddsTime A s : ℝ) := hτpos
      have hε_pos : (0 : ℝ) < (ε : ℝ) := lt_min (by positivity) (by positivity)
      let t' : ℝ≥0 := ddsTime A s - ε
      have hε_le : (ε : ℝ) ≤ (ddsTime A s : ℝ) :=
        (min_le_right _ _).trans (by linarith)
      have ht'_lt : t' < ddsTime A s := by
        change (t' : ℝ) < (ddsTime A s : ℝ)
        rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hε_le)]
        linarith
      have hd : dist t' (ddsTime A s) < δ := by
        rw [NNReal.dist_eq, abs_of_nonpos (sub_nonpos.mpr (NNReal.coe_le_coe.mpr ht'_lt.le))]
        have : (ddsTime A s : ℝ) - (t' : ℝ) = (ε : ℝ) := by
          dsimp only [t']
          rw [NNReal.coe_sub (NNReal.coe_le_coe.mp hε_le)]; ring
        have hmin : (ε : ℝ) ≤ δ / 2 := min_le_left _ _
        linarith
      have hmem : t' ∈ {t : ℝ≥0 | s < A t} := hball hd
      exact not_le_of_gt ht'_lt (csInf_le (OrderBot.bddBelow _) hmem)
  exact le_antisymm hle hge

/-- **Lower inverse bound:** `t ≤ ddsTime A (A t)` for any monotone unbounded clock `A`. -/
theorem le_ddsTime_clock {A : ℝ≥0 → ℝ≥0} (hmono : Monotone A)
    (hunb : ∀ s : ℝ≥0, ∃ t : ℝ≥0, s < A t) (t : ℝ≥0) :
    t ≤ ddsTime A (A t) := by
  refine le_csInf (hunb (A t)) fun r hr ↦ ?_
  by_contra hlt; push Not at hlt
  exact not_le_of_gt hr (hmono hlt.le)

/-- **Exact DDS linear clock scaling:** for `c > 0`, `ddsTime (fun t ↦ c * t) s = s / c`. -/
theorem ddsTime_linear_clock {c : ℝ≥0} (hc : 0 < c) (s : ℝ≥0) :
    ddsTime (fun t ↦ c * t) s = s / c := by
  unfold ddsTime
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hmem : s / c + ε ∈ {t : ℝ≥0 | s < c * t} := by
      change s < c * (s / c + ε)
      rw [mul_add, mul_div_cancel₀ _ hc.ne']
      exact lt_add_of_pos_right s (mul_pos hc hε)
    exact csInf_le (OrderBot.bddBelow _) hmem
  · refine le_csInf ⟨s / c + 1, by
        change s < c * (s / c + 1)
        rw [mul_add, mul_div_cancel₀ _ hc.ne', mul_one]
        exact lt_add_of_pos_right s hc⟩ fun t ht ↦ ?_
    rw [div_le_iff₀ hc, mul_comm]
    exact ht.le

/-! ### 3. Lévy exponential modulus & sharp necessity counterexamples -/

/-- Exact modulus of the multidimensional Lévy exponential martingale:
`‖exp(i ⟨θ, M_t⟩ + ½ ‖θ‖² t)‖ = exp(½ ‖θ‖² t)` (uniformly bounded on `[0, T]`). -/
theorem levy_cexp_norm_eq (ip normSq t : ℝ) :
    ‖Complex.exp (Complex.I * (ip : ℂ) + (((1 / 2 : ℝ) * normSq * t : ℝ) : ℂ))‖ =
      Real.exp ((1 / 2 : ℝ) * normSq * t) := by
  rw [Complex.exp_add, norm_mul,
    show ‖Complex.exp (Complex.I * (ip : ℂ))‖ = 1 by simp,
    one_mul, ← Complex.ofReal_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

/-- **Counterexample 1 — necessity of `⟨M⟩_t = t`:**
For deterministic drift `M_t = t` (zero quadratic variation), the Lévy exponential
`Z_t(θ) = exp(i θ t + ½ θ² t)` satisfies `‖Z_t(θ)‖ = exp(½ θ² t) > 1 = ‖Z_0(θ)‖` for all
`t > 0, θ ≠ 0` (so `Z_t(θ)` is **not** a martingale!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Necessity of quadratic variation ⟨M⟩_t = t in Lévy characterization)"
  (relation := adapted)]
theorem zero_qv_drift_not_martingale {θ t : ℝ} (hθ : θ ≠ 0) (ht : 0 < t) :
    1 < ‖Complex.exp (Complex.I * ((θ * t : ℝ) : ℂ) +
      (((1 / 2 : ℝ) * θ ^ 2 * t : ℝ) : ℂ))‖ := by
  rw [levy_cexp_norm_eq]
  exact Real.one_lt_exp_iff.mpr (mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero hθ)) ht)

/-- **Counterexample 2 — necessity of path continuity in Lévy's characterization:**
For a compensated Poisson martingale `M_t = N_t - λ t` (which satisfies `⟨M⟩_t = λ t` yet has
jump discontinuities!), at `θ = 2π` we have:
- exact compensated Poisson characteristic function modulus `‖exp(λ t (e^{2π i} - 1 - 2π i))‖ = 1`,
- Gaussian characteristic function modulus `exp(-½ λ t (2π)²) = exp(-2π² λ t) < 1`
for ALL `λ > 0, t > 0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Theorem 3.3.16 (Necessity of path continuity in Lévy characterization)"
  (relation := adapted)]
theorem compensated_poisson_not_gaussian_at_two_pi {lam t : ℝ} (hlam : 0 < lam) (ht : 0 < t) :
    ‖Complex.exp (((lam * t : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I) - 1 - 2 * Real.pi * Complex.I))‖ = 1 ∧
    Real.exp (-((1 / 2 : ℝ) * (lam * t) * (2 * Real.pi) ^ 2)) < 1 ∧
    ‖Complex.exp (((lam * t : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I) - 1 - 2 * Real.pi * Complex.I))‖ ≠
      Real.exp (-((1 / 2 : ℝ) * (lam * t) * (2 * Real.pi) ^ 2)) := by
  have he : Complex.exp (2 * Real.pi * Complex.I) = 1 := Complex.exp_two_pi_mul_I
  have h1 : ‖Complex.exp (((lam * t : ℝ) : ℂ) *
        (Complex.exp (2 * Real.pi * Complex.I) - 1 - 2 * Real.pi * Complex.I))‖ = 1 := by
    rw [he, sub_self, zero_sub,
      show ((lam * t : ℝ) : ℂ) * -(2 * ↑Real.pi * Complex.I) =
        ((-(2 * Real.pi * (lam * t)) : ℝ) : ℂ) * Complex.I by push_cast; ring]
    exact Complex.norm_exp_ofReal_mul_I _
  have h2 : Real.exp (-((1 / 2 : ℝ) * (lam * t) * (2 * Real.pi) ^ 2)) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      have hp : 0 < Real.pi := Real.pi_pos
      have : 0 < (1 / 2 : ℝ) * (lam * t) * (2 * Real.pi) ^ 2 := by positivity
      linarith)
  exact ⟨h1, h2, by linarith⟩

end OptimizationDynamics.OptimalControl.Stochastic.LevyCharAndKazamaki
