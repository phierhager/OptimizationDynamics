/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OptimizationDynamics.Meta.Provenance

/-!
# Continuous-Time Infinite-Horizon Cost Functionals (`13.10`)

Formalizes continuous-time infinite-horizon discounted, time-average (ergodic), and overtaking
Bolza cost functionals for trajectories `x : ℝ → E` on an arbitrary real Banach/normed space `E`:

1. **Discounted Bolza cost** `discountedCost ρ L x u := ∫ t in Ioi 0, e^{-ρ t} L(x t, u t)`:
   well-posedness under exponential growth `|L(x t, u t)| ≤ C e^{α t}` (`α < ρ`), explicit
   exponential tail truncation error bound against finite-horizon truncations, and
   exponential transversality `e^{-ρ T} V(x T) → 0`.
2. **Ergodic (time-average) Bolza cost** `ergodicAvgCost L x u T := T⁻¹ ∫_0^T L(x t, u t)`:
   exact **Abelian Tauberian inequality** linking vanishing-discount averages
   `ρ * discountedCost ρ L x u` (`ρ → 0⁺`) with `liminf`/`limsup` ergodic averages via
   integration by parts (`∫_0^∞ e^{-ρ t} L(t) dt = ρ ∫_0^∞ e^{-ρ t} (∫_0^t L(s) ds) dt`).
3. **Overtaking optimality** (`IsOvertakingOptimal`) and its implication for minimal ergodic
   `limsup` average cost.
4. **Dissipativity and finite-measure turnpike inequality**: storage-function dissipation
   yields both the ergodic lower bound `L* ≤ liminf ergodicAvgCost` and an explicit bound on
   the Lebesgue measure of times where `‖x t - x*‖ ≥ δ` (`[bardi1997]`).
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory Topology

namespace OptimizationDynamics.OptimalControl.InfiniteHorizonCost

/-! ### Core definitions -/

/-- Continuous-time infinite-horizon discounted Bolza cost
`∫ t in (0, ∞), exp (-ρ * t) * L (x t) (u t)`. -/
def discountedCost {E U : Type*} (ρ : ℝ) (L : E → U → ℝ) (x : ℝ → E) (u : ℝ → U) : ℝ :=
  ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * L (x t) (u t)

/-- Finite-horizon truncation `∫ t in 0..T, exp (-ρ * t) * L (x t) (u t)` of `discountedCost`. -/
def discountedCostTrunc {E U : Type*} (ρ : ℝ) (L : E → U → ℝ) (x : ℝ → E) (u : ℝ → U)
    (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.exp (-ρ * t) * L (x t) (u t)

/-- Continuous-time ergodic (time-average) cost `T⁻¹ * ∫ t in 0..T, L (x t) (u t)`. -/
def ergodicAvgCost {E U : Type*} (L : E → U → ℝ) (x : ℝ → E) (u : ℝ → U) (T : ℝ) : ℝ :=
  T⁻¹ * ∫ t in (0 : ℝ)..T, L (x t) (u t)

/-- Overtaking optimality: `(x*, u*)` eventually achieves cumulative cost within `ε` of every
admissible pair `(x, u)` for every `ε > 0` and sufficiently large horizon `T`. -/
def IsOvertakingOptimal {E U : Type*} (L : E → U → ℝ) (adm : Set ((ℝ → E) × (ℝ → U)))
    (x_star : ℝ → E) (u_star : ℝ → U) : Prop :=
  (x_star, u_star) ∈ adm ∧
    ∀ pair ∈ adm, ∀ ε > 0, ∀ᶠ T : ℝ in atTop,
      ∫ t in (0 : ℝ)..T, L (x_star t) (u_star t) ≤
        (∫ t in (0 : ℝ)..T, L (pair.1 t) (pair.2 t)) + ε

/-! ### Discounted cost well-posedness, truncation, and transversality -/

private lemma integral_exp_neg_mul_Ioi {c T : ℝ} (hc : 0 < c) :
    ∫ t in Ioi T, Real.exp (-c * t) = Real.exp (-c * T) / c := by
  have hderiv : ∀ t ∈ Ici T,
      HasDerivAt (fun s : ℝ ↦ -(Real.exp (-c * s) / c)) (Real.exp (-c * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ -c * s) (-c) t := by
      simpa using (hasDerivAt_id' t).const_mul (-c)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-c * s)) (Real.exp (-c * t) * (-c)) t :=
      h1.exp
    convert (h2.div_const c).neg using 1
    field_simp [hc.ne']
  have htend : Tendsto (fun s : ℝ ↦ -(Real.exp (-c * s) / c)) atTop (𝓝 0) := by
    have he : Tendsto (fun s : ℝ ↦ -c * s) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hc) tendsto_id
    simpa using ((Real.tendsto_exp_atBot.comp he).div_const c).neg
  have hint : IntegrableOn (fun s : ℝ ↦ Real.exp (-c * s)) (Ioi T) :=
    integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hc) T
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa using hI

/-- **13.10 Well-posedness of continuous-time discounted Bolza costs** under exponential growth.
If `|L(x t, u t)| ≤ C exp(α t)` a.e. on `(0, ∞)` with `α < ρ`, then `t ↦ exp(-ρ t) L(x t, u t)`
is Lebesgue-integrable on `(0, ∞)`. -/
@[main_result, folklore]
theorem integrableOn_discounted_of_exp_growth
    {E U : Type*} {ρ α C : ℝ} (hα : α < ρ)
    {L : E → U → ℝ} {x : ℝ → E} {u : ℝ → U}
    (hmeas : AEStronglyMeasurable (fun t ↦ L (x t) (u t)) (volume.restrict (Ioi 0)))
    (hbd : ∀ᵐ t ∂volume.restrict (Ioi 0), |L (x t) (u t)| ≤ C * Real.exp (α * t)) :
    IntegrableOn (fun t ↦ Real.exp (-ρ * t) * L (x t) (u t)) (Ioi 0) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(ρ - α) * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(ρ - α) < 0) 0).const_mul C
  refine hdom.mono'
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.mul
      hmeas) ?_
  filter_upwards [hbd] with t ht
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-ρ * t) * |L (x t) (u t)|
      ≤ Real.exp (-ρ * t) * (C * Real.exp (α * t)) :=
        mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
    _ = C * (Real.exp (-ρ * t) * Real.exp (α * t)) := by ring
    _ = C * Real.exp (-(ρ - α) * t) := by rw [← Real.exp_add]; congr 2; ring

/-- **13.10 Quantitative exponential tail truncation bound** for continuous-time discounted Bolza
costs: `|discountedCostTrunc ρ L x u T - discountedCost ρ L x u| ≤ (C / (ρ - α)) e^{-(ρ - α) T}`
for every `T ≥ 0`. -/
@[main_result, folklore]
theorem discountedCost_trunc_error_le
    {E U : Type*} {ρ α C T : ℝ} (hα : α < ρ) (hT : 0 ≤ T)
    {L : E → U → ℝ} {x : ℝ → E} {u : ℝ → U}
    (hmeas : AEStronglyMeasurable (fun t ↦ L (x t) (u t)) (volume.restrict (Ioi 0)))
    (hbd : ∀ᵐ t ∂volume.restrict (Ioi 0), |L (x t) (u t)| ≤ C * Real.exp (α * t)) :
    |discountedCostTrunc ρ L x u T - discountedCost ρ L x u| ≤
      (C / (ρ - α)) * Real.exp (-(ρ - α) * T) := by
  have hint := integrableOn_discounted_of_exp_growth hα hmeas hbd
  have hsplit : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
  have hdisj : Disjoint (Ioc (0 : ℝ) T) (Ioi T) := Set.Ioc_disjoint_Ioi le_rfl
  have hdiff : discountedCostTrunc ρ L x u T - discountedCost ρ L x u =
      -∫ t in Ioi T, Real.exp (-ρ * t) * L (x t) (u t) := by
    dsimp only [discountedCostTrunc, discountedCost]
    rw [intervalIntegral.integral_of_le hT, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint.mono_set Ioc_subset_Ioi_self) (hint.mono_set (Ioi_subset_Ioi hT))]
    ring
  rw [hdiff, abs_neg]
  have hdom_T : IntegrableOn (fun t : ℝ ↦ C * Real.exp (-(ρ - α) * t)) (Ioi T) :=
    (integrableOn_exp_mul_Ioi (by linarith : -(ρ - α) < 0) T).const_mul C
  calc |∫ t in Ioi T, Real.exp (-ρ * t) * L (x t) (u t)|
      ≤ ∫ t in Ioi T, |Real.exp (-ρ * t) * L (x t) (u t)| := by
        simpa only [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun t ↦ Real.exp (-ρ * t) * L (x t) (u t))
    _ ≤ ∫ t in Ioi T, C * Real.exp (-(ρ - α) * t) := by
        refine integral_mono_ae (hint.mono_set (Ioi_subset_Ioi hT)).norm hdom_T ?_
        filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioi_subset_Ioi hT) hbd] with t ht
        change |Real.exp (-ρ * t) * L (x t) (u t)| ≤ C * Real.exp (-(ρ - α) * t)
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-ρ * t) * |L (x t) (u t)|
            ≤ Real.exp (-ρ * t) * (C * Real.exp (α * t)) :=
              mul_le_mul_of_nonneg_left ht (Real.exp_pos _).le
          _ = C * (Real.exp (-ρ * t) * Real.exp (α * t)) := by ring
          _ = C * Real.exp (-(ρ - α) * t) := by rw [← Real.exp_add]; congr 2; ring
    _ = C * ∫ t in Ioi T, Real.exp (-(ρ - α) * t) := integral_const_mul _ _
    _ = (C / (ρ - α)) * Real.exp (-(ρ - α) * T) := by
        rw [integral_exp_neg_mul_Ioi (by linarith : 0 < ρ - α)]; ring

/-- Convergence of finite-horizon discounted cost truncations to the infinite-horizon discounted
cost as `T → ∞`. -/
theorem tendsto_discountedCostTrunc
    {E U : Type*} {ρ α C : ℝ} (hα : α < ρ)
    {L : E → U → ℝ} {x : ℝ → E} {u : ℝ → U}
    (hmeas : AEStronglyMeasurable (fun t ↦ L (x t) (u t)) (volume.restrict (Ioi 0)))
    (hbd : ∀ᵐ t ∂volume.restrict (Ioi 0), |L (x t) (u t)| ≤ C * Real.exp (α * t)) :
    Tendsto (discountedCostTrunc ρ L x u) atTop (𝓝 (discountedCost ρ L x u)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim : Tendsto (fun T : ℝ ↦ (C / (ρ - α)) * Real.exp (-(ρ - α) * T)) atTop (𝓝 0) := by
    have he : Tendsto (fun T : ℝ ↦ -(ρ - α) * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul (C / (ρ - α))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_ge_atTop (0 : ℝ)).mono fun T hT ↦ by
      simpa only [Real.norm_eq_abs] using discountedCost_trunc_error_le hα hT hmeas hbd) hlim

/-- **13.10 Exponential transversality at infinity**: any value/storage function `V` with
growth `|V (x T)| ≤ C exp(α T)` (`α < ρ`) satisfies `exp(-ρ T) V (x T) → 0` as `T → ∞`. -/
@[main_result, folklore]
theorem discounted_transversality_zero
    {E : Type*} {ρ α C : ℝ} (hα : α < ρ) {V : E → ℝ} {x : ℝ → E}
    (hbd : ∀ᶠ T : ℝ in atTop, |V (x T)| ≤ C * Real.exp (α * T)) :
    Tendsto (fun T : ℝ ↦ Real.exp (-ρ * T) * V (x T)) atTop (𝓝 0) := by
  have hlim : Tendsto (fun T : ℝ ↦ C * Real.exp (-(ρ - α) * T)) atTop (𝓝 0) := by
    have he : Tendsto (fun T : ℝ ↦ -(ρ - α) * T) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp he).const_mul C
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [hbd] with T hT
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  calc Real.exp (-ρ * T) * |V (x T)|
      ≤ Real.exp (-ρ * T) * (C * Real.exp (α * T)) :=
        mul_le_mul_of_nonneg_left hT (Real.exp_pos _).le
    _ = C * (Real.exp (-ρ * T) * Real.exp (α * T)) := by ring
    _ = C * Real.exp (-(ρ - α) * T) := by rw [← Real.exp_add]; congr 2; ring

/-! ### Abelian Tauberian relation between discounted and ergodic average costs -/

/-- Moment identity `∫ t in Ioi 0, t * exp (-ρ * t) = ρ⁻¹ ^ 2` for `ρ > 0`. -/
private lemma integral_mul_exp_neg_mul_Ioi {ρ : ℝ} (hρ : 0 < ρ) :
    ∫ t in Ioi (0 : ℝ), t * Real.exp (-ρ * t) = (ρ ^ 2)⁻¹ := by
  let F : ℝ → ℝ := fun t ↦ -((t / ρ + 1 / ρ ^ 2) * Real.exp (-ρ * t))
  have hderiv : ∀ t ∈ Ici (0 : ℝ), HasDerivAt F (t * Real.exp (-ρ * t)) t := fun t _ ↦ by
    have h1 : HasDerivAt (fun s : ℝ ↦ s / ρ + 1 / ρ ^ 2) (1 / ρ) t := by
      simpa using ((hasDerivAt_id' t).div_const ρ).add_const (1 / ρ ^ 2)
    have hlin : HasDerivAt (fun s : ℝ ↦ -ρ * s) (-ρ) t := by
      simpa using (hasDerivAt_id' t).const_mul (-ρ)
    have h2 : HasDerivAt (fun s : ℝ ↦ Real.exp (-ρ * s)) (Real.exp (-ρ * t) * (-ρ)) t := hlin.exp
    convert (h1.mul h2).neg using 1
    field_simp [hρ.ne']; ring
  have htend : Tendsto F atTop (𝓝 0) := by
    have hlin : Tendsto (fun t : ℝ ↦ (ρ * t) * Real.exp (-(ρ * t))) atTop (𝓝 0) :=
      ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
        (Tendsto.const_mul_atTop hρ tendsto_id)).congr fun s ↦ by simp [pow_one]
    have h1 : Tendsto (fun t : ℝ ↦ (t / ρ) * Real.exp (-ρ * t)) atTop (𝓝 0) := by
      have heq : (fun t : ℝ ↦ (t / ρ) * Real.exp (-ρ * t)) =
          fun t : ℝ ↦ (ρ ^ 2)⁻¹ * ((ρ * t) * Real.exp (-(ρ * t))) := by
        ext t; field_simp [hρ.ne']
      rw [heq]; simpa using hlin.const_mul (ρ ^ 2)⁻¹
    have h2 : Tendsto (fun t : ℝ ↦ (1 / ρ ^ 2) * Real.exp (-ρ * t)) atTop (𝓝 0) := by
      have he : Tendsto (fun t : ℝ ↦ -ρ * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (neg_lt_zero.mpr hρ) tendsto_id
      have h := (Real.tendsto_exp_atBot.comp he).const_mul (1 / ρ ^ 2)
      simpa only [Function.comp_apply, mul_zero] using h
    have hF : F = fun t : ℝ ↦ -((t / ρ) * Real.exp (-ρ * t) +
        (1 / ρ ^ 2) * Real.exp (-ρ * t)) := by
      ext t; dsimp [F]; ring
    rw [hF]; simpa using (h1.add h2).neg
  have hint : IntegrableOn (fun t : ℝ ↦ t * Real.exp (-ρ * t)) (Ioi 0) := by
    have hdom : IntegrableOn (fun t : ℝ ↦ (2 / ρ) * Real.exp (-(ρ / 2) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(ρ / 2) < 0) 0).const_mul (2 / ρ)
    refine hdom.mono'
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_of_lt ht) (Real.exp_pos _).le)]
    have hle : (ρ / 2) * t ≤ Real.exp ((ρ / 2) * t) := by
      linarith [Real.add_one_le_exp ((ρ / 2) * t)]
    have hmul : t ≤ (2 / ρ) * Real.exp ((ρ / 2) * t) := by
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / ρ)
      have heq : 2 / ρ * (ρ / 2 * t) = t := by field_simp [hρ.ne']
      linarith
    calc t * Real.exp (-ρ * t)
        ≤ ((2 / ρ) * Real.exp ((ρ / 2) * t)) * Real.exp (-ρ * t) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 / ρ) * (Real.exp ((ρ / 2) * t) * Real.exp (-ρ * t)) := by ring
      _ = (2 / ρ) * Real.exp (-(ρ / 2) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hI := integral_Ioi_of_hasDerivAt_of_tendsto' hderiv hint htend
  simpa [F] using hI

/-- **13.10 Abelian bound (upper)** for continuous-time Bolza costs: if the running cost is
bounded and `ergodicAvgCost L x u T ≤ M` for all sufficiently large `T`, then
`limsup_{ρ → 0⁺} ρ * discountedCost ρ L x u ≤ M`. -/
@[main_result, folklore]
theorem discounted_limsup_le_of_ergodic_le
    {E U : Type*} {L : E → U → ℝ} {x : ℝ → E} {u : ℝ → U} {B M : ℝ}
    (hB_nn : 0 ≤ B)
    (hmeas : AEStronglyMeasurable (fun t ↦ L (x t) (u t)) (volume.restrict (Ioi 0)))
    (hbd : ∀ᵐ t ∂volume.restrict (Ioi 0), |L (x t) (u t)| ≤ B)
    (hevent : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ergodicAvgCost L x u T ≤ M + ε) :
    ∀ ε > 0, ∀ᶠ ρ : ℝ in 𝓝[>] 0, ρ * discountedCost ρ L x u ≤ M + ε := by
  intro ε hε
  obtain ⟨T₀, hT₀_pos, hT₀⟩ : ∃ T₀ : ℝ, 0 < T₀ ∧
      ∀ T ≥ T₀, ergodicAvgCost L x u T ≤ M + ε / 2 := by
    obtain ⟨T₁, hT₁⟩ := eventually_atTop.mp (hevent (ε / 2) (half_pos hε))
    exact ⟨max T₁ 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _),
      fun T hT ↦ hT₁ T ((le_max_left _ _).trans hT)⟩
  let g : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, L (x s) (u s)
  have hg_bd : ∀ t ≥ 0, |g t| ≤ B * t := fun t ht ↦ by
    dsimp only [g]
    rw [intervalIntegral.integral_of_le ht]
    have hi : IntegrableOn (fun s ↦ L (x s) (u s)) (Ioc 0 t) :=
      (Integrable.of_bound (hmeas.mono_set Ioc_subset_Ioi_self) B
        (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hbd))
    calc |∫ s in Ioc 0 t, L (x s) (u s)|
        ≤ ∫ s in Ioc 0 t, |L (x s) (u s)| := by
          simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun s ↦ L (x s) (u s))
      _ ≤ ∫ _ in Ioc 0 t, B :=
          integral_mono_ae hi.norm (integrableOn_const (C := B) (hs := measure_Ioc_lt_top.ne))
            (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hbd)
      _ = B * t := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            sub_zero, ENNReal.toReal_ofReal ht, mul_comm]
  -- Fubini integration by parts: `discountedCost ρ = ρ * ∫_{Ioi 0} e^{-ρ t} g(t) dt`.
  have hibp : ∀ {ρ : ℝ}, 0 < ρ →
      discountedCost ρ L x u = ρ * ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * g t := fun {ρ} hρ ↦ by
    let μ := volume.restrict (Ioi (0 : ℝ))
    let F : ℝ × ℝ → ℝ := fun q ↦ if q.2 ≤ q.1 then Real.exp (-ρ * q.1) * L (x q.2) (u q.2) else 0
    have hF_int : Integrable F (μ.prod μ) := by
      have hdom : Integrable (fun q : ℝ × ℝ ↦
          if q.2 ≤ q.1 then Real.exp (-ρ * q.1) * B else 0) (μ.prod μ) := by
        have hdom_meas : AEStronglyMeasurable
            (fun q : ℝ × ℝ ↦ if q.2 ≤ q.1 then Real.exp (-ρ * q.1) * B else 0) (μ.prod μ) :=
          ((Real.continuous_exp.comp (continuous_const (y := -ρ) |>.mul continuous_fst)).mul
            (continuous_const (y := B))).aestronglyMeasurable.indicator
            (measurableSet_le measurable_snd measurable_fst) |>.congr
            (Eventually.of_forall fun q ↦ by
              by_cases hle : q.2 ≤ q.1 <;> simp [hle, Set.indicator])
        refine (integrable_prod_iff hdom_meas).mpr ⟨?_, ?_⟩
        · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
          have hint_c : IntegrableOn (fun _ : ℝ ↦ Real.exp (-ρ * t) * B) (Ioc 0 t) volume :=
            integrableOn_const (C := Real.exp (-ρ * t) * B) (hs := measure_Ioc_lt_top.ne)
          refine (hint_c.integrable_indicator measurableSet_Ioc).integrableOn.congr_fun ?_
            measurableSet_Ioi
          intro s hs
          by_cases hst : s ≤ t
          · simp [hst, Set.indicator_of_mem (show s ∈ Ioc 0 t from ⟨hs, hst⟩)]
          · simp [hst]
        · have hI : ∀ t ∈ Ioi (0 : ℝ),
              ∫ s in Ioi (0 : ℝ), ‖if s ≤ t then Real.exp (-ρ * t) * B else 0‖ =
                t * Real.exp (-ρ * t) * B := fun t ht ↦ by
            have heq : (fun s ↦ ‖if s ≤ t then Real.exp (-ρ * t) * B else 0‖) =
                (Iic t).indicator (fun _ ↦ Real.exp (-ρ * t) * B) := by
              ext s; by_cases hst : s ≤ t
              · simp [hst, hB_nn]
              · simp [hst]
            rw [heq, integral_indicator measurableSet_Iic,
              Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
              setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
              sub_zero, ENNReal.toReal_ofReal ht.le]
            ring
          refine (((integrableOn_exp_mul_Ioi (by linarith : -(ρ / 2) < 0) 0).const_mul
            (2 / ρ * B)).mono' ?_ ?_)
          · exact ((continuous_id.mul (Real.continuous_exp.comp
              (continuous_const.mul continuous_id))).mul continuous_const
              ).aestronglyMeasurable.congr
              (by filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
                  exact (hI t ht).symm)
          · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
            have ht0 : 0 ≤ t := ht.le
            rw [hI t ht, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            have hle : (ρ / 2) * t ≤ Real.exp ((ρ / 2) * t) := by
              linarith [Real.add_one_le_exp ((ρ / 2) * t)]
            have hmul : t ≤ (2 / ρ) * Real.exp ((ρ / 2) * t) := by
              have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / ρ)
              have heq : 2 / ρ * (ρ / 2 * t) = t := by field_simp [hρ.ne']
              linarith
            calc t * Real.exp (-ρ * t) * B
                ≤ ((2 / ρ) * Real.exp ((ρ / 2) * t)) * Real.exp (-ρ * t) * B :=
                  mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le) hB_nn
              _ = 2 / ρ * B * (Real.exp ((ρ / 2) * t) * Real.exp (-ρ * t)) := by ring
              _ = 2 / ρ * B * Real.exp (-(ρ / 2) * t) := by
                  rw [← Real.exp_add]; congr 2; ring
      refine hdom.mono' ?_ ?_
      · exact (((Real.continuous_exp.comp (continuous_const (y := -ρ) |>.mul continuous_fst)
          ).aestronglyMeasurable).mul hmeas.comp_snd).indicator
          (measurableSet_le measurable_snd measurable_fst) |>.congr
          (Eventually.of_forall fun q ↦ by
            by_cases hle : q.2 ≤ q.1 <;> simp [F, hle, Set.indicator])
      · have hbd_snd : ∀ᵐ q : ℝ × ℝ ∂μ.prod μ, |L (x q.2) (u q.2)| ≤ B :=
          Measure.quasiMeasurePreserving_snd.ae hbd
        filter_upwards [hbd_snd] with q hq
        by_cases hle : q.2 ≤ q.1
        · simp only [F, hle, ↓reduceIte, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
          exact mul_le_mul_of_nonneg_left hq (Real.exp_pos _).le
        · simp [F, hle]
    have hL : ∫ t in Ioi (0 : ℝ), ∫ s in Ioi (0 : ℝ), F (t, s) =
        ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * g t := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
      have hind : (fun s ↦ F (t, s)) = (Iic t).indicator
          (fun s ↦ Real.exp (-ρ * t) * L (x s) (u s)) := by
        ext s; by_cases hst : s ≤ t <;> simp [F, hst]
      rw [hind, integral_indicator measurableSet_Iic,
        Measure.restrict_restrict measurableSet_Iic, Iic_inter_Ioi,
        integral_const_mul, ← intervalIntegral.integral_of_le ht.le]
    have hR : ∫ s in Ioi (0 : ℝ), ∫ t in Ioi (0 : ℝ), F (t, s) =
        ρ⁻¹ * discountedCost ρ L x u := by
      have heq : ∀ s ∈ Ioi (0 : ℝ),
          ∫ t in Ioi (0 : ℝ), F (t, s) =
            ρ⁻¹ * (Real.exp (-ρ * s) * L (x s) (u s)) := fun s hs ↦ by
        have hind : (fun t ↦ F (t, s)) = (Ici s).indicator
            (fun t ↦ Real.exp (-ρ * t) * L (x s) (u s)) := by
          ext t; by_cases hst : s ≤ t <;> simp [F, hst]
        rw [hind, integral_indicator measurableSet_Ici,
          Measure.restrict_restrict measurableSet_Ici,
          inter_eq_left.mpr (Ici_subset_Ioi.mpr hs),
          Measure.restrict_congr_set Ioi_ae_eq_Ici.symm,
          integral_mul_const, integral_exp_neg_mul_Ioi hρ]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi heq, integral_const_mul]
      rfl
    have hswap := MeasureTheory.integral_integral_swap (f := fun t s ↦ F (t, s)) hF_int
    rw [hL, hR] at hswap
    have hne : ρ ≠ 0 := hρ.ne'
    field_simp [hne] at hswap ⊢
    linarith
  -- Bound `ρ^2 * ∫_{Ioi 0} e^{-ρ t} g(t) dt` by splitting at `T₀`.
  let K : ℝ := (B + |M + ε / 2|) * T₀ ^ 2
  have hK_nn : 0 ≤ K := by positivity
  have hlim : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * K) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ρ : ℝ ↦ ρ ^ 2 * K) := (continuous_pow 2).mul continuous_const
    have ht0 : Tendsto (fun ρ : ℝ ↦ ρ ^ 2 * K) (𝓝 (0 : ℝ)) (𝓝 0) := by
      simpa using hc.tendsto 0
    exact ht0.mono_left nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds (half_pos hε))]
    with ρ hρ hρK
  have hρ_pos : 0 < ρ := hρ
  rw [hibp hρ_pos]
  have hrhs1 : IntegrableOn (fun t : ℝ ↦ (M + ε / 2) * (t * Real.exp (-ρ * t))) (Ioi 0) := by
    have hdom2 : IntegrableOn (fun t : ℝ ↦ (2 / ρ) * Real.exp (-(ρ / 2) * t)) (Ioi 0) :=
      (integrableOn_exp_mul_Ioi (by linarith : -(ρ / 2) < 0) 0).const_mul (2 / ρ)
    refine (hdom2.mono'
      (continuous_id.mul (Real.continuous_exp.comp
        (continuous_const.mul continuous_id))).aestronglyMeasurable ?_).const_mul _
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    have ht0 : 0 ≤ t := ht.le
    rw [Real.norm_eq_abs]
    change |t * Real.exp (-ρ * t)| ≤ _
    rw [abs_of_nonneg (mul_nonneg ht0 (Real.exp_pos _).le)]
    have hle : (ρ / 2) * t ≤ Real.exp ((ρ / 2) * t) := by
      linarith [Real.add_one_le_exp ((ρ / 2) * t)]
    have hmul : t ≤ (2 / ρ) * Real.exp ((ρ / 2) * t) := by
      have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / ρ)
      have heq : 2 / ρ * (ρ / 2 * t) = t := by field_simp [hρ_pos.ne']
      linarith
    calc t * Real.exp (-ρ * t)
        ≤ ((2 / ρ) * Real.exp ((ρ / 2) * t)) * Real.exp (-ρ * t) :=
          mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le
      _ = (2 / ρ) * (Real.exp ((ρ / 2) * t) * Real.exp (-ρ * t)) := by ring
      _ = (2 / ρ) * Real.exp (-(ρ / 2) * t) := by rw [← Real.exp_add]; congr 2; ring
  have hrhs2 : IntegrableOn ((Ioc 0 T₀).indicator
      (fun _ : ℝ ↦ (B + |M + ε / 2|) * T₀)) (Ioi 0) :=
    ((integrableOn_const (C := (B + |M + ε / 2|) * T₀)
      (hs := measure_Ioc_lt_top.ne)).integrable_indicator measurableSet_Ioc).integrableOn
  have h1 : ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * g t ≤
      ∫ t in Ioi (0 : ℝ), ((M + ε / 2) * (t * Real.exp (-ρ * t)) +
        (Ioc 0 T₀).indicator (fun _ ↦ (B + |M + ε / 2|) * T₀) t) := by
    have hg_int : IntegrableOn (fun t ↦ Real.exp (-ρ * t) * g t) (Ioi 0) := by
      have hdom : IntegrableOn (fun t : ℝ ↦ B * (t * Real.exp (-ρ * t))) (Ioi 0) := by
        have hdom2 : IntegrableOn (fun t : ℝ ↦ (2 / ρ * B) * Real.exp (-(ρ / 2) * t)) (Ioi 0) :=
          (integrableOn_exp_mul_Ioi (by linarith : -(ρ / 2) < 0) 0).const_mul (2 / ρ * B)
        refine hdom2.mono'
          (continuous_const.mul (continuous_id.mul
            (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).aestronglyMeasurable
          ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        have ht0 : 0 ≤ t := ht.le
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hB_nn (mul_nonneg ht0 (Real.exp_pos _).le))]
        have hle : (ρ / 2) * t ≤ Real.exp ((ρ / 2) * t) := by
          linarith [Real.add_one_le_exp ((ρ / 2) * t)]
        have hmul : t ≤ (2 / ρ) * Real.exp ((ρ / 2) * t) := by
          have := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ 2 / ρ)
          have heq : 2 / ρ * (ρ / 2 * t) = t := by field_simp [hρ_pos.ne']
          linarith
        calc B * (t * Real.exp (-ρ * t))
            ≤ B * (((2 / ρ) * Real.exp ((ρ / 2) * t)) * Real.exp (-ρ * t)) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hmul (Real.exp_pos _).le) hB_nn
          _ = 2 / ρ * B * (Real.exp ((ρ / 2) * t) * Real.exp (-ρ * t)) := by ring
          _ = 2 / ρ * B * Real.exp (-(ρ / 2) * t) := by rw [← Real.exp_add]; congr 2; ring
      refine hdom.mono' ?_ ?_
      · have hg_cont : ContinuousOn g (Ioi 0) := by
          intro t ht
          have hhi : IntegrableOn (fun s ↦ L (x s) (u s)) (uIcc 0 (t + 1)) := by
            rw [uIcc_of_le (by linarith [ht.out] : 0 ≤ t + 1)]
            rw [IntegrableOn, Measure.restrict_congr_set Ioc_ae_eq_Icc.symm]
            exact Integrable.of_bound (hmeas.mono_set Ioc_subset_Ioi_self) B
              (ae_restrict_of_ae_restrict_of_subset Ioc_subset_Ioi_self hbd)
          have hcp : ContinuousOn g (Icc 0 (t + 1)) :=
            (intervalIntegral.continuousOn_primitive_interval hhi).mono
              (by rw [uIcc_of_le (by linarith [ht.out] : 0 ≤ t + 1)])
          have hca : ContinuousAt g t :=
            hcp.continuousAt (Icc_mem_nhds ht (by linarith))
          exact hca.continuousWithinAt
        exact (Real.continuous_exp.comp (continuous_const.mul continuous_id)
          ).aestronglyMeasurable.mul (hg_cont.aestronglyMeasurable measurableSet_Ioi)
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        calc Real.exp (-ρ * t) * |g t|
            ≤ Real.exp (-ρ * t) * (B * t) :=
              mul_le_mul_of_nonneg_left (hg_bd t ht.le) (Real.exp_pos _).le
          _ = B * (t * Real.exp (-ρ * t)) := by ring
    refine integral_mono_ae hg_int (hrhs1.add hrhs2) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    by_cases htT : t ≤ T₀
    · have hgt : g t ≤ B * t := (le_abs_self _).trans (hg_bd t ht.le)
      have hlb : -(t * |M + ε / 2|) ≤ (M + ε / 2) * t := by
        nlinarith [neg_abs_le (M + ε / 2), ht.le]
      have hexp1 : Real.exp (-ρ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [ht.le, hρ_pos])
      simp only [Set.indicator_of_mem (show t ∈ Ioc 0 T₀ from ⟨ht, htT⟩)]
      have hdiff : Real.exp (-ρ * t) * (g t - (M + ε / 2) * t) ≤ (B + |M + ε / 2|) * T₀ := by
        calc Real.exp (-ρ * t) * (g t - (M + ε / 2) * t)
            ≤ Real.exp (-ρ * t) * ((B + |M + ε / 2|) * t) :=
              mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
          _ ≤ 1 * ((B + |M + ε / 2|) * t) :=
              mul_le_mul_of_nonneg_right hexp1
                (mul_nonneg (add_nonneg hB_nn (abs_nonneg _)) ht.le)
          _ ≤ (B + |M + ε / 2|) * T₀ := by nlinarith [hB_nn, abs_nonneg (M + ε / 2)]
      linarith
    · push Not at htT
      have havg := hT₀ t htT.le
      dsimp only [ergodicAvgCost] at havg
      have hgt : g t ≤ (M + ε / 2) * t := by
        have := mul_le_mul_of_nonneg_left havg ht.le
        have heq : t * (t⁻¹ * g t) = g t := by field_simp [ht.ne']
        linarith
      simp only [Set.indicator_of_notMem (show t ∉ Ioc 0 T₀ from fun h ↦ not_lt.mpr h.2 htT),
        add_zero]
      calc Real.exp (-ρ * t) * g t
          ≤ Real.exp (-ρ * t) * ((M + ε / 2) * t) :=
            mul_le_mul_of_nonneg_left hgt (Real.exp_pos _).le
        _ = (M + ε / 2) * (t * Real.exp (-ρ * t)) := by ring
  have hrhs_eval :
      ∫ t in Ioi (0 : ℝ), ((M + ε / 2) * (t * Real.exp (-ρ * t)) +
        (Ioc 0 T₀).indicator (fun _ ↦ (B + |M + ε / 2|) * T₀) t) =
      (M + ε / 2) * (ρ ^ 2)⁻¹ + K := by
    have hI2 : ∫ t in Ioi (0 : ℝ), (Ioc 0 T₀).indicator
        (fun _ : ℝ ↦ (B + |M + ε / 2|) * T₀) t = K := by
      rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self, setIntegral_const, smul_eq_mul,
        Measure.real, Real.volume_Ioc, sub_zero, ENNReal.toReal_ofReal hT₀_pos.le]
      ring
    rw [integral_add hrhs1 hrhs2, integral_const_mul, integral_mul_exp_neg_mul_Ioi hρ_pos, hI2]
  rw [hrhs_eval] at h1
  have hmul : ρ * (ρ * ∫ t in Ioi (0 : ℝ), Real.exp (-ρ * t) * g t) ≤
      ρ ^ 2 * ((M + ε / 2) * (ρ ^ 2)⁻¹ + K) := by
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg ρ)
    linarith
  have heq : ρ ^ 2 * ((M + ε / 2) * (ρ ^ 2)⁻¹ + K) = M + ε / 2 + ρ ^ 2 * K := by
    field_simp [hρ_pos.ne']
  linarith

/-! ### Overtaking optimality and dissipativity / turnpike inequalities -/

/-- **13.10 Overtaking optimality implies ergodic average optimality**: any overtaking-optimal
pair `(x*, u*)` achieves ergodic `limsup` average cost at most that of every admissible pair. -/
@[main_result, folklore]
theorem overtakingOptimal_implies_ergodic_optimal
    {E U : Type*} {L : E → U → ℝ} {adm : Set ((ℝ → E) × (ℝ → U))}
    {x_star : ℝ → E} {u_star : ℝ → U}
    (hov : IsOvertakingOptimal L adm x_star u_star)
    {pair : (ℝ → E) × (ℝ → U)} (hp : pair ∈ adm)
    {M : ℝ} (hM : ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ergodicAvgCost L pair.1 pair.2 T ≤ M + ε) :
    ∀ ε > 0, ∀ᶠ T : ℝ in atTop, ergodicAvgCost L x_star u_star T ≤ M + ε := by
  intro ε hε
  have h1 := hov.2 pair hp 1 one_pos
  have h2 := hM (ε / 2) (half_pos hε)
  filter_upwards [h1, h2, eventually_ge_atTop (max (2 / ε) 1)] with T hT1 hT2 hT3
  have hT_pos : 0 < T := lt_of_lt_of_le zero_lt_one ((le_max_right _ _).trans hT3)
  have hT_ge : 2 / ε ≤ T := (le_max_left _ _).trans hT3
  have hinv : T⁻¹ ≤ ε / 2 := by
    rw [inv_le_comm₀ hT_pos (half_pos hε)]
    convert hT_ge using 1
    ring
  dsimp only [ergodicAvgCost] at hT2 ⊢
  calc T⁻¹ * ∫ t in (0 : ℝ)..T, L (x_star t) (u_star t)
      ≤ T⁻¹ * ((∫ t in (0 : ℝ)..T, L (pair.1 t) (pair.2 t)) + 1) :=
        mul_le_mul_of_nonneg_left hT1 (inv_nonneg.mpr hT_pos.le)
    _ = T⁻¹ * (∫ t in (0 : ℝ)..T, L (pair.1 t) (pair.2 t)) + T⁻¹ := by ring
    _ ≤ (M + ε / 2) + ε / 2 := add_le_add hT2 hinv
    _ = M + ε := by ring

/-- **13.10 Continuous-time dissipativity and finite-measure turnpike inequality**
(`[bardi1997]`).
If a storage function `S : E → ℝ` and class-`κ` penalty `α : ℝ → ℝ` satisfy the integral
dissipation inequality `∫_0^T (L(x t, u t) - L*) dt + S(x T) - S(x 0) ≥ ∫_0^T α(‖x t - x*‖) dt`,
then for every `δ > 0` with `α(δ) > 0` the trajectory spends at most
`(∫_0^T (L - L*) + S(x T) - S(x 0)) / α(δ)` units of time outside the `δ`-ball around `x*`. -/
@[main_result, folklore]
theorem dissipative_measure_turnpike
    {E U : Type*} [NormedAddCommGroup E]
    {L : E → U → ℝ} {S : E → ℝ} {α : ℝ → ℝ}
    {x_star : E} {L_star T δ : ℝ} (hT : 0 ≤ T) (hδ : 0 ≤ δ)
    (hα_nn : ∀ r ≥ 0, 0 ≤ α r) (hα_mono : MonotoneOn α (Ici 0)) (hα_pos : 0 < α δ)
    {x : ℝ → E} {u : ℝ → U}
    (hα_int : IntegrableOn (fun t ↦ α ‖x t - x_star‖) (Ioc 0 T))
    (hmeas_set : MeasurableSet {t ∈ Ioc (0 : ℝ) T | δ ≤ ‖x t - x_star‖})
    (hdiss : ∫ t in (0 : ℝ)..T, α ‖x t - x_star‖ ≤
      (∫ t in (0 : ℝ)..T, (L (x t) (u t) - L_star)) + S (x T) - S (x 0)) :
    volume.real {t ∈ Ioc (0 : ℝ) T | δ ≤ ‖x t - x_star‖} ≤
      ((∫ t in (0 : ℝ)..T, (L (x t) (u t) - L_star)) + S (x T) - S (x 0)) / α δ := by
  let A : Set ℝ := {t ∈ Ioc (0 : ℝ) T | δ ≤ ‖x t - x_star‖}
  have hA_sub : A ⊆ Ioc 0 T := fun _ ht ↦ ht.1
  have hA_fin : volume A ≠ ⊤ := (measure_mono hA_sub).trans_lt measure_Ioc_lt_top |>.ne
  have hle : volume.real A * α δ ≤ ∫ t in (0 : ℝ)..T, α ‖x t - x_star‖ := by
    rw [intervalIntegral.integral_of_le hT]
    have h1 : volume.real A * α δ = ∫ _ in A, α δ := by
      rw [setIntegral_const, smul_eq_mul]
    have h2 : ∫ _ in A, α δ ≤ ∫ t in A, α ‖x t - x_star‖ :=
      setIntegral_mono_on (integrableOn_const (C := α δ) (hs := hA_fin))
        (hα_int.mono_set hA_sub) hmeas_set
        fun t ht ↦ hα_mono hδ (norm_nonneg _) ht.2
    have h3 : ∫ t in A, α ‖x t - x_star‖ ≤ ∫ t in Ioc 0 T, α ‖x t - x_star‖ :=
      setIntegral_mono_set hα_int
        (Eventually.of_forall fun t ↦ hα_nn _ (norm_nonneg _)) (Eventually.of_forall hA_sub)
    linarith
  exact (le_div_iff₀ hα_pos).mpr (hle.trans hdiss)

end OptimizationDynamics.OptimalControl.InfiniteHorizonCost
