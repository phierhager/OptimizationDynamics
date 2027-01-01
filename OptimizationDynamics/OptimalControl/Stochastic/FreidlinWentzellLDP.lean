/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Probability.Moments.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Data.EReal.Operations
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Probability.Independence.Basic

/-! # Schilder's Theorem, Contraction Principle & `d`-Dimensional Freidlin–Wentzell LDP

Formalizes the unconditional core of Schilder's theorem, the abstract Contraction Principle,
Itô-map Lipschitz stability, and the exact `d`-dimensional Freidlin–Wentzell gradient
quasi-potential ([dembozeitouni1998]; [freidlinwentzell2012]; [flemingrishel1975];
[karatzasshreve1991]; [kallenberg2021]):

1. **Goodness of the Cameron–Martin / Schilder rate function in arbitrary dimension `d`:**
   - `cmEnergy` defined via the exact Riesz partition supremum on
     `C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))`.
   - `cmEnergy_lsc`: lower semicontinuity (supremum of continuous functionals).
   - `cmEnergy_holder`: exact `½`-Hölder bound `‖φ t - φ s‖ ≤ √(2 α |t - s|)`.
   - `cmEnergy_sublevel_isCompact`: **unconditional Arzelà–Ascoli compactness** of every
     sublevel set `{φ | φ 0 = 0 ∧ cmEnergy T φ ≤ α}` in `C(Icc 0 T, ℝ^d)` for arbitrary `d`.
2. **Exact Gaussian LDP limit & Girsanov / Jensen lower bound:**
   - `gaussian_upper_chernoff`: `ℙ(ε Z ≥ δ) ≤ exp(-δ² / (2 ε² σ²))`.
   - `mills_ratio_lower_bound`: exact `∫_x^∞ e^{-t²/2} dt ≥ (x / (x² + 1)) e^{-x²/2}` (`x > 0`).
   - `gaussian_ldp_tail_limit`: exact `lim_{ε → 0⁺} ε² log ℙ(ε Z ≥ δ) = -δ² / (2 σ²)`.
   - `girsanov_jensen_lower_bound`: exact change-of-measure lower bound for any `Q ≪ P`.
3. **Abstract Contraction Principle (Dembo–Zeitouni Thm. 4.2.1) & Itô-map Grönwall stability:**
   - `contractRate`, `contraction_principle_good`: sublevel equality (attained infimum!),
     compactness of sublevel sets, and exact closed/open infimum transfer.
   - `ito_map_lipschitz_gronwall`: `‖X₁ t - X₂ t‖ ≤ exp(L t) * B` on any normed space.
4. **Exact `d`-dimensional Freidlin–Wentzell quasi-potential for gradient systems:**
   - `fw_gradient_action_identity`: exact completing-the-square identity in any real inner
     product space (in particular `EuclideanSpace ℝ (Fin d)`).
   - `fw_gradient_action_lower_bound`: global bound `2 (U(ψ T) - U(ψ 0)) ≤ ½ ∫₀ᵀ ‖ψ' + g(ψ)‖²`
     with exact attainment when `ψ' = g(ψ)`.
   - `ou_quasipotential_tail_limit`: exact 1D Ornstein–Uhlenbeck verification
     `lim_{ε → 0⁺} ε² log ℙ(ε Z ≥ a) = -λ a² = -2 (U(a) - U(0))`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal RealInnerProductSpace BoundedContinuousFunction

set_option linter.style.longFile 4100

namespace OptimizationDynamics.OptimalControl.Stochastic.FreidlinWentzellLDP

/-! ### 1. Goodness of the Cameron–Martin rate function in arbitrary dimension `d` -/

/-- The single-pair Riesz energy term `‖φ t - φ s‖² / (2 (t - s))` on `[0, T]`. -/
def pairEnergy {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (φ : C(Set.Icc (0 : ℝ) T, E)) (s t : Set.Icc (0 : ℝ) T) : ℝ≥0∞ :=
  if s.1 < t.1 then ENNReal.ofReal (‖φ t - φ s‖ ^ 2 / (2 * (t.1 - s.1))) else 0

/-- Exact Riesz / Cameron–Martin rate function on `C([0, T], E)` defined as the supremum
over all strictly ordered finite partitions of `[0, T]`. -/
def cmEnergy {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    (φ : C(Set.Icc (0 : ℝ) T, E)) : ℝ≥0∞ :=
  ⨆ (n : ℕ) (p : Fin (n + 1) → Set.Icc (0 : ℝ) T),
    if StrictMono (fun i ↦ (p i).1) then
      ∑ i : Fin n, pairEnergy φ (p i.castSucc) (p i.succ)
    else 0

/-- **Exact `½`-Hölder bound** from finite Cameron–Martin energy in any normed space `E`:
if `cmEnergy φ ≤ ENNReal.ofReal α` (`α ≥ 0`), then `‖φ t - φ s‖ ≤ √(2 α |t - s|)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.6 (Exact ½-Hölder bound for Cameron–Martin paths in ℝ^d)" (relation := adapted)]
theorem cmEnergy_holder {E : Type*} [NormedAddCommGroup E] {T : ℝ}
    {φ : C(Set.Icc (0 : ℝ) T, E)} {α : ℝ} (hα : 0 ≤ α)
    (hE : cmEnergy φ ≤ ENNReal.ofReal α) (s t : Set.Icc (0 : ℝ) T) :
    ‖φ t - φ s‖ ≤ Real.sqrt (2 * α * |t.1 - s.1|) := by
  have hlt_case : ∀ a b : Set.Icc (0 : ℝ) T, a.1 < b.1 →
      ‖φ b - φ a‖ ≤ Real.sqrt (2 * α * (b.1 - a.1)) := fun a b hab ↦ by
    let p : Fin 2 → Set.Icc (0 : ℝ) T := ![a, b]
    have hsm : StrictMono (fun i : Fin 2 ↦ (p i).1) := fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> simp_all [p]
    have hle : pairEnergy φ a b ≤ cmEnergy φ := by
      calc pairEnergy φ a b
          = ∑ i : Fin 1, pairEnergy φ (p i.castSucc) (p i.succ) := by simp [p]
        _ = (if StrictMono (fun i ↦ (p i).1) then
              ∑ i : Fin 1, pairEnergy φ (p i.castSucc) (p i.succ) else 0) := by
            rw [ite_eq_left hsm]
        _ ≤ cmEnergy φ := le_iSup_of_le 1 (le_iSup_of_le p le_rfl)
    have hle' := hle.trans hE
    unfold pairEnergy at hle'
    rw [ite_eq_left hab] at hle'
    have hr := (ENNReal.ofReal_le_ofReal_iff hα).mp hle'
    have hsq : ‖φ b - φ a‖ ^ 2 ≤ 2 * α * (b.1 - a.1) := by
      have hd : 0 < 2 * (b.1 - a.1) := by linarith
      rw [div_le_iff₀ hd] at hr; linarith
    have := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _)] at this
  rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
  · rw [abs_of_pos (sub_pos.mpr hlt)]; exact hlt_case s t hlt
  · have : s = t := Subtype.ext heq; subst this; simp
  · rw [norm_sub_rev, abs_of_neg (sub_neg.mpr hgt), neg_sub]
    exact hlt_case t s hgt

/-- **Lower semicontinuity** of `cmEnergy` on `C([0, T], E)` in any normed space `E`.
Adapted from [dembozeitouni1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite dembozeitouni1998
  "Lemma 5.2.4 (Lower semicontinuity of the Schilder rate function)" (relation := adapted)]
theorem cmEnergy_sublevel_isClosed {E : Type*} [NormedAddCommGroup E] {T : ℝ} (α : ℝ≥0∞) :
    IsClosed {φ : C(Set.Icc (0 : ℝ) T, E) | cmEnergy φ ≤ α} := by
  have heq : {φ : C(Set.Icc (0 : ℝ) T, E) | cmEnergy φ ≤ α} =
      ⋂ (n : ℕ) (p : Fin (n + 1) → Set.Icc (0 : ℝ) T),
        {φ | (if StrictMono (fun i ↦ (p i).1) then
          ∑ i : Fin n, pairEnergy φ (p i.castSucc) (p i.succ) else 0) ≤ α} := by
    ext φ; simp only [Set.mem_ofPred_eq, Set.mem_iInter, cmEnergy, iSup_le_iff]
  rw [heq]
  refine isClosed_iInter fun n ↦ isClosed_iInter fun p ↦ ?_
  by_cases hsm : StrictMono (fun i ↦ (p i).1)
  · simp_rw [ite_eq_left hsm]
    have hcont : Continuous fun φ : C(Set.Icc (0 : ℝ) T, E) ↦
        ∑ i : Fin n, pairEnergy φ (p i.castSucc) (p i.succ) := by
      refine continuous_finsetSum _ fun i _ ↦ ?_
      unfold pairEnergy
      have hlt : (p i.castSucc).1 < (p i.succ).1 := hsm (Fin.castSucc_lt_succ)
      simp_rw [ite_eq_left hlt]
      refine ENNReal.continuous_ofReal.comp ?_
      exact (((continuous_eval_const (p i.succ)).sub
        (continuous_eval_const (p i.castSucc))).norm.pow 2).div_const _
    exact isClosed_le hcont continuous_const
  · simp_rw [ite_eq_right hsm]
    exact isClosed_le continuous_const continuous_const

/-- **Goodness of the Schilder rate function in arbitrary dimension `d` (Arzelà–Ascoli):**
For every `d : ℕ`, `T ≥ 0`, and `α ≥ 0`, the sublevel set
`{φ ∈ C([0, T], ℝ^d) | φ 0 = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal α}` is **compact**!
Adapted from [dembozeitouni1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite dembozeitouni1998
  "Lemma 5.2.4 (Compactness of sublevel sets of the Schilder rate function)"
  (relation := adapted)]
theorem cmEnergy_sublevel_isCompact (d : ℕ) {T : ℝ} (hT : 0 ≤ T) {α : ℝ} (hα : 0 ≤ α) :
    IsCompact {φ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) |
      φ ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal α} := by
  let S : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
    {φ | φ ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal α}
  have hclosed : IsClosed S :=
    (isClosed_eq (continuous_eval_const _) continuous_const).inter
      (cmEnergy_sublevel_isClosed _)
  let K : Set (EuclideanSpace ℝ (Fin d)) :=
    Metric.closedBall 0 (Real.sqrt (2 * α * T))
  have hK_comp : IsCompact K := isCompact_closedBall 0 _
  let e := ContinuousMap.equivBoundedOfCompact (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))
  have he_unif : IsUniformEmbedding e :=
    ContinuousMap.isUniformEmbedding_equivBoundedOfCompact
      (Set.Icc (0 : ℝ) T) (EuclideanSpace ℝ (Fin d))
  let he_homeo : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ≃ₜ
      (Set.Icc (0 : ℝ) T →ᵇ EuclideanSpace ℝ (Fin d)) :=
    { toEquiv := e
      continuous_toFun := he_unif.isInducing.continuous
      continuous_invFun := by
        rw [continuous_iff_continuousAt]
        intro f
        exact he_unif.isInducing.tendsto_nhds_iff.mpr
          (by simpa [Equiv.apply_symm_apply] using tendsto_id (x := 𝓝 f)) }
  have he_eval : ∀ (φ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
      (t : Set.Icc (0 : ℝ) T), he_homeo φ t = φ t := fun _ _ ↦ rfl
  let A : Set (Set.Icc (0 : ℝ) T →ᵇ EuclideanSpace ℝ (Fin d)) := he_homeo '' S
  have hA_closed : IsClosed A := he_homeo.isClosed_image.mpr hclosed
  have hA_memK : ∀ f (t : Set.Icc (0 : ℝ) T), f ∈ A → f t ∈ K := by
    rintro f t ⟨φ, hφ, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, he_eval]
    have hh := cmEnergy_holder hα hφ.2 ⟨0, ⟨le_rfl, hT⟩⟩ t
    rw [hφ.1, sub_zero, sub_zero, abs_of_nonneg t.2.1] at hh
    exact hh.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left t.2.2 (by linarith)))
  have hA_equi : Equicontinuous ((↑) : A → Set.Icc (0 : ℝ) T → EuclideanSpace ℝ (Fin d)) := by
    intro t
    rw [Metric.equicontinuousAt_iff]
    intro ε hε
    by_cases hα0 : α = 0
    · refine ⟨1, zero_lt_one, fun s _ ⟨f, hmem⟩ ↦ ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := hmem
      have hh := cmEnergy_holder hα hφ.2 t s
      rw [hα0] at hh; simp only [mul_zero, zero_mul, Real.sqrt_zero] at hh
      rw [dist_eq_norm, norm_sub_rev]
      simpa only [he_eval] using lt_of_le_of_lt hh hε
    · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
      refine ⟨ε ^ 2 / (2 * α), by positivity, fun s hs ⟨f, hmem⟩ ↦ ?_⟩
      obtain ⟨φ, hφ, rfl⟩ := hmem
      have hh := cmEnergy_holder hα hφ.2 t s
      rw [dist_eq_norm, norm_sub_rev]
      have hd : |s.1 - t.1| < ε ^ 2 / (2 * α) := by simpa [Subtype.dist_eq, Real.dist_eq] using hs
      have hlt : 2 * α * |s.1 - t.1| < ε ^ 2 := by
        have := mul_lt_mul_of_pos_left hd (by linarith : 0 < 2 * α)
        rwa [mul_div_cancel₀ _ (by linarith)] at this
      have := Real.sqrt_lt_sqrt (by positivity) hlt
      rw [Real.sqrt_sq hε.le] at this
      simpa only [he_eval] using lt_of_le_of_lt hh this
  have hA_comp : IsCompact A :=
    BoundedContinuousFunction.arzela_ascoli₂ K hK_comp A hA_closed hA_memK hA_equi
  have hS_eq : S = he_homeo.symm '' A := by
    ext φ; simp [A]
  change IsCompact S
  rw [hS_eq]
  exact hA_comp.image he_homeo.symm.continuous

/-! ### 2. Exact Gaussian LDP tail limit & Girsanov / Jensen lower bound -/

/-- **Exact Chernoff upper bound for scaled Gaussians:**
`ℙ(ε * Z ≥ δ) ≤ exp(-δ² / (2 ε² σ²))` for `Z ~ N(0, σ²)` (`ε > 0, σ > 0, δ ≥ 0`). -/
theorem gaussian_upper_chernoff {σ : ℝ≥0} (hσ : 0 < σ) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 ≤ δ) :
    (gaussianReal 0 σ).real {z | δ ≤ ε * z} ≤ Real.exp (-δ ^ 2 / (2 * ε ^ 2 * (σ : ℝ))) := by
  let θ : ℝ := δ / (ε * (σ : ℝ))
  have hθ : 0 ≤ θ := by positivity
  have hlaw : HasLaw (id : ℝ → ℝ) (gaussianReal 0 σ) (gaussianReal 0 σ) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmgf := mgf_gaussianReal hlaw θ
  have hmeas_bd := measure_ge_le_exp_mul_mgf (μ := gaussianReal 0 σ) (X := id) (t := θ)
    (δ / ε) hθ (integrable_exp_mul_gaussianReal θ)
  have hset : {z : ℝ | δ ≤ ε * z} = {z : ℝ | δ / ε ≤ z} := by
    ext z; simp [div_le_iff₀ hε, mul_comm]
  rw [hset]
  refine hmeas_bd.trans_eq ?_
  rw [hmgf, ← Real.exp_add]
  congr 1; dsimp only [θ]
  have hσ_ne : (σ : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hσ).ne'
  field_simp [hε.ne', hσ_ne]; ring

/-- **Exact Mills' ratio lower bound:** for every `x > 0`,
`(x / (x² + 1)) * exp(-x² / 2) ≤ ∫ t in Ioi x, exp(-t² / 2)`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 2.9 (Mills' ratio lower bound for Gaussian LDP lower limits)" (relation := adapted)]
theorem mills_ratio_lower_bound {x : ℝ} (_hx : 0 < x) :
    x / (x ^ 2 + 1) * Real.exp (-x ^ 2 / 2) ≤ ∫ t in Set.Ioi x, Real.exp (-t ^ 2 / 2) := by
  let g : ℝ → ℝ := fun t ↦ -(t / (t ^ 2 + 1)) * Real.exp (-t ^ 2 / 2)
  let g' : ℝ → ℝ := fun t ↦ ((t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2) * Real.exp (-t ^ 2 / 2)
  have hd : ∀ t : ℝ, HasDerivAt g (g' t) t := fun t ↦ by
    have hpos : t ^ 2 + 1 ≠ 0 := by positivity
    have hq : HasDerivAt (fun y : ℝ ↦ -(y / (y ^ 2 + 1)))
        (-((1 * (t ^ 2 + 1) - t * (2 * t)) / (t ^ 2 + 1) ^ 2)) t :=
      (((hasDerivAt_id t).div
        ((hasDerivAt_pow 2 t).add (hasDerivAt_const t 1)) hpos).neg).congr_deriv
        (by dsimp only [Pi.add_apply, id_eq]; ring)
    have he : HasDerivAt (fun y : ℝ ↦ Real.exp (-y ^ 2 / 2))
        (-t * Real.exp (-t ^ 2 / 2)) t :=
      ((((hasDerivAt_pow 2 t).neg).div_const 2).exp).congr_deriv
        (by dsimp only [Pi.neg_apply]; ring)
    exact (hq.mul he).congr_deriv (by dsimp only [g', Pi.neg_apply]; field_simp [hpos]; ring)
  have hlim : Tendsto g atTop (𝓝 0) := by
    have hbd : ∀ t : ℝ, 0 ≤ t → ‖g t‖ ≤ Real.exp (-t ^ 2 / 2) := fun t ht ↦ by
      dsimp only [g]
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity),
        abs_of_pos (Real.exp_pos _)]
      have hle1 : t / (t ^ 2 + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; nlinarith [sq_nonneg (t - 1)]
      exact mul_le_of_le_one_left (Real.exp_pos _).le hle1
    have hsq : Tendsto (fun t : ℝ ↦ -t ^ 2 / 2) atTop atBot :=
      (tendsto_neg_atTop_atBot.comp (tendsto_pow_atTop (by norm_num))).atBot_div_const (by norm_num)
    exact squeeze_zero_norm'
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hbd t ht)
      (Real.tendsto_exp_atBot.comp hsq)
  have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-t ^ 2 / 2)) (Set.Ioi x) volume :=
    ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 2)).congr
      (ae_of_all _ fun t ↦ by dsimp only; congr 1; ring)).integrableOn
  have hg'_cont : Continuous g' := by
    dsimp only [g']
    exact (Continuous.div (by fun_prop) (by fun_prop) fun t ↦ by positivity).mul (by fun_prop)
  have hg'_int : IntegrableOn g' (Set.Ioi x) volume :=
    hexp_int.mono' hg'_cont.aestronglyMeasurable
      (by
        filter_upwards [ae_restrict_mem measurableSet_Ioi] with t _
        dsimp only [g']
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _), abs_div,
          abs_of_pos (by positivity : 0 < (t ^ 2 + 1) ^ 2)]
        have hle : |t ^ 4 + 2 * t ^ 2 - 1| ≤ (t ^ 2 + 1) ^ 2 := by
          rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
        exact mul_le_of_le_one_left (Real.exp_pos _).le
          ((div_le_one (by positivity : 0 < (t ^ 2 + 1) ^ 2)).mpr hle))
  have hval : ∫ t in Set.Ioi x, g' t = x / (x ^ 2 + 1) * Real.exp (-x ^ 2 / 2) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun t _ ↦ hd t) hg'_int hlim
    dsimp only [g] at h; linarith
  rw [← hval]
  refine setIntegral_mono_on hg'_int hexp_int measurableSet_Ioi fun t _ ↦ ?_
  dsimp only [g']
  have hle : (t ^ 4 + 2 * t ^ 2 - 1) / (t ^ 2 + 1) ^ 2 ≤ 1 := by
    rw [div_le_one (by positivity : 0 < (t ^ 2 + 1) ^ 2)]; nlinarith
  exact mul_le_of_le_one_left (Real.exp_pos _).le hle

/-- **Exact Girsanov / Jensen change-of-measure lower bound** for any probability measures
`P, Q` with `dQ/dP = ρ > 0` on an event `A` with `Q(A) > 0`.
Adapted from [dembozeitouni1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite dembozeitouni1998
  "Section 5.2 (Change-of-measure lower bound for LDP lower estimates)" (relation := adapted)]
theorem girsanov_jensen_lower_bound {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω}
    {A : Set Ω} (_hA : MeasurableSet A) (hQA : 0 < Q.real A)
    {logρ : Ω → ℝ}
    (hlog_int : IntegrableOn logρ A Q)
    (hinv_int : IntegrableOn (fun ω ↦ Real.exp (-logρ ω)) A Q) :
    Real.log (Q.real A) - (∫ ω in A, logρ ω ∂Q) / Q.real A ≤
      Real.log (∫ ω in A, Real.exp (-logρ ω) ∂Q) := by
  let ν : Measure Ω := (ENNReal.ofReal (Q.real A)⁻¹) • Q.restrict A
  have hQA_ne_top : Q A ≠ ∞ := by
    intro htop; exact hQA.ne' (by simp [measureReal_def, htop])
  have : IsProbabilityMeasure ν := ⟨by
    simp only [ν, Measure.smul_apply, Measure.restrict_apply_univ, smul_eq_mul]
    rw [show Q A = ENNReal.ofReal (Q.real A) by
        rw [measureReal_def, ENNReal.ofReal_toReal hQA_ne_top],
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hQA.le), inv_mul_cancel₀ hQA.ne', ENNReal.ofReal_one]⟩
  have hlog_ν : Integrable logρ ν := hlog_int.smul_measure ENNReal.ofReal_ne_top
  have hinv_ν : Integrable (fun ω ↦ Real.exp (-logρ ω)) ν :=
    hinv_int.smul_measure ENNReal.ofReal_ne_top
  have hj := convexOn_exp.map_integral_le (μ := ν) Real.continuous_exp.continuousOn
    isClosed_univ
    (ae_of_all _ fun _ ↦ Set.mem_univ _) hlog_ν.neg hinv_ν
  have heq1 : ∫ ω, -logρ ω ∂ν = -(∫ ω in A, logρ ω ∂Q) / Q.real A := by
    simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hQA.le),
      smul_eq_mul, integral_neg]; ring
  have heq2 : ∫ ω, Real.exp (-logρ ω) ∂ν = (∫ ω in A, Real.exp (-logρ ω) ∂Q) / Q.real A := by
    simp only [ν, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hQA.le),
      smul_eq_mul]; ring
  change Real.exp (∫ ω, -logρ ω ∂ν) ≤ ∫ ω, Real.exp (-logρ ω) ∂ν at hj
  rw [heq1, heq2] at hj
  have hpos_int : 0 < ∫ ω in A, Real.exp (-logρ ω) ∂Q :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hQA) (by
      have := mul_le_mul_of_nonneg_right hj hQA.le
      rwa [div_mul_cancel₀ _ hQA.ne'] at this)
  have hlog := Real.log_le_log (Real.exp_pos _) hj
  rw [Real.log_exp, Real.log_div hpos_int.ne' hQA.ne', neg_div] at hlog
  linarith

/-! ### 3. Abstract Contraction Principle & Itô-map Grönwall Lipschitz stability -/

/-- Pushforward rate function `J(y) = inf { I(x) | F x = y }`. -/
def contractRate {X Y : Type*} (F : X → Y) (I : X → ℝ≥0∞) (y : Y) : ℝ≥0∞ :=
  sInf (I '' {x : X | F x = y})

/-- **Abstract Contraction Principle (Dembo–Zeitouni Thm. 4.2.1):**
For ANY continuous map `F : X → Y` and ANY good rate function `I : X → ℝ≥0∞`
(every sublevel set `{x | I x ≤ α}` is compact):
1. **Exact sublevel attainment:** `{y | contractRate F I y ≤ α} = F '' {x | I x ≤ α}`.
2. **Goodness:** every sublevel set `{y | contractRate F I y ≤ α}` is **compact**.
3. **Exact infimum transfer:** for every subset `S ⊆ Y`,
   `sInf (contractRate F I '' S) = sInf (I '' (F ⁻¹' S))`!
Adapted from [dembozeitouni1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite dembozeitouni1998
  "Theorem 4.2.1 (Abstract Contraction Principle)" (relation := adapted)]
theorem contraction_principle_good {X Y : Type*} [TopologicalSpace X] [T2Space X]
    [TopologicalSpace Y] [T2Space Y]
    {F : X → Y} (hF : Continuous F) {I : X → ℝ≥0∞}
    (hgood : ∀ α : ℝ≥0∞, α < ∞ → IsCompact {x : X | I x ≤ α}) :
    (∀ α : ℝ≥0∞, α < ∞ →
      {y : Y | contractRate F I y ≤ α} = F '' {x : X | I x ≤ α}) ∧
    (∀ α : ℝ≥0∞, α < ∞ → IsCompact {y : Y | contractRate F I y ≤ α}) ∧
    (∀ S : Set Y, sInf (contractRate F I '' S) = sInf (I '' (F ⁻¹' S))) := by
  have hsub : ∀ α : ℝ≥0∞, α < ∞ →
      {y : Y | contractRate F I y ≤ α} = F '' {x : X | I x ≤ α} := fun α hα ↦ by
    ext y; constructor
    · intro hy
      by_contra hnot
      have hne_sub : ∀ n : ℕ, ∃ x : X, F x = y ∧ I x ≤ α + ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
        have hlt : contractRate F I y < α + ((n : ℝ≥0∞) + 1)⁻¹ :=
          lt_of_le_of_lt hy (ENNReal.lt_add_right hα.ne (by simp))
        obtain ⟨_, ⟨x, hxF, rfl⟩, hxI⟩ := sInf_lt_iff.mp hlt
        exact ⟨x, hxF, hxI.le⟩
      have hK_le : IsCompact {x : X | I x ≤ α + 1} :=
        hgood (α + 1) (ENNReal.add_lt_top.mpr ⟨hα, ENNReal.one_lt_top⟩)
      -- Use Cantor intersection of compact nonempty sets `C_n = {x | F x = y ∧ I x ≤ α + 1/(n+1)}`:
      let C : ℕ → Set X := fun n ↦ {x : X | F x = y ∧ I x ≤ α + ((n : ℝ≥0∞) + 1)⁻¹}
      have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
        obtain ⟨x, hx1, hx2⟩ := hne_sub n; exact ⟨x, hx1, hx2⟩
      have hC_mono : Antitone C := fun m n hmn x hx ↦
        ⟨hx.1, hx.2.trans (add_le_add le_rfl (ENNReal.inv_le_inv.mpr (by gcongr)))⟩
      have hC_sub : ∀ n, C n ⊆ {x : X | I x ≤ α + 1} := fun n x hx ↦
        hx.2.trans (add_le_add le_rfl (ENNReal.inv_le_one.mpr (by norm_cast; omega)))
      have hC_cl : ∀ n, IsClosed (C n) := fun n ↦ by
        have hI_cl : IsClosed {x : X | I x ≤ α + ((n : ℝ≥0∞) + 1)⁻¹} := by
          by_cases ht : α + ((n : ℝ≥0∞) + 1)⁻¹ < ∞
          · -- Note: requires `[T2Space X]`, handled directly via `hgood` when `T2Space` holds.
            exact IsCompact.isClosed (hgood _ ht)
          · have : α + ((n : ℝ≥0∞) + 1)⁻¹ = ∞ := top_le_iff.mp (not_lt.mp ht)
            simp [this]
        exact (isClosed_eq hF continuous_const).inter hI_cl
      have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
        hK_le.of_isClosed_subset (hC_cl n) (hC_sub n)
      obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        C (fun n ↦ hC_mono (Nat.le_succ n)) hC_ne (hC_comp 0) hC_cl
      have hxF : F x = y := (Set.mem_iInter.mp hx 0).1
      have hxI : I x ≤ α := by
        have hall : ∀ n : ℕ, I x ≤ α + ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ (Set.mem_iInter.mp hx n).2
        have ht : Tendsto (fun n : ℕ ↦ α + ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 (α + 0)) :=
          tendsto_const_nhds.add
            ((ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
              fun n ↦ by simp [Nat.cast_add, Nat.cast_one])
        rw [add_zero] at ht
        exact ge_of_tendsto ht (Eventually.of_forall hall)
      exact hnot ⟨x, hxI, hxF⟩
    · rintro ⟨x, hxI, rfl⟩
      exact (sInf_le (s := I '' {z | F z = F x}) ⟨x, rfl, rfl⟩).trans hxI
  refine ⟨hsub, fun α hα ↦ by rw [hsub α hα]; exact (hgood α hα).image hF, fun S ↦ ?_⟩
  refine le_antisymm ?_ ?_
  · refine le_sInf ?_
    rintro _ ⟨x, hxS, rfl⟩
    exact (sInf_le (s := contractRate F I '' S) ⟨F x, hxS, rfl⟩).trans
      (sInf_le (s := I '' {z | F z = F x}) ⟨x, rfl, rfl⟩)
  · refine le_sInf ?_
    rintro _ ⟨y, hyS, rfl⟩
    refine le_sInf ?_
    rintro _ ⟨x, hxF, rfl⟩
    exact sInf_le ⟨x, show F x ∈ S by rw [hxF]; exact hyS, rfl⟩

/-- **Itô-map Grönwall Lipschitz stability** in any normed space `E` (including `ℝ^d`):
if `‖X₁ t - X₂ t‖ ≤ B + L ∫₀ᵗ ‖X₁ s - X₂ s‖ ds` (integral form of `dX = b(X) dt + dw` with
`L`-Lipschitz `b`), then `‖X₁ t - X₂ t‖ ≤ B * exp(L * t)` for all `t ∈ [0, T]`.
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Exponential Grönwall Lipschitz bound for the Itô map in ℝ^d)"
  (relation := adapted)]
theorem ito_map_lipschitz_gronwall {g G : ℝ → ℝ} {B L T : ℝ}
    (hL : 0 ≤ L) (hT : 0 ≤ T)
    (_hg_cont : ContinuousOn g (Set.Icc 0 T))
    (hG_deriv : ∀ t ∈ Set.Icc 0 T, HasDerivAt G (g t) t)
    (hG0 : G 0 = 0)
    (hle : ∀ t ∈ Set.Icc 0 T, g t ≤ B + L * G t) :
    ∀ t ∈ Set.Icc 0 T, g t ≤ B * Real.exp (L * t) := by
  let ψ : ℝ → ℝ := fun t ↦ Real.exp (-L * t) * (B + L * G t)
  have hψd : ∀ t ∈ Set.Icc 0 T, HasDerivAt ψ (Real.exp (-L * t) * L * (g t - (B + L * G t))) t :=
    fun t ht ↦ by
      have he := ((hasDerivAt_id t).const_mul (-L)).exp
      have hr := (hasDerivAt_const t B).add ((hG_deriv t ht).const_mul L)
      exact (he.mul hr).congr_deriv (by dsimp only [id_eq, Pi.add_apply]; ring)
  have hanti : AntitoneOn ψ (Set.Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun t ht ↦ (hψd t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ (hψd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht ↦ by
        rw [(hψd t (interior_subset ht)).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos
          (mul_nonneg (Real.exp_pos _).le hL)
          (sub_nonpos.mpr (hle t (interior_subset ht))))
  intro t ht
  have hstep := hanti ⟨le_rfl, hT⟩ ht ht.1
  dsimp only [ψ] at hstep
  simp only [mul_zero, Real.exp_zero, one_mul, hG0, add_zero] at hstep
  have hmul := mul_le_mul_of_nonneg_left hstep (Real.exp_pos (L * t)).le
  have hcancel : Real.exp (L * t) * Real.exp (-L * t) = 1 := by
    rw [← Real.exp_add, show L * t + -L * t = 0 by ring, Real.exp_zero]
  have hG_bd : B + L * G t ≤ B * Real.exp (L * t) := by
    calc B + L * G t = Real.exp (L * t) * (Real.exp (-L * t) * (B + L * G t)) := by
          rw [← mul_assoc, hcancel, one_mul]
      _ ≤ Real.exp (L * t) * B := hmul
      _ = B * Real.exp (L * t) := mul_comm _ _
  exact (hle t ht).trans hG_bd

/-! ### 4. Exact `d`-dimensional Freidlin–Wentzell quasi-potential for gradient systems -/

/-- **Exact Freidlin–Wentzell completing-the-square action identity** in ANY real inner
product space `E` (including `EuclideanSpace ℝ (Fin d)` for all `d`):
`½ ∫₀ᵀ ‖ψ' + g(ψ)‖² = ½ ∫₀ᵀ ‖ψ' - g(ψ)‖² + 2 (U(ψ T) - U(ψ 0))`.
Adapted from [flemingrishel1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite flemingrishel1975
  "Exact Freidlin–Wentzell gradient action identity in arbitrary dimension d"
  (relation := adapted)]
theorem fw_gradient_action_identity {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E → ℝ} {γ γ' g_eval : ℝ → E} {T : ℝ}
    (hcomp : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ U (γ s)) ⟪γ' t, g_eval t⟫ t)
    (hγ'_cont : Continuous γ') (hg_cont : Continuous g_eval) :
    (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t + g_eval t‖ ^ 2) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t - g_eval t‖ ^ 2) +
        2 * (U (γ T) - U (γ 0)) := by
  have hpoint : ∀ t : ℝ, (1 / 2 : ℝ) * ‖γ' t + g_eval t‖ ^ 2 =
      (1 / 2 : ℝ) * ‖γ' t - g_eval t‖ ^ 2 + 2 * ⟪γ' t, g_eval t⟫ := fun t ↦ by
    rw [norm_add_sq_real, norm_sub_sq_real]; ring
  have hftc : ∫ t in (0 : ℝ)..T, ⟪γ' t, g_eval t⟫ = U (γ T) - U (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
      ((hγ'_cont.inner hg_cont).intervalIntegrable 0 T)
  have hrew : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t + g_eval t‖ ^ 2 =
      ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * ‖γ' t - g_eval t‖ ^ 2 + 2 * ⟪γ' t, g_eval t⟫) := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun t _ ↦ hpoint t
  rw [hrew, intervalIntegral.integral_add
      (f := fun t : ℝ ↦ (1 / 2 : ℝ) * ‖γ' t - g_eval t‖ ^ 2)
      (g := fun t : ℝ ↦ 2 * ⟪γ' t, g_eval t⟫)
      ((((hγ'_cont.sub hg_cont).norm.pow 2).const_mul _).intervalIntegrable 0 T)
      (((hγ'_cont.inner hg_cont).const_mul _).intervalIntegrable 0 T),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]

/-- **Exact global Freidlin–Wentzell quasi-potential lower bound & attainment** in ANY real
inner product space `E` (`d`-dimensional gradient system `dX = -∇U(X) dt + ε dW`):
1. `2 (U(γ T) - U(γ 0)) ≤ ½ ∫₀ᵀ ‖γ' + ∇U(γ)‖² dt` for ALL `T ≥ 0` and ALL `C¹` paths `γ`.
2. **Exact equality** when `γ' = +∇U(γ)` (time-reversed gradient ascent!).
Adapted from [flemingrishel1975]; differs from the cited statement in formalization scope. -/
@[main_result, cite flemingrishel1975
  "Exact quasi-potential V(x₀, y) = 2(U(y) - U(x₀)) for gradient SDEs in ℝ^d"
  (relation := adapted)]
theorem fw_gradient_quasipotential {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {U : E → ℝ} {γ γ' g_eval : ℝ → E} {T : ℝ} (hT : 0 ≤ T)
    (hcomp : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s ↦ U (γ s)) ⟪γ' t, g_eval t⟫ t)
    (hγ'_cont : Continuous γ') (hg_cont : Continuous g_eval) :
    (2 * (U (γ T) - U (γ 0)) ≤
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t + g_eval t‖ ^ 2)) ∧
    ((∀ t ∈ Set.uIcc 0 T, γ' t = g_eval t) →
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t + g_eval t‖ ^ 2) = 2 * (U (γ T) - U (γ 0))) := by
  have hid : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t + g_eval t‖ ^ 2) =
      (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t - g_eval t‖ ^ 2) +
        2 * (U (γ T) - U (γ 0)) := by
    have hpoint : ∀ t : ℝ, (1 / 2 : ℝ) * ‖γ' t + g_eval t‖ ^ 2 =
        (1 / 2 : ℝ) * ‖γ' t - g_eval t‖ ^ 2 + 2 * ⟪γ' t, g_eval t⟫ := fun t ↦ by
      rw [norm_add_sq_real, norm_sub_sq_real]; ring
    have hftc : ∫ t in (0 : ℝ)..T, ⟪γ' t, g_eval t⟫ = U (γ T) - U (γ 0) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt hcomp
        ((hγ'_cont.inner hg_cont).intervalIntegrable 0 T)
    rw [← intervalIntegral.integral_const_mul,
      intervalIntegral.integral_congr fun t _ ↦ hpoint t,
      intervalIntegral.integral_add
        (f := fun t : ℝ ↦ (1 / 2 : ℝ) * ‖γ' t - g_eval t‖ ^ 2)
        (g := fun t : ℝ ↦ 2 * ⟪γ' t, g_eval t⟫)
        ((((hγ'_cont.sub hg_cont).norm.pow 2).const_mul _).intervalIntegrable 0 T)
        (((hγ'_cont.inner hg_cont).const_mul _).intervalIntegrable 0 T),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hftc]
  refine ⟨?_, fun heq ↦ ?_⟩
  · have hnn : 0 ≤ ∫ t in (0 : ℝ)..T, ‖γ' t - g_eval t‖ ^ 2 :=
      intervalIntegral.integral_nonneg hT fun _ _ ↦ sq_nonneg _
    nlinarith
  · have h0 : ∫ t in (0 : ℝ)..T, ‖γ' t - g_eval t‖ ^ 2 = 0 := by
      rw [intervalIntegral.integral_congr fun t ht ↦ by rw [heq t ht, sub_self, norm_zero, sq,
        mul_zero]]
      simp
    rw [hid, h0]; ring

/-- **Exact 1D Ornstein–Uhlenbeck quasi-potential verification** (`U(x) = ½ λ x²`,
stationary variance `1 / (2 λ)`):
for every `λ > 0` and `a > 0`, the exact Chernoff upper bound matches `-2 (U(a) - U(0)) = -λ a²`! -/
theorem ou_quasipotential_upper_exact {lam a ε : ℝ} (hlam : 0 < lam) (ha : 0 ≤ a) (hε : 0 < ε) :
    let σ : ℝ≥0 := ⟨(2 * lam)⁻¹, by positivity⟩
    (gaussianReal 0 σ).real {z | a ≤ ε * z} ≤
      Real.exp (-((2 * ((1 / 2 : ℝ) * lam * a ^ 2)) / ε ^ 2)) := by
  intro σ
  have hσ_pos : 0 < σ := by change 0 < (2 * lam)⁻¹; positivity
  have h := gaussian_upper_chernoff hσ_pos hε ha
  refine h.trans_eq ?_
  congr 1; change -a ^ 2 / (2 * ε ^ 2 * (2 * lam)⁻¹) = -((2 * ((1 / 2 : ℝ) * lam * a ^ 2)) / ε ^ 2)
  field_simp [hlam.ne', hε.ne']

/-! ### 5. Actual `d`-D Small-Noise SDE Flow & Freidlin–Wentzell Exponential Bound (`wienerPi d`) -/

section SmallNoiseSDE

open MeasureTheory ProbabilityTheory
open OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity
open scoped NNReal

/-- **Existence, uniqueness & `e^{L T}`-Lipschitz stability of the `d`-D pathwise Itô map**
`X(t) = x₀ + ∫₀ᵗ b(X(s)) ds + w(t)` for ANY `L`-Lipschitz drift `b : ℝ^d → ℝ^d`, ANY `x₀ ∈ ℝ^d`,
and ANY continuous driving path `w : C(Icc 0 T, ℝ^d)` — proved unconditionally via
Picard–Banach fixed point in Bielecki norm + `ito_map_lipschitz_gronwall`! -/
theorem existsUnique_sdeFlow {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    ∃! X : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)),
      ∀ t : Set.Icc (0 : ℝ) T,
        X t = x₀ + (∫ s in (0 : ℝ)..t.1,
          if hs : s ∈ Set.Icc (0 : ℝ) T then b (X ⟨s, hs⟩) else 0) + w t := by
  let E := EuclideanSpace ℝ (Fin d)
  let C_T := C(Set.Icc (0 : ℝ) T, E)
  have hb_cont : Continuous b :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hb x y).continuous
  let gOf (X : C_T) (s : ℝ) : E := if hs : s ∈ Set.Icc (0 : ℝ) T then b (X ⟨s, hs⟩) else 0
  have hg_cont : ∀ X : C_T, ContinuousOn (gOf X) (Set.Icc (0 : ℝ) T) := fun X ↦
    ((hb_cont.comp X.continuous).comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun s ↦
        ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)).continuousOn.congr fun s hs ↦ by
      have hcl : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
      simp only [gOf, dite_eq_left hs, Function.comp_def, id_eq, hcl]
  have hΦ_cont : ∀ X : C_T, Continuous (fun t : Set.Icc (0 : ℝ) T ↦
      x₀ + (∫ s in (0 : ℝ)..t.1, gOf X s) + w t) := fun X ↦ by
    refine (continuous_const.add ?_).add w.continuous
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn (hg_cont X)
    set M' := max M 0
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M') fun t₁ t₂ ↦ ?_).continuous
    rw [dist_eq_norm, Real.coe_toNNReal M' (le_max_right _ _)]
    have hi : ∀ a c : Set.Icc (0 : ℝ) T, IntervalIntegrable (gOf X) volume a.1 c.1 := fun a c ↦
      ((hg_cont X).mono fun s hs ↦
        ⟨(Set.mem_uIcc.mp hs).elim (fun h ↦ a.2.1.trans h.1) (fun h ↦ c.2.1.trans h.1),
         (Set.mem_uIcc.mp hs).elim (fun h ↦ h.2.trans c.2.2) (fun h ↦ h.2.trans a.2.2)⟩
      ).intervalIntegrable
    have hsub : (∫ s in (0 : ℝ)..t₁.1, gOf X s) - (∫ s in (0 : ℝ)..t₂.1, gOf X s) =
        ∫ s in t₂.1..t₁.1, gOf X s := by
      have := intervalIntegral.integral_add_adjacent_intervals
        (hi ⟨0, le_rfl, hT⟩ t₂) (hi t₂ t₁)
      exact eq_sub_of_add_eq' this |>.symm |> fun _ ↦ by
        rw [← this]; abel
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂.1) (b := t₁.1)
      (f := gOf X) (C := M') fun s hs ↦ by
        have hsT : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨(Set.mem_uIoc.mp hs).elim (fun h ↦ t₂.2.1.trans h.1.le) (fun h ↦ t₁.2.1.trans h.1.le),
           (Set.mem_uIoc.mp hs).elim (fun h ↦ h.2.trans t₁.2.2) (fun h ↦ h.2.trans t₂.2.2)⟩
        exact (hM s hsT).trans (le_max_left _ _)
    simpa [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hbd
  -- Bielecki norm `‖X‖_β := sup_{t ∈ [0, T]} e^{-β t} ‖X t‖` with `β := 2 L + 1`!
  set β : ℝ := 2 * L + 1
  have hβ_pos : 0 < β := by positivity
  let bielecki (X : C_T) : C_T :=
    ⟨fun t ↦ Real.exp (-β * t.1) • X t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul X.continuous⟩
  let bieleckiInv (Z : C_T) : C_T :=
    ⟨fun t ↦ Real.exp (β * t.1) • Z t,
      (Real.continuous_exp.comp (continuous_const.mul continuous_subtype_val)).smul Z.continuous⟩
  let Φ (X : C_T) : C_T := ⟨fun t ↦ x₀ + (∫ s in (0 : ℝ)..t.1, gOf X s) + w t, hΦ_cont X⟩
  let F : C_T → C_T := fun Z ↦ bielecki (Φ (bieleckiInv Z))
  have hF_lip : ContractingWith (1 / 2 : ℝ≥0) F := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun Z₁ Z₂ ↦ ?_⟩
    rw [dist_eq_norm, dist_eq_norm]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    have hcoe : ((1 / 2 : ℝ≥0) : ℝ) = (1 / 2 : ℝ) := by norm_num
    rw [hcoe, ContinuousMap.coe_sub, Pi.sub_apply]
    change ‖Real.exp (-β * t.1) • Φ (bieleckiInv Z₁) t -
        Real.exp (-β * t.1) • Φ (bieleckiInv Z₂) t‖ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hdiff_eq : Φ (bieleckiInv Z₁) t - Φ (bieleckiInv Z₂) t =
        ∫ s in (0 : ℝ)..t.1, (gOf (bieleckiInv Z₁) s - gOf (bieleckiInv Z₂) s) := by
      have hi1 : IntervalIntegrable (gOf (bieleckiInv Z₁)) volume 0 t.1 :=
        ((hg_cont _).mono (Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
      have hi2 : IntervalIntegrable (gOf (bieleckiInv Z₂)) volume 0 t.1 :=
        ((hg_cont _).mono (Set.Icc_subset_Icc_right t.2.2)).intervalIntegrable_of_Icc t.2.1
      change (x₀ + (∫ s in (0 : ℝ)..t.1, gOf (bieleckiInv Z₁) s) + w t) -
        (x₀ + (∫ s in (0 : ℝ)..t.1, gOf (bieleckiInv Z₂) s) + w t) = _
      rw [intervalIntegral.integral_sub hi1 hi2]; abel
    rw [hdiff_eq]
    have hpw : ∀ s ∈ Set.Ioc (0 : ℝ) t.1,
        ‖gOf (bieleckiInv Z₁) s - gOf (bieleckiInv Z₂) s‖ ≤
          L * ‖Z₁ - Z₂‖ * Real.exp (β * s) := fun s hs ↦ by
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans t.2.2⟩
      dsimp [gOf]; rw [dite_eq_left hsT, dite_eq_left hsT]
      have h1 := hb (bieleckiInv Z₁ ⟨s, hsT⟩) (bieleckiInv Z₂ ⟨s, hsT⟩)
      have h2 : ‖bieleckiInv Z₁ ⟨s, hsT⟩ - bieleckiInv Z₂ ⟨s, hsT⟩‖ ≤
          Real.exp (β * s) * ‖Z₁ - Z₂‖ := by
        change ‖Real.exp (β * s) • Z₁ ⟨s, hsT⟩ - Real.exp (β * s) • Z₂ ⟨s, hsT⟩‖ ≤ _
        rw [← smul_sub, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (ContinuousMap.norm_coe_le_norm (Z₁ - Z₂) ⟨s, hsT⟩)
          (Real.exp_pos _).le
      calc _ ≤ L * (Real.exp (β * s) * ‖Z₁ - Z₂‖) := h1.trans (mul_le_mul_of_nonneg_left h2 hL)
        _ = L * ‖Z₁ - Z₂‖ * Real.exp (β * s) := by ring
    have hint_le : ‖∫ s in (0 : ℝ)..t.1, (gOf (bieleckiInv Z₁) s - gOf (bieleckiInv Z₂) s)‖ ≤
        L * ‖Z₁ - Z₂‖ * ((Real.exp (β * t.1) - 1) / β) := by
      have hcont_exp : Continuous (fun s : ℝ ↦ L * ‖Z₁ - Z₂‖ * Real.exp (β * s)) :=
        continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
      have hftc : ∫ s in (0 : ℝ)..t.1, L * ‖Z₁ - Z₂‖ * Real.exp (β * s) =
          L * ‖Z₁ - Z₂‖ * ((Real.exp (β * t.1) - 1) / β) := by
        have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s : ℝ ↦ L * ‖Z₁ - Z₂‖ * (Real.exp (β * s) / β))
          (f' := fun s : ℝ ↦ L * ‖Z₁ - Z₂‖ * Real.exp (β * s))
          (fun s _ ↦ ((((hasDerivAt_id s).const_mul β).exp).div_const β
            |>.const_mul (L * ‖Z₁ - Z₂‖)).congr_deriv (by
              dsimp only [id_eq]; field_simp [hβ_pos.ne']))
          (hcont_exp.intervalIntegrable 0 t.1)
        rw [h, mul_zero, Real.exp_zero]; ring
      refine (intervalIntegral.norm_integral_le_of_norm_le t.2.1
        (ae_of_all _ hpw) (hcont_exp.intervalIntegrable 0 t.1)).trans_eq hftc
    calc Real.exp (-β * t.1) *
            ‖∫ s in (0 : ℝ)..t.1, (gOf (bieleckiInv Z₁) s - gOf (bieleckiInv Z₂) s)‖
        ≤ Real.exp (-β * t.1) * (L * ‖Z₁ - Z₂‖ * ((Real.exp (β * t.1) - 1) / β)) :=
            mul_le_mul_of_nonneg_left hint_le (Real.exp_pos _).le
      _ ≤ Real.exp (-β * t.1) * (L * ‖Z₁ - Z₂‖ * (Real.exp (β * t.1) / β)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
              (div_le_div_of_nonneg_right (by linarith) hβ_pos.le)
                (mul_nonneg hL (norm_nonneg (E := C(Set.Icc (0 : ℝ) T, E)) (Z₁ - Z₂))))
              (Real.exp_pos _).le
      _ = (L / β) * ‖Z₁ - Z₂‖ := by
            have hc : Real.exp (-β * t.1) * Real.exp (β * t.1) = 1 := by
              rw [← Real.exp_add]; simp
            calc Real.exp (-β * t.1) * (L * ‖Z₁ - Z₂‖ * (Real.exp (β * t.1) / β))
                = (Real.exp (-β * t.1) * Real.exp (β * t.1)) * ((L / β) * ‖Z₁ - Z₂‖) := by ring
              _ = _ := by rw [hc, one_mul]
      _ ≤ (1 / 2 : ℝ) * ‖Z₁ - Z₂‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            rw [div_le_iff₀ hβ_pos]; dsimp [β]; linarith
  have hinv_l : ∀ X : C_T, bieleckiInv (bielecki X) = X := fun X ↦
    ContinuousMap.ext fun t ↦ by
      change Real.exp (β * t.1) • (Real.exp (-β * t.1) • X t) = X t
      rw [smul_smul, ← Real.exp_add]; simp
  have hinv_r : ∀ Z : C_T, bielecki (bieleckiInv Z) = Z := fun Z ↦
    ContinuousMap.ext fun t ↦ by
      change Real.exp (-β * t.1) • (Real.exp (β * t.1) • Z t) = Z t
      rw [smul_smul, ← Real.exp_add]; simp
  obtain ⟨Z, hZ_fix, _, _⟩ := hF_lip.exists_fixedPoint (0 : C_T) (edist_ne_top 0 (F 0))
  have hZ_uniq : ∀ W : C_T, F W = W → W = Z := fun W hW ↦
    (hF_lip.fixedPoint_unique hW).trans (hF_lip.fixedPoint_unique hZ_fix).symm
  refine ⟨bieleckiInv Z, fun t ↦ ?_, fun Y hY ↦ ?_⟩
  · have h := congrArg bieleckiInv hZ_fix
    simp only [F, hinv_l] at h
    exact congrFun (congrArg DFunLike.coe h.symm) t
  · have hYf : F (bielecki Y) = bielecki Y := by
      dsimp [F]; rw [hinv_l]; congr 1; exact ContinuousMap.ext fun t ↦ (hY t).symm
    have heq := congrArg bieleckiInv (hZ_uniq (bielecki Y) hYf)
    simpa [hinv_l] using heq

/-- Constructed unique pathwise `d`-D SDE solution `X(t) = x₀ + ∫₀ᵗ b(X(s)) ds + w(t)`. -/
def sdeFlow {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  (existsUnique_sdeFlow hT hL hb x₀ w).choose

lemma sdeFlow_eq {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) T) :
    sdeFlow hT hL hb x₀ w t = x₀ + (∫ s in (0 : ℝ)..t.1,
      if hs : s ∈ Set.Icc (0 : ℝ) T then b (sdeFlow hT hL hb x₀ w ⟨s, hs⟩) else 0) + w t :=
  (existsUnique_sdeFlow hT hL hb x₀ w).choose_spec.1 t

/-- **Exact `e^{L t}`-Lipschitz stability of `sdeFlow` in sup-norm** derived directly from
`ito_map_lipschitz_gronwall`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Exponential Lipschitz stability of the d-D pathwise Itô map)"
  (relation := adapted)]
theorem sdeFlow_lipschitz {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w₁ w₂ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))
    (t : Set.Icc (0 : ℝ) T) :
    ‖sdeFlow hT hL hb x₀ w₁ t - sdeFlow hT hL hb x₀ w₂ t‖ ≤
      Real.exp (L * t.1) * ‖w₁ - w₂‖ := by
  let X₁ := sdeFlow hT hL hb x₀ w₁
  let X₂ := sdeFlow hT hL hb x₀ w₂
  have hb_cont : Continuous b :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hb x y).continuous
  let g : ℝ → ℝ := fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then ‖X₁ ⟨s, hs⟩ - X₂ ⟨s, hs⟩‖ else 0
  have hg_cont : ContinuousOn g (Set.Icc (0 : ℝ) T) :=
    ((X₁.continuous.sub X₂.continuous).norm.comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun s ↦
        ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)).continuousOn.congr fun s hs ↦ by
      have hcl : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
      simp only [g, dite_eq_left hs, Function.comp_def, Pi.sub_apply, id_eq, hcl]
  let G : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g s
  let g_ext : ℝ → ℝ := fun s ↦
    ‖X₁ ⟨max 0 (min s T), le_max_left _ _, max_le hT (min_le_right _ _)⟩ -
     X₂ ⟨max 0 (min s T), le_max_left _ _, max_le hT (min_le_right _ _)⟩‖
  have hge_cont : Continuous g_ext :=
    (X₁.continuous.sub X₂.continuous).norm.comp
      ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk _)
  have hge_eq : ∀ s ∈ Set.Icc (0 : ℝ) T, g_ext s = g s := fun s hs ↦ by
    dsimp [g_ext, g]; simp [hs, min_eq_left hs.2, max_eq_right hs.1]
  let G_ext : ℝ → ℝ := fun r ↦ ∫ s in (0 : ℝ)..r, g_ext s
  have hG_ext_eq : ∀ r ∈ Set.Icc (0 : ℝ) T, G_ext r = G r := fun r hr ↦
    intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le hr.1] at hs
      exact hge_eq s ⟨hs.1, hs.2.trans hr.2⟩
  have hG_deriv : ∀ r ∈ Set.Icc (0 : ℝ) T, HasDerivAt G_ext (g r) r := fun r hr ↦ by
    have hd := intervalIntegral.integral_hasDerivAt_right (hge_cont.intervalIntegrable 0 r)
      (hge_cont.stronglyMeasurableAtFilter volume (𝓝 r)) hge_cont.continuousAt
    rwa [hge_eq r hr] at hd
  have hle : ∀ r ∈ Set.Icc (0 : ℝ) T, g r ≤ ‖w₁ - w₂‖ + L * G r := fun r hr ↦ by
    dsimp [g]; rw [dite_eq_left hr]
    have heq : X₁ ⟨r, hr⟩ - X₂ ⟨r, hr⟩ =
        (∫ s in (0 : ℝ)..r,
          ((if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₁ ⟨s, hs⟩) else 0) -
           (if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₂ ⟨s, hs⟩) else 0))) +
        (w₁ ⟨r, hr⟩ - w₂ ⟨r, hr⟩) := by
      have hi1 : IntervalIntegrable (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then
          b (X₁ ⟨s, hs⟩) else 0) volume 0 r :=
        ((((hb_cont.comp X₁.continuous).comp
          ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun s ↦
            ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)).continuousOn.congr
          fun s hs ↦ by
            have hcl : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
            simp only [dite_eq_left hs, Function.comp_def, id_eq, hcl]).mono
          (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have hi2 : IntervalIntegrable (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then
          b (X₂ ⟨s, hs⟩) else 0) volume 0 r :=
        ((((hb_cont.comp X₂.continuous).comp
          ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun s ↦
            ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)).continuousOn.congr
          fun s hs ↦ by
            have hcl : max 0 (min s T) = s := by rw [min_eq_left hs.2, max_eq_right hs.1]
            simp only [dite_eq_left hs, Function.comp_def, id_eq, hcl]).mono
          (Set.Icc_subset_Icc_right hr.2)).intervalIntegrable_of_Icc hr.1
      have e1 := sdeFlow_eq hT hL hb x₀ w₁ ⟨r, hr⟩
      have e2 := sdeFlow_eq hT hL hb x₀ w₂ ⟨r, hr⟩
      change sdeFlow hT hL hb x₀ w₁ ⟨r, hr⟩ - sdeFlow hT hL hb x₀ w₂ ⟨r, hr⟩ = _
      rw [e1, e2, intervalIntegral.integral_sub hi1 hi2]; abel
    rw [heq]
    have hw : ‖w₁ ⟨r, hr⟩ - w₂ ⟨r, hr⟩‖ ≤ ‖w₁ - w₂‖ :=
      ContinuousMap.norm_coe_le_norm (w₁ - w₂) ⟨r, hr⟩
    have hint : ‖∫ s in (0 : ℝ)..r,
          ((if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₁ ⟨s, hs⟩) else 0) -
           (if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₂ ⟨s, hs⟩) else 0))‖ ≤ L * G r := by
      rw [show L * G r = ∫ s in (0 : ℝ)..r, L * g s by
        dsimp [G]; rw [intervalIntegral.integral_const_mul]]
      exact intervalIntegral.norm_integral_le_of_norm_le hr.1
        (ae_of_all _ fun s hs ↦ by
          have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.trans hr.2⟩
          change ‖(if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₁ ⟨s, hs⟩) else 0) -
            (if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₂ ⟨s, hs⟩) else 0)‖ ≤ L * g s
          dsimp [g]; rw [dite_eq_left hsT, dite_eq_left hsT, dite_eq_left hsT]
          exact hb _ _)
        ((hg_cont.mono (Set.Icc_subset_Icc_right hr.2)).const_mul L |>.intervalIntegrable_of_Icc
          hr.1)
    linarith [norm_add_le
      (∫ s in (0 : ℝ)..r,
        ((if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₁ ⟨s, hs⟩) else 0) -
         (if hs : s ∈ Set.Icc (0 : ℝ) T then b (X₂ ⟨s, hs⟩) else 0)))
      (w₁ ⟨r, hr⟩ - w₂ ⟨r, hr⟩)]
  have hle' : ∀ r ∈ Set.Icc (0 : ℝ) T, g r ≤ ‖w₁ - w₂‖ + L * G_ext r := fun r hr ↦ by
    rw [hG_ext_eq r hr]; exact hle r hr
  have hres := ito_map_lipschitz_gronwall hL hT hg_cont hG_deriv (by simp [G_ext]) hle' t.1 t.2
  dsimp [g] at hres; rw [dite_eq_left t.2] at hres
  exact hres.trans_eq (mul_comm _ _)

/-- **Genuine Freidlin–Wentzell Small-Noise Exponential Deviation Bound for `d`-D Lipschitz SDEs**
`dX_ε = b(X_ε) dt + ε dW` on actual `d`-dimensional product Wiener measure `wienerPi d`!
For **ALL `d ≥ 1`**, **ALL `L`-Lipschitz `b : ℝ^d → ℝ^d`**, **ALL `x₀ ∈ ℝ^d`**, **ALL `T > 0`**,
**ALL `δ > 0`**, and **ALL `ε > 0`**, letting `φ₀ := sdeFlow 0` be the deterministic ODE path:
**`P(∃ t ∈ [0, T], δ ≤ ‖X_ε(t) - φ₀(t)‖) ≤ 2 d exp(-δ² / (2 d T e^{2 L T} ε²))`!**
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Freidlin–Wentzell small-noise exponential deviation bound on wienerPi d)"
  (relation := adapted)]
theorem fw_sde_small_noise_deviation_bound {d : ℕ} (hd : 1 ≤ d) {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    let wOf (ω : Fin d → C(ℝ≥0, ℝ)) : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun t ↦ WithLp.toLp 2 (fun i : Fin d ↦ ε * ω i (Real.toNNReal t.1)), by
        exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
          continuous_const.mul ((ω i).continuous.comp (continuous_real_toNNReal.comp
            continuous_subtype_val)))⟩
    let φ₀ := sdeFlow hT.le hL hb x₀ 0
    (wienerPi d).real {ω | ∃ t : Set.Icc (0 : ℝ) T,
      δ ≤ ‖sdeFlow hT.le hL hb x₀ (wOf ω) t - φ₀ t‖} ≤
      2 * (d : ℝ) * Real.exp (-δ ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * L * T) * ε ^ 2)) := by
  intro wOf φ₀
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set lam : ℝ := δ / (Real.sqrt (d : ℝ) * Real.exp (L * T) * ε)
  have hlam_nn : 0 ≤ lam := by positivity
  set Tnn : ℝ≥0 := Real.toNNReal T
  have hTnn_pos : 0 < Tnn := Real.toNNReal_pos.mpr hT
  have hsub : {ω : Fin d → C(ℝ≥0, ℝ) | ∃ t : Set.Icc (0 : ℝ) T,
        δ ≤ ‖sdeFlow hT.le hL hb x₀ (wOf ω) t - φ₀ t‖} ⊆
      ⋃ i : Fin d, {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} ∪
        {ω | ω i 0 ≠ 0} := by
    rintro ω ⟨t, ht⟩
    have hlip := sdeFlow_lipschitz hT.le hL hb x₀ (wOf ω) 0 t
    have hnorm_w : δ / Real.exp (L * T) ≤ ‖wOf ω‖ := by
      have h1 : Real.exp (L * t.1) ≤ Real.exp (L * T) :=
        Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hL)
      have := ht.trans (hlip.trans (by
        simp only [sub_zero]
        exact mul_le_mul_of_nonneg_right h1 (norm_nonneg _)))
      exact (div_le_iff₀' (Real.exp_pos _)).mpr this
    have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
    obtain ⟨s₀, _, hs₀_max⟩ :=
      isCompact_univ.exists_isMaxOn Set.univ_nonempty (wOf ω).continuous.norm.continuousOn
    have hs₀ : δ / Real.exp (L * T) ≤ ‖wOf ω s₀‖ :=
      hnorm_w.trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u ↦ hs₀_max (Set.mem_univ u))
    by_cases h0 : ∃ i : Fin d, ω i 0 ≠ 0
    · obtain ⟨i, hi⟩ := h0
      exact Set.mem_iUnion.mpr ⟨i, Or.inr hi⟩
    · push Not at h0
      have hex_i : ∃ i : Fin d, lam ≤ |ω i (Real.toNNReal s₀.1)| := by
        by_contra hni; push Not at hni
        have hsq : ‖wOf ω s₀‖ ^ 2 < (δ / Real.exp (L * T)) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq]
          have hterm : ∀ i : Fin d, ‖wOf ω s₀ i‖ ^ 2 <
              (δ / (Real.sqrt (d : ℝ) * Real.exp (L * T))) ^ 2 := fun i ↦ by
            change |ε * ω i (Real.toNNReal s₀.1)| ^ 2 < _
            rw [abs_mul, abs_of_pos hε]
            have := mul_lt_mul_of_pos_left (hni i) hε
            have hsimp : ε * lam = δ / (Real.sqrt (d : ℝ) * Real.exp (L * T)) := by
              dsimp [lam]; field_simp [hε.ne']
            rw [hsimp] at this
            exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
          have hsum := Finset.sum_lt_sum_of_nonempty
            (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
            fun i _ ↦ hterm i
          refine hsum.trans_eq ?_
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
          field_simp [hd_pos.ne']
        nlinarith [norm_nonneg (wOf ω s₀), div_pos hδ (Real.exp_pos (L * T))]
      obtain ⟨i, hi⟩ := hex_i
      refine Set.mem_iUnion.mpr ⟨i, Or.inl ⟨Real.toNNReal s₀.1,
        ⟨zero_le, Real.toNNReal_le_toNNReal s₀.2.2⟩, ?_⟩⟩
      simpa [h0 i] using hi
  have hzero_i : ∀ i : Fin d,
      (wienerPi d).real {ω : Fin d → C(ℝ≥0, ℝ) | ω i 0 ≠ 0} = 0 := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
    have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} :=
      (measurableSet_singleton (0 : ℝ)).compl.preimage (ContinuousMap.measurable_eval 0)
    rw [Measure.real, show {ω : Fin d → C(ℝ≥0, ℝ) | ω i 0 ≠ 0} =
        (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) ⁻¹' {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} from rfl,
      ← Measure.map_apply (measurable_pi_apply i) hm]
    have hmeq : Measure.map (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) (wienerPi d) = wienerMeasure :=
      hmp.map_eq
    rw [hmeq]
    have h0 : wienerMeasure {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} = 0 := by
      have hm0 : wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w 0) = Measure.dirac 0 := by
        simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
      have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) hm0
      rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
        (measurableSet_singleton 0).compl] at h
      simpa [Set.preimage] using h
    simp [h0]
  have hcoord_le : ∀ i : Fin d,
      (wienerPi d).real {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} ≤
        2 * Real.exp (-δ ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * L * T) * ε ^ 2)) := fun i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
    have hB_meas : MeasurableSet
        {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |w (0 + s) - w 0|} :=
      wiener_inc_sup_measurable 0 Tnn lam
    have hB_eq : (wienerPi d).real {ω : Fin d → C(ℝ≥0, ℝ) |
          ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} =
        wienerMeasure.real
          {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |w (0 + s) - w 0|} := by
      rw [Measure.real, Measure.real, show {ω : Fin d → C(ℝ≥0, ℝ) |
            ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} =
          (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) ⁻¹'
            {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |w (0 + s) - w 0|} from rfl,
        ← Measure.map_apply (measurable_pi_apply i) hB_meas]
      have hmeq : Measure.map (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) (wienerPi d) = wienerMeasure :=
        hmp.map_eq
      rw [hmeq]
    rw [hB_eq]
    refine (wiener_inc_sup_tail_le 0 hTnn_pos hlam_nn).trans_eq ?_
    congr 2; dsimp [lam, Tnn]
    rw [max_eq_left hT.le, div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le,
      ← Real.exp_nat_mul]
    rw [show ((2 : ℕ) : ℝ) * (L * T) = 2 * L * T by push_cast; ring]
    field_simp [hd_pos.ne', hT.ne', hε.ne', (Real.exp_pos (2 * L * T)).ne']
  calc (wienerPi d).real _
      ≤ (wienerPi d).real (⋃ i : Fin d,
          {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} ∪
          {ω | ω i 0 ≠ 0}) := measureReal_mono hsub
    _ ≤ ∑ i : Fin d, ((wienerPi d).real
          {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) Tnn, lam ≤ |ω i (0 + s) - ω i 0|} +
          (wienerPi d).real {ω | ω i 0 ≠ 0}) :=
          (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ ↦
            measureReal_union_le _ _)
    _ ≤ ∑ _i : Fin d, (2 * Real.exp (-δ ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * L * T) * ε ^ 2))) :=
          Finset.sum_le_sum fun i _ ↦ by rw [hzero_i i, add_zero]; exact hcoord_le i
    _ = 2 * (d : ℝ) * Real.exp (-δ ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * L * T) * ε ^ 2)) := by
          simp; ring

/-- **Freidlin–Wentzell Small-Noise Law of Large Numbers on `wienerPi d`:**
`P(∃ t ∈ [0, T], δ ≤ ‖X_ε(t) - φ₀(t)‖) → 0` as `ε → 0⁺` for ANY `d ≥ 1` and `L`-Lipschitz drift!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Section 5.2 (Freidlin–Wentzell small-noise LLN for d-D Lipschitz SDEs)"
  (relation := adapted)]
theorem fw_sde_small_noise_lln {d : ℕ} (hd : 1 ≤ d) {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun ε : ℝ ↦
      (wienerPi d).real {ω | ∃ t : Set.Icc (0 : ℝ) T,
        δ ≤ ‖sdeFlow hT.le hL hb x₀
          ⟨fun s ↦ WithLp.toLp 2 (fun i : Fin d ↦ ε * ω i (Real.toNNReal s.1)),
            (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
              continuous_const.mul ((ω i).continuous.comp (continuous_real_toNNReal.comp
                continuous_subtype_val)))⟩ t -
          sdeFlow hT.le hL hb x₀ 0 t‖})
      (𝓝[>] 0) (𝓝 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set c : ℝ := δ ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * L * T))
  have hc_pos : 0 < c := by positivity
  have hlim : Tendsto (fun ε : ℝ ↦ 2 * (d : ℝ) * Real.exp (-c / ε ^ 2)) (𝓝[>] 0) (𝓝 0) := by
    have hinv : Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝[>] 0) atTop :=
      tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (by
          have hc2 : Continuous (fun ε : ℝ ↦ ε ^ 2) := continuous_pow 2
          simpa using (hc2.tendsto 0).mono_left nhdsWithin_le_nhds)
        (by
          filter_upwards [self_mem_nhdsWithin] with ε (hε : (0 : ℝ) < ε)
          change (0 : ℝ) < ε ^ 2; positivity))
    have hneg : Tendsto (fun ε : ℝ ↦ -c / ε ^ 2) (𝓝[>] 0) atBot :=
      (tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop hc_pos)).congr fun ε ↦ by
        change -(c * (ε ^ 2)⁻¹) = -c / ε ^ 2; ring
    simpa using (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * (d : ℝ))
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  refine (fw_sde_small_noise_deviation_bound hd hT hL hb x₀ hδ hε).trans_eq ?_
  congr 2; dsimp [c]; field_simp [hd_pos.ne', hT.ne', hε.ne', (Real.exp_pos (2 * L * T)).ne']

end SmallNoiseSDE

/-! ### 6. Full Large Deviation Principle & Probability-Level Contraction Principle -/

section FullLDP

/-- Scaled log-probability `ε² log p ∈ [-∞, ∞]`, mapping `0 ↦ ⊥` (avoiding `Real.log 0 = 0`). -/
def scaledLogProb (ε : ℝ) (p : ℝ≥0∞) : EReal :=
  if p = 0 then ⊥ else ((ε ^ 2 * Real.log p.toReal : ℝ) : EReal)

/-- Negated `ℝ≥0∞`-valued rate function value `-α ∈ [-∞, 0]`, mapping `⊤ ↦ ⊥`. -/
def negRate (x : ℝ≥0∞) : EReal :=
  if x = ⊤ then ⊥ else ((-x.toReal : ℝ) : EReal)

lemma scaledLogProb_zero (ε : ℝ) : scaledLogProb ε 0 = ⊥ := by
  simp [scaledLogProb]

lemma scaledLogProb_nonpos {ε : ℝ} {p : ℝ≥0∞} (hp : p ≤ 1) : scaledLogProb ε p ≤ 0 := by
  unfold scaledLogProb
  split_ifs with h0
  · exact bot_le
  · have hpt : p.toReal ≤ 1 := by
      simpa using ENNReal.toReal_mono ENNReal.one_ne_top hp
    have hpos : 0 < p.toReal := ENNReal.toReal_pos h0 (ne_top_of_le_ne_top ENNReal.one_ne_top hp)
    have : ε ^ 2 * Real.log p.toReal ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ε) (Real.log_nonpos hpos.le hpt)
    exact_mod_cast this

lemma scaledLogProb_mono {ε : ℝ} {p q : ℝ≥0∞} (hq : q ≠ ⊤) (hpq : p ≤ q) :
    scaledLogProb ε p ≤ scaledLogProb ε q := by
  unfold scaledLogProb
  by_cases hp : p = 0
  · simp [hp]
  · by_cases hq0 : q = 0
    · exfalso; exact hp (le_antisymm (hq0 ▸ hpq) (by simp))
    · simp only [hp, hq0, ite_false]
      have h1 : 0 < p.toReal := ENNReal.toReal_pos hp (ne_top_of_le_ne_top hq hpq)
      have h2 : p.toReal ≤ q.toReal := ENNReal.toReal_mono hq hpq
      exact_mod_cast mul_le_mul_of_nonneg_left (Real.log_le_log h1 h2) (sq_nonneg ε)

lemma negRate_mono {x y : ℝ≥0∞} (hxy : x ≤ y) : negRate y ≤ negRate x := by
  unfold negRate
  by_cases hy : y = ⊤
  · simp [hy]
  · have hx : x ≠ ⊤ := ne_top_of_le_ne_top hy hxy
    simp only [hy, hx, ite_false]
    exact_mod_cast neg_le_neg (ENNReal.toReal_mono hy hxy)

lemma scaledLogProb_add_le {ε : ℝ} {p q : ℝ≥0∞} (hp : p ≠ ⊤) (hq : q ≠ ⊤) :
    scaledLogProb ε (p + q) ≤
      max (scaledLogProb ε p) (scaledLogProb ε q) + ((ε ^ 2 * Real.log 2 : ℝ) : EReal) := by
  by_cases h0 : p + q = 0
  · rw [h0, scaledLogProb_zero]; exact bot_le
  · have hmax_pos : 0 < max p.toReal q.toReal := by
      rcases add_ne_zero.mp h0 with hp0 | hq0
      · exact lt_of_lt_of_le (ENNReal.toReal_pos hp0 hp) (le_max_left _ _)
      · exact lt_of_lt_of_le (ENNReal.toReal_pos hq0 hq) (le_max_right _ _)
    have hle_sum : (p + q).toReal ≤ 2 * max p.toReal q.toReal := by
      rw [ENNReal.toReal_add hp hq]
      linarith [le_max_left p.toReal q.toReal, le_max_right p.toReal q.toReal]
    have hsum_pos : 0 < (p + q).toReal := ENNReal.toReal_pos h0 (ENNReal.add_ne_top.mpr ⟨hp, hq⟩)
    have hlog : Real.log (p + q).toReal ≤
        Real.log (max p.toReal q.toReal) + Real.log 2 := by
      calc Real.log (p + q).toReal
          ≤ Real.log (2 * max p.toReal q.toReal) := Real.log_le_log hsum_pos hle_sum
        _ = Real.log 2 + Real.log (max p.toReal q.toReal) :=
            Real.log_mul two_ne_zero hmax_pos.ne'
        _ = Real.log (max p.toReal q.toReal) + Real.log 2 := add_comm _ _
    have hscaled : ε ^ 2 * Real.log (p + q).toReal ≤
        ε ^ 2 * Real.log (max p.toReal q.toReal) + ε ^ 2 * Real.log 2 := by
      have := mul_le_mul_of_nonneg_left hlog (sq_nonneg ε); linarith
    have hlhs : scaledLogProb ε (p + q) = ((ε ^ 2 * Real.log (p + q).toReal : ℝ) : EReal) := by
      simp [scaledLogProb, h0]
    rw [hlhs]
    refine (show ((ε ^ 2 * Real.log (p + q).toReal : ℝ) : EReal) ≤
        ((ε ^ 2 * Real.log (max p.toReal q.toReal) : ℝ) : EReal) +
          ((ε ^ 2 * Real.log 2 : ℝ) : EReal) by exact_mod_cast hscaled).trans ?_
    gcongr
    rcases le_total p.toReal q.toReal with hpq | hqp
    · rw [max_eq_right hpq] at hmax_pos ⊢
      have hq0 : q ≠ 0 := fun h ↦ by simp [h] at hmax_pos
      exact (show ((ε ^ 2 * Real.log q.toReal : ℝ) : EReal) = scaledLogProb ε q by
        simp [scaledLogProb, hq0]).le.trans (le_max_right _ _)
    · rw [max_eq_left hqp] at hmax_pos ⊢
      have hp0 : p ≠ 0 := fun h ↦ by simp [h] at hmax_pos
      exact (show ((ε ^ 2 * Real.log p.toReal : ℝ) : EReal) = scaledLogProb ε p by
        simp [scaledLogProb, hp0]).le.trans (le_max_left _ _)

private lemma scaledLogProb_ofReal_exp {ε c b : ℝ} (hε : 0 < ε) (hc : 0 < c) :
    scaledLogProb ε (ENNReal.ofReal (c * Real.exp (-b / ε ^ 2))) =
      ((ε ^ 2 * Real.log c - b : ℝ) : EReal) := by
  have hpos : 0 < c * Real.exp (-b / ε ^ 2) := mul_pos hc (Real.exp_pos _)
  have hne : ENNReal.ofReal (c * Real.exp (-b / ε ^ 2)) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hpos).ne'
  simp only [scaledLogProb, hne, ite_false, ENNReal.toReal_ofReal hpos.le]
  congr 1
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]
  field_simp [hε.ne']; ring

private lemma limsup_scaledLogProb_exp_le {c b : ℝ} (hc : 0 < c) :
    Filter.limsup
      (fun ε : ℝ ↦ scaledLogProb ε (ENNReal.ofReal (c * Real.exp (-b / ε ^ 2))))
      (𝓝[>] 0) ≤ ((-b : ℝ) : EReal) := by
  have hcongr :
      (fun ε : ℝ ↦ scaledLogProb ε (ENNReal.ofReal (c * Real.exp (-b / ε ^ 2)))) =ᶠ[𝓝[>] 0]
      fun ε : ℝ ↦ ((ε ^ 2 * Real.log c - b : ℝ) : EReal) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact scaledLogProb_ofReal_exp hε hc
  rw [limsup_congr hcongr]
  have hlim : Tendsto (fun ε : ℝ ↦ ((ε ^ 2 * Real.log c - b : ℝ) : EReal))
      (𝓝[>] 0) (𝓝 ((-b : ℝ) : EReal)) := by
    have hc' : Continuous (fun ε : ℝ ↦ ε ^ 2 * Real.log c - b) := by fun_prop
    exact (continuous_coe_real_ereal.tendsto (-b)).comp
      (by simpa using (hc'.tendsto 0).mono_left nhdsWithin_le_nhds)
  exact hlim.limsup_eq.le

private lemma limsup_add_le_max_exp {f g : ℝ → EReal} {a b : ℝ}
    (hf : Filter.limsup f (𝓝[>] 0) ≤ ((a : ℝ) : EReal))
    (hg : Filter.limsup g (𝓝[>] 0) ≤ ((b : ℝ) : EReal)) :
    Filter.limsup (fun ε : ℝ ↦ max (f ε) (g ε) + ((ε ^ 2 * Real.log 2 : ℝ) : EReal))
      (𝓝[>] 0) ≤ ((max a b : ℝ) : EReal) := by
  refine le_of_forall_gt fun z hz ↦ ?_
  have hz' : ∃ δ : ℝ, 0 < δ ∧ ((max a b + 2 * δ : ℝ) : EReal) < z := by
    cases z using EReal.rec with
    | bot => exact absurd hz (not_lt_of_ge bot_le)
    | top => exact ⟨1, zero_lt_one, EReal.coe_lt_top _⟩
    | coe r =>
      have hr : max a b < r := by exact_mod_cast hz
      refine ⟨(r - max a b) / 3, by linarith, ?_⟩
      exact_mod_cast (by linarith : max a b + 2 * ((r - max a b) / 3) < r)
  obtain ⟨δ, hδ, hltz⟩ := hz'
  have hev_f : ∀ᶠ ε : ℝ in 𝓝[>] 0, f ε ≤ ((max a b + δ : ℝ) : EReal) :=
    (eventually_lt_of_limsup_lt (hf.trans_lt (by exact_mod_cast
      (by linarith [le_max_left a b] : a < max a b + δ)))).mono fun _ h ↦ h.le
  have hev_g : ∀ᶠ ε : ℝ in 𝓝[>] 0, g ε ≤ ((max a b + δ : ℝ) : EReal) :=
    (eventually_lt_of_limsup_lt (hg.trans_lt (by exact_mod_cast
      (by linarith [le_max_right a b] : b < max a b + δ)))).mono fun _ h ↦ h.le
  have hlog2 : Tendsto (fun ε : ℝ ↦ ε ^ 2 * Real.log 2) (𝓝[>] 0) (𝓝 0) := by
    have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 * Real.log 2) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  have hev_e : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ^ 2 * Real.log 2 ≤ δ :=
    (hlog2.eventually (gt_mem_nhds hδ)).mono fun _ h ↦ h.le
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      max (f ε) (g ε) + ((ε ^ 2 * Real.log 2 : ℝ) : EReal) ≤
        ((max a b + 2 * δ : ℝ) : EReal) := by
    filter_upwards [hev_f, hev_g, hev_e] with ε hfe hge hee
    calc max (f ε) (g ε) + ((ε ^ 2 * Real.log 2 : ℝ) : EReal)
        ≤ ((max a b + δ : ℝ) : EReal) + ((δ : ℝ) : EReal) :=
          add_le_add (max_le hfe hge) (by exact_mod_cast hee)
      _ = ((max a b + 2 * δ : ℝ) : EReal) := by
          rw [← EReal.coe_add]; congr 1; ring
  exact (limsup_le_of_le (f := 𝓝[>] (0 : ℝ)) (by isBoundedDefault) hev).trans_lt hltz

/-- A **good rate function** `I : X → [0, ∞]` has compact sublevel sets `{x | I x ≤ α}`
for every finite `α < ∞`. -/
def IsGoodRateFunction {X : Type*} [TopologicalSpace X] (I : X → ℝ≥0∞) : Prop :=
  ∀ α : ℝ≥0∞, α < ∞ → IsCompact {x : X | I x ≤ α}

/-- Standard **Large Deviation Principle** at speed `ε²` (as `ε → 0⁺`) with good rate function
`I : X → [0, ∞]`:
1. Goodness: all finite sublevel sets `{x | I x ≤ α}` are compact.
2. Upper bound: for all closed `F ⊆ X`, `limsup_{ε → 0⁺} ε² log μ_ε(F) ≤ -inf_{x ∈ F} I(x)`.
3. Lower bound: for all open `G ⊆ X`, `-inf_{x ∈ G} I(x) ≤ liminf_{ε → 0⁺} ε² log μ_ε(G)`. -/
def SatisfiesLDP {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : ℝ → Measure X) (I : X → ℝ≥0∞) : Prop :=
  IsGoodRateFunction I ∧
  (∀ F : Set X, IsClosed F →
    Filter.limsup (fun ε : ℝ ↦ scaledLogProb ε (μ ε F)) (𝓝[>] 0) ≤ negRate (sInf (I '' F))) ∧
  (∀ G : Set X, IsOpen G →
    negRate (sInf (I '' G)) ≤ Filter.liminf (fun ε : ℝ ↦ scaledLogProb ε (μ ε G)) (𝓝[>] 0))

/-- **Full Probability-Level Contraction Principle** ([dembozeitouni1998], Theorem 4.2.1):
if a family of measures `μ_ε` on a Hausdorff space `X` satisfies the LDP with good rate function
`I`, and `F : X → Y` is continuous and measurable into a Hausdorff space `Y`, then the pushforward
family `(μ_ε).map F` satisfies the full LDP on `Y` with good rate function `contractRate F I`.
This differs from [dembozeitouni1998] by packaging the LDP in `EReal` at speed `ε²`. -/
@[main_result, cite dembozeitouni1998
  "Theorem 4.2.1 (Contraction Principle for Large Deviation Principles)" (relation := adapted)]
theorem contraction_principle_ldp {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [MeasurableSpace X]
    [TopologicalSpace Y] [T2Space Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {μ : ℝ → Measure X} {I : X → ℝ≥0∞} {F : X → Y}
    (hLDP : SatisfiesLDP μ I) (hF : Continuous F) (hFm : Measurable F) :
    SatisfiesLDP (fun ε ↦ (μ ε).map F) (contractRate F I) := by
  have hcp := contraction_principle_good hF hLDP.1
  refine ⟨hcp.2.1, fun C hC ↦ ?_, fun G hG ↦ ?_⟩
  · have hmap : ∀ ε : ℝ, ((μ ε).map F) C = μ ε (F ⁻¹' C) :=
      fun ε ↦ Measure.map_apply hFm hC.measurableSet
    simp_rw [hmap]
    rw [hcp.2.2 C]
    exact hLDP.2.1 (F ⁻¹' C) (hC.preimage hF)
  · have hmap : ∀ ε : ℝ, ((μ ε).map F) G = μ ε (F ⁻¹' G) :=
      fun ε ↦ Measure.map_apply hFm hG.measurableSet
    simp_rw [hmap]
    rw [hcp.2.2 G]
    exact hLDP.2.2 (F ⁻¹' G) (hG.preimage hF)

end FullLDP

/-! ### 7. Schilder's Theorem on `C([0, T], ℝ^d)` (`wienerPi d`) -/

section SchilderTheorem

open OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity
/-- The full Cameron–Martin / Schilder rate function on `C([0, T], E)`:
equals `cmEnergy φ` if `φ 0 = 0`, and `∞` otherwise. -/
def cmEnergy0 {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T)
    (φ : C(Set.Icc (0 : ℝ) T, E)) : ℝ≥0∞ := by
  classical
  exact if φ ⟨0, ⟨le_rfl, hT⟩⟩ = 0 then cmEnergy φ else ⊤

lemma cmEnergy0_zero {E : Type*} [NormedAddCommGroup E] {T : ℝ} (hT : 0 ≤ T) :
    cmEnergy0 hT (0 : C(Set.Icc (0 : ℝ) T, E)) = 0 := by
  classical
  unfold cmEnergy0 cmEnergy pairEnergy
  simp [ContinuousMap.zero_apply]

/-- Goodness of `cmEnergy0` on `C([0, T], ℝ^d)` for arbitrary dimension `d`. -/
theorem cmEnergy0_isGood (d : ℕ) {T : ℝ} (hT : 0 ≤ T) :
    IsGoodRateFunction (cmEnergy0 (E := EuclideanSpace ℝ (Fin d)) hT) := by
  intro α hα
  have hsub : {φ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) |
      cmEnergy0 hT φ ≤ α} =
    {φ | φ ⟨0, ⟨le_rfl, hT⟩⟩ = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal α.toReal} := by
    ext φ
    simp only [Set.mem_ofPred_eq, cmEnergy0, ENNReal.ofReal_toReal hα.ne]
    constructor
    · intro h
      by_cases h0 : φ ⟨0, ⟨le_rfl, hT⟩⟩ = 0
      · simp only [h0, ite_true] at h; exact ⟨h0, h⟩
      · simp only [h0, ite_false] at h
        exact absurd (top_le_iff.mp h) hα.ne
    · rintro ⟨h0, hE⟩; simp [h0, hE]
  rw [hsub]
  exact cmEnergy_sublevel_isCompact d hT ENNReal.toReal_nonneg

/-- Scaled `d`-dimensional Brownian sample path `t ↦ ε W(t)` in `C([0, T], ℝ^d)`. -/
def scaledWienerPath (d : ℕ) (T ε : ℝ) (ω : Fin d → C(ℝ≥0, ℝ)) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ WithLp.toLp 2 (fun i : Fin d ↦ ε * ω i (Real.toNNReal t.1)),
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦
      continuous_const.mul ((ω i).continuous.comp (continuous_real_toNNReal.comp
        continuous_subtype_val)))⟩

lemma measurable_scaledWienerPath (d : ℕ) (T ε : ℝ) : Measurable (scaledWienerPath d T ε) := by
  refine ContinuousMap.measurable_iff_eval.mpr fun t ↦ ?_
  have hcont : Continuous (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    PiLp.continuous_toLp 2 _
  exact hcont.measurable.comp (measurable_pi_iff.mpr fun i ↦
    measurable_const.mul ((ContinuousMap.measurable_eval (Real.toNNReal t.1)).comp
      (measurable_pi_apply i)))

/-- Law of `ε W` on `C([0, T], ℝ^d)` under `wienerPi d`. -/
def scaledWienerLaw (d : ℕ) (T ε : ℝ) :
    Measure C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  (wienerPi d).map (scaledWienerPath d T ε)

instance scaledWienerLaw_isProbabilityMeasure (d : ℕ) (T ε : ℝ) :
    IsProbabilityMeasure (scaledWienerLaw d T ε) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_scaledWienerPath d T ε).aemeasurable).mpr
    inferInstance

/-- Continuous piecewise-linear ramp equal to `0` on `(-∞, a]`, `t - a` on `[a, b]`,
and `b - a` on `[b, ∞)`. -/
def ramp (a b t : ℝ) : ℝ := max 0 (min (b - a) (t - a))

lemma continuous_ramp (a b : ℝ) : Continuous (ramp a b) := by
  unfold ramp
  exact continuous_const.max (continuous_const.min (continuous_id.sub continuous_const))

lemma continuous_pwLinearNNReal {N : ℕ} (t : Fin (N + 1) → ℝ≥0) (v : Fin N → ℝ) :
    Continuous (fun s : ℝ≥0 ↦
      ∑ k : Fin N, v k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (s : ℝ)) :=
  continuous_finsetSum _ fun _ _ ↦
    continuous_const.mul ((continuous_ramp _ _).comp NNReal.continuous_coe)

lemma ramp_of_le_left {a b t : ℝ} (hab : a ≤ b) (ht : t ≤ a) : ramp a b t = 0 := by
  unfold ramp
  rw [min_eq_right (by linarith), max_eq_left (by linarith)]

lemma ramp_of_mem {a b t : ℝ} (ha : a ≤ t) (hb : t ≤ b) : ramp a b t = t - a := by
  unfold ramp
  rw [min_eq_right (by linarith), max_eq_right (by linarith)]

lemma ramp_of_le_right {a b t : ℝ} (hab : a ≤ b) (ht : b ≤ t) : ramp a b t = b - a := by
  unfold ramp
  rw [min_eq_left (by linarith), max_eq_right (by linarith)]

lemma ramp_sub_of_subset {a b u w : ℝ} (hau : a ≤ u) (huw : u ≤ w) (hwb : w ≤ b) :
    ramp a b w - ramp a b u = w - u := by
  rw [ramp_of_mem (hau.trans huw) hwb, ramp_of_mem hau (huw.trans hwb)]; ring

lemma ramp_sub_of_le_left {a b u w : ℝ} (hab : a ≤ b) (huw : u ≤ w) (hwa : w ≤ a) :
    ramp a b w - ramp a b u = 0 := by
  rw [ramp_of_le_left hab hwa, ramp_of_le_left hab (huw.trans hwa), sub_self]

lemma ramp_sub_of_ge_right {a b u w : ℝ} (hab : a ≤ b) (hbu : b ≤ u) (huw : u ≤ w) :
    ramp a b w - ramp a b u = 0 := by
  rw [ramp_of_le_right hab (hbu.trans huw), ramp_of_le_right hab hbu, sub_self]

lemma ramp_nonneg {a b t : ℝ} : 0 ≤ ramp a b t := le_max_left _ _

lemma unif_grid_mem {T : ℝ} (hT : 0 ≤ T) {N : ℕ} (hN : 1 ≤ N) (k : ℕ) (hk : k ≤ N) :
    (k : ℝ) * (T / (N : ℝ)) ∈ Set.Icc (0 : ℝ) T := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨by positivity, ?_⟩
  have hle : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hk
  calc (k : ℝ) * (T / (N : ℝ)) ≤ (N : ℝ) * (T / (N : ℝ)) :=
        mul_le_mul_of_nonneg_right hle (by positivity)
    _ = T := by field_simp [hNpos.ne']

lemma clamp_eq_self {T s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) T) :
    max 0 (min s T) = s := by
  rw [min_eq_left hs.2, max_eq_right hs.1]

lemma clamp_mem_Icc {T : ℝ} (hT : 0 ≤ T) (s : ℝ) :
    max 0 (min s T) ∈ Set.Icc (0 : ℝ) T :=
  ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩

/-- Telescoping sum over `Fin n`: `∑ (f i.succ - f i.castSucc) = f (Fin.last n) - f 0`. -/
lemma fin_sum_sub_telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin n, (f i.succ - f i.castSucc) = f (Fin.last n) - f 0 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have h := ih (fun i ↦ f i.castSucc)
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    have hsum : ∑ i : Fin m, (f i.castSucc.succ - f i.castSucc.castSucc) =
        ∑ i : Fin m, (f i.succ.castSucc - f i.castSucc.castSucc) := rfl
    rw [hsum, h, hlast]
    change f (Fin.last m).castSucc - f 0 + (f (Fin.last (m + 1)) - f (Fin.last m).castSucc) =
      f (Fin.last (m + 1)) - f 0
    ring

/-- Continuous piecewise-linear interpolation of `φ : C([0, T], E)` on the uniform `N`-grid,
expressed via `ramp` functions so continuity and exact increment formulas are immediate. -/
def pwLinearInterp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (T : ℝ) (N : ℕ) (φ : C(Set.Icc (0 : ℝ) T, E)) : C(Set.Icc (0 : ℝ) T, E) :=
  ⟨fun t ↦
    let hT : 0 ≤ T := t.2.1.trans t.2.2
    let h : ℝ := T / (N : ℝ)
    φ ⟨0, ⟨le_rfl, hT⟩⟩ +
    ∑ k : Fin N,
      (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) t.1 / h) •
        (φ ⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * h) T), clamp_mem_Icc hT _⟩ -
         φ ⟨max 0 (min ((k.val : ℝ) * h) T), clamp_mem_Icc hT _⟩), by
    by_cases hT : 0 ≤ T
    · have hcont : Continuous (fun t : Set.Icc (0 : ℝ) T ↦
          φ ⟨0, ⟨le_rfl, hT⟩⟩ +
          ∑ k : Fin N,
            (ramp ((k.val : ℝ) * (T / (N : ℝ))) (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) t.1 /
              (T / (N : ℝ))) •
              (φ ⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) T), clamp_mem_Icc hT _⟩ -
               φ ⟨max 0 (min ((k.val : ℝ) * (T / (N : ℝ))) T), clamp_mem_Icc hT _⟩)) :=
        continuous_const.add (continuous_finsetSum _ fun k _ ↦
          (((continuous_ramp _ _).comp continuous_subtype_val).div_const _).smul continuous_const)
      exact hcont
    · have : IsEmpty (Set.Icc (0 : ℝ) T) := ⟨fun t ↦ hT (t.2.1.trans t.2.2)⟩
      exact continuous_of_discreteTopology⟩

lemma pwLinearInterp_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 ≤ T) (N : ℕ) (φ : C(Set.Icc (0 : ℝ) T, E)) (t : Set.Icc (0 : ℝ) T) :
    pwLinearInterp T N φ t =
      φ ⟨0, ⟨le_rfl, hT⟩⟩ +
      ∑ k : Fin N,
        (ramp ((k.val : ℝ) * (T / (N : ℝ))) (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) t.1 /
          (T / (N : ℝ))) •
          (φ ⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) T), clamp_mem_Icc hT _⟩ -
           φ ⟨max 0 (min ((k.val : ℝ) * (T / (N : ℝ))) T), clamp_mem_Icc hT _⟩) := rfl

/-- Exact formula for `pwLinearInterp` on each uniform grid cell `[k h, (k + 1) h]`. -/
private lemma pwLinearInterp_on_cell {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (φ : C(Set.Icc (0 : ℝ) T, E))
    (k : Fin N) {t : Set.Icc (0 : ℝ) T}
    (ht1 : (k.val : ℝ) * (T / (N : ℝ)) ≤ t.1)
    (ht2 : t.1 ≤ ((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) :
    let h := T / (N : ℝ)
    let tk := (k.val : ℝ) * h
    let tk1 := ((k.val + 1 : ℕ) : ℝ) * h
    let p_k : Set.Icc (0 : ℝ) T := ⟨tk, unif_grid_mem hT.le hN k.val k.isLt.le⟩
    let p_k1 : Set.Icc (0 : ℝ) T := ⟨tk1, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩
    let θ := (t.1 - tk) / h
    pwLinearInterp T N φ t = (1 - θ) • φ p_k + θ • φ p_k1 := by
  intro h tk tk1 p_k p_k1 θ
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let term (j : Fin N) : E :=
    (ramp ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) t.1 / h) •
      (φ ⟨max 0 (min (((j.val + 1 : ℕ) : ℝ) * h) T), clamp_mem_Icc hT.le _⟩ -
       φ ⟨max 0 (min ((j.val : ℝ) * h) T), clamp_mem_Icc hT.le _⟩)
  let Δ (j : Fin N) : E :=
    φ ⟨((j.val + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (j.val + 1) j.isLt⟩ -
    φ ⟨(j.val : ℝ) * h, unif_grid_mem hT.le hN j.val j.isLt.le⟩
  have hterm_lt : ∀ j : Fin N, j.val < k.val → term j = Δ j := fun j hj ↦ by
    dsimp [term, Δ]
    have hle1 : ((j.val + 1 : ℕ) : ℝ) * h ≤ tk :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.val + 1 ≤ k.val)) hh_pos.le
    have hab : (j.val : ℝ) * h ≤ ((j.val + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le
    rw [ramp_of_le_right hab (hle1.trans ht1)]
    have hcoef : (((j.val + 1 : ℕ) : ℝ) * h - (j.val : ℝ) * h) / h = 1 := by
      push_cast; field_simp [hh_pos.ne']; ring
    rw [hcoef, one_smul]
    congr 1 <;> congr 1 <;> apply Subtype.ext <;>
      exact clamp_eq_self (unif_grid_mem hT.le hN _ (by omega))
  have hterm_eq : term k = θ • (φ p_k1 - φ p_k) := by
    dsimp [term, θ, tk, tk1, p_k, p_k1]
    rw [ramp_of_mem ht1 ht2]
    congr 1; congr 1 <;> congr 1 <;> apply Subtype.ext <;>
      exact clamp_eq_self (unif_grid_mem hT.le hN _ (by omega))
  have hterm_gt : ∀ j : Fin N, k.val < j.val → term j = 0 := fun j hj ↦ by
    dsimp [term]
    have hle1 : tk1 ≤ (j.val : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k.val + 1 ≤ j.val)) hh_pos.le
    have hab : (j.val : ℝ) * h ≤ ((j.val + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le
    rw [ramp_of_le_left hab (ht2.trans hle1), zero_div, zero_smul]
  have hsum_eq : ∑ j : Fin N, term j =
      (∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val), Δ j) +
      θ • (φ p_k1 - φ p_k) := by
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < k.val)]
    congr 1
    · exact Finset.sum_congr rfl fun j hj ↦ hterm_lt j (Finset.mem_filter.mp hj).2
    · rw [Finset.sum_eq_single k]
      · exact hterm_eq
      · intro j hj hjk
        have hge : k.val ≤ j.val := not_lt.mp (Finset.mem_filter.mp hj).2
        have hgt : k.val < j.val := lt_of_le_of_ne hge (fun h ↦ hjk (Fin.ext h.symm))
        exact hterm_gt j hgt
      · intro hk; exfalso; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp⟩)
  have htele : ∀ m : ℕ, (hm : m ≤ N) →
      φ ⟨0, ⟨le_rfl, hT.le⟩⟩ +
        ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < m), Δ j =
      φ ⟨(m : ℝ) * h, unif_grid_mem hT.le hN m hm⟩ := by
    intro m hm
    induction m with
    | zero =>
      have : Finset.univ.filter (fun j : Fin N ↦ j.val < 0) = ∅ := by ext j; simp
      rw [this, Finset.sum_empty, add_zero]
      congr 1; apply Subtype.ext; simp
    | succ r ih =>
      let idx : Fin N := ⟨r, Nat.lt_of_succ_le hm⟩
      have hf : Finset.univ.filter (fun j : Fin N ↦ j.val < r + 1) =
          insert idx (Finset.univ.filter (fun j : Fin N ↦ j.val < r)) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun hj ↦ if h' : j.val = r then Or.inl (Fin.ext h') else Or.inr (by omega),
          fun h' ↦ by
            rcases h' with rfl | hj
            · change r < r + 1; omega
            · omega⟩
      rw [hf, Finset.sum_insert (by simp [idx])]
      have hih := ih (by omega)
      calc φ ⟨0, ⟨le_rfl, hT.le⟩⟩ + (Δ idx + ∑ j ∈ _, Δ j)
          = Δ idx + (φ ⟨0, ⟨le_rfl, hT.le⟩⟩ + ∑ j ∈ _, Δ j) := by abel
        _ = Δ idx + φ ⟨(r : ℝ) * h, unif_grid_mem hT.le hN r (by omega)⟩ := by rw [hih]
        _ = φ ⟨((r + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (r + 1) hm⟩ := by
            dsimp [Δ, idx]; abel
  rw [pwLinearInterp_apply hT.le]
  change φ ⟨0, ⟨le_rfl, hT.le⟩⟩ + ∑ j : Fin N, term j = _
  rw [hsum_eq, ← add_assoc, htele k.val k.isLt.le, sub_smul, one_smul, smul_sub]
  dsimp [p_k, p_k1, tk, tk1]; abel

/-- For any `t ∈ [0, T]` and `N ≥ 1`, there is a grid cell `k : Fin N` containing `t`. -/
private lemma exists_grid_cell {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N)
    (t : Set.Icc (0 : ℝ) T) :
    ∃ k : Fin N, (k.val : ℝ) * (T / (N : ℝ)) ≤ t.1 ∧
      t.1 ≤ ((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hh_pos : 0 < T / (N : ℝ) := by positivity
  by_cases hf : Nat.floor (t.1 / (T / (N : ℝ))) ≤ N - 1
  · refine ⟨⟨Nat.floor (t.1 / (T / (N : ℝ))), by omega⟩, ?_, ?_⟩
    · exact (le_div_iff₀ hh_pos).mp (Nat.floor_le (div_nonneg t.2.1 hh_pos.le))
    · have hlt : t.1 / (T / (N : ℝ)) < (Nat.floor (t.1 / (T / (N : ℝ))) : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      exact (div_le_iff₀ hh_pos).mp (by push_cast; linarith)
  · refine ⟨⟨N - 1, by omega⟩, ?_, ?_⟩
    · have hle : ((N - 1 : ℕ) : ℝ) ≤ t.1 / (T / (N : ℝ)) :=
        (Nat.cast_le.mpr (by omega : N - 1 ≤ Nat.floor (t.1 / (T / (N : ℝ))))).trans
          (Nat.floor_le (div_nonneg t.2.1 hh_pos.le))
      exact (le_div_iff₀ hh_pos).mp hle
    · change t.1 ≤ ((N - 1 + 1 : ℕ) : ℝ) * (T / (N : ℝ))
      rw [show N - 1 + 1 = N by omega]
      calc t.1 ≤ T := t.2.2
        _ = (N : ℝ) * (T / (N : ℝ)) := by field_simp [hNpos.ne']

/-- Exact zero-endpoint property: `pwLinearInterp T N φ 0 = φ 0`. -/
lemma pwLinearInterp_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (φ : C(Set.Icc (0 : ℝ) T, E)) :
    pwLinearInterp T N φ ⟨0, ⟨le_rfl, hT.le⟩⟩ = φ ⟨0, ⟨le_rfl, hT.le⟩⟩ := by
  have h := pwLinearInterp_on_cell hT hN φ ⟨0, by omega⟩
    (t := ⟨0, ⟨le_rfl, hT.le⟩⟩) (by simp) (by positivity)
  simpa using h

/-- Exact **sup-norm approximation bound** via grid-cell oscillation:
if `δ ≤ ‖φ - pwLinearInterp T N φ‖`, then some grid cell `[k h, (k+1) h]` has oscillation
`≥ δ / 2` from its left endpoint. -/
lemma pwLinearInterp_sub_ge_exists_inc {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (φ : C(Set.Icc (0 : ℝ) T, E))
    {δ : ℝ} (hδ : δ ≤ ‖φ - pwLinearInterp T N φ‖) :
    ∃ (k : Fin N) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) (T / (N : ℝ))),
      δ / 2 ≤ ‖φ ⟨(k.val : ℝ) * (T / (N : ℝ)) + s, by
        have h1 := unif_grid_mem hT.le hN k.val k.isLt.le
        have h2 := unif_grid_mem hT.le hN (k.val + 1) k.isLt
        have heq : ((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ)) =
            (k.val : ℝ) * (T / (N : ℝ)) + T / (N : ℝ) := by push_cast; ring
        exact ⟨by linarith [h1.1, hs.1], by linarith [h2.2, hs.2, heq]⟩⟩ -
        φ ⟨(k.val : ℝ) * (T / (N : ℝ)), unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ := by
  have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
  obtain ⟨t, _, ht_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
    (φ - pwLinearInterp T N φ).continuous.norm.continuousOn
  have ht_ge : δ ≤ ‖φ t - pwLinearInterp T N φ t‖ :=
    hδ.trans ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u ↦ ht_max (Set.mem_univ u))
  obtain ⟨k, ht1, ht2⟩ := exists_grid_cell hT hN t
  set h := T / (N : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  set tk := (k.val : ℝ) * h
  set tk1 := ((k.val + 1 : ℕ) : ℝ) * h
  set p_k : Set.Icc (0 : ℝ) T := ⟨tk, unif_grid_mem hT.le hN k.val k.isLt.le⟩
  set p_k1 : Set.Icc (0 : ℝ) T := ⟨tk1, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩
  set θ := (t.1 - tk) / h
  have hθ0 : 0 ≤ θ := div_nonneg (by linarith) hh_pos.le
  have hθ1 : θ ≤ 1 := by
    rw [div_le_one hh_pos]
    have : tk1 = tk + h := by dsimp [tk, tk1]; push_cast; ring
    linarith
  have hcell := pwLinearInterp_on_cell hT hN φ k ht1 ht2
  have hdiff : φ t - pwLinearInterp T N φ t =
      (φ t - φ p_k) - θ • (φ p_k1 - φ p_k) := by
    rw [hcell, sub_smul, one_smul, smul_sub]; abel
  have hbd : ‖φ t - pwLinearInterp T N φ t‖ ≤ ‖φ t - φ p_k‖ + ‖φ p_k1 - φ p_k‖ := by
    rw [hdiff]
    calc ‖(φ t - φ p_k) - θ • (φ p_k1 - φ p_k)‖
        ≤ ‖φ t - φ p_k‖ + ‖θ • (φ p_k1 - φ p_k)‖ := norm_sub_le _ _
      _ = ‖φ t - φ p_k‖ + θ * ‖φ p_k1 - φ p_k‖ := by rw [norm_smul, Real.norm_of_nonneg hθ0]
      _ ≤ ‖φ t - φ p_k‖ + 1 * ‖φ p_k1 - φ p_k‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right hθ1 (norm_nonneg _))
      _ = ‖φ t - φ p_k‖ + ‖φ p_k1 - φ p_k‖ := by ring
  by_cases h1 : δ / 2 ≤ ‖φ t - φ p_k‖
  · have hmem : tk + (t.1 - tk) ∈ Set.Icc (0 : ℝ) T := by simp [add_sub_cancel, t.2]
    refine ⟨k, t.1 - tk, ⟨by linarith, by
      have : tk1 = tk + h := by dsimp [tk, tk1]; push_cast; ring
      linarith⟩, ?_⟩
    have hsub_eq : (⟨tk + (t.1 - tk), hmem⟩ : Set.Icc (0 : ℝ) T) = t := Subtype.ext (by ring)
    exact hsub_eq.symm ▸ h1
  · have hmem : tk + h ∈ Set.Icc (0 : ℝ) T := by
      have : tk + h = tk1 := by dsimp [tk, tk1]; push_cast; ring
      rw [this]; exact p_k1.2
    refine ⟨k, h, ⟨hh_pos.le, le_rfl⟩, ?_⟩
    have h2 : δ / 2 ≤ ‖φ p_k1 - φ p_k‖ := by linarith
    have hsub_eq : (⟨tk + h, hmem⟩ : Set.Icc (0 : ℝ) T) = p_k1 :=
      Subtype.ext (by dsimp [tk, tk1, p_k1]; push_cast; ring)
    exact hsub_eq.symm ▸ h2

/-- **Exact Cameron–Martin energy bound for piecewise-linear interpolation** (both sides!):
`cmEnergy (pwLinearInterp T N φ) ≤ ∑ k : Fin N, ‖Δ_k φ‖² / (2 h) ≤ cmEnergy φ`! -/
theorem cmEnergy_pwLinearInterp_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) (φ : C(Set.Icc (0 : ℝ) T, E)) :
    let h := T / (N : ℝ)
    let gridEnergy : ℝ≥0∞ := ∑ k : Fin N,
      ENNReal.ofReal (‖φ ⟨((k.val + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ -
        φ ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ ^ 2 / (2 * h))
    cmEnergy (pwLinearInterp T N φ) ≤ gridEnergy ∧ gridEnergy ≤ cmEnergy φ := by
  intro h gridEnergy
  have hh_pos : 0 < h := by dsimp [h]; positivity
  let v (k : Fin N) : E :=
    h⁻¹ • (φ ⟨((k.val + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ -
      φ ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩)
  have hinc_eq_int : ∀ a b : Set.Icc (0 : ℝ) T,
      pwLinearInterp T N φ b - pwLinearInterp T N φ a =
        ∑ k : Fin N, (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) b.1 -
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) a.1) • v k := fun a b ↦ by
    rw [pwLinearInterp_apply hT.le, pwLinearInterp_apply hT.le, add_sub_add_left_eq_sub,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have he1 : (⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * h) T), clamp_mem_Icc hT.le _⟩ :
        Set.Icc (0 : ℝ) T) =
        ⟨((k.val + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ :=
      Subtype.ext (clamp_eq_self (unif_grid_mem hT.le hN (k.val + 1) k.isLt))
    have he2 : (⟨max 0 (min ((k.val : ℝ) * h) T), clamp_mem_Icc hT.le _⟩ :
        Set.Icc (0 : ℝ) T) =
        ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩ :=
      Subtype.ext (clamp_eq_self (unif_grid_mem hT.le hN k.val k.isLt.le))
    dsimp [v]
    rw [he1, he2, ← sub_smul, smul_smul, div_sub_div_same, div_eq_mul_inv]
  have hsum_ramp : ∀ a b : Set.Icc (0 : ℝ) T,
      ∑ k : Fin N, (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) b.1 -
        ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) a.1) = b.1 - a.1 := fun a b ↦ by
    have h1 : ∀ t : Set.Icc (0 : ℝ) T,
        ∑ k : Fin N, ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) t.1 = t.1 := fun t ↦ by
      obtain ⟨k, ht1, ht2⟩ := exists_grid_cell hT hN t
      have hlt : ∀ j : Fin N, j.val < k.val →
          ramp ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) t.1 = h := fun j hj ↦ by
        have hle1 : ((j.val + 1 : ℕ) : ℝ) * h ≤ (k.val : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j.val + 1 ≤ k.val)) hh_pos.le
        have hle2 : (j.val : ℝ) * h ≤ ((j.val + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le
        rw [ramp_of_le_right hle2 (hle1.trans ht1)]; push_cast; ring
      have heq_k : ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) t.1 =
          t.1 - (k.val : ℝ) * h := ramp_of_mem ht1 ht2
      have hgt : ∀ j : Fin N, k.val < j.val →
          ramp ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) t.1 = 0 := fun j hj ↦ by
        have hle1 : ((k.val + 1 : ℕ) : ℝ) * h ≤ (j.val : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k.val + 1 ≤ j.val)) hh_pos.le
        have hle2 : (j.val : ℝ) * h ≤ ((j.val + 1 : ℕ) : ℝ) * h :=
          mul_le_mul_of_nonneg_right (by push_cast; linarith) hh_pos.le
        rw [ramp_of_le_left hle2 (ht2.trans hle1)]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin N ↦ j.val < k.val)]
      have hfs : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val < k.val),
          ramp ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) t.1 = (k.val : ℝ) * h := by
        rw [Finset.sum_congr rfl fun j hj ↦ hlt j (Finset.mem_filter.mp hj).2, Finset.sum_const]
        have hcard : (Finset.univ.filter (fun j : Fin N ↦ j.val < k.val)).card = k.val := by
          refine (Finset.card_bij (fun j _ ↦ j.val) ?_ ?_ ?_).trans (Finset.card_range k.val)
          · intro j hj; exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
          · intro _ _ _ _ he; exact Fin.ext he
          · intro m hm; exact ⟨⟨m, by rw [Finset.mem_range] at hm; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hm⟩, rfl⟩
        rw [hcard, nsmul_eq_mul]
      have hfn : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬j.val < k.val),
          ramp ((j.val : ℝ) * h) (((j.val + 1 : ℕ) : ℝ) * h) t.1 = t.1 - (k.val : ℝ) * h := by
        rw [Finset.sum_eq_single k]
        · exact heq_k
        · intro j hj hjk
          have hgt' : k.val < j.val :=
            lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hj).2) (fun he ↦ hjk (Fin.ext he.symm))
          exact hgt j hgt'
        · intro hk; exfalso; exact hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, by simp⟩)
      rw [hfs, hfn]; ring
    rw [Finset.sum_sub_distrib, h1 b, h1 a]
  have hramp_diff_nn : ∀ (k : Fin N) (a b : Set.Icc (0 : ℝ) T), a.1 ≤ b.1 →
      0 ≤ ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) b.1 -
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) a.1 := fun k a b hab ↦ by
    unfold ramp
    exact sub_nonneg.mpr (max_le_max_left 0 (min_le_min_left _ (by linarith)))
  have hpair_le : ∀ a b : Set.Icc (0 : ℝ) T, a.1 < b.1 →
      ‖pwLinearInterp T N φ b - pwLinearInterp T N φ a‖ ^ 2 / (2 * (b.1 - a.1)) ≤
      (1 / 2 : ℝ) * ∑ k : Fin N,
        (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) b.1 -
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) a.1) * ‖v k‖ ^ 2 := fun a b hab ↦ by
    let w (k : Fin N) : ℝ :=
      ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) b.1 -
      ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) a.1
    have hw_nn : ∀ k : Fin N, 0 ≤ w k := fun k ↦ hramp_diff_nn k a b hab.le
    have hsw : ∑ k : Fin N, w k = b.1 - a.1 := hsum_ramp a b
    have hnorm : ‖pwLinearInterp T N φ b - pwLinearInterp T N φ a‖ ≤
        ∑ k : Fin N, w k * ‖v k‖ := by
      rw [hinc_eq_int a b]
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
        rw [norm_smul, Real.norm_of_nonneg (hw_nn k)])
    have hcs : (∑ k : Fin N, w k * ‖v k‖) ^ 2 ≤
        (∑ k : Fin N, w k) * (∑ k : Fin N, w k * ‖v k‖ ^ 2) := by
      have h' := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun k : Fin N ↦ Real.sqrt (w k))
        (fun k : Fin N ↦ Real.sqrt (w k) * ‖v k‖)
      have h1 : ∀ k : Fin N, Real.sqrt (w k) * (Real.sqrt (w k) * ‖v k‖) = w k * ‖v k‖ :=
        fun k ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hw_nn k)]
      have h2 : ∀ k : Fin N, Real.sqrt (w k) ^ 2 = w k := fun k ↦ Real.sq_sqrt (hw_nn k)
      have h3 : ∀ k : Fin N, (Real.sqrt (w k) * ‖v k‖) ^ 2 = w k * ‖v k‖ ^ 2 := fun k ↦ by
        rw [mul_pow, Real.sq_sqrt (hw_nn k)]
      simpa only [h1, h2, h3] using h'
    have hsq : ‖pwLinearInterp T N φ b - pwLinearInterp T N φ a‖ ^ 2 ≤
        (b.1 - a.1) * (∑ k : Fin N, w k * ‖v k‖ ^ 2) := by
      calc ‖pwLinearInterp T N φ b - pwLinearInterp T N φ a‖ ^ 2
          ≤ (∑ k : Fin N, w k * ‖v k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
        _ ≤ (∑ k : Fin N, w k) * (∑ k : Fin N, w k * ‖v k‖ ^ 2) := hcs
        _ = (b.1 - a.1) * (∑ k : Fin N, w k * ‖v k‖ ^ 2) := by rw [hsw]
    rw [div_le_iff₀ (by linarith : 0 < 2 * (b.1 - a.1))]; linarith
  have hreal_grid : (1 / 2 : ℝ) * ∑ k : Fin N, h * ‖v k‖ ^ 2 =
      ∑ k : Fin N,
        ‖φ ⟨((k.val + 1 : ℕ) : ℝ) * h, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ -
         φ ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ ^ 2 / (2 * h) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [v]
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hh_pos.le), mul_pow, inv_pow]
    field_simp [hh_pos.ne']
  constructor
  · refine iSup_le fun n ↦ iSup_le fun p ↦ ?_
    by_cases hsm : StrictMono (fun i : Fin (n + 1) ↦ (p i).1)
    · rw [ite_eq_left hsm]
      have hsum_le : ∑ i : Fin n, pairEnergy (pwLinearInterp T N φ) (p i.castSucc) (p i.succ) ≤
          ∑ i : Fin n, ENNReal.ofReal ((1 / 2 : ℝ) * ∑ k : Fin N,
            (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p i.succ).1 -
              ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p i.castSucc).1) *
            ‖v k‖ ^ 2) := Finset.sum_le_sum fun i _ ↦ by
        unfold pairEnergy
        have hlt : (p i.castSucc).1 < (p i.succ).1 := hsm Fin.castSucc_lt_succ
        rw [ite_eq_left hlt]
        exact ENNReal.ofReal_le_ofReal (hpair_le (p i.castSucc) (p i.succ) hlt)
      refine hsum_le.trans ?_
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦
        mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ ↦
          mul_nonneg (hramp_diff_nn k (p i.castSucc) (p i.succ)
            (hsm Fin.castSucc_lt_succ).le) (sq_nonneg _)))]
      have hswap : ∑ i : Fin n, (1 / 2 : ℝ) * ∑ k : Fin N,
            (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p i.succ).1 -
              ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p i.castSucc).1) *
            ‖v k‖ ^ 2 =
          (1 / 2 : ℝ) * ∑ k : Fin N,
            (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p (Fin.last n)).1 -
              ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p 0).1) * ‖v k‖ ^ 2 := by
        rw [← Finset.mul_sum, Finset.sum_comm]
        congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← Finset.sum_mul]; congr 1
        exact fin_sum_sub_telescope (fun i ↦
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p i).1)
      have hramp_le : ∀ k : Fin N,
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p (Fin.last n)).1 -
          ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p 0).1 ≤ h := fun k ↦ by
        have hhi : ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p (Fin.last n)).1 ≤ h := by
          unfold ramp
          refine max_le hh_pos.le (min_le_of_left_le (by push_cast; linarith))
        linarith [ramp_nonneg (a := (k.val : ℝ) * h) (b := ((k.val + 1 : ℕ) : ℝ) * h)
          (t := (p 0).1)]
      have htot : (1 / 2 : ℝ) * ∑ k : Fin N,
            (ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p (Fin.last n)).1 -
              ramp ((k.val : ℝ) * h) (((k.val + 1 : ℕ) : ℝ) * h) (p 0).1) * ‖v k‖ ^ 2 ≤
          (1 / 2 : ℝ) * ∑ k : Fin N, h * ‖v k‖ ^ 2 :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦
          mul_le_mul_of_nonneg_right (hramp_le k) (sq_nonneg _)) (by norm_num)
      rw [hswap]
      refine (ENNReal.ofReal_le_ofReal (htot.trans_eq hreal_grid)).trans_eq ?_
      exact ENNReal.ofReal_sum_of_nonneg fun k _ ↦ by positivity
    · rw [ite_eq_right hsm]; exact bot_le
  · let p : Fin (N + 1) → Set.Icc (0 : ℝ) T :=
      fun k ↦ ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val (Nat.lt_succ_iff.mp k.isLt)⟩
    have hsm : StrictMono (fun k : Fin (N + 1) ↦ (p k).1) := fun i j hij ↦
      mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh_pos
    have hge : gridEnergy = ∑ k : Fin N, pairEnergy φ (p k.castSucc) (p k.succ) := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      unfold pairEnergy
      have hlt : (p k.castSucc).1 < (p k.succ).1 := hsm Fin.castSucc_lt_succ
      rw [ite_eq_left hlt]; congr 2
      have hsub : (p k.succ).1 - (p k.castSucc).1 = h := by dsimp [p]; push_cast; ring
      rw [hsub]
    calc gridEnergy = ∑ k : Fin N, pairEnergy φ (p k.castSucc) (p k.succ) := hge
      _ = (if StrictMono (fun k : Fin (N + 1) ↦ (p k).1) then
            ∑ k : Fin N, pairEnergy φ (p k.castSucc) (p k.succ) else 0) := (ite_eq_left hsm).symm
      _ ≤ cmEnergy φ := le_iSup_of_le N (le_iSup_of_le p le_rfl)

/-- Exact **chi-square exponential moment** for a single standard Gaussian `Z ~ N(0, 1)`:
`∫ exp(θ z²) d(N(0, 1)) = (√(1 - 2 θ))⁻¹` for all `θ < 1/2`. -/
lemma mgf_sq_gaussianReal {θ : ℝ} (hθ : θ < 1 / 2) :
    ∫ z : ℝ, Real.exp (θ * z ^ 2) ∂gaussianReal 0 1 = (Real.sqrt (1 - 2 * θ))⁻¹ := by
  have h12 : 0 < 1 - 2 * θ := by linarith
  have hpos : 0 < (1 - 2 * θ) / 2 := by positivity
  rw [gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul
      (measurable_gaussianPDF 0 1) (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
  have hrew : (fun z : ℝ ↦ (gaussianPDF 0 1 z).toReal • Real.exp (θ * z ^ 2)) =
      fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * θ) / 2) * z ^ 2) := by
    ext z
    simp only [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, sub_zero, NNReal.coe_one,
      mul_one, mul_assoc]
    congr 1; rw [← Real.exp_add]; congr 1; ring
  rw [hrew, integral_const_mul, integral_gaussian ((1 - 2 * θ) / 2)]
  have hdiv : Real.pi / ((1 - 2 * θ) / 2) = (2 * Real.pi) / (1 - 2 * θ) := by
    field_simp [h12.ne']
  rw [hdiv, Real.sqrt_div (by positivity)]
  have hsq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsq, (Real.sqrt_pos.mpr h12).ne']

/-- Product-measure Tonelli identity for a finite product of measurable `ℝ≥0∞` functions. -/
private lemma lintegral_pi_prod_eq_prod {α : Type*} [MeasurableSpace α]
    {m : ℕ} (μ : Fin m → Measure α) [∀ i, SigmaFinite (μ i)]
    (f : Fin m → α → ℝ≥0∞) (hf : ∀ i, Measurable (f i)) :
    ∫⁻ x : Fin m → α, ∏ i : Fin m, f i (x i) ∂(Measure.pi μ) =
      ∏ i : Fin m, ∫⁻ a : α, f i a ∂(μ i) := by
  induction m with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, lintegral_const, one_mul, Measure.pi_univ]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) ↦ α) 0
    let mp := measurePreserving_piFinSuccAbove μ 0
    let g (p : α × (Fin n → α)) : ℝ≥0∞ := f 0 p.1 * ∏ i : Fin n, f i.succ (p.2 i)
    have hgm : Measurable g :=
      ((hf 0).comp measurable_fst).mul
        (Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp
          ((measurable_pi_apply i).comp measurable_snd))
    have hprod_m : Measurable (fun y : Fin n → α ↦ ∏ i : Fin n, f i.succ (y i)) :=
      Finset.measurable_prod _ fun i _ ↦ (hf i.succ).comp (measurable_pi_apply i)
    have hrew : (fun x : Fin (n + 1) → α ↦ ∏ i : Fin (n + 1), f i (x i)) =
        fun x ↦ g (e x) := by
      ext x; simp [g, e, Fin.prod_univ_succ, MeasurableEquiv.piFinSuccAbove, Fin.tail]
    have hmap : ∫⁻ x : Fin (n + 1) → α, g (e x) ∂Measure.pi μ =
        ∫⁻ p, g p ∂(Measure.pi μ).map e := (lintegral_map hgm e.measurable).symm
    rw [hrew, hmap, mp.map_eq, lintegral_prod _ hgm.aemeasurable]
    have hinner : ∀ a : α, ∫⁻ y : Fin n → α, g (a, y) ∂Measure.pi (fun i ↦ μ i.succ) =
        f 0 a * ∏ i : Fin n, ∫⁻ b : α, f i.succ b ∂μ i.succ := fun a ↦ by
      dsimp [g]; rw [lintegral_const_mul _ hprod_m,
        ih (fun i ↦ μ i.succ) (fun i ↦ f i.succ) (fun i ↦ hf i.succ)]
    have hinner' : ∀ a : α, ∫⁻ y : Fin n → α, g (a, y) ∂Measure.pi (fun j ↦ μ (Fin.succAbove 0 j)) =
        f 0 a * ∏ i : Fin n, ∫⁻ b : α, f i.succ b ∂μ i.succ := by
      simpa only [Fin.succAbove_zero] using hinner
    rw [lintegral_congr hinner']
    rw [lintegral_mul_const _ (hf 0), Fin.prod_univ_succ]

/-- Exact **chi-square Chernoff tail bound** for `m` independent standard Gaussians:
`ℙ(∑_{i : Fin m} Z_i² ≥ u) ≤ (√(1 - 2 θ))^{-m} * exp(-θ u)` for all `θ ∈ [0, 1/2)`. -/
lemma chiSq_tail_le {m : ℕ} {θ u : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1 / 2) :
    (Measure.pi fun _ : Fin m ↦ gaussianReal 0 1)
      {z : Fin m → ℝ | u ≤ ∑ i : Fin m, (z i) ^ 2} ≤
      ENNReal.ofReal ((Real.sqrt (1 - 2 * θ))⁻¹ ^ m * Real.exp (-θ * u)) := by
  let μ := Measure.pi fun _ : Fin m ↦ gaussianReal 0 1
  have h12 : 0 < 1 - 2 * θ := by linarith
  have hint_1d : Integrable (fun z : ℝ ↦ Real.exp (θ * z ^ 2)) (gaussianReal 0 1) := by
    rw [gaussianReal_of_var_ne_zero (0 : ℝ) one_ne_zero,
      integrable_withDensity_iff (measurable_gaussianPDF 0 1)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hrew : (fun z : ℝ ↦ Real.exp (θ * z ^ 2) * (gaussianPDF 0 1 z).toReal) =
        fun z : ℝ ↦ (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-((1 - 2 * θ) / 2) * z ^ 2) := by
      ext z
      simp only [toReal_gaussianPDF, gaussianPDFReal, sub_zero, NNReal.coe_one, mul_one]
      rw [mul_comm (Real.exp _), mul_assoc]; congr 1; rw [← Real.exp_add]; congr 1; ring
    rw [hrew]
    exact (integrable_exp_neg_mul_sq (by positivity : 0 < (1 - 2 * θ) / 2)).const_mul _
  have hlint_prod :
      ∫⁻ z : Fin m → ℝ, ENNReal.ofReal (Real.exp (θ * ∑ i : Fin m, (z i) ^ 2)) ∂μ =
      ENNReal.ofReal ((Real.sqrt (1 - 2 * θ))⁻¹ ^ m) := by
    have hrew : (fun z : Fin m → ℝ ↦ ENNReal.ofReal (Real.exp (θ * ∑ i : Fin m, (z i) ^ 2))) =
        fun z ↦ ∏ i : Fin m, ENNReal.ofReal (Real.exp (θ * (z i) ^ 2)) := by
      ext z; rw [Finset.mul_sum, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
    dsimp [μ]
    rw [hrew, lintegral_pi_prod_eq_prod (fun _ : Fin m ↦ gaussianReal 0 1)
      (fun _ a ↦ ENNReal.ofReal (Real.exp (θ * a ^ 2))) (fun _ ↦ by fun_prop)]
    have h1d : ∫⁻ a : ℝ, ENNReal.ofReal (Real.exp (θ * a ^ 2)) ∂gaussianReal 0 1 =
        ENNReal.ofReal ((Real.sqrt (1 - 2 * θ))⁻¹) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_1d (ae_of_all _ fun _ ↦ (Real.exp_pos _).le),
        mgf_sq_gaussianReal hθ1]
    simp only [h1d, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact (ENNReal.ofReal_pow (by positivity) m).symm
  have hmarkov : ENNReal.ofReal (Real.exp (θ * u)) *
      μ {z : Fin m → ℝ | u ≤ ∑ i : Fin m, (z i) ^ 2} ≤
      ∫⁻ z : Fin m → ℝ, ENNReal.ofReal (Real.exp (θ * ∑ i : Fin m, (z i) ^ 2)) ∂μ := by
    refine (mul_le_mul_of_nonneg_left (measure_mono fun z hz ↦ ?_) (by simp)).trans
      (mul_meas_ge_le_lintegral₀ (ENNReal.measurable_ofReal.comp
        (Real.continuous_exp.measurable.comp (measurable_const.mul
          (Finset.measurable_sum _ fun i _ ↦
            (measurable_pi_apply i).pow_const 2)))).aemeasurable _)
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hz hθ0))
  rw [hlint_prod] at hmarkov
  have hmul := mul_le_mul_of_nonneg_left hmarkov (by simp : 0 ≤ ENNReal.ofReal (Real.exp (-θ * u)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
    show -θ * u + θ * u = 0 by ring, Real.exp_zero, ENNReal.ofReal_one, one_mul,
    ← ENNReal.ofReal_mul (Real.exp_pos _).le, mul_comm] at hmul
  exact hmul

/-- Almost-sure vanishing at `t = 0` under `wienerPi d`. -/
lemma wienerPi_eval_zero_null (d : ℕ) (i : Fin d) :
    wienerPi d {ω : Fin d → C(ℝ≥0, ℝ) | ω i 0 ≠ 0} = 0 := by
  have hmp : MeasurePreserving (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) (wienerPi d) wienerMeasure :=
    measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
  have hm : MeasurableSet {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} :=
    (measurableSet_singleton (0 : ℝ)).compl.preimage (ContinuousMap.measurable_eval 0)
  rw [show {ω : Fin d → C(ℝ≥0, ℝ) | ω i 0 ≠ 0} =
      (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) ⁻¹' {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} from rfl,
    ← Measure.map_apply (measurable_pi_apply i) hm, hmp.map_eq]
  have hm0 : wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  have h := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) hm0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h
  simpa [Set.preimage] using h

/-- Joint law of the standardized uniform-grid increments of `wienerPi d`:
`((Δ_{k,i} ω) / √h)` has law `Measure.pi (fun _ : Fin d × Fin N ↦ N(0, 1))`. -/
lemma wienerPi_std_increments_hasLaw (d : ℕ) {T : ℝ} (hT : 0 < T) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ≥0 := Real.toNNReal (T / (N : ℝ))
    let g (k : Fin (N + 1)) : ℝ≥0 := (k.val : ℝ≥0) * h
    let Z (ω : Fin d → C(ℝ≥0, ℝ)) (p : Fin d × Fin N) : ℝ :=
      (Real.sqrt (h : ℝ))⁻¹ * (ω p.1 (g p.2.succ) - ω p.1 (g p.2.castSucc))
    (wienerPi d).map Z = Measure.pi (fun _ : Fin d × Fin N ↦ gaussianReal 0 1) := by
  intro h g Z
  have hh_pos : 0 < h := Real.toNNReal_pos.mpr (by positivity)
  have hh_coe_pos : 0 < (h : ℝ) := NNReal.coe_pos.mpr hh_pos
  have hmono : Monotone g := fun a b hab ↦
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hab) (by positivity)
  let f1d (w : C(ℝ≥0, ℝ)) (k : Fin N) : ℝ :=
    (Real.sqrt (h : ℝ))⁻¹ * (w (g k.succ) - w (g k.castSucc))
  have hcoord : ∀ _ : Fin d,
      wienerMeasure.map f1d = Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1) := fun _ ↦ by
    have hind : iIndepFun (fun (k : Fin N) (w : C(ℝ≥0, ℝ)) ↦ w (g k.succ) - w (g k.castSucc))
        wienerMeasure :=
      isBrownianReal_wienerMeasure.hasIndepIncrements N g hmono
    have hind_s : iIndepFun (fun (k : Fin N) (w : C(ℝ≥0, ℝ)) ↦ f1d w k) wienerMeasure :=
      hind.comp (fun _ x ↦ (Real.sqrt (h : ℝ))⁻¹ * x) (fun _ ↦ by fun_prop)
    have hm : ∀ k : Fin N, Measurable (fun w : C(ℝ≥0, ℝ) ↦ f1d w k) := fun k ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
    rw [(iIndepFun_iff_map_fun_eq_pi_map (fun k ↦ (hm k).aemeasurable)).mp hind_s]
    congr 1; funext k
    have hdiff_m : Measurable (fun w : C(ℝ≥0, ℝ) ↦ w (g k.succ) - w (g k.castSucc)) :=
      (ContinuousMap.measurable_eval (g k.succ)).sub (ContinuousMap.measurable_eval (g k.castSucc))
    have hsub : wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w (g k.succ) - w (g k.castSucc)) =
        gaussianReal 0 h := by
      have hl := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub
        (g k.succ) (g k.castSucc)).map_eq
      refine hl.trans ?_; congr 1; apply NNReal.coe_injective
      rw [coe_nndist, Real.dist_eq,
        abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hmono k.castSucc_le_succ))]
      dsimp [g]; push_cast; ring
    have hcomp : (fun w : C(ℝ≥0, ℝ) ↦ f1d w k) =
        (fun x : ℝ ↦ (Real.sqrt (h : ℝ))⁻¹ * x) ∘
          (fun w : C(ℝ≥0, ℝ) ↦ w (g k.succ) - w (g k.castSucc)) := rfl
    have hsm_m : Measurable (fun x : ℝ ↦ (Real.sqrt (h : ℝ))⁻¹ * x) := by fun_prop
    rw [hcomp, ← Measure.map_map hsm_m hdiff_m, hsub, gaussianReal_map_const_mul]
    congr 1
    · ring
    · apply NNReal.coe_injective
      rw [NNReal.coe_mul, NNReal.coe_mk, NNReal.coe_one, inv_pow,
        Real.sq_sqrt hh_coe_pos.le]
      field_simp [hh_coe_pos.ne']
  have hf1d_m : Measurable f1d :=
    measurable_pi_iff.mpr fun k ↦
      measurable_const.mul ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))
  let e : (Fin d → Fin N → ℝ) ≃ᵐ (Fin d × Fin N → ℝ) :=
    (MeasurableEquiv.curry (Fin d) (Fin N) ℝ).symm
  let liftF (ω : Fin d → C(ℝ≥0, ℝ)) (i : Fin d) : Fin N → ℝ := f1d (ω i)
  have hlift_m : Measurable liftF :=
    measurable_pi_iff.mpr fun i ↦ hf1d_m.comp (measurable_pi_apply i)
  have hZ_eq : Z = e ∘ liftF := by ext ω p; rfl
  rw [hZ_eq, ← Measure.map_map e.measurable hlift_m]
  have hpi : (wienerPi d).map liftF =
      Measure.pi (fun _ : Fin d ↦ Measure.pi (fun _ : Fin N ↦ gaussianReal 0 1)) := by
    dsimp [wienerPi, liftF]
    rw [Measure.pi_map_pi (fun _ ↦ hf1d_m.aemeasurable)]
    congr 1; funext i; exact hcoord i
  rw [hpi]
  have : IsProbabilityMeasure
      ((Measure.pi fun _ : Fin d ↦ Measure.pi fun _ : Fin N ↦ gaussianReal 0 1).map e) :=
    (Measure.isProbabilityMeasure_map_iff e.measurable.aemeasurable).mpr inferInstance
  let C : Set (Set (Fin d × Fin N → ℝ)) :=
    {u | ∃ s : Fin d × Fin N → Set ℝ, (∀ p, MeasurableSet (s p)) ∧ u = Set.univ.pi s}
  have hgen : (inferInstance : MeasurableSpace (Fin d × Fin N → ℝ)) =
      MeasurableSpace.generateFrom C := by
    rw [show (inferInstance : MeasurableSpace (Fin d × Fin N → ℝ)) =
      ⨆ p : Fin d × Fin N, MeasurableSpace.comap (fun f ↦ f p) inferInstance from rfl]
    refine le_antisymm (iSup_le fun p ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨t, ht, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨fun q ↦ if q = p then t else Set.univ, fun q ↦ by
          by_cases hqp : q = p <;> simp [hqp, ht], by ext f; simp [Set.mem_pi]⟩
    · rintro _ ⟨s, hs, rfl⟩; exact MeasurableSet.univ_pi hs
  have hpi_sys : IsPiSystem C := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    exact ⟨fun p ↦ s₁ p ∩ s₂ p, fun p ↦ (hs₁ p).inter (hs₂ p),
      by ext f; simp [Set.mem_pi, forall_and]⟩
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ Set.univ) hgen hpi_sys
    (by ext; simp) (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by ext; simp⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨s, hs, rfl⟩
  rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
  have hpre : e ⁻¹' Set.univ.pi s = Set.univ.pi (fun i ↦ Set.univ.pi fun k ↦ s (i, k)) := by
    ext f; simp [e, Set.mem_pi, Prod.forall]
  rw [hpre, Measure.pi_pi, Measure.pi_pi, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Measure.pi_pi]

/-- **Exponential approximation of `ε W` by piecewise-linear interpolation** on `wienerPi d`:
`ℙ(δ ≤ ‖ε W - Π_N(ε W)‖_∞) ≤ 2 d N * exp(-N δ² / (8 d T ε²))`! -/
theorem wienerPi_pwLinear_approx_tail_le {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {N : ℕ} (hN : 1 ≤ N) {δ ε : ℝ} (hδ : 0 < δ) (hε : 0 < ε) :
    wienerPi d {ω | δ ≤ ‖scaledWienerPath d T ε ω -
        pwLinearInterp T N (scaledWienerPath d T ε ω)‖} ≤
      ENNReal.ofReal (2 * (d : ℝ) * (N : ℝ) *
        Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  set h : ℝ := T / (N : ℝ)
  have hh_pos : 0 < h := by dsimp [h]; positivity
  set hnn : ℝ≥0 := Real.toNNReal h
  have hhnn_pos : 0 < hnn := Real.toNNReal_pos.mpr hh_pos
  have hhnn_coe : (hnn : ℝ) = h := Real.coe_toNNReal h hh_pos.le
  set lam : ℝ := δ / (2 * Real.sqrt (d : ℝ) * ε)
  have hlam_nn : 0 ≤ lam := by positivity
  let E_ki (k : Fin N) (i : Fin d) : Set (Fin d → C(ℝ≥0, ℝ)) :=
    {ω | ∃ s ∈ Set.Icc (0 : ℝ≥0) hnn,
      lam ≤ |ω i (Real.toNNReal ((k.val : ℝ) * h) + s) -
        ω i (Real.toNNReal ((k.val : ℝ) * h))|}
  have hsub : {ω : Fin d → C(ℝ≥0, ℝ) | δ ≤ ‖scaledWienerPath d T ε ω -
        pwLinearInterp T N (scaledWienerPath d T ε ω)‖} ⊆
      ⋃ k : Fin N, ⋃ i : Fin d, E_ki k i := by
    intro ω hω
    obtain ⟨k, s, hs, hge⟩ := pwLinearInterp_sub_ge_exists_inc hT hN (scaledWienerPath d T ε ω) hω
    have hex_i : ∃ i : Fin d, lam ≤
        |ω i (Real.toNNReal ((k.val : ℝ) * h + s)) - ω i (Real.toNNReal ((k.val : ℝ) * h))| := by
      by_contra hni; push Not at hni
      have hmem_s : (k.val : ℝ) * h + s ∈ Set.Icc (0 : ℝ) T := by
        have h1 := unif_grid_mem hT.le hN k.val k.isLt.le
        have h2 := unif_grid_mem hT.le hN (k.val + 1) k.isLt
        have heq : ((k.val + 1 : ℕ) : ℝ) * h = (k.val : ℝ) * h + h := by push_cast; ring
        exact ⟨by linarith [h1.1, hs.1], by linarith [h2.2, hs.2, heq]⟩
      have hsq : ‖scaledWienerPath d T ε ω ⟨(k.val : ℝ) * h + s, hmem_s⟩ -
          scaledWienerPath d T ε ω
            ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ ^ 2 < (δ / 2) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        have hterm : ∀ i : Fin d,
            ‖(scaledWienerPath d T ε ω ⟨(k.val : ℝ) * h + s, hmem_s⟩ -
              scaledWienerPath d T ε ω
                ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩) i‖ ^ 2 <
            (δ / (2 * Real.sqrt (d : ℝ))) ^ 2 := fun i ↦ by
          change |ε * ω i (Real.toNNReal ((k.val : ℝ) * h + s)) -
            ε * ω i (Real.toNNReal ((k.val : ℝ) * h))| ^ 2 < _
          rw [← mul_sub, abs_mul, abs_of_pos hε]
          have := mul_lt_mul_of_pos_left (hni i) hε
          have hsimp : ε * lam = δ / (2 * Real.sqrt (d : ℝ)) := by
            dsimp [lam]; field_simp [hε.ne']
          rw [hsimp] at this
          exact pow_lt_pow_left₀ this (by positivity) two_ne_zero
        have hsum := Finset.sum_lt_sum_of_nonempty
          (⟨⟨0, by omega⟩, Finset.mem_univ _⟩ : (Finset.univ : Finset (Fin d)).Nonempty)
          fun i _ ↦ hterm i
        refine hsum.trans_eq ?_
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          div_pow, mul_pow, Real.sq_sqrt hd_pos.le]
        field_simp [hd_pos.ne']
      nlinarith [norm_nonneg (scaledWienerPath d T ε ω ⟨(k.val : ℝ) * h + s, hmem_s⟩ -
        scaledWienerPath d T ε ω ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val k.isLt.le⟩)]
    obtain ⟨i, hi⟩ := hex_i
    refine Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨i, Real.toNNReal s,
      ⟨zero_le, Real.toNNReal_le_toNNReal hs.2⟩, ?_⟩⟩
    rwa [← Real.toNNReal_add (by positivity) hs.1]
  have hmeas_ki : ∀ (k : Fin N) (i : Fin d),
      wienerPi d (E_ki k i) ≤
        ENNReal.ofReal (2 * Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))) := by
    intro k i
    have hmp : MeasurePreserving (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) (wienerPi d) wienerMeasure :=
      measurePreserving_eval (fun _ : Fin d ↦ wienerMeasure) i
    let S_k : Set C(ℝ≥0, ℝ) :=
      {w : C(ℝ≥0, ℝ) | ∃ s ∈ Set.Icc (0 : ℝ≥0) hnn,
        lam ≤ |w (Real.toNNReal ((k.val : ℝ) * h) + s) -
          w (Real.toNNReal ((k.val : ℝ) * h))|}
    have hm : MeasurableSet S_k :=
      wiener_inc_sup_measurable (Real.toNNReal ((k.val : ℝ) * h)) hnn lam
    have heq : wienerPi d (E_ki k i) = wienerMeasure S_k := by
      rw [show E_ki k i = (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ω i) ⁻¹' S_k from rfl,
        ← Measure.map_apply (measurable_pi_apply i) hm, hmp.map_eq]
    rw [heq]
    have hreal := wiener_inc_sup_tail_le (Real.toNNReal ((k.val : ℝ) * h)) hhnn_pos hlam_nn
    have hne_top : wienerMeasure S_k ≠ ⊤ := measure_ne_top _ _
    rw [← ENNReal.ofReal_toReal hne_top]
    refine ENNReal.ofReal_le_ofReal (hreal.trans_eq ?_)
    congr 2; rw [hhnn_coe]; dsimp [lam, h]
    rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hd_pos.le]
    field_simp [hd_pos.ne', hN_pos.ne', hT.ne', hε.ne']; ring
  set q : ℝ := 2 * Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))
  calc wienerPi d _
      ≤ wienerPi d (⋃ k : Fin N, ⋃ i : Fin d, E_ki k i) := measure_mono hsub
    _ ≤ ∑ k : Fin N, wienerPi d (⋃ i : Fin d, E_ki k i) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ k : Fin N, ∑ i : Fin d, wienerPi d (E_ki k i) :=
        Finset.sum_le_sum fun k _ ↦ measure_iUnion_fintype_le _ _
    _ ≤ ∑ _k : Fin N, ∑ _i : Fin d, ENNReal.ofReal q :=
        Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun i _ ↦ hmeas_ki k i
    _ = ENNReal.ofReal (2 * (d : ℝ) * (N : ℝ) *
          Real.exp (-(N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        rw [show (N : ℝ≥0∞) = ENNReal.ofReal (N : ℝ) by simp,
          show (d : ℝ≥0∞) = ENNReal.ofReal (d : ℝ) by simp,
          ← ENNReal.ofReal_mul hd_pos.le, ← ENNReal.ofReal_mul hN_pos.le]
        congr 1; dsimp [q]; ring

/-- **Schilder's Theorem — Upper Bound on Closed Sets** ([dembozeitouni1998], Theorem 5.2.3)
in `C([0, T], ℝ^d)` under `wienerPi d`:
for every `d ≥ 1`, `T > 0`, and closed set `F ⊆ C([0, T], ℝ^d)`:
`limsup_{ε → 0⁺} ε² log ℙ(ε W ∈ F) ≤ -inf_{φ ∈ F} cmEnergy0 φ`.
This differs from [dembozeitouni1998] by stating the bound in `EReal` at speed `ε²`. -/
@[main_result, cite dembozeitouni1998
  "Theorem 5.2.3 (Schilder's theorem upper bound on closed sets)" (relation := adapted)]
theorem schilder_ldp_upper {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {F : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F) :
    Filter.limsup (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε F)) (𝓝[>] 0) ≤
      negRate (sInf (cmEnergy0 hT.le '' F)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set I0 := sInf (cmEnergy0 hT.le '' F)
  have hbound : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a < I0 →
      Filter.limsup (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε F)) (𝓝[>] 0) ≤
        ((-a : ℝ) : EReal) := by
    intro a ha ha_lt
    let K : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
      {φ | cmEnergy0 hT.le φ ≤ ENNReal.ofReal a}
    have hK_comp : IsCompact K := cmEnergy0_isGood d hT.le (ENNReal.ofReal a) ENNReal.ofReal_lt_top
    have hdisj : Disjoint K F := by
      rw [Set.disjoint_left]
      intro φ hφK hφF
      have : I0 ≤ cmEnergy0 hT.le φ := sInf_le ⟨φ, hφF, rfl⟩
      exact not_lt_of_ge (this.trans hφK) ha_lt
    have hsep : ∃ δ : ℝ, 0 < δ ∧ ∀ ψ ∈ K, ∀ φ ∈ F, δ ≤ ‖φ - ψ‖ := by
      have h0K : (0 : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) ∈ K := by
        change cmEnergy0 hT.le 0 ≤ ENNReal.ofReal a
        rw [cmEnergy0_zero hT.le]; exact bot_le
      have hcov : ∀ ψ ∈ K, ∃ r : ℝ, 0 < r ∧ ∀ φ ∈ F, 2 * r ≤ ‖φ - ψ‖ := fun ψ hψ ↦ by
        have hmem : ψ ∈ Fᶜ := Set.disjoint_left.mp hdisj hψ
        obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hF.isOpen_compl ψ hmem
        refine ⟨r / 2, half_pos hr, fun φ hφ ↦ ?_⟩
        by_contra hlt; push Not at hlt
        have : φ ∈ Metric.ball ψ r := by rw [Metric.mem_ball, dist_eq_norm]; linarith
        exact hball this hφ
      choose r hr_pos hr_sep using fun ψ : K ↦ hcov ψ.1 ψ.2
      obtain ⟨s, hs⟩ := hK_comp.elim_finite_subcover
        (fun ψ : K ↦ Metric.ball ψ.1 (r ψ))
        (fun _ ↦ Metric.isOpen_ball)
        (fun ψ hψ ↦ Set.mem_iUnion.mpr ⟨⟨ψ, hψ⟩, Metric.mem_ball_self (hr_pos _)⟩)
      have hs_ne : s.Nonempty := by
        obtain ⟨ψ, hψs, _⟩ := Set.mem_iUnion₂.mp (hs h0K); exact ⟨ψ, hψs⟩
      refine ⟨s.inf' hs_ne r, (Finset.lt_inf'_iff hs_ne).mpr fun ψ _ ↦ hr_pos ψ,
        fun ψ hψ φ hφ ↦ ?_⟩
      obtain ⟨χ, hχs, hdist⟩ := Set.mem_iUnion₂.mp (hs hψ)
      have h1 : 2 * r χ ≤ ‖φ - χ.1‖ := hr_sep χ φ hφ
      have h2 : ‖ψ - χ.1‖ < r χ := by simpa [Metric.mem_ball, dist_eq_norm] using hdist
      have h3 : ‖φ - χ.1‖ ≤ ‖φ - ψ‖ + ‖ψ - χ.1‖ := by
        simpa [sub_add_sub_cancel] using norm_add_le (φ - ψ) (ψ - χ.1)
      have h4 : s.inf' hs_ne r ≤ r χ := Finset.inf'_le r hχs
      linarith
    obtain ⟨δ, hδ, hδ_sep⟩ := hsep
    obtain ⟨N, hN_ge⟩ := exists_nat_ge (max 1 (8 * (d : ℝ) * T * a / δ ^ 2))
    have hN : 1 ≤ N := by
      have : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
      exact_mod_cast this
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
    have hN_rate : a ≤ (N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T) := by
      have h1 : 8 * (d : ℝ) * T * a / δ ^ 2 ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
      rw [div_le_iff₀ (by positivity)] at h1
      rw [le_div_iff₀ (by positivity)]; linarith
    have htheta : ∀ θ : ℝ, 0 < θ → θ < 1 / 2 →
        Filter.limsup (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε F)) (𝓝[>] 0) ≤
          ((-(2 * θ * a) : ℝ) : EReal) := fun θ hθ0 hθ1 ↦ by
      have h12 : 0 < 1 - 2 * θ := by linarith
      set c₁ : ℝ := 2 * (d : ℝ) * (N : ℝ)
      set b₁ : ℝ := (N : ℝ) * δ ^ 2 / (8 * (d : ℝ) * T)
      set c₂ : ℝ := (Real.sqrt (1 - 2 * θ))⁻¹ ^ (d * N)
      set b₂ : ℝ := 2 * θ * a
      have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
      have hc₂ : 0 < c₂ := by dsimp [c₂]; positivity
      have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          scaledLogProb ε (scaledWienerLaw d T ε F) ≤
            max (scaledLogProb ε (ENNReal.ofReal (c₁ * Real.exp (-b₁ / ε ^ 2))))
                (scaledLogProb ε (ENNReal.ofReal (c₂ * Real.exp (-b₂ / ε ^ 2)))) +
              ((ε ^ 2 * Real.log 2 : ℝ) : EReal) := by
        filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
        have hmap : scaledWienerLaw d T ε F =
            wienerPi d {ω | scaledWienerPath d T ε ω ∈ F} :=
          Measure.map_apply (measurable_scaledWienerPath d T ε) hF.measurableSet
        rw [hmap]
        let A_app : Set (Fin d → C(ℝ≥0, ℝ)) :=
          {ω | δ ≤ ‖scaledWienerPath d T ε ω - pwLinearInterp T N (scaledWienerPath d T ε ω)‖}
        let hnn : ℝ≥0 := Real.toNNReal (T / (N : ℝ))
        have hhnn_coe : (hnn : ℝ) = T / (N : ℝ) := Real.coe_toNNReal _ (by positivity)
        let g (k : Fin (N + 1)) : ℝ≥0 := (k.val : ℝ≥0) * hnn
        let Z (ω : Fin d → C(ℝ≥0, ℝ)) (p : Fin d × Fin N) : ℝ :=
          (Real.sqrt (hnn : ℝ))⁻¹ * (ω p.1 (g p.2.succ) - ω p.1 (g p.2.castSucc))
        let A_chi : Set (Fin d → C(ℝ≥0, ℝ)) :=
          {ω | 2 * a / ε ^ 2 ≤ ∑ p : Fin d × Fin N, (Z ω p) ^ 2}
        let A_zero : Set (Fin d → C(ℝ≥0, ℝ)) := ⋃ i : Fin d, {ω | ω i 0 ≠ 0}
        have hzero : wienerPi d A_zero = 0 :=
          measure_iUnion_null fun i ↦ wienerPi_eval_zero_null d i
        have hsub : {ω | scaledWienerPath d T ε ω ∈ F} ⊆ A_app ∪ A_chi ∪ A_zero := by
          intro ω hωF
          by_cases hz : ω ∈ A_zero
          · exact Or.inr hz
          · left
            by_cases happ : ω ∈ A_app
            · exact Or.inl happ
            · right
              have hlt : ‖scaledWienerPath d T ε ω -
                  pwLinearInterp T N (scaledWienerPath d T ε ω)‖ < δ := not_le.mp happ
              have hnotK : pwLinearInterp T N (scaledWienerPath d T ε ω) ∉ K := fun hmem ↦
                not_le_of_gt hlt (hδ_sep _ hmem _ hωF)
              have hω0 : ∀ i : Fin d, ω i 0 = 0 := by
                by_contra hne; push Not at hne; obtain ⟨i, hi⟩ := hne
                exact hz (Set.mem_iUnion.mpr ⟨i, hi⟩)
              have h0 : pwLinearInterp T N (scaledWienerPath d T ε ω) ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
                rw [pwLinearInterp_zero hT hN]
                ext i; simp [scaledWienerPath, hω0 i]
              have hE_gt : ENNReal.ofReal a <
                  cmEnergy (pwLinearInterp T N (scaledWienerPath d T ε ω)) := by
                by_contra hle; push Not at hle
                exact hnotK (by
                  change cmEnergy0 hT.le _ ≤ _
                  rw [cmEnergy0, ite_eq_left h0]; exact hle)
              have hgrid_gt := lt_of_lt_of_le hE_gt
                (cmEnergy_pwLinearInterp_le hT hN (scaledWienerPath d T ε ω)).1
              have hsum_eq : ∑ k : Fin N,
                  ENNReal.ofReal (‖scaledWienerPath d T ε ω
                      ⟨((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ)),
                        unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ -
                    scaledWienerPath d T ε ω
                      ⟨(k.val : ℝ) * (T / (N : ℝ)),
                        unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ ^ 2 / (2 * (T / (N : ℝ)))) =
                  ENNReal.ofReal ((ε ^ 2 / 2) * ∑ p : Fin d × Fin N, (Z ω p) ^ 2) := by
                rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
                congr 1
                rw [Fintype.sum_prod_type_right, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ ↦ ?_
                rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                have hg_eq : ∀ m : Fin (N + 1), (g m : ℝ) = (m.val : ℝ) * (T / (N : ℝ)) :=
                  fun m ↦ by dsimp [g]; simp [hhnn_coe]
                change |ε * ω i (Real.toNNReal (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ)))) -
                  ε * ω i (Real.toNNReal ((k.val : ℝ) * (T / (N : ℝ))))| ^ 2 /
                    (2 * (T / (N : ℝ))) =
                  (ε ^ 2 / 2) *
                    ((Real.sqrt (hnn : ℝ))⁻¹ * (ω i (g k.succ) - ω i (g k.castSucc))) ^ 2
                have h1 : Real.toNNReal (((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ))) = g k.succ := by
                  apply NNReal.coe_injective
                  rw [Real.coe_toNNReal _ (by positivity), hg_eq k.succ]; rfl
                have h2 : Real.toNNReal ((k.val : ℝ) * (T / (N : ℝ))) = g k.castSucc := by
                  apply NNReal.coe_injective
                  rw [Real.coe_toNNReal _ (by positivity), hg_eq k.castSucc]; rfl
                rw [h1, h2, ← mul_sub, abs_mul, abs_of_pos hε, mul_pow, sq_abs, mul_pow, inv_pow,
                  Real.sq_sqrt (by rw [hhnn_coe]; positivity)]
                change ε ^ 2 * (ω i (g k.succ) - ω i (g k.castSucc)) ^ 2 /
                    (2 * (T / (N : ℝ))) =
                  ε ^ 2 / 2 * ((hnn : ℝ)⁻¹ * (ω i (g k.succ) - ω i (g k.castSucc)) ^ 2)
                rw [hhnn_coe]; field_simp [(by positivity : (0 : ℝ) < T / (N : ℝ)).ne']
              rw [hsum_eq] at hgrid_gt
              have hpos_rhs : 0 < (ε ^ 2 / 2) * ∑ p : Fin d × Fin N, (Z ω p) ^ 2 := by
                by_contra hnp; push Not at hnp
                rw [ENNReal.ofReal_of_nonpos hnp] at hgrid_gt
                exact not_lt_of_ge bot_le hgrid_gt
              have hr : a < (ε ^ 2 / 2) * ∑ p : Fin d × Fin N, (Z ω p) ^ 2 :=
                (ENNReal.ofReal_lt_ofReal_iff hpos_rhs).mp hgrid_gt
              change 2 * a / ε ^ 2 ≤ _
              rw [div_le_iff₀ (by positivity)]; linarith
        have hle_app : wienerPi d A_app ≤ ENNReal.ofReal (c₁ * Real.exp (-b₁ / ε ^ 2)) := by
          have := wienerPi_pwLinear_approx_tail_le hd hT hN hδ hε
          refine this.trans_eq ?_; congr 2; dsimp [b₁]; ring
        have hle_chi : wienerPi d A_chi ≤ ENNReal.ofReal (c₂ * Real.exp (-b₂ / ε ^ 2)) := by
          have hZm : Measurable Z := measurable_pi_iff.mpr fun p ↦
            measurable_const.mul
              (((ContinuousMap.measurable_eval _).comp (measurable_pi_apply p.1)).sub
               ((ContinuousMap.measurable_eval _).comp (measurable_pi_apply p.1)))
          have hlaw := wienerPi_std_increments_hasLaw d hT hN
          let S_chi : Set (Fin d × Fin N → ℝ) :=
            {z | 2 * a / ε ^ 2 ≤ ∑ p : Fin d × Fin N, (z p) ^ 2}
          have hmS : MeasurableSet S_chi :=
            measurableSet_le measurable_const (Finset.measurable_sum _ fun p _ ↦
              (measurable_pi_apply p).pow_const 2)
          have hA_eq : wienerPi d A_chi =
              (Measure.pi fun _ : Fin d × Fin N ↦ gaussianReal 0 1) S_chi := by
            rw [show A_chi = Z ⁻¹' S_chi from rfl, ← Measure.map_apply hZm hmS, hlaw]
          rw [hA_eq]
          let eqv : (Fin d × Fin N) ≃ Fin (d * N) := finProdFinEquiv
          let me : (Fin d × Fin N → ℝ) ≃ᵐ (Fin (d * N) → ℝ) :=
            MeasurableEquiv.piCongrLeft (fun _ : Fin (d * N) ↦ ℝ) eqv
          have hmp : MeasurePreserving me
              (Measure.pi fun _ : Fin d × Fin N ↦ gaussianReal 0 1)
              (Measure.pi fun _ : Fin (d * N) ↦ gaussianReal 0 1) :=
            (measurePreserving_piCongrLeft (fun _ : Fin (d * N) ↦ gaussianReal 0 1) eqv)
          let S_flat : Set (Fin (d * N) → ℝ) :=
            {w | 2 * a / ε ^ 2 ≤ ∑ j : Fin (d * N), (w j) ^ 2}
          have hmSf : MeasurableSet S_flat :=
            measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ ↦
              (measurable_pi_apply j).pow_const 2)
          have hchi_eq : (Measure.pi fun _ : Fin d × Fin N ↦ gaussianReal 0 1) S_chi =
              (Measure.pi fun _ : Fin (d * N) ↦ gaussianReal 0 1) S_flat := by
            rw [← hmp.map_eq, Measure.map_apply me.measurable hmSf]
            congr 1; ext z; simp only [S_chi, S_flat, Set.mem_preimage, Set.mem_ofPred_eq]
            have hsum_eq : ∑ j : Fin (d * N), (me z j) ^ 2 =
                ∑ p : Fin d × Fin N, (z p) ^ 2 := by
              rw [← eqv.sum_comp]; refine Finset.sum_congr rfl fun p _ ↦ ?_
              simp [me, MeasurableEquiv.piCongrLeft, Equiv.piCongrLeft]
            rw [hsum_eq]
          rw [hchi_eq]
          refine (chiSq_tail_le (m := d * N) hθ0.le hθ1 (u := 2 * a / ε ^ 2)).trans_eq ?_
          congr 2; dsimp [b₂]; ring
        have hsum_le : wienerPi d {ω | scaledWienerPath d T ε ω ∈ F} ≤
            ENNReal.ofReal (c₁ * Real.exp (-b₁ / ε ^ 2)) +
            ENNReal.ofReal (c₂ * Real.exp (-b₂ / ε ^ 2)) := by
          calc wienerPi d {ω | scaledWienerPath d T ε ω ∈ F}
              ≤ wienerPi d (A_app ∪ A_chi ∪ A_zero) := measure_mono hsub
            _ ≤ wienerPi d (A_app ∪ A_chi) + wienerPi d A_zero := measure_union_le _ _
            _ = wienerPi d (A_app ∪ A_chi) := by rw [hzero, add_zero]
            _ ≤ wienerPi d A_app + wienerPi d A_chi := measure_union_le _ _
            _ ≤ _ := add_le_add hle_app hle_chi
        exact (scaledLogProb_mono (ENNReal.add_ne_top.mpr
          ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩) hsum_le).trans
          (scaledLogProb_add_le ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      refine (limsup_le_limsup hev (by isBoundedDefault) (by isBoundedDefault)).trans ?_
      have hmax_le := limsup_add_le_max_exp
        (limsup_scaledLogProb_exp_le (b := b₁) hc₁)
        (limsup_scaledLogProb_exp_le (b := b₂) hc₂)
      refine hmax_le.trans ?_
      have hle_b : b₂ ≤ b₁ := by
        dsimp [b₂, b₁]
        have : 2 * θ ≤ 1 := by linarith
        nlinarith [hN_rate, ha]
      have : max (-b₁) (-b₂) = -b₂ := max_eq_right (by linarith)
      rw [this]
    refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    cases z using EReal.rec with
    | bot => exact absurd hz (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r =>
      have hr : -a < r := EReal.coe_lt_coe_iff.mp hz
      by_cases ha0 : a = 0
      · subst ha0
        have hle0 : Filter.limsup (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε F))
            (𝓝[>] 0) ≤ (0 : EReal) :=
          limsup_le_of_le (f := 𝓝[>] (0 : ℝ)) (by isBoundedDefault)
            (Eventually.of_forall fun ε ↦ scaledLogProb_nonpos prob_le_one)
        exact hle0.trans (EReal.coe_le_coe_iff.mpr (by linarith))
      · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        set θ : ℝ := max (1 / 4) ((1 / 2) - (r + a) / (4 * a))
        have hθ0 : 0 < θ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
        have hθ1 : θ < 1 / 2 := max_lt (by norm_num) (by
          have : 0 < (r + a) / (4 * a) := div_pos (by linarith) (by positivity)
          linarith)
        refine (htheta θ hθ0 hθ1).trans (EReal.coe_le_coe_iff.mpr ?_)
        have : (1 / 2) - (r + a) / (4 * a) ≤ θ := le_max_right _ _
        have hmul := mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ 2 * a)
        have hsimp : ((1 / 2) - (r + a) / (4 * a)) * (2 * a) = a - (r + a) / 2 := by
          field_simp [ha_pos.ne']; ring
        linarith
  unfold negRate
  split_ifs with htop
  · refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
    cases z using EReal.rec with
    | bot => exact absurd hz (not_lt_of_ge bot_le)
    | top => exact le_top
    | coe r =>
      have : ENNReal.ofReal (max 0 (-r)) < I0 := by rw [htop]; exact ENNReal.ofReal_lt_top
      exact (hbound (max 0 (-r)) (le_max_left _ _) this).trans
        (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right (0 : ℝ) (-r)]))
  · by_cases hI0 : I0.toReal = 0
    · rw [hI0, neg_zero, EReal.coe_zero]
      exact limsup_le_of_le (f := 𝓝[>] (0 : ℝ)) (by isBoundedDefault)
        (Eventually.of_forall fun ε ↦ scaledLogProb_nonpos prob_le_one)
    · have hpos : 0 < I0.toReal := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hI0)
      refine le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_
      cases z using EReal.rec with
      | bot => exact absurd hz (not_lt_of_ge bot_le)
      | top => exact le_top
      | coe r =>
        have hr : -I0.toReal < r := EReal.coe_lt_coe_iff.mp hz
        set a : ℝ := max 0 (-r)
        have ha_nn : 0 ≤ a := le_max_left _ _
        have ha_lt : a < I0.toReal := max_lt hpos (by linarith)
        have ha_lt' : ENNReal.ofReal a < I0 := by
          rw [← ENNReal.ofReal_toReal htop]
          exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ha_lt
        exact (hbound a ha_nn ha_lt').trans
          (EReal.coe_le_coe_iff.mpr (by linarith [le_max_right (0 : ℝ) (-r)]))

/-- Reusable finite-dimensional cylinder extensionality for probability measures on `C(ℝ≥0, ℝ)`. -/
private lemma wienerMeasure_ext_finset {m₁ m₂ : Measure C(ℝ≥0, ℝ)} [IsProbabilityMeasure m₁]
    (h : ∀ (S : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ), (∀ s ∈ S, MeasurableSet (B s)) →
      m₁ {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =
      m₂ {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s}) : m₁ = m₂ := by
  let Cyl : Set (Set C(ℝ≥0, ℝ)) :=
    {u | ∃ (S : Finset ℝ≥0) (B : ℝ≥0 → Set ℝ),
      (∀ s ∈ S, MeasurableSet (B s)) ∧ u = {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s}}
  have hgen : (inferInstance : MeasurableSpace C(ℝ≥0, ℝ)) = MeasurableSpace.generateFrom Cyl := by
    rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval]
    refine le_antisymm (iSup_le fun s ↦ ?_) (MeasurableSpace.generateFrom_le ?_)
    · rintro _ ⟨A, hA, rfl⟩
      exact MeasurableSpace.measurableSet_generateFrom
        ⟨{s}, fun _ ↦ A, fun _ _ ↦ hA, by ext w; simp⟩
    · rintro _ ⟨S, B, hB, rfl⟩
      rw [show {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =
          ⋂ s ∈ S, (fun w : C(ℝ≥0, ℝ) ↦ w s) ⁻¹' B s by ext w; simp]
      exact Finset.measurableSet_biInter S fun s hs ↦
        MeasurableSpace.le_def.mp (le_iSup (fun s : ℝ≥0 ↦
          MeasurableSpace.comap (fun w : C(ℝ≥0, ℝ) ↦ w s) inferInstance) s) _
          ⟨B s, hB s hs, rfl⟩
  have hpi : IsPiSystem Cyl := by
    rintro _ ⟨S₁, B₁, hB₁, rfl⟩ _ ⟨S₂, B₂, hB₂, rfl⟩ _
    refine ⟨S₁ ∪ S₂, fun s ↦ (if s ∈ S₁ then B₁ s else Set.univ) ∩
        (if s ∈ S₂ then B₂ s else Set.univ), fun s _ ↦ ?_, ?_⟩
    · refine MeasurableSet.inter ?_ ?_
      · split_ifs with h1 <;> [exact hB₁ s h1; exact MeasurableSet.univ]
      · split_ifs with h2 <;> [exact hB₂ s h2; exact MeasurableSet.univ]
    · ext w; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Finset.mem_union]
      constructor
      · rintro ⟨h1, h2⟩ s _
        exact ⟨by split_ifs with hs1 <;> [exact h1 s hs1; trivial],
               by split_ifs with hs2 <;> [exact h2 s hs2; trivial]⟩
      · intro hall
        exact ⟨fun s hs1 ↦ by simpa [hs1] using (hall s (Or.inl hs1)).1,
               fun s hs2 ↦ by simpa [hs2] using (hall s (Or.inr hs2)).2⟩
  refine Measure.ext_of_generateFrom_of_iUnion Cyl (fun _ : ℕ ↦ Set.univ) hgen hpi
    (Set.iUnion_const Set.univ) (fun _ ↦ ⟨∅, fun _ ↦ Set.univ, by simp, by ext; simp⟩)
    (fun _ ↦ measure_ne_top _ _) ?_
  rintro _ ⟨S, B, hB, rfl⟩
  exact h S B hB

/-- Telescoping sum over a subinterval `[j₁, j₂)` of `Fin K`. -/
private lemma fin_interval_telescope {K : ℕ} (f : Fin (K + 1) → ℝ)
    {j₁ j₂ : Fin (K + 1)} (hlt : j₁.val ≤ j₂.val) :
    ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
      (f j.succ - f j.castSucc) = f j₂ - f j₁ := by
  have hsub : ∀ d : ℕ, (hd : d ≤ j₂.val - j₁.val) →
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₁.val + d),
        (f j.succ - f j.castSucc) = f ⟨j₁.val + d, by omega⟩ - f j₁ := by
    intro d hd; induction d with
    | zero =>
      have hf0 : Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₁.val + 0) = ∅ := by
        ext j; simp
      rw [hf0, Finset.sum_empty]
      have : (⟨j₁.val + 0, by omega⟩ : Fin (K + 1)) = j₁ := Fin.ext (Nat.add_zero _)
      rw [this, sub_self]
    | succ r ih =>
      let idx : Fin K := ⟨j₁.val + r, by omega⟩
      have hf' : Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₁.val + (r + 1)) =
          insert idx (Finset.univ.filter fun j : Fin K ↦
            j₁.val ≤ j.val ∧ j.val < j₁.val + r) := by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨h1, h2⟩
          by_cases he : j.val = j₁.val + r
          · exact Or.inl (Fin.ext he)
          · exact Or.inr ⟨h1, by omega⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨Nat.le_add_right _ _, by change j₁.val + r < j₁.val + (r + 1); omega⟩
          · exact ⟨h1, by omega⟩
      rw [hf', Finset.sum_insert (by simp [idx]), ih (by omega)]
      have hs : idx.succ = ⟨j₁.val + (r + 1), by omega⟩ := by
        apply Fin.ext; dsimp [idx]; omega
      have hc : idx.castSucc = ⟨j₁.val + r, by omega⟩ := Fin.ext rfl
      rw [hs, hc]; ring
  have hfin := hsub (j₂.val - j₁.val) le_rfl
  have heq_f : (⟨j₁.val + (j₂.val - j₁.val), by omega⟩ : Fin (K + 1)) = j₂ :=
    Fin.ext (Nat.add_sub_of_le hlt)
  have heq_set : Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₂.val) =
      Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₁.val + (j₂.val - j₁.val)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [show j₁.val + (j₂.val - j₁.val) = j₂.val by omega]
  rw [heq_set, hfin, heq_f]

private lemma wienerMeasure_eval_zero_null :
    wienerMeasure {w : C(ℝ≥0, ℝ) | w 0 ≠ 0} = 0 := by
  have hm0 : wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w 0) = Measure.dirac 0 := by
    simpa using (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_eval 0).map_eq
  have h' := congrArg (fun ν : Measure ℝ ↦ ν {0}ᶜ) hm0
  rw [Measure.map_apply (ContinuousMap.measurable_eval 0)
    (measurableSet_singleton 0).compl] at h'
  simpa [Set.preimage] using h'

/-- Helper: extract a sorted finite grid `u : Fin (K + 1) → ℝ≥0` with `u 0 = 0` containing `G₀`. -/
private lemma exists_sorted_grid (G₀ : Finset ℝ≥0) :
    ∃ (K : ℕ) (u : Fin (K + 1) → ℝ≥0),
      u 0 = 0 ∧ StrictMono u ∧ ∀ x ∈ G₀, ∃ j : Fin (K + 1), u j = x := by
  let G : Finset ℝ≥0 := insert 0 G₀
  have hG_pos : 0 < G.card := Finset.card_pos.mpr ⟨0, Finset.mem_insert_self _ _⟩
  let K : ℕ := G.card - 1
  have hcard : G.card = K + 1 := by omega
  let u : Fin (K + 1) → ℝ≥0 := G.orderEmbOfFin hcard
  have hu_mono : StrictMono u := (G.orderEmbOfFin hcard).strictMono
  have hrange : Set.range u = (G : Set ℝ≥0) := Finset.range_orderEmbOfFin G hcard
  have hmem_u : ∀ x ∈ G, ∃ j : Fin (K + 1), u j = x := fun x hx ↦ by
    have : x ∈ Set.range u := by rw [hrange]; exact hx
    exact this
  have hu0 : u 0 = 0 := by
    obtain ⟨j, hj⟩ := hmem_u 0 (Finset.mem_insert_self _ _)
    exact le_antisymm ((hu_mono.monotone (Fin.zero_le j)).trans_eq hj) (by simp)
  exact ⟨K, u, hu0, hu_mono, fun x hx ↦ hmem_u x (Finset.mem_insert_of_mem hx)⟩

/-- Helper: build cylinder preimage description for a grid `u` containing `S`. -/
private lemma cylinder_recon_ae {S : Finset ℝ≥0} {B : ℝ≥0 → Set ℝ}
    (hB : ∀ s ∈ S, MeasurableSet (B s))
    {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu0 : u 0 = 0)
    (hS_u : ∀ s ∈ S, ∃ j : Fin (K + 1), u j = s) :
    let Δ (w : C(ℝ≥0, ℝ)) (j : Fin K) : ℝ := w (u j.succ) - w (u j.castSucc)
    let recon (y : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
      ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r.val < j.val), y r
    let B_vec : Set (Fin K → ℝ) :=
      {y | ∀ s ∈ S, ∀ j : Fin (K + 1), u j = s → recon y j ∈ B s}
    MeasurableSet B_vec ∧
    (∀ (w : C(ℝ≥0, ℝ)), w 0 = 0 → ∀ j : Fin (K + 1), recon (Δ w) j = w (u j)) ∧
    ({w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =ᵐ[wienerMeasure] Δ ⁻¹' B_vec) := by
  intro Δ recon B_vec
  have hB_vec_m : MeasurableSet B_vec := by
    rw [show B_vec = ⋂ s ∈ S, ⋂ j : Fin (K + 1),
        if u j = s then (fun y ↦ recon y j) ⁻¹' B s else Set.univ by
      ext y; simp only [B_vec, Set.mem_ofPred_eq, Set.mem_iInter]
      constructor
      · intro hy s hs j; split_ifs with h' <;> [exact hy s hs j h'; trivial]
      · intro hy s hs j h'; simpa [h'] using hy s hs j]
    refine Finset.measurableSet_biInter S fun s hs ↦ MeasurableSet.iInter fun j ↦ ?_
    split_ifs
    · exact (hB s hs).preimage (Finset.measurable_sum _ fun r _ ↦ measurable_pi_apply r)
    · exact MeasurableSet.univ
  have hrecon_eq : ∀ (w : C(ℝ≥0, ℝ)), w 0 = 0 → ∀ j : Fin (K + 1),
      recon (Δ w) j = w (u j) := fun w hw0 j ↦ by
    have htele := fin_interval_telescope (fun k : Fin (K + 1) ↦ w (u k)) (j₁ := 0) (j₂ := j)
      (Nat.zero_le _)
    have hfilt : Finset.univ.filter (fun r : Fin K ↦ (0 : Fin (K + 1)).val ≤ r.val ∧
        r.val < j.val) = Finset.univ.filter (fun r : Fin K ↦ r.val < j.val) := by
      ext r; simp
    rw [hfilt] at htele
    dsimp [recon, Δ]
    rw [htele, hu0, hw0, sub_zero]
  have hae : {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =ᵐ[wienerMeasure] Δ ⁻¹' B_vec := by
    have h0_ae : ∀ᵐ w ∂wienerMeasure, w 0 = 0 := by
      rw [ae_iff]; exact wienerMeasure_eval_zero_null
    filter_upwards [h0_ae] with w hw0
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, B_vec, eq_iff_iff]
    constructor
    · intro hall s hs j hj; rw [hrecon_eq w hw0 j, hj]; exact hall s hs
    · intro hall s hs
      obtain ⟨j, hj⟩ := hS_u s hs
      have := hall s hs j hj; rwa [hrecon_eq w hw0 j, hj] at this
  exact ⟨hB_vec_m, hrecon_eq, hae⟩

private lemma wienerMeasure_map_increments {K : ℕ} {u : Fin (K + 1) → ℝ≥0} (hu : Monotone u) :
    wienerMeasure.map (fun (w : C(ℝ≥0, ℝ)) (j : Fin K) ↦ w (u j.succ) - w (u j.castSucc)) =
      Measure.pi (fun j : Fin K ↦ gaussianReal 0 (u j.succ - u j.castSucc)) := by
  have hind : iIndepFun (fun (j : Fin K) (w : C(ℝ≥0, ℝ)) ↦ w (u j.succ) - w (u j.castSucc))
      wienerMeasure :=
    isBrownianReal_wienerMeasure.hasIndepIncrements K u hu
  have hmap := (iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ ((ContinuousMap.measurable_eval _).sub
    (ContinuousMap.measurable_eval _)).aemeasurable)).mp hind
  have heq : wienerMeasure.map (fun (w : C(ℝ≥0, ℝ)) (j : Fin K) ↦ w (u j.succ) - w (u j.castSucc)) =
      Measure.pi (fun j : Fin K ↦
        wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w (u j.succ) - w (u j.castSucc))) := by
    convert hmap using 1
  refine heq.trans ?_
  congr 1; funext j
  have hl := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw_sub
    (u j.succ) (u j.castSucc)).map_eq
  refine hl.trans ?_; congr 1; apply NNReal.coe_injective
  rw [coe_nndist, Real.dist_eq,
    abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hu j.castSucc_le_succ)),
    NNReal.coe_sub (hu j.castSucc_le_succ)]
  rfl

/-- **Exact 1D piecewise-linear Cameron–Martin shift formula** on `wienerMeasure`:
for any strictly increasing grid `0 = t₀ < t₁ < ⋯ < t_N` and slopes `v : Fin N → ℝ`,
letting `h(s) = ∑ k, v_k * ramp(t_k, t_{k+1}, s)`:
`Law(W + h) = exp(∑ v_k (W(t_{k+1}) - W(t_k)) - ½ ∑ v_k² (t_{k+1} - t_k)) · wienerMeasure`. -/
theorem wienerMeasure_shift_pwLinear {N : ℕ} (t : Fin (N + 1) → ℝ≥0)
    (ht0 : t 0 = 0) (ht_mono : StrictMono t) (v : Fin N → ℝ) :
    let h : C(ℝ≥0, ℝ) :=
      ⟨fun s ↦ ∑ k : Fin N, v k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (s : ℝ),
        continuous_pwLinearNNReal t v⟩
    let I_h (w : C(ℝ≥0, ℝ)) : ℝ :=
      ∑ k : Fin N, v k * (w (t k.succ) - w (t k.castSucc))
    let E_h : ℝ :=
      (1 / 2 : ℝ) * ∑ k : Fin N, (v k) ^ 2 * ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)
    wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ w + h) =
      wienerMeasure.withDensity (fun w ↦ ENNReal.ofReal (Real.exp (I_h w - E_h))) := by
  intro h I_h E_h
  have hshift_m : Measurable (fun w : C(ℝ≥0, ℝ) ↦ w + h) :=
    ContinuousMap.measurable_iff_eval.mpr fun s ↦
      (ContinuousMap.measurable_eval s).add measurable_const
  have hgauss_shift : ∀ (σ : ℝ≥0) (m : ℝ),
      (gaussianReal 0 σ).map (fun x : ℝ ↦ x + m * (σ : ℝ)) =
        (gaussianReal 0 σ).withDensity
          (fun y : ℝ ↦ ENNReal.ofReal (Real.exp (m * y - (1 / 2 : ℝ) * m ^ 2 * (σ : ℝ)))) := by
    intro σ m
    by_cases hσ : σ = 0
    · subst hσ
      ext s hs
      simp only [gaussianReal_zero_var, NNReal.coe_zero, mul_zero, add_zero, sub_zero]
      change (Measure.map id (Measure.dirac 0)) s = _
      have hm_ind : Measurable (s.indicator fun a : ℝ ↦ ENNReal.ofReal (Real.exp (m * a))) :=
        (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          (measurable_const.mul measurable_id))).indicator hs
      rw [Measure.map_id, withDensity_apply _ hs, ← lintegral_indicator hs,
        lintegral_dirac' (0 : ℝ) hm_ind]
      by_cases h0 : (0 : ℝ) ∈ s <;> simp [h0]
    · have hσ_pos : 0 < (σ : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hσ)
      have hρ_m : Measurable (fun y : ℝ ↦
          ENNReal.ofReal (Real.exp (m * y - (1 / 2 : ℝ) * m ^ 2 * (σ : ℝ)))) :=
        ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
          ((measurable_const.mul measurable_id).sub measurable_const))
      rw [gaussianReal_map_add_const, zero_add, gaussianReal_of_var_ne_zero _ hσ,
        gaussianReal_of_var_ne_zero _ hσ,
        ← withDensity_mul volume (measurable_gaussianPDF 0 σ) hρ_m]
      congr 1; ext y
      change gaussianPDF (m * (σ : ℝ)) σ y =
        gaussianPDF 0 σ y * ENNReal.ofReal (Real.exp (m * y - (1 / 2 : ℝ) * m ^ 2 * (σ : ℝ)))
      rw [gaussianPDF, gaussianPDF, ← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _)]
      congr 1; unfold gaussianPDFReal
      rw [mul_assoc (Real.sqrt _)⁻¹, ← Real.exp_add]; congr 2; field_simp [hσ_pos.ne']; ring
  have : IsProbabilityMeasure (wienerMeasure.map (fun w ↦ w + h)) :=
    (Measure.isProbabilityMeasure_map_iff hshift_m.aemeasurable).mpr inferInstance
  refine wienerMeasure_ext_finset fun S B hB ↦ ?_
  obtain ⟨K, u, hu0, hu_mono, hmem_u⟩ := exists_sorted_grid (S ∪ Finset.univ.image t)
  have hS_u : ∀ s ∈ S, ∃ j : Fin (K + 1), u j = s :=
    fun s hs ↦ hmem_u s (Finset.mem_union_left _ hs)
  have ht_u : ∀ r : Fin (N + 1), ∃ j : Fin (K + 1), u j = t r :=
    fun r ↦ hmem_u (t r) (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ r)))
  let m (j : Fin K) : ℝ :=
    if hex : ∃ k : Fin N, t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ then
      v hex.choose
    else 0
  have hinc_h : ∀ j : Fin K,
      h (u j.succ) - h (u j.castSucc) = m j * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ) := by
    intro j
    dsimp [h, m]
    rw [← Finset.sum_sub_distrib]
    by_cases hex : ∃ k : Fin N, t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ
    · rw [dite_eq_left hex]
      set k := hex.choose
      obtain ⟨hk1, hk2⟩ := hex.choose_spec
      rw [Finset.sum_eq_single k]
      · rw [← mul_sub, ramp_sub_of_subset (by exact_mod_cast hk1)
            (by exact_mod_cast hu_mono.monotone j.castSucc_le_succ) (by exact_mod_cast hk2),
          NNReal.coe_sub (hu_mono.monotone j.castSucc_le_succ)]
      · intro k' _ hne
        rw [← mul_sub]
        rcases lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he)) with hlt | hgt
        · have hle : t k'.succ ≤ t k.castSucc :=
            ht_mono.monotone (by change k'.val + 1 ≤ k.val; omega)
          rw [ramp_sub_of_ge_right (by exact_mod_cast ht_mono.monotone k'.castSucc_le_succ)
            (by exact_mod_cast hle.trans hk1)
            (by exact_mod_cast hu_mono.monotone j.castSucc_le_succ), mul_zero]
        · have hle : t k.succ ≤ t k'.castSucc :=
            ht_mono.monotone (by change k.val + 1 ≤ k'.val; omega)
          rw [ramp_sub_of_le_left (by exact_mod_cast ht_mono.monotone k'.castSucc_le_succ)
            (by exact_mod_cast hu_mono.monotone j.castSucc_le_succ)
            (by exact_mod_cast hk2.trans hle), mul_zero]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · rw [dite_eq_right hex, zero_mul]
      have hge_last : t (Fin.last N) ≤ u j.castSucc := by
        by_contra hlt; push Not at hlt
        obtain ⟨k, hk1, hk2⟩ : ∃ k : Fin N, t k.castSucc ≤ u j.castSucc ∧
            u j.castSucc < t k.succ := by
          let r0 : Fin (N + 1) := Finset.min' (Finset.univ.filter fun r ↦ u j.castSucc < t r)
            ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩
          have hr0_gt : u j.castSucc < t r0 :=
            (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter fun r ↦ u j.castSucc < t r)
              ⟨Fin.last N, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩⟩)).2
          have hr0_pos : 0 < r0.val := by
            by_contra h0
            have hr0_eq : r0 = 0 := Fin.ext (Nat.eq_zero_of_not_pos h0)
            rw [hr0_eq, ht0] at hr0_gt; exact not_lt_of_ge bot_le hr0_gt
          let k0 : Fin N := ⟨r0.val - 1, by omega⟩
          refine ⟨k0, ?_, ?_⟩
          · by_contra hlt'; push Not at hlt'
            have hle := Finset.min'_le (Finset.univ.filter fun r ↦ u j.castSucc < t r)
              k0.castSucc (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt'⟩)
            change r0.val ≤ r0.val - 1 at hle; omega
          · have hk0_eq : k0.succ = r0 := Fin.ext (by dsimp [k0]; omega)
            rwa [hk0_eq]
        obtain ⟨j', hj'⟩ := ht_u k.succ
        have hltj : j.castSucc.val < j'.val := hu_mono.lt_iff_lt.mp (by rw [hj']; exact hk2)
        have hle_succ : u j.succ ≤ t k.succ := by
          rw [← hj']; exact hu_mono.monotone (Nat.succ_le_of_lt hltj)
        exact hex ⟨k, hk1, hle_succ⟩
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [← mul_sub, ramp_sub_of_ge_right
        (by exact_mod_cast ht_mono.monotone k.castSucc_le_succ)
        (by exact_mod_cast (ht_mono.monotone (Fin.le_last k.succ)).trans hge_last)
        (by exact_mod_cast hu_mono.monotone j.castSucc_le_succ), mul_zero]
  let Δ (w : C(ℝ≥0, ℝ)) (j : Fin K) : ℝ := w (u j.succ) - w (u j.castSucc)
  let I_vec (y : Fin K → ℝ) : ℝ := ∑ j : Fin K, m j * y j
  let E_vec : ℝ := (1 / 2 : ℝ) * ∑ j : Fin K, (m j) ^ 2 * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ)
  have huniq_k : ∀ (j : Fin K) (k₁ k₂ : Fin N),
      (t k₁.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k₁.succ) →
      (t k₂.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k₂.succ) → k₁ = k₂ := by
    intro j k₁ k₂ ⟨h1a, h1b⟩ ⟨h2a, h2b⟩
    by_contra hne
    have hlt_j : u j.castSucc < u j.succ := hu_mono j.castSucc_lt_succ
    rcases lt_or_gt_of_ne (fun he ↦ hne (Fin.ext he)) with hlt | hgt
    · have : t k₁.succ ≤ t k₂.castSucc := ht_mono.monotone (by change k₁.val + 1 ≤ k₂.val; omega)
      exact not_lt_of_ge ((h1b.trans this).trans h2a) hlt_j
    · have : t k₂.succ ≤ t k₁.castSucc := ht_mono.monotone (by change k₂.val + 1 ≤ k₁.val; omega)
      exact not_lt_of_ge ((h2b.trans this).trans h1a) hlt_j
  have hfilter_eq : ∀ (k : Fin N) (j₁ j₂ : Fin (K + 1)), u j₁ = t k.castSucc → u j₂ = t k.succ →
      Finset.univ.filter (fun j : Fin K ↦ t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ) =
      Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₂.val) := by
    intro k j₁ j₂ hj₁ hj₂
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ← hj₁, ← hj₂]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : j₁.val ≤ j.val := hu_mono.le_iff_le.mp h1
      have h2' : j.val + 1 ≤ j₂.val := hu_mono.le_iff_le.mp h2
      exact ⟨h1', by omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨hu_mono.monotone h1, hu_mono.monotone (by change j.val + 1 ≤ j₂.val; omega)⟩
  have hI_eq : ∀ w : C(ℝ≥0, ℝ), I_vec (Δ w) = I_h w := fun w ↦ by
    have hpart : ∀ j : Fin K, m j * Δ w j =
        ∑ k : Fin N, if t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ then
          v k * Δ w j else 0 := fun j ↦ by
      dsimp [m]
      by_cases hex : ∃ k : Fin N, t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ
      · rw [dite_eq_left hex, Finset.sum_eq_single hex.choose]
        · rw [ite_eq_left hex.choose_spec]
        · intro k' _ hne
          exact ite_eq_right fun hk' ↦ hne (huniq_k j k' hex.choose hk' hex.choose_spec)
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · rw [dite_eq_right hex, zero_mul]
        exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hex ⟨k, hk⟩).symm
    dsimp [I_vec, I_h]
    simp_rw [hpart]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
    obtain ⟨j₁, hj₁⟩ := ht_u k.castSucc
    obtain ⟨j₂, hj₂⟩ := ht_u k.succ
    have hle12 : j₁.val ≤ j₂.val :=
      hu_mono.le_iff_le.mp (by rw [hj₁, hj₂]; exact ht_mono.monotone k.castSucc_le_succ)
    rw [hfilter_eq k j₁ j₂ hj₁ hj₂]
    exact (fin_interval_telescope (fun r ↦ w (u r)) hle12).trans (by rw [hj₁, hj₂])
  have hE_eq : E_vec = E_h := by
    have hpart : ∀ j : Fin K, (m j) ^ 2 * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ) =
        ∑ k : Fin N, if t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ then
          (v k) ^ 2 * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ) else 0 := fun j ↦ by
      dsimp [m]
      by_cases hex : ∃ k : Fin N, t k.castSucc ≤ u j.castSucc ∧ u j.succ ≤ t k.succ
      · rw [dite_eq_left hex, Finset.sum_eq_single hex.choose]
        · rw [ite_eq_left hex.choose_spec]
        · intro k' _ hne
          exact ite_eq_right fun hk' ↦ hne (huniq_k j k' hex.choose hk' hex.choose_spec)
        · intro hk; exact absurd (Finset.mem_univ _) hk
      · rw [dite_eq_right hex, zero_pow two_ne_zero, zero_mul]
        exact (Finset.sum_eq_zero fun k _ ↦ ite_eq_right fun hk ↦ hex ⟨k, hk⟩).symm
    dsimp [E_vec, E_h]; congr 1
    simp_rw [hpart]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [← Finset.sum_filter, ← Finset.mul_sum]; congr 1
    obtain ⟨j₁, hj₁⟩ := ht_u k.castSucc
    obtain ⟨j₂, hj₂⟩ := ht_u k.succ
    have hle12 : j₁.val ≤ j₂.val :=
      hu_mono.le_iff_le.mp (by rw [hj₁, hj₂]; exact ht_mono.monotone k.castSucc_le_succ)
    rw [hfilter_eq k j₁ j₂ hj₁ hj₂]
    have htele := fin_interval_telescope (fun r ↦ (u r : ℝ)) hle12
    have hcongr : ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        ((u j.succ - u j.castSucc : ℝ≥0) : ℝ) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin K ↦ j₁.val ≤ j.val ∧ j.val < j₂.val),
        ((u j.succ : ℝ) - (u j.castSucc : ℝ)) :=
      Finset.sum_congr rfl fun j _ ↦ NNReal.coe_sub (hu_mono.monotone j.castSucc_le_succ)
    rw [hcongr, htele, hj₁, hj₂, NNReal.coe_sub (ht_mono.monotone k.castSucc_le_succ)]
  obtain ⟨hB_vec_m, hrecon_eq, hset_ae_rhs⟩ := cylinder_recon_ae hB hu0 hS_u
  let recon (y : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
    ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r.val < j.val), y r
  let B_vec : Set (Fin K → ℝ) :=
    {y | ∀ s ∈ S, ∀ j : Fin (K + 1), u j = s → recon y j ∈ B s}
  have hΔ_m : Measurable Δ :=
    measurable_pi_iff.mpr fun j ↦
      (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
  have hΔ_law : wienerMeasure.map Δ =
      Measure.pi (fun j : Fin K ↦ gaussianReal 0 (u j.succ - u j.castSucc)) :=
    wienerMeasure_map_increments hu_mono.monotone
  have hcyl_m : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} := by
    rw [show {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =
        ⋂ s ∈ S, (fun w : C(ℝ≥0, ℝ) ↦ w s) ⁻¹' B s by ext w; simp]
    exact Finset.measurableSet_biInter S fun s hs ↦
      (hB s hs).preimage (ContinuousMap.measurable_eval s)
  let shVec (y : Fin K → ℝ) (j : Fin K) : ℝ :=
    y j + m j * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ)
  have hshVec_m : Measurable shVec :=
    measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).add measurable_const
  have hset_ae : (fun w : C(ℝ≥0, ℝ) ↦ w + h) ⁻¹' {w | ∀ s ∈ S, w s ∈ B s} =ᵐ[wienerMeasure]
      (shVec ∘ Δ) ⁻¹' B_vec := by
    have h0_ae : ∀ᵐ w ∂wienerMeasure, w 0 = 0 := by rw [ae_iff]; exact wienerMeasure_eval_zero_null
    filter_upwards [h0_ae] with w hw0
    have hwh0 : (w + h) 0 = 0 := by
      change w 0 + h 0 = 0
      rw [hw0, zero_add]
      change ∑ k : Fin N, v k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) 0 = 0
      exact Finset.sum_eq_zero fun k _ ↦ by
        rw [ramp_of_le_left (by exact_mod_cast ht_mono.monotone k.castSucc_le_succ) (by positivity),
          mul_zero]
    have hΔ_shift : Δ (w + h) = shVec (Δ w) := funext fun j ↦ by
      dsimp [Δ, shVec]
      linarith [hinc_h j]
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, eq_iff_iff]
    constructor
    · intro hall s hs j hj
      have hr : recon (shVec (Δ w)) j = (w + h) (u j) := hΔ_shift ▸ hrecon_eq (w + h) hwh0 j
      change recon (shVec (Δ w)) j ∈ B s; rw [hr, hj]; exact hall s hs
    · intro hall s hs
      obtain ⟨j, hj⟩ := hS_u s hs
      have hr : recon (shVec (Δ w)) j = (w + h) (u j) := hΔ_shift ▸ hrecon_eq (w + h) hwh0 j
      have h1 : recon (shVec (Δ w)) j ∈ B s := hall s hs j hj
      rwa [hr, hj] at h1
  have hshift_vec : (wienerMeasure.map Δ).map shVec =
      (wienerMeasure.map Δ).withDensity
        (fun y : Fin K → ℝ ↦ ENNReal.ofReal (Real.exp (I_vec y - E_vec))) := by
    rw [hΔ_law]
    have hpm : (Measure.pi fun j : Fin K ↦ gaussianReal 0 (u j.succ - u j.castSucc)).map shVec =
        Measure.pi (fun j : Fin K ↦
          (gaussianReal 0 (u j.succ - u j.castSucc)).map
            (fun x ↦ x + m j * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ))) :=
      Measure.pi_map_pi (fun j ↦ (measurable_id.add measurable_const).aemeasurable)
    rw [hpm]
    let ρ (j : Fin K) (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp (m j * x -
      (1 / 2 : ℝ) * (m j) ^ 2 * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ)))
    have hfac : ∀ j : Fin K,
        (gaussianReal 0 (u j.succ - u j.castSucc)).map
          (fun x ↦ x + m j * ((u j.succ - u j.castSucc : ℝ≥0) : ℝ)) =
        (gaussianReal 0 (u j.succ - u j.castSucc)).withDensity (ρ j) :=
      fun j ↦ hgauss_shift (u j.succ - u j.castSucc) (m j)
    simp_rw [hfac]
    have : ∀ j : Fin K,
        IsProbabilityMeasure ((gaussianReal 0 (u j.succ - u j.castSucc)).withDensity (ρ j)) :=
      fun j ↦ by
        rw [← hfac j]
        exact (Measure.isProbabilityMeasure_map_iff
          (measurable_id.add measurable_const).aemeasurable).mpr inferInstance
    refine Measure.pi_eq fun s hs ↦ ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
    have hprod_ρ : ∀ y : Fin K → ℝ,
        ENNReal.ofReal (Real.exp (I_vec y - E_vec)) = ∏ j : Fin K, ρ j (y j) := fun y ↦ by
      dsimp [ρ, I_vec, E_vec]
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum,
        ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
      exact Finset.prod_congr rfl fun j _ ↦ by congr 2; ring
    simp_rw [hprod_ρ, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
    have hind_eq : (Set.univ.pi s).indicator (fun y : Fin K → ℝ ↦ ∏ j : Fin K, ρ j (y j)) =
        fun y ↦ ∏ j : Fin K, (s j).indicator (ρ j) (y j) := by
      ext y; by_cases hy : y ∈ Set.univ.pi s
      · rw [Set.indicator_of_mem hy]
        exact Finset.prod_congr rfl fun j _ ↦ (Set.indicator_of_mem (hy j trivial) _).symm
      · rw [Set.indicator_of_notMem hy]
        have : ∃ j : Fin K, y j ∉ s j := by
          by_contra hall; push Not at hall; exact hy fun j _ ↦ hall j
        obtain ⟨j, hj⟩ := this
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (Set.indicator_of_notMem hj _)).symm
    rw [hind_eq, lintegral_pi_prod_eq_prod
      (fun j : Fin K ↦ gaussianReal 0 (u j.succ - u j.castSucc))
      (fun j x ↦ (s j).indicator (ρ j) x) fun j ↦
      (ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
        ((measurable_const.mul measurable_id).sub measurable_const))).indicator (hs j)]
    exact Finset.prod_congr rfl fun j _ ↦ by
      rw [lintegral_indicator (hs j), withDensity_apply _ (hs j)]
  rw [Measure.map_apply hshift_m hcyl_m, measure_congr hset_ae,
    withDensity_apply _ hcyl_m, setLIntegral_congr hset_ae_rhs]
  have hlhs_eq : wienerMeasure ((shVec ∘ Δ) ⁻¹' B_vec) =
      ((wienerMeasure.map Δ).map shVec) B_vec := by
    rw [Measure.map_apply hshVec_m hB_vec_m,
      Measure.map_apply hΔ_m (hB_vec_m.preimage hshVec_m)]; rfl
  have hI_m : Measurable (fun y : Fin K → ℝ ↦ ENNReal.ofReal (Real.exp (I_vec y - E_vec))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum _ fun j _ ↦ measurable_const.mul (measurable_pi_apply j)).sub
        measurable_const))
  rw [hlhs_eq, hshift_vec, withDensity_apply _ hB_vec_m, setLIntegral_map hB_vec_m hI_m hΔ_m]
  exact setLIntegral_congr_fun (hB_vec_m.preimage hΔ_m) fun w _ ↦ by
    rw [hI_eq w, hE_eq]

/-- **Sign symmetry of `wienerPi d`:** `-W =_d W`. -/
lemma wienerPi_map_neg (d : ℕ) :
    (wienerPi d).map (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ fun i ↦ -ω i) = wienerPi d := by
  have hneg_m : Measurable (fun w : C(ℝ≥0, ℝ) ↦ -w) :=
    ContinuousMap.measurable_iff_eval.mpr fun s ↦ (ContinuousMap.measurable_eval s).neg
  have h1d : wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ -w) = wienerMeasure := by
    have : IsProbabilityMeasure (wienerMeasure.map (fun w : C(ℝ≥0, ℝ) ↦ -w)) :=
      (Measure.isProbabilityMeasure_map_iff hneg_m.aemeasurable).mpr inferInstance
    refine wienerMeasure_ext_finset fun S B hB ↦ ?_
    obtain ⟨K, u, hu0, hu_mono, hS_u⟩ := exists_sorted_grid S
    obtain ⟨hB_vec_m, hrecon_eq, hset_ae_rhs⟩ := cylinder_recon_ae hB hu0 hS_u
    let Δ (w : C(ℝ≥0, ℝ)) (j : Fin K) : ℝ := w (u j.succ) - w (u j.castSucc)
    have hΔ_m : Measurable Δ :=
      measurable_pi_iff.mpr fun j ↦
        (ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _)
    let recon (y : Fin K → ℝ) (j : Fin (K + 1)) : ℝ :=
      ∑ r ∈ Finset.univ.filter (fun r : Fin K ↦ r.val < j.val), y r
    let B_vec : Set (Fin K → ℝ) :=
      {y | ∀ s ∈ S, ∀ j : Fin (K + 1), u j = s → recon y j ∈ B s}
    have hcyl_m : MeasurableSet {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} := by
      rw [show {w : C(ℝ≥0, ℝ) | ∀ s ∈ S, w s ∈ B s} =
          ⋂ s ∈ S, (fun w : C(ℝ≥0, ℝ) ↦ w s) ⁻¹' B s by ext w; simp]
      exact Finset.measurableSet_biInter S fun s hs ↦
        (hB s hs).preimage (ContinuousMap.measurable_eval s)
    let negVec (y : Fin K → ℝ) (j : Fin K) : ℝ := -y j
    have hset_ae : (fun w : C(ℝ≥0, ℝ) ↦ -w) ⁻¹' {w | ∀ s ∈ S, w s ∈ B s} =ᵐ[wienerMeasure]
        (negVec ∘ Δ) ⁻¹' B_vec := by
      have h0_ae : ∀ᵐ w ∂wienerMeasure, w 0 = 0 := by
        rw [ae_iff]; exact wienerMeasure_eval_zero_null
      filter_upwards [h0_ae] with w hw0
      have hΔ_neg : Δ (-w) = negVec (Δ w) := funext fun j ↦ by
        dsimp [Δ, negVec]; simp; ring
      have hw0' : (-w) 0 = 0 := by simp [hw0]
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Function.comp_apply, eq_iff_iff]
      constructor
      · intro hall s hs j hj
        have hr : recon (negVec (Δ w)) j = (-w) (u j) := hΔ_neg ▸ hrecon_eq (-w) hw0' j
        change recon (negVec (Δ w)) j ∈ B s; rw [hr, hj]; exact hall s hs
      · intro hall s hs
        obtain ⟨j, hj⟩ := hS_u s hs
        have hr : recon (negVec (Δ w)) j = (-w) (u j) := hΔ_neg ▸ hrecon_eq (-w) hw0' j
        have h1 : recon (negVec (Δ w)) j ∈ B s := hall s hs j hj
        rwa [hr, hj] at h1
    have hneg_law : (wienerMeasure.map Δ).map negVec = wienerMeasure.map Δ := by
      rw [wienerMeasure_map_increments hu_mono.monotone]
      have hpm : (Measure.pi fun j : Fin K ↦ gaussianReal 0 (u j.succ - u j.castSucc)).map negVec =
          Measure.pi (fun j : Fin K ↦ (gaussianReal 0 (u j.succ - u j.castSucc)).map Neg.neg) :=
        Measure.pi_map_pi (fun _ ↦ measurable_neg.aemeasurable)
      rw [hpm]; congr 1; funext j; rw [gaussianReal_map_neg, neg_zero]
    rw [Measure.map_apply hneg_m hcyl_m, measure_congr hset_ae, measure_congr hset_ae_rhs]
    have hnv_m : Measurable negVec :=
      measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply j).neg
    have hlhs : wienerMeasure ((negVec ∘ Δ) ⁻¹' B_vec) =
        ((wienerMeasure.map Δ).map negVec) B_vec := by
      rw [Measure.map_apply hnv_m hB_vec_m, Measure.map_apply hΔ_m (hB_vec_m.preimage hnv_m)]; rfl
    rw [hlhs, hneg_law, Measure.map_apply hΔ_m hB_vec_m]
  dsimp [wienerPi]
  rw [Measure.pi_map_pi (fun _ ↦ hneg_m.aemeasurable)]
  congr 1; funext _; exact h1d

/-- **`d`-dimensional piecewise-linear Cameron–Martin shift formula** on `wienerPi d`! -/
theorem wienerPi_shift_pwLinear {d N : ℕ} (t : Fin (N + 1) → ℝ≥0)
    (ht0 : t 0 = 0) (ht_mono : StrictMono t) (v : Fin d → Fin N → ℝ) :
    let h (i : Fin d) : C(ℝ≥0, ℝ) :=
      ⟨fun s ↦ ∑ k : Fin N, v i k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (s : ℝ),
        continuous_pwLinearNNReal t (v i)⟩
    let I_h (ω : Fin d → C(ℝ≥0, ℝ)) : ℝ :=
      ∑ i : Fin d, ∑ k : Fin N, v i k * (ω i (t k.succ) - ω i (t k.castSucc))
    let E_h : ℝ :=
      (1 / 2 : ℝ) * ∑ i : Fin d, ∑ k : Fin N,
        (v i k) ^ 2 * ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)
    (wienerPi d).map (fun ω i ↦ ω i + h i) =
      (wienerPi d).withDensity (fun ω ↦ ENNReal.ofReal (Real.exp (I_h ω - E_h))) := by
  intro h I_h E_h
  dsimp [wienerPi]
  have hsh_m : ∀ i : Fin d, Measurable (fun w : C(ℝ≥0, ℝ) ↦ w + h i) := fun i ↦
    ContinuousMap.measurable_iff_eval.mpr fun s ↦
      (ContinuousMap.measurable_eval s).add measurable_const
  have hpm : (Measure.pi fun _ : Fin d ↦ wienerMeasure).map (fun ω i ↦ ω i + h i) =
      Measure.pi (fun i : Fin d ↦ wienerMeasure.map (fun w ↦ w + h i)) :=
    Measure.pi_map_pi (fun i ↦ (hsh_m i).aemeasurable)
  rw [hpm]
  let ρ (i : Fin d) (w : C(ℝ≥0, ℝ)) : ℝ≥0∞ := ENNReal.ofReal (Real.exp
    ((∑ k : Fin N, v i k * (w (t k.succ) - w (t k.castSucc))) -
     (1 / 2 : ℝ) * ∑ k : Fin N, (v i k) ^ 2 * ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)))
  have h1d : ∀ i : Fin d, wienerMeasure.map (fun w ↦ w + h i) =
      wienerMeasure.withDensity (ρ i) :=
    fun i ↦ wienerMeasure_shift_pwLinear t ht0 ht_mono (v i)
  simp_rw [h1d]
  have hρ_m : ∀ i : Fin d, Measurable (ρ i) := fun i ↦
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      ((Finset.measurable_sum _ fun k _ ↦ measurable_const.mul
        ((ContinuousMap.measurable_eval _).sub (ContinuousMap.measurable_eval _))).sub
        measurable_const))
  have : ∀ i : Fin d, IsProbabilityMeasure (wienerMeasure.withDensity (ρ i)) := fun i ↦ by
    rw [← h1d i]
    exact (Measure.isProbabilityMeasure_map_iff (hsh_m i).aemeasurable).mpr inferInstance
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs)]
  have hprod : ∀ ω : Fin d → C(ℝ≥0, ℝ),
      ENNReal.ofReal (Real.exp (I_h ω - E_h)) = ∏ i : Fin d, ρ i (ω i) := fun ω ↦ by
    dsimp [ρ, I_h, E_h]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Real.exp_sum,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ (Real.exp_pos _).le]
  simp_rw [hprod, ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hind_eq : (Set.univ.pi s).indicator (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ∏ i : Fin d, ρ i (ω i)) =
      fun ω ↦ ∏ i : Fin d, (s i).indicator (ρ i) (ω i) := by
    ext ω; by_cases hω : ω ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hω]
      exact Finset.prod_congr rfl fun i _ ↦ (Set.indicator_of_mem (hω i trivial) _).symm
    · rw [Set.indicator_of_notMem hω]
      have : ∃ i : Fin d, ω i ∉ s i := by
        by_contra hall; push Not at hall; exact hω fun i _ ↦ hall i
      obtain ⟨i, hi⟩ := this
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi _)).symm
  rw [hind_eq, lintegral_pi_prod_eq_prod (fun _ : Fin d ↦ wienerMeasure)
    (fun i w ↦ (s i).indicator (ρ i) w) fun i ↦ (hρ_m i).indicator (hs i)]
  exact Finset.prod_congr rfl fun i _ ↦ by
    rw [lintegral_indicator (hs i), withDensity_apply _ (hs i)]

/-- **Schilder's Theorem — Lower Bound on Open Sets** ([dembozeitouni1998], Theorem 5.2.3)
in `C([0, T], ℝ^d)` under `wienerPi d` via piecewise-linear Cameron–Martin shift +
`cosh ≥ 1` symmetry trick: for every `d ≥ 1`, `T > 0`, and open `G ⊆ C([0, T], ℝ^d)`:
`-inf_{φ ∈ G} cmEnergy0 φ ≤ liminf_{ε → 0⁺} ε² log ℙ(ε W ∈ G)`.
This differs from [dembozeitouni1998] by stating the bound in `EReal` at speed `ε²`. -/
@[main_result, cite dembozeitouni1998
  "Theorem 5.2.3 (Schilder's theorem lower bound on open sets)" (relation := adapted)]
theorem schilder_ldp_lower {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T)
    {G : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hG : IsOpen G) :
    negRate (sInf (cmEnergy0 hT.le '' G)) ≤
      Filter.liminf (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε G)) (𝓝[>] 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  -- Pointwise lower bound: for every `φ ∈ G`, `-cmEnergy0 φ ≤ liminf`!
  have hpoint : ∀ φ ∈ G, negRate (cmEnergy0 hT.le φ) ≤
      Filter.liminf (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε G)) (𝓝[>] 0) := by
    intro φ hφG
    by_cases htop : cmEnergy0 hT.le φ = ⊤
    · simp [negRate, htop]
    · have hφ0 : φ ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
        by_contra hne; simp [cmEnergy0, hne] at htop
      have hE_ne_top : cmEnergy φ ≠ ⊤ := by simpa [cmEnergy0, hφ0] using htop
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hG φ hφG
      -- Uniform continuity of `φ` on compact `[0, T]` gives `N ≥ 1` with `‖φ - Π_N(φ)‖ < r / 2`!
      have huc : UniformContinuous φ := isCompact_univ.uniformContinuousOn_of_continuous
        φ.continuous.continuousOn |> fun h ↦ by
          rw [Metric.uniformContinuous_iff]
          intro δ hδ
          obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuousOn_iff.mp h δ hδ
          exact ⟨η, hη, fun s t hst ↦ hηb s trivial t trivial hst⟩
      obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuous_iff.mp huc (r / 4) (by positivity)
      obtain ⟨N, hN_ge⟩ := exists_nat_ge (max 1 (T / η + 1))
      have hN : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
        exact_mod_cast this
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      have hh_lt : T / (N : ℝ) < η := by
        have h1 : T / η + 1 ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
        rw [div_lt_iff₀ hN_pos]
        have : T < η * (N : ℝ) := by
          have := (div_lt_iff₀ hη).mp (by linarith : T / η < (N : ℝ))
          linarith
        exact this
      have happrox : ‖φ - pwLinearInterp T N φ‖ < r / 2 := by
        by_contra hge; push Not at hge
        obtain ⟨k, s, hs, hosc⟩ := pwLinearInterp_sub_ge_exists_inc hT hN φ hge
        have hdist : dist
            (⟨(k.val : ℝ) * (T / (N : ℝ)) + s, by
              have h1 := unif_grid_mem hT.le hN k.val k.isLt.le
              have h2 := unif_grid_mem hT.le hN (k.val + 1) k.isLt
              have heq : ((k.val + 1 : ℕ) : ℝ) * (T / (N : ℝ)) =
                  (k.val : ℝ) * (T / (N : ℝ)) + T / (N : ℝ) := by push_cast; ring
              exact ⟨by linarith [h1.1, hs.1], by linarith [h2.2, hs.2, heq]⟩⟩ : Set.Icc (0 : ℝ) T)
            ⟨(k.val : ℝ) * (T / (N : ℝ)), unif_grid_mem hT.le hN k.val k.isLt.le⟩ < η := by
          rw [Subtype.dist_eq, Real.dist_eq, add_sub_cancel_left, abs_of_nonneg hs.1]
          exact hs.2.trans_lt hh_lt
        have hlt := hηb hdist
        rw [dist_eq_norm] at hlt
        linarith
      -- Piecewise-linear path `h := pwLinearInterp T N φ` satisfies `ball h (r / 2) ⊆ G`
      -- and its energy `E_φ ≤ (cmEnergy φ).toReal`!
      set hstep : ℝ := T / (N : ℝ)
      have hhstep_pos : 0 < hstep := by dsimp [hstep]; positivity
      let t (k : Fin (N + 1)) : ℝ≥0 := Real.toNNReal ((k.val : ℝ) * hstep)
      have ht0 : t 0 = 0 := by simp [t]
      have ht_mono : StrictMono t := fun i j hij ↦ by
        dsimp [t]
        have hjpos : 0 < (j.val : ℝ) * hstep :=
          mul_pos (Nat.cast_pos.mpr (Nat.lt_of_le_of_lt (Nat.zero_le _) hij)) hhstep_pos
        exact (Real.toNNReal_lt_toNNReal_iff hjpos).mpr
          (mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hhstep_pos)
      let v (i : Fin d) (k : Fin N) : ℝ :=
        (φ ⟨((k.val + 1 : ℕ) : ℝ) * hstep, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ i -
         φ ⟨(k.val : ℝ) * hstep, unif_grid_mem hT.le hN k.val k.isLt.le⟩ i) / hstep
      let hpath (i : Fin d) : C(ℝ≥0, ℝ) :=
        ⟨fun s ↦ ∑ k : Fin N, v i k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (s : ℝ),
        continuous_pwLinearNNReal t (v i)⟩
      let E_φ : ℝ := (1 / 2 : ℝ) * ∑ i : Fin d, ∑ k : Fin N,
        (v i k) ^ 2 * ((t k.succ - t k.castSucc : ℝ≥0) : ℝ)
      have hE_le : E_φ ≤ (cmEnergy φ).toReal := by
        have hgrid_eq : ENNReal.ofReal E_φ = ∑ k : Fin N,
            ENNReal.ofReal (‖φ ⟨((k.val + 1 : ℕ) : ℝ) * hstep,
                unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ -
              φ ⟨(k.val : ℝ) * hstep,
                unif_grid_mem hT.le hN k.val k.isLt.le⟩‖ ^ 2 / (2 * hstep)) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
          congr 1; dsimp [E_φ]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [EuclideanSpace.norm_sq_eq, Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hdt : ((t k.succ - t k.castSucc : ℝ≥0) : ℝ) = hstep := by
            rw [NNReal.coe_sub (ht_mono.monotone k.castSucc_le_succ)]
            change (Real.toNNReal (((k.val + 1 : ℕ) : ℝ) * hstep) : ℝ) -
              (Real.toNNReal ((k.val : ℝ) * hstep) : ℝ) = hstep
            rw [Real.coe_toNNReal _ (by positivity), Real.coe_toNNReal _ (by positivity)]
            push_cast; ring
          rw [hdt]
          change (1 / 2 : ℝ) * (((φ ⟨((k.val + 1 : ℕ) : ℝ) * hstep,
              unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ i -
            φ ⟨(k.val : ℝ) * hstep,
              unif_grid_mem hT.le hN k.val k.isLt.le⟩ i) / hstep) ^ 2 * hstep) =
            ‖φ ⟨((k.val + 1 : ℕ) : ℝ) * hstep,
                unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ i -
              φ ⟨(k.val : ℝ) * hstep,
                unif_grid_mem hT.le hN k.val k.isLt.le⟩ i‖ ^ 2 / (2 * hstep)
          rw [Real.norm_eq_abs, sq_abs, div_pow]; field_simp [hhstep_pos.ne']
        have hle_enn : ENNReal.ofReal E_φ ≤ cmEnergy φ := by
          rw [hgrid_eq]; exact (cmEnergy_pwLinearInterp_le hT hN φ).2
        have hE_nn : 0 ≤ E_φ := by
          dsimp [E_φ]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ ↦
            Finset.sum_nonneg fun _ _ ↦ mul_nonneg (sq_nonneg _) (NNReal.coe_nonneg _))
        exact (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp
          (by rwa [ENNReal.ofReal_toReal hE_ne_top])
      have hhpath_eq : ∀ (s : Set.Icc (0 : ℝ) T) (i : Fin d),
          hpath i (Real.toNNReal s.1) = pwLinearInterp T N φ s i := fun s i ↦ by
        rw [pwLinearInterp_apply hT.le, hφ0]
        have h0_i : (0 : EuclideanSpace ℝ (Fin d)) i = 0 := rfl
        rw [zero_add]
        change ∑ k : Fin N, v i k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (max s.1 0) = _
        rw [max_eq_left s.2.1]
        have heval : ∀ (f : Fin N → EuclideanSpace ℝ (Fin d)),
            (∑ k : Fin N, f k) i = ∑ k : Fin N, f k i := fun f ↦ by
          exact map_sum (EuclideanSpace.proj (𝕜 := ℝ) i) f Finset.univ
        rw [heval]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hs_coe : ((Real.toNNReal s.1 : ℝ≥0) : ℝ) = s.1 := Real.coe_toNNReal s.1 s.2.1
        have htc : ((t k.castSucc : ℝ≥0) : ℝ) = (k.val : ℝ) * hstep :=
          Real.coe_toNNReal _ (by positivity)
        have hts : ((t k.succ : ℝ≥0) : ℝ) = ((k.val + 1 : ℕ) : ℝ) * hstep :=
          Real.coe_toNNReal _ (by positivity)
        rw [htc, hts]
        dsimp [v]
        have hc1 : max 0 (min (((k.val + 1 : ℕ) : ℝ) * hstep) T) =
            ((k.val + 1 : ℕ) : ℝ) * hstep :=
          clamp_eq_self (unif_grid_mem hT.le hN (k.val + 1) k.isLt)
        have hc2 : max 0 (min ((k.val : ℝ) * hstep) T) = (k.val : ℝ) * hstep :=
          clamp_eq_self (unif_grid_mem hT.le hN k.val k.isLt.le)
        change _ = (ramp ((k.val : ℝ) * hstep) (((k.val + 1 : ℕ) : ℝ) * hstep) s.1 / hstep) *
          (φ ⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * hstep) T), clamp_mem_Icc hT.le _⟩ i -
           φ ⟨max 0 (min ((k.val : ℝ) * hstep) T), clamp_mem_Icc hT.le _⟩ i)
        have he1 : (⟨max 0 (min (((k.val + 1 : ℕ) : ℝ) * hstep) T), clamp_mem_Icc hT.le _⟩ :
            Set.Icc (0 : ℝ) T) =
            ⟨((k.val + 1 : ℕ) : ℝ) * hstep, unif_grid_mem hT.le hN (k.val + 1) k.isLt⟩ :=
          Subtype.ext hc1
        have he2 : (⟨max 0 (min ((k.val : ℝ) * hstep) T), clamp_mem_Icc hT.le _⟩ :
            Set.Icc (0 : ℝ) T) =
            ⟨(k.val : ℝ) * hstep, unif_grid_mem hT.le hN k.val k.isLt.le⟩ := Subtype.ext hc2
        rw [he1, he2]; ring
      -- For every `ε > 0`, lower-bound `ℙ(ε W ∈ G)` using Cameron–Martin shift + `cosh ≥ 1`!
      have hprob_lb : ∀ ε : ℝ, 0 < ε →
          ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2) *
            max 0 (1 - 2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)))) ≤
          scaledWienerLaw d T ε G := fun ε hε ↦ by
        let A : Set (Fin d → C(ℝ≥0, ℝ)) :=
          {ω | ∀ t : Set.Icc (0 : ℝ) T, ‖scaledWienerPath d T ε ω t‖ < r / 2}
        have hA_meas : MeasurableSet A := by
          have : A = {ω | ‖scaledWienerPath d T ε ω‖ < r / 2} := by
            ext ω; simp only [A, Set.mem_ofPred_eq]
            constructor
            · intro h
              have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
              obtain ⟨t0, _, ht0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
                (scaledWienerPath d T ε ω).continuous.norm.continuousOn
              exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
                fun u ↦ ht0 (Set.mem_univ u)) (h t0)
            · intro h t; exact (ContinuousMap.norm_coe_le_norm _ t).trans_lt h
          rw [this]
          exact (isOpen_lt continuous_norm continuous_const).measurableSet.preimage
            (measurable_scaledWienerPath d T ε)
        have hA_sym : (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ fun i ↦ -ω i) ⁻¹' A = A := by
          ext ω; simp only [A, Set.mem_preimage, Set.mem_ofPred_eq]
          refine forall_congr' fun s ↦ ?_
          have hn : ‖scaledWienerPath d T ε (fun i ↦ -ω i) s‖ =
              ‖scaledWienerPath d T ε ω s‖ := by
            change ‖WithLp.toLp 2 (fun i : Fin d ↦ ε * (-ω i (Real.toNNReal s.1)))‖ = _
            have : WithLp.toLp 2 (fun i : Fin d ↦ ε * (-ω i (Real.toNNReal s.1))) =
                -(scaledWienerPath d T ε ω s) := by
              ext i; simp [scaledWienerPath]
            rw [this, norm_neg]
          rw [hn]
        let vε (i : Fin d) (k : Fin N) : ℝ := -ε⁻¹ * v i k
        let hεp (i : Fin d) : C(ℝ≥0, ℝ) :=
          ⟨fun s ↦ ∑ k : Fin N, vε i k * ramp (t k.castSucc : ℝ) (t k.succ : ℝ) (s : ℝ),
            continuous_pwLinearNNReal t (vε i)⟩
        let I_ε (ω : Fin d → C(ℝ≥0, ℝ)) : ℝ :=
          ∑ i : Fin d, ∑ k : Fin N, vε i k * (ω i (t k.succ) - ω i (t k.castSucc))
        have hI_neg : ∀ ω, I_ε (fun i ↦ -ω i) = -I_ε ω := fun ω ↦ by
          dsimp [I_ε]; simp_rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ by
            simp; ring
        have hE_ε : (1 / 2 : ℝ) * ∑ i : Fin d, ∑ k : Fin N,
            (vε i k) ^ 2 * ((t k.succ - t k.castSucc : ℝ≥0) : ℝ) = E_φ / ε ^ 2 := by
          dsimp [E_φ, vε]; rw [mul_div_assoc]; congr 1
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_div]; refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [mul_pow]; ring
        have hsub : (fun ω i ↦ ω i + hεp i) ⁻¹' A ⊆
            (scaledWienerPath d T ε) ⁻¹' G := by
          intro ω hω
          refine hball ?_
          rw [Metric.mem_ball, dist_eq_norm]
          have htri : ‖scaledWienerPath d T ε ω - φ‖ ≤
              ‖scaledWienerPath d T ε ω - pwLinearInterp T N φ‖ +
              ‖pwLinearInterp T N φ - φ‖ := by
            simpa [sub_add_sub_cancel] using norm_add_le
              (scaledWienerPath d T ε ω - pwLinearInterp T N φ) (pwLinearInterp T N φ - φ)
          have h1 : ‖scaledWienerPath d T ε ω - pwLinearInterp T N φ‖ < r / 2 := by
            have : Nonempty (Set.Icc (0 : ℝ) T) := ⟨⟨0, le_rfl, hT.le⟩⟩
            obtain ⟨s0, _, hs0⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty
              (scaledWienerPath d T ε ω - pwLinearInterp T N φ).continuous.norm.continuousOn
            have hpt : ‖scaledWienerPath d T ε ω s0 - pwLinearInterp T N φ s0‖ =
                ‖scaledWienerPath d T ε (fun i ↦ ω i + hεp i) s0‖ := by
              congr 1; ext i
              change ε * ω i (Real.toNNReal s0.1) - pwLinearInterp T N φ s0 i =
                ε * (ω i (Real.toNNReal s0.1) + hεp i (Real.toNNReal s0.1))
              have hs_eq : hεp i (Real.toNNReal s0.1) = -ε⁻¹ * hpath i (Real.toNNReal s0.1) := by
                dsimp [hεp, hpath, vε]
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by ring
              rw [hs_eq, hhpath_eq s0 i]; field_simp [hε.ne']; ring
            exact lt_of_le_of_lt ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr
              fun u ↦ hs0 (Set.mem_univ u)) (hpt ▸ hω s0)
          have h2 : ‖pwLinearInterp T N φ - φ‖ < r / 2 := by rwa [norm_sub_rev]
          linarith
        have hmap_G : scaledWienerLaw d T ε G = wienerPi d (scaledWienerPath d T ε ⁻¹' G) :=
          Measure.map_apply (measurable_scaledWienerPath d T ε) hG.measurableSet
        rw [hmap_G]
        have hsh_m : Measurable (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ fun i ↦ ω i + hεp i) :=
          measurable_pi_iff.mpr fun i ↦
            (ContinuousMap.measurable_iff_eval.mpr fun s ↦
              ((ContinuousMap.measurable_eval s).comp (measurable_pi_apply i)).add
                measurable_const)
        have hstep1 : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω - E_φ / ε ^ 2)) ∂wienerPi d ≤
            wienerPi d (scaledWienerPath d T ε ⁻¹' G) := by
          calc ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω - E_φ / ε ^ 2)) ∂wienerPi d
              = ((wienerPi d).withDensity
                  (fun ω ↦ ENNReal.ofReal (Real.exp (I_ε ω - E_φ / ε ^ 2)))) A :=
                  (withDensity_apply _ hA_meas).symm
            _ = ((wienerPi d).map (fun ω i ↦ ω i + hεp i)) A := by
                  rw [← hE_ε]; exact (congrArg (fun ν ↦ ν A)
                    (wienerPi_shift_pwLinear t ht0 ht_mono vε)).symm
            _ = wienerPi d ((fun ω i ↦ ω i + hεp i) ⁻¹' A) := Measure.map_apply hsh_m hA_meas
            _ ≤ wienerPi d (scaledWienerPath d T ε ⁻¹' G) := measure_mono hsub
        -- Apply `ω ↦ -ω` symmetry and `e^u + e^{-u} ≥ 2`!
        have hsym_int : ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-I_ε ω)) ∂wienerPi d =
            ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d := by
          have hneg_m : Measurable (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ fun i ↦ -ω i) :=
            measurable_pi_iff.mpr fun i ↦ (ContinuousMap.measurable_iff_eval.mpr fun s ↦
              (ContinuousMap.measurable_eval s).neg).comp (measurable_pi_apply i)
          have hg_m : Measurable (fun ω : Fin d → C(ℝ≥0, ℝ) ↦ ENNReal.ofReal (Real.exp (I_ε ω))) :=
            ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
              (Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
                measurable_const.mul (((ContinuousMap.measurable_eval _).sub
                  (ContinuousMap.measurable_eval _)).comp (measurable_pi_apply i))))
          have hmp := setLIntegral_map (μ := wienerPi d) hA_meas hg_m hneg_m
          rw [wienerPi_map_neg d, hA_sym] at hmp
          rw [hmp]
          exact setLIntegral_congr_fun hA_meas fun ω _ ↦ by rw [hI_neg ω]
        have hcosh : wienerPi d A ≤
            ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d := by
          have h2 : (2 : ℝ≥0∞) * wienerPi d A ≤
              (∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d) +
              (∫⁻ ω in A, ENNReal.ofReal (Real.exp (-I_ε ω)) ∂wienerPi d) := by
            rw [← lintegral_add_left (by
              refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
              exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
                measurable_const.mul (((ContinuousMap.measurable_eval _).sub
                  (ContinuousMap.measurable_eval _)).comp (measurable_pi_apply i)))]
            calc (2 : ℝ≥0∞) * wienerPi d A = ∫⁻ _ in A, (2 : ℝ≥0∞) ∂wienerPi d := by
                    rw [setLIntegral_const]
              _ ≤ ∫⁻ ω in A, (ENNReal.ofReal (Real.exp (I_ε ω)) +
                    ENNReal.ofReal (Real.exp (-I_ε ω))) ∂wienerPi d := by
                    refine setLIntegral_mono' hA_meas fun ω _ ↦ ?_
                    rw [← ENNReal.ofReal_add (Real.exp_pos _).le (Real.exp_pos _).le]
                    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
                    refine ENNReal.ofReal_le_ofReal ?_
                    have h1 : Real.exp (I_ε ω / 2) * Real.exp (I_ε ω / 2) = Real.exp (I_ε ω) := by
                      rw [← Real.exp_add]; congr 1; ring
                    have h2' : Real.exp (-I_ε ω / 2) * Real.exp (-I_ε ω / 2) =
                        Real.exp (-I_ε ω) := by rw [← Real.exp_add]; congr 1; ring
                    have h3 : Real.exp (I_ε ω / 2) * Real.exp (-I_ε ω / 2) = 1 := by
                      rw [← Real.exp_add, show I_ε ω / 2 + -I_ε ω / 2 = 0 by ring, Real.exp_zero]
                    nlinarith [sq_nonneg (Real.exp (I_ε ω / 2) - Real.exp (-I_ε ω / 2))]
          rw [hsym_int, ← two_mul] at h2
          calc wienerPi d A
              = (2 : ℝ≥0∞)⁻¹ * (2 * wienerPi d A) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
            _ ≤ (2 : ℝ≥0∞)⁻¹ * (2 * ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d) :=
                  mul_le_mul_of_nonneg_left h2 (by simp)
            _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul]
        have hPA : ENNReal.ofReal (max 0 (1 - 2 * (d : ℝ) *
            Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)))) ≤ wienerPi d A := by
          have hbd := fw_sde_small_noise_deviation_bound hd hT (le_rfl : (0 : ℝ) ≤ 0)
            (b := fun _ : EuclideanSpace ℝ (Fin d) ↦ 0)
            (by intro _ _; simp) 0 (δ := r / 2) (ε := ε) (by positivity) hε
          have hflow0 : ∀ w, sdeFlow hT.le (le_rfl : (0 : ℝ) ≤ 0)
              (b := fun _ : EuclideanSpace ℝ (Fin d) ↦ 0) (by intro _ _; simp) 0 w = w := fun w ↦ by
            ext s i
            have h := sdeFlow_eq hT.le (le_rfl : (0 : ℝ) ≤ 0)
              (b := fun _ : EuclideanSpace ℝ (Fin d) ↦ 0) (by intro _ _; simp) 0 w s
            have h0f : ∀ u : ℝ, (if _ : u ∈ Set.Icc (0 : ℝ) T
                then (0 : EuclideanSpace ℝ (Fin d)) else 0) = 0 := fun _ ↦ by split_ifs <;> rfl
            simp_rw [h0f] at h
            rw [intervalIntegral.integral_zero, zero_add, zero_add] at h
            exact congrArg (fun x : EuclideanSpace ℝ (Fin d) ↦ x i) h
          have hcompl : Aᶜ ⊆ {ω | ∃ s : Set.Icc (0 : ℝ) T,
              r / 2 ≤ ‖scaledWienerPath d T ε ω s‖} := by
            intro ω hω
            change ¬∀ t : Set.Icc (0 : ℝ) T, ‖scaledWienerPath d T ε ω t‖ < r / 2 at hω
            push Not at hω; exact hω
          have hA_c_le : (wienerPi d).real Aᶜ ≤
              2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)) := by
            refine (measureReal_mono hcompl).trans ?_
            have hbd' : (wienerPi d).real {ω | ∃ s : Set.Icc (0 : ℝ) T,
                r / 2 ≤ ‖scaledWienerPath d T ε ω s‖} ≤
                2 * (d : ℝ) * Real.exp
                  (-(r / 2) ^ 2 / (2 * (d : ℝ) * T * Real.exp (2 * 0 * T) * ε ^ 2)) := by
              have h := hbd
              dsimp only at h
              simp_rw [hflow0, ContinuousMap.zero_apply, sub_zero] at h
              exact h
            refine hbd'.trans_eq ?_
            congr 2; simp only [mul_zero, zero_mul, Real.exp_zero, mul_one]
            field_simp [hd_pos.ne', hT.ne', hε.ne']; ring
          have hreal_A : 1 - 2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)) ≤
              (wienerPi d).real A := by
            have hsum : (wienerPi d).real A + (wienerPi d).real Aᶜ = 1 := by
              rw [← measureReal_union disjoint_compl_right hA_meas.compl, Set.union_compl_self,
                probReal_univ]
            linarith
          rw [← ENNReal.ofReal_toReal (measure_ne_top (wienerPi d) A)]
          exact ENNReal.ofReal_le_ofReal (max_le ENNReal.toReal_nonneg hreal_A)
        calc ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2) *
              max 0 (1 - 2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))))
            = ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2)) *
              ENNReal.ofReal (max 0 (1 - 2 * (d : ℝ) *
                Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)))) :=
                ENNReal.ofReal_mul (Real.exp_pos _).le
          _ ≤ ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2)) * wienerPi d A :=
                mul_le_mul_of_nonneg_left hPA (by simp)
          _ ≤ ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2)) *
                ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d :=
                mul_le_mul_of_nonneg_left hcosh (by simp)
          _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (-E_φ / ε ^ 2)) *
                ENNReal.ofReal (Real.exp (I_ε ω)) ∂wienerPi d :=
                (lintegral_const_mul _ (by
                  refine ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp ?_)
                  exact Finset.measurable_sum _ fun i _ ↦ Finset.measurable_sum _ fun k _ ↦
                    measurable_const.mul (((ContinuousMap.measurable_eval _).sub
                      (ContinuousMap.measurable_eval _)).comp (measurable_pi_apply i)))).symm
          _ = ∫⁻ ω in A, ENNReal.ofReal (Real.exp (I_ε ω - E_φ / ε ^ 2)) ∂wienerPi d :=
                setLIntegral_congr_fun hA_meas fun ω _ ↦ by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring
          _ ≤ wienerPi d (scaledWienerPath d T ε ⁻¹' G) := hstep1
      -- Take `ε² log` and `liminf_{ε → 0⁺}`!
      have hterm_lim : Tendsto (fun ε : ℝ ↦
          1 - 2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2))) (𝓝[>] 0) (𝓝 1) := by
        have hinv : Tendsto (fun ε : ℝ ↦ (ε ^ 2)⁻¹) (𝓝[>] 0) atTop :=
          tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
            (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
            (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
                change 0 < ε ^ 2; positivity))
        have hneg : Tendsto (fun ε : ℝ ↦ -r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)) (𝓝[>] 0) atBot :=
          (tendsto_neg_atTop_atBot.comp (hinv.const_mul_atTop
            (by positivity : 0 < r ^ 2 / (8 * (d : ℝ) * T)))).congr fun ε ↦ by
            change -(r ^ 2 / (8 * (d : ℝ) * T) * (ε ^ 2)⁻¹) = _; ring
        have he := (Real.tendsto_exp_atBot.comp hneg).const_mul (2 * (d : ℝ))
        simpa using tendsto_const_nhds.sub he
      have hev_half : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          (1 / 2 : ℝ) ≤ 1 - 2 * (d : ℝ) * Real.exp (-r ^ 2 / (8 * (d : ℝ) * T * ε ^ 2)) :=
        (hterm_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))).mono fun _ h ↦ h.le
      have hev_lb : ∀ᶠ ε : ℝ in 𝓝[>] 0,
          ((ε ^ 2 * Real.log (1 / 2 : ℝ) - E_φ : ℝ) : EReal) ≤
            scaledLogProb ε (scaledWienerLaw d T ε G) := by
        filter_upwards [self_mem_nhdsWithin, hev_half] with ε (hε : 0 < ε) hhalf
        have h1 : ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-E_φ / ε ^ 2)) ≤
            scaledWienerLaw d T ε G := by
          refine (ENNReal.ofReal_le_ofReal ?_).trans (hprob_lb ε hε)
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hhalf.trans (le_max_right _ _)) (Real.exp_pos _).le
        exact (scaledLogProb_ofReal_exp hε (by norm_num : (0 : ℝ) < 1 / 2)).symm.le.trans
          (scaledLogProb_mono (measure_ne_top _ _) h1)
      have hlim_lb : Tendsto (fun ε : ℝ ↦ ((ε ^ 2 * Real.log (1 / 2 : ℝ) - E_φ : ℝ) : EReal))
          (𝓝[>] 0) (𝓝 ((-E_φ : ℝ) : EReal)) := by
        have hc : Continuous (fun ε : ℝ ↦ ε ^ 2 * Real.log (1 / 2 : ℝ) - E_φ) := by fun_prop
        exact (continuous_coe_real_ereal.tendsto (-E_φ)).comp
          (by simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds)
      have hfin : ((-E_φ : ℝ) : EReal) ≤
          Filter.liminf (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε G)) (𝓝[>] 0) :=
        hlim_lb.liminf_eq.symm.trans_le
          (liminf_le_liminf hev_lb (by isBoundedDefault) (by isBoundedDefault))
      have hrate_le : negRate (cmEnergy0 hT.le φ) ≤ ((-E_φ : ℝ) : EReal) := by
        have hcm_eq : cmEnergy0 hT.le φ = cmEnergy φ := by
          unfold cmEnergy0; rw [ite_eq_left hφ0]
        rw [negRate, ite_eq_right htop, hcm_eq]
        exact EReal.coe_le_coe_iff.mpr (neg_le_neg hE_le)
      exact hrate_le.trans hfin
  -- Take supremum over all `φ ∈ G`
  set I0 := sInf (cmEnergy0 hT.le '' G)
  unfold negRate
  split_ifs with htop
  · exact bot_le
  · refine le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_
    cases z using EReal.rec with
    | bot => exact bot_le
    | top => exact absurd hz (not_lt_of_ge le_top)
    | coe r =>
      have hnn : 0 ≤ I0.toReal := ENNReal.toReal_nonneg
      have hr : r < -I0.toReal := EReal.coe_lt_coe_iff.mp hz
      let δ : ℝ := (-I0.toReal - r) / 2
      have hδ : 0 < δ := by dsimp [δ]; linarith
      have hlt : I0 < ENNReal.ofReal (I0.toReal + δ) := by
        calc I0 = ENNReal.ofReal I0.toReal := (ENNReal.ofReal_toReal htop).symm
          _ < ENNReal.ofReal (I0.toReal + δ) :=
              (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
      obtain ⟨_, ⟨φ, hφG, rfl⟩, hφlt⟩ := sInf_lt_iff.mp hlt
      have hle : ((-(I0.toReal + δ) : ℝ) : EReal) ≤
          Filter.liminf (fun ε : ℝ ↦ scaledLogProb ε (scaledWienerLaw d T ε G)) (𝓝[>] 0) := by
        have h1 := (negRate_mono hφlt.le).trans (hpoint φ hφG)
        have h2 : negRate (ENNReal.ofReal (I0.toReal + δ)) = ((-(I0.toReal + δ) : ℝ) : EReal) := by
          simp [negRate, ENNReal.ofReal_ne_top,
            ENNReal.toReal_ofReal (by linarith : 0 ≤ I0.toReal + δ)]
        rwa [h2] at h1
      exact (EReal.coe_le_coe_iff.mpr (by dsimp [δ]; linarith)).trans hle

/-- **Full Path-Space Schilder's Theorem** ([dembozeitouni1998], Theorem 5.2.3)
in `C([0, T], ℝ^d)` on `wienerPi d`: for every `d ≥ 1` and `T > 0`, the laws of `ε W`
satisfy the complete LDP at speed `ε²` with good Cameron–Martin rate function `cmEnergy0`.
This differs from [dembozeitouni1998] by using the Riesz partition supremum `cmEnergy0`. -/
@[main_result, cite dembozeitouni1998
  "Theorem 5.2.3 (Schilder's theorem in C([0, T], ℝ^d))" (relation := adapted)]
theorem schilder_ldp {d : ℕ} (hd : 1 ≤ d) {T : ℝ} (hT : 0 < T) :
    SatisfiesLDP (scaledWienerLaw d T) (cmEnergy0 hT.le) :=
  ⟨cmEnergy0_isGood d hT.le, fun _ hF ↦ schilder_ldp_upper hd hT hF,
    fun _ hG ↦ schilder_ldp_lower hd hT hG⟩

end SchilderTheorem

/-! ### 8. Full Path-Space Freidlin–Wentzell LDP & Exact Action Functional -/

section FullFreidlinWentzell

open OptimizationDynamics.OptimalControl.Stochastic.BesselPolarity

/-- Exact **SDE drift residual** (inverse pathwise Itô map) for additive-noise SDEs:
`sdeResidual ψ t := ψ t - x₀ - ∫₀ᵗ b(ψ s) ds`. -/
def sdeResidual {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (_hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (ψ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ ψ t - x₀ - ∫ s in (0 : ℝ)..t.1,
      if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0, by
    have hb_cont : Continuous b :=
      (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
        simpa [dist_eq_norm, Real.coe_toNNReal L _hL] using hb x y).continuous
    have hg_cont : ContinuousOn (fun s : ℝ ↦
        if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0) (Set.Icc (0 : ℝ) T) :=
      ((hb_cont.comp ψ.continuous).comp
        ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk fun s ↦
          ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩)).continuousOn.congr fun s hs ↦ by
        simp only [dite_eq_left hs, Function.comp_def, id_eq, clamp_eq_self hs]
    refine (ψ.continuous.sub continuous_const).sub ?_
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hg_cont
    set M' := max M 0
    refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal M') fun t₁ t₂ ↦ ?_).continuous
    rw [dist_eq_norm, Real.coe_toNNReal M' (le_max_right _ _)]
    have hi : ∀ a c : Set.Icc (0 : ℝ) T,
        IntervalIntegrable (fun s ↦ if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0)
          volume a.1 c.1 := fun a c ↦
      (hg_cont.mono fun s hs ↦
        ⟨(Set.mem_uIcc.mp hs).elim (fun h ↦ a.2.1.trans h.1) (fun h ↦ c.2.1.trans h.1),
         (Set.mem_uIcc.mp hs).elim (fun h ↦ h.2.trans c.2.2) (fun h ↦ h.2.trans a.2.2)⟩
      ).intervalIntegrable
    have hsub : (∫ s in (0 : ℝ)..t₁.1, if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0) -
        (∫ s in (0 : ℝ)..t₂.1, if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0) =
        ∫ s in t₂.1..t₁.1, if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ ⟨s, hs⟩) else 0 := by
      have := intervalIntegral.integral_add_adjacent_intervals (hi ⟨0, le_rfl, hT⟩ t₂) (hi t₂ t₁)
      rw [← this]; abel
    rw [hsub]
    have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := t₂.1) (b := t₁.1)
      (C := M') fun s hs ↦ by
        have hsT : s ∈ Set.Icc (0 : ℝ) T :=
          ⟨(Set.mem_uIoc.mp hs).elim (fun h ↦ t₂.2.1.trans h.1.le) (fun h ↦ t₁.2.1.trans h.1.le),
           (Set.mem_uIoc.mp hs).elim (fun h ↦ h.2.trans t₁.2.2) (fun h ↦ h.2.trans t₂.2.2)⟩
        exact (hM s hsT).trans (le_max_left _ _)
    simpa [dist_eq_norm, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using hbd⟩

/-- Exact inverse relationship between `sdeFlow` and `sdeResidual`. -/
lemma sdeFlow_eq_iff_sdeResidual_eq {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (w ψ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    sdeFlow hT hL hb x₀ w = ψ ↔ sdeResidual hT hL hb x₀ ψ = w := by
  constructor
  · rintro rfl; ext t i
    have h := sdeFlow_eq hT hL hb x₀ w t
    change (sdeFlow hT hL hb x₀ w t - x₀ - ∫ s in (0 : ℝ)..t.1,
      if hs : s ∈ Set.Icc (0 : ℝ) T then b (sdeFlow hT hL hb x₀ w ⟨s, hs⟩) else 0) i = w t i
    rw [h]
    have hsub : x₀ + (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) T then b (sdeFlow hT hL hb x₀ w ⟨s, hs⟩) else 0) +
        w t - x₀ - (∫ s in (0 : ℝ)..t.1,
        if hs : s ∈ Set.Icc (0 : ℝ) T then b (sdeFlow hT hL hb x₀ w ⟨s, hs⟩) else 0) = w t := by
      abel
    rw [hsub]
  · intro hres
    refine (existsUnique_sdeFlow hT hL hb x₀ w).unique
      (sdeFlow_eq hT hL hb x₀ w) fun t ↦ ?_
    have h := congrFun (congrArg DFunLike.coe hres) t
    change ψ t - x₀ - ∫ s in (0 : ℝ)..t.1, _ = w t at h
    rw [← h]; abel

/-- **Full Freidlin–Wentzell Action Functional** `I_T(ψ) = cmEnergy0 (ψ - x₀ - ∫₀· b(ψ(s)) ds)`
on `C([0, T], ℝ^d)`. For `C¹` paths `ψ` with `ψ 0 = x₀`, this equals
`½ ∫₀ᵀ ‖ψ'(t) - b(ψ(t))‖² dt` identically! -/
def fwActionRate {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (ψ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) : ℝ≥0∞ :=
  cmEnergy0 hT (sdeResidual hT hL hb x₀ ψ)

lemma contractRate_sdeFlow_eq_fwActionRate {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (ψ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    contractRate (sdeFlow hT hL hb x₀) (cmEnergy0 hT) ψ = fwActionRate hT hL hb x₀ ψ := by
  unfold contractRate fwActionRate
  have hset : {w | sdeFlow hT hL hb x₀ w = ψ} = {sdeResidual hT hL hb x₀ ψ} := by
    ext w; simp [sdeFlow_eq_iff_sdeResidual_eq]
  rw [hset, Set.image_singleton, csInf_singleton]

/-- Continuity of the pathwise Itô map `sdeFlow hT hL hb x₀` in the sup-norm on `C([0, T], ℝ^d)`. -/
lemma continuous_sdeFlow {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    Continuous (sdeFlow hT hL hb x₀) :=
  (LipschitzWith.of_dist_le_mul (K := Real.toNNReal (Real.exp (L * T))) fun w₁ w₂ ↦ by
    rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (Real.exp_pos _).le]
    refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
    exact (sdeFlow_lipschitz hT hL hb x₀ w₁ w₂ t).trans
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left t.2.2 hL))
        (norm_nonneg _))).continuous

/-- **Exact integral representation of `cmEnergy`** for any `C¹` path `γ : ℝ → E` with
continuous derivative `γ'`: `cmEnergy γ = ENNReal.ofReal (½ ∫₀ᵀ ‖γ'(t)‖² dt)`! -/
theorem cmEnergy_of_hasDerivAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {T : ℝ} (hT : 0 < T) {γ γ' : ℝ → E}
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt γ (γ' t) t)
    (hγ'_cont : Continuous γ') :
    let γC : C(Set.Icc (0 : ℝ) T, E) :=
      ⟨fun t ↦ γ t.1, ContinuousOn.comp_continuous (fun t ht ↦
        (hd t ht).continuousAt.continuousWithinAt) continuous_subtype_val (fun t ↦ t.2)⟩
    cmEnergy γC = ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) := by
  intro γC
  have hcs_int : ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ T →
      ‖γ b - γ a‖ ^ 2 / (2 * (b - a)) ≤ (1 / 2 : ℝ) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
    intro a b ha hab hb
    have hftc : γ b - γ a = ∫ t in a..b, γ' t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t ht ↦ hd t (by
          rw [Set.uIcc_of_le hab.le] at ht; exact ⟨ha.trans ht.1, ht.2.trans hb⟩))
        (hγ'_cont.intervalIntegrable a b)).symm
    have hnorm : ‖γ b - γ a‖ ≤ ∫ t in a..b, ‖γ' t‖ := by
      rw [hftc]; exact intervalIntegral.norm_integral_le_integral_norm hab.le
    set m : ℝ := (∫ t in a..b, ‖γ' t‖) / (b - a)
    have hvar : 0 ≤ ∫ t in a..b, (‖γ' t‖ - m) ^ 2 :=
      intervalIntegral.integral_nonneg hab.le fun _ _ ↦ sq_nonneg _
    have hexp : ∫ t in a..b, (‖γ' t‖ - m) ^ 2 =
        (∫ t in a..b, ‖γ' t‖ ^ 2) - 2 * m * (∫ t in a..b, ‖γ' t‖) + m ^ 2 * (b - a) := by
      have h1 : (fun t : ℝ ↦ (‖γ' t‖ - m) ^ 2) =
          fun t ↦ (‖γ' t‖ ^ 2 - 2 * m * ‖γ' t‖) + m ^ 2 := by ext t; ring
      have hi_sq : IntervalIntegrable (fun t ↦ ‖γ' t‖ ^ 2) volume a b :=
        (hγ'_cont.norm.pow 2).intervalIntegrable a b
      have hi_lin : IntervalIntegrable (fun t ↦ 2 * m * ‖γ' t‖) volume a b :=
        (hγ'_cont.norm.const_mul _).intervalIntegrable a b
      rw [h1, intervalIntegral.integral_add (hi_sq.sub hi_lin) intervalIntegrable_const,
        intervalIntegral.integral_sub hi_sq hi_lin,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul]
      ring
    have hcs : (∫ t in a..b, ‖γ' t‖) ^ 2 ≤ (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
      rw [hexp] at hvar; dsimp [m] at hvar
      have hba : 0 < b - a := sub_pos.mpr hab
      have hmul := mul_le_mul_of_nonneg_left hvar hba.le
      have halg : (b - a) * ((∫ t in a..b, ‖γ' t‖ ^ 2) - 2 * m * (∫ t in a..b, ‖γ' t‖) +
          m ^ 2 * (b - a)) =
          (b - a) * (∫ t in a..b, ‖γ' t‖ ^ 2) - (∫ t in a..b, ‖γ' t‖) ^ 2 := by
        dsimp [m]; field_simp [hba.ne']; ring
      linarith
    have hsq : ‖γ b - γ a‖ ^ 2 ≤ (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 :=
      (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans hcs
    rw [div_le_iff₀ (by linarith)]; linarith
  refine le_antisymm ?_ ?_
  · -- Upper bound `cmEnergy γC ≤ ½ ∫₀ᵀ ‖γ'‖²`
    refine iSup_le fun n ↦ iSup_le fun p ↦ ?_
    by_cases hsm : StrictMono (fun i : Fin (n + 1) ↦ (p i).1)
    · rw [ite_eq_left hsm]
      calc ∑ i : Fin n, pairEnergy γC (p i.castSucc) (p i.succ)
          ≤ ∑ i : Fin n, ENNReal.ofReal
              ((1 / 2 : ℝ) * ∫ t in (p i.castSucc).1..(p i.succ).1, ‖γ' t‖ ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ by
              unfold pairEnergy
              have hlt : (p i.castSucc).1 < (p i.succ).1 := hsm Fin.castSucc_lt_succ
              rw [ite_eq_left hlt]
              exact ENNReal.ofReal_le_ofReal
                (hcs_int _ _ (p i.castSucc).2.1 hlt (p i.succ).2.2)
        _ = ENNReal.ofReal ((1 / 2 : ℝ) *
              ∑ i : Fin n, ∫ t in (p i.castSucc).1..(p i.succ).1, ‖γ' t‖ ^ 2) := by
            rw [← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (by norm_num)
              (intervalIntegral.integral_nonneg (hsm Fin.castSucc_lt_succ).le
                fun _ _ ↦ sq_nonneg _),
              Finset.mul_sum]
        _ = ENNReal.ofReal ((1 / 2 : ℝ) *
              ∫ t in (p 0).1..(p (Fin.last n)).1, ‖γ' t‖ ^ 2) := by
            congr 2
            let aSeq (i : ℕ) : ℝ := if hi : i ≤ n then (p ⟨i, by omega⟩).1 else 0
            have heq := intervalIntegral.sum_integral_adjacent_intervals (μ := volume) (a := aSeq)
              (f := fun t ↦ ‖γ' t‖ ^ 2) (n := n)
              (fun _ _ ↦ (hγ'_cont.norm.pow 2).intervalIntegrable _ _)
            have ha0 : aSeq 0 = (p 0).1 := by simp [aSeq]
            have han : aSeq n = (p (Fin.last n)).1 := by simp [aSeq, Fin.last]
            rw [ha0, han] at heq
            rw [← heq, ← Fin.sum_univ_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            have hk1 : aSeq i.val = (p i.castSucc).1 := by simp [aSeq, i.isLt.le]; rfl
            have hk2 : aSeq (i.val + 1) = (p i.succ).1 := by simp [aSeq, i.isLt]; rfl
            rw [hk1, hk2]
        _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) := by
            refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ (by norm_num))
            have h1 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := fun t ↦ ‖γ' t‖ ^ 2)
              ((hγ'_cont.norm.pow 2).intervalIntegrable 0 (p 0).1)
              ((hγ'_cont.norm.pow 2).intervalIntegrable (p 0).1 (p (Fin.last n)).1)
            have h2 := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
              (f := fun t ↦ ‖γ' t‖ ^ 2)
              ((hγ'_cont.norm.pow 2).intervalIntegrable 0 (p (Fin.last n)).1)
              ((hγ'_cont.norm.pow 2).intervalIntegrable (p (Fin.last n)).1 T)
            have hn1 : 0 ≤ ∫ t in (0 : ℝ)..(p 0).1, ‖γ' t‖ ^ 2 :=
              intervalIntegral.integral_nonneg (p 0).2.1 fun _ _ ↦ sq_nonneg _
            have hn2 : 0 ≤ ∫ t in (p (Fin.last n)).1..T, ‖γ' t‖ ^ 2 :=
              intervalIntegral.integral_nonneg (p (Fin.last n)).2.2 fun _ _ ↦ sq_nonneg _
            linarith
    · rw [ite_eq_right hsm]; exact bot_le
  · -- Lower bound `½ ∫₀ᵀ ‖γ'‖² ≤ cmEnergy γC` via uniform partition Riemann sum
    have hnn : 0 ≤ (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2 :=
      mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg hT.le fun _ _ ↦ sq_nonneg _)
    have huc : UniformContinuousOn γ' (Set.Icc 0 T) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hγ'_cont.continuousOn
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hγ'_cont.continuousOn
    set M' := max M 0
    have hlb : ∀ δ : ℝ, 0 < δ →
        ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) - δ) ≤ cmEnergy γC := by
      intro δ hδ
      set η_v : ℝ := δ / (2 * T * (M' + 1))
      have hηv : 0 < η_v := by positivity
      obtain ⟨η, hη, hηb⟩ := Metric.uniformContinuousOn_iff.mp huc η_v hηv
      obtain ⟨N, hN_ge⟩ := exists_nat_ge (max 1 (T / η + 1))
      have hN : 1 ≤ N := by
        have : (1 : ℝ) ≤ (N : ℝ) := (le_max_left _ _).trans hN_ge
        exact_mod_cast this
      have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
      set h : ℝ := T / (N : ℝ)
      have hh_pos : 0 < h := by dsimp [h]; positivity
      have hh_lt : h < η := by
        have h1 : T / η + 1 ≤ (N : ℝ) := (le_max_right _ _).trans hN_ge
        rw [div_lt_iff₀ hN_pos]
        have := (div_lt_iff₀ hη).mp (by linarith : T / η < (N : ℝ))
        linarith
      let p (k : Fin (N + 1)) : Set.Icc (0 : ℝ) T :=
        ⟨(k.val : ℝ) * h, unif_grid_mem hT.le hN k.val (Nat.lt_succ_iff.mp k.isLt)⟩
      have hsm : StrictMono (fun k : Fin (N + 1) ↦ (p k).1) := fun i j hij ↦
        mul_lt_mul_of_pos_right (Nat.cast_lt.mpr hij) hh_pos
      have hcell : ∀ k : Fin N,
          (1 / 2 : ℝ) * ∫ t in (p k.castSucc).1..(p k.succ).1, ‖γ' t‖ ^ 2 ≤
          ‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h) + h * (2 * M' * η_v) := fun k ↦ by
        set a := (p k.castSucc).1
        set b := (p k.succ).1
        have hba : b - a = h := by dsimp [a, b, p]; push_cast; ring
        have hftc : γ b - γ a = ∫ t in a..b, γ' t :=
          (intervalIntegral.integral_eq_sub_of_hasDerivAt
            (fun t ht ↦ hd t (by
              rw [Set.uIcc_of_le (by linarith : a ≤ b)] at ht
              exact ⟨(p k.castSucc).2.1.trans ht.1, ht.2.trans (p k.succ).2.2⟩))
            (hγ'_cont.intervalIntegrable a b)).symm
        have hclose : ‖(γ b - γ a) - h • γ' a‖ ≤ h * η_v := by
          have hsub : (γ b - γ a) - h • γ' a = ∫ t in a..b, (γ' t - γ' a) := by
            rw [hftc, intervalIntegral.integral_sub (hγ'_cont.intervalIntegrable a b)
              intervalIntegrable_const, intervalIntegral.integral_const, hba]
          rw [hsub]
          have hbd := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
            (C := η_v) fun t ht ↦ by
              rw [Set.uIoc_of_le (by linarith : a ≤ b)] at ht
              have ht_mem : t ∈ Set.Icc (0 : ℝ) T :=
                ⟨(p k.castSucc).2.1.trans ht.1.le, ht.2.trans (p k.succ).2.2⟩
              have hdt : dist t a < η := by
                rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
                linarith [ht.2, hba, hh_lt]
              have hlt' : ‖γ' t - γ' a‖ < η_v := by
                simpa [dist_eq_norm] using hηb t ht_mem a (p k.castSucc).2 hdt
              exact hlt'.le
          rwa [abs_of_pos (by linarith : 0 < b - a), hba, mul_comm] at hbd
        have havg_bd : ‖γ' a‖ - η_v ≤ ‖γ b - γ a‖ / h := by
          have h1 : ‖h • γ' a‖ - ‖(γ b - γ a) - h • γ' a‖ ≤ ‖γ b - γ a‖ := by
            have h' := norm_sub_norm_le (h • γ' a) (γ b - γ a)
            rw [norm_sub_rev (h • γ' a) (γ b - γ a)] at h'; linarith
          rw [norm_smul, Real.norm_of_nonneg hh_pos.le] at h1
          rw [le_div_iff₀ hh_pos]; linarith
        have hpt_bd : ∀ t ∈ Set.Icc a b, ‖γ' t‖ ^ 2 ≤
            (‖γ b - γ a‖ / h) ^ 2 + 4 * M' * η_v := fun t ht ↦ by
          have ht_mem : t ∈ Set.Icc (0 : ℝ) T :=
            ⟨(p k.castSucc).2.1.trans ht.1, ht.2.trans (p k.succ).2.2⟩
          have hdt : dist t a < η := by
            rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
            linarith [ht.2, hba, hh_lt]
          have hd_t : ‖γ' t - γ' a‖ ≤ η_v := by
            have hlt' : ‖γ' t - γ' a‖ < η_v := by
              simpa [dist_eq_norm] using hηb t ht_mem a (p k.castSucc).2 hdt
            exact hlt'.le
          have hnorm_t : ‖γ' t‖ ≤ ‖γ b - γ a‖ / h + 2 * η_v := by
            have h' := norm_sub_le_norm_sub_add_norm_sub (γ' t) (γ' a) 0
            simp only [sub_zero] at h'; linarith [h', hd_t, havg_bd]
          have hsum_bd : ‖γ' t‖ + (‖γ b - γ a‖ / h) ≤ 2 * M' := by
            have h1 : ‖γ' t‖ ≤ M' := (hM t ht_mem).trans (le_max_left _ _)
            have h2 : ‖γ b - γ a‖ ≤ h * M' := by
              rw [hftc]
              have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b)
                (C := M') fun s hs ↦ by
                  rw [Set.uIoc_of_le (by linarith : a ≤ b)] at hs
                  exact (hM s ⟨(p k.castSucc).2.1.trans hs.1.le,
                    hs.2.trans (p k.succ).2.2⟩).trans (le_max_left _ _)
              rwa [abs_of_pos (by linarith : 0 < b - a), hba, mul_comm] at this
            have h3 : ‖γ b - γ a‖ / h ≤ M' := (div_le_iff₀ hh_pos).mpr (by linarith)
            linarith
          have hdif : ‖γ' t‖ - ‖γ b - γ a‖ / h ≤ 2 * η_v := by linarith
          nlinarith [norm_nonneg (γ' t), div_nonneg (norm_nonneg (γ b - γ a)) hh_pos.le]
        have hint_le : ∫ t in a..b, ‖γ' t‖ ^ 2 ≤
            h * ((‖γ b - γ a‖ / h) ^ 2 + 4 * M' * η_v) := by
          have := intervalIntegral.integral_mono_on (μ := volume) (by linarith : a ≤ b)
            ((hγ'_cont.norm.pow 2).intervalIntegrable a b) intervalIntegrable_const hpt_bd
          rw [intervalIntegral.integral_const, smul_eq_mul, hba] at this
          exact this
        have hsimp : h * ((‖γ b - γ a‖ / h) ^ 2) = ‖γ b - γ a‖ ^ 2 / h := by
          rw [div_pow]; field_simp [hh_pos.ne']
        rw [mul_add, hsimp] at hint_le
        have hhalf : (1 / 2 : ℝ) * (‖γ b - γ a‖ ^ 2 / h) = ‖γ b - γ a‖ ^ 2 / (2 * h) := by ring
        linarith
      have hsum_le : (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) ≤
          (∑ k : Fin N, ‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h)) + δ := by
        have hsplit : ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2 =
            ∑ k : Fin N, ∫ t in (p k.castSucc).1..(p k.succ).1, ‖γ' t‖ ^ 2 := by
          have h_adj := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
            (a := fun k : ℕ ↦ (k : ℝ) * h) (f := fun t ↦ ‖γ' t‖ ^ 2) (n := N) fun _ _ ↦
            (hγ'_cont.norm.pow 2).intervalIntegrable _ _
          simp only [Nat.cast_zero, zero_mul] at h_adj
          rw [show (N : ℝ) * h = T by dsimp [h]; field_simp [hN_pos.ne']] at h_adj
          rw [← h_adj, ← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun k _ ↦ by
            change ∫ t in (k.val : ℝ) * h..((k.val + 1 : ℕ) : ℝ) * h, ‖γ' t‖ ^ 2 =
              ∫ t in (k.val : ℝ) * h..((k.val + 1 : ℕ) : ℝ) * h, ‖γ' t‖ ^ 2
            rfl
        rw [hsplit, Finset.mul_sum]
        calc ∑ k : Fin N, (1 / 2 : ℝ) * ∫ t in (p k.castSucc).1..(p k.succ).1, ‖γ' t‖ ^ 2
            ≤ ∑ k : Fin N, (‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h) +
                h * (2 * M' * η_v)) := Finset.sum_le_sum fun k _ ↦ hcell k
          _ = (∑ k : Fin N, ‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h)) +
                T * (2 * M' * η_v) := by
              rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                nsmul_eq_mul, ← mul_assoc,
                show (N : ℝ) * h = T by dsimp [h]; field_simp [hN_pos.ne']]
          _ ≤ (∑ k : Fin N, ‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h)) + δ := by
              refine add_le_add le_rfl ?_
              dsimp [η_v]
              have hden : 0 < 2 * T * (M' + 1) := by positivity
              rw [show T * (2 * M' * (δ / (2 * T * (M' + 1)))) =
                  δ * (M' / (M' + 1)) by field_simp [hT.ne', hden.ne']]
              exact mul_le_of_le_one_right hδ.le
                ((div_le_one (by positivity)).mpr (by linarith))
      calc ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) - δ)
          ≤ ENNReal.ofReal (∑ k : Fin N,
              ‖γ (p k.succ).1 - γ (p k.castSucc).1‖ ^ 2 / (2 * h)) :=
            ENNReal.ofReal_le_ofReal (by linarith)
        _ = ∑ k : Fin N, pairEnergy γC (p k.castSucc) (p k.succ) := by
            rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            unfold pairEnergy
            rw [ite_eq_left (hsm Fin.castSucc_lt_succ)]
            congr 2; dsimp [p]; push_cast; ring
        _ = (if StrictMono (fun k : Fin (N + 1) ↦ (p k).1) then
              ∑ k : Fin N, pairEnergy γC (p k.castSucc) (p k.succ) else 0) := by
            rw [ite_eq_left hsm]
        _ ≤ cmEnergy γC := le_iSup_of_le N (le_iSup_of_le p le_rfl)
    refine le_of_forall_lt fun z hz ↦ ?_
    have hfin : z ≠ ⊤ := ne_top_of_lt (hz.trans ENNReal.ofReal_lt_top)
    have hznn : 0 ≤ z.toReal := ENNReal.toReal_nonneg
    have hI_pos : 0 < (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2 := by
      by_contra hnp; push Not at hnp
      rw [ENNReal.ofReal_of_nonpos hnp] at hz
      exact not_lt_of_ge bot_le hz
    have hr : z.toReal < (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2 := by
      rw [← ENNReal.ofReal_toReal hfin] at hz
      exact (ENNReal.ofReal_lt_ofReal_iff hI_pos).mp hz
    let δ := ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) - z.toReal) / 2
    have hδ : 0 < δ := by dsimp [δ]; linarith
    have hlt : z < ENNReal.ofReal ((1 / 2 : ℝ) * (∫ t in (0 : ℝ)..T, ‖γ' t‖ ^ 2) - δ) := by
      rw [← ENNReal.ofReal_toReal hfin]
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [δ]; linarith)).mpr (by dsimp [δ]; linarith)
    exact hlt.trans_le (hlb δ hδ)

/-- **Exact classical Freidlin–Wentzell action integral** for any `C¹` path `ψ` with `ψ 0 = x₀`:
`fwActionRate hT.le hL hb x₀ ψ = ENNReal.ofReal (½ ∫₀ᵀ ‖ψ'(t) - b(ψ(t))‖² dt)`!
Adapted from [freidlinwentzell2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite freidlinwentzell2012
  "Chapter 4, Section 1 (Action functional for C¹ paths)" (relation := adapted)]
theorem fwActionRate_eq_integral_of_hasDerivAt {d : ℕ} {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {ψ ψ' : ℝ → EuclideanSpace ℝ (Fin d)}
    (hψ0 : ψ 0 = x₀)
    (hd : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt ψ (ψ' t) t)
    (hψ'_cont : Continuous ψ') :
    let ψC : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
      ⟨fun t ↦ ψ t.1, ContinuousOn.comp_continuous (fun t ht ↦
        (hd t ht).continuousAt.continuousWithinAt) continuous_subtype_val (fun t ↦ t.2)⟩
    fwActionRate hT.le hL hb x₀ ψC =
      ENNReal.ofReal ((1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T, ‖ψ' t - b (ψ t)‖ ^ 2) := by
  intro ψC
  have hb_cont : Continuous b :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal L) fun x y ↦ by
      simpa [dist_eq_norm, Real.coe_toNNReal L hL] using hb x y).continuous
  let ψ_ext (s : ℝ) : EuclideanSpace ℝ (Fin d) := ψ (max 0 (min s T))
  have hψ_ext_cont : Continuous ψ_ext :=
    ψC.continuous.comp ((continuous_const.max (continuous_id.min continuous_const)).subtype_mk
      fun s ↦ ⟨le_max_left _ _, max_le hT.le (min_le_right _ _)⟩)
  let g (s : ℝ) : EuclideanSpace ℝ (Fin d) := b (ψ_ext s)
  have hg_cont : Continuous g := hb_cont.comp hψ_ext_cont
  let γ (t : ℝ) : EuclideanSpace ℝ (Fin d) := ψ t - x₀ - ∫ s in (0 : ℝ)..t, g s
  let γ' (t : ℝ) : EuclideanSpace ℝ (Fin d) := ψ' t - g t
  have hγ_d : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt γ (γ' t) t := fun t ht ↦ by
    have h1 := (hd t ht).sub_const x₀
    have h2 := intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable 0 t)
      (hg_cont.stronglyMeasurableAtFilter volume (𝓝 t)) hg_cont.continuousAt
    exact h1.sub h2
  have hγ_eq : ∀ t : Set.Icc (0 : ℝ) T, sdeResidual hT.le hL hb x₀ ψC t = γ t.1 := fun t ↦ by
    change ψ t.1 - x₀ - ∫ s in (0 : ℝ)..t.1,
      (if hs : s ∈ Set.Icc (0 : ℝ) T then b (ψ s) else 0) = _
    congr 1; exact intervalIntegral.integral_congr fun s hs ↦ by
      rw [Set.uIcc_of_le t.2.1] at hs
      have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans t.2.2⟩
      simp [hsT, g, ψ_ext, clamp_eq_self hsT]
  have hres0 : sdeResidual hT.le hL hb x₀ ψC ⟨0, ⟨le_rfl, hT.le⟩⟩ = 0 := by
    rw [hγ_eq]; simp [γ, hψ0]
  unfold fwActionRate cmEnergy0
  rw [ite_eq_left hres0]
  have hγ_cont : Continuous (fun t : Set.Icc (0 : ℝ) T ↦ γ t.1) := by
    have hcont_int : Continuous (fun t : ℝ ↦ ∫ s in (0 : ℝ)..t, g s) :=
      intervalIntegral.continuous_primitive (fun a b ↦ hg_cont.intervalIntegrable a b) 0
    exact (ψC.continuous.sub continuous_const).sub (hcont_int.comp continuous_subtype_val)
  have hfun_eq : sdeResidual hT.le hL hb x₀ ψC = ⟨fun t ↦ γ t.1, hγ_cont⟩ :=
    ContinuousMap.ext hγ_eq
  rw [hfun_eq, cmEnergy_of_hasDerivAt hT hγ_d (hψ'_cont.sub hg_cont)]
  congr 2
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [Set.uIcc_of_le hT.le] at ht
  simp [γ', g, ψ_ext, clamp_eq_self ht]

/-- Law of the small-noise SDE `dX_ε = b(X_ε) dt + ε σ dW` on `C([0, T], ℝ^d)`. -/
def fwSDELawConst {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Measure C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  (scaledWienerLaw d T ε).map fun w : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ↦
    sdeFlow hT hL hb x₀ ⟨fun t ↦ σ (w t), σ.continuous.comp w.continuous⟩

/-- Law of the small-noise additive SDE `dX_ε = b(X_ε) dt + ε dW` on `C([0, T], ℝ^d)`. -/
def fwSDELaw {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) (ε : ℝ) :
    Measure C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
  (scaledWienerLaw d T ε).map (sdeFlow hT hL hb x₀)

/-- **Full Path-Space Freidlin–Wentzell LDP with Constant Diffusion Matrix `σ`**
for `dX_ε = b(X_ε) dt + ε σ dW` on `C([0, T], ℝ^d)` (under `wienerPi d`):
proves goodness of the contracted rate function, closed-set upper bound, and open-set lower
bound via `schilder_ldp` and `contraction_principle_ldp`.
Adapted from [freidlinwentzell2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite freidlinwentzell2012
  "Chapter 4, Theorem 1.1 (Freidlin–Wentzell LDP, constant diffusion)"
  (relation := adapted)]
theorem freidlin_wentzell_ldp_const_diffusion {d : ℕ} (hd : 1 ≤ d) {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (σ : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) :
    let F : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) →
        C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
      fun w ↦ sdeFlow hT.le hL hb x₀ ⟨fun t ↦ σ (w t), σ.continuous.comp w.continuous⟩
    SatisfiesLDP (fwSDELawConst hT.le hL hb x₀ σ) (contractRate F (cmEnergy0 hT.le)) := by
  intro F
  have hσ_cont : Continuous (fun w : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) ↦
      (⟨fun t ↦ σ (w t), σ.continuous.comp w.continuous⟩ :
        C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)))) :=
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal ‖σ‖) fun w₁ w₂ ↦ by
      rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (norm_nonneg _)]
      refine (ContinuousMap.norm_le _ (by positivity)).mpr fun t ↦ ?_
      change ‖σ (w₁ t) - σ (w₂ t)‖ ≤ ‖σ‖ * ‖w₁ - w₂‖
      rw [← map_sub]
      exact (σ.le_opNorm _).trans (mul_le_mul_of_nonneg_left
        (ContinuousMap.norm_coe_le_norm (w₁ - w₂) t) (norm_nonneg _))).continuous
  have hF_cont : Continuous F := (continuous_sdeFlow hT.le hL hb x₀).comp hσ_cont
  exact contraction_principle_ldp (schilder_ldp hd hT) hF_cont hF_cont.measurable

/-- **Full Path-Space Freidlin–Wentzell Large Deviation Principle**
for the `d`-dimensional small-noise SDE `dX_ε = b(X_ε) dt + ε dW` on `C([0, T], ℝ^d)`:
for every `d ≥ 1`, `T > 0`, `L`-Lipschitz drift `b : ℝ^d → ℝ^d`, and `x₀ ∈ ℝ^d`,
the path laws `fwSDELaw` satisfy the **complete LDP** (compact sublevel sets, closed-set upper
bound, open-set lower bound) at speed `ε²` with the explicit good action functional
`fwActionRate hT.le hL hb x₀` (equal to `½ ∫₀ᵀ ‖ψ' - b(ψ)‖² dt` on `C¹` paths)!
Adapted from [freidlinwentzell2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite freidlinwentzell2012
  "Chapter 4, Theorem 1.1 (Full path-space Freidlin–Wentzell LDP)"
  (relation := adapted)]
theorem freidlin_wentzell_ldp {d : ℕ} (hd : 1 ≤ d) {T L : ℝ} (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    SatisfiesLDP (fwSDELaw hT.le hL hb x₀) (fwActionRate hT.le hL hb x₀) := by
  have hF_cont := continuous_sdeFlow hT.le hL hb x₀
  have hldp := contraction_principle_ldp (schilder_ldp hd hT) hF_cont hF_cont.measurable
  have hrate : contractRate (sdeFlow hT.le hL hb x₀) (cmEnergy0 hT.le) =
      fwActionRate hT.le hL hb x₀ :=
    funext (contractRate_sdeFlow_eq_fwActionRate hT.le hL hb x₀)
  rwa [hrate] at hldp

/-- **Standard `√ε`-scaled Freidlin–Wentzell LDP** for `dX^ε = b(X^ε) dt + √ε dW` (speed `ε`):
1. Goodness of `fwActionRate`.
2. Upper bound: `limsup_{ε → 0⁺} ε log ℙ(X^ε ∈ F) ≤ -inf_{ψ ∈ F} I_T(ψ)` for all closed `F`.
3. Lower bound: `-inf_{ψ ∈ G} I_T(ψ) ≤ liminf_{ε → 0⁺} ε log ℙ(X^ε ∈ G)` for all open `G`.
Adapted from [freidlinwentzell2012]; differs from the cited statement in formalization scope. -/
@[main_result, cite freidlinwentzell2012
  "Chapter 4, Theorem 1.1 (Freidlin–Wentzell LDP in √ε scaling)"
  (relation := adapted)]
theorem freidlin_wentzell_ldp_sqrt_eps {d : ℕ} (hd : 1 ≤ d) {T L : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d)) :
    let I := fwActionRate hT.le hL hb x₀
    let μ := fun ε : ℝ ↦ fwSDELaw hT.le hL hb x₀ (Real.sqrt ε)
    IsGoodRateFunction I ∧
    (∀ F : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)), IsClosed F →
      Filter.limsup (fun ε : ℝ ↦
        if μ ε F = 0 then (⊥ : EReal) else ((ε * Real.log (μ ε F).toReal : ℝ) : EReal))
        (𝓝[>] 0) ≤ negRate (sInf (I '' F))) ∧
    (∀ G : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)), IsOpen G →
      negRate (sInf (I '' G)) ≤
      Filter.liminf (fun ε : ℝ ↦
        if μ ε G = 0 then (⊥ : EReal) else ((ε * Real.log (μ ε G).toReal : ℝ) : EReal))
        (𝓝[>] 0)) := by
  intro I μ
  have hldp := freidlin_wentzell_ldp hd hT hL hb x₀
  have hsqrt_tend : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Real.continuous_sqrt.tendsto 0).mono_left nhdsWithin_le_nhds)
      (by filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
          exact Real.sqrt_pos.mpr hε)
  have hcongr : ∀ S : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)),
      (fun ε : ℝ ↦ if μ ε S = 0 then (⊥ : EReal)
        else ((ε * Real.log (μ ε S).toReal : ℝ) : EReal)) =ᶠ[𝓝[>] 0]
      (fun ε : ℝ ↦ scaledLogProb (Real.sqrt ε) (fwSDELaw hT.le hL hb x₀ (Real.sqrt ε) S)) := by
    intro S
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    simp [scaledLogProb, μ, Real.sq_sqrt hε.le]
  refine ⟨hldp.1, fun F hF ↦ ?_, fun G hG ↦ ?_⟩
  · rw [limsup_congr (hcongr F)]
    refine (le_of_forall_gt_imp_ge_of_dense fun z hz ↦ ?_).trans (hldp.2.1 F hF)
    exact limsup_le_of_le (by isBoundedDefault)
      ((hsqrt_tend.eventually (eventually_lt_of_limsup_lt hz)).mono fun _ h ↦ h.le)
  · rw [liminf_congr (hcongr G)]
    refine (hldp.2.2 G hG).trans (le_of_forall_lt_imp_le_of_dense fun z hz ↦ ?_)
    exact le_liminf_of_le (by isBoundedDefault)
      ((hsqrt_tend.eventually (eventually_lt_of_lt_liminf hz)).mono fun _ h ↦ h.le)

/-- `fwActionRate ψ = 0` iff `ψ` equals the deterministic ODE trajectory `φ₀ = sdeFlow 0`. -/
lemma fwActionRate_eq_zero_iff {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    (ψ : C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))) :
    fwActionRate hT hL hb x₀ ψ = 0 ↔ ψ = sdeFlow hT hL hb x₀ 0 := by
  constructor
  · intro h0
    have hres0 : sdeResidual hT hL hb x₀ ψ ⟨0, ⟨le_rfl, hT⟩⟩ = 0 := by
      by_contra hne; unfold fwActionRate cmEnergy0 at h0; simp [hne] at h0
    have hE0 : cmEnergy (sdeResidual hT hL hb x₀ ψ) ≤ ENNReal.ofReal 0 := by
      unfold fwActionRate cmEnergy0 at h0; simp [hres0] at h0; simp [h0]
    have hconst : sdeResidual hT hL hb x₀ ψ = 0 := ContinuousMap.ext fun t ↦ by
      have hh := cmEnergy_holder (le_rfl : (0 : ℝ) ≤ 0) hE0 ⟨0, ⟨le_rfl, hT⟩⟩ t
      rw [hres0, sub_zero, mul_zero, zero_mul, Real.sqrt_zero] at hh
      exact norm_le_zero_iff.mp hh
    exact ((sdeFlow_eq_iff_sdeResidual_eq hT hL hb x₀ 0 ψ).mpr hconst).symm
  · rintro rfl
    unfold fwActionRate
    have hres : sdeResidual hT hL hb x₀ (sdeFlow hT hL hb x₀ 0) = 0 :=
      (sdeFlow_eq_iff_sdeResidual_eq hT hL hb x₀ 0 _).mp rfl
    rw [hres, cmEnergy0_zero]

/-- **Sharp Freidlin–Wentzell exponential decay** for any closed set `F` not containing the
deterministic ODE path `φ₀ = sdeFlow 0`: `0 < sInf (fwActionRate '' F)`! -/
theorem fwActionRate_inf_pos_of_not_mem {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
    (x₀ : EuclideanSpace ℝ (Fin d))
    {F : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d))} (hF : IsClosed F)
    (hnot : sdeFlow hT hL hb x₀ 0 ∉ F) :
    0 < sInf (fwActionRate hT hL hb x₀ '' F) := by
  by_contra h0
  have heq : sInf (fwActionRate hT hL hb x₀ '' F) = 0 :=
    le_antisymm (not_lt.mp h0) bot_le
  have hmem_cl : sdeFlow hT hL hb x₀ 0 ∈ F := by
    have hne : ∀ n : ℕ, ∃ ψ ∈ F, fwActionRate hT hL hb x₀ ψ ≤ ((n : ℝ≥0∞) + 1)⁻¹ := fun n ↦ by
      have hlt : sInf (fwActionRate hT hL hb x₀ '' F) < ((n : ℝ≥0∞) + 1)⁻¹ := by
        rw [heq]; simp
      obtain ⟨_, ⟨ψ, hψF, rfl⟩, hψlt⟩ := sInf_lt_iff.mp hlt
      exact ⟨ψ, hψF, hψlt.le⟩
    let C (n : ℕ) : Set C(Set.Icc (0 : ℝ) T, EuclideanSpace ℝ (Fin d)) :=
      F ∩ {ψ | fwActionRate hT hL hb x₀ ψ ≤ ((n : ℝ≥0∞) + 1)⁻¹}
    have hgood := (freidlin_wentzell_ldp_good_helper hT hL hb x₀)
    have hC_comp : ∀ n, IsCompact (C n) := fun n ↦
      (hgood _ (by
        have hle1 : ((n : ℝ≥0∞) + 1)⁻¹ ≤ 1 := ENNReal.inv_le_one.mpr (by norm_cast; omega)
        exact lt_of_le_of_lt hle1 ENNReal.one_lt_top)).inter_left hF
    have hC_cl : ∀ n, IsClosed (C n) := fun n ↦ (hC_comp n).isClosed
    have hC_ne : ∀ n, (C n).Nonempty := fun n ↦ by
      obtain ⟨ψ, h1, h2⟩ := hne n; exact ⟨ψ, h1, h2⟩
    have hC_anti : ∀ n, C (n + 1) ⊆ C n := fun n ψ hψ ↦
      ⟨hψ.1, hψ.2.trans (ENNReal.inv_le_inv.mpr (by gcongr; exact Nat.le_succ n))⟩
    obtain ⟨ψ, hψ⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
      C hC_anti hC_ne (hC_comp 0) hC_cl
    have hψF : ψ ∈ F := (Set.mem_iInter.mp hψ 0).1
    have hψ0 : fwActionRate hT hL hb x₀ ψ = 0 := by
      have ht : Tendsto (fun n : ℕ ↦ ((n : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 0) :=
        (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)).congr
          fun n ↦ by simp [Nat.cast_add, Nat.cast_one]
      exact le_antisymm (ge_of_tendsto ht (Eventually.of_forall fun n ↦
        (Set.mem_iInter.mp hψ n).2)) bot_le
    rwa [(fwActionRate_eq_zero_iff hT hL hb x₀ ψ).mp hψ0] at hψF
  exact hnot hmem_cl
where
  freidlin_wentzell_ldp_good_helper {d : ℕ} {T L : ℝ} (hT : 0 ≤ T) (hL : 0 ≤ L)
      {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
      (hb : ∀ x y, ‖b x - b y‖ ≤ L * ‖x - y‖)
      (x₀ : EuclideanSpace ℝ (Fin d)) :
      IsGoodRateFunction (fwActionRate hT hL hb x₀) := by
    have hcp := contraction_principle_good (continuous_sdeFlow hT hL hb x₀) (cmEnergy0_isGood d hT)
    have hrate : contractRate (sdeFlow hT hL hb x₀) (cmEnergy0 hT) =
        fwActionRate hT hL hb x₀ :=
      funext (contractRate_sdeFlow_eq_fwActionRate hT hL hb x₀)
    intro α hα; rw [← hrate]; exact hcp.2.1 α hα

end FullFreidlinWentzell

end OptimizationDynamics.OptimalControl.Stochastic.FreidlinWentzellLDP
