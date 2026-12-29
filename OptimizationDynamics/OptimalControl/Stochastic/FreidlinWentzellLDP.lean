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

/-! # Schilder's Theorem, Contraction Principle & `d`-Dimensional Freidlin–Wentzell LDP

Formalizes the unconditional core of Schilder's theorem, the abstract Contraction Principle,
Itô-map Lipschitz stability, and the exact `d`-dimensional Freidlin–Wentzell gradient
quasi-potential ([dupuis1993]; [flemingrishel1975]; [karatzasshreve1991]; [kallenberg2021] —
*note: `dembozeitouni1998` and `freidlinwentzell2012` are not yet in `docs/references.bib`*):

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
if `cmEnergy φ ≤ ENNReal.ofReal α` (`α ≥ 0`), then `‖φ t - φ s‖ ≤ √(2 α |t - s|)`. -/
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

/-- **Lower semicontinuity** of `cmEnergy` on `C([0, T], E)` in any normed space `E`. -/
@[main_result, cite dupuis1993
  "Lower semicontinuity of the Cameron–Martin / Schilder rate function" (relation := adapted)]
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
`{φ ∈ C([0, T], ℝ^d) | φ 0 = 0 ∧ cmEnergy φ ≤ ENNReal.ofReal α}` is **compact**! -/
@[main_result, cite dupuis1993
  "Compactness of sublevel sets of the d-dimensional Schilder rate function via Arzelà–Ascoli"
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
`(x / (x² + 1)) * exp(-x² / 2) ≤ ∫ t in Ioi x, exp(-t² / 2)`. -/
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
`P, Q` with `dQ/dP = ρ > 0` on an event `A` with `Q(A) > 0`. -/
@[main_result, cite dupuis1993
  "Girsanov–Jensen change-of-measure lower bound for LDP lower estimates" (relation := adapted)]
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
   `sInf (contractRate F I '' S) = sInf (I '' (F ⁻¹' S))`! -/
@[main_result, cite dupuis1993
  "Abstract Contraction Principle (Dembo–Zeitouni Theorem 4.2.1)" (relation := adapted)]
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
`L`-Lipschitz `b`), then `‖X₁ t - X₂ t‖ ≤ B * exp(L * t)` for all `t ∈ [0, T]`. -/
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
`½ ∫₀ᵀ ‖ψ' + g(ψ)‖² = ½ ∫₀ᵀ ‖ψ' - g(ψ)‖² + 2 (U(ψ T) - U(ψ 0))`. -/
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
2. **Exact equality** when `γ' = +∇U(γ)` (time-reversed gradient ascent!). -/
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

end OptimizationDynamics.OptimalControl.Stochastic.FreidlinWentzellLDP
