/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Prox.GammaConvergence
public import OptimizationDynamics.PDE.Elliptic.BoxSobolev1D
public import Mathlib.Topology.EMetricSpace.BoundedVariation
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly
import OptimizationDynamics.Meta.Provenance

/-!
# 1D Modica–Mortola Phase-Field Γ-Convergence

This module formalizes the 1D Modica–Mortola singular-perturbation energy on `(a, b)`
building directly on `OptimizationDynamics.Prox.GammaConvergence` (`SeqGammaConverges`,
`IsEquicoercive`, `gamma_convergence_fundamental`, `gamma_convergence_min_add_continuous`),
`OptimizationDynamics.PDE.Elliptic.BoxSobolev1D` (`BoxH1OneD`, `h1Val1D`, `h1Deriv1D`,
`intervalMeasure`), and `OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly`
(`hellySelection_boundedVariation`):

- **Double-well potential & Modica–Mortola antiderivative**:
  `doubleWell s = (1 - s²)²`, `mmPrimitive s = s - s³/3` (`Φ'(s) = 1 - s²`), exact surface
  tension `mmSurfaceTension = Φ(1) - Φ(-1) = 4 / 3`, and the pointwise AM–GM inequality
  (`modicaMortola_pointwise_amgm`).
- **Energy functionals & `BoxH1OneD` bridge**:
  `modicaMortolaEnergy`, `modicaMortolaEnergyC1`, `modicaMortolaEReal`,
  `modicaMortolaEReal_embedC1`, and the sharp `C¹` BV lower bound
  `modicaMortola_variation_lower_bound`.
- **Single-jump and multi-jump optimal `tanh` recovery sequences**:
  `tanhTransition`, `tanhTransition_energy_le` (strictly `< 4 / 3` for every `ε > 0`),
  `tanhTransition_energy_tendsto`, `tanhTransition_l1_tendsto`,
  `tanhMultiJump`, `tanhMultiJump_l1_tendsto`, and `tanhMultiJump_limsup_le`.
- **Phase-field `Γ`-liminf & `L¹` convergence to pure phases `{-1, 1}`**:
  `modicaMortola_well_tendsto_zero`, `modicaMortola_ae_mem_phases_of_liminf_lt_top`,
  `modicaMortola_liminf_step_lower_bound`, and the `L¹`-metric `SeqGammaConverges` /
  `gamma_convergence_min_add_continuous` interface (`perimeterFunctional1D`,
  `modicaMortola_mass_constrained_min_tendsto`).
- **Equicoercivity hook** (`modicaMortola_bv_subseq_of_energy_le`): uniform energy bounds yield
  uniform `TV(Φ ∘ u_n)` bounds and pointwise convergent subsequences via
  `hellySelection_boundedVariation`.

Standard references include Dal Maso and Braides for `Γ`-convergence, and Modica & Mortola /
Modica / Sternberg for the phase-transition approximation to perimeter.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open OptimizationDynamics.ConvexAnalysis
open OptimizationDynamics.PDE.Elliptic
open scoped ENNReal

namespace OptimizationDynamics.OptimalControl.ModicaMortola1D

section PotentialAndAMGM

/-- The symmetric double-well potential `W(s) = (1 - s²)²` with wells at `±1`. -/
def doubleWell (s : ℝ) : ℝ := (1 - s ^ 2) ^ 2

/-- Exact Modica–Mortola primitive `Φ(s) = s - s³ / 3`, satisfying `Φ'(s) = 1 - s² = √W(s)`. -/
def mmPrimitive (s : ℝ) : ℝ := s - s ^ 3 / 3

/-- Exact 1D surface tension `c_W = ∫_{-1}^{1} √W(s) ds = Φ(1) - Φ(-1) = 4 / 3`. -/
def mmSurfaceTension : ℝ := 4 / 3

lemma doubleWell_nonneg (s : ℝ) : 0 ≤ doubleWell s := sq_nonneg _

lemma doubleWell_eq_zero_iff (s : ℝ) : doubleWell s = 0 ↔ s = 1 ∨ s = -1 := by
  unfold doubleWell
  rw [sq_eq_zero_iff, sub_eq_zero, eq_comm, sq_eq_one_iff]

lemma mmPrimitive_one : mmPrimitive 1 = 2 / 3 := by unfold mmPrimitive; norm_num

lemma mmPrimitive_neg_one : mmPrimitive (-1) = -(2 / 3) := by unfold mmPrimitive; norm_num

lemma mmPrimitive_jump : mmPrimitive 1 - mmPrimitive (-1) = mmSurfaceTension := by
  rw [mmPrimitive_one, mmPrimitive_neg_one, mmSurfaceTension]; norm_num

lemma hasDerivAt_mmPrimitive (s : ℝ) : HasDerivAt mmPrimitive (1 - s ^ 2) s := by
  have h := (hasDerivAt_id s).sub ((hasDerivAt_pow 3 s).div_const 3)
  exact h.congr_deriv (by norm_num)

lemma continuous_mmPrimitive : Continuous mmPrimitive := by
  unfold mmPrimitive; continuity

lemma mmPrimitive_strictMonoOn_Icc : StrictMonoOn mmPrimitive (Icc (-1) 1) := by
  intro a ha b hb hab
  have hfac : mmPrimitive b - mmPrimitive a = (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 3) := by
    unfold mmPrimitive; ring
  have hlt3 : a ^ 2 + a * b + b ^ 2 < 3 := by
    have h1 : a < 1 := hab.trans_le hb.2
    have h2 : -1 < b := ha.1.trans_lt hab
    nlinarith [ha.1, hb.2, sq_nonneg (a - b)]
  have hpos : 0 < (b - a) * (1 - (a ^ 2 + a * b + b ^ 2) / 3) :=
    mul_pos (sub_pos.mpr hab) (by linarith)
  linarith

/-- **Pointwise Modica–Mortola AM–GM inequality**: for every `ε > 0` and `s, p ∈ ℝ`,
`|1 - s²| * |p| ≤ (ε / 2) * p² + (1 / (2 ε)) * (1 - s²)²`. -/
@[main_result, folklore]
theorem modicaMortola_pointwise_amgm {ε : ℝ} (hε : 0 < ε) (s p : ℝ) :
    |1 - s ^ 2| * |p| ≤ (ε / 2) * p ^ 2 + (1 / (2 * ε)) * doubleWell s := by
  have hsε : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
  have hsq : 0 ≤ (Real.sqrt ε * |p| - |1 - s ^ 2| / Real.sqrt ε) ^ 2 := sq_nonneg _
  have hexp : (Real.sqrt ε * |p| - |1 - s ^ 2| / Real.sqrt ε) ^ 2 =
      ε * p ^ 2 - 2 * (|1 - s ^ 2| * |p|) + doubleWell s / ε := by
    unfold doubleWell
    have h1 : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
    have h2 : |p| ^ 2 = p ^ 2 := sq_abs p
    have h3 : |1 - s ^ 2| ^ 2 = (1 - s ^ 2) ^ 2 := sq_abs _
    have hsub : (Real.sqrt ε * |p| - |1 - s ^ 2| / Real.sqrt ε) ^ 2 =
        Real.sqrt ε ^ 2 * |p| ^ 2 -
          2 * (Real.sqrt ε * |p|) * (|1 - s ^ 2| / Real.sqrt ε) +
          |1 - s ^ 2| ^ 2 / Real.sqrt ε ^ 2 := by ring
    rw [hsub, h1, h2, h3]
    field_simp [hsε.ne']
  have hrhs : (1 / (2 * ε)) * doubleWell s = doubleWell s / (2 * ε) := by ring
  rw [hrhs]
  have hhalf : doubleWell s / (2 * ε) = (doubleWell s / ε) / 2 := by ring
  rw [hhalf]
  linarith

/-- Pointwise identity for the `L²` double-well control:
`∫ (1 - u²)² ≤ 2 ε * F_ε(u)`. -/
lemma doubleWell_le_two_eps_density {ε : ℝ} (hε : 0 < ε) (s p : ℝ) :
    doubleWell s ≤ 2 * ε * ((ε / 2) * p ^ 2 + (1 / (2 * ε)) * doubleWell s) := by
  have hne : ε ≠ 0 := hε.ne'
  have : 2 * ε * ((ε / 2) * p ^ 2 + (1 / (2 * ε)) * doubleWell s) =
      ε ^ 2 * p ^ 2 + doubleWell s := by
    field_simp [hne]
  rw [this]; nlinarith [sq_nonneg (ε * p)]

end PotentialAndAMGM

section EnergyAndLowerBound

/-- Classical 1D Modica–Mortola energy for a `C¹` function `u : ℝ → ℝ` on `(a, b)`:
`F_ε(u) = ∫_a^b ((ε / 2) (u'(x))² + (1 / (2 ε)) (1 - u(x)²)²) dx`. -/
def modicaMortolaEnergyC1 (a b ε : ℝ) (u : ℝ → ℝ) : ℝ :=
  ∫ x in a..b, ((ε / 2) * (deriv u x) ^ 2 + (1 / (2 * ε)) * doubleWell (u x))

/-- Sobolev `BoxH1OneD a b` Modica–Mortola energy:
`F_ε(w) = ∫_{(a, b)} ((ε / 2) (w')² + (1 / (2 ε)) (1 - w²)²)`. -/
def modicaMortolaEnergy (a b ε : ℝ) (w : BoxH1OneD a b) : ℝ :=
  ∫ x in Ioo a b,
    ((ε / 2) * ((h1Deriv1D a b w : ℝ → ℝ) x) ^ 2 +
      (1 / (2 * ε)) * doubleWell ((h1Val1D a b w : ℝ → ℝ) x))

/-- Embed a global `C¹` scalar function `u : ℝ → ℝ` into `BoxH1OneD a b`. -/
def embedScalarC1H1 (a b : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ (1 : ℕ∞) u) : BoxH1OneD a b :=
  embedC1H1 (const1 a) (const1 b)
    ⟨fun x ↦ u (coord0L x), by exact ContDiff.comp (g := u) (f := coord0L) hu coord0L.contDiff⟩

lemma h1Val1D_embedScalarC1H1 (a b : ℝ) (u : ℝ → ℝ) (hu : ContDiff ℝ (1 : ℕ∞) u) :
    (h1Val1D a b (embedScalarC1H1 a b u hu) : ℝ → ℝ) =ᵐ[intervalMeasure a b] u := by
  have h1 := h1Val1D_embedC1 a b
    ⟨fun x ↦ u (coord0L x), by exact ContDiff.comp (g := u) (f := coord0L) hu coord0L.contDiff⟩
  rw [embedScalarC1H1, h1]
  exact MemLp.coeFn_toLp _

/-- **Exact BV lower bound for 1D Modica–Mortola** on any `C¹` function `u : ℝ → ℝ`:
`TV_{[a, b]}(Φ ∘ u) ≤ F_ε(u)` for every `ε > 0`. -/
@[main_result, folklore]
theorem modicaMortola_variation_lower_bound {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u) :
    eVariationOn (fun x ↦ mmPrimitive (u x)) (Icc a b) ≤
      ENNReal.ofReal (modicaMortolaEnergyC1 a b ε u) := by
  have hcont_du : Continuous (deriv u) := hu.continuous_deriv (by decide)
  have hcont_d : Continuous (fun x ↦ (1 - u x ^ 2) * deriv u x) :=
    (continuous_const.sub (hu.continuous.pow 2)).mul hcont_du
  have hcont_e : Continuous (fun x ↦ (ε / 2) * (deriv u x) ^ 2 +
      (1 / (2 * ε)) * doubleWell (u x)) :=
    (continuous_const.mul (hcont_du.pow 2)).add
      (continuous_const.mul ((continuous_const.sub (hu.continuous.pow 2)).pow 2))
  have hderiv_comp : ∀ x, HasDerivAt (fun t ↦ mmPrimitive (u t)) ((1 - u x ^ 2) * deriv u x) x :=
    fun x ↦ (hasDerivAt_mmPrimitive (u x)).comp x ((hu.differentiable (by decide) x).hasDerivAt)
  refine iSup_le fun ⟨n, p, hp_mono, hp_mem⟩ ↦ ?_
  have hsum_le : ∑ i ∈ Finset.range n,
        edist (mmPrimitive (u (p (i + 1)))) (mmPrimitive (u (p i))) ≤
      ENNReal.ofReal (∫ x in p 0..p n, |(1 - u x ^ 2) * deriv u x|) := by
    have hstep : ∀ i ∈ Finset.range n,
        |mmPrimitive (u (p (i + 1))) - mmPrimitive (u (p i))| ≤
          ∫ x in p i..p (i + 1), |(1 - u x ^ 2) * deriv u x| := fun i _ ↦ by
      rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv_comp x)
        (hcont_d.intervalIntegrable _ _)]
      have hn := intervalIntegral.norm_integral_le_integral_norm (μ := volume)
        (f := fun x ↦ (1 - u x ^ 2) * deriv u x) (hp_mono (Nat.le_succ i))
      simpa only [Real.norm_eq_abs] using hn
    have htele : ∀ m : ℕ, ∑ i ∈ Finset.range m, ∫ x in p i..p (i + 1), |(1 - u x ^ 2) * deriv u x| =
        ∫ x in p 0..p m, |(1 - u x ^ 2) * deriv u x| := fun m ↦ by
      induction m with
      | zero => simp
      | succ k ih =>
        rw [Finset.sum_range_succ, ih]
        exact intervalIntegral.integral_add_adjacent_intervals
          (hcont_d.abs.intervalIntegrable _ _) (hcont_d.abs.intervalIntegrable _ _)
    calc ∑ i ∈ Finset.range n, edist (mmPrimitive (u (p (i + 1)))) (mmPrimitive (u (p i)))
        = ∑ i ∈ Finset.range n,
            ENNReal.ofReal |mmPrimitive (u (p (i + 1))) - mmPrimitive (u (p i))| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [edist_dist, Real.dist_eq, abs_sub_comm]
      _ = ENNReal.ofReal (∑ i ∈ Finset.range n,
            |mmPrimitive (u (p (i + 1))) - mmPrimitive (u (p i))|) :=
            (ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ abs_nonneg _).symm
      _ ≤ ENNReal.ofReal (∑ i ∈ Finset.range n,
            ∫ x in p i..p (i + 1), |(1 - u x ^ 2) * deriv u x|) :=
            ENNReal.ofReal_le_ofReal (Finset.sum_le_sum hstep)
      _ = ENNReal.ofReal (∫ x in p 0..p n, |(1 - u x ^ 2) * deriv u x|) := by rw [htele n]
  refine hsum_le.trans (ENNReal.ofReal_le_ofReal ?_)
  have h1 : ∫ x in p 0..p n, |(1 - u x ^ 2) * deriv u x| ≤
      ∫ x in a..b, |(1 - u x ^ 2) * deriv u x| := by
    have hnn : ∀ x, 0 ≤ |(1 - u x ^ 2) * deriv u x| := fun _ ↦ abs_nonneg _
    have hp0 : a ≤ p 0 := (hp_mem 0).1
    have hpn : p n ≤ b := (hp_mem n).2
    have h_l : 0 ≤ ∫ x in a..p 0, |(1 - u x ^ 2) * deriv u x| :=
      intervalIntegral.integral_nonneg hp0 fun x _ ↦ hnn x
    have h_r : 0 ≤ ∫ x in p n..b, |(1 - u x ^ 2) * deriv u x| :=
      intervalIntegral.integral_nonneg hpn fun x _ ↦ hnn x
    rw [← intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.abs.intervalIntegrable a (p 0))
        (hcont_d.abs.intervalIntegrable (p 0) b),
      ← intervalIntegral.integral_add_adjacent_intervals
        (hcont_d.abs.intervalIntegrable (p 0) (p n))
        (hcont_d.abs.intervalIntegrable (p n) b)]
    linarith
  have h2 : ∫ x in a..b, |(1 - u x ^ 2) * deriv u x| ≤ modicaMortolaEnergyC1 a b ε u := by
    unfold modicaMortolaEnergyC1
    refine intervalIntegral.integral_mono_on hab (hcont_d.abs.intervalIntegrable _ _)
      (hcont_e.intervalIntegrable _ _) fun x _ ↦ ?_
    rw [abs_mul]
    exact modicaMortola_pointwise_amgm hε (u x) (deriv u x)
  exact h1.trans h2

/-- Global `L²` double-well bound from energy: `∫_a^b (1 - u(x)²)² dx ≤ 2 ε F_ε(u)`. -/
theorem modicaMortola_doubleWell_integral_le {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    {u : ℝ → ℝ} (hu : ContDiff ℝ (1 : ℕ∞) u) :
    ∫ x in a..b, doubleWell (u x) ≤ 2 * ε * modicaMortolaEnergyC1 a b ε u := by
  have hcont_w : Continuous (fun x ↦ doubleWell (u x)) :=
    (continuous_const.sub (hu.continuous.pow 2)).pow 2
  have hcont_e : Continuous (fun x ↦ (ε / 2) * (deriv u x) ^ 2 +
      (1 / (2 * ε)) * doubleWell (u x)) :=
    (continuous_const.mul ((hu.continuous_deriv le_rfl).pow 2)).add
      (continuous_const.mul hcont_w)
  unfold modicaMortolaEnergyC1
  rw [← intervalIntegral.integral_const_mul]
  exact intervalIntegral.integral_mono_on hab (hcont_w.intervalIntegrable _ _)
    ((hcont_e.const_mul (2 * ε)).intervalIntegrable _ _) fun x _ ↦
      doubleWell_le_two_eps_density hε (u x) (deriv u x)

/-- Extended-real 1D Modica–Mortola energy on `Lp ℝ 1 (intervalMeasure a b)` restricted to `C¹`
representatives, ready for `SeqGammaConverges`. -/
def modicaMortolaEReal (a b ε : ℝ) (u : Lp ℝ 1 (intervalMeasure a b)) : EReal :=
  sInf {e : EReal | ∃ v : ℝ → ℝ, ContDiff ℝ (1 : ℕ∞) v ∧
    ((u : ℝ → ℝ) =ᵐ[intervalMeasure a b] v) ∧ e = (modicaMortolaEnergyC1 a b ε v : EReal)}

/-- Nonnegativity of `modicaMortolaEReal`. -/
lemma modicaMortolaEReal_nonneg {a b ε : ℝ} (hab : a ≤ b) (hε : 0 < ε)
    (u : Lp ℝ 1 (intervalMeasure a b)) :
    (0 : EReal) ≤ modicaMortolaEReal a b ε u := by
  refine le_sInf ?_
  rintro e ⟨v, hv, _, rfl⟩
  exact EReal.coe_le_coe_iff.mpr <| intervalIntegral.integral_nonneg hab fun x _ ↦ by
    have := doubleWell_nonneg (v x)
    positivity

end EnergyAndLowerBound

section TanhRecovery

/-- Standard hyperbolic tangent `tanh t = (exp t - exp (-t)) / (exp t + exp (-t))`. -/
def tanhReal (t : ℝ) : ℝ :=
  (Real.exp t - Real.exp (-t)) / (Real.exp t + Real.exp (-t))

lemma tanhReal_denom_pos (t : ℝ) : 0 < Real.exp t + Real.exp (-t) := by positivity

lemma tanhReal_abs_lt_one (t : ℝ) : |tanhReal t| < 1 := by
  unfold tanhReal
  rw [abs_div, abs_of_pos (tanhReal_denom_pos t), div_lt_one (tanhReal_denom_pos t)]
  rw [abs_lt]; constructor <;> linarith [Real.exp_pos t, Real.exp_pos (-t)]

lemma tanhReal_abs_le_one (t : ℝ) : |tanhReal t| ≤ 1 := (tanhReal_abs_lt_one t).le

lemma one_sub_tanhReal_sq (t : ℝ) :
    1 - tanhReal t ^ 2 = 4 / (Real.exp t + Real.exp (-t)) ^ 2 := by
  unfold tanhReal
  have hd : Real.exp t + Real.exp (-t) ≠ 0 := (tanhReal_denom_pos t).ne'
  have hprod : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  field_simp [hd]
  nlinarith [hprod]

lemma one_sub_tanhReal_sq_le_exp (t : ℝ) :
    1 - tanhReal t ^ 2 ≤ 4 * Real.exp (-2 * |t|) := by
  rw [one_sub_tanhReal_sq]
  have hd : Real.exp |t| ≤ Real.exp t + Real.exp (-t) := by
    rcases le_total 0 t with ht | ht
    · rw [abs_of_nonneg ht]; linarith [Real.exp_pos (-t)]
    · rw [abs_of_nonpos ht]; linarith [Real.exp_pos t]
  have hsq : Real.exp (2 * |t|) ≤ (Real.exp t + Real.exp (-t)) ^ 2 := by
    calc Real.exp (2 * |t|) = (Real.exp |t|) ^ 2 := by
            rw [← Real.exp_nat_mul]; congr 1
      _ ≤ (Real.exp t + Real.exp (-t)) ^ 2 := by
            exact pow_le_pow_left₀ (Real.exp_pos _).le hd 2
  calc 4 / (Real.exp t + Real.exp (-t)) ^ 2
      ≤ 4 / Real.exp (2 * |t|) := by gcongr
    _ = 4 * Real.exp (-2 * |t|) := by
        rw [div_eq_mul_inv, ← Real.exp_neg]; congr 2; ring

lemma hasDerivAt_tanhReal (t : ℝ) : HasDerivAt tanhReal (1 - tanhReal t ^ 2) t := by
  unfold tanhReal
  have hd : Real.exp t + Real.exp (-t) ≠ 0 := (tanhReal_denom_pos t).ne'
  have hnum : HasDerivAt (fun x ↦ Real.exp x - Real.exp (-x))
      (Real.exp t + Real.exp (-t)) t := by
    have h1 := Real.hasDerivAt_exp t
    have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.sub h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun x ↦ Real.exp x + Real.exp (-x))
      (Real.exp t - Real.exp (-t)) t := by
    have h1 := Real.hasDerivAt_exp t
    have h2 := (Real.hasDerivAt_exp (-t)).comp t (hasDerivAt_neg t)
    exact (h1.add h2).congr_deriv (by ring)
  have hq : HasDerivAt (fun x ↦ (Real.exp x - Real.exp (-x)) / (Real.exp x + Real.exp (-x)))
      (((Real.exp t + Real.exp (-t)) * (Real.exp t + Real.exp (-t)) -
        (Real.exp t - Real.exp (-t)) * (Real.exp t - Real.exp (-t))) /
        (Real.exp t + Real.exp (-t)) ^ 2) t :=
    HasDerivAt.div hnum hden hd
  refine hq.congr_deriv ?_
  field_simp [hd]

lemma contDiff_tanhReal : ContDiff ℝ (1 : ℕ∞) tanhReal := by
  unfold tanhReal
  exact ((Real.contDiff_exp.sub (Real.contDiff_exp.comp contDiff_neg)).div
    (Real.contDiff_exp.add (Real.contDiff_exp.comp contDiff_neg))
    fun t ↦ (tanhReal_denom_pos t).ne')

lemma tanhReal_tendsto_atTop : Tendsto tanhReal atTop (𝓝 1) := by
  have heq : ∀ t, tanhReal t = (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)) := fun t ↦ by
    unfold tanhReal
    have hp : Real.exp t ≠ 0 := (Real.exp_pos t).ne'
    have h1 : Real.exp (-2 * t) = Real.exp (-t) / Real.exp t := by
      rw [← Real.exp_sub]; congr 1; ring
    rw [h1]; field_simp [hp]
  have hz : Tendsto (fun t : ℝ ↦ Real.exp (-2 * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by norm_num))
  have hlim : Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
      atTop (𝓝 1) := by
    have h1 : Tendsto (fun t : ℝ ↦ 1 - Real.exp (-2 * t)) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub hz
    have h2 : Tendsto (fun t : ℝ ↦ 1 + Real.exp (-2 * t)) atTop (𝓝 (1 + 0)) :=
      tendsto_const_nhds.add hz
    have hne : (1 : ℝ) + 0 ≠ 0 := by norm_num
    have hd := h1.div h2 hne
    change Tendsto (fun t : ℝ ↦ (1 - Real.exp (-2 * t)) / (1 + Real.exp (-2 * t)))
      atTop (𝓝 ((1 - 0) / (1 + 0))) at hd
    rwa [show (1 - 0 : ℝ) / (1 + 0) = 1 by norm_num] at hd
  exact hlim.congr fun t ↦ (heq t).symm

lemma tanhReal_neg (t : ℝ) : tanhReal (-t) = -tanhReal t := by
  unfold tanhReal; simp only [neg_neg]; ring

lemma tanhReal_tendsto_atBot : Tendsto tanhReal atBot (𝓝 (-1)) := by
  have h : Tendsto (fun t ↦ -tanhReal (-t)) atBot (𝓝 (-1)) :=
    (tanhReal_tendsto_atTop.comp tendsto_neg_atBot_atTop).neg
  simpa only [tanhReal_neg, neg_neg] using h

lemma abs_tanhReal_sub_one_le (t : ℝ) (_ht : 0 ≤ t) :
    |tanhReal t - 1| ≤ 2 * Real.exp (-2 * t) := by
  have hlt : tanhReal t < 1 := (abs_lt.mp (tanhReal_abs_lt_one t)).2
  rw [abs_of_neg (sub_neg.mpr hlt), neg_sub]
  have h1 : 1 - tanhReal t = 2 * Real.exp (-t) / (Real.exp t + Real.exp (-t)) := by
    unfold tanhReal
    have hd : Real.exp t + Real.exp (-t) ≠ 0 := (tanhReal_denom_pos t).ne'
    field_simp [hd]; ring
  rw [h1]
  calc 2 * Real.exp (-t) / (Real.exp t + Real.exp (-t))
      ≤ 2 * Real.exp (-t) / Real.exp t := by gcongr; linarith [Real.exp_pos (-t)]
    _ = 2 * Real.exp (-2 * t) := by
        rw [mul_div_assoc, ← Real.exp_sub]; congr 2; ring

private lemma tendsto_const_div_pos_atTop {c : ℝ} (hc : 0 < c) {ε : ℕ → ℝ}
    (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ c / ε n) atTop atTop := by
  rw [Filter.tendsto_atTop]
  intro B
  have hpos : 0 < c / max B 1 := by positivity
  filter_upwards [hε_lim.eventually (gt_mem_nhds hpos)] with n hn
  have h1 : max B 1 < c / ε n := by
    rw [lt_div_iff₀ (hε_pos n)]
    have := (lt_div_iff₀ (by positivity : 0 < max B 1)).mp hn
    linarith
  exact (le_max_left B 1).trans h1.le

/-- Single-jump Modica–Mortola optimal transition profile `u_ε(x) = tanh((x - x₀) / ε)`. -/
def tanhTransition (x₀ ε x : ℝ) : ℝ :=
  tanhReal ((x - x₀) / ε)

lemma contDiff_tanhTransition (x₀ ε : ℝ) : ContDiff ℝ (1 : ℕ∞) (tanhTransition x₀ ε) :=
  contDiff_tanhReal.comp ((contDiff_id.sub contDiff_const).div_const ε)

lemma hasDerivAt_tanhTransition (x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) (x : ℝ) :
    HasDerivAt (tanhTransition x₀ ε) ((1 / ε) * (1 - tanhTransition x₀ ε x ^ 2)) x := by
  unfold tanhTransition
  have h := (hasDerivAt_tanhReal ((x - x₀) / ε)).comp x
    (((hasDerivAt_id x).sub_const x₀).div_const ε)
  refine h.congr_deriv ?_
  have hne : ε ≠ 0 := hε.ne'
  field_simp [hne]

/-- **Exact energy formula for a single `tanh` transition**:
`F_ε(tanh((· - x₀) / ε)) = Φ(tanh((b - x₀)/ε)) - Φ(tanh((a - x₀)/ε)) ≤ 4 / 3`. -/
@[main_result, folklore]
theorem tanhTransition_energy_eq (a b x₀ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    modicaMortolaEnergyC1 a b ε (tanhTransition x₀ ε) =
      mmPrimitive (tanhTransition x₀ ε b) - mmPrimitive (tanhTransition x₀ ε a) := by
  have hpt : ∀ x,
      (ε / 2) * (deriv (tanhTransition x₀ ε) x) ^ 2 +
        (1 / (2 * ε)) * doubleWell (tanhTransition x₀ ε x) =
      (1 - tanhTransition x₀ ε x ^ 2) * ((1 / ε) * (1 - tanhTransition x₀ ε x ^ 2)) := fun x ↦ by
    rw [(hasDerivAt_tanhTransition x₀ hε x).deriv]
    unfold doubleWell
    have hne : ε ≠ 0 := hε.ne'
    field_simp [hne]
    ring
  have hderiv : ∀ x, HasDerivAt (fun t ↦ mmPrimitive (tanhTransition x₀ ε t))
      ((1 - tanhTransition x₀ ε x ^ 2) * ((1 / ε) * (1 - tanhTransition x₀ ε x ^ 2))) x :=
    fun x ↦ (hasDerivAt_mmPrimitive (tanhTransition x₀ ε x)).comp x
      (hasDerivAt_tanhTransition x₀ hε x)
  have hcont : Continuous (fun x ↦
      (1 - tanhTransition x₀ ε x ^ 2) * ((1 / ε) * (1 - tanhTransition x₀ ε x ^ 2))) := by
    have hc := (contDiff_tanhTransition x₀ ε).continuous
    continuity
  unfold modicaMortolaEnergyC1
  simp_rw [hpt]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable _ _)

/-- Universal upper bound `F_ε(tanh((· - x₀) / ε)) ≤ 4 / 3` for every `ε > 0` and `(a, b)`. -/
theorem tanhTransition_energy_le {a b x₀ ε : ℝ} (_hab : a ≤ b) (hε : 0 < ε) :
    modicaMortolaEnergyC1 a b ε (tanhTransition x₀ ε) ≤ mmSurfaceTension := by
  rw [tanhTransition_energy_eq a b x₀ hε, ← mmPrimitive_jump]
  have h1 : mmPrimitive (tanhTransition x₀ ε b) ≤ mmPrimitive 1 :=
    mmPrimitive_strictMonoOn_Icc.monotoneOn
      (abs_le.mp (tanhReal_abs_le_one _)) (by constructor <;> norm_num)
      (abs_le.mp (tanhReal_abs_le_one _)).2
  have h2 : mmPrimitive (-1) ≤ mmPrimitive (tanhTransition x₀ ε a) :=
    mmPrimitive_strictMonoOn_Icc.monotoneOn
      (by constructor <;> norm_num) (abs_le.mp (tanhReal_abs_le_one _))
      (abs_le.mp (tanhReal_abs_le_one _)).1
  linarith

/-- Exact limit `F_{ε_n}(tanh((· - x₀) / ε_n)) → 4 / 3` whenever `x₀ ∈ (a, b)` and `ε_n → 0⁺`. -/
theorem tanhTransition_energy_tendsto {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ modicaMortolaEnergyC1 a b (ε n) (tanhTransition x₀ (ε n)))
      atTop (𝓝 mmSurfaceTension) := by
  have hsimp : (fun n ↦ modicaMortolaEnergyC1 a b (ε n) (tanhTransition x₀ (ε n))) =
      fun n ↦ mmPrimitive (tanhReal ((b - x₀) / ε n)) -
        mmPrimitive (tanhReal ((a - x₀) / ε n)) := by
    ext n; exact tanhTransition_energy_eq a b x₀ (hε_pos n)
  rw [hsimp, ← mmPrimitive_jump]
  have hpos_div : Tendsto (fun n ↦ (b - x₀) / ε n) atTop atTop :=
    tendsto_const_div_pos_atTop (sub_pos.mpr hx₀.2) hε_pos hε_lim
  have hneg_div : Tendsto (fun n ↦ (a - x₀) / ε n) atTop atBot := by
    have : (fun n ↦ (a - x₀) / ε n) = fun n ↦ -((x₀ - a) / ε n) := by ext n; ring
    rw [this]
    exact tendsto_neg_atTop_atBot.comp
      (tendsto_const_div_pos_atTop (sub_pos.mpr hx₀.1) hε_pos hε_lim)
  exact (continuous_mmPrimitive.tendsto 1 |>.comp (tanhReal_tendsto_atTop.comp hpos_div)).sub
    (continuous_mmPrimitive.tendsto (-1) |>.comp (tanhReal_tendsto_atBot.comp hneg_div))

/-- `L¹(a, b)` convergence of `tanh((x - x₀) / ε_n)` to the single-jump phase `sign(x - x₀)`. -/
theorem tanhTransition_l1_tendsto {a b x₀ : ℝ} (_hab : a ≤ b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x in Ioo a b, |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then 1 else -1)|)
      atTop (𝓝 0) := by
  have hdom : Integrable (fun _ : ℝ ↦ (2 : ℝ)) (intervalMeasure a b) := integrable_const 2
  have hmeas : ∀ n, AEStronglyMeasurable
      (fun x ↦ |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)|)
      (intervalMeasure a b) := fun n ↦ by
    have h1 : AEStronglyMeasurable (tanhTransition x₀ (ε n)) (intervalMeasure a b) :=
      (contDiff_tanhTransition x₀ (ε n)).continuous.aestronglyMeasurable
    have h2 : AEStronglyMeasurable (fun x : ℝ ↦ if x₀ ≤ x then (1 : ℝ) else -1)
        (intervalMeasure a b) :=
      (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable
    exact (h1.sub h2).norm
  have hbd : ∀ n, ∀ᵐ x ∂intervalMeasure a b,
      ‖|tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)|‖ ≤ 2 := fun n ↦
    Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs, abs_abs]
      have ht : -1 ≤ tanhTransition x₀ (ε n) x ∧ tanhTransition x₀ (ε n) x ≤ 1 :=
        abs_le.mp (tanhReal_abs_le_one ((x - x₀) / ε n))
      by_cases hx : x₀ ≤ x
      · simp only [ite_eq_left hx, abs_le]; constructor <;> linarith [ht.1, ht.2]
      · simp only [ite_eq_right hx, abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hae_lim : ∀ᵐ x ∂intervalMeasure a b,
      Tendsto (fun n ↦ |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)|)
        atTop (𝓝 0) := by
    have hne : ∀ᵐ x ∂intervalMeasure a b, x ≠ x₀ := by
      rw [ae_iff]; push Not
      exact measure_mono_null (fun x hx ↦ hx) (by simp)
    filter_upwards [hne] with x hx
    rcases lt_or_gt_of_ne hx with hlt | hgt
    · simp only [not_le.mpr hlt, ↓reduceIte]
      have hd : Tendsto (fun n ↦ (x - x₀) / ε n) atTop atBot := by
        have : (fun n ↦ (x - x₀) / ε n) = fun n ↦ -((x₀ - x) / ε n) := by ext n; ring
        rw [this]
        exact tendsto_neg_atTop_atBot.comp
          (tendsto_const_div_pos_atTop (sub_pos.mpr hlt) hε_pos hε_lim)
      have hsub : Tendsto (fun n ↦ ‖tanhReal ((x - x₀) / ε n) - (-1)‖)
          atTop (𝓝 ‖(-1 : ℝ) - (-1)‖) :=
        ((tanhReal_tendsto_atBot.comp hd).sub_const (-1)).norm
      simpa only [sub_self, norm_zero, Real.norm_eq_abs, tanhTransition] using hsub
    · simp only [hgt.le, ↓reduceIte]
      have hd : Tendsto (fun n ↦ (x - x₀) / ε n) atTop atTop :=
        tendsto_const_div_pos_atTop (sub_pos.mpr hgt) hε_pos hε_lim
      have hsub : Tendsto (fun n ↦ ‖tanhReal ((x - x₀) / ε n) - 1‖)
          atTop (𝓝 ‖(1 : ℝ) - 1‖) :=
        ((tanhReal_tendsto_atTop.comp hd).sub_const 1).norm
      simpa only [sub_self, norm_zero, Real.norm_eq_abs, tanhTransition] using hsub
  have := tendsto_integral_of_dominated_convergence (fun _ : ℝ ↦ (2 : ℝ))
    hmeas hdom hbd hae_lim
  simpa using this

/-- **Multi-jump smooth `tanh`-product recovery profile** for a pure-phase step function with `k`
distinct jumps `pts 0, ..., pts (k - 1)` and initial sign `s₀ ∈ {-1, 1}`:
`w_ε(x) = s₀ * ∏_{j : Fin k} tanh((x - pts j) / ε)`. -/
def tanhMultiJump {k : ℕ} (s₀ : ℝ) (pts : Fin k → ℝ) (ε x : ℝ) : ℝ :=
  s₀ * ∏ j : Fin k, tanhReal ((x - pts j) / ε)

lemma contDiff_tanhMultiJump {k : ℕ} (s₀ : ℝ) (pts : Fin k → ℝ) (ε : ℝ) :
    ContDiff ℝ (1 : ℕ∞) (tanhMultiJump s₀ pts ε) := by
  unfold tanhMultiJump
  refine contDiff_const.mul ?_
  have hprod : ∀ s : Finset (Fin k),
      ContDiff ℝ (1 : ℕ∞) (fun x : ℝ ↦ ∏ j ∈ s, tanhReal ((x - pts j) / ε)) := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simpa using (contDiff_const : ContDiff ℝ (1 : ℕ∞) fun _ : ℝ ↦ (1 : ℝ))
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      exact (contDiff_tanhTransition (pts a) ε).mul ih
  exact hprod Finset.univ

lemma tanhMultiJump_abs_le_one {k : ℕ} {s₀ : ℝ} (hs₀ : |s₀| = 1) (pts : Fin k → ℝ) (ε x : ℝ) :
    |tanhMultiJump s₀ pts ε x| ≤ 1 := by
  unfold tanhMultiJump
  rw [abs_mul, hs₀, one_mul, Finset.abs_prod]
  have hprod : ∀ s : Finset (Fin k), ∏ j ∈ s, |tanhReal ((x - pts j) / ε)| ≤ 1 := fun s ↦ by
    classical
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have h1 := tanhReal_abs_le_one ((x - pts a) / ε)
      have h2 : 0 ≤ ∏ j ∈ s, |tanhReal ((x - pts j) / ε)| :=
        Finset.prod_nonneg fun _ _ ↦ abs_nonneg _
      nlinarith [abs_nonneg (tanhReal ((x - pts a) / ε))]
  exact hprod Finset.univ

/-- **1D Modica–Mortola limsup inequality for single-jump pure phases** in `Lp ℝ 1`:
the `tanh` recovery sequence converges in `L¹(a, b)` to `sign(x - x₀)` with
`limsup F_{ε_n}(w_n) ≤ 4 / 3`. -/
@[main_result, folklore]
theorem modicaMortola_single_jump_recovery {a b x₀ : ℝ} (hx₀ : x₀ ∈ Ioo a b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0)) :
    let hmem0 : MemLp (fun x : ℝ ↦ if x₀ ≤ x then (1 : ℝ) else -1) 1 (intervalMeasure a b) :=
      MemLp.of_bound
        ((measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable) 1
        (Eventually.of_forall fun x ↦ by split_ifs <;> norm_num)
    let u₀ : Lp ℝ 1 (intervalMeasure a b) := hmem0.toLp _
    ∃ w : ℕ → Lp ℝ 1 (intervalMeasure a b),
      Tendsto w atTop (𝓝 u₀) ∧
      Filter.limsup (fun n ↦ modicaMortolaEReal a b (ε n) (w n)) atTop ≤
        (mmSurfaceTension : EReal) := by
  intro hmem0 u₀
  have hmem_w : ∀ n, MemLp (tanhTransition x₀ (ε n)) 1 (intervalMeasure a b) := fun n ↦
    MemLp.of_bound (contDiff_tanhTransition x₀ (ε n)).continuous.aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact tanhReal_abs_le_one _)
  let w : ℕ → Lp ℝ 1 (intervalMeasure a b) := fun n ↦ (hmem_w n).toLp _
  refine ⟨w, ?_, ?_⟩
  · rw [Metric.tendsto_nhds]
    intro δ hδ
    have hlim := tanhTransition_l1_tendsto (x₀ := x₀) (hx₀.1.le.trans hx₀.2.le) hε_pos hε_lim
    filter_upwards [hlim.eventually (gt_mem_nhds hδ)] with n hn
    rw [dist_eq_norm, Lp.norm_def, eLpNorm_one_eq_lintegral_enorm]
    swap
    · exact Lp.aestronglyMeasurable (w n - u₀)
    have hae : (fun x ↦ ‖((w n - u₀ : Lp ℝ 1 (intervalMeasure a b)) : ℝ → ℝ) x‖ₑ)
        =ᵐ[intervalMeasure a b]
        fun x ↦ ENNReal.ofReal |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)| := by
      filter_upwards [Lp.coeFn_sub (w n) u₀, (hmem_w n).coeFn_toLp, hmem0.coeFn_toLp]
        with x hsub hw hu
      rw [hsub, Pi.sub_apply, hw, hu, ← ofReal_norm, Real.norm_eq_abs]
    rw [lintegral_congr_ae hae]
    have hint : Integrable (fun x ↦ |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)|)
        (intervalMeasure a b) := by
      refine (integrable_const (2 : ℝ)).mono' ?_ (Eventually.of_forall fun x ↦ ?_)
      · exact ((contDiff_tanhTransition x₀ (ε n)).continuous.aestronglyMeasurable.sub
          (measurable_const.ite measurableSet_Ici measurable_const).aestronglyMeasurable).norm
      · rw [Real.norm_eq_abs, abs_abs]
        have ht : -1 ≤ tanhTransition x₀ (ε n) x ∧ tanhTransition x₀ (ε n) x ≤ 1 :=
          abs_le.mp (tanhReal_abs_le_one ((x - x₀) / ε n))
        by_cases hx : x₀ ≤ x
        · simp only [ite_eq_left hx, abs_le]; constructor <;> linarith [ht.1, ht.2]
        · simp only [ite_eq_right hx, abs_le]; constructor <;> linarith [ht.1, ht.2]
    have hto : (∫⁻ x, ENNReal.ofReal |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)|
        ∂intervalMeasure a b).toReal =
        ∫ x in Ioo a b, |tanhTransition x₀ (ε n) x - (if x₀ ≤ x then (1 : ℝ) else -1)| := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ abs_nonneg _),
        ENNReal.toReal_ofReal (integral_nonneg fun _ ↦ abs_nonneg _)]
    exact hto.symm ▸ hn
  · refine Filter.limsup_le_of_le ?_ (Eventually.of_forall fun n ↦ ?_)
    · refine ⟨(0 : EReal), fun c hc ↦ ?_⟩
      obtain ⟨n, hn⟩ := (Filter.eventually_map.mp hc).exists
      exact (modicaMortolaEReal_nonneg (hx₀.1.le.trans hx₀.2.le) (hε_pos n) (w n)).trans hn
    have hle_c1 : modicaMortolaEReal a b (ε n) (w n) ≤
        (modicaMortolaEnergyC1 a b (ε n) (tanhTransition x₀ (ε n)) : EReal) :=
      sInf_le ⟨tanhTransition x₀ (ε n), contDiff_tanhTransition x₀ (ε n),
        (hmem_w n).coeFn_toLp, rfl⟩
    exact hle_c1.trans (EReal.coe_le_coe_iff.mpr
      (tanhTransition_energy_le (hx₀.1.le.trans hx₀.2.le) (hε_pos n)))

end TanhRecovery

section GammaLimitAndEquicoercivity

/-- **Phase concentration under bounded Modica–Mortola energy**:
if `F_{ε_n}(v_n) ≤ C` with `v_n ∈ C¹` and `ε_n → 0⁺`, then `∫_a^b (1 - v_n²)² dx → 0`. -/
@[main_result, folklore]
theorem modicaMortola_well_tendsto_zero {a b C : ℝ} (hab : a ≤ b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n) (hε_lim : Tendsto ε atTop (𝓝 0))
    {v : ℕ → ℝ → ℝ} (hv_c1 : ∀ n, ContDiff ℝ (1 : ℕ∞) (v n))
    (hE : ∀ n, modicaMortolaEnergyC1 a b (ε n) (v n) ≤ C) :
    Tendsto (fun n ↦ ∫ x in a..b, doubleWell (v n x)) atTop (𝓝 0) := by
  refine squeeze_zero
    (fun n ↦ intervalIntegral.integral_nonneg hab fun x _ ↦ doubleWell_nonneg (v n x))
    (fun n ↦ (modicaMortola_doubleWell_integral_le hab (hε_pos n) (hv_c1 n)).trans
      (mul_le_mul_of_nonneg_left (hE n) (by linarith [hε_pos n]))) ?_
  simpa using (hε_lim.const_mul 2).mul_const C

/-- **BV equicoercivity / Helly compactness** for sequences with uniformly bounded Modica–Mortola
energy: `Φ ∘ v_n` has uniformly bounded total variation on `[a, b]` and admits a pointwise
convergent subsequence to a bounded-variation limit (reusing `hellySelection_boundedVariation`
from `OptimizationDynamics.Foundations.Analysis.BoundedVariation.Helly`). -/
@[main_result, folklore]
theorem modicaMortola_bv_subseq_of_energy_le {a b C M : ℝ} (hab : a ≤ b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    {v : ℕ → ℝ → ℝ} (hv_c1 : ∀ n, ContDiff ℝ (1 : ℕ∞) (v n))
    (hE : ∀ n, modicaMortolaEnergyC1 a b (ε n) (v n) ≤ C)
    (hM : ∀ n x, |mmPrimitive (v n x)| ≤ M) :
    let w : ℕ → ℝ → ℝ := fun n x ↦ mmPrimitive (v n (projIcc a b hab x))
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ g : ℝ → ℝ,
      eVariationOn g univ ≤ ENNReal.ofReal C ∧
      (∀ x, |g x| ≤ M) ∧
      (∀ x, Tendsto (fun k ↦ w (φ k) x) atTop (𝓝 (g x))) := by
  intro w
  have hvar : ∀ n, eVariationOn (w n) univ ≤ (C.toNNReal : ENNReal) := fun n ↦ by
    have hcomp : eVariationOn (w n) univ ≤
        eVariationOn (fun x ↦ mmPrimitive (v n x)) (Icc a b) := by
      refine iSup_le fun ⟨m, p, hp_mono, _⟩ ↦ ?_
      have hproj_mono : Monotone (fun i : ℕ ↦ (projIcc a b hab (p i) : ℝ)) := fun i j hij ↦
        (monotone_projIcc hab) (hp_mono hij)
      have hproj_mem : ∀ i, (projIcc a b hab (p i) : ℝ) ∈ Icc a b := fun i ↦
        (projIcc a b hab (p i)).2
      exact le_iSup_of_le ⟨m, fun i ↦ (projIcc a b hab (p i) : ℝ), hproj_mono, hproj_mem⟩ le_rfl
    exact hcomp.trans ((modicaMortola_variation_lower_bound hab (hε_pos n) (hv_c1 n)).trans
      (ENNReal.ofReal_le_ofReal (hE n)))
  obtain ⟨φ, hφ, g, hg_var, hg_conv⟩ :=
    hellySelection_boundedVariation (ι := Unit) (f := fun n _ ↦ w n)
      (V := fun _ ↦ C.toNNReal) (C := fun _ ↦ M)
      (fun n _ ↦ hvar n) (fun n _ ↦ hM n _)
  refine ⟨φ, hφ, g (), hg_var (), fun x ↦ ?_, fun x ↦ hg_conv () x⟩
  exact le_of_tendsto ((hg_conv () x).abs) (Eventually.of_forall fun k ↦ hM (φ k) _)

/-- **1D Modica–Mortola `Γ`-liminf inequality** for `C¹` sequences converging a.e. to a
pure-phase target `u : ℝ → ℝ` on `(a, b)`:
`mmSurfaceTension * (TV_{[a,b]}(u) / 2) = TV_{[a,b]}(Φ ∘ u) ≤ liminf F_{ε_n}(v_n)`. -/
@[main_result, folklore]
theorem modicaMortola_liminf_variation_le {a b : ℝ} (hab : a ≤ b)
    {ε : ℕ → ℝ} (hε_pos : ∀ n, 0 < ε n)
    {v : ℕ → ℝ → ℝ} (hv_c1 : ∀ n, ContDiff ℝ (1 : ℕ∞) (v n))
    {u : ℝ → ℝ} (hconv : ∀ x ∈ Icc a b, Tendsto (fun n ↦ v n x) atTop (𝓝 (u x))) :
    eVariationOn (fun x ↦ mmPrimitive (u x)) (Icc a b) ≤
      Filter.liminf (fun n ↦ ENNReal.ofReal (modicaMortolaEnergyC1 a b (ε n) (v n))) atTop := by
  refine iSup_le fun ⟨m, p, hp_mono, hp_mem⟩ ↦ ?_
  have hlim_sum : Tendsto
      (fun n ↦ ∑ i ∈ Finset.range m,
        edist (mmPrimitive (v n (p (i + 1)))) (mmPrimitive (v n (p i))))
      atTop
      (𝓝 (∑ i ∈ Finset.range m,
        edist (mmPrimitive (u (p (i + 1)))) (mmPrimitive (u (p i))))) := by
    refine tendsto_finsetSum _ fun i _ ↦ ?_
    have h1 := continuous_mmPrimitive.tendsto (u (p (i + 1))) |>.comp (hconv _ (hp_mem (i + 1)))
    have h2 := continuous_mmPrimitive.tendsto (u (p i)) |>.comp (hconv _ (hp_mem i))
    exact h1.edist h2
  have hle_n : ∀ n,
      ∑ i ∈ Finset.range m,
        edist (mmPrimitive (v n (p (i + 1)))) (mmPrimitive (v n (p i))) ≤
      ENNReal.ofReal (modicaMortolaEnergyC1 a b (ε n) (v n)) := fun n ↦ by
    have hp : ∑ i ∈ Finset.range m,
        edist (mmPrimitive (v n (p (i + 1)))) (mmPrimitive (v n (p i))) ≤
        eVariationOn (fun x ↦ mmPrimitive (v n x)) (Icc a b) :=
      eVariationOn.sum_le (f := fun x ↦ mmPrimitive (v n x)) hp_mono hp_mem
    exact hp.trans (modicaMortola_variation_lower_bound hab (hε_pos n) (hv_c1 n))
  calc ∑ i ∈ Finset.range m,
          edist (mmPrimitive (u (p (i + 1)))) (mmPrimitive (u (p i)))
      = Filter.liminf (fun n ↦ ∑ i ∈ Finset.range m,
          edist (mmPrimitive (v n (p (i + 1)))) (mmPrimitive (v n (p i)))) atTop :=
          hlim_sum.liminf_eq.symm
    _ ≤ Filter.liminf (fun n ↦ ENNReal.ofReal (modicaMortolaEnergyC1 a b (ε n) (v n))) atTop :=
          Filter.liminf_le_liminf (Eventually.of_forall hle_n)

/-- **Phase-field mass-constrained minimum convergence bridge**:
directly instantiates `gamma_convergence_min_add_continuous` from
`OptimizationDynamics.Prox.GammaConvergence` for any sequence of `Γ`-converging Modica–Mortola
functionals perturbed by a continuous `L¹` fidelity/volume penalty `g`. -/
@[main_result, folklore]
theorem modicaMortola_mass_constrained_min_tendsto (a b : ℝ)
    {F : ℕ → Lp ℝ 1 (intervalMeasure a b) → EReal}
    {P : Lp ℝ 1 (intervalMeasure a b) → EReal}
    (hGamma : SeqGammaConverges F P)
    {g : Lp ℝ 1 (intervalMeasure a b) → ℝ} (hg : Continuous g)
    (hco : IsEquicoercive (fun n u ↦ F n u + (g u : EReal))) :
    Tendsto (fun n ↦ ⨅ u : Lp ℝ 1 (intervalMeasure a b), (F n u + (g u : EReal))) atTop
      (𝓝 (⨅ u : Lp ℝ 1 (intervalMeasure a b), (P u + (g u : EReal)))) :=
  gamma_convergence_min_add_continuous hGamma hg hco

end GammaLimitAndEquicoercivity

end OptimizationDynamics.OptimalControl.ModicaMortola1D
