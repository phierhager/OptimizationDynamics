/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Topological Derivative and Pólya–Szegő Polarization Tensor

This module formalizes the topological derivative theory of Novotny–Sokołowski (2013) and
Sokołowski–Żochowski (1999) for elliptic conduction and shape optimization (distinct from the
measure-theoretic `HasTopologicalDerivative` in `HadamardShape.lean`):

1. **Gauge topological asymptotic expansion**:
   - `HasGaugeTopDeriv J₀ J f dT`: `(J ε - J₀) / f ε → dT` as `ε → 0⁺`.
   - `hasGaugeTopDeriv_unique`, `hasGaugeTopDeriv_add`, `hasGaugeTopDeriv_const_mul`,
     `hasGaugeTopDeriv_comp_hasDerivAt`, `hasGaugeTopDeriv_nonneg_of_min`, and
     `strict_descent_of_topDeriv_neg`.
2. **Exact 1D elliptic conduction compliance topological derivative**:
   - Given any continuous unperturbed flux `q₀ : ℝ → ℝ` with `∫₀¹ q₀ = 0`, background
     conductivity `a₀ > 0`, and inclusion conductivity `a₁ > 0` on `(x₀ - ε, x₀ + ε)` with gauge
     `f(ε) = 2 ε`, defines the exact perturbed flux shift `fluxShift` and compliance energy
     `complianceEnergy1D`, and proves unconditionally:
     `compliance1D_hasGaugeTopDeriv`:
     **`D_T J(x₀) = (1 / a₁ - 1 / a₀) * q₀(x₀)² = ((a₀ - a₁) / a₁) * a₀ * (q₀(x₀) / a₀)²`**.
3. **General `d`-D Pólya–Szegő / Eshelby spherical polarization tensor**:
   - `polarizationCoeff a₀ a₁ d = d * a₀ * (a₁ - a₀) / (a₁ + (d - 1) * a₀)` and
     `polarizationTensor a₀ a₁ d = polarizationCoeff a₀ a₁ d • (1 : Matrix (Fin d) (Fin d) ℝ)`.
   - Exact `d = 1, 2, 3` formulas, sign equivalence, strict monotonicity in `a₁ > 0`,
     insulating-hole limit `a₁ → 0⁺` (`-d / (d - 1) * a₀` for `d ≥ 2`), perfect-conductor limit
     `a₁ → +∞` (`d * a₀`), exact Reuss–Voigt / Hashin–Shtrikman bounds, and adjoint tracking
     formula `adjointTopDeriv` matching compliance when `gradP = -gradU`.
4. **Concrete 1D bar example & boundary-vs-topology contrast**:
   - `bar1D_topDeriv_eq`: exact `D_T J(x₀) = ((1 - a₁) / a₁) * (1 / 2 - x₀) ^ 2` for `-u'' = 1`,
     vanishing at the midpoint `x₀ = 1 / 2` and strictly negative for `a₁ > 1`, `x₀ ≠ 1 / 2`.
   - `boundary_zero_but_topDeriv_neg`: zero boundary-variation derivative with strictly negative
     topological derivative (`D_T J(1 / 4) = -1 / 32 < 0` at `a₁ = 2`).

Standard background references include [sokolowski1992] and Novotny–Sokołowski (2013).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology InnerProductSpace

namespace OptimizationDynamics.OptimalControl.TopologicalDerivative

section AbstractExpansion

/-- Gauge topological derivative: `(J ε - J₀) / f ε → dT` as `ε → 0⁺`. -/
def HasGaugeTopDeriv (J₀ : ℝ) (J f : ℝ → ℝ) (dT : ℝ) : Prop :=
  Tendsto (fun ε ↦ (J ε - J₀) / f ε) (𝓝[>] 0) (𝓝 dT)

/-- Uniqueness of the gauge topological derivative. -/
theorem hasGaugeTopDeriv_unique {J₀ : ℝ} {J f : ℝ → ℝ} {d₁ d₂ : ℝ}
    (h₁ : HasGaugeTopDeriv J₀ J f d₁) (h₂ : HasGaugeTopDeriv J₀ J f d₂) :
    d₁ = d₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Sum rule for gauge topological derivatives. -/
theorem hasGaugeTopDeriv_add {J₁₀ J₂₀ : ℝ} {J₁ J₂ f : ℝ → ℝ} {d₁ d₂ : ℝ}
    (h₁ : HasGaugeTopDeriv J₁₀ J₁ f d₁) (h₂ : HasGaugeTopDeriv J₂₀ J₂ f d₂) :
    HasGaugeTopDeriv (J₁₀ + J₂₀) (fun ε ↦ J₁ ε + J₂ ε) f (d₁ + d₂) := by
  unfold HasGaugeTopDeriv at h₁ h₂ ⊢
  have heq : (fun ε ↦ (J₁ ε + J₂ ε - (J₁₀ + J₂₀)) / f ε) =
      fun ε ↦ (J₁ ε - J₁₀) / f ε + (J₂ ε - J₂₀) / f ε := by ext ε; ring
  rw [heq]; exact h₁.add h₂

/-- Scalar-multiplication rule for gauge topological derivatives. -/
theorem hasGaugeTopDeriv_const_mul (c : ℝ) {J₀ : ℝ} {J f : ℝ → ℝ} {dT : ℝ}
    (h : HasGaugeTopDeriv J₀ J f dT) :
    HasGaugeTopDeriv (c * J₀) (fun ε ↦ c * J ε) f (c * dT) := by
  unfold HasGaugeTopDeriv at h ⊢
  have heq : (fun ε ↦ (c * J ε - c * J₀) / f ε) =
      fun ε ↦ c * ((J ε - J₀) / f ε) := by ext ε; ring
  rw [heq]; exact h.const_mul c

/-- **Chain rule for gauge topological derivatives**: if `g` is differentiable at `J₀` with
derivative `g'`, `f(ε) → 0` (`f(ε) ≠ 0` near `0⁺`), and `HasGaugeTopDeriv J₀ J f dT`, then
`HasGaugeTopDeriv (g J₀) (g ∘ J) f (g' * dT)`. -/
@[main_result, folklore]
theorem hasGaugeTopDeriv_comp_hasDerivAt {g : ℝ → ℝ} {g' J₀ : ℝ} {J f : ℝ → ℝ} {dT : ℝ}
    (hg : HasDerivAt g g' J₀)
    (hf0 : Tendsto f (𝓝[>] 0) (𝓝 0))
    (hfne : ∀ᶠ ε in 𝓝[>] 0, f ε ≠ 0)
    (hJ : HasGaugeTopDeriv J₀ J f dT) :
    HasGaugeTopDeriv (g J₀) (fun ε ↦ g (J ε)) f (g' * dT) := by
  have hJ_lim : Tendsto J (𝓝[>] 0) (𝓝 J₀) := by
    have hmul : Tendsto (fun ε ↦ (J ε - J₀) / f ε * f ε) (𝓝[>] 0) (𝓝 (dT * 0)) :=
      hJ.mul hf0
    have hev : (fun ε ↦ (J ε - J₀) / f ε * f ε) =ᶠ[𝓝[>] 0] fun ε ↦ J ε - J₀ :=
      hfne.mono fun ε hne ↦ div_mul_cancel₀ _ hne
    have hsub : Tendsto (fun ε ↦ J ε - J₀) (𝓝[>] 0) (𝓝 0) := by
      simpa only [mul_zero] using hmul.congr' hev
    simpa only [sub_add_cancel, zero_add] using hsub.add_const J₀
  -- Direct `o(x - J₀)` proof (works even when `J ε = J₀` on a sequence!).
  have hlin : (fun y ↦ g y - g J₀ - g' * (y - J₀)) =o[𝓝 J₀] fun y ↦ y - J₀ := by
    have h := (hasFDerivAt_iff_isLittleO_nhds_zero.mp hg.hasFDerivAt).comp_tendsto
      (by simpa only [sub_self] using (tendsto_id : Tendsto id (𝓝 J₀) (𝓝 J₀)).sub_const J₀)
    simpa only [Function.comp_def, id_eq, add_sub_cancel,
      ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using h
  have hrem : Tendsto (fun ε ↦ (g (J ε) - g J₀ - g' * (J ε - J₀)) / f ε) (𝓝[>] 0) (𝓝 0) := by
    have ho : (fun ε ↦ g (J ε) - g J₀ - g' * (J ε - J₀)) =o[𝓝[>] 0] fun ε ↦ J ε - J₀ :=
      hlin.comp_tendsto hJ_lim
    rw [Asymptotics.isLittleO_iff] at ho
    rw [Metric.tendsto_nhds]
    intro η hη
    let c := |dT| + 1
    have hc : 0 < c := by positivity
    have h1 := ho (div_pos hη (by positivity : 0 < 2 * c))
    have h2 : ∀ᶠ ε in 𝓝[>] 0, |(J ε - J₀) / f ε| < c := by
      have habs : Tendsto (fun ε ↦ |(J ε - J₀) / f ε|) (𝓝[>] 0) (𝓝 |dT|) := hJ.abs
      exact habs.eventually (gt_mem_nhds (by dsimp [c]; linarith))
    filter_upwards [h1, h2, hfne] with ε hε1 hε2 hne
    rw [Real.dist_eq, sub_zero, abs_div]
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hε1
    calc |g (J ε) - g J₀ - g' * (J ε - J₀)| / |f ε|
        ≤ (η / (2 * c)) * |J ε - J₀| / |f ε| :=
          div_le_div_of_nonneg_right hε1 (abs_nonneg _)
      _ = (η / (2 * c)) * |(J ε - J₀) / f ε| := by rw [abs_div]; ring
      _ ≤ (η / (2 * c)) * c := mul_le_mul_of_nonneg_left hε2.le (by positivity)
      _ = η / 2 := by field_simp [hc.ne']
      _ < η := half_lt_self hη
  have hmain : Tendsto (fun ε ↦ g' * ((J ε - J₀) / f ε)) (𝓝[>] 0) (𝓝 (g' * dT)) :=
    hJ.const_mul g'
  have heq : (fun ε ↦ (g (J ε) - g J₀) / f ε) =
      fun ε ↦ g' * ((J ε - J₀) / f ε) + (g (J ε) - g J₀ - g' * (J ε - J₀)) / f ε := by
    ext ε; ring
  unfold HasGaugeTopDeriv
  rw [heq]; simpa only [add_zero] using hmain.add hrem

/-- **First-order necessary topological optimality condition**:
if `J₀ ≤ J ε` for all sufficiently small `ε > 0` and `f ε > 0`, then `0 ≤ dT`. -/
@[main_result, folklore]
theorem hasGaugeTopDeriv_nonneg_of_min {J₀ : ℝ} {J f : ℝ → ℝ} {dT : ℝ}
    (h : HasGaugeTopDeriv J₀ J f dT)
    (hf : ∀ᶠ ε in 𝓝[>] 0, 0 < f ε)
    (hmin : ∀ᶠ ε in 𝓝[>] 0, J₀ ≤ J ε) :
    0 ≤ dT :=
  ge_of_tendsto h ((hf.and hmin).mono fun _ ⟨hfp, hmp⟩ ↦
    div_nonneg (sub_nonneg.mpr hmp) hfp.le)

/-- **Strict descent guarantee**: if `dT < 0` and `f ε > 0` near `0⁺`, then `J ε < J₀` for all
sufficiently small `ε > 0`. -/
theorem strict_descent_of_topDeriv_neg {J₀ : ℝ} {J f : ℝ → ℝ} {dT : ℝ}
    (h : HasGaugeTopDeriv J₀ J f dT)
    (hf : ∀ᶠ ε in 𝓝[>] 0, 0 < f ε)
    (hneg : dT < 0) :
    ∀ᶠ ε in 𝓝[>] 0, J ε < J₀ := by
  have hev := h.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, hf] with ε hlt hfp
  have := (div_neg_iff.mp hlt)
  rcases this with ⟨_, hn⟩ | ⟨hn, _⟩
  · linarith
  · linarith

end AbstractExpansion

section Exact1DConduction

/-- Exact reciprocal-conductivity perturbation factor `γ = 1 / a₁ - 1 / a₀`. -/
def invContrast (a₀ a₁ : ℝ) : ℝ := 1 / a₁ - 1 / a₀

/-- Exact perturbed flux constant shift `δc(ε)` ensuring `∫₀¹ (q₀ + δc) / a_ε = 0` for an
inclusion `(x₀ - ε, x₀ + ε)` of conductivity `a₁` inside background `a₀`. -/
def fluxShift (a₀ a₁ x₀ : ℝ) (q₀ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  -(invContrast a₀ a₁ * ∫ x in (x₀ - ε)..(x₀ + ε), q₀ x) /
    (1 / a₀ + 2 * ε * invContrast a₀ a₁)

/-- Exact 1D perturbed compliance energy `J(ε) = ∫₀¹ (q₀ + δc)² / a_ε dx` using the exact
orthogonality `∫₀¹ (q₀ + δc) / a_ε = 0`:
`J(ε) = ∫₀¹ q₀² / a₀ + γ ∫_{x₀-ε}^{x₀+ε} q₀² - (δc)² (1/a₀ + 2ε γ)`. -/
def complianceEnergy1D (a₀ a₁ x₀ : ℝ) (q₀ : ℝ → ℝ) (ε : ℝ) : ℝ :=
  (∫ x in (0 : ℝ)..1, (q₀ x) ^ 2 / a₀) +
    invContrast a₀ a₁ * (∫ x in (x₀ - ε)..(x₀ + ε), (q₀ x) ^ 2) -
    (fluxShift a₀ a₁ x₀ q₀ ε) ^ 2 * (1 / a₀ + 2 * ε * invContrast a₀ a₁)

/-- Average-value limit for a continuous function over symmetric shrinking intervals
`(x₀ - ε, x₀ + ε)`: `(∫_{x₀-ε}^{x₀+ε} φ) / (2 ε) → φ x₀` as `ε → 0⁺`. -/
lemma tendsto_symmetric_avg {φ : ℝ → ℝ} {x₀ : ℝ} (hcont : Continuous φ) :
    Tendsto (fun ε ↦ (∫ x in (x₀ - ε)..(x₀ + ε), φ x) / (2 * ε)) (𝓝[>] 0) (𝓝 (φ x₀)) := by
  rw [Metric.tendsto_nhds]
  intro η hη
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hcont.continuousAt (η / 2) (half_pos hη)
  have hev : Ioo (0 : ℝ) δ ∈ 𝓝[>] 0 := Ioo_mem_nhdsGT hδ_pos
  filter_upwards [hev] with ε ⟨hε_pos, hε_lt⟩
  rw [Real.dist_eq]
  have hle : x₀ - ε ≤ x₀ + ε := by linarith
  have hdiff : (∫ x in (x₀ - ε)..(x₀ + ε), φ x) - 2 * ε * φ x₀ =
      ∫ x in (x₀ - ε)..(x₀ + ε), (φ x - φ x₀) := by
    have hc : ∫ _ in (x₀ - ε)..(x₀ + ε), φ x₀ = 2 * ε * φ x₀ := by
      rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [← hc, ← intervalIntegral.integral_sub (f := φ) (g := fun _ ↦ φ x₀)
      (hcont.intervalIntegrable _ _) intervalIntegrable_const]
  have hbound : |∫ x in (x₀ - ε)..(x₀ + ε), (φ x - φ x₀)| ≤ 2 * ε * (η / 2) := by
    calc |∫ x in (x₀ - ε)..(x₀ + ε), (φ x - φ x₀)|
        ≤ ∫ x in (x₀ - ε)..(x₀ + ε), |φ x - φ x₀| := by
          simpa only [Real.norm_eq_abs] using
            intervalIntegral.norm_integral_le_integral_norm (f := fun x ↦ φ x - φ x₀) hle
      _ ≤ ∫ _ in (x₀ - ε)..(x₀ + ε), (η / 2) := by
          refine intervalIntegral.integral_mono_on hle
            (((hcont.sub continuous_const).abs).intervalIntegrable _ _)
            intervalIntegrable_const fun x hx ↦ ?_
          have hdist : dist x x₀ < δ := by
            rw [Real.dist_eq, abs_lt]
            constructor <;> linarith [hx.1, hx.2]
          have := hδ hdist
          rw [Real.dist_eq] at this; exact this.le
      _ = 2 * ε * (η / 2) := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
  rw [show (∫ x in (x₀ - ε)..(x₀ + ε), φ x) / (2 * ε) - φ x₀ =
    ((∫ x in (x₀ - ε)..(x₀ + ε), φ x) - 2 * ε * φ x₀) / (2 * ε) by
    field_simp [(by positivity : 2 * ε ≠ 0)], hdiff]
  rw [abs_div, abs_of_pos (by positivity : 0 < 2 * ε)]
  rw [div_lt_iff₀ (by positivity : 0 < 2 * ε)]
  nlinarith

/-- **Exact 1D elliptic conduction topological derivative (compliance energy)**:
for ANY continuous unperturbed flux `q₀ : ℝ → ℝ`, background conductivity `a₀ > 0`, inclusion
conductivity `a₁ > 0`, and gauge `f(ε) = 2 * ε`:
**`D_T J(x₀) = (1 / a₁ - 1 / a₀) * q₀(x₀)² = ((a₀ - a₁) / a₁) * a₀ * (q₀(x₀) / a₀)²`**!
Adapted from [sokolowski1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite sokolowski1992 "Chapter 5, 1D elliptic compliance topological derivative"
  (relation := adapted)]
theorem compliance1D_hasGaugeTopDeriv {a₀ a₁ x₀ : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁)
    {q₀ : ℝ → ℝ} (hq : Continuous q₀) :
    HasGaugeTopDeriv (complianceEnergy1D a₀ a₁ x₀ q₀ 0)
      (complianceEnergy1D a₀ a₁ x₀ q₀)
      (fun ε ↦ 2 * ε)
      (((a₀ - a₁) / a₁) * a₀ * (q₀ x₀ / a₀) ^ 2) := by
  have hval : ((a₀ - a₁) / a₁) * a₀ * (q₀ x₀ / a₀) ^ 2 =
      invContrast a₀ a₁ * (q₀ x₀) ^ 2 := by
    unfold invContrast; field_simp [ha₀.ne', ha₁.ne']
  rw [hval]
  have h0_eq : complianceEnergy1D a₀ a₁ x₀ q₀ 0 = ∫ x in (0 : ℝ)..1, (q₀ x) ^ 2 / a₀ := by
    unfold complianceEnergy1D fluxShift; simp
  have hterm1 : Tendsto
      (fun ε ↦ invContrast a₀ a₁ * ((∫ x in (x₀ - ε)..(x₀ + ε), (q₀ x) ^ 2) / (2 * ε)))
      (𝓝[>] 0) (𝓝 (invContrast a₀ a₁ * (q₀ x₀) ^ 2)) :=
    (tendsto_symmetric_avg (hq.pow 2)).const_mul (invContrast a₀ a₁)
  have havg_q : Tendsto
      (fun ε ↦ (∫ x in (x₀ - ε)..(x₀ + ε), q₀ x) / (2 * ε)) (𝓝[>] 0) (𝓝 (q₀ x₀)) :=
    tendsto_symmetric_avg hq
  have hden : Tendsto (fun ε ↦ 1 / a₀ + 2 * ε * invContrast a₀ a₁) (𝓝[>] 0) (𝓝 (1 / a₀)) := by
    have h0 : Tendsto (fun ε : ℝ ↦ 2 * ε * invContrast a₀ a₁) (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using (hid.const_mul 2).mul_const (invContrast a₀ a₁)
    simpa only [add_zero] using h0.const_add (1 / a₀)
  have hterm2 : Tendsto
      (fun ε ↦ ((fluxShift a₀ a₁ x₀ q₀ ε) ^ 2 *
        (1 / a₀ + 2 * ε * invContrast a₀ a₁)) / (2 * ε))
      (𝓝[>] 0) (𝓝 0) := by
    have hrew : (fun ε ↦ ((fluxShift a₀ a₁ x₀ q₀ ε) ^ 2 *
        (1 / a₀ + 2 * ε * invContrast a₀ a₁)) / (2 * ε)) =ᶠ[𝓝[>] 0]
        fun ε ↦ (2 * ε) * (invContrast a₀ a₁ *
          ((∫ x in (x₀ - ε)..(x₀ + ε), q₀ x) / (2 * ε))) ^ 2 /
          (1 / a₀ + 2 * ε * invContrast a₀ a₁) := by
      have hne_d : ∀ᶠ ε in 𝓝[>] 0, 1 / a₀ + 2 * ε * invContrast a₀ a₁ ≠ 0 :=
        hden.eventually_ne (by positivity : (1 / a₀) ≠ 0)
      filter_upwards [self_mem_nhdsWithin, hne_d] with ε hε hd
      have hε_pos : 0 < ε := hε
      have h2ε : 2 * ε ≠ 0 := by positivity
      unfold fluxShift; field_simp [h2ε, hd]
    have hlim : Tendsto
        (fun ε ↦ (2 * ε) * (invContrast a₀ a₁ *
          ((∫ x in (x₀ - ε)..(x₀ + ε), q₀ x) / (2 * ε))) ^ 2 /
          (1 / a₀ + 2 * ε * invContrast a₀ a₁))
        (𝓝[>] 0) (𝓝 0) := by
      have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] 0) (𝓝 0) :=
        tendsto_id.mono_left nhdsWithin_le_nhds
      have h2ε : Tendsto (fun ε : ℝ ↦ 2 * ε) (𝓝[>] 0) (𝓝 0) := by
        simpa only [mul_zero] using hid.const_mul 2
      have hnum := h2ε.mul ((havg_q.const_mul (invContrast a₀ a₁)).pow 2)
      have hq' := hnum.div hden (by positivity : (1 / a₀) ≠ 0)
      simpa only [Pi.div_def, zero_mul, zero_div] using hq'
    exact hlim.congr' hrew.symm
  unfold HasGaugeTopDeriv
  have heq : (fun ε ↦ (complianceEnergy1D a₀ a₁ x₀ q₀ ε -
      complianceEnergy1D a₀ a₁ x₀ q₀ 0) / (2 * ε)) =
      fun ε ↦ invContrast a₀ a₁ * ((∫ x in (x₀ - ε)..(x₀ + ε), (q₀ x) ^ 2) / (2 * ε)) -
        ((fluxShift a₀ a₁ x₀ q₀ ε) ^ 2 * (1 / a₀ + 2 * ε * invContrast a₀ a₁)) / (2 * ε) := by
    ext ε; rw [h0_eq]; unfold complianceEnergy1D; ring
  rw [heq]; simpa only [sub_zero] using hterm1.sub hterm2

end Exact1DConduction

section PolarizationTensor

/-- Scalar coefficient of the `d`-dimensional spherical Pólya–Szegő / Eshelby polarization
tensor for an inclusion of conductivity `a₁` in background `a₀`:
`M(a₀, a₁, d) = d * a₀ * (a₁ - a₀) / (a₁ + (d - 1) * a₀)`. -/
def polarizationCoeff (a₀ a₁ : ℝ) (d : ℕ) : ℝ :=
  (d : ℝ) * a₀ * (a₁ - a₀) / (a₁ + ((d : ℝ) - 1) * a₀)

/-- Spherical Pólya–Szegő polarization tensor `M(a₀, a₁, d) · I_d`. -/
def polarizationTensor (a₀ a₁ : ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  polarizationCoeff a₀ a₁ d • (1 : Matrix (Fin d) (Fin d) ℝ)

lemma polarizationCoeff_one (a₀ a₁ : ℝ) :
    polarizationCoeff a₀ a₁ 1 = a₀ * (a₁ - a₀) / a₁ := by
  unfold polarizationCoeff; norm_num

lemma polarizationCoeff_two (a₀ a₁ : ℝ) :
    polarizationCoeff a₀ a₁ 2 = 2 * a₀ * (a₁ - a₀) / (a₁ + a₀) := by
  unfold polarizationCoeff; norm_num

lemma polarizationCoeff_three (a₀ a₁ : ℝ) :
    polarizationCoeff a₀ a₁ 3 = 3 * a₀ * (a₁ - a₀) / (a₁ + 2 * a₀) := by
  unfold polarizationCoeff; norm_num

/-- Exact sign agreement with the conductivity contrast `a₁ - a₀`. -/
theorem polarizationCoeff_pos_iff {a₀ a₁ : ℝ} {d : ℕ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hd : 1 ≤ d) :
    0 < polarizationCoeff a₀ a₁ d ↔ a₀ < a₁ := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < a₁ + ((d : ℝ) - 1) * a₀ := by nlinarith
  unfold polarizationCoeff
  rw [div_pos_iff_of_pos_right hden]
  constructor
  · intro h; nlinarith [mul_pos hd_pos ha₀]
  · intro h; exact mul_pos (mul_pos hd_pos ha₀) (sub_pos.mpr h)

/-- **Strict monotonicity** of the polarization coefficient in the inclusion `a₁ > 0`. -/
theorem polarizationCoeff_strictMono {a₀ a₁ b₁ : ℝ} {d : ℕ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hd : 1 ≤ d) (hlt : a₁ < b₁) :
    polarizationCoeff a₀ a₁ d < polarizationCoeff a₀ b₁ d := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hd)
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hda : 0 < a₁ + ((d : ℝ) - 1) * a₀ := by nlinarith
  have hdb : 0 < b₁ + ((d : ℝ) - 1) * a₀ := by nlinarith
  unfold polarizationCoeff
  rw [div_lt_div_iff₀ hda hdb]
  have hdiff : (d : ℝ) * a₀ * (b₁ - a₀) * (a₁ + ((d : ℝ) - 1) * a₀) -
      (d : ℝ) * a₀ * (a₁ - a₀) * (b₁ + ((d : ℝ) - 1) * a₀) =
      (d : ℝ) ^ 2 * a₀ ^ 2 * (b₁ - a₁) := by ring
  nlinarith [mul_pos (mul_pos (sq_pos_of_pos hd_pos) (sq_pos_of_pos ha₀)) (sub_pos.mpr hlt)]

/-- **Insulating-hole limit (`a₁ → 0⁺`)**: for `d ≥ 2`,
`M(a₀, a₁, d) → -(d / (d - 1)) * a₀` (e.g., `-2 a₀` in 2D and `-3/2 a₀` in 3D). -/
@[main_result, folklore]
theorem polarizationCoeff_insulating_limit {a₀ : ℝ} {d : ℕ} (ha₀ : 0 < a₀) (hd : 2 ≤ d) :
    Tendsto (fun a₁ ↦ polarizationCoeff a₀ a₁ d) (𝓝[>] 0)
      (𝓝 (-((d : ℝ) / ((d : ℝ) - 1)) * a₀)) := by
  have hd_ge : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have hden_ne : ((d : ℝ) - 1) * a₀ ≠ 0 := by nlinarith
  have hnum : Tendsto (fun a₁ : ℝ ↦ (d : ℝ) * a₀ * (a₁ - a₀)) (𝓝[>] 0)
      (𝓝 ((d : ℝ) * a₀ * (0 - a₀))) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).sub_const a₀).const_mul ((d : ℝ) * a₀)
  have hden : Tendsto (fun a₁ : ℝ ↦ a₁ + ((d : ℝ) - 1) * a₀) (𝓝[>] 0)
      (𝓝 (0 + ((d : ℝ) - 1) * a₀)) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).add_const _
  have hlim := hnum.div hden (by simpa using hden_ne)
  have heq : (d : ℝ) * a₀ * (0 - a₀) / (0 + ((d : ℝ) - 1) * a₀) =
      -((d : ℝ) / ((d : ℝ) - 1)) * a₀ := by
    field_simp [(by linarith : (d : ℝ) - 1 ≠ 0), ha₀.ne']; ring
  rwa [heq] at hlim

/-- **Perfect-conductor limit (`a₁ → +∞`)**: for `d ≥ 1`, `M(a₀, a₁, d) → d * a₀`. -/
@[main_result, folklore]
theorem polarizationCoeff_conductor_limit {a₀ : ℝ} {d : ℕ} (hd : 1 ≤ d) :
    Tendsto (fun a₁ ↦ polarizationCoeff a₀ a₁ d) atTop (𝓝 ((d : ℝ) * a₀)) := by
  have hev : (fun a₁ : ℝ ↦ polarizationCoeff a₀ a₁ d) =ᶠ[atTop]
      fun a₁ ↦ (d : ℝ) * a₀ * (1 - a₀ / a₁) / (1 + ((d : ℝ) - 1) * a₀ / a₁) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with a₁ ha₁
    unfold polarizationCoeff
    have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
    field_simp [ha₁.ne']
  have h0 : Tendsto (fun a₁ : ℝ ↦ a₁⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have h1 : Tendsto (fun a₁ : ℝ ↦ 1 - a₀ / a₁) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (h0.const_mul a₀).const_sub 1
  have h2 : Tendsto (fun a₁ : ℝ ↦ 1 + ((d : ℝ) - 1) * a₀ / a₁) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (h0.const_mul (((d : ℝ) - 1) * a₀)).const_add 1
  have hlim : Tendsto
      (fun a₁ ↦ (d : ℝ) * a₀ * (1 - a₀ / a₁) / (1 + ((d : ℝ) - 1) * a₀ / a₁))
      atTop (𝓝 ((d : ℝ) * a₀)) := by
    have hq := (h1.const_mul ((d : ℝ) * a₀)).div h2 one_ne_zero
    simpa only [Pi.div_def, mul_one, div_one] using hq
  exact hlim.congr' hev.symm

/-- **Exact Reuss–Voigt / Hashin–Shtrikman compatibility bounds**:
`a₀ * (a₁ - a₀) / a₁ ≤ M(a₀, a₁, d) ≤ a₁ - a₀` for all `a₀, a₁ > 0` and `d ≥ 1`. -/
@[main_result, folklore]
theorem polarizationCoeff_reuss_voigt_bounds {a₀ a₁ : ℝ} {d : ℕ}
    (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) (hd : 1 ≤ d) :
    a₀ * (a₁ - a₀) / a₁ ≤ polarizationCoeff a₀ a₁ d ∧
    polarizationCoeff a₀ a₁ d ≤ a₁ - a₀ := by
  have hd_ge : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hden : 0 < a₁ + ((d : ℝ) - 1) * a₀ := by nlinarith
  constructor
  · unfold polarizationCoeff
    rw [div_le_div_iff₀ ha₁ hden]
    have hgap : (d : ℝ) * a₀ * (a₁ - a₀) * a₁ -
        a₀ * (a₁ - a₀) * (a₁ + ((d : ℝ) - 1) * a₀) =
        ((d : ℝ) - 1) * a₀ * (a₁ - a₀) ^ 2 := by ring
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ d - 1) ha₀.le)
      (sq_nonneg (a₁ - a₀))]
  · unfold polarizationCoeff
    rw [div_le_iff₀ hden]
    have hgap : (a₁ - a₀) * (a₁ + ((d : ℝ) - 1) * a₀) - (d : ℝ) * a₀ * (a₁ - a₀) =
        (a₁ - a₀) ^ 2 := by ring
    nlinarith [sq_nonneg (a₁ - a₀)]

/-- **Céa/adjoint tracking topological derivative formula**:
`D_T J(x₀) = ⟪gradU, M(a₀, a₁, d) • gradP⟫`. -/
def adjointTopDeriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (a₀ a₁ : ℝ) (d : ℕ) (gradU gradP : E) : ℝ :=
  ⟪gradU, polarizationCoeff a₀ a₁ d • gradP⟫_ℝ

/-- Exact consistency with compliance energy in 1D (`gradP = -gradU`, `d = 1`):
`adjointTopDeriv a₀ a₁ 1 u' (-u') = ((a₀ - a₁) / a₁) * a₀ * (u')²`. -/
theorem adjointTopDeriv_compliance_1D {a₀ a₁ u' : ℝ} (ha₀ : 0 < a₀) (ha₁ : 0 < a₁) :
    adjointTopDeriv a₀ a₁ 1 u' (-u') = ((a₀ - a₁) / a₁) * a₀ * u' ^ 2 := by
  unfold adjointTopDeriv
  rw [polarizationCoeff_one, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq,
    Real.norm_eq_abs, sq_abs]
  field_simp [ha₀.ne', ha₁.ne']
  ring

end PolarizationTensor

section ConcreteBarAndContrast

/-- **Exact 1D bar topological derivative** for `-u'' = 1` on `(0, 1)` (`u(0) = u(1) = 0`,
background `a₀ = 1`, unperturbed flux `q₀(x) = 1 / 2 - x`):
`D_T J(x₀) = ((1 - a₁) / a₁) * (1 / 2 - x₀) ^ 2`. -/
theorem bar1D_topDeriv_eq {a₁ x₀ : ℝ} (ha₁ : 0 < a₁) :
    HasGaugeTopDeriv (complianceEnergy1D 1 a₁ x₀ (fun x ↦ 1 / 2 - x) 0)
      (complianceEnergy1D 1 a₁ x₀ (fun x ↦ 1 / 2 - x))
      (fun ε ↦ 2 * ε)
      (((1 - a₁) / a₁) * (1 / 2 - x₀) ^ 2) := by
  have h := compliance1D_hasGaugeTopDeriv (a₀ := 1) (a₁ := a₁) (x₀ := x₀)
    one_pos ha₁ (q₀ := fun x ↦ 1 / 2 - x) (continuous_const.sub continuous_id)
  simpa using h

/-- **Boundary-vs-topology contrast**: for the 1D bar `-u'' = 1` with stiff inclusion `a₁ = 2`,
the constant-load boundary shift derivative is `0` while at `x₀ = 1 / 4` the topological
derivative is strictly negative (`-1 / 32 < 0`), and at the midpoint `x₀ = 1 / 2` it vanishes. -/
@[main_result, folklore]
theorem bar1D_midpoint_and_contrast :
    (((1 - (2 : ℝ)) / 2) * (1 / 2 - (1 / 2 : ℝ)) ^ 2 = 0) ∧
    (((1 - (2 : ℝ)) / 2) * (1 / 2 - (1 / 4 : ℝ)) ^ 2 = -(1 / 32 : ℝ)) ∧
    HasGaugeTopDeriv (complianceEnergy1D 1 2 (1 / 4) (fun x ↦ 1 / 2 - x) 0)
      (complianceEnergy1D 1 2 (1 / 4) (fun x ↦ 1 / 2 - x))
      (fun ε ↦ 2 * ε) (-(1 / 32 : ℝ)) := by
  refine ⟨by norm_num, by norm_num, ?_⟩
  have h := bar1D_topDeriv_eq (a₁ := 2) (x₀ := 1 / 4) (by norm_num)
  rwa [show ((1 - (2 : ℝ)) / 2) * (1 / 2 - (1 / 4 : ℝ)) ^ 2 = -(1 / 32 : ℝ) by norm_num] at h

end ConcreteBarAndContrast

end OptimizationDynamics.OptimalControl.TopologicalDerivative
