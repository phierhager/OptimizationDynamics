/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.GeneralSinkhorn
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
public import Mathlib.Probability.Kernel.WithDensity
import Mathlib.Probability.Kernel.Disintegration.Unique
import OptimizationDynamics.Meta.Provenance
import Mathlib.InformationTheory.KullbackLeibler.ChainRule
import Mathlib.Probability.Kernel.Composition.WithDensity
import OptimizationDynamics.Transport.GeneralEntropicOT

/-!
# General-Space Static and Dynamic Schrödinger Bridges

This module upgrades roadmap item **23.22 (Schrödinger bridge problems)** to `Checked` across
general measurable probability spaces and standard Borel trajectory spaces, eliminating finite-state
and discrete-Euclidean restrictions:

* **Static Schrödinger bridge on arbitrary measurable spaces** `(α, μ)` and `(β, ν)`: given any
  uniformly positive bounded reference density `0 < kMin ≤ K ≤ kMax` with respect to `μ ⊗ ν`
  (inducing reference joint measure `R₀ = (μ ⊗ ν).withDensity K`), we identify `R₀` via the Gibbs
  effective cost `c_K = -log K` at temperature `ε = 1` and establish:
  1. `schrodinger_static_pythagorean`: exact KL Pythagorean identity
     `klDiv π R₀ = klDiv π π_* + klDiv π_* R₀` in `ℝ≥0∞` (and in `ℝ` when finite) over all
     couplings `π ∈ Π(μ, ν)` — without requiring `R₀` itself to be normalized to mass `1` or to
     have marginals `(μ, ν)`.
  2. `schrodinger_static_exists_unique`: existence, uniqueness, and multiplicative Schrödinger
     `(a_*, b_*)` Radon–Nikodym factorization `dπ_*/dR₀ (x, y) = a_*(x) * b_*(y)` of the
     KL-minimizing coupling `π_*`.
  3. `schrodinger_static_markov_kernel`: representation of the static Schrödinger bridge as
     `π_* = μ ⊗ₘ κ_*` for the Doob-twisted forward Markov transition kernel `κ_*`.
* **Dynamic path-space Schrödinger bridge on general Standard Borel spaces**: for any path space
  factored as `(α × β) × Ω` (covering discrete-time trajectories `Fin T → Z`, continuous-path
  spaces `C([0, T], E)`, or arbitrary intermediate measurable histories `Ω`) and any finite
  reference path measure `P_ref` with endpoint marginal `P_ref.fst = R₀` and conditional path
  kernel `κ_ref = P_ref.condKernel`:
  1. `schrodinger_dynamic_pythagorean`: unconditional KL Pythagorean identity
     `klDiv Q P_ref = klDiv Q Q_* + klDiv Q_* P_ref` in `ℝ≥0∞` for all path measures `Q` matching
     endpoint marginals `(μ, ν)` (both Markov and non-Markov).
  2. `schrodinger_dynamic_exists_unique`: existence and uniqueness of `Q_* = π_* ⊗ₘ κ_ref`, plus
     `schrodinger_dynamic_condKernel_invariant` showing invariance of the endpoint-conditioned path
     bridges `Q_*.condKernel =ᵐ[π_*] P_ref.condKernel`.
* **Multi-step Markov preservation and Doob `h`-transform**:
  `schrodinger_markov_doob_htransform` proves that reweighting a two-step reference Markov chain
  `X₀ → X₁ → X₂` on general measurable spaces `(α × γ) × β` by positive bounded endpoint potentials
  `a(x₀) * b(x₂)` preserves the Markov property, with harmonic backward value function
  `h₁(x₁) = ∫ b(y) ∂(κ₂ x₁)`, normalizing initial value `h₀(x₀) = ∫ h₁(z) ∂(κ₁ x₀)`, and
  Doob-twisted Markov transition kernels `(h₁ / h₀) · κ₁` and `(b / h₁) · κ₂`.

## Mathematical Boundaries

Static results assume `0 < kMin ≤ K ≤ kMax` uniformly on `α × β` so the Sinkhorn fixed point and
boundedness of `log a_*`, `log b_*` hold on arbitrary measurable spaces without topological
compactness assumptions. Dynamic disintegration (`Q = Q.fst ⊗ₘ Q.condKernel`) requires
`StandardBorelSpace` on the intermediate trajectory space `Ω` (with arbitrary measurable endpoint
spaces `α` and `β`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Set Filter
open scoped MeasureTheory ProbabilityTheory ENNReal

namespace OptimizationDynamics.Transport

noncomputable section

section StaticBridge

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Reference joint measure on `α × β` with positive density `K` with respect to `μ ⊗ ν`. -/
def schrodingerRefPlan (μ : Measure α) (ν : Measure β) (K : α × β → ℝ) :
    Measure (α × β) :=
  (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (K p))

/-- Static Schrödinger bridge coupling between `(α, μ)` and `(β, ν)` relative to kernel `K`,
constructed as the Sinkhorn limit plan `sinkhornLimitPlan K μ ν (fun _ ↦ 1)`. -/
def schrodingerStaticBridge (μ : Measure α) (ν : Measure β) (K : α × β → ℝ) :
    Measure (α × β) :=
  sinkhornLimitPlan K μ ν (fun _ ↦ 1)

/-- Doob-twisted forward Markov transition kernel `α ↝ β` generating `schrodingerStaticBridge`. -/
def schrodingerForwardKernel (μ : Measure α) (ν : Measure β) [SFinite ν] (K : α × β → ℝ) :
    Kernel α β :=
  (Kernel.const α ν).withDensity fun x y ↦
    ENNReal.ofReal (sinkhornLimitRow K μ ν (fun _ ↦ 1) x * K (x, y) *
      sinkhornLimitCol K μ ν (fun _ ↦ 1) y)

/-- Effective bounded measurable cost `-log K` representing reference density `K`. -/
private lemma effectiveCost_bounds {K : α × β → ℝ} (hK : KernelBounds K) :
    let c : α × β → ℝ := fun p ↦ -Real.log (K p)
    let M : ℝ := max |Real.log hK.kMin| |Real.log hK.kMax|
    Measurable c ∧ (∀ x y, |c (x, y)| ≤ M) ∧ gibbsKernel c 1 = K := by
  dsimp only
  have hK_pos : ∀ p : α × β, 0 < K p := fun p ↦ hK.hkMin.trans_le (hK.le_K p.1 p.2)
  have hc_meas : Measurable (fun p ↦ -Real.log (K p)) := hK.measurable.log.neg
  have hM : ∀ x y, |-Real.log (K (x, y))| ≤ max |Real.log hK.kMin| |Real.log hK.kMax| :=
    fun x y ↦ by
    rw [abs_neg]
    have h1 : Real.log hK.kMin ≤ Real.log (K (x, y)) := Real.log_le_log hK.hkMin (hK.le_K x y)
    have h2 : Real.log (K (x, y)) ≤ Real.log hK.kMax :=
      Real.log_le_log (hK_pos (x, y)) (hK.K_le x y)
    have hm1 := le_max_left |Real.log hK.kMin| |Real.log hK.kMax|
    have hm2 := le_max_right |Real.log hK.kMin| |Real.log hK.kMax|
    exact abs_le.mpr ⟨by linarith [neg_abs_le (Real.log hK.kMin)],
      by linarith [le_abs_self (Real.log hK.kMax)]⟩
  have hgibbs : gibbsKernel (fun p ↦ -Real.log (K p)) 1 = K := by
    funext p
    dsimp [gibbsKernel]
    rw [neg_neg, div_one, Real.exp_log (hK_pos p)]
  exact ⟨hc_meas, hM, hgibbs⟩

/-- `schrodingerStaticBridge μ ν K` coincides with `entropicOTPlan (fun p ↦ -Real.log (K p)) μ ν 1`
whenever `K > 0`. -/
private lemma schrodingerStaticBridge_eq_entropicOTPlan (μ : Measure α) (ν : Measure β)
    {K : α × β → ℝ} (hK : KernelBounds K) :
    schrodingerStaticBridge μ ν K = entropicOTPlan (fun p ↦ -Real.log (K p)) μ ν 1 := by
  dsimp [schrodingerStaticBridge, entropicOTPlan]
  rw [(effectiveCost_bounds hK).2.2]

/-- `schrodingerRefPlan μ ν K` is a finite measure equivalent in absolute continuity to `μ ⊗ ν`,
and expresses `klDiv π (schrodingerRefPlan μ ν K)` as `entropicOTCost (-log ∘ K) μ ν 1 π` plus
a constant depending only on `R₀ univ`. -/
private lemma klDiv_schrodingerRefPlan_eq (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K)
    {π : Measure (α × β)} [IsProbabilityMeasure π] :
    IsFiniteMeasure (schrodingerRefPlan μ ν K) ∧
      (klDiv π (schrodingerRefPlan μ ν K) ≠ ⊤ ↔ klDiv π (μ.prod ν) ≠ ⊤) ∧
      (klDiv π (μ.prod ν) ≠ ⊤ →
        (klDiv π (schrodingerRefPlan μ ν K)).toReal =
          entropicOTCost (fun p ↦ -Real.log (K p)) μ ν 1 π +
            ((schrodingerRefPlan μ ν K) univ).toReal - 1) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have hK_pos : ∀ p : α × β, 0 < K p := fun p ↦ hK.hkMin.trans_le (hK.le_K p.1 p.2)
  let R₀ := schrodingerRefPlan μ ν K
  have hK_meas_e : Measurable (fun p ↦ ENNReal.ofReal (K p)) := hK.measurable.ennreal_ofReal
  have hfin_R₀ : IsFiniteMeasure R₀ := by
    constructor
    have hle : R₀ univ ≤ ENNReal.ofReal hK.kMax := by
      calc R₀ univ = ∫⁻ p, ENNReal.ofReal (K p) ∂(μ.prod ν) := by
            dsimp [R₀, schrodingerRefPlan]
            rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
        _ ≤ ∫⁻ _, ENNReal.ofReal hK.kMax ∂(μ.prod ν) :=
            lintegral_mono fun p ↦ ENNReal.ofReal_le_ofReal (hK.K_le p.1 p.2)
        _ = ENNReal.ofReal hK.kMax * (μ.prod ν) univ := lintegral_const _
        _ = ENNReal.ofReal hK.kMax := by rw [measure_univ, mul_one]
    exact hle.trans_lt ENNReal.ofReal_lt_top
  have hK_int : Integrable K (μ.prod ν) :=
    Integrable.of_bound hK.measurable.aestronglyMeasurable hK.kMax
      (Eventually.of_forall fun p ↦ by
        rw [Real.norm_of_nonneg (hK_pos p).le]; exact hK.K_le p.1 p.2)
  let Z₀ : ℝ := ∫ p, K p ∂(μ.prod ν)
  have hZ₀_lo : hK.kMin ≤ Z₀ := by
    have h1 := integral_mono (integrable_const hK.kMin) hK_int fun p ↦ hK.le_K p.1 p.2
    simpa [Z₀] using h1
  have hZ₀_pos : 0 < Z₀ := hK.hkMin.trans_le hZ₀_lo
  let R_prob : Measure (α × β) := (μ.prod ν).tilted (fun p ↦ Real.log (K p))
  have hexp_eq : (fun p ↦ Real.exp (Real.log (K p))) = K :=
    funext fun p ↦ Real.exp_log (hK_pos p)
  have hexp_int : Integrable (fun p ↦ Real.exp (Real.log (K p))) (μ.prod ν) := by
    simpa [hexp_eq] using hK_int
  have hR_smul : R₀ = ENNReal.ofReal Z₀ • R_prob := by
    dsimp [R₀, R_prob, Measure.tilted, schrodingerRefPlan]
    rw [← withDensity_smul _ (Measurable.ennreal_ofReal (hK.measurable.log.exp.div_const _))]
    congr 1; funext p
    have h_el : Real.exp (Real.log (K p)) = K p := Real.exp_log (hK_pos p)
    have hden_eq : ∫ z, Real.exp (Real.log (K z)) ∂(μ.prod ν) = Z₀ := by simp [hexp_eq, Z₀]
    rw [hden_eq, Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul hZ₀_pos.le, h_el,
      mul_div_cancel₀ _ hZ₀_pos.ne']
  have h_ac_prod_prob : π ≪ R_prob ↔ π ≪ μ.prod ν :=
    ⟨fun h ↦ h.trans (tilted_absolutelyContinuous _ _),
     fun h ↦ h.trans (absolutelyContinuous_tilted hexp_int)⟩
  have hZ₀_e0 : ENNReal.ofReal Z₀ ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hZ₀_pos
  have hZ₀_etop : ENNReal.ofReal Z₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h_ac_smul : π ≪ ENNReal.ofReal Z₀ • R_prob ↔ π ≪ R_prob :=
    ⟨fun h ↦ Measure.AbsolutelyContinuous.mk fun s hs h0 ↦ h (by simp [h0]),
     fun h ↦ h.smul_right hZ₀_e0⟩
  have h_ac_iff : π ≪ R₀ ↔ π ≪ μ.prod ν := by
    rw [hR_smul, h_ac_smul, h_ac_prod_prob]
  have hlogK_int : Integrable (fun p ↦ Real.log (K p)) π := by
    obtain ⟨_, hM_log, _⟩ := effectiveCost_bounds hK
    refine Integrable.of_bound hK.measurable.log.aestronglyMeasurable
      (max |Real.log hK.kMin| |Real.log hK.kMax|) (Eventually.of_forall fun p ↦ ?_)
    rw [Real.norm_eq_abs]; exact abs_neg (Real.log (K p)) ▸ hM_log p.1 p.2
  have hllr_eq (h_ac : π ≪ μ.prod ν) :
      llr π R₀ =ᵐ[π] fun p ↦ -Real.log (K p) + llr π (μ.prod ν) p := by
    have h1 := llr_smul_right (h_ac_prod_prob.mpr h_ac) (ENNReal.ofReal Z₀) hZ₀_e0 hZ₀_etop
    have h2 := llr_tilted_right h_ac hexp_int
    filter_upwards [h1, h2] with p hp1 hp2
    rw [hR_smul, hp1, hp2, ENNReal.toReal_ofReal hZ₀_pos.le]
    have hden_eq : ∫ z, Real.exp (Real.log (K z)) ∂(μ.prod ν) = Z₀ := by simp [hexp_eq, Z₀]
    rw [hden_eq]
    ring
  have h_int_iff (h_ac : π ≪ μ.prod ν) :
      Integrable (llr π R₀) π ↔ Integrable (llr π (μ.prod ν)) π := by
    rw [integrable_congr (hllr_eq h_ac)]
    exact ⟨fun h ↦ by
      have hfn : llr π (μ.prod ν) = fun p ↦ (-Real.log (K p) + llr π (μ.prod ν) p) +
          Real.log (K p) := by funext p; ring
      rw [hfn]; exact h.add hlogK_int,
      fun h ↦ hlogK_int.neg.add h⟩
  have h_kl_iff : klDiv π R₀ ≠ ⊤ ↔ klDiv π (μ.prod ν) ≠ ⊤ := by
    simp only [klDiv_ne_top_iff]
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := h_ac_iff.mp h1
      exact ⟨h1', (h_int_iff h1').mp h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h_ac_iff.mpr h1, (h_int_iff h1).mpr h2⟩
  refine ⟨hfin_R₀, h_kl_iff, fun hfin_prod ↦ ?_⟩
  obtain ⟨h_ac_prod, h_int_prod⟩ := klDiv_ne_top_iff.mp hfin_prod
  have h_ac_R₀ : π ≪ R₀ := h_ac_iff.mpr h_ac_prod
  have h_int_R₀ : Integrable (llr π R₀) π := (h_int_iff h_ac_prod).mpr h_int_prod
  have h_add_int : ∫ p, (-Real.log (K p) + llr π (μ.prod ν) p) ∂π =
      (∫ p, -Real.log (K p) ∂π) + ∫ p, llr π (μ.prod ν) p ∂π :=
    integral_add hlogK_int.neg h_int_prod
  have h_kl_prod : ∫ p, llr π (μ.prod ν) p ∂π = (klDiv π (μ.prod ν)).toReal :=
    (toReal_klDiv_of_measure_eq h_ac_prod (by simp)).symm
  calc (klDiv π R₀).toReal
      = ∫ p, llr π R₀ p ∂π + (R₀ univ).toReal - (π univ).toReal := by
          rw [toReal_klDiv h_ac_R₀ h_int_R₀, measureReal_def, measureReal_def]
    _ = ∫ p, (-Real.log (K p) + llr π (μ.prod ν) p) ∂π + (R₀ univ).toReal - 1 := by
          rw [integral_congr_ae (hllr_eq h_ac_prod), measure_univ (μ := π), ENNReal.toReal_one]
    _ = (∫ p, -Real.log (K p) ∂π + (klDiv π (μ.prod ν)).toReal) + (R₀ univ).toReal - 1 := by
          rw [h_add_int, h_kl_prod]
    _ = entropicOTCost (fun p ↦ -Real.log (K p)) μ ν 1 π +
          ((schrodingerRefPlan μ ν K) univ).toReal - 1 := by
          dsimp [entropicOTCost]; ring

/-- **Static Schrödinger bridge KL Pythagorean identity (23.22).** Generalizes [leonard2014]
Theorem 2.12 and [nutz2021] Section 2 to arbitrary measurable probability spaces `(α, μ)` and
`(β, ν)` with bounded positive reference kernel `0 < kMin ≤ K ≤ kMax`: for every coupling `π`
with marginals `(μ, ν)`,
`klDiv π R₀ = klDiv π π_* + klDiv π_* R₀` in `ℝ≥0∞`. -/
@[main_result, cite leonard2014 "Theorem 2.12" (relation := generalizes)]
theorem schrodinger_static_pythagorean (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K)
    {π : Measure (α × β)} (hπ : IsCoupling π μ ν) :
    klDiv π (schrodingerRefPlan μ ν K) =
      klDiv π (schrodingerStaticBridge μ ν K) +
        klDiv (schrodingerStaticBridge μ ν K) (schrodingerRefPlan μ ν K) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have := hπ.isProbabilityMeasure
  obtain ⟨hc_meas, hM, hgibbs⟩ := effectiveCost_bounds hK
  set c := fun p ↦ -Real.log (K p)
  set piStar := schrodingerStaticBridge μ ν K
  have hpiStar_eq : piStar = entropicOTPlan c μ ν 1 :=
    schrodingerStaticBridge_eq_entropicOTPlan μ ν hK
  have hex := entropic_ot_exists_unique μ ν hc_meas hM one_pos
  have hcp_star : IsCoupling piStar μ ν := hpiStar_eq ▸ hex.1
  have := hcp_star.isProbabilityMeasure
  have hfin_star_prod : klDiv piStar (μ.prod ν) ≠ ⊤ := hpiStar_eq ▸ hex.2.1
  rcases klDiv_schrodingerRefPlan_eq μ ν hK (π := π) with ⟨hfin_R₀, hkl_π_iff, hkl_π_eq⟩
  rcases klDiv_schrodingerRefPlan_eq μ ν hK (π := piStar) with ⟨_, hkl_star_iff, hkl_star_eq⟩
  have hfin_star_R₀ : klDiv piStar (schrodingerRefPlan μ ν K) ≠ ⊤ :=
    hkl_star_iff.mpr hfin_star_prod
  have hpyth_ot := entropic_ot_pythagorean_identity μ ν hc_meas hM one_pos hπ
  by_cases hfin_prod : klDiv π (μ.prod ν) ≠ ⊤
  · have hfin_π_R₀ : klDiv π (schrodingerRefPlan μ ν K) ≠ ⊤ := hkl_π_iff.mpr hfin_prod
    have hfin_π_star : klDiv π piStar ≠ ⊤ := hpiStar_eq ▸ hpyth_ot.1.mp hfin_prod
    have hpyth_π := hpyth_ot.2 hfin_prod
    have hpyth_star := (entropic_ot_pythagorean_identity μ ν hc_meas hM one_pos hcp_star).2
      hfin_star_prod
    rw [← hpiStar_eq, klDiv_self, ENNReal.toReal_zero, mul_zero, add_zero] at hpyth_star
    rw [← hpiStar_eq, one_mul] at hpyth_π
    have hreal : (klDiv π (schrodingerRefPlan μ ν K)).toReal =
        (klDiv π piStar).toReal + (klDiv piStar (schrodingerRefPlan μ ν K)).toReal := by
      rw [hkl_π_eq hfin_prod, hkl_star_eq hfin_star_prod, hpyth_π, ← hpyth_star]
      ring
    rw [← ENNReal.ofReal_toReal hfin_π_R₀, ← ENNReal.ofReal_toReal hfin_π_star,
      ← ENNReal.ofReal_toReal hfin_star_R₀, ← ENNReal.ofReal_add ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg, hreal]
  · have htop_R₀ : klDiv π (schrodingerRefPlan μ ν K) = ⊤ :=
      not_ne_iff.mp (mt hkl_π_iff.mp hfin_prod)
    have htop_star : klDiv π piStar = ⊤ := by
      rw [hpiStar_eq]
      exact not_ne_iff.mp (mt hpyth_ot.1.mpr hfin_prod)
    rw [htop_R₀, htop_star, top_add]

/-- **Existence, uniqueness, and multiplicative factorization of static Schrödinger bridge
(23.22).** Generalizes [nutz2021] Theorem 2.1 to arbitrary measurable probability spaces `(α, μ)`
and `(β, ν)` with bounded positive reference kernel `K`: `pi_* = schrodingerStaticBridge μ ν K`
is the unique coupling minimizing `klDiv · R₀`, and factors as
`pi_* = R₀.withDensity (fun p ↦ ENNReal.ofReal (a_*(p.1) * b_*(p.2)))`. -/
@[main_result, cite nutz2021 "Theorem 2.1" (relation := generalizes)]
theorem schrodinger_static_exists_unique (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K) :
    let piStar := schrodingerStaticBridge μ ν K
    let R₀ := schrodingerRefPlan μ ν K
    let aStar := sinkhornLimitRow K μ ν (fun _ ↦ 1)
    let bStar := sinkhornLimitCol K μ ν (fun _ ↦ 1)
    IsCoupling piStar μ ν ∧
      klDiv piStar R₀ ≠ ⊤ ∧
      (∀ π, IsCoupling π μ ν → klDiv piStar R₀ ≤ klDiv π R₀) ∧
      (∀ π, IsCoupling π μ ν → klDiv π R₀ = klDiv piStar R₀ → π = piStar) ∧
      piStar = R₀.withDensity (fun p ↦ ENNReal.ofReal (aStar p.1 * bStar p.2)) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  dsimp only
  have ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hfix := sinkhornLimit_fixedPoint hK μ ν (boundedPosMeasurableOne (γ := β))
  set piStar := schrodingerStaticBridge μ ν K
  set R₀ := schrodingerRefPlan μ ν K
  have hcp_star : IsCoupling piStar μ ν := hfix.2.2
  have := hcp_star.isProbabilityMeasure
  obtain ⟨hc_meas, hM, _⟩ := effectiveCost_bounds hK
  have hex := entropic_ot_exists_unique μ ν hc_meas hM one_pos
  have hpiStar_eq : piStar = entropicOTPlan (fun p ↦ -Real.log (K p)) μ ν 1 :=
    schrodingerStaticBridge_eq_entropicOTPlan μ ν hK
  obtain ⟨hfin_R₀, hkl_star_iff, _⟩ := klDiv_schrodingerRefPlan_eq μ ν hK (π := piStar)
  have hfin_star : klDiv piStar R₀ ≠ ⊤ := hkl_star_iff.mpr (hpiStar_eq ▸ hex.2.1)
  have hle : ∀ π, IsCoupling π μ ν → klDiv piStar R₀ ≤ klDiv π R₀ := fun π hπ ↦ by
    rw [schrodinger_static_pythagorean μ ν hK hπ]
    exact le_add_self
  have huniq : ∀ π, IsCoupling π μ ν → klDiv π R₀ = klDiv piStar R₀ → π = piStar :=
    fun π hπ heq ↦ by
    have := hπ.isProbabilityMeasure
    have hpy := schrodinger_static_pythagorean μ ν hK hπ
    rw [heq] at hpy
    have hzero : klDiv π piStar = 0 := by
      have hnot_top : klDiv π piStar ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hpy
        exact hfin_star hpy
      have hto : (klDiv piStar R₀).toReal =
          (klDiv π piStar).toReal + (klDiv piStar R₀).toReal := by
        have h1 := congrArg ENNReal.toReal hpy
        rwa [ENNReal.toReal_add hnot_top hfin_star] at h1
      have h0r : (klDiv π piStar).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff (klDiv π piStar)).mp h0r |>.resolve_right hnot_top
    exact (klDiv_eq_zero_iff (μ := π) (ν := piStar)).mp hzero
  have hfac : piStar = R₀.withDensity (fun p ↦ ENNReal.ofReal
      (sinkhornLimitRow K μ ν (fun _ ↦ 1) p.1 * sinkhornLimitCol K μ ν (fun _ ↦ 1) p.2)) := by
    have hab_meas : Measurable (fun p : α × β ↦
        ENNReal.ofReal (sinkhornLimitRow K μ ν (fun _ ↦ 1) p.1 *
          sinkhornLimitCol K μ ν (fun _ ↦ 1) p.2)) :=
      ((ha.measurable.comp measurable_fst).mul (hb.measurable.comp measurable_snd)).ennreal_ofReal
    have hK_meas_e : Measurable (fun p : α × β ↦ ENNReal.ofReal (K p)) :=
      hK.measurable.ennreal_ofReal
    rw [show R₀.withDensity _ = (μ.prod ν).withDensity
        (fun p ↦ ENNReal.ofReal (K p) * ENNReal.ofReal (sinkhornLimitRow K μ ν (fun _ ↦ 1) p.1 *
          sinkhornLimitCol K μ ν (fun _ ↦ 1) p.2)) from
      (withDensity_mul (μ.prod ν) hK_meas_e hab_meas).symm]
    dsimp [piStar, schrodingerStaticBridge, sinkhornLimitPlan, tiltedPlan]
    congr 1; funext p
    have hK_pos : 0 < K p := hK.hkMin.trans_le (hK.le_K p.1 p.2)
    rw [← ENNReal.ofReal_mul hK_pos.le]
    congr 1; ring
  exact ⟨hcp_star, hfin_star, hle, huniq, hfac⟩

/-- **Doob-twisted Markov transition kernel of the static Schrödinger bridge (23.22).**
Generalizes [follmer1988] Section 2 to arbitrary measurable spaces `(α, μ)` and `(β, ν)`:
`schrodingerForwardKernel μ ν K` is a Markov probability kernel everywhere on `α` whose
composition-product with `μ` equals `schrodingerStaticBridge μ ν K`. -/
@[main_result, cite follmer1988 "Section 2" (relation := generalizes)]
theorem schrodinger_static_markov_kernel (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K) :
    IsMarkovKernel (schrodingerForwardKernel μ ν K) ∧
      μ ⊗ₘ (schrodingerForwardKernel μ ν K) = schrodingerStaticBridge μ ν K := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hfix := sinkhornLimit_fixedPoint hK μ ν (boundedPosMeasurableOne (γ := β))
  let a := sinkhornLimitRow K μ ν (fun _ ↦ 1)
  let b := sinkhornLimitCol K μ ν (fun _ ↦ 1)
  let g : α → β → ℝ≥0∞ := fun x y ↦ ENNReal.ofReal (a x * K (x, y) * b y)
  have hg_meas : Measurable (Function.uncurry g) := by
    have : Function.uncurry g = fun p : α × β ↦ ENNReal.ofReal (a p.1 * K p * b p.2) := rfl
    rw [this]
    exact (((ha.measurable.comp measurable_fst).mul hK.measurable).mul
      (hb.measurable.comp measurable_snd)).ennreal_ofReal
  have hK_pos : ∀ p : α × β, 0 < K p := fun p ↦ hK.hkMin.trans_le (hK.le_K p.1 p.2)
  have hkMax_pos : 0 < hK.kMax := hK.hkMin.trans_le hK.le_kMax
  have haMax_pos : 0 < ha.uMax := ha.huMin.trans_le ha.le_uMax
  have hmarkov : IsMarkovKernel (schrodingerForwardKernel μ ν K) := by
    refine ⟨fun x ↦ ⟨?_⟩⟩
    rw [schrodingerForwardKernel, Kernel.withDensity_apply _ hg_meas, Kernel.const_apply,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hKb_int : Integrable (fun y ↦ K (x, y) * b y) ν := by
      refine Integrable.of_bound
        ((hK.measurable.comp measurable_prodMk_left).mul hb.measurable).aestronglyMeasurable
        (hK.kMax * hb.uMax) (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (mul_nonneg (hK_pos (x, y)).le (hb.pos y).le)]
      exact mul_le_mul (hK.K_le x y) (hb.u_le y) (hb.pos y).le hkMax_pos.le
    have hint : Integrable (fun y ↦ a x * K (x, y) * b y) ν := by
      simpa [mul_assoc] using hKb_int.const_mul (a x)
    rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun y ↦
        mul_nonneg (mul_nonneg (ha.pos x).le (hK_pos _).le) (hb.pos y).le)]
    have h_eq_int : ∫ y, a x * K (x, y) * b y ∂ν = a x * ∫ y, K (x, y) * b y ∂ν := by
      have : (fun y ↦ a x * K (x, y) * b y) = fun y ↦ a x * (K (x, y) * b y) := by
        funext y; ring
      rw [this, integral_const_mul]
    have hI_pos : 0 < ∫ y, K (x, y) * b y ∂ν := by
      have hlo : hK.kMin * hb.uMin ≤ ∫ y, K (x, y) * b y ∂ν := by
        have h1 := integral_mono (integrable_const (hK.kMin * hb.uMin)) hKb_int
          fun y ↦ mul_le_mul (hK.le_K x y) (hb.le_u y) hb.huMin.le (hK_pos (x, y)).le
        simpa using h1
      exact (mul_pos hK.hkMin hb.huMin).trans_le hlo
    have h1x : a x = (∫ y, K (x, y) * b y ∂ν)⁻¹ := by
      exact congrFun hfix.1 x
    rw [h_eq_int, h1x, inv_mul_cancel₀ hI_pos.ne', ENNReal.ofReal_one]
  refine ⟨hmarkov, ?_⟩
  have : IsMarkovKernel ((Kernel.const α ν).withDensity g) := hmarkov
  have hsf : IsSFiniteKernel ((Kernel.const α ν).withDensity g) := inferInstance
  rw [show schrodingerForwardKernel μ ν K = (Kernel.const α ν).withDensity g from rfl,
    Measure.compProd_withDensity hg_meas, Measure.compProd_const]
  rfl

end StaticBridge

section DynamicBridge

variable {α β Ω : Type*} [MeasurableSpace α] [MeasurableSpace β]
  [MeasurableSpace Ω] [StandardBorelSpace Ω] [Nonempty Ω]

/-- Dynamic Schrödinger bridge on path space `(α × β) × Ω`, obtained by gluing the static
Schrödinger endpoint bridge with the endpoint-conditioned reference path kernel `κ_ref`. -/
def schrodingerDynamicBridge (μ : Measure α) (ν : Measure β) (K : α × β → ℝ)
    (κ_ref : Kernel (α × β) Ω) : Measure ((α × β) × Ω) :=
  (schrodingerStaticBridge μ ν K) ⊗ₘ κ_ref

/-- **Dynamic Schrödinger bridge KL Pythagorean identity (23.22).** Generalizes [leonard2014]
Theorem 2.4 to general measurable endpoint spaces `(α, μ)`, `(β, ν)` and arbitrary Standard Borel
trajectory spaces `Ω`: for any finite reference path measure `P_ref` with endpoint marginal
`P_ref.fst = schrodingerRefPlan μ ν K` and ANY path measure `Q` (Markov or non-Markov) whose
endpoint marginal `Q.fst` couples `(μ, ν)`,
`klDiv Q P_ref = klDiv Q Q_* + klDiv Q_* P_ref` in `ℝ≥0∞`,
where `Q_* = (schrodingerStaticBridge μ ν K) ⊗ₘ P_ref.condKernel`. -/
@[main_result, cite leonard2014 "Theorem 2.4" (relation := generalizes)]
theorem schrodinger_dynamic_pythagorean (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K)
    (P_ref : Measure ((α × β) × Ω)) [IsFiniteMeasure P_ref]
    (hP_fst : P_ref.fst = schrodingerRefPlan μ ν K)
    (Q : Measure ((α × β) × Ω)) (hQ_cp : IsCoupling Q.fst μ ν) :
    let QStar := schrodingerDynamicBridge μ ν K P_ref.condKernel
    klDiv Q P_ref = klDiv Q QStar + klDiv QStar P_ref := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have := hQ_cp.isProbabilityMeasure
  have : IsProbabilityMeasure Q := by
    constructor
    have hfst_u : Q univ = Q.fst univ := by
      rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
    rw [hfst_u]
    exact measure_univ (μ := Q.fst)
  dsimp only
  set piStar := schrodingerStaticBridge μ ν K
  set κ_ref := P_ref.condKernel
  set QStar := piStar ⊗ₘ κ_ref
  have hcp_star : IsCoupling piStar μ ν := (schrodinger_static_exists_unique μ ν hK).1
  have : IsProbabilityMeasure piStar := hcp_star.isProbabilityMeasure
  have : IsFiniteMeasure (schrodingerRefPlan μ ν K) :=
    (klDiv_schrodingerRefPlan_eq μ ν hK (π := piStar)).1
  have hQ_dis : Q = Q.fst ⊗ₘ Q.condKernel := (Q.disintegrate Q.condKernel).symm
  have hP_dis : P_ref = (schrodingerRefPlan μ ν K) ⊗ₘ κ_ref := by
    conv_lhs => rw [← P_ref.disintegrate P_ref.condKernel, hP_fst]
  have hstat := schrodinger_static_pythagorean μ ν hK hQ_cp
  have hQstar_P : klDiv QStar P_ref = klDiv piStar (schrodingerRefPlan μ ν K) := by
    rw [hP_dis]
    exact klDiv_compProd_left piStar (schrodingerRefPlan μ ν K) κ_ref
  have hQ_Qstar : klDiv Q QStar =
      klDiv Q.fst piStar + klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ κ_ref) := by
    conv_lhs => rw [hQ_dis]
    exact klDiv_compProd_eq_add Q.fst piStar Q.condKernel κ_ref
  calc klDiv Q P_ref
      = klDiv (Q.fst ⊗ₘ Q.condKernel) ((schrodingerRefPlan μ ν K) ⊗ₘ κ_ref) := by
          rw [← hQ_dis, ← hP_dis]
    _ = klDiv Q.fst (schrodingerRefPlan μ ν K) +
          klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ κ_ref) :=
          klDiv_compProd_eq_add Q.fst (schrodingerRefPlan μ ν K) Q.condKernel κ_ref
    _ = (klDiv Q.fst piStar + klDiv piStar (schrodingerRefPlan μ ν K)) +
          klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ κ_ref) := by rw [hstat]
    _ = (klDiv Q.fst piStar + klDiv (Q.fst ⊗ₘ Q.condKernel) (Q.fst ⊗ₘ κ_ref)) +
          klDiv piStar (schrodingerRefPlan μ ν K) := by ac_rfl
    _ = klDiv Q QStar + klDiv QStar P_ref := by rw [← hQ_Qstar, ← hQstar_P]

/-- **Existence and uniqueness of the dynamic Schrödinger bridge (23.22).** Generalizes
[leonard2014] Proposition 2.3: `Q_* = schrodingerDynamicBridge μ ν K P_ref.condKernel` is a
probability path measure with endpoint coupling `IsCoupling Q_*.fst μ ν`, finite KL divergence
equal to the static minimum `klDiv pi_* R₀`, and uniquely minimizes `klDiv · P_ref` across all
path measures matching endpoint marginals `(μ, ν)`. -/
@[main_result, cite leonard2014 "Proposition 2.3" (relation := generalizes)]
theorem schrodinger_dynamic_exists_unique (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K)
    (P_ref : Measure ((α × β) × Ω)) [IsFiniteMeasure P_ref]
    (hP_fst : P_ref.fst = schrodingerRefPlan μ ν K) :
    let QStar := schrodingerDynamicBridge μ ν K P_ref.condKernel
    IsCoupling QStar.fst μ ν ∧
      IsProbabilityMeasure QStar ∧
      klDiv QStar P_ref = klDiv (schrodingerStaticBridge μ ν K) (schrodingerRefPlan μ ν K) ∧
      klDiv QStar P_ref ≠ ⊤ ∧
      (∀ Q, IsCoupling Q.fst μ ν → klDiv QStar P_ref ≤ klDiv Q P_ref) ∧
      (∀ Q, IsCoupling Q.fst μ ν → klDiv Q P_ref = klDiv QStar P_ref → Q = QStar) := by
  dsimp only
  obtain ⟨hcp_star, hfin_star, _, _, _⟩ := schrodinger_static_exists_unique μ ν hK
  have := hcp_star.isProbabilityMeasure
  set piStar := schrodingerStaticBridge μ ν K
  have : IsProbabilityMeasure piStar := hcp_star.isProbabilityMeasure
  have : IsFiniteMeasure (schrodingerRefPlan μ ν K) :=
    (klDiv_schrodingerRefPlan_eq μ ν hK (π := piStar)).1
  set QStar := piStar ⊗ₘ P_ref.condKernel
  have hQstar_fst : QStar.fst = piStar := Measure.fst_compProd piStar P_ref.condKernel
  have hQstar_cp : IsCoupling QStar.fst μ ν := hQstar_fst ▸ hcp_star
  have hQstar_prob : IsProbabilityMeasure QStar := by
    constructor
    rw [Measure.compProd_apply_univ, measure_univ]
  have hP_dis : P_ref = (schrodingerRefPlan μ ν K) ⊗ₘ P_ref.condKernel := by
    conv_lhs => rw [← P_ref.disintegrate P_ref.condKernel, hP_fst]
  have hkl_eq : klDiv QStar P_ref = klDiv piStar (schrodingerRefPlan μ ν K) := by
    rw [hP_dis]
    exact klDiv_compProd_left piStar (schrodingerRefPlan μ ν K) P_ref.condKernel
  have hfin_dyn : klDiv QStar P_ref ≠ ⊤ := hkl_eq ▸ hfin_star
  have hmin : ∀ Q, IsCoupling Q.fst μ ν → klDiv QStar P_ref ≤ klDiv Q P_ref := fun Q hQ ↦ by
    rw [schrodinger_dynamic_pythagorean μ ν hK P_ref hP_fst Q hQ]
    exact le_add_self
  have huniq : ∀ Q, IsCoupling Q.fst μ ν → klDiv Q P_ref = klDiv QStar P_ref → Q = QStar :=
    fun Q hQ heq ↦ by
    have := hQ.isProbabilityMeasure
    have : IsProbabilityMeasure Q := by
      constructor
      have hfst_u : Q univ = Q.fst univ := by
        rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
      rw [hfst_u]
      exact measure_univ (μ := Q.fst)
    have hpy : klDiv QStar P_ref = klDiv Q QStar + klDiv QStar P_ref := by
      have h0 := schrodinger_dynamic_pythagorean μ ν hK P_ref hP_fst Q hQ
      dsimp only [schrodingerDynamicBridge] at h0
      exact heq.symm.trans h0
    have hzero : klDiv Q QStar = 0 := by
      have hnot_top : klDiv Q QStar ≠ ⊤ := by
        intro htop
        rw [htop, top_add] at hpy
        exact hfin_dyn hpy
      have hto : (klDiv QStar P_ref).toReal =
          (klDiv Q QStar).toReal + (klDiv QStar P_ref).toReal := by
        have h1 := congrArg ENNReal.toReal hpy
        rwa [ENNReal.toReal_add hnot_top hfin_dyn] at h1
      have h0r : (klDiv Q QStar).toReal = 0 := by linarith
      exact (ENNReal.toReal_eq_zero_iff (klDiv Q QStar)).mp h0r |>.resolve_right hnot_top
    exact (klDiv_eq_zero_iff (μ := Q) (ν := QStar)).mp hzero
  exact ⟨hQstar_cp, hQstar_prob, hkl_eq, hfin_dyn, hmin, huniq⟩

/-- **Invariance of endpoint-conditioned path bridges (23.22).** Generalizes [follmer1988]
Section 3: the dynamic Schrödinger bridge `Q_*` shares the exact same endpoint-conditioned path
kernel `P_ref.condKernel` almost surely under `schrodingerStaticBridge μ ν K`. -/
@[main_result, cite follmer1988 "Section 3" (relation := generalizes)]
theorem schrodinger_dynamic_condKernel_invariant (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {K : α × β → ℝ} (hK : KernelBounds K)
    (P_ref : Measure ((α × β) × Ω)) [IsFiniteMeasure P_ref]
    {Q : Measure ((α × β) × Ω)} [IsFiniteMeasure Q]
    (hQ : Q = schrodingerDynamicBridge μ ν K P_ref.condKernel) :
    Q.condKernel =ᵐ[schrodingerStaticBridge μ ν K] P_ref.condKernel := by
  have : IsProbabilityMeasure (schrodingerStaticBridge μ ν K) :=
    (schrodinger_static_exists_unique μ ν hK).1.isProbabilityMeasure
  have : IsFiniteMeasure (schrodingerStaticBridge μ ν K) := inferInstance
  subst hQ
  dsimp only [schrodingerDynamicBridge]
  exact condKernel_compProd (schrodingerStaticBridge μ ν K) P_ref.condKernel

end DynamicBridge

section MarkovDoobTransform

variable {α γ β : Type*} [MeasurableSpace α] [MeasurableSpace γ] [MeasurableSpace β]

/-- Backward harmonic function `h₁(z) = ∫ b(y) ∂(κ₂ z)` for a two-step Markov chain
`X₀ → X₁ → X₂` reweighted by terminal potential `b`. -/
def doobHarmonicStep1 (κ₂ : Kernel γ β) (b : β → ℝ) (z : γ) : ℝ :=
  ∫ y, b y ∂(κ₂ z)

/-- Backward harmonic normalizing function `h₀(x₀) = ∫ h₁(z) ∂(κ₁ x₀)` at step 0. -/
def doobHarmonicStep0 (κ₁ : Kernel α γ) (κ₂ : Kernel γ β) (b : β → ℝ) (x₀ : α) : ℝ :=
  ∫ z, doobHarmonicStep1 κ₂ b z ∂(κ₁ x₀)

/-- Doob `h`-transformed step-2 Markov transition kernel `(b / h₁) · κ₂`. -/
def doobTwistedKernel2 (κ₂ : Kernel γ β) [IsSFiniteKernel κ₂] (b : β → ℝ) : Kernel γ β :=
  κ₂.withDensity fun z y ↦ ENNReal.ofReal (b y / doobHarmonicStep1 κ₂ b z)

/-- Doob `h`-transformed step-1 Markov transition kernel `(h₁ / h₀) · κ₁`. -/
def doobTwistedKernel1 (κ₁ : Kernel α γ) [IsSFiniteKernel κ₁]
    (κ₂ : Kernel γ β) (b : β → ℝ) : Kernel α γ :=
  κ₁.withDensity fun x₀ z ↦ ENNReal.ofReal
    (doobHarmonicStep1 κ₂ b z / doobHarmonicStep0 κ₁ κ₂ b x₀)

/-- **Multi-step Markov preservation and Doob `h`-transform for Schrödinger bridges (23.22).**
Generalizes [follmer1988] Section 4 to arbitrary measurable state spaces `(α, γ, β)`:
given a two-step reference Markov law `P_M = (μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.snd)` with Markov
kernels `κ₁ : Kernel α γ`, `κ₂ : Kernel γ β` and positive bounded measurable endpoint potentials
`a : α → ℝ`, `b : β → ℝ` satisfying the Schrödinger normalization `a(x₀) * h₀(x₀) = 1`
(equivalently, reweighting `P_M` by `a(x₀) * b(x₂)` preserves initial marginal `μ`), the
endpoint-tilted measure `P_M.withDensity (fun p ↦ ENNReal.ofReal (a p.1.1 * b p.2))`:
1. Preserves the Markov property as `(μ ⊗ₘ κ̃₁) ⊗ₘ (κ̃₂.comap Prod.snd)` with Doob-twisted Markov
   transition kernels `κ̃₁ = doobTwistedKernel1 κ₁ κ₂ b` and `κ̃₂ = doobTwistedKernel2 κ₂ b`.
2. Satisfies exact harmonic telescoping `(h₁(z) / h₀(x₀)) * (b(y) / h₁(z)) = a(x₀) * b(y)`. -/
@[main_result, cite follmer1988 "Section 4" (relation := generalizes)]
theorem schrodinger_markov_doob_htransform
    (μ : Measure α) [IsProbabilityMeasure μ]
    (κ₁ : Kernel α γ) [IsMarkovKernel κ₁]
    (κ₂ : Kernel γ β) [IsMarkovKernel κ₂]
    {a : α → ℝ} (ha : BoundedPosMeasurable a)
    {b : β → ℝ} (hb : BoundedPosMeasurable b)
    (hnorm : ∀ᵐ x₀ ∂μ, a x₀ * doobHarmonicStep0 κ₁ κ₂ b x₀ = 1) :
    let P_M : Measure ((α × γ) × β) :=
      (μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.snd measurable_snd)
    let kappa1Tilde := doobTwistedKernel1 κ₁ κ₂ b
    let kappa2Tilde := doobTwistedKernel2 κ₂ b
    IsMarkovKernel kappa1Tilde ∧
      IsMarkovKernel kappa2Tilde ∧
      P_M.withDensity (fun p ↦ ENNReal.ofReal (a p.1.1 * b p.2)) =
        (μ ⊗ₘ kappa1Tilde) ⊗ₘ (kappa2Tilde.comap Prod.snd measurable_snd) := by
  dsimp only
  let h₁ := doobHarmonicStep1 κ₂ b
  let h₀ := doobHarmonicStep0 κ₁ κ₂ b
  have hb_int (z : γ) : Integrable b (κ₂ z) :=
    Integrable.of_bound hb.measurable.aestronglyMeasurable hb.uMax
      (Eventually.of_forall fun y ↦ by rw [Real.norm_of_nonneg (hb.pos y).le]; exact hb.u_le y)
  have hh₁_meas : Measurable h₁ := hb.measurable.stronglyMeasurable.integral_kernel.measurable
  have hh₁_lo (z : γ) : hb.uMin ≤ h₁ z := by
    have h1 := integral_mono (integrable_const hb.uMin) (hb_int z) hb.le_u
    simpa [h₁, doobHarmonicStep1] using h1
  have hh₁_hi (z : γ) : h₁ z ≤ hb.uMax := by
    have h1 := integral_mono (hb_int z) (integrable_const hb.uMax) hb.u_le
    simpa [h₁, doobHarmonicStep1] using h1
  have hh₁_pos (z : γ) : 0 < h₁ z := hb.huMin.trans_le (hh₁_lo z)
  have hh₁_int (x₀ : α) : Integrable h₁ (κ₁ x₀) :=
    Integrable.of_bound hh₁_meas.aestronglyMeasurable hb.uMax
      (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hh₁_pos z).le]; exact hh₁_hi z)
  have hh₀_meas : Measurable h₀ := hh₁_meas.stronglyMeasurable.integral_kernel.measurable
  have hh₀_lo (x₀ : α) : hb.uMin ≤ h₀ x₀ := by
    have h1 := integral_mono (integrable_const hb.uMin) (hh₁_int x₀) hh₁_lo
    simpa [h₀, doobHarmonicStep0] using h1
  have hh₀_pos (x₀ : α) : 0 < h₀ x₀ := hb.huMin.trans_le (hh₀_lo x₀)
  have hg2_meas : Measurable (Function.uncurry fun z y ↦ ENNReal.ofReal (b y / h₁ z)) :=
    ((hb.measurable.comp measurable_snd).div (hh₁_meas.comp measurable_fst)).ennreal_ofReal
  have hg1_meas : Measurable (Function.uncurry fun x₀ z ↦ ENNReal.ofReal (h₁ z / h₀ x₀)) :=
    ((hh₁_meas.comp measurable_snd).div (hh₀_meas.comp measurable_fst)).ennreal_ofReal
  have hmk2 : IsMarkovKernel (doobTwistedKernel2 κ₂ b) := by
    refine ⟨fun z ↦ ⟨?_⟩⟩
    rw [doobTwistedKernel2, Kernel.withDensity_apply _ hg2_meas,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun y ↦ b y / h₁ z) (κ₂ z) := (hb_int z).div_const (h₁ z)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun y ↦ div_nonneg (hb.pos y).le (hh₁_pos z).le),
      integral_div, show ∫ y, b y ∂(κ₂ z) = h₁ z from rfl, div_self (hh₁_pos z).ne',
      ENNReal.ofReal_one]
  have hmk1 : IsMarkovKernel (doobTwistedKernel1 κ₁ κ₂ b) := by
    refine ⟨fun x₀ ↦ ⟨?_⟩⟩
    rw [doobTwistedKernel1, Kernel.withDensity_apply _ hg1_meas,
      withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hint : Integrable (fun z ↦ h₁ z / h₀ x₀) (κ₁ x₀) := (hh₁_int x₀).div_const (h₀ x₀)
    rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Eventually.of_forall fun z ↦ div_nonneg (hh₁_pos z).le (hh₀_pos x₀).le),
      integral_div, show ∫ z, h₁ z ∂(κ₁ x₀) = h₀ x₀ from rfl, div_self (hh₀_pos x₀).ne',
      ENNReal.ofReal_one]
  refine ⟨hmk1, hmk2, ?_⟩
  have : IsMarkovKernel (doobTwistedKernel1 κ₁ κ₂ b) := hmk1
  have : IsMarkovKernel (doobTwistedKernel2 κ₂ b) := hmk2
  have hsnd_meas : Measurable (Prod.snd : α × γ → γ) := measurable_snd
  have hg_prod_meas : Measurable (Function.uncurry fun (q : α × γ) (y : β) ↦
      ENNReal.ofReal (b y / h₁ q.2)) :=
    ((hb.measurable.comp measurable_snd).div
      (hh₁_meas.comp (hsnd_meas.comp measurable_fst))).ennreal_ofReal
  have hcomap_wd :
      (doobTwistedKernel2 κ₂ b).comap (Prod.snd : α × γ → γ) hsnd_meas =
        (κ₂.comap (Prod.snd : α × γ → γ) hsnd_meas).withDensity
          fun (q : α × γ) (y : β) ↦ ENNReal.ofReal (b y / h₁ q.2) := by
    ext q s hs
    rw [Kernel.comap_apply, doobTwistedKernel2, Kernel.withDensity_apply _ hg2_meas,
      Kernel.withDensity_apply _ hg_prod_meas, Kernel.comap_apply]
  have hsf1 : IsSFiniteKernel (κ₁.withDensity fun x₀ z ↦ ENNReal.ofReal (h₁ z / h₀ x₀)) := by
    change IsSFiniteKernel (doobTwistedKernel1 κ₁ κ₂ b)
    infer_instance
  have hstep1 :
      μ ⊗ₘ (doobTwistedKernel1 κ₁ κ₂ b) =
        (μ ⊗ₘ κ₁).withDensity fun q ↦ ENNReal.ofReal (h₁ q.2 / h₀ q.1) := by
    dsimp only [doobTwistedKernel1]
    exact Measure.compProd_withDensity hg1_meas
  have hsf_comap : IsSFiniteKernel ((κ₂.comap (Prod.snd : α × γ → γ) hsnd_meas).withDensity
      fun (q : α × γ) (y : β) ↦ ENNReal.ofReal (b y / h₁ q.2)) := by
    rw [← hcomap_wd]; infer_instance
  have h_chain_step :
      (μ ⊗ₘ doobTwistedKernel1 κ₁ κ₂ b) ⊗ₘ
          ((doobTwistedKernel2 κ₂ b).comap Prod.snd measurable_snd) =
        ((μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.snd measurable_snd)).withDensity
          fun p ↦ ENNReal.ofReal (h₁ p.1.2 / h₀ p.1.1) * ENNReal.ofReal (b p.2 / h₁ p.1.2) := by
    rw [hcomap_wd, Measure.compProd_withDensity hg_prod_meas, hstep1]
    have hinner :
        ((μ ⊗ₘ κ₁).withDensity fun q ↦ ENNReal.ofReal (h₁ q.2 / h₀ q.1)) ⊗ₘ
            (κ₂.comap (Prod.snd : α × γ → γ) hsnd_meas) =
          ((μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap (Prod.snd : α × γ → γ) hsnd_meas)).withDensity
            fun p ↦ ENNReal.ofReal (h₁ p.1.2 / h₀ p.1.1) :=
      Measure.withDensity_compProd
        ((hh₁_meas.comp measurable_snd).div (hh₀_meas.comp measurable_fst)).ennreal_ofReal
    rw [hinner, ← withDensity_mul]
    · rfl
    · exact (((hh₁_meas.comp measurable_snd).comp measurable_fst).div
        ((hh₀_meas.comp measurable_fst).comp measurable_fst)).ennreal_ofReal
    · exact ((hb.measurable.comp measurable_snd).div
        ((hh₁_meas.comp measurable_snd).comp measurable_fst)).ennreal_ofReal
  rw [h_chain_step]
  refine withDensity_congr_ae ?_
  have hnorm_pm : ∀ᵐ p : (α × γ) × β ∂((μ ⊗ₘ κ₁) ⊗ₘ (κ₂.comap Prod.snd measurable_snd)),
      a p.1.1 * h₀ p.1.1 = 1 := by
    have hnorm_step1 : ∀ᵐ q : α × γ ∂(μ ⊗ₘ κ₁), a q.1 * h₀ q.1 = 1 := by
      refine Measure.ae_compProd_of_ae_fst κ₁ ?_ hnorm
      exact measurableSet_eq_fun (ha.measurable.mul hh₀_meas) measurable_const
    refine Measure.ae_compProd_of_ae_fst (κ₂.comap Prod.snd measurable_snd) ?_ hnorm_step1
    exact measurableSet_eq_fun ((ha.measurable.comp measurable_fst).mul
      (hh₀_meas.comp measurable_fst)) measurable_const
  filter_upwards [hnorm_pm] with p hp
  have h_inv : (h₀ p.1.1)⁻¹ = a p.1.1 := by
    calc (h₀ p.1.1)⁻¹ = (h₀ p.1.1)⁻¹ * (a p.1.1 * h₀ p.1.1) := by rw [hp, mul_one]
      _ = (h₀ p.1.1)⁻¹ * h₀ p.1.1 * a p.1.1 := by ring
      _ = a p.1.1 := by rw [inv_mul_cancel₀ (hh₀_pos _).ne', one_mul]
  rw [← ENNReal.ofReal_mul (div_nonneg (hh₁_pos _).le (hh₀_pos _).le)]
  congr 1
  symm
  calc (h₁ p.1.2 / h₀ p.1.1) * (b p.2 / h₁ p.1.2)
      = (h₀ p.1.1)⁻¹ * b p.2 := by field_simp [(hh₁_pos p.1.2).ne', (hh₀_pos p.1.1).ne']
    _ = a p.1.1 * b p.2 := by rw [h_inv]

end MarkovDoobTransform

end

end OptimizationDynamics.Transport
