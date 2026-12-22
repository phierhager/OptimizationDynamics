/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.InformationTheory.KullbackLeibler.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OptimizationDynamics.Meta.Provenance
public import Mathlib.MeasureTheory.Integral.Prod -- shake: keep

/-!
# General Measure-Space Sinkhorn Convergence (23.07)

Alternating Sinkhorn–Knopp scaling on arbitrary measurable probability spaces `(α, μ)` and
`(β, ν)` with a measurable kernel `K : α × β → ℝ` uniformly bounded away from zero and infinity
(`0 < kMin ≤ K ≤ kMax`). Neither finiteness, topology, nor atomicity is required.

Using the relative oscillation spread `HasRelSpread` (equivalent to Hilbert's projective metric),
every alternating scaling step contracts relative spread by `1 - kMin / kMax < 1`. Since
unnormalized scaling iterates preserve total mass `1` at every half-step, their multiplicative
step ratios straddle `1`, giving uniform `L^∞` convergence of log-potentials to measurable bounded
fixed-point scalings `(a_*, b_*)`, uniqueness up to scalar gauge `(c • a_*, c⁻¹ • b_*)`,
geometric decay `O(τ^{2n})` in total variation for both marginals and primal plans, and
`O(τ^{4n})` geometric decay in Kullback–Leibler divergence `klDiv`.

## Mathematical boundaries

Uniform geometric contraction `1 - kMin / kMax < 1` relies on `0 < kMin ≤ K ≤ kMax` (for Gibbs
kernels `exp(-c(x, y) / ε)`, bounded measurable cost `|c(x, y)| ≤ M`). Unbounded costs require
integrability/tail assumptions beyond uniform oscillation contraction.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Real InformationTheory
open scoped ENNReal NNReal BigOperators Topology

namespace OptimizationDynamics.Transport

section ScalingDefs

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- Uniform positive measurability bounds for a kernel `K : α × β → ℝ`. -/
structure KernelBounds (K : α × β → ℝ) where
  /-- Joint measurability of the kernel. -/
  measurable : Measurable K
  /-- Positive uniform lower bound on `K`. -/
  kMin : ℝ
  /-- Uniform upper bound on `K`. -/
  kMax : ℝ
  /-- Positivity of `kMin`. -/
  hkMin : 0 < kMin
  /-- Lower bound pointwise on `α × β`. -/
  le_K : ∀ x y, kMin ≤ K (x, y)
  /-- Upper bound pointwise on `α × β`. -/
  K_le : ∀ x y, K (x, y) ≤ kMax

/-- Swapping arguments preserves `KernelBounds`. -/
def KernelBounds.swap {K : α × β → ℝ} (hK : KernelBounds K) :
    KernelBounds (K ∘ Prod.swap) where
  measurable := hK.measurable.comp measurable_swap
  kMin := hK.kMin
  kMax := hK.kMax
  hkMin := hK.hkMin
  le_K y x := hK.le_K x y
  K_le y x := hK.K_le x y

/-- Uniform positive measurability bounds for a potential/scaling function `u : γ → ℝ`. -/
structure BoundedPosMeasurable (u : γ → ℝ) where
  /-- Measurability of the scaling function. -/
  measurable : Measurable u
  /-- Positive uniform lower bound on `u`. -/
  uMin : ℝ
  /-- Uniform upper bound on `u`. -/
  uMax : ℝ
  /-- Positivity of `uMin`. -/
  huMin : 0 < uMin
  /-- Lower bound pointwise on `γ`. -/
  le_u : ∀ z, uMin ≤ u z
  /-- Upper bound pointwise on `γ`. -/
  u_le : ∀ z, u z ≤ uMax

theorem BoundedPosMeasurable.pos {u : γ → ℝ} (hu : BoundedPosMeasurable u) (z : γ) : 0 < u z :=
  hu.huMin.trans_le (hu.le_u z)

theorem BoundedPosMeasurable.le_uMax {u : γ → ℝ} (hu : BoundedPosMeasurable u) [Nonempty γ] :
    hu.uMin ≤ hu.uMax :=
  (hu.le_u (Classical.arbitrary γ)).trans (hu.u_le (Classical.arbitrary γ))

theorem KernelBounds.le_kMax {K : α × β → ℝ} (hK : KernelBounds K) [Nonempty α] [Nonempty β] :
    hK.kMin ≤ hK.kMax :=
  (hK.le_K (Classical.arbitrary α) (Classical.arbitrary β)).trans
    (hK.K_le (Classical.arbitrary α) (Classical.arbitrary β))

/-- Constant unit scaling satisfies `BoundedPosMeasurable`. -/
def boundedPosMeasurableOne : BoundedPosMeasurable (fun _ : γ ↦ (1 : ℝ)) where
  measurable := measurable_const
  uMin := 1
  uMax := 1
  huMin := one_pos
  le_u _ := le_rfl
  u_le _ := le_rfl

/-- Relative ratio spread bound between two positive functions: `∃ 0 < m ≤ M` bounding `u / v`
with `M / m - 1 ≤ S`. -/
def HasRelSpread (u v : γ → ℝ) (S : ℝ) : Prop :=
  ∃ m M : ℝ, 0 < m ∧ (∀ z, m ≤ u z / v z ∧ u z / v z ≤ M) ∧ M / m - 1 ≤ S

/-- Symmetric row-scaling Sinkhorn operator: `x ↦ (∫ y, K(x, y) b(y) dν(y))⁻¹`. -/
def rowScale (K : α × β → ℝ) (ν : Measure β) (b : β → ℝ) (x : α) : ℝ :=
  (∫ y, K (x, y) * b y ∂ν)⁻¹

/-- Column-scaling Sinkhorn operator: `y ↦ (∫ x, K(x, y) a(x) dμ(x))⁻¹`. -/
def colScale (K : α × β → ℝ) (μ : Measure α) (a : α → ℝ) (y : β) : ℝ :=
  rowScale (K ∘ Prod.swap) μ a y

omit [MeasurableSpace β] in
@[simp]
theorem colScale_eq (K : α × β → ℝ) (μ : Measure α) (a : α → ℝ) (y : β) :
    colScale K μ a y = (∫ x, K (x, y) * a x ∂μ)⁻¹ := rfl

/-- Gibbs-tilted joint measure `a(x) K(x, y) b(y) d(μ ⊗ ν)`. -/
def tiltedPlan (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (a : α → ℝ) (b : β → ℝ) : Measure (α × β) :=
  (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (a p.1 * K p * b p.2))

/-- Alternating Sinkhorn column scaling sequence starting from `b₀`. -/
def sinkhornCol (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) : ℕ → β → ℝ
  | 0 => b₀
  | n + 1 => colScale K μ (rowScale K ν (sinkhornCol K μ ν b₀ n))

/-- Alternating Sinkhorn row scaling sequence associated with `sinkhornCol`. -/
def sinkhornRow (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) (n : ℕ) : α → ℝ :=
  rowScale K ν (sinkhornCol K μ ν b₀ n)

/-- Alternating Sinkhorn primal plan at step `n` (whose first marginal is `μ`). -/
def sinkhornPlan (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) (n : ℕ) : Measure (α × β) :=
  tiltedPlan K μ ν (sinkhornRow K μ ν b₀ n) (sinkhornCol K μ ν b₀ n)

end ScalingDefs

section BasicProperties

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

private theorem boundedPosMeasurable_integrable {u : γ → ℝ} (hu : BoundedPosMeasurable u)
    {ρ : Measure γ} [IsProbabilityMeasure ρ] : Integrable u ρ :=
  Integrable.of_bound hu.measurable.aestronglyMeasurable hu.uMax
    (Eventually.of_forall fun z ↦ by rw [Real.norm_of_nonneg (hu.pos z).le]; exact hu.u_le z)

theorem kernel_mul_integrable {K : α × β → ℝ} (hK : KernelBounds K)
    (ν : Measure β) [IsProbabilityMeasure ν] {b : β → ℝ} (hb : BoundedPosMeasurable b)
    (x : α) : Integrable (fun y ↦ K (x, y) * b y) ν := by
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have hk_le : hK.kMin ≤ hK.kMax :=
    (hK.le_K x (Classical.arbitrary β)).trans (hK.K_le x (Classical.arbitrary β))
  refine Integrable.of_bound
    ((hK.measurable.comp (measurable_const.prodMk measurable_id)).mul
      hb.measurable).aestronglyMeasurable
    (hK.kMax * hb.uMax) (Eventually.of_forall fun y ↦ ?_)
  have hKpos : 0 ≤ K (x, y) := hK.hkMin.le.trans (hK.le_K x y)
  have hbpos : 0 ≤ b y := (hb.pos y).le
  rw [Real.norm_of_nonneg (mul_nonneg hKpos hbpos)]
  exact mul_le_mul (hK.K_le x y) (hb.u_le y) hbpos (hK.hkMin.le.trans hk_le)

theorem kernel_mul_integral_pos {K : α × β → ℝ} (hK : KernelBounds K)
    (ν : Measure β) [IsProbabilityMeasure ν] {b : β → ℝ} (hb : BoundedPosMeasurable b)
    (x : α) : hK.kMin * hb.uMin ≤ ∫ y, K (x, y) * b y ∂ν := by
  calc hK.kMin * hb.uMin = ∫ _ : β, hK.kMin * hb.uMin ∂ν := by simp
    _ ≤ ∫ y, K (x, y) * b y ∂ν :=
      integral_mono (integrable_const _) (kernel_mul_integrable hK ν hb x) fun y ↦
        mul_le_mul (hK.le_K x y) (hb.le_u y) hb.huMin.le (hK.hkMin.le.trans (hK.le_K x y))

/-- `rowScale` preserves uniform positive measurability bounds. -/
def rowScaleBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (ν : Measure β) [IsProbabilityMeasure ν] {b : β → ℝ} (hb : BoundedPosMeasurable b)
    [Nonempty α] :
    BoundedPosMeasurable (rowScale K ν b) :=
  have : Nonempty β := Measure.nonempty_of_neZero ν
  let hsm : StronglyMeasurable (fun p : α × β ↦ K p * b p.2) :=
    (hK.measurable.mul (hb.measurable.comp measurable_snd)).stronglyMeasurable
  let hmeas_int : StronglyMeasurable (fun x : α ↦ ∫ y : β, K (x, y) * b y ∂ν) :=
    MeasureTheory.StronglyMeasurable.integral_prod_right' hsm
  { measurable := hmeas_int.measurable.inv
    uMin := (hK.kMax * hb.uMax)⁻¹
    uMax := (hK.kMin * hb.uMin)⁻¹
    huMin := inv_pos.mpr (mul_pos (hK.hkMin.trans_le hK.le_kMax) (hb.huMin.trans_le hb.le_uMax))
    le_u := fun x ↦ by
      have h_upper : ∫ y, K (x, y) * b y ∂ν ≤ hK.kMax * hb.uMax := by
        calc ∫ y, K (x, y) * b y ∂ν
            ≤ ∫ _ : β, hK.kMax * hb.uMax ∂ν :=
              integral_mono (kernel_mul_integrable hK ν hb x) (integrable_const _) fun y ↦
                mul_le_mul (hK.K_le x y) (hb.u_le y) (hb.pos y).le (hK.hkMin.le.trans hK.le_kMax)
          _ = hK.kMax * hb.uMax := by simp
      have h_lower : 0 < ∫ y, K (x, y) * b y ∂ν :=
        (mul_pos hK.hkMin hb.huMin).trans_le (kernel_mul_integral_pos hK ν hb x)
      exact (inv_le_inv₀ (mul_pos (hK.hkMin.trans_le hK.le_kMax) (hb.huMin.trans_le hb.le_uMax))
        h_lower).mpr h_upper
    u_le := fun x ↦
      (inv_le_inv₀ ((mul_pos hK.hkMin hb.huMin).trans_le (kernel_mul_integral_pos hK ν hb x))
        (mul_pos hK.hkMin hb.huMin)).mpr (kernel_mul_integral_pos hK ν hb x) }

/-- `colScale` preserves uniform positive measurability bounds. -/
def colScaleBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) [IsProbabilityMeasure μ] {a : α → ℝ} (ha : BoundedPosMeasurable a)
    [Nonempty β] :
    BoundedPosMeasurable (colScale K μ a) :=
  rowScaleBounded hK.swap μ ha

/-- Every Sinkhorn column scaling iterate satisfies uniform positive measurability bounds. -/
def sinkhornColBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    ∀ n, BoundedPosMeasurable (sinkhornCol K μ ν b₀ n)
  | 0 => hb₀
  | n + 1 =>
      have : Nonempty α := Measure.nonempty_of_neZero μ
      have : Nonempty β := Measure.nonempty_of_neZero ν
      colScaleBounded hK μ
        (rowScaleBounded hK ν (sinkhornColBounded hK μ ν hb₀ n))

/-- Every Sinkhorn row scaling iterate satisfies uniform positive measurability bounds. -/
def sinkhornRowBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    BoundedPosMeasurable (sinkhornRow K μ ν b₀ n) :=
  have : Nonempty α := Measure.nonempty_of_neZero μ
  rowScaleBounded hK ν (sinkhornColBounded hK μ ν hb₀ n)

/-- `rowScale K ν b x * ∫ y, K (x, y) * b y ∂ν = 1`. -/
theorem rowScale_mul_integral {K : α × β → ℝ} (hK : KernelBounds K)
    {ν : Measure β} [IsProbabilityMeasure ν] {b : β → ℝ} (hb : BoundedPosMeasurable b)
    (x : α) : rowScale K ν b x * ∫ y, K (x, y) * b y ∂ν = 1 :=
  inv_mul_cancel₀ ((mul_pos hK.hkMin hb.huMin).trans_le (kernel_mul_integral_pos hK ν hb x)).ne'

theorem colScale_mul_integral {K : α × β → ℝ} (hK : KernelBounds K)
    {μ : Measure α} [IsProbabilityMeasure μ] {a : α → ℝ} (ha : BoundedPosMeasurable a)
    (y : β) : colScale K μ a y * ∫ x, K (x, y) * a x ∂μ = 1 :=
  rowScale_mul_integral hK.swap ha y

omit [MeasurableSpace α] in
/-- `rowScale` is homogeneous of degree `-1` under positive scalar multiplication. -/
theorem rowScale_const_mul (K : α × β → ℝ) (ν : Measure β) (b : β → ℝ) {c : ℝ} (_hc : 0 < c)
    (x : α) : rowScale K ν (fun y ↦ c * b y) x = c⁻¹ * rowScale K ν b x := by
  simp only [rowScale]
  have h : (fun y ↦ K (x, y) * (c * b y)) = (fun y ↦ c * (K (x, y) * b y)) := by
    funext y; ring
  rw [h, integral_const_mul, mul_inv, mul_comm c⁻¹ _]

/-- Any two bounded positive measurable functions satisfy an explicit `HasRelSpread`. -/
theorem hasRelSpread_of_boundedPosMeasurable {u v : γ → ℝ}
    (hu : BoundedPosMeasurable u) (hv : BoundedPosMeasurable v) [Nonempty γ] :
    HasRelSpread u v (hu.uMax / hv.uMin / (hu.uMin / hv.uMax) - 1) := by
  refine ⟨hu.uMin / hv.uMax, hu.uMax / hv.uMin,
    div_pos hu.huMin (hv.huMin.trans_le hv.le_uMax), fun z ↦ ⟨?_, ?_⟩, le_rfl⟩
  · exact div_le_div₀ (hu.pos z).le (hu.le_u z) (hv.pos z) (hv.u_le z)
  · exact div_le_div₀ (hu.huMin.le.trans hu.le_uMax) (hu.u_le z) hv.huMin (hv.le_u z)

end BasicProperties

section Contraction

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- **Relative spread contraction (`rowScale`).** Adapts Birkhoff's projective contraction
[birkhoff1957] to bounded positive measurable kernels on arbitrary probability spaces `(β, ν)`:
a single `rowScale` step contracts `HasRelSpread` by `1 - kMin / kMax < 1`. -/
@[main_result, cite birkhoff1957 "Theorem 1" (relation := generalizes)]
theorem rowScale_relSpread {K : α × β → ℝ} (hK : KernelBounds K)
    {ν : Measure β} [IsProbabilityMeasure ν] {b₁ b₂ : β → ℝ}
    (hb₁ : BoundedPosMeasurable b₁) (hb₂ : BoundedPosMeasurable b₂) [Nonempty α]
    {S : ℝ} (hS : HasRelSpread b₁ b₂ S) :
    HasRelSpread (rowScale K ν b₂) (rowScale K ν b₁) ((1 - hK.kMin / hK.kMax) * S) := by
  have : Nonempty β := Measure.nonempty_of_neZero ν
  rcases hS with ⟨m, M, hm, hbounds, hMS⟩
  have hk_pos : 0 < hK.kMin := hK.hkMin
  have hkmax_pos : 0 < hK.kMax := hk_pos.trans_le hK.le_kMax
  let δ : ℝ := hK.kMin / hK.kMax
  have hδ_le : δ ≤ 1 := (div_le_one hkmax_pos).mpr hK.le_kMax
  let r : β → ℝ := fun y ↦ b₁ y / b₂ y
  have hr_meas : Measurable r := hb₁.measurable.div hb₂.measurable
  have hmM : m ≤ M := (hbounds (Classical.arbitrary β)).1.trans (hbounds (Classical.arbitrary β)).2
  let Z : α → ℝ := fun x ↦ ∫ y, K (x, y) * b₂ y ∂ν
  have hZ_int (x : α) : Integrable (fun y ↦ K (x, y) * b₂ y) ν := kernel_mul_integrable hK ν hb₂ x
  have hZ_pos (x : α) : 0 < Z x := (mul_pos hk_pos hb₂.huMin).trans_le
    (kernel_mul_integral_pos hK ν hb₂ x)
  have hb₂_int := boundedPosMeasurable_integrable hb₂ (ρ := ν)
  let W : ℝ := ∫ y, b₂ y ∂ν
  have hW_pos : 0 < W := by
    calc 0 < hb₂.uMin := hb₂.huMin
      _ = ∫ _ : β, hb₂.uMin ∂ν := by simp
      _ ≤ W := integral_mono (integrable_const _) hb₂_int hb₂.le_u
  have hZ_le_W (x : α) : Z x ≤ hK.kMax * W := by
    calc Z x ≤ ∫ y, hK.kMax * b₂ y ∂ν :=
          integral_mono (hZ_int x) (hb₂_int.const_mul _) fun y ↦
            mul_le_mul_of_nonneg_right (hK.K_le x y) (hb₂.pos y).le
      _ = hK.kMax * W := integral_const_mul _ _
  let q : α → ℝ := fun x ↦ rowScale K ν b₂ x / rowScale K ν b₁ x
  have hq_eq (x : α) : q x = ∫ y, r y * (K (x, y) * b₂ y / Z x) ∂ν := by
    have hmul : (fun y ↦ r y * (K (x, y) * b₂ y / Z x)) =
        (fun y ↦ (Z x)⁻¹ * (K (x, y) * b₁ y)) := by
      funext y; dsimp [r]; field_simp [(hb₂.pos y).ne', (hZ_pos x).ne']
    rw [hmul, integral_const_mul]
    simp only [q, rowScale]
    rw [inv_div_inv, div_eq_inv_mul]
  have hw_int (x : α) : Integrable (fun y ↦ K (x, y) * b₂ y / Z x) ν :=
    (hZ_int x).div_const _
  have hw_sum (x : α) : ∫ y, K (x, y) * b₂ y / Z x ∂ν = 1 := by
    rw [integral_div, div_self (hZ_pos x).ne']
  have hr_w_int (x : α) : Integrable (fun y ↦ r y * (K (x, y) * b₂ y / Z x)) ν := by
    have hmul : (fun y ↦ r y * (K (x, y) * b₂ y / Z x)) =
        (fun y ↦ (Z x)⁻¹ * (K (x, y) * b₁ y)) := by
      funext y; dsimp [r]; field_simp [(hb₂.pos y).ne', (hZ_pos x).ne']
    rw [hmul]; exact (kernel_mul_integrable hK ν hb₁ x).const_mul _
  have hq_bounds (x : α) : m ≤ q x ∧ q x ≤ M := by
    rw [hq_eq x]
    have hw_nonneg (y : β) : 0 ≤ K (x, y) * b₂ y / Z x :=
      div_nonneg (mul_nonneg (hk_pos.le.trans (hK.le_K x y)) (hb₂.pos y).le) (hZ_pos x).le
    constructor
    · calc m = ∫ y, m * (K (x, y) * b₂ y / Z x) ∂ν := by rw [integral_const_mul, hw_sum x, mul_one]
        _ ≤ ∫ y, r y * (K (x, y) * b₂ y / Z x) ∂ν :=
            integral_mono ((hw_int x).const_mul m) (hr_w_int x) fun y ↦
              mul_le_mul_of_nonneg_right (hbounds y).1 (hw_nonneg y)
    · calc ∫ y, r y * (K (x, y) * b₂ y / Z x) ∂ν
          ≤ ∫ y, M * (K (x, y) * b₂ y / Z x) ∂ν :=
            integral_mono (hr_w_int x) ((hw_int x).const_mul M) fun y ↦
              mul_le_mul_of_nonneg_right (hbounds y).2 (hw_nonneg y)
        _ = M := by rw [integral_const_mul, hw_sum x, mul_one]
  have hr_b₂_int : Integrable (fun y ↦ r y * (δ * (b₂ y / W))) ν := by
    have hmul : (fun y ↦ r y * (δ * (b₂ y / W))) = (fun y ↦ (δ / W) * b₁ y) := by
      funext y; dsimp [r]; field_simp [(hb₂.pos y).ne', hW_pos.ne']
    rw [hmul]; exact (boundedPosMeasurable_integrable hb₁).const_mul _
  have hdiff (x x' : α) : q x - q x' ≤ (1 - δ) * (M - m) := by
    let w : α → β → ℝ := fun u y ↦ K (u, y) * b₂ y / Z u - δ * (b₂ y / W)
    have hw_pos (u : α) (y : β) : 0 ≤ w u y := by
      dsimp [w]
      have h1 : δ * (b₂ y / W) = (hK.kMin * b₂ y) / (hK.kMax * W) := by dsimp [δ]; ring
      rw [h1, sub_nonneg]
      exact div_le_div₀ (mul_nonneg (hk_pos.le.trans (hK.le_K u y)) (hb₂.pos y).le)
        (mul_le_mul_of_nonneg_right (hK.le_K u y) (hb₂.pos y).le) (hZ_pos u) (hZ_le_W u)
    have h_w_int (u : α) : Integrable (w u) ν := (hw_int u).sub ((hb₂_int.div_const W).const_mul δ)
    have h_w_sum (u : α) : ∫ y, w u y ∂ν = 1 - δ := by
      rw [integral_sub (hw_int u) ((hb₂_int.div_const W).const_mul δ), hw_sum u,
        integral_const_mul, integral_div, div_self hW_pos.ne', mul_one]
    have h_rm_w_int (u : α) : Integrable (fun y ↦ (r y - m) * w u y) ν := by
      refine (h_w_int u).bdd_mul (c := M - m) (hr_meas.sub_const m).aestronglyMeasurable
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_of_nonneg (sub_nonneg.mpr (hbounds y).1)]
      exact sub_le_sub_right (hbounds y).2 m
    have h_q_sub (u : α) :
        q u - m - ∫ y, (r y - m) * (δ * (b₂ y / W)) ∂ν = ∫ y, (r y - m) * w u y ∂ν := by
      have h1 : ∫ y, (r y - m) * (K (u, y) * b₂ y / Z u) ∂ν = q u - m := by
        have hsub : (fun y ↦ (r y - m) * (K (u, y) * b₂ y / Z u)) =
            (fun y ↦ r y * (K (u, y) * b₂ y / Z u) - m * (K (u, y) * b₂ y / Z u)) := by
          funext y; ring
        rw [hsub, integral_sub (hr_w_int u) ((hw_int u).const_mul m), hq_eq u,
          integral_const_mul, hw_sum u, mul_one]
      have hsub2 : (fun y ↦ (r y - m) * w u y) =
          (fun y ↦ (r y - m) * (K (u, y) * b₂ y / Z u) - (r y - m) * (δ * (b₂ y / W))) := by
        funext y; dsimp [w]; ring
      have h_intA : Integrable (fun y ↦ (r y - m) * (K (u, y) * b₂ y / Z u)) ν := by
        have hsub : (fun y ↦ (r y - m) * (K (u, y) * b₂ y / Z u)) =
            (fun y ↦ r y * (K (u, y) * b₂ y / Z u) - m * (K (u, y) * b₂ y / Z u)) := by
          funext y; ring
        rw [hsub]; exact (hr_w_int u).sub ((hw_int u).const_mul m)
      have h_intB : Integrable (fun y ↦ (r y - m) * (δ * (b₂ y / W))) ν := by
        have hsub : (fun y ↦ (r y - m) * (δ * (b₂ y / W))) =
            (fun y ↦ r y * (δ * (b₂ y / W)) - m * (δ * (b₂ y / W))) := by
          funext y; ring
        rw [hsub]; exact hr_b₂_int.sub (((hb₂_int.div_const W).const_mul δ).const_mul m)
      rw [hsub2, integral_sub h_intA h_intB, h1]
    have h_eq : q x - q x' = ∫ y, (r y - m) * w x y ∂ν - ∫ y, (r y - m) * w x' y ∂ν := by
      rw [← h_q_sub x, ← h_q_sub x']; ring
    have h_upper : ∫ y, (r y - m) * w x y ∂ν ≤ (1 - δ) * (M - m) := by
      calc ∫ y, (r y - m) * w x y ∂ν
          ≤ ∫ y, (M - m) * w x y ∂ν :=
            integral_mono (h_rm_w_int x) ((h_w_int x).const_mul (M - m)) fun y ↦
              mul_le_mul_of_nonneg_right (sub_le_sub_right (hbounds y).2 m) (hw_pos x y)
        _ = (M - m) * (1 - δ) := by rw [integral_const_mul, h_w_sum x]
        _ = (1 - δ) * (M - m) := mul_comm _ _
    have h_lower : 0 ≤ ∫ y, (r y - m) * w x' y ∂ν :=
      integral_nonneg fun y ↦ mul_nonneg (sub_nonneg.mpr (hbounds y).1) (hw_pos x' y)
    linarith
  let qMin : ℝ := sInf (Set.range q)
  let qMax : ℝ := sSup (Set.range q)
  have hbdd_below : BddBelow (Set.range q) := ⟨m, fun _ ⟨x, hx⟩ ↦ hx ▸ (hq_bounds x).1⟩
  have hbdd_above : BddAbove (Set.range q) := ⟨M, fun _ ⟨x, hx⟩ ↦ hx ▸ (hq_bounds x).2⟩
  have hqMin_ge : m ≤ qMin := le_csInf (Set.range_nonempty q) fun _ ⟨x, hx⟩ ↦ hx ▸ (hq_bounds x).1
  have hqMin_pos : 0 < qMin := hm.trans_le hqMin_ge
  have hq_mem (x : α) : qMin ≤ q x ∧ q x ≤ qMax :=
    ⟨csInf_le hbdd_below ⟨x, rfl⟩, le_csSup hbdd_above ⟨x, rfl⟩⟩
  have hqMax_sub : qMax - qMin ≤ (1 - δ) * (M - m) := by
    rw [sub_le_iff_le_add]
    refine csSup_le (Set.range_nonempty q) fun _ ⟨x, hx⟩ ↦ ?_
    rw [← hx]
    have hle (x' : α) : q x - (1 - δ) * (M - m) ≤ q x' := by linarith [hdiff x x']
    have hinf : q x - (1 - δ) * (M - m) ≤ qMin :=
      le_csInf (Set.range_nonempty q) fun _ ⟨x', hx'⟩ ↦ hx' ▸ hle x'
    linarith
  refine ⟨qMin, qMax, hqMin_pos, hq_mem, ?_⟩
  have h0 : 0 ≤ (1 - δ) * (M - m) := mul_nonneg (sub_nonneg.mpr hδ_le) (sub_nonneg.mpr hmM)
  calc qMax / qMin - 1
      = (qMax - qMin) / qMin := by field_simp [hqMin_pos.ne']
    _ ≤ ((1 - δ) * (M - m)) / qMin := div_le_div_of_nonneg_right hqMax_sub hqMin_pos.le
    _ ≤ ((1 - δ) * (M - m)) / m := div_le_div_of_nonneg_left h0 hm hqMin_ge
    _ = (1 - δ) * (M / m - 1) := by field_simp [hm.ne']
    _ ≤ (1 - δ) * S := mul_le_mul_of_nonneg_left hMS (sub_nonneg.mpr hδ_le)

theorem colScale_relSpread {K : α × β → ℝ} (hK : KernelBounds K)
    {μ : Measure α} [IsProbabilityMeasure μ] {a₁ a₂ : α → ℝ}
    (ha₁ : BoundedPosMeasurable a₁) (ha₂ : BoundedPosMeasurable a₂) [Nonempty β]
    {S : ℝ} (hS : HasRelSpread a₁ a₂ S) :
    HasRelSpread (colScale K μ a₂) (colScale K μ a₁) ((1 - hK.kMin / hK.kMax) * S) :=
  rowScale_relSpread hK.swap ha₁ ha₂ hS

/-- Initial relative spread constant between `sinkhornCol 1` and `b₀`. -/
def sinkhornInitSpread {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) : ℝ :=
  let hb₁ := sinkhornColBounded hK μ ν hb₀ 1
  hb₁.uMax / hb₀.uMin / (hb₁.uMin / hb₀.uMax) - 1

theorem sinkhornInitSpread_nonneg {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    0 ≤ sinkhornInitSpread hK μ ν hb₀ := by
  have : Nonempty β := Measure.nonempty_of_neZero ν
  let hb₁ := sinkhornColBounded hK μ ν hb₀ 1
  have h1 : hb₁.uMin ≤ hb₁.uMax := hb₁.le_uMax
  have h2 : hb₀.uMin ≤ hb₀.uMax := hb₀.le_uMax
  have hden : 0 < hb₁.uMin / hb₀.uMax := div_pos hb₁.huMin (hb₀.huMin.trans_le h2)
  have hnum : hb₁.uMin / hb₀.uMax ≤ hb₁.uMax / hb₀.uMin :=
    div_le_div₀ (hb₁.huMin.le.trans h1) h1 hb₀.huMin h2
  dsimp [sinkhornInitSpread]
  linarith [(one_le_div hden).mpr hnum]

/-- Geometric contraction of relative spread between successive Sinkhorn column iterates. -/
theorem sinkhornCol_relSpread {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    HasRelSpread (sinkhornCol K μ ν b₀ (n + 1)) (sinkhornCol K μ ν b₀ n)
      ((1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  induction n with
  | zero =>
      simp only [Nat.mul_zero, pow_zero, one_mul]
      exact hasRelSpread_of_boundedPosMeasurable
        (sinkhornColBounded hK μ ν hb₀ 1) hb₀
  | succ k ih =>
      have hrow := rowScale_relSpread (ν := ν) hK
        (sinkhornColBounded hK μ ν hb₀ (k + 1))
        (sinkhornColBounded hK μ ν hb₀ k) ih
      have hcol := colScale_relSpread (μ := μ) hK
        (rowScaleBounded hK ν
          (sinkhornColBounded hK μ ν hb₀ k))
        (rowScaleBounded hK ν
          (sinkhornColBounded hK μ ν hb₀ (k + 1))) hrow
      have hpow : (1 - hK.kMin / hK.kMax) * ((1 - hK.kMin / hK.kMax) *
          ((1 - hK.kMin / hK.kMax) ^ (2 * k) * sinkhornInitSpread hK μ ν hb₀)) =
          (1 - hK.kMin / hK.kMax) ^ (2 * (k + 1)) * sinkhornInitSpread hK μ ν hb₀ := by
        rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_two]; ring
      rwa [hpow] at hcol

end Contraction

section MarginalsAndConvergence

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- If `HasRelSpread u v S` and `∫ (u/v) * g dρ = 1` for a probability density `g ≥ 0`,
then the ratio bounds straddle `1`, giving uniform `|u/v - 1| ≤ S`, `|v/u - 1| ≤ S`, and
`|log u - log v| ≤ S`. -/
theorem hasRelSpread_one_bounds {ρ : Measure γ} [IsProbabilityMeasure ρ]
    {u v g : γ → ℝ} {S : ℝ} (hS : HasRelSpread u v S)
    (hu : ∀ z, 0 < u z) (hv : ∀ z, 0 < v z)
    (hg_pos : ∀ z, 0 ≤ g z) (hg_int : Integrable g ρ) (hg1 : ∫ z, g z ∂ρ = 1)
    (huv_int : Integrable (fun z ↦ (u z / v z) * g z) ρ)
    (huv1 : ∫ z, (u z / v z) * g z ∂ρ = 1) :
    (∀ z, |u z / v z - 1| ≤ S) ∧ (∀ z, |v z / u z - 1| ≤ S) ∧
      (∀ z, |Real.log (u z) - Real.log (v z)| ≤ S) := by
  have : Nonempty γ := Measure.nonempty_of_neZero ρ
  rcases hS with ⟨m, M, hm, hbounds, hMS⟩
  have hm1 : m ≤ 1 := by
    calc m = ∫ z, m * g z ∂ρ := by rw [integral_const_mul, hg1, mul_one]
      _ ≤ ∫ z, (u z / v z) * g z ∂ρ :=
          integral_mono (hg_int.const_mul m) huv_int fun z ↦
            mul_le_mul_of_nonneg_right (hbounds z).1 (hg_pos z)
      _ = 1 := huv1
  have h1M : 1 ≤ M := by
    calc 1 = ∫ z, (u z / v z) * g z ∂ρ := huv1.symm
      _ ≤ ∫ z, M * g z ∂ρ :=
          integral_mono huv_int (hg_int.const_mul M) fun z ↦
            mul_le_mul_of_nonneg_right (hbounds z).2 (hg_pos z)
      _ = M := by rw [integral_const_mul, hg1, mul_one]
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one h1M
  have hMm_div : (M - m) / m ≤ S := by
    have : (M - m) / m = M / m - 1 := by field_simp [hm.ne']
    linarith
  have h1 : ∀ z, |u z / v z - 1| ≤ S := fun z ↦ by
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h' : 1 - m ≤ (M - m) / m := by
        calc 1 - m ≤ M - m := by linarith
          _ = m * ((M - m) / m) := by field_simp [hm.ne']
          _ ≤ 1 * ((M - m) / m) := mul_le_mul_of_nonneg_right hm1 (div_nonneg (by linarith) hm.le)
          _ = (M - m) / m := one_mul _
      linarith [(hbounds z).1]
    · have h' : M - 1 ≤ (M - m) / m := by
        calc M - 1 ≤ M - m := by linarith
          _ ≤ (M - m) / m := by rw [le_div_iff₀ hm]; nlinarith [show (0 : ℝ) ≤ M - m by linarith]
      linarith [(hbounds z).2]
  have h2 : ∀ z, |v z / u z - 1| ≤ S := fun z ↦ by
    have hinv : v z / u z = (u z / v z)⁻¹ := by field_simp [(hu z).ne', (hv z).ne']
    rw [hinv]
    have hlo : M⁻¹ ≤ (u z / v z)⁻¹ :=
      (inv_le_inv₀ hM_pos (div_pos (hu z) (hv z))).mpr (hbounds z).2
    have hhi : (u z / v z)⁻¹ ≤ m⁻¹ :=
      (inv_le_inv₀ (div_pos (hu z) (hv z)) hm).mpr (hbounds z).1
    refine abs_le.mpr ⟨?_, ?_⟩
    · have h' : 1 - M⁻¹ ≤ (M - m) / m := by
        calc 1 - M⁻¹ = (M - 1) / M := by field_simp [hM_pos.ne']
          _ ≤ (M - m) / M := div_le_div_of_nonneg_right (by linarith) hM_pos.le
          _ ≤ (M - m) / m := div_le_div_of_nonneg_left (by linarith) hm (hm1.trans h1M)
      linarith
    · have h' : m⁻¹ - 1 ≤ (M - m) / m := by
        calc m⁻¹ - 1 = (1 - m) / m := by field_simp [hm.ne']
          _ ≤ (M - m) / m := div_le_div_of_nonneg_right (by linarith) hm.le
      linarith
  have h3 : ∀ z, |Real.log (u z) - Real.log (v z)| ≤ S := fun z ↦ by
    rw [← Real.log_div (hu z).ne' (hv z).ne']
    have hlog_Mm : Real.log (M / m) ≤ S :=
      (Real.log_le_sub_one_of_pos (div_pos hM_pos hm)).trans hMS
    have hpos_r : 0 < u z / v z := div_pos (hu z) (hv z)
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [neg_le, ← Real.log_inv]
      have h_le : (u z / v z)⁻¹ ≤ M / m := by
        calc (u z / v z)⁻¹ ≤ m⁻¹ := (inv_le_inv₀ hpos_r hm).mpr (hbounds z).1
          _ = 1 / m := (one_div m).symm
          _ ≤ M / m := div_le_div_of_nonneg_right h1M hm.le
      exact (Real.log_le_log (inv_pos.mpr hpos_r) h_le).trans hlog_Mm
    · have h_le : u z / v z ≤ M / m := by
        calc u z / v z ≤ M := (hbounds z).2
          _ = M / 1 := (div_one M).symm
          _ ≤ M / m := div_le_div_of_nonneg_left hM_pos.le hm hm1
      exact (Real.log_le_log hpos_r h_le).trans hlog_Mm
  exact ⟨h1, h2, h3⟩

/-- First marginal of `tiltedPlan K μ ν (rowScale K ν b) b` equals `μ`. -/
theorem tiltedPlan_fst_of_rowScale {K : α × β → ℝ} (hK : KernelBounds K)
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b : β → ℝ} (hb : BoundedPosMeasurable b) :
    (tiltedPlan K μ ν (rowScale K ν b) b).map Prod.fst = μ := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have ha := rowScaleBounded hK ν hb
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_fst hs, tiltedPlan, withDensity_apply _ (measurable_fst hs)]
  have hmeas : Measurable (fun p : α × β ↦
      ENNReal.ofReal (rowScale K ν b p.1 * K p * b p.2)) :=
    ((ha.measurable.comp measurable_fst).mul hK.measurable |>.mul
      (hb.measurable.comp measurable_snd)).ennreal_ofReal
  rw [← lintegral_indicator (measurable_fst hs)]
  have hind : (fun p : α × β ↦
      (Prod.fst ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (rowScale K ν b p.1 * K p * b p.2)) p) =
      fun p ↦ s.indicator (fun x ↦ ENNReal.ofReal (rowScale K ν b x * K (x, p.2) * b p.2)) p.1 := by
    ext ⟨x, y⟩; by_cases hx : x ∈ s <;> simp [Set.indicator, hx]
  rw [lintegral_prod _ (hmeas.indicator (measurable_fst hs)).aemeasurable]
  simp_rw [hind]
  simp_rw [show ∀ x : α, (∫⁻ y : β, s.indicator
      (fun x ↦ ENNReal.ofReal (rowScale K ν b x * K (x, y) * b y)) x ∂ν) =
      s.indicator (fun x ↦ ∫⁻ y : β, ENNReal.ofReal (rowScale K ν b x * K (x, y) * b y) ∂ν) x by
    intro x; by_cases hx : x ∈ s <;> simp [hx]]
  have hinter (x : α) : ∫⁻ y : β, ENNReal.ofReal (rowScale K ν b x * K (x, y) * b y) ∂ν = 1 := by
    have h_int : Integrable (fun y ↦ rowScale K ν b x * K (x, y) * b y) ν := by
      have hmul : (fun y ↦ rowScale K ν b x * K (x, y) * b y) =
          (fun y ↦ rowScale K ν b x * (K (x, y) * b y)) := by funext y; ring
      rw [hmul]; exact (kernel_mul_integrable hK ν hb x).const_mul _
    have h_nn : ∀ y, 0 ≤ rowScale K ν b x * K (x, y) * b y := fun y ↦
      mul_nonneg (mul_nonneg (ha.pos x).le (hK.hkMin.le.trans (hK.le_K x y))) (hb.pos y).le
    rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall h_nn)]
    have hmul : (fun y ↦ rowScale K ν b x * K (x, y) * b y) =
        (fun y ↦ rowScale K ν b x * (K (x, y) * b y)) := by funext y; ring
    rw [hmul, integral_const_mul, rowScale_mul_integral hK hb x, ENNReal.ofReal_one]
  rw [lintegral_congr (fun x ↦ ?_), lintegral_indicator_one hs]
  by_cases hx : x ∈ s
  · simp [Set.indicator_of_mem hx, hinter x]
  · simp [Set.indicator_of_notMem hx]

omit [MeasurableSpace α] [MeasurableSpace β] in
/-- Shared total-variation and KL bound for any density `g` with `|g - 1| ≤ δ` and `∫ g dρ = 1`. -/
theorem withDensity_tv_kl_le {ρ : Measure γ} [IsProbabilityMeasure ρ] {g : γ → ℝ}
    (hg_meas : Measurable g) (hg_pos : ∀ z, 0 ≤ g z) {δ : ℝ} (hδ_nonneg : 0 ≤ δ)
    (hg_bound : ∀ z, |g z - 1| ≤ δ) (hg1 : ∫ z, g z ∂ρ = 1) :
    (∀ s : Set γ, MeasurableSet s →
      |(ρ.withDensity (fun z ↦ ENNReal.ofReal (g z)) s).toReal - (ρ s).toReal| ≤ δ) ∧
      (klDiv (ρ.withDensity (fun z ↦ ENNReal.ofReal (g z))) ρ).toReal ≤ δ ^ 2 := by
  let νg := ρ.withDensity (fun z ↦ ENNReal.ofReal (g z))
  have hg_int : Integrable g ρ := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (1 + δ)
      (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_of_nonneg (hg_pos z)]
    linarith [(abs_le.mp (hg_bound z)).2]
  have hνg_univ : νg univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ,
      ← ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_pos), hg1,
      ENNReal.ofReal_one]
  have hνg_prob : IsProbabilityMeasure νg := ⟨hνg_univ⟩
  constructor
  · intro s hs
    have h_int_ind : Integrable (s.indicator g) ρ := hg_int.indicator hs
    have hνg_s : (νg s).toReal = ∫ z in s, g z ∂ρ := by
      rw [withDensity_apply _ hs, ← ofReal_integral_eq_lintegral_ofReal hg_int.integrableOn
        (Eventually.of_forall fun z ↦ hg_pos z), ENNReal.toReal_ofReal]
      exact setIntegral_nonneg hs fun z _ ↦ hg_pos z
    have hρ_s : (ρ s).toReal = ∫ z in s, (1 : ℝ) ∂ρ := by simp [measureReal_def]
    rw [hνg_s, hρ_s, ← integral_indicator hs, ← integral_indicator hs,
      ← integral_sub h_int_ind ((integrable_const (1 : ℝ)).indicator hs), ← Real.norm_eq_abs]
    calc ‖∫ z, s.indicator g z - s.indicator 1 z ∂ρ‖
        ≤ ∫ z, ‖s.indicator g z - s.indicator 1 z‖ ∂ρ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ : γ, δ ∂ρ := by
          refine integral_mono ((h_int_ind.sub ((integrable_const (1 : ℝ)).indicator hs)).norm)
            (integrable_const δ) fun z ↦ ?_
          by_cases hz : z ∈ s
          · simp only [Set.indicator_of_mem hz, Pi.one_apply, Real.norm_eq_abs]; exact hg_bound z
          · simp [Set.indicator_of_notMem hz, hδ_nonneg]
      _ = δ := by simp
  · have hac : νg ≪ ρ := withDensity_absolutelyContinuous _ _
    have hrn : νg.rnDeriv ρ =ᵐ[ρ] fun z ↦ ENNReal.ofReal (g z) :=
      Measure.rnDeriv_withDensity ρ hg_meas.ennreal_ofReal
    have hkl_fun : ∀ z, klFun (g z) ≤ δ ^ 2 := fun z ↦ by
      rcases eq_or_lt_of_le (hg_pos z) with h0 | hpos
      · rw [← h0, klFun_zero]; nlinarith [show |g z - 1| = 1 by rw [← h0]; norm_num, hg_bound z]
      · have hle : klFun (g z) ≤ (g z - 1) ^ 2 := by
          rw [klFun]
          have hlog : Real.log (g z) ≤ g z - 1 := Real.log_le_sub_one_of_pos hpos
          nlinarith
        exact hle.trans (sq_le_sq' (by linarith [(abs_le.mp (hg_bound z)).1])
          (by linarith [(abs_le.mp (hg_bound z)).2]))
    have h_ae : (fun z ↦ klFun (νg.rnDeriv ρ z).toReal) =ᵐ[ρ] fun z ↦ klFun (g z) := by
      filter_upwards [hrn] with z hz
      rw [hz, ENNReal.toReal_ofReal (hg_pos z)]
    have h_int_kl_g : Integrable (fun z ↦ klFun (g z)) ρ := by
      refine Integrable.of_bound ((continuous_klFun.measurable.comp hg_meas).aestronglyMeasurable)
        (δ ^ 2) (Eventually.of_forall fun z ↦ ?_)
      rw [Real.norm_of_nonneg (klFun_nonneg (hg_pos z))]
      exact hkl_fun z
    rw [toReal_klDiv_eq_integral_klFun hac, integral_congr_ae h_ae]
    calc ∫ z, klFun (g z) ∂ρ ≤ ∫ _ : γ, δ ^ 2 ∂ρ :=
          integral_mono h_int_kl_g (integrable_const _) hkl_fun
      _ = δ ^ 2 := by simp

/-- Swapping coordinates of `tiltedPlan K μ ν a b` gives `tiltedPlan (K ∘ Prod.swap) ν μ b a`. -/
theorem tiltedPlan_map_swap (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    [SigmaFinite μ] [SigmaFinite ν] (a : α → ℝ) (b : β → ℝ) :
    (tiltedPlan K μ ν a b).map Prod.swap = tiltedPlan (K ∘ Prod.swap) ν μ b a := by
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_swap hs, tiltedPlan, tiltedPlan,
    withDensity_apply _ (measurable_swap hs), withDensity_apply _ hs]
  have hswap : μ.prod ν = (ν.prod μ).map (MeasurableEquiv.prodComm : β × α ≃ᵐ α × β) :=
    (Measure.prod_swap (μ := ν) (ν := μ)).symm
  let f : α × β → ℝ≥0∞ := fun p ↦ ENNReal.ofReal (a p.1 * K p * b p.2)
  change ∫⁻ p in Prod.swap ⁻¹' s, f p ∂μ.prod ν =
    ∫⁻ q in s, ENNReal.ofReal (b q.1 * K q.swap * a q.2) ∂ν.prod μ
  rw [← lintegral_indicator (measurable_swap hs), hswap, lintegral_map_equiv]
  rw [← lintegral_indicator hs]
  refine lintegral_congr fun ⟨y, x⟩ ↦ ?_
  change (Prod.swap ⁻¹' s).indicator f (x, y) = _
  by_cases hyx : (y, x) ∈ s
  · simp only [Set.indicator_of_mem (show (x, y) ∈ Prod.swap ⁻¹' s from hyx),
      Set.indicator_of_mem hyx, f]
    congr 1; change a x * K (x, y) * b y = b y * K (x, y) * a x; ring
  · simp [Set.indicator_of_notMem (show (x, y) ∉ Prod.swap ⁻¹' s from hyx),
      Set.indicator_of_notMem hyx]

/-- Second marginal of `tiltedPlan K μ ν a (colScale K μ a)` equals `ν`. -/
theorem tiltedPlan_snd_of_colScale {K : α × β → ℝ} (hK : KernelBounds K)
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a : α → ℝ} (ha : BoundedPosMeasurable a) :
    (tiltedPlan K μ ν a (colScale K μ a)).map Prod.snd = ν := by
  have hfst := tiltedPlan_fst_of_rowScale hK.swap (μ := ν) (ν := μ) ha
  change (tiltedPlan (K ∘ Prod.swap) ν μ (colScale K μ a) a).map Prod.fst = ν at hfst
  rw [← tiltedPlan_map_swap K μ ν a (colScale K μ a),
    Measure.map_map measurable_fst measurable_swap] at hfst
  exact hfst

/-- `sinkhornPlan` is a probability measure at every step `n`. -/
theorem sinkhornPlan_isProbabilityMeasure {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    IsProbabilityMeasure (sinkhornPlan K μ ν b₀ n) := by
  refine ⟨?_⟩
  have hfst := tiltedPlan_fst_of_rowScale hK (μ := μ) (ν := ν)
    (sinkhornColBounded hK μ ν hb₀ n)
  have h1 : ((sinkhornPlan K μ ν b₀ n).map Prod.fst) univ = μ univ :=
    congrArg (fun m ↦ m univ) hfst
  simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using h1

/-- First marginal of `sinkhornPlan K μ ν b₀ n` equals `μ`. -/
theorem sinkhornPlan_fst {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    (sinkhornPlan K μ ν b₀ n).map Prod.fst = μ :=
  tiltedPlan_fst_of_rowScale hK (sinkhornColBounded hK μ ν hb₀ n)

/-- Second marginal of `sinkhornPlan K μ ν b₀ n` has exact density `b_n / b_{n+1}` w.r.t. `ν`. -/
theorem sinkhornPlan_snd_withDensity {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    (sinkhornPlan K μ ν b₀ n).map Prod.snd =
      ν.withDensity (fun y ↦
        ENNReal.ofReal (sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y)) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  set a := sinkhornRow K μ ν b₀ n
  set b := sinkhornCol K μ ν b₀ n
  set b' := sinkhornCol K μ ν b₀ (n + 1)
  have ha := sinkhornRowBounded hK μ ν hb₀ n
  have hb := sinkhornColBounded hK μ ν hb₀ n
  have hb' := sinkhornColBounded hK μ ν hb₀ (n + 1)
  refine Measure.ext fun s hs ↦ ?_
  rw [Measure.map_apply measurable_snd hs, sinkhornPlan, tiltedPlan,
    withDensity_apply _ (measurable_snd hs), withDensity_apply _ hs]
  have hmeas : Measurable (fun p : α × β ↦ ENNReal.ofReal (a p.1 * K p * b p.2)) :=
    ((ha.measurable.comp measurable_fst).mul hK.measurable |>.mul
      (hb.measurable.comp measurable_snd)).ennreal_ofReal
  change ∫⁻ p in Prod.snd ⁻¹' s, ENNReal.ofReal (a p.1 * K p * b p.2) ∂μ.prod ν =
    ∫⁻ y in s, ENNReal.ofReal (b y / b' y) ∂ν
  rw [← lintegral_indicator (measurable_snd hs), ← lintegral_indicator hs]
  have hind : (fun p : α × β ↦
      (Prod.snd ⁻¹' s).indicator (fun p ↦ ENNReal.ofReal (a p.1 * K p * b p.2)) p) =
      fun p ↦ s.indicator (fun y ↦ ENNReal.ofReal (a p.1 * K (p.1, y) * b y)) p.2 := by
    ext ⟨x, y⟩; by_cases hy : y ∈ s <;> simp [Set.indicator, hy]
  rw [lintegral_prod_symm _ (hmeas.indicator (measurable_snd hs)).aemeasurable]
  simp_rw [hind]
  simp_rw [show ∀ y : β, (∫⁻ x : α, s.indicator
      (fun y ↦ ENNReal.ofReal (a x * K (x, y) * b y)) y ∂μ) =
      s.indicator (fun y ↦ ∫⁻ x : α, ENNReal.ofReal (a x * K (x, y) * b y) ∂μ) y by
    intro y; by_cases hy : y ∈ s <;> simp [hy]]
  refine lintegral_congr fun y ↦ ?_
  by_cases hy : y ∈ s
  · simp only [Set.indicator_of_mem hy]
    have h_int : Integrable (fun x ↦ a x * K (x, y) * b y) μ := by
      have hmul : (fun x ↦ a x * K (x, y) * b y) =
          (fun x ↦ b y * (K (x, y) * a x)) := by funext x; ring
      rw [hmul]; exact (kernel_mul_integrable hK.swap μ ha y).const_mul _
    have h_nn : ∀ x, 0 ≤ a x * K (x, y) * b y := fun x ↦
      mul_nonneg (mul_nonneg (ha.pos x).le (hK.hkMin.le.trans (hK.le_K x y))) (hb.pos y).le
    rw [← ofReal_integral_eq_lintegral_ofReal h_int (Eventually.of_forall h_nn)]
    have hmul : (fun x ↦ a x * K (x, y) * b y) =
        (fun x ↦ b y * (K (x, y) * a x)) := by funext x; ring
    rw [hmul, integral_const_mul]
    have hcol : b' y * ∫ x, K (x, y) * a x ∂μ = 1 := colScale_mul_integral hK ha y
    have hdiv : b y * ∫ x, K (x, y) * a x ∂μ = b y / b' y := by
      have hb'pos : b' y ≠ 0 := (hb'.pos y).ne'
      calc b y * ∫ x, K (x, y) * a x ∂μ
          = b y * (b' y * ∫ x, K (x, y) * a x ∂μ) / b' y := by field_simp [hb'pos]
        _ = b y / b' y := by rw [hcol, mul_one]
    rw [hdiv]
  · simp [hy]

private theorem sinkhorn_snd_ratio_props {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    let g := fun y ↦ sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y
    Measurable g ∧ (∀ y, 0 ≤ g y) ∧ Integrable g ν ∧ ∫ y, g y ∂ν = 1 := by
  let b := sinkhornCol K μ ν b₀ n
  let b' := sinkhornCol K μ ν b₀ (n + 1)
  have hb := sinkhornColBounded hK μ ν hb₀ n
  have hb' := sinkhornColBounded hK μ ν hb₀ (n + 1)
  let g : β → ℝ := fun y ↦ b y / b' y
  have hg_meas : Measurable g := hb.measurable.div hb'.measurable
  have hg_pos : ∀ y, 0 ≤ g y := fun y ↦ div_nonneg (hb.pos y).le (hb'.pos y).le
  have hg_int : Integrable g ν := by
    refine Integrable.of_bound hg_meas.aestronglyMeasurable (hb.uMax / hb'.uMin)
      (Eventually.of_forall fun y ↦ ?_)
    rw [Real.norm_of_nonneg (hg_pos y)]
    exact div_le_div₀ (hb.huMin.le.trans (hb.le_u y |>.trans (hb.u_le y)))
      (hb.u_le y) hb'.huMin (hb'.le_u y)
  have hprob := sinkhornPlan_isProbabilityMeasure hK μ ν hb₀ n
  have hsnd := sinkhornPlan_snd_withDensity hK μ ν hb₀ n
  have hsnd_univ : ((sinkhornPlan K μ ν b₀ n).map Prod.snd) univ = 1 := by
    rw [Measure.map_apply measurable_snd MeasurableSet.univ, Set.preimage_univ, measure_univ]
  have hofReal : ENNReal.ofReal (∫ y, g y ∂ν) = 1 := by
    have h_eq : ∫⁻ y, ENNReal.ofReal (g y) ∂ν =
        (ν.withDensity (fun y ↦ ENNReal.ofReal (g y))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_pos), h_eq]
    have hsnd_u := congrArg (fun m ↦ m univ) hsnd
    simpa [hsnd_univ, g, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] using
      hsnd_u.symm
  have hg1 : ∫ y, g y ∂ν = 1 := by
    have h := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal (integral_nonneg hg_pos), ENNReal.toReal_one] at h
  exact ⟨hg_meas, hg_pos, hg_int, hg1⟩

/-- Uniform step-ratio and log-potential bounds at every Sinkhorn step `n`. -/
theorem sinkhornCol_step_bounds {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    (∀ y, |sinkhornCol K μ ν b₀ (n + 1) y / sinkhornCol K μ ν b₀ n y - 1| ≤
        (1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) ∧
      (∀ y, |sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y - 1| ≤
        (1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) ∧
      (∀ y, |Real.log (sinkhornCol K μ ν b₀ (n + 1) y) -
          Real.log (sinkhornCol K μ ν b₀ n y)| ≤
        (1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) := by
  have hb := sinkhornColBounded hK μ ν hb₀ n
  have hb' := sinkhornColBounded hK μ ν hb₀ (n + 1)
  rcases sinkhorn_snd_ratio_props hK μ ν hb₀ n with ⟨_, hg_pos, hg_int, hg1⟩
  have huv_eq : (fun y ↦ (sinkhornCol K μ ν b₀ (n + 1) y / sinkhornCol K μ ν b₀ n y) *
      (sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y)) = fun _ ↦ (1 : ℝ) := by
    funext y; field_simp [(hb.pos y).ne', (hb'.pos y).ne']
  have huv_int : Integrable (fun y ↦
      (sinkhornCol K μ ν b₀ (n + 1) y / sinkhornCol K μ ν b₀ n y) *
      (sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y)) ν := by
    rw [huv_eq]; exact integrable_const _
  have huv1 : ∫ y, (sinkhornCol K μ ν b₀ (n + 1) y / sinkhornCol K μ ν b₀ n y) *
      (sinkhornCol K μ ν b₀ n y / sinkhornCol K μ ν b₀ (n + 1) y) ∂ν = 1 := by
    rw [huv_eq]; simp
  exact hasRelSpread_one_bounds (sinkhornCol_relSpread hK μ ν hb₀ n)
    hb'.pos hb.pos hg_pos hg_int hg1 huv_int huv1

private theorem sinkhorn_rate_nonneg {K : α × β → ℝ} (hK : KernelBounds K)
    [Nonempty α] [Nonempty β] : 0 ≤ 1 - hK.kMin / hK.kMax :=
  sub_nonneg.mpr ((div_le_one (hK.hkMin.trans_le hK.le_kMax)).mpr hK.le_kMax)

private theorem sinkhorn_rate_lt_one {K : α × β → ℝ} (hK : KernelBounds K)
    [Nonempty α] [Nonempty β] : 1 - hK.kMin / hK.kMax < 1 := by
  have : 0 < hK.kMin / hK.kMax := div_pos hK.hkMin (hK.hkMin.trans_le hK.le_kMax)
  linarith

/-- Limit column scaling potential `b_*` obtained as the uniform limit of `sinkhornCol`. -/
def sinkhornLimitCol (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) (y : β) : ℝ :=
  Real.exp (limUnder atTop fun n ↦ Real.log (sinkhornCol K μ ν b₀ n y))

/-- Limit row scaling potential `a_* := rowScale K ν b_*`. -/
def sinkhornLimitRow (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) : α → ℝ :=
  rowScale K ν (sinkhornLimitCol K μ ν b₀)

/-- Limit Sinkhorn optimal plan `tiltedPlan K μ ν a_* b_*`. -/
def sinkhornLimitPlan (K : α × β → ℝ) (μ : Measure α) (ν : Measure β)
    (b₀ : β → ℝ) : Measure (α × β) :=
  tiltedPlan K μ ν (sinkhornLimitRow K μ ν b₀) (sinkhornLimitCol K μ ν b₀)

/-- **Uniform `L^∞` convergence of Sinkhorn log-potentials.** Adapts [sinkhorn1964] from
strictly positive matrices to arbitrary probability measures `(μ, ν)` and bounded positive
measurable kernels: `log (sinkhornCol n y)` converges uniformly at geometric rate `τ^{2n}`. -/
@[main_result, cite sinkhorn1964 "Theorem 1" (relation := generalizes)]
theorem sinkhornLimitCol_log_dist_le {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    (∀ y, Tendsto (fun n ↦ Real.log (sinkhornCol K μ ν b₀ n y)) atTop
      (𝓝 (Real.log (sinkhornLimitCol K μ ν b₀ y)))) ∧
    (∀ y, Tendsto (fun n ↦ sinkhornCol K μ ν b₀ n y) atTop
      (𝓝 (sinkhornLimitCol K μ ν b₀ y))) ∧
    (∀ n y, |Real.log (sinkhornCol K μ ν b₀ n y) - Real.log (sinkhornLimitCol K μ ν b₀ y)| ≤
      (sinkhornInitSpread hK μ ν hb₀ / (1 - (1 - hK.kMin / hK.kMax) ^ 2)) *
        ((1 - hK.kMin / hK.kMax) ^ 2) ^ n) := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  let τ : ℝ := 1 - hK.kMin / hK.kMax
  have hτ0 : 0 ≤ τ := sinkhorn_rate_nonneg hK
  have hτ1 : τ < 1 := sinkhorn_rate_lt_one hK
  let r : ℝ := τ ^ 2
  have hr1 : r < 1 := by nlinarith
  let S₀ : ℝ := sinkhornInitSpread hK μ ν hb₀
  have hcauchy (y : β) : CauchySeq (fun n ↦ Real.log (sinkhornCol K μ ν b₀ n y)) := by
    refine cauchySeq_of_le_geometric r S₀ hr1 fun n ↦ ?_
    rw [Real.dist_eq, abs_sub_comm]
    have hb := (sinkhornCol_step_bounds hK μ ν hb₀ n).2.2 y
    rw [show τ ^ (2 * n) = r ^ n by dsimp [r]; rw [pow_mul]] at hb
    exact hb.trans_eq (mul_comm _ _)
  have hconv (y : β) : Tendsto (fun n ↦ Real.log (sinkhornCol K μ ν b₀ n y)) atTop
      (𝓝 (Real.log (sinkhornLimitCol K μ ν b₀ y))) := by
    have ht := (hcauchy y).tendsto_limUnder
    simpa only [sinkhornLimitCol, Real.log_exp] using ht
  have hdist (n : ℕ) (y : β) :
      |Real.log (sinkhornCol K μ ν b₀ n y) - Real.log (sinkhornLimitCol K μ ν b₀ y)| ≤
        (S₀ / (1 - r)) * r ^ n := by
    have hbound := dist_le_of_le_geometric_of_tendsto r S₀ hr1 (fun k ↦ by
      rw [Real.dist_eq, abs_sub_comm]
      have hb := (sinkhornCol_step_bounds hK μ ν hb₀ k).2.2 y
      rw [show τ ^ (2 * k) = r ^ k by dsimp [r]; rw [pow_mul]] at hb
      exact hb.trans_eq (mul_comm _ _)) (hconv y) n
    rw [Real.dist_eq] at hbound
    calc |Real.log (sinkhornCol K μ ν b₀ n y) - Real.log (sinkhornLimitCol K μ ν b₀ y)|
        ≤ S₀ * r ^ n / (1 - r) := hbound
      _ = (S₀ / (1 - r)) * r ^ n := by ring
  refine ⟨hconv, fun y ↦ ?_, hdist⟩
  have hexp : Tendsto (fun n ↦ Real.exp (Real.log (sinkhornCol K μ ν b₀ n y))) atTop
      (𝓝 (Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y)))) :=
    (Real.continuous_exp.tendsto _).comp (hconv y)
  have heq : (fun n ↦ Real.exp (Real.log (sinkhornCol K μ ν b₀ n y))) =
      fun n ↦ sinkhornCol K μ ν b₀ n y := by
    funext n; exact Real.exp_log ((sinkhornColBounded hK μ ν hb₀ n).pos y)
  rw [heq] at hexp
  simpa only [sinkhornLimitCol, Real.log_exp] using hexp

/-- The limit column scaling `sinkhornLimitCol` is bounded, positive, and measurable. -/
def sinkhornLimitColBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    BoundedPosMeasurable (sinkhornLimitCol K μ ν b₀) :=
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  let R : ℝ := sinkhornInitSpread hK μ ν hb₀ / (1 - (1 - hK.kMin / hK.kMax) ^ 2)
  have hlog := sinkhornLimitCol_log_dist_le hK μ ν hb₀
  { measurable := measurable_of_tendsto_metrizable
      (fun n ↦ (sinkhornColBounded hK μ ν hb₀ n).measurable)
      (tendsto_pi_nhds.mpr hlog.2.1)
    uMin := hb₀.uMin * Real.exp (-R)
    uMax := hb₀.uMax * Real.exp R
    huMin := mul_pos hb₀.huMin (Real.exp_pos _)
    le_u := fun y ↦ by
      have h0 := hlog.2.2 0 y
      simp only [pow_zero, mul_one, sinkhornCol] at h0
      have hdiff : Real.log (b₀ y) - R ≤ Real.log (sinkhornLimitCol K μ ν b₀ y) := by
        linarith [(abs_le.mp h0).2]
      calc hb₀.uMin * Real.exp (-R)
          ≤ b₀ y * Real.exp (-R) := mul_le_mul_of_nonneg_right (hb₀.le_u y) (Real.exp_pos _).le
        _ = Real.exp (Real.log (b₀ y) - R) := by
            rw [Real.exp_sub, Real.exp_log (hb₀.pos y), Real.exp_neg, div_eq_mul_inv]
        _ ≤ sinkhornLimitCol K μ ν b₀ y := by
            change Real.exp (Real.log (b₀ y) - R) ≤
              Real.exp (limUnder atTop fun n ↦ Real.log (sinkhornCol K μ ν b₀ n y))
            exact Real.exp_le_exp.mpr (by simpa only [sinkhornLimitCol, Real.log_exp] using hdiff)
    u_le := fun y ↦ by
      have h0 := hlog.2.2 0 y
      simp only [pow_zero, mul_one, sinkhornCol] at h0
      have hdiff : Real.log (sinkhornLimitCol K μ ν b₀ y) ≤ Real.log (b₀ y) + R := by
        linarith [(abs_le.mp h0).1]
      calc sinkhornLimitCol K μ ν b₀ y
          = Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y)) :=
            (Real.exp_log (Real.exp_pos _)).symm
        _ ≤ Real.exp (Real.log (b₀ y) + R) := Real.exp_le_exp.mpr hdiff
        _ = b₀ y * Real.exp R := by rw [Real.exp_add, Real.exp_log (hb₀.pos y)]
        _ ≤ hb₀.uMax * Real.exp R := mul_le_mul_of_nonneg_right (hb₀.u_le y) (Real.exp_pos _).le }

/-- The limit row scaling `sinkhornLimitRow` is bounded, positive, and measurable. -/
def sinkhornLimitRowBounded {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    BoundedPosMeasurable (sinkhornLimitRow K μ ν b₀) :=
  have : Nonempty α := Measure.nonempty_of_neZero μ
  rowScaleBounded hK ν (sinkhornLimitColBounded hK μ ν hb₀)

/-- **Existence of Sinkhorn fixed-point scalings and limit coupling.**
Adapts [sinkhorn1964] to arbitrary measurable probability spaces: the limit scalings
`(a_*, b_*)` solve `a_* = rowScale K ν b_*` and `b_* = colScale K μ a_*`, and
`sinkhornLimitPlan` is an exact coupling of `μ` and `ν`. -/
@[main_result, cite sinkhorn1964 "Theorem 1" (relation := generalizes)]
theorem sinkhornLimit_fixedPoint {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) :
    sinkhornLimitRow K μ ν b₀ = rowScale K ν (sinkhornLimitCol K μ ν b₀) ∧
      sinkhornLimitCol K μ ν b₀ = colScale K μ (sinkhornLimitRow K μ ν b₀) ∧
      IsCoupling (sinkhornLimitPlan K μ ν b₀) μ ν := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  have hb_lim := sinkhornLimitColBounded hK μ ν hb₀
  have ha_lim := sinkhornLimitRowBounded hK μ ν hb₀
  have hlog := sinkhornLimitCol_log_dist_le hK μ ν hb₀
  let τ : ℝ := 1 - hK.kMin / hK.kMax
  let R : ℝ := sinkhornInitSpread hK μ ν hb₀ / (1 - τ ^ 2)
  have hτ0 : 0 ≤ τ := sinkhorn_rate_nonneg hK
  have hτ1 : τ < 1 := sinkhorn_rate_lt_one hK
  have hR0 : 0 ≤ R := div_nonneg (sinkhornInitSpread_nonneg hK μ ν hb₀)
    (sub_nonneg.mpr (by nlinarith))
  have hb_uni (n : ℕ) (y : β) : sinkhornCol K μ ν b₀ n y ≤ hb_lim.uMax * Real.exp R := by
    have hpow : (τ ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg τ) (by nlinarith)
    have hlog_le : Real.log (sinkhornCol K μ ν b₀ n y) ≤
        Real.log (sinkhornLimitCol K μ ν b₀ y) + R := by
      have h1 : Real.log (sinkhornCol K μ ν b₀ n y) -
          Real.log (sinkhornLimitCol K μ ν b₀ y) ≤ R * (τ ^ 2) ^ n :=
        (abs_le.mp (hlog.2.2 n y)).2
      linarith [mul_le_of_le_one_right hR0 hpow]
    calc sinkhornCol K μ ν b₀ n y
        = Real.exp (Real.log (sinkhornCol K μ ν b₀ n y)) :=
          (Real.exp_log ((sinkhornColBounded hK μ ν hb₀ n).pos y)).symm
      _ ≤ Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y) + R) := Real.exp_le_exp.mpr hlog_le
      _ = sinkhornLimitCol K μ ν b₀ y * Real.exp R := by
          rw [Real.exp_add, Real.exp_log (hb_lim.pos y)]
      _ ≤ hb_lim.uMax * Real.exp R :=
          mul_le_mul_of_nonneg_right (hb_lim.u_le y) (Real.exp_pos _).le
  have ha_tendsto (x : α) :
      Tendsto (fun n ↦ sinkhornRow K μ ν b₀ n x) atTop (𝓝 (sinkhornLimitRow K μ ν b₀ x)) := by
    have h_int_tendsto :
        Tendsto (fun n ↦ ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν) atTop
          (𝓝 (∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ hK.kMax * (hb_lim.uMax * Real.exp R))
        (fun n ↦ ((hK.measurable.comp (measurable_const.prodMk measurable_id)).mul
          (sinkhornColBounded hK μ ν hb₀ n).measurable).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun y ↦ ?_)
        (Eventually.of_forall fun y ↦ tendsto_const_nhds.mul (hlog.2.1 y))
      rw [Real.norm_of_nonneg (mul_nonneg (hK.hkMin.le.trans (hK.le_K x y))
        ((sinkhornColBounded hK μ ν hb₀ n).pos y).le)]
      exact mul_le_mul (hK.K_le x y) (hb_uni n y)
        ((sinkhornColBounded hK μ ν hb₀ n).pos y).le (hK.hkMin.le.trans hK.le_kMax)
    have hpos_lim : ∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν ≠ 0 :=
      ((mul_pos hK.hkMin hb_lim.huMin).trans_le (kernel_mul_integral_pos hK ν hb_lim x)).ne'
    exact h_int_tendsto.inv₀ hpos_lim
  have ha_uni (n : ℕ) (x : α) :
      sinkhornRow K μ ν b₀ n x ≤ (hK.kMin * (hb_lim.uMin * Real.exp (-R)))⁻¹ := by
    have hb_lo (y : β) : hb_lim.uMin * Real.exp (-R) ≤ sinkhornCol K μ ν b₀ n y := by
      have hpow : (τ ^ 2) ^ n ≤ 1 := pow_le_one₀ (sq_nonneg τ) (by nlinarith)
      have hlog_ge : Real.log (sinkhornLimitCol K μ ν b₀ y) - R ≤
          Real.log (sinkhornCol K μ ν b₀ n y) := by
        have h1 : -(R * (τ ^ 2) ^ n) ≤ Real.log (sinkhornCol K μ ν b₀ n y) -
            Real.log (sinkhornLimitCol K μ ν b₀ y) := (abs_le.mp (hlog.2.2 n y)).1
        linarith [mul_le_of_le_one_right hR0 hpow]
      calc hb_lim.uMin * Real.exp (-R)
          ≤ sinkhornLimitCol K μ ν b₀ y * Real.exp (-R) :=
            mul_le_mul_of_nonneg_right (hb_lim.le_u y) (Real.exp_pos _).le
        _ = Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y) - R) := by
            rw [Real.exp_sub, Real.exp_log (hb_lim.pos y), Real.exp_neg, div_eq_mul_inv]
        _ ≤ sinkhornCol K μ ν b₀ n y := by
            rw [← Real.exp_log ((sinkhornColBounded hK μ ν hb₀ n).pos y)]
            exact Real.exp_le_exp.mpr hlog_ge
    have hlo_int : hK.kMin * (hb_lim.uMin * Real.exp (-R)) ≤
        ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν := by
      calc hK.kMin * (hb_lim.uMin * Real.exp (-R))
          = ∫ _ : β, hK.kMin * (hb_lim.uMin * Real.exp (-R)) ∂ν := by simp
        _ ≤ ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν :=
            integral_mono (integrable_const _)
              (kernel_mul_integrable hK ν (sinkhornColBounded hK μ ν hb₀ n) x)
              fun y ↦ mul_le_mul (hK.le_K x y) (hb_lo y)
                (mul_pos hb_lim.huMin (Real.exp_pos _)).le (hK.hkMin.le.trans (hK.le_K x y))
    exact (inv_le_inv₀
      ((mul_pos hK.hkMin (mul_pos hb_lim.huMin (Real.exp_pos _))).trans_le hlo_int)
      (mul_pos hK.hkMin (mul_pos hb_lim.huMin (Real.exp_pos _)))).mpr hlo_int
  have hb_col_eq : sinkhornLimitCol K μ ν b₀ = colScale K μ (sinkhornLimitRow K μ ν b₀) := by
    funext y
    have h_int_tendsto :
        Tendsto (fun n ↦ ∫ x, K (x, y) * sinkhornRow K μ ν b₀ n x ∂μ) atTop
          (𝓝 (∫ x, K (x, y) * sinkhornLimitRow K μ ν b₀ x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence
        (fun _ ↦ hK.kMax * (hK.kMin * (hb_lim.uMin * Real.exp (-R)))⁻¹)
        (fun n ↦ ((hK.measurable.comp (measurable_id.prodMk measurable_const)).mul
          (sinkhornRowBounded hK μ ν hb₀ n).measurable).aestronglyMeasurable)
        (integrable_const _) (fun n ↦ Eventually.of_forall fun x ↦ ?_)
        (Eventually.of_forall fun x ↦ tendsto_const_nhds.mul (ha_tendsto x))
      rw [Real.norm_of_nonneg (mul_nonneg (hK.hkMin.le.trans (hK.le_K x y))
        ((sinkhornRowBounded hK μ ν hb₀ n).pos x).le)]
      exact mul_le_mul (hK.K_le x y) (ha_uni n x)
        ((sinkhornRowBounded hK μ ν hb₀ n).pos x).le (hK.hkMin.le.trans hK.le_kMax)
    have hpos_lim : ∫ x, K (x, y) * sinkhornLimitRow K μ ν b₀ x ∂μ ≠ 0 :=
      ((mul_pos hK.hkMin ha_lim.huMin).trans_le
        (kernel_mul_integral_pos hK.swap μ ha_lim y)).ne'
    have h1 : Tendsto (fun n ↦ sinkhornCol K μ ν b₀ (n + 1) y) atTop
        (𝓝 (colScale K μ (sinkhornLimitRow K μ ν b₀) y)) := h_int_tendsto.inv₀ hpos_lim
    have h2 : Tendsto (fun n ↦ sinkhornCol K μ ν b₀ (n + 1) y) atTop
        (𝓝 (sinkhornLimitCol K μ ν b₀ y)) := (hlog.2.1 y).comp (tendsto_add_atTop_nat 1)
    exact tendsto_nhds_unique h2 h1
  refine ⟨rfl, hb_col_eq, ⟨?_, ?_⟩⟩
  · exact tiltedPlan_fst_of_rowScale hK hb_lim
  · rw [sinkhornLimitPlan, hb_col_eq]
    exact tiltedPlan_snd_of_colScale hK ha_lim

/-- **Uniqueness of Sinkhorn fixed-point scalings and optimal Gibbs plan.**
Adapts [sinkhorn1964] to general measurable spaces: any two pairs `(a₁, b₁)` and `(a₂, b₂)`
of bounded positive measurable fixed points satisfy `b₁ = c • b₂` and `a₁ = c⁻¹ • a₂` for some
`c > 0`, and induce the exact same coupling. -/
@[main_result, cite sinkhorn1964 "Theorem 1" (relation := generalizes)]
theorem sinkhorn_fixedPoint_unique {K : α × β → ℝ} (hK : KernelBounds K)
    {μ : Measure α} {ν : Measure β} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {a₁ a₂ : α → ℝ} {b₁ b₂ : β → ℝ}
    (ha₁ : BoundedPosMeasurable a₁) (ha₂ : BoundedPosMeasurable a₂)
    (hb₁ : BoundedPosMeasurable b₁) (hb₂ : BoundedPosMeasurable b₂)
    (hfix₁ : a₁ = rowScale K ν b₁ ∧ b₁ = colScale K μ a₁)
    (hfix₂ : a₂ = rowScale K ν b₂ ∧ b₂ = colScale K μ a₂) :
    (∃ c : ℝ, 0 < c ∧ (∀ y, b₁ y = c * b₂ y) ∧ (∀ x, a₁ x = c⁻¹ * a₂ x)) ∧
      tiltedPlan K μ ν a₁ b₁ = tiltedPlan K μ ν a₂ b₂ := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  let τ : ℝ := 1 - hK.kMin / hK.kMax
  have hτ0 : 0 ≤ τ := sinkhorn_rate_nonneg hK
  have hτ1 : τ < 1 := sinkhorn_rate_lt_one hK
  let S : ℝ := hb₁.uMax / hb₂.uMin / (hb₁.uMin / hb₂.uMax) - 1
  have hspread (n : ℕ) : HasRelSpread b₁ b₂ (τ ^ (2 * n) * S) := by
    induction n with
    | zero =>
        simp only [Nat.mul_zero, pow_zero, one_mul]
        exact hasRelSpread_of_boundedPosMeasurable hb₁ hb₂
    | succ k ih =>
        have hrow := rowScale_relSpread (ν := ν) hK hb₁ hb₂ ih
        rw [← hfix₁.1, ← hfix₂.1] at hrow
        have hcol := colScale_relSpread (μ := μ) hK ha₂ ha₁ hrow
        rw [← hfix₁.2, ← hfix₂.2] at hcol
        have hpow : τ * (τ * (τ ^ (2 * k) * S)) = τ ^ (2 * (k + 1)) * S := by
          rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_two]; ring
        rwa [hpow] at hcol
  let y₀ : β := Classical.arbitrary β
  let c : ℝ := b₁ y₀ / b₂ y₀
  have hc : 0 < c := div_pos (hb₁.pos y₀) (hb₂.pos y₀)
  have ht2 : Tendsto (fun n : ℕ ↦ τ ^ (2 * n)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun n : ℕ ↦ (τ ^ 2) ^ n) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (sq_nonneg τ) (by nlinarith)
    simpa only [← pow_mul] using hsq
  have hb_const (y : β) : b₁ y / b₂ y = c := by
    have hbound_step (n : ℕ) {u v : ℝ} (hu : u ∈ Set.range (fun z ↦ b₁ z / b₂ z))
        (hv : v ∈ Set.range (fun z ↦ b₁ z / b₂ z)) :
        u ≤ (1 + τ ^ (2 * n) * S) * v := by
      rcases hspread n with ⟨m, M, hm, hbounds, hMS⟩
      rcases hu with ⟨zu, rfl⟩; rcases hv with ⟨zv, rfl⟩
      have hMm : M ≤ (1 + τ ^ (2 * n) * S) * m := (div_le_iff₀ hm).mp (by linarith)
      have hnn : 0 ≤ 1 + τ ^ (2 * n) * S := by
        have h0 : 0 < M / m := div_pos (hm.trans_le ((hbounds zu).1.trans (hbounds zu).2)) hm
        linarith
      exact (hbounds zu).2.trans (hMm.trans (mul_le_mul_of_nonneg_left (hbounds zv).1 hnn))
    have hlim : Tendsto (fun n : ℕ ↦ (1 + τ ^ (2 * n) * S) * c) atTop (𝓝 c) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).add (ht2.mul_const S)).mul_const c
    have hle : b₁ y / b₂ y ≤ c :=
      ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbound_step n ⟨y, rfl⟩ ⟨y₀, rfl⟩)
    have hlim2 : Tendsto (fun n : ℕ ↦ (1 + τ ^ (2 * n) * S) * (b₁ y / b₂ y)) atTop
        (𝓝 (b₁ y / b₂ y)) := by
      simpa using
        ((tendsto_const_nhds (x := (1 : ℝ))).add (ht2.mul_const S)).mul_const (b₁ y / b₂ y)
    have hge : c ≤ b₁ y / b₂ y :=
      ge_of_tendsto hlim2 (Eventually.of_forall fun n ↦ hbound_step n ⟨y₀, rfl⟩ ⟨y, rfl⟩)
    exact le_antisymm hle hge
  have hb_eq (y : β) : b₁ y = c * b₂ y := by
    rw [← hb_const y]; field_simp [(hb₂.pos y).ne']
  have ha_eq (x : α) : a₁ x = c⁻¹ * a₂ x := by
    rw [hfix₁.1, hfix₂.1, show b₁ = fun y ↦ c * b₂ y from funext hb_eq,
      rowScale_const_mul K ν b₂ hc]
  refine ⟨⟨c, hc, hb_eq, ha_eq⟩, ?_⟩
  simp only [tiltedPlan]
  congr 1
  funext ⟨x, y⟩
  rw [ha_eq x, hb_eq y]
  have : c⁻¹ * a₂ x * K (x, y) * (c * b₂ y) = a₂ x * K (x, y) * b₂ y := by field_simp [hc.ne']
  rw [this]

/-- **Geometric TV and KL marginal convergence of Sinkhorn iterations.**
Adapts [sinkhorn1964] to general probability spaces: the second marginal error of `sinkhornPlan n`
decays as `O(τ^{2n})` in total variation and as `O(τ^{4n})` in `klDiv`. -/
@[main_result, cite sinkhorn1964 "Theorem 1" (relation := generalizes)]
theorem sinkhornPlan_snd_tv_kl_le {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    (∀ s : Set β, MeasurableSet s →
      |((sinkhornPlan K μ ν b₀ n).map Prod.snd s).toReal - (ν s).toReal| ≤
        (1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) ∧
      (klDiv ((sinkhornPlan K μ ν b₀ n).map Prod.snd) ν).toReal ≤
        ((1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀) ^ 2 := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  rcases sinkhorn_snd_ratio_props hK μ ν hb₀ n with ⟨hg_meas, hg_pos, _, hg1⟩
  have hδ0 : 0 ≤ (1 - hK.kMin / hK.kMax) ^ (2 * n) * sinkhornInitSpread hK μ ν hb₀ :=
    mul_nonneg (pow_nonneg (sinkhorn_rate_nonneg hK) _) (sinkhornInitSpread_nonneg hK μ ν hb₀)
  rw [sinkhornPlan_snd_withDensity hK μ ν hb₀ n]
  exact withDensity_tv_kl_le hg_meas hg_pos hδ0 (sinkhornCol_step_bounds hK μ ν hb₀ n).2.1 hg1

/-- **Geometric TV and KL primal-plan convergence of Sinkhorn iterations.**
Adapts [peyre2019] Proposition 4.3 to general probability spaces: `sinkhornPlan n` converges to
`sinkhornLimitPlan` in total variation at rate `O(τ^{2n})` and in `klDiv` at rate `O(τ^{4n})`. -/
@[main_result, cite peyre2019 "Proposition 4.3" (relation := generalizes)]
theorem sinkhornPlan_tv_kl_le {K : α × β → ℝ} (hK : KernelBounds K)
    (μ : Measure α) (ν : Measure β) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {b₀ : β → ℝ} (hb₀ : BoundedPosMeasurable b₀) (n : ℕ) :
    let τ := 1 - hK.kMin / hK.kMax
    let R := sinkhornInitSpread hK μ ν hb₀ / (1 - τ ^ 2)
    let C := Real.exp (2 * R) * (2 * R)
    (∀ s : Set (α × β), MeasurableSet s →
      |((sinkhornPlan K μ ν b₀ n) s).toReal - (sinkhornLimitPlan K μ ν b₀ s).toReal| ≤
        C * τ ^ (2 * n)) ∧
      (klDiv (sinkhornPlan K μ ν b₀ n) (sinkhornLimitPlan K μ ν b₀)).toReal ≤
        (C * τ ^ (2 * n)) ^ 2 := by
  have : Nonempty α := Measure.nonempty_of_neZero μ
  have : Nonempty β := Measure.nonempty_of_neZero ν
  dsimp only
  let τ : ℝ := 1 - hK.kMin / hK.kMax
  let R : ℝ := sinkhornInitSpread hK μ ν hb₀ / (1 - τ ^ 2)
  let C : ℝ := Real.exp (2 * R) * (2 * R)
  have hτ0 : 0 ≤ τ := sinkhorn_rate_nonneg hK
  have hτ1 : τ < 1 := sinkhorn_rate_lt_one hK
  have hR0 : 0 ≤ R := div_nonneg (sinkhornInitSpread_nonneg hK μ ν hb₀)
    (sub_nonneg.mpr (by nlinarith))
  have hC0 : 0 ≤ C := mul_nonneg (Real.exp_pos _).le (by linarith)
  have hlog := sinkhornLimitCol_log_dist_le hK μ ν hb₀
  have h_b_log (y : β) :
      |Real.log (sinkhornCol K μ ν b₀ n y) - Real.log (sinkhornLimitCol K μ ν b₀ y)| ≤
        R * τ ^ (2 * n) := by
    have h1 := hlog.2.2 n y
    rwa [show ((1 - hK.kMin / hK.kMax) ^ 2) ^ n = τ ^ (2 * n) by rw [← pow_mul]] at h1
  have hb_n := sinkhornColBounded hK μ ν hb₀ n
  have ha_n := sinkhornRowBounded hK μ ν hb₀ n
  have hb_lim := sinkhornLimitColBounded hK μ ν hb₀
  have ha_lim := sinkhornLimitRowBounded hK μ ν hb₀
  have h_a_log (x : α) :
      |Real.log (sinkhornRow K μ ν b₀ n x) - Real.log (sinkhornLimitRow K μ ν b₀ x)| ≤
        R * τ ^ (2 * n) := by
    let e := R * τ ^ (2 * n)
    have hb_ratio_hi (y : β) :
        sinkhornCol K μ ν b₀ n y ≤ Real.exp e * sinkhornLimitCol K μ ν b₀ y := by
      have h1 : Real.log (sinkhornCol K μ ν b₀ n y) ≤ Real.log (sinkhornLimitCol K μ ν b₀ y) + e :=
        by linarith [(abs_le.mp (h_b_log y)).2]
      calc sinkhornCol K μ ν b₀ n y
          = Real.exp (Real.log (sinkhornCol K μ ν b₀ n y)) := (Real.exp_log (hb_n.pos y)).symm
        _ ≤ Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y) + e) := Real.exp_le_exp.mpr h1
        _ = Real.exp e * sinkhornLimitCol K μ ν b₀ y := by
            rw [Real.exp_add, Real.exp_log (hb_lim.pos y), mul_comm]
    have hb_ratio_lo (y : β) :
        Real.exp (-e) * sinkhornLimitCol K μ ν b₀ y ≤ sinkhornCol K μ ν b₀ n y := by
      have h1 : Real.log (sinkhornLimitCol K μ ν b₀ y) - e ≤ Real.log (sinkhornCol K μ ν b₀ n y) :=
        by linarith [(abs_le.mp (h_b_log y)).1]
      calc Real.exp (-e) * sinkhornLimitCol K μ ν b₀ y
          = Real.exp (Real.log (sinkhornLimitCol K μ ν b₀ y) - e) := by
            rw [Real.exp_sub, Real.exp_neg, Real.exp_log (hb_lim.pos y), div_eq_mul_inv, mul_comm]
        _ ≤ Real.exp (Real.log (sinkhornCol K μ ν b₀ n y)) := Real.exp_le_exp.mpr h1
        _ = sinkhornCol K μ ν b₀ n y := Real.exp_log (hb_n.pos y)
    have hZn := kernel_mul_integrable hK ν hb_n x
    have hZlim := kernel_mul_integrable hK ν hb_lim x
    have hZn_pos : 0 < ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν :=
      (mul_pos hK.hkMin hb_n.huMin).trans_le (kernel_mul_integral_pos hK ν hb_n x)
    have hZlim_pos : 0 < ∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν :=
      (mul_pos hK.hkMin hb_lim.huMin).trans_le (kernel_mul_integral_pos hK ν hb_lim x)
    have hZ_hi : ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν ≤
        Real.exp e * ∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono hZn (hZlim.const_mul _) fun y ↦ by
        rw [show Real.exp e * (K (x, y) * sinkhornLimitCol K μ ν b₀ y) =
            K (x, y) * (Real.exp e * sinkhornLimitCol K μ ν b₀ y) by ring]
        exact mul_le_mul_of_nonneg_left (hb_ratio_hi y) (hK.hkMin.le.trans (hK.le_K x y))
    have hZ_lo : Real.exp (-e) * ∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν ≤
        ∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν := by
      rw [← integral_const_mul]
      exact integral_mono (hZlim.const_mul _) hZn fun y ↦ by
        rw [show Real.exp (-e) * (K (x, y) * sinkhornLimitCol K μ ν b₀ y) =
            K (x, y) * (Real.exp (-e) * sinkhornLimitCol K μ ν b₀ y) by ring]
        exact mul_le_mul_of_nonneg_left (hb_ratio_lo y) (hK.hkMin.le.trans (hK.le_K x y))
    have ha_ratio_eq : sinkhornRow K μ ν b₀ n x / sinkhornLimitRow K μ ν b₀ x =
        (∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν) /
          (∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν) := by
      simp only [sinkhornRow, sinkhornLimitRow, rowScale]
      rw [inv_div_inv]
    rw [← Real.log_div (ha_n.pos x).ne' (ha_lim.pos x).ne', ha_ratio_eq]
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [neg_le, ← Real.log_inv, inv_div]
      calc Real.log ((∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν) /
            (∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν))
          ≤ Real.log (Real.exp e) := Real.log_le_log (div_pos hZn_pos hZlim_pos)
              ((div_le_iff₀ hZlim_pos).mpr hZ_hi)
        _ = e := Real.log_exp e
    · have hle : (∫ y, K (x, y) * sinkhornLimitCol K μ ν b₀ y ∂ν) /
          (∫ y, K (x, y) * sinkhornCol K μ ν b₀ n y ∂ν) ≤ Real.exp e := by
        rw [div_le_iff₀ hZn_pos]
        have := mul_le_mul_of_nonneg_left hZ_lo (Real.exp_pos e).le
        rwa [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
      exact (Real.log_le_log (div_pos hZlim_pos hZn_pos) hle).trans_eq (Real.log_exp e)
  let πLim := sinkhornLimitPlan K μ ν b₀
  have hπ_prob : IsProbabilityMeasure πLim := by
    have hfix := sinkhornLimit_fixedPoint hK μ ν hb₀
    exact ⟨by
      have hfst := congrArg (fun m ↦ m univ) hfix.2.2.map_fst
      simpa [Measure.map_apply measurable_fst MeasurableSet.univ] using hfst⟩
  let g : α × β → ℝ := fun p ↦
    (sinkhornRow K μ ν b₀ n p.1 * sinkhornCol K μ ν b₀ n p.2) /
      (sinkhornLimitRow K μ ν b₀ p.1 * sinkhornLimitCol K μ ν b₀ p.2)
  have hg_meas : Measurable g :=
    ((ha_n.measurable.comp measurable_fst).mul (hb_n.measurable.comp measurable_snd)).div
      ((ha_lim.measurable.comp measurable_fst).mul (hb_lim.measurable.comp measurable_snd))
  have hg_pos : ∀ p, 0 ≤ g p := fun p ↦
    div_nonneg (mul_nonneg (ha_n.pos p.1).le (hb_n.pos p.2).le)
      (mul_nonneg (ha_lim.pos p.1).le (hb_lim.pos p.2).le)
  have hg_bound (p : α × β) : |g p - 1| ≤ C * τ ^ (2 * n) := by
    let t := Real.log (g p)
    have hgp_pos : 0 < g p :=
      div_pos (mul_pos (ha_n.pos p.1) (hb_n.pos p.2))
        (mul_pos (ha_lim.pos p.1) (hb_lim.pos p.2))
    have ht_eq : t =
        (Real.log (sinkhornRow K μ ν b₀ n p.1) - Real.log (sinkhornLimitRow K μ ν b₀ p.1)) +
        (Real.log (sinkhornCol K μ ν b₀ n p.2) - Real.log (sinkhornLimitCol K μ ν b₀ p.2)) := by
      dsimp [t, g]
      rw [Real.log_div (mul_pos (ha_n.pos p.1) (hb_n.pos p.2)).ne'
        (mul_pos (ha_lim.pos p.1) (hb_lim.pos p.2)).ne',
        Real.log_mul (ha_n.pos p.1).ne' (hb_n.pos p.2).ne',
        Real.log_mul (ha_lim.pos p.1).ne' (hb_lim.pos p.2).ne']
      ring
    have ht_abs : |t| ≤ 2 * R * τ ^ (2 * n) := by
      rw [ht_eq]
      calc |_ + _| ≤ |Real.log (sinkhornRow K μ ν b₀ n p.1) -
            Real.log (sinkhornLimitRow K μ ν b₀ p.1)| +
            |Real.log (sinkhornCol K μ ν b₀ n p.2) -
              Real.log (sinkhornLimitCol K μ ν b₀ p.2)| := abs_add_le _ _
        _ ≤ R * τ ^ (2 * n) + R * τ ^ (2 * n) := add_le_add (h_a_log p.1) (h_b_log p.2)
        _ = 2 * R * τ ^ (2 * n) := by ring
    have ht_le_B : |t| ≤ 2 * R := by
      have hpow : τ ^ (2 * n) ≤ 1 := pow_le_one₀ hτ0 hτ1.le
      calc |t| ≤ 2 * R * τ ^ (2 * n) := ht_abs
        _ ≤ 2 * R * 1 := mul_le_mul_of_nonneg_left hpow (by linarith)
        _ = 2 * R := mul_one _
    have hexp_abs : |Real.exp t - 1| ≤ Real.exp (2 * R) * |t| := by
      rcases le_total 0 t with ht0 | ht0
      · have h1 : Real.exp t - 1 ≤ t * Real.exp t := by
          have hlog' : 1 - Real.exp (-t) ≤ t := by linarith [Real.add_one_le_exp (-t)]
          have hmul := mul_le_mul_of_nonneg_right hlog' (Real.exp_pos t).le
          rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
          linarith
        rw [abs_of_nonneg (sub_nonneg.mpr (Real.one_le_exp ht0)), abs_of_nonneg ht0]
        exact h1.trans (by
          rw [mul_comm t _]
          exact mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr ((le_abs_self t).trans ht_le_B)) ht0)
      · have h1 : 1 - Real.exp t ≤ -t := by linarith [Real.add_one_le_exp t]
        rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_one_iff.mpr ht0)), neg_sub,
          abs_of_nonpos ht0]
        calc 1 - Real.exp t ≤ -t := h1
          _ = 1 * (-t) := (one_mul _).symm
          _ ≤ Real.exp (2 * R) * (-t) := mul_le_mul_of_nonneg_right
              (Real.one_le_exp (by linarith)) (neg_nonneg.mpr ht0)
    rw [show g p = Real.exp t from (Real.exp_log hgp_pos).symm]
    calc |Real.exp t - 1| ≤ Real.exp (2 * R) * |t| := hexp_abs
      _ ≤ Real.exp (2 * R) * (2 * R * τ ^ (2 * n)) :=
          mul_le_mul_of_nonneg_left ht_abs (Real.exp_pos _).le
      _ = C * τ ^ (2 * n) := by dsimp [C]; ring
  have hwd : sinkhornPlan K μ ν b₀ n = πLim.withDensity (fun p ↦ ENNReal.ofReal (g p)) := by
    let h_lim : α × β → ℝ := fun p ↦
      sinkhornLimitRow K μ ν b₀ p.1 * K p * sinkhornLimitCol K μ ν b₀ p.2
    have h_lim_meas : Measurable (fun p ↦ ENNReal.ofReal (h_lim p)) :=
      ((ha_lim.measurable.comp measurable_fst).mul hK.measurable |>.mul
        (hb_lim.measurable.comp measurable_snd)).ennreal_ofReal
    refine Measure.ext fun s hs ↦ ?_
    rw [sinkhornPlan, tiltedPlan, withDensity_apply _ hs, show πLim =
      (μ.prod ν).withDensity (fun p ↦ ENNReal.ofReal (h_lim p)) from rfl,
      withDensity_apply _ hs, ← lintegral_indicator hs, ← lintegral_indicator hs,
      lintegral_withDensity_eq_lintegral_mul _ h_lim_meas (hg_meas.ennreal_ofReal.indicator hs)]
    refine lintegral_congr fun p ↦ ?_
    by_cases hp : p ∈ s
    · simp only [Pi.mul_apply, Set.indicator_of_mem hp]
      have h_lim_nn : 0 ≤ h_lim p :=
        mul_nonneg (mul_nonneg (ha_lim.pos p.1).le (hK.hkMin.le.trans (hK.le_K p.1 p.2)))
          (hb_lim.pos p.2).le
      rw [← ENNReal.ofReal_mul h_lim_nn]
      congr 1; dsimp [h_lim, g]
      field_simp [(ha_lim.pos p.1).ne', (hb_lim.pos p.2).ne']
    · simp [Pi.mul_apply, Set.indicator_of_notMem hp]
  have hg1 : ∫ p, g p ∂πLim = 1 := by
    have hg_int : Integrable g πLim := by
      refine Integrable.of_bound hg_meas.aestronglyMeasurable (1 + C * τ ^ (2 * n))
        (Eventually.of_forall fun p ↦ ?_)
      rw [Real.norm_of_nonneg (hg_pos p)]; linarith [(abs_le.mp (hg_bound p)).2]
    have h_eq : ∫⁻ p, ENNReal.ofReal (g p) ∂πLim =
        (πLim.withDensity (fun p ↦ ENNReal.ofReal (g p))) univ := by
      rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
    have hofReal : ENNReal.ofReal (∫ p, g p ∂πLim) = 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (Eventually.of_forall hg_pos), h_eq, ← hwd]
      have hprob := sinkhornPlan_isProbabilityMeasure hK μ ν hb₀ n
      exact measure_univ
    have h := congrArg ENNReal.toReal hofReal
    rwa [ENNReal.toReal_ofReal (integral_nonneg hg_pos), ENNReal.toReal_one] at h
  rw [hwd]
  exact withDensity_tv_kl_le hg_meas hg_pos (mul_nonneg hC0 (pow_nonneg hτ0 _)) hg_bound hg1

end MarginalsAndConvergence

section GibbsSpecialization

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- Gibbs kernel `exp (-c(x, y) / ε)` associated with a cost `c` and regularization `ε > 0`. -/
def gibbsKernel (c : α × β → ℝ) (ε : ℝ) (p : α × β) : ℝ :=
  Real.exp (-c p / ε)

/-- Uniform positive kernel bounds for `gibbsKernel c ε` under bounded measurable cost `|c| ≤ M`. -/
def gibbsKernelBounds {c : α × β → ℝ} (hc_meas : Measurable c)
    {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M) (hε : 0 < ε) :
    KernelBounds (gibbsKernel c ε) where
  measurable := (hc_meas.neg.div_const ε).exp
  kMin := Real.exp (-M / ε)
  kMax := Real.exp (M / ε)
  hkMin := Real.exp_pos _
  le_K x y := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hε.le)
    linarith [(abs_le.mp (hM x y)).2]
  K_le x y := by
    refine Real.exp_le_exp.mpr (div_le_div_of_nonneg_right ?_ hε.le)
    linarith [(abs_le.mp (hM x y)).1]

/-- **Schrödinger potentials on arbitrary measurable spaces.**
Adapts [peyre2019] Proposition 4.2 to arbitrary probability spaces `(α, μ)` and `(β, ν)`: for
bounded measurable cost `|c| ≤ M` and `ε > 0`, Sinkhorn yields bounded measurable potentials
`(φ_*, ψ_*)` solving the Schrödinger equations and coupling `(μ, ν)`. -/
@[main_result, cite peyre2019 "Proposition 4.2" (relation := generalizes)]
theorem gibbs_schrodinger_potentials_exist (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] {c : α × β → ℝ}
    (hc_meas : Measurable c) {M ε : ℝ} (hM : ∀ x y, |c (x, y)| ≤ M) (hε : 0 < ε) :
    ∃ φ : α → ℝ, ∃ ψ : β → ℝ,
      Measurable φ ∧ Measurable ψ ∧
      (∃ B : ℝ, (∀ x, |φ x| ≤ B) ∧ (∀ y, |ψ y| ≤ B)) ∧
      (∀ x, φ x = -ε * Real.log (∫ y, Real.exp ((ψ y - c (x, y)) / ε) ∂ν)) ∧
      (∀ y, ψ y = -ε * Real.log (∫ x, Real.exp ((φ x - c (x, y)) / ε) ∂μ)) ∧
      IsCoupling ((μ.prod ν).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp ((φ p.1 + ψ p.2 - c p) / ε)))) μ ν := by
  let hK := gibbsKernelBounds hc_meas hM hε
  let a := sinkhornLimitRow (gibbsKernel c ε) μ ν (fun _ ↦ 1)
  let b := sinkhornLimitCol (gibbsKernel c ε) μ ν (fun _ ↦ 1)
  have ha := sinkhornLimitRowBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hb := sinkhornLimitColBounded hK μ ν (boundedPosMeasurableOne (γ := β))
  have hfix := sinkhornLimit_fixedPoint hK μ ν (boundedPosMeasurableOne (γ := β))
  let φ : α → ℝ := fun x ↦ ε * Real.log (a x)
  let ψ : β → ℝ := fun y ↦ ε * Real.log (b y)
  have hφ_meas : Measurable φ := measurable_const.mul ha.measurable.log
  have hψ_meas : Measurable ψ := measurable_const.mul hb.measurable.log
  refine ⟨φ, ψ, hφ_meas, hψ_meas, ?_, ?_, ?_, ?_⟩
  · have : Nonempty α := Measure.nonempty_of_neZero μ
    have : Nonempty β := Measure.nonempty_of_neZero ν
    let B := ε * max (max |Real.log ha.uMin| |Real.log ha.uMax|)
      (max |Real.log hb.uMin| |Real.log hb.uMax|)
    refine ⟨B, fun x ↦ ?_, fun y ↦ ?_⟩
    · rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hlo : Real.log ha.uMin ≤ Real.log (a x) := Real.log_le_log ha.huMin (ha.le_u x)
      have hhi : Real.log (a x) ≤ Real.log ha.uMax := Real.log_le_log (ha.pos x) (ha.u_le x)
      have hm1 := le_max_left |Real.log ha.uMin| |Real.log ha.uMax|
      have hm2 := le_max_right |Real.log ha.uMin| |Real.log ha.uMax|
      have habs : |Real.log (a x)| ≤ max |Real.log ha.uMin| |Real.log ha.uMax| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log ha.uMin)],
          by linarith [le_abs_self (Real.log ha.uMax)]⟩
      exact habs.trans (le_max_left _ _)
    · rw [abs_mul, abs_of_pos hε]
      refine mul_le_mul_of_nonneg_left ?_ hε.le
      have hlo : Real.log hb.uMin ≤ Real.log (b y) := Real.log_le_log hb.huMin (hb.le_u y)
      have hhi : Real.log (b y) ≤ Real.log hb.uMax := Real.log_le_log (hb.pos y) (hb.u_le y)
      have hm1 := le_max_left |Real.log hb.uMin| |Real.log hb.uMax|
      have hm2 := le_max_right |Real.log hb.uMin| |Real.log hb.uMax|
      have habs : |Real.log (b y)| ≤ max |Real.log hb.uMin| |Real.log hb.uMax| :=
        abs_le.mpr ⟨by linarith [neg_abs_le (Real.log hb.uMin)],
          by linarith [le_abs_self (Real.log hb.uMax)]⟩
      exact habs.trans (le_max_right _ _)
  · intro x
    have ha_eq := congrFun hfix.1 x
    have hexp (y : β) : Real.exp ((ψ y - c (x, y)) / ε) = gibbsKernel c ε (x, y) * b y := by
      dsimp [ψ, gibbsKernel]
      rw [sub_div, mul_div_cancel_left₀ _ hε.ne', sub_eq_add_neg, Real.exp_add,
        Real.exp_log (hb.pos y), mul_comm]
      congr 1; rw [neg_div]
    simp_rw [hexp]
    have ha_inv : a x = (∫ y, gibbsKernel c ε (x, y) * b y ∂ν)⁻¹ := ha_eq
    dsimp [φ]; rw [ha_inv, Real.log_inv]; ring
  · intro y
    have hb_eq := congrFun hfix.2.1 y
    have hexp (x : α) : Real.exp ((φ x - c (x, y)) / ε) = gibbsKernel c ε (x, y) * a x := by
      dsimp [φ, gibbsKernel]
      rw [sub_div, mul_div_cancel_left₀ _ hε.ne', sub_eq_add_neg, Real.exp_add,
        Real.exp_log (ha.pos x), mul_comm]
      congr 1; rw [neg_div]
    simp_rw [hexp]
    have hb_inv : b y = (∫ x, gibbsKernel c ε (x, y) * a x ∂μ)⁻¹ := by
      simpa [colScale_eq] using hb_eq
    dsimp [ψ]; rw [hb_inv, Real.log_inv]; ring
  · have hcp := hfix.2.2
    have hplan_eq : (μ.prod ν).withDensity
        (fun p ↦ ENNReal.ofReal (Real.exp ((φ p.1 + ψ p.2 - c p) / ε))) =
        sinkhornLimitPlan (gibbsKernel c ε) μ ν (fun _ ↦ 1) := by
      rw [sinkhornLimitPlan, tiltedPlan]
      congr 1; funext ⟨x, y⟩; congr 1; dsimp [φ, ψ, gibbsKernel]
      rw [show (ε * Real.log (a x) + ε * Real.log (b y) - c (x, y)) / ε =
          Real.log (a x) + (-c (x, y) / ε) + Real.log (b y) by field_simp [hε.ne']; ring,
        Real.exp_add, Real.exp_add, Real.exp_log (ha.pos x), Real.exp_log (hb.pos y)]
    rwa [hplan_eq]

end GibbsSpecialization

end OptimizationDynamics.Transport
