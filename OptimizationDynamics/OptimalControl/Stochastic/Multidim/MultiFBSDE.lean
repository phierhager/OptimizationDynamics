/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEExistence
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.OptimalControl.Stochastic.Multidim.MultiBSDEEnergy
import OptimizationDynamics.Probability.Multidim.ItoFormulaSimple

/-! # Coupled Multidimensional FBSDEs: Peng–Wu Method of Continuation (`16.16`)

This module formalizes fully coupled `d`-dimensional, `m`-Brownian forward–backward stochastic
differential equations (FBSDEs) on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)`
carrying an `m`-dimensional orthogonal filtered Brownian system `W`
(`IsOrthogonalFilteredBrownian W ℱ μ`) and **arbitrary finite horizon `T : ℝ≥0`**:

* `dX_t = b(t, ω, X_t, Y_t, Z_t) dt + σ(t, ω, X_t, Y_t, Z_t) dW_t`, `X₀ = x₀`
* `-dY_t = f(t, ω, X_t, Y_t, Z_t) dt - Z_t dW_t`, `Y_T = g(ω, X_T)`.

## Main definitions

* `IsMultiCoupledFBSDESolution`: strong predictable `L²` solution `(X, Y, Z, bP, σP, fP, Y₀)`.
* `IsPengWuMonotone`: Peng–Wu (1999) monotonicity condition `(μ₁, β₁, β₂)` with `μ₁ > 0, β₁ > 0`.
* `MultiFBSDEData`: bundled predictable Lipschitz coefficients `(b, σ, f, g)`.

## Main results

* `multi_fbsde_monotone_apriori_le`: uniform-in-continuation-parameter `L²` a priori stability
  estimate for perturbed Peng–Wu monotone FBSDEs on **any** finite horizon `T : ℝ≥0`.
* `multi_fbsde_monotone_uniqueness`: global uniqueness on any finite horizon `T : ℝ≥0`.
* `existsUnique_multi_coupled_fbsde_monotone`: Peng–Wu (1999) Theorem 2.6 global existence and
  uniqueness on **any** finite horizon `T : ℝ≥0` via the method of continuation (`α = 0 → α = 1`).
* `existsUnique_multi_decoupled_fbsde`: decoupled special case (`b, σ` independent of `Y, Z` and
  `X_t` already given as a predictable `L²` process).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal RealInnerProductSpace BigOperators

namespace OptimizationDynamics.OptimalControl.Stochastic.Multidim

section Definitions

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Strong predictable `L²` solution of a fully coupled `d`-dimensional, `m`-Brownian FBSDE
with terminal coupling `g : Ω → MultiState d → MultiState d`. -/
structure IsMultiCoupledFBSDESolution (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b f : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d)
    (σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ))
    (g : Ω → MultiState d → MultiState d)
    (x₀ : Ω → MultiState d)
    (X Y : ℝ≥0 → Ω → MultiState d)
    (Z : Fin d → Fin m → PredictableL2 μ ℱ T)
    (bP fP : Fin d → PredictableL2 μ ℱ T)
    (σP : Fin d → Fin m → PredictableL2 μ ℱ T)
    (Y₀ : Ω → MultiState d) : Prop where
  Y₀_sm : StronglyMeasurable[ℱ 0] Y₀
  Y₀_mem : MemLp Y₀ 2 μ
  X_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T x₀ bP σP t ω
  Y_eq : ∀ᵐ ω ∂μ, ∀ t ≤ T, Y t ω = multiItoProcess hW T Y₀ (fun a ↦ -fP a) Z t ω
  Y_term : Y T =ᵐ[μ] fun ω ↦ g ω (X T ω)
  b_ae_prod : ∀ a : Fin d, ⇑(bP a) =ᵐ[(timeMeasureT T).prod μ]
    fun p ↦ b p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c j ↦ ⇑(Z c j) p) a
  σ_ae_prod : ∀ a j, ⇑(σP a j) =ᵐ[(timeMeasureT T).prod μ]
    fun p ↦ σ p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c k ↦ ⇑(Z c k) p) a j
  f_ae_prod : ∀ a : Fin d, ⇑(fP a) =ᵐ[(timeMeasureT T).prod μ]
    fun p ↦ f p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c j ↦ ⇑(Z c j) p) a
  b_ae_trim : ∀ a : Fin d, ⇑(bP a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun p ↦ b p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c j ↦ ⇑(Z c j) p) a
  σ_ae_trim : ∀ a j, ⇑(σP a j) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun p ↦ σ p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c k ↦ ⇑(Z c k) p) a j
  f_ae_trim : ∀ a : Fin d, ⇑(fP a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
    fun p ↦ f p.1 p.2 (X p.1 p.2) (Y p.1 p.2) (fun c j ↦ ⇑(Z c j) p) a

/-- Bundled predictable uniformly Lipschitz coefficients for a fully coupled `d`-dim FBSDE. -/
structure MultiFBSDEData (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) (T : ℝ≥0) (d m : ℕ) where
  /-- Forward drift coefficient `b(t, ω, x, y, z)`. -/
  b : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d
  /-- Forward diffusion matrix coefficient `σ(t, ω, x, y, z)`. -/
  σ : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)
  /-- Backward generator coefficient `f(t, ω, x, y, z)`. -/
  f : ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d
  /-- Terminal coupling map `g(ω, x)`. -/
  g : Ω → MultiState d → MultiState d
  /-- Common Lipschitz constant for `b, σ, f, g`. -/
  L : ℝ≥0
  b_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ b p.1 p.2 x y z)
  σ_sm : ∀ x y z a j, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 x y z a j)
  f_sm : ∀ x y z, StronglyMeasurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 x y z)
  g_sm : ∀ x, StronglyMeasurable[ℱ T] (fun ω ↦ g ω x)
  b_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
    ‖b t ω x₁ y₁ z₁ - b t ω x₂ y₂ z₂‖ ≤
      (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))
  σ_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
    Real.sqrt (frobNormSq fun a j ↦ σ t ω x₁ y₁ z₁ a j - σ t ω x₂ y₂ z₂ a j) ≤
      (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))
  f_lip : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
    ‖f t ω x₁ y₁ z₁ - f t ω x₂ y₂ z₂‖ ≤
      (L : ℝ) * (‖x₁ - x₂‖ + ‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))
  g_lip : ∀ ω x₁ x₂, ‖g ω x₁ - g ω x₂‖ ≤ (L : ℝ) * ‖x₁ - x₂‖
  b0_mem : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ b p.1 p.2 0 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ)
  σ0_mem : ∀ a j, MemLp (fun p : ℝ≥0 × Ω ↦ σ p.1 p.2 0 0 0 a j) 2 (trimMeasureT (μ := μ) T ℱ)
  f0_mem : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ f p.1 p.2 0 0 0 a) 2 (trimMeasureT (μ := μ) T ℱ)
  g0_mem : MemLp (fun ω ↦ g ω 0) 2 μ

/-- Peng–Wu (1999) monotonicity condition with constants `μ₁ > 0, β₁ > 0` (`β₂ ≥ 0`):
* `⟪x₁ - x₂, g(x₁) - g(x₂)⟫ ≥ μ₁ ‖x₁ - x₂‖²`
* `⟪x₁ - x₂, f₁ - f₂⟫ - ⟪y₁ - y₂, b₁ - b₂⟫ - ⟨z₁ - z₂, σ₁ - σ₂⟩_F ≥ β₁ ‖x₁ - x₂‖²`. -/
structure IsPengWuMonotone {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (μ₁ β₁ : ℝ) : Prop where
  μ₁_pos : 0 < μ₁
  β₁_pos : 0 < β₁
  g_mono : ∀ ω x₁ x₂, μ₁ * ‖x₁ - x₂‖ ^ 2 ≤ ⟪x₁ - x₂, D.g ω x₁ - D.g ω x₂⟫
  coeff_mono : ∀ t ω x₁ x₂ y₁ y₂ z₁ z₂,
    β₁ * ‖x₁ - x₂‖ ^ 2 ≤
      ⟪x₁ - x₂, D.f t ω x₁ y₁ z₁ - D.f t ω x₂ y₂ z₂⟫ -
      ⟪y₁ - y₂, D.b t ω x₁ y₁ z₁ - D.b t ω x₂ y₂ z₂⟫ -
      frobInner (fun a j ↦ z₁ a j - z₂ a j)
        (fun a j ↦ D.σ t ω x₁ y₁ z₁ a j - D.σ t ω x₂ y₂ z₂ a j)

/-- Homotopy interpolation of `D` at continuation parameter `α ∈ [0, 1]` with inhomogeneous shifts
`(b₀, σ₀, f₀, g₀)`:
* `b^α = α b + b₀`, `σ^α = α σ + σ₀`
* `f^α = α f + (1 - α) β₁ x + f₀`, `g^α = α g + (1 - α) μ₁ x + g₀`. -/
def MultiFBSDEData.shiftAt {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m) (μ₁ β₁ α : ℝ)
    (b₀ f₀ : Fin d → PredictableL2 μ ℱ T) (σ₀ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₀ : Ω → MultiState d) :
    (ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d) ×
    (ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → (Fin d → Fin m → ℝ)) ×
    (ℝ≥0 → Ω → MultiState d → MultiState d → (Fin d → Fin m → ℝ) → MultiState d) ×
    (Ω → MultiState d → MultiState d) :=
  (fun t ω x y z ↦ α • D.b t ω x y z + multiVecOf fun a ↦ ⇑(b₀ a) (t, ω),
   fun t ω x y z a j ↦ α * D.σ t ω x y z a j + ⇑(σ₀ a j) (t, ω),
   fun t ω x y z ↦ α • D.f t ω x y z + ((1 - α) * β₁) • x + multiVecOf fun a ↦ ⇑(f₀ a) (t, ω),
   fun ω x ↦ α • D.g ω x + ((1 - α) * μ₁) • x + g₀ ω)

/-- Complete product Hilbert space for Peng–Wu continuation:
`(X, Y, Z, X_T)` in `L²([0,T]×Ω) × L²([0,T]×Ω) × L²([0,T]×Ω) × L²(Ω)`. -/
abbrev MultiFBSDEState (μ : Measure Ω) (ℱ : Filtration ℝ≥0 mΩ) (T : ℝ≥0) (d m : ℕ) : Type _ :=
  WithLp 2 (WithLp 2 (Fin d → PredictableL2 μ ℱ T) ×
    WithLp 2 (WithLp 2 (Fin d → PredictableL2 μ ℱ T) ×
      WithLp 2 (WithLp 2 (Fin d → WithLp 2 (Fin m → PredictableL2 μ ℱ T)) ×
        Lp (MultiState d) 2 μ)))

omit [IsProbabilityMeasure μ] in
lemma multiFBSDEState_norm_sq {T : ℝ≥0} (u : MultiFBSDEState μ ℱ T d m) :
    ‖u‖ ^ 2 = (∑ a : Fin d, ‖u.ofLp.1 a‖ ^ 2) + (∑ a : Fin d, ‖u.ofLp.2.ofLp.1 a‖ ^ 2) +
      (∑ a : Fin d, ∑ j : Fin m, ‖u.ofLp.2.ofLp.2.ofLp.1 a j‖ ^ 2) +
      ‖u.ofLp.2.ofLp.2.ofLp.2‖ ^ 2 := by
  have h1 : ‖u‖ ^ 2 = ‖u.ofLp.1‖ ^ 2 + ‖u.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h2 : ‖u.ofLp.2‖ ^ 2 = ‖u.ofLp.2.ofLp.1‖ ^ 2 + ‖u.ofLp.2.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have h3 : ‖u.ofLp.2.ofLp.2‖ ^ 2 =
      ‖u.ofLp.2.ofLp.2.ofLp.1‖ ^ 2 + ‖u.ofLp.2.ofLp.2.ofLp.2‖ ^ 2 := by
    rw [WithLp.prod_norm_sq_eq_of_L2]; rfl
  have hX : ‖u.ofLp.1‖ ^ 2 = ∑ a : Fin d, ‖u.ofLp.1 a‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ _
  have hY : ‖u.ofLp.2.ofLp.1‖ ^ 2 = ∑ a : Fin d, ‖u.ofLp.2.ofLp.1 a‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have hZ : ‖u.ofLp.2.ofLp.2.ofLp.1‖ ^ 2 = ∑ a : Fin d, ‖u.ofLp.2.ofLp.2.ofLp.1 a‖ ^ 2 :=
    PiLp.norm_sq_eq_of_L2 _ _
  have hZa : ∀ a : Fin d, ‖u.ofLp.2.ofLp.2.ofLp.1 a‖ ^ 2 =
      ∑ j : Fin m, ‖u.ofLp.2.ofLp.2.ofLp.1 a j‖ ^ 2 := fun a ↦ PiLp.norm_sq_eq_of_L2 _ _
  rw [h1, h2, h3, hX, hY, hZ]; simp_rw [hZa]; ring

/-- Inhomogeneous perturbation norm squared for continuation steps. -/
def fbsdeShiftNormSq {T : ℝ≥0}
    (b₀ f₀ : Fin d → PredictableL2 μ ℱ T) (σ₀ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₀ : Ω → MultiState d) : ℝ :=
  (∑ a : Fin d, ‖b₀ a‖ ^ 2) + (∑ a : Fin d, ‖f₀ a‖ ^ 2) +
    (∑ a : Fin d, ∑ j : Fin m, ‖σ₀ a j‖ ^ 2) + ∫ ω, ‖g₀ ω‖ ^ 2 ∂μ

omit [IsProbabilityMeasure μ] in
lemma fbsdeShiftNormSq_nonneg {T : ℝ≥0}
    (b₀ f₀ : Fin d → PredictableL2 μ ℱ T) (σ₀ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₀ : Ω → MultiState d) : 0 ≤ fbsdeShiftNormSq b₀ f₀ σ₀ g₀ := by
  dsimp only [fbsdeShiftNormSq]
  positivity

end Definitions

/-! ### 2. Uniform-in-`α` Peng–Wu A Priori Estimate and Uniqueness -/

section APrioriAndUniqueness

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}

/-- Carathéodory strong measurability for a uniformly Lipschitz map `h : α → E → F` into a
metrizable space `F` with separable domain `E`. -/
lemma caratheodory_lip_stronglyMeasurable {α : Type*} {mα : MeasurableSpace α}
    {E F : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [TopologicalSpace.SeparableSpace E] [Nonempty E]
    [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]
    {h : α → E → F} {Φ : α → E} {K : ℝ} (hK : 0 ≤ K)
    (hh_sm : ∀ e, StronglyMeasurable[mα] (fun a ↦ h a e))
    (hh_lip : ∀ a e₁ e₂, ‖h a e₁ - h a e₂‖ ≤ K * dist e₁ e₂)
    (hΦ_m : Measurable[mα] Φ) :
    StronglyMeasurable[mα] (fun a ↦ h a (Φ a)) := by
  let _ : MeasurableSpace α := mα
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  classical
  let idx (n : ℕ) (a : α) : ℕ :=
    Nat.find (hu.exists_dist_lt (Φ a) (show (0 : ℝ) < 1 / (n + 1) by positivity))
  let g : ℕ → α → F := fun n a ↦ h a (u (idx n a))
  have hg_sm : ∀ n, StronglyMeasurable (g n) := fun n ↦ by
    have hidx_m : Measurable (idx n) := by
      refine measurable_to_countable' fun k ↦ ?_
      have heq : idx n ⁻¹' {k} =
          (Φ ⁻¹' Metric.ball (u k) (1 / (n + 1))) ∩
          ⋂ j < k, (Φ ⁻¹' Metric.ball (u j) (1 / (n + 1)))ᶜ := by
        ext a
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
          Set.mem_compl_iff, Metric.mem_ball, idx, Nat.find_eq_iff, not_lt]
      rw [heq]
      exact (hΦ_m Metric.isOpen_ball.measurableSet).inter
        (MeasurableSet.iInter fun j ↦ MeasurableSet.iInter fun _ ↦
          (hΦ_m Metric.isOpen_ball.measurableSet).compl)
    have hsep_n : TopologicalSpace.IsSeparable (Set.range (g n)) := by
      have : Set.range (g n) ⊆ ⋃ k : ℕ, Set.range (fun a ↦ h a (u k)) := by
        rintro _ ⟨a, rfl⟩; exact Set.mem_iUnion.mpr ⟨idx n a, a, rfl⟩
      exact (TopologicalSpace.IsSeparable.iUnion fun k ↦ (hh_sm (u k)).isSeparable_range).mono
        this
    refine stronglyMeasurable_iff_measurable_separable.mpr ⟨?_, hsep_n⟩
    refine measurable_of_isOpen fun U hU ↦ ?_
    have hpre : g n ⁻¹' U = ⋃ k : ℕ, (idx n ⁻¹' {k}) ∩ ((fun a ↦ h a (u k)) ⁻¹' U) := by
      ext a; simp [g]
    rw [hpre]
    exact MeasurableSet.iUnion fun k ↦
      (hidx_m (measurableSet_singleton k)).inter ((hh_sm (u k)).measurable hU.measurableSet)
  have hg_t : ∀ a, Tendsto (fun n ↦ g n a) atTop (𝓝 (h a (Φ a))) := fun a ↦ by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by
        have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul K
        simpa only [mul_zero] using this)
    have hd := Nat.find_spec (hu.exists_dist_lt (Φ a) (show (0 : ℝ) < 1 / (n + 1) by positivity))
    rw [dist_comm] at hd
    exact (hh_lip a (u (idx n a)) (Φ a)).trans (mul_le_mul_of_nonneg_left hd.le hK)
  exact stronglyMeasurable_of_tendsto atTop hg_sm (tendsto_pi_nhds.mpr hg_t)

/-- Explicit uniform constant `K(T, L, μ₁, β₁)` for the Peng–Wu a priori estimate. -/
def pengWuConst (T L : ℝ≥0) (μ₁ β₁ : ℝ) : ℝ :=
  let L' : ℝ := max (L : ℝ) (max μ₁ β₁)
  let ρ : ℝ := 2 + 2 * L' + 2 * L' ^ 2
  let C_bsde : ℝ := 4 * Real.exp (ρ * (T : ℝ)) * (1 + 4 * L' ^ 2)
  let γ : ℝ := min μ₁ β₁
  let ε : ℝ := γ / (4 * (C_bsde + 1))
  let C_x : ℝ := (4 / γ) * (γ / 4 + (2 * γ)⁻¹ + (4 * ε)⁻¹)
  C_x + C_bsde * (C_x + 1)

private lemma multi_fbsde_terminal_memLp {T : ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (D : MultiFBSDEData ℱ μ T d m)
    {μ₁ α : ℝ} {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀)
    (hx₀_mem : MemLp x₀ 2 μ) (X : ℝ≥0 → Ω → MultiState d)
    (bP : Fin d → PredictableL2 μ ℱ T) (σP : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₀ : Ω → MultiState d)
    (hXeq : ∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T x₀ bP σP t ω)
    (hg₀ : MemLp g₀ 2 μ) :
    MemLp (fun ω ↦ α • D.g ω (X T ω) + ((1 - α) * μ₁) • X T ω + g₀ ω) 2 μ := by
  have hX_mem : MemLp (X T) 2 μ := (multiItoProcess_memLp hW T hx₀_mem bP σP le_rfl).ae_eq
    (hXeq.mono fun ω h ↦ (h T le_rfl).symm)
  have hg_sm : StronglyMeasurable[ℱ T] (fun ω ↦ D.g ω (multiItoProcess hW T x₀ bP σP T ω)) :=
    caratheodory_lip_stronglyMeasurable D.L.coe_nonneg D.g_sm
      (fun ω x₁ x₂ ↦ by simpa [dist_eq_norm] using D.g_lip ω x₁ x₂)
      (multiItoProcess_stronglyAdapted hW T hx₀_sm bP σP T).measurable
  have hg_mem : MemLp (fun ω ↦ D.g ω (X T ω)) 2 μ := by
    refine (D.g0_mem.norm.add (hX_mem.norm.const_mul (D.L : ℝ))).mono'
      ((hg_sm.mono (ℱ.le T)).aestronglyMeasurable.congr
        (hXeq.mono fun ω h ↦ by dsimp only; rw [h T le_rfl]))
      (ae_of_all _ fun ω ↦ ?_)
    have htri := norm_add_le (D.g ω 0) (D.g ω (X T ω) - D.g ω 0)
    rw [add_sub_cancel] at htri
    have hl := D.g_lip ω (X T ω) 0; simp only [sub_zero] at hl
    exact htri.trans (add_le_add le_rfl hl)
  have h1 : MemLp (fun ω ↦ α • D.g ω (X T ω)) 2 μ := hg_mem.const_smul α
  have h2 : MemLp (fun ω ↦ ((1 - α) * μ₁) • X T ω) 2 μ := hX_mem.const_smul ((1 - α) * μ₁)
  exact (h1.add h2).add hg₀

omit [IsProbabilityMeasure μ] in
private lemma multi_fbsde_f_diff_sq_le {T : ℝ≥0} (D : MultiFBSDEData ℱ μ T d m)
    {β₁ α L' : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ_pos : 0 < β₁)
    (hL_le : (D.L : ℝ) ≤ L') (hβ_le : β₁ ≤ L')
    {f₁₀ f₂₀ δf : Fin d → PredictableL2 μ ℱ T} {p : ℝ≥0 × Ω}
    {x₁ x₂ Δx y : MultiState d} {z : Fin d → Fin m → ℝ}
    (hp : ∀ a : Fin d, ⇑(δf a) p = ⇑(f₁₀ a) p - ⇑(f₂₀ a) p) (hdx : x₁ - x₂ = Δx) :
    ‖(α • D.f p.1 p.2 x₁ y z + ((1 - α) * β₁) • x₁ + multiVecOf fun a ↦ ⇑(f₁₀ a) p) -
      (α • D.f p.1 p.2 x₂ y z + ((1 - α) * β₁) • x₂ + multiVecOf fun a ↦ ⇑(f₂₀ a) p)‖ ^ 2 ≤
      4 * L' ^ 2 * ‖Δx‖ ^ 2 + 2 * ∑ a : Fin d, (⇑(δf a) p) ^ 2 := by
  let v_lin := α • (D.f p.1 p.2 x₁ y z - D.f p.1 p.2 x₂ y z) + ((1 - α) * β₁) • (x₁ - x₂)
  let v_δ := multiVecOf fun a ↦ ⇑(δf a) p
  have hdiff_eq : (α • D.f p.1 p.2 x₁ y z + ((1 - α) * β₁) • x₁ +
        multiVecOf fun a ↦ ⇑(f₁₀ a) p) -
      (α • D.f p.1 p.2 x₂ y z + ((1 - α) * β₁) • x₂ + multiVecOf fun a ↦ ⇑(f₂₀ a) p) =
      v_lin + v_δ := by
    ext a
    simp only [v_lin, v_δ, PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      multiVecOf_apply, hp a]; ring
  rw [hdiff_eq]
  have hl := D.f_lip p.1 p.2 x₁ x₂ y y z z
  simp only [sub_self, norm_zero, frobNormSq_eq_sum_sq, sq, mul_zero, Finset.sum_const_zero,
    Real.sqrt_zero, add_zero] at hl
  have hlin : ‖v_lin‖ ≤ L' * ‖Δx‖ := by
    calc ‖v_lin‖ ≤ α * ‖D.f p.1 p.2 x₁ y z - D.f p.1 p.2 x₂ y z‖ +
            (1 - α) * β₁ * ‖x₁ - x₂‖ :=
          (norm_add_le _ _).trans (add_le_add
            (by rw [norm_smul, Real.norm_of_nonneg hα0])
            (by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hβ_pos.le)]))
      _ ≤ (α * (D.L : ℝ) + (1 - α) * β₁) * ‖x₁ - x₂‖ := by
          nlinarith [mul_le_mul_of_nonneg_left hl hα0]
      _ ≤ L' * ‖Δx‖ := by
          rw [← hdx]; exact mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
  have hsq := pow_le_pow_left₀ (norm_nonneg _)
    ((norm_add_le v_lin v_δ).trans (add_le_add hlin le_rfl)) 2
  have h2 : ‖v_δ‖ ^ 2 = ∑ a : Fin d, (⇑(δf a) p) ^ 2 := multiVecOf_norm_sq _
  have hsq' : (L' * ‖Δx‖ + ‖v_δ‖) ^ 2 ≤ 2 * L' ^ 2 * ‖Δx‖ ^ 2 + 2 * ‖v_δ‖ ^ 2 := by
    nlinarith [sq_nonneg (L' * ‖Δx‖ - ‖v_δ‖)]
  calc ‖v_lin + v_δ‖ ^ 2 ≤ (L' * ‖Δx‖ + ‖v_δ‖) ^ 2 := hsq
    _ ≤ 2 * L' ^ 2 * ‖Δx‖ ^ 2 + 2 * ‖v_δ‖ ^ 2 := hsq'
    _ = 2 * L' ^ 2 * ‖Δx‖ ^ 2 + 2 * ∑ a : Fin d, (⇑(δf a) p) ^ 2 := by rw [h2]
    _ ≤ 4 * L' ^ 2 * ‖Δx‖ ^ 2 + 2 * ∑ a : Fin d, (⇑(δf a) p) ^ 2 := by
        nlinarith [mul_nonneg (sq_nonneg L') (sq_nonneg ‖Δx‖)]

private lemma multi_fbsde_norm_pred_eq {T : ℝ≥0} (φ : Fin d → PredictableL2 μ ℱ T) :
    ∑ a : Fin d, ‖φ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, ∑ a : Fin d, (⇑(φ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure := by
  have hi : ∀ a : Fin d, Integrable (fun r ↦ ∫ ω, (⇑(φ a) (r, ω)) ^ 2 ∂μ)
      (timeMeasureT T) := fun a ↦
    (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (φ a) (φ a)).integral_prod_left.congr
      (ae_of_all _ fun r ↦ integral_congr_ae (ae_of_all _ fun ω ↦ by simp [sq]))
  have h1 : ∀ a : Fin d, ‖φ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, (⇑(φ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure := fun a ↦ by
    have h0 := scaleMultiPred_norm_sq_eq T 0 (φ a)
    have hsc : scaleMultiPred T 0 (φ a) = φ a := by
      apply Lp.ext
      filter_upwards [scaleMultiPred_coe_ae T 0 (φ a)] with p hp; simpa using hp
    simpa [hsc] using h0
  simp_rw [h1]
  change ∑ a : Fin d, ∫ r, (∫ ω, (⇑(φ a) (r, ω)) ^ 2 ∂μ) ∂(timeMeasureT T) =
    ∫ r, (∫ ω, ∑ a : Fin d, (⇑(φ a) (r, ω)) ^ 2 ∂μ) ∂(timeMeasureT T)
  rw [← int_finset_sum Finset.univ fun a _ ↦ hi a]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [ae_all_iff.mpr fun a ↦
    (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (φ a) (φ a)).prod_right_ae] with r hr
  exact (int_finset_sum Finset.univ fun a _ ↦
    (hr a).congr (ae_of_all _ fun ω ↦ (sq _).symm)).symm

private lemma multi_fbsde_norm_Z_eq {T : ℝ≥0} (ψ : Fin d → Fin m → PredictableL2 μ ℱ T) :
    ∑ a : Fin d, ∑ j : Fin m, ‖ψ a j‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, frobNormSq (fun a j ↦ ⇑(ψ a j) (r, ω)) ∂μ) ∂timeMeasure := by
  have hi : ∀ a j, Integrable (fun r ↦ ∫ ω, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ) (timeMeasureT T) :=
    fun a j ↦
      (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (ψ a j)
        (ψ a j)).integral_prod_left.congr
        (ae_of_all _ fun r ↦ integral_congr_ae (ae_of_all _ fun ω ↦ (sq _).symm))
  have h1 : ∀ a j, ‖ψ a j‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure := fun a j ↦ by
    have h0 := scaleMultiPred_norm_sq_eq T 0 (ψ a j)
    have hsc : scaleMultiPred T 0 (ψ a j) = ψ a j := by
      apply Lp.ext
      filter_upwards [scaleMultiPred_coe_ae T 0 (ψ a j)] with p hp; simpa using hp
    simpa [hsc] using h0
  simp_rw [h1]
  have hsum_j : ∀ a : Fin d,
      ∑ j : Fin m, ∫ r in Set.Ioc 0 T, (∫ ω, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ) ∂timeMeasure =
      ∫ r, ∑ j : Fin m, (∫ ω, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ) ∂(timeMeasureT T) :=
    fun a ↦ (int_finset_sum Finset.univ fun j _ ↦ hi a j).symm
  simp_rw [hsum_j]
  rw [← int_finset_sum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦ hi a j]
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
    (predictableL2_mul_integrable_Ioc (s := 0) le_rfl (ψ a j) (ψ a j)).prod_right_ae]
    with r hr
  have hsum_j' : ∀ a : Fin d,
      ∑ j : Fin m, ∫ ω, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ =
      ∫ ω, ∑ j : Fin m, (⇑(ψ a j) (r, ω)) ^ 2 ∂μ := fun a ↦
    (int_finset_sum Finset.univ fun j _ ↦
      (hr a j).congr (ae_of_all _ fun ω ↦ (sq _).symm)).symm
  simp_rw [hsum_j']
  rw [← int_finset_sum Finset.univ fun a _ ↦
    integrable_finsetSum Finset.univ fun j _ ↦
      (hr a j).congr (ae_of_all _ fun ω ↦ (sq _).symm)]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (frobNormSq_eq_sum_sq _).symm)

private lemma multi_fbsde_process_norm_eq {T : ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    {u₁₀ u₂₀ d₀ : Ω → MultiState d}
    (hu₁_sm : StronglyMeasurable[ℱ 0] u₁₀) (hu₂_sm : StronglyMeasurable[ℱ 0] u₂₀)
    (hd₀_sm : StronglyMeasurable[ℱ 0] d₀)
    (hu₁_mem : MemLp u₁₀ 2 μ) (hu₂_mem : MemLp u₂₀ 2 μ)
    (a₁ a₂ da : Fin d → PredictableL2 μ ℱ T) (s₁ s₂ ds : Fin d → Fin m → PredictableL2 μ ℱ T)
    (U₁ U₂ : ℝ≥0 → Ω → MultiState d)
    (hU₁ : ∀ᵐ ω ∂μ, ∀ r ≤ T, U₁ r ω = multiItoProcess hW T u₁₀ a₁ s₁ r ω)
    (hU₂ : ∀ᵐ ω ∂μ, ∀ r ≤ T, U₂ r ω = multiItoProcess hW T u₂₀ a₂ s₂ r ω)
    (hΔ : ∀ᵐ ω ∂μ, ∀ r ≤ T, U₁ r ω - U₂ r ω = multiItoProcess hW T d₀ da ds r ω) :
    ∑ a : Fin d, ‖(multiItoProcess_toPredictableL2 hW T hu₁_sm hu₁_mem a₁ s₁ a).toLp _ -
        (multiItoProcess_toPredictableL2 hW T hu₂_sm hu₂_mem a₂ s₂ a).toLp _‖ ^ 2 =
      ∫ r in Set.Ioc 0 T,
        (∫ ω, ‖multiItoProcess hW T d₀ da ds r ω‖ ^ 2 ∂μ) ∂timeMeasure := by
  let P₁ : Fin d → PredictableL2 μ ℱ T :=
    fun a ↦ (multiItoProcess_toPredictableL2 hW T hu₁_sm hu₁_mem a₁ s₁ a).toLp _
  let P₂ : Fin d → PredictableL2 μ ℱ T :=
    fun a ↦ (multiItoProcess_toPredictableL2 hW T hu₂_sm hu₂_mem a₂ s₂ a).toLp _
  let Δ := multiItoProcess hW T d₀ da ds
  rw [multi_fbsde_norm_pred_eq]
  have hsm_a : ∀ a : Fin d, StronglyMeasurable[ℱ.predictable]
      (fun p : ℝ≥0 × Ω ↦ (multiItoProcess hW T u₁₀ a₁ s₁ p.1 p.2 -
        multiItoProcess hW T u₂₀ a₂ s₂ p.1 p.2) a) := fun a ↦
    (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
      ((multiItoProcess_isStronglyPredictable hW T hu₁_sm a₁ s₁).sub
        (multiItoProcess_isStronglyPredictable hW T hu₂_sm a₂ s₂))
  have h_ae_a : ∀ a : Fin d, ⇑(P₁ a - P₂ a) =ᵐ[(timeMeasureT T).prod μ]
      fun p ↦ Δ p.1 p.2 a := fun a ↦ by
    have htrim : ⇑(P₁ a - P₂ a) =ᵐ[trimMeasureT (μ := μ) T ℱ]
        fun p ↦ (multiItoProcess hW T u₁₀ a₁ s₁ p.1 p.2 -
          multiItoProcess hW T u₂₀ a₂ s₂ p.1 p.2) a := by
      filter_upwards [Lp.coeFn_sub (P₁ a) (P₂ a),
        MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T hu₁_sm hu₁_mem a₁ s₁ a),
        MemLp.coeFn_toLp (multiItoProcess_toPredictableL2 hW T hu₂_sm hu₂_mem a₂ s₂ a)]
        with p hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2, PiLp.sub_apply]
    have hprod := ae_prod_of_ae_trim (Lp.stronglyMeasurable (P₁ a - P₂ a)) (hsm_a a) htrim
    filter_upwards [hprod, Measure.quasiMeasurePreserving_snd.ae hU₁,
      Measure.quasiMeasurePreserving_snd.ae hU₂,
      Measure.quasiMeasurePreserving_snd.ae hΔ,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
      with p hp hx1 hx2 hdx hrt
    rw [hp, ← hx1 p.1 hrt.2, ← hx2 p.1 hrt.2]
    exact congrArg (fun v : MultiState d ↦ v a) (hdx p.1 hrt.2)
  have hr_ae : ∀ a : Fin d, ∀ᵐ r ∂(timeMeasureT T), ∀ᵐ ω ∂μ,
      ⇑(P₁ a - P₂ a) (r, ω) = Δ r ω a := fun a ↦ by
    have hms : MeasurableSet {p : ℝ≥0 × Ω | ⇑(P₁ a - P₂ a) p = Δ p.1 p.2 a} :=
      measurableSet_eq_fun
        ((Lp.stronglyMeasurable (P₁ a - P₂ a)).mono ℱ.predictable_le_prod).measurable
        ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) a).comp_stronglyMeasurable
          ((multiItoProcess_isStronglyPredictable hW T hd₀_sm da ds).mono
            ℱ.predictable_le_prod)).measurable
    exact (Measure.ae_prod_iff_ae_ae hms).mp (h_ae_a a)
  refine setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp ?_)
  filter_upwards [ae_all_iff.mpr hr_ae] with r hr
  have h1 : (∫ ω, ∑ a : Fin d, (⇑(P₁ a - P₂ a) (r, ω)) ^ 2 ∂μ) =
      ∫ ω, ∑ a : Fin d, (Δ r ω a) ^ 2 ∂μ :=
    integral_congr_ae ((ae_all_iff.mpr hr).mono fun ω hω ↦
      Finset.sum_congr rfl fun a _ ↦ by rw [hω a])
  rw [h1]
  exact integral_congr_ae (ae_of_all _ fun ω ↦ (EuclideanSpace.real_norm_sq_eq _).symm)

private lemma multi_fbsde_step2_bsde_bound {T : ℝ≥0} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (D : MultiFBSDEData ℱ μ T d m)
    {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ)
    (b₁₀ f₁₀ b₂₀ f₂₀ : Fin d → PredictableL2 μ ℱ T)
    (σ₁₀ σ₂₀ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (g₁₀ g₂₀ : Ω → MultiState d) (hg₁₀_mem : MemLp g₁₀ 2 μ) (hg₂₀_mem : MemLp g₂₀ 2 μ)
    (X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d)
    (Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T)
    (b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T)
    (σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T)
    (Y₁₀ Y₂₀ : Ω → MultiState d)
    (hS₁ : let (b, σ, f, g) := D.shiftAt μ₁ β₁ α b₁₀ f₁₀ σ₁₀ g₁₀
           IsMultiCoupledFBSDESolution hW T b f σ g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : let (b, σ, f, g) := D.shiftAt μ₁ β₁ α b₂₀ f₂₀ σ₂₀ g₂₀
           IsMultiCoupledFBSDESolution hW T b f σ g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀)
    (XP₁ XP₂ YP₁ YP₂ : Fin d → PredictableL2 μ ℱ T)
    (hΔX_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, X₁ r ω - X₂ r ω =
      multiItoProcess hW T (0 : Ω → MultiState d) (fun a ↦ b₁P a - b₂P a)
        (fun a j ↦ σ₁P a j - σ₂P a j) r ω)
    (hΔY_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, Y₁ r ω - Y₂ r ω =
      multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
        (fun a j ↦ Z₁ a j - Z₂ a j) r ω)
    (hnorm_pred_eq : ∀ (φ : Fin d → PredictableL2 μ ℱ T),
      ∑ a : Fin d, ‖φ a‖ ^ 2 =
        ∫ r in Set.Ioc 0 T, (∫ ω, ∑ a : Fin d, (⇑(φ a) (r, ω)) ^ 2 ∂μ) ∂timeMeasure)
    (hnorm_Z_eq : ∀ (ψ : Fin d → Fin m → PredictableL2 μ ℱ T),
      ∑ a : Fin d, ∑ j : Fin m, ‖ψ a j‖ ^ 2 =
        ∫ r in Set.Ioc 0 T, (∫ ω, frobNormSq (fun a j ↦ ⇑(ψ a j) (r, ω)) ∂μ) ∂timeMeasure)
    (hΔX_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦
      multiItoProcess hW T (0 : Ω → MultiState d) (fun a ↦ b₁P a - b₂P a)
        (fun a j ↦ σ₁P a j - σ₂P a j) p.1 p.2 a) 2 ((timeMeasureT T).prod μ))
    (hΔY_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦
      multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
        (fun a j ↦ Z₁ a j - Z₂ a j) p.1 p.2 a) 2 ((timeMeasureT T).prod μ))
    (hXP_eq : ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, ‖multiItoProcess hW T (0 : Ω → MultiState d)
        (fun a ↦ b₁P a - b₂P a) (fun a j ↦ σ₁P a j - σ₂P a j) r ω‖ ^ 2 ∂μ) ∂timeMeasure)
    (hYP_eq : ∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, ‖multiItoProcess hW T (Y₁₀ - Y₂₀)
        (fun a ↦ -(f₁P a - f₂P a)) (fun a j ↦ Z₁ a j - Z₂ a j) r ω‖ ^ 2 ∂μ) ∂timeMeasure) :
    let L' : ℝ := max (D.L : ℝ) (max μ₁ β₁)
    let ρ : ℝ := 2 + 2 * L' + 2 * L' ^ 2
    let C_bsde : ℝ := 4 * Real.exp (ρ * (T : ℝ)) * (1 + 4 * L' ^ 2)
    (∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 ≤
      C_bsde * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
        fbsdeShiftNormSq (fun a ↦ b₁₀ a - b₂₀ a) (fun a ↦ f₁₀ a - f₂₀ a)
          (fun a j ↦ σ₁₀ a j - σ₂₀ a j) (fun ω ↦ g₁₀ ω - g₂₀ ω)) := by
  let L' : ℝ := max (D.L : ℝ) (max μ₁ β₁)
  let ρ : ℝ := 2 + 2 * L' + 2 * L' ^ 2
  let C_bsde : ℝ := 4 * Real.exp (ρ * (T : ℝ)) * (1 + 4 * L' ^ 2)
  have hL'_pos : 0 < L' := lt_of_lt_of_le hM.μ₁_pos
    ((le_max_left μ₁ β₁).trans (le_max_right _ _))
  have h_μ_le_L' : μ₁ ≤ L' := (le_max_left μ₁ β₁).trans (le_max_right _ _)
  have h_β_le_L' : β₁ ≤ L' := (le_max_right μ₁ β₁).trans (le_max_right _ _)
  have h_L_le_L' : (D.L : ℝ) ≤ L' := le_max_left _ _
  have hL'_nn : 0 ≤ L' := hL'_pos.le
  let δb : Fin d → PredictableL2 μ ℱ T := fun a ↦ b₁₀ a - b₂₀ a
  let δf : Fin d → PredictableL2 μ ℱ T := fun a ↦ f₁₀ a - f₂₀ a
  let δσ : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ σ₁₀ a j - σ₂₀ a j
  let δg : Ω → MultiState d := fun ω ↦ g₁₀ ω - g₂₀ ω
  let ΔX := multiItoProcess hW T (0 : Ω → MultiState d) (fun a ↦ b₁P a - b₂P a)
    (fun a j ↦ σ₁P a j - σ₂P a j)
  let ΔY := multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
    (fun a j ↦ Z₁ a j - Z₂ a j)
  let Ly' : ℝ≥0 := ⟨L', hL'_nn⟩
  let f1' : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
    fun t ω y z ↦ α • D.f t ω (X₁ t ω) y z + ((1 - α) * β₁) • X₁ t ω +
      multiVecOf fun a ↦ ⇑(f₁₀ a) (t, ω)
  let f2' : ℝ≥0 → Ω → MultiState d → (Fin d → Fin m → ℝ) → MultiState d :=
    fun t ω y z ↦ α • D.f t ω (X₂ t ω) y z + ((1 - α) * β₁) • X₂ t ω +
      multiVecOf fun a ↦ ⇑(f₂₀ a) (t, ω)
  have hB1 : IsMultiBSDESolution hW T f1'
      (fun ω ↦ α • D.g ω (X₁ T ω) + ((1 - α) * μ₁) • X₁ T ω + g₁₀ ω)
      Y₁ Z₁ f₁P Y₁₀ := ⟨hS₁.Y₀_sm, hS₁.Y₀_mem, hS₁.Y_eq, hS₁.Y_term, hS₁.f_ae_trim, hS₁.f_ae_prod⟩
  have hB2 : IsMultiBSDESolution hW T f2'
      (fun ω ↦ α • D.g ω (X₂ T ω) + ((1 - α) * μ₁) • X₂ T ω + g₂₀ ω)
      Y₂ Z₂ f₂P Y₂₀ := ⟨hS₂.Y₀_sm, hS₂.Y₀_mem, hS₂.Y_eq, hS₂.Y_term, hS₂.f_ae_trim, hS₂.f_ae_prod⟩
  have hf1_lip : ∀ s ω y₁ y₂ z₁ z₂,
      ‖f1' s ω y₁ z₁ - f1' s ω y₂ z₂‖ ≤
        (Ly' : ℝ) * ‖y₁ - y₂‖ + (Ly' : ℝ) * Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j) := by
    intro s ω y₁ y₂ z₁ z₂
    have heq : f1' s ω y₁ z₁ - f1' s ω y₂ z₂ =
        α • (D.f s ω (X₁ s ω) y₁ z₁ - D.f s ω (X₁ s ω) y₂ z₂) := by
      dsimp only [f1']; simp only [smul_sub]; abel
    rw [heq, norm_smul, Real.norm_of_nonneg hα0]
    have hl := D.f_lip s ω (X₁ s ω) (X₁ s ω) y₁ y₂ z₁ z₂
    simp only [sub_self, norm_zero, zero_add] at hl
    calc α * ‖D.f s ω (X₁ s ω) y₁ z₁ - D.f s ω (X₁ s ω) y₂ z₂‖
        ≤ 1 * ((D.L : ℝ) * (‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j))) :=
          mul_le_mul hα1 hl (norm_nonneg _) zero_le_one
      _ ≤ L' * (‖y₁ - y₂‖ + Real.sqrt (frobNormSq fun a j ↦ z₁ a j - z₂ a j)) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right h_L_le_L'
            (add_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))
      _ = _ := by rw [← mul_add]; rfl
  have hX1_mem : MemLp (X₁ T) 2 μ := (multiItoProcess_memLp hW T hx₀_mem b₁P σ₁P le_rfl).ae_eq
    (hS₁.X_eq.mono fun ω h ↦ (h T le_rfl).symm)
  have hX2_mem : MemLp (X₂ T) 2 μ := (multiItoProcess_memLp hW T hx₀_mem b₂P σ₂P le_rfl).ae_eq
    (hS₂.X_eq.mono fun ω h ↦ (h T le_rfl).symm)
  have hξ1_mem := multi_fbsde_terminal_memLp (μ₁ := μ₁) (α := α) hW D hx₀_sm hx₀_mem
    X₁ b₁P σ₁P g₁₀ hS₁.X_eq hg₁₀_mem
  have hξ2_mem := multi_fbsde_terminal_memLp (μ₁ := μ₁) (α := α) hW D hx₀_sm hx₀_mem
    X₂ b₂P σ₂P g₂₀ hS₂.X_eq hg₂₀_mem
  have hδf_int : Integrable (fun p : ℝ≥0 × Ω ↦
      ‖f1' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
        f2' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)‖ ^ 2)
      ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) := by
    have hXsq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔX p.1 p.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦ (hΔX_mem_prod a).integrable_sq).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, (ΔX p.1 p.2 a) ^ 2 = ‖ΔX p.1 p.2‖ ^ 2
          rw [EuclideanSpace.real_norm_sq_eq])
    have hfsq : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(δf a) p) ^ 2)
        ((timeMeasureT T).prod μ) :=
      (integrable_finsetSum Finset.univ fun a _ ↦
        predictableL2_mul_integrable_Ioc (s := 0) le_rfl (δf a) (δf a)).congr
        (ae_of_all _ fun p ↦ by
          change ∑ a : Fin d, ⇑(δf a) p * ⇑(δf a) p = ∑ a : Fin d, (⇑(δf a) p) ^ 2
          exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm)
    have hsm_δ : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
        ‖f1' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
          f2' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)‖ ^ 2)
        ((timeMeasureT T).prod μ) := by
      have hf_sm_p : ∀ (X : ℝ≥0 → Ω → MultiState d) (bP : Fin d → PredictableL2 μ ℱ T)
          (σP : Fin d → Fin m → PredictableL2 μ ℱ T),
          (∀ᵐ ω ∂μ, ∀ t ≤ T, X t ω = multiItoProcess hW T x₀ bP σP t ω) →
          AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦
            D.f p.1 p.2 (X p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p))
            ((timeMeasureT T).prod μ) := by
        intro X bP σP hXeq
        let E := MultiState d × MultiState d × (Fin d → Fin m → ℝ)
        let Φ : ℝ≥0 × Ω → E := fun p ↦
          (multiItoProcess hW T x₀ bP σP p.1 p.2,
           multiItoProcess hW T Y₂₀ (fun c ↦ -f₂P c) Z₂ p.1 p.2,
           fun b j ↦ ⇑(Z₂ b j) p)
        have hΦ_m : Measurable[ℱ.predictable] Φ := by
          let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
          exact (multiItoProcess_isStronglyPredictable hW T hx₀_sm bP σP).measurable.prodMk
            ((multiItoProcess_isStronglyPredictable hW T hS₂.Y₀_sm
              (fun c ↦ -f₂P c) Z₂).measurable.prodMk
              (Measurable.of_eval fun b ↦ Measurable.of_eval fun j ↦
                (Lp.stronglyMeasurable (Z₂ b j)).measurable))
        have hsm_c : StronglyMeasurable[ℱ.predictable]
            (fun p : ℝ≥0 × Ω ↦ D.f p.1 p.2 (Φ p).1 (Φ p).2.1 (Φ p).2.2) :=
          caratheodory_lip_stronglyMeasurable (E := E)
            (show 0 ≤ (D.L : ℝ) * (1 + 1 + Real.sqrt ((d * m : ℕ) : ℝ)) by positivity)
            (fun q : E ↦ D.f_sm q.1 q.2.1 q.2.2)
            (fun p (q₁ q₂ : E) ↦ by
              have hl := D.f_lip p.1 p.2 q₁.1 q₂.1 q₁.2.1 q₂.2.1 q₁.2.2 q₂.2.2
              have h1 : ‖q₁.1 - q₂.1‖ ≤ dist q₁ q₂ :=
                (dist_eq_norm q₁.1 q₂.1).symm.le.trans
                  (le_max_left (dist q₁.1 q₂.1) (dist q₁.2 q₂.2))
              have h2 : ‖q₁.2.1 - q₂.2.1‖ ≤ dist q₁ q₂ :=
                (dist_eq_norm q₁.2.1 q₂.2.1).symm.le.trans
                  ((le_max_left (dist q₁.2.1 q₂.2.1) (dist q₁.2.2 q₂.2.2)).trans
                    (le_max_right (dist q₁.1 q₂.1) (dist q₁.2 q₂.2)))
              have h3 : Real.sqrt (frobNormSq fun a j ↦ q₁.2.2 a j - q₂.2.2 a j) ≤
                  Real.sqrt ((d * m : ℕ) : ℝ) * dist q₁ q₂ := by
                rw [frobNormSq_eq_sum_sq]
                have hsum : ∑ a : Fin d, ∑ j : Fin m, (q₁.2.2 a j - q₂.2.2 a j) ^ 2 ≤
                    ((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2 := by
                  calc ∑ a : Fin d, ∑ j : Fin m, (q₁.2.2 a j - q₂.2.2 a j) ^ 2
                      ≤ ∑ _a : Fin d, ∑ _j : Fin m, (dist q₁ q₂) ^ 2 :=
                        Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun j _ ↦ by
                          have hd : |q₁.2.2 a j - q₂.2.2 a j| ≤ dist q₁ q₂ :=
                            ((dist_le_pi_dist (q₁.2.2 a) (q₂.2.2 a) j).trans
                              (dist_le_pi_dist q₁.2.2 q₂.2.2 a)).trans
                              ((le_max_right _ _).trans (le_max_right _ _))
                          have h := abs_le.mp hd
                          exact sq_le_sq' (by linarith) h.2
                    _ = ((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2 := by simp [Nat.cast_mul]; ring
                calc Real.sqrt _ ≤ Real.sqrt (((d * m : ℕ) : ℝ) * (dist q₁ q₂) ^ 2) :=
                      Real.sqrt_le_sqrt hsum
                  _ = Real.sqrt ((d * m : ℕ) : ℝ) * dist q₁ q₂ := by
                      rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq dist_nonneg]
              nlinarith [D.L.coe_nonneg])
            hΦ_m
        refine (hsm_c.mono ℱ.predictable_le_prod).aestronglyMeasurable.congr ?_
        filter_upwards [Measure.quasiMeasurePreserving_snd.ae hXeq,
          Measure.quasiMeasurePreserving_snd.ae hS₂.Y_eq,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with p hx hy hr
        dsimp only [Φ]; rw [← hx p.1 hr.2, ← hy p.1 hr.2]
      have h1 := hf_sm_p X₁ b₁P σ₁P hS₁.X_eq
      have h2 := hf_sm_p X₂ b₂P σ₂P hS₂.X_eq
      have hX1m : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X₁ p.1 p.2) ((timeMeasureT T).prod μ) :=
        ((multiItoProcess_isStronglyPredictable hW T hx₀_sm b₁P σ₁P).mono
          ℱ.predictable_le_prod).aestronglyMeasurable.congr
          (by filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS₁.X_eq,
                Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
                with p hx hr
              exact (hx p.1 hr.2).symm)
      have hX2m : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ X₂ p.1 p.2) ((timeMeasureT T).prod μ) :=
        ((multiItoProcess_isStronglyPredictable hW T hx₀_sm b₂P σ₂P).mono
          ℱ.predictable_le_prod).aestronglyMeasurable.congr
          (by filter_upwards [Measure.quasiMeasurePreserving_snd.ae hS₂.X_eq,
                Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
                with p hx hr
              exact (hx p.1 hr.2).symm)
      have hδm : AEStronglyMeasurable (fun p : ℝ≥0 × Ω ↦ multiVecOf fun a ↦ ⇑(δf a) p)
          ((timeMeasureT T).prod μ) :=
        ((EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp_aestronglyMeasurable
          (by
            let _ : MeasurableSpace (ℝ≥0 × Ω) := MeasurableSpace.prod inferInstance mΩ
            exact (Measurable.of_eval fun a ↦
              ((Lp.stronglyMeasurable (δf a)).mono ℱ.predictable_le_prod).measurable)
              |>.aestronglyMeasurable))
      have heq_f : (fun p : ℝ≥0 × Ω ↦
          f1' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
          f2' p.1 p.2 (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)) =ᵐ[(timeMeasureT T).prod μ]
          fun p ↦ α • (D.f p.1 p.2 (X₁ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
            D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)) +
            ((1 - α) * β₁) • (X₁ p.1 p.2 - X₂ p.1 p.2) + multiVecOf fun a ↦ ⇑(δf a) p := by
        filter_upwards [ae_all_iff.mpr fun a ↦
          ae_prod_of_ae_trim (Lp.stronglyMeasurable (δf a))
            ((Lp.stronglyMeasurable (f₁₀ a)).sub (Lp.stronglyMeasurable (f₂₀ a)))
            (Lp.coeFn_sub (f₁₀ a) (f₂₀ a))] with p hp
        ext a
        dsimp only [f1', f2']
        have hpa : ⇑(δf a) p = ⇑(f₁₀ a) p - ⇑(f₂₀ a) p := hp a
        simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          multiVecOf_apply, hpa]; ring
      have h_lin_m : AEStronglyMeasurable
          (fun p : ℝ≥0 × Ω ↦
            α • (D.f p.1 p.2 (X₁ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p) -
              D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun b j ↦ ⇑(Z₂ b j) p)) +
              ((1 - α) * β₁) • (X₁ p.1 p.2 - X₂ p.1 p.2)) ((timeMeasureT T).prod μ) :=
        ((h1.sub h2).const_smul α).add ((hX1m.sub hX2m).const_smul ((1 - α) * β₁))
      exact ((h_lin_m.add hδm).congr heq_f.symm).norm.pow 2
    refine (integrable_add_pt (hXsq.const_mul (4 * L' ^ 2)) (hfsq.const_mul 2)).mono' hsm_δ ?_
    filter_upwards [ae_all_iff.mpr fun a ↦
        ae_prod_of_ae_trim (Lp.stronglyMeasurable (δf a))
          ((Lp.stronglyMeasurable (f₁₀ a)).sub (Lp.stronglyMeasurable (f₂₀ a)))
          (Lp.coeFn_sub (f₁₀ a) (f₂₀ a)),
      Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)] with p hp hdx hrt
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact multi_fbsde_f_diff_sq_le (p := p) (f₁₀ := f₁₀) (f₂₀ := f₂₀) (δf := δf)
      (x₁ := X₁ p.1 p.2) (x₂ := X₂ p.1 p.2) (Δx := ΔX p.1 p.2) (y := Y₂ p.1 p.2)
      (z := fun b j ↦ ⇑(Z₂ b j) p)
      D hα0 hα1 hM.β₁_pos h_L_le_L' h_β_le_L' hp (hdx p.1 hrt.2)
  have hst := multi_bsde_stability_le hW (zero_le : (0 : ℝ≥0) ≤ T) (Ly := Ly') (Lz := Ly')
    (ρ := ρ) (by change 2 + 2 * L' + 2 * L' ^ 2 ≤ 2 + 2 * L' + 2 * L' ^ 2; exact le_rfl)
    hf1_lip hB1 hB2 hδf_int
  have hL_term : (1 / 2 : ℝ) * ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) ≤
      Real.exp (ρ * (0 : ℝ)) * (∫ ω, ‖Y₁ 0 ω - Y₂ 0 ω‖ ^ 2 ∂μ) +
      ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
        ∂timeMeasure := by
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hY_eq_r : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
            (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂timeMeasure ≥
        (1 / 2 : ℝ) * ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
          ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) := by
      rw [hYP_eq, hnorm_Z_eq]
      have hYsq : Integrable (fun r ↦ ∫ ω, ‖ΔY r ω‖ ^ 2 ∂μ) (timeMeasureT T) :=
        ((integrable_finsetSum Finset.univ fun a _ ↦ (hΔY_mem_prod a).integrable_sq).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (ΔY p.1 p.2 a) ^ 2 = ‖ΔY p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq]))
          |>.integral_prod_left
      have hZsq : Integrable (fun r ↦ ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          (timeMeasureT T) :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            predictableL2_mul_integrable_Ioc (s := 0) le_rfl (Z₁ a j - Z₂ a j) (Z₁ a j - Z₂ a j))
          |>.integral_prod_left
      dsimp only [ΔY] at hYsq
      rw [ge_iff_le]
      change (1 / 2 : ℝ) * ((∫ r, (∫ ω, ‖multiItoProcess hW T (Y₁₀ - Y₂₀)
          (fun a ↦ -(f₁P a - f₂P a)) (fun a j ↦ Z₁ a j - Z₂ a j) r ω‖ ^ 2 ∂μ) ∂(timeMeasureT T)) +
        ∫ r, (∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂(timeMeasureT T)) ≤
        ∫ r, Real.exp (ρ * (r : ℝ)) * ((∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
          (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
          ∂(timeMeasureT T)
      rw [← integral_add hYsq hZsq, ← integral_const_mul]
      have hYeq_r : ∀ r ≤ T, ∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ =
          ∫ ω, ‖multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
            (fun a j ↦ Z₁ a j - Z₂ a j) r ω‖ ^ 2 ∂μ := fun r hr ↦
        integral_congr_ae
          (hΔY_eq.mono fun ω hω ↦ congrArg (fun v : MultiState d ↦ ‖v‖ ^ 2) (hω r hr))
      refine integral_mono_ae ((hYsq.add hZsq).const_mul (1 / 2)) ?_ ?_
      · have htot : Integrable (fun r : ℝ≥0 ↦
            (∫ ω, ‖Y₁ r ω - Y₂ r ω‖ ^ 2 ∂μ) +
              (1 / 2 : ℝ) * ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ)
            (timeMeasureT T) :=
          (hYsq.add (hZsq.const_mul (1 / 2))).congr
            (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ by
              dsimp only [Pi.add_apply]; rw [hYeq_r r hr.2])
        refine (htot.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
          (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
            |>.aestronglyMeasurable).mul htot.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_))
          (norm_nonneg _)
        rw [abs_mul, abs_of_nonneg r.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        have he1 : 1 ≤ Real.exp (ρ * (r : ℝ)) := Real.one_le_exp (mul_nonneg hρ_nn r.coe_nonneg)
        rw [hYeq_r r hr.2]
        have hyn : 0 ≤ ∫ ω, ‖multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
            (fun a j ↦ Z₁ a j - Z₂ a j) r ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
        have hzn : 0 ≤ ∫ ω, frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ :=
          integral_nonneg fun _ ↦ frobNormSq_nonneg _
        nlinarith
    linarith [mul_nonneg (Real.exp_pos (ρ * (0 : ℝ))).le
      (integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖Y₁ 0 ω - Y₂ 0 ω‖)]
  have hR_term : Real.exp (ρ * (T : ℝ)) *
        (∫ ω, ‖(α • D.g ω (X₁ T ω) + ((1 - α) * μ₁) • X₁ T ω + g₁₀ ω) -
          (α • D.g ω (X₂ T ω) + ((1 - α) * μ₁) • X₂ T ω + g₂₀ ω)‖ ^ 2 ∂μ) +
      ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
        (∫ ω, ‖f1' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
          f2' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure ≤
      Real.exp (ρ * (T : ℝ)) * (2 * (1 + 4 * L' ^ 2)) *
        ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
          fbsdeShiftNormSq δb δf δσ δg) := by
    have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; positivity
    have hξ_bd : ∫ ω, ‖(α • D.g ω (X₁ T ω) + ((1 - α) * μ₁) • X₁ T ω + g₁₀ ω) -
          (α • D.g ω (X₂ T ω) + ((1 - α) * μ₁) • X₂ T ω + g₂₀ ω)‖ ^ 2 ∂μ ≤
        2 * L' ^ 2 * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖δg ω‖ ^ 2 ∂μ) := by
      have hX_sq : Integrable (fun ω ↦ ‖X₁ T ω - X₂ T ω‖ ^ 2) μ :=
        (hX1_mem.sub hX2_mem).norm.integrable_sq
      have hg_sq : Integrable (fun ω ↦ ‖δg ω‖ ^ 2) μ := (hg₁₀_mem.sub hg₂₀_mem).norm.integrable_sq
      rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hX_sq.const_mul _)
        (hg_sq.const_mul _)]
      refine integral_mono (hξ1_mem.sub hξ2_mem).norm.integrable_sq
        ((hX_sq.const_mul _).add (hg_sq.const_mul _)) fun ω ↦ ?_
      dsimp only [Pi.add_apply]
      have heq : (α • D.g ω (X₁ T ω) + ((1 - α) * μ₁) • X₁ T ω + g₁₀ ω) -
            (α • D.g ω (X₂ T ω) + ((1 - α) * μ₁) • X₂ T ω + g₂₀ ω) =
          (α • (D.g ω (X₁ T ω) - D.g ω (X₂ T ω)) + ((1 - α) * μ₁) • (X₁ T ω - X₂ T ω)) +
            δg ω := by dsimp only [δg]; simp only [smul_sub]; abel
      rw [heq]
      have hlin : ‖α • (D.g ω (X₁ T ω) - D.g ω (X₂ T ω)) +
            ((1 - α) * μ₁) • (X₁ T ω - X₂ T ω)‖ ≤ L' * ‖X₁ T ω - X₂ T ω‖ := by
        calc _ ≤ α * ‖D.g ω (X₁ T ω) - D.g ω (X₂ T ω)‖ + (1 - α) * μ₁ * ‖X₁ T ω - X₂ T ω‖ :=
              (norm_add_le _ _).trans (add_le_add
                (by rw [norm_smul, Real.norm_of_nonneg hα0])
                (by rw [norm_smul, Real.norm_of_nonneg (mul_nonneg (by linarith) hM.μ₁_pos.le)]))
          _ ≤ (α * (D.L : ℝ) + (1 - α) * μ₁) * ‖X₁ T ω - X₂ T ω‖ := by
              nlinarith [mul_le_mul_of_nonneg_left (D.g_lip ω (X₁ T ω) (X₂ T ω)) hα0]
          _ ≤ L' * ‖X₁ T ω - X₂ T ω‖ :=
              mul_le_mul_of_nonneg_right (by nlinarith) (norm_nonneg _)
      have htri := norm_add_le
        (α • (D.g ω (X₁ T ω) - D.g ω (X₂ T ω)) + ((1 - α) * μ₁) • (X₁ T ω - X₂ T ω)) (δg ω)
      have hsq := pow_le_pow_left₀ (norm_nonneg _) (htri.trans (add_le_add hlin le_rfl)) 2
      nlinarith [sq_nonneg (L' * ‖X₁ T ω - X₂ T ω‖ - ‖δg ω‖)]
    have hf_bd : ∫ r in Set.Ioc 0 T, Real.exp (ρ * (r : ℝ)) *
          (∫ ω, ‖f1' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f2' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) ∂timeMeasure ≤
        Real.exp (ρ * (T : ℝ)) *
          (4 * L' ^ 2 * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + 2 * (∑ a : Fin d, ‖δf a‖ ^ 2)) := by
      have hXsq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔX p.1 p.2‖ ^ 2) ((timeMeasureT T).prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦ (hΔX_mem_prod a).integrable_sq).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (ΔX p.1 p.2 a) ^ 2 = ‖ΔX p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq])
      have hfsq : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(δf a) p) ^ 2)
          ((timeMeasureT T).prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (δf a) (δf a)).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, ⇑(δf a) p * ⇑(δf a) p = ∑ a : Fin d, (⇑(δf a) p) ^ 2
            exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm)
      have hδ_int_e : Integrable (fun r : ℝ≥0 ↦ Real.exp (ρ * (r : ℝ)) *
          ∫ ω, ‖f1' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
            f2' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) (timeMeasureT T) := by
        have hbase : Integrable (fun r : ℝ≥0 ↦
            ∫ ω, ‖f1' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
              f2' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ) (timeMeasureT T) :=
          hδf_int.integral_prod_left
        refine (hbase.norm.const_mul (Real.exp (|ρ| * (T : ℝ)))).mono'
          (((Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe))
            |>.aestronglyMeasurable).mul hbase.aestronglyMeasurable)
          (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr ↦ ?_)
        rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ((le_abs_self _).trans ?_))
          (norm_nonneg _)
        rw [abs_mul, abs_of_nonneg r.coe_nonneg]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) (abs_nonneg ρ)
      calc _ ≤ ∫ r in Set.Ioc 0 T, Real.exp (ρ * (T : ℝ)) *
              (4 * L' ^ 2 * (∫ ω, ‖ΔX r ω‖ ^ 2 ∂μ) +
                2 * (∫ ω, ∑ a : Fin d, (⇑(δf a) (r, ω)) ^ 2 ∂μ)) ∂timeMeasure := by
            refine integral_mono_ae hδ_int_e
              (((hXsq.integral_prod_left.const_mul _).add
                (hfsq.integral_prod_left.const_mul _)).const_mul _) ?_
            have h_δf_ae : ∀ᵐ r ∂(timeMeasureT T), ∀ᵐ ω ∂μ, ∀ a : Fin d,
                ⇑(δf a) (r, ω) = ⇑(f₁₀ a) (r, ω) - ⇑(f₂₀ a) (r, ω) :=
              (ae_all_iff.mpr fun a ↦ (Measure.ae_prod_iff_ae_ae
                (measurableSet_eq_fun
                  ((Lp.stronglyMeasurable (δf a)).mono ℱ.predictable_le_prod).measurable
                  (((Lp.stronglyMeasurable (f₁₀ a)).sub (Lp.stronglyMeasurable (f₂₀ a))).mono
                    ℱ.predictable_le_prod).measurable)).mp
                (ae_prod_of_ae_trim (Lp.stronglyMeasurable (δf a))
                  ((Lp.stronglyMeasurable (f₁₀ a)).sub (Lp.stronglyMeasurable (f₂₀ a)))
                  (Lp.coeFn_sub (f₁₀ a) (f₂₀ a))))
                |>.mono fun r hr ↦ ae_all_iff.mpr hr
            filter_upwards [ae_restrict_mem measurableSet_Ioc, hδf_int.prod_right_ae,
              hXsq.prod_right_ae, hfsq.prod_right_ae, h_δf_ae] with r hr hi1 hi2 hi3 hdf
            have he_le : Real.exp (ρ * (r : ℝ)) ≤ Real.exp (ρ * (T : ℝ)) :=
              Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by exact_mod_cast hr.2) hρ_nn)
            have hinner : ∫ ω, ‖f1' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω)) -
                  f2' r ω (Y₂ r ω) (fun b j ↦ ⇑(Z₂ b j) (r, ω))‖ ^ 2 ∂μ ≤
                4 * L' ^ 2 * (∫ ω, ‖ΔX r ω‖ ^ 2 ∂μ) +
                  2 * (∫ ω, ∑ a : Fin d, (⇑(δf a) (r, ω)) ^ 2 ∂μ) := by
              rw [← integral_const_mul, ← integral_const_mul,
                ← integral_add (hi2.const_mul _) (hi3.const_mul _)]
              refine integral_mono_ae hi1 ((hi2.const_mul _).add (hi3.const_mul _)) ?_
              filter_upwards [hdf, hΔX_eq] with ω hω hdx
              exact multi_fbsde_f_diff_sq_le (p := (r, ω)) (f₁₀ := f₁₀) (f₂₀ := f₂₀) (δf := δf)
                (x₁ := X₁ r ω) (x₂ := X₂ r ω) (Δx := ΔX r ω) (y := Y₂ r ω)
                (z := fun b j ↦ ⇑(Z₂ b j) (r, ω))
                D hα0 hα1 hM.β₁_pos h_L_le_L' h_β_le_L' hω (hdx r hr.2)
            exact mul_le_mul he_le hinner (integral_nonneg fun _ ↦ sq_nonneg _)
              (Real.exp_pos _).le
        _ = Real.exp (ρ * (T : ℝ)) *
              (4 * L' ^ 2 * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
                2 * (∑ a : Fin d, ‖δf a‖ ^ 2)) := by
            rw [integral_const_mul]
            congr 1
            change ∫ r, (4 * L' ^ 2 * (∫ ω, ‖ΔX r ω‖ ^ 2 ∂μ) +
              2 * (∫ ω, ∑ a : Fin d, (⇑(δf a) (r, ω)) ^ 2 ∂μ)) ∂(timeMeasureT T) = _
            rw [integral_add (hXsq.integral_prod_left.const_mul _)
              (hfsq.integral_prod_left.const_mul _), integral_const_mul, integral_const_mul]
            dsimp only [ΔX]
            rw [hXP_eq, hnorm_pred_eq δf]; rfl
    have hξ_e := mul_le_mul_of_nonneg_left hξ_bd (Real.exp_pos (ρ * (T : ℝ))).le
    have hsum_bd : 2 * L' ^ 2 * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + 2 * (∫ ω, ‖δg ω‖ ^ 2 ∂μ) +
        (4 * L' ^ 2 * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + 2 * (∑ a : Fin d, ‖δf a‖ ^ 2)) ≤
        2 * (1 + 4 * L' ^ 2) *
          ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
            fbsdeShiftNormSq δb δf δσ δg) := by
      have hX_nn := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖X₁ T ω - X₂ T ω‖
      have hXP_nn : 0 ≤ ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hδb_nn : 0 ≤ ∑ a : Fin d, ‖δb a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hδf_nn : 0 ≤ ∑ a : Fin d, ‖δf a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hδσ_nn : 0 ≤ ∑ a : Fin d, ∑ j : Fin m, ‖δσ a j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have hδg_nn := integral_nonneg (μ := μ) fun ω ↦ sq_nonneg ‖δg ω‖
      dsimp only [fbsdeShiftNormSq]; nlinarith [sq_nonneg L']
    have hsum_e := mul_le_mul_of_nonneg_left hsum_bd (Real.exp_pos (ρ * (T : ℝ))).le
    calc Real.exp (ρ * (T : ℝ)) * _ + _
        ≤ Real.exp (ρ * (T : ℝ)) * (2 * L' ^ 2 * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
            2 * (∫ ω, ‖δg ω‖ ^ 2 ∂μ)) +
          Real.exp (ρ * (T : ℝ)) * (4 * L' ^ 2 * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
            2 * (∑ a : Fin d, ‖δf a‖ ^ 2)) := add_le_add hξ_e hf_bd
      _ = Real.exp (ρ * (T : ℝ)) * (2 * L' ^ 2 * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) +
            2 * (∫ ω, ‖δg ω‖ ^ 2 ∂μ) +
            (4 * L' ^ 2 * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
              2 * (∑ a : Fin d, ‖δf a‖ ^ 2))) := by ring
      _ ≤ _ := by linarith
  have hcomb : (1 / 2 : ℝ) * ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
        ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) ≤
      Real.exp (ρ * (T : ℝ)) * (2 * (1 + 4 * L' ^ 2)) *
        ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
          fbsdeShiftNormSq δb δf δσ δg) :=
    (hL_term.trans hst).trans hR_term
  change (∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 ≤
    4 * Real.exp (ρ * (T : ℝ)) * (1 + 4 * L' ^ 2) *
      ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
        fbsdeShiftNormSq δb δf δσ δg)
  linarith [hcomb]

/-- **Peng–Wu (1999) uniform-in-`α` `L²` a priori stability estimate (`16.16`, [pengwu1999]).**
For ANY continuation parameter `α ∈ [0, 1]`, ANY finite horizon `T : ℝ≥0`, and ANY two
solutions of the shifted `α`-interpolated system with identical initial condition `x₀`,
the full `L²` difference `𝔼‖ΔX_T‖² + ‖ΔX‖² + ‖ΔY‖² + ‖ΔZ‖²` is bounded by
`pengWuConst T D.L μ₁ β₁` times the perturbation norm squared
`fbsdeShiftNormSq (Δb₀, Δf₀, Δσ₀, Δg₀)`.

Adapted from [pengwu1999]: differs from Lemma 2.4 by giving an explicit, closed-form
continuation constant valid uniformly for all `α ∈ [0, 1]` on arbitrary finite horizons `T`. -/
@[main_result, cite pengwu1999
  "Lemma 2.4 and Theorem 2.6 (Method of continuation for coupled FBSDEs)"
  (relation := adapted)]
theorem multi_fbsde_monotone_apriori_le
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) {T : ℝ≥0}
    (D : MultiFBSDEData ℱ μ T d m) {μ₁ β₁ : ℝ} (hM : IsPengWuMonotone D μ₁ β₁)
    {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {x₀ : Ω → MultiState d} (hx₀_sm : StronglyMeasurable[ℱ 0] x₀) (hx₀_mem : MemLp x₀ 2 μ)
    {b₁₀ f₁₀ b₂₀ f₂₀ : Fin d → PredictableL2 μ ℱ T}
    {σ₁₀ σ₂₀ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {g₁₀ g₂₀ : Ω → MultiState d}
    (hg₁₀_mem : MemLp g₁₀ 2 μ) (hg₂₀_mem : MemLp g₂₀ 2 μ)
    {X₁ Y₁ X₂ Y₂ : ℝ≥0 → Ω → MultiState d}
    {Z₁ Z₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    {b₁P f₁P b₂P f₂P : Fin d → PredictableL2 μ ℱ T}
    {σ₁P σ₂P : Fin d → Fin m → PredictableL2 μ ℱ T}
    {Y₁₀ Y₂₀ : Ω → MultiState d}
    (hS₁ : let (b, σ, f, g) := D.shiftAt μ₁ β₁ α b₁₀ f₁₀ σ₁₀ g₁₀
      IsMultiCoupledFBSDESolution hW T b f σ g x₀ X₁ Y₁ Z₁ b₁P f₁P σ₁P Y₁₀)
    (hS₂ : let (b, σ, f, g) := D.shiftAt μ₁ β₁ α b₂₀ f₂₀ σ₂₀ g₂₀
      IsMultiCoupledFBSDESolution hW T b f σ g x₀ X₂ Y₂ Z₂ b₂P f₂P σ₂P Y₂₀) :
    let XP₁ : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₁P σ₁P a).toLp _
    let XP₂ : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (multiItoProcess_toPredictableL2 hW T hx₀_sm hx₀_mem b₂P σ₂P a).toLp _
    let YP₁ : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (multiItoProcess_toPredictableL2 hW T hS₁.Y₀_sm hS₁.Y₀_mem (fun c ↦ -f₁P c) Z₁ a).toLp _
    let YP₂ : Fin d → PredictableL2 μ ℱ T := fun a ↦
      (multiItoProcess_toPredictableL2 hW T hS₂.Y₀_sm hS₂.Y₀_mem (fun c ↦ -f₂P c) Z₂ a).toLp _
    (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + (∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
        (∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) + (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) ≤
      pengWuConst T D.L μ₁ β₁ *
        fbsdeShiftNormSq (fun a ↦ b₁₀ a - b₂₀ a) (fun a ↦ f₁₀ a - f₂₀ a)
          (fun a j ↦ σ₁₀ a j - σ₂₀ a j) (fun ω ↦ g₁₀ ω - g₂₀ ω) := by
  -- Step 1: exact monotonicity inequality via `multiItoProduct_expected_eq` applied to `⟨ΔX, ΔY⟩`.
  intro XP₁ XP₂ YP₁ YP₂
  have hL'_pos : 0 < max (D.L : ℝ) (max μ₁ β₁) := lt_of_lt_of_le hM.μ₁_pos
    ((le_max_left μ₁ β₁).trans (le_max_right _ _))
  set L' : ℝ := max (D.L : ℝ) (max μ₁ β₁)
  set ρ : ℝ := 2 + 2 * L' + 2 * L' ^ 2
  set C_bsde : ℝ := 4 * Real.exp (ρ * (T : ℝ)) * (1 + 4 * L' ^ 2)
  set γ : ℝ := min μ₁ β₁
  have hγ_pos : 0 < γ := lt_min hM.μ₁_pos hM.β₁_pos
  have hCb_pos : 0 < C_bsde := by positivity
  have h_μ_le_L' : μ₁ ≤ L' := (le_max_left μ₁ β₁).trans (le_max_right _ _)
  have h_β_le_L' : β₁ ≤ L' := (le_max_right μ₁ β₁).trans (le_max_right _ _)
  have h_L_le_L' : (D.L : ℝ) ≤ L' := le_max_left _ _
  have hL'_nn : 0 ≤ L' := hL'_pos.le
  -- Set up abbreviations for the shift differences.
  let δb : Fin d → PredictableL2 μ ℱ T := fun a ↦ b₁₀ a - b₂₀ a
  let δf : Fin d → PredictableL2 μ ℱ T := fun a ↦ f₁₀ a - f₂₀ a
  let δσ : Fin d → Fin m → PredictableL2 μ ℱ T := fun a j ↦ σ₁₀ a j - σ₂₀ a j
  let δg : Ω → MultiState d := fun ω ↦ g₁₀ ω - g₂₀ ω
  set S : ℝ := fbsdeShiftNormSq δb δf δσ δg
  have hS_nn : 0 ≤ S := fbsdeShiftNormSq_nonneg δb δf δσ δg
  -- Apply Itô product to `ΔX = X₁ - X₂` (with `ΔX₀ = 0`) and `ΔY = Y₁ - Y₂`.
  let ΔX := multiItoProcess hW T (0 : Ω → MultiState d) (fun a ↦ b₁P a - b₂P a)
    (fun a j ↦ σ₁P a j - σ₂P a j)
  let ΔY := multiItoProcess hW T (Y₁₀ - Y₂₀) (fun a ↦ -(f₁P a - f₂P a))
    (fun a j ↦ Z₁ a j - Z₂ a j)
  have hdual := multiItoProduct_expected_eq hW le_rfl
    (X₁₀ := (0 : Ω → MultiState d))
    stronglyMeasurable_const (hS₁.Y₀_sm.sub hS₂.Y₀_sm)
    MemLp.zero (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
    (fun a ↦ b₁P a - b₂P a) (fun a ↦ -(f₁P a - f₂P a))
    (fun a j ↦ σ₁P a j - σ₂P a j) (fun a j ↦ Z₁ a j - Z₂ a j)
  dsimp only at hdual
  have h0_zero : ∫ ω, ⟪(0 : Ω → MultiState d) ω, (Y₁₀ - Y₂₀) ω⟫ ∂μ = 0 := by simp
  rw [h0_zero, sub_zero] at hdual
  -- Compare `ΔX, ΔY` with `X₁ - X₂, Y₁ - Y₂` for all `t ≤ T` a.s.
  have hsub_drift : ∀ (u₁ u₂ : Fin d → PredictableL2 μ ℱ T) (a : Fin d), ∀ᵐ ω ∂μ, ∀ r ≤ T,
      scalarDriftMod T ℱ (u₁ a) r ω - scalarDriftMod T ℱ (u₂ a) r ω =
        scalarDriftMod T ℱ (u₁ a - u₂ a) r ω := fun u₁ u₂ a ↦ by
    have hprod := ae_prod_of_ae_trim
      ((Lp.stronglyMeasurable (u₁ a)).sub (Lp.stronglyMeasurable (u₂ a)))
      (Lp.stronglyMeasurable (u₁ a - u₂ a)) (Lp.coeFn_sub (u₁ a) (u₂ a)).symm
    have hsw := Measure.ae_ae_of_ae_prod
      (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
        |>.quasiMeasurePreserving.ae hprod)
    filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (u₁ a),
      scalarDriftMod_eq_setIntegral_all T ℱ (u₂ a),
      scalarDriftMod_eq_setIntegral_all T ℱ (u₁ a - u₂ a),
      memLp_time_slice_of_predictableL2 (u₁ a),
      memLp_time_slice_of_predictableL2 (u₂ a), hsw] with ω h1 h2 h3 hm1 hm2 hda r hr
    rw [h1 r hr, h2 r hr, h3 r hr,
      ← integral_sub ((hm1.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
        ((hm2.integrable one_le_two).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
    exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
      (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))
  have hΔX_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, X₁ r ω - X₂ r ω = ΔX r ω := by
    filter_upwards [hS₁.X_eq, hS₂.X_eq, ae_all_iff.mpr (hsub_drift b₁P b₂P),
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
        itoContinuousMod_sub_all hW T j (σ₁P a j) (σ₂P a j)] with ω hx1 hx2 hD hM r hr
    ext a
    rw [hx1 r hr, hx2 r hr]
    simp only [ΔX, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      PiLp.sub_apply, PiLp.add_apply]
    have hma : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ₁P a j) r ω) -
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ₂P a j) r ω) =
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (σ₁P a j - σ₂P a j) r ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hM a j r hr
    have h0a : (0 : Ω → MultiState d) ω a = 0 := rfl
    rw [h0a, zero_add]; linarith [hD a r hr]
  have hΔY_eq : ∀ᵐ ω ∂μ, ∀ r ≤ T, Y₁ r ω - Y₂ r ω = ΔY r ω := by
    have hDneg : ∀ a : Fin d, ∀ᵐ ω ∂μ, ∀ r ≤ T,
        scalarDriftMod T ℱ (-f₁P a) r ω - scalarDriftMod T ℱ (-f₂P a) r ω =
          scalarDriftMod T ℱ (-(f₁P a - f₂P a)) r ω := fun a ↦ by
      have htrim : (fun p : ℝ≥0 × Ω ↦ ⇑(-f₁P a) p - ⇑(-f₂P a) p) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun p ↦ ⇑(-(f₁P a - f₂P a)) p := by
        filter_upwards [Lp.coeFn_neg (f₁P a), Lp.coeFn_neg (f₂P a),
          Lp.coeFn_neg (f₁P a - f₂P a), Lp.coeFn_sub (f₁P a) (f₂P a)] with p hp1 hp2 hp3 hp4
        rw [hp1, hp2, hp3]; simp only [Pi.neg_apply]; rw [hp4, Pi.sub_apply]; ring
      have hprod := ae_prod_of_ae_trim
        ((Lp.stronglyMeasurable (-f₁P a)).sub (Lp.stronglyMeasurable (-f₂P a)))
        (Lp.stronglyMeasurable (-(f₁P a - f₂P a))) htrim
      have hsw := Measure.ae_ae_of_ae_prod
        (Measure.measurePreserving_swap (μ := μ) (ν := timeMeasureT T)
          |>.quasiMeasurePreserving.ae hprod)
      filter_upwards [scalarDriftMod_eq_setIntegral_all T ℱ (-f₁P a),
        scalarDriftMod_eq_setIntegral_all T ℱ (-f₂P a),
        scalarDriftMod_eq_setIntegral_all T ℱ (-(f₁P a - f₂P a)),
        memLp_time_slice_of_predictableL2 (-f₁P a),
        memLp_time_slice_of_predictableL2 (-f₂P a), hsw] with ω h1 h2 h3 hm1 hm2 hda r hr
      rw [h1 r hr, h2 r hr, h3 r hr,
        ← integral_sub ((hm1.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))
          ((hm2.integrable one_le_two).mono_measure
            (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl))]
      exact setIntegral_congr_ae measurableSet_Ioc ((ae_restrict_iff' measurableSet_Ioc).mp
        (ae_mono (Measure.restrict_mono (Set.Ioc_subset_Ioc_right hr) le_rfl) hda))
    filter_upwards [hS₁.Y_eq, hS₂.Y_eq, ae_all_iff.mpr hDneg,
      ae_all_iff.mpr fun a ↦ ae_all_iff.mpr fun j ↦
        itoContinuousMod_sub_all hW T j (Z₁ a j) (Z₂ a j)] with ω hy1 hy2 hD hM r hr
    ext a
    rw [hy1 r hr, hy2 r hr]
    simp only [ΔY, multiItoProcess, multiDriftProcess, multiItoIntegralAt_apply,
      PiLp.sub_apply, PiLp.add_apply, Pi.sub_apply]
    have hma : (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j) r ω) -
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₂ a j) r ω) =
        ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (Z₁ a j - Z₂ a j) r ω := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ hM a j r hr
    linarith [hD a r hr]
  -- Helper converting `∑_a ‖φ a‖²` on `trimMeasureT` into `∫₀ᵀ 𝔼 ∑_a (φ a)²`.
  have hnorm_pred_eq := @multi_fbsde_norm_pred_eq Ω mΩ μ _ ℱ d T
  have hnorm_Z_eq := @multi_fbsde_norm_Z_eq Ω mΩ μ _ ℱ m d T
  -- Helper matching `multiItoProcess` coordinate `L²` norms with `∫₀ᵀ 𝔼‖ΔX‖²` and `∫₀ᵀ 𝔼‖ΔY‖²`.
  have hΔX_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔX p.1 p.2 a) 2
      ((timeMeasureT T).prod μ) := fun a ↦
    multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      stronglyMeasurable_const MemLp.zero (fun c ↦ b₁P c - b₂P c) (fun c j ↦ σ₁P c j - σ₂P c j) a
  have hΔY_mem_prod : ∀ a : Fin d, MemLp (fun p : ℝ≥0 × Ω ↦ ΔY p.1 p.2 a) 2
      ((timeMeasureT T).prod μ) := fun a ↦
    multiItoProcess_memLp_prod hW (zero_le : (0 : ℝ≥0) ≤ T) le_rfl
      (hS₁.Y₀_sm.sub hS₂.Y₀_sm) (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
      (fun c ↦ -(f₁P c - f₂P c)) (fun c j ↦ Z₁ c j - Z₂ c j) a
  have hXP_eq : ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, ‖ΔX r ω‖ ^ 2 ∂μ) ∂timeMeasure :=
    multi_fbsde_process_norm_eq hW hx₀_sm hx₀_sm stronglyMeasurable_const hx₀_mem hx₀_mem
      b₁P b₂P (fun c ↦ b₁P c - b₂P c) σ₁P σ₂P (fun c j ↦ σ₁P c j - σ₂P c j)
      X₁ X₂ hS₁.X_eq hS₂.X_eq hΔX_eq
  have hYP_eq : ∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2 =
      ∫ r in Set.Ioc 0 T, (∫ ω, ‖ΔY r ω‖ ^ 2 ∂μ) ∂timeMeasure :=
    multi_fbsde_process_norm_eq hW hS₁.Y₀_sm hS₂.Y₀_sm (hS₁.Y₀_sm.sub hS₂.Y₀_sm)
      hS₁.Y₀_mem hS₂.Y₀_mem
      (fun c ↦ -f₁P c) (fun c ↦ -f₂P c) (fun c ↦ -(f₁P c - f₂P c))
      Z₁ Z₂ (fun c j ↦ Z₁ c j - Z₂ c j) Y₁ Y₂ hS₁.Y_eq hS₂.Y_eq hΔY_eq
  -- Step 1: Exact Peng–Wu monotonicity + Young inequality on `ΔX_T, ΔX, ΔY, ΔZ`.
  set ε : ℝ := γ / (4 * (C_bsde + 1))
  have hε_pos : 0 < ε := by positivity
  have hstep1 : (γ / 2) * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) ≤
      ε * ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) +
      ((2 * γ)⁻¹ + (4 * ε)⁻¹) * S := by
    have h_young_pair : ∀ (a : ℝ) (u v : MultiState d), 0 < a →
        ⟪u, v⟫ ≤ (a / 2) * ‖u‖ ^ 2 + (2 * a)⁻¹ * ‖v‖ ^ 2 := fun a u v ha ↦ by
      have hcs := real_inner_le_norm u v
      have hsq : 0 ≤ (Real.sqrt a * ‖u‖ - (Real.sqrt a)⁻¹ * ‖v‖) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have h2 : (Real.sqrt a)⁻¹ ^ 2 = a⁻¹ := by rw [inv_pow, h1]
      have h3 : Real.sqrt a * (Real.sqrt a)⁻¹ = 1 := mul_inv_cancel₀ (Real.sqrt_ne_zero'.mpr ha)
      have hinv : (2 * a)⁻¹ = (1 / 2 : ℝ) * a⁻¹ := by field_simp [ha.ne']
      have hexp : (Real.sqrt a * ‖u‖ - (Real.sqrt a)⁻¹ * ‖v‖) ^ 2 =
          a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2 := by
        calc _ = Real.sqrt a ^ 2 * ‖u‖ ^ 2 -
              2 * (Real.sqrt a * (Real.sqrt a)⁻¹) * ‖u‖ * ‖v‖ +
              (Real.sqrt a)⁻¹ ^ 2 * ‖v‖ ^ 2 := by ring
          _ = a * ‖u‖ ^ 2 - 2 * ‖u‖ * ‖v‖ + a⁻¹ * ‖v‖ ^ 2 := by rw [h1, h2, h3]; ring
      rw [hinv]; linarith
    have h_young_frob : ∀ (a : ℝ) (A B : Fin d → Fin m → ℝ), 0 < a →
        frobInner A B ≤ (4 * a)⁻¹ * frobNormSq A + a * frobNormSq B := fun a A B ha ↦ by
      dsimp only [frobInner, frobNormSq]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq : 0 ≤ ((2 * Real.sqrt a)⁻¹ * A i j - Real.sqrt a * B i j) ^ 2 := sq_nonneg _
      have h1 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
      have h2 : (2 * Real.sqrt a)⁻¹ ^ 2 = (4 * a)⁻¹ := by
        rw [inv_pow, mul_pow, h1]; norm_num
      have h3 : (2 * Real.sqrt a)⁻¹ * Real.sqrt a = 1 / 2 := by
        have hne : Real.sqrt a ≠ 0 := Real.sqrt_ne_zero'.mpr ha
        field_simp [hne]
      have hexp : ((2 * Real.sqrt a)⁻¹ * A i j - Real.sqrt a * B i j) ^ 2 =
          (4 * a)⁻¹ * (A i j) ^ 2 - A i j * B i j + a * (B i j) ^ 2 := by
        calc _ = (2 * Real.sqrt a)⁻¹ ^ 2 * (A i j) ^ 2 -
              2 * ((2 * Real.sqrt a)⁻¹ * Real.sqrt a) * (A i j * B i j) +
              Real.sqrt a ^ 2 * (B i j) ^ 2 := by ring
          _ = (4 * a)⁻¹ * (A i j) ^ 2 - A i j * B i j + a * (B i j) ^ 2 := by
              rw [h1, h2, h3]; ring
      linarith
    -- Terminal monotonicity bound:
    have hterm_bd : γ * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) -
        (γ / 2) * (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) - (2 * γ)⁻¹ * (∫ ω, ‖δg ω‖ ^ 2 ∂μ) ≤
        ∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ := by
      have hiX := ((multiItoProcess_memLp hW T hx₀_mem b₁P σ₁P le_rfl).sub
        (multiItoProcess_memLp hW T hx₀_mem b₂P σ₂P le_rfl))
      have hiΔ : Integrable (fun ω ↦ ⟪ΔX T ω, ΔY T ω⟫) μ :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          memLp_int_mul
            (multiState_memLp_coord (multiItoProcess_memLp hW T MemLp.zero _ _ le_rfl) a)
            (multiState_memLp_coord (multiItoProcess_memLp hW T (hS₁.Y₀_mem.sub hS₂.Y₀_mem)
              _ _ le_rfl) a))
          |>.congr (ae_of_all _ fun ω ↦ by
            dsimp only; rw [PiLp.inner_apply]
            exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _)
      have hX_sq : Integrable (fun ω ↦ ‖X₁ T ω - X₂ T ω‖ ^ 2) μ :=
        (hiX.ae_eq (by
          filter_upwards [hS₁.X_eq, hS₂.X_eq] with ω h1 h2
          exact by dsimp only [Pi.sub_apply]; rw [h1 T le_rfl, h2 T le_rfl]))
          |>.norm.integrable_sq
      have hδg_sq : Integrable (fun ω ↦ ‖δg ω‖ ^ 2) μ := (hg₁₀_mem.sub hg₂₀_mem).norm.integrable_sq
      have hsub_int : Integrable (fun ω ↦
          (γ / 2) * ‖X₁ T ω - X₂ T ω‖ ^ 2 - (2 * γ)⁻¹ * ‖δg ω‖ ^ 2) μ :=
        (hX_sq.const_mul (γ / 2)).sub (hδg_sq.const_mul (2 * γ)⁻¹)
      have hm := integral_mono_ae hsub_int hiΔ (by
          filter_upwards [hΔX_eq, hΔY_eq, hS₁.Y_term, hS₂.Y_term] with ω hdx hdy ht1 ht2
          rw [← hdx T le_rfl, ← hdy T le_rfl, ht1, ht2]
          have hgm := hM.g_mono ω (X₁ T ω) (X₂ T ω)
          have hgd : (α • D.g ω (X₁ T ω) + ((1 - α) * μ₁) • X₁ T ω + g₁₀ ω) -
              (α • D.g ω (X₂ T ω) + ((1 - α) * μ₁) • X₂ T ω + g₂₀ ω) =
              α • (D.g ω (X₁ T ω) - D.g ω (X₂ T ω)) +
                ((1 - α) * μ₁) • (X₁ T ω - X₂ T ω) + δg ω := by
            dsimp only [δg]; simp only [smul_sub]; abel
          rw [hgd, inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
            real_inner_self_eq_norm_sq]
          have hcomb : μ₁ * ‖X₁ T ω - X₂ T ω‖ ^ 2 ≤
              α * ⟪X₁ T ω - X₂ T ω, D.g ω (X₁ T ω) - D.g ω (X₂ T ω)⟫ +
              (1 - α) * μ₁ * ‖X₁ T ω - X₂ T ω‖ ^ 2 := by
            nlinarith [mul_le_mul_of_nonneg_left hgm hα0]
          have hy := h_young_pair γ (X₁ T ω - X₂ T ω) (-δg ω) hγ_pos
          rw [inner_neg_right, norm_neg] at hy
          have hγμ_x : γ * ‖X₁ T ω - X₂ T ω‖ ^ 2 ≤ μ₁ * ‖X₁ T ω - X₂ T ω‖ ^ 2 :=
            mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _)
          linarith)
      change ∫ ω, (γ / 2) * ‖X₁ T ω - X₂ T ω‖ ^ 2 - (2 * γ)⁻¹ * ‖δg ω‖ ^ 2 ∂μ ≤
        ∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ at hm
      rw [integral_sub (hX_sq.const_mul (γ / 2)) (hδg_sq.const_mul (2 * γ)⁻¹),
        integral_const_mul (γ / 2), integral_const_mul (2 * γ)⁻¹] at hm
      linarith
    -- Running monotonicity bound (upper bound on the Itô-product RHS):
    have hrun_bd :
        ∫ r in Set.Ioc 0 T, (∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure ≤
        -(γ / 2) * (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
        ε * ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
          ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) +
        ((2 * γ)⁻¹ * (∑ a : Fin d, ‖δf a‖ ^ 2) +
          (4 * ε)⁻¹ * ((∑ a : Fin d, ‖δb a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖δσ a j‖ ^ 2)) := by
      let μr : Measure ℝ≥0 := timeMeasure.restrict (Set.Ioc 0 T)
      have h_b_diff : ∀ a : Fin d, ⇑(b₁P a - b₂P a) =ᵐ[μr.prod μ]
          fun p ↦ α * (D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
            D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a) +
            ⇑(δb a) p := fun a ↦ by
        filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (b₁P a - b₂P a))
            ((Lp.stronglyMeasurable (b₁P a)).sub (Lp.stronglyMeasurable (b₂P a)))
            (Lp.coeFn_sub (b₁P a) (b₂P a)),
          ae_prod_of_ae_trim (Lp.stronglyMeasurable (δb a))
            ((Lp.stronglyMeasurable (b₁₀ a)).sub (Lp.stronglyMeasurable (b₂₀ a)))
            (Lp.coeFn_sub (b₁₀ a) (b₂₀ a)),
          hS₁.b_ae_prod a, hS₂.b_ae_prod a] with p hs hd h1 h2
        dsimp only [Pi.sub_apply] at hs hd
        rw [hs, hd, h1, h2]; simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
          multiVecOf_apply]; ring
      have h_σ_diff : ∀ a j, ⇑(σ₁P a j - σ₂P a j) =ᵐ[μr.prod μ]
          fun p ↦ α * (D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
            D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j) + ⇑(δσ a j) p :=
        fun a j ↦ by
          filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (σ₁P a j - σ₂P a j))
              ((Lp.stronglyMeasurable (σ₁P a j)).sub (Lp.stronglyMeasurable (σ₂P a j)))
              (Lp.coeFn_sub (σ₁P a j) (σ₂P a j)),
            ae_prod_of_ae_trim (Lp.stronglyMeasurable (δσ a j))
              ((Lp.stronglyMeasurable (σ₁₀ a j)).sub (Lp.stronglyMeasurable (σ₂₀ a j)))
              (Lp.coeFn_sub (σ₁₀ a j) (σ₂₀ a j)),
            hS₁.σ_ae_prod a j, hS₂.σ_ae_prod a j] with p hs hd h1 h2
          dsimp only [Pi.sub_apply] at hs hd
          rw [hs, hd, h1, h2]; ring
      have h_f_diff : ∀ a : Fin d, ⇑(-(f₁P a - f₂P a)) =ᵐ[μr.prod μ]
          fun p ↦ -(α * (D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) a -
            D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p) a) +
            (1 - α) * β₁ * (X₁ p.1 p.2 - X₂ p.1 p.2) a + ⇑(δf a) p) := fun a ↦ by
        have htrim : ⇑(-(f₁P a - f₂P a)) =ᵐ[trimMeasureT (μ := μ) T ℱ]
            fun p ↦ -(⇑(f₁P a) p - ⇑(f₂P a) p) := by
          filter_upwards [Lp.coeFn_neg (f₁P a - f₂P a), Lp.coeFn_sub (f₁P a) (f₂P a)]
            with p h1 h2
          dsimp only [Pi.neg_apply, Pi.sub_apply] at h1 h2
          rw [h1, h2]
        filter_upwards [ae_prod_of_ae_trim (Lp.stronglyMeasurable (-(f₁P a - f₂P a)))
            ((Lp.stronglyMeasurable (f₁P a)).sub (Lp.stronglyMeasurable (f₂P a))).neg htrim,
          ae_prod_of_ae_trim (Lp.stronglyMeasurable (δf a))
            ((Lp.stronglyMeasurable (f₁₀ a)).sub (Lp.stronglyMeasurable (f₂₀ a)))
            (Lp.coeFn_sub (f₁₀ a) (f₂₀ a)),
          hS₁.f_ae_prod a, hS₂.f_ae_prod a] with p hs hd h1 h2
        dsimp only [Pi.neg_apply, Pi.sub_apply] at hs hd
        rw [hs, hd, h1, h2]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul, multiVecOf_apply]; ring
      have h_Z_sub : ∀ a j, ⇑(Z₁ a j - Z₂ a j) =ᵐ[μr.prod μ]
          fun p ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p := fun a j ↦
        ae_prod_of_ae_trim (Lp.stronglyMeasurable (Z₁ a j - Z₂ a j))
          ((Lp.stronglyMeasurable (Z₁ a j)).sub (Lp.stronglyMeasurable (Z₂ a j)))
          (Lp.coeFn_sub (Z₁ a j) (Z₂ a j))
      have h_lhs_p : Integrable (fun p : ℝ≥0 × Ω ↦
          ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))
          (μr.prod μ) := by
        have i1 : Integrable (fun p : ℝ≥0 × Ω ↦
            ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫) (μr.prod μ) :=
          (integrable_finsetSum Finset.univ fun a _ ↦
            memLp_int_mul (hΔX_mem_prod a) (predictableL2_memLp_prod (-(f₁P a - f₂P a)))).congr
            (ae_of_all _ fun p ↦ by
              change ∑ a : Fin d, ΔX p.1 p.2 a * ⇑(-(f₁P a - f₂P a)) p =
                ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫
              rw [PiLp.inner_apply]
              exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
        have i2 : Integrable (fun p : ℝ≥0 × Ω ↦
            ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫) (μr.prod μ) :=
          (integrable_finsetSum Finset.univ fun a _ ↦
            memLp_int_mul (predictableL2_memLp_prod (b₁P a - b₂P a)) (hΔY_mem_prod a)).congr
            (ae_of_all _ fun p ↦ by
              change ∑ a : Fin d, ⇑(b₁P a - b₂P a) p * ΔY p.1 p.2 a =
                ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫
              rw [PiLp.inner_apply]
              exact Finset.sum_congr rfl fun a _ ↦ by simp [multiVecOf_apply, mul_comm])
        have i3 : Integrable (fun p : ℝ≥0 × Ω ↦
            frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p))
            (μr.prod μ) :=
          integrable_finsetSum Finset.univ fun a _ ↦
            integrable_finsetSum Finset.univ fun j _ ↦
              predictableL2_mul_integrable_Ioc (s := 0) le_rfl (σ₁P a j - σ₂P a j) (Z₁ a j - Z₂ a j)
        exact (i1.add i2).add i3
      have hXsq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔX p.1 p.2‖ ^ 2) (μr.prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦ (hΔX_mem_prod a).integrable_sq).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (ΔX p.1 p.2 a) ^ 2 = ‖ΔX p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq])
      have hYsq : Integrable (fun p : ℝ≥0 × Ω ↦ ‖ΔY p.1 p.2‖ ^ 2) (μr.prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦ (hΔY_mem_prod a).integrable_sq).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, (ΔY p.1 p.2 a) ^ 2 = ‖ΔY p.1 p.2‖ ^ 2
            rw [EuclideanSpace.real_norm_sq_eq])
      have hZsq : Integrable (fun p : ℝ≥0 × Ω ↦
          frobNormSq (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p)) (μr.prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            predictableL2_mul_integrable_Ioc (s := 0) le_rfl (Z₁ a j - Z₂ a j) (Z₁ a j - Z₂ a j)
      have hfsq : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(δf a) p) ^ 2) (μr.prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (δf a) (δf a)).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, ⇑(δf a) p * ⇑(δf a) p = ∑ a : Fin d, (⇑(δf a) p) ^ 2
            exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm)
      have hbsq : Integrable (fun p : ℝ≥0 × Ω ↦ ∑ a : Fin d, (⇑(δb a) p) ^ 2) (μr.prod μ) :=
        (integrable_finsetSum Finset.univ fun a _ ↦
          predictableL2_mul_integrable_Ioc (s := 0) le_rfl (δb a) (δb a)).congr
          (ae_of_all _ fun p ↦ by
            change ∑ a : Fin d, ⇑(δb a) p * ⇑(δb a) p = ∑ a : Fin d, (⇑(δb a) p) ^ 2
            exact Finset.sum_congr rfl fun a _ ↦ (sq _).symm)
      have hσsq : Integrable (fun p : ℝ≥0 × Ω ↦
          frobNormSq (fun a j ↦ ⇑(δσ a j) p)) (μr.prod μ) :=
        integrable_finsetSum Finset.univ fun a _ ↦
          integrable_finsetSum Finset.univ fun j _ ↦
            predictableL2_mul_integrable_Ioc (s := 0) le_rfl (δσ a j) (δσ a j)
      have h_rhs_p := integrable_add_pt
        (integrable_add_pt (hXsq.const_mul (-(γ / 2)))
          ((integrable_add_pt hYsq hZsq).const_mul ε))
        (integrable_add_pt (hfsq.const_mul (2 * γ)⁻¹)
          ((integrable_add_pt hbsq hσsq).const_mul (4 * ε)⁻¹))
      have hm := integral_mono_ae h_lhs_p h_rhs_p (by
        filter_upwards [ae_all_iff.mpr h_b_diff, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (h_σ_diff a),
          ae_all_iff.mpr h_f_diff, ae_all_iff.mpr fun a ↦ ae_all_iff.mpr (h_Z_sub a),
          Measure.quasiMeasurePreserving_snd.ae hΔX_eq,
          Measure.quasiMeasurePreserving_snd.ae hΔY_eq,
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)]
          with p hb hσ hf hZ hdx hdy hrt
        have hcm := hM.coeff_mono p.1 p.2 (X₁ p.1 p.2) (X₂ p.1 p.2) (Y₁ p.1 p.2) (Y₂ p.1 p.2)
          (fun c j ↦ ⇑(Z₁ c j) p) (fun c j ↦ ⇑(Z₂ c j) p)
        have h1_eq : ⟪ΔX p.1 p.2, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) p⟫ =
            -α * ⟪X₁ p.1 p.2 - X₂ p.1 p.2,
              D.f p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
              D.f p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ -
            (1 - α) * β₁ * ‖X₁ p.1 p.2 - X₂ p.1 p.2‖ ^ 2 +
            ⟪X₁ p.1 p.2 - X₂ p.1 p.2, -multiVecOf fun a ↦ ⇑(δf a) p⟫ := by
          rw [← hdx p.1 hrt.2, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply,
            EuclideanSpace.real_norm_sq_eq]
          simp only [RCLike.inner_apply, conj_trivial, multiVecOf_apply, PiLp.neg_apply,
            PiLp.sub_apply, Finset.mul_sum]
          rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hf a]; simp only [PiLp.sub_apply]; ring
        have h2_eq : ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) p, ΔY p.1 p.2⟫ =
            α * ⟪Y₁ p.1 p.2 - Y₂ p.1 p.2,
              D.b p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c j ↦ ⇑(Z₁ c j) p) -
              D.b p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c j ↦ ⇑(Z₂ c j) p)⟫ +
            ⟪multiVecOf fun a ↦ ⇑(δb a) p, Y₁ p.1 p.2 - Y₂ p.1 p.2⟫ := by
          rw [← hdy p.1 hrt.2, PiLp.inner_apply, PiLp.inner_apply, PiLp.inner_apply]
          simp only [RCLike.inner_apply, conj_trivial, multiVecOf_apply, PiLp.sub_apply,
            Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [hb a]; ring
        have h3_eq : frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p) =
            α * frobInner (fun a j ↦ ⇑(Z₁ a j) p - ⇑(Z₂ a j) p)
              (fun a j ↦ D.σ p.1 p.2 (X₁ p.1 p.2) (Y₁ p.1 p.2) (fun c k ↦ ⇑(Z₁ c k) p) a j -
                D.σ p.1 p.2 (X₂ p.1 p.2) (Y₂ p.1 p.2) (fun c k ↦ ⇑(Z₂ c k) p) a j) +
            frobInner (fun a j ↦ ⇑(δσ a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p) := by
          dsimp only [frobInner]
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [hσ a j, hZ a j]; ring
        have hyf := h_young_pair γ (X₁ p.1 p.2 - X₂ p.1 p.2) (-multiVecOf fun a ↦ ⇑(δf a) p) hγ_pos
        rw [norm_neg, multiVecOf_norm_sq] at hyf
        have hyb := h_young_pair (2 * ε) (Y₁ p.1 p.2 - Y₂ p.1 p.2) (multiVecOf fun a ↦ ⇑(δb a) p)
          (by positivity)
        rw [real_inner_comm, multiVecOf_norm_sq] at hyb
        have hyσ := h_young_frob ε (fun a j ↦ ⇑(δσ a j) p) (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) p) hε_pos
        have hγβ : γ ≤ β₁ := min_le_right _ _
        have hcoef : (2 * (2 * ε))⁻¹ = (4 * ε)⁻¹ := by ring
        have hcoef2 : 2 * ε / 2 = ε := by ring
        rw [hcoef, hcoef2] at hyb
        rw [h1_eq, h2_eq, h3_eq, ← hdx p.1 hrt.2, ← hdy p.1 hrt.2]
        nlinarith [mul_le_mul_of_nonneg_left hcm hα0, sq_nonneg ‖X₁ p.1 p.2 - X₂ p.1 p.2‖])
      rw [← integral_prod _ h_lhs_p]
      rw [int_add_pt
            (integrable_add_pt (hXsq.const_mul _) ((integrable_add_pt hYsq hZsq).const_mul _))
            (integrable_add_pt (hfsq.const_mul _) ((integrable_add_pt hbsq hσsq).const_mul _)),
          int_add_pt (hXsq.const_mul _) ((integrable_add_pt hYsq hZsq).const_mul _),
          int_add_pt (hfsq.const_mul _) ((integrable_add_pt hbsq hσsq).const_mul _),
          integral_const_mul (-(γ / 2)), integral_const_mul ε,
          integral_const_mul (2 * γ)⁻¹, integral_const_mul (4 * ε)⁻¹,
          int_add_pt hYsq hZsq, int_add_pt hbsq hσsq,
          integral_prod _ hXsq, integral_prod _ hYsq, integral_prod _ hZsq,
          integral_prod _ hfsq, integral_prod _ hbsq, integral_prod _ hσsq] at hm
      rw [← hXP_eq, ← hYP_eq, ← hnorm_Z_eq, ← hnorm_pred_eq δf, ← hnorm_pred_eq δb,
        ← hnorm_Z_eq δσ] at hm
      exact hm
    have hδ_le : (2 * γ)⁻¹ * (∫ ω, ‖δg ω‖ ^ 2 ∂μ) +
        (2 * γ)⁻¹ * (∑ a : Fin d, ‖δf a‖ ^ 2) +
        (4 * ε)⁻¹ * ((∑ a : Fin d, ‖δb a‖ ^ 2) + ∑ a : Fin d, ∑ j : Fin m, ‖δσ a j‖ ^ 2) ≤
        ((2 * γ)⁻¹ + (4 * ε)⁻¹) * S := by
      dsimp only [S, fbsdeShiftNormSq]
      have h1 : 0 ≤ (2 * γ)⁻¹ := by positivity
      have h2 : 0 ≤ (4 * ε)⁻¹ := by positivity
      have h_b : 0 ≤ ∑ a : Fin d, ‖δb a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_f : 0 ≤ ∑ a : Fin d, ‖δf a‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_σ : 0 ≤ ∑ a : Fin d, ∑ j : Fin m, ‖δσ a j‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      have h_g : 0 ≤ ∫ ω, ‖δg ω‖ ^ 2 ∂μ := integral_nonneg fun _ ↦ sq_nonneg _
      nlinarith
    have hdual' : ∫ ω, ⟪ΔX T ω, ΔY T ω⟫ ∂μ =
        ∫ r in Set.Ioc 0 T, (∫ ω, ⟪ΔX r ω, multiVecOf fun a ↦ ⇑(-(f₁P a - f₂P a)) (r, ω)⟫ +
          ⟪multiVecOf fun a ↦ ⇑(b₁P a - b₂P a) (r, ω), ΔY r ω⟫ +
          frobInner (fun a j ↦ ⇑(σ₁P a j - σ₂P a j) (r, ω))
            (fun a j ↦ ⇑(Z₁ a j - Z₂ a j) (r, ω)) ∂μ) ∂timeMeasure := by
      exact hdual
    linarith [hdual', hterm_bd, hrun_bd, hδ_le]
  -- Step 2: Apply `multi_bsde_stability_le` to bound `‖ΔY‖² + ‖ΔZ‖²` by `𝔼‖ΔX_T‖² + ‖ΔX‖² + S`.
  have hstep2 : (∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
      ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 ≤
      C_bsde * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + S) :=
    multi_fbsde_step2_bsde_bound hW D hM hα0 hα1 hx₀_sm hx₀_mem b₁₀ f₁₀ b₂₀ f₂₀ σ₁₀ σ₂₀
      g₁₀ g₂₀ hg₁₀_mem hg₂₀_mem X₁ Y₁ X₂ Y₂ Z₁ Z₂ b₁P f₁P b₂P f₂P σ₁P σ₂P Y₁₀ Y₂₀ hS₁ hS₂
      XP₁ XP₂ YP₁ YP₂ hΔX_eq hΔY_eq hnorm_pred_eq hnorm_Z_eq hΔX_mem_prod hΔY_mem_prod
      hXP_eq hYP_eq
  -- Step 3: combine `hstep1` and `hstep2`!
  have hεC : ε * C_bsde ≤ γ / 4 := by
    dsimp only [ε]
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hCx : (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2 ≤
      ((4 / γ) * (γ / 4 + (2 * γ)⁻¹ + (4 * ε)⁻¹)) * S := by
    have h_abs : (γ / 4) * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) ≤
        (γ / 4 + (2 * γ)⁻¹ + (4 * ε)⁻¹) * S := by
      have hnn_x : 0 ≤ (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2 :=
        add_nonneg (integral_nonneg fun _ ↦ sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      have h2 := mul_le_mul_of_nonneg_left hstep2 hε_pos.le
      have hεC_mul := mul_le_mul_of_nonneg_right hεC (add_nonneg hnn_x hS_nn)
      have hstep1' :
          (γ / 2) * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) ≤
          ε * C_bsde *
            ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + S) +
          ((2 * γ)⁻¹ + (4 * ε)⁻¹) * S := by linarith [hstep1, h2]
      linarith [hstep1', hεC_mul]
    have h4 : (4 / γ) * (γ / 4) = 1 := by field_simp [hγ_pos.ne']
    have := mul_le_mul_of_nonneg_left h_abs (show 0 ≤ 4 / γ by positivity)
    rw [← mul_assoc, h4, one_mul, ← mul_assoc] at this
    exact this
  set C_x : ℝ := (4 / γ) * (γ / 4 + (2 * γ)⁻¹ + (4 * ε)⁻¹)
  have hYZ_bd : (∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
      ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2 ≤
      C_bsde * (C_x + 1) * S := by
    calc _ ≤ C_bsde * ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + (∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) + S) :=
          hstep2
      _ ≤ C_bsde * (C_x * S + S) := mul_le_mul_of_nonneg_left (by linarith) hCb_pos.le
      _ = C_bsde * (C_x + 1) * S := by ring
  calc _ = ((∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) + ∑ a : Fin d, ‖XP₁ a - XP₂ a‖ ^ 2) +
          ((∑ a : Fin d, ‖YP₁ a - YP₂ a‖ ^ 2) +
            ∑ a : Fin d, ∑ j : Fin m, ‖Z₁ a j - Z₂ a j‖ ^ 2) := by
        ring
    _ ≤ C_x * S + C_bsde * (C_x + 1) * S := add_le_add hCx hYZ_bd
    _ = pengWuConst T D.L μ₁ β₁ * S := by dsimp only [pengWuConst, C_x, ε, γ, C_bsde, ρ, L']; ring

end APrioriAndUniqueness

end OptimizationDynamics.OptimalControl.Stochastic.Multidim

