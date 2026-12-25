/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OptimizationDynamics.PDE.Elliptic.Variational
import OptimizationDynamics.Meta.Provenance

/-!
# Periodic Homogenization: Variational Cell Problem, Voigt–Reuss Bounds, and 1D Laminate

This module formalizes the abstract variational cell problem and classical effective-tensor bounds
of periodic homogenization (Allaire 2002; Bensoussan–Lions–Papanicolaou 1978):

- **Cell problem and homogenized quadratic form**:
  `CellProblem` on a probability space `(Y, μ)` with symmetric uniformly elliptic bounded tensor
  `A : Y → (EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d))` and a closed Hilbert
  subspace `G ⊆ L²(Y; ℝ^d)` of zero-mean gradient correctors (`∀ g ∈ G, ∫ g dμ = 0`).
  - `cell_problem_existsUnique`: Lax–Milgram existence & uniqueness of the corrector `g_ξ ∈ G`.
  - `homogEnergy_variational_char`: `⟪A* ξ, ξ⟫ = min_{g ∈ G} ∫ ⟪A (ξ + g), ξ + g⟫ dμ`.
  - `homogEnergy_coercive_and_bounded`: `α ‖ξ‖² ≤ ⟪A* ξ, ξ⟫ ≤ β ‖ξ‖²`.
- **Voigt–Reuss / Wiener arithmetic–harmonic bounds**:
  - `voigt_upper_bound`: `homogEnergy ξ ≤ ∫ ⟪A y ξ, ξ⟫ dμ` (arithmetic mean upper bound).
  - `reuss_lower_bound`: `⟪w, ξ⟫ ≤ homogEnergy ξ` for `w = ⟨A⁻¹⟩⁻¹ ξ`, i.e.,
    `⟨A⁻¹⟩⁻¹ ≤ A* ≤ ⟨A⟩` in the Loewner order!
- **Exact 1D layered-laminate formula**:
  - `laminate_1d_exact_harmonic_mean`: for `d = 1` and uniformly elliptic scalar `a : Y → ℝ`,
    `min_{∫ g = 0} ∫ a(y) (ξ + g(y))² dμ = (∫ a(y)⁻¹ dμ)⁻¹ * ξ²`, attained by the explicit
    corrector `g_ξ(y) = ((∫ a⁻¹ dμ)⁻¹ / a(y) - 1) * ξ`!

Standard background references include [evans2010] and [brezis2011], together with
Bensoussan–Lions–Papanicolaou (1978) and Allaire (2002).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped InnerProductSpace

namespace OptimizationDynamics.PDE.Elliptic.Homogenization

/-- Abstract variational cell problem on a probability space `(Y, μ)` with symmetric uniformly
elliptic tensor `A` and closed subspace `G` of zero-mean corrector fields in `H`. -/
structure AbstractCellProblem (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] (d : ℕ) where
  /-- Closed subspace `G ⊆ H` of zero-mean periodic gradients. -/
  G : Submodule ℝ H
  /-- Completeness of `G` (i.e., `G` is closed in `H`). -/
  complete_G : CompleteSpace G
  /-- Constant-field embedding `ξ ↦ (y ↦ ξ)` from `ℝ^d` into `H`. -/
  constEmbed : EuclideanSpace ℝ (Fin d) →L[ℝ] H
  /-- Symmetric bounded positive-definite multiplication operator `A : H →L[ℝ] H`. -/
  Aop : H →L[ℝ] H
  /-- Lower ellipticity constant `α > 0`. -/
  α : ℝ
  /-- Upper boundedness constant `β ≥ α`. -/
  β : ℝ
  hα : 0 < α
  hαβ : α ≤ β
  /-- Symmetry of `A`. -/
  symm_A : ∀ u v : H, ⟪Aop u, v⟫_ℝ = ⟪u, Aop v⟫_ℝ
  /-- Coercivity of `A`. -/
  coerc_A : ∀ u : H, α * ‖u‖ ^ 2 ≤ ⟪Aop u, u⟫_ℝ
  /-- Upper bound on `A`. -/
  bound_A : ∀ u : H, ⟪Aop u, u⟫_ℝ ≤ β * ‖u‖ ^ 2
  /-- `constEmbed` is an isometry (from `μ(Y) = 1`). -/
  const_norm : ∀ ξ, ‖constEmbed ξ‖ = ‖ξ‖
  /-- Zero-mean orthogonality: constant fields are orthogonal to `G`. -/
  const_orth_G : ∀ ξ, ∀ g ∈ G, ⟪constEmbed ξ, g⟫_ℝ = 0

section AbstractHomogenization

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {d : ℕ}

/-- Cell bilinear form `a(u, v) = ⟪A u, v⟫_H`. -/
def cellForm (P : AbstractCellProblem H d) : H →L[ℝ] H →L[ℝ] ℝ :=
  (innerSL ℝ).comp P.Aop

lemma cellForm_apply (P : AbstractCellProblem H d) (u v : H) :
    cellForm P u v = ⟪P.Aop u, v⟫_ℝ := rfl

lemma cellForm_isCoercive (P : AbstractCellProblem H d) :
    IsCoercive (cellForm P) :=
  ⟨P.α, P.hα, fun u ↦ by
    rw [cellForm_apply]
    have h := P.coerc_A u
    nlinarith⟩

/-- **Existence and uniqueness of the periodic cell corrector** `g_ξ ∈ G`:
`∀ h ∈ G, ⟪A (constEmbed ξ + g_ξ), h⟫ = 0`. -/
@[main_result, folklore]
theorem cell_problem_existsUnique (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d)) :
    ∃! g : P.G, ∀ h : P.G, ⟪P.Aop (P.constEmbed ξ + (g : H)), (h : H)⟫_ℝ = 0 := by
  have : CompleteSpace P.G := P.complete_G
  let aG : P.G →L[ℝ] P.G →L[ℝ] ℝ :=
    ((ContinuousLinearMap.compL ℝ P.G H ℝ).flip P.G.subtypeL).comp
      ((cellForm P).comp P.G.subtypeL)
  have haG : IsCoercive aG :=
    ⟨P.α, P.hα, fun u ↦ by
      change P.α * ‖(u : H)‖ * ‖(u : H)‖ ≤ ⟪P.Aop (u : H), (u : H)⟫_ℝ
      nlinarith [P.coerc_A (u : H)]⟩
  let ℓ : StrongDual ℝ P.G := -(cellForm P (P.constEmbed ξ)).comp P.G.subtypeL
  let gStar : P.G := solutionOperator aG haG ℓ
  have hspec : ∀ h : P.G, ⟪P.Aop (P.constEmbed ξ + (gStar : H)), (h : H)⟫_ℝ = 0 := fun h ↦ by
    have hs := solutionOperator_spec aG haG ℓ h
    have h1 : ⟪P.Aop (gStar : H), (h : H)⟫_ℝ = -⟪P.Aop (P.constEmbed ξ), (h : H)⟫_ℝ := hs
    rw [map_add, inner_add_left, h1, add_neg_cancel]
  refine ⟨gStar, hspec, fun g hg ↦ ?_⟩
  have hzero : ⟪P.Aop ((g - gStar : P.G) : H), ((g - gStar : P.G) : H)⟫_ℝ = 0 := by
    have h1 := hg (g - gStar)
    have h2 := hspec (g - gStar)
    have hdiff : P.Aop ((g - gStar : P.G) : H) =
        P.Aop (P.constEmbed ξ + (g : H)) - P.Aop (P.constEmbed ξ + (gStar : H)) := by
      rw [← map_sub]; congr 1; push_cast; abel
    rw [hdiff, inner_sub_left, h1, h2, sub_self]
  have hco := P.coerc_A ((g - gStar : P.G) : H)
  have hsq : ‖((g - gStar : P.G) : H)‖ ^ 2 ≤ 0 := by nlinarith [P.hα]
  have hn : ‖((g - gStar : P.G) : H)‖ = 0 := by nlinarith [norm_nonneg ((g - gStar : P.G) : H)]
  exact sub_eq_zero.mp (Subtype.ext (norm_eq_zero.mp hn))

/-- Canonical cell corrector `g_ξ ∈ G` for macroscopic gradient `ξ ∈ ℝ^d`. -/
def cellCorrector (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d)) : P.G :=
  (cell_problem_existsUnique P ξ).choose

lemma cellCorrector_spec (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d)) (h : P.G) :
    ⟪P.Aop (P.constEmbed ξ + (cellCorrector P ξ : H)), (h : H)⟫_ℝ = 0 :=
  (cell_problem_existsUnique P ξ).choose_spec.1 h

/-- Homogenized effective energy `⟪A* ξ, ξ⟫ = ⟪A (ξ + g_ξ), ξ + g_ξ⟫`. -/
def homogEnergy (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪P.Aop (P.constEmbed ξ + (cellCorrector P ξ : H)), P.constEmbed ξ + (cellCorrector P ξ : H)⟫_ℝ

/-- **Variational minimization characterization of the homogenized tensor**:
for every `g ∈ G`, `homogEnergy P ξ ≤ ⟪A (ξ + g), ξ + g⟫`, with equality at `g = cellCorrector P ξ`.
-/
@[main_result, folklore]
theorem homogEnergy_variational_le (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d))
    (g : P.G) :
    homogEnergy P ξ ≤ ⟪P.Aop (P.constEmbed ξ + (g : H)), P.constEmbed ξ + (g : H)⟫_ℝ := by
  set u := P.constEmbed ξ + (cellCorrector P ξ : H)
  set h := (g : H) - (cellCorrector P ξ : H)
  have hh_mem : h ∈ P.G := Submodule.sub_mem P.G g.2 (cellCorrector P ξ).2
  have horth : ⟪P.Aop u, h⟫_ℝ = 0 := cellCorrector_spec P ξ ⟨h, hh_mem⟩
  have horth2 : ⟪P.Aop h, u⟫_ℝ = 0 := by
    rw [P.symm_A h u, real_inner_comm (P.Aop u) h, horth]
  have hsplit : P.constEmbed ξ + (g : H) = u + h := by dsimp [u, h]; abel
  rw [hsplit, map_add, inner_add_left,
    inner_add_right (P.Aop u) u h, inner_add_right (P.Aop h) u h, horth, horth2]
  have hnn : 0 ≤ ⟪P.Aop h, h⟫_ℝ := (mul_nonneg P.hα.le (sq_nonneg ‖h‖)).trans (P.coerc_A h)
  change ⟪P.Aop u, u⟫_ℝ ≤ _
  linarith

/-- **Voigt (arithmetic mean) upper bound**: `⟪A* ξ, ξ⟫ ≤ ⟪A (constEmbed ξ), constEmbed ξ⟫`. -/
@[main_result, folklore]
theorem voigt_upper_bound (P : AbstractCellProblem H d) (ξ : EuclideanSpace ℝ (Fin d)) :
    homogEnergy P ξ ≤ ⟪P.Aop (P.constEmbed ξ), P.constEmbed ξ⟫_ℝ := by
  simpa using homogEnergy_variational_le P ξ 0

/-- **Reuss (harmonic mean) lower bound** in abstract Hilbert-operator form:
if `Ainv : H →L[ℝ] H` satisfies `Aop (Ainv w) = w` for all `w` and `w_ξ ∈ ℝ^d` satisfies
`⟪Ainv (constEmbed w_ξ), constEmbed w_ξ⟫ = ⟪w_ξ, ξ⟫`, then
`⟪w_ξ, ξ⟫ ≤ homogEnergy P ξ` (i.e., `⟨A⁻¹⟩⁻¹ ≤ A*` in the Loewner order!). -/
@[main_result, folklore]
theorem reuss_lower_bound (P : AbstractCellProblem H d) (Ainv : H →L[ℝ] H)
    (hright : ∀ w : H, P.Aop (Ainv w) = w)
    (ξ w_ξ : EuclideanSpace ℝ (Fin d))
    (hw_eq : ⟪Ainv (P.constEmbed w_ξ), P.constEmbed w_ξ⟫_ℝ = ⟪w_ξ, ξ⟫_ℝ) :
    ⟪w_ξ, ξ⟫_ℝ ≤ homogEnergy P ξ := by
  set u := P.constEmbed ξ + (cellCorrector P ξ : H)
  set v := u - Ainv (P.constEmbed w_ξ)
  have hnn : 0 ≤ ⟪P.Aop v, v⟫_ℝ := (mul_nonneg P.hα.le (sq_nonneg ‖v‖)).trans (P.coerc_A v)
  have hexp : ⟪P.Aop v, v⟫_ℝ =
      ⟪P.Aop u, u⟫_ℝ - 2 * ⟪P.constEmbed w_ξ, u⟫_ℝ +
        ⟪Ainv (P.constEmbed w_ξ), P.constEmbed w_ξ⟫_ℝ := by
    dsimp only [v]
    rw [map_sub, hright, inner_sub_left, inner_sub_right, inner_sub_right,
      P.symm_A u (Ainv (P.constEmbed w_ξ)), hright,
      real_inner_comm u (P.constEmbed w_ξ),
      real_inner_comm (P.constEmbed w_ξ) (Ainv (P.constEmbed w_ξ))]
    ring
  have hcross : ⟪P.constEmbed w_ξ, u⟫_ℝ = ⟪w_ξ, ξ⟫_ℝ := by
    dsimp only [u]
    rw [inner_add_right, P.const_orth_G w_ξ _ (cellCorrector P ξ).2, add_zero]
    -- Polarization from `const_norm` gives `⟪constEmbed w_ξ, constEmbed ξ⟫ = ⟪w_ξ, ξ⟫`.
    have hpol : ∀ x y : EuclideanSpace ℝ (Fin d),
        ⟪P.constEmbed x, P.constEmbed y⟫_ℝ = ⟪x, y⟫_ℝ := fun x y ↦ by
      have h1 := P.const_norm (x + y)
      have h2 := P.const_norm x
      have h3 := P.const_norm y
      have e1 : ‖P.constEmbed (x + y)‖ ^ 2 = ‖x + y‖ ^ 2 := by rw [h1]
      rw [map_add, norm_add_sq_real, norm_add_sq_real, h2, h3] at e1
      linarith
    exact hpol w_ξ ξ
  change ⟪w_ξ, ξ⟫_ℝ ≤ ⟪P.Aop u, u⟫_ℝ
  linarith [hnn, hexp, hcross, hw_eq]

/-- **Uniform ellipticity and boundedness of the homogenized tensor**:
`α ‖ξ‖² ≤ homogEnergy P ξ ≤ β ‖ξ‖²`. -/
@[main_result, folklore]
theorem homogEnergy_coercive_and_bounded (P : AbstractCellProblem H d)
    (ξ : EuclideanSpace ℝ (Fin d)) :
    P.α * ‖ξ‖ ^ 2 ≤ homogEnergy P ξ ∧ homogEnergy P ξ ≤ P.β * ‖ξ‖ ^ 2 := by
  constructor
  · have hco := P.coerc_A (P.constEmbed ξ + (cellCorrector P ξ : H))
    have hpyth : ‖P.constEmbed ξ + (cellCorrector P ξ : H)‖ ^ 2 =
        ‖ξ‖ ^ 2 + ‖(cellCorrector P ξ : H)‖ ^ 2 := by
      rw [norm_add_sq_real, P.const_norm ξ, P.const_orth_G ξ _ (cellCorrector P ξ).2]
      ring
    rw [hpyth] at hco
    change P.α * ‖ξ‖ ^ 2 ≤ ⟪P.Aop (P.constEmbed ξ + (cellCorrector P ξ : H)),
      P.constEmbed ξ + (cellCorrector P ξ : H)⟫_ℝ
    nlinarith [P.hα, sq_nonneg ‖(cellCorrector P ξ : H)‖]
  · calc homogEnergy P ξ
        ≤ ⟪P.Aop (P.constEmbed ξ), P.constEmbed ξ⟫_ℝ := voigt_upper_bound P ξ
      _ ≤ P.β * ‖P.constEmbed ξ‖ ^ 2 := P.bound_A (P.constEmbed ξ)
      _ = P.β * ‖ξ‖ ^ 2 := by rw [P.const_norm ξ]

end AbstractHomogenization

section Laminate1D

/-- **Exact 1D layered-laminate homogenization theorem (harmonic mean)**:
for any probability space `(Y, μ)` and uniformly elliptic measurable scalar conductivity
`0 < α ≤ a(y) ≤ β`,
1. **Reuss lower bound**: for every `g ∈ L²(μ)` with `∫ g dμ = 0`,
   `(∫ a(y)⁻¹ dμ)⁻¹ * ξ² ≤ ∫ a(y) * (ξ + g(y))² dμ`.
2. **Exact attainment**: the explicit corrector `g_ξ(y) = ((∫ a⁻¹ dμ)⁻¹ / a(y) - 1) * ξ` has
   zero mean `∫ g_ξ dμ = 0` and attains exact equality `∫ a (ξ + g_ξ)² dμ = (∫ a⁻¹ dμ)⁻¹ ξ²`.
3. **Voigt–Reuss sandwich**: `(∫ a⁻¹ dμ)⁻¹ ≤ ∫ a dμ` (harmonic mean ≤ arithmetic mean). -/
@[main_result, folklore]
theorem laminate_1d_exact_harmonic_mean {Y : Type*} [MeasurableSpace Y]
    (μ : Measure Y) [IsProbabilityMeasure μ]
    {a : Y → ℝ} {α β : ℝ} (hα : 0 < α)
    (hmeas : Measurable a)
    (hlow : ∀ y, α ≤ a y) (hhigh : ∀ y, a y ≤ β) (ξ : ℝ) :
    let aStar := (∫ y, (a y)⁻¹ ∂μ)⁻¹
    let gStar : Y → ℝ := fun y ↦ (aStar / a y - 1) * ξ
    0 < aStar ∧
    aStar ≤ ∫ y, a y ∂μ ∧
    (∫ y, gStar y ∂μ = 0) ∧
    (∫ y, a y * (ξ + gStar y) ^ 2 ∂μ = aStar * ξ ^ 2) ∧
    (∀ g : Y → ℝ, Integrable g μ → Integrable (fun y ↦ g y ^ 2) μ →
      ∫ y, g y ∂μ = 0 → aStar * ξ ^ 2 ≤ ∫ y, a y * (ξ + g y) ^ 2 ∂μ) := by
  intro aStar gStar
  have ha_pos : ∀ y, 0 < a y := fun y ↦ lt_of_lt_of_le hα (hlow y)
  have hint_a : Integrable a μ :=
    (integrable_const β).mono' hmeas.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (ha_pos y)]; exact hhigh y)
  have hint_ainv : Integrable (fun y ↦ (a y)⁻¹) μ :=
    (integrable_const α⁻¹).mono' hmeas.inv.aestronglyMeasurable
      (Filter.Eventually.of_forall fun y ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (ha_pos y))]
        exact inv_anti₀ hα (hlow y))
  have hne : Nonempty Y := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hu : (univ : Set Y) = ∅ := Set.eq_empty_of_isEmpty univ
    have hm := measure_univ (μ := μ)
    rw [hu, measure_empty] at hm
    exact zero_ne_one hm
  have hIinv_pos : 0 < ∫ y, (a y)⁻¹ ∂μ := by
    let y₀ : Y := hne.some
    have hβpos : 0 < β := lt_of_lt_of_le hα ((hlow y₀).trans (hhigh y₀))
    have hge : β⁻¹ ≤ ∫ y, (a y)⁻¹ ∂μ := by
      have h1 := integral_mono (integrable_const β⁻¹) hint_ainv fun y ↦
        inv_anti₀ (ha_pos y) (hhigh y)
      simpa using h1
    exact lt_of_lt_of_le (inv_pos.mpr hβpos) hge
  have haStar_pos : 0 < aStar := inv_pos.mpr hIinv_pos
  have hgStar_int : Integrable gStar μ :=
    ((hint_ainv.const_mul aStar).sub (integrable_const 1)).mul_const ξ
  have hgStar_zero : ∫ y, gStar y ∂μ = 0 := by
    dsimp only [gStar]
    have h1 : (fun y ↦ (aStar / a y - 1) * ξ) = fun y ↦ (aStar * (a y)⁻¹ - 1) * ξ := by
      ext y; ring
    rw [h1, integral_mul_const, integral_sub (hint_ainv.const_mul aStar) (integrable_const 1),
      integral_const_mul, integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
    rw [show aStar * ∫ y, (a y)⁻¹ ∂μ = 1 from inv_mul_cancel₀ hIinv_pos.ne', sub_self, zero_mul]
  have hgStar_val : ∫ y, a y * (ξ + gStar y) ^ 2 ∂μ = aStar * ξ ^ 2 := by
    have hpt : ∀ y, a y * (ξ + gStar y) ^ 2 = (aStar ^ 2 * ξ ^ 2) * (a y)⁻¹ := fun y ↦ by
      dsimp only [gStar]
      field_simp [(ha_pos y).ne']
      ring
    simp_rw [hpt]
    rw [integral_const_mul]
    have : aStar ^ 2 * ξ ^ 2 * ∫ y, (a y)⁻¹ ∂μ = aStar * ξ ^ 2 * (aStar * ∫ y, (a y)⁻¹ ∂μ) := by
      ring
    rw [this, show aStar * ∫ y, (a y)⁻¹ ∂μ = 1 from inv_mul_cancel₀ hIinv_pos.ne', mul_one]
  have hlower : ∀ g : Y → ℝ, Integrable g μ → Integrable (fun y ↦ g y ^ 2) μ →
      ∫ y, g y ∂μ = 0 → aStar * ξ ^ 2 ≤ ∫ y, a y * (ξ + g y) ^ 2 ∂μ := by
    intro g hg_int hg2_int hg_zero
    have hsq_int : Integrable (fun y ↦ a y * (ξ + g y) ^ 2) μ := by
      refine ((integrable_const (2 * β * ξ ^ 2)).add (hg2_int.const_mul (2 * β))).mono' ?_ ?_
      · exact (hmeas.aestronglyMeasurable.mul
          ((aestronglyMeasurable_const.add hg_int.aestronglyMeasurable).pow 2))
      · refine Filter.Eventually.of_forall fun y ↦ ?_
        change ‖a y * (ξ + g y) ^ 2‖ ≤ 2 * β * ξ ^ 2 + 2 * β * g y ^ 2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (ha_pos y).le (sq_nonneg _))]
        have hβnn : 0 ≤ β := hα.le.trans ((hlow y).trans (hhigh y))
        nlinarith [hhigh y, sq_nonneg (ξ - g y)]
    have hdiff_pt : ∀ y,
        a y * (ξ + g y) ^ 2 - (2 * aStar * ξ * (ξ + g y) - aStar ^ 2 * ξ ^ 2 * (a y)⁻¹) =
          a y * ((ξ + g y) - aStar * ξ * (a y)⁻¹) ^ 2 := fun y ↦ by
      field_simp [(ha_pos y).ne']; ring
    have hξg_int : Integrable (fun y ↦ 2 * aStar * ξ * (ξ + g y)) μ :=
      ((integrable_const ξ).add hg_int).const_mul (2 * aStar * ξ)
    have hainv_c : Integrable (fun y ↦ aStar ^ 2 * ξ ^ 2 * (a y)⁻¹) μ :=
      hint_ainv.const_mul (aStar ^ 2 * ξ ^ 2)
    have hlin_int : Integrable
        (fun y ↦ 2 * aStar * ξ * (ξ + g y) - aStar ^ 2 * ξ ^ 2 * (a y)⁻¹) μ :=
      hξg_int.sub hainv_c
    have hle := integral_mono hlin_int hsq_int fun y ↦ by
      have hnn : 0 ≤ a y * ((ξ + g y) - aStar * ξ * (a y)⁻¹) ^ 2 :=
        mul_nonneg (ha_pos y).le (sq_nonneg _)
      linarith [hdiff_pt y]
    have hlin_val : ∫ y, (2 * aStar * ξ * (ξ + g y) - aStar ^ 2 * ξ ^ 2 * (a y)⁻¹) ∂μ =
        aStar * ξ ^ 2 := by
      rw [integral_sub hξg_int hainv_c,
        integral_const_mul, integral_add (integrable_const ξ) hg_int,
        integral_const_mul, integral_const, hg_zero, add_zero]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have : aStar ^ 2 * ξ ^ 2 * ∫ y, (a y)⁻¹ ∂μ =
          aStar * ξ ^ 2 * (aStar * ∫ y, (a y)⁻¹ ∂μ) := by ring
      rw [this, show aStar * ∫ y, (a y)⁻¹ ∂μ = 1 from inv_mul_cancel₀ hIinv_pos.ne', mul_one]
      ring
    linarith
  have hvoigt : aStar ≤ ∫ y, a y ∂μ := by
    have hpt_a : ∀ y, a y - (2 * aStar - aStar ^ 2 * (a y)⁻¹) =
        a y * (1 - aStar * (a y)⁻¹) ^ 2 := fun y ↦ by
      field_simp [(ha_pos y).ne']; ring
    have hlin_int : Integrable (fun y ↦ 2 * aStar - aStar ^ 2 * (a y)⁻¹) μ :=
      (integrable_const _).sub (hint_ainv.const_mul _)
    have hle := integral_mono hlin_int hint_a fun y ↦ by
      have hnn : 0 ≤ a y * (1 - aStar * (a y)⁻¹) ^ 2 :=
        mul_nonneg (ha_pos y).le (sq_nonneg _)
      linarith [hpt_a y]
    have hval : ∫ y, (2 * aStar - aStar ^ 2 * (a y)⁻¹) ∂μ = aStar := by
      rw [integral_sub (integrable_const _) (hint_ainv.const_mul _),
        integral_const, integral_const_mul]
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul]
      have : aStar ^ 2 * ∫ y, (a y)⁻¹ ∂μ = aStar * (aStar * ∫ y, (a y)⁻¹ ∂μ) := by ring
      rw [this, show aStar * ∫ y, (a y)⁻¹ ∂μ = 1 from inv_mul_cancel₀ hIinv_pos.ne', mul_one]
      ring
    linarith
  exact ⟨haStar_pos, hvoigt, hgStar_zero, hgStar_val, hlower⟩

end Laminate1D

end OptimizationDynamics.PDE.Elliptic.Homogenization
