/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.Multidim.ItoIntegral

/-! # Multidimensional Second-Order Crandall–Ishii–Lions Viscosity Theory (`16.12`)

Extends the scalar second-order parabolic viscosity framework of `GeneratorHJB.lean` to
**arbitrary finite dimension `MultiState d = EuclideanSpace ℝ (Fin d)`** (`[crandallishii1992]`):

* `IsMultiDegenerateElliptic`, `IsMultiProper`: monotonicity of `F(t, x, r, p, X)` in the
  Loewner/PSD matrix order `Matrix.PosSemidef (X₂ - X₁)` and nonincreasing dependence on `r`.
* `IsMultiParabolicSuperjet`, `IsMultiParabolicSubjet`: exact Crandall–Ishii–Lions parabolic
  second-order semijets `𝒫^{2,+}_{Q} u(t, x)` and `𝒫^{2,-}_{Q} v(t, x)` with matrix-Hessian
  quadratic expansion.
* `IsMultiSecondOrderSubsolution`, `IsMultiSecondOrderSupersolution`,
  `IsMultiSecondOrderSolution`: second-order parabolic viscosity sub-, super-, and full solutions
  in the Crandall–Ishii–Lions semijet framework for `-∂_t u - F(t, x, u, ∇u, D²u) = 0`.
* `multi_classical_is_viscosity_solution`: consistency of `C^{1,2}` classical solutions.
* `multi_viscosity_subsolution_sSup_at`, `multi_viscosity_subsolution_sup`,
  `multi_viscosity_supersolution_inf`: pointwise attained supremum stability and binary `sup`/`inf`
  stability.
* `multiSupConv`, `multiSupConv_bounds`: finite-dimensional sup-convolution regularization and
  basic bracketing / quadratic-distance bounds.
* `IsCrandallIshiiMatrixIneq`, `multi_crandall_ishii_smooth_pair`: exact `2d × 2d` Crandall–Ishii
  block matrix inequality `diag(X, -Y) ≤ 3α [I, -I; -I, I]` proved directly from second-order
  Taylor expansions and `IsLocalMax` of `(x, y) ↦ φ x - ψ y - (α / 2) ‖x - y‖²`.
* `multi_viscosity_comparison_of_ishii`: **multidimensional viscosity-vs-viscosity comparison**
  on bounded cylinders `[0, T] × closedBall 0 R` constructed from backward-parabolic variable
  doubling `Φ_α(t, x, y) = u(t, x) - v(t, y) - (α / 2) ‖x - y‖² - δ / t` on
  `Ioc 0 T ×ˢ closedBall 0 R ×ˢ closedBall 0 R`.
  **Boundary note:** the finite-dimensional Alexandrov–Jensen theorem producing the `2d × 2d`
  Ishii matrix pair `(X, Y)` from a local maximum of the doubled function is carried as the
  explicit predicate `HasParabolicIshii` (and proved outright for smooth `C²` pairs in
  `multi_crandall_ishii_smooth_pair`).
* `multi_viscosity_unique_of_ishii`: uniqueness of continuous viscosity solutions agreeing on the
  parabolic boundary under `HasParabolicIshii`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace Matrix

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

section SemijetsAndDefs

variable {d : ℕ}

/-- Matrix-to-quadratic-form pairing `⟪X v, v⟫ = ∑ r, ∑ c, X r c * v c * v r`. -/
def matQuad (X : Matrix (Fin d) (Fin d) ℝ) (v : MultiState d) : ℝ :=
  ∑ r : Fin d, ∑ c : Fin d, X r c * v c * v r

lemma matQuad_sub (X₁ X₂ : Matrix (Fin d) (Fin d) ℝ) (v : MultiState d) :
    matQuad (X₂ - X₁) v = matQuad X₂ v - matQuad X₁ v := by
  simp only [matQuad, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

lemma matQuad_nonneg_of_posSemidef {X : Matrix (Fin d) (Fin d) ℝ} (hpsd : X.PosSemidef)
    (v : MultiState d) : 0 ≤ matQuad X v := by
  have heq :
      matQuad X v = star (fun r : Fin d ↦ v r) ⬝ᵥ (X.mulVec (fun r : Fin d ↦ v r)) := by
    simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [heq]
  exact hpsd.dotProduct_mulVec_nonneg (fun r : Fin d ↦ v r)

/-- Degenerate ellipticity of a multidimensional second-order parabolic Hamiltonian
`F(t, x, r, p, X)`: monotone nondecreasing in the Loewner/PSD matrix order on symmetric
`d × d` matrices. -/
def IsMultiDegenerateElliptic
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ) :
    Prop :=
  ∀ t x r p (X₁ X₂ : Matrix (Fin d) (Fin d) ℝ),
    (X₂ - X₁).PosSemidef → F t x r p X₁ ≤ F t x r p X₂

/-- Properness of `F(t, x, r, p, X)`: nonincreasing in the value argument `r`. -/
def IsMultiProper
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ) :
    Prop :=
  ∀ t x r₁ r₂ p X, r₁ ≤ r₂ → F t x r₂ p X ≤ F t x r₁ p X

/-- **16.12 Parabolic second-order superjet** `𝒫^{2,+}_Q u(t, x)` in `MultiState d`:
`(a, p, X) ∈ 𝒫^{2,+}_Q u(t, x)` iff `X` is symmetric and for every `ε > 0` there is a
neighborhood of `(t, x)` in `Q` on which
`u(s, y) ≤ u(t, x) + a(s - t) + ⟪p, y - x⟫ + ½ ⟪X (y - x), y - x⟫ +`
`ε (|s - t| + ‖y - x‖²)`. -/
def IsMultiParabolicSuperjet (Q : Set (ℝ × MultiState d)) (u : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) (a : ℝ) (p : MultiState d)
    (X : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ →
    u s y ≤ u t x + a * (s - t) + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad X (y - x) +
      ε * (|s - t| + ‖y - x‖ ^ 2)

/-- **16.12 Parabolic second-order subjet** `𝒫^{2,-}_Q v(t, x)` in `MultiState d`:
`(b, p, Y) ∈ 𝒫^{2,-}_Q v(t, x)` iff `(-b, -p, -Y) ∈ 𝒫^{2,+}_Q (-v)(t, x)`. -/
def IsMultiParabolicSubjet (Q : Set (ℝ × MultiState d)) (v : ℝ → MultiState d → ℝ)
    (t : ℝ) (x : MultiState d) (b : ℝ) (p : MultiState d)
    (Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  Y.IsSymm ∧ ∀ ε > 0, ∃ δ > 0, ∀ s y, (s, y) ∈ Q → dist (s, y) (t, x) < δ →
    v t x + b * (s - t) + ⟪p, y - x⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - x) -
      ε * (|s - t| + ‖y - x‖ ^ 2) ≤ v s y

/-- **16.12 Multidimensional second-order parabolic viscosity subsolution** of
`-∂_t u - F(t, x, u, ∇u, D²u) ≤ 0` on `Q` in the Crandall–Ishii–Lions superjet
formulation. -/
def IsMultiSecondOrderSubsolution
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Q : Set (ℝ × MultiState d)) (u : ℝ → MultiState d → ℝ) : Prop :=
  ∀ t x a p X, (t, x) ∈ Q → IsMultiParabolicSuperjet Q u t x a p X →
    -a - F t x (u t x) p X ≤ 0

/-- **16.12 Multidimensional second-order parabolic viscosity supersolution** of
`-∂_t v - F(t, x, v, ∇v, D²v) ≥ 0` on `Q` in the Crandall–Ishii–Lions subjet
formulation. -/
def IsMultiSecondOrderSupersolution
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Q : Set (ℝ × MultiState d)) (v : ℝ → MultiState d → ℝ) : Prop :=
  ∀ t x b p Y, (t, x) ∈ Q → IsMultiParabolicSubjet Q v t x b p Y →
    0 ≤ -b - F t x (v t x) p Y

/-- **16.12 Multidimensional second-order parabolic viscosity solution**: both sub- and
supersolution on `Q`. -/
def IsMultiSecondOrderSolution
    (F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ)
    (Q : Set (ℝ × MultiState d)) (u : ℝ → MultiState d → ℝ) : Prop :=
  IsMultiSecondOrderSubsolution F Q u ∧ IsMultiSecondOrderSupersolution F Q u

/-- **16.12 Exact Crandall–Ishii block matrix inequality** (`[crandallishii1992]`, Theorem 3.2):
for symmetric `d × d` matrices `X, Y` and penalty parameter `α > 0`,
`diag(X, -Y) ≤ 3 α [I, -I; -I, I]` in the quadratic-form order on
`MultiState d × MultiState d`. -/
def IsCrandallIshiiMatrixIneq (α : ℝ) (X Y : Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ ξ η : MultiState d, matQuad X ξ - matQuad Y η ≤ 3 * α * ‖ξ - η‖ ^ 2

/-- Any matrix pair satisfying `diag(X, -Y) ≤ 3α [I, -I; -I, I]` automatically satisfies
`Y - X` positive semidefinite (testing `ξ = η` in the Crandall–Ishii inequality)! -/
lemma posSemidef_sub_of_crandallIshii {α : ℝ} {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hX : X.IsSymm) (hY : Y.IsSymm) (hci : IsCrandallIshiiMatrixIneq α X Y) :
    (Y - X).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hY.sub hX, fun v ↦ ?_⟩
  let ξ : MultiState d := (EuclideanSpace.equiv (Fin d) ℝ).symm v
  have h := hci ξ ξ
  simp only [sub_self, norm_zero, sq, mul_zero] at h
  have heq : star v ⬝ᵥ ((Y - X).mulVec v) = matQuad Y ξ - matQuad X ξ := by
    rw [← matQuad_sub]
    simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    change v r * ((Y - X) r c * v c) = (Y - X) r c * v c * v r
    ring
  linarith

/-- **16.12 Smooth-pair proof of the Crandall–Ishii block matrix inequality.**
If two spatial functions `φ, ψ : MultiState d → ℝ` have second-order Taylor expansions at
`(x₀, y₀)` with gradients `(p, q)` and symmetric Hessians `(X, Y)`, and the doubled function
`(x, y) ↦ φ x - ψ y - (α / 2) ‖x - y‖²` attains a local maximum at `(x₀, y₀)` for `α ≥ 0`, then
first-order optimality yields `p = q = α • (x₀ - y₀)` and second-order optimality yields
`IsCrandallIshiiMatrixIneq α X Y` outright (with the sharp constant `α ≤ 3α`).
This differs from [crandallishii1992] (Theorem 3.2) by deriving both the first-order gradient
equality and the smooth-case quadratic matrix inequality directly from Taylor expansions and
`IsLocalMax` on `MultiState d`. -/
@[main_result, cite crandallishii1992 "Theorem 3.2, Crandall-Ishii matrix inequality"
  (relation := adapted)]
theorem multi_crandall_ishii_smooth_pair {α : ℝ} (hα : 0 ≤ α)
    {φ ψ : MultiState d → ℝ} {x₀ y₀ p q : MultiState d}
    {X Y : Matrix (Fin d) (Fin d) ℝ}
    (hφ_exp : ∀ ε > 0, ∃ δ > 0, ∀ x : MultiState d, dist x x₀ < δ →
      |φ x - (φ x₀ + ⟪p, x - x₀⟫_ℝ + (1 / 2 : ℝ) * matQuad X (x - x₀))| ≤
        ε * ‖x - x₀‖ ^ 2)
    (hψ_exp : ∀ ε > 0, ∃ δ > 0, ∀ y : MultiState d, dist y y₀ < δ →
      |ψ y - (ψ y₀ + ⟪q, y - y₀⟫_ℝ + (1 / 2 : ℝ) * matQuad Y (y - y₀))| ≤
        ε * ‖y - y₀‖ ^ 2)
    (hmax : IsLocalMax
      (fun z : MultiState d × MultiState d ↦ φ z.1 - ψ z.2 - (α / 2) * ‖z.1 - z.2‖ ^ 2)
      (x₀, y₀)) :
    IsCrandallIshiiMatrixIneq α X Y := by
  have hmat_smul : ∀ (M : Matrix (Fin d) (Fin d) ℝ) (t : ℝ) (v : MultiState d),
      matQuad M (t • v) = t ^ 2 * matQuad M v := fun M t v ↦ by
    simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
  have hnorm_expand : ∀ (h : ℝ) (ξ η : MultiState d),
      ‖(x₀ + h • ξ) - (y₀ + h • η)‖ ^ 2 =
        ‖x₀ - y₀‖ ^ 2 + 2 * h * ⟪x₀ - y₀, ξ - η⟫_ℝ + h ^ 2 * ‖ξ - η‖ ^ 2 := fun h ξ η ↦ by
    have hrew : (x₀ + h • ξ) - (y₀ + h • η) = (x₀ - y₀) + h • (ξ - η) := by
      simp only [smul_sub]; abel
    rw [hrew, norm_add_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    ring
  -- Combined Taylor inequality along any perturbation `(x₀ + h ξ, y₀ + h η)`.
  have hdir : ∀ (ξ η : MultiState d) (ε : ℝ), 0 < ε → ∃ δ > 0, ∀ h : ℝ, |h| < δ →
      h * (⟪p, ξ⟫_ℝ - ⟪q, η⟫_ℝ - α * ⟪x₀ - y₀, ξ - η⟫_ℝ) +
        (1 / 2 : ℝ) * h ^ 2 * (matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2) ≤
          ε * h ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
    intro ξ η ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := hφ_exp ε hε
    obtain ⟨δ₂, hδ₂, h₂⟩ := hψ_exp ε hε
    obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.eventually_nhds_iff.mp hmax
    let S : ℝ := ‖ξ‖ + ‖η‖ + 1
    have hS : 0 < S := by positivity
    let δ : ℝ := min δ₁ (min δ₂ δ₃) / S
    refine ⟨δ, div_pos (lt_min hδ₁ (lt_min hδ₂ hδ₃)) hS, fun h hh ↦ ?_⟩
    have hmul_lt : |h| * S < min δ₁ (min δ₂ δ₃) := by
      have := (lt_div_iff₀ hS).mp hh; linarith
    have hx_dist : dist (x₀ + h • ξ) x₀ < δ₁ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have : |h| * ‖ξ‖ ≤ |h| * S :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) (abs_nonneg h)
      exact this.trans_lt (hmul_lt.trans_le (min_le_left _ _))
    have hy_dist : dist (y₀ + h • η) y₀ < δ₂ := by
      rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
      have : |h| * ‖η‖ ≤ |h| * S :=
        mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ξ]) (abs_nonneg h)
      exact this.trans_lt (hmul_lt.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    have hxy_dist : dist (x₀ + h • ξ, y₀ + h • η) (x₀, y₀) < δ₃ := by
      rw [Prod.dist_eq, max_lt_iff]
      refine ⟨?_, ?_⟩
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have : |h| * ‖ξ‖ ≤ |h| * S :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg η]) (abs_nonneg h)
        exact this.trans_lt (hmul_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
      · rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
        have : |h| * ‖η‖ ≤ |h| * S :=
          mul_le_mul_of_nonneg_left (by linarith [norm_nonneg ξ]) (abs_nonneg h)
        exact this.trans_lt (hmul_lt.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    have hle_max : φ (x₀ + h • ξ) - ψ (y₀ + h • η) -
        (α / 2) * ‖(x₀ + h • ξ) - (y₀ + h • η)‖ ^ 2 ≤
        φ x₀ - ψ y₀ - (α / 2) * ‖x₀ - y₀‖ ^ 2 := h₃ hxy_dist
    have hφb := (abs_le.mp (h₁ (x₀ + h • ξ) hx_dist)).1
    have hψb := (abs_le.mp (h₂ (y₀ + h • η) hy_dist)).2
    simp only [add_sub_cancel_left, inner_smul_right, hmat_smul, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs] at hφb hψb
    rw [hnorm_expand] at hle_max
    linarith
  -- Step 1: First-order optimality cancels the linear term for every `(ξ, η)`.
  have hlin_zero : ∀ ξ η : MultiState d,
      ⟪p, ξ⟫_ℝ - ⟪q, η⟫_ℝ - α * ⟪x₀ - y₀, ξ - η⟫_ℝ = 0 := by
    intro ξ η
    let L : ℝ := ⟪p, ξ⟫_ℝ - ⟪q, η⟫_ℝ - α * ⟪x₀ - y₀, ξ - η⟫_ℝ
    let Q : ℝ := (1 / 2 : ℝ) * (matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2)
    let C : ℝ := |Q| + (‖ξ‖ ^ 2 + ‖η‖ ^ 2) + 1
    have hC_pos : 0 < C := by positivity
    obtain ⟨δ, hδ, hle⟩ := hdir ξ η 1 one_pos
    have hbound : ∀ h : ℝ, |h| < δ → h * L ≤ h ^ 2 * C := fun h hh ↦ by
      have h1 := hle h hh
      have h2 : -Q ≤ |Q| := neg_le_abs Q
      have h3 : 0 ≤ h ^ 2 := sq_nonneg h
      have h1' : h * L + h ^ 2 * Q ≤ h ^ 2 * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
        dsimp only [L, Q]
        linarith
      nlinarith
    by_contra hne
    have hpos_L : 0 < |L| := abs_pos.mpr hne
    let h : ℝ := (if 0 < L then 1 else -1) * min (δ / 2) (|L| / (2 * C))
    have hmin_pos : 0 < min (δ / 2) (|L| / (2 * C)) :=
      lt_min (half_pos hδ) (by positivity)
    have hh_abs : |h| = min (δ / 2) (|L| / (2 * C)) := by
      dsimp only [h]
      split_ifs <;> simp [abs_of_pos hmin_pos]
    have hh_lt : |h| < δ := by rw [hh_abs]; exact (min_le_left _ _).trans_lt (half_lt_self hδ)
    have hhL : h * L = |h| * |L| := by
      rw [hh_abs]; dsimp only [h]
      split_ifs with hp
      · rw [one_mul, abs_of_pos hp]
      · rw [neg_one_mul, neg_mul, abs_of_nonpos (not_lt.mp hp), mul_neg]
    have hstep := hbound h hh_lt
    rw [hhL, ← sq_abs h] at hstep
    have hle_C : |h| * C ≤ |L| / 2 := by
      rw [hh_abs]
      have h1 : min (δ / 2) (|L| / (2 * C)) * C ≤ (|L| / (2 * C)) * C :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) hC_pos.le
      have h2 : (|L| / (2 * C)) * C = |L| / 2 := by field_simp [hC_pos.ne']
      linarith
    have hpos_h : 0 < |h| := by rw [hh_abs]; exact hmin_pos
    nlinarith
  -- Step 2: Second-order optimality yields `matQuad X ξ - matQuad Y η ≤ α ‖ξ - η‖² ≤ 3α ‖ξ - η‖²`.
  intro ξ η
  have hle_eps : ∀ ε > 0,
      matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2 ≤ 2 * ε * (‖ξ‖ ^ 2 + ‖η‖ ^ 2) := by
    intro ε hε
    obtain ⟨δ, hδ, hle⟩ := hdir ξ η ε hε
    have h1 := hle (δ / 2) (by rw [abs_of_pos (half_pos hδ)]; linarith)
    rw [hlin_zero ξ η, mul_zero, zero_add] at h1
    have hsq_pos : 0 < (δ / 2) ^ 2 := by positivity
    nlinarith
  have hnonpos : matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2 ≤ 0 := by
    by_contra hpos
    push Not at hpos
    let R : ℝ := ‖ξ‖ ^ 2 + ‖η‖ ^ 2 + 1
    have hR : 0 < R := by positivity
    have h1 := hle_eps ((matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2) / (4 * R)) (by positivity)
    have h2 : 2 * ((matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2) / (4 * R)) * R =
        (matQuad X ξ - matQuad Y η - α * ‖ξ - η‖ ^ 2) / 2 := by
      field_simp [hR.ne']; norm_num
    nlinarith [norm_nonneg ξ, norm_nonneg η]
  linarith [mul_nonneg hα (sq_nonneg ‖ξ - η‖)]

end SemijetsAndDefs

section ConsistencyAndStability

variable {d : ℕ}

/-- **16.12 Classical-to-viscosity consistency on `MultiState d`.**
Any `C^{1,2}` classical solution of `-∂_t u - F(t, x, u, ∇u, D²u) = 0` on an open set `Q` is a
second-order parabolic viscosity solution in the Crandall–Ishii–Lions semijet framework.
This differs from [crandallishii1992] (Section 2) by proving both semijet inclusions directly
from the directional Taylor expansion and Loewner-order monotonicity on `MultiState d`. -/
@[main_result, cite crandallishii1992 "Section 2, Consistency of classical and viscosity solutions"
  (relation := adapted)]
theorem multi_classical_is_viscosity_solution
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hEll : IsMultiDegenerateElliptic F)
    {Q : Set (ℝ × MultiState d)} (hQ_open : IsOpen Q)
    {u u_t : ℝ → MultiState d → ℝ} {gradU : ℝ → MultiState d → MultiState d}
    {hessU : ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ}
    (hhess_symm : ∀ t x, (hessU t x).IsSymm)
    (hu_exp : ∀ t x, ∀ ε > 0, ∃ δ > 0, ∀ s y, dist (s, y) (t, x) < δ →
      |u s y - (u t x + u_t t x * (s - t) + ⟪gradU t x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * matQuad (hessU t x) (y - x))| ≤ ε * (|s - t| + ‖y - x‖ ^ 2))
    (hpde : ∀ t x, (t, x) ∈ Q → -u_t t x - F t x (u t x) (gradU t x) (hessU t x) = 0) :
    IsMultiSecondOrderSolution F Q u := by
  have hjet_le : ∀ {t x} {a : ℝ} {p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ}
      {u' : ℝ → MultiState d → ℝ} {at_ : ℝ} {pt : MultiState d}
      {Xt : Matrix (Fin d) (Fin d) ℝ},
      (t, x) ∈ Q → X.IsSymm → Xt.IsSymm →
      (∀ ε > 0, ∃ δ > 0, ∀ s y, dist (s, y) (t, x) < δ →
        |u' s y - (u' t x + at_ * (s - t) + ⟪pt, y - x⟫_ℝ +
          (1 / 2 : ℝ) * matQuad Xt (y - x))| ≤ ε * (|s - t| + ‖y - x‖ ^ 2)) →
      IsMultiParabolicSuperjet Q u' t x a p X →
      at_ = a ∧ pt = p ∧ (X - Xt).PosSemidef := by
    intro t x a p X u' at_ pt Xt hmem hX hXt hexp ⟨_, hsup⟩
    have hdiff_nn : ∀ ε > 0, ∃ δ > 0, ∀ s y, dist (s, y) (t, x) < δ →
        0 ≤ (a - at_) * (s - t) + ⟪p - pt, y - x⟫_ℝ +
          (1 / 2 : ℝ) * matQuad (X - Xt) (y - x) + 2 * ε * (|s - t| + ‖y - x‖ ^ 2) := by
      intro ε hε
      obtain ⟨δ₁, hδ₁, h₁⟩ := hexp ε hε
      obtain ⟨δ₂, hδ₂, h₂⟩ := hsup ε hε
      obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.isOpen_iff.mp hQ_open (t, x) hmem
      refine ⟨min δ₁ (min δ₂ δ₃),
        lt_min hδ₁ (lt_min hδ₂ hδ₃), fun s y hd ↦ ?_⟩
      have hd₁ := h₁ s y (hd.trans_le (min_le_left _ _))
      have hd₂ := h₂ s y (h₃ (hd.trans_le ((min_le_right _ _).trans (min_le_right _ _))))
        (hd.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
      have hlo := (abs_le.mp hd₁).1
      rw [matQuad_sub]
      have hip : ⟪p - pt, y - x⟫_ℝ = ⟪p, y - x⟫_ℝ - ⟪pt, y - x⟫_ℝ :=
        inner_sub_left p pt (y - x)
      linarith
    have hat : at_ = a := by
      by_contra hne
      have hpos : 0 < |a - at_| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
      obtain ⟨δ, hδ, hle⟩ := hdiff_nn (|a - at_| / 4) (by linarith)
      let σ : ℝ := if 0 < a - at_ then -(δ / 2) else δ / 2
      have hdist : dist (t + σ, x) (t, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨?_, by simpa using hδ⟩
        rw [Real.dist_eq, add_sub_cancel_left]
        dsimp only [σ]; split_ifs <;> simp [abs_of_pos (half_pos hδ)] <;> linarith
      have h := hle (t + σ) x hdist
      simp only [add_sub_cancel_left, sub_self, inner_zero_right, matQuad,
        PiLp.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, norm_zero, sq] at h
      dsimp only [σ] at h
      split_ifs at h with hp
      · rw [abs_of_pos hp, abs_of_neg (by linarith : -(δ / 2) < 0)] at h; nlinarith
      · push Not at hp
        have hlt : a - at_ < 0 := lt_of_le_of_ne hp (sub_ne_zero.mpr (Ne.symm hne))
        rw [abs_of_neg hlt, abs_of_pos (half_pos hδ)] at h; nlinarith
    have hpt : pt = p := by
      by_contra hne
      have hpos : 0 < ‖p - pt‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hne))
      let v : MultiState d := p - pt
      let M : ℝ := |matQuad (X - Xt) v| + 1
      have hM : 0 < M := by positivity
      obtain ⟨δ, hδ, hle⟩ := hdiff_nn (1 / 2) (by norm_num)
      let τ : ℝ := min (δ / (2 * (‖v‖ + 1))) (‖v‖ ^ 2 / (2 * (M + ‖v‖ ^ 2)))
      have hτ_pos : 0 < τ := lt_min (div_pos hδ (by positivity)) (by positivity)
      have hdist : dist (t, x - τ • v) (t, x) < δ := by
        rw [Prod.dist_eq, max_lt_iff]
        refine ⟨by simpa using hδ, ?_⟩
        rw [dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hτ_pos.le]
        have hτ1 : τ ≤ δ / (2 * (‖v‖ + 1)) := min_le_left _ _
        have h1 : τ * (‖v‖ + 1) ≤ δ / 2 := by
          have := mul_le_mul_of_nonneg_right hτ1 (by positivity : 0 ≤ ‖v‖ + 1)
          have heq : δ / (2 * (‖v‖ + 1)) * (‖v‖ + 1) = δ / 2 := by field_simp
          linarith
        nlinarith [norm_nonneg v]
      have := hle t (x - τ • v) hdist
      simp only [sub_self, mul_zero, zero_add, abs_zero, sub_sub_cancel_left] at this
      have hip : ⟪v, -(τ • v)⟫_ℝ = -τ * ‖v‖ ^ 2 := by
        rw [inner_neg_right, inner_smul_right, real_inner_self_eq_norm_sq]; ring
      have hmq : matQuad (X - Xt) (-(τ • v)) = τ ^ 2 * matQuad (X - Xt) v := by
        simp only [matQuad, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
      have hn2 : ‖-(τ • v)‖ ^ 2 = τ ^ 2 * ‖v‖ ^ 2 := by
        rw [norm_neg, norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
      rw [hip, hmq, hn2] at this
      have hτ_ub : τ ≤ ‖v‖ ^ 2 / (2 * (M + ‖v‖ ^ 2)) := min_le_right _ _
      have hmq_le : (1 / 2 : ℝ) * matQuad (X - Xt) v ≤ M := by
        linarith [le_abs_self (matQuad (X - Xt) v)]
      have hmul : τ * (M + ‖v‖ ^ 2) ≤ ‖v‖ ^ 2 / 2 := by
        have := mul_le_mul_of_nonneg_right hτ_ub (by positivity : 0 ≤ M + ‖v‖ ^ 2)
        have heq : ‖v‖ ^ 2 / (2 * (M + ‖v‖ ^ 2)) * (M + ‖v‖ ^ 2) = ‖v‖ ^ 2 / 2 := by
          field_simp
        linarith
      have hsq_bound : (1 / 2 : ℝ) * (τ ^ 2 * matQuad (X - Xt) v) + (τ ^ 2 * ‖v‖ ^ 2)
          ≤ τ * (‖v‖ ^ 2 / 2) := by
        calc (1 / 2 : ℝ) * (τ ^ 2 * matQuad (X - Xt) v) + (τ ^ 2 * ‖v‖ ^ 2)
            = τ ^ 2 * ((1 / 2 : ℝ) * matQuad (X - Xt) v + ‖v‖ ^ 2) := by ring
          _ ≤ τ ^ 2 * (M + ‖v‖ ^ 2) := by
              nlinarith [sq_nonneg τ]
          _ = τ * (τ * (M + ‖v‖ ^ 2)) := by ring
          _ ≤ τ * (‖v‖ ^ 2 / 2) := mul_le_mul_of_nonneg_left hmul hτ_pos.le
      have hpos_term : 0 < τ * ‖v‖ ^ 2 := mul_pos hτ_pos (sq_pos_of_pos hpos)
      linarith
    have hpsd : (X - Xt).PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨hX.sub hXt, fun v ↦ ?_⟩
      let ξ : MultiState d := (EuclideanSpace.equiv (Fin d) ℝ).symm v
      have hq : ∀ ε > 0, 0 ≤ (1 / 2 : ℝ) * matQuad (X - Xt) ξ + 2 * ε * ‖ξ‖ ^ 2 := by
        intro ε hε
        obtain ⟨δ, hδ, hle⟩ := hdiff_nn ε hε
        let τ : ℝ := δ / (2 * (‖ξ‖ + 1))
        have hτ_pos : 0 < τ := div_pos hδ (by positivity)
        have hdist : dist (t, x + τ • ξ) (t, x) < δ := by
          rw [Prod.dist_eq, max_lt_iff]
          refine ⟨by simpa using hδ, ?_⟩
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hτ_pos.le]
          have : τ * (‖ξ‖ + 1) = δ / 2 := by dsimp [τ]; field_simp
          nlinarith [norm_nonneg ξ]
        have h := hle t (x + τ • ξ) hdist
        simp only [sub_self, mul_zero, zero_add, abs_zero, add_sub_cancel_left, hat, hpt,
          inner_zero_left] at h
        have hmq : matQuad (X - Xt) (τ • ξ) = τ ^ 2 * matQuad (X - Xt) ξ := by
          simp only [matQuad, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦ by ring
        have hn2 : ‖τ • ξ‖ ^ 2 = τ ^ 2 * ‖ξ‖ ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hτ_pos.le, mul_pow]
        rw [hmq, hn2] at h
        have hfac :
            0 ≤ τ ^ 2 * ((1 / 2 : ℝ) * matQuad (X - Xt) ξ + 2 * ε * ‖ξ‖ ^ 2) := by
          linarith
        exact nonneg_of_mul_nonneg_right hfac (sq_pos_of_pos hτ_pos)
      have hmq_nn : 0 ≤ matQuad (X - Xt) ξ := by
        by_contra hneg; push Not at hneg
        by_cases hξ0 : ‖ξ‖ = 0
        · rw [norm_eq_zero] at hξ0
          rw [hξ0] at hneg
          simp only [matQuad, PiLp.zero_apply, mul_zero, Finset.sum_const_zero] at hneg
          exact lt_irrefl 0 hneg
        · have hξ_pos : 0 < ‖ξ‖ ^ 2 :=
            sq_pos_of_pos (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0))
          have hε_pos : 0 < (-matQuad (X - Xt) ξ) / (8 * ‖ξ‖ ^ 2) :=
            div_pos (neg_pos.mpr hneg) (by positivity)
          have h := hq ((-matQuad (X - Xt) ξ) / (8 * ‖ξ‖ ^ 2)) hε_pos
          have heq : 2 * ((-matQuad (X - Xt) ξ) / (8 * ‖ξ‖ ^ 2)) * ‖ξ‖ ^ 2 =
              -(1 / 4 : ℝ) * matQuad (X - Xt) ξ := by field_simp; ring
          linarith
      have heq : star v ⬝ᵥ ((X - Xt).mulVec v) = matQuad (X - Xt) ξ := by
        simp only [matQuad, Matrix.mulVec, dotProduct, star_trivial]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        change v r * ((X - Xt) r c * v c) = (X - Xt) r c * v c * v r
        ring
      rwa [heq]
    exact ⟨hat, hpt, hpsd⟩
  refine ⟨?_, ?_⟩
  · intro t x a p X hmem hsup
    obtain ⟨hat, hpt, hpsd⟩ := hjet_le hmem hsup.1 (hhess_symm t x) (hu_exp t x) hsup
    have hF := hEll t x (u t x) p (hessU t x) X hpsd
    have hp := hpde t x hmem
    rw [hat, hpt] at hp
    linarith
  · intro t x b p Y hmem ⟨hY, hsub⟩
    have hneg_sup : IsMultiParabolicSuperjet Q (fun s y ↦ -u s y) t x (-b) (-p) (-Y) := by
      refine ⟨hY.neg, fun ε hε ↦ ?_⟩
      obtain ⟨δ, hδ, h⟩ := hsub ε hε
      refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
      have hs := h s y hq hd
      have hmq : matQuad (-Y) (y - x) = -matQuad Y (y - x) := by
        simp only [matQuad, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hmq, inner_neg_left]
      linarith
    have hneg_exp : ∀ ε > 0, ∃ δ > 0, ∀ s y, dist (s, y) (t, x) < δ →
        |(-u s y) - ((-u t x) + (-u_t t x) * (s - t) + ⟪-gradU t x, y - x⟫_ℝ +
          (1 / 2 : ℝ) * matQuad (-hessU t x) (y - x))| ≤ ε * (|s - t| + ‖y - x‖ ^ 2) := by
      intro ε hε
      obtain ⟨δ, hδ, h⟩ := hu_exp t x ε hε
      refine ⟨δ, hδ, fun s y hd ↦ ?_⟩
      have hs := h s y hd
      have hmq : matQuad (-hessU t x) (y - x) = -matQuad (hessU t x) (y - x) := by
        simp only [matQuad, Matrix.neg_apply, neg_mul, Finset.sum_neg_distrib]
      rw [hmq, inner_neg_left]
      have habs : |-u s y - (-u t x + -u_t t x * (s - t) + -⟪gradU t x, y - x⟫_ℝ +
            1 / 2 * -matQuad (hessU t x) (y - x))| =
          |u s y - (u t x + u_t t x * (s - t) + ⟪gradU t x, y - x⟫_ℝ +
            1 / 2 * matQuad (hessU t x) (y - x))| := by
        rw [← abs_neg]; congr 1; ring
      linarith
    obtain ⟨hat, hpt, hpsd⟩ := hjet_le hmem hY.neg (hhess_symm t x).neg hneg_exp hneg_sup
    have hbt : u_t t x = b := by linarith
    have hpg : gradU t x = p := by
      have := congrArg Neg.neg hpt; simpa using this
    have hpsd' : (hessU t x - Y).PosSemidef := by
      convert hpsd using 1; abel
    have hF := hEll t x (u t x) p Y (hessU t x) hpsd'
    have hp := hpde t x hmem
    rw [hbt, hpg] at hp
    linarith

/-- **16.12 Pointwise supremum stability of second-order viscosity subsolutions** (Perron engine):
if every `w ∈ 𝒮` is a viscosity subsolution of `-∂_t w - F ≤ 0` and
`U(t, x) = sSup ((fun w ↦ w t x) '' 𝒮)` is attained at `(t, x)` by some `w₀ ∈ 𝒮`,
then `U` satisfies the subsolution inequality at
`(t, x)`. -/
theorem multi_viscosity_subsolution_sSup_at
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)}
    {𝒮 : Set (ℝ → MultiState d → ℝ)}
    (hsub : ∀ w ∈ 𝒮, IsMultiSecondOrderSubsolution F Q w)
    (hbdd : ∀ s y, (s, y) ∈ Q →
      BddAbove ((fun w : ℝ → MultiState d → ℝ ↦ w s y) '' 𝒮))
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q)
    {w₀ : ℝ → MultiState d → ℝ} (hw₀ : w₀ ∈ 𝒮)
    (hatt : sSup ((fun w : ℝ → MultiState d → ℝ ↦ w t x) '' 𝒮) = w₀ t x)
    {a : ℝ} {p : MultiState d} {X : Matrix (Fin d) (Fin d) ℝ}
    (hjet : IsMultiParabolicSuperjet Q
      (fun s y ↦ sSup ((fun w : ℝ → MultiState d → ℝ ↦ w s y) '' 𝒮)) t x a p X) :
    -a - F t x (sSup ((fun w : ℝ → MultiState d → ℝ ↦ w t x) '' 𝒮)) p X ≤ 0 := by
  have hw₀_jet : IsMultiParabolicSuperjet Q w₀ t x a p X := by
    refine ⟨hjet.1, fun ε hε ↦ ?_⟩
    obtain ⟨δ, hδ, h⟩ := hjet.2 ε hε
    refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
    have hle : w₀ s y ≤ sSup ((fun w : ℝ → MultiState d → ℝ ↦ w s y) '' 𝒮) :=
      le_csSup (hbdd s y hq) ⟨w₀, hw₀, rfl⟩
    have hsup := h s y hq hd
    dsimp only at hsup
    rw [hatt] at hsup
    exact hle.trans hsup
  rw [hatt]
  exact hsub w₀ hw₀ t x a p X hmem hw₀_jet

/-- **16.12 Pointwise maximum stability** of multidimensional second-order viscosity subsolutions.
This differs from [crandallishii1992] (Section 4) by establishing pointwise binary-maximum
closure directly in the `MultiState d` parabolic superjet definition. -/
@[main_result, cite crandallishii1992 "Section 4, Stability of viscosity subsolutions"
  (relation := adapted)]
theorem multi_viscosity_subsolution_sup
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {u₁ u₂ : ℝ → MultiState d → ℝ}
    (h₁ : IsMultiSecondOrderSubsolution F Q u₁)
    (h₂ : IsMultiSecondOrderSubsolution F Q u₂) :
    IsMultiSecondOrderSubsolution F Q (fun s y ↦ max (u₁ s y) (u₂ s y)) := by
  intro t x a p X hmem hjet
  rcases le_total (u₁ t x) (u₂ t x) with hle | hle
  · have hm : max (u₁ t x) (u₂ t x) = u₂ t x := max_eq_right hle
    have hjet₂ : IsMultiParabolicSuperjet Q u₂ t x a p X :=
      ⟨hjet.1, fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        exact (le_max_right _ _).trans (by simpa only [hm] using h s y hq hd)⟩
    simpa only [hm] using h₂ t x a p X hmem hjet₂
  · have hm : max (u₁ t x) (u₂ t x) = u₁ t x := max_eq_left hle
    have hjet₁ : IsMultiParabolicSuperjet Q u₁ t x a p X :=
      ⟨hjet.1, fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        exact (le_max_left _ _).trans (by simpa only [hm] using h s y hq hd)⟩
    simpa only [hm] using h₁ t x a p X hmem hjet₁

/-- **16.12 Pointwise minimum stability** of multidimensional second-order viscosity
supersolutions. -/
theorem multi_viscosity_supersolution_inf
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    {Q : Set (ℝ × MultiState d)} {v₁ v₂ : ℝ → MultiState d → ℝ}
    (h₁ : IsMultiSecondOrderSupersolution F Q v₁)
    (h₂ : IsMultiSecondOrderSupersolution F Q v₂) :
    IsMultiSecondOrderSupersolution F Q (fun s y ↦ min (v₁ s y) (v₂ s y)) := by
  intro t x b p Y hmem hjet
  rcases le_total (v₁ t x) (v₂ t x) with hle | hle
  · have hm : min (v₁ t x) (v₂ t x) = v₁ t x := min_eq_left hle
    have hjet₁ : IsMultiParabolicSubjet Q v₁ t x b p Y :=
      ⟨hjet.1, fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        have hs := h s y hq hd
        dsimp only at hs ⊢
        rw [hm] at hs
        exact hs.trans (min_le_left _ _)⟩
    simpa only [hm] using h₁ t x b p Y hmem hjet₁
  · have hm : min (v₁ t x) (v₂ t x) = v₂ t x := min_eq_right hle
    have hjet₂ : IsMultiParabolicSubjet Q v₂ t x b p Y :=
      ⟨hjet.1, fun ε hε ↦ by
        obtain ⟨δ, hδ, h⟩ := hjet.2 ε hε
        refine ⟨δ, hδ, fun s y hq hd ↦ ?_⟩
        have hs := h s y hq hd
        dsimp only at hs ⊢
        rw [hm] at hs
        exact hs.trans (min_le_right _ _)⟩
    simpa only [hm] using h₂ t x b p Y hmem hjet₂

end ConsistencyAndStability

section SupConvolutionAndComparison

variable {d : ℕ}

/-- **16.12 Space-time sup-convolution regularization** (`[crandallishii1992]`, Appendix A):
`u^ε(t, x) = sup_{(s, y) ∈ Q} { u(s, y) - (1 / (2 ε)) (|t - s|² + ‖x - y‖²) }`. -/
def multiSupConv (Q : Set (ℝ × MultiState d)) (u : ℝ → MultiState d → ℝ)
    (ε : ℝ) (t : ℝ) (x : MultiState d) : ℝ :=
  sSup ((fun q : ℝ × MultiState d ↦
    u q.1 q.2 - (1 / (2 * ε)) * ((t - q.1) ^ 2 + ‖x - q.2‖ ^ 2)) '' Q)

/-- **16.12 Global approximation bounds for sup-convolution on compact cylinders.**
On any compact set `Q` where `u` is bounded by `M` (`|u| ≤ M`), for every `ε > 0`:
1. `u(t, x) ≤ multiSupConv Q u ε t x` for all `(t, x) ∈ Q`;
2. any maximizer `(s*, y*) ∈ Q` satisfies `(t - s*)² + ‖x - y*‖² ≤ 4 M ε`. -/
theorem multiSupConv_bounds {Q : Set (ℝ × MultiState d)} (hQc : IsCompact Q)
    {u : ℝ → MultiState d → ℝ} (hu_cont : ContinuousOn (Function.uncurry u) Q)
    {M ε : ℝ} (hε : 0 < ε) (hu_bd : ∀ t x, (t, x) ∈ Q → |u t x| ≤ M)
    {t : ℝ} {x : MultiState d} (hmem : (t, x) ∈ Q) :
    u t x ≤ multiSupConv Q u ε t x ∧
      ∀ s y, (s, y) ∈ Q →
        u s y - (1 / (2 * ε)) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) = multiSupConv Q u ε t x →
        (t - s) ^ 2 + ‖x - y‖ ^ 2 ≤ 4 * M * ε := by
  let obj : ℝ × MultiState d → ℝ := fun q ↦
    u q.1 q.2 - (1 / (2 * ε)) * ((t - q.1) ^ 2 + ‖x - q.2‖ ^ 2)
  have hobj_cont : ContinuousOn obj Q :=
    hu_cont.sub (continuous_const.mul
      (((continuous_const.sub continuous_fst).pow 2).add
        ((continuous_const.sub continuous_snd).norm.pow 2))).continuousOn
  have hbdd : BddAbove (obj '' Q) := (hQc.image_of_continuousOn hobj_cont).bddAbove
  have hle : u t x ≤ multiSupConv Q u ε t x := by
    have heq : obj (t, x) = u t x := by simp [obj]
    exact heq ▸ le_csSup hbdd ⟨(t, x), hmem, rfl⟩
  refine ⟨hle, fun s y hq heq ↦ ?_⟩
  have h1 : u t x ≤ u s y - (1 / (2 * ε)) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) := heq ▸ hle
  have hu1 := (abs_le.mp (hu_bd t x hmem)).1
  have hu2 := (abs_le.mp (hu_bd s y hq)).2
  have hpen : (1 / (2 * ε)) * ((t - s) ^ 2 + ‖x - y‖ ^ 2) ≤ 2 * M := by linarith
  have hmul := mul_le_mul_of_nonneg_left hpen (by positivity : 0 ≤ 2 * ε)
  have hsimp : (2 * ε) * ((1 / (2 * ε)) * ((t - s) ^ 2 + ‖x - y‖ ^ 2)) =
      (t - s) ^ 2 + ‖x - y‖ ^ 2 := by field_simp [hε.ne']
  linarith

/-- **16.12 Parabolic Crandall–Ishii lemma predicate** on a cylinder
`Q = Icc 0 T ×ˢ Metric.closedBall 0 R` for backward parabolic equations `-∂_t u - F = 0`.
Captures the finite-dimensional Alexandrov–Jensen theorem (`[crandallishii1992]`, Theorem 8.3):
at an interior maximum `(t*, x*, y*)` of `u(t, x) - v(t, y) - (α / 2) ‖x - y‖² - δ / t` on
`Ioc 0 T ×ˢ closedBall 0 R ×ˢ closedBall 0 R`, there exist `a, b ∈ ℝ` and symmetric `d × d`
matrices `X, Y` such that `(a, α(x* - y*), X) ∈ 𝒫^{2,+}_Q u(t*, x*)`,
`(b, α(x* - y*), Y) ∈ 𝒫^{2,-}_Q v(t*, y*)`, `a - b = -δ / t*²`, and
`IsCrandallIshiiMatrixIneq α X Y`. -/
def HasParabolicIshii (T R : ℝ) (u v : ℝ → MultiState d → ℝ) : Prop :=
  let Q := Icc (0 : ℝ) T ×ˢ Metric.closedBall (0 : MultiState d) R
  ∀ α δ : ℝ, 0 < α → 0 < δ → ∀ tstar xstar ystar,
    tstar ∈ Ioo 0 T → xstar ∈ Metric.ball (0 : MultiState d) R →
    ystar ∈ Metric.ball (0 : MultiState d) R →
    IsMaxOn (fun q : ℝ × MultiState d × MultiState d ↦
      u q.1 q.2.1 - v q.1 q.2.2 - (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2 - δ / q.1)
      (Ioc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R ×ˢ
        Metric.closedBall (0 : MultiState d) R)
      (tstar, xstar, ystar) →
    ∃ (a b : ℝ) (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsMultiParabolicSuperjet Q u tstar xstar a (α • (xstar - ystar)) X ∧
      IsMultiParabolicSubjet Q v tstar ystar b (α • (xstar - ystar)) Y ∧
      a - b = -(δ / tstar ^ 2) ∧
      IsCrandallIshiiMatrixIneq α X Y

/-- **16.12 Multidimensional Crandall–Ishii–Lions second-order viscosity comparison principle**
on bounded parabolic cylinders `Q = [0, T] × closedBall 0 R` for backward parabolic PDEs
`-∂_t u - F(t, x, u, ∇u, D²u) = 0`.
For any proper degenerate-elliptic Hamiltonian `F` satisfying the standard Crandall–Ishii–Lions
structural continuity bound
`F(t, x, r, α(x - y), X) - F(t, y, r, α(x - y), Y) ≤ ω (α ‖x - y‖² + ‖x - y‖)`
whenever `IsCrandallIshiiMatrixIneq α X Y` (with `ω : ℝ → ℝ`,
`Tendsto ω (𝓝 0) (𝓝 0)`), if `u` is a
continuous viscosity subsolution and `v` is a continuous viscosity supersolution with `u ≤ v` on
the parabolic boundary `({T} × closedBall 0 R) ∪ ([0, T] × sphere 0 R)`, and `HasParabolicIshii`
holds (the finite-dimensional Alexandrov–Jensen matrix pairing, proved outright for `C²` pairs in
`multi_crandall_ishii_smooth_pair`), then `u ≤ v` throughout `[0, T] × closedBall 0 R`.
This differs from [crandallishii1992] (Theorem 8.2) by factoring the finite-dimensional
Alexandrov–Jensen matrix pairing as the explicit hypothesis `HasParabolicIshii` and executing the
full variable-doubling compactness argument directly on `MultiState d`. -/
@[main_result, cite crandallishii1992 "Theorem 8.2, Parabolic viscosity comparison principle"
  (relation := adapted)]
theorem multi_viscosity_comparison_of_ishii
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hProp : IsMultiProper F)
    {ω : ℝ → ℝ} (hω_lim : Tendsto ω (𝓝 0) (𝓝 0))
    (hF_struct : ∀ α : ℝ, 0 < α → ∀ t x y r (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsCrandallIshiiMatrixIneq α X Y →
      F t x r (α • (x - y)) X - F t y r (α • (x - y)) Y ≤
        ω (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {u v : ℝ → MultiState d → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R))
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R))
    (hu_sub : IsMultiSecondOrderSubsolution F
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R) u)
    (hv_sup : IsMultiSecondOrderSupersolution F
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R) v)
    (hishii : HasParabolicIshii T R u v)
    (hbdy_T : ∀ x ∈ Metric.closedBall (0 : MultiState d) R, u T x ≤ v T x)
    (hbdy_S : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.sphere (0 : MultiState d) R,
      u t x ≤ v t x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (0 : MultiState d) R,
      u t x ≤ v t x := by
  let B := Metric.closedBall (0 : MultiState d) R
  let Q := Icc (0 : ℝ) T ×ˢ B
  have hB_comp : IsCompact B := isCompact_closedBall (0 : MultiState d) R
  have hQ_comp : IsCompact Q := isCompact_Icc.prod hB_comp
  by_contra hcon; push Not at hcon
  obtain ⟨t₀', ht₀', x₀, hx₀, hlt₀'⟩ := hcon
  -- Ensure we have a strict violation point `(t₀, x₀)` with `0 < t₀ < T`.
  have ht₀'_lt : t₀' < T :=
    lt_of_le_of_ne ht₀'.2 (by rintro rfl; linarith [hbdy_T x₀ hx₀])
  obtain ⟨t₀, ht₀_pos, ht₀_lt, hlt₀⟩ :
      ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < T ∧ v t₀ x₀ < u t₀ x₀ := by
    by_cases hp : 0 < t₀'
    · exact ⟨t₀', hp, ht₀'_lt, hlt₀'⟩
    · have ht₀'_eq : t₀' = 0 := le_antisymm (not_lt.mp hp) ht₀'.1
      have hdiff_c : ContinuousOn (fun s ↦ u s x₀ - v s x₀) (Icc 0 T) :=
        (hu_cont.sub hv_cont).comp (continuous_id.prodMk continuous_const).continuousOn
          fun s hs ↦ ⟨hs, hx₀⟩
      have hev : ∀ᶠ s in 𝓝[Icc 0 T] 0, 0 < u s x₀ - v s x₀ :=
        (hdiff_c 0 ⟨le_rfl, hT.le⟩).tendsto.eventually
          (lt_mem_nhds (by rw [← ht₀'_eq]; linarith))
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨r, hr_pos, hr⟩ := Metric.eventually_nhds_iff.mp hev
      let t₁ : ℝ := min (r / 2) (T / 2)
      have ht₁_pos : 0 < t₁ := lt_min (half_pos hr_pos) (half_pos hT)
      have ht₁_lt : t₁ < T := (min_le_right _ _).trans_lt (half_lt_self hT)
      have ht₁_dist : dist t₁ 0 < r := by
        rw [Real.dist_eq, sub_zero, abs_of_pos ht₁_pos]
        exact (min_le_left _ _).trans_lt (half_lt_self hr_pos)
      exact ⟨t₁, ht₁_pos, ht₁_lt,
        sub_pos.mp (hr ht₁_dist ⟨ht₁_pos.le, ht₁_lt.le⟩)⟩
  -- Pick `δ > 0` small enough that `u t₀ x₀ - v t₀ x₀ - δ / t₀ = gap > 0`.
  let δ : ℝ := (u t₀ x₀ - v t₀ x₀) * t₀ / 2
  have hδ_pos : 0 < δ := by
    have : 0 < u t₀ x₀ - v t₀ x₀ := by linarith
    positivity
  let gap : ℝ := (u t₀ x₀ - v t₀ x₀) / 2
  have hgap_pos : 0 < gap := by dsimp [gap]; linarith
  have h0_val : gap ≤ u t₀ x₀ - v t₀ x₀ - δ / t₀ := by
    dsimp [δ, gap]
    have hne : t₀ ≠ 0 := ht₀_pos.ne'
    field_simp [hne]; ring_nf; rfl
  -- Bound `|u|` and `|v|` uniformly on the compact cylinder `Q`.
  obtain ⟨M_u, hM_u⟩ : ∃ M : ℝ, ∀ t x, (t, x) ∈ Q → |u t x| ≤ M := by
    obtain ⟨M, hM⟩ := (hQ_comp.image_of_continuousOn hu_cont).isBounded.subset_closedBall 0
    refine ⟨max M 0, fun t x hq ↦ ?_⟩
    have hm := hM ⟨(t, x), hq, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm.trans (le_max_left M 0)
  obtain ⟨M_v, hM_v⟩ : ∃ M : ℝ, ∀ t x, (t, x) ∈ Q → |v t x| ≤ M := by
    obtain ⟨M, hM⟩ := (hQ_comp.image_of_continuousOn hv_cont).isBounded.subset_closedBall 0
    refine ⟨max M 0, fun t x hq ↦ ?_⟩
    have hm := hM ⟨(t, x), hq, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact hm.trans (le_max_left M 0)
  let M_tot : ℝ := max (M_u + M_v) 1
  have hM_tot_pos : 0 < M_tot := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  -- Cutoff `tc ∈ (0, t₀)` near `t = 0` so `u - v - δ / t ≤ 0` on `(0, tc] × B × B`.
  let tc : ℝ := min (δ / (2 * M_tot)) (t₀ / 2)
  have htc_pos : 0 < tc := lt_min (by positivity) (half_pos ht₀_pos)
  have htc_le_t₀ : tc ≤ t₀ := (min_le_right _ _).trans (half_le_self ht₀_pos.le)
  have htc_le_T : tc ≤ T := htc_le_t₀.trans ht₀_lt.le
  -- Compact domain `[tc, T] × B × B` on which we maximize the doubled function `Φ_α`.
  let Dset := Icc tc T ×ˢ B ×ˢ B
  have hD_comp : IsCompact Dset := isCompact_Icc.prod (hB_comp.prod hB_comp)
  have hD_ne : Dset.Nonempty :=
    ⟨(t₀, x₀, x₀), ⟨htc_le_t₀, ht₀_lt.le⟩, hx₀, hx₀⟩
  -- For every `α > 0`, pick a maximizer `(t_α, x_α, y_α) ∈ Dset` of `Φ_α`.
  have hex_max : ∀ α : ℝ, 0 < α → ∃ t_a x_a y_a,
      (t_a, x_a, y_a) ∈ Dset ∧
      IsMaxOn (fun q : ℝ × MultiState d × MultiState d ↦
        u q.1 q.2.1 - v q.1 q.2.2 - (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2 - δ / q.1)
        (Ioc 0 T ×ˢ B ×ˢ B) (t_a, x_a, y_a) ∧
      gap ≤ u t_a x_a - v t_a y_a - (α / 2) * ‖x_a - y_a‖ ^ 2 - δ / t_a ∧
      α * ‖x_a - y_a‖ ^ 2 ≤ 2 * (M_u + M_v) := fun α hα ↦ by
    let Φ : ℝ × MultiState d × MultiState d → ℝ := fun q ↦
      u q.1 q.2.1 - v q.1 q.2.2 - (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2 - δ / q.1
    have hΦ_cont : ContinuousOn Φ Dset := by
      have hu_c : ContinuousOn (fun q : ℝ × MultiState d × MultiState d ↦ u q.1 q.2.1) Dset :=
        hu_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨⟨htc_pos.le.trans hq.1.1, hq.1.2⟩, hq.2.1⟩
      have hv_c : ContinuousOn (fun q : ℝ × MultiState d × MultiState d ↦ v q.1 q.2.2) Dset :=
        hv_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
          fun q hq ↦ ⟨⟨htc_pos.le.trans hq.1.1, hq.1.2⟩, hq.2.2⟩
      have hp_c : ContinuousOn (fun q : ℝ × MultiState d × MultiState d ↦
          (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2) Dset :=
        (continuous_const.mul
          (((continuous_fst.comp continuous_snd).sub
            (continuous_snd.comp continuous_snd)).norm.pow 2)).continuousOn
      have ht_c : ContinuousOn (fun q : ℝ × MultiState d × MultiState d ↦ δ / q.1) Dset :=
        continuousOn_const.div continuous_fst.continuousOn
          fun q hq ↦ (htc_pos.trans_le hq.1.1).ne'
      exact ((hu_c.sub hv_c).sub hp_c).sub ht_c
    obtain ⟨⟨t_a, x_a, y_a⟩, hmem_a, hmax_a⟩ := hD_comp.exists_isMaxOn hD_ne hΦ_cont
    have hgap_a : gap ≤ Φ (t_a, x_a, y_a) := by
      have hm := hmax_a
        (show (t₀, x₀, x₀) ∈ Dset from ⟨⟨htc_le_t₀, ht₀_lt.le⟩, hx₀, hx₀⟩)
      have hm' : u t₀ x₀ - v t₀ x₀ - (α / 2) * ‖x₀ - x₀‖ ^ 2 - δ / t₀ ≤
          u t_a x_a - v t_a y_a - (α / 2) * ‖x_a - y_a‖ ^ 2 - δ / t_a := hm
      have hz : (α / 2) * ‖x₀ - x₀‖ ^ 2 = 0 := by simp
      change gap ≤ u t_a x_a - v t_a y_a - (α / 2) * ‖x_a - y_a‖ ^ 2 - δ / t_a
      linarith
    have hmax_all : IsMaxOn Φ (Ioc 0 T ×ˢ B ×ˢ B) (t_a, x_a, y_a) := fun q hq ↦ by
      by_cases hqt : tc ≤ q.1
      · exact hmax_a ⟨⟨hqt, hq.1.2⟩, hq.2⟩
      · push Not at hqt
        have hq_le : q.1 ≤ δ / (2 * M_tot) := hqt.le.trans (min_le_left _ _)
        have hpen_t : 2 * M_tot ≤ δ / q.1 := by
          rw [le_div_iff₀ hq.1.1]
          have := mul_le_mul_of_nonneg_left hq_le (by positivity : 0 ≤ 2 * M_tot)
          have heq : 2 * M_tot * (δ / (2 * M_tot)) = δ := by field_simp
          linarith
        have hux := (abs_le.mp (hM_u q.1 q.2.1 ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2.1⟩)).2
        have hvy := (abs_le.mp (hM_v q.1 q.2.2 ⟨⟨hq.1.1.le, hq.1.2⟩, hq.2.2⟩)).1
        have hpen_nn : 0 ≤ (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2 := by positivity
        have hle0 : Φ q ≤ 0 := by
          change u q.1 q.2.1 - v q.1 q.2.2 - (α / 2) * ‖q.2.1 - q.2.2‖ ^ 2 - δ / q.1 ≤ 0
          have : M_u + M_v ≤ M_tot := le_max_left _ _
          linarith
        have hgap_a' : gap ≤ Φ (t_a, x_a, y_a) := hgap_a
        change Φ q ≤ Φ (t_a, x_a, y_a)
        linarith
    have hpen_a : α * ‖x_a - y_a‖ ^ 2 ≤ 2 * (M_u + M_v) := by
      have hux := (abs_le.mp (hM_u t_a x_a
        ⟨⟨htc_pos.le.trans hmem_a.1.1, hmem_a.1.2⟩, hmem_a.2.1⟩)).2
      have hvy := (abs_le.mp (hM_v t_a y_a
        ⟨⟨htc_pos.le.trans hmem_a.1.1, hmem_a.1.2⟩, hmem_a.2.2⟩)).1
      have hdt : 0 ≤ δ / t_a := div_nonneg hδ_pos.le (htc_pos.le.trans hmem_a.1.1)
      dsimp only [Φ] at hgap_a
      linarith
    exact ⟨t_a, x_a, y_a, hmem_a, hmax_all, hgap_a, hpen_a⟩
  -- Pick `α_n = n + 1` and extract a convergent subsequence of `(t_n, x_n, y_n)`.
  choose ts xs ys hmem_n hmax_n hgap_n hpen_n using fun n : ℕ ↦
    hex_max ((n : ℝ) + 1) (by positivity)
  obtain ⟨⟨t_lim, x_lim, y_lim⟩, hlim_mem, φ, hφ_mono, hφ_tend⟩ :=
    hD_comp.tendsto_subseq hmem_n
  have hxy_dist : Tendsto (fun k ↦ ‖xs (φ k) - ys (φ k)‖) atTop (𝓝 0) := by
    refine squeeze_zero (g := fun k ↦ Real.sqrt (2 * (M_u + M_v) / ((φ k : ℝ) + 1)))
      (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) ?_
    · have h1 := hpen_n (φ k)
      have hpos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
      have hsq : ‖xs (φ k) - ys (φ k)‖ ^ 2 ≤ 2 * (M_u + M_v) / ((φ k : ℝ) + 1) := by
        rwa [le_div_iff₀' hpos]
      have hMu_nn : 0 ≤ M_u :=
        (abs_nonneg _).trans (hM_u 0 0 ⟨⟨le_rfl, hT.le⟩, Metric.mem_closedBall_self hR.le⟩)
      have hMv_nn : 0 ≤ M_v :=
        (abs_nonneg _).trans (hM_v 0 0 ⟨⟨le_rfl, hT.le⟩, Metric.mem_closedBall_self hR.le⟩)
      exact (Real.le_sqrt (norm_nonneg _) (div_nonneg (by linarith) hpos.le)).mpr hsq
    · have hnat : Tendsto (fun k ↦ ((φ k : ℝ) + 1)) atTop atTop :=
        (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
      have hdiv : Tendsto (fun k ↦ 2 * (M_u + M_v) / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop hnat
      simpa using hdiv.sqrt
  have hlim_eq : x_lim = y_lim := by
    have ht1 : Tendsto (fun k ↦ ‖xs (φ k) - ys (φ k)‖) atTop (𝓝 ‖x_lim - y_lim‖) :=
      (((continuous_fst.comp continuous_snd).sub
        (continuous_snd.comp continuous_snd)).norm.tendsto _).comp hφ_tend
    exact sub_eq_zero.mp (norm_eq_zero.mp (tendsto_nhds_unique ht1 hxy_dist))
  -- At `(t_lim, x_lim, x_lim)`, `u - v ≥ gap > 0`, so `t_lim < T` and `x_lim ∈ ball 0 R`.
  have hu_lim : Tendsto (fun k ↦ u (ts (φ k)) (xs (φ k))) atTop (𝓝 (u t_lim x_lim)) :=
    (hu_cont (t_lim, x_lim) ⟨⟨htc_pos.le.trans hlim_mem.1.1, hlim_mem.1.2⟩, hlim_mem.2.1⟩
      ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.prodMk (continuous_fst.comp continuous_snd)).tendsto _ |>.comp hφ_tend)
        (Eventually.of_forall fun k ↦
          ⟨⟨htc_pos.le.trans (hmem_n (φ k)).1.1, (hmem_n (φ k)).1.2⟩,
            (hmem_n (φ k)).2.1⟩))
  have hv_lim : Tendsto (fun k ↦ v (ts (φ k)) (ys (φ k))) atTop (𝓝 (v t_lim x_lim)) := by
    have hyl : v t_lim x_lim = v t_lim y_lim := by rw [hlim_eq]
    rw [hyl]
    exact (hv_cont (t_lim, y_lim)
        ⟨⟨htc_pos.le.trans hlim_mem.1.1, hlim_mem.1.2⟩, hlim_mem.2.2⟩
      ).tendsto.comp (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        ((continuous_fst.prodMk (continuous_snd.comp continuous_snd)).tendsto _ |>.comp hφ_tend)
        (Eventually.of_forall fun k ↦
          ⟨⟨htc_pos.le.trans (hmem_n (φ k)).1.1, (hmem_n (φ k)).1.2⟩,
            (hmem_n (φ k)).2.2⟩))
  have hlim_gap : gap ≤ u t_lim x_lim - v t_lim x_lim := by
    have h1 : ∀ k, gap ≤ u (ts (φ k)) (xs (φ k)) - v (ts (φ k)) (ys (φ k)) := fun k ↦ by
      have hp : 0 ≤ (((φ k : ℝ) + 1) / 2) * ‖xs (φ k) - ys (φ k)‖ ^ 2 := by positivity
      have hdt : 0 ≤ δ / ts (φ k) :=
        div_nonneg hδ_pos.le (htc_pos.le.trans (hmem_n (φ k)).1.1)
      linarith [hgap_n (φ k)]
    exact ge_of_tendsto (hu_lim.sub hv_lim) (Eventually.of_forall h1)
  have ht_lt_T : t_lim < T :=
    lt_of_le_of_ne hlim_mem.1.2 (by rintro heq; linarith [heq ▸ hbdy_T x_lim hlim_mem.2.1])
  have hx_ball : x_lim ∈ Metric.ball (0 : MultiState d) R := by
    have hne : x_lim ∉ Metric.sphere (0 : MultiState d) R := fun hs ↦ by
      linarith [hbdy_S t_lim ⟨htc_pos.le.trans hlim_mem.1.1, hlim_mem.1.2⟩ x_lim hs]
    rw [Metric.mem_ball]
    exact lt_of_le_of_ne (Metric.mem_closedBall.mp hlim_mem.2.1)
      (by simpa [Metric.mem_sphere] using hne)
  -- Show `α_k ‖x_k - y_k‖² → 0` by comparing against `(t_lim, x_lim, x_lim)`.
  have hpen_zero :
      Tendsto (fun k ↦ ((φ k : ℝ) + 1) * ‖xs (φ k) - ys (φ k)‖ ^ 2) atTop (𝓝 0) := by
    have hlim_sub : ∀ k, (((φ k : ℝ) + 1) / 2) * ‖xs (φ k) - ys (φ k)‖ ^ 2 ≤
        (u (ts (φ k)) (xs (φ k)) - v (ts (φ k)) (ys (φ k)) - δ / ts (φ k)) -
          (u t_lim x_lim - v t_lim x_lim - δ / t_lim) := fun k ↦ by
      have hm := hmax_n (φ k) (show (t_lim, x_lim, x_lim) ∈ Ioc 0 T ×ˢ B ×ˢ B from
        ⟨⟨htc_pos.trans_le hlim_mem.1.1, hlim_mem.1.2⟩, hlim_mem.2.1, hlim_mem.2.1⟩)
      have hm' : u t_lim x_lim - v t_lim x_lim - δ / t_lim ≤
          u (ts (φ k)) (xs (φ k)) - v (ts (φ k)) (ys (φ k)) -
            (((φ k : ℝ) + 1) / 2) * ‖xs (φ k) - ys (φ k)‖ ^ 2 - δ / ts (φ k) := by
        have hm0 : u t_lim x_lim - v t_lim x_lim -
            (((φ k : ℝ) + 1) / 2) * ‖x_lim - x_lim‖ ^ 2 - δ / t_lim ≤
            u (ts (φ k)) (xs (φ k)) - v (ts (φ k)) (ys (φ k)) -
              (((φ k : ℝ) + 1) / 2) * ‖xs (φ k) - ys (φ k)‖ ^ 2 - δ / ts (φ k) := hm
        have hz : (((φ k : ℝ) + 1) / 2) * ‖x_lim - x_lim‖ ^ 2 = 0 := by simp
        linarith
      linarith
    have ht_t : Tendsto (fun k ↦ δ / ts (φ k)) atTop (𝓝 (δ / t_lim)) :=
      tendsto_const_nhds.div ((continuous_fst.tendsto _).comp hφ_tend)
        (htc_pos.trans_le hlim_mem.1.1).ne'
    have hrhs_t : Tendsto (fun k ↦ 2 *
        ((u (ts (φ k)) (xs (φ k)) - v (ts (φ k)) (ys (φ k)) - δ / ts (φ k)) -
          (u t_lim x_lim - v t_lim x_lim - δ / t_lim))) atTop (𝓝 0) := by
      have hsub := ((hu_lim.sub hv_lim).sub ht_t).sub_const
        (u t_lim x_lim - v t_lim x_lim - δ / t_lim)
      rw [sub_self] at hsub
      simpa using hsub.const_mul 2
    exact squeeze_zero (fun k ↦ by positivity) (fun k ↦ by linarith [hlim_sub k]) hrhs_t
  -- Apply `hishii` at a sufficiently large index `k` to contradict `δ / T² > 0`!
  have hω_ev : ∀ᶠ k in atTop,
      ω (((φ k : ℝ) + 1) * ‖xs (φ k) - ys (φ k)‖ ^ 2 +
        ‖xs (φ k) - ys (φ k)‖) < δ / T ^ 2 :=
    (hω_lim.comp (by simpa using hpen_zero.add hxy_dist)).eventually
      (gt_mem_nhds (by positivity : 0 < δ / T ^ 2))
  have ht_ev : ∀ᶠ k in atTop, ts (φ k) ∈ Ioo 0 T :=
    ((continuous_fst.tendsto _).comp hφ_tend).eventually
      (isOpen_Ioo.mem_nhds ⟨htc_pos.trans_le hlim_mem.1.1, ht_lt_T⟩)
  have hx_ev : ∀ᶠ k in atTop, xs (φ k) ∈ Metric.ball (0 : MultiState d) R :=
    ((continuous_fst.comp continuous_snd).tendsto _ |>.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds hx_ball)
  have hy_ev : ∀ᶠ k in atTop, ys (φ k) ∈ Metric.ball (0 : MultiState d) R :=
    ((continuous_snd.comp continuous_snd).tendsto _ |>.comp hφ_tend).eventually
      (Metric.isOpen_ball.mem_nhds (by rwa [← hlim_eq]))
  obtain ⟨k, hk_ω, hk_t, hk_x, hk_y⟩ := (hω_ev.and (ht_ev.and (hx_ev.and hy_ev))).exists
  have hα_pos : (0 : ℝ) < (φ k : ℝ) + 1 := by positivity
  obtain ⟨a, b, X, Y, hjet_u, hjet_v, hab, hci⟩ :=
    hishii ((φ k : ℝ) + 1) δ hα_pos hδ_pos (ts (φ k)) (xs (φ k)) (ys (φ k))
      hk_t hk_x hk_y (hmax_n (φ k))
  have hu_ineq := hu_sub (ts (φ k)) (xs (φ k)) a _ X
    ⟨⟨hk_t.1.le, hk_t.2.le⟩, (hmem_n (φ k)).2.1⟩ hjet_u
  have hv_ineq := hv_sup (ts (φ k)) (ys (φ k)) b _ Y
    ⟨⟨hk_t.1.le, hk_t.2.le⟩, (hmem_n (φ k)).2.2⟩ hjet_v
  have hv_le_u : v (ts (φ k)) (ys (φ k)) ≤ u (ts (φ k)) (xs (φ k)) := by
    have hp : 0 ≤ (((φ k : ℝ) + 1) / 2) * ‖xs (φ k) - ys (φ k)‖ ^ 2 := by positivity
    have hdt : 0 ≤ δ / ts (φ k) := div_nonneg hδ_pos.le hk_t.1.le
    linarith [hgap_n (φ k)]
  have hF_prop := hProp (ts (φ k)) (xs (φ k))
    (v (ts (φ k)) (ys (φ k))) (u (ts (φ k)) (xs (φ k)))
    (((φ k : ℝ) + 1) • (xs (φ k) - ys (φ k))) X hv_le_u
  have hF_st := hF_struct ((φ k : ℝ) + 1) hα_pos (ts (φ k)) (xs (φ k)) (ys (φ k))
    (v (ts (φ k)) (ys (φ k))) X Y hci
  have hδ_lb : δ / T ^ 2 ≤ δ / (ts (φ k)) ^ 2 := by
    refine div_le_div_of_nonneg_left hδ_pos.le (sq_pos_of_pos hk_t.1) ?_
    exact pow_le_pow_left₀ hk_t.1.le hk_t.2.le 2
  linarith

/-- **16.12 Perron uniqueness** for multidimensional second-order viscosity solutions: any two
continuous viscosity solutions agreeing on the parabolic boundary coincide everywhere on
`[0, T] × closedBall 0 R`. -/
theorem multi_viscosity_unique_of_ishii
    {F : ℝ → MultiState d → ℝ → MultiState d → Matrix (Fin d) (Fin d) ℝ → ℝ}
    (hProp : IsMultiProper F)
    {ω : ℝ → ℝ} (hω_lim : Tendsto ω (𝓝 0) (𝓝 0))
    (hF_struct : ∀ α : ℝ, 0 < α → ∀ t x y r (X Y : Matrix (Fin d) (Fin d) ℝ),
      IsCrandallIshiiMatrixIneq α X Y →
      F t x r (α • (x - y)) X - F t y r (α • (x - y)) Y ≤
        ω (α * ‖x - y‖ ^ 2 + ‖x - y‖))
    {T R : ℝ} (hT : 0 < T) (hR : 0 < R)
    {u v : ℝ → MultiState d → ℝ}
    (hu_cont : ContinuousOn (Function.uncurry u)
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R))
    (hv_cont : ContinuousOn (Function.uncurry v)
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R))
    (hu_sol : IsMultiSecondOrderSolution F
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R) u)
    (hv_sol : IsMultiSecondOrderSolution F
      (Icc 0 T ×ˢ Metric.closedBall (0 : MultiState d) R) v)
    (hishii_uv : HasParabolicIshii T R u v)
    (hishii_vu : HasParabolicIshii T R v u)
    (hbdy_T : ∀ x ∈ Metric.closedBall (0 : MultiState d) R, u T x = v T x)
    (hbdy_S : ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.sphere (0 : MultiState d) R,
      u t x = v t x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ x ∈ Metric.closedBall (0 : MultiState d) R, u t x = v t x := by
  intro t ht x hx
  have h1 := multi_viscosity_comparison_of_ishii hProp hω_lim hF_struct hT hR hu_cont hv_cont
    hu_sol.1 hv_sol.2 hishii_uv (fun y hy ↦ (hbdy_T y hy).le)
    (fun s hs y hy ↦ (hbdy_S s hs y hy).le) t ht x hx
  have h2 := multi_viscosity_comparison_of_ishii hProp hω_lim hF_struct hT hR hv_cont hu_cont
    hv_sol.1 hu_sol.2 hishii_vu (fun y hy ↦ (hbdy_T y hy).ge)
    (fun s hs y hy ↦ (hbdy_S s hs y hy).ge) t ht x hx
  linarith

end SupConvolutionAndComparison

end OptimizationDynamics.OptimalControl.Stochastic
