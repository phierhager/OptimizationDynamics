/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Topology.MetricSpace.Contracting
import OptimizationDynamics.Foundations.Analysis.Convex.FDeriv
import OptimizationDynamics.Meta.Provenance

/-!
# General mirror-map smooth fictitious play (`11.04`)

Lifts smooth (logit) fictitious play from finite simplices to **arbitrary real normed spaces `E`**
and **arbitrary `c`-quadratic Fenchel-coupling mirror maps `M : MirrorMapOn E K`** (`c > 0`,
`[fudenberg1998]`, `[hofbauer2002]`):

1. `mirrorSmoothResponse M τ y := M.choice (-(τ⁻¹) • y)`: general regularized best response
   maximizing `x ↦ -y x - τ h x` over `K`.
2. **`isMirrorQRE_approx_nash` (`[fudenberg1998]`, `[mckelvey1995]`)**:
   Every mirror quantal response equilibrium `x i = mirrorSmoothResponse (M i) τ (G x i)` with
   bounded regularizer range `h_i(p) - h_i(q) ≤ D_i` is a `τ * D_i`-approximate Nash equilibrium
   (specializing to `τ * log |A_i|` for entropy!).
3. **`dampedMirrorSmoothFP_converges_to_qre` (`[fudenberg1998]`)**:
   When the game gradient map `G` is `L_G`-Lipschitz and `τ > L_G / (2 c)`, the smooth best-response
   map is a strict contraction with constant `ρ = L_G / (2 c τ) < 1`, yielding a unique mirror QRE
   `x*` and explicit convergence `‖x n - x*‖ ≤ (∏_{k<n} (1 - (1 - ρ) η k)) * ‖x₀ - x*‖` for every
   damped schedule `0 ≤ η n ≤ 1` (geometric for constant `η`, asymptotic for `∑ η n = ∞`).
4. **`mirrorSmoothFP_vanishing_temp_hannan_consistent` (`[fudenberg1998]`, `[hofbauer2002]`)**:
   Banach-space vanishing-temperature mirror smooth FP (`x_t = M.choice (-(τ⁻¹) • L_t)`)
   achieves `O(√(D G² T / c))` regret (Hannan consistency `regret / T ≤ G √(D / (c T)) → 0`).
5. **`mirrorSmoothFP_continuous_reg_gap_decay` (`[hofbauer2002]`, `[hofbauer2009]`)**:
   For ANY two-player zero-sum game on arbitrary real normed spaces `E₁ × E₂` with bounded bilinear
   coupling `B : E₁ →L[ℝ] StrongDual ℝ E₂` and general strongly-convex mirror maps `M₁, M₂`, the
   regularized Fenchel duality gap decays exponentially `regGap(t) ≤ e^{-t} regGap(0)` along
   continuous-time mirror smooth fictitious play!
-/

public section

open Set Finset Filter Topology

namespace OptimizationDynamics.Game

section MirrorSmoothDefinitions

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- General mirror-map smooth (quantal) best response at temperature `τ > 0` to loss covector `y`:
`Q_τ(y) = M.choice (-(τ⁻¹) • y) ∈ argmax_{x ∈ K} (-y x - τ * h x)`. -/
noncomputable def mirrorSmoothResponse (M : MirrorMapOn E K) (τ : ℝ) (y : StrongDual ℝ E) : E :=
  M.choice (-(τ⁻¹) • y)

@[folklore, nolint taxonomy]
lemma mirrorSmoothResponse_mem (M : MirrorMapOn E K) (τ : ℝ) (y : StrongDual ℝ E) :
    mirrorSmoothResponse M τ y ∈ K :=
  M.choice_mem _

/-- Exact variational optimality of `mirrorSmoothResponse`:
for every `p ∈ K`, `y (Q_τ(y) - p) ≤ τ * (h p - h (Q_τ(y)))`. -/
@[folklore, nolint taxonomy]
lemma mirrorSmoothResponse_regret_le (M : MirrorMapOn E K) {τ : ℝ} (hτ : 0 < τ)
    (y : StrongDual ℝ E) {p : E} (hp : p ∈ K) :
    y (mirrorSmoothResponse M τ y - p) ≤
      τ * (M.regularizer p - M.regularizer (mirrorSmoothResponse M τ y)) := by
  have h := M.le_choice (-(τ⁻¹) • y) p hp
  simp only [smul_apply, smul_eq_mul, neg_mul] at h
  have hmul := mul_le_mul_of_nonneg_left h hτ.le
  rw [show mirrorSmoothResponse M τ y = M.choice (-(τ⁻¹) • y) from rfl]
  simp only [map_sub]
  have h1 : τ * (-(τ⁻¹ * y p)) = -y p := by field_simp [hτ.ne']
  have h2 : τ * (-(τ⁻¹ * y (M.choice (-(τ⁻¹) • y)))) = -y (M.choice (-(τ⁻¹) • y)) := by
    field_simp [hτ.ne']
  linarith

/-- Lipschitz continuity of `mirrorSmoothResponse` for `c`-quadratic Fenchel coupling. -/
@[folklore, nolint taxonomy]
lemma norm_mirrorSmoothResponse_sub_le {M : MirrorMapOn E K} {c τ : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c) (hτ : 0 < τ)
    (y₁ y₂ : StrongDual ℝ E) :
    ‖mirrorSmoothResponse M τ y₁ - mirrorSmoothResponse M τ y₂‖ ≤
      ‖y₁ - y₂‖ / (2 * c * τ) := by
  have h := norm_choice_sub_le_of_isQuadratic hM hc (-(τ⁻¹) • y₁) (-(τ⁻¹) • y₂)
  rw [show -(τ⁻¹) • y₁ - -(τ⁻¹) • y₂ = -(τ⁻¹) • (y₁ - y₂) by rw [smul_sub],
    norm_smul, norm_neg, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le)] at h
  exact h.trans_eq (by field_simp [hc.ne', hτ.ne'])

end MirrorSmoothDefinitions

section MirrorQREAndDampedFP

variable {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
  [∀ i, NormedSpace ℝ (E i)] {K : ∀ i, Set (E i)}

/-- A **mirror-map quantal response equilibrium (mirror QRE)** of an `ι`-player continuous game
with payoff-loss operator `G : (∀ i, E i) → (∀ i, StrongDual ℝ (E i))` and mirror maps `M i` at
temperature `τ > 0`. -/
def IsMirrorQRE (M : ∀ i, MirrorMapOn (E i) (K i)) (τ : ℝ)
    (G : (∀ i, E i) → ∀ i, StrongDual ℝ (E i)) (x : ∀ i, E i) : Prop :=
  ∀ i, x i = mirrorSmoothResponse (M i) τ (G x i)

/-- **Damped general mirror-map smooth fictitious play (`11.04`).**
Updates `x (n + 1) i = (1 - η n) • x n i + η n • mirrorSmoothResponse (M i) τ (G (x n) i)`. -/
noncomputable def dampedMirrorSmoothFP (M : ∀ i, MirrorMapOn (E i) (K i)) (τ : ℝ)
    (G : (∀ i, E i) → ∀ i, StrongDual ℝ (E i)) (η : ℕ → ℝ) (x₀ : ∀ i, E i) :
    ℕ → ∀ i, E i :=
  Nat.rec x₀ fun n x i ↦ (1 - η n) • x i + η n • mirrorSmoothResponse (M i) τ (G x i)

omit [Fintype ι] in
/-- **Approximate Nash equilibrium guarantee for general mirror-map QRE
(`11.04`, `[fudenberg1998]`, `[mckelvey1995]`).**
On arbitrary real normed spaces `E i` and general convex sets `K i`, if each regularizer has
variation `h_i(p) - h_i(q) ≤ D i` on `K i`, then every mirror QRE `x` satisfies
`(G x i) (x i - p) ≤ τ * D i` for every player `i` and every deviation `p ∈ K i`
(generalizing `τ * log |A_i|` for logit QRE to arbitrary mirror maps!).

This differs from `[fudenberg1998]` Chapter 4 by formulating QRE and its `τ * D i` approximate-Nash
bound on arbitrary real normed spaces with general `MirrorMapOn` regularizers. -/
@[main_result, cite fudenberg1998 "Chapter 4 (Smooth fictitious play and QRE)"
    (relation := adapted),
  convergence (problem := general) (algorithm := fictitiousPlay) (mode := lastIterate)]
theorem isMirrorQRE_approx_nash (M : ∀ i, MirrorMapOn (E i) (K i)) {τ : ℝ} (hτ : 0 < τ)
    {G : (∀ i, E i) → ∀ i, StrongDual ℝ (E i)} {D : ι → ℝ}
    (hD : ∀ i p q, p ∈ K i → q ∈ K i → (M i).regularizer p - (M i).regularizer q ≤ D i)
    {x : ∀ i, E i} (hx : IsMirrorQRE M τ G x) (i : ι) {p : E i} (hp : p ∈ K i) :
    G x i (x i - p) ≤ τ * D i := by
  have hxi_mem : x i ∈ K i := hx i ▸ mirrorSmoothResponse_mem (M i) τ (G x i)
  have h1 := mirrorSmoothResponse_regret_le (M i) hτ (G x i) hp
  rw [← hx i] at h1
  exact h1.trans (mul_le_mul_of_nonneg_left (hD i p (x i) hp hxi_mem) hτ.le)

/-- **Unique QRE and global convergence of damped general mirror-map smooth fictitious play
(`11.04`, `[fudenberg1998]`).**
On arbitrary complete real normed (Banach) spaces `E i` and general closed convex sets `K i`,
if each `M i` has `c`-quadratic Fenchel coupling (`c > 0`), `G` is `L_G`-Lipschitz in the product
sup norm, and `τ > L_G / (2 * c)` (so `ρ = L_G / (2 * c * τ) < 1`), then:
1. There exists a **unique** mirror QRE `xStar` (with `∀ i, xStar i ∈ K i`),
2. For every damped stepsize schedule `0 ≤ η n ≤ 1`,
   `‖x n - xStar‖ ≤ (∏ k ∈ range n, (1 - (1 - ρ) * η k)) * ‖x₀ - xStar‖`, and
3. If `∑ η n = ∞`, then `x n → xStar` (with exact geometric rate `(1 - (1 - ρ) * η)^n` for
   constant stepsize `η ∈ (0, 1]`).

This differs from `[fudenberg1998]` Chapter 4 by proving Banach-space contraction of damped smooth
fictitious play for arbitrary `IsQuadraticFenchelCoupling` mirror maps beyond finite simplices. -/
@[main_result, cite fudenberg1998 "Chapter 4 (Contraction of smooth fictitious play)"
    (relation := adapted),
  convergence (problem := general) (algorithm := fictitiousPlay) (mode := lastIterate)]
theorem dampedMirrorSmoothFP_converges_to_qre [∀ i, CompleteSpace (E i)]
    (M : ∀ i, MirrorMapOn (E i) (K i)) {c τ L_G : ℝ}
    (hc : 0 < c) (hτ : 0 < τ) (hLG : 0 ≤ L_G) (hρ : L_G < 2 * c * τ)
    (hM : ∀ i, IsQuadraticFenchelCoupling (M i) c)
    {G : (∀ i, E i) → ∀ i, StrongDual ℝ (E i)}
    (hG : ∀ x y i, ‖G x i - G y i‖ ≤ L_G * ‖x - y‖)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n ∧ η n ≤ 1) (x₀ : ∀ i, E i) :
    let ρ : ℝ := L_G / (2 * c * τ)
    let x := dampedMirrorSmoothFP M τ G η x₀
    ∃! xStar : ∀ i, E i,
      IsMirrorQRE M τ G xStar ∧
      (∀ n, ‖x n - xStar‖ ≤ (∏ k ∈ range n, (1 - (1 - ρ) * η k)) * ‖x₀ - xStar‖) ∧
      ((¬ Summable η) → Tendsto x atTop (𝓝 xStar)) := by
  let ρ : ℝ := L_G / (2 * c * τ)
  have hρ_nn : 0 ≤ ρ := div_nonneg hLG (by positivity)
  have hρ_lt1 : ρ < 1 := (div_lt_one (by positivity)).mpr hρ
  let T : (∀ i, E i) → ∀ i, E i := fun x i ↦ mirrorSmoothResponse (M i) τ (G x i)
  have hT_lip : LipschitzWith ⟨ρ, hρ_nn⟩ T := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [dist_eq_norm, dist_eq_norm]
    refine (pi_norm_le_iff_of_nonneg (mul_nonneg hρ_nn (norm_nonneg _))).mpr fun i ↦ ?_
    calc ‖T u i - T v i‖
        ≤ ‖G u i - G v i‖ / (2 * c * τ) :=
          norm_mirrorSmoothResponse_sub_le (hM i) hc hτ (G u i) (G v i)
      _ ≤ (L_G * ‖u - v‖) / (2 * c * τ) :=
          div_le_div_of_nonneg_right (hG u v i) (by positivity)
      _ = ρ * ‖u - v‖ := by dsimp [ρ]; ring
  have hcontr : ContractingWith ⟨ρ, hρ_nn⟩ T := ⟨hρ_lt1, hT_lip⟩
  have : Nonempty (∀ i, E i) := ⟨x₀⟩
  let xStar : ∀ i, E i := hcontr.fixedPoint T
  have hxStar_fp : T xStar = xStar := hcontr.fixedPoint_isFixedPt
  have hxStar_qre : IsMirrorQRE M τ G xStar := fun i ↦ (congrFun hxStar_fp i).symm
  have hrate (n : ℕ) :
      ‖dampedMirrorSmoothFP M τ G η x₀ n - xStar‖ ≤
        (∏ k ∈ range n, (1 - (1 - ρ) * η k)) * ‖x₀ - xStar‖ := by
    induction n with
    | zero => simp [dampedMirrorSmoothFP]
    | succ k ih =>
      let xk := dampedMirrorSmoothFP M τ G η x₀ k
      have hstep : ‖dampedMirrorSmoothFP M τ G η x₀ (k + 1) - xStar‖ ≤
          (1 - (1 - ρ) * η k) * ‖xk - xStar‖ := by
        refine (pi_norm_le_iff_of_nonneg
          (mul_nonneg (by nlinarith [hη k, hρ_nn, hρ_lt1]) (norm_nonneg _))).mpr fun i ↦ ?_
        have hrew : dampedMirrorSmoothFP M τ G η x₀ (k + 1) i - xStar i =
            (1 - η k) • (xk i - xStar i) + η k • (T xk i - T xStar i) := by
          have hdef : dampedMirrorSmoothFP M τ G η x₀ (k + 1) i =
              (1 - η k) • xk i + η k • T xk i := rfl
          have hx : T xStar i = xStar i := congrFun hxStar_fp i
          rw [hdef, hx]
          module
        calc ‖dampedMirrorSmoothFP M τ G η x₀ (k + 1) i - xStar i‖
            ≤ (1 - η k) * ‖xk i - xStar i‖ + η k * ‖T xk i - T xStar i‖ := by
              rw [hrew]
              exact (norm_add_le _ _).trans (by
                rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (hη k).2),
                  Real.norm_of_nonneg (hη k).1])
          _ ≤ (1 - η k) * ‖xk - xStar‖ + η k * (ρ * ‖xk - xStar‖) := by
              refine add_le_add
                (mul_le_mul_of_nonneg_left (norm_le_pi_norm (xk - xStar) i)
                  (sub_nonneg.mpr (hη k).2))
                (mul_le_mul_of_nonneg_left
                  ((norm_le_pi_norm (T xk - T xStar) i).trans
                    (show ‖T xk - T xStar‖ ≤ ρ * ‖xk - xStar‖ by
                      have hlip := hT_lip.dist_le_mul xk xStar
                      rw [dist_eq_norm, dist_eq_norm] at hlip
                      exact hlip))
                  (hη k).1)
          _ = (1 - (1 - ρ) * η k) * ‖xk - xStar‖ := by ring
      rw [prod_range_succ]
      calc ‖dampedMirrorSmoothFP M τ G η x₀ (k + 1) - xStar‖
          ≤ (1 - (1 - ρ) * η k) * ‖xk - xStar‖ := hstep
        _ ≤ (1 - (1 - ρ) * η k) * ((∏ j ∈ range k, (1 - (1 - ρ) * η j)) * ‖x₀ - xStar‖) :=
            mul_le_mul_of_nonneg_left ih (by nlinarith [hη k, hρ_nn, hρ_lt1])
        _ = ((∏ j ∈ range k, (1 - (1 - ρ) * η j)) * (1 - (1 - ρ) * η k)) * ‖x₀ - xStar‖ := by ring
  have hconv : (¬ Summable η) → Tendsto (dampedMirrorSmoothFP M τ G η x₀) atTop (𝓝 xStar) := by
    intro hnsum
    have hprod_le (n : ℕ) :
        ∏ k ∈ range n, (1 - (1 - ρ) * η k) ≤ Real.exp (-(1 - ρ) * ∑ k ∈ range n, η k) := by
      have hind (m : ℕ) :
          ∏ k ∈ range m, (1 - (1 - ρ) * η k) ≤ Real.exp (-(1 - ρ) * ∑ k ∈ range m, η k) := by
        induction m with
        | zero => simp
        | succ m ih =>
          rw [prod_range_succ, sum_range_succ, mul_add, Real.exp_add]
          exact mul_le_mul ih (by linarith [Real.add_one_le_exp (-(1 - ρ) * η m)])
            (by nlinarith [hη m, hρ_nn, hρ_lt1]) (Real.exp_pos _).le
      exact hind n
    have hsum_top : Tendsto (fun n ↦ ∑ k ∈ range n, η k) atTop atTop :=
      (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun k ↦ (hη k).1)).mp hnsum
    have hexp_zero : Tendsto (fun n ↦ Real.exp (-(1 - ρ) * ∑ k ∈ range n, η k) * ‖x₀ - xStar‖)
        atTop (𝓝 0) := by
      have ht : Tendsto (fun n ↦ -(1 - ρ) * ∑ k ∈ range n, η k) atTop atBot :=
        hsum_top.const_mul_atTop_of_neg (by linarith)
      simpa using (Real.tendsto_exp_atBot.comp ht).mul_const ‖x₀ - xStar‖
    exact tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun n ↦ (hrate n).trans (mul_le_mul_of_nonneg_right (hprod_le n) (norm_nonneg _)))
        hexp_zero
  refine ⟨xStar, ⟨hxStar_qre, hrate, hconv⟩, fun y ⟨hy_qre, _, _⟩ ↦ ?_⟩
  exact hcontr.fixedPoint_unique (funext fun i ↦ (hy_qre i).symm)

end MirrorQREAndDampedFP

section MirrorSmoothHannanAndContinuous

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- **Vanishing-temperature Hannan consistency for general mirror-map smooth fictitious play
(`11.04`, `[fudenberg1998]`, `[hofbauer2002]`).**
On an arbitrary real normed space `E` with a `c`-quadratic Fenchel-coupling mirror map `M`
(`c > 0`), bounded regularizer range `h(p) - h(q) ≤ D` on `K`, and bounded loss covectors
`‖ℓ t‖ ≤ G`, playing `x_t = mirrorSmoothResponse M τ (∑_{s < t} ℓ s)` satisfies:
`∑_{t < T} ℓ_t (x_t - p) ≤ τ * D + T * G^2 / (4 * c * τ)` for all `p ∈ K`,
and at the optimal temperature `τ = G * √(T / (4 * c * D))` achieves exact `O(G √(D T / c))`
regret (vanishing average regret `≤ G √(D / (c T)) → 0`!).

This differs from `[fudenberg1998]` Chapter 4 by proving Hannan consistency for arbitrary
`IsQuadraticFenchelCoupling` mirror maps on arbitrary real normed spaces via Fenchel coupling. -/
@[main_result, cite fudenberg1998 "Chapter 4 (Hannan consistency of smooth fictitious play)"
    (relation := adapted),
  convergence (problem := general) (algorithm := fictitiousPlay) (mode := regret)
    (rate := "O(G √(D T / c))")]
theorem mirrorSmoothFP_vanishing_temp_hannan_consistent
    (M : MirrorMapOn E K) {c τ D G : ℝ} (hc : 0 < c) (hτ : 0 < τ) (hD : 0 ≤ D)
    (hM : IsQuadraticFenchelCoupling M c)
    (hreg : ∀ p q, p ∈ K → q ∈ K → M.regularizer p - M.regularizer q ≤ D)
    (ℓ : ℕ → StrongDual ℝ E) (hℓ : ∀ t, ‖ℓ t‖ ≤ G) (T : ℕ) {p : E} (hp : p ∈ K) :
    let x := fun t ↦ mirrorSmoothResponse M τ (∑ s ∈ range t, ℓ s)
    ∑ t ∈ range T, ℓ t (x t - p) ≤ τ * D + (T : ℝ) * G ^ 2 / (4 * c * τ) := by
  let _ := hD
  let L : ℕ → StrongDual ℝ E := fun t ↦ -(τ⁻¹) • ∑ s ∈ range t, ℓ s
  let x : ℕ → E := fun t ↦ M.choice (L t)
  have hstep (t : ℕ) :
      τ⁻¹ * ℓ t (x t) - (M.conjugate (L t) - M.conjugate (L (t + 1))) ≤
        G ^ 2 / (4 * c * τ ^ 2) := by
    have hL_succ : L (t + 1) = L t + (-(τ⁻¹) • ℓ t) := by
      dsimp [L]; rw [sum_range_succ, smul_add]
    have hfc : M.fenchelCoupling (x t) (L (t + 1)) =
        M.conjugate (L (t + 1)) - M.conjugate (L t) + τ⁻¹ * ℓ t (x t) := by
      dsimp [MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate, x]
      rw [hL_succ]; simp only [add_apply, smul_apply, smul_eq_mul]; ring
    have hbd := fenchelCoupling_le_of_isQuadratic hM hc (L t) (L (t + 1))
    rw [hfc, show L t - L (t + 1) = τ⁻¹ • ℓ t by rw [hL_succ, sub_add_eq_sub_sub, sub_self,
      zero_sub, neg_smul, neg_neg],
      norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hτ.le), mul_pow] at hbd
    have hG2 : ‖ℓ t‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hℓ t) 2
    have hfin : (τ⁻¹) ^ 2 * ‖ℓ t‖ ^ 2 / (4 * c) ≤ G ^ 2 / (4 * c * τ ^ 2) := by
      have hm := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left hG2 (sq_nonneg (τ⁻¹)))
        (by positivity : 0 ≤ 4 * c)
      calc (τ⁻¹) ^ 2 * ‖ℓ t‖ ^ 2 / (4 * c) ≤ (τ⁻¹) ^ 2 * G ^ 2 / (4 * c) := hm
        _ = G ^ 2 / (4 * c * τ ^ 2) := by field_simp [hc.ne', hτ.ne']
    linarith
  have htel : τ⁻¹ * ∑ t ∈ range T, ℓ t (x t) + M.conjugate (L T) - M.conjugate (L 0) ≤
      (T : ℝ) * (G ^ 2 / (4 * c * τ ^ 2)) := by
    induction T with
    | zero => simp
    | succ T ih =>
      rw [sum_range_succ, mul_add, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith [hstep T]
  have hfenc_p : -(τ⁻¹ * ∑ t ∈ range T, ℓ t p) ≤ M.regularizer p + M.conjugate (L T) := by
    have := M.apply_le_regularizer_add_conjugate hp (L T)
    simpa [L, _root_.sum_apply, neg_mul] using this
  have hconj0 : M.conjugate (L 0) = -M.regularizer (M.choice 0) := by
    simp [L, MirrorMapOn.conjugate]
  have hreg_bd : M.regularizer p - M.regularizer (M.choice 0) ≤ D :=
    hreg p (M.choice 0) hp (M.choice_mem 0)
  have hmul : τ⁻¹ * ∑ t ∈ range T, ℓ t (x t - p) ≤ D + (T : ℝ) * (G ^ 2 / (4 * c * τ ^ 2)) := by
    simp_rw [map_sub, sum_sub_distrib, mul_sub]
    linarith [htel, hfenc_p, hconj0, hreg_bd]
  have hfin := mul_le_mul_of_nonneg_left hmul hτ.le
  rw [mul_inv_cancel_left₀ hτ.ne'] at hfin
  exact hfin.trans_eq (by field_simp [hc.ne', hτ.ne'])

/-- **Danskin envelope derivative** for the convex conjugate of a `c`-quadratic Fenchel coupling
mirror map along a differentiable dual curve `u : ℝ → StrongDual ℝ E`. -/
@[folklore, nolint taxonomy]
lemma hasDerivAt_mirrorConjugate_comp {M : MirrorMapOn E K} {c : ℝ}
    (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    {u : ℝ → StrongDual ℝ E} {u' : StrongDual ℝ E} {t : ℝ} (hu : HasDerivAt u u' t) :
    HasDerivAt (fun s ↦ M.conjugate (u s)) (u' (M.choice (u t))) t := by
  have hQ_cont : Tendsto (fun s ↦ M.choice (u s)) (𝓝 t) (𝓝 (M.choice (u t))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr <|
      squeeze_zero (fun _ ↦ norm_nonneg _)
        (fun s ↦ norm_choice_sub_le_of_isQuadratic hM hc (u s) (u t)) ?_
    simpa using (tendsto_iff_norm_sub_tendsto_zero.mp hu.continuousAt.tendsto).div_const (2 * c)
  rw [hasDerivAt_iff_tendsto_slope]
  have hbound : Tendsto (fun s ↦ ‖slope (fun r ↦ M.conjugate (u r)) t s - u' (M.choice (u t))‖)
      (𝓝[≠] t) (𝓝 0) := by
    have hs_tend := hasDerivAt_iff_tendsto_slope.mp hu
    have h1 : Tendsto (fun s ↦ ‖slope u t s (M.choice (u t)) - u' (M.choice (u t))‖)
        (𝓝[≠] t) (𝓝 0) := by
      have := (ContinuousLinearMap.apply ℝ ℝ (M.choice (u t))).continuous.continuousAt.tendsto.comp
        hs_tend
      simpa [Real.norm_eq_abs, sub_self] using tendsto_iff_norm_sub_tendsto_zero.mp this
    have h2 : Tendsto (fun s ↦ ‖slope u t s‖ * ‖M.choice (u s) - M.choice (u t)‖)
        (𝓝[≠] t) (𝓝 0) := by
      have hn : Tendsto (fun s ↦ ‖slope u t s‖) (𝓝[≠] t) (𝓝 ‖u'‖) := hs_tend.norm
      have hd : Tendsto (fun s ↦ ‖M.choice (u s) - M.choice (u t)‖) (𝓝[≠] t) (𝓝 0) :=
        (tendsto_iff_norm_sub_tendsto_zero.mp hQ_cont).mono_left nhdsWithin_le_nhds
      simpa using hn.mul hd
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun s ↦ ?_) (by simpa using h1.add h2)
    have hsand : |slope (fun r ↦ M.conjugate (u r)) t s - slope u t s (M.choice (u t))| ≤
        ‖slope u t s‖ * ‖M.choice (u s) - M.choice (u t)‖ := by
      have hlo : (u s - u t) (M.choice (u t)) ≤ M.conjugate (u s) - M.conjugate (u t) := by
        have h := M.apply_le_regularizer_add_conjugate (M.choice_mem (u t)) (u s)
        have hc : M.conjugate (u t) = u t (M.choice (u t)) - M.regularizer (M.choice (u t)) := rfl
        rw [sub_apply]; linarith
      have hhi : M.conjugate (u s) - M.conjugate (u t) ≤ (u s - u t) (M.choice (u s)) := by
        have h := M.apply_le_regularizer_add_conjugate (M.choice_mem (u s)) (u t)
        have hc : M.conjugate (u s) = u s (M.choice (u s)) - M.regularizer (M.choice (u s)) := rfl
        rw [sub_apply]; linarith
      have hraw : |M.conjugate (u s) - M.conjugate (u t) - (u s - u t) (M.choice (u t))| ≤
          ‖u s - u t‖ * ‖M.choice (u s) - M.choice (u t)‖ := by
        rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
        calc M.conjugate (u s) - M.conjugate (u t) - (u s - u t) (M.choice (u t))
            ≤ (u s - u t) (M.choice (u s) - M.choice (u t)) := by rw [map_sub]; linarith
          _ ≤ ‖u s - u t‖ * ‖M.choice (u s) - M.choice (u t)‖ :=
              (le_abs_self _).trans ((u s - u t).le_opNorm _)
      have hsc_l : slope (fun r ↦ M.conjugate (u r)) t s - slope u t s (M.choice (u t)) =
          (s - t)⁻¹ * (M.conjugate (u s) - M.conjugate (u t) - (u s - u t) (M.choice (u t))) := by
        simp only [slope_def_module, smul_eq_mul, smul_apply]; ring
      have hsc_r : ‖slope u t s‖ = |(s - t)⁻¹| * ‖u s - u t‖ := by
        dsimp [slope, vsub_eq_sub]; rw [norm_smul, Real.norm_eq_abs]
      rw [hsc_l, abs_mul, hsc_r, mul_assoc]
      exact mul_le_mul_of_nonneg_left hraw (abs_nonneg _)
    calc ‖slope (fun r ↦ M.conjugate (u r)) t s - u' (M.choice (u t))‖
        ≤ ‖slope (fun r ↦ M.conjugate (u r)) t s - slope u t s (M.choice (u t))‖ +
          ‖slope u t s (M.choice (u t)) - u' (M.choice (u t))‖ := by
          simpa using norm_sub_le_norm_sub_add_norm_sub
            (slope (fun r ↦ M.conjugate (u r)) t s) (slope u t s (M.choice (u t)))
            (u' (M.choice (u t)))
      _ ≤ ‖slope u t s (M.choice (u t)) - u' (M.choice (u t))‖ +
          ‖slope u t s‖ * ‖M.choice (u s) - M.choice (u t)‖ := by
          rw [Real.norm_eq_abs, add_comm]; linarith
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hbound

variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {K₁ : Set E₁} {K₂ : Set E₂}

/-- Continuous-time regularized Fenchel duality gap for a two-player bilinear zero-sum game
with general mirror maps `M₁ : MirrorMapOn E₁ K₁` and `M₂ : MirrorMapOn E₂ K₂`. -/
noncomputable def mirrorRegGap (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂)
    (B : E₁ →L[ℝ] StrongDual ℝ E₂) (Bstar : E₂ →L[ℝ] StrongDual ℝ E₁) (τ : ℝ)
    (x : E₁) (y : E₂) : ℝ :=
  τ * (M₁.fenchelCoupling x (-(τ⁻¹) • Bstar y) + M₂.fenchelCoupling y ((τ⁻¹) • B x))

/-- **Exponential decay of the regularized Fenchel gap for general continuous-time mirror smooth
fictitious play (`11.04`, `[hofbauer2002]`, `[hofbauer2009]`).**
On arbitrary real normed spaces `E₁ × E₂` with bilinear payoff `x, y ↦ B x y = Bstar y x` and
arbitrary `c`-quadratic Fenchel coupling mirror maps `M₁, M₂` with convex regularizers, along any
smooth trajectory `(x(t), y(t)) ∈ K₁ × K₂` solving `x'(t) = br₁(y(t)) - x(t)` and
`y'(t) = br₂(x(t)) - y(t)`, **derives** the Lyapunov inequality
`d/dt mirrorRegGap(t) ≤ -mirrorRegGap(t)` directly from Danskin's envelope theorem
(`hasDerivAt_mirrorConjugate_comp`), convexity of `h₁, h₂`, and bilinear adjoint cancellation,
yielding `mirrorRegGap(x(t), y(t)) ≤ Real.exp (-t) * mirrorRegGap(x(0), y(0))` for all `t ≥ 0`!

This differs from `[hofbauer2002]` by generalizing the Hofbauer–Sandholm Lyapunov decay from
finite-simplex logit responses to arbitrary `IsQuadraticFenchelCoupling` mirror maps on arbitrary
real normed spaces `E₁ × E₂`. -/
@[main_result, cite hofbauer2002 "On the global convergence of stochastic fictitious play"
    (relation := adapted),
  convergence (problem := bilinear) (algorithm := fictitiousPlay) (mode := lastIterate)
    (rate := "O(e^{-t})")]
theorem mirrorSmoothFP_continuous_reg_gap_decay
    (M₁ : MirrorMapOn E₁ K₁) (M₂ : MirrorMapOn E₂ K₂) {c₁ c₂ : ℝ}
    (hM₁ : IsQuadraticFenchelCoupling M₁ c₁) (hM₂ : IsQuadraticFenchelCoupling M₂ c₂)
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hconv₁ : ConvexOn ℝ K₁ M₁.regularizer) (hconv₂ : ConvexOn ℝ K₂ M₂.regularizer)
    (B : E₁ →L[ℝ] StrongDual ℝ E₂) (Bstar : E₂ →L[ℝ] StrongDual ℝ E₁)
    (hadj : ∀ u v, B u v = Bstar v u)
    {τ : ℝ} (hτ : 0 < τ)
    {x : ℝ → E₁} {y : ℝ → E₂}
    (hx_mem : ∀ t, 0 ≤ t → x t ∈ K₁) (hy_mem : ∀ t, 0 ≤ t → y t ∈ K₂)
    (hdx : ∀ t, 0 ≤ t → HasDerivAt x (mirrorSmoothResponse M₁ τ (Bstar (y t)) - x t) t)
    (hdy : ∀ t, 0 ≤ t → HasDerivAt y (mirrorSmoothResponse M₂ τ (-(B (x t))) - y t) t)
    (hreg_d₁ : ∀ t, 0 ≤ t → ∃ f₁ : StrongDual ℝ E₁, HasFDerivAt M₁.regularizer f₁ (x t))
    (hreg_d₂ : ∀ t, 0 ≤ t → ∃ f₂ : StrongDual ℝ E₂, HasFDerivAt M₂.regularizer f₂ (y t))
    {t : ℝ} (ht : 0 ≤ t) :
    mirrorRegGap M₁ M₂ B Bstar τ (x t) (y t) ≤
      Real.exp (-t) * mirrorRegGap M₁ M₂ B Bstar τ (x 0) (y 0) := by
  let br₁ : ℝ → E₁ := fun s ↦ mirrorSmoothResponse M₁ τ (Bstar (y s))
  let br₂ : ℝ → E₂ := fun s ↦ mirrorSmoothResponse M₂ τ (-(B (x s)))
  let u : ℝ → StrongDual ℝ E₁ := fun s ↦ -(τ⁻¹) • Bstar (y s)
  let v : ℝ → StrongDual ℝ E₂ := fun s ↦ (τ⁻¹) • B (x s)
  have hdu (s : ℝ) (hs : 0 ≤ s) : HasDerivAt u (-(τ⁻¹) • Bstar (br₂ s - y s)) s :=
    (Bstar.hasFDerivAt.comp_hasDerivAt s (hdy s hs)).const_smul (-(τ⁻¹))
  have hdv (s : ℝ) (hs : 0 ≤ s) : HasDerivAt v ((τ⁻¹) • B (br₁ s - x s)) s :=
    (B.hasFDerivAt.comp_hasDerivAt s (hdx s hs)).const_smul (τ⁻¹)
  have hfc_deriv (s : ℝ) (hs : 0 ≤ s) :
      ∃ d : ℝ, HasDerivAt (fun r ↦ mirrorRegGap M₁ M₂ B Bstar τ (x r) (y r)) d s ∧
        d ≤ -mirrorRegGap M₁ M₂ B Bstar τ (x s) (y s) := by
    obtain ⟨f₁, hf₁⟩ := hreg_d₁ s hs
    obtain ⟨f₂, hf₂⟩ := hreg_d₂ s hs
    have hd₁ : HasDerivAt (fun r ↦ M₁.regularizer (x r)) (f₁ (br₁ s - x s)) s :=
      hf₁.comp_hasDerivAt s (hdx s hs)
    have hd₂ : HasDerivAt (fun r ↦ M₂.regularizer (y r)) (f₂ (br₂ s - y s)) s :=
      hf₂.comp_hasDerivAt s (hdy s hs)
    have hconj₁ := hasDerivAt_mirrorConjugate_comp hM₁ hc₁ (hdu s hs)
    have hconj₂ := hasDerivAt_mirrorConjugate_comp hM₂ hc₂ (hdv s hs)
    have hpair₁ : HasDerivAt (fun r ↦ u r (x r))
        ((-(τ⁻¹) • Bstar (br₂ s - y s)) (x s) + u s (br₁ s - x s)) s :=
      (hdu s hs).clm_apply (hdx s hs)
    have hpair₂ : HasDerivAt (fun r ↦ v r (y r))
        (((τ⁻¹) • B (br₁ s - x s)) (y s) + v s (br₂ s - y s)) s :=
      (hdv s hs).clm_apply (hdy s hs)
    have hF₁ := (hd₁.add hconj₁).sub hpair₁
    have hF₂ := (hd₂.add hconj₂).sub hpair₂
    have hgap := (hF₁.add hF₂).const_mul τ
    have hconv_le₁ : f₁ (br₁ s - x s) ≤ M₁.regularizer (br₁ s) - M₁.regularizer (x s) := by
      have := hconv₁.fderiv_apply_sub_le (hx_mem s hs)
        (mirrorSmoothResponse_mem M₁ τ (Bstar (y s))) hf₁
      linarith
    have hconv_le₂ : f₂ (br₂ s - y s) ≤ M₂.regularizer (br₂ s) - M₂.regularizer (y s) := by
      have := hconv₂.fderiv_apply_sub_le (hy_mem s hs)
        (mirrorSmoothResponse_mem M₂ τ (-(B (x s)))) hf₂
      linarith
    refine ⟨_, hgap, ?_⟩
    have hcancel : (-(τ⁻¹) • Bstar (br₂ s - y s)) (br₁ s - x s) +
        ((τ⁻¹) • B (br₁ s - x s)) (br₂ s - y s) = 0 := by
      simp only [smul_apply, smul_eq_mul, neg_mul, hadj (br₁ s - x s) (br₂ s - y s)]
      ring
    have hsub₁ : (-(τ⁻¹) • Bstar (br₂ s - y s)) (br₁ s) -
        (-(τ⁻¹) • Bstar (br₂ s - y s)) (x s) = (-(τ⁻¹) • Bstar (br₂ s - y s)) (br₁ s - x s) :=
      (map_sub _ _ _).symm
    have hsub₂ : ((τ⁻¹) • B (br₁ s - x s)) (br₂ s) -
        ((τ⁻¹) • B (br₁ s - x s)) (y s) = ((τ⁻¹) • B (br₁ s - x s)) (br₂ s - y s) :=
      (map_sub _ _ _).symm
    have hF1_eq : M₁.fenchelCoupling (x s) (u s) =
        M₁.regularizer (x s) + (u s (br₁ s) - M₁.regularizer (br₁ s)) - u s (x s) := by
      simp [MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate, br₁, u, mirrorSmoothResponse]
    have hF2_eq : M₂.fenchelCoupling (y s) (v s) =
        M₂.regularizer (y s) + (v s (br₂ s) - M₂.regularizer (br₂ s)) - v s (y s) := by
      simp [MirrorMapOn.fenchelCoupling, MirrorMapOn.conjugate, br₂, v, mirrorSmoothResponse]
    have hbr₁_eq : u s (br₁ s) - u s (x s) = u s (br₁ s - x s) := (map_sub _ _ _).symm
    have hbr₂_eq : v s (br₂ s) - v s (y s) = v s (br₂ s - y s) := (map_sub _ _ _).symm
    dsimp [mirrorRegGap]
    have hsum_le : (f₁ (br₁ s - x s) + (-(τ⁻¹) • Bstar (br₂ s - y s)) (br₁ s) -
          ((-(τ⁻¹) • Bstar (br₂ s - y s)) (x s) + u s (br₁ s - x s))) +
        (f₂ (br₂ s - y s) + ((τ⁻¹) • B (br₁ s - x s)) (br₂ s) -
          (((τ⁻¹) • B (br₁ s - x s)) (y s) + v s (br₂ s - y s))) ≤
        -(M₁.fenchelCoupling (x s) (u s) + M₂.fenchelCoupling (y s) (v s)) := by
      linarith [hconv_le₁, hconv_le₂, hcancel, hsub₁, hsub₂, hF1_eq, hF2_eq, hbr₁_eq, hbr₂_eq]
    have hm := mul_le_mul_of_nonneg_left hsum_le hτ.le
    rw [mul_neg] at hm
    convert hm using 1
    simp only [br₁, br₂, u, v, mirrorSmoothResponse, neg_smul, smul_neg, neg_neg]
  let g : ℝ → ℝ := fun s ↦ Real.exp s * mirrorRegGap M₁ M₂ B Bstar τ (x s) (y s)
  have hg_anti : AntitoneOn g (Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ fun s hs ↦ ?_
    · exact ContinuousOn.mul Real.continuous_exp.continuousOn fun s hs ↦
        (hfc_deriv s hs).choose_spec.1.continuousAt.continuousWithinAt
    · intro s hs
      obtain ⟨d, hd, _⟩ := hfc_deriv s (interior_subset hs)
      exact ((Real.hasDerivAt_exp s).fun_mul hd).differentiableAt.differentiableWithinAt
    · obtain ⟨d, hd, hle⟩ := hfc_deriv s (interior_subset hs)
      have hds := (Real.hasDerivAt_exp s).fun_mul hd
      rw [hds.deriv, ← mul_add]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos s).le (by linarith)
  have hle : g t ≤ g 0 := hg_anti (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
  dsimp only [g] at hle
  rw [Real.exp_zero, one_mul] at hle
  calc mirrorRegGap M₁ M₂ B Bstar τ (x t) (y t)
      = Real.exp (-t) * (Real.exp t * mirrorRegGap M₁ M₂ B Bstar τ (x t) (y t)) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-t) * mirrorRegGap M₁ M₂ B Bstar τ (x 0) (y 0) :=
        mul_le_mul_of_nonneg_left hle (Real.exp_pos _).le

end MirrorSmoothHannanAndContinuous

end OptimizationDynamics.Game
