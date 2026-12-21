/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Learning.GeneralFTRL
public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import OptimizationDynamics.Operator.Basic

/-!
# Last-Iterate Zero-Sum, Mirror-Prox, and Potential Game Dynamics

Definitions and structural descent lemmas for Section `11.22`–`11.23`:
* `11.22` Hilbert-space bilinear saddle operator `twoPlayerSaddleField` on `WithLp 2 (H₁ × H₂)`,
  and Banach-space mirror-prox (`mirrorProxDualStep`) with exact Fenchel-coupling descent
  (`[daskalakis2018]`, `[mertikopoulos2019]`, `[wei2021]`).
* `11.23` Smooth gradient-descent lemma on Hilbert convex sets (`descent_lemma_of_lipschitz`)
  (`[palaiopanos2017]`, `[cohen2017]`).
-/

@[expose] public section

open Finset Set Filter Topology
open scoped NNReal InnerProductSpace

namespace OptimizationDynamics.Game

section MirrorExactness

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {K : Set E}

/-- A `MirrorMapOn E K` has exact choice coupling when `fenchelCoupling (M.choice y) y = 0` for
every dual score `y` (satisfied by all Fenchel conjugates of closed convex regularizers). -/
def IsExactMirrorMap (M : MirrorMapOn E K) : Prop :=
  ∀ y : StrongDual ℝ E, M.fenchelCoupling (M.choice y) y = 0

/-- Exact Fenchel three-point update identity for `IsExactMirrorMap`. -/
theorem fenchelCoupling_step_identity {M : MirrorMapOn E K} (hex : IsExactMirrorMap M)
    (u : E) (y y' : StrongDual ℝ E) :
    M.fenchelCoupling u y' - M.fenchelCoupling u y =
      (y' - y) (M.choice y' - u) - M.fenchelCoupling (M.choice y') y := by
  have hc' : M.regularizer (M.choice y') + M.conjugate y' = y' (M.choice y') := by
    have h0 := hex y'
    unfold MirrorMapOn.fenchelCoupling at h0
    linarith
  unfold MirrorMapOn.fenchelCoupling
  simp only [sub_apply, map_sub]
  linarith

/-- One step of extragradient / mirror-prox in an arbitrary Banach space with Fenchel mirror map
`M`: `x = M.choice y`, `z = M.choice (y - η • g x)`, `y' = y - η • g z` (`11.22`). -/
noncomputable def mirrorProxDualStep (M : MirrorMapOn E K) (g : E → StrongDual ℝ E)
    (η : ℝ) (y : StrongDual ℝ E) : StrongDual ℝ E :=
  y - η • g (M.choice (y - η • g (M.choice y)))

/-- Recursive dual trajectory of mirror-prox starting at `y₀`. -/
noncomputable def mirrorProxDualIterates (M : MirrorMapOn E K) (g : E → StrongDual ℝ E)
    (η : ℝ) (y₀ : StrongDual ℝ E) (n : ℕ) : StrongDual ℝ E :=
  (mirrorProxDualStep M g η)^[n] y₀

/-- Primal anchor iterates `x_n = M.choice y_n` of mirror-prox. -/
noncomputable def mirrorProxAnchors (M : MirrorMapOn E K) (g : E → StrongDual ℝ E)
    (η : ℝ) (y₀ : StrongDual ℝ E) (n : ℕ) : E :=
  M.choice (mirrorProxDualIterates M g η y₀ n)

/-- Primal extrapolated query iterates `z_n = M.choice (y_n - η • g x_n)` of mirror-prox. -/
noncomputable def mirrorProxQueries (M : MirrorMapOn E K) (g : E → StrongDual ℝ E)
    (η : ℝ) (y₀ : StrongDual ℝ E) (n : ℕ) : E :=
  M.choice (mirrorProxDualIterates M g η y₀ n - η • g (mirrorProxAnchors M g η y₀ n))

/-- The entropy mirror map on the finite simplex satisfies `IsExactMirrorMap`. -/
theorem isExactMirrorMap_entropyMirrorMap (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    IsExactMirrorMap (entropyMirrorMap ι) := fun y ↦ by
  rw [entropyMirrorMap_fenchelCoupling ((entropyMirrorMap ι).choice_mem y)]
  exact relativeEntropy_self _

/-- **One-step Fenchel-coupling descent for Banach-space mirror-prox (`11.22`).** For any
`c`-strongly convex exact mirror map `M` (`c > 0`), `L`-Lipschitz operator `g`, and step size
`0 < η` with `η * L ≤ c`, every comparator `u` satisfies
`F(u, y') ≤ F(u, y) - η (g z)(z - u) - (c / 2) ‖z - x‖²`. -/
theorem mirrorProx_step_fenchel_descent {M : MirrorMapOn E K} (hex : IsExactMirrorMap M)
    {c : ℝ} (hM : IsQuadraticFenchelCoupling M c) (hc : 0 < c)
    {g : E → StrongDual ℝ E} {L : ℝ≥0} (hg : LipschitzWith L g)
    {η : ℝ} (hη : 0 < η) (hstep : η * L ≤ c) (u : E) (y : StrongDual ℝ E) :
    let x := M.choice y
    let z := M.choice (y - η • g x)
    let y' := mirrorProxDualStep M g η y
    M.fenchelCoupling u y' ≤
      M.fenchelCoupling u y - η * (g z) (z - u) - (c / 2) * ‖z - x‖ ^ 2 := by
  dsimp only
  let x := M.choice y
  let yMid := y - η • g x
  let z := M.choice yMid
  let y' := mirrorProxDualStep M g η y
  let x' := M.choice y'
  have hF_x' : 0 ≤ M.fenchelCoupling x' yMid :=
    le_trans (mul_nonneg hc.le (sq_nonneg _)) (hM (M.choice_mem y') yMid)
  have hF_z : c * ‖z - x‖ ^ 2 ≤ M.fenchelCoupling z y := hM (M.choice_mem yMid) y
  have hcomb : M.fenchelCoupling u y' - M.fenchelCoupling u y =
      -(η * (g z) (z - u)) - M.fenchelCoupling z y - M.fenchelCoupling x' yMid +
        η * (g z - g x) (z - x') := by
    have hz_eq : M.regularizer z + M.conjugate yMid = y z - η * (g x) z := by
      have h0 := hex yMid
      unfold MirrorMapOn.fenchelCoupling at h0
      simp only [yMid, sub_apply, smul_apply, smul_eq_mul] at h0
      linarith
    have hx'_eq : M.regularizer x' + M.conjugate y' = y x' - η * (g z) x' := by
      have h0 : M.regularizer x' + M.conjugate y' - y' x' = 0 := hex y'
      have hy'x' : y' x' = y x' - η * (g z) x' := by
        simp only [y', mirrorProxDualStep, sub_apply, smul_apply, smul_eq_mul]
        dsimp only [z, yMid, x]
      linarith
    have hy'u : y' u = y u - η * (g z) u := by
      simp only [y', mirrorProxDualStep, sub_apply, smul_apply, smul_eq_mul]
      dsimp only [z, yMid, x]
    have hyMidx' : yMid x' = y x' - η * (g x) x' := by simp [yMid]
    unfold MirrorMapOn.fenchelCoupling
    simp only [map_sub, sub_apply] at *
    linarith
  have hnorm_step : ‖x' - z‖ ≤ (η * L / (2 * c)) * ‖z - x‖ := by
    have hq := norm_choice_sub_le_of_isQuadratic hM hc y' yMid
    have hdiff : y' - yMid = -(η • (g z - g x)) := by
      simp only [y', yMid, mirrorProxDualStep, smul_sub]
      abel
    have hnorm_y : ‖y' - yMid‖ = η * ‖g z - g x‖ := by
      rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg hη.le]
    have hlip : ‖g z - g x‖ ≤ L * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hg.dist_le_mul z x
    have h1_le : ‖x' - z‖ ≤ (η * ‖g z - g x‖) / (2 * c) := hnorm_y ▸ hq
    have h2_le : (η * ‖g z - g x‖) / (2 * c) ≤ (η * L / (2 * c)) * ‖z - x‖ := by
      calc (η * ‖g z - g x‖) / (2 * c)
          ≤ (η * (L * ‖z - x‖)) / (2 * c) :=
            div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlip hη.le) (by positivity)
        _ = (η * L / (2 * c)) * ‖z - x‖ := by ring
    exact h1_le.trans h2_le
  have herr_bound : η * (g z - g x) (z - x') ≤ (η ^ 2 * L ^ 2 / (2 * c)) * ‖z - x‖ ^ 2 := by
    have hop : (g z - g x) (z - x') ≤ ‖g z - g x‖ * ‖z - x'‖ :=
      (le_abs_self _).trans ((g z - g x).le_opNorm (z - x'))
    rw [norm_sub_rev z x'] at hop
    have hlip : ‖g z - g x‖ ≤ L * ‖z - x‖ := by
      simpa only [dist_eq_norm] using hg.dist_le_mul z x
    calc η * (g z - g x) (z - x')
        ≤ η * (‖g z - g x‖ * ‖x' - z‖) := mul_le_mul_of_nonneg_left hop hη.le
      _ ≤ η * ((L * ‖z - x‖) * ((η * L / (2 * c)) * ‖z - x‖)) := by gcongr
      _ = (η ^ 2 * L ^ 2 / (2 * c)) * ‖z - x‖ ^ 2 := by ring
  have hstep_sq : η ^ 2 * L ^ 2 / (2 * c) ≤ c / 2 := by
    have hsq : (η * L) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (by positivity) hstep 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have herr_c2 : η * (g z - g x) (z - x') ≤ (c / 2) * ‖z - x‖ ^ 2 :=
    herr_bound.trans (mul_le_mul_of_nonneg_right hstep_sq (sq_nonneg _))
  linarith

end MirrorExactness

section BilinearSaddleHilbert

/-- Product Hilbert space `WithLp 2 (H₁ × H₂)` for two-player games (`11.22`). -/
abbrev SaddleSpace (H₁ H₂ : Type*) :=
  WithLp 2 (H₁ × H₂)

/-- Construct a point `(x, y)` in `SaddleSpace H₁ H₂`. -/
def toSaddle {H₁ H₂ : Type*} (x : H₁) (y : H₂) : SaddleSpace H₁ H₂ :=
  WithLp.toLp 2 (x, y)

/-- Product feasible set `s₁ × s₂` inside `SaddleSpace H₁ H₂`. -/
def saddleSet {H₁ H₂ : Type*} (s₁ : Set H₁) (s₂ : Set H₂) : Set (SaddleSpace H₁ H₂) :=
  {z | (WithLp.ofLp z).1 ∈ s₁ ∧ (WithLp.ofLp z).2 ∈ s₂}

theorem isClosed_saddleSet {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedAddCommGroup H₂]
    {s₁ : Set H₁} {s₂ : Set H₂} (hs₁ : IsClosed s₁) (hs₂ : IsClosed s₂) :
    IsClosed (saddleSet s₁ s₂) :=
  (hs₁.preimage (WithLp.continuous_fst 2 H₁ H₂)).inter
    (hs₂.preimage (WithLp.continuous_snd 2 H₁ H₂))

theorem convex_saddleSet {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [NormedSpace ℝ H₁]
    [NormedAddCommGroup H₂] [NormedSpace ℝ H₂]
    {s₁ : Set H₁} {s₂ : Set H₂} (hc₁ : Convex ℝ s₁) (hc₂ : Convex ℝ s₂) :
    Convex ℝ (saddleSet s₁ s₂) := by
  intro u hu v hv a b ha hb hab
  exact ⟨hc₁ hu.1 hv.1 ha hb hab, hc₂ hu.2 hv.2 ha hb hab⟩

/-- Skew-adjoint saddle operator `F(x, y) = (M† y, -M x)` for any continuous linear payoff map
`M : H₁ →L[ℝ] H₂` between Hilbert spaces (`11.22`). -/
noncomputable def twoPlayerSaddleField {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (M : H₁ →L[ℝ] H₂) :
    SaddleSpace H₁ H₂ → SaddleSpace H₁ H₂ :=
  fun z ↦ toSaddle (M.adjoint (WithLp.ofLp z).2) (-M (WithLp.ofLp z).1)

theorem twoPlayerSaddleField_monotone {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (M : H₁ →L[ℝ] H₂) :
    IsMonotoneOn (fun z ↦ innerSL ℝ (twoPlayerSaddleField M z)) Set.univ := by
  intro z₁ _ z₂ _
  change 0 ≤ ⟪twoPlayerSaddleField M z₁, z₁ - z₂⟫_ℝ - ⟪twoPlayerSaddleField M z₂, z₁ - z₂⟫_ℝ
  rw [← inner_sub_left]
  rw [WithLp.prod_inner_apply]
  simp only [twoPlayerSaddleField, toSaddle, WithLp.ofLp_sub, Prod.fst_sub, Prod.snd_sub,
    ← map_sub]
  have hadj : ⟪M.adjoint ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2),
      (WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1⟫_ℝ =
      ⟪(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2,
        M ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1)⟫_ℝ :=
    M.adjoint_inner_left _ _
  have hneg : ⟪-M (WithLp.ofLp z₁).1 - -M (WithLp.ofLp z₂).1,
      (WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2⟫_ℝ =
      -⟪(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2,
        M ((WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1)⟫_ℝ := by
    rw [neg_sub_neg, ← map_sub M, ← neg_sub (WithLp.ofLp z₁).1, map_neg, inner_neg_left,
      real_inner_comm]
  linarith

theorem twoPlayerSaddleField_lipschitz {H₁ H₂ : Type*} [NormedAddCommGroup H₁]
    [InnerProductSpace ℝ H₁] [CompleteSpace H₁] [NormedAddCommGroup H₂]
    [InnerProductSpace ℝ H₂] [CompleteSpace H₂] (M : H₁ →L[ℝ] H₂) :
    LipschitzWith ‖M‖₊ (twoPlayerSaddleField M) := by
  apply LipschitzWith.of_dist_le_mul
  intro z₁ z₂
  rw [dist_eq_norm, dist_eq_norm, ← sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (NNReal.coe_nonneg _) (norm_nonneg _)), mul_pow,
    WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
  change ‖M.adjoint (WithLp.ofLp z₁).2 - M.adjoint (WithLp.ofLp z₂).2‖ ^ 2 +
      ‖(-M (WithLp.ofLp z₁).1) - (-M (WithLp.ofLp z₂).1)‖ ^ 2 ≤
    ‖M‖ ^ 2 * (‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
      ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2)
  have h1 : ‖M.adjoint (WithLp.ofLp z₁).2 - M.adjoint (WithLp.ofLp z₂).2‖ ^ 2 ≤
      ‖M‖ ^ 2 * ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 := by
    rw [← map_sub M.adjoint]
    have ha : ‖M.adjoint ((WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2)‖ ≤
        ‖M.adjoint‖ * ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ := M.adjoint.le_opNorm _
    rw [ContinuousLinearMap.adjoint.norm_map] at ha
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by ring)
  have h2 : ‖(-M (WithLp.ofLp z₁).1) - (-M (WithLp.ofLp z₂).1)‖ ^ 2 ≤
      ‖M‖ ^ 2 * ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 := by
    rw [neg_sub_neg, ← map_sub M]
    have ha : ‖M ((WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1)‖ ≤
        ‖M‖ * ‖(WithLp.ofLp z₂).1 - (WithLp.ofLp z₁).1‖ := M.le_opNorm _
    rw [norm_sub_rev (WithLp.ofLp z₂).1 (WithLp.ofLp z₁).1] at ha
    exact (pow_le_pow_left₀ (norm_nonneg _) ha 2).trans_eq (by ring)
  linarith

end BilinearSaddleHilbert

section SmoothPotential

/-- **Quadratic descent lemma for `L`-smooth functionals (`11.23`).** If `Φ : H → ℝ` has
`L`-Lipschitz gradient `grad` on a convex set `C`, then for all `x, y ∈ C`,
`Φ y ≤ Φ x + ⟪grad x, y - x⟫_ℝ + (L / 2) * ‖y - x‖ ^ 2`. -/
theorem descent_lemma_of_lipschitz {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → ℝ} {grad : H → H} {C : Set H} (hC : Convex ℝ C)
    (hgrad : ∀ x ∈ C, HasFDerivAt Φ (innerSL ℝ (grad x)) x)
    {L : ℝ≥0} (hL : LipschitzOnWith L grad C)
    {x y : H} (hx : x ∈ C) (hy : y ∈ C) :
    Φ y ≤ Φ x + ⟪grad x, y - x⟫_ℝ + (L : ℝ) / 2 * ‖y - x‖ ^ 2 := by
  let γ : ℝ → H := fun t ↦ x + t • (y - x)
  have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ C := fun t ht ↦ by
    have heq : γ t = (1 - t) • x + t • y := by dsimp [γ]; module
    rw [heq]
    exact hC hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hderiv_γ : ∀ t : ℝ, HasDerivAt γ (y - x) t := fun t ↦ by
    simpa [γ] using ((hasDerivAt_id t).smul_const (y - x)).const_add x
  have hderiv_Φ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt (fun s ↦ Φ (γ s)) ⟪grad (γ t), y - x⟫_ℝ t := fun t ht ↦
    (hgrad (γ t) (hγ_mem t ht)).comp_hasDerivAt t (hderiv_γ t)
  let ψ : ℝ → ℝ := fun t ↦ Φ (γ t) - Φ x - t * ⟪grad x, y - x⟫_ℝ -
      (L : ℝ) / 2 * t ^ 2 * ‖y - x‖ ^ 2
  have hderiv_ψ : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt ψ
        (⟪grad (γ t) - grad x, y - x⟫_ℝ - (L : ℝ) * t * ‖y - x‖ ^ 2) (Set.Icc 0 1) t :=
    fun t ht ↦ by
      have hd1 : HasDerivWithinAt (fun s ↦ Φ (γ s)) ⟪grad (γ t), y - x⟫_ℝ (Set.Icc 0 1) t :=
        (hderiv_Φ t ht).hasDerivWithinAt
      have hd2 : HasDerivWithinAt (fun _ : ℝ ↦ Φ x) 0 (Set.Icc 0 1) t :=
        hasDerivWithinAt_const t _ _
      have hd3 : HasDerivWithinAt (fun s : ℝ ↦ s * ⟪grad x, y - x⟫_ℝ) ⟪grad x, y - x⟫_ℝ
          (Set.Icc 0 1) t := by
        simpa using (hasDerivWithinAt_id t (Set.Icc 0 1)).mul_const ⟪grad x, y - x⟫_ℝ
      have hd4 : HasDerivWithinAt (fun s : ℝ ↦ (L : ℝ) / 2 * s ^ 2 * ‖y - x‖ ^ 2)
          ((L : ℝ) * t * ‖y - x‖ ^ 2) (Set.Icc 0 1) t := by
        have hp := ((((hasDerivAt_pow 2 t).hasDerivWithinAt (s := Set.Icc 0 1)).const_mul
          ((L : ℝ) / 2)).mul_const (‖y - x‖ ^ 2))
        refine hp.congr_deriv ?_
        ring
      have hcomb := ((hd1.sub hd2).sub hd3).sub hd4
      refine hcomb.congr_deriv ?_
      rw [inner_sub_left]
      ring
  have hψ_anti : AntitoneOn ψ (Set.Icc 0 1) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 1)
    · intro t ht; exact (hderiv_ψ t ht).continuousWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv_ψ t (Ioo_subset_Icc_self ht)).mono interior_subset
    · intro t ht
      rw [interior_Icc] at ht
      have htm : t ∈ Set.Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
      have hcs : ⟪grad (γ t) - grad x, y - x⟫_ℝ ≤ ‖grad (γ t) - grad x‖ * ‖y - x‖ :=
        real_inner_le_norm _ _
      have hlip : ‖grad (γ t) - grad x‖ ≤ L * ‖γ t - x‖ := by
        simpa only [dist_eq_norm] using hL.dist_le_mul (γ t) (hγ_mem t htm) x hx
      have hγx : ‖γ t - x‖ = t * ‖y - x‖ := by
        simp only [γ, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htm.1]
      have hnorm_bnd : ‖grad (γ t) - grad x‖ * ‖y - x‖ ≤ (L : ℝ) * t * ‖y - x‖ ^ 2 := by
        rw [hγx] at hlip
        have hm := mul_le_mul_of_nonneg_right hlip (norm_nonneg (y - x))
        linarith [show (L : ℝ) * (t * ‖y - x‖) * ‖y - x‖ = (L : ℝ) * t * ‖y - x‖ ^ 2 by ring]
      linarith
  have hψ_10 := hψ_anti (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
    (show (1 : ℝ) ∈ Set.Icc 0 1 from ⟨zero_le_one, le_rfl⟩) zero_le_one
  have hγ0 : γ 0 = x := by simp [γ]
  have hγ1 : γ 1 = y := by simp [γ]
  simp only [ψ, hγ0, hγ1, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, sub_self, one_mul, one_pow] at hψ_10
  linarith

end SmoothPotential

end OptimizationDynamics.Game
