/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.FictitiousPlay.Matrix
public import OptimizationDynamics.Game.Logit

/-!
# Quantitative, stochastic, and smooth fictitious play definitions (`11.02`–`11.04`)

This module defines the dynamics and Lyapunov functions studied in
`OptimizationDynamics.Convergence.Game.QuantitativeFictitiousPlay`:

1. `IsZeroSumFictitiousPlayODE`: classical continuous-time fictitious play differential
   inclusion `dx/dt = (a - x)/(1 + t)` for two-player zero-sum matrix games (`11.02`);
2. `IsStochasticMatrixFictitiousPlay`: Robbins–Monro stochastic fictitious play with
   best-response drift selections and additive perturbations (`11.03`);
3. `dampedLogitFictitiousPlay`: discrete-time damped smooth (logit) fictitious play in
   general finite normal-form games (`11.02`, `11.04`);
4. `IsSmoothZeroSumSolution` & `entropyRegGap`: continuous-time two-player zero-sum logit
   best-response flow and the Hofbauer–Sandholm regularized relative-entropy gap (`11.04`).
-/

@[expose] public section

open Set Finset Filter Topology MeasureTheory Matrix

namespace OptimizationDynamics.Game

section ContinuousFictitiousPlay

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- **Classical continuous-time zero-sum fictitious play (`11.02`).**
An absolutely continuous trajectory `(x, y)` in `simplex I ×ˢ simplex J` satisfying
`dx/dt = (a - x(t)) / (1 + t)` and `dy/dt = (b - y(t)) / (1 + t)` almost everywhere for best
responses `a ∈ BR₁(y(t))`, `b ∈ BR₂(x(t))`. -/
structure IsZeroSumFictitiousPlayODE (M : Matrix I J ℝ)
    (x : ℝ → I → ℝ) (y : ℝ → J → ℝ) : Prop where
  feasible : ∀ t, 0 ≤ t → x t ∈ simplex I ∧ y t ∈ simplex J
  absolutelyContinuous : ∀ t, 0 ≤ t →
    AbsolutelyContinuousOnInterval x 0 t ∧ AbsolutelyContinuousOnInterval y 0 t
  velocity : ∀ᵐ t : ℝ, 0 ≤ t → ∃ a b, a ∈ simplex I ∧ b ∈ simplex J ∧
    HasDerivAt x ((1 / (1 + t)) • (a - x t)) t ∧
    HasDerivAt y ((1 / (1 + t)) • (b - y t)) t ∧
    (∀ i, 0 < a i → matrixRowLosses M (y t) i = matrixGameLowerValue M (y t)) ∧
    (∀ j, 0 < b j → matrixColumnLosses M (x t) j = matrixGameUpperValue M (x t))

end ContinuousFictitiousPlay

section SmoothFictitiousPlay

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : ι → Type*} [∀ i, Fintype (A i)]
    [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]

/-- **Damped smooth (logit) fictitious play (`11.04`).**
At step `n`, updates `x_{n+1} = (1 - η n) • x_n + η n • logitResponse ℓ τ x_n`. -/
noncomputable def dampedLogitFictitiousPlay (ℓ : ι → (∀ j, A j) → ℝ) (τ : ℝ)
    (η : ℕ → ℝ) (x₀ : ∀ i, A i → ℝ) : ℕ → ∀ i, A i → ℝ :=
  Nat.rec x₀ fun n x i ↦ (1 - η n) • x i + η n • logitResponse ℓ τ x i

lemma dampedLogitFictitiousPlay_mem_simplex (ℓ : ι → (∀ j, A j) → ℝ) (τ : ℝ)
    {η : ℕ → ℝ} (hη : ∀ n, 0 ≤ η n ∧ η n ≤ 1)
    {x₀ : ∀ i, A i → ℝ} (hx₀ : ∀ i, x₀ i ∈ simplex (A i)) (n : ℕ) (i : ι) :
    dampedLogitFictitiousPlay ℓ τ η x₀ n i ∈ simplex (A i) := by
  induction n with
  | zero => exact hx₀ i
  | succ n ih =>
      have hlr : logitResponse ℓ τ (dampedLogitFictitiousPlay ℓ τ η x₀ n) i ∈ simplex (A i) :=
        positiveSimplex_subset_simplex (softmax_mem_positiveSimplex _)
      exact convex_simplex ih hlr (sub_nonneg.mpr (hη n).2) (hη n).1 (by ring)

end SmoothFictitiousPlay

section SmoothZeroSum

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- **Continuous-time zero-sum smooth (logit) fictitious play (`11.04`).**
A differentiable trajectory starting in `positiveSimplex I ×ˢ positiveSimplex J` satisfying
`dx/dt = softmax(-M y / τ) - x` and `dy/dt = softmax(Mᵀ x / τ) - y` on `[0, ∞)`. -/
structure IsSmoothZeroSumSolution (M : Matrix I J ℝ) (τ : ℝ)
    (x : ℝ → I → ℝ) (y : ℝ → J → ℝ) : Prop where
  temp_pos : 0 < τ
  init_pos : x 0 ∈ positiveSimplex I ∧ y 0 ∈ positiveSimplex J
  feasible : ∀ t, 0 ≤ t → x t ∈ simplex I ∧ y t ∈ simplex J
  velocity : ∀ t, 0 ≤ t →
    HasDerivAt x (softmax (fun i ↦ -matrixRowLosses M (y t) i / τ) - x t) t ∧
    HasDerivAt y (softmax (fun j ↦ matrixColumnLosses M (x t) j / τ) - y t) t

private lemma positiveSimplex_of_ode {K : Type*} [Fintype K]
    (z : ℝ → K → ℝ) (b : ℝ → K → ℝ) (hz0 : z 0 ∈ positiveSimplex K)
    (hzf : ∀ s, 0 ≤ s → z s ∈ simplex K) (hbp : ∀ s, 0 ≤ s → b s ∈ positiveSimplex K)
    (hdz : ∀ s, 0 ≤ s → HasDerivAt z (b s - z s) s) {t : ℝ} (ht : 0 ≤ t) :
    z t ∈ positiveSimplex K := by
  refine ⟨fun k ↦ ?_, (hzf t ht).2⟩
  let g : ℝ → ℝ := fun s ↦ Real.exp s * z s k
  have hdzk : ∀ s, 0 ≤ s → HasDerivAt (fun s ↦ z s k) (b s k - z s k) s :=
    fun s hs ↦ (hasFDerivAt_apply (𝕜 := ℝ) k (z s)).comp_hasDerivAt s (hdz s hs)
  have hg_mono : MonotoneOn g (Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ fun s hs ↦ ?_
    · exact ContinuousOn.mul Real.continuous_exp.continuousOn
        (fun s hs ↦ (hdzk s hs).continuousAt.continuousWithinAt)
    · intro s hs
      have hds := (Real.hasDerivAt_exp s).fun_mul (hdzk s (interior_subset hs))
      exact hds.differentiableAt.differentiableWithinAt
    · have hs' : 0 ≤ s := interior_subset hs
      have hds := (Real.hasDerivAt_exp s).fun_mul (hdzk s hs')
      have hderiv : deriv g s = Real.exp s * b s k := by
        rw [hds.deriv]
        ring
      rw [hderiv]
      exact mul_nonneg (Real.exp_pos s).le ((hbp s hs').1 k).le
  have hle : g 0 ≤ g t := hg_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hz0k : 0 < g 0 := by
    dsimp only [g]
    rw [Real.exp_zero, one_mul]
    exact hz0.1 k
  exact pos_of_mul_pos_right (hz0k.trans_le hle) (Real.exp_pos t).le

lemma IsSmoothZeroSumSolution.mem_positiveSimplex {M : Matrix I J ℝ} {τ : ℝ}
    {x : ℝ → I → ℝ} {y : ℝ → J → ℝ} (h : IsSmoothZeroSumSolution M τ x y)
    {t : ℝ} (ht : 0 ≤ t) :
    x t ∈ positiveSimplex I ∧ y t ∈ positiveSimplex J :=
  ⟨positiveSimplex_of_ode x (fun s ↦ softmax (fun i ↦ -matrixRowLosses M (y s) i / τ))
      h.init_pos.1 (fun s hs ↦ (h.feasible s hs).1)
      (fun _ _ ↦ softmax_mem_positiveSimplex _) (fun s hs ↦ (h.velocity s hs).1) ht,
    positiveSimplex_of_ode y (fun s ↦ softmax (fun j ↦ matrixColumnLosses M (x s) j / τ))
      h.init_pos.2 (fun s hs ↦ (h.feasible s hs).2)
      (fun _ _ ↦ softmax_mem_positiveSimplex _) (fun s hs ↦ (h.velocity s hs).2) ht⟩

/-- **Hofbauer–Sandholm regularized relative-entropy Lyapunov gap (`11.04`)**:
`Φ(x, y) = τ * KL(x ‖ br_τ(y)) + τ * KL(y ‖ br_τ(x))`. -/
noncomputable def entropyRegGap (M : Matrix I J ℝ) (τ : ℝ) (x : I → ℝ) (y : J → ℝ) : ℝ :=
  τ * relativeEntropy x (softmax fun i ↦ -matrixRowLosses M y i / τ) +
    τ * relativeEntropy y (softmax fun j ↦ matrixColumnLosses M x j / τ)

lemma entropyRegGap_nonneg (M : Matrix I J ℝ) {τ : ℝ} (hτ : 0 < τ)
    {x : I → ℝ} {y : J → ℝ} (hx : x ∈ simplex I) (hy : y ∈ simplex J) :
    0 ≤ entropyRegGap M τ x y := by
  refine add_nonneg (mul_nonneg hτ.le ?_) (mul_nonneg hτ.le ?_)
  · exact relativeEntropy_nonneg_of_mem hx (softmax_mem_positiveSimplex _)
  · exact relativeEntropy_nonneg_of_mem hy (softmax_mem_positiveSimplex _)

end SmoothZeroSum

section StochasticFictitiousPlay

variable {I J : Type*} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

/-- **Robbins–Monro stochastic matrix fictitious play (`11.03`).**
An iterate sequence `(u n) ∈ simplex I ×ˢ simplex J` satisfying
`u (n + 1) = u n - η n • (a n + ξ n)` where `a n ∈ matrixBestResponseDrift M (u n)`
(equivalently `u (n + 1) = (1 - η n) • u n + η n • (br n - ξ n)` for optimal best responses
`br n`), with vanishing nonsummable stepsizes `η n ≥ 0`. -/
structure IsStochasticMatrixFictitiousPlay (M : Matrix I J ℝ)
    (η : ℕ → ℝ) (a ξ u : ℕ → (I → ℝ) × (J → ℝ)) : Prop where
  feasible : ∀ n, u n ∈ simplex I ×ˢ simplex J
  step_nonneg : ∀ n, 0 ≤ η n
  step_tendsto : Tendsto η atTop (𝓝 0)
  time_tendsto : Tendsto (stochasticApproximationTime η) atTop atTop
  drift_mem : ∀ n, a n ∈ matrixBestResponseDrift M (u n)
  recursion : ∀ n, u (n + 1) = u n - η n • (a n + ξ n)

/-- Piecewise affine state interpolant along stepsizes `η` for stochastic matrix FP. -/
noncomputable def saInterpX (η : ℕ → ℝ) (a ξ u : ℕ → (I → ℝ) × (J → ℝ))
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop) (t : ℝ) :
    (I → ℝ) × (J → ℝ) :=
  if ht : 0 ≤ t then
    let n := (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht).choose
    u n - (t - stochasticApproximationTime η n) • (a n + ξ n)
  else u 0

/-- Piecewise affine noise-series interpolant along stepsizes `η` for stochastic matrix FP. -/
noncomputable def saInterpW (η : ℕ → ℝ) (ξ : ℕ → (I → ℝ) × (J → ℝ))
    (hinf : Tendsto (stochasticApproximationTime η) atTop atTop) (t : ℝ) :
    (I → ℝ) × (J → ℝ) :=
  if ht : 0 ≤ t then
    let n := (IsStochasticApproximationInterpolation.exists_mem_timeCell hinf ht).choose
    (∑ j ∈ range n, η j • ξ j) + (t - stochasticApproximationTime η n) • ξ n
  else 0

end StochasticFictitiousPlay

end OptimizationDynamics.Game
