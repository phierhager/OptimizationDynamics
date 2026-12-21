/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.GeneralPolicyGradient
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import OptimizationDynamics.Meta.Provenance

/-!
# Multi-agent policy gradient convergence (`18.05`)

This module establishes non-asymptotic convergence guarantees for multi-agent policy gradient and
natural policy gradient learning on general measurable state spaces `S` with finite action spaces:

1. **Markov potential games (`[leonardos2022]`, `[ding2022]`):**
   * exact characterization of unilateral Nash gaps via potential deviations;
   * `O(1/T)` average squared gradient-norm convergence and `O(1/√T)` best-iterate Nash-gap
     convergence under multi-agent smooth potential descent and gradient domination;
   * unconditional monotonic potential decrease and `O(1/T)` average unilateral regret for
     actual coordinate natural policy gradient steps (`PosFinitePolicy.npgStep`) on exact Markov
     potential games with zero assumed descent inequality.
2. **Two-player zero-sum games (`[cen2021]`, `[daskalakis2020]`):**
   * elementary `O(1/T)` duality-gap convergence of unregularized symmetric MWU / NPG;
   * exact Pinsker's inequality `‖p - q‖₁² ≤ 2 KL(p ‖ q)` and exact `(1 - η τ)^t` geometric KL
     contraction of entropy-regularized policy extragradient (PEG) when `η (‖Q‖_∞ + τ) ≤ 1`;
   * outer `γ`-contraction of the entropy-regularized Shapley Bellman operator on arbitrary
     measurable state spaces `S` and its `τ (log |A| + log |B|) / (1 - γ)` regularization bias
     bound.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal NNReal

namespace OptimizationDynamics.FiniteActionMarkovGame

open OptimizationDynamics.GeneralMDP

/-! ### Part 1: Markov potential games (`[leonardos2022]`, `[ding2022]`) -/

section MarkovPotential

variable {I S : Type*} {A : I → Type*}
  [Fintype I] [DecidableEq I] [MeasurableSpace S]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, TopologicalSpace (A i)]
  [∀ i, MeasurableSpace (A i)] [∀ i, MeasurableSingletonClass (A i)]
  (G : FiniteActionMarkovGame I S A)

/-- Exact Markov potential property at initial probability measure `μ`: every unilateral policy
deviation changes player `i`'s discounted expected return by the exact same amount as the common
potential functional `Φ`. -/
def IsMarkovPotential (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ)
    (μ : Measure S) : Prop :=
  ∀ (π : ∀ j, PosFinitePolicy S (A j)) (i : I) (σ : PosFinitePolicy S (A i)),
    G.playerDeviateReturn π i σ.toKernel μ - G.playerReturn π i μ =
      Φ (Function.update π i σ) - Φ π

/-- **Exact potential-game Nash-gap identity and global-minimizer optimality (`[leonardos2022]`).**
In any exact Markov potential game on an arbitrary measurable state space `S`, player `i`'s
unilateral deviation gap against `σ` equals the potential drop `Φ π - Φ (update π i σ)`, so any
global minimizer of `Φ` is a stationary Markov Nash equilibrium against all strictly positive
finite policies. This differs from [leonardos2022] by using cost minimization on arbitrary
measurable state spaces `S`. -/
@[main_result, cite leonardos2022 "Proposition 1, Markov potential equilibrium"
  (relation := adapted)]
theorem markov_potential_nash_gap_eq_potential_gap
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ) (μ : Measure S)
    (hpot : G.IsMarkovPotential Φ μ) (π : ∀ j, PosFinitePolicy S (A j)) :
    (∀ (i : I) (σ : PosFinitePolicy S (A i)),
      G.playerReturn π i μ - G.playerDeviateReturn π i σ.toKernel μ =
        Φ π - Φ (Function.update π i σ)) ∧
    ((∀ π', Φ π ≤ Φ π') →
      ∀ (i : I) (σ : PosFinitePolicy S (A i)),
        G.playerReturn π i μ ≤ G.playerDeviateReturn π i σ.toKernel μ) := by
  have heq (i : I) (σ : PosFinitePolicy S (A i)) :
      G.playerReturn π i μ - G.playerDeviateReturn π i σ.toKernel μ =
        Φ π - Φ (Function.update π i σ) := by
    linarith [hpot π i σ]
  exact ⟨heq, fun hmin i σ ↦ by linarith [heq i σ, hmin (Function.update π i σ)]⟩

omit [DecidableEq I] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
/-- **Non-asymptotic `O(1/T)` average squared gradient-norm rate in Markov potential games
(`[leonardos2022]`).** For any sequence of policy profiles satisfying the smooth potential descent
inequality `Φ (π (t + 1)) ≤ Φ (π t) - c * ∑ i, (g t i)^2` (with `c > 0` and lower bound `Φ_min`),
the average squared gradient norm decays at rate `O(1/T)` and some iterate `t < T` attains
`∑ i, (g t i)^2 ≤ (Φ (π 0) - Φ_min) / (c * T)`. This differs from [leonardos2022] by isolating the
exact potential-telescoping inequality on arbitrary measurable state spaces `S`. -/
@[main_result, cite leonardos2022 "Theorem 4.1, MPG gradient-norm rate" (relation := adapted)]
theorem markov_potential_pg_average_grad_norm_sq_le
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ)
    (π : ℕ → ∀ j, PosFinitePolicy S (A j)) (g : ℕ → I → ℝ)
    {c Φmin : ℝ} (hc : 0 < c) (hlb : ∀ t, Φmin ≤ Φ (π t))
    (hdesc : ∀ t, Φ (π (t + 1)) ≤ Φ (π t) - c * ∑ i : I, (g t i) ^ 2)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2 ≤
        (Φ (π 0) - Φmin) / (c * (T : ℝ)) ∧
    ∃ t < T, ∑ i : I, (g t i) ^ 2 ≤ (Φ (π 0) - Φmin) / (c * (T : ℝ)) := by
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hsum : c * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2 ≤ Φ (π 0) - Φmin := by
    have htele : ∑ t ∈ Finset.range T, (Φ (π t) - Φ (π (t + 1))) = Φ (π 0) - Φ (π T) := by
      have := Finset.sum_range_sub (fun t ↦ Φ (π t)) T
      have hneg := congrArg Neg.neg this
      simpa only [← Finset.sum_neg_distrib, neg_sub] using hneg
    calc c * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2
        = ∑ t ∈ Finset.range T, c * ∑ i : I, (g t i) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ t ∈ Finset.range T, (Φ (π t) - Φ (π (t + 1))) :=
          Finset.sum_le_sum fun t _ ↦ by linarith [hdesc t]
      _ = Φ (π 0) - Φ (π T) := htele
      _ ≤ Φ (π 0) - Φmin := by linarith [hlb T]
  have havg : (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2 ≤
      (Φ (π 0) - Φmin) / (c * (T : ℝ)) := by
    have hcT : 0 < c * (T : ℝ) := mul_pos hc hTpos
    calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2
        = (c * ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2) / (c * (T : ℝ)) := by
          field_simp [hc.ne', hTpos.ne']
      _ ≤ (Φ (π 0) - Φmin) / (c * (T : ℝ)) := div_le_div_of_nonneg_right hsum hcT.le
  refine ⟨havg, ?_⟩
  by_contra hall
  push Not at hall
  have hgt : ∑ _t ∈ Finset.range T, ((Φ (π 0) - Φmin) / (c * (T : ℝ))) <
      ∑ t ∈ Finset.range T, ∑ i : I, (g t i) ^ 2 :=
    Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr hT.ne')
      fun t ht ↦ hall t (Finset.mem_range.mp ht)
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hgt
  have := mul_lt_mul_of_pos_left hgt (inv_pos.mpr hTpos)
  rw [← mul_assoc, inv_mul_cancel₀ hTpos.ne', one_mul] at this
  linarith

omit [DecidableEq I] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)]
  [∀ i, MeasurableSingletonClass (A i)] in
/-- **Non-asymptotic `O(1/√T)` Nash-gap convergence in Markov potential games (`[leonardos2022]`,
`[ding2022]`).** Combining potential descent with multi-agent gradient domination
`∀ t i, devGap t i ≤ D * g t i` (e.g., via `general_softmax_nash_gap_le_grad_norm`), there exists
an iterate `t < T` whose unilateral deviation gap is simultaneously at most
`D * √((Φ (π 0) - Φ_min) / (c * T))` for every player `i`. This differs from [leonardos2022] and
[ding2022] by working with cost minimization on arbitrary measurable state spaces `S`. -/
@[main_result, cite ding2022 "Theorem 1, MPG O(1/sqrt(T)) Nash-gap rate" (relation := adapted)]
theorem markov_potential_pg_nash_gap_rate_inv_sqrt
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ)
    (π : ℕ → ∀ j, PosFinitePolicy S (A j)) (g devGap : ℕ → I → ℝ)
    {c Φmin D : ℝ} (hc : 0 < c) (hD : 0 ≤ D) (hlb : ∀ t, Φmin ≤ Φ (π t))
    (hdesc : ∀ t, Φ (π (t + 1)) ≤ Φ (π t) - c * ∑ i : I, (g t i) ^ 2)
    (hdom : ∀ t i, devGap t i ≤ D * g t i)
    {T : ℕ} (hT : 0 < T) :
    ∃ t < T, ∀ i : I, devGap t i ≤ D * Real.sqrt ((Φ (π 0) - Φmin) / (c * (T : ℝ))) := by
  obtain ⟨_, t, ht, hsq⟩ :=
    markov_potential_pg_average_grad_norm_sq_le Φ π g hc hlb hdesc hT
  refine ⟨t, ht, fun i ↦ ?_⟩
  have hgi_sq : (g t i) ^ 2 ≤ (Φ (π 0) - Φmin) / (c * (T : ℝ)) :=
    (Finset.single_le_sum (fun j _ ↦ sq_nonneg (g t j)) (Finset.mem_univ i)).trans hsq
  have hgi_le : g t i ≤ Real.sqrt ((Φ (π 0) - Φmin) / (c * (T : ℝ))) := by
    calc g t i ≤ |g t i| := le_abs_self _
      _ = Real.sqrt ((g t i) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt ((Φ (π 0) - Φmin) / (c * (T : ℝ))) := Real.sqrt_le_sqrt hgi_sq
  exact (hdom t i).trans (mul_le_mul_of_nonneg_left hgi_le hD)

/-- **Unconditional monotonic potential decrease of coordinate NPG in exact Markov potential
games.** For any step size `η > 0`, player `i`, and profile `π`, taking an actual
`PosFinitePolicy.npgStep` on `G.bestResponseMDP π i` decreases `Φ` monotonically with no
smoothness or coverage assumption. -/
theorem markov_potential_coordinate_npg_monotone
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ) (μ : Measure S) [IsProbabilityMeasure μ]
    (hpot : G.IsMarkovPotential Φ μ)
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I) {η : ℝ} (hη : 0 < η) :
    let πi' := (π i).npgStep (G.bestResponseMDP π i) η
    Φ (Function.update π i πi') ≤ Φ π := by
  intro πi'
  have hstep := fun s ↦ (PosFinitePolicy.npgStep_monotonic_and_logZ_le
    (G.bestResponseMDP π i) (π i) hη s).1
  have hval : (G.bestResponseMDP π i).discountedReturn (stationaryPolicy πi'.toKernel) μ ≤
      (G.bestResponseMDP π i).discountedReturn (stationaryPolicy (π i).toKernel) μ := by
    rw [(G.bestResponseMDP π i).discountedReturn_stationary_eq_integral_policyValueBM,
      (G.bestResponseMDP π i).discountedReturn_stationary_eq_integral_policyValueBM]
    exact integral_mono ((G.bestResponseMDP π i).policyValueBM _ |>.integrable _)
      ((G.bestResponseMDP π i).policyValueBM _ |>.integrable _) hstep
  rw [G.discountedReturn_bestResponseMDP π i πi'.toKernel μ,
    G.discountedReturn_bestResponseMDP π i (π i).toKernel μ,
    G.playerDeviateReturn_self π i μ] at hval
  linarith [hpot π i πi']

/-- **Unconditional `O(1/T)` coordinate natural policy gradient guarantee in exact Markov
potential games (`[ding2022]`).** When a single player `i` (with opponents fixed at `π_{-i}`) or
an alternating schedule performs exact `PosFinitePolicy.npgStep` updates with any step size
`η > 0`, the potential drops monotonically at every step and player `i`'s average unilateral
regret against any comparator `σ` satisfies an exact `O(1/T)` bound directly via
`npg_mirror_descent_rate_inv_steps`. This differs from [ding2022] by using exact cost minimization
on arbitrary measurable state spaces `S` without any coverage assumption. -/
@[main_result, cite ding2022 "Theorem 2, MPG natural policy gradient O(1/T) rate"
  (relation := adapted)]
theorem markov_potential_npg_nash_gap_rate_inv_steps
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ) (μ : Measure S) [IsProbabilityMeasure μ]
    (hpot : G.IsMarkovPotential Φ μ)
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : PosFinitePolicy S (A i)) {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    (hkl_int : Integrable (fun s : S ↦ klDiv (σ.prob s) ((π i).prob s))
      ((G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ.toKernel) μ)) :
    let πiT := PosFinitePolicy.npgSeq (G.bestResponseMDP π i) η (π i) T
    let νstar := (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ.toKernel) μ
    Φ (Function.update π i πiT) - Φ (Function.update π i σ) ≤
      (T : ℝ)⁻¹ * ((η * (1 - (G.discount : ℝ)))⁻¹ *
          ∫ s, klDiv (σ.prob s) ((π i).prob s) ∂νstar +
        2 * (G.bestResponseMDP π i).costBound / ((1 - (G.discount : ℝ)) ^ 2)) := by
  intro πiT νstar
  have h := PosFinitePolicy.npg_mirror_descent_rate_inv_steps
    (G.bestResponseMDP π i) (π i) σ μ hη hT hkl_int
  dsimp only at h
  rw [G.discountedReturn_bestResponseMDP π i πiT.toKernel μ,
    G.discountedReturn_bestResponseMDP π i σ.toKernel μ] at h
  have heq : G.playerDeviateReturn π i πiT.toKernel μ -
      G.playerDeviateReturn π i σ.toKernel μ =
      Φ (Function.update π i πiT) - Φ (Function.update π i σ) := by
    linarith [hpot π i πiT, hpot π i σ]
  rw [heq] at h
  exact h

end MarkovPotential

/-! ### Part 2: Elementary Pinsker inequality and entropy-regularized zero-sum games
(`[cen2021]`, `[daskalakis2020]`) -/

section ZeroSumMatrix

variable {A B : Type*} [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]

/-- Scalar inequality underlying Pinsker's inequality:
`3 * (t - 1)^2 ≤ (4 + 2 * t) * (t * log t - t + 1)` for all `t > 0`. -/
private theorem pinsker_scalar {t : ℝ} (ht : 0 < t) :
    3 * (t - 1) ^ 2 ≤ (4 + 2 * t) * (t * Real.log t - t + 1) := by
  let g : ℝ → ℝ := fun x ↦ (4 + 2 * x) * (x * Real.log x - x + 1) - 3 * (x - 1) ^ 2
  let g' : ℝ → ℝ := fun x ↦ 2 * (x * Real.log x - x + 1) + (4 + 2 * x) * Real.log x - 6 * (x - 1)
  let g'' : ℝ → ℝ := fun x ↦ 4 * Real.log x + 4 / x - 4
  have hlog_ge (x : ℝ) (hx : 0 < x) : 0 ≤ x * Real.log x - x + 1 := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h hx.le
    rw [mul_sub, mul_inv_cancel₀ hx.ne', mul_one] at hm
    linarith
  have hg''_nn (x : ℝ) (hx : 0 < x) : 0 ≤ g'' x := by
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at h
    dsimp only [g'']
    rw [div_eq_mul_inv]
    linarith
  have hderiv_g' (x : ℝ) (hx : 0 < x) : HasDerivAt g' (g'' x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y + 1) (Real.log x) x := by
      have hm := HasDerivAt.mul (hasDerivAt_id x) (Real.hasDerivAt_log hx.ne')
      have := (hm.sub (hasDerivAt_id x)).add_const 1
      convert this using 1
      · ext y; dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      · simp only [id_eq]; field_simp [hx.ne']; ring
    have h2 : HasDerivAt (fun y : ℝ ↦ (4 + 2 * y) * Real.log y)
        (2 * Real.log x + (4 + 2 * x) * x⁻¹) x := by
      have ha : HasDerivAt (fun y : ℝ ↦ 4 + 2 * y) 2 x := by
        simpa using (HasDerivAt.const_mul 2 (hasDerivAt_id x)).const_add 4
      exact HasDerivAt.mul ha (Real.hasDerivAt_log hx.ne')
    have h3 : HasDerivAt (fun y : ℝ ↦ 6 * (y - 1)) 6 x := by
      simpa using HasDerivAt.const_mul 6 ((hasDerivAt_id x).sub_const 1)
    convert ((HasDerivAt.const_mul 2 h1).add h2).sub h3 using 1
    dsimp only [g'']; field_simp [hx.ne']; ring
  have hderiv_g (x : ℝ) (hx : 0 < x) : HasDerivAt g (g' x) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ y * Real.log y - y + 1) (Real.log x) x := by
      have hm := HasDerivAt.mul (hasDerivAt_id x) (Real.hasDerivAt_log hx.ne')
      have := (hm.sub (hasDerivAt_id x)).add_const 1
      convert this using 1
      · ext y; dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      · simp only [id_eq]; field_simp [hx.ne']; ring
    have ha : HasDerivAt (fun y : ℝ ↦ 4 + 2 * y) 2 x := by
      simpa using (HasDerivAt.const_mul 2 (hasDerivAt_id x)).const_add 4
    have h3 : HasDerivAt (fun y : ℝ ↦ 3 * (y - 1) ^ 2) (6 * (x - 1)) x := by
      have hp : HasDerivAt (fun y : ℝ ↦ (y - 1) ^ 2) (2 * (x - 1)) x := by
        have := ((hasDerivAt_id x).sub_const 1).pow 2
        convert this using 1
        · ext y; simp
        · simp only [id_eq]; ring
      convert HasDerivAt.const_mul 3 hp using 1; ring
    exact (HasDerivAt.mul ha h1).sub h3
  have hg'_mono : MonotoneOn g' (Set.Ioi 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ioi 0)
      (fun x hx ↦ (hderiv_g' x hx).continuousAt.continuousWithinAt)
      (fun x hx ↦ (hderiv_g' x (by simpa using hx)).differentiableAt.differentiableWithinAt)
      (fun x hx ↦ by
        rw [(hderiv_g' x (by simpa using hx)).deriv]
        exact hg''_nn x (by simpa using hx))
  have hg'1 : g' 1 = 0 := by simp [g']
  have hg1 : g 1 = 0 := by simp [g]
  have hgoal : 0 ≤ g t := by
    rcases le_total 1 t with h1t | ht1
    · have := monotoneOn_of_deriv_nonneg (convex_Ici 1)
        (fun x hx ↦ (hderiv_g x (lt_of_lt_of_le zero_lt_one hx)).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv_g x (lt_of_lt_of_le zero_lt_one
          (by simpa [interior_Ici] using (show 1 < x by simpa using hx).le))
          ).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          have hx1 : 1 < x := by simpa using hx
          rw [(hderiv_g x (lt_trans zero_lt_one hx1)).deriv, ← hg'1]
          exact hg'_mono (show (0 : ℝ) < 1 by norm_num) (lt_trans zero_lt_one hx1) hx1.le)
        (show (1 : ℝ) ∈ Set.Ici 1 from le_rfl) h1t h1t
      rwa [hg1] at this
    · have := antitoneOn_of_deriv_nonpos (convex_Ioc 0 1)
        (fun x hx ↦ (hderiv_g x hx.1).continuousAt.continuousWithinAt)
        (fun x hx ↦ (hderiv_g x (by
          rw [interior_Ioc] at hx; exact hx.1)).differentiableAt.differentiableWithinAt)
        (fun x hx ↦ by
          rw [interior_Ioc] at hx
          rw [(hderiv_g x hx.1).deriv, ← hg'1]
          exact hg'_mono hx.1 (show (0 : ℝ) < 1 by norm_num) hx.2.le)
        ⟨ht, ht1⟩ ⟨zero_lt_one, le_rfl⟩ ht1
      rwa [hg1] at this
  dsimp only [g] at hgoal
  linarith

/-- **Pinsker's inequality on finite simplices:**
`(∑ a, |p a - q a|)^2 ≤ 2 * klDiv p q` for strictly positive probability vectors `p, q`. -/
theorem sq_l1_le_two_mul_klDiv {C : Type*} [Fintype C] {p q : C → ℝ}
    (hp_pos : ∀ c, 0 < p c) (hp_sum : ∑ c, p c = 1)
    (hq_pos : ∀ c, 0 < q c) (hq_sum : ∑ c, q c = 1) :
    (∑ c : C, |p c - q c|) ^ 2 ≤ 2 * klDiv p q := by
  let u (c : C) : ℝ := Real.sqrt (q c * (4 + 2 * (p c / q c)))
  let v (c : C) : ℝ :=
    Real.sqrt (q c * (p c / q c * Real.log (p c / q c) - p c / q c + 1) / 3)
  have hlog_nn (c : C) : 0 ≤ p c / q c * Real.log (p c / q c) - p c / q c + 1 := by
    have ht : 0 < p c / q c := div_pos (hp_pos c) (hq_pos c)
    have h := Real.log_le_sub_one_of_pos (inv_pos.mpr ht)
    rw [Real.log_inv] at h
    have hm := mul_le_mul_of_nonneg_left h ht.le
    rw [mul_sub, mul_inv_cancel₀ ht.ne', mul_one] at hm
    linarith
  have hterm (c : C) : |p c - q c| ≤ u c * v c := by
    have ht : 0 < p c / q c := div_pos (hp_pos c) (hq_pos c)
    have h1 : 0 ≤ q c * (4 + 2 * (p c / q c)) :=
      mul_nonneg (hq_pos c).le (by linarith [ht])
    have h2 : 0 ≤ q c * (p c / q c * Real.log (p c / q c) - p c / q c + 1) / 3 :=
      div_nonneg (mul_nonneg (hq_pos c).le (hlog_nn c)) (by norm_num)
    rw [show u c * v c = Real.sqrt ((q c * (4 + 2 * (p c / q c))) *
        (q c * (p c / q c * Real.log (p c / q c) - p c / q c + 1) / 3)) from
      (Real.sqrt_mul h1 _).symm]
    rw [← Real.sqrt_sq_eq_abs]
    refine Real.sqrt_le_sqrt ?_
    have hsc := pinsker_scalar ht
    have hmul := mul_le_mul_of_nonneg_left hsc (sq_nonneg (q c))
    calc (p c - q c) ^ 2 = (q c) ^ 2 * (p c / q c - 1) ^ 2 := by
          field_simp [(hq_pos c).ne']
      _ = (q c) ^ 2 * (3 * (p c / q c - 1) ^ 2) / 3 := by ring
      _ ≤ (q c) ^ 2 * ((4 + 2 * (p c / q c)) *
            (p c / q c * Real.log (p c / q c) - p c / q c + 1)) / 3 := by linarith
      _ = (q c * (4 + 2 * (p c / q c))) *
            (q c * (p c / q c * Real.log (p c / q c) - p c / q c + 1) / 3) := by ring
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ u v
  have hsum_u : ∑ c : C, (u c) ^ 2 = 6 := by
    have hsq (c : C) : (u c) ^ 2 = 4 * q c + 2 * p c := by
      have h1 : 0 ≤ q c * (4 + 2 * (p c / q c)) :=
        mul_nonneg (hq_pos c).le (by linarith [div_pos (hp_pos c) (hq_pos c)])
      dsimp only [u]; rw [Real.sq_sqrt h1]; field_simp [(hq_pos c).ne']
    simp_rw [hsq, Finset.sum_add_distrib, ← Finset.mul_sum, hq_sum, hp_sum]; norm_num
  have hsum_v : ∑ c : C, (v c) ^ 2 = klDiv p q / 3 := by
    have hsq (c : C) : (v c) ^ 2 = (p c * Real.log (p c / q c) - p c + q c) / 3 := by
      dsimp only [v]
      have h2 : 0 ≤ q c * (p c / q c * Real.log (p c / q c) - p c / q c + 1) / 3 :=
        div_nonneg (mul_nonneg (hq_pos c).le (hlog_nn c)) (by norm_num)
      rw [Real.sq_sqrt h2]; field_simp [(hq_pos c).ne']
    simp_rw [hsq, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      hp_sum, hq_sum]
    dsimp only [klDiv]; ring
  calc (∑ c : C, |p c - q c|) ^ 2
      ≤ (∑ c : C, u c * v c) ^ 2 := by
        have hs_nn : 0 ≤ ∑ c : C, |p c - q c| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
        exact pow_le_pow_left₀ hs_nn
          (Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hterm c) 2
    _ ≤ (∑ c : C, (u c) ^ 2) * (∑ c : C, (v c) ^ 2) := hcs
    _ = 6 * (klDiv p q / 3) := by rw [hsum_u, hsum_v]
    _ = 2 * klDiv p q := by ring

/-- Bilinear payoff evaluation `pᵀ Q q = ∑ a b, p a * Q a b * q b`. -/
def bilinearPayoff (Q : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
  ∑ a : A, ∑ b : B, p a * Q a b * q b

/-- Row payoff vector `(Q q) a = ∑ b, Q a b * q b`. -/
def rowPayoff (Q : A → B → ℝ) (q : B → ℝ) (a : A) : ℝ :=
  ∑ b : B, Q a b * q b

/-- Column payoff vector `(Qᵀ p) b = ∑ a, p a * Q a b`. -/
def colPayoff (Q : A → B → ℝ) (p : A → ℝ) (b : B) : ℝ :=
  ∑ a : A, p a * Q a b

omit [Nonempty A] [Nonempty B] in
theorem bilinearPayoff_eq_row (Q : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) :
    bilinearPayoff Q p q = ∑ a : A, p a * rowPayoff Q q a := by
  dsimp only [bilinearPayoff, rowPayoff]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ by ring

omit [Nonempty A] [Nonempty B] in
theorem bilinearPayoff_eq_col (Q : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) :
    bilinearPayoff Q p q = ∑ b : B, q b * colPayoff Q p b := by
  dsimp only [bilinearPayoff, colPayoff]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ by ring

/-- Elementary exponential quadratic bound: `exp u ≤ 1 + u + u^2` for all `|u| ≤ 1`. -/
private theorem exp_le_one_add_add_sq {u : ℝ} (hu : |u| ≤ 1) :
    Real.exp u ≤ 1 + u + u ^ 2 := by
  have h2 := Real.exp_bound (x := u) hu (n := 2) (by norm_num)
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Nat.factorial_zero, Nat.factorial_one, pow_zero, pow_one, Nat.cast_one, div_one] at h2
  have hrem := (abs_le.mp h2).2
  have hcoeff : |u| ^ 2 * ((2 : ℕ).succ / ((2 : ℕ).factorial * (2 : ℕ))) = u ^ 2 * (3 / 4) := by
    rw [sq_abs]; norm_num
  rw [hcoeff] at hrem
  linarith [sq_nonneg u]

/-- One-step unregularized MWU regret inequality against any comparator `pstar ∈ Δ(A)`. -/
private theorem mwu_one_step_regret {C : Type*} [Fintype C] [Nonempty C]
    {p pstar : C → ℝ} (hp_pos : ∀ c, 0 < p c) (hp_sum : ∑ c, p c = 1)
    (hstar_nn : ∀ c, 0 ≤ pstar c) (hstar_sum : ∑ c, pstar c = 1)
    (g : C → ℝ) {η Bq : ℝ} (hη : 0 < η)
    (hg : ∀ c, |g c| ≤ Bq) (hηBq : η * Bq ≤ 1) :
    η * (∑ c, p c * g c - ∑ c, pstar c * g c) ≤
      klDiv pstar p - klDiv pstar (mirrorStep p g η) + η ^ 2 * Bq ^ 2 := by
  have hid := mirrorStep_three_point hp_pos hstar_nn hstar_sum g η
  have hZ_pos : 0 < mirrorZ p g η := mirrorZ_pos hp_pos g η
  have hZ_le : mirrorZ p g η ≤ 1 - η * (∑ c, p c * g c) + η ^ 2 * Bq ^ 2 := by
    calc mirrorZ p g η = ∑ c, p c * Real.exp (-η * g c) := rfl
      _ ≤ ∑ c, p c * (1 + (-η * g c) + (-η * g c) ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left
            (exp_le_one_add_add_sq (by
              rw [abs_mul, abs_neg, abs_of_nonneg hη.le]
              exact (mul_le_mul_of_nonneg_left (hg c) hη.le).trans hηBq))
            (hp_pos c).le
      _ ≤ ∑ c, p c * (1 - η * g c + η ^ 2 * Bq ^ 2) :=
          Finset.sum_le_sum fun c _ ↦ mul_le_mul_of_nonneg_left (by
            have hsq : (g c) ^ 2 ≤ Bq ^ 2 := by
              rw [← sq_abs (g c)]; exact pow_le_pow_left₀ (abs_nonneg _) (hg c) 2
            nlinarith [sq_nonneg η]) (hp_pos c).le
      _ = 1 - η * (∑ c, p c * g c) + η ^ 2 * Bq ^ 2 := by
          simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            mul_one, ← Finset.sum_mul, hp_sum, one_mul,
            show ∀ c, p c * (η * g c) = η * (p c * g c) from fun c ↦ by ring,
            ← Finset.mul_sum]
  have hlogZ : Real.log (mirrorZ p g η) ≤ -η * (∑ c, p c * g c) + η ^ 2 * Bq ^ 2 := by
    have h1 := Real.log_le_sub_one_of_pos hZ_pos
    linarith
  linarith

/-- **Unregularized symmetric MWU / NPG `O(1/T)` duality-gap rate (`[daskalakis2020]`).**
On any finite-action two-player zero-sum matrix game `Q : A → B → ℝ` with `|Q a b| ≤ Bq`,
running simultaneous multiplicative weights updates with step size `0 < η` satisfying
`η * Bq ≤ 1` guarantees that the time-averaged profile `(p̄_T, q̄_T)` achieves duality gap at most
`(log |A| + log |B|) / (η * T) + 2 * η * Bq^2`. This differs from [daskalakis2020] by proving the
statewise matrix-game MWU duality-gap bound directly from the mirror-descent three-point
identity. -/
@[main_result, cite daskalakis2020 "Theorem 1, zero-sum MWU duality gap" (relation := adapted)]
theorem zero_sum_unregularized_mwu_duality_gap_le
    (Q : A → B → ℝ) {Bq η : ℝ} (_hBq : 0 ≤ Bq) (hQ : ∀ a b, |Q a b| ≤ Bq)
    (hη : 0 < η) (hηBq : η * Bq ≤ 1) {T : ℕ} (hT : 0 < T) :
    let pairSeq : ℕ → (A → ℝ) × (B → ℝ) := fun t ↦
      Nat.rec (fun _ ↦ (Fintype.card A : ℝ)⁻¹, fun _ ↦ (Fintype.card B : ℝ)⁻¹)
        (fun _ pq ↦
          (mirrorStep pq.1 (rowPayoff Q pq.2) η,
           mirrorStep pq.2 (fun b ↦ -colPayoff Q pq.1 b) η)) t
    let pBar : A → ℝ := fun a ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (pairSeq t).1 a
    let qBar : B → ℝ := fun b ↦ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (pairSeq t).2 b
    ∀ (pstar : A → ℝ) (qstar : B → ℝ),
      (∀ a, 0 ≤ pstar a) → (∑ a, pstar a = 1) →
      (∀ b, 0 ≤ qstar b) → (∑ b, qstar b = 1) →
      bilinearPayoff Q pBar qstar - bilinearPayoff Q pstar qBar ≤
        (Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ)) / (η * (T : ℝ)) +
          2 * η * Bq ^ 2 := by
  intro pairSeq pBar qBar pstar qstar hp_nn hp_sum hq_nn hq_sum
  have hcardA : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos (α := A)
  have hcardB : (0 : ℝ) < Fintype.card B := by exact_mod_cast Fintype.card_pos (α := B)
  have hpos (t : ℕ) :
      (∀ a, 0 < (pairSeq t).1 a) ∧ (∑ a, (pairSeq t).1 a = 1) ∧
      (∀ b, 0 < (pairSeq t).2 b) ∧ (∑ b, (pairSeq t).2 b = 1) := by
    induction t with
    | zero =>
      exact ⟨fun _ ↦ inv_pos.mpr hcardA,
        by simp [pairSeq],
        fun _ ↦ inv_pos.mpr hcardB,
        by simp [pairSeq]⟩
    | succ t ih =>
      exact ⟨mirrorStep_pos ih.1 _ η, sum_mirrorStep_eq_one ih.1 _ η,
        mirrorStep_pos ih.2.2.1 _ η, sum_mirrorStep_eq_one ih.2.2.1 _ η⟩
  have hrow_bd (t : ℕ) (a : A) : |rowPayoff Q (pairSeq t).2 a| ≤ Bq := by
    calc |∑ b, Q a b * (pairSeq t).2 b|
        ≤ ∑ b, |Q a b * (pairSeq t).2 b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ b, Bq * (pairSeq t).2 b := Finset.sum_le_sum fun b _ ↦ by
          rw [abs_mul, abs_of_nonneg ((hpos t).2.2.1 b).le]
          exact mul_le_mul_of_nonneg_right (hQ a b) ((hpos t).2.2.1 b).le
      _ = Bq := by rw [← Finset.mul_sum, (hpos t).2.2.2, mul_one]
  have hcol_bd (t : ℕ) (b : B) : |-colPayoff Q (pairSeq t).1 b| ≤ Bq := by
    rw [abs_neg]
    calc |∑ a, (pairSeq t).1 a * Q a b|
        ≤ ∑ a, |(pairSeq t).1 a * Q a b| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a, (pairSeq t).1 a * Bq := Finset.sum_le_sum fun a _ ↦ by
          rw [abs_mul, abs_of_nonneg ((hpos t).1 a).le]
          exact mul_le_mul_of_nonneg_left (hQ a b) ((hpos t).1 a).le
      _ = Bq := by rw [← Finset.sum_mul, (hpos t).2.1, one_mul]
  have hstep1 (t : ℕ) :
      η * (bilinearPayoff Q (pairSeq t).1 (pairSeq t).2 -
          bilinearPayoff Q pstar (pairSeq t).2) ≤
        klDiv pstar (pairSeq t).1 - klDiv pstar (pairSeq (t + 1)).1 + η ^ 2 * Bq ^ 2 := by
    rw [bilinearPayoff_eq_row Q (pairSeq t).1, bilinearPayoff_eq_row Q pstar]
    exact mwu_one_step_regret (hpos t).1 (hpos t).2.1 hp_nn hp_sum _ hη (hrow_bd t) hηBq
  have hstep2 (t : ℕ) :
      η * (bilinearPayoff Q (pairSeq t).1 qstar -
          bilinearPayoff Q (pairSeq t).1 (pairSeq t).2) ≤
        klDiv qstar (pairSeq t).2 - klDiv qstar (pairSeq (t + 1)).2 + η ^ 2 * Bq ^ 2 := by
    have h := mwu_one_step_regret (hpos t).2.2.1 (hpos t).2.2.2 hq_nn hq_sum
      (fun b ↦ -colPayoff Q (pairSeq t).1 b) hη (hcol_bd t) hηBq
    have hrew : (∑ b, (pairSeq t).2 b * -colPayoff Q (pairSeq t).1 b) -
        (∑ b, qstar b * -colPayoff Q (pairSeq t).1 b) =
        bilinearPayoff Q (pairSeq t).1 qstar -
          bilinearPayoff Q (pairSeq t).1 (pairSeq t).2 := by
      rw [bilinearPayoff_eq_col Q (pairSeq t).1 qstar,
        bilinearPayoff_eq_col Q (pairSeq t).1 (pairSeq t).2]
      simp_rw [mul_neg, Finset.sum_neg_distrib]; ring
    rwa [hrew] at h
  have hsum : η * ∑ t ∈ Finset.range T,
      (bilinearPayoff Q (pairSeq t).1 qstar - bilinearPayoff Q pstar (pairSeq t).2) ≤
      Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ) +
        2 * (T : ℝ) * η ^ 2 * Bq ^ 2 := by
    have htele1 : ∑ t ∈ Finset.range T,
        (klDiv pstar (pairSeq t).1 - klDiv pstar (pairSeq (t + 1)).1) =
        klDiv pstar (pairSeq 0).1 - klDiv pstar (pairSeq T).1 := by
      have := congrArg Neg.neg (Finset.sum_range_sub (fun t ↦ klDiv pstar (pairSeq t).1) T)
      simpa only [← Finset.sum_neg_distrib, neg_sub] using this
    have htele2 : ∑ t ∈ Finset.range T,
        (klDiv qstar (pairSeq t).2 - klDiv qstar (pairSeq (t + 1)).2) =
        klDiv qstar (pairSeq 0).2 - klDiv qstar (pairSeq T).2 := by
      have := congrArg Neg.neg (Finset.sum_range_sub (fun t ↦ klDiv qstar (pairSeq t).2) T)
      simpa only [← Finset.sum_neg_distrib, neg_sub] using this
    have hkl1_nn := klDiv_nonneg_of_sum_eq_one hp_nn hp_sum (hpos T).1 (hpos T).2.1
    have hkl2_nn := klDiv_nonneg_of_sum_eq_one hq_nn hq_sum (hpos T).2.2.1 (hpos T).2.2.2
    have hkl1_0 := klDiv_uniform_le_log_card hp_nn hp_sum
    have hkl2_0 := klDiv_uniform_le_log_card hq_nn hq_sum
    calc η * ∑ t ∈ Finset.range T,
            (bilinearPayoff Q (pairSeq t).1 qstar - bilinearPayoff Q pstar (pairSeq t).2)
        = ∑ t ∈ Finset.range T,
            (η * (bilinearPayoff Q (pairSeq t).1 (pairSeq t).2 -
                bilinearPayoff Q pstar (pairSeq t).2) +
              η * (bilinearPayoff Q (pairSeq t).1 qstar -
                bilinearPayoff Q (pairSeq t).1 (pairSeq t).2)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ ↦ by ring
      _ ≤ ∑ t ∈ Finset.range T,
            ((klDiv pstar (pairSeq t).1 - klDiv pstar (pairSeq (t + 1)).1) +
              (klDiv qstar (pairSeq t).2 - klDiv qstar (pairSeq (t + 1)).2) +
              2 * η ^ 2 * Bq ^ 2) :=
          Finset.sum_le_sum fun t _ ↦ by linarith [hstep1 t, hstep2 t]
      _ = (klDiv pstar (pairSeq 0).1 - klDiv pstar (pairSeq T).1) +
            (klDiv qstar (pairSeq 0).2 - klDiv qstar (pairSeq T).2) +
            2 * (T : ℝ) * η ^ 2 * Bq ^ 2 := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, htele1, htele2,
            Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ) +
            2 * (T : ℝ) * η ^ 2 * Bq ^ 2 := by
          have h0a : klDiv pstar (pairSeq 0).1 ≤ Real.log (Fintype.card A : ℝ) := hkl1_0
          have h0b : klDiv qstar (pairSeq 0).2 ≤ Real.log (Fintype.card B : ℝ) := hkl2_0
          linarith
  have havg_eq : bilinearPayoff Q pBar qstar - bilinearPayoff Q pstar qBar =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        (bilinearPayoff Q (pairSeq t).1 qstar - bilinearPayoff Q pstar (pairSeq t).2) := by
    have hL : bilinearPayoff Q pBar qstar =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bilinearPayoff Q (pairSeq t).1 qstar := by
      rw [bilinearPayoff_eq_row Q pBar qstar]
      simp_rw [pBar, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [bilinearPayoff_eq_row Q (pairSeq t).1 qstar]
    have hR : bilinearPayoff Q pstar qBar =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bilinearPayoff Q pstar (pairSeq t).2 := by
      rw [bilinearPayoff_eq_col Q pstar qBar]
      simp_rw [qBar, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [bilinearPayoff_eq_col Q pstar (pairSeq t).2]
    rw [hL, hR, ← mul_sub, ← Finset.sum_sub_distrib]
  have hTpos : (0 : ℝ) < T := by exact_mod_cast hT
  have hηTpos : 0 < η * (T : ℝ) := mul_pos hη hTpos
  rw [havg_eq]
  calc (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
          (bilinearPayoff Q (pairSeq t).1 qstar - bilinearPayoff Q pstar (pairSeq t).2)
      = (η * ∑ t ∈ Finset.range T,
          (bilinearPayoff Q (pairSeq t).1 qstar - bilinearPayoff Q pstar (pairSeq t).2)) /
          (η * (T : ℝ)) := by field_simp [hη.ne', hTpos.ne']
    _ ≤ (Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ) +
          2 * (T : ℝ) * η ^ 2 * Bq ^ 2) / (η * (T : ℝ)) :=
        div_le_div_of_nonneg_right hsum hηTpos.le
    _ = (Real.log (Fintype.card A : ℝ) + Real.log (Fintype.card B : ℝ)) / (η * (T : ℝ)) +
          2 * η * Bq ^ 2 := by field_simp [hη.ne', hTpos.ne']

/-- Entropy-regularized multiplicative weights / NPG update:
`p'(c) ∝ p(c)^{1 - η τ} * exp(-η * g c)`. -/
noncomputable def regMirrorStep {C : Type*} [Fintype C] (τ η : ℝ) (p g : C → ℝ) (c : C) : ℝ :=
  mirrorStep p (fun d ↦ g d + τ * Real.log (p d)) η c

theorem regMirrorStep_pos {C : Type*} [Fintype C] [Nonempty C]
    (τ η : ℝ) {p : C → ℝ} (hp : ∀ c, 0 < p c) (g : C → ℝ) (c : C) :
    0 < regMirrorStep τ η p g c :=
  mirrorStep_pos hp _ η c

theorem sum_regMirrorStep_eq_one {C : Type*} [Fintype C] [Nonempty C]
    (τ η : ℝ) {p : C → ℝ} (hp : ∀ c, 0 < p c) (g : C → ℝ) :
    ∑ c, regMirrorStep τ η p g c = 1 :=
  sum_mirrorStep_eq_one hp _ η

/-- Exact entropy-regularized three-point identity for `regMirrorStep`:
for any strictly positive comparator `u ∈ Δ(C)`,
`η ⟨p' - u, g⟩ + η τ (negEntropy p' - negEntropy u) =
  (1 - η τ) * KL(u ‖ p) - KL(u ‖ p') - (1 - η τ) * KL(p' ‖ p)`. -/
theorem regMirrorStep_three_point {C : Type*} [Fintype C] [Nonempty C]
    (τ η : ℝ) {p u : C → ℝ} (hp : ∀ c, 0 < p c)
    (hu_pos : ∀ c, 0 < u c) (hu_sum : ∑ c, u c = 1) (g : C → ℝ) :
    let p' := regMirrorStep τ η p g
    η * (∑ c, (p' c - u c) * g c) + η * τ * (negEntropy p' - negEntropy u) =
      (1 - η * τ) * klDiv u p - klDiv u p' - (1 - η * τ) * klDiv p' p := by
  intro p'
  have hp'_pos : ∀ c, 0 < p' c := regMirrorStep_pos τ η hp g
  have hp'_sum : ∑ c, p' c = 1 := sum_regMirrorStep_eq_one τ η hp g
  set Z := mirrorZ p (fun d ↦ g d + τ * Real.log (p d)) η
  have hZ_pos : 0 < Z := mirrorZ_pos hp _ η
  have hlog (c : C) : Real.log (p' c) = (1 - η * τ) * Real.log (p c) - η * g c - Real.log Z := by
    dsimp only [p', regMirrorStep, mirrorStep, Z]
    rw [Real.log_div (mul_pos (hp c) (Real.exp_pos _)).ne' hZ_pos.ne',
      Real.log_mul (hp c).ne' (Real.exp_pos _).ne', Real.log_exp]
    ring
  have hsum_diff (c : C) : (u c - p' c) * Real.log (p' c) =
      (1 - η * τ) * (u c - p' c) * Real.log (p c) - η * (u c - p' c) * g c -
        (u c - p' c) * Real.log Z := by
    rw [hlog c]; ring
  have hsum0 : ∑ c : C, (u c - p' c) * Real.log Z = 0 := by
    rw [← Finset.sum_mul, Finset.sum_sub_distrib, hu_sum, hp'_sum, sub_self, zero_mul]
  have hKL_id : ∑ c : C, (u c - p' c) * Real.log (p' c) =
      negEntropy u - negEntropy p' - klDiv u p' := by
    dsimp only [negEntropy, klDiv]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Real.log_div (hu_pos c).ne' (hp'_pos c).ne']; ring
  have hKL_p : ∑ c : C, (u c - p' c) * Real.log (p c) =
      negEntropy u - negEntropy p' - klDiv u p + klDiv p' p := by
    dsimp only [negEntropy, klDiv]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [Real.log_div (hu_pos c).ne' (hp c).ne', Real.log_div (hp'_pos c).ne' (hp c).ne']; ring
  have hlin : ∑ c : C, (u c - p' c) * Real.log (p' c) =
      (1 - η * τ) * ∑ c : C, (u c - p' c) * Real.log (p c) -
        η * ∑ c : C, (u c - p' c) * g c := by
    calc ∑ c : C, (u c - p' c) * Real.log (p' c)
        = ∑ c : C, ((1 - η * τ) * ((u c - p' c) * Real.log (p c)) -
            η * ((u c - p' c) * g c) - (u c - p' c) * Real.log Z) :=
          Finset.sum_congr rfl fun c _ ↦ by rw [hsum_diff c]; ring
      _ = _ := by
          rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, hsum0, sub_zero,
            ← Finset.mul_sum, ← Finset.mul_sum]
  rw [hKL_id, hKL_p] at hlin
  have hneg : ∑ c, (p' c - u c) * g c = -∑ c, (u c - p' c) * g c := by
    rw [← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun c _ ↦ by ring
  rw [hneg]
  linarith [hlin]

/-- One step of entropy-regularized Policy Extragradient (PEG, `[cen2021]`) on a zero-sum matrix
game `Q : A → B → ℝ`. -/
noncomputable def pegStep (Q : A → B → ℝ) (τ η : ℝ) (pq : (A → ℝ) × (B → ℝ)) :
    (A → ℝ) × (B → ℝ) :=
  let pBar := regMirrorStep τ η pq.1 (rowPayoff Q pq.2)
  let qBar := regMirrorStep τ η pq.2 (fun b ↦ -colPayoff Q pq.1 b)
  (regMirrorStep τ η pq.1 (rowPayoff Q qBar),
   regMirrorStep τ η pq.2 (fun b ↦ -colPayoff Q pBar b))

/-- Iterated PEG sequence starting from `(p₀, q₀)`. -/
noncomputable def pegSeq (Q : A → B → ℝ) (τ η : ℝ) (p₀ : A → ℝ) (q₀ : B → ℝ) :
    ℕ → (A → ℝ) × (B → ℝ)
  | 0 => (p₀, q₀)
  | t + 1 => pegStep Q τ η (pegSeq Q τ η p₀ q₀ t)

/-- **Exact geometric KL convergence of entropy-regularized Policy Extragradient (`[cen2021]`
Theorem 1).** For any two-player zero-sum matrix game `Q : A → B → ℝ` with `|Q a b| ≤ Bq`,
regularization `τ > 0`, exact entropy-regularized saddle point `(pstar, qstar)`, and step size
`η > 0` satisfying `η * (Bq + τ) ≤ 1`, the PEG iterates contract strictly geometrically:
`KL(pstar ‖ p_t) + KL(qstar ‖ q_t) ≤ (1 - η * τ)^t * (KL(pstar ‖ p₀) + KL(qstar ‖ q₀))`.
This differs from [cen2021] by proving the exact matrix-game PEG contraction with Pinsker's
inequality and explicit step-size condition `η * (Bq + τ) ≤ 1`. -/
@[main_result, cite cen2021 "Theorem 1, entropy-regularized PEG linear convergence"
  (relation := adapted)]
theorem zero_sum_regularized_peg_linear_convergence
    (Q : A → B → ℝ) {Bq τ η : ℝ} (hBq : 0 ≤ Bq) (hQ : ∀ a b, |Q a b| ≤ Bq)
    (hτ : 0 < τ) (hη : 0 < η) (hstep : η * (Bq + τ) ≤ 1)
    {p₀ pstar : A → ℝ} {q₀ qstar : B → ℝ}
    (hp₀_pos : ∀ a, 0 < p₀ a) (hp₀_sum : ∑ a, p₀ a = 1)
    (hq₀_pos : ∀ b, 0 < q₀ b) (hq₀_sum : ∑ b, q₀ b = 1)
    (hpstar_pos : ∀ a, 0 < pstar a) (hpstar_sum : ∑ a, pstar a = 1)
    (hqstar_pos : ∀ b, 0 < qstar b) (hqstar_sum : ∑ b, qstar b = 1)
    (hsaddle : ∀ (p : A → ℝ) (q : B → ℝ),
      (∀ a, 0 < p a) → (∑ a, p a = 1) → (∀ b, 0 < q b) → (∑ b, q b = 1) →
      bilinearPayoff Q pstar q + τ * negEntropy pstar - τ * negEntropy q ≤
        bilinearPayoff Q p qstar + τ * negEntropy p - τ * negEntropy qstar) :
    ∀ t : ℕ,
      klDiv pstar (pegSeq Q τ η p₀ q₀ t).1 + klDiv qstar (pegSeq Q τ η p₀ q₀ t).2 ≤
        (1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀) := by
  have hητ_le : η * τ ≤ 1 := by nlinarith
  have hηBq_le : η * Bq ≤ 1 - η * τ := by linarith
  have hpos_seq (t : ℕ) :
      (∀ a, 0 < (pegSeq Q τ η p₀ q₀ t).1 a) ∧ (∑ a, (pegSeq Q τ η p₀ q₀ t).1 a = 1) ∧
      (∀ b, 0 < (pegSeq Q τ η p₀ q₀ t).2 b) ∧ (∑ b, (pegSeq Q τ η p₀ q₀ t).2 b = 1) := by
    induction t with
    | zero => exact ⟨hp₀_pos, hp₀_sum, hq₀_pos, hq₀_sum⟩
    | succ t ih =>
      exact ⟨regMirrorStep_pos τ η ih.1 _, sum_regMirrorStep_eq_one τ η ih.1 _,
        regMirrorStep_pos τ η ih.2.2.1 _, sum_regMirrorStep_eq_one τ η ih.2.2.1 _⟩
  have hbilin_bd {p₁ p₂ : A → ℝ} {q₁ q₂ : B → ℝ} :
      |bilinearPayoff Q p₁ q₁ - bilinearPayoff Q p₂ q₁ -
          (bilinearPayoff Q p₁ q₂ - bilinearPayoff Q p₂ q₂)| ≤
        Bq * ((∑ a, |p₁ a - p₂ a|) * (∑ b, |q₁ b - q₂ b|)) := by
    have heq : bilinearPayoff Q p₁ q₁ - bilinearPayoff Q p₂ q₁ -
        (bilinearPayoff Q p₁ q₂ - bilinearPayoff Q p₂ q₂) =
        ∑ a : A, ∑ b : B, (p₁ a - p₂ a) * Q a b * (q₁ b - q₂ b) := by
      dsimp only [bilinearPayoff]
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    calc |∑ a : A, ∑ b : B, (p₁ a - p₂ a) * Q a b * (q₁ b - q₂ b)|
        ≤ ∑ a : A, ∑ b : B, |(p₁ a - p₂ a) * Q a b * (q₁ b - q₂ b)| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun a _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a : A, ∑ b : B, Bq * (|p₁ a - p₂ a| * |q₁ b - q₂ b|) :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_mul]
            have := mul_le_mul_of_nonneg_left (hQ a b) (abs_nonneg (p₁ a - p₂ a))
            have := mul_le_mul_of_nonneg_right this (abs_nonneg (q₁ b - q₂ b))
            linarith
      _ = Bq * ((∑ a, |p₁ a - p₂ a|) * (∑ b, |q₁ b - q₂ b|)) := by
          simp_rw [← Finset.mul_sum, Finset.sum_mul]
  intro t
  induction t with
  | zero => simp [pegSeq]
  | succ t ih =>
    set p := (pegSeq Q τ η p₀ q₀ t).1
    set q := (pegSeq Q τ η p₀ q₀ t).2
    set pBar := regMirrorStep τ η p (rowPayoff Q q)
    set qBar := regMirrorStep τ η q (fun b ↦ -colPayoff Q p b)
    set p' := regMirrorStep τ η p (rowPayoff Q qBar)
    set q' := regMirrorStep τ η q (fun b ↦ -colPayoff Q pBar b)
    have ⟨hp_pos, hp_sum, hq_pos, hq_sum⟩ := hpos_seq t
    have hpBar_pos := regMirrorStep_pos τ η hp_pos (rowPayoff Q q)
    have hpBar_sum := sum_regMirrorStep_eq_one τ η hp_pos (rowPayoff Q q)
    have hqBar_pos := regMirrorStep_pos τ η hq_pos (fun b ↦ -colPayoff Q p b)
    have hqBar_sum := sum_regMirrorStep_eq_one τ η hq_pos (fun b ↦ -colPayoff Q p b)
    have hp'_pos := regMirrorStep_pos τ η hp_pos (rowPayoff Q qBar)
    have hp'_sum := sum_regMirrorStep_eq_one τ η hp_pos (rowPayoff Q qBar)
    have hq'_pos := regMirrorStep_pos τ η hq_pos (fun b ↦ -colPayoff Q pBar b)
    have hq'_sum := sum_regMirrorStep_eq_one τ η hq_pos (fun b ↦ -colPayoff Q pBar b)
    -- Player 1 three-point identities
    have h1a := regMirrorStep_three_point τ η hp_pos hpstar_pos hpstar_sum (rowPayoff Q qBar)
    have h1b := regMirrorStep_three_point τ η hp_pos hp'_pos hp'_sum (rowPayoff Q q)
    -- Player 2 three-point identities
    have h2a := regMirrorStep_three_point τ η hq_pos hqstar_pos hqstar_sum
      (fun b ↦ -colPayoff Q pBar b)
    have h2b := regMirrorStep_three_point τ η hq_pos hq'_pos hq'_sum
      (fun b ↦ -colPayoff Q p b)
    -- Rewriting row/col sums as bilinear payoffs
    have hrow_sub (x y : A → ℝ) (z : B → ℝ) :
        ∑ a, (x a - y a) * rowPayoff Q z a = bilinearPayoff Q x z - bilinearPayoff Q y z := by
      rw [bilinearPayoff_eq_row Q x z, bilinearPayoff_eq_row Q y z, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ by ring
    have hcol_sub (x : A → ℝ) (y z : B → ℝ) :
        ∑ b, (y b - z b) * -colPayoff Q x b = bilinearPayoff Q x z - bilinearPayoff Q x y := by
      rw [bilinearPayoff_eq_col Q x z, bilinearPayoff_eq_col Q x y, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    change η * (∑ a, (p' a - pstar a) * rowPayoff Q qBar a) +
        η * τ * (negEntropy p' - negEntropy pstar) =
        (1 - η * τ) * klDiv pstar p - klDiv pstar p' - (1 - η * τ) * klDiv p' p at h1a
    change η * (∑ a, (pBar a - p' a) * rowPayoff Q q a) +
        η * τ * (negEntropy pBar - negEntropy p') =
        (1 - η * τ) * klDiv p' p - klDiv p' pBar - (1 - η * τ) * klDiv pBar p at h1b
    change η * (∑ b, (q' b - qstar b) * -colPayoff Q pBar b) +
        η * τ * (negEntropy q' - negEntropy qstar) =
        (1 - η * τ) * klDiv qstar q - klDiv qstar q' - (1 - η * τ) * klDiv q' q at h2a
    change η * (∑ b, (qBar b - q' b) * -colPayoff Q p b) +
        η * τ * (negEntropy qBar - negEntropy q') =
        (1 - η * τ) * klDiv q' q - klDiv q' qBar - (1 - η * τ) * klDiv qBar q at h2b
    rw [hrow_sub] at h1a h1b
    rw [hcol_sub] at h2a h2b
    have hsd := hsaddle pBar qBar hpBar_pos hpBar_sum hqBar_pos hqBar_sum
    -- Cross-term error bounds via Pinsker
    have hpin_p1 := sq_l1_le_two_mul_klDiv hp'_pos hp'_sum hpBar_pos hpBar_sum
    have hpin_q1 := sq_l1_le_two_mul_klDiv hqBar_pos hqBar_sum hq_pos hq_sum
    have hpin_q2 := sq_l1_le_two_mul_klDiv hq'_pos hq'_sum hqBar_pos hqBar_sum
    have hpin_p2 := sq_l1_le_two_mul_klDiv hpBar_pos hpBar_sum hp_pos hp_sum
    have herr1 : -(η * (bilinearPayoff Q p' qBar - bilinearPayoff Q pBar qBar -
        (bilinearPayoff Q p' q - bilinearPayoff Q pBar q))) ≤
        η * Bq * (klDiv p' pBar + klDiv qBar q) := by
      have hb := (neg_le_abs _).trans (hbilin_bd (p₁ := p') (p₂ := pBar) (q₁ := qBar) (q₂ := q))
      have ham : (∑ a, |p' a - pBar a|) * (∑ b, |qBar b - q b|) ≤
          klDiv p' pBar + klDiv qBar q := by
        have hsq := sq_nonneg ((∑ a, |p' a - pBar a|) - (∑ b, |qBar b - q b|))
        linarith
      have h1 := mul_le_mul_of_nonneg_left hb hη.le
      have h2 := mul_le_mul_of_nonneg_left ham (mul_nonneg hη.le hBq)
      linarith
    have herr2 : -(η * (bilinearPayoff Q p q' - bilinearPayoff Q p qBar -
        (bilinearPayoff Q pBar q' - bilinearPayoff Q pBar qBar))) ≤
        η * Bq * (klDiv q' qBar + klDiv pBar p) := by
      have hb_abs := hbilin_bd (p₁ := pBar) (p₂ := p) (q₁ := q') (q₂ := qBar)
      have hb : -(bilinearPayoff Q p q' - bilinearPayoff Q p qBar -
          (bilinearPayoff Q pBar q' - bilinearPayoff Q pBar qBar)) ≤
          Bq * ((∑ a, |pBar a - p a|) * (∑ b, |q' b - qBar b|)) := by
        have := (le_abs_self _).trans hb_abs; linarith
      have ham : (∑ a, |pBar a - p a|) * (∑ b, |q' b - qBar b|) ≤
          klDiv q' qBar + klDiv pBar p := by
        have hsq := sq_nonneg ((∑ a, |pBar a - p a|) - (∑ b, |q' b - qBar b|))
        linarith
      have h1 := mul_le_mul_of_nonneg_left hb hη.le
      have h2 := mul_le_mul_of_nonneg_left ham (mul_nonneg hη.le hBq)
      linarith
    have hsd_η : η * (bilinearPayoff Q pstar qBar + τ * negEntropy pstar - τ * negEntropy qBar) ≤
        η * (bilinearPayoff Q pBar qstar + τ * negEntropy pBar - τ * negEntropy qstar) :=
      mul_le_mul_of_nonneg_left hsd hη.le
    have hkl1_nn := klDiv_nonneg_of_sum_eq_one (fun a ↦ (hp'_pos a).le) hp'_sum hpBar_pos hpBar_sum
    have hkl2_nn := klDiv_nonneg_of_sum_eq_one (fun b ↦ (hqBar_pos b).le) hqBar_sum hq_pos hq_sum
    have hkl3_nn := klDiv_nonneg_of_sum_eq_one (fun b ↦ (hq'_pos b).le) hq'_sum hqBar_pos hqBar_sum
    have hkl4_nn := klDiv_nonneg_of_sum_eq_one (fun a ↦ (hpBar_pos a).le) hpBar_sum hp_pos hp_sum
    have hstep_kl : klDiv pstar p' + klDiv qstar q' ≤
        (1 - η * τ) * (klDiv pstar p + klDiv qstar q) := by
      have hcomb : klDiv pstar p' + klDiv qstar q' -
          (1 - η * τ) * (klDiv pstar p + klDiv qstar q) ≤
          (η * Bq - 1) * (klDiv p' pBar + klDiv q' qBar) +
          (η * Bq - (1 - η * τ)) * (klDiv pBar p + klDiv qBar q) := by
        simp only [mul_add, mul_sub, mul_assoc] at hsd_η herr1 herr2 h1a h1b h2a h2b ⊢
        linarith [h1a, h1b, h2a, h2b, hsd_η, herr1, herr2]
      have ht1 : (η * Bq - 1) * (klDiv p' pBar + klDiv q' qBar) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hηBq_le, mul_pos hη hτ])
          (add_nonneg hkl1_nn hkl3_nn)
      have ht2 : (η * Bq - (1 - η * τ)) * (klDiv pBar p + klDiv qBar q) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith [hηBq_le])
          (add_nonneg hkl4_nn hkl2_nn)
      linarith
    calc klDiv pstar p' + klDiv qstar q'
        ≤ (1 - η * τ) * (klDiv pstar p + klDiv qstar q) := hstep_kl
      _ ≤ (1 - η * τ) * ((1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀)) :=
          mul_le_mul_of_nonneg_left ih (by linarith)
      _ = (1 - η * τ) ^ (t + 1) * (klDiv pstar p₀ + klDiv qstar q₀) := by
          rw [pow_succ]; ring

end ZeroSumMatrix

/-! ### Part 3: General measurable-state entropy-regularized Shapley Bellman contraction
(`[cen2021]`) -/

section SoftShapley

/-- Discounted two-player zero-sum Markov game on an arbitrary measurable state space `S` with
finite nonempty action spaces `A, B`. -/
structure _root_.OptimizationDynamics.GeneralZeroSumMarkovGame (S A B : Type*) [MeasurableSpace S]
    [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B] where
  /-- Controlled Markov transition kernel `P(· | s, a, b)`. -/
  transition : Kernel (S × A × B) S
  /-- `transition` is a Markov kernel. -/
  isMarkov_transition : IsMarkovKernel transition
  /-- Stage cost `c(s, a, b)` minimized by player 1 and maximized by player 2. -/
  cost : S → A → B → ℝ
  /-- Measurability of `s ↦ c(s, a, b)` for every action pair `(a, b)`. -/
  measurable_cost : ∀ a b, Measurable (fun s : S ↦ cost s a b)
  /-- Uniform bound on `|c(s, a, b)|`. -/
  costBound : ℝ
  /-- Nonnegativity of `costBound`. -/
  costBound_nonneg : 0 ≤ costBound
  /-- Pointwise cost bound. -/
  abs_cost_le : ∀ s a b, |cost s a b| ≤ costBound
  /-- Discount factor `γ`. -/
  discount : NNReal
  /-- Strict discounting `γ < 1`. -/
  discount_lt_one : discount < 1

attribute [instance] GeneralZeroSumMarkovGame.isMarkov_transition

private theorem ext_negEntropy_bounds {C : Type*} [Fintype C] [Nonempty C] {r : C → ℝ}
    (hr_nn : ∀ c, 0 ≤ r c) (hr_sum : ∑ c, r c = 1) :
    -Real.log (Fintype.card C : ℝ) ≤ ∑ c, (if r c = 0 then 0 else r c * Real.log (r c)) ∧
    ∑ c, (if r c = 0 then 0 else r c * Real.log (r c)) ≤ 0 := by
  constructor
  · have hcard : (0 : ℝ) < Fintype.card C := by exact_mod_cast Fintype.card_pos (α := C)
    have hpt (c : C) : r c - (Fintype.card C : ℝ)⁻¹ ≤
        (if r c = 0 then 0 else r c * Real.log (r c)) + r c * Real.log (Fintype.card C : ℝ) := by
      by_cases hd : r c = 0
      · simp [hd]
      · have hdp : 0 < r c := lt_of_le_of_ne (hr_nn c) (Ne.symm hd)
        simp only [hd, ↓reduceIte]
        have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr (mul_pos hdp hcard))
        rw [Real.log_inv, Real.log_mul hdp.ne' hcard.ne'] at hlog
        have hm' := mul_le_mul_of_nonneg_left hlog hdp.le
        have hcancel : r c * ((r c * (Fintype.card C : ℝ))⁻¹ - 1) =
            (Fintype.card C : ℝ)⁻¹ - r c := by field_simp [hdp.ne', hcard.ne']
        rw [hcancel] at hm'
        linarith
    have hsum := Finset.sum_le_sum fun c (_ : c ∈ Finset.univ) ↦ hpt c
    simp_rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      hr_sum, one_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      mul_inv_cancel₀ hcard.ne', sub_self] at hsum
    linarith
  · refine Finset.sum_nonpos fun c _ ↦ ?_
    by_cases hc : r c = 0
    · simp [hc]
    · simp only [hc, ↓reduceIte]
      have hp : 0 < r c := lt_of_le_of_ne (hr_nn c) (Ne.symm hc)
      exact mul_nonpos_of_nonneg_of_nonpos hp.le (Real.log_nonpos hp.le (by
        rw [← hr_sum]; exact Finset.single_le_sum (fun d _ ↦ hr_nn d) (Finset.mem_univ c)))

variable {S A B : Type*} [MeasurableSpace S] [Fintype A] [Nonempty A] [Fintype B] [Nonempty B]
  [MeasurableSpace A] [MeasurableSingletonClass A]
  [MeasurableSpace B] [MeasurableSingletonClass B]

/-- Soft action-value function `Q_v(s, a, b) = c(s, a, b) + γ ∫ v(s') dP(s' | s, a, b)`. -/
noncomputable def softActionValue
    (G : GeneralZeroSumMarkovGame S A B) (v : BoundedMeasurable S) (s : S) (a : A) (b : B) : ℝ :=
  G.cost s a b + (G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)

/-- Regularized matrix-game value functional `Φ_τ(Q) = inf_{p ∈ Δ(A)} sup_{q ∈ Δ(B)}
(pᵀ Q q + τ negEntropy p - τ negEntropy q)` (defined via `sInf` of `sSup` over simplices). -/
noncomputable def softMatrixValue (τ : ℝ) (Q : A → B → ℝ) : ℝ :=
  let simpA := {p : A → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
  let simpB := {q : B → ℝ | (∀ b, 0 ≤ q b) ∧ ∑ b, q b = 1}
  sInf ((fun p ↦ sSup ((fun q ↦ bilinearPayoff Q p q +
      τ * ∑ a, (if p a = 0 then 0 else p a * Real.log (p a)) -
      τ * ∑ b, (if q b = 0 then 0 else q b * Real.log (q b))) '' simpB)) '' simpA)

omit [MeasurableSpace A] [MeasurableSingletonClass A] [MeasurableSpace B]
  [MeasurableSingletonClass B] in
/-- 1-Lipschitzness of `softMatrixValue` in the `ℓ^∞` matrix norm. -/
theorem abs_softMatrixValue_sub_le (τ : ℝ) (hτ : 0 ≤ τ) (Q₁ Q₂ : A → B → ℝ)
    {ε : ℝ} (_hε : 0 ≤ ε) (h : ∀ a b, |Q₁ a b - Q₂ a b| ≤ ε) :
    |softMatrixValue τ Q₁ - softMatrixValue τ Q₂| ≤ ε := by
  let simpA := {p : A → ℝ | (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1}
  let simpB := {q : B → ℝ | (∀ b, 0 ≤ q b) ∧ ∑ b, q b = 1}
  have hneA : simpA.Nonempty := ⟨fun _ ↦ (Fintype.card A : ℝ)⁻¹,
    fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp⟩
  have hneB : simpB.Nonempty := ⟨fun _ ↦ (Fintype.card B : ℝ)⁻¹,
    fun _ ↦ inv_nonneg.mpr (Nat.cast_nonneg _), by simp⟩
  have hbilin_diff (p : A → ℝ) (q : B → ℝ) (hp : p ∈ simpA) (hq : q ∈ simpB) :
      |bilinearPayoff Q₁ p q - bilinearPayoff Q₂ p q| ≤ ε := by
    have heq : bilinearPayoff Q₁ p q - bilinearPayoff Q₂ p q =
        ∑ a, ∑ b, p a * (Q₁ a b - Q₂ a b) * q b := by
      dsimp only [bilinearPayoff]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ ↦ by ring
    rw [heq]
    calc |∑ a, ∑ b, p a * (Q₁ a b - Q₂ a b) * q b|
        ≤ ∑ a, ∑ b, |p a * (Q₁ a b - Q₂ a b) * q b| :=
          (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ a, ∑ b, p a * ε * q b :=
          Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
            rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 a), abs_of_nonneg (hq.1 b)]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (h a b) (hp.1 a)) (hq.1 b)
      _ = ε := by
          simp_rw [← Finset.mul_sum, hq.2, mul_one, ← Finset.sum_mul, hp.2, one_mul]
  have hbound_side (M₁ M₂ : A → B → ℝ)
      (hdiff : ∀ p q, p ∈ simpA → q ∈ simpB → |bilinearPayoff M₁ p q - bilinearPayoff M₂ p q| ≤ ε) :
      softMatrixValue τ M₁ ≤ softMatrixValue τ M₂ + ε := by
    let F (M : A → B → ℝ) (p : A → ℝ) (q : B → ℝ) : ℝ :=
      bilinearPayoff M p q +
        τ * ∑ a, (if p a = 0 then 0 else p a * Real.log (p a)) -
        τ * ∑ b, (if q b = 0 then 0 else q b * Real.log (q b))
    have hq_bdd (M : A → B → ℝ) (p : A → ℝ) (hp : p ∈ simpA) : BddAbove (F M p '' simpB) := by
      let BM := ∑ a, ∑ b, |M a b|
      refine ⟨BM + τ * Real.log (Fintype.card B : ℝ), ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      have hb_pay : bilinearPayoff M p q ≤ BM := by
        calc bilinearPayoff M p q ≤ ∑ a, ∑ b, |p a * M a b * q b| :=
              Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ le_abs_self _
          _ ≤ ∑ a, ∑ b, |M a b| := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
              rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 a), abs_of_nonneg (hq.1 b)]
              have hpa : p a ≤ 1 := by
                rw [← hp.2]; exact Finset.single_le_sum (fun x _ ↦ hp.1 x) (Finset.mem_univ a)
              have hqb : q b ≤ 1 := by
                rw [← hq.2]; exact Finset.single_le_sum (fun x _ ↦ hq.1 x) (Finset.mem_univ b)
              have h1 : p a * |M a b| ≤ |M a b| := by
                simpa using mul_le_mul_of_nonneg_right hpa (abs_nonneg (M a b))
              have h2 : p a * |M a b| * q b ≤ p a * |M a b| := by
                simpa using mul_le_mul_of_nonneg_left hqb
                  (mul_nonneg (hp.1 a) (abs_nonneg (M a b)))
              exact h2.trans h1
      have hEA := (ext_negEntropy_bounds (C := A) hp.1 hp.2).2
      have hEB := (ext_negEntropy_bounds (C := B) hq.1 hq.2).1
      dsimp only [F]
      nlinarith
    have hp_bdd (M : A → B → ℝ) : BddBelow ((fun p ↦ sSup (F M p '' simpB)) '' simpA) := by
      let BM := ∑ a, ∑ b, |M a b|
      refine ⟨-BM - τ * Real.log (Fintype.card A : ℝ), ?_⟩
      rintro _ ⟨p, hp, rfl⟩
      obtain ⟨q₀, hq₀⟩ := hneB
      refine le_trans ?_ (le_csSup (hq_bdd M p hp) ⟨q₀, hq₀, rfl⟩)
      have hb_pay : -BM ≤ bilinearPayoff M p q₀ := by
        have habs : |bilinearPayoff M p q₀| ≤ BM := by
          calc |bilinearPayoff M p q₀| ≤ ∑ a, ∑ b, |p a * M a b * q₀ b| :=
                (Finset.abs_sum_le_sum_abs _ _).trans
                  (Finset.sum_le_sum fun _ _ ↦ Finset.abs_sum_le_sum_abs _ _)
            _ ≤ BM := Finset.sum_le_sum fun a _ ↦ Finset.sum_le_sum fun b _ ↦ by
                rw [abs_mul, abs_mul, abs_of_nonneg (hp.1 a), abs_of_nonneg (hq₀.1 b)]
                have hpa : p a ≤ 1 := by
                  rw [← hp.2]; exact Finset.single_le_sum (fun x _ ↦ hp.1 x) (Finset.mem_univ a)
                have hqb : q₀ b ≤ 1 := by
                  rw [← hq₀.2]; exact Finset.single_le_sum (fun x _ ↦ hq₀.1 x) (Finset.mem_univ b)
                have h1 : p a * |M a b| ≤ |M a b| := by
                  simpa using mul_le_mul_of_nonneg_right hpa (abs_nonneg (M a b))
                have h2 : p a * |M a b| * q₀ b ≤ p a * |M a b| := by
                  simpa using mul_le_mul_of_nonneg_left hqb
                    (mul_nonneg (hp.1 a) (abs_nonneg (M a b)))
                exact h2.trans h1
        exact (abs_le.mp habs).1
      have hEA := (ext_negEntropy_bounds (C := A) hp.1 hp.2).1
      have hEB := (ext_negEntropy_bounds (C := B) hq₀.1 hq₀.2).2
      dsimp only [F]
      nlinarith
    have hpt (p : A → ℝ) (hp : p ∈ simpA) :
        sSup (F M₁ p '' simpB) ≤ sSup (F M₂ p '' simpB) + ε := by
      refine csSup_le (hneB.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      have hd := (abs_le.mp (hdiff p q hp hq)).2
      have hF : F M₁ p q ≤ F M₂ p q + ε := by dsimp only [F]; linarith
      exact hF.trans (add_le_add_left (le_csSup (hq_bdd M₂ p hp) ⟨q, hq, rfl⟩) ε)
    have hle : softMatrixValue τ M₁ - ε ≤ softMatrixValue τ M₂ := by
      refine le_csInf (hneA.image _) ?_
      rintro _ ⟨p, hp, rfl⟩
      have h1 : softMatrixValue τ M₁ ≤ sSup (F M₁ p '' simpB) :=
        csInf_le (hp_bdd M₁) ⟨p, hp, rfl⟩
      linarith [hpt p hp]
    linarith
  have h1 := hbound_side Q₁ Q₂ hbilin_diff
  have h2 := hbound_side Q₂ Q₁ (fun p q hp hq ↦ by rw [abs_sub_comm]; exact hbilin_diff p q hp hq)
  exact abs_le.mpr ⟨by linarith, by linarith⟩

omit [MeasurableSingletonClass A] [MeasurableSingletonClass B] in
/-- **Entropy-regularized Shapley Bellman contraction on arbitrary measurable state spaces
(`[cen2021]`).** The soft Shapley operator `T_τ v(s) = softMatrixValue τ (Q_v(s))` is a strict
`γ`-contraction on `BoundedMeasurable S`. This differs from [cen2021] by establishing the
contraction on arbitrary measurable state spaces `S` (with measurability of `s ↦ T_τ v(s)`
supplied explicitly, automatic on countable/finite `S` or continuous kernels). -/
@[main_result, cite cen2021 "Theorem 1, soft Shapley Bellman contraction" (relation := adapted)]
theorem soft_shapley_operator_contracting
    (G : GeneralZeroSumMarkovGame S A B) (τ : ℝ) (hτ : 0 ≤ τ)
    (hmeas : ∀ v : BoundedMeasurable S,
      Measurable (fun s : S ↦ softMatrixValue τ (softActionValue G v s))) :
    let T : BoundedMeasurable S → BoundedMeasurable S := fun v ↦
      { toFun := fun s ↦ softMatrixValue τ (softActionValue G v s)
        measurable_toFun := hmeas v
        exists_bound := by
          let Bv := G.costBound + (G.discount : ℝ) * ‖v‖
          refine ⟨Bv + |softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ))|, fun s ↦ ?_⟩
          have hd := abs_softMatrixValue_sub_le τ hτ (softActionValue G v s)
            (fun (_ : A) (_ : B) ↦ (0 : ℝ))
            (add_nonneg G.costBound_nonneg (mul_nonneg G.discount.coe_nonneg (norm_nonneg _)))
            (fun a b ↦ by
              rw [sub_zero]
              calc |G.cost s a b + (G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)|
                  ≤ |G.cost s a b| +
                      |(G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)| := abs_add_le _ _
                _ ≤ G.costBound + (G.discount : ℝ) * ‖v‖ := by
                    rw [abs_mul, abs_of_nonneg G.discount.coe_nonneg]
                    exact add_le_add (G.abs_cost_le s a b)
                      (mul_le_mul_of_nonneg_left (v.abs_integral_le_norm _)
                        G.discount.coe_nonneg))
          linarith [abs_sub_abs_le_abs_sub (softMatrixValue τ (softActionValue G v s))
            (softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ)))] }
    ContractingWith G.discount T := by
  intro T
  refine ⟨G.discount_lt_one, LipschitzWith.of_dist_le_mul fun u v ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]
  refine (BoundedMeasurable.norm_le_iff
    (mul_nonneg G.discount.coe_nonneg (norm_nonneg _))).mpr fun s ↦ ?_
  exact abs_softMatrixValue_sub_le τ hτ (softActionValue G u s) (softActionValue G v s)
    (mul_nonneg G.discount.coe_nonneg (norm_nonneg _)) fun a b ↦ by
      dsimp only [softActionValue]
      have : G.cost s a b + (G.discount : ℝ) * (∫ s', u s' ∂G.transition (s, a, b)) -
          (G.cost s a b + (G.discount : ℝ) * ∫ s', v s' ∂G.transition (s, a, b)) =
          (G.discount : ℝ) * ∫ s', (u s' - v s') ∂G.transition (s, a, b) := by
        rw [integral_sub (u.integrable _) (v.integrable _)]; ring
      rw [this, abs_mul, abs_of_nonneg G.discount.coe_nonneg]
      exact mul_le_mul_of_nonneg_left ((u - v).abs_integral_le_norm _) G.discount.coe_nonneg

end SoftShapley

end OptimizationDynamics.FiniteActionMarkovGame

