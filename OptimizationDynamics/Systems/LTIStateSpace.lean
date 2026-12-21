/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.LinearSystems
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import OptimizationDynamics.Meta.Provenance

/-!
# General LTI state-space systems and transfer functions

Formalizes linear time-invariant (LTI) state-space systems `(A, B, C, D)` on arbitrary
complete real Hilbert spaces `H` (state), `U` (input), and `Y` (output), reusing
`ltiTrajectory` from `OptimizationDynamics.OptimalControl.LinearSystems`:

- **`25.01` General LTI state-space systems**: continuous-time variation-of-constants
  existence/uniqueness and semigroup property, discrete-time convolution formula, and
  similarity-transformation invariance under `H ≃L[ℝ] H'`.
- **`25.02` Transfer functions**: continuous-time Laplace transform convergence and
  exact identity with the operator-valued resolvent transfer function
  `G(s) = C ∘ (s • 1 - A)⁻¹ ∘ B + D`, discrete-time z-transform identity
  `G(z) = C ∘ (z • 1 - A)⁻¹ ∘ B + D`, and series-interconnection composition law.
-/

@[expose] public section

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral OptimizationDynamics.OptimalControl
open scoped InnerProductSpace

namespace OptimizationDynamics.Systems

/-- A bounded linear time-invariant (LTI) state-space system `(A, B, C, D)` with state
space `H`, input space `U`, and output space `Y`. -/
structure LTISystem (H U Y : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H]
    [NormedAddCommGroup U] [NormedSpace ℝ U] [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  /-- State dynamics operator `A : H →L[ℝ] H`. -/
  A : H →L[ℝ] H
  /-- Input operator `B : U →L[ℝ] H`. -/
  B : U →L[ℝ] H
  /-- Output operator `C : H →L[ℝ] Y`. -/
  C : H →L[ℝ] Y
  /-- Feedthrough operator `D : U →L[ℝ] Y`. -/
  D : U →L[ℝ] Y

variable {H H' U Y Z : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H'] [InnerProductSpace ℝ H'] [CompleteSpace H']
  [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Continuous-time state trajectory `x(t)` of an LTI system from `x₀` under input `u`. -/
def LTISystem.state (sys : LTISystem H U Y) (x₀ : H) (u : ℝ → U) (t : ℝ) : H :=
  ltiTrajectory sys.A sys.B x₀ u t

/-- Continuous-time output trajectory `y(t) = C x(t) + D u(t)` of an LTI system. -/
def LTISystem.output (sys : LTISystem H U Y) (x₀ : H) (u : ℝ → U) (t : ℝ) : Y :=
  sys.C (sys.state x₀ u t) + sys.D (u t)

/-- Continuous-time impulse response operator `h(t) = C ∘ exp (t • A) ∘ B`. -/
def LTISystem.impulseResponse (sys : LTISystem H U Y) (t : ℝ) : U →L[ℝ] Y :=
  sys.C.comp ((NormedSpace.exp (t • sys.A)).comp sys.B)

/-- Discrete-time state sequence `x_{k+1} = A x_k + B u_k` starting at `x₀`. -/
def LTISystem.discreteState (sys : LTISystem H U Y) (x₀ : H) (u : ℕ → U) : ℕ → H
  | 0 => x₀
  | k + 1 => sys.A (sys.discreteState x₀ u k) + sys.B (u k)

/-- Discrete-time output sequence `y_k = C x_k + D u_k`. -/
def LTISystem.discreteOutput (sys : LTISystem H U Y) (x₀ : H) (u : ℕ → U) (k : ℕ) : Y :=
  sys.C (sys.discreteState x₀ u k) + sys.D (u k)

/-- Discrete-time Markov parameter `M_k = C ∘ A^k ∘ B`. -/
def LTISystem.markovParam (sys : LTISystem H U Y) (k : ℕ) : U →L[ℝ] Y :=
  sys.C.comp ((sys.A ^ k).comp sys.B)

/-- Similarity transform of an LTI system by a continuous linear equivalence
`T : H ≃L[ℝ] H'`: `(T A T⁻¹, T B, C T⁻¹, D)`. -/
def LTISystem.similar (sys : LTISystem H U Y) (T : H ≃L[ℝ] H') : LTISystem H' U Y where
  A := (T : H →L[ℝ] H').comp (sys.A.comp (T.symm : H' →L[ℝ] H))
  B := (T : H →L[ℝ] H').comp sys.B
  C := sys.C.comp (T.symm : H' →L[ℝ] H)
  D := sys.D

/-- Series interconnection `sys₂ ∘ sys₁` placing `sys₁ : U → Y` before `sys₂ : Y → Z`
on the product state space `H × H'`. -/
def LTISystem.series (sys₁ : LTISystem H U Y) (sys₂ : LTISystem H' Y Z) :
    LTISystem (H × H') U Z where
  A := ContinuousLinearMap.prod
    (sys₁.A.comp (ContinuousLinearMap.fst ℝ H H'))
    ((sys₂.B.comp sys₁.C).comp (ContinuousLinearMap.fst ℝ H H') +
      sys₂.A.comp (ContinuousLinearMap.snd ℝ H H'))
  B := ContinuousLinearMap.prod sys₁.B (sys₂.B.comp sys₁.D)
  C := (sys₂.D.comp sys₁.C).comp (ContinuousLinearMap.fst ℝ H H') +
    sys₂.C.comp (ContinuousLinearMap.snd ℝ H H')
  D := sys₂.D.comp sys₁.D

/-- Operator-valued transfer function `G(s) = C ∘ R + D` given a resolvent `R = (s I - A)⁻¹`. -/
def LTISystem.transferWithResolvent {H₀ U₀ Y₀ : Type*}
    [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
    [NormedAddCommGroup U₀] [NormedSpace ℝ U₀]
    [NormedAddCommGroup Y₀] [NormedSpace ℝ Y₀]
    (sys : LTISystem H₀ U₀ Y₀) (R : H₀ →L[ℝ] H₀) : U₀ →L[ℝ] Y₀ :=
  sys.C.comp (R.comp sys.B) + sys.D

omit [CompleteSpace U] in
/-- **Continuous-time LTI state/output well-posedness and semigroup property (`25.01`,
`[khalil2002]`).**
For any continuous input `u : ℝ → U` and initial state `x₀ : H` on arbitrary complete real
Hilbert spaces:
1. `sys.state x₀ u` is the unique everywhere-differentiable solution of
   `x'(t) = A x(t) + B u(t)` with `x(0) = x₀`.
2. It satisfies the semigroup (cocycle) property
   `x(t + s) = sys.state (x(t)) (fun r ↦ u (t + r)) s` for all `t, s : ℝ`.
3. The output equals `C (exp (t • A) x₀) + ∫ τ in 0..t, h(t - τ) (u τ) + D (u t)`.
This differs from `[khalil2002]` by working on arbitrary complete real Hilbert spaces
with no finite-dimensionality assumption. -/
@[main_result, cite khalil2002 "Chapter 4, Linear systems variation-of-constants"
    (relation := adapted)]
theorem lti_state_output_solution (sys : LTISystem H U Y) (x₀ : H)
    {u : ℝ → U} (hu : Continuous u) :
    (sys.state x₀ u 0 = x₀ ∧
      ∀ t : ℝ, HasDerivAt (sys.state x₀ u) (sys.A (sys.state x₀ u t) + sys.B (u t)) t) ∧
    (∀ x : ℝ → H, x 0 = x₀ → (∀ t : ℝ, HasDerivAt x (sys.A (x t) + sys.B (u t)) t) →
      x = sys.state x₀ u) ∧
    (∀ t s : ℝ, sys.state x₀ u (t + s) =
      sys.state (sys.state x₀ u t) (fun r ↦ u (t + r)) s) ∧
    (∀ t : ℝ, sys.output x₀ u t =
      sys.C (NormedSpace.exp (t • sys.A) x₀) +
        (∫ τ in (0 : ℝ)..t, sys.impulseResponse (t - τ) (u τ)) + sys.D (u t)) := by
  refine ⟨⟨ltiTrajectory_zero _ _ _ _, ltiTrajectory_hasDerivAt _ _ _ hu⟩, ?_, ?_, ?_⟩
  · intro x hx0 hxd
    let w : ℝ → H := fun t ↦ NormedSpace.exp (-t • sys.A) (x t - sys.state x₀ u t)
    have hwd : ∀ t : ℝ, HasDerivAt w 0 t := fun t ↦ by
      have hdiff : HasDerivAt (fun r ↦ x r - sys.state x₀ u r)
          (sys.A (x t - sys.state x₀ u t)) t := by
        have h1 := hxd t
        have h2 := ltiTrajectory_hasDerivAt sys.A sys.B x₀ hu t
        refine (h1.sub h2).congr_deriv ?_
        rw [map_sub]; abel
      have he : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (-r • sys.A))
          (-(sys.A * NormedSpace.exp (-t • sys.A))) t := by
        simpa only [(commute_exp_smul sys.A (-t)).eq] using hasDerivAt_exp_neg_smul sys.A t
      refine (he.clm_apply hdiff).congr_deriv ?_
      have hcomm : (NormedSpace.exp (-t • sys.A)) (sys.A (x t - sys.state x₀ u t)) =
          sys.A (NormedSpace.exp (-t • sys.A) (x t - sys.state x₀ u t)) := by
        have hc := commute_exp_smul sys.A (-t)
        change (NormedSpace.exp (-t • sys.A) * sys.A) _ =
          (sys.A * NormedSpace.exp (-t • sys.A)) _
        rw [hc.eq]
      simp only [neg_apply, mul_apply_eq_comp]
      rw [hcomm]
      abel
    have hw_const : ∀ t : ℝ, w t = w 0 := fun t ↦
      is_const_of_deriv_eq_zero (fun r ↦ (hwd r).differentiableAt) (fun r ↦ (hwd r).deriv) t 0
    funext t
    have hw0 : w 0 = 0 := by simp [w, hx0, LTISystem.state, ltiTrajectory_zero]
    have hwt : NormedSpace.exp (-t • sys.A) (x t - sys.state x₀ u t) = 0 :=
      (hw_const t).trans hw0
    have hinv := congrArg (fun v : H ↦ NormedSpace.exp (t • sys.A) v) hwt
    rw [map_zero] at hinv
    have hmul : NormedSpace.exp (t • sys.A) (NormedSpace.exp (-t • sys.A)
        (x t - sys.state x₀ u t)) = x t - sys.state x₀ u t := by
      change (NormedSpace.exp (t • sys.A) * NormedSpace.exp (-t • sys.A)) _ = _
      rw [exp_smul_mul_exp_neg_smul]; rfl
    exact sub_eq_zero.mp (hmul.symm.trans hinv)
  · intro t s
    dsimp only [LTISystem.state, ltiTrajectory]
    rw [map_add]
    have hint1 : IntervalIntegrable
        (fun τ : ℝ ↦ NormedSpace.exp (((t + s) - τ) • sys.A) (sys.B (u τ))) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact ((continuous_exp_smul sys.A).comp (continuous_const.sub continuous_id)).clm_apply
        (sys.B.continuous.comp hu)
    have hint2 : IntervalIntegrable
        (fun τ : ℝ ↦ NormedSpace.exp (((t + s) - τ) • sys.A) (sys.B (u τ))) volume t (t + s) := by
      refine Continuous.intervalIntegrable ?_ t (t + s)
      exact ((continuous_exp_smul sys.A).comp (continuous_const.sub continuous_id)).clm_apply
        (sys.B.continuous.comp hu)
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
    have hexp_s : NormedSpace.exp ((t + s) • sys.A) x₀ =
        NormedSpace.exp (s • sys.A) (NormedSpace.exp (t • sys.A) x₀) := by
      change _ = (NormedSpace.exp (s • sys.A) * NormedSpace.exp (t • sys.A)) x₀
      rw [← exp_smul_add, add_comm]
    have hint1_eq :
        ∫ τ in (0 : ℝ)..t, NormedSpace.exp (((t + s) - τ) • sys.A) (sys.B (u τ)) =
          NormedSpace.exp (s • sys.A)
            (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • sys.A) (sys.B (u τ))) := by
      have hi : IntervalIntegrable
          (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • sys.A) (sys.B (u τ))) volume 0 t := by
        refine Continuous.intervalIntegrable ?_ 0 t
        exact ((continuous_exp_smul sys.A).comp (continuous_const.sub continuous_id)).clm_apply
          (sys.B.continuous.comp hu)
      rw [← (NormedSpace.exp (s • sys.A)).intervalIntegral_comp_comm hi]
      refine intervalIntegral.integral_congr fun τ _ ↦ ?_
      change _ = (NormedSpace.exp (s • sys.A) * NormedSpace.exp ((t - τ) • sys.A)) _
      rw [← exp_smul_add, show s + (t - τ) = t + s - τ by ring]
    have hint2_eq :
        ∫ τ in t..(t + s), NormedSpace.exp (((t + s) - τ) • sys.A) (sys.B (u τ)) =
          ∫ r in (0 : ℝ)..s, NormedSpace.exp ((s - r) • sys.A) (sys.B (u (t + r))) := by
      have hsub := intervalIntegral.integral_comp_add_left
        (fun τ : ℝ ↦ NormedSpace.exp (((t + s) - τ) • sys.A) (sys.B (u τ))) t (a := 0) (b := s)
      rw [add_zero] at hsub
      rw [← hsub]
      refine intervalIntegral.integral_congr fun r _ ↦ ?_
      congr 2; ring
    rw [hexp_s, hint1_eq, hint2_eq]; abel
  · intro t
    dsimp only [LTISystem.output, LTISystem.state, ltiTrajectory, LTISystem.impulseResponse]
    have hint : IntervalIntegrable
        (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • sys.A) (sys.B (u τ))) volume 0 t := by
      refine Continuous.intervalIntegrable ?_ 0 t
      exact ((continuous_exp_smul sys.A).comp (continuous_const.sub continuous_id)).clm_apply
        (sys.B.continuous.comp hu)
    rw [map_add, ← sys.C.intervalIntegral_comp_comm hint]
    rfl

omit [CompleteSpace H] [CompleteSpace U] [CompleteSpace Y] in
/-- **Discrete-time LTI state and output convolution (`25.01`, `[khalil2002]`).**
For any discrete LTI system `(A, B, C, D)` on arbitrary normed spaces, the state and output
sequences satisfy the exact convolution identities
`x_k = A^k x₀ + ∑ j ∈ Finset.range k, A^(k - 1 - j) (B (u j))` and
`y_k = C (A^k x₀) + ∑ j ∈ Finset.range k, M_{k - 1 - j} (u j) + D (u k)`.
This differs from `[khalil2002]` by working on arbitrary real Hilbert spaces `H, U, Y`. -/
@[main_result, cite khalil2002 "Chapter 4, Discrete-time LTI convolution" (relation := adapted)]
theorem lti_discrete_state_convolution (sys : LTISystem H U Y) (x₀ : H) (u : ℕ → U) (k : ℕ) :
    sys.discreteState x₀ u k =
      (sys.A ^ k) x₀ + ∑ j ∈ Finset.range k, (sys.A ^ (k - 1 - j)) (sys.B (u j)) ∧
    sys.discreteOutput x₀ u k =
      sys.C ((sys.A ^ k) x₀) +
        (∑ j ∈ Finset.range k, sys.markovParam (k - 1 - j) (u j)) + sys.D (u k) := by
  have hst : sys.discreteState x₀ u k =
      (sys.A ^ k) x₀ + ∑ j ∈ Finset.range k, (sys.A ^ (k - 1 - j)) (sys.B (u j)) := by
    induction k with
    | zero => simp [LTISystem.discreteState]
    | succ k ih =>
      simp only [LTISystem.discreteState, ih, map_add, map_sum, Finset.sum_range_succ,
        Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_apply_eq_self]
      have hpow : sys.A ((sys.A ^ k) x₀) = (sys.A ^ (k + 1)) x₀ := by
        rw [pow_succ']; rfl
      rw [hpow, add_assoc]
      congr 1; congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hlt : j < k := Finset.mem_range.mp hj
      have hidx : k - j = (k - 1 - j) + 1 := by omega
      rw [hidx, pow_succ']; rfl
  refine ⟨hst, ?_⟩
  simp only [LTISystem.discreteOutput, hst, map_add, map_sum, LTISystem.markovParam,
    ContinuousLinearMap.comp_apply]

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **LTI similarity-transformation invariance (`25.01`, `[khalil2002]`).**
Under any boundedly invertible state change `T : H ≃L[ℝ] H'`, the transformed system
`sys.similar T` satisfies `x'(t) = T (x(t))`, identical continuous-time outputs and impulse
responses `h_T(t) = h(t)`, and identical discrete-time Markov parameters `M_{T,k} = M_k`.
This differs from `[khalil2002]` by handling infinite-dimensional Hilbert state equivalences. -/
@[main_result, cite khalil2002 "Chapter 4, State-space similarity invariance"
    (relation := adapted)]
theorem lti_similarity_invariance (sys : LTISystem H U Y) (T : H ≃L[ℝ] H') :
    (∀ t : ℝ, NormedSpace.exp (t • (sys.similar T).A) =
      (T : H →L[ℝ] H').comp ((NormedSpace.exp (t • sys.A)).comp (T.symm : H' →L[ℝ] H))) ∧
    (∀ t : ℝ, (sys.similar T).impulseResponse t = sys.impulseResponse t) ∧
    (∀ k : ℕ, (sys.similar T).markovParam k = sys.markovParam k) ∧
    (∀ (x₀ : H) {u : ℝ → U}, Continuous u → ∀ t : ℝ,
      (sys.similar T).state (T x₀) u t = T (sys.state x₀ u t) ∧
      (sys.similar T).output (T x₀) u t = sys.output x₀ u t) := by
  have hpow : ∀ k : ℕ, (sys.similar T).A ^ k =
      (T : H →L[ℝ] H').comp ((sys.A ^ k).comp (T.symm : H' →L[ℝ] H)) := fun k ↦ by
    induction k with
    | zero =>
      ext x; simp [one_apply_eq_self]
    | succ k ih =>
      rw [pow_succ', ih]
      ext x
      simp [LTISystem.similar, mul_apply_eq_comp,
        ContinuousLinearMap.comp_apply, pow_succ']
  have hexp : ∀ t : ℝ, NormedSpace.exp (t • (sys.similar T).A) =
      (T : H →L[ℝ] H').comp ((NormedSpace.exp (t • sys.A)).comp (T.symm : H' →L[ℝ] H)) := by
    intro t
    let f₂ : ℝ → H' →L[ℝ] H' := fun r ↦
      (T : H →L[ℝ] H').comp ((NormedSpace.exp (r • sys.A)).comp (T.symm : H' →L[ℝ] H))
    have hsol₂ : ∀ r : ℝ, HasDerivAt f₂ ((sys.similar T).A * f₂ r) r := fun r ↦ by
      let Lmap : (H →L[ℝ] H) →L[ℝ] (H' →L[ℝ] H') :=
        (ContinuousLinearMap.compL ℝ H' H H' (T : H →L[ℝ] H')).comp
          ((ContinuousLinearMap.compL ℝ H' H H).flip (T.symm : H' →L[ℝ] H))
      have hd : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • sys.A))
          (sys.A * NormedSpace.exp (r • sys.A)) r :=
        hasDerivAt_exp_smul_left sys.A r
      have hcomp := Lmap.hasFDerivAt.comp_hasDerivAt r hd
      refine hcomp.congr_deriv ?_
      ext x; simp [Lmap, f₂, LTISystem.similar, mul_apply_eq_comp,
        ContinuousLinearMap.comp_apply]
    let g : ℝ → H' →L[ℝ] H' := fun r ↦ NormedSpace.exp (-r • (sys.similar T).A) * f₂ r
    have hgd : ∀ r : ℝ, HasDerivAt g 0 r := fun r ↦ by
      have h1 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • (sys.similar T).A))
          (-((sys.similar T).A * NormedSpace.exp (-r • (sys.similar T).A))) r := by
        simpa only [(commute_exp_smul (sys.similar T).A (-r)).eq] using
          hasDerivAt_exp_neg_smul (sys.similar T).A r
      refine (h1.mul (hsol₂ r)).congr_deriv ?_
      have hc := commute_exp_smul (sys.similar T).A (-r)
      rw [← mul_assoc, ← hc.eq, mul_assoc, ← mul_assoc, neg_mul, neg_add_cancel]
    have hconst : g t = g 0 :=
      is_const_of_deriv_eq_zero (fun r ↦ (hgd r).differentiableAt) (fun r ↦ (hgd r).deriv) t 0
    have hg0 : g 0 = 1 := by
      ext x; simp [g, f₂, one_apply_eq_self]
    have hmul := congrArg (NormedSpace.exp (t • (sys.similar T).A) * ·) (hconst.trans hg0)
    have hsimp : NormedSpace.exp (t • (sys.similar T).A) * g t = f₂ t := by
      dsimp only [g]
      rw [← mul_assoc, exp_smul_mul_exp_neg_smul, one_mul]
    rw [hsimp, mul_one] at hmul
    exact hmul.symm
  refine ⟨hexp, ?_, ?_, ?_⟩
  · intro t; ext u
    dsimp only [LTISystem.impulseResponse]
    rw [hexp t]
    simp [LTISystem.similar, ContinuousLinearMap.comp_apply]
  · intro k; ext u
    dsimp only [LTISystem.markovParam]
    rw [hpow k]
    simp [LTISystem.similar, ContinuousLinearMap.comp_apply]
  · intro x₀ u hu t
    have hst : (sys.similar T).state (T x₀) u t = T (sys.state x₀ u t) := by
      dsimp only [LTISystem.state, ltiTrajectory]
      rw [hexp t, map_add]
      congr 1
      · simp [ContinuousLinearMap.comp_apply]
      · have hint : IntervalIntegrable
            (fun τ : ℝ ↦ NormedSpace.exp ((t - τ) • sys.A) (sys.B (u τ))) volume 0 t := by
          refine Continuous.intervalIntegrable ?_ 0 t
          exact ((continuous_exp_smul sys.A).comp (continuous_const.sub continuous_id)).clm_apply
            (sys.B.continuous.comp hu)
        have hT_int := (T : H →L[ℝ] H').intervalIntegral_comp_comm hint
        change (∫ τ in (0 : ℝ)..t,
          NormedSpace.exp ((t - τ) • (sys.similar T).A) ((sys.similar T).B (u τ))) =
          (T : H →L[ℝ] H') (∫ τ in (0 : ℝ)..t, NormedSpace.exp ((t - τ) • sys.A) (sys.B (u τ)))
        rw [← hT_int]
        refine intervalIntegral.integral_congr fun τ _ ↦ ?_
        rw [hexp (t - τ)]
        simp [LTISystem.similar, ContinuousLinearMap.comp_apply]
    refine ⟨hst, ?_⟩
    dsimp only [LTISystem.output]
    rw [hst]
    simp [LTISystem.similar, ContinuousLinearMap.comp_apply]

omit [CompleteSpace U] in
/-- **Continuous-time Laplace transform and resolvent transfer function (`25.02`,
`[zhou1996]`).**
If `‖exp (t • sys.A)‖ ≤ M * exp (-α * t)` for all `t ≥ 0` and `s > -α`, then:
1. The operator Laplace integral `R = ∫ t in Ioi 0, exp (-s * t) • exp (t • sys.A)` converges
   and is the two-sided inverse of `s • 1 - sys.A`.
2. The impulse-response Laplace integral `∫ t in Ioi 0, exp (-s * t) • sys.impulseResponse t`
   converges and equals the operator-valued transfer function `sys.C ∘ R ∘ sys.B`.
This differs from `[zhou1996]` by establishing the exact resolvent-Laplace identity on
arbitrary complete real Hilbert spaces `H, U, Y`. -/
@[main_result, cite zhou1996 "Chapter 3, Transfer function and Laplace resolvent"
    (relation := adapted)]
theorem lti_transfer_function_laplace (sys : LTISystem H U Y) {M α s : ℝ}
    (hM : 0 < M) (hdecay : ∀ t ≥ 0, ‖NormedSpace.exp (t • sys.A)‖ ≤ M * Real.exp (-α * t))
    (hs : -α < s) :
    let R : H →L[ℝ] H := ∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • NormedSpace.exp (t • sys.A)
    IntegrableOn (fun t : ℝ ↦ Real.exp (-s * t) • NormedSpace.exp (t • sys.A)) (Ioi 0) ∧
    (s • (1 : H →L[ℝ] H) - sys.A) * R = 1 ∧
    R * (s • (1 : H →L[ℝ] H) - sys.A) = 1 ∧
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) • sys.impulseResponse t) + sys.D =
      sys.transferWithResolvent R := by
  have _ := hM
  intro R
  let β : ℝ := s + α
  have hβ : 0 < β := by dsimp [β]; linarith
  let φ : ℝ → H →L[ℝ] H := fun t ↦ Real.exp (-s * t) • NormedSpace.exp (t • sys.A)
  have hφ_cont : Continuous φ :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).smul
      (continuous_exp_smul sys.A)
  have hφ_bd : ∀ t ≥ 0, ‖φ t‖ ≤ M * Real.exp (-β * t) := fun t ht ↦ by
    calc ‖φ t‖
        = Real.exp (-s * t) * ‖NormedSpace.exp (t • sys.A)‖ := by
            rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
      _ ≤ Real.exp (-s * t) * (M * Real.exp (-α * t)) :=
            mul_le_mul_of_nonneg_left (hdecay t ht) (Real.exp_pos _).le
      _ = M * Real.exp (-β * t) := by
            rw [show Real.exp (-s * t) * (M * Real.exp (-α * t)) =
                M * (Real.exp (-s * t) * Real.exp (-α * t)) by ring, ← Real.exp_add]
            congr 2; dsimp [β]; ring
  have hint_exp : IntegrableOn (fun t : ℝ ↦ M * Real.exp (-β * t)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).const_mul M
  have hφ_int : IntegrableOn φ (Ioi 0) := by
    refine hint_exp.mono' hφ_cont.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hφ_bd t ht.le
  have hφ_deriv : ∀ t : ℝ, HasDerivAt φ (-((s • (1 : H →L[ℝ] H) - sys.A) * φ t)) t := by
    intro t
    have h1 : HasDerivAt (fun r : ℝ ↦ Real.exp (-s * r)) (-s * Real.exp (-s * t)) t := by
      simpa [mul_comm] using ((hasDerivAt_id t).const_mul (-s)).exp
    have h2 : HasDerivAt (fun r : ℝ ↦ NormedSpace.exp (r • sys.A))
        (sys.A * NormedSpace.exp (t • sys.A)) t :=
      hasDerivAt_exp_smul_left sys.A t
    have hsm := h1.smul h2
    refine hsm.congr_deriv ?_
    simp only [φ, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul, neg_sub]
    rw [show -s * Real.exp (-s * t) = -(Real.exp (-s * t) * s) by ring, neg_smul]
    abel
  have hφ_deriv_r : ∀ t : ℝ, HasDerivAt φ (-(φ t * (s • (1 : H →L[ℝ] H) - sys.A))) t := by
    intro t
    refine (hφ_deriv t).congr_deriv ?_
    congr 1
    have hc : Commute sys.A (NormedSpace.exp (t • sys.A)) := commute_exp_smul sys.A t
    simp only [φ, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, hc.eq,
      smul_sub]
    rw [smul_comm (Real.exp (-s * t)) s]
  have hφ_lim : Tendsto φ atTop (𝓝 0) := by
    refine tendsto_zero_iff_norm_tendsto_zero.mpr ?_
    have hup : Tendsto (fun t : ℝ ↦ M * Real.exp (-β * t)) atTop (𝓝 0) := by
      have hb : Tendsto (fun t : ℝ ↦ -β * t) atTop atBot :=
        Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
      simpa only [Function.comp_def, mul_zero] using (Real.tendsto_exp_atBot.comp hb).const_mul M
    exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht; exact hφ_bd t ht) hup
  have hftc_l : (s • (1 : H →L[ℝ] H) - sys.A) * R = 1 := by
    let S : H →L[ℝ] H := s • (1 : H →L[ℝ] H) - sys.A
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := φ) (f' := fun t : ℝ ↦ -(S * φ t))
      (fun t _ ↦ hφ_deriv t)
      ((hφ_int.const_mul S).neg)
      hφ_lim
    have heq : (∫ t in Ioi (0 : ℝ), -(S * φ t)) = -(S * R) := by
      rw [MeasureTheory.integral_neg]
      congr 1
      let mulL : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) := ContinuousLinearMap.mul ℝ (H →L[ℝ] H) S
      exact mulL.integral_comp_comm hφ_int
    rw [heq] at hftc
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hφ0, zero_sub] at hftc
    exact neg_inj.mp hftc
  have hftc_r : R * (s • (1 : H →L[ℝ] H) - sys.A) = 1 := by
    let S : H →L[ℝ] H := s • (1 : H →L[ℝ] H) - sys.A
    have hftc := integral_Ioi_of_hasDerivAt_of_tendsto'
      (f := φ) (f' := fun t : ℝ ↦ -(φ t * S))
      (fun t _ ↦ hφ_deriv_r t)
      (((ContinuousLinearMap.mul ℝ (H →L[ℝ] H)).flip S).integrable_comp hφ_int |>.neg)
      hφ_lim
    have heq : (∫ t in Ioi (0 : ℝ), -(φ t * S)) = -(R * S) := by
      rw [MeasureTheory.integral_neg]
      congr 1
      let mulR : (H →L[ℝ] H) →L[ℝ] (H →L[ℝ] H) :=
        (ContinuousLinearMap.mul ℝ (H →L[ℝ] H)).flip S
      exact mulR.integral_comp_comm hφ_int
    rw [heq] at hftc
    have hφ0 : φ 0 = 1 := by simp [φ]
    rw [hφ0, zero_sub] at hftc
    exact neg_inj.mp hftc
  refine ⟨hφ_int, hftc_l, hftc_r, ?_⟩
  let wrap : (H →L[ℝ] H) →L[ℝ] (U →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ U H Y sys.C).comp
      ((ContinuousLinearMap.compL ℝ U H H).flip sys.B)
  have hwrap_eq : (fun t : ℝ ↦ Real.exp (-s * t) • sys.impulseResponse t) =
      fun t : ℝ ↦ wrap (φ t) := by
    funext t; ext u
    simp [wrap, φ, LTISystem.impulseResponse, ContinuousLinearMap.comp_apply]
  rw [hwrap_eq, wrap.integral_comp_comm hφ_int]
  rfl

omit [CompleteSpace U] [CompleteSpace Y] in
/-- **Discrete-time z-transform and resolvent transfer function (`25.02`, `[zhou1996]`).**
If `‖sys.A ^ k‖ ≤ M * r ^ k` for all `k : ℕ` with `0 ≤ r < |z|`, then the Neumann series
`R = ∑' k : ℕ, z⁻¹ ^ (k + 1) • sys.A ^ k` converges absolutely, satisfies
`(z • 1 - sys.A) * R = 1 = R * (z • 1 - sys.A)`, and the impulse-response z-transform equals
`sys.transferWithResolvent R`.
This differs from `[zhou1996]` by operating on arbitrary complete real Hilbert spaces. -/
@[main_result, cite zhou1996 "Chapter 3, Discrete-time z-transform resolvent"
    (relation := adapted)]
theorem lti_discrete_transfer_function_z (sys : LTISystem H U Y) {M r z : ℝ}
    (hM : 0 < M) (hr : 0 ≤ r) (hz : r < |z|)
    (hbd : ∀ k : ℕ, ‖sys.A ^ k‖ ≤ M * r ^ k) :
    let R : H →L[ℝ] H := ∑' k : ℕ, (z⁻¹ ^ (k + 1)) • (sys.A ^ k)
    Summable (fun k : ℕ ↦ (z⁻¹ ^ (k + 1)) • (sys.A ^ k)) ∧
    (z • (1 : H →L[ℝ] H) - sys.A) * R = 1 ∧
    R * (z • (1 : H →L[ℝ] H) - sys.A) = 1 ∧
    (∑' k : ℕ, (z⁻¹ ^ (k + 1)) • sys.markovParam k) + sys.D =
      sys.transferWithResolvent R := by
  have _ := hM
  intro R
  have hz_pos : 0 < |z| := lt_of_le_of_lt hr hz
  have hz_ne : z ≠ 0 := abs_pos.mp hz_pos
  let q : ℝ := r / |z|
  have hq_nn : 0 ≤ q := div_nonneg hr hz_pos.le
  have hq_lt : q < 1 := (div_lt_one hz_pos).mpr hz
  have hterm_bd : ∀ k : ℕ, ‖(z⁻¹ ^ (k + 1)) • (sys.A ^ k)‖ ≤ (M / |z|) * q ^ k := fun k ↦ by
    calc ‖(z⁻¹ ^ (k + 1)) • (sys.A ^ k)‖
        = |z|⁻¹ ^ (k + 1) * ‖sys.A ^ k‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_inv]
      _ ≤ |z|⁻¹ ^ (k + 1) * (M * r ^ k) := mul_le_mul_of_nonneg_left (hbd k) (by positivity)
      _ = (M / |z|) * q ^ k := by
            dsimp [q]; rw [pow_succ', div_pow, inv_pow]; ring
  have hsum : Summable (fun k : ℕ ↦ (z⁻¹ ^ (k + 1)) • (sys.A ^ k)) :=
    Summable.of_norm_bounded ((summable_geometric_of_lt_one hq_nn hq_lt).mul_left (M / |z|))
      hterm_bd
  let f : ℕ → H →L[ℝ] H := fun k ↦ (z⁻¹ ^ (k + 1)) • (sys.A ^ k)
  have hlim : Tendsto f atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have hpart_l : ∀ N : ℕ,
      (z • (1 : H →L[ℝ] H) - sys.A) * (∑ k ∈ Finset.range N, f k) =
        1 - (z⁻¹ ^ N) • (sys.A ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      simp only [f, sub_mul, smul_mul_assoc, one_mul, mul_smul_comm, smul_sub, smul_smul]
      have hzinv : z⁻¹ ^ (N + 1) * z = z⁻¹ ^ N := by
        rw [pow_succ, mul_assoc, inv_mul_cancel₀ hz_ne, mul_one]
      have hAp : sys.A * sys.A ^ N = sys.A ^ (N + 1) := by rw [pow_succ']
      rw [hzinv, hAp]; abel
  have hpart_r : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, f k) * (z • (1 : H →L[ℝ] H) - sys.A) =
        1 - (z⁻¹ ^ N) • (sys.A ^ N) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, add_mul, ih]
      simp only [f, mul_sub, mul_smul_comm, smul_mul_assoc, mul_one, smul_smul]
      have hzinv : z * z⁻¹ ^ (N + 1) = z⁻¹ ^ N := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
      have hAp : sys.A ^ N * sys.A = sys.A ^ (N + 1) := (pow_succ sys.A N).symm
      rw [hzinv, hAp]; abel
  have htail_zero : Tendsto (fun N : ℕ ↦ (z⁻¹ ^ N) • (sys.A ^ N)) atTop (𝓝 0) := by
    have hmul : Tendsto (fun N : ℕ ↦ z • f N) atTop (𝓝 0) := by
      simpa [smul_zero] using hlim.const_smul z
    refine hmul.congr fun N ↦ ?_
    simp only [f, smul_smul]
    rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hz_ne, one_mul]
  have hprod_l : (z • (1 : H →L[ℝ] H) - sys.A) * R = 1 := by
    have ht1 : Tendsto (fun N : ℕ ↦ (z • (1 : H →L[ℝ] H) - sys.A) * ∑ k ∈ Finset.range N, f k)
        atTop (𝓝 ((z • (1 : H →L[ℝ] H) - sys.A) * R)) :=
      (tendsto_const_nhds.mul hsum.hasSum.tendsto_sum_nat)
    have ht2 : Tendsto (fun N : ℕ ↦ (1 : H →L[ℝ] H) - (z⁻¹ ^ N) • (sys.A ^ N)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htail_zero
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpart_l N).symm)
  have hprod_r : R * (z • (1 : H →L[ℝ] H) - sys.A) = 1 := by
    have ht1 : Tendsto (fun N : ℕ ↦ (∑ k ∈ Finset.range N, f k) * (z • (1 : H →L[ℝ] H) - sys.A))
        atTop (𝓝 (R * (z • (1 : H →L[ℝ] H) - sys.A))) :=
      (hsum.hasSum.tendsto_sum_nat.mul tendsto_const_nhds)
    have ht2 : Tendsto (fun N : ℕ ↦ (1 : H →L[ℝ] H) - (z⁻¹ ^ N) • (sys.A ^ N)) atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub htail_zero
    exact tendsto_nhds_unique ht1 (ht2.congr fun N ↦ (hpart_r N).symm)
  refine ⟨hsum, hprod_l, hprod_r, ?_⟩
  let wrap : (H →L[ℝ] H) →L[ℝ] (U →L[ℝ] Y) :=
    (ContinuousLinearMap.compL ℝ U H Y sys.C).comp
      ((ContinuousLinearMap.compL ℝ U H H).flip sys.B)
  have hwrap_eq : (fun k : ℕ ↦ (z⁻¹ ^ (k + 1)) • sys.markovParam k) = fun k ↦ wrap (f k) := by
    funext k; ext u
    simp [wrap, f, LTISystem.markovParam, ContinuousLinearMap.comp_apply]
  rw [hwrap_eq, ← wrap.map_tsum hsum]
  rfl

omit [CompleteSpace H] [CompleteSpace H'] [CompleteSpace U] [CompleteSpace Y] [CompleteSpace Z] in
/-- **Series interconnection transfer-function multiplication (`25.02`, `[zhou1996]`).**
Given two LTI systems `sys₁ : U → Y` and `sys₂ : Y → Z` with resolvents `R₁ = (s I - A₁)⁻¹` and
`R₂ = (s I - A₂)⁻¹`, the block-upper-triangular inverse
`R = [[R₁, R₂ B₂ C₁ R₁], [0, R₂]]` inverts `s I - (sys₁.series sys₂).A` and satisfies the
exact transfer-function product law `G_{series}(s) = G₂(s) ∘ G₁(s)`.
This differs from `[zhou1996]` by operating on arbitrary real Hilbert spaces `H, H', U, Y, Z`. -/
@[main_result, cite zhou1996 "Chapter 3, Series interconnection of transfer functions"
    (relation := adapted)]
theorem lti_transfer_function_series_interconnect
    (sys₁ : LTISystem H U Y) (sys₂ : LTISystem H' Y Z) (s : ℝ)
    (R₁ : H →L[ℝ] H) (R₂ : H' →L[ℝ] H')
    (hR₁_l : (s • (1 : H →L[ℝ] H) - sys₁.A) * R₁ = 1)
    (hR₁_r : R₁ * (s • (1 : H →L[ℝ] H) - sys₁.A) = 1)
    (hR₂_l : (s • (1 : H' →L[ℝ] H') - sys₂.A) * R₂ = 1)
    (hR₂_r : R₂ * (s • (1 : H' →L[ℝ] H') - sys₂.A) = 1) :
    let R : (H × H') →L[ℝ] (H × H') := ContinuousLinearMap.prod
      (R₁.comp (ContinuousLinearMap.fst ℝ H H'))
      (((R₂.comp (sys₂.B.comp sys₁.C)).comp R₁).comp (ContinuousLinearMap.fst ℝ H H') +
        R₂.comp (ContinuousLinearMap.snd ℝ H H'))
    (s • (1 : (H × H') →L[ℝ] (H × H')) - (sys₁.series sys₂).A) * R = 1 ∧
    R * (s • (1 : (H × H') →L[ℝ] (H × H')) - (sys₁.series sys₂).A) = 1 ∧
    (sys₁.series sys₂).transferWithResolvent R =
      (sys₂.transferWithResolvent R₂).comp (sys₁.transferWithResolvent R₁) := by
  intro R
  have h1l' (x : H) : s • R₁ x - sys₁.A (R₁ x) = x := by
    have := congrArg (fun T : H →L[ℝ] H ↦ T x) hR₁_l
    simpa [mul_apply_eq_comp, one_apply_eq_self] using this
  have h1r (x : H) : R₁ (s • x - sys₁.A x) = x := by
    have := congrArg (fun T : H →L[ℝ] H ↦ T x) hR₁_r
    simpa [mul_apply_eq_comp, one_apply_eq_self] using this
  have h2l (y : H') : s • R₂ y - sys₂.A (R₂ y) = y := by
    have := congrArg (fun T : H' →L[ℝ] H' ↦ T y) hR₂_l
    simpa [mul_apply_eq_comp, one_apply_eq_self] using this
  have h2r (y : H') : R₂ (s • y - sys₂.A y) = y := by
    have := congrArg (fun T : H' →L[ℝ] H' ↦ T y) hR₂_r
    simpa [mul_apply_eq_comp, one_apply_eq_self] using this
  refine ⟨?_, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
    · simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self, LTISystem.series, R,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst']
      exact h1l' x
    · simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self, LTISystem.series, R,
        ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.smul_snd, smul_add, map_add, Prod.snd_sub]
      have hsub := h2l (sys₂.B (sys₁.C (R₁ x)))
      have hsub2 := h2l y
      rw [show s • R₂ (sys₂.B (sys₁.C (R₁ x))) + s • R₂ y -
          (sys₂.B (sys₁.C (R₁ x)) + (sys₂.A (R₂ (sys₂.B (sys₁.C (R₁ x)))) + sys₂.A (R₂ y))) =
          (s • R₂ (sys₂.B (sys₁.C (R₁ x))) - sys₂.A (R₂ (sys₂.B (sys₁.C (R₁ x)))) -
            sys₂.B (sys₁.C (R₁ x))) + (s • R₂ y - sys₂.A (R₂ y)) by abel]
      rw [hsub, sub_self, zero_add, hsub2]
  · apply ContinuousLinearMap.ext; rintro ⟨x, y⟩; apply Prod.ext
    · simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self, LTISystem.series, R,
        ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.coe_fst', Prod.fst_sub]
      exact h1r x
    · simp only [mul_apply_eq_comp, sub_apply,
        smul_apply, one_apply_eq_self, LTISystem.series, R,
        ContinuousLinearMap.prod_apply, add_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', Prod.smul_fst, Prod.smul_snd,
        Prod.fst_sub, Prod.snd_sub]
      have h1' : R₂ (sys₂.B (sys₁.C (R₁ (s • x - sys₁.A x)))) = R₂ (sys₂.B (sys₁.C x)) := by
        rw [h1r x]
      have h2 := h2r y
      rw [h1', show s • y - (sys₂.B (sys₁.C x) + sys₂.A y) =
          (s • y - sys₂.A y) - sys₂.B (sys₁.C x) by abel, map_sub, h2]
      abel
  · ext u
    simp [LTISystem.transferWithResolvent, LTISystem.series, R,
      ContinuousLinearMap.comp_apply, add_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', map_add]
    abel

end OptimizationDynamics.Systems
