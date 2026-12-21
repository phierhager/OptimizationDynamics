/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
public import OptimizationDynamics.Convergence.Nonconvex.QuasiNewtonAndDampedNewton
import Mathlib.Tactic.Positivity.Finset
import OptimizationDynamics.Nonconvex.QuasiNewtonPotential

/-!
# Constructive L-BFGS Trajectories (`6.17`)

This module constructs bounded-memory `m`-pair L-BFGS trajectories `lbfgsTrajectory` wired to
`lbfgsInvOperator` on arbitrary real inner product spaces `[InnerProductSpace ℝ H]` and proves
global R-linear convergence `lbfgsTrajectory_linear_convergence` (`[nocedal2006]`).

Full Wolfe BFGS linear, Dennis–Moré, and Q-superlinear convergence are proved in
`OptimizationDynamics.Convergence.Nonconvex.BFGSSuperlinear`, building on
`OptimizationDynamics.Nonconvex.QuasiNewtonPotential`.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace BigOperators

namespace OptimizationDynamics

section LBFGSTrajectory

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma lbfgsLowerBound_succ (μ L γ₀ : ℝ) (k : ℕ) :
    lbfgsLowerBound μ L γ₀ (k + 1) =
      min (lbfgsLowerBound μ L γ₀ k / 4) (1 / (4 * L * (L / μ) ^ 2)) := rfl

private lemma lbfgsUpperBound_succ (μ L γ₀ : ℝ) (k : ℕ) :
    lbfgsUpperBound μ L γ₀ (k + 1) =
      lbfgsUpperBound μ L γ₀ k * (1 + L / μ) ^ 2 + 1 / μ := rfl

private lemma lbfgsLowerBound_pos' {μ L γ₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L) (hγ₀ : 0 < γ₀) :
    ∀ m : ℕ, 0 < lbfgsLowerBound μ L γ₀ m
  | 0 => hγ₀
  | m + 1 => by
    have hm := lbfgsLowerBound_pos' hμ hL hγ₀ m
    rw [lbfgsLowerBound_succ]
    positivity

private lemma lbfgsUpperBound_pos' {μ L γ₀ : ℝ} (hμ : 0 < μ) (hγ₀ : 0 < γ₀) :
    ∀ m : ℕ, 0 < lbfgsUpperBound μ L γ₀ m
  | 0 => hγ₀
  | m + 1 => by
    have hm := lbfgsUpperBound_pos' (L := L) hμ hγ₀ m
    rw [lbfgsUpperBound_succ]
    positivity

private lemma lbfgsLowerBound_antitone_length {μ L γ₀ : ℝ} (hμ : 0 < μ) (hL : 0 < L)
    (hγ₀ : 0 < γ₀) : ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      lbfgsLowerBound μ L γ₀ m₂ ≤ lbfgsLowerBound μ L γ₀ m₁ := by
  intro m₁ m₂ hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : lbfgsLowerBound μ L γ₀ (m₁ + (k + 1)) ≤ lbfgsLowerBound μ L γ₀ (m₁ + k) := by
      rw [← add_assoc, lbfgsLowerBound_succ]
      have hpos : 0 < lbfgsLowerBound μ L γ₀ (m₁ + k) := lbfgsLowerBound_pos' hμ hL hγ₀ _
      exact (min_le_left _ _).trans (by linarith)
    exact hstep.trans (ih (Nat.le_add_right m₁ k))

private lemma lbfgsLowerBound_mono_seed {μ L : ℝ} {γ₁ γ₂ : ℝ} (hγ : γ₁ ≤ γ₂) :
    ∀ m : ℕ, lbfgsLowerBound μ L γ₁ m ≤ lbfgsLowerBound μ L γ₂ m
  | 0 => hγ
  | m + 1 => by
    have ih := lbfgsLowerBound_mono_seed (μ := μ) (L := L) hγ m
    rw [lbfgsLowerBound_succ, lbfgsLowerBound_succ]
    exact min_le_min (by linarith) le_rfl

private lemma lbfgsUpperBound_mono_length {μ L γ₀ : ℝ} (hμ : 0 < μ) (hL : 0 ≤ L) (hγ₀ : 0 ≤ γ₀) :
    ∀ {m₁ m₂ : ℕ}, m₁ ≤ m₂ →
      lbfgsUpperBound μ L γ₀ m₁ ≤ lbfgsUpperBound μ L γ₀ m₂ := by
  intro m₁ m₂ hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction k with
  | zero => simp
  | succ k ih =>
    have hnonneg : ∀ j, 0 ≤ lbfgsUpperBound μ L γ₀ j := by
      intro j
      induction j with
      | zero => exact hγ₀
      | succ j ihj =>
        rw [lbfgsUpperBound_succ]
        positivity
    have hstep : lbfgsUpperBound μ L γ₀ (m₁ + k) ≤ lbfgsUpperBound μ L γ₀ (m₁ + (k + 1)) := by
      rw [← add_assoc, lbfgsUpperBound_succ]
      have h1 : 1 ≤ (1 + L / μ) ^ 2 := by
        have : 0 ≤ L / μ := div_nonneg hL hμ.le
        nlinarith
      have hb : 0 ≤ lbfgsUpperBound μ L γ₀ (m₁ + k) := hnonneg _
      have h2 : lbfgsUpperBound μ L γ₀ (m₁ + k) ≤
          lbfgsUpperBound μ L γ₀ (m₁ + k) * (1 + L / μ) ^ 2 := by
        nlinarith
      have h3 : (0 : ℝ) < 1 / μ := by positivity
      linarith
    exact (ih (Nat.le_add_right m₁ k)).trans hstep

private lemma lbfgsUpperBound_mono_seed {μ L : ℝ} {γ₁ γ₂ : ℝ} (hμ : 0 < μ) (hγ : γ₁ ≤ γ₂) :
    ∀ m : ℕ, lbfgsUpperBound μ L γ₁ m ≤ lbfgsUpperBound μ L γ₂ m
  | 0 => hγ
  | m + 1 => by
    have ih := lbfgsUpperBound_mono_seed (L := L) hμ hγ m
    rw [lbfgsUpperBound_succ, lbfgsUpperBound_succ]
    have hsq : 0 ≤ (1 + L / μ) ^ 2 := sq_nonneg _
    nlinarith


open Classical in
/-- Constructive state transition for bounded-memory `m`-pair L-BFGS updating `(x, pairs)`. -/
noncomputable def lbfgsStepState (g : H → H) (m : ℕ) (γ η : ℝ)
    (st : H × List (H × H)) : H × List (H × H) :=
  let Hinv := lbfgsInvOperator γ st.2
  let s := -(η • Hinv (g st.1))
  let x_next := st.1 + s
  let y := g x_next - g st.1
  let pairs_next := if s = 0 then st.2 else ((s, y) :: st.2).take m
  (x_next, pairs_next)

/-- Constructive `m`-pair L-BFGS trajectory `(x n, pairs n)` starting from `(x₀, [])`. -/
noncomputable def lbfgsTrajectory (g : H → H) (m : ℕ) (γ η : ℕ → ℝ) (x₀ : H) (n : ℕ) :
    H × List (H × H) :=
  Nat.rec (x₀, []) (fun k st ↦ lbfgsStepState g m (γ k) (η k) st) n

/-- **Global linear convergence of actual bounded-memory L-BFGS trajectories** `[nocedal2006]`:
on any real inner product space `[InnerProductSpace ℝ H]`, for `μ`-strongly convex `L`-smooth `f`
with minimizer `g xStar = 0`, memory bound `m`, seed scaling bounds `0 < γ_min ≤ γ n ≤ γ_max`,
and step sizes `η_min ≤ η n ≤ α_m / (L * β_m ^ 2)` (where
`α_m = lbfgsLowerBound μ L γ_min m`, `β_m = lbfgsUpperBound μ L γ_max m`), the actual
trajectory `lbfgsTrajectory g m γ η x₀` uses `≤ m` stored pairs, maintains uniformly
well-conditioned inverse Hessians `lbfgsInvOperator (γ n) (pairs n)` with bounds `[α_m, β_m]`,
and converges linearly: `f (x n) - f xStar ≤ (1 - μ * α_m * η_min) ^ n * (f x₀ - f xStar)`. -/
@[main_result,
  cite nocedal2006 "Theorem 7.1 / Section 7.2, actual L-BFGS trajectory linear convergence",
  convergence (problem := smoothOptimization) (algorithm := newton)
    (mode := lastIterate) (rate := "Linear convergence O((1 - c)^n) for lbfgsInvOperator")]
theorem lbfgsTrajectory_linear_convergence
    {f : H → ℝ} {g : H → H} {γ η : ℕ → ℝ} {x₀ xStar : H}
    {μ L γ_min γ_max η_min : ℝ} (m : ℕ)
    (hμ : 0 < μ) (hL : μ ≤ L) (hγ_min : 0 < γ_min) (hη_min : 0 < η_min)
    (hf : ∀ z, HasFDerivAt f (innerSL ℝ (g z)) z)
    (hmono : ∀ u v : H, μ * ‖u - v‖ ^ 2 ≤ ⟪g u - g v, u - v⟫_ℝ)
    (hLip : LipschitzWith (Real.toNNReal L) g)
    (hg0 : g xStar = 0)
    (hγ : ∀ n, γ_min ≤ γ n ∧ γ n ≤ γ_max)
    (hη : ∀ n, η_min ≤ η n ∧
      η n ≤ lbfgsLowerBound μ L γ_min m / (L * lbfgsUpperBound μ L γ_max m ^ 2))
    (n : ℕ) :
    let traj := lbfgsTrajectory g m γ η x₀
    let x := fun k ↦ (traj k).1
    let pairs := fun k ↦ (traj k).2
    let Hinv := fun k ↦ lbfgsInvOperator (γ k) (pairs k)
    let α_m := lbfgsLowerBound μ L γ_min m
    let β_m := lbfgsUpperBound μ L γ_max m
    (pairs n).length ≤ m ∧
      (∀ v : H, α_m * ‖v‖ ^ 2 ≤ ⟪Hinv n v, v⟫_ℝ) ∧
      ‖Hinv n‖ ≤ β_m ∧
      f (x n) - f xStar ≤ (1 - μ * α_m * η_min) ^ n * (f x₀ - f xStar) := by
  intro traj x pairs Hinv α_m β_m
  have hL_pos : 0 < L := lt_of_lt_of_le hμ hL
  have hinv_inv : ∀ k : ℕ, (pairs k).length ≤ m ∧
      ∀ p ∈ pairs k, p.1 ≠ 0 ∧ μ * ‖p.1‖ ^ 2 ≤ ⟪p.2, p.1⟫_ℝ ∧
        ⟪p.2, p.1⟫_ℝ ≤ L * ‖p.1‖ ^ 2 ∧ ‖p.2‖ ≤ L * ‖p.1‖ := by
    intro k
    induction k with
    | zero => simp [pairs, traj, lbfgsTrajectory]
    | succ k ih =>
      rcases ih with ⟨hlen, hpairs⟩
      by_cases hs0 : -(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1)) = 0
      · have hpair_eq : pairs (k + 1) = pairs k := by
          change (lbfgsStepState g m (γ k) (η k) (traj k)).2 = (traj k).2
          unfold lbfgsStepState
          dsimp only
          simp only [hs0, ↓reduceIte]
        rw [hpair_eq]
        exact ⟨hlen, hpairs⟩
      · have hpair_eq : pairs (k + 1) =
            ((-(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1)),
              g ((traj k).1 + -(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1))) -
                g (traj k).1) :: pairs k).take m := by
          change (lbfgsStepState g m (γ k) (η k) (traj k)).2 = _
          unfold lbfgsStepState
          dsimp only
          simp only [hs0, ↓reduceIte]
          rfl
        rw [hpair_eq]
        refine ⟨List.length_take_le _ _, fun p hp ↦ ?_⟩
        have hmem := List.mem_of_mem_take hp
        rcases List.mem_cons.mp hmem with rfl | hrest
        · have hdiff : (traj k).1 + (-(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1))) -
              (traj k).1 = -(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1)) := by abel
          have hsec := secant_pair_bounds hL_pos.le hmono hLip (x := (traj k).1)
            (x' := (traj k).1 + -(η k • lbfgsInvOperator (γ k) (traj k).2 (g (traj k).1)))
            (by rw [hdiff]; exact hs0)
          simpa only [hdiff] using hsec
        · exact hpairs p hrest
  have hγ_max_pos : 0 < γ_max := lt_of_lt_of_le hγ_min ((hγ 0).1.trans (hγ 0).2)
  have hcond : ∀ k : ℕ,
      (∀ v : H, α_m * ‖v‖ ^ 2 ≤ ⟪Hinv k v, v⟫_ℝ) ∧ ‖Hinv k‖ ≤ β_m := by
    intro k
    have hγk_pos : 0 < γ k := lt_of_lt_of_le hγ_min (hγ k).1
    obtain ⟨hlow_k, hupp_k⟩ := lbfgs_uniform_posdef hμ hL hγk_pos (pairs k) (hinv_inv k).2
    refine ⟨fun v ↦ ?_, ?_⟩
    · have h1 : lbfgsLowerBound μ L γ_min m ≤ lbfgsLowerBound μ L γ_min (pairs k).length :=
        lbfgsLowerBound_antitone_length hμ hL_pos hγ_min (hinv_inv k).1
      have h2 : lbfgsLowerBound μ L γ_min (pairs k).length ≤
          lbfgsLowerBound μ L (γ k) (pairs k).length :=
        lbfgsLowerBound_mono_seed (hγ k).1 _
      calc α_m * ‖v‖ ^ 2
          ≤ lbfgsLowerBound μ L (γ k) (pairs k).length * ‖v‖ ^ 2 := by
            gcongr
            exact h1.trans h2
        _ ≤ ⟪Hinv k v, v⟫_ℝ := hlow_k v
    · have h1 : lbfgsUpperBound μ L (γ k) (pairs k).length ≤
          lbfgsUpperBound μ L γ_max (pairs k).length :=
        lbfgsUpperBound_mono_seed hμ (hγ k).2 _
      have h2 : lbfgsUpperBound μ L γ_max (pairs k).length ≤ lbfgsUpperBound μ L γ_max m :=
        lbfgsUpperBound_mono_length hμ hL_pos.le hγ_max_pos.le (hinv_inv k).1
      exact hupp_k.trans (h1.trans h2)
  have hα_pos : 0 < α_m := lbfgsLowerBound_pos' hμ hL_pos hγ_min m
  have hβ_pos : 0 < β_m := lbfgsUpperBound_pos' hμ hγ_max_pos m
  obtain ⟨_, hlb, hPL⟩ := strongly_monotone_pl_and_min hμ hf hmono hg0
  have hstep : ∀ k, x (k + 1) = x k - η k • (Hinv k (g (x k))) := by
    intro k
    dsimp only [x, traj, lbfgsTrajectory, lbfgsStepState]
    abel
  refine ⟨(hinv_inv n).1, (hcond n).1, (hcond n).2, ?_⟩
  exact lbfgs_linear_convergence hL_pos hμ hα_pos hβ_pos hη_min hf hLip hPL hlb
    (fun k v ↦ (hcond k).1 v) (fun k ↦ (hcond k).2) hstep hη n


end LBFGSTrajectory

end OptimizationDynamics
