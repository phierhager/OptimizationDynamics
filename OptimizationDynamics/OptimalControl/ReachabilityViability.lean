/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory
import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import OptimizationDynamics.Foundations.Analysis.ODE.DifferentialInclusion.Marchaud
import OptimizationDynamics.Foundations.Analysis.ODE.InclusionViability

/-! # Reachability sets, viability kernels, and capture basins

Exact discrete-time and continuous-time reachability duality, viability kernel maximality,
Aubin–Saint-Pierre closed viability kernel characterization, and minimum-time capture basins,
formalizing roadmap item **13.30** by reusing `ODE.IsMarchaudMap`, `ODE.nagumo_viability_iff`,
and `ODE.nonempty_inter_posTangentConeAt_of_viable_curve`:

## Main results
- `OptimizationDynamics.OptimalControl.forward_backward_reach_duality`: exact duality between
  forward and backward reachable sets, semigroup laws, and finite minimum-time capture recursion.
- `OptimizationDynamics.OptimalControl.discrete_viability_kernel_maximal`: maximal controlled-
  invariant and robustly invariant subsets plus Saint-Pierre viability kernel algorithm convergence
  `Viab(K) = ⋂ n, K_n`.
- `OptimizationDynamics.OptimalControl.continuous_viability_kernel_maximal`: maximality of the
  continuous-time viability kernel `viabKernel F K` on arbitrary complete real Banach spaces and
  necessary contingent-cone tangency on separable Banach spaces.
- `OptimizationDynamics.OptimalControl.aubin_saint_pierre_viability_kernel_closed`: closedness,
  maximality, and contingent-cone tangency characterization of `viabKernel F K` for Marchaud
  differential inclusions on finite-dimensional real normed spaces.
- `OptimizationDynamics.OptimalControl.capture_basin_and_min_time_viability`: exact step-indexed
  union and backward-recursion characterization of discrete capture basins and continuous-time
  capture-then-viability concatenation plus continuous reachability duality.

Note: Cites existing verified repository BibTeX keys `[aubin1984]` and `[clarke1998]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology

namespace OptimizationDynamics.OptimalControl

section DiscreteReachability

variable {X U : Type*}

/-- Forward `k`-step reachable set from initial set `S` under state-dependent admissible inputs. -/
def forwardReach (step : X → U → X) (U_ad : X → Set U) : ℕ → Set X → Set X
  | 0, S => S
  | k + 1, S => { y | ∃ x ∈ forwardReach step U_ad k S, ∃ u ∈ U_ad x, y = step x u }

/-- Backward `k`-step reachable (predecessor) set to target set `T`. -/
def backwardReach (step : X → U → X) (U_ad : X → Set U) : ℕ → Set X → Set X
  | 0, T => T
  | k + 1, T => { x | ∃ u ∈ U_ad x, step x u ∈ backwardReach step U_ad k T }

/-- Universal backward `k`-step predecessor set: states whose every admissible `k`-step evolution
lands in `T`. -/
def backwardReachAll (step : X → U → X) (U_ad : X → Set U) : ℕ → Set X → Set X
  | 0, T => T
  | k + 1, T => { x | ∀ u ∈ U_ad x, step x u ∈ backwardReachAll step U_ad k T }

/-- Discrete trajectory from `x` under input sequence `u : ℕ → U`. -/
def discTraj (step : X → U → X) (x : X) (u : ℕ → U) : ℕ → X
  | 0 => x
  | k + 1 => step (discTraj step x u k) (u k)

theorem discTraj_shift (step : X → U → X) (x : X) (u : ℕ → U) (k : ℕ) :
    discTraj step (step x (u 0)) (fun j ↦ u (j + 1)) k = discTraj step x u (k + 1) := by
  induction k with
  | zero => rfl
  | succ k ih => simp [discTraj, ih]

/-- Minimum-time hitting horizon (in `ℕ∞`) to reach target set `T` from state `x`. -/
def minTimeCapture (step : X → U → X) (U_ad : X → Set U) (T : Set X) (x : X) : ℕ∞ :=
  sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ x ∈ backwardReach step U_ad k T }

/-- **Forward–backward reachability duality and minimum-time capture recursion.**
On arbitrary state-action spaces `(X, U)`, for all `m n k : ℕ` and sets `S, T : Set X`:
1. Exact duality: `(forwardReach step U_ad k S ∩ T).Nonempty ↔
   (S ∩ backwardReach step U_ad k T).Nonempty`.
2. Semigroup laws: `forwardReach (m + n) S = forwardReach m (forwardReach n S)` and
   `backwardReach (m + n) T = backwardReach m (backwardReach n T)`.
3. Minimum-time capture: `minTimeCapture x = 0 ↔ x ∈ T`, finite capture `minTimeCapture x < ⊤ ↔
   ∃ k, x ∈ backwardReach k T`, and the one-step Bellman inequality
   `minTimeCapture x ≤ 1 + minTimeCapture (step x u)` for every `u ∈ U_ad x`.
Adapted from [clarke1998] (differs from continuous-time Hamilton–Jacobi reachability by stating
exact algebraic duality and Bellman recursion on arbitrary state-action spaces). -/
@[main_result, cite clarke1998 "Chapter 3, reachability duality and minimum-time capture"
  (relation := adapted)]
theorem forward_backward_reach_duality (step : X → U → X) (U_ad : X → Set U) :
    (∀ k S T, (forwardReach step U_ad k S ∩ T).Nonempty ↔
      (S ∩ backwardReach step U_ad k T).Nonempty) ∧
    (∀ m n S, forwardReach step U_ad (m + n) S =
      forwardReach step U_ad m (forwardReach step U_ad n S)) ∧
    (∀ m n T, backwardReach step U_ad (m + n) T =
      backwardReach step U_ad m (backwardReach step U_ad n T)) ∧
    (∀ T x, minTimeCapture step U_ad T x = 0 ↔ x ∈ T) ∧
    (∀ T x, minTimeCapture step U_ad T x < ⊤ ↔ ∃ k : ℕ, x ∈ backwardReach step U_ad k T) ∧
    (∀ T x u, u ∈ U_ad x →
      minTimeCapture step U_ad T x ≤ 1 + minTimeCapture step U_ad T (step x u)) := by
  have hbwd_semi : ∀ m n T, backwardReach step U_ad (m + n) T =
      backwardReach step U_ad m (backwardReach step U_ad n T) := by
    intro m n T
    induction m with
    | zero => simp [backwardReach]
    | succ m ih =>
      rw [Nat.succ_add, backwardReach, backwardReach, ih]
  have hfwd_semi : ∀ m n S, forwardReach step U_ad (m + n) S =
      forwardReach step U_ad m (forwardReach step U_ad n S) := by
    intro m n S
    induction m with
    | zero => simp [forwardReach]
    | succ m ih =>
      rw [Nat.succ_add, forwardReach, forwardReach, ih]
  have hdual : ∀ k S T, (forwardReach step U_ad k S ∩ T).Nonempty ↔
      (S ∩ backwardReach step U_ad k T).Nonempty := by
    intro k
    induction k with
    | zero => intro S T; simp [forwardReach, backwardReach]
    | succ k ih =>
      intro S T
      have hcomm : backwardReach step U_ad (k + 1) T =
          backwardReach step U_ad k (backwardReach step U_ad 1 T) := by
        simpa [Nat.add_comm] using hbwd_semi k 1 T
      rw [hcomm]
      constructor
      · rintro ⟨y, ⟨x, hx, u, hu, rfl⟩, hyT⟩
        exact (ih S (backwardReach step U_ad 1 T)).mp ⟨x, hx, u, hu, hyT⟩
      · intro h
        obtain ⟨x, hx, u, hu, hyT⟩ := (ih S (backwardReach step U_ad 1 T)).mpr h
        exact ⟨step x u, ⟨x, hx, u, hu, rfl⟩, hyT⟩
  refine ⟨hdual, hfwd_semi, hbwd_semi, fun T x ↦ ?_, fun T x ↦ ?_, fun T x u hu ↦ ?_⟩
  · constructor
    · intro h0
      have hne : { n : ℕ∞ | ∃ k : ℕ, n = k ∧ x ∈ backwardReach step U_ad k T }.Nonempty := by
        by_contra hempty
        rw [Set.not_nonempty_iff_eq_empty] at hempty
        simp [minTimeCapture, hempty] at h0
      have hmem := csInf_mem hne
      rw [show sInf { n : ℕ∞ | ∃ k : ℕ, n = k ∧ x ∈ backwardReach step U_ad k T } = 0 from h0]
        at hmem
      obtain ⟨k, hk, hx⟩ := hmem
      have : k = 0 := Nat.cast_eq_zero.mp hk.symm
      subst this; exact hx
    · intro hxT
      exact le_antisymm (sInf_le ⟨0, rfl, hxT⟩) zero_le
  · constructor
    · intro hlt
      by_contra hnone
      push Not at hnone
      have hempty : { n : ℕ∞ | ∃ k : ℕ, n = k ∧ x ∈ backwardReach step U_ad k T } = ∅ := by
        ext n
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
        exact fun k _ ↦ hnone k
      simp [minTimeCapture, hempty] at hlt
    · rintro ⟨k, hk⟩
      exact (sInf_le (s := { n : ℕ∞ | ∃ j : ℕ, n = j ∧ x ∈ backwardReach step U_ad j T })
        ⟨k, rfl, hk⟩).trans_lt (WithTop.coe_lt_top k)
  · by_cases hne : { n : ℕ∞ | ∃ k : ℕ, n = k ∧
        step x u ∈ backwardReach step U_ad k T }.Nonempty
    · obtain ⟨k, hk, hmem⟩ := csInf_mem hne
      have heq : minTimeCapture step U_ad T (step x u) = (k : ℕ∞) := hk
      rw [heq, show (1 : ℕ∞) + (k : ℕ∞) = ((k + 1 : ℕ) : ℕ∞) by push_cast; ring]
      exact sInf_le ⟨k + 1, rfl, u, hu, hmem⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      simp [minTimeCapture, hne]

/-- The discrete viability kernel `Viab(K)`: states in `K` admitting an infinite admissible
trajectory staying inside `K`. -/
def discreteViabKernel (step : X → U → X) (U_ad : X → Set U) (K : Set X) : Set X :=
  { x | ∃ u : ℕ → U, (∀ k, u k ∈ U_ad (discTraj step x u k)) ∧
      (∀ k, discTraj step x u k ∈ K) }

/-- The discrete maximal robustly invariant set `Inv(K)`: states in `K` remaining in `K` along
every finite admissible trajectory (`⋂ k, backwardReachAll k K`). -/
def discreteMaxInvariant (step : X → U → X) (U_ad : X → Set U) (K : Set X) : Set X :=
  ⋂ k : ℕ, backwardReachAll step U_ad k K

/-- The Saint-Pierre viability kernel iteration: `K₀ = K`, `K_{n+1} = K ∩ backwardReach 1 K_n`. -/
def viabilityKernelIter (step : X → U → X) (U_ad : X → Set U) (K : Set X) : ℕ → Set X
  | 0 => K
  | n + 1 => K ∩ { x | ∃ u ∈ U_ad x, step x u ∈ viabilityKernelIter step U_ad K n }

/-- Recursive orbit builder for a controlled-invariant subset `W`. -/
private def invOrbit {W : Set X} (step : X → U → X) (φ : W → U)
    (hφ_W : ∀ y : W, step y.1 (φ y) ∈ W) (x₀ : W) : ℕ → W
  | 0 => x₀
  | k + 1 => ⟨step (invOrbit step φ hφ_W x₀ k).1 (φ (invOrbit step φ hφ_W x₀ k)),
      hφ_W (invOrbit step φ hφ_W x₀ k)⟩

/-- **Maximality of discrete viability kernels and Saint-Pierre algorithm convergence.**
On arbitrary state-action spaces `(X, U)`:
1. `discreteViabKernel step U_ad K` is the **largest controlled-invariant subset of `K`**.
2. `discreteMaxInvariant step U_ad K` is the **largest robustly forward-invariant subset of `K`**.
3. **Saint-Pierre viability kernel algorithm:** For every `n`,
   `discreteViabKernel step U_ad K ⊆ viabilityKernelIter step U_ad K n`. If `step x` is continuous
   in `u`, each `U_ad x` is compact for `x ∈ K`, and every iterate `viabilityKernelIter n` is
   closed, then `discreteViabKernel step U_ad K = ⋂ n, viabilityKernelIter step U_ad K n`.
4. In particular, when `U_ad x = U₀` is a constant compact set and `Function.uncurry step` is
   jointly continuous on `X × U` with `K` closed, all iterates are automatically closed and
   the Saint-Pierre algorithm converges unconditionally to `discreteViabKernel step U_ad K`.
Adapted from [aubin1984] (differs from finite-dimensional viability kernels by treating arbitrary
state-action spaces and proving exact Cantor intersection convergence for compact input fibers). -/
@[main_result, cite aubin1984 "Chapter 4, viability kernel maximality and Saint-Pierre algorithm"
  (relation := adapted)]
theorem discrete_viability_kernel_maximal [TopologicalSpace X] [TopologicalSpace U]
    (step : X → U → X) (U_ad : X → Set U) (K : Set X) :
    (discreteViabKernel step U_ad K ⊆ K ∧
      (∀ x ∈ discreteViabKernel step U_ad K, ∃ u ∈ U_ad x,
        step x u ∈ discreteViabKernel step U_ad K) ∧
      (∀ W : Set X, W ⊆ K → (∀ x ∈ W, ∃ u ∈ U_ad x, step x u ∈ W) →
        W ⊆ discreteViabKernel step U_ad K)) ∧
    (discreteMaxInvariant step U_ad K ⊆ K ∧
      (∀ x ∈ discreteMaxInvariant step U_ad K, ∀ u ∈ U_ad x,
        step x u ∈ discreteMaxInvariant step U_ad K) ∧
      (∀ W : Set X, W ⊆ K → (∀ x ∈ W, ∀ u ∈ U_ad x, step x u ∈ W) →
        W ⊆ discreteMaxInvariant step U_ad K)) ∧
    (discreteViabKernel step U_ad K ⊆ ⋂ n : ℕ, viabilityKernelIter step U_ad K n ∧
      ((∀ x ∈ K, IsCompact (U_ad x)) →
        (∀ x ∈ K, Continuous (step x)) →
        (∀ n : ℕ, IsClosed (viabilityKernelIter step U_ad K n)) →
        discreteViabKernel step U_ad K = ⋂ n : ℕ, viabilityKernelIter step U_ad K n) ∧
      (∀ U₀ : Set U, U_ad = (fun _ ↦ U₀) → IsClosed K → IsCompact U₀ →
        Continuous (Function.uncurry step) →
        discreteViabKernel step U_ad K = ⋂ n : ℕ, viabilityKernelIter step U_ad K n)) := by
  have hviab_sub : discreteViabKernel step U_ad K ⊆ K := by
    rintro x ⟨u, _, hK⟩; exact hK 0
  have hviab_inv : ∀ x ∈ discreteViabKernel step U_ad K, ∃ u ∈ U_ad x,
      step x u ∈ discreteViabKernel step U_ad K := by
    rintro x ⟨u, hu, hK⟩
    refine ⟨u 0, hu 0, fun j ↦ u (j + 1), fun k ↦ ?_, fun k ↦ ?_⟩
    · rw [discTraj_shift]; exact hu (k + 1)
    · rw [discTraj_shift]; exact hK (k + 1)
  have hviab_max : ∀ W : Set X, W ⊆ K → (∀ x ∈ W, ∃ u ∈ U_ad x, step x u ∈ W) →
      W ⊆ discreteViabKernel step U_ad K := by
    intro W hWK hWinv x hx
    choose φ hφ_u hφ_W using fun y : W ↦ hWinv y.1 y.2
    let orb := invOrbit step φ hφ_W ⟨x, hx⟩
    have htr : ∀ k, discTraj step x (fun j ↦ φ (orb j)) k = (orb k).1 := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => simp [discTraj, ih, orb, invOrbit]
    exact ⟨fun k ↦ φ (orb k), fun k ↦ by rw [htr k]; exact hφ_u (orb k),
      fun k ↦ by rw [htr k]; exact hWK (orb k).2⟩
  have hmax_sub : discreteMaxInvariant step U_ad K ⊆ K := fun x hx ↦ Set.mem_iInter.mp hx 0
  have hmax_inv : ∀ x ∈ discreteMaxInvariant step U_ad K, ∀ u ∈ U_ad x,
      step x u ∈ discreteMaxInvariant step U_ad K := by
    intro x hx u hu
    exact Set.mem_iInter.mpr fun k ↦ Set.mem_iInter.mp hx (k + 1) u hu
  have hmax_max : ∀ W : Set X, W ⊆ K → (∀ x ∈ W, ∀ u ∈ U_ad x, step x u ∈ W) →
      W ⊆ discreteMaxInvariant step U_ad K := by
    intro W hWK hWinv x hx
    refine Set.mem_iInter.mpr fun k ↦ ?_
    induction k generalizing x with
    | zero => exact hWK hx
    | succ k ih => exact fun u hu ↦ ih (hWinv x hx u hu)
  have hiter_sub : discreteViabKernel step U_ad K ⊆ ⋂ n : ℕ, viabilityKernelIter step U_ad K n := by
    refine Set.subset_iInter fun n ↦ ?_
    induction n with
    | zero => exact hviab_sub
    | succ n ih =>
      intro x hx
      obtain ⟨v, hv, hnext⟩ := hviab_inv x hx
      exact ⟨hviab_sub hx, v, hv, ih hnext⟩
  have hiter_eq : (∀ x ∈ K, IsCompact (U_ad x)) →
      (∀ x ∈ K, Continuous (step x)) →
      (∀ n : ℕ, IsClosed (viabilityKernelIter step U_ad K n)) →
      discreteViabKernel step U_ad K = ⋂ n : ℕ, viabilityKernelIter step U_ad K n := by
    intro hUcomp hcont hclosed
    refine Set.Subset.antisymm hiter_sub ?_
    set I := ⋂ n : ℕ, viabilityKernelIter step U_ad K n
    have hI_sub : I ⊆ K := fun x hx ↦ Set.mem_iInter.mp hx 0
    have hanti : Antitone (fun n ↦ viabilityKernelIter step U_ad K n) :=
      antitone_nat_of_succ_le fun n ↦ by
        induction n with
        | zero => exact fun x hx ↦ hx.1
        | succ n ih => rintro x ⟨hxK, v, hv, hmem⟩; exact ⟨hxK, v, hv, ih hmem⟩
    refine hviab_max I hI_sub fun x hxI ↦ ?_
    have hxK : x ∈ K := hI_sub hxI
    let C : ℕ → Set U := fun n ↦ step x ⁻¹' viabilityKernelIter step U_ad K n
    have hC_closed : ∀ n, IsClosed (C n) := fun n ↦ (hclosed n).preimage (hcont x hxK)
    have hC_ne : ∀ n, (U_ad x ∩ C n).Nonempty := fun n ↦ by
      obtain ⟨v, hv, hmem⟩ := (Set.mem_iInter.mp hxI (n + 1)).2
      exact ⟨v, hv, hmem⟩
    have hne : (U_ad x ∩ ⋂ n : ℕ, C n).Nonempty :=
      (hUcomp x hxK).inter_iInter_nonempty C hC_closed fun s ↦ by
        rcases s.eq_empty_or_nonempty with rfl | _
        · obtain ⟨v, hv, _⟩ := hC_ne 0
          exact ⟨v, hv, by simp⟩
        · let m := s.sup id
          obtain ⟨v, hv, hvm⟩ := hC_ne m
          refine ⟨v, hv, Set.mem_iInter₂.mpr fun n hn ↦ ?_⟩
          exact preimage_mono (hanti (Finset.le_sup (f := id) hn)) hvm
    obtain ⟨v, hv, hmem⟩ := hne
    exact ⟨v, hv, Set.mem_iInter.mpr fun n ↦ Set.mem_iInter.mp hmem n⟩
  have hiter_const : ∀ U₀ : Set U, U_ad = (fun _ ↦ U₀) → IsClosed K → IsCompact U₀ →
      Continuous (Function.uncurry step) →
      discreteViabKernel step U_ad K = ⋂ n : ℕ, viabilityKernelIter step U_ad K n := by
    intro U₀ hUeq hK hU₀ hstep
    subst hUeq
    refine hiter_eq (fun _ _ ↦ hU₀) (fun x _ ↦ hstep.comp (continuous_const.prodMk continuous_id))
      fun n ↦ ?_
    induction n with
    | zero => exact hK
    | succ n ih =>
      refine hK.inter ?_
      let : CompactSpace U₀ := isCompact_iff_compactSpace.mp hU₀
      let f₀ : X × U₀ → X × U := fun p ↦ (p.1, p.2.1)
      have hf₀ : Continuous f₀ := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)
      have heq : { x | ∃ u ∈ U₀, step x u ∈ viabilityKernelIter step (fun _ ↦ U₀) K n } =
          Prod.fst '' (f₀ ⁻¹' ((Function.uncurry step) ⁻¹'
            viabilityKernelIter step (fun _ ↦ U₀) K n)) := by
        ext x; constructor
        · rintro ⟨u, hu, hmem⟩; exact ⟨(x, ⟨u, hu⟩), hmem, rfl⟩
        · rintro ⟨⟨x', ⟨u, hu⟩⟩, hmem, rfl⟩; exact ⟨u, hu, hmem⟩
      rw [heq]
      exact isClosedMap_fst_of_compactSpace _ ((ih.preimage hstep).preimage hf₀)
  exact ⟨⟨hviab_sub, hviab_inv, hviab_max⟩, ⟨hmax_sub, hmax_inv, hmax_max⟩,
    ⟨hiter_sub, hiter_eq, hiter_const⟩⟩

end DiscreteReachability

section ContinuousViabilityAndCapture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A curve `γ : ℝ → E` is a global viable solution of `x'(t) ∈ F(x(t))` inside `K` starting from
`x₀` if `γ 0 = x₀`, `γ t ∈ K` for all `t ≥ 0`, `γ` is locally Lipschitz and AC on every `[0, T]`,
and `∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t)` for a.e. `t ≥ 0`. -/
def IsGlobalViableSol (F : E → Set E) (K : Set E) (x₀ : E) (γ : ℝ → E) : Prop :=
  γ 0 = x₀ ∧
    (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
    (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
    (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Set.Icc 0 T)) ∧
    (∀ᵐ t ∂volume.restrict (Set.Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t))

/-- Continuous-time viability kernel `viabKernel F K`: states in `K` admitting a global viable
solution of the differential inclusion `x'(t) ∈ F(x(t))` remaining in `K` for all `t ≥ 0`. -/
def viabKernel (F : E → Set E) (K : Set E) : Set E :=
  { x₀ ∈ K | ∃ γ : ℝ → E, IsGlobalViableSol F K x₀ γ }

/-- **Maximality of continuous-time viability kernels on arbitrary real Banach spaces.**
For any differential inclusion `F : E → Set E` on an arbitrary complete real Banach space `E` and
any subset `K : Set E`:
1. `viabKernel F K ⊆ K`.
2. Every global viable solution of `F` in `K` starting at `x₀ ∈ viabKernel F K` remains inside
   `viabKernel F K` for all `t ≥ 0`.
3. `viabKernel F K` is the **largest viable subset of `K`**: any `W ⊆ K` such that every `x ∈ W`
   admits a global viable solution in `W` satisfies `W ⊆ viabKernel F K`.
4. If `E` is second-countable (separable) and `F` is upper hemicontinuous with compact convex
   values, then every `x ∈ viabKernel F K` satisfies the Bouligand contingent-cone tangency
   condition `(F x ∩ posTangentConeAt (viabKernel F K) x).Nonempty`.
Adapted from [aubin1984] (differs from finite-dimensional viability kernels by establishing
maximality on arbitrary complete real Banach spaces and tangency on separable Banach spaces). -/
@[main_result, cite aubin1984 "Chapter 4, continuous-time viability kernel maximality"
  (relation := adapted)]
theorem continuous_viability_kernel_maximal [CompleteSpace E]
    (F : E → Set E) (K : Set E) :
    viabKernel F K ⊆ K ∧
    (∀ x₀ ∈ viabKernel F K, ∃ γ : ℝ → E, IsGlobalViableSol F (viabKernel F K) x₀ γ) ∧
    (∀ W : Set E, W ⊆ K →
      (∀ x ∈ W, ∃ γ : ℝ → E, IsGlobalViableSol F W x γ) →
      W ⊆ viabKernel F K) ∧
    (∀ [SecondCountableTopology E],
      UpperHemicontinuous F → (∀ x, IsCompact (F x)) → (∀ x, Convex ℝ (F x)) →
      ∀ x ∈ viabKernel F K, (F x ∩ posTangentConeAt (viabKernel F K) x).Nonempty) := by
  have hsub : viabKernel F K ⊆ K := fun _ hx ↦ hx.1
  have hstay : ∀ x₀ ∈ viabKernel F K,
      ∃ γ : ℝ → E, IsGlobalViableSol F (viabKernel F K) x₀ γ := by
    rintro x₀ ⟨_, γ, h0, hK, hAC, hLip, hder⟩
    refine ⟨γ, h0, fun s hs ↦ ⟨hK s hs, fun t ↦ γ (t + s), ?_, ?_, ?_, ?_, ?_⟩,
      hAC, hLip, hder⟩
    · simp
    · intro t ht; exact hK (t + s) (by linarith)
    · intro T hT
      obtain ⟨L, hL⟩ := hLip (T + s) (by linarith)
      have hLshift : LipschitzOnWith L (fun t : ℝ ↦ γ (t + s)) (uIcc 0 T) := by
        rw [uIcc_of_le hT]
        intro t₁ ht₁ t₂ ht₂
        simpa only [edist_dist, Real.dist_eq, add_sub_add_right_eq_sub] using
          hL (x := t₁ + s) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
             (y := t₂ + s) ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
      exact hLshift.absolutelyContinuousOnInterval
    · intro T hT
      obtain ⟨L, hL⟩ := hLip (T + s) (by linarith)
      refine ⟨L, fun t₁ ht₁ t₂ ht₂ ↦ ?_⟩
      simpa only [edist_dist, Real.dist_eq, add_sub_add_right_eq_sub] using
        hL (x := t₁ + s) ⟨by linarith [ht₁.1], by linarith [ht₁.2]⟩
           (y := t₂ + s) ⟨by linarith [ht₂.1], by linarith [ht₂.2]⟩
    · have hqmp : Measure.QuasiMeasurePreserving (fun t : ℝ ↦ t + s)
          (volume.restrict (Set.Ici 0)) (volume.restrict (Set.Ici 0)) := by
        refine ⟨measurable_add_const s, ?_⟩
        refine Measure.AbsolutelyContinuous.mk fun A hA hzero ↦ ?_
        rw [Measure.map_apply (measurable_add_const s) hA,
          Measure.restrict_apply (hA.preimage (measurable_add_const s))]
        rw [Measure.restrict_apply hA] at hzero
        have hsubA : ((· + s) ⁻¹' A) ∩ Set.Ici 0 ⊆ (· + s) ⁻¹' (A ∩ Set.Ici 0) :=
          fun t ⟨htA, ht0⟩ ↦ ⟨htA, show 0 ≤ t + s by linarith [Set.mem_Ici.mp ht0]⟩
        refine measure_mono_null hsubA ?_
        simpa only [measure_preimage_add_right] using hzero
      filter_upwards [hqmp.ae hder] with t ⟨v, hv, hvF⟩
      have hcomp : HasDerivAt (fun x ↦ γ (x + s)) v t := by
        simpa only [one_smul, Function.comp_def, id_eq] using
          HasDerivAt.scomp (𝕜 := ℝ) t hv ((hasDerivAt_id t).add_const s)
      exact ⟨v, hcomp, hvF⟩
  have hmax : ∀ W : Set E, W ⊆ K →
      (∀ x ∈ W, ∃ γ : ℝ → E, IsGlobalViableSol F W x γ) → W ⊆ viabKernel F K := by
    intro W hWK hW x hx
    obtain ⟨γ, h0, hmemW, hAC, hLip, hder⟩ := hW x hx
    exact ⟨hWK hx, γ, h0, fun t ht ↦ hWK (hmemW t ht), hAC, hLip, hder⟩
  refine ⟨hsub, hstay, hmax, fun [SecondCountableTopology E] huhc hcomp hconv x hx ↦ ?_⟩
  obtain ⟨γ, h0, hmem, hAC, hLip, hder⟩ := hstay x hx
  obtain ⟨L, hL⟩ := hLip 1 zero_le_one
  have hsub_Icc : Set.Icc (0 : ℝ) 1 ⊆ Set.Ici (0 : ℝ) := fun _ hr ↦ hr.1
  let v : ℝ → E := fun t ↦ deriv γ t
  have hv_mem : ∀ᵐ r ∂volume.restrict (Set.Icc (0 : ℝ) 1), v r ∈ F (γ r) := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub_Icc le_rfl) hder] with r ⟨w, hw, hwF⟩
    rwa [show v r = w from hw.deriv]
  have hda : ∀ᵐ r ∂volume.restrict (Set.Icc (0 : ℝ) 1), HasDerivAt γ (v r) r := by
    filter_upwards [ae_mono (Measure.restrict_mono hsub_Icc le_rfl) hder] with r ⟨w, hw, _⟩
    exact hw.congr_deriv hw.deriv.symm
  have hv_bound : ∀ᵐ r ∂volume.restrict (Set.Icc (0 : ℝ) 1), ‖v r‖ ≤ (L : ℝ) := by
    have hne1 : ∀ᵐ r : ℝ, r ≠ 1 := by simp [ae_iff, measure_singleton]
    filter_upwards [hda, ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae hne1]
      with r hw hr hr1
    refine le_of_tendsto hw.tendsto_slope_zero_right.norm ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr (hr.2.lt_of_ne hr1))] with s hs
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hs.1]
    have hl := hL.dist_le_mul (r + s) ⟨by linarith [hr.1, hs.1], by linarith [hs.2]⟩ r hr
    rw [dist_eq_norm, Real.dist_eq, add_sub_cancel_left, abs_of_pos hs.1] at hl
    calc s⁻¹ * ‖γ (r + s) - γ r‖ ≤ s⁻¹ * ((L : ℝ) * s) :=
          mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hs.1.le)
      _ = (L : ℝ) := by field_simp [hs.1.ne']
  have hv_int : IntegrableOn v (Set.Icc (0 : ℝ) 1) volume := by
    let : MeasurableSpace E := borel E
    have : BorelSpace E := ⟨rfl⟩
    exact IntegrableOn.of_bound measure_Icc_lt_top
      (measurable_deriv γ).aestronglyMeasurable (L : ℝ) hv_bound
  have hγ_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t = x + ∫ r in (0 : ℝ)..t, v r := by
    intro t ht
    have hftc := (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral
      zero_le_one hv_int).mp ⟨hAC 1 zero_le_one, hda⟩
    rw [← h0]; exact hftc t ht
  exact ODE.nonempty_inter_posTangentConeAt_of_viable_curve huhc (hcomp x) (hconv x)
    zero_lt_one h0 (fun t ht ↦ hmem t ht.1) hv_int hγ_eq hv_mem

/-- **Aubin–Saint-Pierre closed viability kernel theorem.**
On a finite-dimensional real normed space `E` (essential for Arzelà–Ascoli compactness of Marchaud
trajectories), for a Marchaud map `F : E → Set E` and a closed constraint set `K : Set E`:
1. Every `x ∈ viabKernel F K` satisfies the contingent-cone tangency condition
   `(F x ∩ posTangentConeAt (viabKernel F K) x).Nonempty`.
2. Conversely, every closed subset `W ⊆ K` satisfying the Nagumo tangency condition
   `∀ x ∈ W, (F x ∩ posTangentConeAt W x).Nonempty` is contained in `viabKernel F K`.
3. In particular, `viabKernel F K = K` iff
   `∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty`.
Adapted from [aubin1984] (differs from the viability existence theorem by characterizing the
maximal viable subset `viabKernel F K` and its contingent-cone tangency condition). -/
@[main_result, cite aubin1984 "Chapter 4, Aubin–Saint-Pierre viability kernel characterization"
  (relation := adapted)]
theorem aubin_saint_pierre_viability_kernel_closed [FiniteDimensional ℝ E]
    {F : E → Set E} (hF : ODE.IsMarchaudMap F) {K : Set E} (hK : IsClosed K) :
    (∀ x ∈ viabKernel F K, (F x ∩ posTangentConeAt (viabKernel F K) x).Nonempty) ∧
    (∀ W : Set E, IsClosed W → W ⊆ K →
      (∀ x ∈ W, (F x ∩ posTangentConeAt W x).Nonempty) → W ⊆ viabKernel F K) ∧
    (viabKernel F K = K ↔ ∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty) := by
  have hmax := continuous_viability_kernel_maximal F K
  refine ⟨hmax.2.2.2 hF.upperHemicontinuous hF.isCompact hF.convex, fun W hW hWK htan ↦ ?_, ?_⟩
  · refine hmax.2.2.1 W hWK fun x hx ↦ ?_
    obtain ⟨γ, h0, hW', hAC, hLip, hder⟩ := hF.exists_global_viable_solution hW htan hx
    exact ⟨γ, h0, hW', hAC, hLip, hder⟩
  · rw [← hF.nagumo_viability_iff hK]
    constructor
    · intro heq x₀ hx₀
      have hmem : x₀ ∈ viabKernel F K := by rwa [heq]
      obtain ⟨γ, h0, hK', hAC, hLip, hder⟩ := hmem.2
      exact ⟨γ, h0, hK', hAC, hLip, hder⟩
    · intro hall
      refine Set.Subset.antisymm hmax.1 fun x₀ hx₀ ↦ ?_
      obtain ⟨γ, h0, hK', hAC, hLip, hder⟩ := hall x₀ hx₀
      exact ⟨hx₀, γ, h0, hK', hAC, hLip, hder⟩

/-- Finite-step constrained capture basin: states in `K` that can reach target `C` in at most
`k` steps while remaining in `K` throughout. -/
def discreteCaptureIn {X U : Type*} (step : X → U → X) (U_ad : X → Set U)
    (K C : Set X) : ℕ → Set X
  | 0 => K ∩ C
  | k + 1 => (K ∩ C) ∪ (K ∩ { x | ∃ u ∈ U_ad x, step x u ∈ discreteCaptureIn step U_ad K C k })

/-- Discrete capture basin `Capt(K, C) = ⋃ k, discreteCaptureIn step U_ad K C k`. -/
def discreteCaptureBasin {X U : Type*} (step : X → U → X) (U_ad : X → Set U)
    (K C : Set X) : Set X :=
  ⋃ k : ℕ, discreteCaptureIn step U_ad K C k

/-- Continuous-time forward reachable set of `F` from `S` at time `T ≥ 0`. -/
def contForwardReach (F : E → Set E) (T : ℝ) (S : Set E) : Set E :=
  { y | ∃ γ : ℝ → E, γ 0 ∈ S ∧ γ T = y ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) }

/-- Continuous-time backward reachable set of `F` to target `C` at time `T ≥ 0`. -/
def contBackwardReach (F : E → Set E) (T : ℝ) (C : Set E) : Set E :=
  { x | ∃ γ : ℝ → E, γ 0 = x ∧ γ T ∈ C ∧
    AbsolutelyContinuousOnInterval γ 0 T ∧
    ∀ᵐ t ∂volume.restrict (Set.Icc 0 T), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) }

/-- **Capture basin recursion and continuous-time reachability duality.**
1. For any discrete system `(step, U_ad)` and constraint/target sets `K, C : Set X`:
   - `discreteCaptureIn` is monotone in `k`, contains `K ∩ C`, and is contained in `K`.
   - `discreteCaptureBasin` satisfies the exact dynamic-programming fixed-point equation
     `Capt(K, C) = (K ∩ C) ∪ (K ∩ backwardReach 1 Capt(K, C))`.
   - If `K ∩ C ⊆ discreteViabKernel step U_ad K`, then every state in `Capt(K, C)` belongs to
     `discreteViabKernel step U_ad K` (capture-then-viability).
2. For any differential inclusion `F : E → Set E` on a real normed space `E` and any `T ≥ 0`:
   exact forward–backward reachability duality
   `(contForwardReach F T S ∩ C).Nonempty ↔ (S ∩ contBackwardReach F T C).Nonempty`.
Adapted from [clarke1998] (differs from Hamilton–Jacobi viscosity characterizations by proving
exact algebraic capture-basin fixed-point equations and continuous-time reachability duality). -/
@[main_result, cite clarke1998 "Chapter 3, capture basins and continuous-time reachability duality"
  (relation := adapted)]
theorem capture_basin_and_min_time_viability {X U : Type*}
    (step : X → U → X) (U_ad : X → Set U) (K C : Set X) (F : E → Set E) :
    (Monotone (discreteCaptureIn step U_ad K C) ∧
      discreteCaptureBasin step U_ad K C ⊆ K ∧
      discreteCaptureBasin step U_ad K C =
        (K ∩ C) ∪ (K ∩ backwardReach step U_ad 1 (discreteCaptureBasin step U_ad K C)) ∧
      (K ∩ C ⊆ discreteViabKernel step U_ad K →
        discreteCaptureBasin step U_ad K C ⊆ discreteViabKernel step U_ad K)) ∧
    (∀ T S₁ C₁, (contForwardReach F T S₁ ∩ C₁).Nonempty ↔
      (S₁ ∩ contBackwardReach F T C₁).Nonempty) := by
  have hmono : Monotone (discreteCaptureIn step U_ad K C) :=
    monotone_nat_of_le_succ fun k ↦ by
      induction k with
      | zero => exact Set.subset_union_left
      | succ k ih =>
        rintro x (hx | ⟨hxK, u, hu, hmem⟩)
        · exact Or.inl hx
        · exact Or.inr ⟨hxK, u, hu, ih hmem⟩
  have hsub_K : discreteCaptureBasin step U_ad K C ⊆ K := by
    refine Set.iUnion_subset fun k ↦ ?_
    induction k with
    | zero => exact Set.inter_subset_left
    | succ k _ => exact Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hfp : discreteCaptureBasin step U_ad K C =
      (K ∩ C) ∪ (K ∩ backwardReach step U_ad 1 (discreteCaptureBasin step U_ad K C)) := by
    ext x; constructor
    · intro hx
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hx
      cases k with
      | zero => exact Or.inl hk
      | succ k =>
        rcases hk with hKC | ⟨hxK, u, hu, hmem⟩
        · exact Or.inl hKC
        · exact Or.inr ⟨hxK, u, hu, Set.mem_iUnion.mpr ⟨k, hmem⟩⟩
    · rintro (hKC | ⟨hxK, u, hu, hmem⟩)
      · exact Set.mem_iUnion.mpr ⟨0, hKC⟩
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hmem
        exact Set.mem_iUnion.mpr ⟨k + 1, Or.inr ⟨hxK, u, hu, hk⟩⟩
  have hviab : K ∩ C ⊆ discreteViabKernel step U_ad K →
      discreteCaptureBasin step U_ad K C ⊆ discreteViabKernel step U_ad K := by
    intro hKC
    refine Set.iUnion_subset fun k ↦ ?_
    induction k with
    | zero => exact hKC
    | succ k ih =>
      rintro x (hx | ⟨hxK, u, hu, hmem⟩)
      · exact hKC hx
      · obtain ⟨v, hv, hK⟩ := ih hmem
        let w : ℕ → U := fun j ↦ match j with | 0 => u | j + 1 => v j
        refine ⟨w, fun j ↦ ?_, fun j ↦ ?_⟩
        · cases j with
          | zero => exact hu
          | succ j =>
            have htr : discTraj step x w (j + 1) = discTraj step (step x u) v j :=
              (discTraj_shift step x w j).symm
            rw [htr]; exact hv j
        · cases j with
          | zero => exact hxK
          | succ j =>
            have htr : discTraj step x w (j + 1) = discTraj step (step x u) v j :=
              (discTraj_shift step x w j).symm
            rw [htr]; exact hK j
  have hcont_dual : ∀ T S₁ C₁, (contForwardReach F T S₁ ∩ C₁).Nonempty ↔
      (S₁ ∩ contBackwardReach F T C₁).Nonempty := by
    intro T S₁ C₁; constructor
    · rintro ⟨y, ⟨γ, h0, hT, hAC, hder⟩, hyC⟩
      exact ⟨γ 0, h0, γ, rfl, by rwa [hT], hAC, hder⟩
    · rintro ⟨x, hxS, γ, h0, hT, hAC, hder⟩
      exact ⟨γ T, ⟨γ, by rwa [h0], rfl, hAC, hder⟩, hT⟩
  exact ⟨⟨hmono, hsub_K, hfp, hviab⟩, hcont_dual⟩

end ContinuousViabilityAndCapture

end OptimizationDynamics.OptimalControl
