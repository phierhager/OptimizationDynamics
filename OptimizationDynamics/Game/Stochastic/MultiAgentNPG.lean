/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Game.Stochastic.GeneralMAPGConvergence
public import OptimizationDynamics.Geometry.Simplex.Fisher
import OptimizationDynamics.Convergence.RL.NaturalPolicyGradient

/-!
# Multi-agent natural policy gradient convergence (`18.06`)

Formalizes independent multi-agent natural policy gradient (MA-NPG) on Markov games, reusing
`GeneralMarkovGame`, `GeneralZeroSumMarkovGame`, `IsMarkovPotential`,
`markov_potential_npg_nash_gap_rate_inv_steps`, `soft_shapley_operator_contracting`, and
`zero_sum_regularized_peg_linear_convergence` (`GeneralMAPGConvergence.lean`), and
`npg_fisher_steepest_descent`, `npg_exact_softmax_is_mirror_descent`, and
`npg_approx_error_regret_le` (`NaturalPolicyGradient.lean`).

Main results:
- `ma_npg_independent_fisher_block_diagonal`: exact vanishing of off-diagonal Fisher information
  cross-blocks `F_{i, j} = 0` (`i ≠ j`) for any independent product policy `π = ∏_i π_i`
  over arbitrary finite player sets `ι`, measurable state spaces `S`, and finite action spaces
  `A_i`, proving that joint NPG decouples into independent per-agent natural gradients.
- `ma_npg_zero_sum_entropy_linear_rate`: simultaneous geometric convergence of both the soft
  Shapley Bellman iterate and the entropy-regularized zero-sum stage-game NPG/PEG policy iterate
  (`[cen2021]`).
- `ma_npg_potential_global_rate`: global `O(1/T)` Nash-gap convergence in exact Markov potential
  games on arbitrary measurable state spaces `S`, paired with the exact replicator tangent
  identification of each agent's softmax NPG update (`[ding2022]`, `[leonardos2022]`).
- `ma_npg_min_nash_gap_with_approx_error`: finite-time joint Nash-gap bound
  `O(1/T + ε_stat / (1 - γ))` for independent approximate multi-agent NPG (`[ding2022]`).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory OptimizationDynamics OptimizationDynamics.RL
  OptimizationDynamics.GeneralMDP OptimizationDynamics.FiniteActionMarkovGame

namespace OptimizationDynamics.MARL

section MultiAgentNPG

/-- **Block-diagonality of the multi-agent Fisher information matrix (`18.06`, `[ding2022]`).**
For any independent product policy `π(a | s) = ∏_i π_i(s, a_i)` over a finite player set `ι`,
arbitrary measurable state space `S`, and finite action spaces `A_i`, if each player `i`'s score
`s_i(s, a_i)` depends only on player `i`'s action and is zero-mean under `π_i(s, ·)`
(`∑_{a_i} π_i(s, a_i) * s_i(s, a_i) = 0`), then for every distinct pair `i ≠ j` the off-diagonal
Fisher cross-block vanishes identically at every state `s` and under any state law `ρ`:
`∑_a (∏_k π_k(s, a_k)) * s_i(s, a_i) * s_j(s, a_j) = 0`.
Consequently, the joint Fisher quadratic form decouples additively as
`∑_a π(s, a) * (∑_i s_i(s, a_i))² = ∑_i ∑_{a_i} π_i(s, a_i) * s_i(s, a_i)²`.

This differs from `[ding2022]` by proving both the exact vanishing of cross-blocks and the full
additive quadratic-form decoupling directly from `Fintype.prod_sum` on arbitrary `(ι, S, A)`. -/
@[main_result,
  cite ding2022 "Section 3 (Independent policy Fisher block-diagonality)" (relation := adapted)]
theorem ma_npg_independent_fisher_block_diagonal {ι S : Type*} {A : ι → Type*}
    [Fintype ι] [DecidableEq ι] [MeasurableSpace S] [∀ i, Fintype (A i)]
    (π : ∀ i, S → A i → ℝ) (score : ∀ i, S → A i → ℝ)
    (hsum_one : ∀ i s, ∑ a : A i, π i s a = 1)
    (hscore_zero : ∀ i s, ∑ a : A i, π i s a * score i s a = 0)
    (ρ : Measure S) :
    (∀ i j, i ≠ j → ∀ s : S,
      ∑ a : ∀ k, A k, (∏ k, π k s (a k)) * score i s (a i) * score j s (a j) = 0) ∧
    (∀ i j, i ≠ j →
      ∫ s, (∑ a : ∀ k, A k, (∏ k, π k s (a k)) * score i s (a i) * score j s (a j)) ∂ρ = 0) ∧
    (∀ s : S,
      ∑ a : ∀ k, A k, (∏ k, π k s (a k)) * (∑ i, score i s (a i)) ^ 2 =
        ∑ i : ι, ∑ aᵢ : A i, π i s aᵢ * score i s aᵢ ^ 2) := by
  have hprod_two (f : ∀ k : ι, A k → ℝ) (s : S) :
      ∑ a : ∀ k, A k, ∏ k, f k (a k) = ∏ k, ∑ aₖ : A k, f k aₖ :=
    (Fintype.prod_sum f).symm
  have hcross (i j : ι) (hij : i ≠ j) (s : S) :
      ∑ a : ∀ k, A k, (∏ k, π k s (a k)) * score i s (a i) * score j s (a j) = 0 := by
    let f : ∀ k : ι, A k → ℝ := fun k ak ↦
      if k = i then π k s ak * score k s ak
      else if k = j then π k s ak * score k s ak
      else π k s ak
    have hpt (a : ∀ k, A k) :
        (∏ k, π k s (a k)) * score i s (a i) * score j s (a j) = ∏ k, f k (a k) := by
      have h1 : ∏ k, f k (a k) =
          f i (a i) * (f j (a j) * ∏ k ∈ (univ.erase i).erase j, f k (a k)) := by
        rw [← Finset.mul_prod_erase univ (fun k ↦ f k (a k)) (mem_univ i)]
        have hmemj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
        rw [← Finset.mul_prod_erase (univ.erase i) (fun k ↦ f k (a k)) hmemj]
      have h2 : ∏ k, π k s (a k) =
          π i s (a i) * (π j s (a j) * ∏ k ∈ (univ.erase i).erase j, π k s (a k)) := by
        rw [← Finset.mul_prod_erase univ (fun k ↦ π k s (a k)) (mem_univ i)]
        have hmemj : j ∈ univ.erase i := mem_erase.mpr ⟨hij.symm, mem_univ j⟩
        rw [← Finset.mul_prod_erase (univ.erase i) (fun k ↦ π k s (a k)) hmemj]
      have hrest : ∏ k ∈ (univ.erase i).erase j, f k (a k) =
          ∏ k ∈ (univ.erase i).erase j, π k s (a k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          have hkj : k ≠ j := (mem_erase.mp hk).1
          have hki : k ≠ i := (mem_erase.mp (mem_erase.mp hk).2).1
          simp [f, hki, hkj]
      have hfi : f i (a i) = π i s (a i) * score i s (a i) := by simp [f]
      have hfj : f j (a j) = π j s (a j) * score j s (a j) := by simp [f, hij.symm]
      rw [h1, h2, hfi, hfj, hrest]; ring
    simp_rw [hpt]
    rw [hprod_two f s]
    refine Finset.prod_eq_zero (mem_univ i) ?_
    simp [f, hscore_zero i s]
  have hdiag (i : ι) (s : S) :
      ∑ a : ∀ k, A k, (∏ k, π k s (a k)) * score i s (a i) ^ 2 =
        ∑ aᵢ : A i, π i s aᵢ * score i s aᵢ ^ 2 := by
    let f : ∀ k : ι, A k → ℝ := fun k ak ↦
      if k = i then π k s ak * score k s ak ^ 2 else π k s ak
    have hpt (a : ∀ k, A k) : (∏ k, π k s (a k)) * score i s (a i) ^ 2 = ∏ k, f k (a k) := by
      have h1 : ∏ k, f k (a k) = f i (a i) * ∏ k ∈ univ.erase i, f k (a k) :=
        (Finset.mul_prod_erase univ (fun k ↦ f k (a k)) (mem_univ i)).symm
      have h2 : ∏ k, π k s (a k) = π i s (a i) * ∏ k ∈ univ.erase i, π k s (a k) :=
        (Finset.mul_prod_erase univ (fun k ↦ π k s (a k)) (mem_univ i)).symm
      have hrest : ∏ k ∈ univ.erase i, f k (a k) = ∏ k ∈ univ.erase i, π k s (a k) :=
        Finset.prod_congr rfl fun k hk ↦ by simp [f, (mem_erase.mp hk).1]
      have hfi : f i (a i) = π i s (a i) * score i s (a i) ^ 2 := by simp [f]
      rw [h1, h2, hfi, hrest]; ring
    simp_rw [hpt]
    rw [hprod_two f s, ← Finset.mul_prod_erase univ (fun k ↦ ∑ ak : A k, f k ak) (mem_univ i)]
    have hrest : ∏ k ∈ univ.erase i, ∑ ak : A k, f k ak = 1 :=
      Finset.prod_eq_one fun k hk ↦ by
        simp [f, (mem_erase.mp hk).1, hsum_one k s]
    have hfi : (∑ ak : A i, f i ak) = ∑ aᵢ : A i, π i s aᵢ * score i s aᵢ ^ 2 := by simp [f]
    rw [hfi, hrest, mul_one]
  refine ⟨hcross, fun i j hij ↦ by simp [hcross i j hij], fun s ↦ ?_⟩
  have hexp (a : ∀ k, A k) :
      (∏ k, π k s (a k)) * (∑ i, score i s (a i)) ^ 2 =
        ∑ i : ι, ∑ j : ι, (∏ k, π k s (a k)) * score i s (a i) * score j s (a j) := by
    rw [pow_two, Finset.sum_mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simp_rw [hexp]
  rw [Finset.sum_comm]
  calc ∑ i : ι, ∑ a : ∀ k, A k, ∑ j : ι,
          (∏ k, π k s (a k)) * score i s (a i) * score j s (a j)
      = ∑ i : ι, ∑ j : ι, ∑ a : ∀ k, A k,
          (∏ k, π k s (a k)) * score i s (a i) * score j s (a j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : ι, ∑ a : ∀ k, A k, (∏ k, π k s (a k)) * score i s (a i) ^ 2 := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.sum_eq_single i]
        · refine Finset.sum_congr rfl fun a _ ↦ by ring
        · intro j _ hji; exact hcross i j hji.symm s
        · intro h; exact absurd (mem_univ i) h
    _ = ∑ i : ι, ∑ aᵢ : A i, π i s aᵢ * score i s aᵢ ^ 2 :=
        Finset.sum_congr rfl fun i _ ↦ hdiag i s

/-- **Global linear convergence of entropy-regularized two-player zero-sum NPG (`18.06`,
`[cen2021]`).**
Combines `soft_shapley_operator_contracting` on an arbitrary measurable state space `S` with
`zero_sum_regularized_peg_linear_convergence` on each finite-action stage game `Q : A → B → ℝ`:
1. The soft Shapley Bellman operator `T_τ` is a strict `γ`-contraction on `BoundedMeasurable S`.
2. For any entropy-regularized stage game with parameter `τ > 0` and step size `η > 0` satisfying
   `η * (M + τ) ≤ 1` (where `|Q a b| ≤ M`), the predictive extragradient NPG iterates
   `pegSeq Q τ η p₀ q₀` converge geometrically to the unique quantal-response equilibrium
   `(p*, q*)` in total KL divergence at explicit rate `(1 - η τ)^t`.

This differs from `[cen2021]` by combining the measurable-state soft Shapley contraction and the
stage-game geometric KL convergence in a unified theorem reusing `GeneralMAPGConvergence.lean`. -/
@[main_result,
  cite cen2021 "Theorem 1 (Entropy-regularized zero-sum Markov game linear convergence)"
    (relation := adapted)]
theorem ma_npg_zero_sum_entropy_linear_rate {S A B : Type*}
    [MeasurableSpace S] [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    [MeasurableSpace A] [MeasurableSpace B]
    (G : GeneralZeroSumMarkovGame S A B) {τ η M : ℝ}
    (hτ : 0 < τ) (hη : 0 < η) (hM : 0 ≤ M) (hstep : η * (M + τ) ≤ 1)
    (hmeas : ∀ v : BoundedMeasurable S,
      Measurable (fun s : S ↦ softMatrixValue τ (softActionValue G v s)))
    (Q : A → B → ℝ) (hQ : ∀ a b, |Q a b| ≤ M)
    (p₀ pstar : A → ℝ) (q₀ qstar : B → ℝ)
    (hp₀ : ∀ a, 0 < p₀ a) (hp₀_sum : ∑ a, p₀ a = 1)
    (hq₀ : ∀ b, 0 < q₀ b) (hq₀_sum : ∑ b, q₀ b = 1)
    (hpstar : ∀ a, 0 < pstar a) (hpstar_sum : ∑ a, pstar a = 1)
    (hqstar : ∀ b, 0 < qstar b) (hqstar_sum : ∑ b, qstar b = 1)
    (hsaddle : ∀ (p : A → ℝ) (q : B → ℝ),
      (∀ a, 0 < p a) → (∑ a, p a = 1) → (∀ b, 0 < q b) → (∑ b, q b = 1) →
      bilinearPayoff Q pstar q + τ * negEntropy pstar - τ * negEntropy q ≤
        bilinearPayoff Q p qstar + τ * negEntropy p - τ * negEntropy qstar) :
    (ContractingWith G.discount (fun v : BoundedMeasurable S ↦
      { toFun := fun s ↦ softMatrixValue τ (softActionValue G v s)
        measurable_toFun := hmeas v
        exists_bound := by
          let Bv := G.costBound + (G.discount : ℝ) * ‖v‖
          refine ⟨Bv + |softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ))|, fun s ↦ ?_⟩
          have hd := abs_softMatrixValue_sub_le τ hτ.le (softActionValue G v s)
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
          have hd1 := (abs_le.mp hd).1
          have hd2 := (abs_le.mp hd).2
          have hz1 := neg_abs_le (softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ)))
          have hz2 := le_abs_self (softMatrixValue τ (fun (_ : A) (_ : B) ↦ (0 : ℝ)))
          exact abs_le.mpr ⟨by linarith, by linarith⟩ })) ∧
    (∀ t : ℕ,
      let pq := pegSeq Q τ η p₀ q₀ t
      klDiv pstar pq.1 + klDiv qstar pq.2 ≤
        (1 - η * τ) ^ t * (klDiv pstar p₀ + klDiv qstar q₀)) := by
  refine ⟨soft_shapley_operator_contracting G τ hτ.le hmeas, fun t ↦ ?_⟩
  exact zero_sum_regularized_peg_linear_convergence Q hM hQ hτ hη hstep
    hp₀ hp₀_sum hq₀ hq₀_sum hpstar hpstar_sum hqstar hqstar_sum hsaddle t

/-- **Global `O(1/T)` Nash-gap convergence of NPG in Markov potential games (`18.06`,
`[ding2022]`, `[leonardos2022]`).**
On an arbitrary measurable state space `S` and finite nonempty action spaces `A i`:
1. In any exact Markov potential game `G.IsMarkovPotential Φ μ`, player `i`'s exact NPG/mirror
   descent sequence converges to any competitor `σ` at explicit `O(1/T)` potential-gap rate
   (reusing `markov_potential_npg_nash_gap_rate_inv_steps`).
2. At every state `s`, each agent's softmax NPG curve has initial velocity equal to the exact
   Fisher-Rao natural gradient `replicator ((π i).prob s) (-A_i(s))` (reusing
   `npg_exact_softmax_is_mirror_descent`).

This differs from `[ding2022]` by pairing the measurable-state Markov potential `O(1/T)` bound
with the exact Fisher-Rao replicator tangent characterization. -/
@[main_result,
  cite ding2022 "Theorem 2 (Independent NPG in Markov potential games)" (relation := adapted)]
theorem ma_npg_potential_global_rate {I S : Type*} {A : I → Type*}
    [Fintype I] [DecidableEq I] [MeasurableSpace S]
    [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
    [∀ i, TopologicalSpace (A i)] [∀ i, MeasurableSpace (A i)]
    [∀ i, MeasurableSingletonClass (A i)]
    (G : FiniteActionMarkovGame I S A)
    (Φ : (∀ j, PosFinitePolicy S (A j)) → ℝ) (μ : Measure S) [IsProbabilityMeasure μ]
    (hpot : G.IsMarkovPotential Φ μ)
    (π : ∀ j, PosFinitePolicy S (A j)) (i : I)
    (σ : PosFinitePolicy S (A i)) {η : ℝ} (hη : 0 < η) {T : ℕ} (hT : 0 < T)
    (hkl_int : Integrable (fun s : S ↦ klDiv (σ.prob s) ((π i).prob s))
      ((G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ.toKernel) μ)) :
    let πiT := PosFinitePolicy.npgSeq (G.bestResponseMDP π i) η (π i) T
    let νstar := (G.bestResponseMDP π i).stateOccupationMeasure (stationaryPolicy σ.toKernel) μ
    (Φ (Function.update π i πiT) - Φ (Function.update π i σ) ≤
      (T : ℝ)⁻¹ * ((η * (1 - (G.discount : ℝ)))⁻¹ *
          ∫ s, klDiv (σ.prob s) ((π i).prob s) ∂νstar +
        2 * (G.bestResponseMDP π i).costBound / ((1 - (G.discount : ℝ)) ^ 2))) ∧
    (∀ (s : S) (f : A i → ℝ) (a : A i),
      HasDerivAt (fun t : ℝ ↦ mirrorStep ((π i).prob s) f t a)
        (replicator ((π i).prob s) (-f) a) 0) := by
  refine ⟨markov_potential_npg_nash_gap_rate_inv_steps G Φ μ hpot π i σ hη hT hkl_int,
    fun s f a ↦ ?_⟩
  exact (npg_exact_softmax_is_mirror_descent
    ⟨fun b ↦ (π i).prob_pos s b, (π i).sum_prob s⟩ f).2 a

/-- **Approximate multi-agent NPG joint Nash-gap bound (`18.06`, `[ding2022]`).**
When each player `i ∈ ι` executes approximate NPG with estimation error `ε_stat i ≥ 0`
satisfying the mirror-descent three-point inequality against its best response, summing
`npg_approx_error_regret_le` across all players bounds the time-averaged **total Nash gap**
`(1/T) ∑_{t<T} ∑_i Δ_i(t)` (and hence the worst-player Nash gap `max_i Δ_i`) by
`∑_i (KL_{i,0} / (η (1 - γ_i) T) + (V_{i,0} - V_{i,min}) / ((1 - γ_i) T) + ε_i / (1 - γ_i))`.

This differs from `[ding2022]` by deriving the explicit per-player and worst-player joint
Nash-gap error floor directly from `npg_approx_error_regret_le`. -/
@[main_result,
  cite ding2022 "Theorem 3 (Sample-based independent NPG)" (relation := adapted)]
theorem ma_npg_min_nash_gap_with_approx_error {ι : Type*} [Fintype ι]
    (Δ KL V : ι → ℕ → ℝ) (γ εStat Vmin : ι → ℝ) {η : ℝ} (hη : 0 < η)
    (h1γ : ∀ i, 0 < 1 - γ i)
    (hKL_nn : ∀ i t, 0 ≤ KL i t)
    (hV_lo : ∀ i t, Vmin i ≤ V i t)
    (hstep : ∀ i t,
      η * (1 - γ i) * Δ i t ≤ KL i t - KL i (t + 1) + η * (V i t - V i (t + 1)) + η * εStat i)
    {T : ℕ} (hT : 0 < T) :
    (T : ℝ)⁻¹ * ∑ t ∈ range T, ∑ i : ι, Δ i t ≤
      ∑ i : ι, (KL i 0 / (η * (1 - γ i) * T) +
        (V i 0 - Vmin i) / ((1 - γ i) * T) + εStat i / (1 - γ i)) := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact npg_approx_error_regret_le hη (h1γ i) (hKL_nn i) (hV_lo i) (hstep i) hT

end MultiAgentNPG

end OptimizationDynamics.MARL
