/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.General.LinearProgramming
public import OptimizationDynamics.DecisionProcess.General.PolicyIteration
public import OptimizationDynamics.DecisionProcess.General.WeightedBellman
import OptimizationDynamics.Meta.Provenance

/-!
# General Bellman Equations and Fixed-Point Problems Bridge (`26.10`)

Upgrades the `26.10` bridge (`OptimizationDynamics/DecisionProcess/Finite/Basic.lean`) from
finite MDPs to arbitrary measurable state spaces `S` and Polish Standard-Borel action spaces `A`,
connecting Bellman policy evaluation, Carathéodory optimality, weakly continuous (Feller)
optimality, and unbounded Lyapunov-weighted MDPs directly to Banach contractions and monotone
order-interval fixed-point bracketing (`[puterman1994]`, `[schal1975]`):

* **`policy_eval_banach_fixed_point_bridge`**: `v = M.policyValueBM κ ↔ IsFixedPt (T_κ) v`,
  exact equality with the Ionescu–Tulcea expected discounted return from every state `s`,
  geometric Banach convergence, and a posteriori residual error certificate.
* **`bellman_optimality_fixed_point_bridge`**: 4-way equivalence between
  `v = M.optimalValueBM`, `IsFixedPt T v`, the pointwise Bellman equation, and simultaneous
  sub/supersolution feasibility, plus monotone order-interval sandwich convergence
  `T^[k] v_lo ↑ v* ↓ T^[k] v_hi` from any subsolution `v_lo ≤ T v_lo` and supersolution
  `T v_hi ≤ v_hi`.
* **`bellman_feller_fixed_point_bridge`**: connects the Feller / `S →ᵇ ℝ` fixed point
  `M.optimalValueCB` directly into `BoundedMeasurable S` as the unique fixed point
  `M.optimalValueBM`.
* **`bellman_weighted_fixed_point_bridge`**: extends the fixed-point equivalence and monotone
  order-interval bracketing to unbounded costs in `WeightedMDP S A` (`γ * drift < 1`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Function Topology
open scoped BoundedContinuousFunction NNReal

namespace OptimizationDynamics.GeneralMDP

section BoundedBridges

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (M : GeneralMDP S A)

/-- **Policy evaluation Bellman equation ↔ Banach fixed-point bridge (`26.10`,
`[puterman1994]`).** For any Markov kernel `κ` on an arbitrary measurable state space `S` and
measurable action space `A`:
1. `v = M.policyValueBM κ` iff `IsFixedPt (M.policyOperatorBM κ) v`,
2. `M.policyValueBM κ s = M.discountedReturn (stationaryPolicy κ) (Measure.dirac s)` for all `s`,
3. iterates from any `v₀ : BoundedMeasurable S` converge geometrically to `M.policyValueBM κ`
   with explicit a posteriori residual error certificate.

This formalization differs from `[puterman1994]` Theorem 6.1.1 by connecting the Ionescu–Tulcea
expected return directly to `ContractingWith` on `BoundedMeasurable S` for arbitrary measurable
state spaces. -/
@[main_result, cite puterman1994 "Theorem 6.1.1, policy evaluation fixed point"
  (relation := adapted)]
theorem policy_eval_banach_fixed_point_bridge (κ : Kernel S A) [IsMarkovKernel κ]
    (v v₀ : BoundedMeasurable S) :
    (v = M.policyValueBM κ ↔ IsFixedPt (M.policyOperatorBM κ) v) ∧
    (∀ s : S, M.policyValueBM κ s =
      M.discountedReturn (stationaryPolicy κ) (Measure.dirac s)) ∧
    (∀ k : ℕ,
      ‖(M.policyOperatorBM κ)^[k] v₀ - M.policyValueBM κ‖ ≤
        (M.discount : ℝ) ^ k * ‖v₀ - M.policyValueBM κ‖ ∧
      ‖(M.policyOperatorBM κ)^[k] v₀ - M.policyValueBM κ‖ ≤
        ‖(M.policyOperatorBM κ)^[k] v₀ - (M.policyOperatorBM κ)^[k + 1] v₀‖ /
          (1 - (M.discount : ℝ))) := by
  have hcont := M.policyOperatorBM_contracting κ
  refine ⟨⟨fun h ↦ h ▸ M.policyValueBM_fixed κ, fun h ↦ M.policyValueBM_unique κ h⟩,
    fun s ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · rw [M.discountedReturn_stationary_eq_integral_policyValueBM κ (Measure.dirac s),
      integral_dirac' _ s (M.policyValueBM κ).stronglyMeasurable]
  · induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖(M.policyOperatorBM κ)^[k + 1] v₀ - M.policyValueBM κ‖
            ≤ (M.discount : ℝ) * ‖(M.policyOperatorBM κ)^[k] v₀ - M.policyValueBM κ‖ := by
              have h := hcont.dist_le_mul ((M.policyOperatorBM κ)^[k] v₀) (M.policyValueBM κ)
              simpa only [iterate_succ_apply', M.policyValueBM_fixed κ, dist_eq_norm] using h
        _ ≤ (M.discount : ℝ) * ((M.discount : ℝ) ^ k * ‖v₀ - M.policyValueBM κ‖) :=
              mul_le_mul_of_nonneg_left ih M.discount_nonneg
        _ = (M.discount : ℝ) ^ (k + 1) * ‖v₀ - M.policyValueBM κ‖ := by ring
  · simpa only [dist_eq_norm, policyValueBM] using
      hcont.aposteriori_dist_iterate_fixedPoint_le v₀ k

/-- **Bellman optimality equation ↔ Banach & monotone order-interval fixed-point bridge (`26.10`,
`[puterman1994]`, `[schal1975]`).** On an arbitrary measurable state space `S` and Polish Borel
action space `A`:
1. `v = M.optimalValueBM`, `IsFixedPt T v`, the pointwise Bellman equation, and simultaneous
   sub/supersolution feasibility (`M.IsBellmanSubsolutionBM v ∧ T v ≤ v`) are all equivalent.
2. For any subsolution `v_lo ≤ T v_lo` and any supersolution `T v_hi ≤ v_hi`, `v_lo ≤ v* ≤ v_hi`,
   `T^[k] v_lo` increases monotonically in `k` and converges in `‖·‖_∞` to `v*`, and
   `T^[k] v_hi` decreases monotonically in `k` and converges in `‖·‖_∞` to `v*`.

This formalization differs from `[puterman1994]` Theorem 6.2.3 by combining `ContractingWith`
uniqueness with explicit monotone order-interval bracketing on `BoundedMeasurable S`. -/
@[main_result, cite puterman1994 "Theorem 6.2.3, Bellman optimality fixed point"
  (relation := adapted)]
theorem bellman_optimality_fixed_point_bridge [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (M.cost s)) (hker : M.SetwiseContinuousInAction)
    (v v_lo v_hi : BoundedMeasurable S) :
    let T := M.bellmanOperatorBM hcost_cont hker
    let vstar := M.optimalValueBM hcost_cont hker
    ((v = vstar ↔ IsFixedPt T v) ∧
     (IsFixedPt T v ↔ ∀ s, v s = M.bellmanFun v s) ∧
     (IsFixedPt T v ↔ M.IsBellmanSubsolutionBM v ∧ T v ≤ v)) ∧
    (v_lo ≤ T v_lo → T v_hi ≤ v_hi →
      v_lo ≤ vstar ∧ vstar ≤ v_hi ∧
      Monotone (fun k : ℕ ↦ T^[k] v_lo) ∧
      Antitone (fun k : ℕ ↦ T^[k] v_hi) ∧
      Tendsto (fun k : ℕ ↦ T^[k] v_lo) atTop (𝓝 vstar) ∧
      Tendsto (fun k : ℕ ↦ T^[k] v_hi) atTop (𝓝 vstar)) := by
  intro T vstar
  have hmono : Monotone T := M.bellmanOperatorBM_mono hcost_cont hker
  have hcont := M.bellmanOperatorBM_contracting hcost_cont hker
  have h1 : v = vstar ↔ IsFixedPt T v :=
    ⟨fun h ↦ h ▸ M.optimalValueBM_fixed hcost_cont hker,
     fun h ↦ M.optimalValueBM_unique hcost_cont hker h⟩
  have h2 : IsFixedPt T v ↔ ∀ s, v s = M.bellmanFun v s := by
    constructor
    · intro h s; exact (congrArg (fun g : BoundedMeasurable S ↦ g s) h).symm
    · intro h; ext s; exact (h s).symm
  have h3 : IsFixedPt T v ↔ M.IsBellmanSubsolutionBM v ∧ T v ≤ v := by
    constructor
    · intro h
      have hv : v = vstar := h1.mpr h
      exact ⟨hv ▸ M.optimalValueBM_isBellmanSubsolutionBM hcost_cont hker, h.le⟩
    · rintro ⟨hsub, hsup⟩
      have hle1 : v ≤ T v := fun s ↦
        le_csInf ((M.nonempty_admissible s).image _) (by rintro _ ⟨a, ha, rfl⟩; exact hsub s a ha)
      exact le_antisymm hsup hle1
  refine ⟨⟨h1, h2, h3⟩, fun hlo hhi ↦ ?_⟩
  have hmono_lo : Monotone (fun k : ℕ ↦ T^[k] v_lo) :=
    monotone_nat_of_le_succ fun k ↦ by
      induction k with
      | zero => exact hlo
      | succ k ih => simpa only [iterate_succ_apply'] using hmono ih
  have hanti_hi : Antitone (fun k : ℕ ↦ T^[k] v_hi) :=
    antitone_nat_of_succ_le fun k ↦ by
      induction k with
      | zero => exact hhi
      | succ k ih => simpa only [iterate_succ_apply'] using hmono ih
  have hlo_le : v_lo ≤ vstar := M.le_optimalValueBM_of_le_bellman hcost_cont hker hlo
  have hhi_ge : vstar ≤ v_hi := by
    intro s
    have ht : Tendsto (fun k ↦ (T^[k] v_hi) s) atTop (𝓝 (vstar s)) := by
      have h := hcont.tendsto_iterate_fixedPoint v_hi
      rw [Metric.tendsto_atTop] at h ⊢
      intro ε hε
      obtain ⟨N, hN⟩ := h ε hε
      refine ⟨N, fun k hk ↦ ?_⟩
      rw [Real.dist_eq]
      exact lt_of_le_of_lt ((T^[k] v_hi - vstar).abs_apply_le_norm s)
        (by simpa only [dist_eq_norm, optimalValueBM, T, vstar] using hN k hk)
    exact le_of_tendsto ht (Eventually.of_forall fun k ↦ hanti_hi (Nat.zero_le k) s)
  exact ⟨hlo_le, hhi_ge, hmono_lo, hanti_hi,
    hcont.tendsto_iterate_fixedPoint v_lo, hcont.tendsto_iterate_fixedPoint v_hi⟩

/-- **Feller / continuous-value Bellman fixed-point compatibility bridge (`26.10`,
`[maitra1968]`).** When `S` is a topological space with measurable open sets and `M` satisfies the
Feller regularity hypotheses, the unique bounded continuous fixed point `M.optimalValueCB` in
`S →ᵇ ℝ` embeds via `BoundedMeasurable.ofBoundedContinuous` as the unique fixed point
`M.optimalValueBM` in `BoundedMeasurable S`.

This formalization differs from `[maitra1968]` Theorem 2.1 by proving explicit compatibility
between the `S →ᵇ ℝ` and `BoundedMeasurable S` Banach fixed-point spaces. -/
@[main_result, cite maitra1968 "Theorem 2.1, Feller fixed-point compatibility"
  (relation := adapted)]
theorem bellman_feller_fixed_point_bridge [TopologicalSpace S] [OpensMeasurableSpace S]
    [BorelSpace A] [PolishSpace A]
    (hcost : Continuous (Function.uncurry M.cost)) (hker : M.WeaklyContinuousTransition)
    (hu : UpperHemicontinuous M.admissible) (hl : LowerHemicontinuous M.admissible)
    (v : S →ᵇ ℝ) :
    let vstarCB := M.optimalValueCB hcost hker hu hl
    (v = vstarCB ↔ IsFixedPt (M.bellmanOperatorCB hcost hker hu hl) v) ∧
    (∀ (hker_sw : M.SetwiseContinuousInAction),
      BoundedMeasurable.ofBoundedContinuous vstarCB =
        M.optimalValueBM (fun _ ↦ hcost.comp (continuous_const.prodMk continuous_id)) hker_sw) ∧
    (∀ k : ℕ,
      ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v - vstarCB‖ ≤
        (M.discount : ℝ) ^ k * ‖v - vstarCB‖ ∧
      ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v - vstarCB‖ ≤
        ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v -
          (M.bellmanOperatorCB hcost hker hu hl)^[k + 1] v‖ /
          (1 - (M.discount : ℝ))) := by
  intro vstarCB
  have hcont := M.bellmanOperatorCB_contracting hcost hker hu hl
  refine ⟨⟨fun h ↦ h ▸ M.optimalValueCB_fixed hcost hker hu hl,
    fun h ↦ M.optimalValueCB_unique hcost hker hu hl h⟩, fun hker_sw ↦ ?_, fun k ↦ ⟨?_, ?_⟩⟩
  · refine M.optimalValueBM_unique (fun s ↦ hcost.comp (continuous_const.prodMk continuous_id))
      hker_sw ?_
    ext s
    have hfix := congrArg (fun g : S →ᵇ ℝ ↦ g s) (M.optimalValueCB_fixed hcost hker hu hl)
    change M.bellmanFun (⇑vstarCB) s = vstarCB s
    exact hfix
  · induction k with
    | zero => simp
    | succ k ih =>
      calc
        ‖(M.bellmanOperatorCB hcost hker hu hl)^[k + 1] v - vstarCB‖
            ≤ (M.discount : ℝ) * ‖(M.bellmanOperatorCB hcost hker hu hl)^[k] v - vstarCB‖ := by
              have h := hcont.dist_le_mul ((M.bellmanOperatorCB hcost hker hu hl)^[k] v) vstarCB
              rw [show M.bellmanOperatorCB hcost hker hu hl vstarCB = vstarCB from
                M.optimalValueCB_fixed hcost hker hu hl] at h
              simpa only [iterate_succ_apply', dist_eq_norm] using h
        _ ≤ (M.discount : ℝ) * ((M.discount : ℝ) ^ k * ‖v - vstarCB‖) :=
              mul_le_mul_of_nonneg_left ih M.discount_nonneg
        _ = (M.discount : ℝ) ^ (k + 1) * ‖v - vstarCB‖ := by ring
  · have h := hcont.aposteriori_dist_iterate_fixedPoint_le v k
    rw [dist_eq_norm, dist_eq_norm] at h
    exact h

end BoundedBridges

section WeightedBridges

variable {S A : Type*} [MeasurableSpace S] [TopologicalSpace A] [MeasurableSpace A]
  (W : WeightedMDP S A)

/-- **Weighted Bellman optimality ↔ Banach & monotone order-interval fixed-point bridge (`26.10`,
`[puterman1994]`).** For unbounded costs on an arbitrary measurable state space `S` and Polish
Borel action space `A` under Lyapunov drift `γ * drift < 1`:
1. `u = W.weightedOptimalValue hcost_cont hker ↔ IsFixedPt T_w u`,
2. for any weighted subsolution `u_lo ≤ T_w u_lo` and supersolution `T_w u_hi ≤ u_hi`,
   `u_lo ≤ u* ≤ u_hi` and `T_w^[k] u_lo` increases monotonically to `u*` while `T_w^[k] u_hi`
   decreases monotonically to `u*` in the weighted supremum norm `‖·‖_w`.

This formalization differs from `[puterman1994]` Theorem 6.10.4 by pairing `ContractingWith` on
`WeightedMeasurable W.weight` with explicit monotone order-interval bracketing. -/
@[main_result, cite puterman1994 "Theorem 6.10.4, weighted Bellman fixed point"
  (relation := adapted)]
theorem bellman_weighted_fixed_point_bridge [BorelSpace A] [PolishSpace A]
    (hcost_cont : ∀ s, Continuous (W.cost s)) (hker : W.SetwiseContinuousInAction)
    (u u_lo u_hi : WeightedMeasurable W.weight) :
    let T := W.weightedBellmanOperator hcost_cont hker
    let ustar := W.weightedOptimalValue hcost_cont hker
    (u = ustar ↔ IsFixedPt T u) ∧
    (u_lo ≤ T u_lo → T u_hi ≤ u_hi →
      u_lo ≤ ustar ∧ ustar ≤ u_hi ∧
      Monotone (fun k : ℕ ↦ T^[k] u_lo) ∧
      Antitone (fun k : ℕ ↦ T^[k] u_hi) ∧
      Tendsto (fun k : ℕ ↦ T^[k] u_lo) atTop (𝓝 ustar) ∧
      Tendsto (fun k : ℕ ↦ T^[k] u_hi) atTop (𝓝 ustar)) := by
  intro T ustar
  have hmono : Monotone T := fun _ _ hab ↦ W.weightedBellmanOperator_mono hcost_cont hker hab
  have hcont := W.weightedBellmanOperator_contracting hcost_cont hker
  refine ⟨⟨fun h ↦ h ▸ W.weightedOptimalValue_fixed hcost_cont hker,
    fun h ↦ W.weightedOptimalValue_unique hcost_cont hker h⟩, fun hlo hhi ↦ ?_⟩
  have hmono_lo : Monotone (fun k : ℕ ↦ T^[k] u_lo) :=
    monotone_nat_of_le_succ fun k ↦ by
      induction k with
      | zero => exact hlo
      | succ k ih => simpa only [iterate_succ_apply'] using hmono ih
  have hanti_hi : Antitone (fun k : ℕ ↦ T^[k] u_hi) :=
    antitone_nat_of_succ_le fun k ↦ by
      induction k with
      | zero => exact hhi
      | succ k ih => simpa only [iterate_succ_apply'] using hmono ih
  have hpt_tend : ∀ w₀ : WeightedMeasurable W.weight,
      ∀ s : S, Tendsto (fun k ↦ (T^[k] w₀) s) atTop (𝓝 (ustar s)) := fun w₀ s ↦ by
    have h := hcont.tendsto_iterate_fixedPoint w₀
    rw [Metric.tendsto_atTop] at h ⊢
    intro ε hε
    have hwpos : 0 < W.weight s := lt_of_lt_of_le zero_lt_one (W.weight.one_le s)
    obtain ⟨N, hN⟩ := h (ε / W.weight s) (div_pos hε hwpos)
    refine ⟨N, fun k hk ↦ ?_⟩
    rw [Real.dist_eq]
    have h1 : |(T^[k] w₀ - ustar) s| ≤ ‖T^[k] w₀ - ustar‖ * W.weight s :=
      (T^[k] w₀ - ustar).abs_apply_le_norm_mul_weight s
    have h2 : ‖T^[k] w₀ - ustar‖ < ε / W.weight s := by
      have hk_lt := hN k hk
      rw [dist_eq_norm] at hk_lt
      exact hk_lt
    have h3 : ‖T^[k] w₀ - ustar‖ * W.weight s < ε := by
      calc ‖T^[k] w₀ - ustar‖ * W.weight s
          < (ε / W.weight s) * W.weight s := mul_lt_mul_of_pos_right h2 hwpos
        _ = ε := div_mul_cancel₀ ε hwpos.ne'
    exact lt_of_le_of_lt h1 h3
  have hlo_le : u_lo ≤ ustar := fun s ↦
    ge_of_tendsto (hpt_tend u_lo s) (Eventually.of_forall fun k ↦ hmono_lo (Nat.zero_le k) s)
  have hhi_ge : ustar ≤ u_hi := fun s ↦
    le_of_tendsto (hpt_tend u_hi s) (Eventually.of_forall fun k ↦ hanti_hi (Nat.zero_le k) s)
  exact ⟨hlo_le, hhi_ge, hmono_lo, hanti_hi,
    hcont.tendsto_iterate_fixedPoint u_lo, hcont.tendsto_iterate_fixedPoint u_hi⟩

end WeightedBridges

end OptimizationDynamics.GeneralMDP
