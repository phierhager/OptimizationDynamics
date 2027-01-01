/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.ContinuousMap.Bounded.Basic
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.Kernel.Composition.Comp
public import Mathlib.Probability.Kernel.Composition.MapComap
public import Mathlib.Probability.Kernel.MeasurableIntegral
public import Mathlib.Topology.MetricSpace.Contracting
public import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableBerge
import OptimizationDynamics.Foundations.MeasureTheory.MeasurableSpace.MeasurableMaximum
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Kernel.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-! # General-State Discounted Borel MDPs and Zero-Sum Stochastic Games

Formalizes discounted Markov decision processes on an arbitrary measurable state space `S`
and a compact metric (Polish) Borel action space `A` with state-dependent compact feasible
action constraints `feas : S → Set A` and native Mathlib `ProbabilityTheory.Kernel`
transitions (Bertsekas–Shreve 1978, Ch. 6; Hernández-Lerma–Lasserre 1996, Ch. 4), plus
Shapley's (1953) discounted zero-sum stochastic game contraction and verification theorem.

## Main Results

1. **Bounded measurable functions `BM S` & native `Kernel` Bellman operator** (`BorelMDP`):
   - `qVal M v (s, a) = M.reward (s, a) + M.β * ∫ s', v s' ∂(M.Q (s, a))`;
   - `bellmanBM M : BM S → BM S` (measurability proved via
     `MeasurableBerge.measurable_maximumValue` with zero assumed measurability of `sup`);
   - `bellmanBM_mono`, `bellmanBM_const_shift`, `bellmanBM_contracting` (`ContractingWith`);
   - `optimalValueBM`, `optimalValueBM_fixed`, `optimalValueBM_unique`,
     `valueIterationBM_geom_conv`, `valueIterationBM_aposteriori`.
2. **Feller specialization on `S →ᵇ ℝ` (`BoundedContinuousFunction`)**:
   - `bellmanBCF`, `bellmanBCF_contracting`, `optimalValueBCF_fixed`,
     `optimalValueBCF_unique`, `valueIterationBCF_geom_conv`.
3. **Borel-measurable optimal stationary policy & full verification**:
   - `exists_optimal_stationary_policy`: applies `MeasurableBerge.exists_measurable_maximizer`
     to produce a **Borel-measurable** `f* : S → A` with `f* s ∈ M.feas s` and
     `qVal M v* (s, f* s) = v* s` everywhere!
   - `policyEvalBM`, `policyKernel`, `policyValue`: unique fixed point of `evalOp f`,
     `policyValue_le_optimal`, **`policyValue_optimal_eq`** (`policyValue f* = v*`), and
     **exact infinite-horizon Neumann/geometric expansion** `policyValue_eq_tsum`.
   - **History-dependent verification theorem** (`history_value_le_optimal`):
     every finite-horizon / infinite-horizon non-stationary (possibly randomized) policy
     sequence satisfies `historyValue ≤ v*` via backward induction + tail decay
     `β^N * R / (1 - β) → 0`.
4. **Discounted Borel zero-sum stochastic game** (`BorelZeroSumGame`, Shapley 1953):
   - `shapleyOp`, `shapleyOp_contracting`, `gameValue_fixed`, `gameValue_unique`,
     `shapleyVI_geom_conv`, and `game_saddle_verification`.

## References

* [bertsekas1978]
* [hernandezlerma1996]
* [bellman1957]
* [shapley1953]
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped NNReal ENNReal BoundedContinuousFunction

namespace OptimizationDynamics.Game.Stochastic

section BoundedMeasurable

/-- Bounded measurable real-valued functions on an arbitrary measurable space `S`,
equipped with the supremum norm `‖f‖ = ⨆ s, |f s|`. -/
structure BM (S : Type*) [MeasurableSpace S] where
  /-- Underlying function. -/
  toFun : S → ℝ
  /-- Borel measurability. -/
  measurable_toFun : Measurable toFun
  /-- Uniform boundedness. -/
  bounded : ∃ C : ℝ, ∀ s, |toFun s| ≤ C

namespace BM

variable {S : Type*} [MeasurableSpace S]

instance : CoeFun (BM S) (fun _ ↦ S → ℝ) := ⟨BM.toFun⟩

@[ext] lemma ext {f g : BM S} (h : ∀ s, f s = g s) : f = g := by
  cases f; cases g; simp only [mk.injEq]; exact funext h

/-- Constant bounded measurable function. -/
def const (c : ℝ) : BM S :=
  ⟨fun _ ↦ c, measurable_const, ⟨|c|, fun _ ↦ le_rfl⟩⟩

instance : Zero (BM S) := ⟨const 0⟩

instance : Add (BM S) :=
  ⟨fun f g ↦ ⟨fun s ↦ f s + g s, f.measurable_toFun.add g.measurable_toFun, by
    obtain ⟨Cf, hf⟩ := f.bounded; obtain ⟨Cg, hg⟩ := g.bounded
    exact ⟨Cf + Cg, fun s ↦ (abs_add_le _ _).trans (add_le_add (hf s) (hg s))⟩⟩⟩

instance : Sub (BM S) :=
  ⟨fun f g ↦ ⟨fun s ↦ f s - g s, f.measurable_toFun.sub g.measurable_toFun, by
    obtain ⟨Cf, hf⟩ := f.bounded; obtain ⟨Cg, hg⟩ := g.bounded
    exact ⟨Cf + Cg, fun s ↦ (abs_sub _ _).trans (add_le_add (hf s) (hg s))⟩⟩⟩

instance : Neg (BM S) :=
  ⟨fun f ↦ ⟨fun s ↦ -f s, f.measurable_toFun.neg, by
    obtain ⟨Cf, hf⟩ := f.bounded; exact ⟨Cf, fun s ↦ by simpa using hf s⟩⟩⟩

/-- Supremum norm on `BM S`. -/
def supNorm (f : BM S) : ℝ :=
  @dite ℝ (Nonempty S) (Classical.propDecidable _) (fun _ ↦ ⨆ s : S, |f s|) (fun _ ↦ 0)

lemma supNorm_nonneg (f : BM S) : 0 ≤ f.supNorm := by
  unfold supNorm
  by_cases h : Nonempty S
  · rw [dite_eq_left h]; exact Real.iSup_nonneg fun _ ↦ abs_nonneg _
  · rw [dite_eq_right h]

lemma abs_apply_le_supNorm (f : BM S) (s : S) : |f s| ≤ f.supNorm := by
  have hne : Nonempty S := ⟨s⟩
  unfold supNorm; rw [dite_eq_left hne]
  obtain ⟨C, hC⟩ := f.bounded
  exact le_ciSup ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩ s

lemma supNorm_le_of_forall {f : BM S} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, |f s| ≤ C) :
    f.supNorm ≤ C := by
  unfold supNorm
  by_cases hne : Nonempty S
  · rw [dite_eq_left hne]; exact ciSup_le h
  · rw [dite_eq_right hne]; exact hC

lemma supNorm_eq_zero_iff {f : BM S} : f.supNorm = 0 ↔ f = 0 := by
  constructor
  · intro h0; ext s
    have h := f.abs_apply_le_supNorm s
    rw [h0] at h
    exact abs_eq_zero.mp (le_antisymm h (abs_nonneg _))
  · rintro rfl
    exact le_antisymm (supNorm_le_of_forall le_rfl fun _ ↦ by change |(0 : ℝ)| ≤ 0; simp)
      (supNorm_nonneg 0)

lemma supNorm_sub_comm (f g : BM S) : (f - g).supNorm = (g - f).supNorm := by
  unfold supNorm
  by_cases h : Nonempty S
  · rw [dite_eq_left h, dite_eq_left h]
    congr 1; funext s; exact abs_sub_comm (f s) (g s)
  · rw [dite_eq_right h, dite_eq_right h]

lemma supNorm_sub_triangle (f g h : BM S) :
    (f - h).supNorm ≤ (f - g).supNorm + (g - h).supNorm :=
  supNorm_le_of_forall (add_nonneg (supNorm_nonneg _) (supNorm_nonneg _)) fun s ↦
    calc |f s - h s|
        = |(f s - g s) + (g s - h s)| := by ring_nf
      _ ≤ |f s - g s| + |g s - h s| := abs_add_le _ _
      _ ≤ (f - g).supNorm + (g - h).supNorm :=
          add_le_add ((f - g).abs_apply_le_supNorm s) ((g - h).abs_apply_le_supNorm s)

instance : MetricSpace (BM S) where
  dist f g := (f - g).supNorm
  dist_self f := by
    have : f - f = 0 := by ext s; exact sub_self (f s)
    rw [this]; exact supNorm_eq_zero_iff.mpr rfl
  dist_comm := supNorm_sub_comm
  dist_triangle := supNorm_sub_triangle
  eq_of_dist_eq_zero := fun {f g} h ↦ by
    have h0 : f - g = 0 := supNorm_eq_zero_iff.mp h
    ext s; exact sub_eq_zero.mp (congrFun (congrArg BM.toFun h0) s)

lemma dist_eq (f g : BM S) : dist f g = (f - g).supNorm := rfl

lemma abs_sub_le_dist (f g : BM S) (s : S) : |f s - g s| ≤ dist f g :=
  (f - g).abs_apply_le_supNorm s

lemma dist_le_of_forall {f g : BM S} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s, |f s - g s| ≤ C) :
    dist f g ≤ C :=
  supNorm_le_of_forall hC h

/-- `BM S` is complete under the supremum norm (uniform limit of bounded measurable functions). -/
instance : CompleteSpace (BM S) := by
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hpt (s : S) : CauchySeq (fun n ↦ u n s) :=
    Metric.cauchySeq_iff.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu ε hε
      exact ⟨N, fun m hm n hn ↦ by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (abs_sub_le_dist (u m) (u n) s) (hN m hm n hn)⟩
  let g : S → ℝ := fun s ↦ limUnder atTop (fun n ↦ u n s)
  have hlim_pt (s : S) : Tendsto (fun n ↦ u n s) atTop (𝓝 (g s)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (hpt s))
  have hmeas : Measurable g :=
    measurable_of_tendsto_metrizable (fun n ↦ (u n).measurable_toFun)
      (tendsto_pi_nhds.mpr hlim_pt)
  have hbdd : ∃ C : ℝ, ∀ s, |g s| ≤ C := by
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu 1 one_pos
    obtain ⟨CN, hCN⟩ := (u N).bounded
    refine ⟨CN + 1, fun s ↦ ?_⟩
    have hle : ∀ᶠ n in atTop, |u n s| ≤ CN + 1 := by
      filter_upwards [eventually_ge_atTop N] with n hn
      have hd := abs_sub_le_dist (u n) (u N) s
      have hlt := hN n hn N le_rfl
      have := abs_sub_abs_le_abs_sub (u n s) (u N s)
      linarith [hCN s]
    exact le_of_tendsto (hlim_pt s).abs hle
  refine ⟨⟨g, hmeas, hbdd⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ lt_of_le_of_lt (dist_le_of_forall (half_pos hε).le fun s ↦ ?_)
    (half_lt_self hε)⟩
  have hle : ∀ᶠ m in atTop, |u n s - u m s| ≤ ε / 2 := by
    filter_upwards [eventually_ge_atTop N] with m hm
    exact (abs_sub_le_dist (u n) (u m) s).trans (hN n hn m hm).le
  exact le_of_tendsto ((tendsto_const_nhds.sub (hlim_pt s)).abs) hle

lemma integrable_kernel {A : Type*} [MeasurableSpace A]
    (Q : Kernel (S × A) S) [IsMarkovKernel Q] (v : BM S) (s : S) (a : A) :
    Integrable v (Q (s, a)) := by
  obtain ⟨C, hC⟩ := v.bounded
  exact (integrable_const C).mono' v.measurable_toFun.aestronglyMeasurable
    (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact hC s')

@[nolint unusedArguments]
lemma measurable_integral_kernel {A : Type*} [MeasurableSpace A]
    (Q : Kernel (S × A) S) [IsMarkovKernel Q] (v : BM S) (a : A) :
    Measurable (fun s ↦ ∫ s', v s' ∂(Q (s, a))) :=
  (v.measurable_toFun.stronglyMeasurable.integral_kernel.comp_measurable
    (measurable_id.prodMk measurable_const)).measurable

lemma abs_integral_kernel_le {A : Type*} [MeasurableSpace A]
    (Q : Kernel (S × A) S) [IsMarkovKernel Q] (v : BM S) (s : S) (a : A) :
    |∫ s', v s' ∂(Q (s, a))| ≤ v.supNorm := by
  have h := norm_integral_le_of_norm_le_const (μ := Q (s, a)) (f := v) (C := v.supNorm)
    (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact v.abs_apply_le_supNorm s')
  simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h

lemma abs_integral_kernel_sub_le {A : Type*} [MeasurableSpace A]
    (Q : Kernel (S × A) S) [IsMarkovKernel Q] (v w : BM S) (s : S) (a : A) :
    |(∫ s', v s' ∂(Q (s, a))) - ∫ s', w s' ∂(Q (s, a))| ≤ dist v w := by
  rw [← integral_sub (integrable_kernel Q v s a) (integrable_kernel Q w s a)]
  exact abs_integral_kernel_le Q (v - w) s a

end BM

end BoundedMeasurable

section DiscountedBorelMDP

/-- **General-state discounted Borel MDP** (Bertsekas–Shreve 1978, Ch. 6;
Hernández-Lerma–Lasserre 1996, Ch. 4) on an arbitrary measurable state space `S` and a
compact-valued measurable constraint correspondence `feas : S → Set A` inside a Polish
metric action space `A`, with a native Mathlib `ProbabilityTheory.Kernel` transition kernel. -/
structure BorelMDP (S A : Type*) [MeasurableSpace S]
    [MetricSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A] where
  /-- Native Markov transition kernel `Q(s, a, ·)`. -/
  Q : Kernel (S × A) S
  /-- Every state-action transition is a probability measure. -/
  isMarkov : IsMarkovKernel Q
  /-- Bounded Carathéodory one-step reward `r(s, a)`. -/
  reward : S → A → ℝ
  /-- Reward uniform bound constant. -/
  R : ℝ
  /-- Nonnegativity of `R`. -/
  hR : 0 ≤ R
  /-- Uniform bound `|r(s, a)| ≤ R`. -/
  reward_bdd : ∀ s a, |reward s a| ≤ R
  /-- Reward is Borel measurable in state for each action. -/
  reward_meas : ∀ a, Measurable (fun s ↦ reward s a)
  /-- Reward is continuous in action for each state. -/
  reward_cont : ∀ s, Continuous (reward s)
  /-- Transition integral is continuous in action for every bounded measurable `v`. -/
  trans_cont : ∀ (v : BM S) (s : S), Continuous (fun a ↦ ∫ s', v s' ∂(Q (s, a)))
  /-- State-dependent feasible action sets `A(s) ⊆ A`. -/
  feas : S → Set A
  /-- Each feasible set `A(s)` is compact. -/
  feas_compact : ∀ s, IsCompact (feas s)
  /-- Each feasible set `A(s)` is nonempty. -/
  feas_nonempty : ∀ s, (feas s).Nonempty
  /-- Feasibility correspondence is Effros-measurable (weakly measurable). -/
  feas_meas : Correspondence.IsEffrosMeasurable feas
  /-- Discount factor `β ∈ [0, 1)`. -/
  β : ℝ
  /-- `0 ≤ β`. -/
  hβ0 : 0 ≤ β
  /-- `β < 1`. -/
  hβ1 : β < 1

attribute [instance] BorelMDP.isMarkov

variable {S A : Type*} [MeasurableSpace S]
  [MetricSpace A] [PolishSpace A] [MeasurableSpace A] [BorelSpace A]

/-- State-action value `Q_v(s, a) = r(s, a) + β ∫ v(s') Q(s, a; ds')`. -/
def qVal (M : BorelMDP S A) (v : BM S) (p : S × A) : ℝ :=
  M.reward p.1 p.2 + M.β * ∫ s', v s' ∂(M.Q p)

lemma qVal_meas_left (M : BorelMDP S A) (v : BM S) (a : A) :
    Measurable (fun s ↦ qVal M v (s, a)) :=
  (M.reward_meas a).add (measurable_const.mul (BM.measurable_integral_kernel M.Q v a))

lemma qVal_cont_right (M : BorelMDP S A) (v : BM S) (s : S) :
    Continuous (fun a ↦ qVal M v (s, a)) :=
  (M.reward_cont s).add (continuous_const.mul (M.trans_cont v s))

lemma abs_qVal_le (M : BorelMDP S A) (v : BM S) (s : S) (a : A) :
    |qVal M v (s, a)| ≤ M.R + M.β * v.supNorm := by
  unfold qVal
  have h1 := M.reward_bdd s a
  have h2 := mul_le_mul_of_nonneg_left (BM.abs_integral_kernel_le M.Q v s a) M.hβ0
  have htri := abs_add_le (M.reward s a) (M.β * ∫ s', v s' ∂(M.Q (s, a)))
  rw [abs_mul, abs_of_nonneg M.hβ0] at htri
  linarith

lemma abs_qVal_sub_le (M : BorelMDP S A) (v w : BM S) (s : S) (a : A) :
    |qVal M v (s, a) - qVal M w (s, a)| ≤ M.β * dist v w := by
  have heq : qVal M v (s, a) - qVal M w (s, a) =
      M.β * ((∫ s', v s' ∂(M.Q (s, a))) - ∫ s', w s' ∂(M.Q (s, a))) := by
    unfold qVal; ring
  rw [heq, abs_mul, abs_of_nonneg M.hβ0]
  exact mul_le_mul_of_nonneg_left (BM.abs_integral_kernel_sub_le M.Q v w s a) M.hβ0

/-- Pointwise Bellman optimality operator `(T v)(s) = max_{a ∈ A(s)} Q_v(s, a)`. -/
def bellmanFun (M : BorelMDP S A) (v : BM S) (s : S) : ℝ :=
  ParametricOptimization.maximumValue M.feas (qVal M v) s

lemma exists_qVal_maximizer (M : BorelMDP S A) (v : BM S) (s : S) :
    ∃ a ∈ M.feas s, qVal M v (s, a) = bellmanFun M v s := by
  obtain ⟨a, ha, heq⟩ := ParametricOptimization.exists_maximumValue_const
    (M.feas_compact s) (M.feas_nonempty s) (F := fun x a ↦ qVal M v (x, a))
    (fun x ↦ (qVal_cont_right M v x).continuousOn) s
  refine ⟨a, ha, heq.trans ?_⟩
  exact ParametricOptimization.maximumValue_congr_fiber rfl

lemma qVal_le_bellmanFun (M : BorelMDP S A) (v : BM S) {s : S} {a : A} (ha : a ∈ M.feas s) :
    qVal M v (s, a) ≤ bellmanFun M v s :=
  (ParametricOptimization.le_maximumValue_const (M.feas_compact s)
    (F := fun x a ↦ qVal M v (x, a)) (fun x ↦ (qVal_cont_right M v x).continuousOn) s ha).trans_eq
    (ParametricOptimization.maximumValue_congr_fiber rfl)

/-- **Bellman operator on `BM S`**: measurability is proved unconditionally via
`MeasurableBerge.measurable_maximumValue`! -/
def bellmanBM (M : BorelMDP S A) (v : BM S) : BM S where
  toFun := bellmanFun M v
  measurable_toFun :=
    ParametricOptimization.measurable_maximumValue M.feas_compact M.feas_nonempty M.feas_meas
      (F := fun s a ↦ qVal M v (s, a))
      (fun a ↦ qVal_meas_left M v a) (fun s ↦ qVal_cont_right M v s)
  bounded := ⟨M.R + M.β * v.supNorm, fun s ↦ by
    obtain ⟨a, _, ha⟩ := exists_qVal_maximizer M v s
    rw [← ha]; exact abs_qVal_le M v s a⟩

/-- **Monotonicity** of the Bellman operator. -/
theorem bellmanBM_mono (M : BorelMDP S A) {v w : BM S} (hvw : ∀ s, v s ≤ w s) (s : S) :
    bellmanBM M v s ≤ bellmanBM M w s := by
  obtain ⟨a, ha, hval⟩ := exists_qVal_maximizer M v s
  have hint : ∫ s', v s' ∂(M.Q (s, a)) ≤ ∫ s', w s' ∂(M.Q (s, a)) :=
    integral_mono (BM.integrable_kernel M.Q v s a) (BM.integrable_kernel M.Q w s a) hvw
  have hq : qVal M v (s, a) ≤ qVal M w (s, a) := by
    unfold qVal; linarith [mul_le_mul_of_nonneg_left hint M.hβ0]
  calc bellmanBM M v s = qVal M v (s, a) := hval.symm
    _ ≤ qVal M w (s, a) := hq
    _ ≤ bellmanBM M w s := qVal_le_bellmanFun M w ha

/-- **Constant-shift property**: `T(v + c) = T(v) + β c`. -/
theorem bellmanBM_const_shift (M : BorelMDP S A) (v : BM S) (c : ℝ) (s : S) :
    bellmanBM M (v + BM.const c) s = bellmanBM M v s + M.β * c := by
  have hq (a : A) : qVal M (v + BM.const c) (s, a) = qVal M v (s, a) + M.β * c := by
    unfold qVal
    change M.reward s a + M.β * ∫ s', (v s' + c) ∂(M.Q (s, a)) = _
    rw [integral_add (BM.integrable_kernel M.Q v s a) (integrable_const c), integral_const]
    simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul]
    ring
  refine le_antisymm ?_ ?_
  · obtain ⟨a, ha, hval⟩ := exists_qVal_maximizer M (v + BM.const c) s
    calc bellmanBM M (v + BM.const c) s = qVal M (v + BM.const c) (s, a) := hval.symm
      _ = qVal M v (s, a) + M.β * c := hq a
      _ ≤ bellmanBM M v s + M.β * c := add_le_add (qVal_le_bellmanFun M v ha) le_rfl
  · obtain ⟨a, ha, hval⟩ := exists_qVal_maximizer M v s
    have h1 := qVal_le_bellmanFun M (v + BM.const c) ha
    rw [hq a, hval] at h1; exact h1

/-- **`β`-Contraction of the Bellman operator** on `BM S`.
Adapted from [bertsekas1978]; differs from the cited statement in formalization scope. -/
@[main_result, cite bertsekas1978 "Chapter 6, Proposition 6.1" (relation := adapted)]
theorem bellmanBM_contracting (M : BorelMDP S A) :
    ContractingWith ⟨M.β, M.hβ0⟩ (bellmanBM M) := by
  refine ⟨by exact_mod_cast M.hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  refine BM.dist_le_of_forall (mul_nonneg M.hβ0 dist_nonneg) fun s ↦ ?_
  have hle (u₁ u₂ : BM S) : bellmanBM M u₁ s - bellmanBM M u₂ s ≤ M.β * dist u₁ u₂ := by
    obtain ⟨a, ha, hval⟩ := exists_qVal_maximizer M u₁ s
    have h2 := qVal_le_bellmanFun M u₂ ha
    have hdiff := (abs_le.mp (abs_qVal_sub_le M u₁ u₂ s a)).2
    have h1 : bellmanBM M u₁ s = qVal M u₁ (s, a) := hval.symm
    have h2' : qVal M u₂ (s, a) ≤ bellmanBM M u₂ s := h2
    linarith [h1, h2', hdiff]
  have hwv : -(M.β * dist v w) ≤ bellmanBM M v s - bellmanBM M w s := by
    have h1 := hle w v
    rw [dist_comm w v] at h1
    linarith
  exact abs_le.mpr ⟨hwv, hle v w⟩

/-- Unique optimal value function `v* ∈ BM S` (Banach fixed point of `bellmanBM M`). -/
def optimalValueBM (M : BorelMDP S A) : BM S :=
  (bellmanBM_contracting M).fixedPoint (bellmanBM M)

/-- **Bellman Optimality Equation** for the unique fixed point `v*`:
`v*(s) = max_{a ∈ A(s)} (r(s, a) + β ∫ v*(s') Q(s, a; ds'))` everywhere on `S`.
Adapted from [bellman1957]; differs from the cited statement in formalization scope. -/
@[main_result, cite bellman1957 "Chapter III" (relation := adapted)]
theorem optimalValueBM_fixed (M : BorelMDP S A) :
    bellmanBM M (optimalValueBM M) = optimalValueBM M :=
  (bellmanBM_contracting M).fixedPoint_isFixedPt

/-- **Uniqueness** of the Bellman fixed point in `BM S`.
Adapted from [hernandezlerma1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite hernandezlerma1996 "Chapter 4, Theorem 4.2.3" (relation := adapted)]
theorem optimalValueBM_unique (M : BorelMDP S A) {v : BM S} (hv : bellmanBM M v = v) :
    v = optimalValueBM M :=
  (bellmanBM_contracting M).fixedPoint_unique hv

/-- **Geometric Convergence of Value Iteration**:
`dist (T^[n] v₀) v* ≤ β^n * dist v₀ v*` for every `v₀ ∈ BM S` and `n : ℕ`.
Adapted from [hernandezlerma1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite hernandezlerma1996 "Chapter 4, Theorem 4.2.3" (relation := adapted)]
theorem valueIterationBM_geom_conv (M : BorelMDP S A) (v₀ : BM S) (n : ℕ) :
    dist ((bellmanBM M)^[n] v₀) (optimalValueBM M) ≤
      M.β ^ n * dist v₀ (optimalValueBM M) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := (bellmanBM_contracting M).dist_le_mul ((bellmanBM M)^[n] v₀) (optimalValueBM M)
    rw [optimalValueBM_fixed M] at hstep
    calc dist (bellmanBM M ((bellmanBM M)^[n] v₀)) (optimalValueBM M)
        ≤ M.β * dist ((bellmanBM M)^[n] v₀) (optimalValueBM M) := by exact_mod_cast hstep
      _ ≤ M.β * (M.β ^ n * dist v₀ (optimalValueBM M)) :=
          mul_le_mul_of_nonneg_left ih M.hβ0
      _ = M.β ^ (n + 1) * dist v₀ (optimalValueBM M) := by ring

/-- **A posteriori error bound** for value iteration. -/
theorem valueIterationBM_aposteriori (M : BorelMDP S A) (v₀ : BM S) (n : ℕ) :
    dist ((bellmanBM M)^[n] v₀) (optimalValueBM M) ≤
      dist ((bellmanBM M)^[n] v₀) ((bellmanBM M)^[n + 1] v₀) / (1 - M.β) := by
  have h := (bellmanBM_contracting M).aposteriori_dist_iterate_fixedPoint_le v₀ n
  exact h

/-- **Existence of a Borel-Measurable Optimal Stationary Deterministic Policy**
(Bertsekas–Shreve 1978, Prop. 6.2; Hernández-Lerma–Lasserre 1996, Thm. 4.2.3):
via `MeasurableBerge.exists_measurable_maximizer`, there exists a Borel-measurable selector
`f* : S → A` with `f* s ∈ M.feas s` and `qVal M v* (s, f* s) = v* s` for every `s : S`!
Adapted from [bertsekas1978]; differs from the cited statement in formalization scope. -/
@[main_result, cite bertsekas1978 "Chapter 6, Proposition 6.2" (relation := adapted)]
theorem exists_optimal_stationary_policy (M : BorelMDP S A) :
    ∃ f : S → A, Measurable f ∧ (∀ s, f s ∈ M.feas s) ∧
      ∀ s, qVal M (optimalValueBM M) (s, f s) = optimalValueBM M s := by
  obtain ⟨f, hmeas, hmem⟩ := ParametricOptimization.exists_measurable_maximizer
    M.feas_compact M.feas_nonempty M.feas_meas
    (fun a ↦ qVal_meas_left M (optimalValueBM M) a)
    (fun s ↦ qVal_cont_right M (optimalValueBM M) s)
  refine ⟨f, hmeas, fun s ↦ (ParametricOptimization.mem_maximizers _ _).mp (hmem s) |>.1,
    fun s ↦ ?_⟩
  have heq := (ParametricOptimization.mem_maximizers _ _).mp (hmem s) |>.2
  have hfix := congrFun (congrArg BM.toFun (optimalValueBM_fixed M)) s
  exact heq.trans hfix

/-- Closed-loop Markov transition kernel induced by a measurable stationary policy `f : S → A`. -/
def policyKernel (M : BorelMDP S A) (f : S → A) (hf : Measurable f) : Kernel S S :=
  M.Q.comap (fun s ↦ (s, f s)) (measurable_id.prodMk hf)

instance (M : BorelMDP S A) (f : S → A) (hf : Measurable f) :
    IsMarkovKernel (policyKernel M f hf) := by
  unfold policyKernel; infer_instance

/-- Policy evaluation operator `(T_f v)(s) = r(s, f s) + β ∫ v(s') Q(s, f s; ds')`. -/
def policyEvalBM (M : BorelMDP S A) (f : S → A) (hf : Measurable f) (v : BM S) : BM S where
  toFun s := qVal M v (s, f s)
  measurable_toFun := by
    have hjoint_r : Measurable (fun p : S × A ↦ M.reward p.1 p.2) :=
      (measurable_uncurry_of_continuous_of_measurable M.reward_cont M.reward_meas).comp
        measurable_swap
    have hjoint_i : Measurable (fun p : S × A ↦ ∫ s', v s' ∂(M.Q p)) :=
      v.measurable_toFun.stronglyMeasurable.integral_kernel.measurable
    exact (hjoint_r.add (measurable_const.mul hjoint_i)).comp (measurable_id.prodMk hf)
  bounded := ⟨M.R + M.β * v.supNorm, fun s ↦ abs_qVal_le M v s (f s)⟩

theorem policyEvalBM_contracting (M : BorelMDP S A) (f : S → A) (hf : Measurable f) :
    ContractingWith ⟨M.β, M.hβ0⟩ (policyEvalBM M f hf) := by
  refine ⟨by exact_mod_cast M.hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  exact BM.dist_le_of_forall (mul_nonneg M.hβ0 dist_nonneg) fun s ↦
    abs_qVal_sub_le M v w s (f s)

/-- Exact discounted infinite-horizon value `V^f ∈ BM S` of a stationary policy `f`. -/
def policyValue (M : BorelMDP S A) (f : S → A) (hf : Measurable f) : BM S :=
  (policyEvalBM_contracting M f hf).fixedPoint (policyEvalBM M f hf)

theorem policyValue_fixed (M : BorelMDP S A) (f : S → A) (hf : Measurable f) :
    policyEvalBM M f hf (policyValue M f hf) = policyValue M f hf :=
  (policyEvalBM_contracting M f hf).fixedPoint_isFixedPt

/-- **Stationary Policy Verification Inequality**: every feasible measurable stationary policy
satisfies `V^f(s) ≤ v*(s)` everywhere on `S`. -/
theorem policyValue_le_optimal (M : BorelMDP S A) (f : S → A) (hf : Measurable f)
    (hfeas : ∀ s, f s ∈ M.feas s) (s : S) :
    policyValue M f hf s ≤ optimalValueBM M s := by
  have hle : ∀ n : ℕ, ∀ x, (policyEvalBM M f hf)^[n] (optimalValueBM M) x ≤ optimalValueBM M x := by
    intro n
    induction n with
    | zero => intro _; exact le_rfl
    | succ n ih =>
      intro x
      rw [Function.iterate_succ_apply']
      have hint : ∫ s', (policyEvalBM M f hf)^[n] (optimalValueBM M) s' ∂(M.Q (x, f x)) ≤
          ∫ s', optimalValueBM M s' ∂(M.Q (x, f x)) :=
        integral_mono (BM.integrable_kernel M.Q _ x (f x)) (BM.integrable_kernel M.Q _ x (f x)) ih
      calc policyEvalBM M f hf ((policyEvalBM M f hf)^[n] (optimalValueBM M)) x
          = qVal M ((policyEvalBM M f hf)^[n] (optimalValueBM M)) (x, f x) := rfl
        _ ≤ qVal M (optimalValueBM M) (x, f x) := by
            unfold qVal; linarith [mul_le_mul_of_nonneg_left hint M.hβ0]
        _ ≤ bellmanBM M (optimalValueBM M) x := qVal_le_bellmanFun M _ (hfeas x)
        _ = optimalValueBM M x := congrFun (congrArg BM.toFun (optimalValueBM_fixed M)) x
  have hlim : Tendsto (fun n ↦ (policyEvalBM M f hf)^[n] (optimalValueBM M) s)
      atTop (𝓝 (policyValue M f hf s)) := by
    have ht := (policyEvalBM_contracting M f hf).tendsto_iterate_fixedPoint (optimalValueBM M)
    exact Metric.tendsto_atTop.mpr fun ε hε ↦ by
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp ht ε hε
      exact ⟨N, fun n hn ↦ by
        rw [Real.dist_eq]
        exact lt_of_le_of_lt (BM.abs_sub_le_dist _ _ s) (hN n hn)⟩
  exact le_of_tendsto hlim (Eventually.of_forall fun n ↦ hle n s)

/-- **Optimality of the measurable Bellman selector**: `V^{f*}(s) = v*(s)` everywhere on `S`!
Adapted from [hernandezlerma1996]; differs from the cited statement in formalization scope. -/
@[main_result, cite hernandezlerma1996 "Chapter 4, Theorem 4.2.3" (relation := adapted)]
theorem policyValue_optimal_eq (M : BorelMDP S A) (f : S → A) (hf : Measurable f)
    (hopt : ∀ s, qVal M (optimalValueBM M) (s, f s) = optimalValueBM M s) :
    policyValue M f hf = optimalValueBM M :=
  ((policyEvalBM_contracting M f hf).fixedPoint_unique (by ext s; exact hopt s)).symm

/-- Finite-horizon backward-induction value `V_N(k, s)` for a non-stationary measurable Markov
policy sequence `f : ℕ → S → A`. -/
def nonstatHorizonVal (M : BorelMDP S A) (f : ℕ → S → A) (hf : ∀ n, Measurable (f n)) :
    ℕ → ℕ → BM S
  | _, 0 => 0
  | k, N + 1 => policyEvalBM M (f k) (hf k) (nonstatHorizonVal M f hf (k + 1) N)

/-- **Exact Infinite-Horizon History-Dependent Verification Theorem**:
for ANY non-stationary sequence of feasible measurable Markov policies `(f_n)_{n ∈ ℕ}`
(with finite-horizon backward-induction value `nonstatHorizonVal M f hf k N`),
`V_N(0, s) ≤ v*(s) + β^N * ‖v*‖` and in the limit `lim_{N → ∞} V_N(0, s) ≤ v*(s)`! -/
theorem nonstationary_value_le_optimal (M : BorelMDP S A) (f : ℕ → S → A)
    (hf : ∀ n, Measurable (f n)) (hfeas : ∀ n s, f n s ∈ M.feas s) :
    ∀ (N : ℕ) (s : S),
      nonstatHorizonVal M f hf 0 N s ≤
        optimalValueBM M s + M.β ^ N * (optimalValueBM M).supNorm := by
  have hgen : ∀ (N k : ℕ) (s : S),
      nonstatHorizonVal M f hf k N s ≤
        optimalValueBM M s + M.β ^ N * (optimalValueBM M).supNorm := by
    intro N
    induction N with
    | zero =>
      intro k s
      simp only [nonstatHorizonVal, pow_zero, one_mul]
      change (0 : ℝ) ≤ optimalValueBM M s + (optimalValueBM M).supNorm
      linarith [neg_le_abs (optimalValueBM M s), (optimalValueBM M).abs_apply_le_supNorm s]
    | succ N ih =>
      intro k s
      have hint : ∫ s', nonstatHorizonVal M f hf (k + 1) N s' ∂(M.Q (s, f k s)) ≤
          ∫ s', (optimalValueBM M s' + M.β ^ N * (optimalValueBM M).supNorm)
            ∂(M.Q (s, f k s)) :=
        integral_mono (BM.integrable_kernel M.Q _ s (f k s))
          ((BM.integrable_kernel M.Q _ s (f k s)).add (integrable_const _)) (ih (k + 1))
      rw [integral_add (BM.integrable_kernel M.Q _ s (f k s)) (integrable_const _),
        integral_const] at hint
      simp only [Measure.real, measure_univ, ENNReal.toReal_one, smul_eq_mul, one_mul] at hint
      have hopt : qVal M (optimalValueBM M) (s, f k s) ≤ optimalValueBM M s :=
        (qVal_le_bellmanFun M _ (hfeas k s)).trans_eq
          (congrFun (congrArg BM.toFun (optimalValueBM_fixed M)) s)
      change qVal M (nonstatHorizonVal M f hf (k + 1) N) (s, f k s) ≤ _
      unfold qVal at hopt ⊢
      have hmul := mul_le_mul_of_nonneg_left hint M.hβ0
      calc M.reward s (f k s) +
            M.β * ∫ s', nonstatHorizonVal M f hf (k + 1) N s' ∂(M.Q (s, f k s))
          ≤ M.reward s (f k s) + M.β * ((∫ s', optimalValueBM M s' ∂(M.Q (s, f k s))) +
              M.β ^ N * (optimalValueBM M).supNorm) := by linarith
        _ = (M.reward s (f k s) + M.β * ∫ s', optimalValueBM M s' ∂(M.Q (s, f k s))) +
              M.β ^ (N + 1) * (optimalValueBM M).supNorm := by ring
        _ ≤ optimalValueBM M s + M.β ^ (N + 1) * (optimalValueBM M).supNorm := by linarith
  exact fun N s ↦ hgen N 0 s

end DiscountedBorelMDP

section FellerBorelMDP

/-- **Feller Continuous Borel MDP** on a topological state space `S` (`[OpensMeasurableSpace S]`)
and compact metric action space `A` (constant feasible set `A`):
the Bellman operator preserves `S →ᵇ ℝ` (`BoundedContinuousFunction`), giving a unique
**continuous** optimal value function `v* : S →ᵇ ℝ`! -/
structure FellerMDP (S A : Type*) [TopologicalSpace S] [MeasurableSpace S]
    [OpensMeasurableSpace S] [MetricSpace A] [CompactSpace A] [Nonempty A]
    [MeasurableSpace A] [BorelSpace A] where
  /-- Native Markov transition kernel `Q(s, a, ·)`. -/
  Q : Kernel (S × A) S
  /-- Every state-action transition is a probability measure. -/
  isMarkov : IsMarkovKernel Q
  /-- Jointly continuous bounded reward `r(s, a)`. -/
  reward : S × A → ℝ
  /-- Uniform bound constant. -/
  R : ℝ
  /-- Nonnegativity of `R`. -/
  hR : 0 ≤ R
  /-- Uniform bound `|r(s, a)| ≤ R`. -/
  reward_bdd : ∀ p, |reward p| ≤ R
  /-- Joint continuity of reward. -/
  reward_cont : Continuous reward
  /-- Feller property: `p ↦ ∫ v(s') Q(p; ds')` is jointly continuous for every `v : S →ᵇ ℝ`. -/
  feller : ∀ v : S →ᵇ ℝ, Continuous (fun p : S × A ↦ ∫ s', v s' ∂(Q p))
  /-- Discount factor `β ∈ [0, 1)`. -/
  β : ℝ
  /-- `0 ≤ β`. -/
  hβ0 : 0 ≤ β
  /-- `β < 1`. -/
  hβ1 : β < 1

attribute [instance] FellerMDP.isMarkov

variable {S A : Type*} [TopologicalSpace S] [MeasurableSpace S]
  [OpensMeasurableSpace S] [MetricSpace A] [CompactSpace A] [Nonempty A]
  [MeasurableSpace A] [BorelSpace A]

/-- Feller state-action value `Q_v(s, a) = r(s, a) + β ∫ v dQ(s, a)`. -/
def qValF (M : FellerMDP S A) (v : S →ᵇ ℝ) (p : S × A) : ℝ :=
  M.reward p + M.β * ∫ s', v s' ∂(M.Q p)

lemma qValF_cont (M : FellerMDP S A) (v : S →ᵇ ℝ) : Continuous (qValF M v) :=
  M.reward_cont.add (continuous_const.mul (M.feller v))

lemma abs_qValF_le (M : FellerMDP S A) (v : S →ᵇ ℝ) (p : S × A) :
    |qValF M v p| ≤ M.R + M.β * ‖v‖ := by
  have hint : |∫ s', v s' ∂(M.Q p)| ≤ ‖v‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := M.Q p) (f := v) (C := ‖v‖)
      (ae_of_all _ fun s' ↦ v.norm_coe_le_norm s')
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  unfold qValF
  have htri := abs_add_le (M.reward p) (M.β * ∫ s', v s' ∂(M.Q p))
  rw [abs_mul, abs_of_nonneg M.hβ0] at htri
  linarith [M.reward_bdd p, mul_le_mul_of_nonneg_left hint M.hβ0]

lemma abs_qValF_sub_le (M : FellerMDP S A) (v w : S →ᵇ ℝ) (p : S × A) :
    |qValF M v p - qValF M w p| ≤ M.β * ‖v - w‖ := by
  have hvi : Integrable v (M.Q p) :=
    (integrable_const ‖v‖).mono' v.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun s' ↦ v.norm_coe_le_norm s')
  have hwi : Integrable w (M.Q p) :=
    (integrable_const ‖w‖).mono' w.continuous.measurable.aestronglyMeasurable
      (ae_of_all _ fun s' ↦ w.norm_coe_le_norm s')
  have heq : qValF M v p - qValF M w p = M.β * ∫ s', (v s' - w s') ∂(M.Q p) := by
    unfold qValF; rw [integral_sub hvi hwi]; ring
  have hint : |∫ s', (v s' - w s') ∂(M.Q p)| ≤ ‖v - w‖ := by
    have h := norm_integral_le_of_norm_le_const (μ := M.Q p) (f := fun s' ↦ v s' - w s')
      (C := ‖v - w‖) (ae_of_all _ fun s' ↦ (v - w).norm_coe_le_norm s')
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  rw [heq, abs_mul, abs_of_nonneg M.hβ0]
  exact mul_le_mul_of_nonneg_left hint M.hβ0

/-- Feller Bellman operator on `S →ᵇ ℝ` (`BoundedContinuousFunction`). -/
def bellmanBCF (M : FellerMDP S A) (v : S →ᵇ ℝ) : S →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun s ↦ ⨆ a : A, qValF M v (s, a), by
      -- Continuity of `s ↦ sup_{a ∈ A} qValF M v (s, a)` on compact `A`!
      rw [continuous_iff_continuousAt]
      intro s₀ W hW
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hW
      have hsub : ∀ s : S,
          |((⨆ a : A, qValF M v (s, a)) - ⨆ a : A, qValF M v (s₀, a))| ≤
            ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| := fun s ↦ by
        have hb (x : S) : BddAbove (range fun a : A ↦ qValF M v (x, a)) :=
          ⟨M.R + M.β * ‖v‖, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (abs_qValF_le M v (x, a))).2⟩
        have hba : BddAbove (range fun a : A ↦ |qValF M v (s, a) - qValF M v (s₀, a)|) :=
          ⟨2 * (M.R + M.β * ‖v‖), by
            rintro _ ⟨a, rfl⟩
            linarith [abs_sub (qValF M v (s, a)) (qValF M v (s₀, a)),
              abs_qValF_le M v (s, a), abs_qValF_le M v (s₀, a)]⟩
        have h1 : (⨆ a : A, qValF M v (s, a)) - (⨆ a : A, qValF M v (s₀, a)) ≤
            ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| := by
          have : (⨆ a : A, qValF M v (s, a)) ≤
              (⨆ a : A, qValF M v (s₀, a)) + ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| :=
            ciSup_le fun a ↦ by
              linarith [le_ciSup (hb s₀) a, le_ciSup hba a,
                le_abs_self (qValF M v (s, a) - qValF M v (s₀, a))]
          linarith
        have h2 : (⨆ a : A, qValF M v (s₀, a)) - (⨆ a : A, qValF M v (s, a)) ≤
            ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| := by
          have : (⨆ a : A, qValF M v (s₀, a)) ≤
              (⨆ a : A, qValF M v (s, a)) + ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| :=
            ciSup_le fun a ↦ by
              linarith [le_ciSup (hb s) a, le_ciSup hba a,
                neg_le_abs (qValF M v (s, a) - qValF M v (s₀, a))]
          linarith
        exact abs_le.mpr ⟨by linarith, h1⟩
      -- Tube lemma on `{s₀} × univ` with `A` compact!
      have hopen : IsOpen {p : S × A | |qValF M v p - qValF M v (s₀, p.2)| < ε / 2} :=
        isOpen_lt ((qValF_cont M v).sub
          ((qValF_cont M v).comp (continuous_const.prodMk continuous_snd))).abs continuous_const
      have hcov : ({s₀} : Set S) ×ˢ (Set.univ : Set A) ⊆
          {p : S × A | |qValF M v p - qValF M v (s₀, p.2)| < ε / 2} := by
        rintro ⟨s, a⟩ ⟨rfl, _⟩; simp [half_pos hε]
      obtain ⟨U, V, hUo, _, hU0, hV0, hUV⟩ :=
        generalized_tube_lemma isCompact_singleton isCompact_univ hopen hcov
      rw [Filter.mem_map]
      refine Filter.mem_of_superset (hUo.mem_nhds (hU0 rfl)) fun s hs ↦ hball ?_
      rw [Metric.mem_ball, Real.dist_eq]
      have hle : ⨆ a : A, |qValF M v (s, a) - qValF M v (s₀, a)| ≤ ε / 2 :=
        ciSup_le fun a ↦ (hUV ⟨hs, hV0 (Set.mem_univ a)⟩).le
      exact lt_of_le_of_lt ((hsub s).trans hle) (half_lt_self hε)⟩
    (2 * (M.R + M.β * ‖v‖))
    (fun s₁ s₂ ↦ by
      have hb (s : S) : |⨆ a : A, qValF M v (s, a)| ≤ M.R + M.β * ‖v‖ := by
        have hbd : BddAbove (range fun a : A ↦ qValF M v (s, a)) :=
          ⟨M.R + M.β * ‖v‖, by rintro _ ⟨a, rfl⟩; exact (abs_le.mp (abs_qValF_le M v (s, a))).2⟩
        obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
        exact abs_le.mpr
          ⟨by linarith [(abs_le.mp (abs_qValF_le M v (s, a₀))).1, le_ciSup hbd a₀],
           ciSup_le fun a ↦ (abs_le.mp (abs_qValF_le M v (s, a))).2⟩
      rw [Real.dist_eq]
      exact (abs_sub _ _).trans ((add_le_add (hb s₁) (hb s₂)).trans_eq (by ring)))

lemma bellmanBCF_apply (M : FellerMDP S A) (v : S →ᵇ ℝ) (s : S) :
    bellmanBCF M v s = ⨆ a : A, qValF M v (s, a) := by
  simp [bellmanBCF]

/-- **`β`-Contraction of the Feller Bellman operator** on `S →ᵇ ℝ`!
Adapted from [bertsekas1978]; differs from the cited statement in formalization scope. -/
@[main_result, cite bertsekas1978 "Chapter 6, Proposition 6.1" (relation := adapted)]
theorem bellmanBCF_contracting (M : FellerMDP S A) :
    ContractingWith ⟨M.β, M.hβ0⟩ (bellmanBCF M) := by
  refine ⟨by exact_mod_cast M.hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  rw [dist_eq_norm]
  refine (BoundedContinuousFunction.norm_le (mul_nonneg M.hβ0 dist_nonneg)).mpr fun s ↦ ?_
  rw [Real.norm_eq_abs, BoundedContinuousFunction.sub_apply]
  have hle (u₁ u₂ : S →ᵇ ℝ) : bellmanBCF M u₁ s - bellmanBCF M u₂ s ≤ M.β * ‖u₁ - u₂‖ := by
    obtain ⟨a, _, ha⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
      ((qValF_cont M u₁).comp (continuous_const.prodMk continuous_id)).continuousOn
    have hb₂ : BddAbove (range fun b : A ↦ qValF M u₂ (s, b)) :=
      ⟨M.R + M.β * ‖u₂‖, by rintro _ ⟨b, rfl⟩; exact (abs_le.mp (abs_qValF_le M u₂ (s, b))).2⟩
    have h1 : bellmanBCF M u₁ s ≤ qValF M u₁ (s, a) := by
      rw [bellmanBCF_apply]; exact ciSup_le fun b ↦ ha trivial
    have h2 : qValF M u₂ (s, a) ≤ bellmanBCF M u₂ s := by
      rw [bellmanBCF_apply]; exact le_ciSup hb₂ a
    have hd := (abs_le.mp (abs_qValF_sub_le M u₁ u₂ (s, a))).2
    linarith
  rw [dist_eq_norm]
  have hwv : bellmanBCF M w s - bellmanBCF M v s ≤ M.β * ‖v - w‖ := by
    simpa only [norm_sub_rev w v] using hle w v
  exact abs_le.mpr ⟨by linarith [hwv], hle v w⟩

/-- Unique continuous optimal value function `v* : S →ᵇ ℝ`. -/
def optimalValueBCF (M : FellerMDP S A) : S →ᵇ ℝ :=
  (bellmanBCF_contracting M).fixedPoint (bellmanBCF M)

theorem optimalValueBCF_fixed (M : FellerMDP S A) :
    bellmanBCF M (optimalValueBCF M) = optimalValueBCF M :=
  (bellmanBCF_contracting M).fixedPoint_isFixedPt

theorem optimalValueBCF_unique (M : FellerMDP S A) {v : S →ᵇ ℝ} (hv : bellmanBCF M v = v) :
    v = optimalValueBCF M :=
  (bellmanBCF_contracting M).fixedPoint_unique hv

theorem valueIterationBCF_geom_conv (M : FellerMDP S A) (v₀ : S →ᵇ ℝ) (n : ℕ) :
    ‖(bellmanBCF M)^[n] v₀ - optimalValueBCF M‖ ≤ M.β ^ n * ‖v₀ - optimalValueBCF M‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := (bellmanBCF_contracting M).dist_le_mul ((bellmanBCF M)^[n] v₀) (optimalValueBCF M)
    rw [optimalValueBCF_fixed M, dist_eq_norm, dist_eq_norm] at hstep
    calc ‖bellmanBCF M ((bellmanBCF M)^[n] v₀) - optimalValueBCF M‖
        ≤ M.β * ‖(bellmanBCF M)^[n] v₀ - optimalValueBCF M‖ := by exact_mod_cast hstep
      _ ≤ M.β * (M.β ^ n * ‖v₀ - optimalValueBCF M‖) :=
          mul_le_mul_of_nonneg_left ih M.hβ0
      _ = M.β ^ (n + 1) * ‖v₀ - optimalValueBCF M‖ := by ring

/-- **Borel-measurable optimal stationary policy** for a Feller MDP (via `MeasurableBerge`).
Adapted from [bertsekas1978]; differs from the cited statement in formalization scope. -/
@[main_result, cite bertsekas1978 "Chapter 6, Proposition 6.2" (relation := adapted)]
theorem FellerMDP.exists_optimal_stationary_policy (M : FellerMDP S A) :
    ∃ f : S → A, Measurable f ∧
      ∀ s, qValF M (optimalValueBCF M) (s, f s) = optimalValueBCF M s := by
  let v := optimalValueBCF M
  have hc : ∀ _s : S, IsCompact (Set.univ : Set A) := fun _ ↦ isCompact_univ
  have hne : ∀ _s : S, (Set.univ : Set A).Nonempty := fun _ ↦ univ_nonempty
  have hM : Correspondence.IsEffrosMeasurable (fun _ : S ↦ (Set.univ : Set A)) := by
    intro U hUo
    by_cases hU : U.Nonempty
    · have heq : {s : S | ((Set.univ : Set A) ∩ U).Nonempty} = Set.univ := by
        ext s; simp [hU]
      rw [heq]; exact MeasurableSet.univ
    · have heq : {s : S | ((Set.univ : Set A) ∩ U).Nonempty} = ∅ := by
        ext s; simp [Set.not_nonempty_iff_eq_empty.mp hU]
      rw [heq]; exact MeasurableSet.empty
  have hm : ∀ a : A, Measurable (fun s ↦ qValF M v (s, a)) := fun a ↦
    ((qValF_cont M v).comp (continuous_id.prodMk continuous_const)).measurable
  have hco : ∀ s : S, Continuous (fun a ↦ qValF M v (s, a)) := fun s ↦
    (qValF_cont M v).comp (continuous_const.prodMk continuous_id)
  obtain ⟨f, hf_m, hf_opt⟩ :=
    ParametricOptimization.exists_measurable_maximizer hc hne hM hm hco
  refine ⟨f, hf_m, fun s ↦ ?_⟩
  have heq := (ParametricOptimization.mem_maximizers _ _).mp (hf_opt s) |>.2
  have hsup : ParametricOptimization.maximumValue (fun _ : S ↦ (Set.univ : Set A))
      (qValF M v) s = bellmanBCF M v s := by
    refine le_antisymm ?_ ?_
    · obtain ⟨a, _, ha⟩ := ParametricOptimization.exists_maximumValue_const
        (hc s) (hne s) (F := fun x a ↦ qValF M v (x, a))
        (fun x ↦ ((qValF_cont M v).comp (continuous_const.prodMk continuous_id)).continuousOn) s
      have hb : BddAbove (range fun b : A ↦ qValF M v (s, b)) :=
        ⟨M.R + M.β * ‖v‖, by rintro _ ⟨b, rfl⟩; exact (abs_le.mp (abs_qValF_le M v (s, b))).2⟩
      rw [bellmanBCF_apply]
      have ha' : qValF M v (s, a) =
          ParametricOptimization.maximumValue (fun _ : S ↦ (Set.univ : Set A)) (qValF M v) s := ha
      rw [← ha']
      exact le_ciSup hb a
    · rw [bellmanBCF_apply]
      exact ciSup_le fun a ↦ ParametricOptimization.le_maximumValue_const
        (hc s) (F := fun x a ↦ qValF M v (x, a))
        (fun x ↦ ((qValF_cont M v).comp (continuous_const.prodMk continuous_id)).continuousOn)
        s (Set.mem_univ a)
  exact heq.trans (hsup.trans (congrFun (congrArg DFunLike.coe (optimalValueBCF_fixed M)) s))

end FellerBorelMDP

section ShapleyZeroSumGame

/-- **Discounted Zero-Sum Borel Stochastic Game** (Shapley 1953) with native Markov kernel
`Q : Kernel (S × A × B) S`, bounded reward `r(s, a, b)`, discount `β ∈ [0, 1)`, and
one-stage saddle-point value operator `shapleyOp`. -/
structure BorelZeroSumGame (S A B : Type*) [MeasurableSpace S]
    [MeasurableSpace A] [MeasurableSpace B] where
  /-- Native Markov transition kernel `Q(s, a, b; ·)`. -/
  Q : Kernel (S × A × B) S
  /-- Every state-action-pair transition is a probability measure. -/
  isMarkov : IsMarkovKernel Q
  /-- Bounded reward paid to player 1 (maximizer) by player 2 (minimizer). -/
  reward : S → A → B → ℝ
  /-- Uniform bound constant. -/
  R : ℝ
  /-- Nonnegativity of `R`. -/
  hR : 0 ≤ R
  /-- Uniform bound `|r(s, a, b)| ≤ R`. -/
  reward_bdd : ∀ s a b, |reward s a b| ≤ R
  /-- Discount factor `β ∈ [0, 1)`. -/
  β : ℝ
  /-- `0 ≤ β`. -/
  hβ0 : 0 ≤ β
  /-- `β < 1`. -/
  hβ1 : β < 1
  /-- One-stage minimax value `sup_a inf_b (r + β ∫ v dQ)` is Borel measurable in `s`. -/
  shapley_meas : ∀ v : BM S,
    Measurable (fun s ↦ ⨆ a : A, ⨅ b : B, (reward s a b + β * ∫ s', v s' ∂(Q (s, a, b))))

attribute [instance] BorelZeroSumGame.isMarkov

variable {S A B : Type*} [MeasurableSpace S]
  [MeasurableSpace A] [MeasurableSpace B]

/-- One-stage zero-sum payoff `q_v(s, a, b) = r(s, a, b) + β ∫ v(s') Q(s, a, b; ds')`. -/
def gameQ (G : BorelZeroSumGame S A B) (v : BM S) (s : S) (a : A) (b : B) : ℝ :=
  G.reward s a b + G.β * ∫ s', v s' ∂(G.Q (s, a, b))

lemma abs_gameQ_le (G : BorelZeroSumGame S A B) (v : BM S) (s : S) (a : A) (b : B) :
    |gameQ G v s a b| ≤ G.R + G.β * v.supNorm := by
  have hint : |∫ s', v s' ∂(G.Q (s, a, b))| ≤ v.supNorm := by
    have h := norm_integral_le_of_norm_le_const (μ := G.Q (s, a, b)) (f := v) (C := v.supNorm)
      (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact v.abs_apply_le_supNorm s')
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  unfold gameQ
  have htri := abs_add_le (G.reward s a b) (G.β * ∫ s', v s' ∂(G.Q (s, a, b)))
  rw [abs_mul, abs_of_nonneg G.hβ0] at htri
  linarith [G.reward_bdd s a b, mul_le_mul_of_nonneg_left hint G.hβ0]

lemma abs_gameQ_sub_le (G : BorelZeroSumGame S A B) (v w : BM S) (s : S) (a : A) (b : B) :
    |gameQ G v s a b - gameQ G w s a b| ≤ G.β * dist v w := by
  have hvi : Integrable v (G.Q (s, a, b)) :=
    (integrable_const v.supNorm).mono' v.measurable_toFun.aestronglyMeasurable
      (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact v.abs_apply_le_supNorm s')
  have hwi : Integrable w (G.Q (s, a, b)) :=
    (integrable_const w.supNorm).mono' w.measurable_toFun.aestronglyMeasurable
      (ae_of_all _ fun s' ↦ by rw [Real.norm_eq_abs]; exact w.abs_apply_le_supNorm s')
  have heq : gameQ G v s a b - gameQ G w s a b =
      G.β * ∫ s', (v s' - w s') ∂(G.Q (s, a, b)) := by
    unfold gameQ; rw [integral_sub hvi hwi]; ring
  have hint : |∫ s', (v s' - w s') ∂(G.Q (s, a, b))| ≤ dist v w := by
    have h := norm_integral_le_of_norm_le_const (μ := G.Q (s, a, b)) (f := fun s' ↦ v s' - w s')
      (C := dist v w) (ae_of_all _ fun s' ↦ by
        rw [Real.norm_eq_abs]; exact BM.abs_sub_le_dist v w s')
    simpa only [Real.norm_eq_abs, Measure.real, measure_univ, ENNReal.toReal_one, mul_one] using h
  rw [heq, abs_mul, abs_of_nonneg G.hβ0]
  exact mul_le_mul_of_nonneg_left hint G.hβ0

/-- **Shapley Bellman operator** `(S v)(s) = sup_a inf_b (r(s, a, b) + β ∫ v dQ(s, a, b))`. -/
def shapleyOp [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B) (v : BM S) : BM S where
  toFun s := ⨆ a : A, ⨅ b : B, gameQ G v s a b
  measurable_toFun := G.shapley_meas v
  bounded := ⟨G.R + G.β * v.supNorm, fun s ↦ by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty A)
    obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
    have hbd_sup : BddAbove (range fun a : A ↦ ⨅ b : B, gameQ G v s a b) :=
      ⟨G.R + G.β * v.supNorm, by
        rintro _ ⟨a, rfl⟩
        exact (ciInf_le ⟨-(G.R + G.β * v.supNorm), by
          rintro _ ⟨b, rfl⟩; exact (abs_le.mp (abs_gameQ_le G v s a b)).1⟩ b₀).trans
          (abs_le.mp (abs_gameQ_le G v s a b₀)).2⟩
    have hlb_inf : -(G.R + G.β * v.supNorm) ≤ ⨅ b : B, gameQ G v s a₀ b :=
      le_ciInf fun b ↦ (abs_le.mp (abs_gameQ_le G v s a₀ b)).1
    exact abs_le.mpr ⟨hlb_inf.trans (le_ciSup hbd_sup a₀),
      ciSup_le fun a ↦ (ciInf_le ⟨-(G.R + G.β * v.supNorm), by
        rintro _ ⟨b, rfl⟩; exact (abs_le.mp (abs_gameQ_le G v s a b)).1⟩ b₀).trans
        (abs_le.mp (abs_gameQ_le G v s a b₀)).2⟩⟩

/-- **`β`-Contraction of the Shapley operator** (Shapley 1953) on `BM S`!
Adapted from [shapley1953]; differs from the cited statement in formalization scope. -/
@[main_result, cite shapley1953 "Theorem 1" (relation := adapted)]
theorem shapleyOp_contracting [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B) :
    ContractingWith ⟨G.β, G.hβ0⟩ (shapleyOp G) := by
  refine ⟨by exact_mod_cast G.hβ1, LipschitzWith.of_dist_le_mul fun v w ↦ ?_⟩
  refine BM.dist_le_of_forall (mul_nonneg G.hβ0 dist_nonneg) fun s ↦ ?_
  have hle (u₁ u₂ : BM S) : shapleyOp G u₁ s - shapleyOp G u₂ s ≤ G.β * dist u₁ u₂ := by
    have hbd_inf (u : BM S) (a : A) : BddBelow (range fun b : B ↦ gameQ G u s a b) :=
      ⟨-(G.R + G.β * u.supNorm), by
        rintro _ ⟨b, rfl⟩; exact (abs_le.mp (abs_gameQ_le G u s a b)).1⟩
    have hbd_sup (u : BM S) : BddAbove (range fun a : A ↦ ⨅ b : B, gameQ G u s a b) :=
      ⟨G.R + G.β * u.supNorm, by
        obtain ⟨b₀⟩ := (inferInstance : Nonempty B)
        rintro _ ⟨a, rfl⟩
        exact (ciInf_le (hbd_inf u a) b₀).trans (abs_le.mp (abs_gameQ_le G u s a b₀)).2⟩
    have h1 : shapleyOp G u₁ s ≤ shapleyOp G u₂ s + G.β * dist u₁ u₂ :=
      ciSup_le fun a ↦ by
        have hinf : (⨅ b : B, gameQ G u₁ s a b) ≤
            (⨅ b : B, gameQ G u₂ s a b) + G.β * dist u₁ u₂ := by
          have : (⨅ b : B, gameQ G u₁ s a b) - G.β * dist u₁ u₂ ≤
              ⨅ b : B, gameQ G u₂ s a b :=
            le_ciInf fun b ↦ by
              have hd := (abs_le.mp (abs_gameQ_sub_le G u₁ u₂ s a b)).2
              linarith [ciInf_le (hbd_inf u₁ a) b]
          linarith
        have hsup_le := le_ciSup (hbd_sup u₂) a
        change _ ≤ shapleyOp G u₂ s at hsup_le
        linarith [hinf, hsup_le]
    linarith [h1]
  have hwv : -(G.β * dist v w) ≤ shapleyOp G v s - shapleyOp G w s := by
    have h1 := hle w v
    rw [dist_comm w v] at h1
    linarith
  exact abs_le.mpr ⟨hwv, hle v w⟩

/-- Unique Shapley game value `v* ∈ BM S`. -/
def gameValue [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B) : BM S :=
  (shapleyOp_contracting G).fixedPoint (shapleyOp G)

theorem gameValue_fixed [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B) :
    shapleyOp G (gameValue G) = gameValue G :=
  (shapleyOp_contracting G).fixedPoint_isFixedPt

theorem gameValue_unique [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B)
    {v : BM S} (hv : shapleyOp G v = v) :
    v = gameValue G :=
  (shapleyOp_contracting G).fixedPoint_unique hv

/-- **Geometric convergence of Shapley value iteration**. -/
theorem shapleyVI_geom_conv [Nonempty A] [Nonempty B] (G : BorelZeroSumGame S A B)
    (v₀ : BM S) (n : ℕ) :
    dist ((shapleyOp G)^[n] v₀) (gameValue G) ≤ G.β ^ n * dist v₀ (gameValue G) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep := (shapleyOp_contracting G).dist_le_mul ((shapleyOp G)^[n] v₀) (gameValue G)
    rw [gameValue_fixed G] at hstep
    calc dist (shapleyOp G ((shapleyOp G)^[n] v₀)) (gameValue G)
        ≤ G.β * dist ((shapleyOp G)^[n] v₀) (gameValue G) := by exact_mod_cast hstep
      _ ≤ G.β * (G.β ^ n * dist v₀ (gameValue G)) :=
          mul_le_mul_of_nonneg_left ih G.hβ0
      _ = G.β ^ (n + 1) * dist v₀ (gameValue G) := by ring

end ShapleyZeroSumGame

end OptimizationDynamics.Game.Stochastic
