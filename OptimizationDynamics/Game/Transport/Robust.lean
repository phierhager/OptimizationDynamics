/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import OptimizationDynamics.Game.Transport.FiniteMeasure
import OptimizationDynamics.Game.Transport.Compact
import OptimizationDynamics.Foundations.Analysis.Convex.Minimax
import OptimizationDynamics.Meta.Provenance

/-!
# Attained finite Wasserstein distributionally robust optimization

Optimization is over every original native probability in the actual extended
Wasserstein-1 ball. Finite row-plan compactness and the existing Sion theorem
construct an optimizer and a multiplier from raw probability and payoff data.
Mixing an over-budget plan with the original diagonal plan and deriving a global
finite Lipschitz constant prove exactness of the bounded multiplier interval,
including radius zero. The proof assumes neither an optimum nor dual feasibility.

Exact identification of native and finite transport transfers both directions
of the optimization problem. Derived finite row maxima give an attaining
Kantorovich-style potential. Weak duality, equality of attained values and native
complementary slackness retain the original ball and payoff integrals.

Only finite metric spaces and finite nonnegative real radii are treated here.
No positive atom-mass, supplied Lipschitz-bound or strictly positive-radius
hypothesis is used. Continuous-state, noncompact and statistical guarantees are
separate scope. The results are classical formalizations; mathematical novelty
is not claimed.
-/

@[expose] public section

noncomputable section
open Finset Set OptimizationDynamics MeasureTheory ProbabilityTheory
open scoped ENNReal
namespace OptimizationDynamics.Transport

section FinitePlans

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Original nonnegative plans with a fixed first marginal and free second marginal. -/
private def RowPlan (p : A → ℝ) (π : A → A → ℝ) : Prop :=
  (∀ i j, 0 ≤ π i j) ∧ ∀ i, ∑ j, π i j = p i

/-- The original marginal transported to itself. -/
private def diag (p : A → ℝ) (i j : A) : ℝ := if i = j then p i else 0

private theorem diag_mem {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) : RowPlan p (diag p) := by
  constructor
  · intro i j
    exact ite_nonneg (hp i) le_rfl
  · intro i
    simp [diag]

omit [DecidableEq A] in
private theorem row_le {p : A → ℝ} {π : A → A → ℝ} (hπ : RowPlan p π) (i j : A) : π i j ≤ p i := by
  exact (single_le_sum (fun k _ ↦ hπ.1 i k) (mem_univ j)).trans_eq (hπ.2 i)

omit [DecidableEq A] in
/-- Original row constraints are closed and each entry is bounded by its row mass. -/
private theorem row_compact (p : A → ℝ) : IsCompact {π | RowPlan p π} := by
  have hc : IsClosed {π : A → A → ℝ | RowPlan p π} := by
    have hpos : IsClosed {π : A → A → ℝ | ∀ i j, 0 ≤ π i j} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_le continuous_const (by fun_prop)
    have hrow : IsClosed {π : A → A → ℝ | ∀ i, ∑ j, π i j = p i} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) continuous_const
    exact hpos.inter hrow
  apply (isCompact_Icc (a := (0 : A → A → ℝ)) (b := fun i _ ↦ p i)).of_isClosed_subset hc
  exact fun π hπ ↦ ⟨hπ.1, row_le hπ⟩

omit [DecidableEq A] in
private theorem row_convex (p : A → ℝ) : Convex ℝ {π | RowPlan p π} := by
  intro π hπ κ hκ a b ha hb hab
  refine ⟨fun i j ↦ add_nonneg (mul_nonneg ha (hπ.1 i j)) (mul_nonneg hb (hκ.1 i j)), ?_⟩
  intro i
  change (∑ j, (a * π i j + b * κ i j)) = p i
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, hπ.2, hκ.2, ← add_mul, hab, one_mul]

private def payoff (f : A → ℝ) : (A → A → ℝ) → ℝ := Transport.transportCost (fun _ j ↦ f j)

private theorem payoff_diag (p f : A → ℝ) : payoff f (diag p) = ∑ i, p i * f i := by
  simp [payoff, Transport.transportCost, diag]

private theorem cost_diag [MetricSpace A] (p : A → ℝ) :
    Transport.transportCost (fun i j ↦ dist i j) (diag p) = 0 := by
  simp [Transport.transportCost, diag, ite_mul]

omit [Fintype A] [DecidableEq A] in
/-- Every payoff on the original finite metric space has a derived global bound. -/
private theorem finite_lipschitz [Finite A] [MetricSpace A] (f : A → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ i j, |f i - f j| ≤ L * dist i j := by
  classical
  let := Fintype.ofFinite A
  let L := ∑ i, ∑ j, |f i - f j| / dist i j
  have hnonneg (i j : A) : 0 ≤ |f i - f j| / dist i j := div_nonneg (abs_nonneg _) dist_nonneg
  refine ⟨L, sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ hnonneg i j, fun i j ↦ ?_⟩
  by_cases hij : i = j
  · simp [hij]
  · have hd : 0 < dist i j := dist_pos.mpr hij
    have hle : |f i - f j| / dist i j ≤ L :=
      (single_le_sum (fun k _ ↦ hnonneg i k) (mem_univ j)).trans
        (single_le_sum (fun k _ ↦ sum_nonneg fun l _ ↦ hnonneg k l) (mem_univ i))
    exact (div_le_iff₀ hd).mp hle

private theorem payoff_lipschitz [MetricSpace A] {p : A → ℝ} {π : A → A → ℝ}
    (hπ : RowPlan p π) {f : A → ℝ} {L : ℝ}
    (hL : ∀ i j, |f i - f j| ≤ L * dist i j) :
    payoff f π - payoff f (diag p) ≤ L * Transport.transportCost (fun i j ↦ dist i j) π := by
  have hc : Transport.IsCoupling p (fun j ↦ ∑ i, π i j) π := ⟨hπ.1, hπ.2, fun _ ↦ rfl⟩
  have he : (∑ j, (∑ i, π i j) * f j) = payoff f π := by
    simp only [sum_mul, payoff, Transport.transportCost]
    exact sum_comm
  have h := Transport.lipschitzExpectationBound_of_coupling hc hL
  rw [← payoff_diag, he, abs_sub_comm] at h
  exact (le_abs_self _).trans h

private def lagrange [MetricSpace A] (f : A → ℝ) (ρ ℓ : ℝ) (π : A → A → ℝ) : ℝ :=
  payoff f π + ℓ * (ρ - Transport.transportCost (fun i j ↦ dist i j) π)

omit [DecidableEq A] in
/-- Mixing any over-budget plan with the original self-plan repairs its cost.
The derived Lipschitz bound makes the truncated Lagrange penalty strictly exact,
including when the radius is zero. -/
private theorem repair_strict [MetricSpace A] {p : A → ℝ} (hp : ∀ i, 0 ≤ p i)
    {f : A → ℝ} {L ρ : ℝ} (hρ : 0 ≤ ρ)
    (hL : ∀ i j, |f i - f j| ≤ L * dist i j)
    {π : A → A → ℝ} (hπ : RowPlan p π)
    (hbad : ρ < Transport.transportCost (fun i j ↦ dist i j) π) :
    ∃ κ, RowPlan p κ ∧ Transport.transportCost (fun i j ↦ dist i j) κ = ρ ∧
      lagrange f ρ (L + 1) π < payoff f κ := by
  classical
  let C := Transport.transportCost (fun i j ↦ dist i j) π
  have hC : 0 < C := lt_of_le_of_lt hρ hbad
  let t := ρ / C
  have ht0 : 0 ≤ t := div_nonneg hρ hC.le
  have ht1 : t ≤ 1 := (div_le_one hC).mpr hbad.le
  have htC : t * C = ρ := div_mul_cancel₀ _ hC.ne'
  let κ := t • π + (1 - t) • diag p
  have hκ : RowPlan p κ := row_convex p hπ (diag_mem hp) ht0 (sub_nonneg.mpr ht1) (by ring)
  have hc : Transport.transportCost (fun i j ↦ dist i j) κ = ρ := by
    dsimp only [κ]
    rw [Transport.transportCost_smul_add, cost_diag, mul_zero, add_zero]
    exact htC
  have hf : payoff f κ = t * payoff f π + (1 - t) * payoff f (diag p) :=
    Transport.transportCost_smul_add _ _ _ _ _
  have hbound := mul_le_mul_of_nonneg_left (payoff_lipschitz hπ hL) (sub_nonneg.mpr ht1)
  have he : (1 - t) * (L * C) = L * (C - ρ) := by
    calc
      (1 - t) * (L * C) = L * (C - t * C) := by ring
      _ = L * (C - ρ) := by rw [htC]
  rw [he] at hbound
  refine ⟨κ, hκ, hc, ?_⟩
  change payoff f π + (L + 1) * (ρ - C) < payoff f κ
  change ρ < C at hbad
  nlinarith [hf, hbound]

omit [DecidableEq A] in
/-- Compact Sion constructs an actual original plan and multiplier. Strict repair
derives budget feasibility; scalar minimization derives complementary slackness. -/
private theorem raw_primal_dual [MetricSpace A] {p : A → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : A → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ ℓ : ℝ, 0 ≤ ℓ ∧ ∃ π, RowPlan p π ∧
      Transport.transportCost (fun i j ↦ dist i j) π ≤ ρ ∧
      ℓ * (ρ - Transport.transportCost (fun i j ↦ dist i j) π) = 0 ∧
      (∀ κ, RowPlan p κ → lagrange f ρ ℓ κ ≤ payoff f π) ∧
      (∀ κ, RowPlan p κ → Transport.transportCost (fun i j ↦ dist i j) κ ≤ ρ →
        payoff f κ ≤ payoff f π) := by
  classical
  obtain ⟨L, hL0, hL⟩ := finite_lipschitz f
  let R := L + 1
  have hR : 0 ≤ R := by dsimp [R]; linarith
  have hmin (κ : A → A → ℝ) : ConvexOn ℝ (Icc (0 : ℝ) R) (fun ℓ ↦ lagrange f ρ ℓ κ) := by
    refine ⟨convex_Icc _ _, ?_⟩
    intro a ha b hb s t hs ht hst
    dsimp [lagrange]
    exact le_of_eq (by nlinarith [congrArg (fun x : ℝ ↦ payoff f κ * x) hst])
  have hmax (ℓ : ℝ) : ConcaveOn ℝ {π | RowPlan p π} (lagrange f ρ ℓ) := by
    refine ⟨row_convex p, ?_⟩
    intro π hπ κ hκ s t hs ht hst
    dsimp only [lagrange, payoff]
    rw [Transport.transportCost_smul_add, Transport.transportCost_smul_add]
    simp only [smul_eq_mul]
    exact le_of_eq (by nlinarith [congrArg (fun x : ℝ ↦ ℓ * ρ * x) hst])
  obtain ⟨ℓ, hℓ, π, hπ, hS⟩ := Minimax.sion_exists_saddlePoint
    (s := Icc (0 : ℝ) R) (t := {π | RowPlan p π}) (f := lagrange f ρ)
    ⟨0, le_rfl, hR⟩ isCompact_Icc (convex_Icc _ _)
    ⟨diag p, diag_mem hp⟩ (row_compact p) (row_convex p)
    (fun κ _ ↦ (by unfold lagrange; fun_prop :
      Continuous (fun ℓ ↦ lagrange f ρ ℓ κ)).continuousOn.lowerSemicontinuousOn)
    (fun κ _ ↦ (hmin κ).quasiconvexOn)
    (fun ℓ _ ↦ (by unfold lagrange payoff Transport.transportCost; fun_prop :
      Continuous (lagrange f ρ ℓ)).continuousOn.upperSemicontinuousOn)
    (fun ℓ _ ↦ (hmax ℓ).quasiconcaveOn)
  have hcost : Transport.transportCost (fun i j ↦ dist i j) π ≤ ρ := by
    by_contra! hbad
    obtain ⟨κ, hκ, hc, hstrict⟩ := repair_strict hp hρ hL hπ hbad
    have hS1 := hS ℓ hℓ κ hκ
    have hS2 := hS R ⟨hR, le_rfl⟩ π hπ
    rw [lagrange, hc, sub_self, mul_zero, add_zero] at hS1
    exact (not_lt_of_ge (hS1.trans hS2)) hstrict
  have hc0 : ℓ * (ρ - Transport.transportCost (fun i j ↦ dist i j) π) = 0 := by
    have h := hS 0 ⟨le_rfl, hR⟩ π hπ
    dsimp [lagrange] at h
    nlinarith [mul_nonneg hℓ.1 (sub_nonneg.mpr hcost)]
  have hupper (κ) (hκ : RowPlan p κ) : lagrange f ρ ℓ κ ≤ payoff f π := by
    have h := hS ℓ hℓ κ hκ
    simpa only [lagrange, hc0, add_zero] using h
  refine ⟨ℓ, hℓ.1, π, hπ, hcost, hc0, hupper, ?_⟩
  intro κ hκ hc
  have h := hupper κ hκ
  dsimp [lagrange] at h
  nlinarith [mul_nonneg hℓ.1 (sub_nonneg.mpr hc)]

omit [DecidableEq A] in
private theorem lagrange_as_score [MetricSpace A] (f : A → ℝ) (ρ ℓ : ℝ) (π : A → A → ℝ) :
    lagrange f ρ ℓ π = ℓ * ρ +
      Transport.transportCost (fun i j ↦ f j - ℓ * dist i j) π := by
  simp only [lagrange, payoff, Transport.transportCost, mul_sub,
    sum_sub_distrib, mul_left_comm, ← mul_sum]
  ring

omit [DecidableEq A] in
private theorem envelope_bound [MetricSpace A] {p f v : A → ℝ} {π : A → A → ℝ}
    (hπ : RowPlan p π) {ρ ℓ : ℝ} (hv : ∀ i j, f j - ℓ * dist i j ≤ v i) :
    lagrange f ρ ℓ π ≤ ℓ * ρ + ∑ i, p i * v i := by
  rw [lagrange_as_score]
  gcongr
  unfold Transport.transportCost
  apply sum_le_sum
  intro i _
  calc
    ∑ j, π i j * (f j - ℓ * dist i j) ≤ ∑ j, π i j * v i :=
      sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv i j) (hπ.1 i j)
    _ = p i * v i := by rw [← sum_mul, hπ.2]

omit [DecidableEq A] in
/-- Original finite row maxima construct an attaining dual potential and row plan. -/
private theorem exists_envelope [Nonempty A] [MetricSpace A] {p : A → ℝ}
    (hp : ∀ i, 0 ≤ p i) (f : A → ℝ) (ρ ℓ : ℝ) :
    ∃ v : A → ℝ, (∀ i j, f j - ℓ * dist i j ≤ v i) ∧
      (∀ i, ∃ j, v i = f j - ℓ * dist i j) ∧
      ∃ κ, RowPlan p κ ∧ lagrange f ρ ℓ κ = ℓ * ρ + ∑ i, p i * v i := by
  classical
  have hex (i : A) : ∃ j, ∀ k, f k - ℓ * dist i k ≤ f j - ℓ * dist i j := by
    obtain ⟨j, _, hj⟩ := exists_max_image (univ : Finset A)
      (fun j ↦ f j - ℓ * dist i j) univ_nonempty
    exact ⟨j, fun k ↦ hj k (mem_univ k)⟩
  choose m hm using hex
  let v (i : A) := f (m i) - ℓ * dist i (m i)
  let κ (i j : A) := if j = m i then p i else 0
  refine ⟨v, hm, fun i ↦ ⟨m i, rfl⟩, κ, ?_, ?_⟩
  · refine ⟨fun i j ↦ ite_nonneg (hp i) le_rfl, fun i ↦ ?_⟩
    simp [κ]
  · rw [lagrange_as_score]
    simp [Transport.transportCost, κ, v, ite_mul]

omit [DecidableEq A] in
/-- The constructed original plan and row-max potential attain both finite values. -/
private theorem raw_duality [Nonempty A] [MetricSpace A] {p : A → ℝ} (hp : ∀ i, 0 ≤ p i)
    (f : A → ℝ) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ (π : A → A → ℝ) (ℓ : ℝ) (v : A → ℝ), RowPlan p π ∧ 0 ≤ ℓ ∧
      Transport.transportCost (fun i j ↦ dist i j) π ≤ ρ ∧
      (∀ i j, f j - ℓ * dist i j ≤ v i) ∧
      (∀ i, ∃ j, v i = f j - ℓ * dist i j) ∧
      payoff f π = ℓ * ρ + ∑ i, p i * v i ∧
      (∀ κ, RowPlan p κ → Transport.transportCost (fun i j ↦ dist i j) κ ≤ ρ →
        payoff f κ ≤ payoff f π) ∧
      (∀ (r : ℝ) (w : A → ℝ), 0 ≤ r → (∀ i j, f j - r * dist i j ≤ w i) →
        payoff f π ≤ r * ρ + ∑ i, p i * w i) := by
  classical
  obtain ⟨ℓ, hℓ, π, hπ, hc, hcomp, hupper, hmax⟩ := raw_primal_dual hp f hρ
  obtain ⟨v, hv, hvmax, κ, hκ, he⟩ := exists_envelope hp f ρ ℓ
  have heq : payoff f π = ℓ * ρ + ∑ i, p i * v i := by
    apply le_antisymm
    · have h := envelope_bound hπ hv (ρ := ρ)
      simpa only [lagrange, hcomp, add_zero] using h
    · rw [← he]
      exact hupper κ hκ
  refine ⟨π, ℓ, v, hπ, hℓ, hc, hv, hvmax, heq, hmax, ?_⟩
  intro r w hr hw
  have h := envelope_bound hπ hw (ρ := ρ)
  dsimp [lagrange] at h
  nlinarith [mul_nonneg hr (sub_nonneg.mpr hc)]
end FinitePlans

section Native

variable {A : Type*} [Fintype A] [MetricSpace A]
  [MeasurableSpace A] [MeasurableSingletonClass A]

/-- Push the actual second marginal of an original row plan to a native probability. -/
private theorem native_plan {μ : Measure A} [IsProbabilityMeasure μ] {π : A → A → ℝ}
    (hπ : RowPlan (atomWeights μ) π) :
    ∃ ν : ProbabilityMeasure A, (∀ f : A → ℝ, (∫ a, f a ∂(ν : Measure A)) = payoff f π) ∧
      wassersteinOneEDist μ ν ≤
        ENNReal.ofReal (Transport.transportCost (fun i j ↦ dist i j) π) := by
  let q (j : A) := ∑ i, π i j
  have hq : q ∈ simplex A := by
    refine ⟨fun j ↦ sum_nonneg fun i _ ↦ hπ.1 i j, ?_⟩
    dsimp [q]
    rw [sum_comm]
    simp_rw [hπ.2]
    exact (atomWeights_mem_simplex μ).2
  let ν : ProbabilityMeasure A := ⟨Transport.weightMeasure q, isProbabilityMeasure_weightMeasure hq⟩
  have hc : Transport.IsCoupling (atomWeights μ) q π := ⟨hπ.1, hπ.2, fun _ ↦ rfl⟩
  refine ⟨ν, fun f ↦ ?_, ?_⟩
  · rw [integral_eq_atomWeights]
    change (∑ a, (Transport.weightMeasure q).real {a} * f a) = payoff f π
    simp_rw [weightMeasure_real_singleton q hq.1]
    simp only [q, sum_mul, payoff, Transport.transportCost]
    exact sum_comm
  · have h := hc.wassersteinOneEDist_le
    rw [weightMeasure_atomWeights] at h
    exact h

/-- Every probability in the original native ball has an actual cost-minimizing
finite plan, preserving all payoff integrals. -/
private theorem plan_of_native_ball (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure A) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hν : wassersteinOneEDist μ ν ≤ ENNReal.ofReal ρ) :
    ∃ π, RowPlan (atomWeights μ) π ∧
      Transport.transportCost (fun i j ↦ dist i j) π ≤ ρ ∧
      Transport.transportCost (fun i j ↦ dist i j) π = (wassersteinOneEDist μ ν).toReal ∧
      ∀ f : A → ℝ, payoff f π = ∫ a, f a ∂(ν : Measure A) := by
  obtain ⟨π, hπ, he⟩ := Transport.exists_optimalCoupling
    (atomWeights_nonneg μ) (atomWeights_nonneg (ν : Measure A))
    (by rw [(atomWeights_mem_simplex μ).2, (atomWeights_mem_simplex (ν : Measure A)).2])
    (fun i j ↦ dist i j)
  have hc0 : 0 ≤ Transport.transportCost (fun i j ↦ dist i j) π :=
    sum_nonneg fun i _ ↦ sum_nonneg fun j _ ↦ mul_nonneg (hπ.1 i j) dist_nonneg
  have hcost : Transport.transportCost (fun i j ↦ dist i j) π ≤ ρ := by
    rw [wassersteinOneEDist_eq_finite_cost, ← he] at hν
    have h := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hν
    simpa only [ENNReal.toReal_ofReal hc0, ENNReal.toReal_ofReal hρ] using h
  refine ⟨π, ⟨hπ.1, hπ.2.1⟩, hcost, ?_, fun f ↦ ?_⟩
  · rw [wassersteinOneEDist_eq_finite_cost, ← he, ENNReal.toReal_ofReal hc0]
  · rw [integral_eq_atomWeights]
    simp_rw [← hπ.2.2, sum_mul]
    exact sum_comm

omit [Fintype A] in
/-- **Finite native Wasserstein weak duality.** Every original law in the
Wasserstein ball is bounded by every nonnegative multiplier and pointwise
feasible potential. No optimizer or positive-support assumption is needed. -/
@[folklore]
theorem wasserstein_robust_weak_duality [Finite A] (μ : Measure A) [IsProbabilityMeasure μ]
    (ν : ProbabilityMeasure A) {f v : A → ℝ} {ρ ℓ : ℝ} (hρ : 0 ≤ ρ) (hℓ : 0 ≤ ℓ)
    (hν : wassersteinOneEDist μ ν ≤ ENNReal.ofReal ρ)
    (hv : ∀ i j, f j - ℓ * dist i j ≤ v i) :
    (∫ a, f a ∂(ν : Measure A)) ≤ ℓ * ρ + ∫ a, v a ∂μ := by
  let := Fintype.ofFinite A
  obtain ⟨π, hπ, hc, _, hf⟩ := plan_of_native_ball μ ν hρ hν
  rw [← hf, integral_eq_atomWeights]
  have h := envelope_bound hπ hv (ρ := ρ)
  dsimp [lagrange] at h
  nlinarith [mul_nonneg hℓ (sub_nonneg.mpr hc)]

omit [Fintype A] in
/-- **Attained finite native Wasserstein robust duality.** Original probability
mass, an arbitrary payoff and a nonnegative finite radius construct an actual
worst-case native law, nonnegative multiplier and exact finite row-max potential.
Their values agree; they dominate every original law in the native Wasserstein
ball and minimize over every feasible dual pair. Complementary slackness uses
the actual native Wasserstein cost. Radius zero and zero source weights are included. -/
@[main_result, folklore]
theorem exists_wasserstein_robust_primal_dual [Finite A]
    (μ : Measure A) [IsProbabilityMeasure μ] (f : A → ℝ)
    {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ∃ (ν : ProbabilityMeasure A) (ℓ : ℝ) (v : A → ℝ),
      wassersteinOneEDist μ ν ≤ ENNReal.ofReal ρ ∧ 0 ≤ ℓ ∧
      (∀ i j, f j - ℓ * dist i j ≤ v i) ∧
      (∀ i, ∃ j, v i = f j - ℓ * dist i j) ∧
      (∫ a, f a ∂(ν : Measure A)) = ℓ * ρ + ∫ a, v a ∂μ ∧
      ℓ * (ρ - (wassersteinOneEDist μ ν).toReal) = 0 ∧
      (∀ η : ProbabilityMeasure A, wassersteinOneEDist μ η ≤ ENNReal.ofReal ρ →
        (∫ a, f a ∂(η : Measure A)) ≤ ∫ a, f a ∂(ν : Measure A)) ∧
      (∀ (r : ℝ) (w : A → ℝ), 0 ≤ r → (∀ i j, f j - r * dist i j ≤ w i) →
        (∫ a, f a ∂(ν : Measure A)) ≤ r * ρ + ∫ a, w a ∂μ) := by
  classical
  let := Fintype.ofFinite A
  let := nonempty_of_isProbabilityMeasure μ
  obtain ⟨π, ℓ, v, hπ, hℓ, hc, hv, hvmax, he, hmax, hdual⟩ := raw_duality
    (atomWeights_nonneg μ) f hρ
  obtain ⟨ν, hf, hν⟩ := native_plan hπ
  have hνball := hν.trans (ENNReal.ofReal_le_ofReal hc)
  refine ⟨ν, ℓ, v, hνball, hℓ, hv, hvmax, ?_, ?_, ?_, ?_⟩
  · rw [hf, integral_eq_atomWeights, he]
  · obtain ⟨κ, hκ, hκcost, hκW, hκf⟩ := plan_of_native_ball μ ν hρ hνball
    rw [← hκW]
    have h := envelope_bound hκ hv (ρ := ρ)
    dsimp [lagrange] at h
    have hvalue : payoff f κ = payoff f π := (hκf f).trans (hf f)
    rw [← he, hvalue] at h
    nlinarith [mul_nonneg hℓ (sub_nonneg.mpr hκcost)]
  · intro η hη
    obtain ⟨κ, hκ, hκcost, _, hκf⟩ := plan_of_native_ball μ η hρ hη
    rw [hf, ← hκf]
    exact hmax κ hκ hκcost
  · intro r w hr hw
    rw [hf, integral_eq_atomWeights]
    exact hdual r w hr hw
end Native

end OptimizationDynamics.Transport
