/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.DecisionProcess.Finite.ActionValue
import OptimizationDynamics.DecisionProcess.Finite.Optimality
import OptimizationDynamics.DecisionProcess.Finite.OccupancyPolicy
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.DecisionProcess.Finite.HistoryOptimality
public import OptimizationDynamics.Game.MeanField.FiniteOccupancy
import OptimizationDynamics.Game.MeanField.FiniteHistory

/-!
# Softmax mean-field Q-Bellman operator and regularized mean-field equilibria

Given a finite discounted mean-field game `G` and positive regularization temperature `τ > 0`,
we define the softmax policy `softmaxPolicy τ Q`, the log-sum-exp soft value `softStateValue τ Q`,
the induced discounted population `inducedPopulation G μ τ Q`, and the mean-field soft Bellman
operator `mfSoftBellman G μ τ`.

We prove that `softStateValue` is 1-Lipschitz in the supremum norm, `softmaxPolicy` is
`(2 / τ)`-Lipschitz into statewise `ℓ₁` variation, and the discounted population is Lipschitz in
the policy. Under Lipschitz state coupling (`L_c`), whenever the contraction modulus
`q = γ + 2 γ L_c / (τ (1 - γ)²) < 1`, Banach's fixed-point theorem constructs the unique
entropy-regularized mean-field equilibrium `(QStar, piStar, mStar)`, which we show minimizes the
entropy-regularized frozen MDP value over all stationary randomized policies and yields an
explicit `O(τ log |A| / (1 - γ))`-approximate full-history Nash equilibrium.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics

variable {S : Type*} {A : S → Type*} [Fintype S] [∀ s, Fintype (A s)]
  [∀ s, Nonempty (A s)]

/-- Unnormalized Gibbs-Boltzmann weight `exp(-Q(s, a) / τ)` in cost convention. -/
noncomputable def softmaxWeight (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) (a : A s) : ℝ :=
  Real.exp (-Q s a / τ)

/-- Partition function `∑ a, exp(-Q(s, a) / τ)` at state `s`. -/
noncomputable def softmaxZ (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) : ℝ :=
  ∑ a, softmaxWeight τ Q s a

omit [Fintype S] [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
theorem softmaxWeight_pos (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) (a : A s) :
    0 < softmaxWeight τ Q s a :=
  Real.exp_pos _

omit [Fintype S] in
theorem softmaxZ_pos (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) :
    0 < softmaxZ τ Q s := by
  obtain ⟨a₀⟩ := (inferInstance : Nonempty (A s))
  exact Finset.sum_pos (fun a _ ↦ softmaxWeight_pos τ Q s a) ⟨a₀, mem_univ a₀⟩

/-- Softmax (Gibbs-Boltzmann) stationary randomized policy at temperature `τ`. -/
noncomputable def softmaxPolicy (τ : ℝ) (Q : (s : S) → A s → ℝ) : StationaryPolicy S A :=
  fun s ↦
    ⟨fun a ↦ softmaxWeight τ Q s a / softmaxZ τ Q s,
      ⟨fun a ↦ div_nonneg (softmaxWeight_pos τ Q s a).le (softmaxZ_pos τ Q s).le, by
        simp only [div_eq_mul_inv, ← sum_mul]
        exact mul_inv_cancel₀ (softmaxZ_pos τ Q s).ne'⟩⟩

omit [Fintype S] in
theorem softmaxPolicy_apply (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) (a : A s) :
    (softmaxPolicy τ Q s).1 a = Real.exp (-Q s a / τ) / softmaxZ τ Q s := rfl

omit [Fintype S] in
theorem softmaxPolicy_pos (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) (a : A s) :
    0 < (softmaxPolicy τ Q s).1 a :=
  div_pos (softmaxWeight_pos τ Q s a) (softmaxZ_pos τ Q s)

/-- Soft (log-sum-exp) state value `-τ * log ∑ a exp(-Q(s, a) / τ)` in cost convention. -/
noncomputable def softStateValue (τ : ℝ) (Q : (s : S) → A s → ℝ) (s : S) : ℝ :=
  -τ * Real.log (softmaxZ τ Q s)

omit [Fintype S] in
/-- The soft value lies below the hard minimum action value. -/
theorem softStateValue_le_qStateValue {τ : ℝ} (hτ : 0 < τ)
    (Q : (s : S) → A s → ℝ) (s : S) :
    softStateValue τ Q s ≤ FiniteMDP.qStateValue Q s := by
  obtain ⟨a₀, ha₀⟩ := FiniteMDP.exists_q_minimizer Q s
  have hsingle : Real.exp (-FiniteMDP.qStateValue Q s / τ) ≤ softmaxZ τ Q s := by
    rw [← ha₀]
    exact Finset.single_le_sum (fun a _ ↦ (softmaxWeight_pos τ Q s a).le) (mem_univ a₀)
  have hlog : -FiniteMDP.qStateValue Q s / τ ≤ Real.log (softmaxZ τ Q s) := by
    rw [← Real.log_exp (-FiniteMDP.qStateValue Q s / τ)]
    exact Real.log_le_log (Real.exp_pos _) hsingle
  have hmul : -FiniteMDP.qStateValue Q s ≤ τ * Real.log (softmaxZ τ Q s) := by
    rwa [div_le_iff₀' hτ] at hlog
  unfold softStateValue
  linarith

omit [Fintype S] in
/-- Entropy-regularization gap between the hard minimum and soft state value is at most
`τ * log |A s|`. -/
theorem qStateValue_sub_softStateValue_le {τ : ℝ} (hτ : 0 < τ)
    (Q : (s : S) → A s → ℝ) (s : S) :
    FiniteMDP.qStateValue Q s - softStateValue τ Q s ≤
      τ * Real.log (Fintype.card (A s) : ℝ) := by
  have hterm (a : A s) :
      softmaxWeight τ Q s a ≤ Real.exp (-FiniteMDP.qStateValue Q s / τ) := by
    unfold softmaxWeight
    apply Real.exp_le_exp.2
    have hle := FiniteMDP.qStateValue_le Q s a
    exact div_le_div_of_nonneg_right (by linarith) hτ.le
  have hsum : softmaxZ τ Q s ≤
      (Fintype.card (A s) : ℝ) * Real.exp (-FiniteMDP.qStateValue Q s / τ) := by
    calc
      softmaxZ τ Q s ≤ ∑ _ : A s, Real.exp (-FiniteMDP.qStateValue Q s / τ) :=
        Finset.sum_le_sum fun a _ ↦ hterm a
      _ = (Fintype.card (A s) : ℝ) * Real.exp (-FiniteMDP.qStateValue Q s / τ) := by
        simp [Finset.sum_const, nsmul_eq_mul]
  have hcard : (0 : ℝ) < Fintype.card (A s) := Nat.cast_pos.mpr Fintype.card_pos
  have hlog : Real.log (softmaxZ τ Q s) ≤
      Real.log (Fintype.card (A s) : ℝ) + (-FiniteMDP.qStateValue Q s / τ) := by
    calc
      Real.log (softmaxZ τ Q s) ≤
          Real.log ((Fintype.card (A s) : ℝ) * Real.exp (-FiniteMDP.qStateValue Q s / τ)) :=
        Real.log_le_log (softmaxZ_pos τ Q s) hsum
      _ = Real.log (Fintype.card (A s) : ℝ) +
          Real.log (Real.exp (-FiniteMDP.qStateValue Q s / τ)) :=
        Real.log_mul hcard.ne' (Real.exp_pos _).ne'
      _ = Real.log (Fintype.card (A s) : ℝ) + (-FiniteMDP.qStateValue Q s / τ) := by
        rw [Real.log_exp]
  have hmul : τ * Real.log (softmaxZ τ Q s) ≤
      τ * Real.log (Fintype.card (A s) : ℝ) - FiniteMDP.qStateValue Q s := by
    calc
      τ * Real.log (softmaxZ τ Q s) ≤
          τ * (Real.log (Fintype.card (A s) : ℝ) + (-FiniteMDP.qStateValue Q s / τ)) :=
        mul_le_mul_of_nonneg_left hlog hτ.le
      _ = τ * Real.log (Fintype.card (A s) : ℝ) - FiniteMDP.qStateValue Q s := by
        field_simp
        ring
  unfold softStateValue
  linarith

/-- The soft state value `softStateValue τ` is 1-Lipschitz in the supremum norm. -/
@[folklore]
theorem norm_softStateValue_sub_le {τ : ℝ} (hτ : 0 < τ) (Q R : (s : S) → A s → ℝ) :
    ‖softStateValue τ Q - softStateValue τ R‖ ≤ ‖Q - R‖ := by
  have hhalf (Q₁ Q₂ : (s : S) → A s → ℝ) (s : S) :
      softStateValue τ Q₁ s - softStateValue τ Q₂ s ≤ ‖Q₁ - Q₂‖ := by
    have hZ : Real.exp (-‖Q₁ - Q₂‖ / τ) * softmaxZ τ Q₂ s ≤ softmaxZ τ Q₁ s := by
      unfold softmaxZ
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun a _ ↦ ?_
      unfold softmaxWeight
      rw [← Real.exp_add]
      apply Real.exp_le_exp.2
      have hcoord : |Q₁ s a - Q₂ s a| ≤ ‖Q₁ - Q₂‖ :=
        (norm_le_pi_norm ((Q₁ - Q₂) s) a).trans (norm_le_pi_norm (Q₁ - Q₂) s)
      have hq : Q₁ s a ≤ Q₂ s a + ‖Q₁ - Q₂‖ := by linarith [(abs_le.mp hcoord).2]
      calc
        -‖Q₁ - Q₂‖ / τ + -Q₂ s a / τ = -(Q₂ s a + ‖Q₁ - Q₂‖) / τ := by ring
        _ ≤ -Q₁ s a / τ := div_le_div_of_nonneg_right (by linarith) hτ.le
    have hlog : -‖Q₁ - Q₂‖ / τ + Real.log (softmaxZ τ Q₂ s) ≤
        Real.log (softmaxZ τ Q₁ s) := by
      calc
        -‖Q₁ - Q₂‖ / τ + Real.log (softmaxZ τ Q₂ s) =
            Real.log (Real.exp (-‖Q₁ - Q₂‖ / τ)) + Real.log (softmaxZ τ Q₂ s) := by
          rw [Real.log_exp]
        _ = Real.log (Real.exp (-‖Q₁ - Q₂‖ / τ) * softmaxZ τ Q₂ s) :=
          (Real.log_mul (Real.exp_pos _).ne' (softmaxZ_pos τ Q₂ s).ne').symm
        _ ≤ Real.log (softmaxZ τ Q₁ s) :=
          Real.log_le_log (mul_pos (Real.exp_pos _) (softmaxZ_pos τ Q₂ s)) hZ
    have hmul : -‖Q₁ - Q₂‖ + τ * Real.log (softmaxZ τ Q₂ s) ≤
        τ * Real.log (softmaxZ τ Q₁ s) := by
      calc
        -‖Q₁ - Q₂‖ + τ * Real.log (softmaxZ τ Q₂ s) =
            τ * (-‖Q₁ - Q₂‖ / τ + Real.log (softmaxZ τ Q₂ s)) := by
          field_simp
        _ ≤ τ * Real.log (softmaxZ τ Q₁ s) :=
          mul_le_mul_of_nonneg_left hlog hτ.le
    unfold softStateValue
    linarith
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, abs_sub_le_iff]
  refine ⟨hhalf Q R s, ?_⟩
  simpa only [norm_sub_rev] using hhalf R Q s

/-- Softmax policies are `(2 / τ)`-Lipschitz from the supremum norm to per-state `ℓ₁`
variation. -/
@[folklore]
theorem softmaxPolicy_l1_sub_le {τ : ℝ} (hτ : 0 < τ)
    (Q R : (s : S) → A s → ℝ) (s : S) :
    ∑ a, |(softmaxPolicy τ Q s).1 a - (softmaxPolicy τ R s).1 a| ≤ (2 / τ) * ‖Q - R‖ := by
  let p₁ : A s → ℝ := (softmaxPolicy τ Q s).1
  let p₀ : A s → ℝ := (softmaxPolicy τ R s).1
  let σ : A s → ℝ := fun a ↦ if p₁ a ≥ p₀ a then 1 else -1
  let Δ : A s → ℝ := fun a ↦ Q s a - R s a
  let w : A s → ℝ → ℝ := fun a t ↦ Real.exp (-((1 - t) * R s a + t * Q s a) / τ)
  let Z : ℝ → ℝ := fun t ↦ ∑ a, w a t
  let p : A s → ℝ → ℝ := fun a t ↦ w a t / Z t
  let φ : ℝ → ℝ := fun t ↦ ∑ a, σ a * p a t
  have hZ_pos (t : ℝ) : 0 < Z t := by
    obtain ⟨a₀⟩ := (inferInstance : Nonempty (A s))
    exact Finset.sum_pos (fun a _ ↦ Real.exp_pos _) ⟨a₀, mem_univ a₀⟩
  have hp_pos (a : A s) (t : ℝ) : 0 ≤ p a t :=
    div_nonneg (Real.exp_pos _).le (hZ_pos t).le
  have hp_sum (t : ℝ) : ∑ a, p a t = 1 := by
    simp only [p, div_eq_mul_inv, ← sum_mul]
    exact mul_inv_cancel₀ (hZ_pos t).ne'
  have hw_deriv (a : A s) (t : ℝ) :
      HasDerivAt (w a) (w a t * (-Δ a / τ)) t := by
    have hin : HasDerivAt (fun u : ℝ ↦ -((1 - u) * R s a + u * Q s a) / τ) (-Δ a / τ) t := by
      have hlin : (fun u : ℝ ↦ -((1 - u) * R s a + u * Q s a) / τ) =
          (fun u : ℝ ↦ -R s a / τ + (-Δ a / τ) * u) := by
        funext u
        dsimp [Δ]
        ring
      rw [hlin]
      convert ((hasDerivAt_const t (-R s a / τ)).fun_add
        ((hasDerivAt_id t).const_mul (-Δ a / τ))) using 1
      · funext u
        simp
      · ring
    simpa [w, mul_comm] using hin.exp
  have hZ_deriv (t : ℝ) : HasDerivAt Z (∑ b, w b t * (-Δ b / τ)) t := by
    convert HasDerivAt.fun_sum fun b _ ↦ hw_deriv b t
  have hp_deriv (a : A s) (t : ℝ) :
      HasDerivAt (p a) (p a t * ((∑ b, p b t * Δ b) - Δ a) / τ) t := by
    have hq := (hw_deriv a t).div (hZ_deriv t) (hZ_pos t).ne'
    convert hq using 1
    have hZne : Z t ≠ 0 := (hZ_pos t).ne'
    dsimp [p]
    have hsum1 : ∑ b, w b t / Z t * Δ b = (∑ b, w b t * Δ b) / Z t := by
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    have hsum2 : ∑ b, w b t * (-Δ b / τ) = -(∑ b, w b t * Δ b) / τ := by
      have hterm : ∀ b, w b t * (-Δ b / τ) = -(w b t * Δ b) / τ := fun b ↦ by ring
      simp_rw [hterm, ← Finset.sum_div, Finset.sum_neg_distrib]
    rw [hsum1, hsum2]
    field_simp
    ring
  have hφ_deriv (t : ℝ) :
      HasDerivAt φ (∑ a, σ a * (p a t * ((∑ b, p b t * Δ b) - Δ a) / τ)) t := by
    convert HasDerivAt.fun_sum fun a _ ↦ (hp_deriv a t).const_mul (σ a)
  have hcont : ContinuousOn φ (Set.Icc 0 1) :=
    fun t _ ↦ (hφ_deriv t).continuousAt.continuousWithinAt
  have hdiff : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt φ
      (∑ a, σ a * (p a t * ((∑ b, p b t * Δ b) - Δ a) / τ)) t :=
    fun t _ ↦ hφ_deriv t
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope φ
    (fun t ↦ ∑ a, σ a * (p a t * ((∑ b, p b t * Δ b) - Δ a) / τ))
    zero_lt_one hcont hdiff
  have hφ1 : φ 1 = ∑ a, σ a * p₁ a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    dsimp [p, Z, w, p₁, softmaxPolicy, softmaxZ, softmaxWeight]
    simp
  have hφ0 : φ 0 = ∑ a, σ a * p₀ a := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    dsimp [p, Z, w, p₀, softmaxPolicy, softmaxZ, softmaxWeight]
    simp
  have habs_eq : ∑ a, |p₁ a - p₀ a| = φ 1 - φ 0 := by
    rw [hφ1, hφ0, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    dsimp [σ]
    split_ifs with h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]; ring
    · rw [abs_of_neg (sub_neg.mpr (not_le.mp h))]; ring
  have hslope : φ 1 - φ 0 =
      ∑ a, σ a * (p a c * ((∑ b, p b c * Δ b) - Δ a) / τ) := by
    simpa [sub_zero, div_one] using hc.symm
  have hΔ_bound (a : A s) : |Δ a| ≤ ‖Q - R‖ := by
    dsimp [Δ]
    exact (norm_le_pi_norm ((Q - R) s) a).trans (norm_le_pi_norm (Q - R) s)
  have havg_bound : |∑ b, p b c * Δ b| ≤ ‖Q - R‖ := by
    calc
      |∑ b, p b c * Δ b| ≤ ∑ b, |p b c * Δ b| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ b, p b c * |Δ b| := by
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hp_pos b c)]
      _ ≤ ∑ b, p b c * ‖Q - R‖ :=
        Finset.sum_le_sum fun b _ ↦ mul_le_mul_of_nonneg_left (hΔ_bound b) (hp_pos b c)
      _ = ‖Q - R‖ := by rw [← Finset.sum_mul, hp_sum c, one_mul]
  rw [show ∑ a, |(softmaxPolicy τ Q s).1 a - (softmaxPolicy τ R s).1 a| = φ 1 - φ 0 from habs_eq,
    hslope]
  calc
    ∑ a, σ a * (p a c * ((∑ b, p b c * Δ b) - Δ a) / τ) ≤
        ∑ a, |σ a * (p a c * ((∑ b, p b c * Δ b) - Δ a) / τ)| :=
      Finset.sum_le_sum fun a _ ↦ le_abs_self _
    _ = ∑ a, p a c * (|(∑ b, p b c * Δ b) - Δ a| / τ) := by
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hσ_abs : |σ a| = 1 := by dsimp [σ]; split_ifs <;> norm_num
      rw [abs_mul, hσ_abs, one_mul, abs_div, abs_mul, abs_of_nonneg (hp_pos a c),
        abs_of_pos hτ, mul_div_assoc]
    _ ≤ ∑ a, p a c * (2 * ‖Q - R‖ / τ) := by
      refine Finset.sum_le_sum fun a _ ↦ ?_
      refine mul_le_mul_of_nonneg_left
        (div_le_div_of_nonneg_right ?_ hτ.le) (hp_pos a c)
      calc
        |(∑ b, p b c * Δ b) - Δ a| ≤ |∑ b, p b c * Δ b| + |Δ a| := abs_sub _ _
        _ ≤ ‖Q - R‖ + ‖Q - R‖ := add_le_add havg_bound (hΔ_bound a)
        _ = 2 * ‖Q - R‖ := by ring
    _ = (2 / τ) * ‖Q - R‖ := by
      rw [← Finset.sum_mul, hp_sum c, one_mul, div_mul_eq_mul_div, mul_div_assoc]

/-- Exact value of the arithmetico-geometric series `∑' n, n * γⁿ = γ / (1 - γ)²`. -/
theorem tsum_nat_mul_pow_eq {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) :
    (∑' n : ℕ, (n : ℝ) * γ ^ n) = γ / (1 - γ) ^ 2 := by
  have hs_geom : Summable (fun n : ℕ ↦ γ ^ n) := summable_geometric_of_lt_one hγ0 hγ1
  have hs_nat : Summable (fun n : ℕ ↦ (n : ℝ) * γ ^ n) := by
    simpa [Real.norm_of_nonneg hγ0] using
      summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := γ)
        (by simpa [Real.norm_eq_abs, abs_of_nonneg hγ0] using hγ1)
  have hshift : (∑' n : ℕ, (n : ℝ) * γ ^ n) =
      ∑' n : ℕ, (n + 1 : ℝ) * γ ^ (n + 1) := by
    rw [hs_nat.tsum_eq_zero_add]
    simp
  have hsplit : (∑' n : ℕ, (n + 1 : ℝ) * γ ^ (n + 1)) =
      γ * (∑' n : ℕ, (n : ℝ) * γ ^ n) + γ * (∑' n : ℕ, γ ^ n) := by
    calc
      (∑' n : ℕ, (n + 1 : ℝ) * γ ^ (n + 1)) =
          ∑' n : ℕ, (γ * ((n : ℝ) * γ ^ n) + γ * γ ^ n) := by
        refine tsum_congr fun n ↦ ?_
        rw [pow_succ']
        ring
      _ = (∑' n : ℕ, γ * ((n : ℝ) * γ ^ n)) + (∑' n : ℕ, γ * γ ^ n) :=
        Summable.tsum_add (hs_nat.mul_left γ) (hs_geom.mul_left γ)
      _ = γ * (∑' n : ℕ, (n : ℝ) * γ ^ n) + γ * (∑' n : ℕ, γ ^ n) := by
        rw [tsum_mul_left, tsum_mul_left]
  have heq1 : (∑' n : ℕ, (n : ℝ) * γ ^ n) =
      γ * (∑' n : ℕ, (n : ℝ) * γ ^ n) + γ * (1 - γ)⁻¹ := by
    conv_lhs => rw [hshift, hsplit, tsum_geometric_of_lt_one hγ0 hγ1]
  have h1γ : 1 - γ ≠ 0 := sub_ne_zero.mpr hγ1.ne'
  have heq2 : (1 - γ) * (∑' n : ℕ, (n : ℝ) * γ ^ n) = γ / (1 - γ) := by
    calc
      (1 - γ) * (∑' n : ℕ, (n : ℝ) * γ ^ n) =
          (∑' n : ℕ, (n : ℝ) * γ ^ n) - γ * (∑' n : ℕ, (n : ℝ) * γ ^ n) := by ring
      _ = γ * (1 - γ)⁻¹ := by linarith
      _ = γ / (1 - γ) := by ring
  calc
    (∑' n : ℕ, (n : ℝ) * γ ^ n) = ((1 - γ) * (∑' n : ℕ, (n : ℝ) * γ ^ n)) / (1 - γ) := by
      field_simp
    _ = (γ / (1 - γ)) / (1 - γ) := by rw [heq2]
    _ = γ / (1 - γ) ^ 2 := by rw [div_div, ← sq]

namespace FiniteMeanFieldGame

variable (G : FiniteMeanFieldGame S A)

/-- Soft Q-Bellman operator of a finite MDP at regularization temperature `τ`. -/
noncomputable def softQOperator (M : FiniteMDP S A) (τ : ℝ)
    (Q : (s : S) → A s → ℝ) : (s : S) → A s → ℝ :=
  M.actionValue (softStateValue τ Q)

/-- Discounted state population induced by the softmax policy `softmaxPolicy τ Q`. -/
noncomputable def inducedPopulation (μ : S → ℝ) (τ : ℝ)
    (Q : (s : S) → A s → ℝ) : S → ℝ :=
  population (G.base.occupancy (softmaxPolicy τ Q) μ)

theorem inducedPopulation_eq_stateOccupancy (μ : S → ℝ) (τ : ℝ) (Q : (s : S) → A s → ℝ) :
    G.inducedPopulation μ τ Q = G.base.stateOccupancy (softmaxPolicy τ Q) μ := by
  funext s
  simp [inducedPopulation, population, FiniteMDP.occupancy, ← Finset.mul_sum,
    (softmaxPolicy τ Q s).property.2]

/-- Mean-field soft Bellman operator `T_MF Q`: evaluates the frozen MDP at the induced
softmax population `inducedPopulation G μ τ Q` with soft continuation values. -/
noncomputable def mfSoftBellman (μ : S → ℝ) (τ : ℝ)
    (Q : (s : S) → A s → ℝ) : (s : S) → A s → ℝ :=
  softQOperator (G.frozenMDP (G.inducedPopulation μ τ Q)) τ Q

omit [∀ s, Nonempty (A s)] in
/-- Statewise `ℓ₁` perturbation bound for `n`-step state distributions under two stationary
policies. -/
theorem stateDistribution_l1_sub_le (π₁ π₂ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {δ : ℝ} (hδ : ∀ s, ∑ a, |(π₁ s).1 a - (π₂ s).1 a| ≤ δ) (n : ℕ) :
    ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| ≤
      (n : ℝ) * δ := by
  induction n with
  | zero => simp [FiniteMDP.stateDistribution]
  | succ n ih =>
    have hmem2 := G.base.stateDistribution_mem π₂ hμ n
    have hK_sum (s : S) : ∑ t, G.base.policyTransition π₁ s t = 1 :=
      (G.base.policyTransition_mem π₁ s).2
    have hK_nonneg (s t : S) : 0 ≤ G.base.policyTransition π₁ s t :=
      (G.base.policyTransition_mem π₁ s).1 t
    have hP_sum (s : S) (a : A s) : ∑ t, G.base.transition s a t = 1 :=
      (G.base.transition_mem s a).2
    have hP_nonneg (s t : S) (a : A s) : 0 ≤ G.base.transition s a t :=
      (G.base.transition_mem s a).1 t
    have hK_diff (s : S) :
        ∑ t, |G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t| ≤ δ := by
      calc
        ∑ t, |G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t| =
            ∑ t, |∑ a, ((π₁ s).1 a - (π₂ s).1 a) * G.base.transition s a t| := by
          refine Finset.sum_congr rfl fun t _ ↦ ?_
          simp only [FiniteControlledProcess.policyTransition, FiniteProbability.mix,
            ← Finset.sum_sub_distrib, sub_mul]
        _ ≤ ∑ t, ∑ a, |((π₁ s).1 a - (π₂ s).1 a) * G.base.transition s a t| :=
          Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
        _ = ∑ a, ∑ t, |(π₁ s).1 a - (π₂ s).1 a| * G.base.transition s a t := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [abs_mul, abs_of_nonneg (hP_nonneg s t a)]
        _ = ∑ a, |(π₁ s).1 a - (π₂ s).1 a| := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [← Finset.mul_sum, hP_sum s a, mul_one]
        _ ≤ δ := hδ s
    have hsplit (t : S) :
        G.base.stateDistribution π₁ μ (n + 1) t - G.base.stateDistribution π₂ μ (n + 1) t =
          (∑ s, (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s) *
              G.base.policyTransition π₁ s t) +
            (∑ s, G.base.stateDistribution π₂ μ n s *
              (G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t)) := by
      rw [G.base.stateDistribution_succ, G.base.stateDistribution_succ, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      ring
    calc
      ∑ t, |G.base.stateDistribution π₁ μ (n + 1) t - G.base.stateDistribution π₂ μ (n + 1) t| ≤
          ∑ t, (|∑ s, (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s) *
                G.base.policyTransition π₁ s t| +
              |∑ s, G.base.stateDistribution π₂ μ n s *
                (G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t)|) := by
        refine Finset.sum_le_sum fun t _ ↦ ?_
        rw [hsplit t]
        exact abs_add_le _ _
      _ = (∑ t, |∑ s, (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s) *
              G.base.policyTransition π₁ s t|) +
            (∑ t, |∑ s, G.base.stateDistribution π₂ μ n s *
              (G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t)|) :=
        Finset.sum_add_distrib
      _ ≤ (∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s|) +
            (∑ s, G.base.stateDistribution π₂ μ n s *
              ∑ t, |G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t|) := by
        refine add_le_add ?_ ?_
        · calc
            ∑ t, |∑ s, (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s) *
                  G.base.policyTransition π₁ s t| ≤
                ∑ t, ∑ s, |(G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s) *
                  G.base.policyTransition π₁ s t| :=
              Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| *
                  ∑ t, G.base.policyTransition π₁ s t := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hK_nonneg s t)]
            _ = ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| := by
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [hK_sum s, mul_one]
        · calc
            ∑ t, |∑ s, G.base.stateDistribution π₂ μ n s *
                  (G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t)| ≤
                ∑ t, ∑ s, |G.base.stateDistribution π₂ μ n s *
                  (G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t)| :=
              Finset.sum_le_sum fun t _ ↦ Finset.abs_sum_le_sum_abs _ _
            _ = ∑ s, G.base.stateDistribution π₂ μ n s *
                  ∑ t, |G.base.policyTransition π₁ s t - G.base.policyTransition π₂ s t| := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun s _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [abs_mul, abs_of_nonneg (hmem2.1 s)]
      _ ≤ (n : ℝ) * δ + (∑ s, G.base.stateDistribution π₂ μ n s * δ) :=
        add_le_add ih (Finset.sum_le_sum fun s _ ↦
          mul_le_mul_of_nonneg_left (hK_diff s) (hmem2.1 s))
      _ = ((n + 1 : ℕ) : ℝ) * δ := by
        rw [← Finset.sum_mul, hmem2.2, one_mul]
        push_cast
        ring

omit [∀ s, Nonempty (A s)] in
/-- Discounted state occupancy `ℓ₁` perturbation bound in terms of policy variation. -/
theorem stateOccupancy_l1_sub_le (π₁ π₂ : StationaryPolicy S A) {μ : S → ℝ}
    (hμ : μ ∈ simplex S) {δ : ℝ} (hδ : ∀ s, ∑ a, |(π₁ s).1 a - (π₂ s).1 a| ≤ δ) :
    ∑ s, |G.base.stateOccupancy π₁ μ s - G.base.stateOccupancy π₂ μ s| ≤
      ((G.base.discount : ℝ) / (1 - (G.base.discount : ℝ)) ^ 2) * δ := by
  have hs1 (s : S) := G.base.summable_discounted_visits π₁ hμ s
  have hs2 (s : S) := G.base.summable_discounted_visits π₂ hμ s
  have hs_nat : Summable (fun n : ℕ ↦ (n : ℝ) * (G.base.discount : ℝ) ^ n) := by
    simpa [Real.norm_of_nonneg G.base.discount.coe_nonneg] using
      summable_pow_mul_geometric_of_norm_lt_one (k := 1) (r := (G.base.discount : ℝ))
        (by simpa [Real.norm_eq_abs, abs_of_nonneg G.base.discount.coe_nonneg] using
          G.base.discount_lt_one)
  have hsum_term (n : ℕ) :
      (G.base.discount : ℝ) ^ n *
          ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| ≤
        (n : ℝ) * (G.base.discount : ℝ) ^ n * δ := by
    calc
      (G.base.discount : ℝ) ^ n *
          ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| ≤
          (G.base.discount : ℝ) ^ n * ((n : ℝ) * δ) :=
        mul_le_mul_of_nonneg_left (G.stateDistribution_l1_sub_le π₁ π₂ hμ hδ n)
          (pow_nonneg G.base.discount.coe_nonneg _)
      _ = (n : ℝ) * (G.base.discount : ℝ) ^ n * δ := by ring
  have hs_sum : Summable (fun n : ℕ ↦
      (G.base.discount : ℝ) ^ n *
        ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) hsum_term (hs_nat.mul_right δ)
    exact mul_nonneg (pow_nonneg G.base.discount.coe_nonneg _)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have hs_abs (s : S) : Summable (fun n : ℕ ↦
      (G.base.discount : ℝ) ^ n *
        |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s|) := by
    refine Summable.of_nonneg_of_le (fun n ↦ ?_) (fun n ↦ ?_) hs_sum
    · exact mul_nonneg (pow_nonneg G.base.discount.coe_nonneg _) (abs_nonneg _)
    · refine mul_le_mul_of_nonneg_left
        (Finset.single_le_sum
          (f := fun t ↦
            |G.base.stateDistribution π₁ μ n t - G.base.stateDistribution π₂ μ n t|)
          (fun t _ ↦ abs_nonneg _) (mem_univ s))
        (pow_nonneg G.base.discount.coe_nonneg _)
  calc
    ∑ s, |G.base.stateOccupancy π₁ μ s - G.base.stateOccupancy π₂ μ s| =
        ∑ s, |∑' n, (G.base.discount : ℝ) ^ n *
          (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s)| := by
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [FiniteMDP.stateOccupancy, FiniteMDP.stateOccupancy, ← (hs1 s).tsum_sub (hs2 s)]
      congr 1
      refine tsum_congr fun n ↦ ?_
      ring
    _ ≤ ∑ s, ∑' n, (G.base.discount : ℝ) ^ n *
          |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| := by
      refine Finset.sum_le_sum fun s _ ↦ ?_
      have hle := norm_tsum_le_tsum_norm (f := fun n ↦ (G.base.discount : ℝ) ^ n *
        (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s))
      have hsumm : Summable (fun n ↦ ‖(G.base.discount : ℝ) ^ n *
          (G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s)‖) := by
        refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) (hs_abs s)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg G.base.discount.coe_nonneg _)]
      have hle' := hle hsumm
      simp only [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (pow_nonneg G.base.discount.coe_nonneg _)] at hle'
      exact hle'
    _ = ∑' n : ℕ, (G.base.discount : ℝ) ^ n *
          ∑ s, |G.base.stateDistribution π₁ μ n s - G.base.stateDistribution π₂ μ n s| := by
      rw [← Summable.tsum_finsetSum (fun s _ ↦ hs_abs s)]
      refine tsum_congr fun n ↦ ?_
      rw [Finset.mul_sum]
    _ ≤ ∑' n : ℕ, ((n : ℝ) * (G.base.discount : ℝ) ^ n * δ) :=
      hs_sum.tsum_le_tsum hsum_term (hs_nat.mul_right δ)
    _ = ((G.base.discount : ℝ) / (1 - (G.base.discount : ℝ)) ^ 2) * δ := by
      rw [tsum_mul_right, tsum_nat_mul_pow_eq G.base.discount.coe_nonneg G.base.discount_lt_one]

/-- Lipschitz stability of the induced discounted softmax population in `Q`. -/
@[folklore]
theorem norm_inducedPopulation_sub_le {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ : ℝ} (hτ : 0 < τ) (Q R : (s : S) → A s → ℝ) :
    ‖G.inducedPopulation μ τ Q - G.inducedPopulation μ τ R‖ ≤
      (2 * (G.base.discount : ℝ) / (τ * (1 - (G.base.discount : ℝ)) ^ 2)) * ‖Q - R‖ := by
  have hl1 := G.stateOccupancy_l1_sub_le (softmaxPolicy τ Q) (softmaxPolicy τ R) hμ
    (δ := (2 / τ) * ‖Q - R‖) (fun s ↦ softmaxPolicy_l1_sub_le hτ Q R s)
  apply (pi_norm_le_iff_of_nonneg (by
    have h1 : 0 ≤ (G.base.discount : ℝ) := G.base.discount.coe_nonneg
    positivity)).2
  intro s
  rw [Pi.sub_apply, Real.norm_eq_abs, G.inducedPopulation_eq_stateOccupancy,
    G.inducedPopulation_eq_stateOccupancy]
  have hsingle : |G.base.stateOccupancy (softmaxPolicy τ Q) μ s -
      G.base.stateOccupancy (softmaxPolicy τ R) μ s| ≤
      ∑ s', |G.base.stateOccupancy (softmaxPolicy τ Q) μ s' -
        G.base.stateOccupancy (softmaxPolicy τ R) μ s'| :=
    Finset.single_le_sum
      (f := fun s' ↦ |G.base.stateOccupancy (softmaxPolicy τ Q) μ s' -
        G.base.stateOccupancy (softmaxPolicy τ R) μ s'|)
      (fun _ _ ↦ abs_nonneg _) (mem_univ s)
  refine hsingle.trans (hl1.trans_eq ?_)
  have h1γ : 1 - (G.base.discount : ℝ) ≠ 0 :=
    (sub_pos.mpr (show (G.base.discount : ℝ) < 1 from G.base.discount_lt_one)).ne'
  field_simp

/-- Contraction modulus of the mean-field soft Bellman operator `mfSoftBellman`:
`γ + 2 γ L_c / (τ (1 - γ)²)`. -/
noncomputable def mfSoftContractionModulus (G : FiniteMeanFieldGame S A) (τ Lc : ℝ) : ℝ :=
  (G.base.discount : ℝ) +
    2 * (G.base.discount : ℝ) * Lc / (τ * (1 - (G.base.discount : ℝ)) ^ 2)

omit [∀ s, Fintype (A s)] [∀ s, Nonempty (A s)] in
theorem mfSoftContractionModulus_nonneg {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc) :
    0 ≤ G.mfSoftContractionModulus τ Lc := by
  unfold mfSoftContractionModulus
  have h1 : 0 ≤ (G.base.discount : ℝ) := G.base.discount.coe_nonneg
  positivity

/-- Lipschitz bound on `mfSoftBellman G μ τ` for Lipschitz population coupling. -/
theorem norm_mfSoftBellman_sub_le {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (Q R : (s : S) → A s → ℝ) :
    ‖G.mfSoftBellman μ τ Q - G.mfSoftBellman μ τ R‖ ≤
      G.mfSoftContractionModulus τ Lc * ‖Q - R‖ := by
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (G.mfSoftContractionModulus_nonneg hτ hLc) (norm_nonneg _))).2
  intro s
  apply (pi_norm_le_iff_of_nonneg
    (mul_nonneg (G.mfSoftContractionModulus_nonneg hτ hLc) (norm_nonneg _))).2
  intro a
  change |G.mfSoftBellman μ τ Q s a - G.mfSoftBellman μ τ R s a| ≤ _
  let mQ := G.inducedPopulation μ τ Q
  let mR := G.inducedPopulation μ τ R
  have hdiff : G.mfSoftBellman μ τ Q s a - G.mfSoftBellman μ τ R s a =
      (G.coupling mQ s - G.coupling mR s) +
        G.base.discount * ∑ s', G.base.transition s a s' *
          (softStateValue τ Q s' - softStateValue τ R s') := by
    calc
      G.mfSoftBellman μ τ Q s a - G.mfSoftBellman μ τ R s a =
          (G.coupling mQ s - G.coupling mR s) +
            G.base.discount * (∑ s', G.base.transition s a s' * softStateValue τ Q s' -
              ∑ s', G.base.transition s a s' * softStateValue τ R s') := by
        simp only [mfSoftBellman, softQOperator, FiniteMDP.actionValue,
          FiniteProbability.expectation, frozenMDP, mQ, mR]
        ring
      _ = _ := by
        congr 2
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        ring
  have hc_bound : |G.coupling mQ s - G.coupling mR s| ≤
      (2 * G.base.discount * Lc / (τ * (1 - G.base.discount) ^ 2)) * ‖Q - R‖ := by
    have h1 : |G.coupling mQ s - G.coupling mR s| ≤ ‖G.coupling mQ - G.coupling mR‖ :=
      norm_le_pi_norm (G.coupling mQ - G.coupling mR) s
    have h2 : ‖G.coupling mQ - G.coupling mR‖ ≤ Lc * ‖mQ - mR‖ := hcoup mQ mR
    have h3 : ‖mQ - mR‖ ≤ (2 * G.base.discount / (τ * (1 - G.base.discount) ^ 2)) * ‖Q - R‖ :=
      G.norm_inducedPopulation_sub_le hμ hτ Q R
    calc
      |G.coupling mQ s - G.coupling mR s| ≤ Lc * ‖mQ - mR‖ := h1.trans h2
      _ ≤ Lc * ((2 * G.base.discount / (τ * (1 - G.base.discount) ^ 2)) * ‖Q - R‖) :=
        mul_le_mul_of_nonneg_left h3 hLc
      _ = (2 * G.base.discount * Lc / (τ * (1 - G.base.discount) ^ 2)) * ‖Q - R‖ := by ring
  have hv_bound :
      |G.base.discount * ∑ s', G.base.transition s a s' *
          (softStateValue τ Q s' - softStateValue τ R s')| ≤
        G.base.discount * ‖Q - R‖ := by
    have hP_nonneg (s' : S) : 0 ≤ G.base.transition s a s' := (G.base.transition_mem s a).1 s'
    have hP_sum : ∑ s', G.base.transition s a s' = 1 := (G.base.transition_mem s a).2
    have hV : ∀ s', |softStateValue τ Q s' - softStateValue τ R s'| ≤ ‖Q - R‖ := fun s' ↦
      (norm_le_pi_norm (softStateValue τ Q - softStateValue τ R) s').trans
        (norm_softStateValue_sub_le hτ Q R)
    rw [abs_mul, abs_of_nonneg G.base.discount.coe_nonneg]
    refine mul_le_mul_of_nonneg_left ?_ G.base.discount.coe_nonneg
    calc
      |∑ s', G.base.transition s a s' * (softStateValue τ Q s' - softStateValue τ R s')| ≤
          ∑ s', |G.base.transition s a s' * (softStateValue τ Q s' - softStateValue τ R s')| :=
        Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s', G.base.transition s a s' * |softStateValue τ Q s' - softStateValue τ R s'| := by
        refine Finset.sum_congr rfl fun s' _ ↦ ?_
        rw [abs_mul, abs_of_nonneg (hP_nonneg s')]
      _ ≤ ∑ s', G.base.transition s a s' * ‖Q - R‖ :=
        Finset.sum_le_sum fun s' _ ↦ mul_le_mul_of_nonneg_left (hV s') (hP_nonneg s')
      _ = ‖Q - R‖ := by rw [← Finset.sum_mul, hP_sum, one_mul]
  calc
    |G.mfSoftBellman μ τ Q s a - G.mfSoftBellman μ τ R s a| ≤
        |G.coupling mQ s - G.coupling mR s| +
          |G.base.discount * ∑ s', G.base.transition s a s' *
            (softStateValue τ Q s' - softStateValue τ R s')| := by
      rw [hdiff]
      exact abs_add_le _ _
    _ ≤ (2 * G.base.discount * Lc / (τ * (1 - G.base.discount) ^ 2)) * ‖Q - R‖ +
          G.base.discount * ‖Q - R‖ := add_le_add hc_bound hv_bound
    _ = G.mfSoftContractionModulus τ Lc * ‖Q - R‖ := by
      unfold mfSoftContractionModulus
      ring

/-- **Mean-field soft Bellman contraction.** Whenever
`γ + 2 γ L_c / (τ (1 - γ)²) < 1`, `mfSoftBellman G μ τ` is a strict contraction in the
supremum norm. -/
@[main_result, folklore]
theorem mfSoftBellman_contracting {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) :
    ContractingWith (Real.toNNReal (G.mfSoftContractionModulus τ Lc)) (G.mfSoftBellman μ τ) := by
  refine ⟨Real.toNNReal_lt_one.mpr hq, LipschitzWith.of_dist_le_mul fun Q R ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm,
    Real.coe_toNNReal _ (G.mfSoftContractionModulus_nonneg hτ hLc)]
  exact G.norm_mfSoftBellman_sub_le hμ hτ hLc hcoup Q R

/-- Unique regularized mean-field Q-function constructed by Banach's fixed-point theorem. -/
noncomputable def regMFEQ {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) : (s : S) → A s → ℝ :=
  (G.mfSoftBellman_contracting hμ hτ hLc hcoup hq).fixedPoint (G.mfSoftBellman μ τ)

/-- Softmax stationary policy of the constructed regularized mean-field equilibrium. -/
noncomputable def regMFEPolicy {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) : StationaryPolicy S A :=
  softmaxPolicy τ (G.regMFEQ hμ hτ hLc hcoup hq)

/-- Self-consistent equilibrium population of the constructed regularized MFE. -/
noncomputable def regMFEPopulation {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) : S → ℝ :=
  G.inducedPopulation μ τ (G.regMFEQ hμ hτ hLc hcoup hq)

theorem regMFE_Q_fixed {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) :
    G.mfSoftBellman μ τ (G.regMFEQ hμ hτ hLc hcoup hq) =
      G.regMFEQ hμ hτ hLc hcoup hq :=
  (G.mfSoftBellman_contracting hμ hτ hLc hcoup hq).fixedPoint_isFixedPt

theorem regMFE_Q_unique {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1)
    {Q : (s : S) → A s → ℝ} (hQ : G.mfSoftBellman μ τ Q = Q) :
    Q = G.regMFEQ hμ hτ hLc hcoup hq :=
  (G.mfSoftBellman_contracting hμ hτ hLc hcoup hq).fixedPoint_unique hQ

/-- Entropy-regularized MDP whose running cost under stationary policy `σ` is
`M.cost s a + τ * log (σ s a)`. -/
noncomputable def entropyMDP (M : FiniteMDP S A) (τ : ℝ) (σ : StationaryPolicy S A) :
    FiniteMDP S A :=
  { M with cost := fun s a ↦ M.cost s a + τ * Real.log ((σ s).1 a) }

/-- Maximum log action-space cardinality `max_s log |A_s|`. -/
noncomputable def maxLogActionCard (S : Type*) (A : S → Type*) [Fintype S] [Nonempty S]
    [∀ s, Fintype (A s)] : ℝ :=
  Finset.univ.sup' univ_nonempty (fun s : S ↦ Real.log (Fintype.card (A s) : ℝ))

/-- **Gibbs variational optimality and approximate Nash guarantee for the constructed
regularized MFE (`20.15`).**
1. Against the frozen population `mStar = G.regMFEPopulation ...`, the softmax policy `piStar`
   minimizes the entropy-regularized policy value among ALL stationary randomized policies.
2. Against every unregularized full-history deviation `σ : FullHistoryPolicy A`, `piStar` is an
   explicit `ε`-Nash equilibrium with `ε = τ * max_s log |A s| / (1 - γ)`. -/
@[main_result, folklore]
theorem regMFE_regularized_optimal_and_epsilon_nash [Nonempty S] {μ : S → ℝ} (hμ : μ ∈ simplex S)
    {τ Lc : ℝ} (hτ : 0 < τ) (hLc : 0 ≤ Lc)
    (hcoup : ∀ m₁ m₂, ‖G.coupling m₁ - G.coupling m₂‖ ≤ Lc * ‖m₁ - m₂‖)
    (hq : G.mfSoftContractionModulus τ Lc < 1) :
    let piStar := G.regMFEPolicy hμ hτ hLc hcoup hq
    let mStar := G.regMFEPopulation hμ hτ hLc hcoup hq
    let MStar := G.frozenMDP mStar
    (∀ σ : StationaryPolicy S A,
      (entropyMDP MStar τ piStar).policyValue piStar ≤ (entropyMDP MStar τ σ).policyValue σ) ∧
    (∀ σ : FullHistoryPolicy A,
      MStar.historyReturn (fun _ _ ↦ piStar) μ ≤
        MStar.historyReturn σ μ + τ * maxLogActionCard S A / (1 - G.base.discount)) := by
  intro piStar mStar MStar
  let QStar := G.regMFEQ hμ hτ hLc hcoup hq
  let Hmax := maxLogActionCard S A
  have hfixed : MStar.actionValue (softStateValue τ QStar) = QStar :=
    G.regMFE_Q_fixed hμ hτ hLc hcoup hq
  have hlog_softmax (s : S) (a : A s) :
      QStar s a + τ * Real.log ((piStar s).1 a) = softStateValue τ QStar s := by
    rw [show piStar s = softmaxPolicy τ QStar s from rfl, softmaxPolicy_apply]
    rw [Real.log_div (Real.exp_pos _).ne' (softmaxZ_pos τ QStar s).ne', Real.log_exp]
    unfold softStateValue
    field_simp
    ring
  have hval_star : (entropyMDP MStar τ piStar).policyValue piStar = softStateValue τ QStar := by
    apply ((entropyMDP MStar τ piStar).policyValue_unique piStar ?_).symm
    funext s
    calc
      (entropyMDP MStar τ piStar).policyOperator piStar (softStateValue τ QStar) s =
          ∑ a, (piStar s).1 a *
            (MStar.actionValue (softStateValue τ QStar) s a + τ * Real.log ((piStar s).1 a)) := by
        simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, entropyMDP,
          FiniteMDP.actionValue]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      _ = ∑ a, (piStar s).1 a * softStateValue τ QStar s := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [congrFun (congrFun hfixed s) a, hlog_softmax s a]
      _ = softStateValue τ QStar s := by
        rw [← Finset.sum_mul, (piStar s).property.2, one_mul]
  have hkl (s : S) (σ : StationaryPolicy S A) :
      softStateValue τ QStar s ≤
        ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := by
    have hpoint (a : A s) :
        (σ s).1 a - (piStar s).1 a ≤
          (σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a) := by
      by_cases h0 : (σ s).1 a = 0
      · rw [h0, zero_mul, zero_mul, sub_zero, zero_sub, neg_nonpos]
        exact (softmaxPolicy_pos τ QStar s a).le
      · have hpos : 0 < (σ s).1 a :=
          lt_of_le_of_ne ((σ s).property.1 a) (Ne.symm h0)
        have hqpos : 0 < (piStar s).1 a := softmaxPolicy_pos τ QStar s a
        have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
        rw [Real.log_div hqpos.ne' hpos.ne'] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
        have hne : (σ s).1 a ≠ 0 := hpos.ne'
        field_simp at hmul
        linarith
    have hsum_kl :
        0 ≤ ∑ a, ((σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a)) := by
      calc
        0 = ∑ a, ((σ s).1 a - (piStar s).1 a) := by
          rw [Finset.sum_sub_distrib, (σ s).property.2, (piStar s).property.2, sub_self]
        _ ≤ ∑ a, ((σ s).1 a * Real.log ((σ s).1 a) - (σ s).1 a * Real.log ((piStar s).1 a)) :=
          Finset.sum_le_sum fun a _ ↦ hpoint a
    have htau_kl :
        ∑ a, (σ s).1 a * (τ * Real.log ((piStar s).1 a)) ≤
          ∑ a, (σ s).1 a * (τ * Real.log ((σ s).1 a)) := by
      have hm := mul_le_mul_of_nonneg_left hsum_kl hτ.le
      rw [mul_zero, Finset.mul_sum] at hm
      have hdiff : 0 ≤ ∑ a, (σ s).1 a * (τ * Real.log ((σ s).1 a)) -
          ∑ a, (σ s).1 a * (τ * Real.log ((piStar s).1 a)) := by
        rw [← Finset.sum_sub_distrib]
        refine hm.trans_eq ?_
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
      linarith
    calc
      softStateValue τ QStar s = ∑ a, (σ s).1 a * softStateValue τ QStar s := by
        rw [← Finset.sum_mul, (σ s).property.2, one_mul]
      _ = ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((piStar s).1 a)) := by
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [hlog_softmax s a]
      _ = (∑ a, (σ s).1 a * QStar s a) + ∑ a, (σ s).1 a * (τ * Real.log ((piStar s).1 a)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
      _ ≤ (∑ a, (σ s).1 a * QStar s a) + ∑ a, (σ s).1 a * (τ * Real.log ((σ s).1 a)) := by
        gcongr
      _ = ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
  have hopt_reg (σ : StationaryPolicy S A) :
      (entropyMDP MStar τ piStar).policyValue piStar ≤ (entropyMDP MStar τ σ).policyValue σ := by
    rw [hval_star]
    apply (entropyMDP MStar τ σ).le_policyValue_of_subsolution σ
    intro s
    calc
      softStateValue τ QStar s ≤ ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) := hkl s σ
      _ = (entropyMDP MStar τ σ).policyOperator σ (softStateValue τ QStar) s := by
        calc
          ∑ a, (σ s).1 a * (QStar s a + τ * Real.log ((σ s).1 a)) =
              ∑ a, (σ s).1 a *
                (MStar.actionValue (softStateValue τ QStar) s a + τ * Real.log ((σ s).1 a)) := by
            conv_lhs => rw [← hfixed]
          _ = (entropyMDP MStar τ σ).policyOperator σ (softStateValue τ QStar) s := by
            simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, entropyMDP,
              FiniteMDP.actionValue]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            ring
  refine ⟨hopt_reg, fun σ ↦ ?_⟩
  have hHmax_nonneg : 0 ≤ Hmax := by
    obtain ⟨s₀⟩ := (inferInstance : Nonempty S)
    have hcard : (1 : ℝ) ≤ Fintype.card (A s₀) := by exact_mod_cast Fintype.card_pos
    have h0 : 0 ≤ Real.log (Fintype.card (A s₀) : ℝ) := Real.log_nonneg hcard
    exact h0.trans (Finset.le_sup' (fun s : S ↦ Real.log (Fintype.card (A s) : ℝ)) (mem_univ s₀))
  have h1γ : 0 < 1 - (G.base.discount : ℝ) := sub_pos.mpr G.base.discount_lt_one
  have hent_bound (s : S) :
      -(τ * Hmax) ≤ ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
    have hcard : (0 : ℝ) < Fintype.card (A s) := Nat.cast_pos.mpr Fintype.card_pos
    have hpoint (a : A s) :
        (piStar s).1 a - (Fintype.card (A s) : ℝ)⁻¹ ≤
          (piStar s).1 a * Real.log ((piStar s).1 a) -
            (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹) := by
      have hpos : 0 < (piStar s).1 a := softmaxPolicy_pos τ QStar s a
      have hqpos : 0 < (Fintype.card (A s) : ℝ)⁻¹ := inv_pos.mpr hcard
      have hlog := Real.log_le_sub_one_of_pos (div_pos hqpos hpos)
      rw [Real.log_div hqpos.ne' hpos.ne'] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      rw [mul_sub, mul_sub, mul_div_cancel₀ _ hpos.ne', mul_one] at hmul
      linarith
    have hsum :
        0 ≤ ∑ a, ((piStar s).1 a * Real.log ((piStar s).1 a) -
            (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹)) := by
      calc
        0 = ∑ a : A s, ((piStar s).1 a - (Fintype.card (A s) : ℝ)⁻¹) := by
          rw [Finset.sum_sub_distrib, (piStar s).property.2, Finset.sum_const, Finset.card_univ,
            nsmul_eq_mul, mul_inv_cancel₀ hcard.ne', sub_self]
        _ ≤ _ := Finset.sum_le_sum fun a _ ↦ hpoint a
    have hlog_card :
        -Real.log (Fintype.card (A s) : ℝ) ≤ ∑ a, (piStar s).1 a * Real.log ((piStar s).1 a) := by
      have hsimp : ∑ a, (piStar s).1 a * Real.log ((Fintype.card (A s) : ℝ)⁻¹) =
          -Real.log (Fintype.card (A s) : ℝ) := by
        rw [← Finset.sum_mul, (piStar s).property.2, one_mul, Real.log_inv]
      rw [Finset.sum_sub_distrib, hsimp] at hsum
      linarith
    have hle_max : Real.log (Fintype.card (A s) : ℝ) ≤ Hmax :=
      Finset.le_sup' (fun s' : S ↦ Real.log (Fintype.card (A s') : ℝ)) (mem_univ s)
    calc
      -(τ * Hmax) ≤ -(τ * Real.log (Fintype.card (A s) : ℝ)) := by nlinarith [hτ.le]
      _ ≤ τ * ∑ a, (piStar s).1 a * Real.log ((piStar s).1 a) := by
        nlinarith [hτ.le]
      _ = ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        ring
  have hpi_ub :
      MStar.policyValue piStar ≤
        (entropyMDP MStar τ piStar).policyValue piStar +
          fun _ ↦ τ * Hmax / (1 - G.base.discount) := by
    apply MStar.policyValue_le_of_supersolution piStar
    intro s
    have hfixed_ent : (entropyMDP MStar τ piStar).policyOperator piStar
        ((entropyMDP MStar τ piStar).policyValue piStar) s =
        (entropyMDP MStar τ piStar).policyValue piStar s :=
      congrFun ((entropyMDP MStar τ piStar).policyValue_fixed piStar) s
    have hsplit_op :
        (entropyMDP MStar τ piStar).policyOperator piStar
            ((entropyMDP MStar τ piStar).policyValue piStar) s =
          MStar.policyOperator piStar ((entropyMDP MStar τ piStar).policyValue piStar) s +
            ∑ a, (piStar s).1 a * (τ * Real.log ((piStar s).1 a)) := by
      simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, entropyMDP,
        FiniteMDP.actionValue]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      ring
    have hstep_const :
        MStar.policyOperator piStar
            ((entropyMDP MStar τ piStar).policyValue piStar +
              fun _ ↦ τ * Hmax / (1 - G.base.discount)) s =
          MStar.policyOperator piStar ((entropyMDP MStar τ piStar).policyValue piStar) s +
            G.base.discount * (τ * Hmax / (1 - G.base.discount)) := by
      simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, FiniteMDP.actionValue,
        Pi.add_apply]
      have hP_sum (a : A s) : ∑ s', MStar.transition s a s' = 1 := (MStar.transition_mem s a).2
      calc
        ∑ a, (piStar s).1 a * (MStar.cost s a + MStar.discount *
              ∑ s', MStar.transition s a s' *
                ((entropyMDP MStar τ piStar).policyValue piStar s' +
                  τ * Hmax / (1 - G.base.discount))) =
            ∑ a, (piStar s).1 a * ((MStar.cost s a + MStar.discount *
              ∑ s', MStar.transition s a s' *
                (entropyMDP MStar τ piStar).policyValue piStar s') +
              MStar.discount * (τ * Hmax / (1 - G.base.discount))) := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hP_sum a, one_mul]
          ring
        _ = MStar.policyOperator piStar ((entropyMDP MStar τ piStar).policyValue piStar) s +
              MStar.discount * (τ * Hmax / (1 - G.base.discount)) := by
          simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
            (piStar s).property.2, one_mul]
          simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, FiniteMDP.actionValue,
            mul_add, Finset.sum_add_distrib]
    have hadd_eq : τ * Hmax + G.base.discount * (τ * Hmax / (1 - G.base.discount)) =
        τ * Hmax / (1 - G.base.discount) := by
      have hne : 1 - (G.base.discount : ℝ) ≠ 0 := h1γ.ne'
      change τ * Hmax + (G.base.discount : ℝ) * (τ * Hmax / (1 - (G.base.discount : ℝ))) =
        τ * Hmax / (1 - (G.base.discount : ℝ))
      field_simp
      ring
    rw [hstep_const, Pi.add_apply]
    linarith [hfixed_ent, hsplit_op, hent_bound s, hadd_eq]
  have hgap : ∀ y, G.base.IsOccupancy μ y →
      G.objective mStar (G.base.occupancy piStar μ) - G.objective mStar y ≤
        τ * Hmax / (1 - G.base.discount) := by
    intro y hy
    have _ : ∀ s, Nonempty (A s) := inferInstance
    let σ := G.base.policyOfOccupancy hy
    have hσ_eq : G.base.occupancy σ μ = y := G.base.occupancy_policyOfOccupancy hμ hy
    have hσ_opt : (entropyMDP MStar τ piStar).policyValue piStar ≤
        (entropyMDP MStar τ σ).policyValue σ :=
      hopt_reg σ
    have hσ_le_raw : (entropyMDP MStar τ σ).policyValue σ ≤ MStar.policyValue σ := by
      apply (entropyMDP MStar τ σ).policyValue_le_of_supersolution σ
      intro s
      have hfixed_raw : MStar.policyOperator σ (MStar.policyValue σ) s = MStar.policyValue σ s :=
        congrFun (MStar.policyValue_fixed σ) s
      have hle_cost :
          (entropyMDP MStar τ σ).policyOperator σ (MStar.policyValue σ) s ≤
            MStar.policyOperator σ (MStar.policyValue σ) s := by
        simp only [FiniteMDP.policyOperator, FiniteProbability.expectation, entropyMDP,
          FiniteMDP.actionValue]
        refine Finset.sum_le_sum fun a _ ↦ ?_
        refine mul_le_mul_of_nonneg_left ?_ ((σ s).property.1 a)
        by_cases h0 : (σ s).1 a = 0
        · simp [h0]
        · have hpos : 0 < (σ s).1 a := lt_of_le_of_ne ((σ s).property.1 a) (Ne.symm h0)
          have hle1 : (σ s).1 a ≤ 1 := le_one_of_mem_simplex (σ s).property a
          have hlog0 : Real.log ((σ s).1 a) ≤ 0 := Real.log_nonpos hpos.le hle1
          nlinarith [hτ.le]
      linarith
    have hpt (s : S) :
        MStar.policyValue piStar s - MStar.policyValue σ s ≤ τ * Hmax / (1 - G.base.discount) := by
      have h1 : MStar.policyValue piStar s ≤
          (entropyMDP MStar τ piStar).policyValue piStar s + τ * Hmax / (1 - G.base.discount) :=
        hpi_ub s
      have h2 := hσ_opt s
      have h3 := hσ_le_raw s
      linarith
    rw [← hσ_eq, G.objective_occupancy_eq_policyValue mStar piStar hμ,
      G.objective_occupancy_eq_policyValue mStar σ hμ]
    calc
      FiniteProbability.expectation μ (MStar.policyValue piStar) -
          FiniteProbability.expectation μ (MStar.policyValue σ) =
          ∑ s, μ s * (MStar.policyValue piStar s - MStar.policyValue σ s) := by
        simp only [FiniteProbability.expectation, ← Finset.sum_sub_distrib, mul_sub]
      _ ≤ ∑ s, μ s * (τ * Hmax / (1 - G.base.discount)) :=
        Finset.sum_le_sum fun s _ ↦ mul_le_mul_of_nonneg_left (hpt s) (hμ.1 s)
      _ = τ * Hmax / (1 - G.base.discount) := by
        rw [← Finset.sum_mul, hμ.2, one_mul]
  exact G.historyReturn_le_add_of_frozen_objective_gap mStar hμ hgap σ

section EuclideanEquiv

variable {S' : Type*} {A' : S' → Type*} [Fintype S'] [∀ s, Fintype (A' s)]

/-- Linear embedding of Q-tables `(s : S') → A' s → ℝ` into the finite-dimensional
Euclidean space `EuclideanSpace ℝ (Σ s : S', A' s)`. -/
def toQEuclFun (Q : (s : S') → A' s → ℝ) : EuclideanSpace ℝ (Σ s : S', A' s) :=
  WithLp.toLp 2 (fun p : Σ s : S', A' s ↦ Q p.1 p.2)

/-- Inverse coordinate projection from `EuclideanSpace ℝ (Σ s : S', A' s)` to Q-tables. -/
def ofQEuclFun (v : EuclideanSpace ℝ (Σ s : S', A' s)) : (s : S') → A' s → ℝ :=
  fun s a ↦ v ⟨s, a⟩

omit [Fintype S'] [(s : S') → Fintype (A' s)] in
@[simp]
theorem ofQEuclFun_toQEuclFun (Q : (s : S') → A' s → ℝ) : ofQEuclFun (toQEuclFun Q) = Q := rfl

omit [Fintype S'] [(s : S') → Fintype (A' s)] in
@[simp]
theorem toQEuclFun_ofQEuclFun (v : EuclideanSpace ℝ (Σ s : S', A' s)) :
    toQEuclFun (ofQEuclFun v) = v := rfl

theorem norm_ofQEuclFun_le (v : EuclideanSpace ℝ (Σ s : S', A' s)) :
    ‖ofQEuclFun v‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro s
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg v)).2
  intro a
  exact PiLp.norm_apply_le v ⟨s, a⟩

theorem norm_toQEuclFun_sq_le (Q : (s : S') → A' s → ℝ) :
    ‖toQEuclFun Q‖ ^ 2 ≤ (Fintype.card (Σ s : S', A' s) : ℝ) * ‖Q‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  calc
    ∑ p : Σ s : S', A' s, ‖(toQEuclFun Q) p‖ ^ 2 = ∑ p : Σ s : S', A' s, |Q p.1 p.2| ^ 2 := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [toQEuclFun, Real.norm_eq_abs]
    _ ≤ ∑ _ : Σ s : S', A' s, ‖Q‖ ^ 2 := by
      refine Finset.sum_le_sum fun p _ ↦ ?_
      have hle : |Q p.1 p.2| ≤ ‖Q‖ :=
        (norm_le_pi_norm (Q p.1) p.2).trans (norm_le_pi_norm Q p.1)
      exact pow_le_pow_left₀ (abs_nonneg _) hle 2
    _ = (Fintype.card (Σ s : S', A' s) : ℝ) * ‖Q‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]

/-- Continuous linear map `(s : S') → A' s → ℝ →L[ℝ] EuclideanSpace ℝ (Σ s : S', A' s)`. -/
noncomputable def toQEuclCLM : ((s : S') → A' s → ℝ) →L[ℝ] EuclideanSpace ℝ (Σ s : S', A' s) :=
  LinearMap.mkContinuous
    { toFun := toQEuclFun
      map_add' := fun Q R ↦ by ext ⟨s, a⟩; rfl
      map_smul' := fun c Q ↦ by ext ⟨s, a⟩; rfl }
    (Real.sqrt (Fintype.card (Σ s : S', A' s) : ℝ))
    (fun Q ↦ by
      have hsq : ‖toQEuclFun Q‖ ^ 2 ≤
          (Real.sqrt (Fintype.card (Σ s : S', A' s) : ℝ) * ‖Q‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
        exact norm_toQEuclFun_sq_le Q
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))

/-- Continuous linear map `EuclideanSpace ℝ (Σ s : S', A' s) →L[ℝ] (s : S') → A' s → ℝ`. -/
noncomputable def ofQEuclCLM : EuclideanSpace ℝ (Σ s : S', A' s) →L[ℝ] ((s : S') → A' s → ℝ) :=
  LinearMap.mkContinuous
    { toFun := ofQEuclFun
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1
    (fun v ↦ by
      change ‖ofQEuclFun v‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_ofQEuclFun_le v)

end EuclideanEquiv

end FiniteMeanFieldGame

end OptimizationDynamics
