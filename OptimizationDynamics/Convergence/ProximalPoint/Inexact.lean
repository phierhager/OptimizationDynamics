/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Dynamics.Splitting.Basic
import OptimizationDynamics.Dynamics.FixedPoint.Demiclosed
import OptimizationDynamics.Dynamics.FixedPoint.Fejer
import OptimizationDynamics.Meta.Provenance
import OptimizationDynamics.Meta.Taxonomy
import OptimizationDynamics.Operator.Minty
import OptimizationDynamics.Sequences.Descent
import OptimizationDynamics.Dynamics.Splitting.DouglasRachford

/-!
# Inexact proximal point and inexact operator splitting methods

This module formalizes convergence of inexact proximal point iterations and inexact operator
splitting methods with summable errors:

* `QuasiFejerMonotone`: quasi-Fejér sequences `‖x (n + 1) - p‖ ≤ ‖x n - p‖ + ε n` with summable
  errors have convergent distance functions, bounded ranges, and satisfy Opial weak convergence.
* `inexactProximalPoint_weak_convergence`: Rockafellar's summable-error criterion (`∑ ε n < ∞`)
  for inexact proximal point iterations of a maximally monotone operator ([rockafellar1976]).
* `inexactProximalPoint_strongly_monotone_bound`: explicit contraction + error-convolution bound
  under strong monotonicity.
* `inexactAveraged_weak_convergence`, `inexactForwardBackward_weak_convergence`, and
  `inexactDouglasRachford_weak_convergence`: weak convergence of inexact averaged, forward–backward,
  and Douglas–Rachford splitting iterations under summable errors ([combettes2004]).
-/

@[expose] public section

open Filter Finset Function Set Topology
open scoped InnerProductSpace

namespace OptimizationDynamics

section QuasiFejer

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A sequence `(x n)` is **quasi-Fejér monotone** relative to a target set `S` with nonnegative
error sequence `ε` if `‖x (n + 1) - p‖ ≤ ‖x n - p‖ + ε n` for every `p ∈ S` and `n : ℕ`. -/
def QuasiFejerMonotone (x : ℕ → H) (S : Set H) (ε : ℕ → ℝ) : Prop :=
  ∀ p ∈ S, ∀ n, ‖x (n + 1) - p‖ ≤ ‖x n - p‖ + ε n

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- For a quasi-Fejér sequence with summable nonnegative perturbations, `‖x n - p‖` converges for
every `p ∈ S`. -/
private theorem QuasiFejerMonotone.tendsto_norm_sub {x : ℕ → H} {S : Set H} {ε : ℕ → ℝ}
    (hx : QuasiFejerMonotone x S ε) (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    {p : H} (hp : p ∈ S) :
    ∃ l : ℝ, Tendsto (fun n ↦ ‖x n - p‖) atTop (𝓝 l) := by
  let b : ℕ → ℝ := fun n ↦ ‖x n - p‖ - ∑ k ∈ range n, ε k
  have hb_anti : Antitone b := by
    refine antitone_nat_of_succ_le fun n ↦ ?_
    dsimp [b]
    rw [sum_range_succ]
    linarith [hx p hp n]
  have hb_bdd : BddBelow (range b) := by
    refine ⟨-(∑' k, ε k), ?_⟩
    rintro _ ⟨n, rfl⟩
    have hsum_le : ∑ k ∈ range n, ε k ≤ ∑' k, ε k := hε.sum_le_tsum (range n) fun k _ ↦ hε0 k
    linarith [norm_nonneg (x n - p)]
  let l₀ := ⨅ n, b n
  have hl₀ : Tendsto b atTop (𝓝 l₀) := tendsto_atTop_ciInf hb_anti hb_bdd
  have hsum_tend : Tendsto (fun n ↦ ∑ k ∈ range n, ε k) atTop (𝓝 (∑' k, ε k)) :=
    hε.hasSum.tendsto_sum_nat
  refine ⟨l₀ + ∑' k, ε k, ?_⟩
  have heq : (fun n ↦ ‖x n - p‖) = (fun n ↦ b n + ∑ k ∈ range n, ε k) := by
    ext n
    dsimp [b]
    ring
  rw [heq]
  exact hl₀.add hsum_tend

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
/-- A quasi-Fejér sequence relative to a nonempty set `S` with summable perturbations is bounded. -/
private theorem QuasiFejerMonotone.isBounded_range {x : ℕ → H} {S : Set H} {ε : ℕ → ℝ}
    (hx : QuasiFejerMonotone x S ε) (hS : S.Nonempty) (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε) :
    Bornology.IsBounded (range x) := by
  obtain ⟨p, hp⟩ := hS
  obtain ⟨l, hl⟩ := hx.tendsto_norm_sub hε0 hε hp
  obtain ⟨R, hR⟩ := (hl.cauchySeq.isBounded_range).exists_norm_le
  rw [Metric.isBounded_iff_subset_closedBall p]
  refine ⟨R, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa [Metric.mem_closedBall, dist_eq_norm, Real.norm_of_nonneg (norm_nonneg _)] using
    hR _ (mem_range_self n)

/-- **Opial-type weak convergence for quasi-Fejér sequences** with summable errors. -/
private theorem QuasiFejerMonotone.weak_convergence {x : ℕ → H} {S : Set H} {ε : ℕ → ℝ}
    (hx : QuasiFejerMonotone x S ε) (hS : S.Nonempty) (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hlim : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ p : H,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x (φ n))) atTop (𝓝 (toWeakSpace ℝ H p)) → p ∈ S) :
    ∃ p ∈ S, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p)) :=
  exists_tendsto_toWeakSpace_of_tendsto_distances
    (hx.isBounded_range hS hε0 hε)
    (fun _ hp ↦ hx.tendsto_norm_sub hε0 hε hp)
    hlim

end QuasiFejer

section InexactProximalPoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Inexact proximal point convergence under summable errors.**
If `A` is maximally monotone with `A.zeros.Nonempty`, `J n` is a `γ n`-resolvent of `A` with
`0 < c ≤ γ n`, and the iterates `(x n)` satisfy `‖x (n + 1) - J n (x n)‖ ≤ ε n` with
`Summable ε`, then `‖x n - J n (x n)‖ → 0` and `(x n)` converges weakly to a zero of `A`.

This statement differs from [rockafellar1976] Theorem 1 by working with explicit summable
additive resolvent perturbations `‖x (n + 1) - J n (x n)‖ ≤ ε n` (Criterion A) rather than an
abstract exact proximal point sequence. -/
@[main_result, cite rockafellar1976 "Theorem 1, inexact proximal point with summable errors"
  (relation := adapted),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := lastIterate)]
theorem inexactProximalPoint_weak_convergence {A : SetValuedOperator H}
    (hA : A.IsMaximallyMonotone) (hzero : A.zeros.Nonempty)
    {J : ℕ → H → H} {γ : ℕ → ℝ} (hJ : ∀ n, A.IsResolvent (γ n) (J n))
    {c : ℝ} (hc : 0 < c) (hγ : ∀ n, c ≤ γ n)
    {x : ℕ → H} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - J n (x n)‖ ≤ ε n) :
    (∃ z ∈ A.zeros, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H z))) ∧
      Tendsto (fun n ↦ ‖x n - J n (x n)‖) atTop (𝓝 0) := by
  have hpos (n : ℕ) : 0 < γ n := hc.trans_le (hγ n)
  have hdesc {z : H} (hz : z ∈ A.zeros) (n : ℕ) :
      ‖J n (x n) - z‖ ^ 2 + ‖x n - J n (x n)‖ ^ 2 ≤ ‖x n - z‖ ^ 2 := by
    have h := (hJ n).firmlyNonexpansive hA.isMonotone (hpos n).le (x n) z
    rw [((hJ n).apply_eq_self_iff hA.isMonotone (hpos n)).mpr hz] at h
    change ‖J n (x n) - z‖ ^ 2 ≤ ⟪J n (x n) - z, x n - z⟫_ℝ at h
    have hr : ‖x n - J n (x n)‖ ^ 2 = ‖x n - z‖ ^ 2 - 2 * ⟪J n (x n) - z, x n - z⟫_ℝ +
        ‖J n (x n) - z‖ ^ 2 := by
      rw [show x n - J n (x n) = (x n - z) - (J n (x n) - z) by abel,
        norm_sub_sq_real, real_inner_comm (x n - z)]
    linarith
  have hqf : QuasiFejerMonotone x A.zeros ε := by
    intro z hz n
    have hJle : ‖J n (x n) - z‖ ≤ ‖x n - z‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((le_add_of_nonneg_right (sq_nonneg _)).trans (hdesc hz n))
    calc ‖x (n + 1) - z‖ = ‖(x (n + 1) - J n (x n)) + (J n (x n) - z)‖ := by abel_nf
      _ ≤ ‖x (n + 1) - J n (x n)‖ + ‖J n (x n) - z‖ := norm_add_le _ _
      _ ≤ ε n + ‖x n - z‖ := add_le_add (hx n) hJle
      _ = ‖x n - z‖ + ε n := add_comm _ _
  have hbd := hqf.isBounded_range hzero hε0 hε
  obtain ⟨z₀, hz₀⟩ := hzero
  obtain ⟨R, hR⟩ := hbd.subset_closedBall z₀
  have hbound (n : ℕ) : ‖x n - z₀‖ ≤ R := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hR (mem_range_self n)
  obtain ⟨E, hE⟩ := hε.tendsto_atTop_zero.bddAbove_range
  have hE0 : 0 ≤ E := (hε0 0).trans (hE (mem_range_self 0))
  have hsq_desc (n : ℕ) :
      ‖x (n + 1) - z₀‖ ^ 2 + ‖x n - J n (x n)‖ ^ 2 ≤
        ‖x n - z₀‖ ^ 2 + (2 * R + E) * ε n := by
    have hJle : ‖J n (x n) - z₀‖ ≤ R := by
      have h1 : ‖J n (x n) - z₀‖ ≤ ‖x n - z₀‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          ((le_add_of_nonneg_right (sq_nonneg _)).trans (hdesc hz₀ n))
      exact h1.trans (hbound n)
    have htri : ‖x (n + 1) - z₀‖ ≤ ‖J n (x n) - z₀‖ + ε n := by
      calc ‖x (n + 1) - z₀‖ = ‖(x (n + 1) - J n (x n)) + (J n (x n) - z₀)‖ := by abel_nf
        _ ≤ ‖x (n + 1) - J n (x n)‖ + ‖J n (x n) - z₀‖ := norm_add_le _ _
        _ ≤ ε n + ‖J n (x n) - z₀‖ := add_le_add (hx n) le_rfl
        _ = ‖J n (x n) - z₀‖ + ε n := add_comm _ _
    have hsq : ‖x (n + 1) - z₀‖ ^ 2 ≤ (‖J n (x n) - z₀‖ + ε n) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (hε0 n))).mpr htri
    have hEn : ε n ≤ E := hE (mem_range_self n)
    have hquad : (‖J n (x n) - z₀‖ + ε n) ^ 2 ≤ ‖J n (x n) - z₀‖ ^ 2 + (2 * R + E) * ε n := by
      nlinarith [hJle, hEn, hε0 n]
    linarith [hdesc hz₀ n]
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hbound 0)
  have hr_sum : Summable (fun n ↦ ‖x n - J n (x n)‖ ^ 2) :=
    summable_of_add_le_add (p := fun n ↦ (2 * R + E) * ε n)
      (V := fun n ↦ ‖x n - z₀‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun _ ↦ sq_nonneg _) (fun n ↦ mul_nonneg (by linarith) (hε0 n))
      (by simpa [smul_eq_mul] using hε.const_smul (2 * R + E)) hsq_desc
  have hr : Tendsto (fun n ↦ ‖x n - J n (x n)‖) atTop (𝓝 0) := by
    simpa using hr_sum.tendsto_atTop_zero.sqrt
  let U := hA.resolventMap (γ := 1) one_pos
  have hU : A.IsResolvent 1 U := hA.isResolvent_resolventMap one_pos
  have hUL := hU.firmlyNonexpansive hA.isMonotone zero_le_one
  have hresU : Tendsto (fun n ↦ ‖x n - U (x n)‖) atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (by simpa using hr.const_mul (2 + c⁻¹))
    let u := (γ n)⁻¹ • (x n - J n (x n))
    have hu : u ∈ A (J n (x n)) := (hJ n).yosida_mem (hpos n).ne' (x n)
    have hu_norm : ‖u‖ ≤ c⁻¹ * ‖x n - J n (x n)‖ := by
      rw [show ‖u‖ = (γ n)⁻¹ * ‖x n - J n (x n)‖ by
        simp only [u, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (hpos n).le)]]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hc (hγ n)) (norm_nonneg _)
    have heq : U (J n (x n) + u) = J n (x n) :=
      hA.isMonotone.eq_of_mem_resolvent zero_le_one (hU _) ⟨u, hu, by simp⟩
    have hdist := hUL.norm_sub_le (J n (x n) + u) (x n)
    rw [heq, show J n (x n) + u - x n = (J n (x n) - x n) + u by abel] at hdist
    have hnorm := hdist.trans (norm_add_le (J n (x n) - x n) u)
    rw [norm_sub_rev (J n (x n)) (x n)] at hnorm
    have h2 : ‖x n - U (x n)‖ ≤ ‖x n - J n (x n)‖ + ‖J n (x n) - U (x n)‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ (J n (x n)) _
    have h3 := h2.trans (add_le_add le_rfl (hnorm.trans (add_le_add le_rfl hu_norm)))
    linarith [h3]
  refine ⟨hqf.weak_convergence ⟨z₀, hz₀⟩ hε0 hε fun φ hφ q hq ↦ ?_, hr⟩
  have hfix : U q = q :=
    demiclosednessPrinciple hUL.lipschitzWith_one hq (hresU.comp hφ.tendsto_atTop)
  exact (hU.apply_eq_self_iff hA.isMonotone one_pos).mp hfix

omit [CompleteSpace H] in
/-- **Contraction and linear-rate perturbation bound for inexact strongly monotone proximal point.**
If `A` is `μ`-strongly monotone (`0 < μ`), `z ∈ A.zeros`, `0 < c ≤ γ n`, and
`‖x (n + 1) - J n (x n)‖ ≤ ε n`, then `‖x (n + 1) - z‖ ≤ (1 + μ * c)⁻¹ * ‖x n - z‖ + ε n`.
Consequently, `‖x N - z‖ ≤ q ^ N * ‖x 0 - z‖ + ∑ k ∈ range N, q ^ (N - 1 - k) * ε k` where
`q := (1 + μ * c)⁻¹ < 1`.

This theorem differs from [rockafellar1976] Theorem 2 by giving an explicit non-asymptotic
error-convolution bound for arbitrary stepsizes bounded below by `c > 0`. -/
@[main_result, cite rockafellar1976 "Theorem 2, linear rate under strong monotonicity"
  (relation := adapted),
  convergence (problem := monotone) (algorithm := proximalPoint) (mode := lastIterate)]
theorem inexactProximalPoint_strongly_monotone_bound {A : SetValuedOperator H} {μ : ℝ}
    (hA : A.IsStronglyMonotone μ) (hμ : 0 < μ)
    {J : ℕ → H → H} {γ : ℕ → ℝ} (hJ : ∀ n, A.IsResolvent (γ n) (J n))
    {c : ℝ} (hc : 0 < c) (hγ : ∀ n, c ≤ γ n) {z : H} (hz : z ∈ A.zeros)
    {x : ℕ → H} {ε : ℕ → ℝ} (hx : ∀ n, ‖x (n + 1) - J n (x n)‖ ≤ ε n) :
    let q := (1 + μ * c)⁻¹
    (∀ n, ‖x (n + 1) - z‖ ≤ q * ‖x n - z‖ + ε n) ∧
      (∀ N, ‖x N - z‖ ≤ q ^ N * ‖x 0 - z‖ + ∑ k ∈ range N, q ^ (N - 1 - k) * ε k) := by
  intro q
  have hq0 : 0 < q := inv_pos.mpr (by positivity)
  have hone : ∀ n, ‖x (n + 1) - z‖ ≤ q * ‖x n - z‖ + ε n := by
    intro n
    have hpos : 0 < γ n := hc.trans_le (hγ n)
    have hmem : (γ n)⁻¹ • (x n - J n (x n)) ∈ A (J n (x n)) :=
      (hJ n).yosida_mem hpos.ne' (x n)
    have hsm := hA hmem (show 0 ∈ A z from hz)
    rw [sub_zero, real_inner_smul_left] at hsm
    have hmul : μ * γ n * ‖J n (x n) - z‖ ^ 2 ≤ ⟪x n - J n (x n), J n (x n) - z⟫_ℝ := by
      have h1 := mul_le_mul_of_nonneg_left hsm hpos.le
      have heq : γ n * ((γ n)⁻¹ * ⟪x n - J n (x n), J n (x n) - z⟫_ℝ) =
          ⟪x n - J n (x n), J n (x n) - z⟫_ℝ := by
        rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
      rw [heq] at h1
      linarith
    have hip : ⟪x n - J n (x n), J n (x n) - z⟫_ℝ =
        ⟪x n - z, J n (x n) - z⟫_ℝ - ‖J n (x n) - z‖ ^ 2 := by
      rw [show x n - J n (x n) = (x n - z) - (J n (x n) - z) by abel, inner_sub_left,
        real_inner_self_eq_norm_sq]
    have hcs : ⟪x n - z, J n (x n) - z⟫_ℝ ≤ ‖x n - z‖ * ‖J n (x n) - z‖ :=
      real_inner_le_norm _ _
    have hJle : (1 + μ * c) * ‖J n (x n) - z‖ ^ 2 ≤ ‖x n - z‖ * ‖J n (x n) - z‖ := by
      have hmc : μ * c * ‖J n (x n) - z‖ ^ 2 ≤ μ * γ n * ‖J n (x n) - z‖ ^ 2 := by
        gcongr
        exact hγ n
      linarith
    have hJbound : ‖J n (x n) - z‖ ≤ q * ‖x n - z‖ := by
      by_cases h0 : ‖J n (x n) - z‖ = 0
      · rw [h0]
        positivity
      · have hposJ : 0 < ‖J n (x n) - z‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
        have h1 : (1 + μ * c) * ‖J n (x n) - z‖ ≤ ‖x n - z‖ := by
          apply le_of_mul_le_mul_right _ hposJ
          nlinarith [hJle]
        exact (le_inv_mul_iff₀ (by positivity : 0 < 1 + μ * c)).mpr h1
    calc ‖x (n + 1) - z‖ = ‖(x (n + 1) - J n (x n)) + (J n (x n) - z)‖ := by abel_nf
      _ ≤ ‖x (n + 1) - J n (x n)‖ + ‖J n (x n) - z‖ := norm_add_le _ _
      _ ≤ ε n + q * ‖x n - z‖ := add_le_add (hx n) hJbound
      _ = q * ‖x n - z‖ + ε n := add_comm _ _
  refine ⟨hone, fun N ↦ ?_⟩
  induction N with
  | zero => simp
  | succ N ih =>
    have hstep := (hone N).trans (add_le_add (mul_le_mul_of_nonneg_left ih hq0.le) le_rfl)
    have hsum : q * ∑ k ∈ range N, q ^ (N - 1 - k) * ε k + ε N =
        ∑ k ∈ range (N + 1), q ^ (N - k) * ε k := by
      rw [sum_range_succ, Nat.sub_self, pow_zero, one_mul, mul_sum]
      congr 1
      refine sum_congr rfl fun k hk ↦ ?_
      have hkN : k < N := mem_range.mp hk
      have heq : N - k = (N - 1 - k) + 1 := by omega
      rw [heq, pow_succ']
      ring
    calc ‖x (N + 1) - z‖ ≤ q * (q ^ N * ‖x 0 - z‖ + ∑ k ∈ range N, q ^ (N - 1 - k) * ε k) + ε N :=
          hstep
      _ = q ^ (N + 1) * ‖x 0 - z‖ + (q * ∑ k ∈ range N, q ^ (N - 1 - k) * ε k + ε N) := by
          rw [pow_succ']; ring
      _ = q ^ (N + 1) * ‖x 0 - z‖ + ∑ k ∈ range (N + 1), q ^ (N + 1 - 1 - k) * ε k := by
          rw [hsum]; simp

end InexactProximalPoint

section InexactSplitting

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Weak convergence of inexact averaged-operator iteration under summable errors.**
If `T : H → H` is `α`-averaged with `(fixedPoints T).Nonempty` and `(x n)` satisfies
`‖x (n + 1) - T (x n)‖ ≤ ε n` with `Summable ε`, then `‖x n - T (x n)‖ → 0` and `(x n)` converges
weakly to a fixed point of `T`.

This theorem differs from [combettes2004] Theorem 3.1 by treating constant-parameter
`α`-averaged operators with an explicit additive error bound `‖x (n + 1) - T (x n)‖ ≤ ε n`. -/
@[main_result, cite combettes2004 "Theorem 3.1, inexact Krasnosel'skiĭ–Mann for averaged maps"
  (relation := adapted),
  convergence (problem := general) (algorithm := picard) (mode := lastIterate)]
theorem inexactAveraged_weak_convergence {α : ℝ} {T : H → H} (hT : IsAveraged α T)
    (hfix : (fixedPoints T).Nonempty)
    {x : ℕ → H} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - T (x n)‖ ≤ ε n) :
    (∃ p ∈ fixedPoints T, Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop
      (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
  have hT_lip : LipschitzWith 1 T := hT.lipschitzWith_one
  obtain ⟨hα0, hα1, R, hRL, hR⟩ := hT
  have hdesc {p : H} (hp : p ∈ fixedPoints T) (n : ℕ) :
      ‖T (x n) - p‖ ^ 2 + ((1 - α) / α) * ‖x n - T (x n)‖ ^ 2 ≤ ‖x n - p‖ ^ 2 := by
    have hpT : T p = p := mem_fixedPoints_iff.mp hp
    have hpR : R p = p := by
      have h1 := hR p
      rw [hpT] at h1
      have h2 : α • (R p - p) = 0 := by
        calc α • (R p - p) = ((1 - α) • p + α • R p) - p := by module
          _ = p - p := by rw [← h1]
          _ = 0 := sub_self p
      rcases smul_eq_zero.mp h2 with h0 | h0
      · exact (hα0.ne' h0).elim
      · exact sub_eq_zero.mp h0
    have hRdist : ‖R (x n) - p‖ ^ 2 ≤ ‖x n - p‖ ^ 2 := by
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
      simpa [dist_eq_norm, hpR] using hRL.dist_le_mul (x n) p
    have hdiff : x n - R (x n) = α⁻¹ • (x n - T (x n)) := by
      have h1 : x n - T (x n) = α • (x n - R (x n)) := by
        rw [hR (x n)]
        module
      rw [h1, smul_smul, inv_mul_cancel₀ hα0.ne', one_smul]
    have hid : ‖T (x n) - p‖ ^ 2 =
        (1 - α) * ‖x n - p‖ ^ 2 + α * ‖R (x n) - p‖ ^ 2 -
          α * (1 - α) * ‖x n - R (x n)‖ ^ 2 := by
      have hTp : T (x n) - p = (1 - α) • (x n - p) + α • (R (x n) - p) := by
        rw [hR (x n)]
        module
      rw [hTp, norm_add_sq_real, norm_smul, norm_smul,
        Real.norm_of_nonneg (sub_nonneg.mpr hα1.le), Real.norm_of_nonneg hα0.le,
        real_inner_smul_left, real_inner_smul_right, mul_pow, mul_pow,
        show x n - R (x n) = (x n - p) - (R (x n) - p) by abel,
        norm_sub_sq_real (x n - p) (R (x n) - p)]
      ring
    have hnorm_diff : α * (1 - α) * ‖x n - R (x n)‖ ^ 2 = ((1 - α) / α) * ‖x n - T (x n)‖ ^ 2 := by
      rw [hdiff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hα0.le), mul_pow]
      field_simp [hα0.ne']
    nlinarith [mul_le_mul_of_nonneg_left hRdist hα0.le]
  have hwpos : 0 < (1 - α) / α := div_pos (sub_pos.mpr hα1) hα0
  have hqf : QuasiFejerMonotone x (fixedPoints T) ε := by
    intro p hp n
    have hTle : ‖T (x n) - p‖ ≤ ‖x n - p‖ :=
      (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        ((le_add_of_nonneg_right (mul_nonneg hwpos.le (sq_nonneg _))).trans (hdesc hp n))
    calc ‖x (n + 1) - p‖ = ‖(x (n + 1) - T (x n)) + (T (x n) - p)‖ := by abel_nf
      _ ≤ ‖x (n + 1) - T (x n)‖ + ‖T (x n) - p‖ := norm_add_le _ _
      _ ≤ ε n + ‖x n - p‖ := add_le_add (hx n) hTle
      _ = ‖x n - p‖ + ε n := add_comm _ _
  have hbd := hqf.isBounded_range hfix hε0 hε
  obtain ⟨p₀, hp₀⟩ := hfix
  obtain ⟨B, hB⟩ := hbd.subset_closedBall p₀
  have hbound (n : ℕ) : ‖x n - p₀‖ ≤ B := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hB (mem_range_self n)
  obtain ⟨E, hE⟩ := hε.tendsto_atTop_zero.bddAbove_range
  have hsq_desc (n : ℕ) :
      ‖x (n + 1) - p₀‖ ^ 2 + ((1 - α) / α) * ‖x n - T (x n)‖ ^ 2 ≤
        ‖x n - p₀‖ ^ 2 + (2 * B + E) * ε n := by
    have hTle : ‖T (x n) - p₀‖ ≤ B := by
      have h1 : ‖T (x n) - p₀‖ ≤ ‖x n - p₀‖ :=
        (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
          ((le_add_of_nonneg_right (mul_nonneg hwpos.le (sq_nonneg _))).trans (hdesc hp₀ n))
      exact h1.trans (hbound n)
    have htri : ‖x (n + 1) - p₀‖ ≤ ‖T (x n) - p₀‖ + ε n := by
      calc ‖x (n + 1) - p₀‖ = ‖(x (n + 1) - T (x n)) + (T (x n) - p₀)‖ := by abel_nf
        _ ≤ ‖x (n + 1) - T (x n)‖ + ‖T (x n) - p₀‖ := norm_add_le _ _
        _ ≤ ε n + ‖T (x n) - p₀‖ := add_le_add (hx n) le_rfl
        _ = ‖T (x n) - p₀‖ + ε n := add_comm _ _
    have hsq : ‖x (n + 1) - p₀‖ ^ 2 ≤ (‖T (x n) - p₀‖ + ε n) ^ 2 :=
      (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (hε0 n))).mpr htri
    have hEn : ε n ≤ E := hE (mem_range_self n)
    have hquad : (‖T (x n) - p₀‖ + ε n) ^ 2 ≤ ‖T (x n) - p₀‖ ^ 2 + (2 * B + E) * ε n := by
      nlinarith [hTle, hEn, hε0 n]
    linarith [hdesc hp₀ n]
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hbound 0)
  have hE0 : 0 ≤ E := (hε0 0).trans (hE (mem_range_self 0))
  have hr_sum : Summable (fun n ↦ ((1 - α) / α) * ‖x n - T (x n)‖ ^ 2) :=
    summable_of_add_le_add (p := fun n ↦ (2 * B + E) * ε n)
      (V := fun n ↦ ‖x n - p₀‖ ^ 2) (fun _ ↦ sq_nonneg _)
      (fun _ ↦ mul_nonneg hwpos.le (sq_nonneg _))
      (fun n ↦ mul_nonneg (by linarith) (hε0 n))
      (by simpa [smul_eq_mul] using hε.const_smul (2 * B + E)) hsq_desc
  have hr_sq : Tendsto (fun n ↦ ‖x n - T (x n)‖ ^ 2) atTop (𝓝 0) := by
    have h1 := hr_sum.tendsto_atTop_zero.const_mul (((1 - α) / α)⁻¹)
    have hEq : (fun n ↦ ((1 - α) / α)⁻¹ * (((1 - α) / α) * ‖x n - T (x n)‖ ^ 2)) =
        (fun n ↦ ‖x n - T (x n)‖ ^ 2) := by
      ext n
      rw [← mul_assoc, inv_mul_cancel₀ hwpos.ne', one_mul]
    rw [hEq] at h1
    simpa using h1
  have hr : Tendsto (fun n ↦ ‖x n - T (x n)‖) atTop (𝓝 0) := by
    simpa using hr_sq.sqrt
  refine ⟨hqf.weak_convergence ⟨p₀, hp₀⟩ hε0 hε fun φ hφ q hq ↦ ?_, hr⟩
  exact mem_fixedPoints_iff.mpr (demiclosednessPrinciple hT_lip hq (hr.comp hφ.tendsto_atTop))

omit [CompleteSpace H] in
private theorem isAveraged_forwardStep {F : H → H} {γ β : ℝ}
    (hF : IsCocoerciveOn β (fun x ↦ innerSL ℝ (F x)) univ) (hγ : 0 < γ) (hstep : γ < 2 * β) :
    IsAveraged (γ / (2 * β)) (fun x ↦ x - γ • F x) := by
  let R := fun x ↦ x - (2 * β) • F x
  have hb : 0 < 2 * β := hγ.trans hstep
  have hRL : LipschitzWith 1 R := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    simp only [NNReal.coe_one, one_mul, dist_eq_norm]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [show R x - R y = (x - y) - (2 * β) • (F x - F y) by dsimp [R]; simp only [smul_sub]; abel,
      norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hb.le, real_inner_smul_right,
      real_inner_comm (F x - F y) (x - y)]
    have h := (isCocoerciveOn_innerSL_iff.mp hF) (mem_univ x) (mem_univ y)
    nlinarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hb.le)]
  refine ⟨div_pos hγ hb, (div_lt_one hb).mpr hstep, R, hRL, fun x ↦ ?_⟩
  dsimp only [R]
  rw [smul_sub, smul_smul, div_mul_cancel₀ _ hb.ne']
  module

/-- **Inexact forward–backward splitting under summable errors.**
When `A` is monotone with resolvent `J`, `F` is `β`-cocoercive, `0 < γ < 2β`, and
`(A + F).zeros` is nonempty, an inexact forward–backward sequence satisfying
`‖x (n + 1) - forwardBackwardStep γ F J (x n)‖ ≤ ε n` with `Summable ε` has vanishing
fixed-point residual and converges weakly to a zero of `A + F`.

This theorem differs from [combettes2004] Theorem 4.1 by allowing additive errors directly on the
composite forward–backward step with constant stepsize `0 < γ < 2β`. -/
@[main_result, cite combettes2004 "Theorem 4.1, inexact forward–backward splitting"
  (relation := adapted),
  convergence (problem := cocoercive) (algorithm := forwardBackward) (mode := lastIterate)]
theorem inexactForwardBackward_weak_convergence
    {A : SetValuedOperator H} {F J : H → H} {γ β : ℝ}
    (hA : A.IsMonotone) (hJ : A.IsResolvent γ J)
    (hF : IsCocoerciveOn β (fun x ↦ innerSL ℝ (F x)) univ)
    (hγ : 0 < γ) (hstep : γ < 2 * β)
    (hzero : (A.add (SetValuedOperator.ofFunction F)).zeros.Nonempty)
    {x : ℕ → H} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - Splitting.forwardBackwardStep γ F J (x n)‖ ≤ ε n) :
    (∃ p ∈ (A.add (SetValuedOperator.ofFunction F)).zeros,
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖x n - Splitting.forwardBackwardStep γ F J (x n)‖) atTop (𝓝 0) := by
  have hT := (firmlyNonexpansive_iff_isAveraged_half.mp (hJ.firmlyNonexpansive hA hγ.le)).comp
    (isAveraged_forwardStep hF hγ hstep)
  let T := Splitting.forwardBackwardStep γ F J
  have hfix : (fixedPoints T).Nonempty := hzero.mono fun _ hz ↦
    mem_fixedPoints_iff.mpr ((Splitting.forwardBackwardStep_eq_self_iff hA hJ hγ).mpr hz)
  obtain ⟨⟨p, hp, hlim⟩, hres⟩ := inexactAveraged_weak_convergence hT hfix hε0 hε hx
  exact ⟨⟨p, (Splitting.forwardBackwardStep_eq_self_iff hA hJ hγ).mp
    (mem_fixedPoints_iff.mp hp), hlim⟩, hres⟩

/-- **Inexact Douglas–Rachford splitting under summable errors.**
For two monotone operators `A, B` with total resolvents `JA, JB` (`γ > 0`) and `(A + B).zeros`
nonempty, an inexact Douglas–Rachford sequence satisfying
`‖x (n + 1) - douglasRachfordStep JA JB (x n)‖ ≤ ε n` with `Summable ε` converges weakly to a
fixed point `p` whose shadow `JA p` belongs to `(A + B).zeros`, and satisfies
`‖JA (x n) - JB (reflected JA (x n))‖ → 0`.

This theorem differs from [combettes2004] Section 5 by certifying both weak auxiliary convergence
and asymptotic shadow agreement `JA (x n) - JB (reflected JA (x n)) → 0` for unrelaxed inexact
Douglas–Rachford updates. -/
@[main_result, cite combettes2004 "Section 5, inexact Douglas–Rachford splitting"
  (relation := adapted),
  convergence (problem := monotone) (algorithm := douglasRachford) (mode := lastIterate)]
theorem inexactDouglasRachford_weak_convergence
    {A B : SetValuedOperator H} {JA JB : H → H} {γ : ℝ}
    (hA : A.IsMonotone) (hB : B.IsMonotone)
    (hJA : A.IsResolvent γ JA) (hJB : B.IsResolvent γ JB) (hγ : 0 < γ)
    (hzero : (A.add B).zeros.Nonempty)
    {x : ℕ → H} {ε : ℕ → ℝ} (hε0 : ∀ n, 0 ≤ ε n) (hε : Summable ε)
    (hx : ∀ n, ‖x (n + 1) - Splitting.douglasRachfordStep JA JB (x n)‖ ≤ ε n) :
    (∃ p ∈ fixedPoints (Splitting.douglasRachfordStep JA JB),
      JA p ∈ (A.add B).zeros ∧
      Tendsto (fun n ↦ toWeakSpace ℝ H (x n)) atTop (𝓝 (toWeakSpace ℝ H p))) ∧
      Tendsto (fun n ↦ ‖JA (x n) - JB (reflected JA (x n))‖) atTop (𝓝 0) := by
  obtain ⟨p₀, hp₀⟩ := hzero
  obtain ⟨q, hq, _⟩ := Splitting.exists_douglasRachford_eq_self_of_mem_zeros hA hB hJA hJB hγ hp₀
  have hT := firmlyNonexpansive_iff_isAveraged_half.mp
    (Splitting.firmlyNonexpansive_douglasRachford hA hB hJA hJB hγ.le)
  obtain ⟨⟨p, hp, hlim⟩, hres⟩ :=
    inexactAveraged_weak_convergence hT ⟨q, mem_fixedPoints_iff.mpr hq⟩ hε0 hε hx
  have hshadow_eq (n : ℕ) :
      ‖JA (x n) - JB (reflected JA (x n))‖ =
        ‖x n - Splitting.douglasRachfordStep JA JB (x n)‖ := by
    rw [show Splitting.douglasRachfordStep JA JB (x n) =
        x n + JB (reflected JA (x n)) - JA (x n) from rfl,
      show x n - (x n + JB (reflected JA (x n)) - JA (x n)) =
        JA (x n) - JB (reflected JA (x n)) by abel]
  simp_rw [← hshadow_eq] at hres
  exact ⟨⟨p, hp, Splitting.douglasRachford_shadow_mem_zeros hJA hJB hγ (mem_fixedPoints_iff.mp hp),
    hlim⟩, hres⟩

end InexactSplitting

end OptimizationDynamics
