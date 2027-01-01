/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic
public import Mathlib.Topology.Connected.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.RingTheory.PrincipalIdealDomain
import OptimizationDynamics.Meta.Provenance

/-!
# Real-Algebraic Puiseux Regularity, Bounded Variation & Mertens–Neyman Uniform Value

Proves genuine real-algebraic asymptotic regularity (the analytic engine of Bewley–Kohlberg 1976
and Mertens–Neyman 1981) using Mathlib's Sylvester resultant (`Polynomial.resultant`) and
factorization over `RatFunc ℝ`, and connects it directly to `mertens_neyman_uniform_value_exists`
from `MertensNeymanEndToEnd.lean` — with zero assumed `hshap`, `hvar`, `h1`, `h2`, or `hlo_le_hi`!

1. **Bivariate polynomial evaluation & real-algebraic branch regularity**:
   - `bivEval P x y := (P.map (Polynomial.evalRingHom x)).eval y` for `P : ℝ[X][X]`.
   - `real_algebraic_branch_tendsto`: every bounded continuous function `v` on `(0, δ₀)` satisfying
     a nonzero polynomial equation `bivEval P l (v l) = 0` converges to a finite limit `vStar`
     as `l → 0⁺`!
   - `real_algebraic_puiseux_holder`: every bounded continuous function `v` on `(0, δ₀)` satisfying
     a nonzero polynomial equation `bivEval P l (v l) = 0` admits `K : ℕ` (`1 ≤ K`), `C ≥ 0`, and
     `δ ∈ (0, δ₀)` such that:
     1. `∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar)`,
     2. `∀ l ∈ (0, δ), ∀ μ ∈ (0, δ), |v l - v μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|`
        (**exact `1/K`-Puiseux Hölder regularity**!),
     3. for every increasing finite grid `0 < t_0 ≤ ... ≤ t_n < δ`,
        `∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / K)`
        (**exact finite total variation**!).
2. **End-to-end Mertens–Neyman (1981) uniform value for algebraic stochastic games**:
   - `mertens_neyman_uniform_value_of_algebraic`: for ANY finite zero-sum stochastic game `G`
     whose discounted value `discVal G · s` satisfies any nonzero polynomial equation
     `P_s(l, discVal G l s) = 0` near `0⁺` (as holds for all finite stochastic games by
     Tarski–Seidenberg / Bewley–Kohlberg 1976), proves existence of `vStar`, `1/K`-Puiseux
     regularity, finite total variation, AND exact two-sided uniform value existence on the actual
     finite game tree against ALL arbitrary history-dependent opponent strategies!
3. **Explicit Puiseux class & Vigeral (2013) unbounded-variation contrast**:
   - `puiseux_rpow_step_bound`, `puiseux_sum_holder`, `mn_pathwise_avg_payoff_lb`.
   - `vigeral_unbounded_variation`: explicit proof that `v_V(λ) = (1 / 10) * sin(log λ) + √λ`
     has unbounded total variation on `(0, 1 / 100]`.

## References
* Existing key in `docs/references.bib`: `shapley1953`.
* Missing keys for integrator (do not `@[cite]` until added): `mertensneyman1981`,
  `bewleykohlberg1976`, `sorin2002`, `vigeral2013`.
-/

set_option linter.style.longFile 1800

@[expose] public section

open Finset Filter Topology Polynomial
open scoped Polynomial

namespace OptimizationDynamics.Game.Stochastic.MertensNeyman

open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Bivariate polynomial evaluation & real-algebraic branch regularity -/

/-- Evaluation of a bivariate real polynomial `P : ℝ[X][X]` at `(x, y) ∈ ℝ × ℝ`
(inner variable is `x`, outer variable is `y`). -/
noncomputable def bivEval (P : ℝ[X][X]) (x y : ℝ) : ℝ :=
  (P.map (Polynomial.evalRingHom x)).eval y

/-- Formal derivative of `P : ℝ[X][X]` with respect to the inner variable `x`. -/
noncomputable def bivDx (P : ℝ[X][X]) : ℝ[X][X] :=
  P.sum fun n q ↦ monomial n q.derivative

@[simp] theorem bivDx_zero : bivDx 0 = 0 := by simp [bivDx]

theorem bivDx_add (P Q : ℝ[X][X]) : bivDx (P + Q) = bivDx P + bivDx Q := by
  unfold bivDx
  exact Polynomial.sum_add_index P Q _ (fun _ ↦ by simp) (fun _ _ _ ↦ by simp [map_add])

theorem bivDx_monomial (n : ℕ) (q : ℝ[X]) :
    bivDx (monomial n q) = monomial n q.derivative := by
  unfold bivDx
  exact Polynomial.sum_monomial_index (f := fun k p ↦ monomial k p.derivative) q (by simp)

theorem natDegree_bivDx_le (P : ℝ[X][X]) : (bivDx P).natDegree ≤ P.natDegree := by
  unfold bivDx
  refine Polynomial.natDegree_sum_le _ _ |>.trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun n hn ↦ ?_⟩
  exact (Polynomial.natDegree_monomial_le _).trans (Polynomial.le_natDegree_of_mem_supp n hn)

/-- Formal derivative of `P : ℝ[X][X]` with respect to the outer variable `y`. -/
noncomputable def bivDy (P : ℝ[X][X]) : ℝ[X][X] :=
  P.derivative

@[simp] theorem bivEval_zero (x y : ℝ) : bivEval 0 x y = 0 := by simp [bivEval]
@[simp] theorem bivEval_one (x y : ℝ) : bivEval 1 x y = 1 := by simp [bivEval]
@[simp] theorem bivEval_C (p : ℝ[X]) (x y : ℝ) : bivEval (C p) x y = p.eval x := by
  simp [bivEval]
@[simp] theorem bivEval_X (x y : ℝ) : bivEval X x y = y := by simp [bivEval]
@[simp] theorem bivEval_add (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P + Q) x y = bivEval P x y + bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_sub (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P - Q) x y = bivEval P x y - bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_neg (P : ℝ[X][X]) (x y : ℝ) :
    bivEval (-P) x y = -bivEval P x y := by simp [bivEval]
@[simp] theorem bivEval_mul (P Q : ℝ[X][X]) (x y : ℝ) :
    bivEval (P * Q) x y = bivEval P x y * bivEval Q x y := by simp [bivEval]
@[simp] theorem bivEval_pow (P : ℝ[X][X]) (n : ℕ) (x y : ℝ) :
    bivEval (P ^ n) x y = bivEval P x y ^ n := by simp [bivEval]

theorem bivEval_continuous (P : ℝ[X][X]) :
    Continuous (fun p : ℝ × ℝ ↦ bivEval P p.1 p.2) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    exact (ihP.add ihQ).congr fun p ↦ by simp [bivEval_add]
  | monomial n q =>
    have h : (fun p : ℝ × ℝ ↦ bivEval (monomial n q) p.1 p.2) =
        fun p : ℝ × ℝ ↦ q.eval p.1 * p.2 ^ n := by
      funext p; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    rw [h]
    exact ((q.continuous_eval₂ (RingHom.id ℝ)).comp continuous_fst).mul (continuous_snd.pow n)

/-- Partial derivative identity in `x` for `bivEval`. -/
theorem hasDerivAt_bivEval_x (P : ℝ[X][X]) (x y : ℝ) :
    HasDerivAt (fun t ↦ bivEval P t y) (bivEval (bivDx P) x y) x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    have := (ihP.add ihQ).congr_deriv (show bivEval (bivDx P) x y + bivEval (bivDx Q) x y =
      bivEval (bivDx (P + Q)) x y by rw [bivDx_add, bivEval_add])
    exact this.congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp [bivEval_add])
  | monomial n q =>
    have h1 : (fun t ↦ bivEval (monomial n q) t y) = fun t ↦ q.eval t * y ^ n := by
      funext t; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    have h2 : bivEval (bivDx (monomial n q)) x y = q.derivative.eval x * y ^ n := by
      rw [bivDx_monomial]; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    rw [h1, h2]
    exact (Polynomial.hasDerivAt q x).mul_const (y ^ n)

/-- Partial derivative identity in `y` for `bivEval`. -/
theorem hasDerivAt_bivEval_y (P : ℝ[X][X]) (x y : ℝ) :
    HasDerivAt (fun s ↦ bivEval P x s) (bivEval (bivDy P) x y) y := by
  unfold bivEval bivDy
  rw [← Polynomial.derivative_map]
  exact Polynomial.hasDerivAt (P.map (Polynomial.evalRingHom x)) y

/-- **Exact chain rule for `t ↦ bivEval P t (v t)`** when `HasDerivAt v v' x`. -/
theorem hasDerivAt_bivEval_comp (P : ℝ[X][X]) {v : ℝ → ℝ} {v' x : ℝ}
    (hv : HasDerivAt v v' x) :
    HasDerivAt (fun t ↦ bivEval P t (v t))
      (bivEval (bivDx P) x (v x) + bivEval (bivDy P) x (v x) * v') x := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    refine (ihP.add ihQ).congr_of_eventuallyEq (Eventually.of_forall fun t ↦ by simp)
      |>.congr_deriv ?_
    rw [bivDx_add, bivEval_add, show bivDy (P + Q) = bivDy P + bivDy Q by simp [bivDy],
      bivEval_add]
    ring
  | monomial n q =>
    have h1 : (fun t ↦ bivEval (monomial n q) t (v t)) = fun t ↦ q.eval t * (v t) ^ n := by
      funext t; simp [bivEval, Polynomial.map_monomial, eval_monomial]
    have hmul := (Polynomial.hasDerivAt q x).mul (hv.pow n)
    rw [h1]
    refine hmul.congr_deriv ?_
    rw [bivDx_monomial]
    simp [bivEval, bivDy, Polynomial.map_monomial, eval_monomial, derivative_monomial]
    ring

/-- **1D Implicit Function Theorem for polynomial curves**:
if `bivEval P x (v x) = 0`, `bivEval (bivDy P) x (v x) ≠ 0`, `v` is continuous at `x`, and
`bivEval P t (v t) = 0` near `x`, then `v` is differentiable at `x` with derivative
`-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x)`. -/
theorem hasDerivAt_of_bivEval_eq_zero (P : ℝ[X][X]) {v : ℝ → ℝ} {x : ℝ}
    (hcont : ContinuousAt v x)
    (heq : ∀ᶠ t in 𝓝 x, bivEval P t (v t) = 0)
    (hdy : bivEval (bivDy P) x (v x) ≠ 0) :
    HasDerivAt v (-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x)) x := by
  have hx0 : bivEval P x (v x) = 0 := heq.self_of_nhds
  -- Decompose `P(t, s) - P(x, v x) = (t - x) * A(t, s) + (s - v x) * B(t, s)`.
  -- Cleaner: `HasDerivAt` directly via exact algebraic difference quotient!
  have hpoly_diff : ∀ t s : ℝ,
      bivEval P t s - bivEval P x (v x) =
        (bivEval P t (v x) - bivEval P x (v x)) + (bivEval P t s - bivEval P t (v x)) :=
    fun _ _ ↦ by ring
  let gx : ℝ → ℝ := fun t ↦ if t = x then bivEval (bivDx P) x (v x)
    else (bivEval P t (v x) - bivEval P x (v x)) / (t - x)
  let gy : ℝ → ℝ → ℝ := fun t s ↦ if s = v x then bivEval (bivDy P) t (v x)
    else (bivEval P t s - bivEval P t (v x)) / (s - v x)
  have hgx_lim : Tendsto gx (𝓝 x) (𝓝 (bivEval (bivDx P) x (v x))) := by
    have hs := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_bivEval_x P x (v x))
    rw [tendsto_iff_norm_sub_tendsto_zero] at hs ⊢
    rw [Metric.tendsto_nhdsWithin_nhds] at hs
    rw [Metric.tendsto_nhds_nhds]
    intro ε hε
    obtain ⟨δ, hδ, h⟩ := hs ε hε
    refine ⟨δ, hδ, fun t ht ↦ ?_⟩
    by_cases htx : t = x
    · subst htx; simp [gx, hε]
    · have := h (Set.mem_compl_singleton_iff.mpr htx) ht
      simpa [gx, htx, slope_def_field, Real.dist_eq] using this
  -- Exact polynomial divided difference `Q_y : ℝ[X][X]` for `(P(t, s) - P(t, v x)) / (s - v x)`:
  have hgy_lim : Tendsto (fun t ↦ gy t (v t)) (𝓝 x) (𝓝 (bivEval (bivDy P) x (v x))) := by
    have hdiv : ∀ (p : ℝ[X][X]), ∃ q : ℝ[X][X],
        (∀ t s : ℝ, bivEval p t s - bivEval p t (v x) = (s - v x) * bivEval q t s) ∧
        (∀ t : ℝ, bivEval q t (v x) = bivEval (bivDy p) t (v x)) := by
      intro p
      induction p using Polynomial.induction_on' with
      | add p₁ p₂ ih₁ ih₂ =>
        obtain ⟨q₁, hq₁, hd₁⟩ := ih₁
        obtain ⟨q₂, hq₂, hd₂⟩ := ih₂
        refine ⟨q₁ + q₂, fun t s ↦ ?_, fun t ↦ ?_⟩
        · rw [bivEval_add, bivEval_add, bivEval_add]
          linarith [hq₁ t s, hq₂ t s]
        · rw [bivEval_add, hd₁ t, hd₂ t, show bivDy (p₁ + p₂) = bivDy p₁ + bivDy p₂ by simp [bivDy],
            bivEval_add]
      | monomial n a =>
        cases n with
        | zero =>
          exact ⟨0, fun t s ↦ by simp [bivEval], fun t ↦ by simp [bivDy]⟩
        | succ n =>
          refine ⟨∑ k ∈ range (n + 1), monomial k (a * Polynomial.C (v x ^ (n - k))),
            fun t s ↦ ?_, fun t ↦ ?_⟩
          · have hgeom : ∀ (u w : ℝ) (m : ℕ),
                u ^ (m + 1) - w ^ (m + 1) = (u - w) * ∑ k ∈ range (m + 1), u ^ k * w ^ (m - k) :=
              fun u w m ↦ by
                induction m with
                | zero => simp
                | succ m ih =>
                  rw [Finset.sum_range_succ, pow_succ u, pow_succ w]
                  have hre : ∑ k ∈ range (m + 1), u ^ k * w ^ (m + 1 - k) =
                      w * ∑ k ∈ range (m + 1), u ^ k * w ^ (m - k) := by
                    rw [mul_sum]; refine sum_congr rfl fun k hk ↦ ?_
                    have hkm : m + 1 - k = m - k + 1 := by
                      have := mem_range.mp hk; omega
                    rw [hkm, pow_succ]; ring
                  rw [hre, show m + 1 - (m + 1) = 0 by omega, pow_zero, mul_one]
                  linear_combination w * ih
            have heval_sum :
                bivEval (∑ k ∈ range (n + 1), monomial k (a * C (v x ^ (n - k)))) t s =
                a.eval t * ∑ k ∈ range (n + 1), s ^ k * (v x) ^ (n - k) := by
              unfold bivEval
              rw [Polynomial.map_sum, eval_finsetSum, mul_sum]
              refine sum_congr rfl fun k _ ↦ ?_
              simp [Polynomial.map_monomial, eval_monomial]; ring
            simp only [bivEval, Polynomial.map_monomial, eval_monomial, ← mul_sub]
            rw [hgeom s (v x) n]
            unfold bivEval at heval_sum
            rw [heval_sum]; simp only [Polynomial.coe_evalRingHom]; ring
          · have heval_sum :
                bivEval (∑ k ∈ range (n + 1), monomial k (a * C (v x ^ (n - k)))) t (v x) =
                a.eval t * ∑ _k ∈ range (n + 1), (v x) ^ n := by
              unfold bivEval
              rw [Polynomial.map_sum, eval_finsetSum, mul_sum]
              refine sum_congr rfl fun k hk ↦ ?_
              simp only [Polynomial.map_monomial, eval_monomial, map_mul, eval_C,
                Polynomial.coe_evalRingHom, map_pow]
              rw [mul_assoc, mul_comm ((v x) ^ (n - k)), ← pow_add,
                show k + (n - k) = n by have := mem_range.mp hk; omega]
            rw [heval_sum]
            simp [bivEval, bivDy]
            ring
    obtain ⟨Q, hQ_eq, hQ_diag⟩ := hdiv P
    have hgy_eq : ∀ t s, gy t s = bivEval Q t s := fun t s ↦ by
      dsimp [gy]
      by_cases hs : s = v x
      · subst hs; simp [hQ_diag t]
      · rw [ite_eq_right hs, hQ_eq t s]
        exact mul_div_cancel_left₀ _ (sub_ne_zero.mpr hs)
    simp_rw [hgy_eq]
    rw [← hQ_diag x]
    exact (bivEval_continuous Q).continuousAt.comp (continuousAt_id.prodMk hcont)
  have hev_eq : ∀ᶠ t in 𝓝 x, (t - x) * gx t + (v t - v x) * gy t (v t) = 0 := by
    filter_upwards [heq] with t ht
    have h1 : (t - x) * gx t = bivEval P t (v x) - bivEval P x (v x) := by
      dsimp [gx]
      by_cases htx : t = x
      · subst htx; simp
      · rw [ite_eq_right htx, mul_div_cancel₀ _ (sub_ne_zero.mpr htx)]
    have h2 : (v t - v x) * gy t (v t) = bivEval P t (v t) - bivEval P t (v x) := by
      dsimp [gy]
      by_cases hvx : v t = v x
      · rw [hvx]; simp
      · rw [ite_eq_right hvx, mul_div_cancel₀ _ (sub_ne_zero.mpr hvx)]
    rw [h1, h2]; linarith
  have hgy_ne : ∀ᶠ t in 𝓝 x, gy t (v t) ≠ 0 :=
    hgy_lim.eventually (isOpen_ne.mem_nhds hdy)
  have hslope_eq : ∀ᶠ t in 𝓝[≠] x, slope v x t = -gx t / gy t (v t) := by
    filter_upwards [hev_eq.filter_mono nhdsWithin_le_nhds,
      hgy_ne.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t ht hne htx
    rw [slope_def_field]
    have htx' : t - x ≠ 0 := sub_ne_zero.mpr htx
    field_simp [htx', hne]
    linarith
  have hlim : Tendsto (fun t ↦ -gx t / gy t (v t)) (𝓝[≠] x)
      (𝓝 (-bivEval (bivDx P) x (v x) / bivEval (bivDy P) x (v x))) :=
    ((hgx_lim.neg).div hgy_lim hdy).mono_left nhdsWithin_le_nhds
  exact hasDerivAt_iff_tendsto_slope.mpr (hlim.congr' (hslope_eq.mono fun _ h ↦ h.symm))

/-- Divide out the highest power of the inner variable `X` from a nonzero `P : ℝ[X][X]`. -/
theorem biv_strip_X (P : ℝ[X][X]) (hP : P ≠ 0) :
    ∃ (m : ℕ) (Q : ℝ[X][X]), Q ≠ 0 ∧ Q.map (Polynomial.evalRingHom 0) ≠ 0 ∧
      P = Polynomial.C (Polynomial.X ^ m) * Q := by
  classical
  have hex : ∃ n : ℕ, ∃ Q : ℝ[X][X], P = C (X ^ n) * Q ∧
      (∀ n' Q', P = C (X ^ n') * Q' → n' ≤ n) := by
    have hbd : ∀ n Q, P = C (X ^ n) * Q → n ≤ ∑ i ∈ P.support, (P.coeff i).natDegree := by
      intro n Q hPQ
      obtain ⟨i, hi⟩ := (Finset.nonempty_iff_ne_empty.mpr (Polynomial.support_eq_empty.not.mpr hP))
      have hci : P.coeff i ≠ 0 := mem_support_iff.mp hi
      have heq : P.coeff i = X ^ n * Q.coeff i := by
        rw [hPQ, coeff_C_mul]
      have hqi : Q.coeff i ≠ 0 := fun h ↦ hci (by rw [heq, h, mul_zero])
      have hdeg : n ≤ (P.coeff i).natDegree := by
        rw [heq, natDegree_mul (pow_ne_zero n X_ne_zero) hqi, natDegree_X_pow]
        omega
      exact hdeg.trans (single_le_sum (f := fun j ↦ (P.coeff j).natDegree)
        (fun _ _ ↦ Nat.zero_le _) hi)
    let S : Set ℕ := {n | ∃ Q : ℝ[X][X], P = C (X ^ n) * Q}
    have hS_ne : S.Nonempty := ⟨0, P, by simp⟩
    have hS_bdd : BddAbove S := ⟨∑ i ∈ P.support, (P.coeff i).natDegree, fun n ⟨Q, hQ⟩ ↦ hbd n Q hQ⟩
    let m := sSup S
    have hm : m ∈ S := Nat.sSup_mem hS_ne hS_bdd
    obtain ⟨Q, hQ⟩ := hm
    exact ⟨m, Q, hQ, fun n' Q' hQ' ↦ le_csSup hS_bdd ⟨Q', hQ'⟩⟩
  obtain ⟨m, Q, hPQ, hmax⟩ := hex
  have hQ_ne : Q ≠ 0 := fun h ↦ hP (by simp [hPQ, h])
  have hQ0_ne : Q.map (Polynomial.evalRingHom 0) ≠ 0 := by
    intro h0
    have hdvd : ∀ i, X ∣ Q.coeff i := fun i ↦ by
      have hc : (Q.coeff i).eval 0 = 0 := by
        have := congrArg (fun p : ℝ[X] ↦ p.coeff i) h0
        simpa [coeff_map] using this
      exact Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact hc)
    choose R hR using hdvd
    let Q' : ℝ[X][X] := ∑ i ∈ Q.support, monomial i (R i)
    have hQeq : Q = C X * Q' := by
      ext i
      rw [coeff_C_mul]
      by_cases hi : i ∈ Q.support
      · rw [finsetSum_coeff, Finset.sum_eq_single i]
        · simp [hR i]
        · intro j _ hji; simp [coeff_monomial, hji]
        · intro h; exact absurd hi h
      · have hci : Q.coeff i = 0 := notMem_support_iff.mp hi
        rw [hci, finsetSum_coeff, Finset.sum_eq_zero]
        · simp
        · intro j hj
          simp [coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ hj)]
    have hPm : P = C (X ^ (m + 1)) * Q' := by
      rw [hPQ, hQeq, pow_succ, map_mul]; ring
    have := hmax (m + 1) Q' hPm
    omega
  exact ⟨m, Q, hQ_ne, hQ0_ne, hPQ⟩

/-- **Unconditional limit existence for bounded continuous real-algebraic branches**
(no Puiseux series or Hahn series required!):
every bounded continuous `v` on `(0, δ₀)` satisfying `bivEval P l (v l) = 0` (`P ≠ 0`) converges
to a finite limit `vStar` (a root of the stripped polynomial `Q(0, Y)`) as `l → 0⁺`! -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Limit of real-algebraic branch)" (relation := adapted)]
theorem real_algebraic_branch_tendsto {P : ℝ[X][X]} {v : ℝ → ℝ} {δ₀ M : ℝ}
    (hP : P ≠ 0) (hδ₀ : 0 < δ₀) (hcont : ContinuousOn v (Set.Ioo 0 δ₀))
    (hbd : ∀ l ∈ Set.Ioo 0 δ₀, |v l| ≤ M)
    (heq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (v l) = 0) :
    ∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar) := by
  classical
  obtain ⟨m, Q, hQ_ne, hQ0_ne, hPQ⟩ := biv_strip_X P hP
  have hQeq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval Q l (v l) = 0 := fun l hl ↦ by
    have h := heq l hl
    rw [hPQ, bivEval_mul, bivEval_C, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero m hl.1.ne')
  set Q₀ : ℝ[X] := Q.map (Polynomial.evalRingHom 0)
  set R : Finset ℝ := Q₀.roots.toFinset
  have hM : 0 ≤ M := (abs_nonneg (v (δ₀ / 2))).trans (hbd (δ₀ / 2) ⟨by linarith, by linarith⟩)
  -- For any `ε > 0`, `v` eventually lies in `⋃_{r ∈ R} B(r, ε)`.
  have hev_ball : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, ∃ r ∈ R, |v l - r| < ε := fun ε hε ↦ by
    set K : Set ℝ := Set.Icc (-M) M \ ⋃ r ∈ R, Metric.ball r ε
    have hK_compact : IsCompact K :=
      isCompact_Icc.diff (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball)
    have hK_ne_zero : ∀ y ∈ K, |Q₀.eval y| ≠ 0 := fun y hy h0 ↦ by
      have hr : y ∈ R := by
        simp only [R, Multiset.mem_toFinset, mem_roots hQ0_ne, IsRoot.def]
        exact abs_eq_zero.mp h0
      exact hy.2 (Set.mem_biUnion hr (Metric.mem_ball_self hε))
    by_cases hKne : K.Nonempty
    · obtain ⟨y₀, hy₀, hmin⟩ :=
        hK_compact.exists_isMinOn hKne ((Q₀.continuous_eval₂ (RingHom.id ℝ)).abs.continuousOn)
      set c : ℝ := |Q₀.eval y₀|
      have hc_pos : 0 < c := lt_of_le_of_ne (abs_nonneg _) (Ne.symm (hK_ne_zero y₀ hy₀))
      have hunif : UniformContinuousOn (fun p : ℝ × ℝ ↦ bivEval Q p.1 p.2)
          (Set.Icc 0 δ₀ ×ˢ Set.Icc (-M) M) :=
        (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous
          (bivEval_continuous Q).continuousOn
      rw [Metric.uniformContinuousOn_iff] at hunif
      obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := hunif (c / 2) (by linarith)
      set δ : ℝ := min δ₀ δ₁
      refine ⟨δ, lt_min hδ₀ hδ₁_pos, min_le_left _ _, fun l hl ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hvl_K : v l ∈ K := by
        refine ⟨abs_le.mp (hbd l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩), ?_⟩
        simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists, not_lt]
        exact hnone
      have hdist_p : dist (l, v l) (0, v l) < δ₁ := by
        rw [Prod.dist_eq, dist_self, max_eq_left (dist_nonneg)]
        simpa [Real.dist_eq, abs_of_pos hl.1] using hl.2.trans_le (min_le_right _ _)
      have hclose := hδ₁ (l, v l)
        ⟨⟨hl.1.le, (hl.2.trans_le (min_le_left _ _)).le⟩, hvl_K.1⟩
        (0, v l) ⟨⟨le_rfl, hδ₀.le⟩, hvl_K.1⟩ hdist_p
      have hz := hQeq l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
      have h0eq : bivEval Q 0 (v l) = Q₀.eval (v l) := rfl
      rw [Real.dist_eq, hz, h0eq, zero_sub, abs_neg] at hclose
      have hmin_l : c ≤ |Q₀.eval (v l)| := hmin hvl_K
      linarith
    · refine ⟨δ₀, hδ₀, le_rfl, fun l hl ↦ ?_⟩
      by_contra hnone
      push Not at hnone
      have hvl_K : v l ∈ K := by
        refine ⟨abs_le.mp (hbd l hl), ?_⟩
        simp only [Set.mem_iUnion, Metric.mem_ball, Real.dist_eq, not_exists, not_lt]
        exact hnone
      exact hKne ⟨v l, hvl_K⟩
  -- Pick `ε₀ > 0` separating distinct roots in `R`.
  have hsep : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ r₁ ∈ R, ∀ r₂ ∈ R, r₁ ≠ r₂ → 2 * ε₀ ≤ |r₁ - r₂| := by
    let pairs := (R ×ˢ R).filter (fun p ↦ p.1 ≠ p.2)
    by_cases hp : pairs.Nonempty
    · obtain ⟨p₀, hp₀, hmin⟩ := pairs.exists_min_image (fun p ↦ |p.1 - p.2|) hp
      have hne : p₀.1 ≠ p₀.2 := (mem_filter.mp hp₀).2
      have hd_pos : 0 < |p₀.1 - p₀.2| := abs_pos.mpr (sub_ne_zero.mpr hne)
      refine ⟨|p₀.1 - p₀.2| / 2, by linarith, fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      have hm : (r₁, r₂) ∈ pairs := mem_filter.mpr ⟨mem_product.mpr ⟨hr₁, hr₂⟩, hrne⟩
      have := hmin (r₁, r₂) hm
      linarith
    · refine ⟨1, zero_lt_one, fun r₁ hr₁ r₂ hr₂ hrne ↦ ?_⟩
      exact absurd ⟨(r₁, r₂), mem_filter.mpr ⟨mem_product.mpr ⟨hr₁, hr₂⟩, hrne⟩⟩ hp
  obtain ⟨ε₀, hε₀_pos, hε₀_sep⟩ := hsep
  -- Connectedness of `(0, δ)` pins `v` into a single root's ball for every `ε ∈ (0, ε₀]`.
  have hpin : ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ r ∈ R, ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, |v l - r| < ε := fun ε hε hεle ↦ by
    obtain ⟨δ, hδ_pos, hδ_le, hδ_ball⟩ := hev_ball ε hε
    obtain ⟨r₀, hr₀, hr₀_ball⟩ := hδ_ball (δ / 2) ⟨by linarith, by linarith⟩
    refine ⟨r₀, hr₀, δ, hδ_pos, hδ_le, ?_⟩
    set U : Set ℝ := (Set.Ioo 0 δ) ∩ v ⁻¹' (Metric.ball r₀ ε)
    set V : Set ℝ := (Set.Ioo 0 δ) ∩ v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε)
    have hconn : IsConnected (Set.Ioo 0 δ) := isConnected_Ioo hδ_pos
    have hsub : Set.Ioo 0 δ ⊆ v ⁻¹' (Metric.ball r₀ ε) ∪
        v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε) := fun l hl ↦ by
      obtain ⟨r, hr, hrb⟩ := hδ_ball l hl
      by_cases hrr : r = r₀
      · left; subst hrr; simpa [Metric.mem_ball, Real.dist_eq] using hrb
      · right; exact Set.mem_biUnion (mem_erase.mpr ⟨hrr, hr⟩)
          (by simpa [Metric.mem_ball, Real.dist_eq] using hrb)
    have hdisj : Set.Ioo 0 δ ∩ (v ⁻¹' (Metric.ball r₀ ε) ∩
        v ⁻¹' (⋃ r ∈ R.erase r₀, Metric.ball r ε)) = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, Real.dist_eq,
        Set.mem_iUnion, Set.mem_empty_iff_false, iff_false, not_and, not_exists]
      intro _ h1 r hr h2
      have hrr : r ≠ r₀ := (mem_erase.mp hr).1
      have hrm : r ∈ R := (mem_erase.mp hr).2
      have hgap := hε₀_sep r hrm r₀ hr₀ hrr
      have htri : |r - r₀| ≤ |r - v l| + |v l - r₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r - v l) (v l - r₀)
      rw [abs_sub_comm r (v l)] at htri
      linarith
    have hvconn : IsPreconnected (v '' Set.Ioo 0 δ) :=
      hconn.isPreconnected.image v (hcont.mono (Set.Ioo_subset_Ioo_right hδ_le))
    have hdisj_v : (v '' Set.Ioo 0 δ ∩
        (Metric.ball r₀ ε ∩ ⋃ r ∈ R.erase r₀, Metric.ball r ε)).Nonempty → False := by
      rintro ⟨y, _, h1, h2⟩
      obtain ⟨r, hr, hrb⟩ := Set.mem_iUnion₂.mp h2
      rw [Metric.mem_ball, Real.dist_eq] at h1 hrb
      have hgap := hε₀_sep r (mem_erase.mp hr).2 r₀ hr₀ (mem_erase.mp hr).1
      have htri : |r - r₀| ≤ |r - y| + |y - r₀| := by
        simpa [sub_add_sub_cancel] using abs_add_le (r - y) (y - r₀)
      rw [abs_sub_comm r y] at htri
      linarith
    have hsub_v : v '' Set.Ioo 0 δ ⊆
        Metric.ball r₀ ε ∪ ⋃ r ∈ R.erase r₀, Metric.ball r ε := by
      rintro _ ⟨l, hl, rfl⟩
      exact hsub hl
    have hleft : (v '' Set.Ioo 0 δ ∩ Metric.ball r₀ ε).Nonempty :=
      ⟨v (δ / 2), ⟨δ / 2, ⟨by linarith, by linarith⟩, rfl⟩,
        by simpa [Metric.mem_ball, Real.dist_eq] using hr₀_ball⟩
    have hnot_right : ¬ (v '' Set.Ioo 0 δ ∩ ⋃ r ∈ R.erase r₀, Metric.ball r ε).Nonempty :=
      fun hright ↦ by
        obtain ⟨y, hy, hy1, hy2⟩ := hvconn (Metric.ball r₀ ε)
          (⋃ r ∈ R.erase r₀, Metric.ball r ε) Metric.isOpen_ball
          (isOpen_biUnion fun _ _ ↦ Metric.isOpen_ball) hsub_v hleft hright
        exact hdisj_v ⟨y, hy, hy1, hy2⟩
    intro l hl
    rcases hsub hl with h1 | h2
    · simpa [Metric.mem_ball, Real.dist_eq] using h1
    · exact absurd ⟨v l, ⟨l, hl, rfl⟩, h2⟩ hnot_right
  obtain ⟨rStar, hrStar, δStar, hδStar, _, hpinStar⟩ := hpin ε₀ hε₀_pos le_rfl
  refine ⟨rStar, Metric.tendsto_nhdsWithin_nhds.mpr fun ε hε ↦ ?_⟩
  obtain ⟨r, hr, δ, hδ, _, hpin_r⟩ := hpin (min ε ε₀) (lt_min hε hε₀_pos) (min_le_right _ _)
  have hreq : r = rStar := by
    by_contra hne
    set l₀ := min δ δStar / 2
    have hl₀_pos : 0 < l₀ := by positivity
    have h1 := hpin_r l₀ ⟨hl₀_pos, by dsimp [l₀]; linarith [min_le_left δ δStar]⟩
    have h2 := hpinStar l₀ ⟨hl₀_pos, by dsimp [l₀]; linarith [min_le_right δ δStar]⟩
    have hgap := hε₀_sep r hr rStar hrStar hne
    have htri : |r - rStar| ≤ |r - v l₀| + |v l₀ - rStar| := by
      simpa [sub_add_sub_cancel] using abs_add_le (r - v l₀) (v l₀ - rStar)
    rw [abs_sub_comm r (v l₀)] at htri
    linarith [min_le_right ε ε₀]
  subst hreq
  refine ⟨δ, hδ, fun l hl hdist ↦ ?_⟩
  have hl_pos : 0 < l := hl
  have hl_lt : l < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hl_pos] at hdist; exact hdist
  rw [Real.dist_eq]
  exact (hpin_r l ⟨hl_pos, hl_lt⟩).trans_le (min_le_left _ _)

/-- Helper: any nonzero polynomial `p : ℝ[X]` is nonzero on some `(0, δ)` (`δ > 0`). -/
theorem exists_pos_forall_Ioo_eval_ne_zero {p : ℝ[X]} (hp : p ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ l ∈ Set.Ioo 0 δ, p.eval l ≠ 0 := by
  classical
  let R := p.roots.toFinset.filter (fun r ↦ 0 < r)
  by_cases hR : R.Nonempty
  · obtain ⟨r₀, hr₀, hmin⟩ := R.exists_min_image id hR
    have hr₀_pos : 0 < r₀ := (mem_filter.mp hr₀).2
    refine ⟨r₀, hr₀_pos, fun l hl h0 ↦ ?_⟩
    have hm : l ∈ R := mem_filter.mpr
      ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0), hl.1⟩
    have hle : r₀ ≤ l := hmin l hm
    linarith [hl.2]
  · refine ⟨1, zero_lt_one, fun l hl h0 ↦ ?_⟩
    exact hR ⟨l, mem_filter.mpr ⟨Multiset.mem_toFinset.mpr ((mem_roots hp).mpr h0), hl.1⟩⟩

/-- Clear denominators of a polynomial over `RatFunc ℝ` to get a polynomial in `ℝ[X][X]`
with the exact same `natDegree`. -/
theorem ratFunc_poly_clear_denom (p : (RatFunc ℝ)[X]) :
    ∃ (d : ℝ[X]) (P : ℝ[X][X]), d ≠ 0 ∧
      P.map (algebraMap ℝ[X] (RatFunc ℝ)) = Polynomial.C (algebraMap ℝ[X] (RatFunc ℝ) d) * p := by
  classical
  have hterm : ∀ i : ℕ, ∃ (d : ℝ[X]) (a : ℝ[X]), d ≠ 0 ∧
      algebraMap ℝ[X] (RatFunc ℝ) a = algebraMap ℝ[X] (RatFunc ℝ) d * p.coeff i := fun i ↦ by
    obtain ⟨a, d, hd, h⟩ := IsFractionRing.div_surjective (A := ℝ[X]) (p.coeff i)
    refine ⟨d, a, nonZeroDivisors.ne_zero hd, ?_⟩
    have hd_ne : algebraMap ℝ[X] (RatFunc ℝ) d ≠ 0 :=
      (map_ne_zero_iff _ (IsFractionRing.injective ℝ[X] (RatFunc ℝ))).mpr
        (nonZeroDivisors.ne_zero hd)
    rw [← h, mul_div_cancel₀ _ hd_ne]
  choose di ai hdi hai using hterm
  let D : ℝ[X] := ∏ i ∈ p.support, di i
  have hD_ne : D ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ ↦ hdi i
  let P : ℝ[X][X] := ∑ i ∈ p.support, monomial i ((∏ j ∈ p.support.erase i, di j) * ai i)
  refine ⟨D, P, hD_ne, ?_⟩
  ext i
  rw [coeff_map, coeff_C_mul]
  by_cases hi : i ∈ p.support
  · rw [show P.coeff i = (∏ j ∈ p.support.erase i, di j) * ai i by
      rw [finsetSum_coeff, Finset.sum_eq_single i]
      · simp
      · intro j _ hji; simp [coeff_monomial, hji]
      · intro h; exact absurd hi h]
    have hD_split : D = (∏ j ∈ p.support.erase i, di j) * di i :=
      (Finset.mul_prod_erase p.support di hi).symm.trans (mul_comm _ _)
    rw [map_mul, hai i, hD_split, map_mul, mul_assoc]
  · have hpi : p.coeff i = 0 := notMem_support_iff.mp hi
    rw [hpi, mul_zero]
    have hPi : P.coeff i = 0 := by
      rw [finsetSum_coeff, Finset.sum_eq_zero]
      intro j hj
      simp [coeff_monomial, show j ≠ i from fun h ↦ hi (h ▸ hj)]
    rw [hPi, map_zero]

/-- **Unconditional `1/K`-Puiseux Hölder & bounded-variation theorem for every bounded continuous
real-algebraic branch** (core engine of Bewley–Kohlberg 1976!):
if `v` is continuous and bounded on `(0, δ₀)` and satisfies `bivEval P l (v l) = 0` for any nonzero
`P : ℝ[X][X]`, then:
1. `∃ vStar : ℝ, Tendsto v (𝓝[>] 0) (𝓝 vStar)`,
2. `∃ K : ℕ, 1 ≤ K ∧ ∃ C : ℝ, 0 ≤ C ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ δ₀ ∧`
   `∀ l ∈ (0, δ), ∀ μ ∈ (0, δ), |v l - v μ| ≤ C * |l ^ (1 / K) - μ ^ (1 / K)|`,
3. for every increasing finite grid `0 < t_0 ≤ ... ≤ t_n < δ`,
   `∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / K)`. -/
@[main_result, cite bewleykohlberg1976
  "Theorem 1 (Puiseux Holder modulus)" (relation := adapted)]
theorem real_algebraic_puiseux_holder {P : ℝ[X][X]} {v : ℝ → ℝ} {δ₀ M : ℝ}
    (hP : P ≠ 0) (hδ₀ : 0 < δ₀) (hcont : ContinuousOn v (Set.Ioo 0 δ₀))
    (hbd : ∀ l ∈ Set.Ioo 0 δ₀, |v l| ≤ M)
    (heq : ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (v l) = 0) :
    ∃ (vStar : ℝ) (K : ℕ) (C δ : ℝ),
      1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      Tendsto v (𝓝[>] 0) (𝓝 vStar) ∧
      (∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |v l - v μ| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) ∧
      (∀ (n : ℕ) (t : ℕ → ℝ), (∀ k ≤ n, t k ∈ Set.Ioo 0 δ) →
        (∀ k < n, t k ≤ t (k + 1)) →
        ∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / (K : ℝ))) := by
  classical
  have hinj : Function.Injective (algebraMap ℝ[X] (RatFunc ℝ)) :=
    IsFractionRing.injective ℝ[X] (RatFunc ℝ)
  let PK : (RatFunc ℝ)[X] := P.map (algebraMap ℝ[X] (RatFunc ℝ))
  have hPK_ne : PK ≠ 0 := by
    intro h; apply hP
    exact Polynomial.map_injective _ hinj (by simpa [PK] using h)
  -- Step 1: Factor `PK` into distinct normalized irreducible factors over `RatFunc ℝ`.
  let F : Finset (RatFunc ℝ)[X] := (UniqueFactorizationMonoid.normalizedFactors PK).toFinset
  have hF_irred : ∀ f ∈ F, Irreducible f := fun f hf ↦
    UniqueFactorizationMonoid.irreducible_of_normalized_factor f (Multiset.mem_toFinset.mp hf)
  have hF_norm : ∀ f ∈ F, normalize f = f := fun f hf ↦
    UniqueFactorizationMonoid.normalize_normalized_factor f (Multiset.mem_toFinset.mp hf)
  have hF_coprime : ∀ f ∈ F, ∀ g ∈ F, f ≠ g → IsCoprime f g := fun f hf g hg hfg ↦ by
    refine (dvd_or_isCoprime f g (hF_irred f hf)).resolve_left fun hdvd ↦ hfg ?_
    have hassoc : Associated f g := (hF_irred f hf).associated_of_dvd (hF_irred g hg) hdvd
    rw [← hF_norm f hf, ← hF_norm g hg]
    exact normalize_eq_normalize_iff_associated.mpr hassoc
  set m_pow : ℕ := (UniqueFactorizationMonoid.normalizedFactors PK).card
  have hPK_dvd_prod : PK ∣ (∏ f ∈ F, f) ^ m_pow := by
    have hassoc : Associated (UniqueFactorizationMonoid.normalizedFactors PK).prod PK :=
      UniqueFactorizationMonoid.prod_normalizedFactors hPK_ne
    refine dvd_trans hassoc.symm.dvd ?_
    have haux : ∀ (ms : Multiset (RatFunc ℝ)[X]), (∀ f ∈ ms, f ∈ F) →
        ms.prod ∣ (∏ f ∈ F, f) ^ ms.card := fun ms ↦ by
      induction ms using Multiset.induction with
      | empty => intro _; simp
      | cons a s ih =>
        intro hm
        simp only [Multiset.prod_cons, Multiset.card_cons, pow_succ']
        exact mul_dvd_mul
          (Finset.dvd_prod_of_mem (fun x ↦ x) (hm a (Multiset.mem_cons_self a s)))
          (ih (fun f hf ↦ hm f (Multiset.mem_cons_of_mem hf)))
    exact haux _ (fun f hf ↦ Multiset.mem_toFinset.mpr hf)
  -- Clear denominators on each irreducible factor `f ∈ F`.
  choose dF PF hdF_ne hPF_eq using fun f : (RatFunc ℝ)[X] ↦ ratFunc_poly_clear_denom f
  -- Also clear denominator of the cofactor `PK * Q_cof = (∏ f ∈ F, f) ^ m_pow`.
  obtain ⟨Q_cof, hQ_cof⟩ := hPK_dvd_prod
  obtain ⟨dcof, Pcof, hdcof_ne, hPcof_eq⟩ := ratFunc_poly_clear_denom Q_cof
  -- Check that `∏ f ∈ F, PF f` vanishes whenever `PK` vanishes (away from denominators).
  have hprod_vanish : ∃ δ₁ : ℝ, 0 < δ₁ ∧ δ₁ ≤ δ₀ ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, (dF f).eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, dcof.eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∃ f ∈ F, bivEval (PF f) l (v l) = 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        (Polynomial.resultant (PF f) (PF g)).eval l ≠ 0) ∧
      (∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F,
        (Polynomial.resultant (PF f) (PF f).derivative).eval l ≠ 0) := by
    have hres_fg_ne : ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        Polynomial.resultant (PF f) (PF g) ≠ 0 := fun f hf g hg hfg h0 ↦ by
      have hmap : Polynomial.resultant
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ)))
          ((PF g).map (algebraMap ℝ[X] (RatFunc ℝ))) = 0 := by
        have h1 := Polynomial.resultant_map_map
          (PF f) (PF g) (PF f).natDegree (PF g).natDegree (algebraMap ℝ[X] (RatFunc ℝ))
        rw [h0, map_zero] at h1
        change Polynomial.resultant _ _
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree
          ((PF g).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree = 0
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
        exact h1
      rw [hPF_eq f, hPF_eq g] at hmap
      have hdf_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF f) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne f)
      have hdg_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF g) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne g)
      rw [natDegree_C_mul hdf_ne, natDegree_C_mul hdg_ne,
        resultant_C_mul_left, resultant_C_mul_right] at hmap
      have hres0 : Polynomial.resultant f g = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero _ hdf_ne))).resolve_left
          (pow_ne_zero _ hdg_ne)
      exact (resultant_eq_zero_iff.mp hres0).2 (hF_coprime f hf g hg hfg)
    have hres_deriv_ne : ∀ f ∈ F,
        Polynomial.resultant (PF f) (PF f).derivative ≠ 0 := fun f hf h0 ↦ by
      have hf_irr := hF_irred f hf
      have hf_deg_pos : 0 < f.natDegree := by
        by_contra h
        push Not at h
        have h0d : f.natDegree = 0 := by omega
        obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h0d
        have hc_ne : c ≠ 0 := fun hcz ↦ hf_irr.ne_zero (by rw [← hc, hcz, map_zero])
        exact hf_irr.not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
      have hderiv_ne : f.derivative ≠ 0 := by
        intro hd
        have hlead : f.derivative.coeff (f.natDegree - 1) =
            (f.natDegree : RatFunc ℝ) * f.leadingCoeff := by
          rw [coeff_derivative, Nat.sub_add_cancel hf_deg_pos, coeff_natDegree,
            Nat.cast_sub hf_deg_pos, Nat.cast_one, sub_add_cancel]
          ring
        rw [hd, coeff_zero] at hlead
        have hn_ne : (f.natDegree : RatFunc ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hf_deg_pos.ne'
        exact hf_irr.ne_zero
          (leadingCoeff_eq_zero.mp ((mul_eq_zero.mp hlead.symm).resolve_left hn_ne))
      have hcop : IsCoprime f f.derivative := by
        refine (dvd_or_isCoprime f f.derivative hf_irr).resolve_left fun hdvd ↦ ?_
        have hle := Polynomial.natDegree_le_of_dvd hdvd hderiv_ne
        have hlt := Polynomial.natDegree_derivative_lt hf_deg_pos.ne'
        omega
      have hmap : Polynomial.resultant
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ)))
          ((PF f).derivative.map (algebraMap ℝ[X] (RatFunc ℝ))) = 0 := by
        have h1 := Polynomial.resultant_map_map
          (PF f) (PF f).derivative (PF f).natDegree (PF f).derivative.natDegree
          (algebraMap ℝ[X] (RatFunc ℝ))
        rw [h0, map_zero] at h1
        change Polynomial.resultant _ _
          ((PF f).map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree
          ((PF f).derivative.map (algebraMap ℝ[X] (RatFunc ℝ))).natDegree = 0
        rw [natDegree_map_eq_of_injective hinj, natDegree_map_eq_of_injective hinj]
        exact h1
      rw [← derivative_map, hPF_eq f, derivative_C_mul] at hmap
      have hdf_ne : algebraMap ℝ[X] (RatFunc ℝ) (dF f) ≠ 0 :=
        (map_ne_zero_iff _ hinj).mpr (hdF_ne f)
      rw [natDegree_C_mul hdf_ne, natDegree_C_mul hdf_ne,
        resultant_C_mul_left, resultant_C_mul_right] at hmap
      have hres0 : Polynomial.resultant f f.derivative = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hmap).resolve_left (pow_ne_zero _ hdf_ne))).resolve_left
          (pow_ne_zero _ hdf_ne)
      exact (resultant_eq_zero_iff.mp hres0).2 hcop
    -- Multiply all finitely many nonzero `ℝ[X]` polynomials into a single nonzero `Gpoly`.
    let G1 : ℝ[X] := dcof * ∏ f ∈ F, (dF f * Polynomial.resultant (PF f) (PF f).derivative)
    let G2 : ℝ[X] := ∏ f ∈ F, ∏ g ∈ F.erase f, Polynomial.resultant (PF f) (PF g)
    have hG1_ne : G1 ≠ 0 := mul_ne_zero hdcof_ne
      (Finset.prod_ne_zero_iff.mpr fun f hf ↦ mul_ne_zero (hdF_ne f) (hres_deriv_ne f hf))
    have hG2_ne : G2 ≠ 0 := Finset.prod_ne_zero_iff.mpr fun f hf ↦
      Finset.prod_ne_zero_iff.mpr fun g hg ↦
        hres_fg_ne f hf g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm
    obtain ⟨δG, hδG_pos, hδG⟩ := exists_pos_forall_Ioo_eval_ne_zero (mul_ne_zero hG1_ne hG2_ne)
    set δ₁ := min δ₀ δG
    have hnot : ∀ l ∈ Set.Ioo 0 δ₁, (G1 * G2).eval l ≠ 0 := fun l hl ↦
      hδG l ⟨hl.1, hl.2.trans_le (min_le_right _ _)⟩
    have hne_dF : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, (dF f).eval l ≠ 0 := fun l hl f hf h0 ↦ by
      apply hnot l hl
      rw [eval_mul, eval_mul, eval_prod,
        Finset.prod_eq_zero hf (by simp [h0]), mul_zero, zero_mul]
    have hne_dcof : ∀ l ∈ Set.Ioo 0 δ₁, dcof.eval l ≠ 0 := fun l hl h0 ↦ by
      apply hnot l hl; simp [G1, h0]
    have hne_deriv : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F,
        (Polynomial.resultant (PF f) (PF f).derivative).eval l ≠ 0 := fun l hl f hf h0 ↦ by
      apply hnot l hl
      rw [eval_mul, eval_mul, eval_prod,
        Finset.prod_eq_zero hf (by
          rw [eval_mul, h0, mul_zero]), mul_zero, zero_mul]
    have hne_fg : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        (Polynomial.resultant (PF f) (PF g)).eval l ≠ 0 := fun l hl f hf g hg hfg h0 ↦ by
      apply hnot l hl
      rw [eval_mul]
      have hG2z : G2.eval l = 0 := by
        dsimp [G2]; rw [eval_prod]
        refine Finset.prod_eq_zero hf ?_
        rw [eval_prod]
        exact Finset.prod_eq_zero (mem_erase.mpr ⟨hfg.symm, hg⟩) h0
      rw [hG2z, mul_zero]
    -- Show `∏ f ∈ F, PF f` divides `C dcof * P` up to the power `m_pow`.
    have hpoly_rel :
        C dcof * (∏ f ∈ F, PF f) ^ m_pow =
          C ((∏ f ∈ F, dF f) ^ m_pow) * Pcof * P := by
      apply Polynomial.map_injective (algebraMap ℝ[X] (RatFunc ℝ)) hinj
      simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_C, Polynomial.map_prod,
        hPF_eq, hPcof_eq]
      change _ = _ * _ * PK
      have hprod_split :
          ∏ f ∈ F, (C (algebraMap ℝ[X] (RatFunc ℝ) (dF f)) * f) =
            C (algebraMap ℝ[X] (RatFunc ℝ) (∏ f ∈ F, dF f)) * ∏ f ∈ F, f := by
        rw [Finset.prod_mul_distrib, map_prod, ← map_prod]
      rw [hprod_split, mul_pow, ← map_pow, ← map_pow, hQ_cof]
      ring
    refine ⟨δ₁, lt_min hδ₀ hδG_pos, min_le_left _ _, hne_dF, hne_dcof, ?_, hne_fg, hne_deriv⟩
    intro l hl
    have h := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hpoly_rel
    simp only [bivEval_mul, bivEval_pow, bivEval_C] at h
    have hevP : bivEval P l (v l) = 0 := heq l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
    rw [hevP, mul_zero] at h
    have hlead_ne : dcof.eval l ≠ 0 := hne_dcof l hl
    have hprod_z : (bivEval (∏ f ∈ F, PF f) l (v l)) ^ m_pow = 0 :=
      (mul_eq_zero.mp h).resolve_left hlead_ne
    have hprod_z' : bivEval (∏ f ∈ F, PF f) l (v l) = 0 := eq_zero_of_pow_eq_zero hprod_z
    rw [show bivEval (∏ f ∈ F, PF f) l (v l) = ∏ f ∈ F, bivEval (PF f) l (v l) by
      unfold bivEval; rw [Polynomial.map_prod, eval_prod]] at hprod_z'
    exact Finset.prod_eq_zero_iff.mp hprod_z'
  obtain ⟨δ₁, hδ₁_pos, hδ₁_le, _, _, hvan, hne_fg, hne_deriv⟩ := hprod_vanish
  -- Step 2: By connectedness of `(0, δ₁)`, `v` vanishes on a single irreducible factor `f₀ ∈ F`!
  have hsingle : ∃ f₀ ∈ F, ∀ l ∈ Set.Ioo 0 δ₁, bivEval (PF f₀) l (v l) = 0 := by
    have hres_ne_zero_pt : ∀ l ∈ Set.Ioo 0 δ₁, ∀ f ∈ F, ∀ g ∈ F, f ≠ g →
        ¬ (bivEval (PF f) l (v l) = 0 ∧ bivEval (PF g) l (v l) = 0) := by
      intro l hl f hf g hg hfg ⟨h1, h2⟩
      have hne := hne_fg l hl f hf g hg hfg
      have hdeg_pos : (PF f).natDegree ≠ 0 ∨ (PF g).natDegree ≠ 0 := by
        left; intro hz
        have h := congrArg (fun p : (RatFunc ℝ)[X] ↦ p.natDegree) (hPF_eq f)
        have hf_irr := hF_irred f hf
        rw [natDegree_map_eq_of_injective hinj, hz,
          natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr (hdF_ne f))] at h
        obtain ⟨c, hc⟩ := natDegree_eq_zero.mp h.symm
        have hc_ne : c ≠ 0 := fun hcz ↦ hf_irr.ne_zero (by rw [← hc, hcz, map_zero])
        exact hf_irr.not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
      obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
        (PF f) (PF g) le_rfl le_rfl hdeg_pos
      have hev := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hbez
      simp only [bivEval_add, bivEval_mul, bivEval_C, h1, h2, zero_mul, add_zero] at hev
      exact hne hev.symm
    obtain ⟨f₀, hf₀, hf₀_mid⟩ := hvan (δ₁ / 2) ⟨by linarith, by linarith⟩
    refine ⟨f₀, hf₀, ?_⟩
    have hcv := hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)
    have hopen_comp1 : IsOpen (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) :=
      (bivEval_continuous (PF f₀)).comp_continuousOn (continuousOn_id.prodMk hcv)
        |>.isOpen_inter_preimage isOpen_Ioo isOpen_ne
    have hopen_comp2 :
        IsOpen (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0}) := by
      by_cases hne : (F.erase f₀).Nonempty
      · have heq' : Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0} =
            ⋂ g ∈ F.erase f₀, (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF g) l (v l) ≠ 0}) := by
          ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_iInter]
          exact ⟨fun ⟨hl, hg⟩ g hgm ↦ ⟨hl, hg g hgm⟩,
            fun h ↦ let ⟨g0, hg0⟩ := hne; ⟨(h g0 hg0).1, fun g hgm ↦ (h g hgm).2⟩⟩
        rw [heq']
        exact isOpen_biInter_finset fun g _ ↦
          (bivEval_continuous (PF g)).comp_continuousOn (continuousOn_id.prodMk hcv)
            |>.isOpen_inter_preimage isOpen_Ioo isOpen_ne
      · rw [show {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0} = Set.univ by
          ext l; simp [Finset.not_nonempty_iff_eq_empty.mp hne], Set.inter_univ]
        exact isOpen_Ioo
    have hsub : Set.Ioo 0 δ₁ ⊆
        (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) ∪
        (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0}) := fun l hl ↦ by
      by_cases h0 : bivEval (PF f₀) l (v l) = 0
      · right; refine ⟨hl, fun g hg hg0 ↦ ?_⟩
        exact hres_ne_zero_pt l hl f₀ hf₀ g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm ⟨h0, hg0⟩
      · left; exact ⟨hl, h0⟩
    have hdisj : Set.Ioo 0 δ₁ ∩
        ((Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0}) ∩
         (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0})) = ∅ := by
      ext l; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨hl, ⟨_, h1⟩, ⟨_, h2⟩⟩
      obtain ⟨g, hg, hg0⟩ := hvan l hl
      by_cases hgf : g = f₀
      · subst hgf; exact h1 hg0
      · exact h2 g (mem_erase.mpr ⟨hgf, hg⟩) hg0
    have hright : (Set.Ioo 0 δ₁ ∩
        (Set.Ioo 0 δ₁ ∩ {l | ∀ g ∈ F.erase f₀, bivEval (PF g) l (v l) ≠ 0})).Nonempty := by
      refine ⟨δ₁ / 2, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, fun g hg hg0 ↦ ?_⟩
      exact hres_ne_zero_pt (δ₁ / 2) ⟨by linarith, by linarith⟩
        f₀ hf₀ g (mem_erase.mp hg).2 (mem_erase.mp hg).1.symm ⟨hf₀_mid, hg0⟩
    have hnot_left : ¬ (Set.Ioo 0 δ₁ ∩
        (Set.Ioo 0 δ₁ ∩ {l | bivEval (PF f₀) l (v l) ≠ 0})).Nonempty := fun hleft ↦ by
      obtain ⟨l, hl, h1, h2⟩ := (isConnected_Ioo hδ₁_pos).isPreconnected
        _ _ hopen_comp1 hopen_comp2 hsub hleft hright
      have : l ∈ (∅ : Set ℝ) := hdisj ▸ ⟨hl, h1, h2⟩
      exact this
    intro l hl
    by_contra hne0
    exact hnot_left ⟨l, hl, hl, hne0⟩
  obtain ⟨f₀, hf₀, hf₀_van⟩ := hsingle
  set Q := PF f₀
  have hQ_irr : Irreducible (Q.map (algebraMap ℝ[X] (RatFunc ℝ))) := by
    rw [hPF_eq f₀]
    have hd_unit : IsUnit (C (algebraMap ℝ[X] (RatFunc ℝ) (dF f₀)) : (RatFunc ℝ)[X]) :=
      isUnit_C.mpr ((map_ne_zero_iff _ hinj).mpr (hdF_ne f₀)).isUnit
    exact (associated_unit_mul_left f₀ _ hd_unit).symm.irreducible (hF_irred f₀ hf₀)
  have hQ_deg_pos : 0 < Q.natDegree := by
    have h1 := congrArg (fun p : (RatFunc ℝ)[X] ↦ p.natDegree) (hPF_eq f₀)
    have hf_deg : 0 < f₀.natDegree := by
      by_contra h; push Not at h
      obtain ⟨c, hc⟩ := natDegree_eq_zero.mp (by omega : f₀.natDegree = 0)
      have hc_ne : c ≠ 0 := fun hcz ↦ (hF_irred f₀ hf₀).ne_zero (by rw [← hc, hcz, map_zero])
      exact (hF_irred f₀ hf₀).not_isUnit (by rw [← hc]; exact isUnit_C.mpr hc_ne.isUnit)
    rw [natDegree_map_eq_of_injective hinj,
      natDegree_C_mul ((map_ne_zero_iff _ hinj).mpr (hdF_ne f₀))] at h1
    change Q.natDegree = f₀.natDegree at h1
    omega
  -- Step 3: `bivEval (bivDy Q) l (v l) ≠ 0` and `v` is differentiable on `(0, δ₁)`.
  have hdy_ne : ∀ l ∈ Set.Ioo 0 δ₁, bivEval (bivDy Q) l (v l) ≠ 0 := fun l hl h0 ↦ by
    obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      Q Q.derivative le_rfl le_rfl (Or.inl hQ_deg_pos.ne')
    have hev := congrArg (fun R : ℝ[X][X] ↦ bivEval R l (v l)) hbez
    simp only [bivEval_add, bivEval_mul, bivEval_C, hf₀_van l hl,
      show bivEval Q.derivative l (v l) = 0 from h0, zero_mul, add_zero] at hev
    exact hne_deriv l hl f₀ hf₀ hev.symm
  have hderiv_v : ∀ l ∈ Set.Ioo 0 δ₁,
      HasDerivAt v (-bivEval (bivDx Q) l (v l) / bivEval (bivDy Q) l (v l)) l := fun l hl ↦
    hasDerivAt_of_bivEval_eq_zero Q
      ((hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)).continuousAt (isOpen_Ioo.mem_nhds hl))
      (Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hl) fun t ht ↦ hf₀_van t ht)
      (hdy_ne l hl)
  let v' : ℝ → ℝ := fun l ↦ -bivEval (bivDx Q) l (v l) / bivEval (bivDy Q) l (v l)
  let u : ℝ → ℝ := fun l ↦ l * v' l
  have hu_cont : ContinuousOn u (Set.Ioo 0 δ₁) := by
    have hcv := hcont.mono (Set.Ioo_subset_Ioo_right hδ₁_le)
    have hnum :=
      ((bivEval_continuous (bivDx Q)).comp_continuousOn (continuousOn_id.prodMk hcv)).neg
    have hden := (bivEval_continuous (bivDy Q)).comp_continuousOn (continuousOn_id.prodMk hcv)
    exact continuousOn_id.mul (hnum.div hden hdy_ne)
  -- Step 4: Eliminate `y` via Sylvester resultant to get nonzero `S` with `S(l, u l) = 0`.
  let Qu : ℝ[X][X][X] := Q.map (Polynomial.C : ℝ[X] →+* ℝ[X][X])
  let Lu : ℝ[X][X][X] :=
    C Polynomial.X * (bivDy Q).map (Polynomial.C : ℝ[X] →+* ℝ[X][X]) +
    C (C Polynomial.X) * (bivDx Q).map (Polynomial.C : ℝ[X] →+* ℝ[X][X])
  let S : ℝ[X][X] := Polynomial.resultant Qu Lu Q.natDegree Q.natDegree
  have hQu_deg : Qu.natDegree ≤ Q.natDegree := natDegree_map_le
  have hLu_deg : Lu.natDegree ≤ Q.natDegree := by
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_map_le.trans
        ((Polynomial.natDegree_derivative_le Q).trans (Nat.sub_le _ _))
    · refine (natDegree_C_mul_le _ _).trans ?_
      exact natDegree_map_le.trans (natDegree_bivDx_le Q)
  have hS_ne : S ≠ 0 := by
    intro hS0
    -- Specialize `U ↦ c` for `c = 0` and `c = 1`, obtaining `Q_K ∣ Q_K.derivative`!
    have hdvd_c : ∀ c : ℝ,
        Q.map (algebraMap ℝ[X] (RatFunc ℝ)) ∣
          C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) *
            (Q.map (algebraMap ℝ[X] (RatFunc ℝ))).derivative +
          C (algebraMap ℝ[X] (RatFunc ℝ) X) *
            (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ)) := fun c ↦ by
      let evc : ℝ[X][X] →+* RatFunc ℝ :=
        (algebraMap ℝ[X] (RatFunc ℝ)).comp (Polynomial.evalRingHom (C c))
      have hres_ev := Polynomial.resultant_map_map Qu Lu Q.natDegree Q.natDegree evc
      have hmap_zero : evc S = 0 := by rw [hS0, map_zero]
      have hQ_map : Qu.map evc = Q.map (algebraMap ℝ[X] (RatFunc ℝ)) := by
        ext i; simp [Qu, evc]
      have hL_map : Lu.map evc =
          C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) *
            (Q.map (algebraMap ℝ[X] (RatFunc ℝ))).derivative +
          C (algebraMap ℝ[X] (RatFunc ℝ) X) *
            (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ)) := by
        simp only [Lu, bivDy, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_map, derivative_map]
        have hcomp : evc.comp (Polynomial.C : ℝ[X] →+* ℝ[X][X]) = algebraMap ℝ[X] (RatFunc ℝ) :=
          RingHom.ext fun p ↦ by simp [evc]
        rw [hcomp]
        congr 1
        · simp [evc]
        · simp [evc]
      rw [hQ_map, hL_map] at hres_ev
      change Polynomial.resultant _ _ Q.natDegree Q.natDegree = evc S at hres_ev
      rw [hmap_zero] at hres_ev
      set QK := Q.map (algebraMap ℝ[X] (RatFunc ℝ))
      set LK := C (algebraMap ℝ[X] (RatFunc ℝ) (C c)) * QK.derivative +
        C (algebraMap ℝ[X] (RatFunc ℝ) X) * (bivDx Q).map (algebraMap ℝ[X] (RatFunc ℝ))
      have hQK_deg : QK.natDegree = Q.natDegree := natDegree_map_eq_of_injective hinj Q
      have hLK_deg : LK.natDegree ≤ Q.natDegree := by
        refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
        · exact (natDegree_C_mul_le _ _).trans
            ((Polynomial.natDegree_derivative_le QK).trans
              ((Nat.sub_le _ _).trans hQK_deg.le))
        · exact (natDegree_C_mul_le _ _).trans (natDegree_map_le.trans (natDegree_bivDx_le Q))
      have hpad := Polynomial.resultant_add_right_deg QK LK Q.natDegree LK.natDegree
        (Q.natDegree - LK.natDegree) le_rfl
      rw [Nat.add_sub_cancel' hLK_deg] at hpad
      rw [hres_ev] at hpad
      have hQK_ne : QK ≠ 0 := hQ_irr.ne_zero
      have hres_nat : Polynomial.resultant QK LK = 0 := by
        rw [show Polynomial.resultant QK LK = Polynomial.resultant QK LK Q.natDegree LK.natDegree by
          rw [← hQK_deg]]
        exact (mul_eq_zero.mp hpad.symm).resolve_left
          (pow_ne_zero _ (by
            rw [← hQK_deg, coeff_natDegree]; exact leadingCoeff_ne_zero.mpr hQK_ne))
      exact (dvd_or_isCoprime QK LK hQ_irr).resolve_right
        (resultant_eq_zero_iff.mp hres_nat).2
    have h0 := hdvd_c 0
    have h1 := hdvd_c 1
    have hsub := dvd_sub h1 h0
    simp only [map_zero, map_one, zero_mul, one_mul, zero_add, add_sub_cancel_right] at hsub
    set QK := Q.map (algebraMap ℝ[X] (RatFunc ℝ))
    have hQK_deg_pos : 0 < QK.natDegree := by
      rwa [natDegree_map_eq_of_injective hinj]
    have hder_ne : QK.derivative ≠ 0 := by
      intro hd
      have hlead : QK.derivative.coeff (QK.natDegree - 1) =
          (QK.natDegree : RatFunc ℝ) * QK.leadingCoeff := by
        rw [coeff_derivative, Nat.sub_add_cancel hQK_deg_pos, coeff_natDegree,
          Nat.cast_sub hQK_deg_pos, Nat.cast_one, sub_add_cancel]
        ring
      rw [hd, coeff_zero] at hlead
      exact hQ_irr.ne_zero (leadingCoeff_eq_zero.mp
        ((mul_eq_zero.mp hlead.symm).resolve_left (Nat.cast_ne_zero.mpr hQK_deg_pos.ne')))
    have hle := Polynomial.natDegree_le_of_dvd hsub hder_ne
    have hlt := Polynomial.natDegree_derivative_lt hQK_deg_pos.ne'
    omega
  have hS_van : ∀ l ∈ Set.Ioo 0 δ₁, bivEval S l (u l) = 0 := fun l hl ↦ by
    obtain ⟨A, B, _, _, hbez⟩ := Polynomial.exists_mul_add_mul_eq_C_resultant
      Qu Lu hQu_deg hLu_deg (Or.inl hQ_deg_pos.ne')
    let evlu : ℝ[X][X] →+* ℝ :=
      (Polynomial.evalRingHom (u l)).comp (Polynomial.mapRingHom (Polynomial.evalRingHom l))
    have hmap_evlu : ∀ R : ℝ[X][X],
        ((R.map (Polynomial.C : ℝ[X] →+* ℝ[X][X])).map evlu).eval (v l) = bivEval R l (v l) :=
      fun R ↦ by
        unfold bivEval; congr 1
        rw [Polynomial.map_map]
        have hcomp : evlu.comp (Polynomial.C : ℝ[X] →+* ℝ[X][X]) = Polynomial.evalRingHom l :=
          RingHom.ext fun p ↦ by simp [evlu]
        rw [hcomp]
    have hev_Q : (Qu.map evlu).eval (v l) = 0 := by
      rw [hmap_evlu Q]; exact hf₀_van l hl
    have hev_L : (Lu.map evlu).eval (v l) = 0 := by
      have : (Lu.map evlu).eval (v l) =
          u l * bivEval (bivDy Q) l (v l) + l * bivEval (bivDx Q) l (v l) := by
        simp only [Lu, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
          eval_add, eval_mul, eval_C, hmap_evlu]
        simp [evlu]
      rw [this]
      dsimp [u, v']
      have hd := hdy_ne l hl
      field_simp [hd]; ring
    have hres_ev := congrArg (fun R : ℝ[X][X][X] ↦ (R.map evlu).eval (v l)) hbez
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C,
      eval_add, eval_mul, eval_C, hev_Q, hev_L, zero_mul, add_zero] at hres_ev
    exact hres_ev.symm
  -- Step 5: Strip powers of `X` from `S`, prove `u l → 0`, then extract `1/j` rate!
  obtain ⟨mS, S₁, hS₁_ne, hS₁0_ne, hSS₁⟩ := biv_strip_X S hS_ne
  have hS₁_van : ∀ l ∈ Set.Ioo 0 δ₁, bivEval S₁ l (u l) = 0 := fun l hl ↦ by
    have h := hS_van l hl
    rw [hSS₁, bivEval_mul, bivEval_C, eval_pow, eval_X] at h
    exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero mS hl.1.ne')
  set S₀ : ℝ[X] := S₁.map (Polynomial.evalRingHom 0)
  -- `u l → 0` as `l → 0⁺` (otherwise `|u| ≥ r` gives logarithmic blowup contradicting `|v| ≤ M`).
  have hu_tendsto : Tendsto u (𝓝[>] 0) (𝓝 0) := by
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    -- Pick `r ∈ (0, ε)` that is not a root of `S₀(Y)` or `S₀(-Y)`.
    let bad := (S₀.roots.toFinset ∪ (S₀.comp (-X)).roots.toFinset)
    have hpick : ∃ r : ℝ, 0 < r ∧ r < ε ∧ S₀.eval r ≠ 0 ∧ S₀.eval (-r) ≠ 0 := by
      let inf_set : Set ℝ := Set.Ioo 0 ε \ (bad : Set ℝ)
      have hne : inf_set.Nonempty := by
        have hinf : (Set.Ioo (0 : ℝ) ε).Infinite := Set.Ioo_infinite hε
        exact (hinf.sdiff bad.finite_toSet).nonempty
      obtain ⟨r, ⟨hr0, hrε⟩, hnb⟩ := hne
      have hr1 : S₀.eval r ≠ 0 := fun h0 ↦ hnb (by
        simp [bad, hS₁0_ne, h0])
      have hr2 : S₀.eval (-r) ≠ 0 := fun h0 ↦ hnb (by
        simp only [bad, Finset.mem_coe, Finset.mem_union, Multiset.mem_toFinset]
        right
        refine (mem_roots ?_).mpr (by simpa [eval_comp] using h0)
        intro hcomp; apply hS₁0_ne
        have := congrArg (fun p : ℝ[X] ↦ p.comp (-X)) hcomp
        simpa [comp_assoc] using this)
      exact ⟨r, hr0, hrε, hr1, hr2⟩
    obtain ⟨r, hr_pos, hr_lt, hSr_ne, hSnr_ne⟩ := hpick
    have hcr : Tendsto (fun l ↦ bivEval S₁ l r) (𝓝 0) (𝓝 (S₀.eval r)) :=
      ((bivEval_continuous S₁).comp (continuous_id.prodMk continuous_const)).tendsto 0
    have hcnr : Tendsto (fun l ↦ bivEval S₁ l (-r)) (𝓝 0) (𝓝 (S₀.eval (-r))) :=
      ((bivEval_continuous S₁).comp (continuous_id.prodMk continuous_const)).tendsto 0
    have hev_ne : ∀ᶠ l in 𝓝 0, bivEval S₁ l r ≠ 0 ∧ bivEval S₁ l (-r) ≠ 0 :=
      (hcr.eventually (isOpen_ne.mem_nhds hSr_ne)).and
        (hcnr.eventually (isOpen_ne.mem_nhds hSnr_ne))
    obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.eventually_nhds_iff.mp hev_ne
    set δr := min δ₁ δ₂
    have hδr_pos : 0 < δr := lt_min hδ₁_pos hδ₂_pos
    have hu_ne : ∀ l ∈ Set.Ioo 0 δr, u l ≠ r ∧ u l ≠ -r := fun l hl ↦ by
      have hd : dist l 0 < δ₂ := by
        simpa [Real.dist_eq, abs_of_pos hl.1] using hl.2.trans_le (min_le_right _ _)
      obtain ⟨h1, h2⟩ := hδ₂ hd
      have hz := hS₁_van l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩
      exact ⟨fun h ↦ h1 (by rwa [← h]), fun h ↦ h2 (by rwa [← h])⟩
    -- Logarithmic contradiction rules out `u > r` and `u < -r` on `(0, δr)`.
    have hlog_contra : ∀ (s : ℝ), s = 1 ∨ s = -1 →
        (∀ l ∈ Set.Ioo 0 δr, r < s * u l) → False := fun s hs hgt ↦ by
      set b := δr / 2
      have hb_pos : 0 < b := by positivity
      have hb_lt : b < δr := by dsimp [b]; linarith
      set a := b * Real.exp (-(2 * M + 1) / r)
      have ha_pos : 0 < a := by positivity
      have ha_lt_b : a < b := by
        have hM_nn : 0 ≤ M :=
          (abs_nonneg _).trans (hbd (δ₀ / 2) ⟨by linarith, by linarith⟩)
        have hlt1 : Real.exp (-(2 * M + 1) / r) < 1 := by
          rw [Real.exp_lt_one_iff]
          exact div_neg_of_neg_of_pos (by linarith) hr_pos
        dsimp [a]; nlinarith
      let g : ℝ → ℝ := fun l ↦ s * v l - r * Real.log l
      have hg_d : ∀ l ∈ Set.Icc a b, HasDerivAt g (s * v' l - r / l) l := fun l hl ↦ by
        have hl_ioo : l ∈ Set.Ioo 0 δ₁ :=
          ⟨lt_of_lt_of_le ha_pos hl.1, (hl.2.trans_lt hb_lt).trans_le (min_le_left _ _)⟩
        exact ((hderiv_v l hl_ioo).const_mul s).sub ((Real.hasDerivAt_log hl_ioo.1.ne').const_mul r)
          |>.congr_deriv (by ring)
      have hg_nn : ∀ l ∈ Set.Icc a b, 0 ≤ s * v' l - r / l := fun l hl ↦ by
        have hl_pos : 0 < l := lt_of_lt_of_le ha_pos hl.1
        have h := hgt l ⟨hl_pos, hl.2.trans_lt hb_lt⟩
        have heq_u : s * u l = l * (s * v' l) := by dsimp [u]; ring
        rw [heq_u] at h
        have hlt : r / l < s * v' l := (div_lt_iff₀ hl_pos).mpr (by linarith)
        linarith
      have hmono : g a ≤ g b :=
        monotoneOn_of_deriv_nonneg (convex_Icc a b)
          (fun l hl ↦ (hg_d l hl).continuousAt.continuousWithinAt)
          (fun l hl ↦ (hg_d l (interior_subset hl)).differentiableAt.differentiableWithinAt)
          (fun l hl ↦ by
            rw [(hg_d l (interior_subset hl)).deriv]
            exact hg_nn l (interior_subset hl))
          ⟨le_rfl, ha_lt_b.le⟩ ⟨ha_lt_b.le, le_rfl⟩ ha_lt_b.le
      have hva := abs_le.mp (hbd a ⟨ha_pos, (ha_lt_b.trans hb_lt).trans_le
        ((min_le_left _ _).trans hδ₁_le)⟩)
      have hvb := abs_le.mp (hbd b ⟨hb_pos, hb_lt.trans_le ((min_le_left _ _).trans hδ₁_le)⟩)
      have hsv : s * v b - s * v a ≤ 2 * M := by
        rcases hs with rfl | rfl <;> linarith
      have hlog : r * (Real.log b - Real.log a) = 2 * M + 1 := by
        have : Real.log a = Real.log b + (-(2 * M + 1) / r) := by
          dsimp [a]; rw [Real.log_mul hb_pos.ne' (Real.exp_pos _).ne', Real.log_exp]
        rw [this]; field_simp [hr_pos.ne']; ring
      dsimp [g] at hmono; linarith
    have hu_abs_lt : ∀ l ∈ Set.Ioo 0 δr, |u l| < r := fun l hl ↦ by
      have hconn : IsPreconnected (u '' Set.Ioo 0 δr) :=
        (isConnected_Ioo hδr_pos).isPreconnected.image u
          (hu_cont.mono (Set.Ioo_subset_Ioo_right (min_le_left _ _)))
      by_contra hnot
      push Not at hnot
      have hl_gt : r < u l ∨ u l < -r := by
        have hne := hu_ne l hl
        rcases le_or_gt r (u l) with h | h
        · left; exact lt_of_le_of_ne h hne.1.symm
        · right
          have : u l ≤ -r := by
            by_contra hn; push Not at hn; exact absurd (abs_lt.mpr ⟨hn, h⟩) (not_lt.mpr hnot)
          exact lt_of_le_of_ne this hne.2
      rcases hl_gt with hpos | hneg
      · refine hlog_contra 1 (Or.inl rfl) fun x hx ↦ ?_
        have hnot_neg : ¬ (u x < r) := fun hxr ↦ by
          have hr_mem : r ∈ u '' Set.Ioo 0 δr :=
            hconn.Icc_subset ⟨x, hx, rfl⟩ ⟨l, hl, rfl⟩ ⟨hxr.le, hpos.le⟩
          obtain ⟨z, hz, hzr⟩ := hr_mem
          exact (hu_ne z hz).1 hzr
        have hge : r ≤ u x := le_of_not_gt hnot_neg
        simpa using lt_of_le_of_ne hge (hu_ne x hx).1.symm
      · refine hlog_contra (-1) (Or.inr rfl) fun x hx ↦ ?_
        have hnot_pos : ¬ (-r < u x) := fun hxr ↦ by
          have hr_mem : -r ∈ u '' Set.Ioo 0 δr :=
            hconn.Icc_subset ⟨l, hl, rfl⟩ ⟨x, hx, rfl⟩ ⟨hneg.le, hxr.le⟩
          obtain ⟨z, hz, hzr⟩ := hr_mem
          exact (hu_ne z hz).2 hzr
        have hle : u x ≤ -r := le_of_not_gt hnot_pos
        have hlt := lt_of_le_of_ne hle (hu_ne x hx).2
        linarith
    refine ⟨δr, hδr_pos, fun l hl hdist ↦ ?_⟩
    have hl_pos : 0 < l := hl
    have hl_lt : l < δr := by
      rw [Real.dist_eq, sub_zero, abs_of_pos hl_pos] at hdist; exact hdist
    rw [Real.dist_eq, sub_zero]
    exact (hu_abs_lt l ⟨hl_pos, hl_lt⟩).trans hr_lt
  -- Step 6: Extract smallest `j ≥ 1` with `S₀.coeff j ≠ 0` to get `|u l| ≤ C₁ * l ^ (1 / j)`!
  have hS0_0 : S₀.eval 0 = 0 := by
    have hlim : Tendsto (fun l ↦ bivEval S₁ l (u l)) (𝓝[>] 0) (𝓝 (S₀.eval 0)) := by
      have ht : Tendsto (fun l ↦ (l, u l)) (𝓝[>] 0) (𝓝 (0, 0)) :=
        (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu_tendsto
      exact ((bivEval_continuous S₁).tendsto (0, 0)).comp ht
    have hzero : Tendsto (fun l ↦ bivEval S₁ l (u l)) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT hδ₁_pos) fun l hl ↦
        (hS₁_van l hl).symm)
    exact tendsto_nhds_unique hlim hzero
  have hS0_supp : S₀.support.Nonempty :=
    Finset.nonempty_iff_ne_empty.mpr (Polynomial.support_eq_empty.not.mpr hS₁0_ne)
  let j : ℕ := S₀.support.min' hS0_supp
  have hj_mem : j ∈ S₀.support := Finset.min'_mem _ _
  have hj_ne : S₀.coeff j ≠ 0 := mem_support_iff.mp hj_mem
  have hj_min : ∀ k < j, S₀.coeff k = 0 := fun k hk ↦ by
    by_contra hne
    exact not_lt_of_ge (Finset.min'_le _ _ (mem_support_iff.mpr hne)) hk
  have hj_pos : 1 ≤ j := by
    by_contra h
    have hj0 : j = 0 := by omega
    rw [hj0] at hj_ne
    rw [coeff_zero_eq_eval_zero] at hj_ne
    exact hj_ne hS0_0
  -- Split `S₁(l, u) = ∑_{k < j} s_k(l) u^k + u^j * R(l, u)` where `R(0, 0) = S₀.coeff j ≠ 0`.
  let lowSum : ℝ[X][X] := ∑ k ∈ range j, monomial k (S₁.coeff k)
  let hiPoly : ℝ[X][X] :=
    ∑ k ∈ S₁.support.filter (fun k ↦ j ≤ k), monomial (k - j) (S₁.coeff k)
  have hsplit : S₁ = lowSum + X ^ j * hiPoly := by
    ext k
    rw [coeff_add, finsetSum_coeff, coeff_X_pow_mul']
    by_cases hk : k < j
    · rw [ite_eq_right (by omega), add_zero]
      rw [Finset.sum_eq_single k]
      · simp
      · intro i _ hik; simp [coeff_monomial, hik]
      · intro h; exact absurd (mem_range.mpr hk) h
    · push Not at hk
      rw [ite_eq_left hk]
      have hlow0 : ∑ i ∈ range j, (monomial i (S₁.coeff i)).coeff k = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          simp [coeff_monomial, show i ≠ k by have := mem_range.mp hi; omega]
      rw [hlow0, zero_add]
      dsimp [hiPoly]; rw [finsetSum_coeff]
      by_cases hks : k ∈ S₁.support
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i hi hik
          have hi_ge : j ≤ i := (mem_filter.mp hi).2
          simp [coeff_monomial, show i - j ≠ k - j by omega]
        · intro h; exact absurd (mem_filter.mpr ⟨hks, hk⟩) h
      · rw [notMem_support_iff.mp hks]
        have hsum0 : ∑ i ∈ S₁.support.filter (fun k ↦ j ≤ k),
            (monomial (i - j) (S₁.coeff i)).coeff (k - j) = 0 :=
          Finset.sum_eq_zero fun i hi ↦ by
            have hi_ge : j ≤ i := (mem_filter.mp hi).2
            have hik : i ≠ k := fun h ↦ hks (h ▸ (mem_filter.mp hi).1)
            rw [coeff_monomial, ite_eq_right (show i - j ≠ k - j by omega)]
        rw [hsum0]
  have hhi0 : bivEval hiPoly 0 0 = S₀.coeff j := by
    unfold bivEval
    dsimp [hiPoly]
    rw [Polynomial.map_sum, eval_finsetSum]
    have hjm : j ∈ S₁.support.filter (fun k ↦ j ≤ k) := by
      refine mem_filter.mpr ⟨?_, le_rfl⟩
      rw [mem_support_iff]
      intro h; apply hj_ne
      simp [S₀, coeff_map, h]
    rw [Finset.sum_eq_single j]
    · simp [S₀, coeff_map]
    · intro i hi hij
      have hi_ge : j ≤ i := (mem_filter.mp hi).2
      have hpos : i - j ≠ 0 := by omega
      simp [Polynomial.map_monomial, eval_monomial, zero_pow hpos]
    · intro h; exact absurd hjm h
  -- For each `k < j`, `S₁.coeff k` vanishes at `0`, so `S₁.coeff k = X * t_k`.
  have hlow_dvd : ∀ k : ℕ, ∃ t : ℝ[X], k < j → S₁.coeff k = X * t := fun k ↦ by
    by_cases hk : k < j
    · have h0 : (S₁.coeff k).eval 0 = 0 := by
        have := hj_min k hk
        simpa [S₀, coeff_map] using this
      have hd : (X : ℝ[X]) ∣ S₁.coeff k :=
        Polynomial.X_dvd_iff.mpr (by rw [Polynomial.coeff_zero_eq_eval_zero]; exact h0)
      obtain ⟨t, ht⟩ := hd
      exact ⟨t, fun _ ↦ ht⟩
    · exact ⟨0, fun h ↦ absurd h hk⟩
  choose tk htk using hlow_dvd
  have hlow_bd : ∃ L₀ : ℝ, 0 ≤ L₀ ∧ ∀ l ∈ Set.Ioo 0 (min δ₁ 1),
      |u l| ≤ 1 → |bivEval lowSum l (u l)| ≤ L₀ * l := by
    have htk_bd : ∀ k : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ l ∈ Set.Icc (0 : ℝ) 1, |(tk k).eval l| ≤ B :=
      fun k ↦ by
        obtain ⟨x, _, hx⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMaxOn
          ⟨0, Set.left_mem_Icc.mpr zero_le_one⟩
          ((tk k).continuous_eval₂ (RingHom.id ℝ)).abs.continuousOn
        exact ⟨|(tk k).eval x|, abs_nonneg _, fun l hl ↦ hx hl⟩
    choose Bk hBk_nn hBk using htk_bd
    refine ⟨∑ k ∈ range j, Bk k, sum_nonneg fun k _ ↦ hBk_nn k, fun l hl hu1 ↦ ?_⟩
    unfold bivEval
    dsimp [lowSum]
    rw [Polynomial.map_sum, eval_finsetSum]
    calc |∑ k ∈ range j, ((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l)|
        ≤ ∑ k ∈ range j,
            |((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l)| :=
          abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range j, Bk k * l := by
          refine sum_le_sum fun k hk ↦ ?_
          have hkj : k < j := mem_range.mp hk
          have htk' : S₁.coeff k = X * tk k := htk k hkj
          have hterm : ((monomial k (S₁.coeff k)).map (Polynomial.evalRingHom l)).eval (u l) =
              l * (tk k).eval l * (u l) ^ k := by
            rw [htk']; simp [Polynomial.map_monomial, eval_monomial]
          rw [hterm, abs_mul, abs_mul, abs_of_pos hl.1, abs_pow]
          have hBk_l : |(tk k).eval l| ≤ Bk k :=
            hBk k l ⟨hl.1.le, (hl.2.trans_le (min_le_right _ _)).le⟩
          have hBk_k_nn : 0 ≤ Bk k := hBk_nn k
          calc l * |(tk k).eval l| * |u l| ^ k
              ≤ l * Bk k * 1 := mul_le_mul
                (mul_le_mul_of_nonneg_left hBk_l hl.1.le)
                (pow_le_one₀ (abs_nonneg _) hu1) (pow_nonneg (abs_nonneg _) _)
                (mul_nonneg hl.1.le hBk_k_nn)
            _ = Bk k * l := by ring
      _ = (∑ k ∈ range j, Bk k) * l := by rw [sum_mul]
  obtain ⟨L₀, hL₀_nn, hlow_le⟩ := hlow_bd
  -- Shrink `δ₂ ∈ (0, min δ₁ 1)` so `|u l| ≤ 1` and `|bivEval hiPoly l (u l)| ≥ |S₀.coeff j| / 2`.
  have hhi_tend : Tendsto (fun l ↦ |bivEval hiPoly l (u l)|) (𝓝[>] 0) (𝓝 |S₀.coeff j|) := by
    have ht : Tendsto (fun l ↦ (l, u l)) (𝓝[>] 0) (𝓝 (0, 0)) :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).prodMk_nhds hu_tendsto
    rw [← hhi0]
    exact (((bivEval_continuous hiPoly).tendsto (0, 0)).comp ht).abs
  have hcj_pos : 0 < |S₀.coeff j| := abs_pos.mpr hj_ne
  have hev_final : ∀ᶠ l in 𝓝[>] 0,
      |u l| ≤ 1 ∧ |S₀.coeff j| / 2 ≤ |bivEval hiPoly l (u l)| :=
    (hu_tendsto.eventually (Metric.ball_mem_nhds 0 zero_lt_one) |>.mono fun l hl ↦ by
      change dist (u l) 0 < 1 at hl
      rw [Real.dist_eq, sub_zero] at hl; exact hl.le).and
    (hhi_tend.eventually (Ici_mem_nhds (by linarith : |S₀.coeff j| / 2 < |S₀.coeff j|)))
  obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.mem_nhdsWithin_iff.mp hev_final
  set δ := min (min δ₁ 1) δ₂
  have hδ_pos : 0 < δ := lt_min (lt_min hδ₁_pos zero_lt_one) hδ₂_pos
  have hδ_le_δ₁ : δ ≤ δ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_le_δ₀ : δ ≤ δ₀ := hδ_le_δ₁.trans hδ₁_le
  set C₁ : ℝ := (2 * L₀ / |S₀.coeff j|) ^ (1 / (j : ℝ))
  have hC₁_nn : 0 ≤ C₁ := Real.rpow_nonneg (by positivity) _
  have hv'_bd : ∀ l ∈ Set.Ioo 0 δ, |v' l| ≤ C₁ * l ^ (1 / (j : ℝ) - 1) := fun l hl ↦ by
    have hl_mem : l ∈ Metric.ball (0 : ℝ) δ₂ ∩ Set.Ioi 0 :=
      ⟨by simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos hl.1] using
        hl.2.trans_le (min_le_right _ _), hl.1⟩
    obtain ⟨hu1, hhi_lb⟩ := hδ₂ hl_mem
    have hzero := hS₁_van l ⟨hl.1, hl.2.trans_le hδ_le_δ₁⟩
    rw [hsplit, bivEval_add, bivEval_mul, bivEval_pow, bivEval_X] at hzero
    have hpow_eq : (u l) ^ j * bivEval hiPoly l (u l) = -bivEval lowSum l (u l) := by linarith
    have habs : |u l| ^ j * (|S₀.coeff j| / 2) ≤ L₀ * l := by
      calc |u l| ^ j * (|S₀.coeff j| / 2)
          ≤ |u l| ^ j * |bivEval hiPoly l (u l)| :=
            mul_le_mul_of_nonneg_left hhi_lb (by positivity)
        _ = |(u l) ^ j * bivEval hiPoly l (u l)| := by rw [← abs_pow, ← abs_mul]
        _ = |bivEval lowSum l (u l)| := by rw [hpow_eq, abs_neg]
        _ ≤ L₀ * l := hlow_le l ⟨hl.1, hl.2.trans_le (min_le_left _ _)⟩ hu1
    have hj_rpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
    have hpow_le : |u l| ^ j ≤ (2 * L₀ / |S₀.coeff j|) * l := by
      have : (2 * L₀ / |S₀.coeff j|) * l = (L₀ * l) / (|S₀.coeff j| / 2) := by
        field_simp [hcj_pos.ne']
      rw [this]
      exact (le_div_iff₀ (by positivity)).mpr habs
    have hu_le : |u l| ≤ C₁ * l ^ (1 / (j : ℝ)) := by
      have h1 : (|u l| ^ j) ^ (1 / (j : ℝ)) = |u l| := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
          mul_one_div_cancel hj_rpos.ne', Real.rpow_one]
      rw [← h1]
      calc (|u l| ^ j) ^ (1 / (j : ℝ))
          ≤ ((2 * L₀ / |S₀.coeff j|) * l) ^ (1 / (j : ℝ)) :=
            Real.rpow_le_rpow (by positivity) hpow_le (by positivity)
        _ = C₁ * l ^ (1 / (j : ℝ)) := by
            rw [Real.mul_rpow (by positivity) hl.1.le]
    have hlv : |u l| = l * |v' l| := by
      dsimp [u]; rw [abs_mul, abs_of_pos hl.1]
    rw [hlv] at hu_le
    calc |v' l| = |l * v' l| / l := by rw [abs_mul, abs_of_pos hl.1]; field_simp [hl.1.ne']
      _ = (l * |v' l|) / l := by rw [abs_mul, abs_of_pos hl.1]
      _ ≤ (C₁ * l ^ (1 / (j : ℝ))) / l := div_le_div_of_nonneg_right hu_le hl.1.le
      _ = C₁ * l ^ (1 / (j : ℝ) - 1) := by
          rw [mul_div_assoc, ← Real.rpow_sub_one hl.1.ne']
  -- Step 7: Integrate `|v' l| ≤ C₁ * l^(1/j - 1)` by monotonicity to get `1/j`-Puiseux Hölder.
  set C : ℝ := C₁ * (j : ℝ)
  have hC_nn : 0 ≤ C := mul_nonneg hC₁_nn (Nat.cast_nonneg j)
  have hj_rpos : (0 : ℝ) < j := Nat.cast_pos.mpr (by omega)
  have hholder_ord : ∀ l μ : ℝ, 0 < l → l ≤ μ → μ < δ →
      |v μ - v l| ≤ C * (μ ^ (1 / (j : ℝ)) - l ^ (1 / (j : ℝ))) := fun l μ hl0 hle hμδ ↦ by
    have hpow_d : ∀ x : ℝ, 0 < x →
        HasDerivAt (fun x ↦ C * x ^ (1 / (j : ℝ))) (C₁ * x ^ (1 / (j : ℝ) - 1)) x := fun x hx ↦ by
      have h := (Real.hasDerivAt_rpow_const (p := 1 / (j : ℝ)) (Or.inl hx.ne')).const_mul C
      refine h.congr_deriv ?_
      dsimp [C]; field_simp [hj_rpos.ne']
    have hanti : AntitoneOn (fun x ↦ v x - C * x ^ (1 / (j : ℝ))) (Set.Icc l μ) :=
      antitoneOn_of_deriv_nonpos (convex_Icc l μ)
        (fun x hx ↦ ((hderiv_v x ⟨lt_of_lt_of_le hl0 hx.1,
          (hx.2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).sub
          (hpow_d x (lt_of_lt_of_le hl0 hx.1))).continuousAt.continuousWithinAt)
        (fun x hx ↦
          ((hderiv_v x ⟨lt_of_lt_of_le hl0 (interior_subset hx).1,
            ((interior_subset hx).2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).sub
            (hpow_d x (lt_of_lt_of_le hl0 (interior_subset hx).1))).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ by
          have hx_ioo : x ∈ Set.Ioo 0 δ :=
            ⟨lt_of_lt_of_le hl0 (interior_subset hx).1, (interior_subset hx).2.trans_lt hμδ⟩
          have hd : HasDerivAt (fun t ↦ v t - C * t ^ (1 / (j : ℝ)))
              (v' x - C₁ * x ^ (1 / (j : ℝ) - 1)) x :=
            (hderiv_v x ⟨hx_ioo.1, hx_ioo.2.trans_le hδ_le_δ₁⟩).sub (hpow_d x hx_ioo.1)
          rw [hd.deriv]
          have := (abs_le.mp (hv'_bd x hx_ioo)).2
          linarith)
    have hmono : MonotoneOn (fun x ↦ v x + C * x ^ (1 / (j : ℝ))) (Set.Icc l μ) :=
      monotoneOn_of_deriv_nonneg (convex_Icc l μ)
        (fun x hx ↦ ((hderiv_v x ⟨lt_of_lt_of_le hl0 hx.1,
          (hx.2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).add
          (hpow_d x (lt_of_lt_of_le hl0 hx.1))).continuousAt.continuousWithinAt)
        (fun x hx ↦
          ((hderiv_v x ⟨lt_of_lt_of_le hl0 (interior_subset hx).1,
            ((interior_subset hx).2.trans_lt hμδ).trans_le hδ_le_δ₁⟩).add
            (hpow_d x (lt_of_lt_of_le hl0 (interior_subset hx).1))).differentiableAt
            |>.differentiableWithinAt)
        (fun x hx ↦ by
          have hx_ioo : x ∈ Set.Ioo 0 δ :=
            ⟨lt_of_lt_of_le hl0 (interior_subset hx).1, (interior_subset hx).2.trans_lt hμδ⟩
          have hd : HasDerivAt (fun t ↦ v t + C * t ^ (1 / (j : ℝ)))
              (v' x + C₁ * x ^ (1 / (j : ℝ) - 1)) x :=
            (hderiv_v x ⟨hx_ioo.1, hx_ioo.2.trans_le hδ_le_δ₁⟩).add (hpow_d x hx_ioo.1)
          rw [hd.deriv]
          have := (abs_le.mp (hv'_bd x hx_ioo)).1
          linarith)
    have h1 := hanti ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    have h2 := hmono ⟨le_rfl, hle⟩ ⟨hle, le_rfl⟩ hle
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hholder : ∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
      |v l - v μ| ≤ C * |l ^ (1 / (j : ℝ)) - μ ^ (1 / (j : ℝ))| := fun l hl μ hμ ↦ by
    rcases le_total l μ with hle | hle
    · rw [abs_sub_comm (v l), abs_sub_comm (l ^ (1 / (j : ℝ))),
        abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hl.1.le hle (by positivity)))]
      exact hholder_ord l μ hl.1 hle hμ.2
    · rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hμ.1.le hle (by positivity)))]
      exact hholder_ord μ l hμ.1 hle hl.2
  have htv : ∀ (n : ℕ) (t : ℕ → ℝ), (∀ k ≤ n, t k ∈ Set.Ioo 0 δ) →
      (∀ k < n, t k ≤ t (k + 1)) →
      ∑ k ∈ range n, |v (t (k + 1)) - v (t k)| ≤ C * δ ^ (1 / (j : ℝ)) :=
    fun n t ht hmono ↦ by
      calc ∑ k ∈ range n, |v (t (k + 1)) - v (t k)|
          ≤ ∑ k ∈ range n, C * ((t (k + 1)) ^ (1 / (j : ℝ)) - (t k) ^ (1 / (j : ℝ))) :=
            sum_le_sum fun k hk ↦
              hholder_ord (t k) (t (k + 1)) (ht k (mem_range.mp hk).le).1
                (hmono k (mem_range.mp hk)) (ht (k + 1) (mem_range.mp hk)).2
        _ = C * ((t n) ^ (1 / (j : ℝ)) - (t 0) ^ (1 / (j : ℝ))) := by
            rw [← mul_sum, Finset.sum_range_sub (fun k ↦ (t k) ^ (1 / (j : ℝ))) n]
        _ ≤ C * δ ^ (1 / (j : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ hC_nn
            have h1 : (t n) ^ (1 / (j : ℝ)) ≤ δ ^ (1 / (j : ℝ)) :=
              Real.rpow_le_rpow (ht n le_rfl).1.le (ht n le_rfl).2.le (by positivity)
            have h2 : 0 ≤ (t 0) ^ (1 / (j : ℝ)) := Real.rpow_nonneg (ht 0 (Nat.zero_le n)).1.le _
            linarith
  obtain ⟨vStar, hvStar⟩ := real_algebraic_branch_tendsto hP hδ₀ hcont hbd heq
  exact ⟨vStar, j, C, δ, hj_pos, hC_nn, hδ_pos, hδ_le_δ₀, hvStar, hholder, htv⟩

/-! ### Part 2: End-to-end Mertens–Neyman (1981) uniform value for algebraic stochastic games -/

/-- **Mertens–Neyman (1981) Uniform Value Existence for Algebraic Stochastic Games**
(zero `hshap`, zero `hvar`, zero `hpuiseux`, zero `h1`/`h2`/`hlo_le_hi`!):
if the Shapley discounted value `discVal G · s` of a finite zero-sum stochastic game `G`
satisfies any nonzero polynomial equation `P_s(l, discVal G l s) = 0` on `(0, δ₀)` (which holds
for all finite stochastic games by Tarski–Seidenberg / Bewley–Kohlberg 1976), then:
1. `discVal G` converges as `l → 0⁺` to `vStar : S → ℝ`,
2. `discVal G` satisfies a uniform `1/K`-Puiseux Hölder bound (and hence finite TV) near `0⁺`, and
3. the exact two-sided uniform value `vStar` exists on the actual finite game tree against ALL
   arbitrary history-dependent opponent strategies! -/
@[main_result, cite mertensneyman1981
  "Main theorem (Algebraic uniform value)" (relation := adapted)]
theorem mertens_neyman_uniform_value_of_algebraic
    {S A B : Type*} [Fintype S] [Fintype A] [Fintype B] [Nonempty S] [Nonempty A] [Nonempty B]
    (G : StochGame S A B) {δ₀ : ℝ} (hδ₀ : 0 < δ₀) (hδ₀1 : δ₀ ≤ 1)
    (halg : ∀ s : S, ∃ P : ℝ[X][X], P ≠ 0 ∧
      ∀ l ∈ Set.Ioo 0 δ₀, bivEval P l (discVal G l s) = 0) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N₁ : ℕ,
        ∀ n ≥ N₁, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat S A B B, ∃ N₂ : ℕ,
        ∀ n ≥ N₂, ∀ σ : HistStrat S A B A, ∀ s₀ : S,
          gameTreeExpect G σ τ n [] s₀ / n ≤ vStar s₀ + ε) := by
  classical
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s a b, |G.reward s a b| ≤ M := by
    refine ⟨∑ s : S, ∑ a : A, ∑ b : B, |G.reward s a b|,
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun s a b ↦ ?_⟩
    calc |G.reward s a b|
        ≤ ∑ b' : B, |G.reward s a b'| :=
          single_le_sum (f := fun b' : B ↦ |G.reward s a b'|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a' : A, ∑ b' : B, |G.reward s a' b'| :=
          single_le_sum (f := fun a' : A ↦ ∑ b' : B, |G.reward s a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ s' : S, ∑ a' : A, ∑ b' : B, |G.reward s' a' b'| :=
          single_le_sum (f := fun s' : S ↦ ∑ a' : A, ∑ b' : B, |G.reward s' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s)
  obtain ⟨M, hM, hrew⟩ := hM_ex
  have hcont_s : ∀ s : S, ContinuousOn (fun l ↦ discVal G l s) (Set.Ioo 0 δ₀) := fun s l hl ↦ by
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    set Lc : ℝ := 2 * M / l + 1
    have hLc_pos : 0 < Lc := by have : 0 ≤ 2 * M / l := div_nonneg (by linarith) hl.1.le; linarith
    refine ⟨ε / Lc, by positivity, fun μ hμ hdist ↦ ?_⟩
    rw [Real.dist_eq] at hdist ⊢
    have hlip := discVal_lip G hrew hμ.1 (hμ.2.le.trans hδ₀1) hl.1 (hl.2.le.trans hδ₀1) s
    have hdiv_le : 2 * M / max μ l ≤ 2 * M / l :=
      div_le_div_of_nonneg_left (by positivity) hl.1 (le_max_right μ l)
    calc |discVal G μ s - discVal G l s|
        ≤ (2 * M / max μ l) * |μ - l| := hlip
      _ ≤ Lc * |μ - l| := mul_le_mul_of_nonneg_right (by dsimp [Lc]; linarith) (abs_nonneg _)
      _ < Lc * (ε / Lc) := mul_lt_mul_of_pos_left hdist hLc_pos
      _ = ε := by field_simp [hLc_pos.ne']
  have hpui_s : ∀ s : S, ∃ (K : ℕ) (C δ : ℝ), 1 ≤ K ∧ 0 ≤ C ∧ 0 < δ ∧ δ ≤ δ₀ ∧
      ∀ l ∈ Set.Ioo 0 δ, ∀ μ ∈ Set.Ioo 0 δ,
        |discVal G l s - discVal G μ s| ≤ C * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := fun s ↦ by
    obtain ⟨P, hP, heq⟩ := halg s
    obtain ⟨_, K, C, δ, hK, hC, hδ, hδle, _, hhold, _⟩ :=
      real_algebraic_puiseux_holder hP hδ₀ (hcont_s s)
        (fun l hl ↦ discVal_abs_le G hM hrew hl.1 (hl.2.le.trans hδ₀1) s) heq
    exact ⟨K, C, δ, hK, hC, hδ, hδle, hhold⟩
  choose Ks Cs δs hKs hCs hδs hδs_le hholds using hpui_s
  let K : ℕ := Finset.univ.sup Ks
  have hK_ge1 : 1 ≤ K := by
    let s₀ := Classical.arbitrary S
    exact (hKs s₀).trans (Finset.le_sup (mem_univ s₀))
  have hK_ge : ∀ s : S, Ks s ≤ K := fun s ↦ Finset.le_sup (mem_univ s)
  let δmin : ℝ := (Finset.univ.inf' Finset.univ_nonempty δs) / 2
  have hδmin_pos : 0 < δmin := by
    obtain ⟨s₀, _, hs₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δs
    dsimp [δmin]; rw [hs₀]; linarith [hδs s₀]
  have hδmin_lt : ∀ s : S, δmin < δs s := fun s ↦ by
    have hle := Finset.inf'_le δs (mem_univ s)
    dsimp [δmin]; linarith [hδs s]
  have hδmin_le1 : δmin ≤ 1 := by
    let s₀ := Classical.arbitrary S
    exact ((hδmin_lt s₀).le.trans (hδs_le s₀)).trans hδ₀1
  -- Elementary bound: for `1 ≤ k ≤ K` and `x, y ∈ (0, 1]`, `|x^q - y^q| ≤ q |x - y|` (`q = K/k`).
  have hpow_lift : ∀ s : S, ∀ l μ : ℝ, 0 < l → l ≤ δmin → 0 < μ → μ ≤ δmin →
      |l ^ (1 / (Ks s : ℝ)) - μ ^ (1 / (Ks s : ℝ))| ≤
        ((K : ℝ) / (Ks s : ℝ)) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := by
    intro s l μ hl0 hl1 hμ0 hμ1
    have hK_pos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < Ks s := Nat.cast_pos.mpr (by have := hKs s; omega)
    set q : ℝ := (K : ℝ) / (Ks s : ℝ)
    have hq_ge1 : 1 ≤ q := (one_le_div hk_pos).mpr (by exact_mod_cast hK_ge s)
    set a := l ^ (1 / (K : ℝ))
    set b := μ ^ (1 / (K : ℝ))
    have ha0 : 0 < a := Real.rpow_pos_of_pos hl0 _
    have hb0 : 0 < b := Real.rpow_pos_of_pos hμ0 _
    have ha1 : a ≤ 1 := Real.rpow_le_one hl0.le (hl1.trans hδmin_le1) (by positivity)
    have hb1 : b ≤ 1 := Real.rpow_le_one hμ0.le (hμ1.trans hδmin_le1) (by positivity)
    have heqa : a ^ q = l ^ (1 / (Ks s : ℝ)) := by
      dsimp [a, q]; rw [← Real.rpow_mul hl0.le]; congr 1; field_simp [hK_pos.ne']
    have heqb : b ^ q = μ ^ (1 / (Ks s : ℝ)) := by
      dsimp [b, q]; rw [← Real.rpow_mul hμ0.le]; congr 1; field_simp [hK_pos.ne']
    rw [← heqa, ← heqb]
    have hmvt := (convex_Ioc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ ↦ x ^ q) (f' := fun x : ℝ ↦ q * x ^ (q - 1))
      (fun x hx ↦ (Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).hasDerivWithinAt)
      (fun x hx ↦ by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by linarith),
          abs_of_pos (Real.rpow_pos_of_pos hx.1 _)]
        calc q * x ^ (q - 1) ≤ q * 1 :=
              mul_le_mul_of_nonneg_left (Real.rpow_le_one hx.1.le hx.2 (by linarith)) (by linarith)
          _ = q := mul_one q)
      ⟨hb0, hb1⟩ ⟨ha0, ha1⟩
    simpa [Real.norm_eq_abs] using hmvt
  let Cuni : ℝ := ∑ s : S, Cs s * ((K : ℝ) / (Ks s : ℝ))
  have hCuni_nn : 0 ≤ Cuni := sum_nonneg fun s _ ↦ by
    have := hCs s; have := hKs s; positivity
  exact mertens_neyman_uniform_value_exists G (K := (K : ℝ)) (C := Cuni) (l₀ := δmin)
    (by exact_mod_cast hK_ge1) hCuni_nn hδmin_pos hδmin_le1
    fun l μ hl0 hl1 hμ0 hμ1 s ↦ by
      have h1 := hholds s l ⟨hl0, hl1.trans_lt (hδmin_lt s)⟩ μ ⟨hμ0, hμ1.trans_lt (hδmin_lt s)⟩
      have h2 := hpow_lift s l μ hl0 hl1 hμ0 hμ1
      have hCs_le : Cs s * ((K : ℝ) / (Ks s : ℝ)) ≤ Cuni :=
        single_le_sum (f := fun s' : S ↦ Cs s' * ((K : ℝ) / (Ks s' : ℝ)))
          (fun s' _ ↦ by have := hCs s'; have := hKs s'; positivity) (mem_univ s)
      calc |discVal G l s - discVal G μ s|
          ≤ Cs s * |l ^ (1 / (Ks s : ℝ)) - μ ^ (1 / (Ks s : ℝ))| := h1
        _ ≤ Cs s * (((K : ℝ) / (Ks s : ℝ)) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))|) :=
            mul_le_mul_of_nonneg_left h2 (hCs s)
        _ = (Cs s * ((K : ℝ) / (Ks s : ℝ))) * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| := by ring
        _ ≤ Cuni * |l ^ (1 / (K : ℝ)) - μ ^ (1 / (K : ℝ))| :=
            mul_le_mul_of_nonneg_right hCs_le (abs_nonneg _)

/-! ### Part 3: Adaptive update, explicit Puiseux class & Vigeral (2013) contrast -/

/-- Exact pathwise telescoping lower bound for the dual-sign update. -/
theorem mn_dual_update_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ) (g z : ℝ) (s : S) :
    let z' := max L (z + (v (1 / z) s - g) + δ)
    v (1 / z) s + δ - (z' - z) ≤ g := by
  intro z'
  have h : z + (v (1 / z) s - g) + δ ≤ z' := le_max_right _ _
  linarith

/-- Unconditional `n`-stage pathwise average-payoff lower bound from telescoping `z_t`. -/
@[main_result]
theorem mn_pathwise_avg_payoff_lb {S : Type*} (L δ : ℝ) (v : ℝ → S → ℝ)
    (g z : ℕ → ℝ) (s : ℕ → S) {n : ℕ} (hn : 1 ≤ n)
    (hstep : ∀ t < n, z (t + 1) = max L (z t + (v (1 / z t) (s t) - g t) + δ)) :
    (∑ t ∈ range n, v (1 / z t) (s t)) / n + δ - (z n - z 0) / n ≤
      (∑ t ∈ range n, g t) / n := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have hsum : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) ≤
      ∑ t ∈ range n, g t :=
    sum_le_sum fun t ht ↦ by
      have ht' := hstep t (mem_range.mp ht)
      have := mn_dual_update_payoff_lb L δ v (g t) (z t) (s t)
      rw [← ht'] at this; exact this
  have htel : ∑ t ∈ range n, (z (t + 1) - z t) = z n - z 0 := sum_range_sub z n
  have hlhs : ∑ t ∈ range n, (v (1 / z t) (s t) + δ - (z (t + 1) - z t)) =
      (∑ t ∈ range n, v (1 / z t) (s t)) + n * δ - (z n - z 0) := by
    simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, htel]
  rw [hlhs] at hsum
  have hdiv := div_le_div_of_nonneg_right hsum hn_pos.le
  refine le_trans ?_ hdiv
  field_simp [hn_pos.ne']; exact le_rfl

/-- Exact Mean-Value `1/M`-Puiseux step variation bound. -/
@[main_result]
theorem puiseux_rpow_step_bound {M L z₁ z₂ : ℝ} (hM : 1 ≤ M) (hL : 0 < L)
    (hz₁ : L ≤ z₁) (hz₂ : L ≤ z₂) :
    |z₁ ^ (-(1 / M)) - z₂ ^ (-(1 / M))| ≤
      (1 / M) * L ^ (-(1 + 1 / M)) * |z₁ - z₂| := by
  have hM_pos : 0 < M := by linarith
  have hp_pos : 0 < 1 / M := by positivity
  let f : ℝ → ℝ := fun x ↦ x ^ (-(1 / M))
  have hf_d : ∀ x ∈ Set.Ici L, HasDerivAt f (-(1 / M) * x ^ (-(1 / M) - 1)) x := fun x hx ↦
    Real.hasDerivAt_rpow_const (Or.inl (lt_of_lt_of_le hL hx).ne')
  have hbd : ∀ x ∈ Set.Ici L, ‖-(1 / M) * x ^ (-(1 / M) - 1)‖ ≤
      (1 / M) * L ^ (-(1 + 1 / M)) := fun x hx ↦ by
    have hx_pos : 0 < x := lt_of_lt_of_le hL hx
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hp_pos,
      abs_of_pos (Real.rpow_pos_of_pos hx_pos _)]
    refine mul_le_mul_of_nonneg_left ?_ hp_pos.le
    rw [show -(1 / M) - 1 = -(1 + 1 / M) by ring]
    exact Real.rpow_le_rpow_of_nonpos hL hx (by linarith)
  simpa [Real.norm_eq_abs, f] using
    (convex_Ici L).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx ↦ (hf_d x hx).hasDerivWithinAt) hbd hz₂ hz₁

/-- Elementary power difference bound: for `a, b ∈ [0, 1]`, `|a ^ p - b ^ p| ≤ p * |a - b|`. -/
theorem pow_sub_le_mul_abs_sub {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (p : ℕ) :
    |a ^ p - b ^ p| ≤ (p : ℝ) * |a - b| := by
  induction p with
  | zero => simp
  | succ p ih =>
    have heq : a ^ (p + 1) - b ^ (p + 1) = a * (a ^ p - b ^ p) + (a - b) * b ^ p := by ring
    rw [heq]
    calc |a * (a ^ p - b ^ p) + (a - b) * b ^ p|
        ≤ |a * (a ^ p - b ^ p)| + |(a - b) * b ^ p| := abs_add_le _ _
      _ = a * |a ^ p - b ^ p| + |a - b| * b ^ p := by
            rw [abs_mul, abs_mul, abs_of_nonneg ha0, abs_of_nonneg (pow_nonneg hb0 p)]
      _ ≤ 1 * ((p : ℝ) * |a - b|) + |a - b| * 1 :=
            add_le_add (mul_le_mul ha1 ih (abs_nonneg _) zero_le_one)
              (mul_le_mul_of_nonneg_left (pow_le_one₀ hb0 hb1) (abs_nonneg _))
      _ = ((p + 1 : ℕ) : ℝ) * |a - b| := by push_cast; ring

/-- Every finite fractional-power expansion `v(λ) = v* + ∑_{j < K} c_j * λ ^ (p_j / M)` satisfies
the exact `1/M`-Puiseux Hölder condition on `[0, 1]` with constant `∑ |c_j| * p_j`. -/
@[main_result]
theorem puiseux_sum_holder {K : ℕ} (vStar : ℝ) (c : Fin K → ℝ) (p : Fin K → ℕ)
    {M : ℝ} (hM : 1 ≤ M) {lam μ : ℝ}
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    let v : ℝ → ℝ := fun t ↦ vStar + ∑ j : Fin K, c j * t ^ ((p j : ℝ) / M)
    |v lam - v μ| ≤ (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
  intro v
  have hM_pos : 0 < M := by linarith
  have hpow_nat : ∀ (t : ℝ), 0 ≤ t → ∀ j : Fin K,
      t ^ ((p j : ℝ) / M) = (t ^ (1 / M)) ^ p j := fun t ht j ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul ht]; congr 1; ring
  have ha0 : 0 ≤ lam ^ (1 / M) := Real.rpow_nonneg hlam0 _
  have ha1 : lam ^ (1 / M) ≤ 1 := Real.rpow_le_one hlam0 hlam1 (by positivity)
  have hb0 : 0 ≤ μ ^ (1 / M) := Real.rpow_nonneg hμ0 _
  have hb1 : μ ^ (1 / M) ≤ 1 := Real.rpow_le_one hμ0 hμ1 (by positivity)
  calc |v lam - v μ|
      = |∑ j : Fin K, c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| := by
          dsimp [v]; rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
          congr 1; exact sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j : Fin K, |c j * (lam ^ ((p j : ℝ) / M) - μ ^ ((p j : ℝ) / M))| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin K, |c j| * |(lam ^ (1 / M)) ^ p j - (μ ^ (1 / M)) ^ p j| :=
          sum_congr rfl fun j _ ↦ by
            rw [abs_mul, hpow_nat lam hlam0 j, hpow_nat μ hμ0 j]
    _ ≤ ∑ j : Fin K, |c j| * ((p j : ℝ) * |lam ^ (1 / M) - μ ^ (1 / M)|) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
            (pow_sub_le_mul_abs_sub ha0 ha1 hb0 hb1 (p j)) (abs_nonneg _)
    _ = (∑ j : Fin K, |c j| * (p j : ℝ)) * |lam ^ (1 / M) - μ ^ (1 / M)| := by
          rw [sum_mul]; exact sum_congr rfl fun j _ ↦ by ring

/-- The Vigeral (2013) oscillating discounted value function `v_V(λ) = (1 / 10) * sin (log λ) + √λ`.
-/
noncomputable def vigeralVal (lam : ℝ) : ℝ :=
  (1 / 10 : ℝ) * Real.sin (Real.log lam) + Real.sqrt lam

/-- **Unbounded total variation of the Vigeral (2013) value on `(0, 1 / 100]`**. -/
@[main_result]
theorem vigeral_unbounded_variation (N : ℕ) :
    let lamPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi))
    let muPt : ℕ → ℝ := fun k ↦ Real.exp (-((2 * (k : ℝ) + 7 / 2) * Real.pi))
    (∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100) ∧
    (N : ℝ) / 10 ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| := by
  intro lamPt muPt
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have hbounds : ∀ k : ℕ, 0 < muPt k ∧ muPt k < lamPt k ∧ lamPt k ≤ 1 / 100 := fun k ↦ by
    refine ⟨Real.exp_pos _, Real.exp_lt_exp.mpr (by nlinarith), ?_⟩
    have hlog : Real.exp (-((2 * (k : ℝ) + 5 / 2) * Real.pi)) ≤ Real.exp (-7) :=
      Real.exp_le_exp.mpr (by nlinarith [Nat.cast_nonneg (α := ℝ) k])
    have he7 : Real.exp (-7 : ℝ) ≤ 1 / 100 := by
      have h1 : (100 : ℝ) ≤ Real.exp 7 := by
        have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
        have hpow : (2 : ℝ) ^ 7 ≤ Real.exp 1 ^ 7 := pow_le_pow_left₀ (by norm_num) h2 7
        rw [← Real.exp_nat_mul] at hpow
        norm_num at hpow; linarith
      rw [Real.exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (by norm_num) h1
    exact hlog.trans he7
  refine ⟨hbounds, ?_⟩
  have hterm : ∀ k : ℕ, (1 / 10 : ℝ) ≤ |vigeralVal (lamPt k) - vigeralVal (muPt k)| := fun k ↦ by
    have hsin1 : Real.sin (Real.log (lamPt k)) = -1 := by
      dsimp [lamPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 5 / 2) * Real.pi) =
          -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) := by ring
      rw [this, show -(Real.pi / 2) - ((k : ℝ) + 1) * (2 * Real.pi) =
        -(Real.pi / 2) + ((-(k + 1 : ℤ)) : ℤ) * (2 * Real.pi) by push_cast; ring,
        Real.sin_add_int_mul_two_pi, Real.sin_neg, Real.sin_pi_div_two]
    have hsin2 : Real.sin (Real.log (muPt k)) = 1 := by
      dsimp [muPt]; rw [Real.log_exp]
      have : -((2 * (k : ℝ) + 7 / 2) * Real.pi) =
          Real.pi / 2 + ((-(k + 2 : ℤ)) : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, Real.sin_add_int_mul_two_pi, Real.sin_pi_div_two]
    have hb := hbounds k
    have hs1 : Real.sqrt (lamPt k) ≤ 1 / 10 := by
      calc Real.sqrt (lamPt k) ≤ Real.sqrt (1 / 100) := Real.sqrt_le_sqrt hb.2.2
        _ = 1 / 10 := by rw [show (1 / 100 : ℝ) = (1 / 10 : ℝ) ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
    have hs2 : 0 ≤ Real.sqrt (muPt k) := Real.sqrt_nonneg _
    have hval : vigeralVal (lamPt k) - vigeralVal (muPt k) =
        -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) := by
      dsimp [vigeralVal]; rw [hsin1, hsin2]; ring
    rw [hval]
    have hneg : -(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)) ≤ -(1 / 10 : ℝ) := by
      linarith
    have := neg_le_abs (-(1 / 5 : ℝ) + (Real.sqrt (lamPt k) - Real.sqrt (muPt k)))
    linarith
  calc (N : ℝ) / 10 = ∑ _k ∈ range N, (1 / 10 : ℝ) := by simp [div_eq_mul_inv]
    _ ≤ ∑ k ∈ range N, |vigeralVal (lamPt k) - vigeralVal (muPt k)| :=
          sum_le_sum fun k _ ↦ hterm k

end OptimizationDynamics.Game.Stochastic.MertensNeyman
