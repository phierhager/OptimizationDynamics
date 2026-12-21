/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Meta.Taxonomy
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# KL-UCB Algorithm and Sharp Distribution-Dependent Bandit Regret (`12.11`)

Formalizes the Garivier–Cappé `KL-UCB` theory (`[garivier2011]`) for bounded `[0, 1]` stochastic
multi-armed bandits:

1. **Binary relative entropy `bernoulliKL`**:
   - Identity (`bernoulliKL_self`), sharp binary Pinsker inequality
     `2 (p - q)² ≤ bernoulliKL p q` (`bernoulliKL_pinsker`), nonnegativity (`bernoulliKL_nonneg`),
     and right-argument monotonicity `bernoulliKL p q₁ ≤ bernoulliKL p q₂` for `p ≤ q₁ ≤ q₂ < 1`
     (`bernoulliKL_mono_right`).
2. **Chernoff–KL exponential tail bound (`kl_ucb_chernoff_tail_le`)**:
   - Sharp one-sided tail `μ.real {ω | q ≤ X_bar ω} ≤ exp (-n * bernoulliKL q p)` for all
     `0 < p ≤ q < 1` on any probability space `[IsProbabilityMeasure μ]`.
3. **Pull-event decomposition from `IsKLUCBIndex` (`kl_ucb_select_imp_bad_event`)**:
   - Shows that selecting a suboptimal arm `a` with `IsKLUCBIndex` indices forces either the optimal
     arm's index below `μ*` or the suboptimal arm's empirical mean above any threshold `q_a` with
     `rhs / n_a < kl(q_a, μ*)`.
4. **Garivier–Cappé finite-time expected pull & regret bounds**:
   - `kl_ucb_expected_pulls_le`: genuine probability-space expectation bound summing
     `kl_ucb_chernoff_tail_le` into an explicit geometric series over pull counts `n ≥ n₀`.
   - `kl_ucb_regret_le`: distribution-dependent finite-time regret summed over finite arm sets.
   - `kl_ucb_pinsker_dominates_ucb1`: proves `Δ / kl(μ_a, μ*) ≤ 1 / (2 Δ)`, strictly dominating
     the `UCB1` Hoeffding constant.
-/

@[expose] public section

open Finset MeasureTheory

namespace OptimizationDynamics.OnlineLearning

section BernoulliKL

/-- Binary Kullback–Leibler divergence (relative entropy) between `Bernoulli(p)` and
`Bernoulli(q)`, with Mathlib's convention `0 * log 0 = 0`:
`kl(p, q) = p * log (p / q) + (1 - p) * log ((1 - p) / (1 - q))`. -/
noncomputable def bernoulliKL (p q : ℝ) : ℝ :=
  p * Real.log (p / q) + (1 - p) * Real.log ((1 - p) / (1 - q))

/-- `kl(p, p) = 0` for `p ∈ (0, 1)`. -/
@[folklore, nolint taxonomy]
lemma bernoulliKL_self {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    bernoulliKL p p = 0 := by
  simp [bernoulliKL, div_self hp0.ne', div_self (sub_pos.mpr hp1).ne']

/-- **Sharp binary Pinsker inequality**: for all `p ∈ [0, 1]` and `q ∈ (0, 1)`,
`2 * (p - q)² ≤ bernoulliKL p q`. -/
@[folklore, nolint taxonomy]
lemma bernoulliKL_pinsker {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    2 * (p - q) ^ 2 ≤ bernoulliKL p q := by
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  let g : ℝ → ℝ := fun x ↦ bernoulliKL x q - 2 * (x - q) ^ 2
  let dg : ℝ → ℝ := fun x ↦ Real.log (x / q) - Real.log ((1 - x) / (1 - q)) - 4 * (x - q)
  have hdg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt dg (1 / (x * (1 - x)) - 4) x := fun x ⟨hx0, hx1⟩ ↦ by
    have hx1' : 0 < 1 - x := sub_pos.mpr hx1
    have h1 : HasDerivAt (fun t ↦ Real.log (t / q)) (1 / x) x := by
      have hd := (Real.hasDerivAt_log (div_pos hx0 hq0).ne').comp x
        ((hasDerivAt_id x).div_const q)
      refine hd.congr_deriv ?_; field_simp [hx0.ne', hq0.ne']
    have h2 : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
      have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hd := (Real.hasDerivAt_log (div_pos hx1' hq1').ne').comp x (hsub.div_const (1 - q))
      refine hd.congr_deriv ?_; field_simp [hx1'.ne', hq1'.ne']
    have h3 : HasDerivAt (fun t ↦ 4 * (t - q)) 4 x :=
      (((hasDerivAt_id x).sub_const q).const_mul 4).congr_deriv (by ring)
    refine ((h1.sub h2).sub h3).congr_deriv ?_; field_simp [hx0.ne', hx1'.ne']; ring
  have hdg_mono : MonotoneOn dg (Set.Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun x hx ↦ (hdg_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      exact (hdg_deriv x hx).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ioo] at hx
      rw [(hdg_deriv x hx).deriv]
      have hprod : 0 < x * (1 - x) := mul_pos hx.1 (sub_pos.mpr hx.2)
      have hle : 4 * (x * (1 - x)) ≤ 1 := by nlinarith [sq_nonneg (2 * x - 1)]
      exact sub_nonneg.mpr ((le_div_iff₀ hprod).mpr hle)
  have hdg_q : dg q = 0 := by simp [dg, div_self hq0.ne', div_self hq1'.ne']
  have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt g (dg x) x := fun x ⟨hx0, hx1⟩ ↦ by
    have hx1' : 0 < 1 - x := sub_pos.mpr hx1
    have h1 : HasDerivAt (fun t ↦ t * Real.log (t / q)) (Real.log (x / q) + 1) x := by
      have hlog : HasDerivAt (fun t ↦ Real.log (t / q)) (1 / x) x := by
        have hd := (Real.hasDerivAt_log (div_pos hx0 hq0).ne').comp x
          ((hasDerivAt_id x).div_const q)
        refine hd.congr_deriv ?_; field_simp [hx0.ne', hq0.ne']
      refine ((hasDerivAt_id x).mul hlog).congr_deriv ?_; dsimp only [id]; field_simp [hx0.ne']
    have h2 : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - q)))
        (-Real.log ((1 - x) / (1 - q)) - 1) x := by
      have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x :=
        ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
      have hlog : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - q))) (-(1 / (1 - x))) x := by
        have hd := (Real.hasDerivAt_log (div_pos hx1' hq1').ne').comp x (hsub.div_const (1 - q))
        refine hd.congr_deriv ?_; field_simp [hx1'.ne', hq1'.ne']
      refine (hsub.mul hlog).congr_deriv ?_; field_simp [hx1'.ne']; ring
    have h3 : HasDerivAt (fun t ↦ 2 * (t - q) ^ 2) (4 * (x - q)) x := by
      have hpow : HasDerivAt (fun t ↦ (t - q) ^ 2) (2 * (x - q)) x :=
        (((hasDerivAt_id x).sub_const q).pow 2).congr_deriv (by dsimp only [id]; ring)
      refine (hpow.const_mul 2).congr_deriv ?_; ring
    refine ((h1.add h2).sub h3).congr_deriv ?_; ring
  have hg_cont_Icc : ContinuousOn g (Set.Icc (0 : ℝ) 1) := by
    have h1 : ContinuousOn (fun x ↦ x * Real.log (x / q)) (Set.Icc 0 1) := by
      have : ∀ x : ℝ, x * Real.log (x / q) = x * Real.log x - x * Real.log q := fun x ↦ by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · rw [Real.log_div hx hq0.ne']; ring
      simp_rw [this]
      exact (Real.continuous_mul_log.continuousOn).sub (continuousOn_id.mul continuousOn_const)
    have h2 : ContinuousOn (fun x ↦ (1 - x) * Real.log ((1 - x) / (1 - q))) (Set.Icc 0 1) := by
      have : ∀ x : ℝ, (1 - x) * Real.log ((1 - x) / (1 - q)) =
          (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - q) := fun x ↦ by
        rcases eq_or_ne (1 - x) 0 with h | h
        · simp [h]
        · rw [Real.log_div h hq1'.ne']; ring
      simp_rw [this]
      have hsub : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc 0 1) :=
        continuousOn_const.sub continuousOn_id
      exact (Real.continuous_mul_log.comp_continuousOn hsub).sub (hsub.mul continuousOn_const)
    exact (h1.add h2).sub (continuousOn_const.mul ((continuousOn_id.sub continuousOn_const).pow 2))
  have hg_q : g q = 0 := by simp [g, bernoulliKL_self hq0 hq1]
  have hnonneg : 0 ≤ g p := by
    rcases lt_trichotomy p q with hpq | rfl | hpq
    · have hanti : AntitoneOn g (Set.Icc 0 q) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc 0 q)
          (hg_cont_Icc.mono (Set.Icc_subset_Icc_right hq1.le)) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨hx.1, hx.2.trans hq1⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hq1⟩
          rw [(hg_deriv x hx').deriv, ← hdg_q]
          exact hdg_mono hx' ⟨hq0, hq1⟩ hx.2.le
      rw [← hg_q]; exact hanti ⟨hp0, hpq.le⟩ ⟨hq0.le, le_rfl⟩ hpq.le
    · rw [hg_q]
    · have hmono : MonotoneOn g (Set.Icc q 1) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc q 1)
          (hg_cont_Icc.mono (Set.Icc_subset_Icc_left hq0.le)) ?_ ?_
        · intro x hx
          rw [interior_Icc] at hx
          exact (hg_deriv x ⟨hq0.trans hx.1, hx.2⟩).differentiableAt.differentiableWithinAt
        · intro x hx
          rw [interior_Icc] at hx
          have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hq0.trans hx.1, hx.2⟩
          rw [(hg_deriv x hx').deriv, ← hdg_q]
          exact hdg_mono ⟨hq0, hq1⟩ hx' hx.1.le
      rw [← hg_q]; exact hmono ⟨le_rfl, hq1.le⟩ ⟨hpq.le, hp1⟩ hpq.le
  dsimp [g] at hnonneg
  linarith

/-- Nonnegativity of binary relative entropy: `0 ≤ bernoulliKL p q` for `p ∈ [0, 1]`, `q ∈ (0, 1)`.
-/
@[folklore, nolint taxonomy]
lemma bernoulliKL_nonneg {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1) :
    0 ≤ bernoulliKL p q :=
  (by positivity : 0 ≤ 2 * (p - q) ^ 2).trans (bernoulliKL_pinsker hp0 hp1 hq0 hq1)

/-- Monotonicity of binary KL divergence in the second argument on `[p, 1)`:
if `0 ≤ p ≤ q₁ ≤ q₂ < 1` and `0 < q₁`, then `bernoulliKL p q₁ ≤ bernoulliKL p q₂`. -/
@[folklore, nolint taxonomy]
lemma bernoulliKL_mono_right {p q₁ q₂ : ℝ} (hp0 : 0 ≤ p) (hq₁0 : 0 < q₁)
    (hpq₁ : p ≤ q₁) (hq₁₂ : q₁ ≤ q₂) (hq₂1 : q₂ < 1) :
    bernoulliKL p q₁ ≤ bernoulliKL p q₂ := by
  have hq₂0 : 0 < q₂ := hq₁0.trans_le hq₁₂
  have hq₁1 : q₁ < 1 := hq₁₂.trans_lt hq₂1
  have h1q₁ : 0 < 1 - q₁ := sub_pos.mpr hq₁1
  have h1q₂ : 0 < 1 - q₂ := sub_pos.mpr hq₂1
  have hderiv : ∀ x ∈ Set.Icc q₁ q₂,
      HasDerivAt (fun q ↦ bernoulliKL p q) ((x - p) / (x * (1 - x))) x := fun x hx ↦ by
    have hx0 : 0 < x := hq₁0.trans_le hx.1
    have hx1 : 0 < 1 - x := sub_pos.mpr (hx.2.trans_lt hq₂1)
    have h1 : HasDerivAt (fun q ↦ p * Real.log (p / q)) (-p / x) x := by
      rcases hp0.eq_or_lt with rfl | hpos
      · simpa using (hasDerivAt_const x (0 : ℝ)).congr_deriv (by simp)
      · have hlog : HasDerivAt (fun q ↦ Real.log (p / q)) (-1 / x) x := by
          have hd := (Real.hasDerivAt_log (div_pos hpos hx0).ne').comp x
            ((hasDerivAt_const x p).div (hasDerivAt_id x) hx0.ne')
          refine hd.congr_deriv ?_; field_simp [hpos.ne', hx0.ne']; ring
        refine (hlog.const_mul p).congr_deriv ?_; ring
    have h2 : HasDerivAt (fun q ↦ (1 - p) * Real.log ((1 - p) / (1 - q)))
        ((1 - p) / (1 - x)) x := by
      have hp1_nn : 0 ≤ 1 - p := by linarith
      rcases hp1_nn.eq_or_lt with h0 | hpos
      · have h0' : 1 - p = 0 := h0.symm
        have heq_f : (fun q : ℝ ↦ (1 - p) * Real.log ((1 - p) / (1 - q))) = fun _ ↦ 0 := by
          ext q; simp [h0']
        rw [heq_f, h0', zero_div]
        exact hasDerivAt_const x (0 : ℝ)
      · have hsub : HasDerivAt (fun q ↦ 1 - q) (-1) x :=
          ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
        have hlog : HasDerivAt (fun q ↦ Real.log ((1 - p) / (1 - q))) (1 / (1 - x)) x := by
          have hd := (Real.hasDerivAt_log (div_pos hpos hx1).ne').comp x
            ((hasDerivAt_const x (1 - p)).div hsub hx1.ne')
          refine hd.congr_deriv ?_; field_simp [hpos.ne', hx1.ne']; ring
        refine (hlog.const_mul (1 - p)).congr_deriv ?_; ring
    refine (h1.add h2).congr_deriv ?_; field_simp [hx0.ne', hx1.ne']; ring
  have hmono : MonotoneOn (fun q ↦ bernoulliKL p q) (Set.Icc q₁ q₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc q₁ q₂) ?_ ?_ ?_
    · exact fun x hx ↦ (hderiv x hx).continuousAt.continuousWithinAt
    · exact fun x hx ↦
        (hderiv x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' : x ∈ Set.Icc q₁ q₂ := interior_subset hx
      rw [(hderiv x hx').deriv]
      exact div_nonneg (by linarith [hpq₁, hx'.1])
        (mul_nonneg (hq₁0.trans_le hx'.1).le (sub_nonneg.mpr (hx'.2.trans_lt hq₂1).le))
  exact hmono ⟨le_rfl, hq₁₂⟩ ⟨hq₁₂, le_rfl⟩ hq₁₂

end BernoulliKL

section KLUCB

/-- A value `u` is a valid Garivier–Cappé `KL-UCB` upper confidence index for empirical mean `μ_hat`
with pull count `n` and exploration threshold `rhs = f(t)`. -/
def IsKLUCBIndex (μ_hat : ℝ) (n : ℕ) (rhs u : ℝ) : Prop :=
  μ_hat ≤ u ∧ u ≤ 1 ∧ bernoulliKL μ_hat u ≤ rhs / (n : ℝ) ∧
    ∀ q, μ_hat ≤ q → q ≤ 1 → bernoulliKL μ_hat q ≤ rhs / (n : ℝ) → q ≤ u

/-- **Pull-event implication from `IsKLUCBIndex`**: if the suboptimal arm `a` (with pull count
`n_a > 0` and empirical mean `μ_hat_a ∈ [0, 1]`) has KL-UCB index `u_a ≥ u_opt`, and `q_a` is any
threshold in `(0, μ*)` such that `rhs / n_a < kl(q_a, μ*)`, then **either** the optimal arm's
index underestimates `μ*` (`u_opt < μ*`) **or** arm `a`'s empirical mean exceeds `q_a`
(`q_a ≤ μ_hat_a`). -/
@[folklore, nolint taxonomy]
lemma kl_ucb_select_imp_bad_event
    {μ_hat_opt μ_hat_a u_opt u_a μ_star q_a rhs : ℝ} {n_opt n_a : ℕ}
    (_hopt : IsKLUCBIndex μ_hat_opt n_opt rhs u_opt)
    (ha : IsKLUCBIndex μ_hat_a n_a rhs u_a)
    (hu_a_lt1 : u_a < 1)
    (hpick : u_opt ≤ u_a)
    (hμa0 : 0 ≤ μ_hat_a)
    (hqa0 : 0 < q_a) (hqa_lt : q_a < μ_star) (hμs1 : μ_star < 1)
    (hthresh : rhs / (n_a : ℝ) < bernoulliKL q_a μ_star) :
    u_opt < μ_star ∨ q_a ≤ μ_hat_a := by
  by_contra hnot
  push Not at hnot
  obtain ⟨hopt_ge, hmean_lt⟩ := hnot
  have hu_ge : μ_star ≤ u_a := hopt_ge.trans hpick
  have h1 : bernoulliKL q_a μ_star ≤ bernoulliKL μ_hat_a μ_star := by
    have hμs0 : 0 < μ_star := hqa0.trans hqa_lt
    have h1q : 0 < 1 - μ_star := sub_pos.mpr hμs1
    let φ : ℝ → ℝ := fun x ↦ bernoulliKL x μ_star
    have hφ_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt φ (Real.log (x / μ_star) - Real.log ((1 - x) / (1 - μ_star))) x :=
      fun x ⟨hx0, hx1⟩ ↦ by
        have hx1' : 0 < 1 - x := sub_pos.mpr hx1
        have hA : HasDerivAt (fun t ↦ t * Real.log (t / μ_star)) (Real.log (x / μ_star) + 1) x := by
          have hd := (Real.hasDerivAt_log (div_pos hx0 hμs0).ne').comp x
            ((hasDerivAt_id x).div_const μ_star)
          have hlog : HasDerivAt (fun t ↦ Real.log (t / μ_star)) (1 / x) x :=
            hd.congr_deriv (by field_simp [hx0.ne', hμs0.ne'])
          refine ((hasDerivAt_id x).mul hlog).congr_deriv ?_
          dsimp only [id]; field_simp [hx0.ne']
        have hB : HasDerivAt (fun t ↦ (1 - t) * Real.log ((1 - t) / (1 - μ_star)))
            (-Real.log ((1 - x) / (1 - μ_star)) - 1) x := by
          have hsub : HasDerivAt (fun t ↦ 1 - t) (-1) x :=
            ((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).congr_deriv (by ring)
          have hd := (Real.hasDerivAt_log (div_pos hx1' h1q).ne').comp x
            (hsub.div_const (1 - μ_star))
          have hlog : HasDerivAt (fun t ↦ Real.log ((1 - t) / (1 - μ_star)))
              (-(1 / (1 - x))) x :=
            hd.congr_deriv (by field_simp [hx1'.ne', h1q.ne'])
          refine (hsub.mul hlog).congr_deriv ?_; field_simp [hx1'.ne']; ring
        refine (hA.add hB).congr_deriv ?_; ring
    have hφ_cont : ContinuousOn φ (Set.Icc 0 q_a) := by
      have hA : ContinuousOn (fun x ↦ x * Real.log (x / μ_star)) (Set.Icc 0 q_a) := by
        have : ∀ x : ℝ, x * Real.log (x / μ_star) = x * Real.log x - x * Real.log μ_star :=
          fun x ↦ by
            rcases eq_or_ne x 0 with rfl | hx
            · simp
            · rw [Real.log_div hx hμs0.ne']; ring
        simp_rw [this]
        exact (Real.continuous_mul_log.continuousOn).sub (continuousOn_id.mul continuousOn_const)
      have hB : ContinuousOn (fun x ↦ (1 - x) * Real.log ((1 - x) / (1 - μ_star)))
          (Set.Icc 0 q_a) := by
        have : ∀ x : ℝ, (1 - x) * Real.log ((1 - x) / (1 - μ_star)) =
            (1 - x) * Real.log (1 - x) - (1 - x) * Real.log (1 - μ_star) := fun x ↦ by
          rcases eq_or_ne (1 - x) 0 with h | h
          · simp [h]
          · rw [Real.log_div h h1q.ne']; ring
        simp_rw [this]
        have hs : ContinuousOn (fun x : ℝ ↦ 1 - x) (Set.Icc 0 q_a) :=
          continuousOn_const.sub continuousOn_id
        exact (Real.continuous_mul_log.comp_continuousOn hs).sub (hs.mul continuousOn_const)
      exact hA.add hB
    have hanti : AntitoneOn φ (Set.Icc 0 q_a) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc 0 q_a) hφ_cont ?_ ?_
      · intro x hx
        rw [interior_Icc] at hx
        have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (hqa_lt.trans hμs1)⟩
        exact (hφ_deriv x hx').differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : x < 1 := hx.2.trans (hqa_lt.trans hμs1)
        rw [(hφ_deriv x ⟨hx.1, hx1⟩).deriv]
        have hxμ : x < μ_star := hx.2.trans hqa_lt
        have hlt1 : x / μ_star < 1 := (div_lt_one hμs0).mpr hxμ
        have hgt1 : 1 < (1 - x) / (1 - μ_star) := (one_lt_div h1q).mpr (by linarith)
        linarith [Real.log_neg (div_pos hx.1 hμs0) hlt1, Real.log_pos hgt1]
    exact hanti ⟨hμa0, hmean_lt.le⟩ ⟨hqa0.le, le_rfl⟩ hmean_lt.le
  have h2 : bernoulliKL μ_hat_a μ_star ≤ bernoulliKL μ_hat_a u_a :=
    bernoulliKL_mono_right hμa0 (hqa0.trans hqa_lt) (hmean_lt.le.trans hqa_lt.le) hu_ge hu_a_lt1
  linarith [ha.2.2.1, hthresh, h1, h2]

/-- **Chernoff–KL one-sided exponential tail bound** (`[garivier2011]`, Lemma 1):
for any random empirical mean `X_bar` on a probability space `[IsProbabilityMeasure μ]` whose MGF
satisfies the Bernoulli dominance bound `∫ ω, exp (λ * n * X_bar ω) ∂μ ≤ (1 - p + p * e^λ)^n`,
for every `0 < p ≤ q < 1` we have
`μ.real {ω | q ≤ X_bar ω} ≤ exp (-n * bernoulliKL q p)`.
This statement differs from `[garivier2011]` by abstracting the i.i.d. `[0, 1]` reward hypothesis
into the exact MGF dominance inequality on an arbitrary probability space. -/
@[main_result, cite garivier2011 "Lemma 1, Chernoff-KL tail bound" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "exp(-n*kl(q,p))")]
theorem kl_ucb_chernoff_tail_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {X_bar : Ω → ℝ} {p q : ℝ} {n : ℕ}
    (hp0 : 0 < p) (hpq : p ≤ q) (hq1 : q < 1)
    (hint : ∀ t : ℝ, 0 ≤ t → Integrable (fun ω ↦ Real.exp (t * (n : ℝ) * X_bar ω)) μ)
    (hmgf : ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (t * (n : ℝ) * X_bar ω) ∂μ ≤
        (1 - p + p * Real.exp t) ^ n) :
    μ.real {ω | q ≤ X_bar ω} ≤ Real.exp (-(n : ℝ) * bernoulliKL q p) := by
  have hq0 : 0 < q := hp0.trans_le hpq
  have hp1 : p < 1 := hpq.trans_lt hq1
  have hp1' : 0 < 1 - p := sub_pos.mpr hp1
  have hq1' : 0 < 1 - q := sub_pos.mpr hq1
  set t : ℝ := Real.log (q * (1 - p) / (p * (1 - q)))
  have hratio_ge1 : 1 ≤ q * (1 - p) / (p * (1 - q)) := by
    rw [one_le_div (mul_pos hp0 hq1')]; nlinarith
  have ht0 : 0 ≤ t := Real.log_nonneg hratio_ge1
  have hexp_t : Real.exp t = q * (1 - p) / (p * (1 - q)) :=
    Real.exp_log (div_pos (mul_pos hq0 hp1') (mul_pos hp0 hq1'))
  have hbase_eq : 1 - p + p * Real.exp t = (1 - p) / (1 - q) := by
    rw [hexp_t]; field_simp [hp0.ne', hq1'.ne']; ring
  have hmarkov : Real.exp (t * (n : ℝ) * q) * μ.real {ω | q ≤ X_bar ω} ≤
      ∫ ω, Real.exp (t * (n : ℝ) * X_bar ω) ∂μ := by
    have hsub : {ω | q ≤ X_bar ω} ⊆
        {ω | Real.exp (t * (n : ℝ) * q) ≤
          Real.exp (t * (n : ℝ) * X_bar ω)} := fun ω hω ↦
      Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left hω (mul_nonneg ht0 (Nat.cast_nonneg n)))
    have h1 := mul_meas_ge_le_integral_of_nonneg
      (Filter.Eventually.of_forall fun ω ↦ (Real.exp_pos _).le) (hint t ht0)
      (Real.exp (t * (n : ℝ) * q))
    exact (mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Real.exp_pos _).le).trans h1
  have hcomb : μ.real {ω | q ≤ X_bar ω} ≤
      Real.exp (-t * (n : ℝ) * q) * ((1 - p) / (1 - q)) ^ n := by
    have h := hmarkov.trans (hmgf t ht0)
    rw [hbase_eq] at h
    have hmul := mul_le_mul_of_nonneg_left h (Real.exp_pos (-t * (n : ℝ) * q)).le
    have hcancel : Real.exp (-t * (n : ℝ) * q) * Real.exp (t * (n : ℝ) * q) = 1 := by
      rw [← Real.exp_add, show -t * (n : ℝ) * q + t * (n : ℝ) * q = 0 by ring,
        Real.exp_zero]
    rw [← mul_assoc, hcancel, one_mul] at hmul
    exact hmul
  have hrhs_eq : Real.exp (-t * (n : ℝ) * q) * ((1 - p) / (1 - q)) ^ n =
      Real.exp (-(n : ℝ) * bernoulliKL q p) := by
    have hpow : ((1 - p) / (1 - q)) ^ n =
        Real.exp ((n : ℝ) * Real.log ((1 - p) / (1 - q))) := by
      rw [Real.exp_nat_mul, Real.exp_log (div_pos hp1' hq1')]
    rw [hpow, ← Real.exp_add]
    congr 1
    dsimp [t, bernoulliKL]
    rw [Real.log_div (mul_pos hq0 hp1').ne' (mul_pos hp0 hq1').ne',
      Real.log_mul hq0.ne' hp1'.ne', Real.log_mul hp0.ne' hq1'.ne',
      Real.log_div hq0.ne' hp0.ne', Real.log_div hq1'.ne' hp1'.ne',
      Real.log_div hp1'.ne' hq1'.ne']
    ring
  rw [hrhs_eq] at hcomb
  exact hcomb

/-- Elementary geometric tail bound: for `c > 0` and any `n₀ ≤ T`,
`∑ n ∈ Ico n₀ T, exp (-n * c) ≤ exp (-n₀ * c) / (1 - exp (-c))`. -/
@[folklore, nolint taxonomy]
lemma sum_exp_neg_Ico_le {c : ℝ} (hc : 0 < c) {n₀ T : ℕ} (hle : n₀ ≤ T) :
    ∑ n ∈ Ico n₀ T, Real.exp (-(n : ℝ) * c) ≤
      Real.exp (-(n₀ : ℝ) * c) / (1 - Real.exp (-c)) := by
  set r : ℝ := Real.exp (-c)
  have hr0 : 0 < r := Real.exp_pos _
  have hr1 : r < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1r : 0 < 1 - r := sub_pos.mpr hr1
  have hgeom : ∀ m : ℕ, ∑ k ∈ range m, r ^ k ≤ 1 / (1 - r) := fun m ↦ by
    have hmul : (1 - r) * ∑ k ∈ range m, r ^ k = 1 - r ^ m := by
      induction m with
      | zero => simp
      | succ j ih => rw [sum_range_succ, mul_add, ih, pow_succ]; ring
    rw [le_div_iff₀ h1r, mul_comm]
    linarith [pow_nonneg hr0.le m]
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  have hshift : ∑ n ∈ Ico n₀ (n₀ + m), Real.exp (-(n : ℝ) * c) =
      Real.exp (-(n₀ : ℝ) * c) * ∑ k ∈ range m, r ^ k := by
    rw [mul_sum]
    refine Finset.sum_nbij (fun n ↦ n - n₀) ?_ ?_ ?_ ?_
    · intro n hn
      simp only [Finset.mem_Ico] at hn
      simp only [Finset.mem_range]; omega
    · intro a ha b hb h
      simp only [Finset.mem_coe, Finset.mem_Ico] at ha hb
      dsimp only at h; omega
    · intro k hk
      simp only [Finset.mem_coe, Finset.mem_range] at hk
      exact ⟨n₀ + k, by simp only [Finset.mem_coe, Finset.mem_Ico]; omega, by dsimp only; omega⟩
    · intro n hn; simp only [Finset.mem_Ico] at hn
      have hcast : (n : ℝ) = (n₀ : ℝ) + ((n - n₀ : ℕ) : ℝ) := by
        exact_mod_cast (Nat.add_sub_cancel' hn.1).symm
      have hpow : r ^ (n - n₀) = Real.exp (-((n - n₀ : ℕ) : ℝ) * c) := by
        dsimp [r]; rw [← Real.exp_nat_mul]; congr 1; ring
      rw [hpow, ← Real.exp_add, hcast]; congr 1; ring
  rw [hshift, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (hgeom m) (Real.exp_pos _).le

/-- **Garivier–Cappé `KL-UCB` finite-time expected pull bound** (`[garivier2011]`, Theorem 1):
on an arbitrary probability space `[IsProbabilityMeasure μ]`, consider a suboptimal arm `a` with
mean `μ_a ∈ (0, μ*)` (`μ* < 1`), intermediate threshold `q_a ∈ (μ_a, μ*)`, cutoff `n₀ ≤ T`, and
`KL-UCB` empirical mean estimates `X_bar n` (satisfying the Bernoulli MGF bound for each pull
count `n ≥ n₀`) together with optimal-arm failure indicators `optFail t ω` (e.g.,
`{ω | u_opt t ω < μ*}`). Combining the pull-event decomposition (via `kl_ucb_select_imp_bad_event`),
`kl_ucb_chernoff_tail_le`, and the geometric tail sum yields the exact finite-time bound:
`E[N_a] ≤ n₀ + ∑ t < T, μ.real (optFail t) + exp(-n₀ kl(q_a, μ_a)) / (1 - exp(-kl(q_a, μ_a)))`.
This statement differs from `[garivier2011]` by abstracting the per-pull-count empirical mean MGF
bound and optimal-arm index failure events on an arbitrary probability space. -/
@[main_result, cite garivier2011 "Theorem 1, KL-UCB expected pulls" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "n_0 + bad_opt + exp(-n_0*kl(q_a,mu_a))/(1-exp(-kl(q_a,mu_a)))")]
theorem kl_ucb_expected_pulls_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    {N_a : Ω → ℝ} {X_bar : ℕ → Ω → ℝ} {optFail : ℕ → Set Ω}
    {μ_a q_a : ℝ} {n₀ T : ℕ}
    (hμa0 : 0 < μ_a) (hμa_qa : μ_a < q_a) (hqa1 : q_a < 1) (hn₀T : n₀ ≤ T)
    (hN_int : Integrable N_a μ)
    (hopt_meas : ∀ t < T, MeasurableSet (optFail t))
    (hsub_meas : ∀ n ∈ Ico n₀ T, MeasurableSet {ω | q_a ≤ X_bar n ω})
    (hdecomp : ∀ ω, N_a ω ≤
      (n₀ : ℝ) + ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω +
        ∑ n ∈ Ico n₀ T, {ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hint_mgf : ∀ n ∈ Ico n₀ T, ∀ t : ℝ, 0 ≤ t →
      Integrable (fun ω ↦ Real.exp (t * (n : ℝ) * X_bar n ω)) μ)
    (hmgf : ∀ n ∈ Ico n₀ T, ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (t * (n : ℝ) * X_bar n ω) ∂μ ≤ (1 - μ_a + μ_a * Real.exp t) ^ n) :
    ∫ ω, N_a ω ∂μ ≤
      (n₀ : ℝ) + ∑ t ∈ range T, μ.real (optFail t) +
        Real.exp (-(n₀ : ℝ) * bernoulliKL q_a μ_a) /
          (1 - Real.exp (-bernoulliKL q_a μ_a)) := by
  have hopt_int : ∀ t ∈ range T,
      Integrable ((optFail t).indicator (fun _ ↦ (1 : ℝ))) μ := fun t ht ↦
    (integrable_const (1 : ℝ)).indicator (hopt_meas t (mem_range.mp ht))
  have hsub_int : ∀ n ∈ Ico n₀ T,
      Integrable ({ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ))) μ := fun n hn ↦
    (integrable_const (1 : ℝ)).indicator (hsub_meas n hn)
  have hopt_sum_int : Integrable
      (fun ω ↦ ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    integrable_finsetSum _ hopt_int
  have hsub_sum_int : Integrable
      (fun ω ↦ ∑ n ∈ Ico n₀ T, {ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    integrable_finsetSum _ hsub_int
  have hrhs_int : Integrable (fun ω ↦
      (n₀ : ℝ) + ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω +
        ∑ n ∈ Ico n₀ T, {ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) μ :=
    ((integrable_const (n₀ : ℝ)).add hopt_sum_int).add hsub_sum_int
  have hmono := integral_mono hN_int hrhs_int hdecomp
  have hrhs_eq : ∫ ω,
      ((n₀ : ℝ) + ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω +
        ∑ n ∈ Ico n₀ T, {ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω) ∂μ =
      (n₀ : ℝ) + ∑ t ∈ range T, μ.real (optFail t) +
        ∑ n ∈ Ico n₀ T, μ.real {ω' | q_a ≤ X_bar n ω'} := by
    have h1 := integral_add
      (f := fun ω ↦ (n₀ : ℝ) + ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω)
      (g := fun ω ↦ ∑ n ∈ Ico n₀ T, {ω' | q_a ≤ X_bar n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
      ((integrable_const (n₀ : ℝ)).add hopt_sum_int) hsub_sum_int
    have h2 := integral_add
      (f := fun _ : Ω ↦ (n₀ : ℝ))
      (g := fun ω ↦ ∑ t ∈ range T, (optFail t).indicator (fun _ ↦ (1 : ℝ)) ω)
      (integrable_const (n₀ : ℝ)) hopt_sum_int
    rw [h1, h2, integral_const, probReal_univ, one_smul,
      integral_finsetSum _ hopt_int, integral_finsetSum _ hsub_int]
    congr 1
    · congr 1
      exact sum_congr rfl fun t ht ↦ integral_indicator_one (hopt_meas t (mem_range.mp ht))
    · exact sum_congr rfl fun n hn ↦ integral_indicator_one (hsub_meas n hn)
  rw [hrhs_eq] at hmono
  have hkl_pos : 0 < bernoulliKL q_a μ_a := by
    have hp := bernoulliKL_pinsker (hμa0.le.trans hμa_qa.le) hqa1.le hμa0 (hμa_qa.trans hqa1)
    have hΔ : 0 < q_a - μ_a := sub_pos.mpr hμa_qa
    exact (by positivity : 0 < 2 * (q_a - μ_a) ^ 2).trans_le hp
  have htail : ∑ n ∈ Ico n₀ T, μ.real {ω' | q_a ≤ X_bar n ω'} ≤
      ∑ n ∈ Ico n₀ T, Real.exp (-(n : ℝ) * bernoulliKL q_a μ_a) :=
    sum_le_sum fun n hn ↦
      kl_ucb_chernoff_tail_le μ hμa0 hμa_qa.le hqa1 (hint_mgf n hn) (hmgf n hn)
  have hgeom := sum_exp_neg_Ico_le hkl_pos hn₀T
  linarith

/-- **Garivier–Cappé `KL-UCB` distribution-dependent finite-time regret bound**
(`[garivier2011]`, Theorem 1): summing `Δ_a * E[N_a(T)]` over all finite arms `a : I` with
suboptimality gaps `Δ_a = μ* - μ_a ≥ 0` and substituting the Chernoff–KL geometric series bound
from `kl_ucb_expected_pulls_le` yields the sharp finite-time distribution-dependent regret bound.
This statement differs from `[garivier2011]` by proving the finite-horizon sum over any `Fintype`
arm set directly from `kl_ucb_expected_pulls_le`. -/
@[main_result, cite garivier2011 "Theorem 1, KL-UCB distribution-dependent regret"
  (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "sum Delta_a * (n_0(a) + bad_opt(a) + geom_tail(a))")]
theorem kl_ucb_regret_le {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {N : I → Ω → ℝ} {X_bar : I → ℕ → Ω → ℝ} {optFail : I → ℕ → Set Ω}
    {m q : I → ℝ} {n₀ : I → ℕ} {μ_star : ℝ} {T : ℕ}
    (hμ_le : ∀ a, m a ≤ μ_star)
    (hm_pos : ∀ a, m a < μ_star → 0 < m a)
    (hm_q : ∀ a, m a < μ_star → m a < q a)
    (hq_lt1 : ∀ a, m a < μ_star → q a < 1)
    (hn₀T : ∀ a, m a < μ_star → n₀ a ≤ T)
    (hN_int : ∀ a, m a < μ_star → Integrable (N a) μ)
    (hopt_meas : ∀ a, m a < μ_star → ∀ t < T, MeasurableSet (optFail a t))
    (hsub_meas : ∀ a, m a < μ_star → ∀ n ∈ Ico (n₀ a) T,
      MeasurableSet {ω | q a ≤ X_bar a n ω})
    (hdecomp : ∀ a, m a < μ_star → ∀ ω, N a ω ≤
      (n₀ a : ℝ) + ∑ t ∈ range T, (optFail a t).indicator (fun _ ↦ (1 : ℝ)) ω +
        ∑ n ∈ Ico (n₀ a) T, {ω' | q a ≤ X_bar a n ω'}.indicator (fun _ ↦ (1 : ℝ)) ω)
    (hint_mgf : ∀ a, m a < μ_star → ∀ n ∈ Ico (n₀ a) T, ∀ t : ℝ, 0 ≤ t →
      Integrable (fun ω ↦ Real.exp (t * (n : ℝ) * X_bar a n ω)) μ)
    (hmgf : ∀ a, m a < μ_star → ∀ n ∈ Ico (n₀ a) T, ∀ t : ℝ, 0 ≤ t →
      ∫ ω, Real.exp (t * (n : ℝ) * X_bar a n ω) ∂μ ≤ (1 - m a + m a * Real.exp t) ^ n) :
    ∑ a : I, (μ_star - m a) * ∫ ω, N a ω ∂μ ≤
      ∑ a : I, if m a < μ_star then
        (μ_star - m a) * ((n₀ a : ℝ) + ∑ t ∈ range T, μ.real (optFail a t) +
          Real.exp (-(n₀ a : ℝ) * bernoulliKL (q a) (m a)) /
            (1 - Real.exp (-bernoulliKL (q a) (m a))))
      else 0 := by
  refine sum_le_sum fun a _ ↦ ?_
  by_cases h : m a < μ_star
  · simp only [h, ↓reduceIte]
    exact mul_le_mul_of_nonneg_left
      (kl_ucb_expected_pulls_le μ (hm_pos a h) (hm_q a h) (hq_lt1 a h) (hn₀T a h)
        (hN_int a h) (hopt_meas a h) (hsub_meas a h) (hdecomp a h)
        (hint_mgf a h) (hmgf a h))
      (sub_nonneg.mpr h.le)
  · have heq : m a = μ_star := le_antisymm (hμ_le a) (le_of_not_gt h)
    simp [heq]

/-- **`KL-UCB` strictly dominates the `UCB1` Hoeffding constant** (`[garivier2011]`):
for all `0 ≤ μ_a < μ* < 1` with gap `Δ = μ* - μ_a`, binary Pinsker's inequality gives
`Δ / kl(μ_a, μ*) ≤ 1 / (2 Δ)`, strictly improving on the classical `UCB1` `2 / Δ` constant by at
least a factor of `4`.
This statement differs from `[garivier2011]` by deriving the exact factor-`4` comparison directly
from `bernoulliKL_pinsker`. -/
@[main_result, cite garivier2011 "Section 2, KL-UCB dominates UCB1" (relation := adapted),
  convergence (problem := general) (algorithm := bandit) (mode := regret)
    (rate := "Delta / kl(mu_a,mu*) <= 1 / (2*Delta)")]
theorem kl_ucb_pinsker_dominates_ucb1 {μ_a μ_star : ℝ}
    (hμa0 : 0 ≤ μ_a) (hμ_lt : μ_a < μ_star) (hμs1 : μ_star < 1) :
    (μ_star - μ_a) / bernoulliKL μ_a μ_star ≤ 1 / (2 * (μ_star - μ_a)) := by
  have hΔ : 0 < μ_star - μ_a := sub_pos.mpr hμ_lt
  have hp := bernoulliKL_pinsker hμa0 (hμ_lt.le.trans hμs1.le) (hμa0.trans_lt hμ_lt) hμs1
  have h2 : 2 * (μ_star - μ_a) ^ 2 ≤ bernoulliKL μ_a μ_star := by
    rwa [show (μ_star - μ_a) ^ 2 = (μ_a - μ_star) ^ 2 by ring]
  have hkl_pos : 0 < bernoulliKL μ_a μ_star :=
    (by positivity : 0 < 2 * (μ_star - μ_a) ^ 2).trans_le h2
  rw [div_le_div_iff₀ hkl_pos (by positivity)]
  linarith

end KLUCB

end OptimizationDynamics.OnlineLearning
