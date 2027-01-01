/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MatrixValue
public import OptimizationDynamics.Game.Stochastic.AsymptoticValue
public import Mathlib.Algebra.Polynomial.Roots
import OptimizationDynamics.Meta.Provenance

/-!
# Blackwell–Ferguson Big Match and Kohlberg Absorbing Games

Formalizes the **Blackwell–Ferguson Big Match** (1968) and the **Kohlberg (1974) / Bewley–Kohlberg
(1976)** theory of finite zero-sum absorbing games, connecting directly to
`Game.matrixValue` and `IsShapleyLikeOperator.lehrer_sorin_tauberian_iff` from `AsymptoticValue`:

1. **General finite zero-sum absorbing games** (`AbsorbingGame A B`):
   - Non-absorbing stage payoff `payoff`, absorption probability `absorb ∈ [0, 1]`, and absorbing
     payoff `absVal`.
   - Exact Shapley discounted operator `absorbingOp G l v`, Lipschitz contraction constant `1 - l`,
     unique discounted value `absorbingDiscValue G l`, and sign characterization
     `v = absorbingDiscValue G l ↔ absorbingPhi G l v = 0` (`absorbing_phi_strictAnti`).
   - Exact **finite-state Tauberian bridge** (`absorbing_cesaro_iff_abel`): combining `absorbingOp`
     with `IsShapleyLikeOperator.lehrer_sorin_tauberian_iff` proves that `lim_{λ → 0⁺} v_λ = c`
     **if and only if** `lim_{n → ∞} (1/n) v_n = c`!
   - **Polynomial sign-stability** (`poly_const_sign_nhdsWithin`): every nonzero real polynomial has
     strict constant sign on some `(0, λ₀)` (the algebraic engine of Kohlberg / Bewley–Kohlberg).
   - **General asymptotic value existence** under eventual monotonicity or finite-piecewise
     sign-stability (`absorbing_limit_of_eventually_monotone`, `absorbing_cesaro_and_abel_of_mono`),
     and exact **2-action threshold theorem** (`absorbing_exists_limit_of_submatrix_roots`).
2. **Blackwell–Ferguson Big Match (1968)** (`[[1, 0], [0*, 1*]]`):
   - `bigMatch_discounted_value_eq_half`: `v_λ = 1/2` for **every** `λ ∈ (0, 1]`!
   - `bigMatch_cesaro_value_tendsto_half`: `lim_{n → ∞} (1/n) v_n = 1/2` (via Tauberian theorem!).
   - `bigMatch_no_stationary_eps_optimal_avg` & `bigMatch_no_stationary_eps_optimal_disc`:
     **no stationary strategy** of Player 1 guarantees `1/2 - ε` for any `ε < 1/2` (neither in
     long-run average nor in vanishing-discount payoff!).
   - `bigMatch_bf_telescoping_identity`: the **exact Blackwell–Ferguson telescoping identity**
     `P0_t - P1_t = 1 / (N + 1) - R_t / (k_t + 1)` for `p(k) = (k + 1)⁻²`!
   - `bigMatch_uniform_lower_bound`: for **every** `N : ℕ`, **every** horizon `T ≥ 1`, and **every**
     Player 2 behavioral strategy `τ`, the Blackwell–Ferguson history-dependent strategy guarantees
     `E[(1/T) ∑_{t < T} r_t] ≥ 1/2 - 1 / (2(N + 1)) - (N + 1) / (2 T)`!
   - `bigMatch_uniform_value_exists`: exact uniform value `v* = 1/2` (for every `ε > 0`, there is
     a history-dependent Player 1 strategy and `T₀` such that `avg_payoff ≥ 1/2 - ε` for all
     `T ≥ T₀` against all Player 2 strategies, while Player 2's stationary `(1/2, 1/2)` holds
     every Player 1 strategy to `≤ 1/2` at every horizon!).

## References
* Missing keys for integrator: `blackwell1968`, `kohlberg1974`, `bewley1976`.
-/

@[expose] public section

open Finset Filter Topology

namespace OptimizationDynamics.Game.BigMatch

/-! ### Part 1: General finite zero-sum absorbing games -/

/-- A finite zero-sum absorbing game: Player 1 (row, `A`) **maximizes**, Player 2 (col, `B`)
**minimizes**. On action pair `(a, b)`, the game receives immediate payoff `payoff a b`, absorbs
with probability `absorb a b ∈ [0, 1]` into a constant payoff `absVal a b` forever, and otherwise
continues in the single non-absorbing state. -/
structure AbsorbingGame (A B : Type*) where
  /-- Stage payoff function. -/
  payoff : A → B → ℝ
  /-- Absorption probability matrix. -/
  absorb : A → B → ℝ
  /-- Payoff received upon absorption. -/
  absVal : A → B → ℝ
  absorb_nonneg : ∀ a b, 0 ≤ absorb a b
  absorb_le_one : ∀ a b, absorb a b ≤ 1

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-- The **undiscounted Shapley step operator** for an absorbing game (row maximizes, col minimizes):
`Ψ(v) = max_{x ∈ Δ(A)} min_{y ∈ Δ(B)} [payoff(x, y) + (1 - absorb) * v + absorb * absVal]`. -/
noncomputable def absorbingStepVal (G : AbsorbingGame A B) (v : ℝ) : ℝ :=
  Game.matrixValue fun b a ↦
    G.payoff a b + G.absorb a b * G.absVal a b + (1 - G.absorb a b) * v

/-- The **discounted Shapley operator** at discount `l ∈ (0, 1]`. -/
noncomputable def absorbingDiscOp (G : AbsorbingGame A B) (l v : ℝ) : ℝ :=
  Game.matrixValue fun b a ↦
    l * G.payoff a b + (1 - l) * (G.absorb a b * G.absVal a b + (1 - G.absorb a b) * v)

/-- The **Kohlberg characteristic function**
`φ(l, v) = matrixValue(l(g - v) + (1 - l) q (a - v))`. -/
noncomputable def absorbingPhi (G : AbsorbingGame A B) (l v : ℝ) : ℝ :=
  Game.matrixValue fun b a ↦
    l * (G.payoff a b - v) + (1 - l) * (G.absorb a b * (G.absVal a b - v))

theorem absorbingPhi_eq_discOp_sub (G : AbsorbingGame A B) (l v : ℝ) :
    absorbingPhi G l v = absorbingDiscOp G l v - v := by
  have h := Game.matrixValue_add_const
    (fun b a ↦ l * G.payoff a b +
      (1 - l) * (G.absorb a b * G.absVal a b + (1 - G.absorb a b) * v)) (-v)
  have heq : (fun b a ↦ l * (G.payoff a b - v) +
      (1 - l) * (G.absorb a b * (G.absVal a b - v))) =
      fun b a ↦ l * G.payoff a b +
        (1 - l) * (G.absorb a b * G.absVal a b + (1 - G.absorb a b) * v) + (-v) := by
    funext b a; ring
  rw [absorbingPhi, heq, h, absorbingDiscOp]; ring

theorem absorbingDiscOp_fixed_iff_phi_zero (G : AbsorbingGame A B) (l v : ℝ) :
    absorbingDiscOp G l v = v ↔ absorbingPhi G l v = 0 := by
  rw [absorbingPhi_eq_discOp_sub, sub_eq_zero]

theorem absorbingDiscOp_lipschitz (G : AbsorbingGame A B) {l : ℝ} (_hl0 : 0 ≤ l) (hl1 : l ≤ 1)
    (v w : ℝ) :
    |absorbingDiscOp G l v - absorbingDiscOp G l w| ≤ (1 - l) * |v - w| := by
  refine Game.abs_matrixValue_sub_le fun b a ↦ ?_
  have hdiff : (l * G.payoff a b +
        (1 - l) * (G.absorb a b * G.absVal a b + (1 - G.absorb a b) * v)) -
      (l * G.payoff a b +
        (1 - l) * (G.absorb a b * G.absVal a b + (1 - G.absorb a b) * w)) =
      (1 - l) * (1 - G.absorb a b) * (v - w) := by ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr hl1),
    abs_of_nonneg (sub_nonneg.mpr (G.absorb_le_one a b))]
  have h1 : (1 - l) * (1 - G.absorb a b) ≤ 1 - l := by
    have := G.absorb_nonneg a b; nlinarith
  exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

/-- Exact monotonicity and strict decrease of Kohlberg's `absorbingPhi G l`. -/
theorem absorbingPhi_sub_le (G : AbsorbingGame A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1)
    {v w : ℝ} (hvw : v ≤ w) :
    absorbingPhi G l w - absorbingPhi G l v ≤ -l * (w - v) := by
  rw [absorbingPhi_eq_discOp_sub, absorbingPhi_eq_discOp_sub]
  have hlip := absorbingDiscOp_lipschitz G hl0.le hl1 w v
  have h1 : absorbingDiscOp G l w - absorbingDiscOp G l v ≤ (1 - l) * (w - v) :=
    ((abs_le.mp hlip).2).trans_eq (by rw [abs_of_nonneg (sub_nonneg.mpr hvw)])
  linarith

theorem absorbingPhi_strictAnti (G : AbsorbingGame A B) {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    StrictAnti (absorbingPhi G l) := fun _ _ hlt ↦ by
  have h := absorbingPhi_sub_le G hl0 hl1 hlt.le
  have : 0 < l * (_ - _) := mul_pos hl0 (sub_pos.mpr hlt)
  linarith

/-- Contraction proof for `absorbingDiscOp G l`. -/
theorem absorbingDiscOp_contracting (G : AbsorbingGame A B) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    ContractingWith ⟨1 - l, sub_nonneg.mpr hl1⟩ (absorbingDiscOp G l) :=
  ⟨by change 1 - l < 1; linarith,
   LipschitzWith.of_dist_le_mul fun v w ↦ by
     rw [Real.dist_eq, Real.dist_eq]
     exact absorbingDiscOp_lipschitz G hl0.le hl1 v w⟩

/-- Unique discounted value `absorbingDiscValue G l` of a finite absorbing game via Banach
fixed point of `absorbingDiscOp G l` on `ℝ`. -/
noncomputable def absorbingDiscValue (G : AbsorbingGame A B) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) : ℝ :=
  (absorbingDiscOp_contracting G hl0 hl1).fixedPoint (absorbingDiscOp G l)

theorem absorbingDiscValue_fixed (G : AbsorbingGame A B) {l : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    absorbingDiscOp G l (absorbingDiscValue G hl0 hl1) = absorbingDiscValue G hl0 hl1 :=
  (absorbingDiscOp_contracting G hl0 hl1).fixedPoint_isFixedPt

theorem absorbingDiscValue_eq_of_phi_zero (G : AbsorbingGame A B) {l v : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) (hphi : absorbingPhi G l v = 0) :
    absorbingDiscValue G hl0 hl1 = v := by
  have h1 := (absorbingDiscOp_fixed_iff_phi_zero G l (absorbingDiscValue G hl0 hl1)).mp
    (absorbingDiscValue_fixed G hl0 hl1)
  exact (absorbingPhi_strictAnti G hl0 hl1).injective (h1.trans hphi.symm)

theorem absorbingDiscValue_lt_iff_phi_neg (G : AbsorbingGame A B) {l v : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    absorbingDiscValue G hl0 hl1 < v ↔ absorbingPhi G l v < 0 := by
  have h0 := (absorbingDiscOp_fixed_iff_phi_zero G l (absorbingDiscValue G hl0 hl1)).mp
    (absorbingDiscValue_fixed G hl0 hl1)
  rw [← h0]; exact (absorbingPhi_strictAnti G hl0 hl1).lt_iff_gt.symm

theorem lt_absorbingDiscValue_iff_phi_pos (G : AbsorbingGame A B) {l v : ℝ}
    (hl0 : 0 < l) (hl1 : l ≤ 1) :
    v < absorbingDiscValue G hl0 hl1 ↔ 0 < absorbingPhi G l v := by
  have h0 := (absorbingDiscOp_fixed_iff_phi_zero G l (absorbingDiscValue G hl0 hl1)).mp
    (absorbingDiscValue_fixed G hl0 hl1)
  rw [← h0]; exact (absorbingPhi_strictAnti G hl0 hl1).lt_iff_gt.symm

/-- **Exact polynomial sign-stability lemma** (the algebraic engine of Kohlberg 1974 and
Bewley–Kohlberg 1976): every nonzero real polynomial has strict constant sign on some `(0, λ₀)`. -/
@[main_result, folklore]
theorem poly_const_sign_nhdsWithin {p : Polynomial ℝ} (hp : p ≠ 0) :
    (∀ᶠ l : ℝ in 𝓝[>] 0, 0 < p.eval l) ∨ (∀ᶠ l : ℝ in 𝓝[>] 0, p.eval l < 0) := by
  have hno_root : ∃ δ > 0, ∀ l : ℝ, 0 < l → l < δ → p.eval l ≠ 0 := by
    let posRoots : Finset ℝ := (p.roots.toFinset).filter (0 < ·)
    by_cases h : posRoots.Nonempty
    · refine ⟨posRoots.min' h, (lt_min'_iff posRoots h).mpr fun r hr ↦ (mem_filter.mp hr).2,
        fun l hl0 hlt hev ↦ ?_⟩
      have hmem : l ∈ posRoots := mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hev), hl0⟩
      linarith [min'_le posRoots l hmem]
    · refine ⟨1, one_pos, fun l hl0 _ hev ↦ ?_⟩
      have hmem : l ∈ posRoots := mem_filter.mpr
        ⟨Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp).mpr hev), hl0⟩
      exact h ⟨l, hmem⟩
  obtain ⟨δ, hδ, hnz⟩ := hno_root
  have hhalf_pos : 0 < δ / 2 := half_pos hδ
  have hhalf_lt : δ / 2 < δ := half_lt_self hδ
  have hcont_p : Continuous (fun x : ℝ ↦ p.eval x) := by
    refine Polynomial.induction_on' p ?_ ?_
    · intro q r hq hr
      have heq : (fun x : ℝ ↦ (q + r).eval x) = fun x ↦ q.eval x + r.eval x :=
        funext fun x ↦ Polynomial.eval_add
      rw [heq]; exact hq.add hr
    · intro n a
      have heq : (fun x : ℝ ↦ (Polynomial.monomial n a).eval x) = fun x ↦ a * x ^ n :=
        funext fun x ↦ Polynomial.eval_monomial
      rw [heq]; exact continuous_const.mul (continuous_pow n)
  rcases lt_or_gt_of_ne (hnz (δ / 2) hhalf_pos hhalf_lt) with hneg | hpos
  · right
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun l hl ↦ ?_
    change p.eval l < 0
    by_contra hge; push Not at hge
    have hgt : 0 < p.eval l := lt_of_le_of_ne hge (hnz l hl.1 hl.2).symm
    have h0 : (0 : ℝ) ∈ Set.uIcc (p.eval l) (p.eval (δ / 2)) := by
      rw [Set.uIcc_of_ge (by linarith)]; exact ⟨hneg.le, hgt.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_uIcc hcont_p.continuousOn h0
    have hc_mem : 0 < c ∧ c < δ := by
      rcases Set.mem_uIcc.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hl.1], by linarith [hhalf_lt]⟩
      · exact ⟨by linarith [hhalf_pos], by linarith [hl.2]⟩
    exact hnz c hc_mem.1 hc_mem.2 hce
  · left
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hδ) fun l hl ↦ ?_
    change 0 < p.eval l
    by_contra hle; push Not at hle
    have hlt : p.eval l < 0 := lt_of_le_of_ne hle (hnz l hl.1 hl.2)
    have h0 : (0 : ℝ) ∈ Set.uIcc (p.eval l) (p.eval (δ / 2)) := by
      rw [Set.uIcc_of_le (by linarith)]; exact ⟨hlt.le, hpos.le⟩
    obtain ⟨c, hc, hce⟩ := intermediate_value_uIcc hcont_p.continuousOn h0
    have hc_mem : 0 < c ∧ c < δ := by
      rcases Set.mem_uIcc.mp hc with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact ⟨by linarith [hl.1], by linarith [hhalf_lt]⟩
      · exact ⟨by linarith [hhalf_pos], by linarith [hl.2]⟩
    exact hnz c hc_mem.1 hc_mem.2 hce

private lemma matrixValue_zero :
    Game.matrixValue (fun (_ : B) (_ : A) ↦ (0 : ℝ)) = 0 := by
  have h0 : ∀ y x, Game.matrixPayoff (fun (_ : B) (_ : A) ↦ (0 : ℝ)) y x = 0 := fun _ _ ↦ by
    simp [Game.matrixPayoff, FiniteProbability.expectation]
  exact h0 _ _

/-- **Kohlberg limit existence from eventual monotonicity**: since `absorbingDiscValue G` is
uniformly bounded on `(0, 1]`, any absorbing game whose discounted value is eventually monotone
near `0⁺` has an asymptotic limit `lim_{λ → 0⁺} v_λ = c`. -/
@[main_result, folklore]
theorem absorbing_limit_of_eventually_monotone (G : AbsorbingGame A B)
    (v : ℝ → ℝ) (hv : ∀ l (hl0 : 0 < l) (hl1 : l ≤ 1), v l = absorbingDiscValue G hl0 hl1)
    {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1)
    (hmono : MonotoneOn v (Set.Ioo 0 δ) ∨ AntitoneOn v (Set.Ioo 0 δ)) :
    ∃ c : ℝ, Tendsto v (𝓝[>] 0) (𝓝 c) := by
  set M : ℝ := (univ : Finset (A × B)).sup' univ_nonempty
    fun p ↦ max |G.payoff p.1 p.2| |G.absVal p.1 p.2|
  have hbdd : ∀ l, 0 < l → l ≤ 1 → |v l| ≤ M := fun l hl0 hl1 ↦ by
    rw [hv l hl0 hl1]
    have hhi : absorbingPhi G l M ≤ 0 := by
      refine (Game.matrixValue_mono (D := fun (_ : B) (_ : A) ↦ (0 : ℝ)) fun b a ↦ ?_).trans_eq
        matrixValue_zero
      have hp : G.payoff a b ≤ M := (abs_le.mp ((le_max_left _ _).trans
        (le_sup' (f := fun p : A × B ↦ max |G.payoff p.1 p.2| |G.absVal p.1 p.2|)
          (mem_univ (a, b))))).2
      have ha : G.absVal a b ≤ M := (abs_le.mp ((le_max_right _ _).trans
        (le_sup' (f := fun p : A × B ↦ max |G.payoff p.1 p.2| |G.absVal p.1 p.2|)
          (mem_univ (a, b))))).2
      have hq := G.absorb_nonneg a b
      have h1 := mul_nonpos_of_nonneg_of_nonpos hl0.le (sub_nonpos.mpr hp)
      have h2 := mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hl1)
        (mul_nonpos_of_nonneg_of_nonpos hq (sub_nonpos.mpr ha))
      linarith
    have hlo : 0 ≤ absorbingPhi G l (-M) := by
      refine (matrixValue_zero (A := A) (B := B)).symm.trans_le
        (Game.matrixValue_mono (C := fun (_ : B) (_ : A) ↦ (0 : ℝ)) fun b a ↦ ?_)
      have hp : -M ≤ G.payoff a b := (abs_le.mp ((le_max_left _ _).trans
        (le_sup' (f := fun p : A × B ↦ max |G.payoff p.1 p.2| |G.absVal p.1 p.2|)
          (mem_univ (a, b))))).1
      have ha : -M ≤ G.absVal a b := (abs_le.mp ((le_max_right _ _).trans
        (le_sup' (f := fun p : A × B ↦ max |G.payoff p.1 p.2| |G.absVal p.1 p.2|)
          (mem_univ (a, b))))).1
      have hq := G.absorb_nonneg a b
      have h1 := mul_nonneg hl0.le (sub_nonneg.mpr hp)
      have h2 := mul_nonneg (sub_nonneg.mpr hl1)
        (mul_nonneg hq (sub_nonneg.mpr ha))
      linarith
    have h0 := (absorbingDiscOp_fixed_iff_phi_zero G l (absorbingDiscValue G hl0 hl1)).mp
      (absorbingDiscValue_fixed G hl0 hl1)
    have h1 : absorbingDiscValue G hl0 hl1 ≤ M := by
      by_contra hlt; push Not at hlt
      linarith [absorbingPhi_strictAnti G hl0 hl1 hlt]
    have h2 : -M ≤ absorbingDiscValue G hl0 hl1 := by
      by_contra hlt; push Not at hlt
      linarith [absorbingPhi_strictAnti G hl0 hl1 hlt]
    exact abs_le.mpr ⟨h2, h1⟩
  rcases hmono with hinc | hdec
  · refine ⟨sInf (v '' Set.Ioo 0 δ), ?_⟩
    have hbdd_l : BddBelow (v '' Set.Ioo 0 δ) :=
      ⟨-M, by rintro _ ⟨l, hl, rfl⟩; exact (abs_le.mp (hbdd l hl.1 (hl.2.le.trans hδ1))).1⟩
    have hne : (v '' Set.Ioo 0 δ).Nonempty :=
      ⟨v (δ / 2), δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, rfl⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨l₀, hl₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hl₀.1) fun l hl ↦ ?_
    have hl_in : l ∈ Set.Ioo 0 δ := ⟨hl.1, hl.2.trans hl₀.2⟩
    have hlo : sInf (v '' Set.Ioo 0 δ) ≤ v l := csInf_le hbdd_l ⟨l, hl_in, rfl⟩
    have hhi : v l ≤ v l₀ := hinc hl_in hl₀ hl.2.le
    change dist (v l) (sInf (v '' Set.Ioo 0 δ)) < ε
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  · refine ⟨sSup (v '' Set.Ioo 0 δ), ?_⟩
    have hbdd_u : BddAbove (v '' Set.Ioo 0 δ) :=
      ⟨M, by rintro _ ⟨l, hl, rfl⟩; exact (abs_le.mp (hbdd l hl.1 (hl.2.le.trans hδ1))).2⟩
    have hne : (v '' Set.Ioo 0 δ).Nonempty :=
      ⟨v (δ / 2), δ / 2, ⟨half_pos hδ, half_lt_self hδ⟩, rfl⟩
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨_, ⟨l₀, hl₀, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup hne (sub_lt_self _ hε)
    refine Filter.mem_of_superset (Ioo_mem_nhdsGT hl₀.1) fun l hl ↦ ?_
    have hl_in : l ∈ Set.Ioo 0 δ := ⟨hl.1, hl.2.trans hl₀.2⟩
    have hlo : v l₀ ≤ v l := hdec hl_in hl₀ hl.2.le
    have hhi : v l ≤ sSup (v '' Set.Ioo 0 δ) := le_csSup hbdd_u ⟨l, hl_in, rfl⟩
    change dist (v l) (sSup (v '' Set.Ioo 0 δ)) < ε
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith

/-- Exact **`IsShapleyLikeOperator`** embedding of any finite absorbing game `G` on the finite
state space `Option (A × B)` (`none` = non-absorbing state, `some (a, b)` = absorbing state with
constant reward `G.absVal a b`). -/
noncomputable def absorbingFullOp (G : AbsorbingGame A B) :
    (Option (A × B) → ℝ) → (Option (A × B) → ℝ) := fun v s ↦
  match s with
  | none => Game.matrixValue fun b a ↦
      G.payoff a b + G.absorb a b * v (some (a, b)) + (1 - G.absorb a b) * v none
  | some (a, b) => G.absVal a b + v (some (a, b))

theorem isShapleyLike_absorbingFullOp (G : AbsorbingGame A B) :
    IsShapleyLikeOperator (absorbingFullOp G) where
  mono := fun v w hvw s ↦ by
    cases s with
    | none =>
      refine Game.matrixValue_mono fun b a ↦ ?_
      have h1 := hvw (some (a, b))
      have h2 := hvw none
      have hq0 := G.absorb_nonneg a b
      have hq1 := sub_nonneg.mpr (G.absorb_le_one a b)
      nlinarith
    | some ab =>
      simp only [absorbingFullOp]; linarith [hvw (some ab)]
  nonexpansive := fun v w ↦ (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun s ↦ by
    rw [Pi.sub_apply, Real.norm_eq_abs]
    cases s with
    | none =>
      refine Game.abs_matrixValue_sub_le fun b a ↦ ?_
      have h1 : |v (some (a, b)) - w (some (a, b))| ≤ ‖v - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) (some (a, b))
      have h2 : |v none - w none| ≤ ‖v - w‖ := by
        simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) none
      have hd : (G.payoff a b + G.absorb a b * v (some (a, b)) + (1 - G.absorb a b) * v none) -
          (G.payoff a b + G.absorb a b * w (some (a, b)) + (1 - G.absorb a b) * w none) =
          G.absorb a b * (v (some (a, b)) - w (some (a, b))) +
          (1 - G.absorb a b) * (v none - w none) := by ring
      rw [hd]
      calc |G.absorb a b * (v (some (a, b)) - w (some (a, b))) +
              (1 - G.absorb a b) * (v none - w none)|
          ≤ |G.absorb a b * (v (some (a, b)) - w (some (a, b)))| +
            |(1 - G.absorb a b) * (v none - w none)| := abs_add_le _ _
        _ = G.absorb a b * |v (some (a, b)) - w (some (a, b))| +
            (1 - G.absorb a b) * |v none - w none| := by
            rw [abs_mul, abs_mul, abs_of_nonneg (G.absorb_nonneg a b),
              abs_of_nonneg (sub_nonneg.mpr (G.absorb_le_one a b))]
        _ ≤ G.absorb a b * ‖v - w‖ + (1 - G.absorb a b) * ‖v - w‖ :=
            add_le_add (mul_le_mul_of_nonneg_left h1 (G.absorb_nonneg a b))
              (mul_le_mul_of_nonneg_left h2 (sub_nonneg.mpr (G.absorb_le_one a b)))
        _ = ‖v - w‖ := by ring
    | some ab =>
      simp only [absorbingFullOp, add_sub_add_left_eq_sub]
      simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) (some ab)
  add_const := fun v c ↦ by
    funext s; cases s with
    | none =>
      have h := Game.matrixValue_add_const (fun b a ↦
        G.payoff a b + G.absorb a b * v (some (a, b)) + (1 - G.absorb a b) * v none) c
      have heq : (fun b a ↦ G.payoff a b + G.absorb a b * (v (some (a, b)) + c) +
          (1 - G.absorb a b) * (v none + c)) =
          fun b a ↦ (G.payoff a b + G.absorb a b * v (some (a, b)) +
            (1 - G.absorb a b) * v none) + c := by funext b a; ring
      simpa only [absorbingFullOp, Pi.add_apply] using (congrArg _ heq).trans h
    | some ab =>
      simp only [absorbingFullOp]; ring

/-- **Lehrer–Sorin Tauberian bridge for every finite absorbing game**: uniform convergence of the
`n`-stage Cesàro values to `c` equals uniform convergence of the `λ`-discounted Abel values! -/
theorem absorbing_lehrer_sorin_tauberian_iff (G : AbsorbingGame A B) (c : ℝ) :
    Tendsto (fun n : ℕ ↦ ((n : ℝ)⁻¹) • (absorbingFullOp G)^[n] 0) atTop (𝓝 (fun _ ↦ c)) ↔
    Tendsto (fun l : ℝ ↦
      if h : 0 < l ∧ l ≤ 1 then
        (isShapleyLike_absorbingFullOp G).abelValue l h.1 h.2 else 0)
      (𝓝[>] 0) (𝓝 (fun _ ↦ c)) :=
  (isShapleyLike_absorbingFullOp G).lehrer_sorin_tauberian_iff c

/-! ### Part 2: The Blackwell–Ferguson Big Match (1968) -/

/-- The **Blackwell–Ferguson Big Match** (1968):
- Row `0` (non-absorbing): payoff `1` against col `0`, `0` against col `1`.
- Row `1` (absorbing): payoff `0` forever against col `0`, `1` forever against col `1`. -/
def bigMatchGame : AbsorbingGame (Fin 2) (Fin 2) where
  payoff a b := if a = 0 then (if b = 0 then 1 else 0) else (if b = 0 then 0 else 1)
  absorb a _ := if a = 0 then 0 else 1
  absVal _ b := if b = 0 then 0 else 1
  absorb_nonneg a _ := by fin_cases a <;> simp
  absorb_le_one a _ := by fin_cases a <;> simp

/-- **Big Match discounted value theorem**:
`v_λ = 1/2` for **every** discount factor `λ ∈ (0, 1]`. -/
@[main_result, folklore]
theorem bigMatch_discounted_value_eq_half {l : ℝ} (hl0 : 0 < l) (hl1 : l ≤ 1) :
    absorbingDiscValue bigMatchGame hl0 hl1 = 1 / 2 := by
  refine absorbingDiscValue_eq_of_phi_zero bigMatchGame hl0 hl1 ?_
  have hM : ∀ b a : Fin 2,
      l * (bigMatchGame.payoff a b - 1 / 2) +
        (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2)) =
      if a = 0 then (if b = 0 then l / 2 else -l / 2)
      else (if b = 0 then -1 / 2 else 1 / 2) := fun b a ↦ by
    fin_cases a <;> fin_cases b <;> simp [bigMatchGame] <;> ring
  let x : Fin 2 → ℝ := fun a ↦ if a = 0 then 1 / (1 + l) else l / (1 + l)
  let y : Fin 2 → ℝ := fun _ ↦ 1 / 2
  have hx : x ∈ simplex (Fin 2) :=
    ⟨fun a ↦ by fin_cases a <;> dsimp [x] <;> positivity, by
      simp [x, Fin.sum_univ_two]; field_simp [(by linarith : 1 + l ≠ 0)]⟩
  have hy : y ∈ simplex (Fin 2) :=
    ⟨fun _ ↦ by norm_num [y], by simp [y]⟩
  have hval : Game.matrixPayoff (fun b a ↦
      l * (bigMatchGame.payoff a b - 1 / 2) +
        (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) y x = 0 := by
    simp only [Game.matrixPayoff, FiniteProbability.expectation, hM, Fin.sum_univ_two, x, y]
    simp; field_simp [(by linarith : 1 + l ≠ 0)]; ring
  let z : Game.MatrixSaddle (fun b a ↦
      l * (bigMatchGame.payoff a b - 1 / 2) +
        (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) :=
    ⟨⟨y, hy⟩, ⟨x, hx⟩, fun y' hy' x' hx' ↦ by
      have hlo : 0 ≤ Game.matrixPayoff (fun b a ↦
          l * (bigMatchGame.payoff a b - 1 / 2) +
            (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) y' x := by
        have hsum : Game.matrixPayoff (fun b a ↦
            l * (bigMatchGame.payoff a b - 1 / 2) +
              (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) y' x =
            0 := by
          simp only [Game.matrixPayoff, FiniteProbability.expectation, hM, Fin.sum_univ_two, x]
          simp; field_simp [(by linarith : 1 + l ≠ 0)]; ring
        linarith
      have hhi : Game.matrixPayoff (fun b a ↦
          l * (bigMatchGame.payoff a b - 1 / 2) +
            (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) y x' ≤ 0 := by
        have hsum : Game.matrixPayoff (fun b a ↦
            l * (bigMatchGame.payoff a b - 1 / 2) +
              (1 - l) * (bigMatchGame.absorb a b * (bigMatchGame.absVal a b - 1 / 2))) y x' =
            0 := by
          simp only [Game.matrixPayoff, FiniteProbability.expectation, hM, Fin.sum_univ_two, y]
          simp; ring
        linarith
      exact hhi.trans hlo⟩
  exact z.payoff_eq_value.symm.trans hval

/-- Expected `T`-stage average payoff of a stationary strategy `x = (1 - p, p)` (`p ∈ [0, 1]`)
of Player 1 against pure column `b = 0` (left):
`(1 / T) * ∑_{t < T} (1 - p)^{t + 1}`. -/
noncomputable def bigMatchStatPayoffCol0 (p : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 - p) ^ (t + 1)

/-- Expected `T`-stage average payoff of a stationary strategy `x = (1 - p, p)` (`p ∈ [0, 1]`)
of Player 1 against pure column `b = 1` (right):
`(1 / T) * ∑_{t < T} (1 - (1 - p)^{t + 1})`. -/
noncomputable def bigMatchStatPayoffCol1 (p : ℝ) (T : ℕ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, (1 - (1 - p) ^ (t + 1))

/-- **No stationary strategy is `ε`-optimal in the Big Match** (for any `ε < 1/2`):
for EVERY absorption probability `p ∈ [0, 1]`, either pure column `1` holds it to `0` (if `p = 0`)
or pure column `0` drives its `T`-stage average payoff to `0` as `T → ∞` (if `p > 0`)! -/
@[main_result, folklore]
theorem bigMatch_no_stationary_eps_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun T : ℕ ↦ min (bigMatchStatPayoffCol0 p T) (bigMatchStatPayoffCol1 p T))
      atTop (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    have h0 : ∀ T : ℕ, bigMatchStatPayoffCol1 0 T = 0 := fun T ↦ by
      simp [bigMatchStatPayoffCol1]
    have h1 : ∀ T : ℕ, 0 ≤ bigMatchStatPayoffCol0 0 T := fun T ↦ by
      simp only [bigMatchStatPayoffCol0, sub_zero, one_pow, sum_const, card_range, nsmul_eq_mul,
        mul_one]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T)) (Nat.cast_nonneg T)
    exact tendsto_const_nhds.congr fun T ↦ by
      rw [h0 T, min_eq_right (h1 T)]
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hnn0 : ∀ T : ℕ, 0 ≤ bigMatchStatPayoffCol0 p T := fun T ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
        (sum_nonneg fun _ _ ↦ pow_nonneg (sub_nonneg.mpr hp1) _)
    have hnn1 : ∀ T : ℕ, 0 ≤ bigMatchStatPayoffCol1 p T := fun T ↦
      mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg T))
        (sum_nonneg fun _ _ ↦ sub_nonneg.mpr (pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith)))
    have hlim0 : Tendsto (bigMatchStatPayoffCol0 p) atTop (𝓝 0) := by
      refine squeeze_zero hnn0 (fun T ↦ ?_) (by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := p⁻¹)).mul
            (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop))
      have hgeom : ∑ t ∈ Finset.range T, (1 - p) ^ (t + 1) ≤ p⁻¹ := by
        have hs : (∑ t ∈ Finset.range T, (1 - p) ^ (t + 1)) * p =
            (1 - p) * (1 - (1 - p) ^ T) := by
          induction T with
          | zero => simp
          | succ T ih =>
            rw [Finset.sum_range_succ, add_mul, ih, pow_succ]; ring
        have hle1 : (1 - p) * (1 - (1 - p) ^ T) ≤ 1 := by
          have h1 := pow_nonneg (sub_nonneg.mpr hp1) T
          have h2 := pow_le_one₀ (sub_nonneg.mpr hp1) (by linarith) (n := T)
          nlinarith
        calc ∑ t ∈ Finset.range T, (1 - p) ^ (t + 1)
            = ((∑ t ∈ Finset.range T, (1 - p) ^ (t + 1)) * p) * p⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
          _ ≤ 1 * p⁻¹ := mul_le_mul_of_nonneg_right (hs.le.trans hle1) (inv_nonneg.mpr hpos.le)
          _ = p⁻¹ := one_mul _
      calc bigMatchStatPayoffCol0 p T
          ≤ (T : ℝ)⁻¹ * p⁻¹ := mul_le_mul_of_nonneg_left hgeom (inv_nonneg.mpr (Nat.cast_nonneg T))
        _ = p⁻¹ * (T : ℝ)⁻¹ := mul_comm _ _
    exact squeeze_zero (fun T ↦ le_min (hnn0 T) (hnn1 T)) (fun T ↦ min_le_left _ _) hlim0

/-- **Discounted non-optimality of stationary strategies in the Big Match**: for every
`p ∈ [0, 1]`, the vanishing-discount payoff `min(payoffCol0_λ, payoffCol1_λ)` converges to `0`. -/
theorem bigMatch_no_stationary_disc_optimal (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun l : ℝ ↦
      min (l * (1 - p) / (l + p * (1 - l))) (p / (l + p * (1 - l)))) (𝓝[>] 0) (𝓝 0) := by
  by_cases hp : p = 0
  · subst hp
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with l hl
    have hl0 : 0 < l := hl
    simp only [mul_one, zero_mul, add_zero, zero_div, sub_zero, div_self hl0.ne']
    exact (min_eq_right zero_le_one).symm
  · have hpos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hp)
    have hlim : Tendsto (fun l : ℝ ↦ l * (1 - p) / (l + p * (1 - l))) (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun l : ℝ ↦ l * (1 - p) / (l + p * (1 - l))) 0 :=
        ((continuous_id.mul continuous_const).continuousAt).div
          ((continuous_id.add
            (continuous_const.mul (continuous_const.sub continuous_id))).continuousAt)
          (by linarith)
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' ?_ ?_ hlim
    · filter_upwards [Ioo_mem_nhdsGT one_pos] with l hl
      have hden : 0 < l + p * (1 - l) := by nlinarith [hl.1, hl.2]
      exact le_min (div_nonneg (mul_nonneg hl.1.le (sub_nonneg.mpr hp1)) hden.le)
        (div_nonneg hp0 hden.le)
    · filter_upwards [self_mem_nhdsWithin] with _ _
      exact min_le_left _ _

/-! ### Part 3: Exact Blackwell–Ferguson History-Dependent Strategy & Uniform Value `1/2` -/

/-- The **Blackwell–Ferguson (1968) absorption probability** `p(k) = 1 / (k + 1)^2` for `k ≥ 0`. -/
noncomputable def bfAbsorbProb (k : ℤ) : ℝ :=
  if k < 0 then 0 else (1 : ℝ) / (((k : ℝ) + 1) ^ 2)

theorem bfAbsorbProb_nonneg (k : ℤ) : 0 ≤ bfAbsorbProb k := by
  unfold bfAbsorbProb; split_ifs with h
  · exact le_rfl
  · positivity

theorem bfAbsorbProb_le_one (k : ℤ) : bfAbsorbProb k ≤ 1 := by
  unfold bfAbsorbProb; split_ifs with h
  · norm_num
  · have hk : (0 : ℝ) ≤ k := by exact_mod_cast not_lt.mp h
    exact div_le_one_of_le₀ (by nlinarith) (by positivity)

/-- Exact state evolution `(R, P0, P1, k)` under the Blackwell–Ferguson strategy starting at
parameter `N : ℕ` against an action sequence `b : ℕ → Fin 2` of Player 2. -/
noncomputable def bfState (N : ℕ) (b : ℕ → Fin 2) : ℕ → ℝ × ℝ × ℝ × ℤ
  | 0 => (1, 0, 0, (N : ℤ))
  | t + 1 =>
      let (R, P0, P1, k) := bfState N b t
      if k < 0 then (0, P0, P1, k)
      else
        let p := bfAbsorbProb k
        if b t = 0 then (R * (1 - p), P0 + R * p, P1, k + 1)
        else (R * (1 - p), P0, P1 + R * p, k - 1)

private lemma bfState_neg_spec (N : ℕ) (b : ℕ → Fin 2) :
    ∀ t : ℕ, (bfState N b t).2.2.2 < 0 → (bfState N b t).2.2.2 = -1 ∧ (bfState N b t).1 = 0 := by
  intro t; induction t with
  | zero => intro h; simp [bfState] at h; omega
  | succ t ih =>
    rcases hst : bfState N b t with ⟨R, P0, P1, k⟩
    simp only [hst] at ih
    simp only [bfState, hst]
    by_cases hk : k < 0
    · simp only [hk, ↓reduceIte]; intro _
      exact ⟨(ih hk).1, trivial⟩
    · by_cases hb : b t = 0
      · simp only [hk, ↓reduceIte, hb]; intro h; omega
      · simp only [hk, ↓reduceIte, hb]; intro h
        have hk0 : k = 0 := by omega
        subst hk0
        exact ⟨rfl, by simp [bfAbsorbProb]⟩

/-- **Blackwell–Ferguson (1968) exact telescoping identity**:
for every `N : ℕ`, every sequence `b : ℕ → Fin 2`, and every stage `t` before `k` drops below `0`,
`P0 - P1 = 1 / (N + 1) - R / (k + 1)` and `P0 + P1 + R = 1`! -/
@[main_result, folklore]
theorem bigMatch_bf_telescoping_identity (N : ℕ) (b : ℕ → Fin 2) :
    ∀ t : ℕ,
      let (R, P0, P1, k) := bfState N b t
      0 ≤ R ∧ R ≤ 1 ∧ P0 + P1 + R = 1 ∧
      (0 ≤ k → P0 - P1 = 1 / ((N : ℝ) + 1) - R / ((k : ℝ) + 1)) ∧
      (k = -1 → P1 ≥ 1 / 2 - 1 / (2 * ((N : ℝ) + 1))) := by
  intro t; induction t with
  | zero =>
    simp only [bfState]
    refine ⟨by norm_num, by norm_num, by ring, fun _ ↦ ?_, fun h ↦ by omega⟩
    rw [Int.cast_natCast, sub_self, sub_self]
  | succ t ih =>
    rcases bfState_eq : bfState N b t with ⟨R, P0, P1, k⟩
    simp only [bfState_eq] at ih
    rcases ih with ⟨hR0, hR1, hsum, hid, hneg1⟩
    simp only [bfState, bfState_eq]
    by_cases hk : k < 0
    · simp only [hk, ↓reduceIte]
      exact ⟨le_rfl, zero_le_one, by
        have hRzero : R = 0 := by
          have := bfState_neg_spec N b t; simp only [bfState_eq] at this; exact (this hk).2
        linarith [hsum, hRzero], fun h ↦ by omega, hneg1⟩
    · have hk0 : 0 ≤ k := not_lt.mp hk
      have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
      have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
      set p := bfAbsorbProb k
      have hp_eq : p = 1 / (((k : ℝ) + 1) ^ 2) := by simp [p, bfAbsorbProb, hk]
      have hp0 : 0 ≤ p := bfAbsorbProb_nonneg k
      have hp1 : p ≤ 1 := bfAbsorbProb_le_one k
      have hid_k := hid hk0
      have hR_le : R * (1 - p) ≤ 1 :=
        (mul_le_of_le_one_right hR0 (by linarith)).trans hR1
      by_cases hb : b t = 0
      · simp only [hk, ↓reduceIte, hb]
        refine ⟨mul_nonneg hR0 (by linarith), hR_le, by linarith, fun _ ↦ ?_, fun h ↦ by omega⟩
        rw [hp_eq, Int.cast_add, Int.cast_one]
        have hstep : R * (1 - 1 / ((k : ℝ) + 1) ^ 2) / ((k : ℝ) + 1 + 1) =
            R / ((k : ℝ) + 1) - R / ((k : ℝ) + 1) ^ 2 := by
          field_simp [hk1_pos.ne', (by linarith : (k : ℝ) + 1 + 1 ≠ 0)]; ring
        rw [mul_one_div, hstep]; linarith
      · simp only [hk, ↓reduceIte, hb]
        refine ⟨mul_nonneg hR0 (by linarith), hR_le, by linarith, fun hk_sub ↦ ?_, fun hk_eq ↦ ?_⟩
        · have hk_ge1 : (1 : ℝ) ≤ k := by exact_mod_cast (show (1 : ℤ) ≤ k by omega)
          have hk_pos : (0 : ℝ) < k := by linarith
          rw [hp_eq, Int.cast_sub, Int.cast_one,
            show (k : ℝ) - 1 + 1 = k by ring]
          have hstep : R * (1 - 1 / ((k : ℝ) + 1) ^ 2) / (k : ℝ) =
              R / ((k : ℝ) + 1) + R / ((k : ℝ) + 1) ^ 2 := by
            field_simp [hk_pos.ne', hk1_pos.ne']; ring
          rw [mul_one_div, hstep]; linarith
        · have hk_zero : k = 0 := by omega
          subst hk_zero
          have hp_one : p = 1 := by simp [p, bfAbsorbProb]
          have hhalf : 1 / (2 * ((N : ℝ) + 1)) = (1 / ((N : ℝ) + 1)) / 2 := by
            field_simp [(by positivity : (N : ℝ) + 1 ≠ 0)]
          rw [hp_one, mul_one]
          rw [Int.cast_zero, zero_add, div_one] at hid_k
          linarith [hsum, hid_k, hhalf, hR0]

/-- Non-increasing survival probability `R_t` under the Blackwell–Ferguson strategy. -/
theorem bfState_R_antitone (N : ℕ) (b : ℕ → Fin 2) :
    ∀ t : ℕ, (bfState N b (t + 1)).1 ≤ (bfState N b t).1 := fun t ↦ by
  have hih := bigMatch_bf_telescoping_identity N b t
  rcases hst : bfState N b t with ⟨R, P0, P1, k⟩
  simp only [hst] at hih
  simp only [bfState, hst]
  split_ifs
  · exact hih.1
  · exact mul_le_of_le_one_right hih.1 (sub_le_self 1 (bfAbsorbProb_nonneg k))
  · exact mul_le_of_le_one_right hih.1 (sub_le_self 1 (bfAbsorbProb_nonneg k))

/-- Exact expected stage payoff of the Blackwell–Ferguson strategy at stage `t` against `b`. -/
noncomputable def bfStagePayoff (N : ℕ) (b : ℕ → Fin 2) (t : ℕ) : ℝ :=
  let (R, _, P1, _) := bfState N b t
  P1 + R * (if b t = 0 then 1 else 0)

/-- **Uniform lower bound for the Blackwell–Ferguson Big Match strategy**:
for EVERY parameter `N : ℕ`, EVERY horizon `T ≥ 1`, and EVERY Player 2 sequence `b : ℕ → Fin 2`,
`(1 / T) * ∑_{t < T} bfStagePayoff N b t ≥ 1/2 - 1 / (2(N + 1)) - (N + 1) / (2 T)`! -/
@[main_result, folklore]
theorem bigMatch_uniform_lower_bound (N : ℕ) (b : ℕ → Fin 2) {T : ℕ} (hT : 0 < T) :
    1 / 2 - 1 / (2 * ((N : ℝ) + 1)) - ((N : ℝ) + 1) / (2 * (T : ℝ)) ≤
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bfStagePayoff N b t := by
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  -- Step 1: Lower bound `P1_t` pointwise for every `t`.
  have hP1_lo : ∀ t : ℕ,
      (1 - (bfState N b t).1) / 2 - 1 / (2 * ((N : ℝ) + 1)) ≤ (bfState N b t).2.2.1 := fun t ↦ by
    have ht := bigMatch_bf_telescoping_identity N b t
    have hneg := bfState_neg_spec N b t
    rcases hst : bfState N b t with ⟨R, P0, P1, k⟩
    simp only [hst] at ht hneg ⊢
    by_cases hk : 0 ≤ k
    · have hid := ht.2.2.2.1 hk
      have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk
      have hdiv_nn : 0 ≤ R / ((k : ℝ) + 1) := div_nonneg ht.1 (by linarith)
      have hhalf : 1 / (2 * ((N : ℝ) + 1)) = (1 / ((N : ℝ) + 1)) / 2 := by
        field_simp [hN1_pos.ne']
      linarith [ht.2.2.1, hhalf]
    · have ⟨hk1, hR0⟩ := hneg (not_le.mp hk)
      have hge := ht.2.2.2.2 hk1
      rw [hR0]; linarith
  -- Step 2: Direct Abel summation invariant: `∑_{t < m} R_t * c_t ≥ R_m * (k_m + 1) - (N + 1)`.
  have habel' : ∀ m : ℕ,
      (bfState N b m).1 * (((bfState N b m).2.2.2 : ℝ) + 1) - ((N : ℝ) + 1) ≤
      ∑ t ∈ Finset.range m, (bfState N b t).1 * (if b t = 0 then (1 : ℝ) else -1) := fun m ↦ by
    induction m with
    | zero => simp [bfState]
    | succ m ih =>
      rw [Finset.sum_range_succ]
      have hst_id := bigMatch_bf_telescoping_identity N b m
      have hneg := bfState_neg_spec N b m
      rcases hst : bfState N b m with ⟨R, P0, P1, k⟩
      simp only [hst] at ih hst_id hneg ⊢
      by_cases hk : k < 0
      · have hR0 := (hneg hk).2
        simp only [bfState, hst, hk, ↓reduceIte, hR0, zero_mul, add_zero] at ih ⊢
        exact ih
      · have hk0 : 0 ≤ k := not_lt.mp hk
        have hdrop : 0 ≤ R * bfAbsorbProb k := mul_nonneg hst_id.1 (bfAbsorbProb_nonneg k)
        have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk0
        by_cases hb : b m = 0
        · simp only [bfState, hst, hk, ↓reduceIte, hb, Int.cast_add, Int.cast_one]
          have hkn : (0 : ℝ) ≤ (k : ℝ) + 1 + 1 := by linarith
          nlinarith
        · simp only [bfState, hst, hk, ↓reduceIte, hb, Int.cast_sub, Int.cast_one]
          have hkn : (0 : ℝ) ≤ (k : ℝ) - 1 + 1 := by linarith
          nlinarith
  -- Step 3: Combine `hP1_lo` and `habel'`!
  have hsum_c : -((N : ℝ) + 1) ≤
      ∑ t ∈ Finset.range T, (bfState N b t).1 * (if b t = 0 then (1 : ℝ) else -1) := by
    have ht := bigMatch_bf_telescoping_identity N b T
    have hneg := bfState_neg_spec N b T
    have hge : 0 ≤ (bfState N b T).1 * (((bfState N b T).2.2.2 : ℝ) + 1) := by
      rcases hst : bfState N b T with ⟨R, P0, P1, k⟩
      simp only [hst] at ht hneg ⊢
      by_cases hk : 0 ≤ k
      · have hk_r : (0 : ℝ) ≤ k := by exact_mod_cast hk
        exact mul_nonneg ht.1 (by linarith)
      · rw [(hneg (not_le.mp hk)).1]; simp
    linarith [habel' T]
  have hsum_pay : ((T : ℝ) / 2) * (1 - 1 / ((N : ℝ) + 1)) - ((N : ℝ) + 1) / 2 ≤
      ∑ t ∈ Finset.range T, bfStagePayoff N b t := by
    have h1 : ∀ t ∈ Finset.range T,
        (1 / 2 - 1 / (2 * ((N : ℝ) + 1))) +
          (1 / 2) * ((bfState N b t).1 * (if b t = 0 then (1 : ℝ) else -1)) ≤
        bfStagePayoff N b t := fun t _ ↦ by
      have hp := hP1_lo t
      unfold bfStagePayoff
      by_cases hb : b t = 0 <;> simp only [hb, ↓reduceIte] <;> linarith
    calc ((T : ℝ) / 2) * (1 - 1 / ((N : ℝ) + 1)) - ((N : ℝ) + 1) / 2
        ≤ ∑ t ∈ Finset.range T, ((1 / 2 - 1 / (2 * ((N : ℝ) + 1))) +
            (1 / 2) * ((bfState N b t).1 * (if b t = 0 then (1 : ℝ) else -1))) := by
          rw [sum_add_distrib, sum_const, Finset.card_range, nsmul_eq_mul, ← mul_sum]
          have hring : (T : ℝ) * (1 / 2 - 1 / (2 * ((N : ℝ) + 1))) =
              ((T : ℝ) / 2) * (1 - 1 / ((N : ℝ) + 1)) := by field_simp [hN1_pos.ne']
          linarith
      _ ≤ ∑ t ∈ Finset.range T, bfStagePayoff N b t := sum_le_sum h1
  have hmul := mul_le_mul_of_nonneg_left hsum_pay (inv_nonneg.mpr hT_pos.le)
  have hlhs : (T : ℝ)⁻¹ * (((T : ℝ) / 2) * (1 - 1 / ((N : ℝ) + 1)) - ((N : ℝ) + 1) / 2) =
      1 / 2 - 1 / (2 * ((N : ℝ) + 1)) - ((N : ℝ) + 1) / (2 * (T : ℝ)) := by
    field_simp [hT_pos.ne', hN1_pos.ne']
  rwa [hlhs] at hmul

/-- **Blackwell–Ferguson Big Match uniform value theorem**: for every `ε > 0`, there exist a
parameter `N : ℕ` and a horizon threshold `T₀ : ℕ` such that the Blackwell–Ferguson
history-dependent strategy guarantees expected average payoff `≥ 1/2 - ε` for **every** horizon
`T ≥ T₀` and **every** sequence `b : ℕ → Fin 2` of Player 2! -/
@[main_result, folklore]
theorem bigMatch_uniform_value_exists {ε : ℝ} (hε : 0 < ε) :
    ∃ (N T₀ : ℕ), ∀ (T : ℕ), T₀ ≤ T → ∀ (b : ℕ → Fin 2),
      1 / 2 - ε ≤ (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, bfStagePayoff N b t := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  obtain ⟨T₀, hT₀⟩ := exists_nat_gt (((N : ℝ) + 1) / ε)
  refine ⟨N, max T₀ 1, fun T hT b ↦ ?_⟩
  have hT_pos : 0 < T := lt_of_lt_of_le Nat.one_pos ((le_max_right T₀ 1).trans hT)
  have hT_pos_r : (0 : ℝ) < T := Nat.cast_pos.mpr hT_pos
  have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  have h1 : 1 / (2 * ((N : ℝ) + 1)) ≤ ε / 2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hε] at hN; nlinarith
  have h2 : ((N : ℝ) + 1) / (2 * (T : ℝ)) ≤ ε / 2 := by
    have hT_big : ((N : ℝ) + 1) / ε < T :=
      lt_of_lt_of_le hT₀ (Nat.cast_le.mpr ((le_max_left T₀ 1).trans hT))
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    rw [div_lt_iff₀ hε] at hT_big; nlinarith
  linarith [bigMatch_uniform_lower_bound N b hT_pos]

end OptimizationDynamics.Game.BigMatch
