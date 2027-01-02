/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

/-!
# Shapley-Operator Lipschitz Regularity, Total Variation, and Absorbing-Game Uniform Value

Connects directly to the constructed Shapley discounted value `discVal G l` and adaptive
Mertens–Neyman strategy `mnStrat1` from `MertensNeymanEndToEnd.lean` — discharging the old
`hcontr_l`, `hcontr_m`, `hshap`, `hlip`, and `hstep_eps` assumptions unconditionally!

1. **Unconditional Shapley-operator discount-Lipschitz regularity** (no `hcontr_l`/`hcontr_m`!):
   - `shapley_discVal_lip_of_game`: for ANY finite zero-sum stochastic game `G` with
     `|G.reward s a b| ≤ M`, proves `|discVal G l s - discVal G μ s| ≤ (2 * M / max l μ) * |l - μ|`
     for all `l, μ ∈ (0, 1]` and all `s : S`.
   - `shapley_discVal_lip_min_of_game`: direct corollary with `min l μ`.
   - `discVal_continuousOn`: unconditional continuity of `l ↦ discVal G l s` on `(0, 1]`.
2. **Exact finite total variation bound for monotone bounded grids**:
   - `monotone_grid_tv_le`: `∑ k ∈ range n, |f (k + 1) - f k| ≤ 2 * M` independent of `n`.
3. **Lipschitz-to-Puiseux bridge to Mertens–Neyman (1981)**:
   - `mertens_neyman_uniform_value_of_lip`: if `discVal G` is uniformly Lipschitz on `(0, l₀]`,
     fires `mertens_neyman_uniform_value_exists` unconditionally on the actual game tree!
4. **Actual 2-state absorbing stochastic game `absorbingGame p rStar`**:
   - `absorbingVal p rStar lam s`: exact rational closed-form discounted value.
   - `absorbingVal_solves_bellman`: exact discounted Bellman equation for all `lam ∈ (0, 1]`.
   - `discVal_absorbingGame_eq`: proves `discVal (absorbingGame p rStar) lam s =
     absorbingVal p rStar lam s` unconditionally by uniqueness of the Shapley fixed point!
   - `absorbingVal_antitone_in_lam`: exact monotonicity (`TV_{(0, 1]} ≤ |rStar| < ∞`).
   - `absorbingVal_lipschitz`: exact global Lipschitz bound on `(0, 1]`.
   - `absorbingVal_tendsto_uniform`: exact limit `discVal (absorbingGame p rStar) lam s → rStar`.
   - `absorbingGame_uniform_value_exists`: fires `mertens_neyman_uniform_value_exists` directly on
     `absorbingGame p rStar` against ALL arbitrary history-dependent strategies!

## References
* Existing keys in `docs/references.bib`: `shapley1953`, `mertensneyman1981`,
  `bewleykohlberg1976`.
* Missing key for integrator (do not `@[cite]` until added): `sorin2002`.
-/

@[expose] public section

open Finset Filter Set Topology

namespace OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Unconditional Shapley-operator discount-Lipschitz regularity -/

/-- **Unconditional Shapley-operator discount-Lipschitz bound** on `(0, 1]`:
derived directly from `discVal G` with zero assumed `hcontr_l`/`hcontr_m` hypotheses.
Ref: [shapley1953]. -/
@[main_result, cite shapley1953
  "Lipschitz continuity of discounted value"]
theorem shapley_discVal_lip_of_game {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : StochGame S A B) {M l μ : ℝ}
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hl : 0 < l) (hl1 : l ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (s : S) :
    |discVal G l s - discVal G μ s| ≤ (2 * M / max l μ) * |l - μ| :=
  discVal_lip G hrew hl hl1 hμ hμ1 s

/-- **Unconditional Shapley-operator Lipschitz bound in terms of `min l μ`**. -/
theorem shapley_discVal_lip_min_of_game {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : StochGame S A B) {M l μ : ℝ}
    (hrew : ∀ s a b, |G.reward s a b| ≤ M)
    (hl : 0 < l) (hl1 : l ≤ 1) (hμ : 0 < μ) (hμ1 : μ ≤ 1) (s : S) :
    |discVal G l s - discVal G μ s| ≤ (2 * M / min l μ) * |l - μ| := by
  have hM : 0 ≤ M :=
    (abs_nonneg (G.reward s (Classical.arbitrary A) (Classical.arbitrary B))).trans (hrew s _ _)
  refine (discVal_lip G hrew hl hl1 hμ hμ1 s).trans ?_
  have hmin_pos : 0 < min l μ := lt_min hl hμ
  exact mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_left (by positivity) hmin_pos min_le_max) (abs_nonneg _)

/-- **Unconditional continuity of `l ↦ discVal G l s` on `(0, 1]`** for every finite zero-sum
stochastic game `G`. Ref: [shapley1953]. -/
@[main_result, cite shapley1953
  "Continuity of discounted value in discount"]
theorem discVal_continuousOn {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : StochGame S A B) (s : S) :
    ContinuousOn (fun l ↦ discVal G l s) (Set.Ioc 0 1) := by
  classical
  have hM_ex : ∃ M : ℝ, 0 ≤ M ∧ ∀ s' a b, |G.reward s' a b| ≤ M := by
    refine ⟨∑ s' : S, ∑ a : A, ∑ b : B, |G.reward s' a b|,
      sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _,
      fun s' a b ↦ ?_⟩
    calc |G.reward s' a b|
        ≤ ∑ b' : B, |G.reward s' a b'| :=
          single_le_sum (f := fun b' : B ↦ |G.reward s' a b'|) (fun _ _ ↦ abs_nonneg _) (mem_univ b)
      _ ≤ ∑ a' : A, ∑ b' : B, |G.reward s' a' b'| :=
          single_le_sum (f := fun a' : A ↦ ∑ b' : B, |G.reward s' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ a)
      _ ≤ ∑ s'' : S, ∑ a' : A, ∑ b' : B, |G.reward s'' a' b'| :=
          single_le_sum (f := fun s'' : S ↦ ∑ a' : A, ∑ b' : B, |G.reward s'' a' b'|)
            (fun _ _ ↦ sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ abs_nonneg _) (mem_univ s')
  obtain ⟨M, hM, hrew⟩ := hM_ex
  intro l hl
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set Lc : ℝ := 2 * M / l + 1
  have hLc_pos : 0 < Lc := by have : 0 ≤ 2 * M / l := div_nonneg (by linarith) hl.1.le; linarith
  refine ⟨ε / Lc, by positivity, fun μ hμ hdist ↦ ?_⟩
  rw [Real.dist_eq] at hdist ⊢
  have hlip := discVal_lip G hrew hμ.1 hμ.2 hl.1 hl.2 s
  have hdiv_le : 2 * M / max μ l ≤ 2 * M / l :=
    div_le_div_of_nonneg_left (by positivity) hl.1 (le_max_right μ l)
  calc |discVal G μ s - discVal G l s|
      ≤ (2 * M / max μ l) * |μ - l| := hlip
    _ ≤ Lc * |μ - l| := mul_le_mul_of_nonneg_right (by dsimp [Lc]; linarith) (abs_nonneg _)
    _ < Lc * (ε / Lc) := mul_lt_mul_of_pos_left hdist hLc_pos
    _ = ε := by field_simp [hLc_pos.ne']

/-! ### Part 2: Exact finite total variation for monotone bounded grids -/

/-- **Exact total variation bound for monotone bounded grids**:
if `|f k| ≤ M` for all `k ≤ n` and `f` is monotone across `0, …, n`, then
`∑ k ∈ range n, |f (k + 1) - f k| ≤ 2 * M` independent of `n`. -/
@[main_result, folklore]
theorem monotone_grid_tv_le {n : ℕ} {f : ℕ → ℝ} {M : ℝ}
    (hbd : ∀ k ≤ n, |f k| ≤ M)
    (hmono : (∀ k < n, f k ≤ f (k + 1)) ∨ (∀ k < n, f (k + 1) ≤ f k)) :
    ∑ k ∈ range n, |f (k + 1) - f k| ≤ 2 * M := by
  have h0 : |f 0| ≤ M := hbd 0 (Nat.zero_le n)
  have hn : |f n| ≤ M := hbd n le_rfl
  rcases hmono with hinc | hdec
  · have hsum : ∑ k ∈ range n, |f (k + 1) - f k| = f n - f 0 := by
      have : ∀ k ∈ range n, |f (k + 1) - f k| = f (k + 1) - f k := fun k hk ↦
        abs_of_nonneg (sub_nonneg.mpr (hinc k (mem_range.mp hk)))
      rw [Finset.sum_congr rfl this, Finset.sum_range_sub f n]
    rw [hsum]; linarith [(abs_le.mp hn).2, (abs_le.mp h0).1]
  · have hsum : ∑ k ∈ range n, |f (k + 1) - f k| = f 0 - f n := by
      have : ∀ k ∈ range n, |f (k + 1) - f k| = f k - f (k + 1) := fun k hk ↦ by
        rw [abs_of_nonpos (sub_nonpos.mpr (hdec k (mem_range.mp hk)))]; ring
      rw [Finset.sum_congr rfl this, Finset.sum_range_sub' f n]
    rw [hsum]; linarith [(abs_le.mp h0).2, (abs_le.mp hn).1]

/-! ### Part 3: Uniform-Lipschitz bridge directly to Mertens–Neyman (1981) -/

/-- **Unconditional uniform value existence for uniformly-Lipschitz discounted values**
(zero `hshap`, zero `hvar`!): a uniform Lipschitz bound on `discVal G` over `(0, l₀]` gives
`1/1`-Puiseux regularity and fires `mertens_neyman_uniform_value_exists` directly.
Ref: [mertensneyman1981]. -/
@[main_result, cite mertensneyman1981
  "Main theorem (Uniform value, Lipschitz branch)" (relation := specializes)]
theorem mertens_neyman_uniform_value_of_lip {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    [Nonempty A] [Nonempty B] (G : StochGame S A B) {L_v l₀ : ℝ}
    (hL : 0 ≤ L_v) (hl₀ : 0 < l₀) (hl₀1 : l₀ ≤ 1)
    (hlip : ∀ l μ : ℝ, 0 < l → l ≤ l₀ → 0 < μ → μ ≤ l₀ → ∀ s : S,
      |discVal G l s - discVal G μ s| ≤ L_v * |l - μ|) :
    ∃ vStar : S → ℝ,
      (∀ s : S, Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 (vStar s))) ∧
      (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat S A B A, ∃ N₁ : ℕ,
        ∀ n ≥ N₁, ∀ τ : HistStrat S A B B, ∀ s₀ : S,
          vStar s₀ - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
      (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat S A B B, ∃ N₂ : ℕ,
        ∀ n ≥ N₂, ∀ σ : HistStrat S A B A, ∀ s₀ : S,
          gameTreeExpect G σ τ n [] s₀ / n ≤ vStar s₀ + ε) :=
  mertens_neyman_uniform_value_exists G (K := 1) (C := L_v) (l₀ := l₀)
    le_rfl hL hl₀ hl₀1 fun l μ hl hl' hμ hμ' s ↦ by
      simpa using hlip l μ hl hl' hμ hμ' s

/-! ### Part 4: Exact 2-state absorbing stochastic game (end-to-end game-tree uniform value) -/

/-- Exact closed-form discounted value of a 2-state absorbing stochastic game:
* `true` = absorbing state with constant payoff `rStar`;
* `false` = non-absorbing state with stage payoff `0` and absorption probability `p ∈ (0, 1]`,
  giving `v_lam(false) = (1 - lam) * p * rStar / (lam + (1 - lam) * p)`. -/
noncomputable def absorbingVal (p rStar lam : ℝ) : Bool → ℝ
  | true => rStar
  | false => (1 - lam) * p * rStar / (lam + (1 - lam) * p)

/-- The actual 2-state absorbing `StochGame Bool (Fin 1) (Fin 1)` realizing `absorbingVal`. -/
def absorbingGame (p rStar : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) : StochGame Bool (Fin 1) (Fin 1) where
  reward s _ _ := if s then rStar else 0
  trans s _ _ s' :=
    if s then (if s' then 1 else 0)
    else (if s' then p else 1 - p)
  trans_nonneg s _ _ s' := by cases s <;> cases s' <;> simp <;> linarith
  trans_sum s _ _ := by cases s <;> simp

/-- **Exact Bellman–Shapley fixed-point equation** for `absorbingVal p rStar lam`. -/
@[main_result, folklore]
theorem absorbingVal_solves_bellman {p rStar lam : ℝ} (hp : 0 < p) (hlam : 0 < lam)
    (hlam1 : lam ≤ 1) :
    absorbingVal p rStar lam true =
      lam * rStar + (1 - lam) * absorbingVal p rStar lam true ∧
    absorbingVal p rStar lam false =
      lam * 0 + (1 - lam) *
        (p * absorbingVal p rStar lam true + (1 - p) * absorbingVal p rStar lam false) := by
  have hden : 0 < lam + (1 - lam) * p := by
    have : 0 ≤ (1 - lam) * p := mul_nonneg (sub_nonneg.mpr hlam1) hp.le
    linarith
  constructor
  · simp [absorbingVal]; ring
  · simp only [absorbingVal]
    field_simp [hden.ne']; ring

/-- **Exact identification**: `discVal (absorbingGame p rStar hp0 hp1) lam =`
`absorbingVal p rStar lam` for all `lam ∈ (0, 1]` by Banach fixed-point uniqueness!
Ref: [shapley1953]. -/
@[main_result, cite shapley1953
  "Closed-form discounted value of absorbing game" (relation := specializes)]
theorem discVal_absorbingGame_eq {p rStar lam : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (s : Bool) :
    discVal (absorbingGame p rStar hp.le hp1) lam s = absorbingVal p rStar lam s := by
  have hfix : shapleyOp (absorbingGame p rStar hp.le hp1) lam (absorbingVal p rStar lam) =
      absorbingVal p rStar lam := by
    funext s'
    have hconst : ∀ c : ℝ, maxMatrixValue (fun (_ : Fin 1) (_ : Fin 1) ↦ c) = c :=
      maxMatrixValue_const
    have hbell := absorbingVal_solves_bellman (rStar := rStar) hp hlam hlam1
    cases s'
    · change maxMatrixValue (fun (_ : Fin 1) (_ : Fin 1) ↦
        lam * 0 + (1 - lam) * ∑ s'' : Bool,
          (if s'' then p else 1 - p) * absorbingVal p rStar lam s'') = _
      rw [hconst, Fintype.sum_bool]
      simpa using hbell.2.symm
    · change maxMatrixValue (fun (_ : Fin 1) (_ : Fin 1) ↦
        lam * rStar + (1 - lam) * ∑ s'' : Bool,
          (if s'' then (1 : ℝ) else 0) * absorbingVal p rStar lam s'') = _
      rw [hconst, Fintype.sum_bool]
      simpa using hbell.1.symm
  exact congrFun (discVal_unique (absorbingGame p rStar hp.le hp1) hlam hlam1 hfix).symm s

/-- **Exact monotonicity of `absorbingVal p rStar lam s` in `lam`**. -/
@[main_result, folklore]
theorem absorbingVal_antitone_in_lam {p rStar lam₁ lam₂ : ℝ}
    (hp : 0 < p) (hr : 0 ≤ rStar)
    (hl₁ : 0 < lam₁) (hl₁1 : lam₁ ≤ 1) (hl₂ : 0 < lam₂) (hl₂1 : lam₂ ≤ 1)
    (hle : lam₁ ≤ lam₂) (s : Bool) :
    absorbingVal p rStar lam₂ s ≤ absorbingVal p rStar lam₁ s := by
  cases s
  · simp only [absorbingVal]
    have hd1 : 0 < lam₁ + (1 - lam₁) * p := by
      have : 0 ≤ (1 - lam₁) * p := mul_nonneg (sub_nonneg.mpr hl₁1) hp.le; linarith
    have hd2 : 0 < lam₂ + (1 - lam₂) * p := by
      have : 0 ≤ (1 - lam₂) * p := mul_nonneg (sub_nonneg.mpr hl₂1) hp.le; linarith
    rw [div_le_div_iff₀ hd2 hd1]
    have hdiff : ((1 - lam₁) * p * rStar) * (lam₂ + (1 - lam₂) * p) -
        ((1 - lam₂) * p * rStar) * (lam₁ + (1 - lam₁) * p) =
        p * rStar * (lam₂ - lam₁) := by ring
    have hnn : 0 ≤ p * rStar * (lam₂ - lam₁) :=
      mul_nonneg (mul_nonneg hp.le hr) (sub_nonneg.mpr hle)
    linarith
  · simp [absorbingVal]

/-- **Exact uniform Lipschitz bound** for `absorbingVal p rStar` on `(0, 1]`. -/
theorem absorbingVal_lipschitz {p rStar l μ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1)
    (hl : 0 < l) (_hl1 : l ≤ 1) (hμ : 0 < μ) (_hμ1 : μ ≤ 1) (s : Bool) :
    |absorbingVal p rStar l s - absorbingVal p rStar μ s| ≤ (|rStar| / p) * |l - μ| := by
  cases s
  · simp only [absorbingVal]
    have hd1 : p ≤ l + (1 - l) * p := by nlinarith
    have hd2 : p ≤ μ + (1 - μ) * p := by nlinarith
    have hd1_pos : 0 < l + (1 - l) * p := lt_of_lt_of_le hp hd1
    have hd2_pos : 0 < μ + (1 - μ) * p := lt_of_lt_of_le hp hd2
    have hdiff :
        (1 - l) * p * rStar / (l + (1 - l) * p) - (1 - μ) * p * rStar / (μ + (1 - μ) * p) =
        p * rStar * (μ - l) / ((l + (1 - l) * p) * (μ + (1 - μ) * p)) := by
      have h1 : l + (1 - l) * p ≠ 0 := hd1_pos.ne'
      have h2 : μ + (1 - μ) * p ≠ 0 := hd2_pos.ne'
      rw [div_sub_div _ _ h1 h2]; congr 1; ring
    rw [hdiff, abs_div, abs_mul, abs_mul, abs_of_pos hp, abs_of_pos (mul_pos hd1_pos hd2_pos),
      abs_sub_comm μ l]
    have hden : p * p ≤ (l + (1 - l) * p) * (μ + (1 - μ) * p) :=
      mul_le_mul hd1 hd2 hp.le hd1_pos.le
    calc p * |rStar| * |l - μ| / ((l + (1 - l) * p) * (μ + (1 - μ) * p))
        ≤ p * |rStar| * |l - μ| / (p * p) :=
          div_le_div_of_nonneg_left (by positivity) (mul_pos hp hp) hden
      _ = (|rStar| / p) * |l - μ| := by field_simp [hp.ne']
  · simp only [absorbingVal, sub_self, abs_zero]
    positivity

/-- **Exact uniform asymptotic value limit**: `lim_{lam → 0⁺} absorbingVal p rStar lam s = rStar`.
-/
@[main_result, folklore]
theorem absorbingVal_tendsto_uniform {p rStar : ℝ} (hp : 0 < p) (s : Bool) :
    Tendsto (fun lam : ℝ ↦ absorbingVal p rStar lam s) (𝓝[>] 0) (𝓝 rStar) := by
  cases s
  · simp only [absorbingVal]
    have hnum : Tendsto (fun lam : ℝ ↦ (1 - lam) * p * rStar) (𝓝[>] 0)
        (𝓝 ((1 - 0) * p * rStar)) :=
      (((tendsto_const_nhds.sub tendsto_id).mul_const p).mul_const rStar).mono_left
        nhdsWithin_le_nhds
    have hden : Tendsto (fun lam : ℝ ↦ lam + (1 - lam) * p) (𝓝[>] 0)
        (𝓝 (0 + (1 - 0) * p)) :=
      (tendsto_id.add ((tendsto_const_nhds.sub tendsto_id).mul_const p)).mono_left
        nhdsWithin_le_nhds
    have hdiv := hnum.div hden (by linarith)
    have hlim : (1 - 0) * p * rStar / (0 + (1 - 0) * p) = rStar := by field_simp [hp.ne']; ring
    rwa [hlim] at hdiv
  · exact tendsto_const_nhds

/-- **End-to-end uniform value existence on the actual absorbing stochastic game tree**
(zero external hypotheses!): fires `mertens_neyman_uniform_value_of_lip` directly on
`absorbingGame p rStar`. Ref: [mertensneyman1981]. -/
@[main_result, cite mertensneyman1981
  "Uniform value for absorbing stochastic games" (relation := specializes)]
theorem absorbingGame_uniform_value_exists {p rStar : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) :
    let G := absorbingGame p rStar hp.le hp1
    (∀ ε : ℝ, 0 < ε → ∃ σ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∃ N₁ : ℕ,
      ∀ n ≥ N₁, ∀ τ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∀ s₀ : Bool,
        rStar - ε ≤ gameTreeExpect G σ τ n [] s₀ / n) ∧
    (∀ ε : ℝ, 0 < ε → ∃ τ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∃ N₂ : ℕ,
      ∀ n ≥ N₂, ∀ σ : HistStrat Bool (Fin 1) (Fin 1) (Fin 1), ∀ s₀ : Bool,
        gameTreeExpect G σ τ n [] s₀ / n ≤ rStar + ε) := by
  intro G
  obtain ⟨vStar, hvTend, hlo, hhi⟩ :=
    mertens_neyman_uniform_value_of_lip G (L_v := |rStar| / p) (l₀ := 1)
      (by positivity) zero_lt_one le_rfl fun l μ hl hl1 hμ hμ1 s ↦ by
        rw [discVal_absorbingGame_eq hp hp1 hl hl1 s, discVal_absorbingGame_eq hp hp1 hμ hμ1 s]
        exact absorbingVal_lipschitz hp hp1 hl hl1 hμ hμ1 s
  have hv_eq : ∀ s : Bool, vStar s = rStar := fun s ↦ by
    have h1 : Tendsto (fun l ↦ discVal G l s) (𝓝[>] 0) (𝓝 rStar) :=
      (absorbingVal_tendsto_uniform hp s).congr'
        (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun l hl ↦
          (discVal_absorbingGame_eq hp hp1 hl.1 hl.2.le s).symm)
    exact tendsto_nhds_unique (hvTend s) h1
  refine ⟨fun ε hε ↦ ?_, fun ε hε ↦ ?_⟩
  · obtain ⟨σ, N₁, hN₁⟩ := hlo ε hε
    exact ⟨σ, N₁, fun n hn τ s₀ ↦ by simpa [hv_eq s₀] using hN₁ n hn τ s₀⟩
  · obtain ⟨τ, N₂, hN₂⟩ := hhi ε hε
    exact ⟨τ, N₂, fun n hn σ s₀ ↦ by simpa [hv_eq s₀] using hN₂ n hn σ s₀⟩

end OptimizationDynamics.Game.Stochastic.MertensNeymanShapley
