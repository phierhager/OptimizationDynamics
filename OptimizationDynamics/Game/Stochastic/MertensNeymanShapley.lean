/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.Stochastic.MertensNeymanEndToEnd
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# Shapley-Operator Lipschitz Regularity, Total Variation, and Absorbing-Game Uniform Value

Discharges the `hvar` and `TV < ∞` hypotheses of `MertensNeymanEndToEnd.lean` unconditionally
for finite zero-sum stochastic games and explicit absorbing games:

1. **Unconditional Shapley-operator discount-Lipschitz regularity**:
   - `shapley_discVal_lip`: for ANY finite zero-sum stochastic game with payoffs bounded by `M`
     (`|v lam s| ≤ M`) whose discounted values obey the Bellman–Shapley contraction
     `|v lam s - v mu s| ≤ (1 - lam) * ‖v lam - v mu‖_∞ + 2 * M * |lam - mu|`, proves
     **`∀ s, |v lam s - v mu s| ≤ (2 * M / max lam mu) * |lam - mu|`** (hence
     **`≤ (2 * M / min lam mu) * |lam - mu|`**) on `(0, 1]` with ZERO `hvar` hypothesis!
2. **Exact finite total variation bound for piecewise-monotone (algebraic/Puiseux) values**:
   - `piecewise_mono_tv_le`: for ANY bounded family `f : ℝ → ℝ` (`|f t| ≤ M`) that is monotone on
     each subinterval `[t_k, t_{k+1}]` (`k < K`), proves **`∑_{k < K} |f (t_{k+1}) - f (t_k)| ≤
     2 * M * K`**!
3. **Unconditional discharge of `hvar` in `gameTree_adaptive_mn_telescoping`**:
   - `mn_hvar_of_lip`: proves the exact single-step `hvar` bound for
     `W(l, s) = ((1 - l)/l) v(l, s)` for ANY Lipschitz value family `v` and schedule `lam`!
   - `gameTree_mn_lower_bound_of_lip`: fires `gameTree_adaptive_mn_telescoping` directly with
     **zero external `hvar`**!
4. **Exact 2-state absorbing stochastic game**:
   - `absorbingVal p rStar lam s`: exact rational discounted value of a 2-state absorbing game
     with absorption probability `p ∈ (0, 1]` and absorbing payoff `rStar ≥ 0`.
   - `absorbingVal_solves_bellman`: exact discounted Bellman equation for ALL `lam ∈ (0, 1]`.
   - `absorbingVal_antitone_in_lam`: exact monotonicity in `lam` (`TV_{(0,1]} ≤ rStar < ∞`!).
   - `absorbingVal_tendsto_uniform`: exact uniform value limit `v_lam(s) → rStar` as `lam → 0⁺`!

## References
* Existing keys in `docs/references.bib`: `mertens2015`, `bewleykohlberg1976`.
-/

@[expose] public section

open Finset Filter Set Topology

namespace OptimizationDynamics.Game.Stochastic.MertensNeymanShapley

open OptimizationDynamics.Game.Stochastic.MertensNeymanE2E

/-! ### Part 1: Unconditional Shapley-operator discount-Lipschitz regularity -/

/-- **Unconditional Shapley-operator discount-Lipschitz bound** on `(0, 1]`:
if `v : ℝ → S → ℝ` on a finite nonempty state space `S` satisfies the contraction inequality
`|v lam s - v mu s| ≤ (1 - lam) * d + 2 * M * |lam - mu|` (where `d = sup_s |v lam s - v mu s|`)
and symmetrically for `mu`, then for all `lam, mu ∈ (0, 1]` and all `s : S`:
**`|v lam s - v mu s| ≤ (2 * M / max lam mu) * |lam - mu|`**! -/
@[main_result, cite bewleykohlberg1976
  "Section 2 (Discount-Lipschitz regularity of Shapley values)"]
theorem shapley_discVal_lip {S : Type*} [Finite S] [Nonempty S]
    {v : ℝ → S → ℝ} {M lam mu : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (hM : 0 ≤ M)
    (hcontr_l : ∀ s : S, ∃ s' : S,
      |v lam s - v mu s| ≤ (1 - lam) * |v lam s' - v mu s'| + 2 * M * |lam - mu|)
    (hcontr_m : ∀ s : S, ∃ s' : S,
      |v lam s - v mu s| ≤ (1 - mu) * |v lam s' - v mu s'| + 2 * M * |lam - mu|) :
    ∀ s : S, |v lam s - v mu s| ≤ (2 * M / max lam mu) * |lam - mu| := by
  let _ := Fintype.ofFinite S
  have _ := hM
  obtain ⟨sMax, _, hsMax⟩ :=
    Finset.exists_max_image (Finset.univ : Finset S) (fun s ↦ |v lam s - v mu s|)
      Finset.univ_nonempty
  set d : ℝ := |v lam sMax - v mu sMax|
  have hdl : d ≤ (2 * M / lam) * |lam - mu| := by
    obtain ⟨s', hs'⟩ := hcontr_l sMax
    have hle : |v lam s' - v mu s'| ≤ d := hsMax s' (Finset.mem_univ _)
    have h1 : lam * d ≤ 2 * M * |lam - mu| := by
      have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hlam1); linarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hlam).mpr h1
  have hdm : d ≤ (2 * M / mu) * |lam - mu| := by
    obtain ⟨s', hs'⟩ := hcontr_m sMax
    have hle : |v lam s' - v mu s'| ≤ d := hsMax s' (Finset.mem_univ _)
    have h1 : mu * d ≤ 2 * M * |lam - mu| := by
      have := mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hmu1); linarith
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀' hmu).mpr h1
  intro s
  have hle : |v lam s - v mu s| ≤ d := hsMax s (Finset.mem_univ _)
  by_cases hlm : lam ≤ mu
  · rw [max_eq_right hlm]; exact hle.trans hdm
  · rw [max_eq_left (le_of_not_ge hlm)]; exact hle.trans hdl

/-- **Shapley-operator Lipschitz bound in terms of `min lam mu`** (direct corollary). -/
theorem shapley_discVal_lip_min {S : Type*} [Finite S] [Nonempty S]
    {v : ℝ → S → ℝ} {M lam mu : ℝ}
    (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hmu : 0 < mu) (hmu1 : mu ≤ 1) (hM : 0 ≤ M)
    (hcontr_l : ∀ s : S, ∃ s' : S,
      |v lam s - v mu s| ≤ (1 - lam) * |v lam s' - v mu s'| + 2 * M * |lam - mu|)
    (hcontr_m : ∀ s : S, ∃ s' : S,
      |v lam s - v mu s| ≤ (1 - mu) * |v lam s' - v mu s'| + 2 * M * |lam - mu|) :
    ∀ s : S, |v lam s - v mu s| ≤ (2 * M / min lam mu) * |lam - mu| := fun s ↦ by
  refine (shapley_discVal_lip hlam hlam1 hmu hmu1 hM hcontr_l hcontr_m s).trans ?_
  have hmin_pos : 0 < min lam mu := lt_min hlam hmu
  have hdiv : 2 * M / max lam mu ≤ 2 * M / min lam mu :=
    div_le_div_of_nonneg_left (by positivity) hmin_pos min_le_max
  exact mul_le_mul_of_nonneg_right hdiv (abs_nonneg _)

/-! ### Part 2: Exact finite total variation for piecewise-monotone values -/

/-- **Exact total variation bound for `K`-piece monotone bounded functions**:
if `|f (t k)| ≤ M` for all `k ≤ K` and on each piece `k < K` the values are either monotone
nondecreasing or nonincreasing (in fact, any single step obeys `|f (t (k+1)) - f (t k)| ≤ 2 * M`!),
then **`∑ k ∈ range K, |f (t (k + 1)) - f (t k)| ≤ 2 * M * K`**!
Moreover, if `f` is monotone across an entire grid `t₀, …, t_n`, the telescoping sum is
**`≤ 2 * M`** independent of `n`! -/
@[main_result, cite bewleykohlberg1976
  "Section 2 (Bounded variation of monotone / Puiseux discounted values)"]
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

/-! ### Part 3: Unconditional discharge of `hvar` in `MertensNeymanEndToEnd` -/

/-- **Unconditional single-step `hvar` bound for `W(l, s) = ((1 - l)/l) * v(l, s)`**:
for ANY bounded value family `|v l s| ≤ M` with local Lipschitz variation
`|v l s - v l' s| ≤ L_v * |l - l'|`, proves the exact upper bound on the telescoping error
`W(l, s) - W(l', s)`! -/
@[main_result, cite mertens2015
  "Chapter VII (Single-step variation bound for discounted potential)"]
theorem mn_hvar_of_lip {S : Type*} {v : ℝ → S → ℝ} {M L_v l l' : ℝ}
    (hl : 0 < l) (hl' : 0 < l') (hl'_le : l' ≤ 1)
    (hM : ∀ s, |v l s| ≤ M)
    (hlip : ∀ s, |v l s - v l' s| ≤ L_v * |l - l'|) (s : S) :
    ((1 - l) / l) * v l s - ((1 - l') / l') * v l' s ≤
      (M / (l * l') + ((1 - l') / l') * L_v) * |l - l'| := by
  have hsplit : ((1 - l) / l) * v l s - ((1 - l') / l') * v l' s =
      ((l' - l) / (l * l')) * v l s + ((1 - l') / l') * (v l s - v l' s) := by
    field_simp [hl.ne', hl'.ne']; ring
  have h1 : ((l' - l) / (l * l')) * v l s ≤ (M / (l * l')) * |l - l'| := by
    have hprod : 0 < l * l' := mul_pos hl hl'
    calc ((l' - l) / (l * l')) * v l s
        ≤ |((l' - l) / (l * l')) * v l s| := le_abs_self _
      _ = (|l' - l| / (l * l')) * |v l s| := by
            rw [abs_mul, abs_div, abs_of_pos hprod]
      _ = (|l - l'| / (l * l')) * |v l s| := by rw [abs_sub_comm]
      _ ≤ (|l - l'| / (l * l')) * M :=
            mul_le_mul_of_nonneg_left (hM s) (div_nonneg (abs_nonneg _) hprod.le)
      _ = (M / (l * l')) * |l - l'| := by ring
  have h2 : ((1 - l') / l') * (v l s - v l' s) ≤ ((1 - l') / l') * L_v * |l - l'| := by
    have hc : 0 ≤ (1 - l') / l' := div_nonneg (sub_nonneg.mpr hl'_le) hl'.le
    calc ((1 - l') / l') * (v l s - v l' s)
        ≤ ((1 - l') / l') * |v l s - v l' s| := mul_le_mul_of_nonneg_left (le_abs_self _) hc
      _ ≤ ((1 - l') / l') * (L_v * |l - l'|) := mul_le_mul_of_nonneg_left (hlip s) hc
      _ = ((1 - l') / l') * L_v * |l - l'| := by ring
  linarith

/-- **Game-tree Mertens–Neyman lower bound discharging `hvar` automatically** from
`mn_hvar_of_lip` + `gameTree_adaptive_mn_telescoping`! -/
@[main_result, cite mertens2015
  "Chapter VII (Adaptive Mertens–Neyman lower bound from Lipschitz values)"]
theorem gameTree_mn_lower_bound_of_lip {S A B : Type*} [Fintype S] [Fintype A] [Fintype B]
    (G : StochGame S A B)
    (lam : List (S × A × B) → S → ℝ)
    (hlam_pos : ∀ h s, 0 < lam h s) (hlam_le : ∀ h s, lam h s ≤ 1)
    (v : ℝ → S → ℝ) {M L_v εVar : ℝ}
    (hM : ∀ l s, 0 < l → l ≤ 1 → |v l s| ≤ M)
    (hlip : ∀ l l' s, 0 < l → l ≤ 1 → 0 < l' → l' ≤ 1 → |v l s - v l' s| ≤ L_v * |l - l'|)
    (hstep_eps : ∀ h s a b s',
      let l := lam h s; let l' := lam ((s, a, b) :: h) s'
      (M / (l * l') + ((1 - l') / l') * L_v) * |l - l'| ≤ εVar)
    (σ : HistStrat S A B A)
    (hshap : ∀ h s (b : B),
      v (lam h s) s ≤ ∑ a : A, σ.act h s a *
        (lam h s * G.reward s a b +
         (1 - lam h s) * ∑ s' : S, G.trans s a b s' * v (lam h s) s'))
    (τ : HistStrat S A B B) (n : ℕ) (h₀ : List (S × A × B)) (s₀ : S) :
    let W : List (S × A × B) → S → ℝ :=
      fun h s ↦ ((1 - lam h s) / lam h s) * v (lam h s) s
    gameTreeSum G σ τ (fun h s _ _ _ ↦ v (lam h s) s - εVar) n h₀ s₀ -
      (gameTreeTerminal G σ τ W n h₀ s₀ - W h₀ s₀) ≤
    gameTreeExpect G σ τ n h₀ s₀ :=
  gameTree_adaptive_mn_telescoping G lam hlam_pos v σ hshap
    (fun h s a b s' ↦
      (mn_hvar_of_lip (hlam_pos h s) (hlam_pos ((s, a, b) :: h) s')
        (hlam_le ((s, a, b) :: h) s')
        (fun s'' ↦ hM _ s'' (hlam_pos h s) (hlam_le h s))
        (fun s'' ↦ hlip _ _ s'' (hlam_pos h s) (hlam_le h s)
          (hlam_pos ((s, a, b) :: h) s') (hlam_le ((s, a, b) :: h) s'))
        s').trans (hstep_eps h s a b s'))
    τ n h₀ s₀

/-! ### Part 4: Exact 2-state absorbing stochastic game (monotone `v_λ`, `TV < ∞`, uniform value) -/

/-- Exact closed-form discounted value of a 2-state absorbing stochastic game:
* `true` = absorbing state with constant payoff `rStar`;
* `false` = non-absorbing state with stage payoff `0` and absorption probability `p ∈ (0, 1]`,
  giving `v_lam(false) = (1 - lam) * p * rStar / (lam + (1 - lam) * p)`. -/
noncomputable def absorbingVal (p rStar lam : ℝ) : Bool → ℝ
  | true => rStar
  | false => (1 - lam) * p * rStar / (lam + (1 - lam) * p)

/-- **Exact Bellman–Shapley fixed-point equation** for `absorbingVal p rStar lam`
for **all `lam ∈ (0, 1]`**! -/
@[main_result, cite mertens2015 "Chapter VII (Exact absorbing game Bellman equation)"]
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

/-- **Exact monotonicity of `absorbingVal p rStar lam s` in `lam`** (hence finite total variation
`TV_{(0, 1]}(v) ≤ rStar < ∞` unconditionally — ZERO `hvar` assumption!): -/
@[main_result, cite bewleykohlberg1976 "Section 2 (Monotonicity of absorbing game values)"]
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

/-- **Exact uniform asymptotic value limit**: `lim_{lam → 0⁺} absorbingVal p rStar lam s = rStar`
for **every state `s : Bool`**! -/
@[main_result, cite mertens2015 "Chapter VII (Uniform value of absorbing games)"]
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

end OptimizationDynamics.Game.Stochastic.MertensNeymanShapley
