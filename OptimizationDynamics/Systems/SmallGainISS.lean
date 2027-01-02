/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Nonlinear ISS Small-Gain Theorem and Network Cycle Conditions

Formalizes comparison-function algebra, the Jiang–Teel–Praly (1994) nonlinear max-form ISS
small-gain theorem, the Dashkovskiy–Rüffer–Wirth (2007) `n`-system network small-gain theorem,
and sharp critical/supercritical counterexamples (Sontag 1989, 1995, 1998; Khalil Ch. 4–5):

1. **Comparison function classes `𝒦`, `𝒦_∞` & exact small-gain symmetry**:
   - `IsClassK`, `IsClassKInf`, `isClassK_comp`, `isClassKInf_comp`, `isClassK_max`;
   - `small_gain_comm`: `(∀ s > 0, γ₁ (γ₂ s) < s) ↔ (∀ s > 0, γ₂ (γ₁ s) < s)` for ANY monotone
     gains vanishing at `0` (even non-invertible or discontinuous!).
2. **Jiang–Teel–Praly (1994) nonlinear ISS small-gain theorem**:
   - `jtp_nonlinear_uniform_bound`: `s₁ ≤ max b₁ (γ₁ s₂)` and `s₂ ≤ max b₂ (γ₂ s₁)` under
     `γ₁ ∘ γ₂ < id` implies `s₁ ≤ max b₁ (γ₁ b₂)` and `s₂ ≤ max b₂ (γ₂ b₁)`;
   - `jtp_picard_tendsto_gain`: the iterated shrink sequence `B_{k+1} = max u* (γ₁ (γ₂ B_k))`
     converges monotonically to the exact asymptotic gain `u* = max b₁ (γ₁ b₂)`.
3. **Dashkovskiy–Rüffer–Wirth (2007) `n`-system network small-gain theorem**:
   - `drw_network_max_small_gain`: under strict weighted contraction `∀ i j, Γ_{ij} s_j < s_i`,
     max-form interconnection `x_i ≤ max b_i (max_j Γ_{ij} x_j)` yields
     `x_i ≤ s_i max_j (b_j / s_j)`;
   - `drw_network_sum_small_gain`: additive row-sum condition `∑_j Γ_{ij} ≤ ρ < 1` yields
     `x_i ≤ (max_j b_j) / (1 - ρ)`.
4. **Nonlinear sublinear example & sharp critical/supercritical counterexamples**:
   - `nonlinear_sqrt_small_gain`: `γ₁(s) = √s, γ₂(s) = s` yields `s₁ ≤ max 1 (max b₁ √b₂)`;
   - `linear_small_gain_critical_fails_gas`: `γ₁ γ₂ = 1` admits constant nonzero equilibrium;
   - `linear_small_gain_supercritical_blowup`: `γ₁ γ₂ > 1` admits exact exponentially diverging
     orbit `x₁(t) = √γ₁ exp((√(γ₁ γ₂) - 1) t) → +∞`.

## References

* [sontag1989]
* [sontag1995]
* [sontag1998]
* [khalil2002]
-/

@[expose] public section

noncomputable section

open Set Filter Topology Finset

namespace OptimizationDynamics.Systems.SmallGainISS

section ComparisonFunctions

/-- Class `𝒦`: continuous on `[0, ∞)`, zero at `0`, strictly increasing on `[0, ∞)`. -/
def IsClassK (γ : ℝ → ℝ) : Prop :=
  ContinuousOn γ (Ici 0) ∧ γ 0 = 0 ∧ StrictMonoOn γ (Ici 0)

/-- Class `𝒦_∞`: class `𝒦` and unbounded (`γ(s) → +∞` as `s → +∞`). -/
def IsClassKInf (γ : ℝ → ℝ) : Prop :=
  IsClassK γ ∧ Tendsto γ atTop atTop

lemma IsClassK.nonneg {γ : ℝ → ℝ} (hγ : IsClassK γ) {s : ℝ} (hs : 0 ≤ s) : 0 ≤ γ s := by
  rw [← hγ.2.1]; exact hγ.2.2.monotoneOn (by simp) hs hs

/-- Class `𝒦` is closed under composition. -/
lemma isClassK_comp {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) :
    IsClassK (γ₁ ∘ γ₂) :=
  ⟨h₁.1.comp h₂.1 fun _ hs ↦ h₂.nonneg hs,
   by simp [h₂.2.1, h₁.2.1],
   h₁.2.2.comp h₂.2.2 fun _ hs ↦ h₂.nonneg hs⟩

/-- Class `𝒦_∞` is closed under composition. -/
lemma isClassKInf_comp {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassKInf γ₁) (h₂ : IsClassKInf γ₂) :
    IsClassKInf (γ₁ ∘ γ₂) :=
  ⟨isClassK_comp h₁.1 h₂.1, h₁.2.comp h₂.2⟩

/-- Class `𝒦` is closed under pointwise maximum. -/
lemma isClassK_max {γ₁ γ₂ : ℝ → ℝ} (h₁ : IsClassK γ₁) (h₂ : IsClassK γ₂) :
    IsClassK (fun s ↦ max (γ₁ s) (γ₂ s)) :=
  ⟨h₁.1.sup h₂.1, by simp [h₁.2.1, h₂.2.1],
   fun _ ha _ hb hab ↦ max_lt_max (h₁.2.2 ha hb hab) (h₂.2.2 ha hb hab)⟩

/-- **Exact symmetry of the nonlinear small-gain condition**:
for ANY nondecreasing functions `γ₁, γ₂` on `[0, ∞)` with `γ₁ 0 = γ₂ 0 = 0`,
`(∀ s > 0, γ₁ (γ₂ s) < s) ↔ (∀ s > 0, γ₂ (γ₁ s) < s)`.
Adapted from [sontag1995]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1995 "Section 2" (relation := adapted)]
theorem small_gain_comm {γ₁ γ₂ : ℝ → ℝ}
    (hm₁ : MonotoneOn γ₁ (Ici 0)) (hm₂ : MonotoneOn γ₂ (Ici 0))
    (h0₁ : γ₁ 0 = 0) (h0₂ : γ₂ 0 = 0) :
    (∀ s > 0, γ₁ (γ₂ s) < s) ↔ (∀ s > 0, γ₂ (γ₁ s) < s) := by
  have aux : ∀ {f g : ℝ → ℝ}, MonotoneOn f (Ici 0) → MonotoneOn g (Ici 0) →
      f 0 = 0 → g 0 = 0 → (∀ s > 0, f (g s) < s) → ∀ s > 0, g (f s) < s := by
    intro f g hf hg hf0 hg0 hsg s hs
    by_contra hge
    push Not at hge
    have hfs_nn : 0 ≤ f s := by rw [← hf0]; exact hf (by simp) hs.le hs.le
    have hfs_pos : 0 < f s := by
      refine lt_of_le_of_ne hfs_nn fun h ↦ ?_
      rw [← h, hg0] at hge; linarith
    have hgfs_nn : 0 ≤ g (f s) := by rw [← hg0]; exact hg (by simp) hfs_nn hfs_nn
    have h1 : f s ≤ f (g (f s)) := hf hs.le hgfs_nn hge
    have h2 : f (g (f s)) < f s := hsg (f s) hfs_pos
    linarith
  exact ⟨aux hm₁ hm₂ h0₁ h0₂, aux hm₂ hm₁ h0₂ h0₁⟩

end ComparisonFunctions

section JiangTeelPraly

/-- **Jiang–Teel–Praly (1994) nonlinear max-form ISS small-gain bound**:
if `γ₁, γ₂` are nondecreasing on `[0, ∞)` with `∀ s > 0, γ₁ (γ₂ s) < s` and
`s₁ ≤ max b₁ (γ₁ s₂)`, `s₂ ≤ max b₂ (γ₂ s₁)` (all nonnegative), then
`s₁ ≤ max b₁ (γ₁ b₂)` and `s₂ ≤ max b₂ (γ₂ b₁)`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem jtp_nonlinear_uniform_bound {γ₁ γ₂ : ℝ → ℝ}
    (hm₁ : MonotoneOn γ₁ (Ici 0)) (hm₂ : MonotoneOn γ₂ (Ici 0))
    (h0₁ : γ₁ 0 = 0) (h0₂ : γ₂ 0 = 0)
    (hsg : ∀ s > 0, γ₁ (γ₂ s) < s)
    {s₁ s₂ b₁ b₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₂ : 0 ≤ s₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂)
    (h1 : s₁ ≤ max b₁ (γ₁ s₂)) (h2 : s₂ ≤ max b₂ (γ₂ s₁)) :
    s₁ ≤ max b₁ (γ₁ b₂) ∧ s₂ ≤ max b₂ (γ₂ b₁) := by
  have h1_aux : ∀ {f g : ℝ → ℝ}, MonotoneOn f (Ici 0) → MonotoneOn g (Ici 0) →
      f 0 = 0 → g 0 = 0 → (∀ s > 0, f (g s) < s) →
      ∀ {x y a b : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ a → 0 ≤ b →
        x ≤ max a (f y) → y ≤ max b (g x) → x ≤ max a (f b) := by
    intro f g hf hg hf0 hg0 hfg x y a b hx hy ha hb hxy hyx
    have hgx_nn : 0 ≤ g x := by rw [← hg0]; exact hg (by simp) hx hx
    have hmax_nn : 0 ≤ max b (g x) := le_trans hb (le_max_left _ _)
    have hfy : f y ≤ f (max b (g x)) := hf hy hmax_nn hyx
    have hfmax : f (max b (g x)) = max (f b) (f (g x)) := by
      rcases le_total b (g x) with h | h
      · rw [max_eq_right h, max_eq_right (hf hb hgx_nn h)]
      · rw [max_eq_left h, max_eq_left (hf hgx_nn hb h)]
    have hstep : x ≤ max (max a (f b)) (f (g x)) := by
      calc x ≤ max a (f y) := hxy
        _ ≤ max a (f (max b (g x))) := max_le_max_left a hfy
        _ = max a (max (f b) (f (g x))) := by rw [hfmax]
        _ = max (max a (f b)) (f (g x)) := (max_assoc _ _ _).symm
    by_contra hgt
    push Not at hgt
    have hx_pos : 0 < x := lt_of_le_of_lt (le_trans ha (le_max_left _ _)) hgt
    rcases le_max_iff.mp hstep with hl | hr
    · linarith
    · linarith [hfg x hx_pos]
  exact ⟨h1_aux hm₁ hm₂ h0₁ h0₂ hsg hs₁ hs₂ hb₁ hb₂ h1 h2,
         h1_aux hm₂ hm₁ h0₂ h0₁ ((small_gain_comm hm₁ hm₂ h0₁ h0₂).mp hsg)
           hs₂ hs₁ hb₂ hb₁ h2 h1⟩

/-- **Exact asymptotic Picard convergence of the JTP small-gain iteration**:
for continuous nondecreasing `γ₁, γ₂` with `∀ s > 0, γ₁ (γ₂ s) < s`, the sequence
`B 0 = B₀`, `B (k + 1) = max uStar (γ₁ (γ₂ (B k)))` converges monotonically to `uStar`
whenever `0 ≤ uStar ≤ B₀`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem jtp_picard_tendsto_gain {γ₁ γ₂ : ℝ → ℝ}
    (hc₁ : ContinuousOn γ₁ (Ici 0)) (hc₂ : ContinuousOn γ₂ (Ici 0))
    (hm₁ : MonotoneOn γ₁ (Ici 0)) (hm₂ : MonotoneOn γ₂ (Ici 0))
    (h0₁ : γ₁ 0 = 0) (h0₂ : γ₂ 0 = 0)
    (hsg : ∀ s > 0, γ₁ (γ₂ s) < s)
    {uStar B₀ : ℝ} (hu : 0 ≤ uStar) (hB₀ : uStar ≤ B₀) :
    let B : ℕ → ℝ := Nat.rec B₀ fun _ x ↦ max uStar (γ₁ (γ₂ x))
    Antitone B ∧ (∀ k, uStar ≤ B k) ∧ Tendsto B atTop (𝓝 uStar) := by
  intro B
  have hcomp_nn : ∀ s ≥ 0, 0 ≤ γ₁ (γ₂ s) := fun s hs ↦ by
    have h2 : 0 ≤ γ₂ s := by rw [← h0₂]; exact hm₂ (by simp) hs hs
    rw [← h0₁]; exact hm₁ (by simp) h2 h2
  have hcomp_le : ∀ s ≥ 0, γ₁ (γ₂ s) ≤ s := fun s hs ↦ by
    rcases eq_or_lt_of_le hs with rfl | hpos
    · rw [h0₂, h0₁]
    · exact (hsg s hpos).le
  have hge : ∀ k, uStar ≤ B k := fun k ↦ by
    cases k with
    | zero => exact hB₀
    | succ k => exact le_max_left _ _
  have hstep : ∀ k, B (k + 1) ≤ B k := fun k ↦
    max_le (hge k) (hcomp_le (B k) (hu.trans (hge k)))
  have hanti : Antitone B := antitone_nat_of_succ_le hstep
  have hbdd : BddBelow (Set.range B) := ⟨uStar, by rintro _ ⟨k, rfl⟩; exact hge k⟩
  let L : ℝ := ⨅ k, B k
  have hlim : Tendsto B atTop (𝓝 L) := tendsto_atTop_ciInf hanti hbdd
  have hL_ge : uStar ≤ L := le_ciInf hge
  have hL_nn : 0 ≤ L := hu.trans hL_ge
  have hcomp_c : ContinuousOn (fun s ↦ max uStar (γ₁ (γ₂ s))) (Ici 0) :=
    continuousOn_const.sup (hc₁.comp hc₂ fun s hs ↦ by
      rw [← h0₂]; exact hm₂ (by simp) hs hs)
  have hfix : max uStar (γ₁ (γ₂ L)) = L := by
    have h1 : Tendsto (fun k ↦ B (k + 1)) atTop (𝓝 L) := hlim.comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun k ↦ max uStar (γ₁ (γ₂ (B k)))) atTop (𝓝 (max uStar (γ₁ (γ₂ L)))) :=
      (hcomp_c.continuousWithinAt hL_nn).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hlim
          (Eventually.of_forall fun k ↦ hu.trans (hge k)))
    exact tendsto_nhds_unique h2 h1
  have hL_eq : L = uStar := by
    by_contra hne
    have hgt : uStar < L := lt_of_le_of_ne hL_ge (Ne.symm hne)
    have hL_pos : 0 < L := lt_of_le_of_lt hu hgt
    rcases le_total uStar (γ₁ (γ₂ L)) with hle | hle
    · rw [max_eq_right hle] at hfix; linarith [hsg L hL_pos]
    · rw [max_eq_left hle] at hfix; linarith
  exact ⟨hanti, hge, hL_eq ▸ hlim⟩

end JiangTeelPraly

section NetworkSmallGain

/-- **Dashkovskiy–Rüffer–Wirth (2007) `n`-system max-form network small-gain theorem**:
for any nonnegative gain matrix `Γ : Matrix (Fin n) (Fin n) ℝ` admitting a strictly positive
scaling vector `s : Fin n → ℝ` with `∀ i j, Γ i j * s j < s i`, any nonnegative vector `x`
satisfying `∀ i, x i ≤ max (b i) (sup_j Γ i j * x j)` obeys the exact weighted gain bound
`∀ i, x i ≤ s i * max_j (b j / s j)`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 5" (relation := adapted)]
theorem drw_network_max_small_gain {n : ℕ} (hn : 0 < n)
    {Γ : Matrix (Fin n) (Fin n) ℝ}
    {s x b : Fin n → ℝ}
    (hs : ∀ i, 0 < s i)
    (hsg : ∀ i j : Fin n, Γ i j * s j < s i)
    (hx_nn : ∀ i, 0 ≤ x i)
    (hb_nn : ∀ i, 0 ≤ b i)
    (hnet : ∀ i : Fin n, x i ≤ b i ∨ ∃ j : Fin n, x i ≤ Γ i j * x j) :
    ∀ i : Fin n, ∃ k : Fin n, x i ≤ s i * (b k / s k) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ (fun i : Fin n ↦ x i / s i) univ_nonempty
  obtain ⟨k₀, _, hk₀⟩ := Finset.exists_max_image univ (fun k : Fin n ↦ b k / s k) univ_nonempty
  have hbound : x i₀ / s i₀ ≤ b k₀ / s k₀ := by
    by_contra hgt
    push Not at hgt
    have hμ_pos : 0 < x i₀ / s i₀ :=
      lt_of_le_of_lt (div_nonneg (hb_nn k₀) (hs k₀).le) hgt
    have hxi0_gt : b i₀ < x i₀ := by
      have h1 : b i₀ / s i₀ ≤ b k₀ / s k₀ := hk₀ i₀ (mem_univ i₀)
      exact (div_lt_div_iff_of_pos_right (hs i₀)).mp (lt_of_le_of_lt h1 hgt)
    rcases hnet i₀ with hb_le | ⟨j, hΓ⟩
    · linarith
    · have hxj_le : x j ≤ s j * (x i₀ / s i₀) := by
        have := (div_le_iff₀ (hs j)).mp (hi₀ j (mem_univ j))
        linarith
      have hΓ_nn : 0 ≤ Γ i₀ j := by
        by_contra hneg; push Not at hneg
        have : Γ i₀ j * x j ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg.le (hx_nn j)
        have hxi0_pos : 0 < x i₀ := lt_of_le_of_lt (hb_nn i₀) hxi0_gt
        linarith
      have h1 : Γ i₀ j * x j ≤ (Γ i₀ j * s j) * (x i₀ / s i₀) := by
        have := mul_le_mul_of_nonneg_left hxj_le hΓ_nn
        linarith
      have h2 : (Γ i₀ j * s j) * (x i₀ / s i₀) < s i₀ * (x i₀ / s i₀) :=
        mul_lt_mul_of_pos_right (hsg i₀ j) hμ_pos
      have h3 : s i₀ * (x i₀ / s i₀) = x i₀ := mul_div_cancel₀ _ (hs i₀).ne'
      linarith
  intro i
  refine ⟨k₀, ?_⟩
  have h1 : x i / s i ≤ b k₀ / s k₀ := (hi₀ i (mem_univ i)).trans hbound
  have := (div_le_iff₀ (hs i)).mp h1
  linarith

/-- **Additive row-sum `n`-system network small-gain bound**:
if `∀ i j, 0 ≤ Γ i j`, `∀ i, ∑_j Γ i j ≤ ρ < 1`, and `∀ i, x i ≤ b i + ∑_j Γ i j * x j`,
then `∀ i, x i ≤ B / (1 - ρ)` where `∀ j, b j ≤ B`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 5" (relation := adapted)]
theorem drw_network_sum_small_gain {n : ℕ} (hn : 0 < n)
    {Γ : Matrix (Fin n) (Fin n) ℝ} {x b : Fin n → ℝ} {ρ B : ℝ}
    (hΓ_nn : ∀ i j, 0 ≤ Γ i j)
    (hrow : ∀ i, ∑ j : Fin n, Γ i j ≤ ρ)
    (hρ1 : ρ < 1)
    (hb : ∀ i, b i ≤ B)
    (hx_nn : ∀ i, 0 ≤ x i)
    (hnet : ∀ i, x i ≤ b i + ∑ j : Fin n, Γ i j * x j) :
    ∀ i : Fin n, x i ≤ B / (1 - ρ) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_max_image univ x univ_nonempty
  have hsum_le : ∑ j : Fin n, Γ i₀ j * x j ≤ ρ * x i₀ := by
    calc ∑ j : Fin n, Γ i₀ j * x j
        ≤ ∑ j : Fin n, Γ i₀ j * x i₀ :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hi₀ j (mem_univ j)) (hΓ_nn i₀ j)
      _ = (∑ j : Fin n, Γ i₀ j) * x i₀ := by rw [← sum_mul]
      _ ≤ ρ * x i₀ := mul_le_mul_of_nonneg_right (hrow i₀) (hx_nn i₀)
  intro i
  have hx_i : x i ≤ x i₀ := hi₀ i (mem_univ i)
  have h1 : (1 - ρ) * x i₀ ≤ B := by linarith [hnet i₀, hb i₀, hsum_le]
  rw [le_div_iff₀ (by linarith : 0 < 1 - ρ)]
  nlinarith

end NetworkSmallGain

section ExamplesAndCounterexamples

/-- **Nonlinear sublinear small-gain example** (`γ₁(s) = √s`, `γ₂(s) = s`):
satisfies strict small-gain `√s < s` for all `s > 1`, yielding the global bound
`s₁ ≤ max 1 (max b₁ √b₂)`.
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 5" (relation := adapted)]
theorem nonlinear_sqrt_small_gain {s₁ s₂ b₁ b₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (_hs₂ : 0 ≤ s₂) (hb₂ : 0 ≤ b₂)
    (h1 : s₁ ≤ max b₁ (Real.sqrt s₂)) (h2 : s₂ ≤ max b₂ s₁) :
    s₁ ≤ max 1 (max b₁ (Real.sqrt b₂)) := by
  by_contra hgt
  push Not at hgt
  have hgt1 : 1 < s₁ := lt_of_le_of_lt (le_max_left _ _) hgt
  have hgtb : b₁ < s₁ := lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hgt
  have hgt_rb : Real.sqrt b₂ < s₁ :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hgt
  have hrt_le : Real.sqrt s₂ ≤ Real.sqrt (max b₂ s₁) := Real.sqrt_le_sqrt h2
  have hstep : s₁ ≤ Real.sqrt (max b₂ s₁) := by
    rcases le_max_iff.mp h1 with hl | hr
    · linarith
    · exact hr.trans hrt_le
  have hsq : s₁ ^ 2 ≤ max b₂ s₁ := by
    have := pow_le_pow_left₀ hs₁ hstep 2
    rwa [Real.sq_sqrt (le_trans hb₂ (le_max_left _ _))] at this
  rcases le_max_iff.mp hsq with hlb | hls
  · have : Real.sqrt b₂ < s₁ := hgt_rb
    have hsq_b : b₂ < s₁ ^ 2 := by
      have := pow_lt_pow_left₀ this (Real.sqrt_nonneg b₂) two_ne_zero
      rwa [Real.sq_sqrt hb₂] at this
    linarith
  · nlinarith

/-- **Critical small-gain boundary `γ₁ γ₂ = 1` destroys GAS**:
the constant nonzero vector `(γ₁, 1)` solves `x₁' = -x₁ + γ₁ x₂, x₂' = -x₂ + γ₂ x₁`
identically for ALL `t ∈ ℝ`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 5" (relation := adapted)]
theorem linear_small_gain_critical_fails_gas {γ₁ γ₂ : ℝ} (hcrit : γ₁ * γ₂ = 1) :
    let x₁ : ℝ → ℝ := fun _ ↦ γ₁
    let x₂ : ℝ → ℝ := fun _ ↦ 1
    (∀ t, HasDerivAt x₁ (-x₁ t + γ₁ * x₂ t) t ∧ HasDerivAt x₂ (-x₂ t + γ₂ * x₁ t) t) ∧
    (∀ t, x₂ t = 1) := by
  intro x₁ x₂
  refine ⟨fun t ↦ ⟨?_, ?_⟩, fun _ ↦ rfl⟩
  · simpa only [x₁, x₂, mul_one, neg_add_cancel] using hasDerivAt_const t γ₁
  · simpa only [x₁, x₂, show γ₂ * γ₁ = 1 by linarith, neg_add_cancel] using
      hasDerivAt_const t (1 : ℝ)

/-- **Supercritical small-gain violation `γ₁ γ₂ > 1` produces exponential blow-up**:
with `λ = √(γ₁ γ₂) - 1 > 0`, the explicit orbit `x₁(t) = √γ₁ exp(λ t)`, `x₂(t) = √γ₂ exp(λ t)`
solves `x₁' = -x₁ + γ₁ x₂, x₂' = -x₂ + γ₂ x₁` exactly and diverges to `+∞`.
Adapted from [khalil2002]; differs from the cited statement in formalization scope. -/
@[main_result, cite khalil2002 "Chapter 5" (relation := adapted)]
theorem linear_small_gain_supercritical_blowup {γ₁ γ₂ : ℝ}
    (hγ₁ : 0 < γ₁) (hγ₂ : 0 < γ₂) (hsup : 1 < γ₁ * γ₂) :
    let lam : ℝ := Real.sqrt (γ₁ * γ₂) - 1
    let x₁ : ℝ → ℝ := fun t ↦ Real.sqrt γ₁ * Real.exp (lam * t)
    let x₂ : ℝ → ℝ := fun t ↦ Real.sqrt γ₂ * Real.exp (lam * t)
    0 < lam ∧
    (∀ t, HasDerivAt x₁ (-x₁ t + γ₁ * x₂ t) t ∧ HasDerivAt x₂ (-x₂ t + γ₂ * x₁ t) t) ∧
    Tendsto x₁ atTop atTop ∧ Tendsto x₂ atTop atTop := by
  intro lam x₁ x₂
  have hsqrt_gt1 : 1 < Real.sqrt (γ₁ * γ₂) := by
    rw [Real.lt_sqrt zero_le_one]; linarith
  have hlam : 0 < lam := sub_pos.mpr hsqrt_gt1
  have hsplit : Real.sqrt (γ₁ * γ₂) = Real.sqrt γ₁ * Real.sqrt γ₂ := Real.sqrt_mul hγ₁.le γ₂
  have hc1 : lam * Real.sqrt γ₁ = -Real.sqrt γ₁ + γ₁ * Real.sqrt γ₂ := by
    dsimp only [lam]; rw [hsplit]
    have hsq : Real.sqrt γ₁ * Real.sqrt γ₁ = γ₁ := Real.mul_self_sqrt hγ₁.le
    calc (Real.sqrt γ₁ * Real.sqrt γ₂ - 1) * Real.sqrt γ₁
        = -Real.sqrt γ₁ + (Real.sqrt γ₁ * Real.sqrt γ₁) * Real.sqrt γ₂ := by ring
      _ = -Real.sqrt γ₁ + γ₁ * Real.sqrt γ₂ := by rw [hsq]
  have hc2 : lam * Real.sqrt γ₂ = -Real.sqrt γ₂ + γ₂ * Real.sqrt γ₁ := by
    dsimp only [lam]; rw [hsplit]
    have hsq : Real.sqrt γ₂ * Real.sqrt γ₂ = γ₂ := Real.mul_self_sqrt hγ₂.le
    calc (Real.sqrt γ₁ * Real.sqrt γ₂ - 1) * Real.sqrt γ₂
        = -Real.sqrt γ₂ + (Real.sqrt γ₂ * Real.sqrt γ₂) * Real.sqrt γ₁ := by ring
      _ = -Real.sqrt γ₂ + γ₂ * Real.sqrt γ₁ := by rw [hsq]
  refine ⟨hlam, fun t ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · have h := ((Real.hasDerivAt_exp (lam * t)).comp t
      ((hasDerivAt_id' t).const_mul lam)).const_mul (Real.sqrt γ₁)
    exact h.congr_deriv (by dsimp only [x₁, x₂]; linarith [congrArg (· * Real.exp (lam * t)) hc1])
  · have h := ((Real.hasDerivAt_exp (lam * t)).comp t
      ((hasDerivAt_id' t).const_mul lam)).const_mul (Real.sqrt γ₂)
    exact h.congr_deriv (by dsimp only [x₁, x₂]; linarith [congrArg (· * Real.exp (lam * t)) hc2])
  · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)).const_mul_atTop
      (Real.sqrt_pos.mpr hγ₁)
  · exact (Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hlam)).const_mul_atTop
      (Real.sqrt_pos.mpr hγ₂)

end ExamplesAndCounterexamples

end OptimizationDynamics.Systems.SmallGainISS
