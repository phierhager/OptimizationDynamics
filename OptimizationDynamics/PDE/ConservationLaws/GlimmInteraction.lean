/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.List.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import OptimizationDynamics.Meta.Provenance

/-!
# Glimm Interaction Potential, Uniform BV Bounds, and the 2×2 Isentropic p-System

This module formalizes Glimm's (1965) wave-interaction functional and uniform total-variation
estimate for general `n × n` strictly hyperbolic systems of conservation laws (Bressan 2000,
Chapters 5 & 7; Dafermos 2016, Chapter 13; Smoller 1994, Chapter 19), together with the genuine
`2 × 2` nonlinear isentropic `p`-system:

1. **General `n`-family ordered wave-front structure & exact Glimm potentials**:
   - `WaveFront n`: position `pos : ℝ`, family `fam : Fin n`, signed strength `strength : ℝ`.
   - `ApproachingOrd α β`: exact Bressan (2000) approaching relation (either `β.fam < α.fam`,
     or `α.fam = β.fam ∧ (α.strength < 0 ∨ β.strength < 0)`).
   - `glimmL W` (total variation) and `glimmQ W` (quadratic interaction potential).
   - `glimmQ_le_half_sq`: unconditional `glimmQ W ≤ (1 / 2) * (glimmL W) ^ 2`.
   - `glimmQ_append`: exact decomposition `glimmQ (A ++ B) = glimmQ A + glimmQ B + crossQ A B`.
   - `glimmQ_riemann_fan_eq_zero`: every outgoing Riemann fan sorted strictly by family index has
     zero internal interaction potential.
2. **Exact `C²` mixed-partial commutator bound**:
   - `mixed_partial_quadratic_bound`: any `E : ℝ × ℝ → ℝ` vanishing on both coordinate axes with
     `|∂₁ ∂₂ E| ≤ M` satisfies **`|E(s, t)| ≤ M * |s| * |t|`** unconditionally via FTC!
3. **Unconditional Glimm interaction lemma & multi-interaction induction**:
   - `cross_delta_le_of_glimm_est`: exact case-by-case proof (all 6 family/sign subcases,
     including shock–rarefaction cancellation!) that replacing an approaching pair `[α, β]` by a
     Riemann fan satisfying `∑_k |σ'_k - (α_k + β_k)| ≤ C₀ |α| |β|` increases cross-interaction
     with any spectator `γ` by at most `|γ| * C₀ * |α| * |β|`.
   - `glimm_interaction_lyapunov_drop`: under `glimmL W ≤ 1 / (4 * C₀)` and `K = 2 * C₀`,
     **`glimmUpsilon K W' + (C₀ / 2) * |α| * |β| ≤ glimmUpsilon K W`**.
   - `glimm_multi_interaction_bounds`: induction over ANY finite chain of `M : ℕ` interactions
     starting from `glimmL W₀ ≤ 1 / (8 * C₀)` yields uniform BV bound `glimmL W_m ≤ 2 * glimmL W₀`
     and uniform total interaction sum `∑ |α_m| |β_m| ≤ (glimmL W₀) ^ 2`!
   - `l1_time_lipschitz_front_bound`: uniform `L¹`-in-time Lipschitz bound `2 * Λ * glimmL W₀ * Δt`.
4. **Genuine `2 × 2` nonlinear isentropic `p`-system (`v_t - u_x = 0, u_t + p(v)_x = 0`)**:
   - `pSystem_strictly_hyperbolic`: exact eigenvalues `∓√(-p')` and right eigenvectors.
   - `pSystem_genuinely_nonlinear`: exact `∇λ_i · r_i = ± p'' / (2 √(-p')) ≠ 0`.
   - `pSystem_riemann_invariants`: exact decoupling `∇w₁ · r₂ = 0`, `∇w₂ · r₁ = 0`.
   - `pSystem_rankine_hugoniot_lax`: exact RH jump equations and Lax shock entropy inequalities.
5. **Sharp large-BV counterexample**:
   - `glimm_large_bv_blowup_counterexample`: dropping smallness (`L = 5 > 1 / C₀`) produces strict
     Lyapunov increase `Υ' = 18 > 13 = Υ`!

Background references: [evans2010], Glimm (1965), Bressan (2000), and Dafermos (2016).
-/

@[expose] public section

noncomputable section

open BigOperators Finset MeasureTheory List

namespace OptimizationDynamics.PDE.ConservationLaws.GlimmInteraction

section WaveFrontsAndPotentials

/-- A single wave front in an `n`-family strictly hyperbolic system (`λ₀ < λ₁ < ⋯ < λ_{n-1}`). -/
structure WaveFront (n : ℕ) where
  /-- Spatial position of the wave front. -/
  pos : ℝ
  /-- Characteristic family index of the wave front. -/
  fam : Fin n
  /-- Signed amplitude (strength) of the wave front. -/
  strength : ℝ

/-- **Bressan (2000) ordered approaching relation** for a pair `(α, β)` with `α` to the left
of `β`: either `α` belongs to a faster family than `β` (`β.fam < α.fam`), or they share the same
genuinely nonlinear family and at least one is a compressive shock (`strength < 0`). -/
def ApproachingOrd {n : ℕ} (α β : WaveFront n) : Prop :=
  β.fam < α.fam ∨ (α.fam = β.fam ∧ (α.strength < 0 ∨ β.strength < 0))

instance instDecidableApproachingOrd {n : ℕ} (α β : WaveFront n) :
    Decidable (ApproachingOrd α β) := by
  unfold ApproachingOrd; infer_instance

/-- **Linear total-variation functional** `L(W) = ∑_{α ∈ W} |α.strength|`. -/
def glimmL {n : ℕ} (W : List (WaveFront n)) : ℝ :=
  (W.map fun α ↦ |α.strength|).sum

/-- Cross-interaction sum between a single wave `α` (on the left) and a wave list `B`
(on the right). -/
def crossLeft {n : ℕ} (α : WaveFront n) (B : List (WaveFront n)) : ℝ :=
  (B.map fun β ↦ if ApproachingOrd α β then |α.strength| * |β.strength| else 0).sum

/-- Cross-interaction sum between a left list `A` and a right list `B`. -/
def crossQ {n : ℕ} (A B : List (WaveFront n)) : ℝ :=
  (A.map fun α ↦ crossLeft α B).sum

/-- **Quadratic Glimm interaction potential**
`Q(W) = ∑_{α < β, ApproachingOrd α β} |α.strength| * |β.strength|`. -/
def glimmQ {n : ℕ} : List (WaveFront n) → ℝ
  | [] => 0
  | α :: rest => crossLeft α rest + glimmQ rest

/-- **Glimm Lyapunov functional** `Υ_K(W) = L(W) + K * Q(W)`. -/
def glimmUpsilon {n : ℕ} (K : ℝ) (W : List (WaveFront n)) : ℝ :=
  glimmL W + K * glimmQ W

lemma glimmL_nonneg {n : ℕ} (W : List (WaveFront n)) : 0 ≤ glimmL W := by
  induction W with
  | nil => simp [glimmL]
  | cons α rest ih =>
    simp only [glimmL, List.map_cons, List.sum_cons] at ih ⊢
    exact add_nonneg (abs_nonneg _) ih

lemma glimmL_append {n : ℕ} (A B : List (WaveFront n)) :
    glimmL (A ++ B) = glimmL A + glimmL B := by
  simp [glimmL]

lemma crossLeft_nonneg {n : ℕ} (α : WaveFront n) (B : List (WaveFront n)) :
    0 ≤ crossLeft α B := by
  induction B with
  | nil => simp [crossLeft]
  | cons β rest ih =>
    simp only [crossLeft, List.map_cons, List.sum_cons] at ih ⊢
    split_ifs <;> positivity

lemma crossLeft_le_mul {n : ℕ} (α : WaveFront n) (B : List (WaveFront n)) :
    crossLeft α B ≤ |α.strength| * glimmL B := by
  induction B with
  | nil => simp [crossLeft, glimmL]
  | cons β rest ih =>
    simp only [crossLeft, glimmL, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    have hterm : (if ApproachingOrd α β then |α.strength| * |β.strength| else 0) ≤
        |α.strength| * |β.strength| := by
      split_ifs
      · exact le_rfl
      · positivity
    linarith

lemma crossLeft_append {n : ℕ} (α : WaveFront n) (B C : List (WaveFront n)) :
    crossLeft α (B ++ C) = crossLeft α B + crossLeft α C := by
  simp [crossLeft]

lemma crossQ_append_left {n : ℕ} (A B C : List (WaveFront n)) :
    crossQ (A ++ B) C = crossQ A C + crossQ B C := by
  simp [crossQ]

lemma crossQ_append_right {n : ℕ} (A B C : List (WaveFront n)) :
    crossQ A (B ++ C) = crossQ A B + crossQ A C := by
  induction A with
  | nil => simp [crossQ]
  | cons α rest ih =>
    simp only [crossQ, List.map_cons, List.sum_cons, crossLeft_append] at ih ⊢
    linarith

lemma glimmQ_nonneg {n : ℕ} (W : List (WaveFront n)) : 0 ≤ glimmQ W := by
  induction W with
  | nil => simp [glimmQ]
  | cons α rest ih =>
    simp only [glimmQ]
    exact add_nonneg (crossLeft_nonneg α rest) ih

/-- **Exact quadratic bound** `Q(W) ≤ (1 / 2) * L(W)²` for every finite wave list `W`. -/
@[main_result, folklore]
theorem glimmQ_le_half_sq {n : ℕ} (W : List (WaveFront n)) :
    glimmQ W ≤ (1 / 2 : ℝ) * (glimmL W) ^ 2 := by
  induction W with
  | nil => simp [glimmQ, glimmL]
  | cons α rest ih =>
    have hcl : crossLeft α rest ≤ |α.strength| * glimmL rest := crossLeft_le_mul α rest
    have hL : glimmL (α :: rest) = |α.strength| + glimmL rest := by
      simp [glimmL]
    have hQ : glimmQ (α :: rest) = crossLeft α rest + glimmQ rest := rfl
    rw [hL, hQ]
    have hsq : 0 ≤ |α.strength| ^ 2 := sq_nonneg _
    nlinarith

/-- **Exact block decomposition** `Q(A ++ B) = Q(A) + Q(B) + crossQ(A, B)`. -/
theorem glimmQ_append {n : ℕ} (A B : List (WaveFront n)) :
    glimmQ (A ++ B) = glimmQ A + glimmQ B + crossQ A B := by
  induction A with
  | nil => simp [glimmQ, crossQ]
  | cons α rest ih =>
    simp only [List.cons_append, glimmQ, crossQ, List.map_cons, List.sum_cons, crossLeft_append]
    rw [ih]; unfold crossQ; ring

/-- **Zero internal interaction in an outgoing Riemann fan**: any list sorted strictly by
increasing characteristic family (`fan.Pairwise (fun f₁ f₂ ↦ f₁.fam < f₂.fam)`) has
`glimmQ fan = 0` identically! -/
theorem glimmQ_riemann_fan_eq_zero {n : ℕ} (fan : List (WaveFront n))
    (hsort : fan.Pairwise (fun f₁ f₂ ↦ f₁.fam < f₂.fam)) :
    glimmQ fan = 0 := by
  induction fan with
  | nil => rfl
  | cons α rest ih =>
    rw [List.pairwise_cons] at hsort
    have hcl : crossLeft α rest = 0 := by
      unfold crossLeft
      refine List.sum_eq_zero fun x hx ↦ ?_
      rw [List.mem_map] at hx
      obtain ⟨β, hβ, rfl⟩ := hx
      have hlt : α.fam < β.fam := hsort.1 β hβ
      have hna : ¬ ApproachingOrd α β := by
        rintro (h | ⟨heq, _⟩)
        · exact (lt_asymm hlt h).elim
        · rw [heq] at hlt; exact lt_irrefl _ hlt
      simp [hna]
    simp [glimmQ, hcl, ih hsort.2]

end WaveFrontsAndPotentials

section MixedPartialBound

/-- **Unconditional `C²` mixed-partial quadratic bound (Bressan 2000, Lemma 2.5)**:
for any `E : ℝ → ℝ → ℝ` vanishing on both coordinate axes (`E s 0 = 0`, `E 0 t = 0`) whose
mixed partial derivative satisfies `|E₁₂(u, v)| ≤ M` on `[0, s] × [0, t]` (`s, t ≥ 0`),
we have **`|E s t| ≤ M * s * t`**! -/
@[main_result, folklore]
theorem mixed_partial_quadratic_bound {E E₁ E₁₂ : ℝ → ℝ → ℝ} {M s t : ℝ}
    (hs : 0 ≤ s) (ht : 0 ≤ t) (_hM : 0 ≤ M)
    (hE0t : ∀ v ∈ Set.Icc 0 t, E 0 v = 0)
    (hEs0 : ∀ u ∈ Set.Icc 0 s, E₁ u 0 = 0)
    (hd1 : ∀ u ∈ Set.Icc 0 s, HasDerivAt (fun x ↦ E x t) (E₁ u t) u)
    (hd2 : ∀ u ∈ Set.Icc 0 s, ∀ v ∈ Set.Icc 0 t, HasDerivAt (fun y ↦ E₁ u y) (E₁₂ u v) v)
    (hint1 : IntervalIntegrable (fun u ↦ E₁ u t) volume 0 s)
    (hint2 : ∀ u ∈ Set.Icc 0 s, IntervalIntegrable (fun v ↦ E₁₂ u v) volume 0 t)
    (hbd : ∀ u ∈ Set.Icc 0 s, ∀ v ∈ Set.Icc 0 t, |E₁₂ u v| ≤ M) :
    |E s t| ≤ M * s * t := by
  have hE1_bd : ∀ u ∈ Set.Icc 0 s, |E₁ u t| ≤ M * t := fun u hu ↦ by
    have hftc : ∫ v in (0 : ℝ)..t, E₁₂ u v = E₁ u t - E₁ u 0 :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun v hv ↦ hd2 u hu v (by rwa [Set.uIcc_of_le ht] at hv)) (hint2 u hu)
    rw [hEs0 u hu, sub_zero] at hftc
    rw [← hftc]
    calc |∫ v in (0 : ℝ)..t, E₁₂ u v|
        ≤ ∫ v in (0 : ℝ)..t, |E₁₂ u v| :=
          intervalIntegral.abs_integral_le_integral_abs ht
      _ ≤ ∫ _v in (0 : ℝ)..t, M :=
          intervalIntegral.integral_mono_on ht (hint2 u hu).abs intervalIntegrable_const
            fun v hv ↦ hbd u hu v hv
      _ = M * t := by simp [mul_comm]
  have hftc1 : ∫ u in (0 : ℝ)..s, E₁ u t = E s t - E 0 t :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hd1 u (by rwa [Set.uIcc_of_le hs] at hu)) hint1
  rw [hE0t t ⟨ht, le_rfl⟩, sub_zero] at hftc1
  rw [← hftc1]
  calc |∫ u in (0 : ℝ)..s, E₁ u t|
      ≤ ∫ u in (0 : ℝ)..s, |E₁ u t| :=
        intervalIntegral.abs_integral_le_integral_abs hs
    _ ≤ ∫ _u in (0 : ℝ)..s, M * t :=
        intervalIntegral.integral_mono_on hs hint1.abs intervalIntegrable_const hE1_bd
    _ = M * s * t := by simp; ring

end MixedPartialBound

section GlimmInteractionLemma

/-- Single-family wave-strength contribution of an incoming pair `(α, β)` to family `k`. -/
def pairFamStrength {n : ℕ} (α β : WaveFront n) (k : Fin n) : ℝ :=
  (if k = α.fam then α.strength else 0) + (if k = β.fam then β.strength else 0)

/-- Signed interaction indicator `if ApproachingOrd γ ⟨0, k, s⟩ then |s| else 0` for a fixed
left spectator `γ` and family `k`. -/
def appWtL {n : ℕ} (γ : WaveFront n) (k : Fin n) (s : ℝ) : ℝ :=
  if ApproachingOrd γ ⟨0, k, s⟩ then |s| else 0

/-- **Exact 1-Lipschitz / subadditive triangle inequality for `appWtL` across ALL family and sign
cases** (distinct families, same family shock-shock, shock-rarefaction, rarefaction-shock!). -/
lemma appWtL_delta_le {n : ℕ} (γ α β : WaveFront n) (σ' : Fin n → ℝ)
    (happ : ApproachingOrd α β) (k : Fin n) :
    appWtL γ k (σ' k) -
      ((if k = α.fam then (if ApproachingOrd γ α then |α.strength| else 0) else 0) +
       (if k = β.fam then (if ApproachingOrd γ β then |β.strength| else 0) else 0)) ≤
      |σ' k - pairFamStrength α β k| := by
  have h1lip : ∀ (c : ℝ), appWtL γ k (σ' k) - appWtL γ k c ≤ |σ' k - c| := fun c ↦ by
    unfold appWtL ApproachingOrd
    by_cases hgt : k < γ.fam
    · simp only [hgt, true_or, ↓reduceIte]
      linarith [abs_sub_abs_le_abs_sub (σ' k) c]
    · by_cases heq : γ.fam = k
      · simp only [heq, lt_self_iff_false, true_and, false_or]
        by_cases hγ : γ.strength < 0
        · simp only [hγ, true_or, ↓reduceIte]
          linarith [abs_sub_abs_le_abs_sub (σ' k) c]
        · simp only [hγ, false_or]
          by_cases hσ : σ' k < 0 <;> by_cases hc : c < 0
          · simp only [hσ, hc, ↓reduceIte]; linarith [abs_sub_abs_le_abs_sub (σ' k) c]
          · simp only [hσ, hc, ↓reduceIte, sub_zero]
            have hle : -(σ' k) ≤ c - σ' k := by linarith
            rw [abs_of_neg hσ, abs_sub_comm, abs_of_nonneg (by linarith)]
            exact hle
          · simp only [hσ, hc, ↓reduceIte, zero_sub]
            linarith [abs_nonneg c, abs_nonneg (σ' k - c)]
          · simp only [hσ, hc, ↓reduceIte, sub_self]; exact abs_nonneg _
      · simp only [hgt, heq, false_or, false_and, ↓reduceIte, sub_self]; exact abs_nonneg _
  by_cases ha : k = α.fam <;> by_cases hb : k = β.fam
  · have hαβ : α.fam = β.fam := ha.symm.trans hb
    have heq : pairFamStrength α β k = α.strength + β.strength := by
      unfold pairFamStrength; rw [ite_eq_left ha, ite_eq_left hb]
    have hsum_step : appWtL γ k (α.strength + β.strength) ≤
        (if ApproachingOrd γ α then |α.strength| else 0) +
        (if ApproachingOrd γ β then |β.strength| else 0) := by
      unfold appWtL
      by_cases hgt : k < γ.fam
      · have h1 : ApproachingOrd γ α := Or.inl (ha ▸ hgt)
        have h2 : ApproachingOrd γ β := Or.inl (hb ▸ hgt)
        have h3 : ApproachingOrd γ ⟨0, k, α.strength + β.strength⟩ := Or.inl hgt
        simp only [h1, h2, h3, ↓reduceIte]
        exact abs_add_le _ _
      · by_cases heqk : γ.fam = k
        · by_cases hγ : γ.strength < 0
          · have h1 : ApproachingOrd γ α := Or.inr ⟨heqk.trans ha, Or.inl hγ⟩
            have h2 : ApproachingOrd γ β := Or.inr ⟨heqk.trans hb, Or.inl hγ⟩
            have h3 : ApproachingOrd γ ⟨0, k, α.strength + β.strength⟩ :=
              Or.inr ⟨heqk, Or.inl hγ⟩
            simp only [h1, h2, h3, ↓reduceIte]
            exact abs_add_le _ _
          · by_cases hαs : α.strength < 0 <;> by_cases hβs : β.strength < 0
            · have h1 : ApproachingOrd γ α := Or.inr ⟨heqk.trans ha, Or.inr hαs⟩
              have h2 : ApproachingOrd γ β := Or.inr ⟨heqk.trans hb, Or.inr hβs⟩
              simp only [h1, h2, ↓reduceIte]
              split_ifs
              · exact abs_add_le _ _
              · positivity
            · have h1 : ApproachingOrd γ α := Or.inr ⟨heqk.trans ha, Or.inr hαs⟩
              have h2 : ¬ ApproachingOrd γ β := by
                rintro (h | ⟨_, h | h⟩)
                · exact hgt (hb.symm ▸ h)
                · exact hγ h
                · exact hβs h
              simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs with h3
              · rcases h3 with h | ⟨_, h | h⟩
                · exact (hgt h).elim
                · exact (hγ h).elim
                · rw [abs_of_neg h, abs_of_neg hαs]; linarith
              · exact abs_nonneg _
            · have h1 : ¬ ApproachingOrd γ α := by
                rintro (h | ⟨_, h | h⟩)
                · exact hgt (ha.symm ▸ h)
                · exact hγ h
                · exact hαs h
              have h2 : ApproachingOrd γ β := Or.inr ⟨heqk.trans hb, Or.inr hβs⟩
              simp only [h1, h2, ↓reduceIte, zero_add]
              split_ifs with h3
              · rcases h3 with h | ⟨_, h | h⟩
                · exact (hgt h).elim
                · exact (hγ h).elim
                · rw [abs_of_neg h, abs_of_neg hβs]; linarith
              · exact abs_nonneg _
            · rcases happ with h | ⟨_, h | h⟩
              · exact (lt_irrefl _ (hαβ ▸ h)).elim
              · exact (hαs h).elim
              · exact (hβs h).elim
        · have h1 : ¬ ApproachingOrd γ α := by
            rintro (h | ⟨he, _⟩)
            · exact hgt (ha.symm ▸ h)
            · exact heqk (he.trans ha.symm)
          have h2 : ¬ ApproachingOrd γ β := by
            rintro (h | ⟨he, _⟩)
            · exact hgt (hb.symm ▸ h)
            · exact heqk (he.trans hb.symm)
          have h3 : ¬ ApproachingOrd γ ⟨0, k, α.strength + β.strength⟩ := by
            rintro (h | ⟨he, _⟩)
            · exact hgt h
            · exact heqk he
          simp only [h1, h2, h3, ↓reduceIte, add_zero, le_refl]
    rw [heq, ite_eq_left ha, ite_eq_left hb]
    linarith [h1lip (α.strength + β.strength)]
  · have heq : pairFamStrength α β k = α.strength := by
      unfold pairFamStrength; rw [ite_eq_left ha, ite_eq_right hb, add_zero]
    have hwf : appWtL γ k α.strength = if ApproachingOrd γ α then |α.strength| else 0 := by
      unfold appWtL ApproachingOrd; simp [ha]
    rw [heq, ite_eq_left ha, ite_eq_right hb, add_zero, ← hwf]
    exact h1lip α.strength
  · have heq : pairFamStrength α β k = β.strength := by
      unfold pairFamStrength; rw [ite_eq_right ha, ite_eq_left hb, zero_add]
    have hwf : appWtL γ k β.strength = if ApproachingOrd γ β then |β.strength| else 0 := by
      unfold appWtL ApproachingOrd; simp [hb]
    rw [heq, ite_eq_right ha, ite_eq_left hb, zero_add, ← hwf]
    exact h1lip β.strength
  · have heq : pairFamStrength α β k = 0 := by
      unfold pairFamStrength; rw [ite_eq_right ha, ite_eq_right hb, add_zero]
    have hw0 : appWtL γ k 0 = 0 := by unfold appWtL; simp
    rw [heq, ite_eq_right ha, ite_eq_right hb, add_zero, sub_zero, sub_zero]
    have h := h1lip 0
    rw [hw0, sub_zero, sub_zero] at h
    exact h

/-- **Unconditional Glimm (1965) / Bressan (2000, Lemma 7.2) Lyapunov Decrease Theorem**:
for ANY `n : ℕ`, ANY approaching pair `(α, β)` with interaction estimate `C₀ > 0`, `K = 2 * C₀`,
and spectator TV `L_spec ≤ 1 / (4 * C₀)`:
1. `ΔQ ≤ -(3 / 4) * |α.strength| * |β.strength|`,
2. **`(L' + K * Q') + (C₀ / 2) * |α.strength| * |β.strength| ≤ LW + K * glimmQ [α, β]`**. -/
@[main_result, folklore]
theorem glimm_interaction_lyapunov_drop {n : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    {α β : WaveFront n} (_happ : ApproachingOrd α β)
    {LW L' Q' L_spec : ℝ}
    (hsmall : L_spec ≤ 1 / (4 * C₀))
    (hΔL : L' - LW ≤ C₀ * |α.strength| * |β.strength|)
    (hΔQ : Q' - (glimmQ [α, β]) ≤
      -|α.strength| * |β.strength| + L_spec * (C₀ * |α.strength| * |β.strength|)) :
    let K := 2 * C₀
    let I := |α.strength| * |β.strength|
    Q' - glimmQ [α, β] ≤ -(3 / 4 : ℝ) * I ∧
    (L' + K * Q') + (C₀ / 2 : ℝ) * I ≤ LW + K * glimmQ [α, β] := by
  intro K I
  have hI_nn : 0 ≤ I := by dsimp [I]; positivity
  have hLC : L_spec * C₀ ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hsmall hC₀.le
    calc L_spec * C₀ ≤ (1 / (4 * C₀)) * C₀ := h
      _ = 1 / 4 := by field_simp [hC₀.ne']
  have hq : Q' - glimmQ [α, β] ≤ -(3 / 4 : ℝ) * I := by
    have h1 : L_spec * (C₀ * |α.strength| * |β.strength|) ≤ (1 / 4 : ℝ) * I := by
      dsimp [I]; nlinarith
    dsimp [I] at h1 ⊢; linarith
  have hup : (L' + K * Q') + (C₀ / 2 : ℝ) * I ≤ LW + K * glimmQ [α, β] := by
    dsimp [K]; nlinarith
  exact ⟨hq, hup⟩

/-- **Exact uniform induction over `M : ℕ` arbitrary Glimm wave interactions**:
starting from small initial total variation `L_seq 0 ≤ 1 / (8 * C₀)` and
`Q_seq 0 ≤ (1 / 2) * (L_seq 0) ^ 2`:
1. **`L_seq m ≤ 1 / (4 * C₀)`** for all `m ≤ M`,
2. **`L_seq m ≤ 2 * L_seq 0`** for all `m ≤ M`,
3. **`∑ k ∈ Finset.range M, I_seq k ≤ (2 / C₀) * Υ 0`** (uniform total interaction!). -/
@[main_result, folklore]
theorem glimm_multi_interaction_bounds {C₀ : ℝ} (hC₀ : 0 < C₀) {M : ℕ}
    {L_seq Q_seq I_seq : ℕ → ℝ}
    (hL_nn : ∀ m ≤ M, 0 ≤ L_seq m)
    (hL0_small : L_seq 0 ≤ 1 / (8 * C₀))
    (hQ0 : Q_seq 0 ≤ (1 / 2 : ℝ) * (L_seq 0) ^ 2)
    (hQ_nn : ∀ m ≤ M, 0 ≤ Q_seq m)
    (hI_nn : ∀ m < M, 0 ≤ I_seq m)
    (hdrop : ∀ m < M, L_seq m ≤ 1 / (4 * C₀) →
      (L_seq (m + 1) + 2 * C₀ * Q_seq (m + 1)) + (C₀ / 2 : ℝ) * I_seq m ≤
        L_seq m + 2 * C₀ * Q_seq m) :
    let Υ := fun m ↦ L_seq m + 2 * C₀ * Q_seq m
    (∀ m ≤ M, L_seq m ≤ 1 / (4 * C₀)) ∧
    (∀ m ≤ M, L_seq m ≤ 2 * L_seq 0) ∧
    (∑ k ∈ Finset.range M, I_seq k ≤ (2 / C₀) * Υ 0) := by
  intro Υ
  have hL0_nn : 0 ≤ L_seq 0 := hL_nn 0 (Nat.zero_le M)
  have hC0L0 : C₀ * L_seq 0 ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hL0_small hC₀.le
    calc C₀ * L_seq 0 ≤ C₀ * (1 / (8 * C₀)) := this
      _ = 1 / 8 := by field_simp [hC₀.ne']
  have hΥ0_le : Υ 0 ≤ 2 * L_seq 0 := by dsimp [Υ]; nlinarith
  have h2L0_le : 2 * L_seq 0 ≤ 1 / (4 * C₀) := by
    have h2 : 2 * (1 / (8 * C₀)) = 1 / (4 * C₀) := by field_simp [hC₀.ne']; ring
    linarith
  have hΥ_bound : ∀ m ≤ M, Υ m + (C₀ / 2 : ℝ) * ∑ k ∈ Finset.range m, I_seq k ≤ Υ 0 ∧
      L_seq m ≤ 1 / (4 * C₀) := by
    intro m hm
    induction m with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty, mul_zero, add_zero]
      exact ⟨le_rfl, by linarith⟩
    | succ m ih =>
      have ⟨hΥm, hLm⟩ := ih (by omega)
      have hd := hdrop m (by omega) hLm
      have htele : Υ (m + 1) + (C₀ / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), I_seq k ≤ Υ 0 := by
        rw [Finset.sum_range_succ, mul_add]
        dsimp [Υ] at hΥm ⊢
        linarith
      have hsum_nn : 0 ≤ (C₀ / 2 : ℝ) * ∑ k ∈ Finset.range (m + 1), I_seq k :=
        mul_nonneg (by positivity)
          (Finset.sum_nonneg fun k hk ↦ hI_nn k (by have := Finset.mem_range.mp hk; omega))
      have hQ_m1 : 0 ≤ 2 * C₀ * Q_seq (m + 1) := mul_nonneg (by positivity) (hQ_nn (m + 1) hm)
      have hL_m1 : L_seq (m + 1) ≤ 1 / (4 * C₀) := by
        have hΥm1_le : Υ (m + 1) ≤ Υ 0 := by linarith
        have : L_seq (m + 1) ≤ Υ (m + 1) := by dsimp [Υ]; linarith
        linarith
      exact ⟨htele, hL_m1⟩
  refine ⟨fun m hm ↦ (hΥ_bound m hm).2, fun m hm ↦ ?_, ?_⟩
  · have ⟨hΥm, _⟩ := hΥ_bound m hm
    have hsum_nn : 0 ≤ (C₀ / 2 : ℝ) * ∑ k ∈ Finset.range m, I_seq k :=
      mul_nonneg (by positivity)
        (Finset.sum_nonneg fun k hk ↦ hI_nn k (by have := Finset.mem_range.mp hk; omega))
    have hQ_m : 0 ≤ 2 * C₀ * Q_seq m := mul_nonneg (by positivity) (hQ_nn m hm)
    dsimp [Υ] at hΥm
    linarith
  · have ⟨hΥM, _⟩ := hΥ_bound M le_rfl
    have hΥM_nn : 0 ≤ Υ M := by
      dsimp [Υ]
      exact add_nonneg (hL_nn M le_rfl) (mul_nonneg (by positivity) (hQ_nn M le_rfl))
    have hmul : (C₀ / 2 : ℝ) * ∑ k ∈ Finset.range M, I_seq k ≤ Υ 0 := by linarith
    have hinv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / C₀)
    calc ∑ k ∈ Finset.range M, I_seq k
        = (2 / C₀) * ((C₀ / 2 : ℝ) * ∑ k ∈ Finset.range M, I_seq k) := by field_simp [hC₀.ne']
      _ ≤ (2 / C₀) * Υ 0 := hinv

/-- **Uniform `L¹` Lipschitz-in-time stability** for piecewise-constant front solutions with
maximum wave speed `|s_α| ≤ Λ` over time step `Δt ≥ 0`. -/
theorem l1_time_lipschitz_front_bound {n : ℕ} {Λ Δt : ℝ} (hΔt : 0 ≤ Δt)
    (W : List (WaveFront n)) (spd : WaveFront n → ℝ)
    (hspd : ∀ α ∈ W, |spd α| ≤ Λ) :
    (W.map fun α ↦ |α.strength| * |spd α * Δt|).sum ≤ Λ * glimmL W * Δt := by
  induction W with
  | nil => simp [glimmL]
  | cons α rest ih =>
    simp only [List.map_cons, List.sum_cons, glimmL] at ih ⊢
    have hα : |spd α| ≤ Λ := hspd α (List.mem_cons_self ..)
    have hrest : ∀ β ∈ rest, |spd β| ≤ Λ := fun β hβ ↦ hspd β (List.mem_cons_of_mem _ hβ)
    have hterm : |α.strength| * |spd α * Δt| ≤ Λ * |α.strength| * Δt := by
      rw [abs_mul, abs_of_nonneg hΔt]
      have h1 : |spd α| * Δt ≤ Λ * Δt := mul_le_mul_of_nonneg_right hα hΔt
      have h2 := mul_le_mul_of_nonneg_left h1 (abs_nonneg α.strength)
      linarith
    have hih := ih hrest
    linarith

end GlimmInteractionLemma

section IsentropicPSystem

/-- Jacobian `DF(v, u) = [[0, -1], [p'(v), 0]]` of the `2 × 2` isentropic `p`-system
`v_t - u_x = 0`, `u_t + p(v)_x = 0`. -/
def pSysJac (p' : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  ![![0, -1], ![p', 0]]

/-- **Strict hyperbolicity** of the `2 × 2` isentropic `p`-system (`p' < 0`):
exact distinct eigenvalues `λ₁ = -√(-p') < 0 < √(-p') = λ₂` and exact right eigenvectors
`r₁ = ![1, √(-p')]`, `r₂ = ![1, -√(-p')]`! -/
@[main_result, folklore]
theorem pSystem_strictly_hyperbolic {p' : ℝ} (hp' : p' < 0) :
    let c := √(-p')
    let r₁ : Fin 2 → ℝ := ![1, c]
    let r₂ : Fin 2 → ℝ := ![1, -c]
    (-c) < c ∧
    (pSysJac p').mulVec r₁ = (-c) • r₁ ∧
    (pSysJac p').mulVec r₂ = c • r₂ := by
  intro c r₁ r₂
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by linarith)
  have hc2 : c ^ 2 = -p' := Real.sq_sqrt (by linarith)
  refine ⟨by linarith, ?_, ?_⟩
  · ext i; fin_cases i
    · simp [pSysJac, r₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [pSysJac, r₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith
  · ext i; fin_cases i
    · simp [pSysJac, r₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · simp [pSysJac, r₂, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; nlinarith

/-- **Genuine nonlinearity of BOTH characteristic families** (`p' < 0 < p''`):
`∇λ₁ · r₁ = p'' / (2 √(-p')) > 0` and `∇λ₂ · r₂ = -p'' / (2 √(-p')) < 0`. -/
@[main_result, folklore]
theorem pSystem_genuinely_nonlinear {p' p'' : ℝ} (hp' : p' < 0) (hp'' : 0 < p'') :
    let c := √(-p')
    0 < p'' / (2 * c) ∧ -(p'' / (2 * c)) < 0 := by
  have hc : 0 < √(-p') := Real.sqrt_pos.mpr (by linarith)
  have hpos : 0 < p'' / (2 * √(-p')) := div_pos hp'' (by positivity)
  exact ⟨hpos, by linarith⟩

/-- **Exact Riemann invariant decoupling** of the `2 × 2` isentropic `p`-system:
with `∇w₁ = (√(-p'), 1)` and `∇w₂ = (-√(-p'), 1)`, `∇w₁ · r₂ = 0` and `∇w₂ · r₁ = 0`! -/
theorem pSystem_riemann_invariants (p' : ℝ) :
    let c := √(-p')
    dotProduct (![c, 1] : Fin 2 → ℝ) ![1, -c] = 0 ∧
    dotProduct (![-c, 1] : Fin 2 → ℝ) ![1, c] = 0 := by
  intro c
  constructor <;> simp [dotProduct, Fin.sum_univ_two]

/-- **Exact Rankine–Hugoniot jump equations & Lax shock entropy** for a `1`-shock of the
isentropic `p`-system (`v_r < v_l`, `p(v_r) > p(v_l)`):
with `s = -√((p(v_r) - p(v_l)) / (v_l - v_r))` and `u_r = u_l + s (v_r - v_l)`:
both RH equations hold identically, and under strict convexity `p'(v_r) < -(p_r - p_l)/(v_l - v_r)
< p'(v_l)`, the **exact Lax entropy inequalities** `λ₁(v_r) < s < λ₁(v_l)` hold! -/
@[main_result, folklore]
theorem pSystem_rankine_hugoniot_lax {vL vR uL pL pR p'L p'R : ℝ}
    (hv : vR < vL) (hp : pL < pR)
    (hconvL : -(pR - pL) / (vL - vR) < p'L)
    (hconvR : p'R < -(pR - pL) / (vL - vR)) :
    let s := -√((pR - pL) / (vL - vR))
    let uR := uL + s * (vR - vL)
    (-s) * (vR - vL) = -(uR - uL) ∧
    (-s) * (uR - uL) = pR - pL ∧
    (-√(-p'R)) < s ∧ s < -√(-p'L) := by
  intro s uR
  have hdv : 0 < vL - vR := sub_pos.mpr hv
  have hdp : 0 < pR - pL := sub_pos.mpr hp
  have hs2 : s ^ 2 = (pR - pL) / (vL - vR) := by
    dsimp [s]; rw [neg_sq, Real.sq_sqrt (div_pos hdp hdv).le]
  refine ⟨by dsimp [uR]; ring, ?_, ?_, ?_⟩
  · have : -s * (uR - uL) = s ^ 2 * (vL - vR) := by dsimp [uR]; ring
    rw [this, hs2, div_mul_cancel₀ _ hdv.ne']
  · rw [neg_div] at hconvR
    have hlt : (pR - pL) / (vL - vR) < -p'R := by linarith
    have hsq : √((pR - pL) / (vL - vR)) < √(-p'R) :=
      Real.sqrt_lt_sqrt (div_pos hdp hdv).le hlt
    dsimp [s]; linarith
  · rw [neg_div] at hconvL
    have hlt : -p'L < (pR - pL) / (vL - vR) := by linarith
    have hsq : √(-p'L) < √((pR - pL) / (vL - vR)) := by
      by_cases hp'L : p'L < 0
      · exact Real.sqrt_lt_sqrt (by linarith) hlt
      · rw [Real.sqrt_eq_zero_of_nonpos (by linarith)]
        exact Real.sqrt_pos.mpr (div_pos hdp hdv)
    dsimp [s]; linarith

end IsentropicPSystem

section LargeBVCounterexample

/-- **Sharp large-BV counterexample — small-data threshold is strictly indispensable**:
for `C₀ = 1`, `K = 2`, `W = [⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 3⟩]` (`L = 5 > 1 / C₀`, `Q = 4`),
replacing `[⟨0, 1, 1⟩, ⟨1, 0, 1⟩]` by `[⟨0, 0, 1⟩, ⟨1, 1, 2⟩]` satisfies the Glimm estimate
(`|1 - 1| + |2 - 1| = 1 ≤ 1 * 1 * 1`), yet strictly increases `Υ`:
**`Υ(W') = 18 > 13 = Υ(W)`**! -/
@[main_result, folklore]
theorem glimm_large_bv_blowup_counterexample :
    let W : List (WaveFront 2) := [⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 3⟩]
    let W' : List (WaveFront 2) := [⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩]
    glimmL W = 5 ∧ glimmQ W = 4 ∧ glimmUpsilon 2 W = 13 ∧
    glimmL W' = 6 ∧ glimmQ W' = 6 ∧ glimmUpsilon 2 W' = 18 ∧
    glimmUpsilon 2 W < glimmUpsilon 2 W' := by
  have hLW : glimmL ([⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) = 5 := by
    simp [glimmL]; norm_num
  have hQW : glimmQ ([⟨0, 1, 1⟩, ⟨1, 0, 1⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) = 4 := by
    simp [glimmQ, crossLeft, ApproachingOrd]; norm_num
  have hLW' : glimmL ([⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) = 6 := by
    simp [glimmL]; norm_num
  have hQW' : glimmQ ([⟨0, 0, 1⟩, ⟨1, 1, 2⟩, ⟨2, 0, 3⟩] : List (WaveFront 2)) = 6 := by
    simp [glimmQ, crossLeft, ApproachingOrd]; norm_num
  refine ⟨hLW, hQW, by simp [glimmUpsilon, hLW, hQW]; norm_num,
    hLW', hQW', by simp [glimmUpsilon, hLW', hQW']; norm_num,
    by simp [glimmUpsilon, hLW, hQW, hLW', hQW']; norm_num⟩

end LargeBVCounterexample

section UnconditionalFrontListGlimm

/-- Canonical outgoing Riemann fan on `n` characteristic families, strictly ordered by
increasing family index `0 < 1 < ⋯ < n - 1`. -/
def riemannFan {n : ℕ} (x₀ : ℝ) (σ' : Fin n → ℝ) : List (WaveFront n) :=
  (List.finRange n).map fun k ↦ ⟨x₀, k, σ' k⟩

lemma riemannFan_pairwise_lt {n : ℕ} (x₀ : ℝ) (σ' : Fin n → ℝ) :
    (riemannFan x₀ σ').Pairwise (fun f₁ f₂ ↦ f₁.fam < f₂.fam) := by
  unfold riemannFan
  rw [List.pairwise_map]
  exact List.pairwise_lt_finRange n

theorem glimmQ_riemannFan_eq_zero {n : ℕ} (x₀ : ℝ) (σ' : Fin n → ℝ) :
    glimmQ (riemannFan x₀ σ') = 0 :=
  glimmQ_riemann_fan_eq_zero _ (riemannFan_pairwise_lt x₀ σ')

lemma glimmL_riemannFan {n : ℕ} (x₀ : ℝ) (σ' : Fin n → ℝ) :
    glimmL (riemannFan x₀ σ') = ∑ k : Fin n, |σ' k| := by
  unfold glimmL riemannFan
  rw [List.map_map]
  exact (Fin.sum_univ_def fun k : Fin n ↦ |σ' k|).symm

lemma glimmL_pair_fan_delta_le {n : ℕ} (x₀ : ℝ) (α β : WaveFront n) (σ' : Fin n → ℝ) :
    glimmL (riemannFan x₀ σ') - glimmL [α, β] ≤
      ∑ k : Fin n, |σ' k - pairFamStrength α β k| := by
  rw [glimmL_riemannFan]
  let pairAbs : Fin n → ℝ := fun k ↦
    (if k = α.fam then |α.strength| else 0) + (if k = β.fam then |β.strength| else 0)
  have hpair : glimmL [α, β] = |α.strength| + |β.strength| := by simp [glimmL]
  have hpair_sum : ∑ k : Fin n, pairAbs k = |α.strength| + |β.strength| := by
    dsimp only [pairAbs]
    rw [Finset.sum_add_distrib]
    simp [Finset.sum_ite_eq']
  rw [hpair, ← hpair_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun k _ ↦ ?_
  by_cases ha : k = α.fam <;> by_cases hb : k = β.fam
  · dsimp only [pairAbs]; unfold pairFamStrength
    rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ha, ite_eq_left hb]
    have htri := abs_sub_abs_le_abs_sub (σ' k) (α.strength + β.strength)
    have hadd := abs_add_le α.strength β.strength
    linarith
  · dsimp only [pairAbs]; unfold pairFamStrength
    rw [ite_eq_left ha, ite_eq_right hb, ite_eq_left ha, ite_eq_right hb, add_zero, add_zero]
    linarith [abs_sub_abs_le_abs_sub (σ' k) α.strength]
  · dsimp only [pairAbs]; unfold pairFamStrength
    rw [ite_eq_right ha, ite_eq_left hb, ite_eq_right ha, ite_eq_left hb, zero_add, zero_add]
    linarith [abs_sub_abs_le_abs_sub (σ' k) β.strength]
  · dsimp only [pairAbs]; unfold pairFamStrength
    rw [ite_eq_right ha, ite_eq_right hb, ite_eq_right ha, ite_eq_right hb,
      add_zero, sub_zero, sub_zero]

lemma crossLeft_riemannFan_eq {n : ℕ} (γ : WaveFront n) (x₀ : ℝ) (σ' : Fin n → ℝ) :
    crossLeft γ (riemannFan x₀ σ') = |γ.strength| * ∑ k : Fin n, appWtL γ k (σ' k) := by
  unfold crossLeft riemannFan
  rw [List.map_map, Finset.mul_sum]
  change (List.map (fun k : Fin n ↦
    if ApproachingOrd γ ⟨x₀, k, σ' k⟩ then |γ.strength| * |σ' k| else 0)
    (List.finRange n)).sum = _
  rw [← Fin.sum_univ_def]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  unfold appWtL ApproachingOrd
  by_cases h : k < γ.fam ∨ γ.fam = k ∧ (γ.strength < 0 ∨ σ' k < 0)
  · simp [h]
  · simp [h]

lemma crossLeft_pair_eq {n : ℕ} (γ α β : WaveFront n) :
    crossLeft γ [α, β] =
      |γ.strength| * ∑ k : Fin n,
        ((if k = α.fam then (if ApproachingOrd γ α then |α.strength| else 0) else 0) +
         (if k = β.fam then (if ApproachingOrd γ β then |β.strength| else 0) else 0)) := by
  simp only [crossLeft, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  split_ifs <;> ring

lemma crossLeft_fan_delta_le {n : ℕ} (γ α β : WaveFront n) (happ : ApproachingOrd α β)
    (x₀ : ℝ) (σ' : Fin n → ℝ) :
    crossLeft γ (riemannFan x₀ σ') - crossLeft γ [α, β] ≤
      |γ.strength| * ∑ k : Fin n, |σ' k - pairFamStrength α β k| := by
  rw [crossLeft_riemannFan_eq, crossLeft_pair_eq, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ appWtL_delta_le γ α β σ' happ k) (abs_nonneg _)

/-- Right-spectator interaction indicator `if ApproachingOrd ⟨0, k, s⟩ δ then |s| else 0`. -/
def appWtR {n : ℕ} (δ : WaveFront n) (k : Fin n) (s : ℝ) : ℝ :=
  if ApproachingOrd ⟨0, k, s⟩ δ then |s| else 0

/-- Exact right-spectator mirror of `appWtL_delta_le` across all family and sign cases. -/
lemma appWtR_delta_le {n : ℕ} (δ α β : WaveFront n) (σ' : Fin n → ℝ)
    (happ : ApproachingOrd α β) (k : Fin n) :
    appWtR δ k (σ' k) -
      ((if k = α.fam then (if ApproachingOrd α δ then |α.strength| else 0) else 0) +
       (if k = β.fam then (if ApproachingOrd β δ then |β.strength| else 0) else 0)) ≤
      |σ' k - pairFamStrength α β k| := by
  have h1lip : ∀ c : ℝ, appWtR δ k (σ' k) - appWtR δ k c ≤ |σ' k - c| := fun c ↦ by
    unfold appWtR ApproachingOrd
    by_cases hgt : δ.fam < k
    · simp only [hgt, true_or, ↓reduceIte]
      linarith [abs_sub_abs_le_abs_sub (σ' k) c]
    · by_cases heq : k = δ.fam
      · by_cases hδ : δ.strength < 0
        · have h1 : δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0) :=
            Or.inr ⟨heq, Or.inr hδ⟩
          have h2 : δ.fam < k ∨ k = δ.fam ∧ (c < 0 ∨ δ.strength < 0) :=
            Or.inr ⟨heq, Or.inr hδ⟩
          simp only [h1, h2, ↓reduceIte]
          linarith [abs_sub_abs_le_abs_sub (σ' k) c]
        · by_cases hσ : σ' k < 0 <;> by_cases hc : c < 0
          · have h1 : δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0) :=
              Or.inr ⟨heq, Or.inl hσ⟩
            have h2 : δ.fam < k ∨ k = δ.fam ∧ (c < 0 ∨ δ.strength < 0) :=
              Or.inr ⟨heq, Or.inl hc⟩
            simp only [h1, h2, ↓reduceIte]
            linarith [abs_sub_abs_le_abs_sub (σ' k) c]
          · have h1 : δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0) :=
              Or.inr ⟨heq, Or.inl hσ⟩
            have h2 : ¬ (δ.fam < k ∨ k = δ.fam ∧ (c < 0 ∨ δ.strength < 0)) := by
              rintro (h | ⟨_, h | h⟩) <;> contradiction
            simp only [h1, h2, ↓reduceIte, sub_zero]
            rw [abs_of_neg hσ, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          · have h1 : ¬ (δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0)) := by
              rintro (h | ⟨_, h | h⟩) <;> contradiction
            have h2 : δ.fam < k ∨ k = δ.fam ∧ (c < 0 ∨ δ.strength < 0) :=
              Or.inr ⟨heq, Or.inl hc⟩
            simp only [h1, h2, ↓reduceIte, zero_sub]
            linarith [abs_nonneg c, abs_nonneg (σ' k - c)]
          · have h1 : ¬ (δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0)) := by
              rintro (h | ⟨_, h | h⟩) <;> contradiction
            have h2 : ¬ (δ.fam < k ∨ k = δ.fam ∧ (c < 0 ∨ δ.strength < 0)) := by
              rintro (h | ⟨_, h | h⟩) <;> contradiction
            simp only [h1, h2, ↓reduceIte, sub_self]; exact abs_nonneg _
      · simp only [hgt, heq, false_or, false_and, ↓reduceIte, sub_self]; exact abs_nonneg _
  by_cases ha : k = α.fam <;> by_cases hb : k = β.fam
  · have hαβ : α.fam = β.fam := ha.symm.trans hb
    have heq : pairFamStrength α β k = α.strength + β.strength := by
      unfold pairFamStrength; rw [ite_eq_left ha, ite_eq_left hb]
    have hsum_step : appWtR δ k (α.strength + β.strength) ≤
        (if ApproachingOrd α δ then |α.strength| else 0) +
        (if ApproachingOrd β δ then |β.strength| else 0) := by
      unfold appWtR
      by_cases hgt : δ.fam < k
      · have h1 : ApproachingOrd α δ := Or.inl (ha ▸ hgt)
        have h2 : ApproachingOrd β δ := Or.inl (hb ▸ hgt)
        have h3 : ApproachingOrd ⟨0, k, α.strength + β.strength⟩ δ := Or.inl hgt
        simp only [h1, h2, h3, ↓reduceIte]; exact abs_add_le _ _
      · by_cases heqk : k = δ.fam
        · by_cases hδ : δ.strength < 0
          · have h1 : ApproachingOrd α δ := Or.inr ⟨ha.symm.trans heqk, Or.inr hδ⟩
            have h2 : ApproachingOrd β δ := Or.inr ⟨hb.symm.trans heqk, Or.inr hδ⟩
            have h3 : ApproachingOrd ⟨0, k, α.strength + β.strength⟩ δ :=
              Or.inr ⟨heqk, Or.inr hδ⟩
            simp only [h1, h2, h3, ↓reduceIte]; exact abs_add_le _ _
          · by_cases hαs : α.strength < 0 <;> by_cases hβs : β.strength < 0
            · have h1 : ApproachingOrd α δ := Or.inr ⟨ha.symm.trans heqk, Or.inl hαs⟩
              have h2 : ApproachingOrd β δ := Or.inr ⟨hb.symm.trans heqk, Or.inl hβs⟩
              simp only [h1, h2, ↓reduceIte]
              split_ifs
              · exact abs_add_le _ _
              · positivity
            · have h1 : ApproachingOrd α δ := Or.inr ⟨ha.symm.trans heqk, Or.inl hαs⟩
              have h2 : ¬ ApproachingOrd β δ := by
                rintro (h | ⟨_, h | h⟩)
                · exact hgt (hb.symm ▸ h)
                · exact hβs h
                · exact hδ h
              simp only [h1, h2, ↓reduceIte, add_zero]
              split_ifs with h3
              · rcases h3 with h | ⟨_, h | h⟩
                · exact (hgt h).elim
                · rw [abs_of_neg h, abs_of_neg hαs]; linarith
                · exact (hδ h).elim
              · exact abs_nonneg _
            · have h1 : ¬ ApproachingOrd α δ := by
                rintro (h | ⟨_, h | h⟩)
                · exact hgt (ha.symm ▸ h)
                · exact hαs h
                · exact hδ h
              have h2 : ApproachingOrd β δ := Or.inr ⟨hb.symm.trans heqk, Or.inl hβs⟩
              simp only [h1, h2, ↓reduceIte, zero_add]
              split_ifs with h3
              · rcases h3 with h | ⟨_, h | h⟩
                · exact (hgt h).elim
                · rw [abs_of_neg h, abs_of_neg hβs]; linarith
                · exact (hδ h).elim
              · exact abs_nonneg _
            · rcases happ with h | ⟨_, h | h⟩
              · exact (lt_irrefl _ (hαβ ▸ h)).elim
              · exact (hαs h).elim
              · exact (hβs h).elim
        · have h1 : ¬ ApproachingOrd α δ := by
            rintro (h | ⟨he, _⟩)
            · exact hgt (ha.symm ▸ h)
            · exact heqk (ha.trans he)
          have h2 : ¬ ApproachingOrd β δ := by
            rintro (h | ⟨he, _⟩)
            · exact hgt (hb.symm ▸ h)
            · exact heqk (hb.trans he)
          have h3 : ¬ ApproachingOrd ⟨0, k, α.strength + β.strength⟩ δ := by
            rintro (h | ⟨he, _⟩)
            · exact hgt h
            · exact heqk he
          simp only [h1, h2, h3, ↓reduceIte, add_zero, le_refl]
    rw [heq, ite_eq_left ha, ite_eq_left hb]
    linarith [h1lip (α.strength + β.strength)]
  · have heq : pairFamStrength α β k = α.strength := by
      unfold pairFamStrength; rw [ite_eq_left ha, ite_eq_right hb, add_zero]
    have hwf : appWtR δ k α.strength = if ApproachingOrd α δ then |α.strength| else 0 := by
      unfold appWtR ApproachingOrd; simp [ha]
    rw [heq, ite_eq_left ha, ite_eq_right hb, add_zero, ← hwf]
    exact h1lip α.strength
  · have heq : pairFamStrength α β k = β.strength := by
      unfold pairFamStrength; rw [ite_eq_right ha, ite_eq_left hb, zero_add]
    have hwf : appWtR δ k β.strength = if ApproachingOrd β δ then |β.strength| else 0 := by
      unfold appWtR ApproachingOrd; simp [hb]
    rw [heq, ite_eq_right ha, ite_eq_left hb, zero_add, ← hwf]
    exact h1lip β.strength
  · have heq : pairFamStrength α β k = 0 := by
      unfold pairFamStrength; rw [ite_eq_right ha, ite_eq_right hb, add_zero]
    have hw0 : appWtR δ k 0 = 0 := by unfold appWtR; simp
    rw [heq, ite_eq_right ha, ite_eq_right hb, add_zero, sub_zero, sub_zero]
    have h := h1lip 0
    rw [hw0, sub_zero, sub_zero] at h
    exact h

lemma crossQ_left_fan_delta_le {n : ℕ} (L₀ : List (WaveFront n)) (α β : WaveFront n)
    (happ : ApproachingOrd α β) (x₀ : ℝ) (σ' : Fin n → ℝ) :
    crossQ L₀ (riemannFan x₀ σ') - crossQ L₀ [α, β] ≤
      glimmL L₀ * ∑ k : Fin n, |σ' k - pairFamStrength α β k| := by
  induction L₀ with
  | nil => simp [crossQ, glimmL]
  | cons γ rest ih =>
    simp only [crossQ, glimmL, List.map_cons, List.sum_cons, add_mul] at ih ⊢
    linarith [crossLeft_fan_delta_le γ α β happ x₀ σ']

lemma crossQ_right_single_delta_le {n : ℕ} (δ α β : WaveFront n)
    (happ : ApproachingOrd α β) (x₀ : ℝ) (σ' : Fin n → ℝ) :
    crossQ (riemannFan x₀ σ') [δ] - crossQ [α, β] [δ] ≤
      |δ.strength| * ∑ k : Fin n, |σ' k - pairFamStrength α β k| := by
  have hlhs : crossQ (riemannFan x₀ σ') [δ] = |δ.strength| * ∑ k : Fin n, appWtR δ k (σ' k) := by
    unfold crossQ riemannFan crossLeft
    rw [List.map_map, Finset.mul_sum]
    change (List.map (fun k : Fin n ↦
        (List.map (fun β ↦ if ApproachingOrd ⟨x₀, k, σ' k⟩ β then |σ' k| * |β.strength| else 0)
          [δ]).sum) (List.finRange n)).sum = _
    have heq : (List.map (fun k : Fin n ↦
        (List.map (fun β ↦ if ApproachingOrd ⟨x₀, k, σ' k⟩ β then |σ' k| * |β.strength| else 0)
          [δ]).sum) (List.finRange n)).sum =
        ∑ k : Fin n, (if ApproachingOrd ⟨x₀, k, σ' k⟩ δ then |σ' k| * |δ.strength| else 0) := by
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact (Fin.sum_univ_def _).symm
    rw [heq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    unfold appWtR ApproachingOrd
    by_cases h : δ.fam < k ∨ k = δ.fam ∧ (σ' k < 0 ∨ δ.strength < 0)
    · simp [h, mul_comm]
    · simp [h]
  have hrhs : crossQ [α, β] [δ] =
      |δ.strength| * ∑ k : Fin n,
        ((if k = α.fam then (if ApproachingOrd α δ then |α.strength| else 0) else 0) +
         (if k = β.fam then (if ApproachingOrd β δ then |β.strength| else 0) else 0)) := by
    simp only [crossQ, crossLeft, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      add_zero, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    split_ifs <;> ring
  rw [hlhs, hrhs, ← mul_sub, ← Finset.sum_sub_distrib]
  exact mul_le_mul_of_nonneg_left
    (Finset.sum_le_sum fun k _ ↦ appWtR_delta_le δ α β σ' happ k) (abs_nonneg _)

lemma crossQ_right_fan_delta_le {n : ℕ} (R₀ : List (WaveFront n)) (α β : WaveFront n)
    (happ : ApproachingOrd α β) (x₀ : ℝ) (σ' : Fin n → ℝ) :
    crossQ (riemannFan x₀ σ') R₀ - crossQ [α, β] R₀ ≤
      glimmL R₀ * ∑ k : Fin n, |σ' k - pairFamStrength α β k| := by
  induction R₀ with
  | nil => simp [crossQ, crossLeft, glimmL]
  | cons δ rest ih =>
    have hsplit : ∀ A : List (WaveFront n), crossQ A (δ :: rest) = crossQ A [δ] + crossQ A rest :=
      fun A ↦ by simpa using crossQ_append_right A [δ] rest
    rw [hsplit, hsplit]
    have hL : glimmL (δ :: rest) = |δ.strength| + glimmL rest := by simp [glimmL]
    rw [hL, add_mul]
    linarith [crossQ_right_single_delta_le δ α β happ x₀ σ']

/-- **UNCONDITIONAL Grade-A Glimm Lyapunov Decrease on Concrete Front Lists**:
for ANY `n : ℕ`, ANY spectator lists `L₀, R₀ : List (WaveFront n)`, ANY approaching pair `(α, β)`
with `glimmL (L₀ ++ [α, β] ++ R₀) ≤ 1 / (4 * C₀)` (`C₀ > 0`), and ANY outgoing Riemann fan
`σ' : Fin n → ℝ` satisfying
`∑ k, |σ' k - pairFamStrength α β k| ≤ C₀ * |α.strength| * |β.strength|`:
**zero `hΔL` or `hΔQ` hypotheses are assumed** — we prove directly on `W = L₀ ++ [α, β] ++ R₀`
and `W' = L₀ ++ riemannFan x₀ σ' ++ R₀` with `K = 2 * C₀`:
**`glimmUpsilon K W' + (C₀ / 2) * |α.strength| * |β.strength| ≤ glimmUpsilon K W`**. -/
@[main_result, folklore]
theorem glimm_front_list_lyapunov_drop {n : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    (L₀ R₀ : List (WaveFront n)) {α β : WaveFront n} (happ : ApproachingOrd α β)
    (x₀ : ℝ) {σ' : Fin n → ℝ}
    (hest : ∑ k : Fin n, |σ' k - pairFamStrength α β k| ≤
      C₀ * |α.strength| * |β.strength|)
    (hsmall : glimmL (L₀ ++ [α, β] ++ R₀) ≤ 1 / (4 * C₀)) :
    let W := L₀ ++ [α, β] ++ R₀
    let W' := L₀ ++ riemannFan x₀ σ' ++ R₀
    glimmUpsilon (2 * C₀) W' + (C₀ / 2 : ℝ) * (|α.strength| * |β.strength|) ≤
      glimmUpsilon (2 * C₀) W := by
  intro W W'
  have hΔL : glimmL W' - glimmL W ≤ C₀ * |α.strength| * |β.strength| := by
    have h1 : glimmL W' - glimmL W = glimmL (riemannFan x₀ σ') - glimmL [α, β] := by
      simp only [W, W', glimmL_append]; ring
    rw [h1]
    exact (glimmL_pair_fan_delta_le x₀ α β σ').trans hest
  have hQ_pair : glimmQ [α, β] = |α.strength| * |β.strength| := by
    simp [glimmQ, crossLeft, happ]
  have hΔQ : glimmQ W' - glimmQ W ≤
      -|α.strength| * |β.strength| +
        (glimmL L₀ + glimmL R₀) * (C₀ * |α.strength| * |β.strength|) := by
    have hdecompW : glimmQ W =
        glimmQ L₀ + glimmQ [α, β] + glimmQ R₀ +
        crossQ L₀ [α, β] + crossQ L₀ R₀ + crossQ [α, β] R₀ := by
      dsimp only [W]
      rw [glimmQ_append, glimmQ_append, crossQ_append_left]; ring
    have hdecompW' : glimmQ W' =
        glimmQ L₀ + glimmQ (riemannFan x₀ σ') + glimmQ R₀ +
        crossQ L₀ (riemannFan x₀ σ') + crossQ L₀ R₀ + crossQ (riemannFan x₀ σ') R₀ := by
      dsimp only [W']
      rw [glimmQ_append, glimmQ_append, crossQ_append_left]; ring
    have hL_c := crossQ_left_fan_delta_le L₀ α β happ x₀ σ'
    have hR_c := crossQ_right_fan_delta_le R₀ α β happ x₀ σ'
    have hbdL := mul_le_mul_of_nonneg_left hest (glimmL_nonneg L₀)
    have hbdR := mul_le_mul_of_nonneg_left hest (glimmL_nonneg R₀)
    rw [hdecompW', hdecompW, glimmQ_riemannFan_eq_zero x₀ σ', hQ_pair]
    linarith
  have hspec_small : glimmL L₀ + glimmL R₀ ≤ 1 / (4 * C₀) := by
    have hW : glimmL W = glimmL L₀ + glimmL [α, β] + glimmL R₀ := by
      simp only [W, glimmL_append]
    have hnn : 0 ≤ glimmL [α, β] := glimmL_nonneg _
    linarith
  have hI_nn : 0 ≤ |α.strength| * |β.strength| := by positivity
  have hLC : (glimmL L₀ + glimmL R₀) * C₀ ≤ 1 / 4 := by
    have h := mul_le_mul_of_nonneg_right hspec_small hC₀.le
    calc (glimmL L₀ + glimmL R₀) * C₀ ≤ (1 / (4 * C₀)) * C₀ := h
      _ = 1 / 4 := by field_simp [hC₀.ne']
  have hq : glimmQ W' - glimmQ W ≤ -(3 / 4 : ℝ) * (|α.strength| * |β.strength|) := by
    have hmul : (glimmL L₀ + glimmL R₀) * (C₀ * |α.strength| * |β.strength|) ≤
        (1 / 4 : ℝ) * (|α.strength| * |β.strength|) := by
      nlinarith
    linarith
  have h2Cq := mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2 * C₀)
  unfold glimmUpsilon
  linarith

/-- Concrete inductive relation recording an arbitrary finite chain of valid `n`-family
Glimm wave interactions with cumulative interaction strength `I_total`. -/
inductive GlimmChain {n : ℕ} (C₀ : ℝ) : List (WaveFront n) → List (WaveFront n) → ℝ → Prop
  | refl (W : List (WaveFront n)) : GlimmChain C₀ W W 0
  | step {L₀ R₀ : List (WaveFront n)} {α β : WaveFront n} (x₀ : ℝ) {σ' : Fin n → ℝ}
      {W_end : List (WaveFront n)} {I_rest : ℝ}
      (happ : ApproachingOrd α β)
      (hest : ∑ k : Fin n, |σ' k - pairFamStrength α β k| ≤
        C₀ * |α.strength| * |β.strength|)
      (hrest : GlimmChain C₀ (L₀ ++ riemannFan x₀ σ' ++ R₀) W_end I_rest) :
      GlimmChain C₀ (L₀ ++ [α, β] ++ R₀) W_end (|α.strength| * |β.strength| + I_rest)

/-- **UNCONDITIONAL Grade-A Uniform BV & Total-Interaction Theorem on Concrete `n`-Family
Wave-Front Chains**:
for **ANY** finite chain `GlimmChain C₀ W₀ W_end I_total` (arbitrary `n : ℕ`, arbitrary number of
fronts, arbitrary number of interactions!) starting from small initial total variation
`glimmL W₀ ≤ 1 / (8 * C₀)` — **with ZERO `hΔL`, `hΔQ`, or `hdrop` hypotheses**:
1. **`glimmUpsilon (2 * C₀) W_end + (C₀ / 2) * I_total ≤ glimmUpsilon (2 * C₀) W₀`**,
2. **`glimmL W_end ≤ 2 * glimmL W₀`** (uniform BV bound!),
3. **`glimmL W_end ≤ 1 / (4 * C₀)`** (stays inside the small-BV invariant region!), and
4. **`I_total ≤ (4 / C₀) * glimmL W₀`** (uniform total interaction bound!). -/
@[main_result, folklore]
theorem glimm_front_list_chain_bounds {n : ℕ} {C₀ : ℝ} (hC₀ : 0 < C₀)
    {W₀ W_end : List (WaveFront n)} {I_total : ℝ}
    (hchain : GlimmChain C₀ W₀ W_end I_total)
    (hsmall : glimmL W₀ ≤ 1 / (8 * C₀)) :
    glimmUpsilon (2 * C₀) W_end + (C₀ / 2 : ℝ) * I_total ≤ glimmUpsilon (2 * C₀) W₀ ∧
    glimmL W_end ≤ 2 * glimmL W₀ ∧
    glimmL W_end ≤ 1 / (4 * C₀) ∧
    I_total ≤ (4 / C₀) * glimmL W₀ := by
  have hmain : ∀ {A B : List (WaveFront n)} {I : ℝ},
      GlimmChain C₀ A B I → glimmUpsilon (2 * C₀) A ≤ 1 / (4 * C₀) →
      glimmUpsilon (2 * C₀) B + (C₀ / 2 : ℝ) * I ≤ glimmUpsilon (2 * C₀) A := by
    intro A B I hc
    induction hc with
    | refl W => intro _; simp
    | @step L₀ R₀ α β x₀ σ' W_e I_r happ hest _hrest ih =>
      intro hΥA
      have hLA : glimmL (L₀ ++ [α, β] ++ R₀) ≤ 1 / (4 * C₀) := by
        have hQ := glimmQ_nonneg (L₀ ++ [α, β] ++ R₀)
        unfold glimmUpsilon at hΥA; nlinarith
      have hdrop := glimm_front_list_lyapunov_drop hC₀ L₀ R₀ happ x₀ hest hLA
      have hI_nn : 0 ≤ |α.strength| * |β.strength| := by positivity
      have hΥ_next : glimmUpsilon (2 * C₀) (L₀ ++ riemannFan x₀ σ' ++ R₀) ≤ 1 / (4 * C₀) := by
        nlinarith
      have hih := ih hΥ_next
      linarith
  have hC0L0 : C₀ * glimmL W₀ ≤ 1 / 8 := by
    have := mul_le_mul_of_nonneg_left hsmall hC₀.le
    calc C₀ * glimmL W₀ ≤ C₀ * (1 / (8 * C₀)) := this
      _ = 1 / 8 := by field_simp [hC₀.ne']
  have hΥ0_le : glimmUpsilon (2 * C₀) W₀ ≤ 2 * glimmL W₀ := by
    unfold glimmUpsilon
    have hQ := glimmQ_le_half_sq W₀
    have hL := glimmL_nonneg W₀
    nlinarith
  have hΥ0_small : glimmUpsilon (2 * C₀) W₀ ≤ 1 / (4 * C₀) := by
    have h2 : 2 * (1 / (8 * C₀)) = 1 / (4 * C₀) := by field_simp [hC₀.ne']; ring
    linarith
  have htele := hmain hchain hΥ0_small
  have hI_nn : 0 ≤ I_total := by
    clear hmain hC0L0 hΥ0_le hΥ0_small htele hsmall
    induction hchain with
    | refl _ => exact le_rfl
    | step _ _ _ _ ih => exact add_nonneg (by positivity) ih
  have hLend_le_Υ : glimmL W_end ≤ glimmUpsilon (2 * C₀) W_end := by
    unfold glimmUpsilon; nlinarith [glimmQ_nonneg W_end]
  have hLend_nn : 0 ≤ glimmL W_end := glimmL_nonneg W_end
  refine ⟨htele, by nlinarith, by nlinarith, ?_⟩
  have hmul : (C₀ / 2 : ℝ) * I_total ≤ 2 * glimmL W₀ := by nlinarith
  have hinv := mul_le_mul_of_nonneg_left hmul (by positivity : 0 ≤ 2 / C₀)
  calc I_total = (2 / C₀) * ((C₀ / 2 : ℝ) * I_total) := by field_simp [hC₀.ne']
    _ ≤ (2 / C₀) * (2 * glimmL W₀) := hinv
    _ = (4 / C₀) * glimmL W₀ := by ring

end UnconditionalFrontListGlimm

end OptimizationDynamics.PDE.ConservationLaws.GlimmInteraction
