/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Viscosity.SecondOrderElliptic
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.RCLike.Basic

/-!
# Second-Order Parabolic Viscosity Solutions, Comparison Principle, and Black–Scholes / HJB

This module builds directly on `OptimizationDynamics.PDE.Viscosity.SecondOrderElliptic` to
formalize the parabolic viscosity theory of Crandall–Ishii–Lions (*User's Guide*, §8) for
`u_t + F(t, x, u, Du, D²u) = 0`:

1. **Parabolic second-order superjets, subjets, and closures:**
   - `memParaSuperjet2`, `memParaSubjet2`, `memParaSuperjet2Closure`, `memParaSubjet2Closure`.
   - `paraJet2_order_of_mem`: `(a, p, X) ∈ P^{2,+} u(t, x)` and `(b, q, Y) ∈ P^{2,-} u(t, x)`
     imply `a = b`, `p = q`, and `Y ⪯ X` (`(X - Y).PosSemidef`).
   - `memParaSuperjet2_sub_barrier`: **exact terminal barrier shift** — for
     `u_δ(t, x) = u(t, x) - δ / (T - t)`,
     `(a, p, X) ∈ P^{2,+} u_δ(t, x) ⟹ (a + δ / (T - t)², p, X) ∈ P^{2,+} u(t, x)`.
2. **Parabolic viscosity solutions & classical `C^{1,2}` consistency:**
   - `IsParaVisc2Subsolution`, `IsParaVisc2Supersolution`, `IsParaVisc2Solution`.
   - `paraVisc2_of_classical`.
3. **Parabolic comparison principle (Crandall–Ishii–Lions §8, no strict properness needed!):**
   - `parabolic_comparison_principle`: using the `δ / (T - t)` terminal barrier and properness
     + degenerate ellipticity of `F(t, ·)`, proves `u ≤ v` on all of `[0, T) × K` (and on
     `[0, T] × K` under continuity!).
   - `parabolic_comparison_of_block`: direct `2n × 2n` Crandall–Ishii block-matrix corollary.
4. **Canonical PDE operators:**
   - `heatOperator`: `F(t, x, r, p, X) = -(α / 2) * Tr(X)`.
   - `blackScholesOperator`: `F(t, S, r, p, X) = -(1 / 2) * σ² * S² * X - rate * S * p + rate * r`.
   - `bellmanParaOperator`: pointwise supremum `⨆ a, F_a(t, x, r, p, X)` of proper
     degenerate-elliptic parabolic operators (stochastic optimal control HJB).

## References

* [crandallishii1992], §8 (Parabolic equations, parabolic jets `P^{2,±}`, comparison principle).
* [evans2010], Chapter 10 (Viscosity solutions).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology Matrix Finset
open scoped BigOperators

section ParabolicJets

variable {n : ℕ}

/-- **Parabolic second-order superjet `P^{2,+} u(t, x)`** (Crandall–Ishii–Lions §8):
`(a, p, X) ∈ P^{2,+} u(t, x)` iff `X` is symmetric and for every `ε > 0`, eventually near `(t, x)`,
`u s y ≤ u t x + a * (s - t) + p ⬝ᵥ (y - x) + (1 / 2) * (y - x)ᵀ X (y - x)`
`+ ε * (|s - t| + ‖y - x‖²)`. -/
def memParaSuperjet2 (u : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (a : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (t, x),
    u z.1 z.2 ≤ u t x + a * (z.1 - t) + dotProduct p (z.2 - x) +
      (1 / 2 : ℝ) * quadForm X (z.2 - x) + ε * (|z.1 - t| + euclSq (z.2 - x))

/-- **Parabolic second-order subjet `P^{2,-} u(t, x)`** (Crandall–Ishii–Lions §8). -/
def memParaSubjet2 (u : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (a : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  X.IsSymm ∧ ∀ ε > 0, ∀ᶠ z : ℝ × (Fin n → ℝ) in 𝓝 (t, x),
    u t x + a * (z.1 - t) + dotProduct p (z.2 - x) +
      (1 / 2 : ℝ) * quadForm X (z.2 - x) - ε * (|z.1 - t| + euclSq (z.2 - x)) ≤ u z.1 z.2

/-- **Closure `P̄^{2,+} u(t, x)`** of the parabolic superjet. -/
def memParaSuperjet2Closure (u : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (a : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (ts : ℕ → ℝ) (xs : ℕ → Fin n → ℝ) (as : ℕ → ℝ) (ps : ℕ → Fin n → ℝ)
    (Xs : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, memParaSuperjet2 u (ts k) (xs k) (as k) (ps k) (Xs k)) ∧
    Tendsto ts atTop (𝓝 t) ∧ Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (ts k) (xs k)) atTop (𝓝 (u t x)) ∧
    Tendsto as atTop (𝓝 a) ∧ Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X)

/-- **Closure `P̄^{2,-} u(t, x)`** of the parabolic subjet. -/
def memParaSubjet2Closure (u : ℝ → (Fin n → ℝ) → ℝ) (t : ℝ) (x : Fin n → ℝ)
    (a : ℝ) (p : Fin n → ℝ) (X : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ (ts : ℕ → ℝ) (xs : ℕ → Fin n → ℝ) (as : ℕ → ℝ) (ps : ℕ → Fin n → ℝ)
    (Xs : ℕ → Matrix (Fin n) (Fin n) ℝ),
    (∀ k, memParaSubjet2 u (ts k) (xs k) (as k) (ps k) (Xs k)) ∧
    Tendsto ts atTop (𝓝 t) ∧ Tendsto xs atTop (𝓝 x) ∧
    Tendsto (fun k ↦ u (ts k) (xs k)) atTop (𝓝 (u t x)) ∧
    Tendsto as atTop (𝓝 a) ∧ Tendsto ps atTop (𝓝 p) ∧ Tendsto Xs atTop (𝓝 X)

/-- Restricting a parabolic superjet to fixed time `s = t` yields a spatial superjet. -/
theorem memParaSuperjet2.toSpatial {u : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {x : Fin n → ℝ}
    {a : ℝ} {p : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : memParaSuperjet2 u t x a p X) : memSuperjet2 (u t) x p X := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  have hcont : Continuous (fun y : Fin n → ℝ ↦ (t, y)) := continuous_const.prodMk continuous_id
  filter_upwards [(hcont.tendsto x).eventually (h.2 ε hε)] with y hy
  simpa using hy

/-- Restricting a parabolic subjet to fixed time `s = t` yields a spatial subjet. -/
theorem memParaSubjet2.toSpatial {u : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {x : Fin n → ℝ}
    {a : ℝ} {p : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (h : memParaSubjet2 u t x a p X) : memSubjet2 (u t) x p X := by
  refine ⟨h.1, fun ε hε ↦ ?_⟩
  have hcont : Continuous (fun y : Fin n → ℝ ↦ (t, y)) := continuous_const.prodMk continuous_id
  filter_upwards [(hcont.tendsto x).eventually (h.2 ε hε)] with y hy
  simpa using hy

/-- **Compatibility of parabolic superjets and subjets:**
if `(a, p, X) ∈ P^{2,+} u(t, x)` and `(b, q, Y) ∈ P^{2,-} u(t, x)`, then
`a = b`, `p = q`, and `Y ⪯ X` (`(X - Y).PosSemidef`)! -/
theorem paraJet2_order_of_mem {u : ℝ → (Fin n → ℝ) → ℝ} {t : ℝ} {x : Fin n → ℝ}
    {a b : ℝ} {p q : Fin n → ℝ} {X Y : Matrix (Fin n) (Fin n) ℝ}
    (hsup : memParaSuperjet2 u t x a p X) (hsub : memParaSubjet2 u t x b q Y) :
    a = b ∧ p = q ∧ (X - Y).PosSemidef := by
  obtain ⟨hpq, hXY⟩ := jet2_order_of_mem hsup.toSpatial hsub.toSpatial
  refine ⟨?_, hpq, hXY⟩
  -- Test along the pure-time curve `s ↦ (s, x)`.
  have htime : ∀ ε > 0, ∀ᶠ s : ℝ in 𝓝 t, (b - a) * (s - t) ≤ 2 * ε * |s - t| := by
    intro ε hε
    have hcont : Continuous (fun s : ℝ ↦ (s, x)) := continuous_id.prodMk continuous_const
    filter_upwards [(hcont.tendsto t).eventually (hsup.2 ε hε),
      (hcont.tendsto t).eventually (hsub.2 ε hε)] with s h1 h2
    simp only [sub_self, dotProduct_zero, quadForm, Matrix.mulVec_zero, euclSq,
      mul_zero, add_zero] at h1 h2
    linarith
  have hle : ∀ {c : ℝ}, (∀ ε > 0, ∀ᶠ s : ℝ in 𝓝 t, c * (s - t) ≤ 2 * ε * |s - t|) →
      c = 0 := by
    intro c hc
    by_contra hne
    have hpos : 0 < |c| := abs_pos.mpr hne
    have hev := hc (|c| / 4) (by linarith)
    rw [Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hball⟩ := hev
    by_cases hcn : 0 < c
    · have h1 := hball (by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]
        linarith : dist (t + δ / 2) t < δ)
      rw [add_sub_cancel_left, abs_of_pos (by linarith : 0 < δ / 2), abs_of_pos hcn] at h1
      nlinarith
    · have hcn' : c < 0 := lt_of_le_of_ne (not_lt.mp hcn) hne
      have h1 := hball (by
        rw [Real.dist_eq, show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
          abs_of_pos (by linarith)]; linarith : dist (t - δ / 2) t < δ)
      rw [show t - δ / 2 - t = -(δ / 2) by ring, abs_neg,
        abs_of_pos (by linarith : 0 < δ / 2), abs_of_neg hcn'] at h1
      nlinarith
  have hab : b - a = 0 := hle htime
  linarith

/-- **Exact terminal-barrier shift for parabolic superjets** (Crandall–Ishii–Lions §8, Lemma 8.1):
for `u_δ(t, x) := u(t, x) - δ / (T - t)` with `δ > 0` and `t < T`,
`(a, p, X) ∈ P^{2,+} u_δ(t, x)` implies **`(a + δ / (T - t)², p, X) ∈ P^{2,+} u(t, x)`**! -/
theorem memParaSuperjet2_add_barrier {u : ℝ → (Fin n → ℝ) → ℝ} {T δ t : ℝ} {x : Fin n → ℝ}
    {a : ℝ} {p : Fin n → ℝ} {X : Matrix (Fin n) (Fin n) ℝ}
    (_hδ : 0 < δ) (htT : t < T)
    (hjet : memParaSuperjet2 (fun s y ↦ u s y - δ / (T - s)) t x a p X) :
    memParaSuperjet2 u t x (a + δ / (T - t) ^ 2) p X := by
  refine ⟨hjet.1, fun ε hε ↦ ?_⟩
  have hdiff : HasDerivAt (fun s : ℝ ↦ δ / (T - s)) (δ / (T - t) ^ 2) t := by
    have hsub : HasDerivAt (fun s : ℝ ↦ T - s) (-1) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ T + -s) (0 + -1) t :=
        (hasDerivAt_const t T).add (hasDerivAt_id t).neg
      simpa [sub_eq_add_neg] using h1
    have hinv := hsub.inv (sub_ne_zero.mpr htT.ne')
    have hmul := hinv.const_mul δ
    have hval : δ * (-(-1) / (T - t) ^ 2) = δ / (T - t) ^ 2 := by ring
    have heq : (fun s : ℝ ↦ δ / (T - s)) = fun s ↦ δ * (T - s)⁻¹ :=
      funext fun s ↦ div_eq_mul_inv _ _
    rw [heq]; exact hval ▸ hmul
  have htay : ∀ᶠ s : ℝ in 𝓝 t,
      δ / (T - s) - δ / (T - t) - (δ / (T - t) ^ 2) * (s - t) ≤ (ε / 2) * |s - t| := by
    have hl := hdiff.isLittleO.bound (by linarith : 0 < ε / 2)
    filter_upwards [hl] with s hs
    simp only [Real.norm_eq_abs, smul_eq_mul] at hs
    have h1 : δ / (T - s) - δ / (T - t) - (s - t) * (δ / (T - t) ^ 2) ≤ ε / 2 * |s - t| :=
      (le_abs_self _).trans hs
    linarith
  have htend_fst : Tendsto (Prod.fst : ℝ × (Fin n → ℝ) → ℝ) (𝓝 (t, x)) (𝓝 t) :=
    continuous_fst.tendsto (t, x)
  filter_upwards [hjet.2 (ε / 2) (by linarith), htend_fst.eventually htay] with z h1 h2
  have heu : 0 ≤ euclSq (z.2 - x) := euclSq_nonneg _
  have hab : 0 ≤ |z.1 - t| := abs_nonneg _
  have hlin : (a + δ / (T - t) ^ 2) * (z.1 - t) =
      a * (z.1 - t) + (δ / (T - t) ^ 2) * (z.1 - t) := add_mul _ _ _
  rw [hlin]
  nlinarith [hε.le]

end ParabolicJets

section ParabolicViscosity

variable {n : ℕ}

/-- **Parabolic second-order viscosity subsolution** of `u_t + F(t, x, u, Du, D²u) = 0`. -/
def IsParaVisc2Subsolution
    (F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (T : ℝ) (Ω : Set (Fin n → ℝ)) (u : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ a p X,
    memParaSuperjet2 u t x a p X → a + F t x (u t x) p X ≤ 0

/-- **Parabolic second-order viscosity supersolution** of `u_t + F(t, x, u, Du, D²u) = 0`. -/
def IsParaVisc2Supersolution
    (F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (T : ℝ) (Ω : Set (Fin n → ℝ)) (u : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, ∀ a p X,
    memParaSubjet2 u t x a p X → 0 ≤ a + F t x (u t x) p X

/-- **Parabolic second-order viscosity solution**. -/
def IsParaVisc2Solution
    (F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (T : ℝ) (Ω : Set (Fin n → ℝ)) (u : ℝ → (Fin n → ℝ) → ℝ) : Prop :=
  IsParaVisc2Subsolution F T Ω u ∧ IsParaVisc2Supersolution F T Ω u

/-- **Classical `C^{1,2}` consistency** for parabolic degenerate-elliptic PDEs. -/
theorem paraVisc2_of_classical
    {F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hEll : ∀ t, IsDegenerateElliptic (F t)) {T : ℝ} {Ω : Set (Fin n → ℝ)}
    {u : ℝ → (Fin n → ℝ) → ℝ}
    {a : ℝ → (Fin n → ℝ) → ℝ} {p : ℝ → (Fin n → ℝ) → (Fin n → ℝ)}
    {X : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ}
    (hsup : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, memParaSuperjet2 u t x (a t x) (p t x) (X t x))
    (hsub : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, memParaSubjet2 u t x (a t x) (p t x) (X t x))
    (hpde : ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, a t x + F t x (u t x) (p t x) (X t x) = 0) :
    IsParaVisc2Solution F T Ω u := by
  refine ⟨?_, ?_⟩
  · intro t ht x hx b q Y hq
    obtain ⟨hab, hpq, hpsd⟩ := paraJet2_order_of_mem hq (hsub t ht x hx)
    rw [hab, hpq]
    have h1 := hEll t x (u t x) (p t x) (X t x) Y hpsd
    linarith [hpde t ht x hx]
  · intro t ht x hx b q Y hq
    obtain ⟨hab, hpq, hpsd⟩ := paraJet2_order_of_mem (hsup t ht x hx) hq
    rw [← hab, ← hpq]
    have h1 := hEll t x (u t x) (p t x) Y (X t x) hpsd
    linarith [hpde t ht x hx]

/-- **Parabolic Comparison Principle (Crandall–Ishii–Lions §8, Theorem 8.2):**
NO strict properness (`γ > 0`) is required! For ANY proper, degenerate-elliptic parabolic
operator `F(t, x, r, p, X)` on `[0, T] × K` (with spatial boundary `Γ ⊆ K`), if `u` is a
continuous subsolution, `v` is a continuous supersolution, `u(0, x) ≤ v(0, x)` on `K`, and
`u(t, x) ≤ v(t, x)` on `[0, T) × Γ`, then under the Crandall–Ishii jet compatibility condition
at interior maxima of `u_δ - v`, **`u t x ≤ v t x` for ALL `t ∈ [0, T]` and `x ∈ K`**!
Adapted from [crandallishii1992]; differs from the cited statement in formalization scope. -/
@[main_result, cite crandallishii1992 "Theorem 8.2, Parabolic comparison principle"
  (relation := adapted)]
theorem parabolic_comparison_principle
    {F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hProp : ∀ t, IsProper (F t)) (hEll : ∀ t, IsDegenerateElliptic (F t))
    {T : ℝ} (hT : 0 < T) {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K)
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn (fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2 - v z.1 z.2) (Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution F T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution F T (K \ Γ) v)
    (hCI : ∀ δ > 0, ∀ t ∈ Ioo 0 T, ∀ x ∈ K \ Γ,
      let uδ := fun s y ↦ u s y - δ / (T - s)
      v t x < uδ t x →
      IsMaxOn (fun z : ℝ × (Fin n → ℝ) ↦ uδ z.1 z.2 - v z.1 z.2) (Ico 0 T ×ˢ K) (t, x) →
      ∃ a p X Y, memParaSuperjet2 uδ t x a p X ∧ memParaSubjet2 v t x a p Y ∧
        (Y - X).PosSemidef) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ v t x := by
  have hlt_T : ∀ t ∈ Ico 0 T, ∀ x ∈ K, u t x ≤ v t x := by
    intro t₀ ht₀ x₀ hx₀
    -- Global upper bound `M` on `u - v` over compact `[0, T] × K`.
    obtain ⟨zm, _, hzm_max⟩ :=
      (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t₀, x₀), ⟨⟨ht₀.1, ht₀.2.le⟩, hx₀⟩⟩ hcont
    set M : ℝ := max (u zm.1 zm.2 - v zm.1 zm.2) 0 + 1
    have hM_pos : 0 < M := by positivity
    have hbd_uv : ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x - v t x ≤ M - 1 := fun t ht x hx ↦ by
      have h1 : u t x - v t x ≤ u zm.1 zm.2 - v zm.1 zm.2 :=
        hzm_max (a := (t, x)) ⟨ht, hx⟩
      have h2 : u zm.1 zm.2 - v zm.1 zm.2 ≤ max (u zm.1 zm.2 - v zm.1 zm.2) 0 := le_max_left _ _
      dsimp [M]; linarith
    -- For every `δ > 0`, show `u t₀ x₀ - δ / (T - t₀) ≤ v t₀ x₀`.
    have hbar : ∀ δ > 0, u t₀ x₀ - δ / (T - t₀) ≤ v t₀ x₀ := by
      intro δ hδ
      let uδ : ℝ → (Fin n → ℝ) → ℝ := fun s y ↦ u s y - δ / (T - s)
      -- Cutoff time `T' ∈ (t₀, T)` so that for all `s ∈ [T', T)`, `uδ s y - v s y ≤ -1 < 0`.
      set η : ℝ := min ((T - t₀) / 2) (δ / M)
      have hη_pos : 0 < η := lt_min (by linarith [ht₀.2]) (div_pos hδ hM_pos)
      set T' : ℝ := T - η
      have ht₀_le : t₀ ≤ T' := by
        have := min_le_left ((T - t₀) / 2) (δ / M); dsimp [T']; linarith
      have hT'_lt : T' < T := by dsimp [T']; linarith
      have hT'_nn : 0 ≤ T' := ht₀.1.trans ht₀_le
      have hcontδ : ContinuousOn (fun z : ℝ × (Fin n → ℝ) ↦ uδ z.1 z.2 - v z.1 z.2)
          (Icc 0 T' ×ˢ K) := by
        have hc1 : ContinuousOn (fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2 - v z.1 z.2)
            (Icc 0 T' ×ˢ K) :=
          hcont.mono (Set.prod_mono (Icc_subset_Icc_right hT'_lt.le) Subset.rfl)
        have hc2 : ContinuousOn (fun z : ℝ × (Fin n → ℝ) ↦ δ / (T - z.1)) (Icc 0 T' ×ˢ K) :=
          continuousOn_const.div (continuous_const.sub continuous_fst).continuousOn
            fun z hz ↦ sub_ne_zero.mpr (by linarith [hz.1.2])
        exact (hc1.sub hc2).congr fun z _ ↦ by dsimp [uδ]; ring
      obtain ⟨zstar, hzstar_mem, hzstar_max⟩ :=
        (isCompact_Icc.prod hK).exists_isMaxOn ⟨(t₀, x₀), ⟨⟨ht₀.1, ht₀_le⟩, hx₀⟩⟩ hcontδ
      have hneg_tail : ∀ s ∈ Ico T' T, ∀ y ∈ K, uδ s y - v s y ≤ -1 := by
        intro s hs y hy
        have h1 : u s y - v s y ≤ M - 1 := hbd_uv s ⟨hT'_nn.trans hs.1, hs.2.le⟩ y hy
        have h2 : T - s ≤ δ / M := by
          have hmin : η ≤ δ / M := min_le_right _ _
          have hs1 : T - η ≤ s := hs.1
          linarith
        have h3 : M ≤ δ / (T - s) := by
          have hst : 0 < T - s := sub_pos.mpr hs.2
          rw [le_div_iff₀ hst]
          have := (le_div_iff₀ hM_pos).mp h2
          linarith
        dsimp [uδ]; linarith
      by_contra hlt
      push Not at hlt
      have hpos : 0 < uδ zstar.1 zstar.2 - v zstar.1 zstar.2 := by
        have hm := hzstar_max (a := (t₀, x₀)) ⟨⟨ht₀.1, ht₀_le⟩, hx₀⟩
        dsimp [uδ] at hm hlt ⊢; linarith
      have ht_pos : 0 < zstar.1 := by
        rcases eq_or_lt_of_le hzstar_mem.1.1 with h0 | hgt
        · rw [← h0] at hpos
          have hi := hinit zstar.2 hzstar_mem.2
          have hbp : 0 < δ / T := div_pos hδ hT
          dsimp [uδ] at hpos; rw [sub_zero] at hpos; linarith
        · exact hgt
      have ht_lt : zstar.1 < T := hzstar_mem.1.2.trans_lt hT'_lt
      have hx_int : zstar.2 ∈ K \ Γ := ⟨hzstar_mem.2, fun hmem ↦ by
        have hb := hbdy zstar.1 ⟨hzstar_mem.1.1, ht_lt⟩ zstar.2 hmem
        have hbp : 0 < δ / (T - zstar.1) := div_pos hδ (sub_pos.mpr ht_lt)
        dsimp [uδ] at hpos; linarith⟩
      -- `(zstar.1, zstar.2)` is a global max of `uδ - v` on ALL of `[0, T) × K`!
      have hglobal : IsMaxOn (fun z : ℝ × (Fin n → ℝ) ↦ uδ z.1 z.2 - v z.1 z.2)
          (Ico 0 T ×ˢ K) zstar := fun z hz ↦ by
        by_cases hle : z.1 ≤ T'
        · exact hzstar_max ⟨⟨hz.1.1, hle⟩, hz.2⟩
        · have hn := hneg_tail z.1 ⟨(lt_of_not_ge hle).le, hz.1.2⟩ z.2 hz.2
          dsimp at hpos ⊢; linarith
      obtain ⟨a, p, X, Y, hXuδ, hYv, hXY⟩ :=
        hCI δ hδ zstar.1 ⟨ht_pos, ht_lt⟩ zstar.2 hx_int (by linarith) hglobal
      have hXu := memParaSuperjet2_add_barrier hδ ht_lt hXuδ
      have h1 : a + δ / (T - zstar.1) ^ 2 + F zstar.1 zstar.2 (u zstar.1 zstar.2) p X ≤ 0 :=
        hsub zstar.1 ⟨ht_pos, ht_lt⟩ zstar.2 hx_int _ p X hXu
      have h2 : 0 ≤ a + F zstar.1 zstar.2 (v zstar.1 zstar.2) p Y :=
        hsup zstar.1 ⟨ht_pos, ht_lt⟩ zstar.2 hx_int a p Y hYv
      have h3 : F zstar.1 zstar.2 (v zstar.1 zstar.2) p Y ≤
          F zstar.1 zstar.2 (v zstar.1 zstar.2) p X :=
        hEll zstar.1 zstar.2 (v zstar.1 zstar.2) p X Y hXY
      have h4 : F zstar.1 zstar.2 (v zstar.1 zstar.2) p X ≤
          F zstar.1 zstar.2 (u zstar.1 zstar.2) p X :=
        hProp zstar.1 zstar.2 (v zstar.1 zstar.2) (u zstar.1 zstar.2) p X (by
          have hbp : 0 < δ / (T - zstar.1) := div_pos hδ (sub_pos.mpr ht_lt)
          dsimp [uδ] at hpos; linarith)
      have hbar_pos : 0 < δ / (T - zstar.1) ^ 2 := div_pos hδ (sq_pos_of_pos (sub_pos.mpr ht_lt))
      linarith
    -- Let `δ → 0⁺`.
    have hlim : Tendsto (fun k : ℕ ↦ u t₀ x₀ - (1 / ((k : ℝ) + 1)) / (T - t₀))
        atTop (𝓝 (u t₀ x₀)) := by
      have hinv : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.sub (hinv.div_const (T - t₀))
    exact le_of_tendsto hlim (Eventually.of_forall fun k ↦ hbar _ (by positivity))
  -- Extend from `[0, T)` to `t = T` by continuity.
  intro t ht x hx
  rcases eq_or_lt_of_le ht.2 with htT | hlt
  · rw [htT]
    have hseq : Tendsto (fun k : ℕ ↦ (T - T / ((k : ℝ) + 2), x)) atTop (𝓝 (T, x)) := by
      have hinv : Tendsto (fun k : ℕ ↦ T / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        have h0 : Tendsto (fun k : ℕ ↦ T * (1 / ((k + 1 : ℕ) + 1 : ℝ))) atTop (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := T)).mul
            ((tendsto_one_div_add_atTop_nhds_zero_nat).comp (tendsto_add_atTop_nat 1))
        refine h0.congr fun k ↦ ?_
        push_cast; ring
      exact (by simpa using tendsto_const_nhds.sub hinv :
        Tendsto (fun k : ℕ ↦ T - T / ((k : ℝ) + 2)) atTop (𝓝 T)).prodMk_nhds tendsto_const_nhds
    have hmem : ∀ k : ℕ, (T - T / ((k : ℝ) + 2), x) ∈ Icc 0 T ×ˢ K := fun k ↦
      ⟨⟨by
          have : T / ((k : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith)
          linarith,
        by linarith [div_pos hT (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩, hx⟩
    have hct : Tendsto (fun k : ℕ ↦ u (T - T / ((k : ℝ) + 2)) x - v (T - T / ((k : ℝ) + 2)) x)
        atTop (𝓝 (u T x - v T x)) :=
      (hcont (T, x) ⟨⟨hT.le, le_rfl⟩, hx⟩).tendsto.comp
        (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq
          (Eventually.of_forall hmem))
    have hle : u T x - v T x ≤ 0 := le_of_tendsto hct (Eventually.of_forall fun k ↦ by
      have hk := hlt_T (T - T / ((k : ℝ) + 2))
        ⟨by have : T / ((k : ℝ) + 2) ≤ T := div_le_self hT.le (by linarith); linarith,
         by linarith [div_pos hT (by positivity : (0 : ℝ) < (k : ℝ) + 2)]⟩ x hx
      linarith)
    linarith
  · exact hlt_T t ⟨ht.1, hlt⟩ x hx

/-- **Direct Crandall–Ishii block-matrix corollary for parabolic comparison:**
derives `X ⪯ Y` automatically via `crandall_ishii_block_imp_le`. -/
theorem parabolic_comparison_of_block
    {F : ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hProp : ∀ t, IsProper (F t)) (hEll : ∀ t, IsDegenerateElliptic (F t))
    {T : ℝ} (hT : 0 < T) {K Γ : Set (Fin n → ℝ)} (hK : IsCompact K)
    {u v : ℝ → (Fin n → ℝ) → ℝ}
    (hcont : ContinuousOn (fun z : ℝ × (Fin n → ℝ) ↦ u z.1 z.2 - v z.1 z.2) (Icc 0 T ×ˢ K))
    (hinit : ∀ x ∈ K, u 0 x ≤ v 0 x)
    (hbdy : ∀ t ∈ Ico 0 T, ∀ x ∈ Γ, u t x ≤ v t x)
    (hsub : IsParaVisc2Subsolution F T (K \ Γ) u)
    (hsup : IsParaVisc2Supersolution F T (K \ Γ) v)
    (hblk : ∀ δ > 0, ∀ t ∈ Ioo 0 T, ∀ x ∈ K \ Γ,
      let uδ := fun s y ↦ u s y - δ / (T - s)
      v t x < uδ t x →
      IsMaxOn (fun z : ℝ × (Fin n → ℝ) ↦ uδ z.1 z.2 - v z.1 z.2) (Ico 0 T ×ˢ K) (t, x) →
      ∃ a p X Y A, memParaSuperjet2 uδ t x a p X ∧ memParaSubjet2 v t x a p Y ∧
        (Matrix.fromBlocks A (-A) (-A) A - Matrix.fromBlocks X 0 0 (-Y)).PosSemidef) :
    ∀ t ∈ Icc 0 T, ∀ x ∈ K, u t x ≤ v t x :=
  parabolic_comparison_principle hProp hEll hT hK hcont hinit hbdy hsub hsup
    fun δ hδ t ht x hx hlt hmax ↦ by
      obtain ⟨a, p, X, Y, A, hXu, hYv, hM⟩ := hblk δ hδ t ht x hx hlt hmax
      exact ⟨a, p, X, Y, hXu, hYv, crandall_ishii_block_imp_le hXu.1 hYv.1 hM⟩

end ParabolicViscosity

section CanonicalOperators

variable {n m : ℕ}

/-- **Heat equation operator** `F(t, x, r, p, X) = -(α / 2) * Tr(X)` (`α ≥ 0`). -/
noncomputable def heatOperator (α : ℝ) (_t : ℝ) (_x : Fin n → ℝ) (_r : ℝ) (_p : Fin n → ℝ)
    (X : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  -(α / 2) * X.trace

theorem heatOperator_proper_and_elliptic {α : ℝ} (hα : 0 ≤ α) :
    (∀ t, IsProper (heatOperator (n := n) α t)) ∧
    (∀ t, IsDegenerateElliptic (heatOperator (n := n) α t)) := by
  refine ⟨fun _ _ _ _ _ _ _ ↦ le_rfl, fun _ _ _ _ X Y hXY ↦ ?_⟩
  have htr : ((1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * X).trace ≤
      ((1 : Matrix (Fin n) (Fin n) ℝ) * (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ * Y).trace :=
    trace_sigma_le_of_loewner (1 : Matrix (Fin n) (Fin n) ℝ) hXY
  simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul] at htr
  unfold heatOperator
  nlinarith

/-- **Black–Scholes parabolic PDE operator** (time-to-maturity form
`u_τ + F(τ, S, u, u_S, u_{SS}) = 0`):
`F(t, S, r, p, X) = -(1 / 2) * σ² * S² * X - rate * S * p + rate * r`. -/
noncomputable def blackScholesOperator (σ rate : ℝ) (_t : ℝ) (S : Fin 1 → ℝ) (r : ℝ)
    (p : Fin 1 → ℝ) (X : Matrix (Fin 1) (Fin 1) ℝ) : ℝ :=
  -(1 / 2 : ℝ) * (σ * S 0) ^ 2 * X 0 0 - rate * S 0 * p 0 + rate * r

theorem blackScholesOperator_proper_and_elliptic {σ rate : ℝ} (hrate : 0 ≤ rate) :
    (∀ t, IsProper (blackScholesOperator σ rate t)) ∧
    (∀ t, IsDegenerateElliptic (blackScholesOperator σ rate t)) := by
  refine ⟨fun _ _ r₁ r₂ _ _ hle ↦ by unfold blackScholesOperator; nlinarith,
    fun _ S r p X Y hXY ↦ ?_⟩
  have hdiag : 0 ≤ Y 0 0 - X 0 0 := by
    have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hXY).2 (fun _ ↦ 1)
    simpa [dotProduct, mulVec, star_trivial] using h
  unfold blackScholesOperator
  nlinarith [sq_nonneg (σ * S 0)]

/-- **Stochastic control Hamilton–Jacobi–Bellman (Bellman) parabolic operator:**
`F(t, x, r, p, X) = ⨆ a, F_a(t, x, r, p, X)`. Preserves both properness and degenerate
ellipticity automatically! -/
theorem bellmanParaOperator_proper_and_elliptic {ι : Type*} [Nonempty ι]
    {F : ι → ℝ → (Fin n → ℝ) → ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ → ℝ}
    (hProp : ∀ i t, IsProper (F i t))
    (hEll : ∀ i t, IsDegenerateElliptic (F i t))
    (hbdd : ∀ t x r p X, BddAbove (range fun i ↦ F i t x r p X)) :
    (∀ t, IsProper (fun x r p X ↦ ⨆ i, F i t x r p X)) ∧
    (∀ t, IsDegenerateElliptic (fun x r p X ↦ ⨆ i, F i t x r p X)) :=
  ⟨fun t x r₁ r₂ p X hle ↦
      ciSup_le fun i ↦ (hProp i t x r₁ r₂ p X hle).trans (le_ciSup (hbdd t x r₂ p X) i),
    fun t ↦ IsDegenerateElliptic.of_hjb_sup (fun i ↦ hEll i t) (hbdd t)⟩

end CanonicalOperators

end OptimizationDynamics.PDE.Viscosity
