/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
import OptimizationDynamics.Meta.Provenance

/-!
# Potential Mean-Field Games, Benamou–Brenier Convexity, and Anti-Monotone Non-Uniqueness

Formalizes **Lasry–Lions (2007)**, **Cardaliaguet–Graber (2015)**, and **Santambrogio (2017)**
for potential mean-field games (MFGs) with congestion and transport costs:

1. **Benamou–Brenier momentum action `B(m, w) = w² / (2 m)` (`m > 0`)**:
   - `benamou_brenier_convex_identity`: exact perspective-function identity
     `θ B(m₁, w₁) + (1 - θ) B(m₂, w₂) - B(θ m₁ + (1 - θ) m₂, θ w₁ + (1 - θ) w₂) =`
     `θ (1 - θ) m₁ m₂ (w₁ / m₁ - w₂ / m₂)² / (2 (θ m₁ + (1 - θ) m₂))`!
   - `benamou_brenier_convex` and `benamou_brenier_eq_iff` (exact equality iff `w₁ / m₁ = w₂ / m₂`).
   - `benamou_brenier_dual_le`: exact Legendre–Fenchel duality `a m + b w ≤ w² / (2 m)` whenever
     `a + b² / 2 ≤ 0` and `m > 0`!
2. **Lasry–Lions (2007) Duality Cancellation & Uniqueness**:
   - `lasry_lions_density_unique`: if `∑ (f(m₁) - f(m₂))(m₁ - m₂) + ∑ (m₁ D₁ + m₂ D₂) = 0`
     with `m₁, m₂ ≥ 0`, `D₁, D₂ ≥ 0`, and `f` strictly increasing, then **`m₁ = m₂` identically**!
   - `lasry_lions_value_unique`: if moreover `m₁ > 0` and `D_H(p₂, p₁) = 0 ↔ p₁ = p₂`, then
     **`p₁ = p₂` identically**!
3. **Cardaliaguet–Graber (2015) Potential MFG with Congestion**:
   - `potential_mfg_congestion_unique`: for the 2-state congestion energy
     `ℰ_c(p) = (p - 1/2)² / 2 + (c / 2) (p² + (1 - p)²)`, whenever `c > -1/2` (covering all
     monotone congestion couplings `c ≥ 0`), **`p* = 1/2` is the unique global minimizer** with
     exact quadratic growth `ℰ_c(p) - ℰ_c(1/2) = ((1 + 2 c) / 2) (p - 1/2)²`!
4. **Sharp Anti-Monotone Non-Uniqueness Counterexample (Pitchfork Bifurcation!)**:
   - `antimonotone_mfg_three_equilibria`: for the 2-state entropic potential MFG with attractive
     (anti-monotone) coupling `log(p / (1 - p)) = c * (2 p - 1)` and **any `c > 2`** (e.g.,
     `c = 4`), there exist **at least THREE distinct equilibria** `1 - p* < 1/2 < p*` in `(0, 1)`
     — proving **Lasry–Lions monotonicity is strictly indispensable for MFG uniqueness**!

## References
* Existing key in `docs/references.bib`: `lasrylions2007`, `cardaliaguet2015`.
-/

@[expose] public section

open Finset

namespace OptimizationDynamics.Game.MeanField.PotentialMFG

/-! ### Part 1: Benamou–Brenier momentum action convexity & Legendre duality -/

/-- Benamou–Brenier kinetic momentum action `B(m, w) = w² / (2 m)`. -/
noncomputable def bbAction (m w : ℝ) : ℝ := w ^ 2 / (2 * m)

/-- **Exact perspective-function convexity identity** for the Benamou–Brenier action:
for all `m₁, m₂ > 0` and `θ ∈ (0, 1)`,
`θ B(m₁, w₁) + (1 - θ) B(m₂, w₂) - B(θ m₁ + (1 - θ) m₂, θ w₁ + (1 - θ) w₂) =`
`θ (1 - θ) m₁ m₂ (w₁ / m₁ - w₂ / m₂)² / (2 (θ m₁ + (1 - θ) m₂))`! -/
@[main_result, cite cardaliaguet2015 "Section 2 (Convexity of Benamou–Brenier action)"]
theorem benamou_brenier_convex_identity {m₁ m₂ w₁ w₂ θ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hmθ : 0 < θ * m₁ + (1 - θ) * m₂) :
    θ * bbAction m₁ w₁ + (1 - θ) * bbAction m₂ w₂ -
        bbAction (θ * m₁ + (1 - θ) * m₂) (θ * w₁ + (1 - θ) * w₂) =
      θ * (1 - θ) * m₁ * m₂ * (w₁ / m₁ - w₂ / m₂) ^ 2 / (2 * (θ * m₁ + (1 - θ) * m₂)) := by
  unfold bbAction
  field_simp [hm₁.ne', hm₂.ne', hmθ.ne']
  ring

/-- **Convexity of the Benamou–Brenier action** on `m > 0`. -/
theorem benamou_brenier_convex {m₁ m₂ w₁ w₂ θ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    bbAction (θ * m₁ + (1 - θ) * m₂) (θ * w₁ + (1 - θ) * w₂) ≤
      θ * bbAction m₁ w₁ + (1 - θ) * bbAction m₂ w₂ := by
  have hmθ : 0 < θ * m₁ + (1 - θ) * m₂ := by
    by_cases h : θ = 0
    · simpa [h] using hm₂
    · have hp : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm h)
      nlinarith
  have hid := benamou_brenier_convex_identity (w₁ := w₁) (w₂ := w₂) hm₁ hm₂ hmθ
  have hnn : 0 ≤ θ * (1 - θ) * m₁ * m₂ * (w₁ / m₁ - w₂ / m₂) ^ 2 /
      (2 * (θ * m₁ + (1 - θ) * m₂)) := by
    refine div_nonneg ?_ (by positivity)
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hθ0 (sub_nonneg.mpr hθ1)) hm₁.le) hm₂.le)
      (sq_nonneg _)
  linarith

/-- **Exact strict-convexity characterization**: for `θ ∈ (0, 1)` and `m₁, m₂ > 0`, equality in
Benamou–Brenier convexity holds **iff** the velocities match (`w₁ / m₁ = w₂ / m₂`)! -/
theorem benamou_brenier_eq_iff {m₁ m₂ w₁ w₂ θ : ℝ}
    (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    bbAction (θ * m₁ + (1 - θ) * m₂) (θ * w₁ + (1 - θ) * w₂) =
        θ * bbAction m₁ w₁ + (1 - θ) * bbAction m₂ w₂ ↔
      w₁ / m₁ = w₂ / m₂ := by
  have hmθ : 0 < θ * m₁ + (1 - θ) * m₂ := by nlinarith
  have hid := benamou_brenier_convex_identity (w₁ := w₁) (w₂ := w₂) hm₁ hm₂ hmθ
  have hpos_coeff : 0 < θ * (1 - θ) * m₁ * m₂ / (2 * (θ * m₁ + (1 - θ) * m₂)) :=
    div_pos (mul_pos (mul_pos (mul_pos hθ0 (sub_pos.mpr hθ1)) hm₁) hm₂) (by positivity)
  constructor
  · intro heq
    have h0 : θ * (1 - θ) * m₁ * m₂ * (w₁ / m₁ - w₂ / m₂) ^ 2 /
        (2 * (θ * m₁ + (1 - θ) * m₂)) = 0 := by linarith
    have h0' : (θ * (1 - θ) * m₁ * m₂ / (2 * (θ * m₁ + (1 - θ) * m₂))) *
        (w₁ / m₁ - w₂ / m₂) ^ 2 = 0 := by rw [← h0]; ring
    rcases mul_eq_zero.mp h0' with hc | hsq
    · exact absurd hc hpos_coeff.ne'
    · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
  · intro hv
    rw [hv, sub_self, zero_pow two_ne_zero, mul_zero, zero_div] at hid
    linarith

/-- **Legendre–Fenchel duality inequality** for the Benamou–Brenier action:
for all `m > 0` and `(a, b)` in the parabolic cone `a + b² / 2 ≤ 0`,
**`a * m + b * w ≤ w² / (2 * m)`**! -/
theorem benamou_brenier_dual_le {m w a b : ℝ} (hm : 0 < m) (hcone : a + b ^ 2 / 2 ≤ 0) :
    a * m + b * w ≤ bbAction m w := by
  have hsq : 0 ≤ (w - m * b) ^ 2 / (2 * m) := div_nonneg (sq_nonneg _) (by positivity)
  have heq : bbAction m w - (-(b ^ 2 / 2) * m + b * w) = (w - m * b) ^ 2 / (2 * m) := by
    unfold bbAction; field_simp [hm.ne']; ring
  nlinarith

/-! ### Part 2: Lasry–Lions (2007) Duality Uniqueness Theorem -/

/-- **Lasry–Lions (2007) density uniqueness**:
if two MFG solutions `(m₁, p₁)` and `(m₂, p₂)` satisfy the duality cancellation identity
`∑_x (f(m₁ x) - f(m₂ x)) (m₁ x - m₂ x) + ∑_x (m₁ x * D(p₂ x, p₁ x) + m₂ x * D(p₁ x, p₂ x)) = 0`
with `m₁, m₂ ≥ 0`, nonnegative Hamiltonian Bregman divergence `D ≥ 0`, and strictly increasing
coupling `f`, then **`m₁ = m₂` identically**! -/
@[main_result, cite lasrylions2007 "Theorem 2.4 (Lasry–Lions uniqueness of density)"]
theorem lasry_lions_density_unique {X : Type*} [Fintype X]
    {f : ℝ → ℝ} (hf_mono : StrictMono f)
    {D : ℝ → ℝ → ℝ} (hD_nn : ∀ p q, 0 ≤ D p q)
    {m₁ m₂ p₁ p₂ : X → ℝ}
    (hm₁ : ∀ x, 0 ≤ m₁ x) (hm₂ : ∀ x, 0 ≤ m₂ x)
    (hdual : (∑ x : X, (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x)) +
             (∑ x : X, (m₁ x * D (p₂ x) (p₁ x) + m₂ x * D (p₁ x) (p₂ x))) = 0) :
    m₁ = m₂ := by
  have hterm1 : ∀ x : X, 0 ≤ (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x) := fun x ↦ by
    rcases lt_trichotomy (m₁ x) (m₂ x) with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono h).le) (sub_nonpos.mpr h.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono h).le) (sub_nonneg.mpr h.le)
  have hterm2 : ∀ x : X, 0 ≤ m₁ x * D (p₂ x) (p₁ x) + m₂ x * D (p₁ x) (p₂ x) := fun x ↦
    add_nonneg (mul_nonneg (hm₁ x) (hD_nn _ _)) (mul_nonneg (hm₂ x) (hD_nn _ _))
  have hs1 : ∑ x : X, (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x) = 0 := by
    linarith [sum_nonneg fun x (_ : x ∈ univ) ↦ hterm1 x,
              sum_nonneg fun x (_ : x ∈ univ) ↦ hterm2 x]
  funext x
  have hx := (sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm1 y).mp hs1 x (mem_univ x)
  rcases lt_trichotomy (m₁ x) (m₂ x) with h | h | h
  · have : 0 < (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x) :=
      mul_pos_of_neg_of_neg (sub_neg.mpr (hf_mono h)) (sub_neg.mpr h)
    linarith
  · exact h
  · have : 0 < (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x) :=
      mul_pos (sub_pos.mpr (hf_mono h)) (sub_pos.mpr h)
    linarith

/-- **Lasry–Lions (2007) momentum/gradient uniqueness**: on regions where `m₁ > 0` and
`D(p₂, p₁) = 0 ↔ p₁ = p₂`, the duality cancellation identity forces **`p₁ = p₂`**! -/
@[main_result, cite lasrylions2007 "Theorem 2.4 (Lasry–Lions uniqueness of gradient)"]
theorem lasry_lions_value_unique {X : Type*} [Fintype X]
    {f : ℝ → ℝ} (hf_mono : StrictMono f)
    {D : ℝ → ℝ → ℝ} (hD_nn : ∀ p q, 0 ≤ D p q)
    (hD_eq : ∀ p q, D p q = 0 → p = q)
    {m₁ m₂ p₁ p₂ : X → ℝ}
    (hm₁ : ∀ x, 0 < m₁ x) (hm₂ : ∀ x, 0 ≤ m₂ x)
    (hdual : (∑ x : X, (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x)) +
             (∑ x : X, (m₁ x * D (p₂ x) (p₁ x) + m₂ x * D (p₁ x) (p₂ x))) = 0) :
    p₁ = p₂ := by
  have hterm1 : ∀ x : X, 0 ≤ (f (m₁ x) - f (m₂ x)) * (m₁ x - m₂ x) := fun x ↦ by
    rcases lt_trichotomy (m₁ x) (m₂ x) with h | h | h
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono h).le) (sub_nonpos.mpr h.le)
    · simp [h]
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono h).le) (sub_nonneg.mpr h.le)
  have hterm2 : ∀ x : X, 0 ≤ m₁ x * D (p₂ x) (p₁ x) + m₂ x * D (p₁ x) (p₂ x) := fun x ↦
    add_nonneg (mul_nonneg (hm₁ x).le (hD_nn _ _)) (mul_nonneg (hm₂ x) (hD_nn _ _))
  have hs2 : ∑ x : X, (m₁ x * D (p₂ x) (p₁ x) + m₂ x * D (p₁ x) (p₂ x)) = 0 := by
    linarith [sum_nonneg fun x (_ : x ∈ univ) ↦ hterm1 x,
              sum_nonneg fun x (_ : x ∈ univ) ↦ hterm2 x]
  funext x
  have hx := (sum_eq_zero_iff_of_nonneg fun y _ ↦ hterm2 y).mp hs2 x (mem_univ x)
  have hD0 : D (p₂ x) (p₁ x) = 0 := by
    have hnn1 : 0 ≤ m₁ x * D (p₂ x) (p₁ x) := mul_nonneg (hm₁ x).le (hD_nn _ _)
    have hnn2 : 0 ≤ m₂ x * D (p₁ x) (p₂ x) := mul_nonneg (hm₂ x) (hD_nn _ _)
    have hmul0 : m₁ x * D (p₂ x) (p₁ x) = 0 := by linarith
    exact (mul_eq_zero.mp hmul0).resolve_left (hm₁ x).ne'
  exact (hD_eq (p₂ x) (p₁ x) hD0).symm

/-! ### Part 3: Concrete 2-state congestion potential MFG & unique equilibrium -/

/-- Potential energy of the symmetric 2-state congestion MFG:
`ℰ_c(p) = (p - 1/2)² / 2 + (c / 2) * (p² + (1 - p)²)`. -/
noncomputable def congestionEnergy (c p : ℝ) : ℝ :=
  (p - 1 / 2) ^ 2 / 2 + (c / 2) * (p ^ 2 + (1 - p) ^ 2)

/-- **Exact quadratic growth & unique symmetric equilibrium** of the 2-state congestion MFG:
for every `c > -1/2` (including all monotone congestion costs `c ≥ 0`),
**`ℰ_c(p) - ℰ_c(1/2) = ((1 + 2 * c) / 2) * (p - 1/2)²`**, so `p* = 1/2` is the **unique global
minimizer**! -/
@[main_result, folklore]
theorem potential_mfg_congestion_unique {c : ℝ} (hc : -1 / 2 < c) :
    (∀ p : ℝ, congestionEnergy c p - congestionEnergy c (1 / 2) =
      ((1 + 2 * c) / 2) * (p - 1 / 2) ^ 2) ∧
    (∀ p : ℝ, congestionEnergy c (1 / 2) ≤ congestionEnergy c p) ∧
    (∀ p : ℝ, congestionEnergy c p = congestionEnergy c (1 / 2) → p = 1 / 2) := by
  have hid : ∀ p : ℝ, congestionEnergy c p - congestionEnergy c (1 / 2) =
      ((1 + 2 * c) / 2) * (p - 1 / 2) ^ 2 := fun p ↦ by
    unfold congestionEnergy; ring
  have hpos : 0 < (1 + 2 * c) / 2 := by linarith
  refine ⟨hid, fun p ↦ by linarith [hid p, mul_nonneg hpos.le (sq_nonneg (p - 1 / 2))],
    fun p heq ↦ ?_⟩
  have h0 : ((1 + 2 * c) / 2) * (p - 1 / 2) ^ 2 = 0 := by linarith [hid p]
  have hsq : (p - 1 / 2) ^ 2 = 0 := (mul_eq_zero.mp h0).resolve_left hpos.ne'
  linarith [sq_eq_zero_iff.mp hsq]

/-! ### Part 4: Sharp anti-monotone non-uniqueness counterexample (pitchfork bifurcation) -/

/-- Fixed-point equation of the 2-state entropic potential MFG with attractive (anti-monotone)
coupling `c > 0`: `log (p / (1 - p)) = c * (2 * p - 1)`. -/
def IsAntiMonoMFGEq (c p : ℝ) : Prop :=
  0 < p ∧ p < 1 ∧ Real.log (p / (1 - p)) = c * (2 * p - 1)

/-- **Sharp Lasry–Lions counterexample — pitchfork bifurcation with 3 distinct equilibria**:
for the 2-state attractive entropic MFG with **any `c > 2`** (violating monotonicity!),
there exists `p* ∈ (1/2, 1)` such that **`1 - p*`, `1/2`, and `p*` are THREE strictly distinct
equilibria** (`1 - p* < 1/2 < p*`)! -/
@[main_result, folklore]
theorem antimonotone_mfg_three_equilibria {c : ℝ} (hc : 2 < c) :
    IsAntiMonoMFGEq c (1 / 2) ∧
    ∃ pStar : ℝ, 1 / 2 < pStar ∧ pStar < 1 ∧
      IsAntiMonoMFGEq c pStar ∧
      IsAntiMonoMFGEq c (1 - pStar) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
  let g : ℝ → ℝ := fun p ↦ Real.log (p / (1 - p)) - c * (2 * p - 1)
  have hg_cont : ContinuousOn g (Set.Ioo (1 / 2 : ℝ) 1) := by
    intro p hp
    have h1p : 0 < 1 - p := by linarith [hp.2]
    have hp0 : 0 < p := by linarith [hp.1]
    have hdiv : ContinuousAt (fun x : ℝ ↦ x / (1 - x)) p :=
      continuousAt_id.div (continuousAt_const.sub continuousAt_id) h1p.ne'
    have hlog : ContinuousAt (fun x : ℝ ↦ Real.log (x / (1 - x))) p :=
      hdiv.log (div_pos hp0 h1p).ne'
    exact (hlog.sub (continuousAt_const.mul ((continuousAt_const.mul continuousAt_id).sub
      continuousAt_const))).continuousWithinAt
  -- Near `p = 1/2`, derivative of `g` is `4 - 2 c < 0`, so `g(p₁) < 0` for small `ε = p₁ - 1/2`:
  have hneg : ∃ p₁ : ℝ, 1 / 2 < p₁ ∧ p₁ < 1 ∧ g p₁ < 0 := by
    have hd_at : HasDerivAt g (4 - 2 * c) (1 / 2) := by
      have h1p : (1 - (1 / 2 : ℝ)) ≠ 0 := by norm_num
      have hdiv : HasDerivAt (fun x : ℝ ↦ x / (1 - x)) 4 (1 / 2) := by
        have hd := (hasDerivAt_id (1 / 2 : ℝ)).div ((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1) h1p
        exact hd.congr_deriv (by norm_num)
      have hlog : HasDerivAt (fun x : ℝ ↦ Real.log (x / (1 - x))) 4 (1 / 2) := by
        have hd := hdiv.log (by norm_num : (1 / 2 : ℝ) / (1 - 1 / 2) ≠ 0)
        exact hd.congr_deriv (by norm_num)
      have hlin : HasDerivAt (fun x : ℝ ↦ c * (2 * x - 1)) (2 * c) (1 / 2) := by
        have hd := (((hasDerivAt_id (1 / 2 : ℝ)).const_mul 2).sub_const 1).const_mul c
        exact hd.congr_deriv (by ring)
      exact hlog.sub hlin
    have hslope : Filter.Tendsto (fun x : ℝ ↦ (x - 1 / 2)⁻¹ * (g x - g (1 / 2)))
        (nhdsWithin (1 / 2) (Set.Ioi (1 / 2))) (nhds (4 - 2 * c)) :=
      (hasDerivAt_iff_tendsto_slope.mp hd_at).mono_left (nhdsWithin_mono _ fun x hx ↦
        ne_of_gt (Set.mem_Ioi.mp hx))
    have hev1 : ∀ᶠ x in nhdsWithin (1 / 2) (Set.Ioi (1 / 2)),
        (x - 1 / 2)⁻¹ * (g x - g (1 / 2)) < 0 :=
      hslope.eventually (gt_mem_nhds (by linarith))
    have hev2 : ∀ᶠ x in nhdsWithin (1 / 2) (Set.Ioi (1 / 2)), x ∈ Set.Ioo (1 / 2 : ℝ) 1 :=
      Ioo_mem_nhdsGT (by norm_num)
    obtain ⟨p₁, hp₁_neg, hp₁_mem⟩ := (hev1.and hev2).exists
    have hg_half : g (1 / 2) = 0 := by dsimp [g]; norm_num
    rw [hg_half, sub_zero] at hp₁_neg
    have hpos : 0 < p₁ - 1 / 2 := by linarith [hp₁_mem.1]
    have hgp₁ : g p₁ < 0 := by
      by_contra hge; push Not at hge
      have := mul_nonneg (inv_nonneg.mpr hpos.le) hge; linarith
    exact ⟨p₁, hp₁_mem.1, hp₁_mem.2, hgp₁⟩
  -- Near `p = 1⁻`, `log (p / (1 - p)) → +∞` while `c * (2 * p - 1) ≤ c`, so `g(p₂) > 0`:
  obtain ⟨p₁, hp₁_lo, hp₁_hi, hgp₁⟩ := hneg
  set p₂ : ℝ := max p₁ (1 - 1 / (1 + Real.exp (c + 1)))
  have hden_pos : 0 < 1 + Real.exp (c + 1) := by positivity
  have hp₂_ge : p₁ ≤ p₂ := le_max_left _ _
  have hp₂_lt : p₂ < 1 := by
    refine max_lt hp₁_hi ?_
    have : 0 < 1 / (1 + Real.exp (c + 1)) := by positivity
    linarith
  have hgp₂ : 0 < g p₂ := by
    have hfrac : Real.exp (c + 1) ≤ p₂ / (1 - p₂) := by
      have hp₂_lb : 1 - 1 / (1 + Real.exp (c + 1)) ≤ p₂ := le_max_right _ _
      have h1p₂_pos : 0 < 1 - p₂ := by linarith
      have h1p₂_le : 1 - p₂ ≤ 1 / (1 + Real.exp (c + 1)) := by linarith
      rw [le_div_iff₀ h1p₂_pos]
      have hmul : Real.exp (c + 1) * (1 - p₂) ≤ Real.exp (c + 1) / (1 + Real.exp (c + 1)) := by
        calc Real.exp (c + 1) * (1 - p₂)
            ≤ Real.exp (c + 1) * (1 / (1 + Real.exp (c + 1))) :=
              mul_le_mul_of_nonneg_left h1p₂_le (Real.exp_pos _).le
          _ = Real.exp (c + 1) / (1 + Real.exp (c + 1)) := by ring
      have hsub : Real.exp (c + 1) / (1 + Real.exp (c + 1)) =
          1 - 1 / (1 + Real.exp (c + 1)) := by field_simp [hden_pos.ne']; ring
      linarith
    have hlog_ge : c + 1 ≤ Real.log (p₂ / (1 - p₂)) := by
      calc c + 1 = Real.log (Real.exp (c + 1)) := (Real.log_exp _).symm
        _ ≤ Real.log (p₂ / (1 - p₂)) := Real.log_le_log (Real.exp_pos _) hfrac
    dsimp [g]; nlinarith
  have hivt := intermediate_value_Icc hp₂_ge
    (hg_cont.mono fun x hx ↦ ⟨lt_of_lt_of_le hp₁_lo hx.1, lt_of_le_of_lt hx.2 hp₂_lt⟩)
  obtain ⟨pStar, hpS_mem, hgpS⟩ := hivt ⟨hgp₁.le, hgp₂.le⟩
  have hpS_lo : 1 / 2 < pStar := lt_of_lt_of_le hp₁_lo hpS_mem.1
  have hpS_hi : pStar < 1 := lt_of_le_of_lt hpS_mem.2 hp₂_lt
  have heq_pS : Real.log (pStar / (1 - pStar)) = c * (2 * pStar - 1) := sub_eq_zero.mp hgpS
  refine ⟨pStar, hpS_lo, hpS_hi, ⟨by linarith, hpS_hi, heq_pS⟩,
    ⟨by linarith, by linarith, ?_⟩⟩
  have hinv : (1 - pStar) / (1 - (1 - pStar)) = (pStar / (1 - pStar))⁻¹ := by
    rw [show 1 - (1 - pStar) = pStar by ring]
    field_simp [(by linarith : pStar ≠ 0), (by linarith : 1 - pStar ≠ 0)]
  rw [hinv, Real.log_inv, heq_pS]; ring

end OptimizationDynamics.Game.MeanField.PotentialMFG
