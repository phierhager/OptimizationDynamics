/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Normed.Module.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# The Hopf–Lax operator

At a positive time `t`, the Hopf–Lax operator sends initial data `g` to the infimum of
`t * L (t⁻¹ • (x - y)) + g y` over `y`. Convexity of the Lagrangian `L` gives the semigroup
identity. The spatial Lipschitz bound follows by translating the competitor.

## Main results

* `hopfLax_add`: composition of positive-time Hopf–Lax operators.
* `hopfLax_add_of_bddBelow`: composition at nonnegative times for bounded-below data.
* `hopfLax_lipschitzWith`: preservation of a spatial Lipschitz constant.

## References

* [evans2010], §3.3.2(b), Lemmas 1 and 2, pp. 124–126.
-/

@[expose] public section

open Set
open scoped NNReal

namespace OptimizationDynamics

section AddCommGroup

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- The Hopf–Lax operator for the Lagrangian `L` at time `t`, applied to the initial data `g`.
For `t > 0` it takes the real infimum of `t * L (t⁻¹ • (x - y)) + g y` over `y`. At nonpositive
times it returns `g`. The estimates at positive times specify when the costs are bounded below. -/
noncomputable def hopfLax (L : E → ℝ) (t : ℝ) (g : E → ℝ) (x : E) : ℝ :=
  if 0 < t then ⨅ y, t * L (t⁻¹ • (x - y)) + g y else g x

variable {L g : E → ℝ} {s t : ℝ} {x : E}

/-- At time zero the Hopf–Lax operator returns the initial data. -/
@[simp]
theorem hopfLax_zero : hopfLax L 0 g = g := by
  funext x
  simp [hopfLax]

/-- At a positive time `t` the Hopf–Lax value is the infimum over competitors. -/
theorem hopfLax_eq_iInf (ht : 0 < t) :
    hopfLax L t g x = ⨅ y, t * L (t⁻¹ • (x - y)) + g y := by
  simp [hopfLax, ht]

/-- A positive-time Hopf–Lax value is bounded by the cost of each competitor. -/
theorem hopfLax_le (ht : 0 < t) (hfinite : BddBelow (range fun y ↦ t * L (t⁻¹ • (x - y)) + g y))
    (y : E) : hopfLax L t g x ≤ t * L (t⁻¹ • (x - y)) + g y := by
  rw [hopfLax_eq_iInf ht]
  exact ciInf_le hfinite y

private theorem hopfLax_cost_le_add (hL : ConvexOn ℝ univ L) (hs : 0 < s) (ht : 0 < t)
    (x y z : E) : (s + t) * L ((s + t)⁻¹ • (x - z)) ≤
      t * L (t⁻¹ • (x - y)) + s * L (s⁻¹ • (y - z)) := by
  have hst := add_pos hs ht
  have hweights : t / (s + t) + s / (s + t) = 1 := by
    rw [← add_div, add_comm t s, div_self hst.ne']
  have ht_cancel : t / (s + t) * t⁻¹ = (s + t)⁻¹ := by field_simp
  have hs_cancel : s / (s + t) * s⁻¹ = (s + t)⁻¹ := by field_simp
  have hdisplacement :
      (t / (s + t)) • (t⁻¹ • (x - y)) + (s / (s + t)) • (s⁻¹ • (y - z)) =
        (s + t)⁻¹ • (x - z) := by
    rw [smul_smul, smul_smul, ht_cancel, hs_cancel, ← smul_add, sub_add_sub_cancel]
  have hconv := hL.2 (mem_univ (t⁻¹ • (x - y))) (mem_univ (s⁻¹ • (y - z)))
    (div_nonneg ht.le hst.le) (div_nonneg hs.le hst.le) hweights
  rw [hdisplacement, smul_eq_mul, smul_eq_mul] at hconv
  calc
    _ ≤ (s + t) * (t / (s + t) * L (t⁻¹ • (x - y)) + s / (s + t) * L (s⁻¹ • (y - z))) :=
      mul_le_mul_of_nonneg_left hconv hst.le
    _ = _ := by field_simp

/-- **The Hopf–Lax semigroup identity.** At positive times `s` and `t`, applying the operators
for `s` and `t` successively gives the value at `s + t` for a convex Lagrangian.
This differs from [evans2010], §3.3.2(b), Lemma 1, by using real infima in a real module with
explicit lower bounds on the objectives. The proof uses convexity and interpolation along a
segment. -/
@[main_result, cite evans2010 "§3.3.2(b), Lemma 1, pp. 124–125" (relation := adapted)]
theorem hopfLax_add (hL : ConvexOn ℝ univ L) (hs : 0 < s) (ht : 0 < t)
    (hfirst : ∀ y, BddBelow (range fun z ↦ s * L (s⁻¹ • (y - z)) + g z))
    (hcombined : BddBelow (range fun z ↦ (s + t) * L ((s + t)⁻¹ • (x - z)) + g z)) :
    hopfLax L (s + t) g x = hopfLax L t (hopfLax L s g) x := by
  have hst := add_pos hs ht
  have hpoint (y : E) :
      hopfLax L (s + t) g x ≤ t * L (t⁻¹ • (x - y)) + hopfLax L s g y := by
    rw [hopfLax_eq_iInf hs]
    apply le_add_ciInf
    intro z
    calc
      _ ≤ (s + t) * L ((s + t)⁻¹ • (x - z)) + g z := hopfLax_le hst hcombined z
      _ ≤ _ := by linarith [hopfLax_cost_le_add hL hs ht x y z]
  refine le_antisymm ?_ ?_
  · rw [hopfLax_eq_iInf ht]
    exact le_ciInf hpoint
  · have hsecond : BddBelow (range fun y ↦ t * L (t⁻¹ • (x - y)) + hopfLax L s g y) :=
      ⟨_, by rintro _ ⟨y, rfl⟩; exact hpoint y⟩
    rw [hopfLax_eq_iInf hst]
    apply le_ciInf
    intro z
    let v := (s + t)⁻¹ • (x - z)
    let y := z + s • v
    have htotal : (s + t) • v = x - z := by simp [v, smul_smul, hst.ne']
    have hfirst_leg : s⁻¹ • (y - z) = v := by simp [y, smul_smul, hs.ne']
    have hsecond_leg : t⁻¹ • (x - y) = v := by
      have h : x - y = t • v := by
        change x - (z + s • v) = t • v
        rw [sub_add_eq_sub_sub, ← htotal, add_smul, add_sub_cancel_left]
      simp [h, smul_smul, ht.ne']
    calc
      _ ≤ t * L (t⁻¹ • (x - y)) + hopfLax L s g y := hopfLax_le ht hsecond y
      _ ≤ t * L (t⁻¹ • (x - y)) + (s * L (s⁻¹ • (y - z)) + g z) :=
        add_le_add le_rfl (hopfLax_le hs (hfirst y) z)
      _ = _ := by
        rw [hfirst_leg, hsecond_leg, add_mul]
        change _ = (s * L v + t * L v) + g z
        ring

private theorem bddBelow_hopfLax_cost (hL : BddBelow (range L)) (hg : BddBelow (range g))
    (ht : 0 ≤ t) (x : E) : BddBelow (range fun y ↦ t * L (t⁻¹ • (x - y)) + g y) := by
  obtain ⟨lowerL, h_lowerL⟩ := hL
  obtain ⟨lowerG, h_lowerG⟩ := hg
  refine ⟨t * lowerL + lowerG, ?_⟩
  rintro _ ⟨y, rfl⟩
  exact add_le_add (mul_le_mul_of_nonneg_left (h_lowerL (mem_range_self _)) ht)
    (h_lowerG (mem_range_self y))

/-- For a convex bounded-below Lagrangian and bounded-below initial data, the Hopf–Lax
operators compose by adding their nonnegative times. -/
theorem hopfLax_add_of_bddBelow (hL : ConvexOn ℝ univ L) (hLb : BddBelow (range L))
    (hgb : BddBelow (range g)) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    hopfLax L (s + t) g = hopfLax L t (hopfLax L s g) := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rcases ht.eq_or_lt with rfl | ht
  · simp
  funext x
  exact hopfLax_add hL hs ht (bddBelow_hopfLax_cost hLb hgb hs.le)
    (bddBelow_hopfLax_cost hLb hgb (add_nonneg hs.le ht.le) x)

end AddCommGroup

section NormedSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **The spatial Lipschitz estimate.** At any positive time, the Hopf–Lax operator preserves
the Lipschitz constant of `g` if each objective in the infimum is bounded below.
This differs from the estimate (28) of [evans2010], §3.3.2(b), Lemma 2, by using real infima on an
arbitrary real normed space. Translating a competitor preserves its displacement. -/
@[main_result, cite evans2010 "§3.3.2(b), Lemma 2, (28), p. 126" (relation := adapted)]
theorem hopfLax_lipschitzWith {L g : E → ℝ} {K : ℝ≥0} {t : ℝ} (ht : 0 < t)
    (hg : LipschitzWith K g)
    (hfinite : ∀ x, BddBelow (range fun y ↦ t * L (t⁻¹ • (x - y)) + g y)) :
    LipschitzWith K (hopfLax L t g) := by
  have hshift (x y : E) : hopfLax L t g x ≤ hopfLax L t g y + K * dist x y := by
    rw [hopfLax_eq_iInf (x := y) ht]
    apply le_ciInf_add
    intro z
    have hcost : x - (x - y + z) = y - z := by abel
    have hd : dist (x - y + z) z = dist x y := by simp [dist_eq_norm]
    have h := hg.dist_le_mul (x - y + z) z
    rw [hd, Real.dist_eq] at h
    have hle := hopfLax_le ht (hfinite x) (x - y + z)
    rw [hcost] at hle
    linarith [le_abs_self (g (x - y + z) - g z)]
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, abs_le]
  have h := hshift y x
  rw [dist_comm y x] at h
  constructor <;> linarith [hshift x y]

end NormedSpace

end OptimizationDynamics
