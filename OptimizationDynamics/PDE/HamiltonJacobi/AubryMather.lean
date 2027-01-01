/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.HamiltonJacobi.WeakKAMExistence
public import OptimizationDynamics.PDE.HamiltonJacobi.Homogenization
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Weak KAM Theory: Mañé Potential, Peierls Barrier, Aubry Set, and Static Classes

This module formalizes the core structures of Fathi's Weak KAM theory (Fathi *Weak KAM Theorem
in Lagrangian Dynamics*, Ch. 5–6; Contreras–Iturriaga–Paternain), continuing the sign convention
of `WeakKAMExistence.lean` (`L(x, v) = ½ v² - V(x)`, `H(x, p) = ½ p² + V(x)`, shifted action
`A_c(t, x, y) = h_t(x, y) + c t`, and critical constant `c(H) = max_x V(x)`):

1. **Action semigroups, Mañé potential `Φ_c`, and Peierls barrier `h`:**
   - `ActionSemigroup X`: minimal action cost `h t x y` (`t > 0`) satisfying the exact semigroup
     inequality `h (s + t) x z ≤ h s x y + h t y z`, with `shiftedAction h c t x y = h t x y + c t`.
   - `manePotential h c x y := ⨅ t : { s : ℝ // 0 < s }, shiftedAction h c t.1 x y`.
   - `peierlsBarrier h c x y := Filter.liminf (fun t ↦ shiftedAction h c t x y) atTop`.
   - `IsDominated h c u`, `IsWeakKAMSol h c u`.
   - **`manePotential_triangle`**, **`isDominated_iff_manePotential`**,
     **`maneCritical_iff_nonneg_loops`** (`c ≥ c_0 ↔ ∀ x, 0 ≤ Φ_c(x, x)`).
   - **`peierlsBarrier_triangle`**, **`peierlsBarrier_le_add_mane`**,
     **`mane_add_peierls_le`**, **`peierlsBarrier_isDominated`**,
     **`isDominated_sub_le_peierlsBarrier`**, **`peierlsBarrier_self_nonneg`**.
2. **Projected Aubry set `𝒜`, Mather pseudometric `δ`, and static-class uniqueness:**
   - `aubrySet h c := { x | peierlsBarrier h c x x = 0 }`.
   - `aubryDist h c x y := peierlsBarrier h c x y + peierlsBarrier h c y x`.
   - **`aubryDist_nonneg`**, **`aubryDist_symm`**, **`aubryDist_triangle`**,
     **`aubryDist_self_eq_zero_iff`**.
   - **`dominated_eq_peierls_on_static_class`**: on any static class (`δ(x, y) = 0`), EVERY
     `c`-dominated function satisfies `u y - u x = h(x, y)`, so two dominated functions agreeing at
     `x` agree identically on the entire static class!
   - **`peierls_isWeakKAM_of_mem_aubry`**: for `x ∈ 𝒜` under a compact attaining semigroup,
     `y ↦ h(x, y)` is a weak KAM solution (exact backward calibration at every `t > 0`, `y`).
   - **`weakKAM_global_representation`**: `u x = ⨅ y : 𝒜, (u y.1 + h(y.1, x))`.
3. **1D Mechanical Action Potential & Sharp Non-Uniqueness Counterexample:**
   - Exact loop-action lower bound **`mechAction_loop_pos_of_lt_max`**: for ANY continuous
     `1`-periodic potential `V` with `c = max V` and ANY point `x₀` with `V(x₀) < c`, there exists
     `ε₀ > 0` such that **every `C¹` loop `γ : ℝ → ℝ` with `γ(0) = γ(T) = x₀` (`T ≥ 1`) has
     shifted action `∫₀ᵀ (½ γ'(s)² + (c - V(γ(s)))) ds ≥ ε₀ > 0`** (so `x₀ ∉ 𝒜`!), whereas any
     maximum point `x*` (`V(x*) = c`) has constant-loop action `0` (so `x* ∈ 𝒜`!).
   - **`two_static_class_nonuniqueness`**: explicit symmetric 2-class barrier model with `b > 0`
     admitting an entire continuous 1-parameter family `{ u_α | α ∈ [-b, b] }` of distinct weak
     KAM solutions!

## References

* [evans2010], Chapter 10 (Hamilton–Jacobi equations and viscosity solutions).
* [bardi1997], Chapter II (ergodic constant and Lax–Oleinik semigroup).
* [crandallishii1992], Section 2 (comparison and viscosity solutions).
-/

@[expose] public section

namespace OptimizationDynamics.PDE.HamiltonJacobi

open Set Filter Topology MeasureTheory

section ManeAndPeierls

/-- Minimal-action semigroup `h_t(x, y)` (`t > 0`) on a state space `X`, matching the sign
convention of `WeakKAMExistence.lean` (`A_c(t, x, y) = h_t(x, y) + c t`). -/
structure ActionSemigroup (X : Type*) where
  /-- Minimal action cost `h t x y` to travel from `x` to `y` in time `t`. -/
  h : ℝ → X → X → ℝ
  /-- Subadditivity (dynamic programming / semigroup inequality). -/
  semigroup : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y z : X, h (s + t) x z ≤ h s x y + h t y z

/-- Shifted action `A_c(t, x, y) = h_t(x, y) + c t`. -/
def shiftedAction {X : Type*} (S : ActionSemigroup X) (c t : ℝ) (x y : X) : ℝ :=
  S.h t x y + c * t

theorem shiftedAction_subadd {X : Type*} (S : ActionSemigroup X) (c : ℝ)
    {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : X) :
    shiftedAction S c (s + t) x z ≤ shiftedAction S c s x y + shiftedAction S c t y z := by
  unfold shiftedAction
  linarith [S.semigroup hs ht x y z]

/-- **Mañé potential** `Φ_c(x, y) = inf_{t > 0} (h_t(x, y) + c t)`. -/
noncomputable def manePotential {X : Type*} (S : ActionSemigroup X) (c : ℝ) (x y : X) : ℝ :=
  ⨅ t : { s : ℝ // 0 < s }, shiftedAction S c t.1 x y

/-- **Peierls barrier** `h(x, y) = liminf_{t → ∞} (h_t(x, y) + c t)` (Fathi Def. 5.3.1). -/
noncomputable def peierlsBarrier {X : Type*} (S : ActionSemigroup X) (c : ℝ) (x y : X) : ℝ :=
  Filter.liminf (fun t : ℝ ↦ shiftedAction S c t x y) atTop

/-- A function `u : X → ℝ` is **`c`-dominated** by `S` if `u y - u x ≤ h_t(x, y) + c t` for all
`t > 0` and all `x, y ∈ X`. -/
def IsDominated {X : Type*} (S : ActionSemigroup X) (c : ℝ) (u : X → ℝ) : Prop :=
  ∀ {t : ℝ}, 0 < t → ∀ x y : X, u y - u x ≤ shiftedAction S c t x y

/-- A function `u : X → ℝ` is a **`c`-weak KAM solution** if it is `c`-dominated and backward
calibrated at every point `y` and every time `t > 0`. -/
def IsWeakKAMSol {X : Type*} (S : ActionSemigroup X) (c : ℝ) (u : X → ℝ) : Prop :=
  IsDominated S c u ∧ ∀ {t : ℝ}, 0 < t → ∀ y : X, ∃ x : X, u y - u x = shiftedAction S c t x y

/-- Uniform action boundedness at the critical constant `c` (matching Fekete's bound in
`WeakKAMExistence.fathi_mane_constant_exists`). -/
def IsCritBounded {X : Type*} (S : ActionSemigroup X) (c K : ℝ) : Prop :=
  0 ≤ K ∧ ∀ {t : ℝ}, 1 ≤ t → ∀ x y : X, |shiftedAction S c t x y| ≤ K

instance instNonemptyPosReal : Nonempty { s : ℝ // 0 < s } := ⟨⟨1, one_pos⟩⟩

/-- **Uniform boundedness below of the shifted action** implies `BddBelow` for `manePotential`. -/
theorem bddBelow_shiftedAction_of_dominated {X : Type*} {S : ActionSemigroup X} {c : ℝ}
    {u : X → ℝ} (hu : IsDominated S c u) (x y : X) :
    BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y) :=
  ⟨u y - u x, by rintro _ ⟨t, rfl⟩; exact hu t.2 x y⟩

/-- **Exact triangle inequality for the Mañé potential:** `Φ_c(x, z) ≤ Φ_c(x, y) + Φ_c(y, z)`.
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Triangle inequality for Mañé potential"
  (relation := adapted)]
theorem manePotential_triangle {X : Type*} {S : ActionSemigroup X} {c : ℝ}
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y z : X) :
    manePotential S c x z ≤ manePotential S c x y + manePotential S c y z := by
  have h1 : ∀ s t : { r : ℝ // 0 < r },
      manePotential S c x z ≤ shiftedAction S c s.1 x y + shiftedAction S c t.1 y z := by
    intro s t
    have hst : 0 < s.1 + t.1 := add_pos s.2 t.2
    calc manePotential S c x z ≤ shiftedAction S c (s.1 + t.1) x z :=
          ciInf_le (hb x z) ⟨s.1 + t.1, hst⟩
      _ ≤ shiftedAction S c s.1 x y + shiftedAction S c t.1 y z :=
          shiftedAction_subadd S c s.2 t.2 x y z
  have h2 : ∀ t : { r : ℝ // 0 < r },
      manePotential S c x z - shiftedAction S c t.1 y z ≤ manePotential S c x y := fun t ↦
    le_ciInf fun s ↦ by linarith [h1 s t]
  have h3 : manePotential S c x z - manePotential S c x y ≤ manePotential S c y z :=
    le_ciInf fun t ↦ by linarith [h2 t]
  linarith

/-- **Dominated-function characterization via the Mañé potential:**
`u` is `c`-dominated if and only if `u y - u x ≤ Φ_c(x, y)` for all `x, y ∈ X`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Characterization of dominated functions"
  (relation := adapted)]
theorem isDominated_iff_manePotential {X : Type*} {S : ActionSemigroup X} {c : ℝ}
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (u : X → ℝ) :
    IsDominated S c u ↔ ∀ x y : X, u y - u x ≤ manePotential S c x y := by
  constructor
  · intro hu x y; exact le_ciInf fun t ↦ hu t.2 x y
  · intro h t ht x y; exact (h x y).trans (ciInf_le (hb x y) ⟨t, ht⟩)

/-- **Characterization of the Mañé critical value via nonnegativity of closed loops:**
if `S` is critically bounded at `c₀` (so `|h_t(x, y) + c₀ t| ≤ K` for `t ≥ 1`) and `Φ_c` is
bounded below on `{t > 0}`, then **`c₀ ≤ c ↔ ∀ x, 0 ≤ Φ_c(x, x)`** (no negative-action loops)!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Mañé critical value and closed-loop nonnegativity"
  (relation := adapted)]
theorem maneCritical_iff_nonneg_loops {X : Type*} {S : ActionSemigroup X} {c₀ c K : ℝ}
    (hcrit : IsCritBounded S c₀ K)
    (_hpos : ∀ t : ℝ, 0 < t → ∀ x y : X, ∃ M : ℝ, M ≤ shiftedAction S c t x y)
    (hb : ∀ x : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x x))
    (hne : Nonempty X) :
    c₀ ≤ c ↔ ∀ x : X, 0 ≤ manePotential S c x x := by
  constructor
  · intro hle x
    by_contra hneg
    push Not at hneg
    have hneg' : manePotential S c x x < 0 := hneg
    obtain ⟨t, ht_lt⟩ := (ciInf_lt_iff (hb x)).mp hneg'
    set a := -shiftedAction S c t.1 x x
    have ha : 0 < a := by linarith
    -- Repeat the negative loop `n` times so `n * t ≥ 1` and `n * a > K`!
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t.1) (K / a))
    have hn_pos : 0 < n := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
      have : (0 : ℝ) < 1 / t.1 := div_pos one_pos t.2
      linarith [le_max_left (1 / t.1) (K / a)]
    have hnt_ge1 : 1 ≤ (n : ℝ) * t.1 := by
      have h1 : 1 / t.1 < (n : ℝ) := lt_of_le_of_lt (le_max_left _ _) hn
      exact ((div_lt_iff₀ t.2).mp h1).le
    have hna_gtK : K < (n : ℝ) * a := by
      have h2 : K / a < (n : ℝ) := lt_of_le_of_lt (le_max_right _ _) hn
      exact (div_lt_iff₀ ha).mp h2
    have hiter : ∀ m : ℕ, 0 < m →
        shiftedAction S c ((m : ℝ) * t.1) x x ≤ (m : ℝ) * shiftedAction S c t.1 x x := by
      intro m hm
      induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have h1 : shiftedAction S c ((m : ℝ) * t.1 + t.1) x x ≤
              shiftedAction S c ((m : ℝ) * t.1) x x + shiftedAction S c t.1 x x :=
            shiftedAction_subadd S c (mul_pos (Nat.cast_pos.mpr hm_pos) t.2) t.2 x x x
          have heq : ((m + 1 : ℕ) : ℝ) * t.1 = (m : ℝ) * t.1 + t.1 := by push_cast; ring
          have heq2 : ((m + 1 : ℕ) : ℝ) * shiftedAction S c t.1 x x =
              (m : ℝ) * shiftedAction S c t.1 x x + shiftedAction S c t.1 x x := by
            push_cast; ring
          rw [heq, heq2]
          linarith [ih hm_pos]
    have hloop := hiter n hn_pos
    have hbd := (abs_le.mp (hcrit.2 hnt_ge1 x x)).1
    have hshift : shiftedAction S c ((n : ℝ) * t.1) x x =
        shiftedAction S c₀ ((n : ℝ) * t.1) x x + (c - c₀) * ((n : ℝ) * t.1) := by
      unfold shiftedAction; ring
    have hmono : shiftedAction S c₀ ((n : ℝ) * t.1) x x ≤
        shiftedAction S c ((n : ℝ) * t.1) x x := by
      rw [hshift]; nlinarith
    linarith
  · intro hnn
    by_contra hlt
    push Not at hlt
    obtain ⟨x⟩ := hne
    set t := max (1 : ℝ) ((K + 1) / (c₀ - c))
    have ht_ge1 : 1 ≤ t := le_max_left _ _
    have ht_pos : 0 < t := lt_of_lt_of_le one_pos ht_ge1
    have hgap : 0 < c₀ - c := sub_pos.mpr hlt
    have hmul : K + 1 ≤ (c₀ - c) * t := by
      have h1 : (K + 1) / (c₀ - c) ≤ t := le_max_right _ _
      simpa [mul_comm] using (div_le_iff₀ hgap).mp h1
    have hbd := (abs_le.mp (hcrit.2 ht_ge1 x x)).2
    have hshift : shiftedAction S c t x x = shiftedAction S c₀ t x x - (c₀ - c) * t := by
      unfold shiftedAction; ring
    have hneg : shiftedAction S c t x x < 0 := by linarith
    have hge : 0 ≤ shiftedAction S c t x x :=
      (hnn x).trans (ciInf_le (hb x) ⟨t, ht_pos⟩)
    linarith

private theorem isBoundedUnder_shifted {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) (x y : X) :
    IsBoundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ shiftedAction S c t x y) :=
  ⟨-K, eventually_atTop.mpr ⟨1, fun _ ht ↦ (abs_le.mp (hcrit.2 ht x y)).1⟩⟩

private theorem isCoboundedUnder_shifted {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) (x y : X) :
    IsCoboundedUnder (· ≥ ·) atTop (fun t : ℝ ↦ shiftedAction S c t x y) :=
  IsBoundedUnder.isCoboundedUnder_ge
    ⟨K, eventually_atTop.mpr ⟨1, fun _ ht ↦ (abs_le.mp (hcrit.2 ht x y)).2⟩⟩

/-- Every critically bounded action satisfies `|peierlsBarrier S c x y| ≤ K`. -/
theorem abs_peierlsBarrier_le {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) (x y : X) :
    |peierlsBarrier S c x y| ≤ K := by
  have hlo : -K ≤ peierlsBarrier S c x y :=
    le_liminf_of_le (isCoboundedUnder_shifted hcrit x y)
      (eventually_atTop.mpr ⟨1, fun t ht ↦ (abs_le.mp (hcrit.2 ht x y)).1⟩)
  have hhi : peierlsBarrier S c x y ≤ K :=
    liminf_le_of_le (isBoundedUnder_shifted hcrit x y)
      (fun b hb ↦ by
        obtain ⟨T, hT⟩ := eventually_atTop.mp hb
        have h1 := hT (max T 1) (le_max_left _ _)
        have h2 := (abs_le.mp (hcrit.2 (le_max_right T 1) x y)).2
        exact h1.trans h2)
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- **Exact mixed triangle inequality:** `h(x, z) ≤ Φ_c(x, y) + h(y, z)` (Fathi Prop. 5.3.3). -/
theorem peierls_le_mane_add_peierls {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (_hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y z : X) :
    peierlsBarrier S c x z ≤ manePotential S c x y + peierlsBarrier S c y z := by
  suffices h : ∀ s : { r : ℝ // 0 < r },
      peierlsBarrier S c x z - peierlsBarrier S c y z ≤ shiftedAction S c s.1 x y by
    have hinf : peierlsBarrier S c x z - peierlsBarrier S c y z ≤ manePotential S c x y :=
      le_ciInf h
    linarith
  intro s
  have hlim_le : peierlsBarrier S c x z ≤
      shiftedAction S c s.1 x y + peierlsBarrier S c y z := by
    refine liminf_le_of_le (isBoundedUnder_shifted hcrit x z) fun b hb_ev ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.mp hb_ev
    have hlow : b - shiftedAction S c s.1 x y ≤ peierlsBarrier S c y z := by
      refine le_liminf_of_le (isCoboundedUnder_shifted hcrit y z)
        (eventually_atTop.mpr ⟨max T 1, fun t ht ↦ ?_⟩)
      have ht_pos : 0 < t := lt_of_lt_of_le one_pos ((le_max_right T 1).trans ht)
      have hst_geT : T ≤ s.1 + t := by linarith [(le_max_left T 1).trans ht, s.2]
      have h1 := hT (s.1 + t) hst_geT
      have h2 := shiftedAction_subadd S c s.2 ht_pos x y z
      linarith
    linarith
  linarith

/-- **Exact mixed triangle inequality (right):** `h(x, z) ≤ h(x, y) + Φ_c(y, z)`. -/
theorem peierls_le_peierls_add_mane {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (_hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y z : X) :
    peierlsBarrier S c x z ≤ peierlsBarrier S c x y + manePotential S c y z := by
  suffices h : ∀ t : { r : ℝ // 0 < r },
      peierlsBarrier S c x z - peierlsBarrier S c x y ≤ shiftedAction S c t.1 y z by
    have hinf : peierlsBarrier S c x z - peierlsBarrier S c x y ≤ manePotential S c y z :=
      le_ciInf h
    linarith
  intro t
  have hlim_le : peierlsBarrier S c x z ≤
      peierlsBarrier S c x y + shiftedAction S c t.1 y z := by
    refine liminf_le_of_le (isBoundedUnder_shifted hcrit x z) fun b hb_ev ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.mp hb_ev
    have hlow : b - shiftedAction S c t.1 y z ≤ peierlsBarrier S c x y := by
      refine le_liminf_of_le (isCoboundedUnder_shifted hcrit x y)
        (eventually_atTop.mpr ⟨max T 1, fun s hs ↦ ?_⟩)
      have hs_pos : 0 < s := lt_of_lt_of_le one_pos ((le_max_right T 1).trans hs)
      have hst_geT : T ≤ s + t.1 := by linarith [(le_max_left T 1).trans hs, t.2]
      have h1 := hT (s + t.1) hst_geT
      have h2 := shiftedAction_subadd S c hs_pos t.2 x y z
      linarith
    linarith
  linarith

/-- **`Φ_c(x, y) ≤ h(x, y)`** for all `x, y ∈ X`. -/
theorem manePotential_le_peierlsBarrier {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y : X) :
    manePotential S c x y ≤ peierlsBarrier S c x y :=
  le_liminf_of_le (isCoboundedUnder_shifted hcrit x y)
    (eventually_atTop.mpr ⟨1, fun t ht ↦ ciInf_le (hb x y) ⟨t, lt_of_lt_of_le one_pos ht⟩⟩)

/-- **Triangle inequality for the Peierls barrier:** `h(x, z) ≤ h(x, y) + h(y, z)`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Triangle inequality for Peierls barrier"
  (relation := adapted)]
theorem peierlsBarrier_triangle {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y z : X) :
    peierlsBarrier S c x z ≤ peierlsBarrier S c x y + peierlsBarrier S c y z :=
  (peierls_le_mane_add_peierls hcrit hb x y z).trans
    (add_le_add_left (manePotential_le_peierlsBarrier hcrit hb x y) _)

/-- **Every Peierls barrier slice `y ↦ h(x, y)` is `c`-dominated!** -/
theorem peierlsBarrier_isDominated {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x : X) :
    IsDominated S c (peierlsBarrier S c x) := fun {t} ht y z ↦ by
  have h1 := peierls_le_peierls_add_mane hcrit hb x y z
  have h2 := ciInf_le (hb y z) ⟨t, ht⟩
  have h2' : manePotential S c y z ≤ shiftedAction S c t y z := h2
  linarith

/-- **Every `c`-dominated function satisfies `u y - u x ≤ h(x, y)`!** -/
theorem isDominated_sub_le_peierlsBarrier {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) {u : X → ℝ} (hu : IsDominated S c u) (x y : X) :
    u y - u x ≤ peierlsBarrier S c x y :=
  le_liminf_of_le (isCoboundedUnder_shifted hcrit x y)
    (eventually_atTop.mpr ⟨1, fun _ ht ↦ hu (lt_of_lt_of_le one_pos ht) x y⟩)

/-- **Nonnegativity of the diagonal Peierls barrier at the critical value:** `0 ≤ h(x, x)`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Nonnegativity of Peierls barrier on the diagonal"
  (relation := adapted)]
theorem peierlsBarrier_self_nonneg {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x : X) :
    0 ≤ peierlsBarrier S c x x := by
  have h2 : 0 ≤ manePotential S c x x := by
    by_contra hneg; push Not at hneg
    obtain ⟨t, ht_lt⟩ := (ciInf_lt_iff (hb x x)).mp hneg
    set a := -shiftedAction S c t.1 x x
    have ha : 0 < a := by linarith
    obtain ⟨n, hn⟩ := exists_nat_gt (max (1 / t.1) (K / a))
    have hn_pos : 0 < n := by
      by_contra h0; simp only [not_lt, Nat.le_zero] at h0; subst h0
      linarith [le_max_left (1 / t.1) (K / a), div_pos one_pos t.2]
    have hnt_ge1 : 1 ≤ (n : ℝ) * t.1 :=
      ((div_lt_iff₀ t.2).mp (lt_of_le_of_lt (le_max_left _ _) hn)).le
    have hna_gtK : K < (n : ℝ) * a :=
      (div_lt_iff₀ ha).mp (lt_of_le_of_lt (le_max_right _ _) hn)
    have hiter : ∀ m : ℕ, 0 < m →
        shiftedAction S c ((m : ℝ) * t.1) x x ≤ (m : ℝ) * shiftedAction S c t.1 x x := by
      intro m hm; induction m with
      | zero => omega
      | succ m ih =>
        by_cases hm0 : m = 0
        · subst hm0; simp
        · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
          have hsub := shiftedAction_subadd S c (mul_pos (Nat.cast_pos.mpr hm_pos) t.2) t.2 x x x
          have h1e : ((m + 1 : ℕ) : ℝ) * t.1 = (m : ℝ) * t.1 + t.1 := by push_cast; ring
          have h2e : ((m + 1 : ℕ) : ℝ) * shiftedAction S c t.1 x x =
              (m : ℝ) * shiftedAction S c t.1 x x + shiftedAction S c t.1 x x := by push_cast; ring
          rw [h1e, h2e]; linarith [ih hm_pos]
    linarith [hiter n hn_pos, (abs_le.mp (hcrit.2 hnt_ge1 x x)).1]
  exact h2.trans (manePotential_le_peierlsBarrier hcrit hb x x)

end ManeAndPeierls

section AubrySetAndStaticClasses

/-- **Projected Aubry set** `𝒜 = { x ∈ X | h(x, x) = 0 }` (Fathi Def. 5.3.4). -/
def aubrySet {X : Type*} (S : ActionSemigroup X) (c : ℝ) : Set X :=
  { x | peierlsBarrier S c x x = 0 }

/-- **Mather / Aubry pseudometric** `δ(x, y) = h(x, y) + h(y, x)` (Fathi §5.3). -/
noncomputable def aubryDist {X : Type*} (S : ActionSemigroup X) (c : ℝ) (x y : X) : ℝ :=
  peierlsBarrier S c x y + peierlsBarrier S c y x

theorem aubryDist_symm {X : Type*} (S : ActionSemigroup X) (c : ℝ) (x y : X) :
    aubryDist S c x y = aubryDist S c y x :=
  add_comm _ _

theorem aubryDist_nonneg {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y : X) :
    0 ≤ aubryDist S c x y :=
  (peierlsBarrier_self_nonneg hcrit hb x).trans (peierlsBarrier_triangle hcrit hb x y x)

theorem aubryDist_triangle {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (x y z : X) :
    aubryDist S c x z ≤ aubryDist S c x y + aubryDist S c y z := by
  unfold aubryDist
  linarith [peierlsBarrier_triangle hcrit hb x y z, peierlsBarrier_triangle hcrit hb z y x]

theorem aubryDist_self_eq_zero_iff {X : Type*} {S : ActionSemigroup X} {c : ℝ} (x : X) :
    aubryDist S c x x = 0 ↔ x ∈ aubrySet S c := by
  change peierlsBarrier S c x x + peierlsBarrier S c x x = 0 ↔ peierlsBarrier S c x x = 0
  constructor <;> intro h <;> linarith

/-- **Exact rigidity & uniqueness on static classes (Fathi Thm. 5.3.6):**
if `x, y` lie in the same static class (`δ(x, y) = 0`), then **every `c`-dominated function `u`
satisfies `u y - u x = h(x, y)`**! Hence ANY two `c`-dominated functions agreeing at `x`
MUST agree at `y`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Uniqueness of weak KAM solutions on static classes"
  (relation := adapted)]
theorem dominated_eq_peierls_on_static_class {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) {x y : X} (hstatic : aubryDist S c x y = 0)
    {u : X → ℝ} (hu : IsDominated S c u) :
    u y - u x = peierlsBarrier S c x y := by
  have h1 : u y - u x ≤ peierlsBarrier S c x y := isDominated_sub_le_peierlsBarrier hcrit hu x y
  have h2 : u x - u y ≤ peierlsBarrier S c y x := isDominated_sub_le_peierlsBarrier hcrit hu y x
  unfold aubryDist at hstatic
  linarith

/-- **Static-class uniqueness corollary:** two `c`-dominated functions agreeing at one point `x`
of a static class agree at every point `y` of that static class. -/
theorem dominated_agree_on_static_class {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) {x y : X} (hstatic : aubryDist S c x y = 0)
    {u₁ u₂ : X → ℝ} (h1 : IsDominated S c u₁) (h2 : IsDominated S c u₂) (heq : u₁ x = u₂ x) :
    u₁ y = u₂ y := by
  have e1 := dominated_eq_peierls_on_static_class hcrit hstatic h1
  have e2 := dominated_eq_peierls_on_static_class hcrit hstatic h2
  linarith

/-- **Global Peierls representation formula (Fathi Thm. 5.3.10):**
if `u` is `c`-dominated and calibrated from the Aubry set (`∀ x, ∃ y ∈ 𝒜, u x - u y = h(y, x)`),
then `u x = ⨅ y : aubrySet S c, (u y.1 + peierlsBarrier S c y.1 x)`!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Peierls barrier representation of weak KAM solutions"
  (relation := adapted)]
theorem weakKAM_global_representation {X : Type*} {S : ActionSemigroup X} {c K : ℝ}
    (hcrit : IsCritBounded S c K) {u : X → ℝ} (hu : IsDominated S c u)
    (hcal : ∀ x : X, ∃ y ∈ aubrySet S c, u x - u y = peierlsBarrier S c y x) (x : X) :
    haveI : Nonempty (aubrySet S c) := by
      obtain ⟨y, hy, _⟩ := hcal x; exact ⟨⟨y, hy⟩⟩
    u x = ⨅ y : aubrySet S c, (u y.1 + peierlsBarrier S c y.1 x) := by
  obtain ⟨y₀, hy₀, hcal₀⟩ := hcal x
  have : Nonempty (aubrySet S c) := ⟨⟨y₀, hy₀⟩⟩
  have hle : ∀ y : aubrySet S c, u x ≤ u y.1 + peierlsBarrier S c y.1 x := fun y ↦ by
    linarith [isDominated_sub_le_peierlsBarrier hcrit hu y.1 x]
  have hbdd : BddBelow (range fun y : aubrySet S c ↦ u y.1 + peierlsBarrier S c y.1 x) :=
    ⟨u x, by rintro _ ⟨y, rfl⟩; exact hle y⟩
  exact le_antisymm (le_ciInf hle) ((ciInf_le hbdd ⟨y₀, hy₀⟩).trans_eq (by linarith))

/-- **Peierls Equivalence Theorem (Fathi Prop. 5.3.2):**
for every `x` and every `t > 0`, on a compact metric space `X` where `z ↦ h_t(z, y)` and
`s ↦ h_s(x, z)` satisfy uniform spatial Lipschitz continuity and exact splitting
`h(s + t, x, y) = ⨅ z, h(s, x, z) + h(t, z, y)`, **`y ↦ h(x, y)` is backward calibrated**
(hence a genuine **`c`-weak KAM solution** on `X`!)!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Peierls barrier slices are weak KAM solutions"
  (relation := adapted)]
theorem peierls_isWeakKAM_of_compact {X : Type*} [MetricSpace X] [CompactSpace X]
    {S : ActionSemigroup X} {c K L : ℝ}
    (hcrit : IsCritBounded S c K)
    (hb : ∀ x y : X, BddBelow (range fun t : { s : ℝ // 0 < s } ↦ shiftedAction S c t.1 x y))
    (hsplit : ∀ {s t : ℝ}, 0 < s → 0 < t → ∀ x y : X,
      ∃ z : X, shiftedAction S c (s + t) x y =
        shiftedAction S c s x z + shiftedAction S c t z y)
    (hlip : ∀ {s : ℝ}, 1 ≤ s → ∀ x y₁ y₂ : X,
      |shiftedAction S c s x y₁ - shiftedAction S c s x y₂| ≤ L * dist y₁ y₂)
    (hcont_t : ∀ {t : ℝ}, 0 < t → ∀ y : X, Continuous fun z : X ↦ shiftedAction S c t z y)
    (x : X) :
    IsWeakKAMSol S c (peierlsBarrier S c x) := by
  refine ⟨peierlsBarrier_isDominated hcrit hb x, fun {t} ht y ↦ ?_⟩
  -- Extract a sequence `T_n → ∞` realizing `peierlsBarrier S c x y`!
  have hseq : ∀ n : ℕ, ∃ s : ℝ, (n : ℝ) + t + 2 ≤ s ∧
      shiftedAction S c s x y < peierlsBarrier S c x y + 1 / ((n : ℝ) + 1) := fun n ↦ by
    have hlt : peierlsBarrier S c x y < peierlsBarrier S c x y + 1 / ((n : ℝ) + 1) := by
      linarith [show (0 : ℝ) < 1 / ((n : ℝ) + 1) by positivity]
    have hfreq := Filter.frequently_lt_of_liminf_lt (isCoboundedUnder_shifted hcrit x y) hlt
    obtain ⟨s, hs1, hs2⟩ := (hfreq.and_eventually (eventually_ge_atTop ((n : ℝ) + t + 2))).exists
    exact ⟨s, hs2, hs1⟩
  choose s hs_ge hs_lt using hseq
  have hs_sub : ∀ n : ℕ, 1 ≤ s n - t := fun n ↦ by linarith [hs_ge n]
  have hz_ex : ∀ n : ℕ, ∃ z : X,
      shiftedAction S c (s n) x y =
        shiftedAction S c (s n - t) x z + shiftedAction S c t z y := fun n ↦ by
    have h := hsplit (s := s n - t) (t := t) (by linarith [hs_sub n]) ht x y
    simpa [sub_add_cancel] using h
  choose z hz_eq using hz_ex
  -- By compactness of `X`, extract a convergent subsequence `z (φ k) → z₀`.
  obtain ⟨z₀, _, φ, hφ_mono, hφ_lim⟩ := isCompact_univ.tendsto_subseq fun n ↦ Set.mem_univ (z n)
  refine ⟨z₀, le_antisymm (peierlsBarrier_isDominated hcrit hb x ht z₀ y) ?_⟩
  suffices hgoal : peierlsBarrier S c x z₀ + shiftedAction S c t z₀ y ≤
      peierlsBarrier S c x y by linarith
  have hlim_sub : Tendsto (fun k : ℕ ↦ s (φ k) - t) atTop atTop := by
    refine tendsto_atTop_atTop.mpr fun M ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_ge M
    refine ⟨N, fun k hk ↦ ?_⟩
    have h1 : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast (hk.trans (hφ_mono.id_le k))
    linarith [hs_ge (φ k)]
  have hpeierls_le : peierlsBarrier S c x z₀ ≤
      peierlsBarrier S c x y - shiftedAction S c t z₀ y := by
    refine liminf_le_of_le (isBoundedUnder_shifted hcrit x z₀) fun b hb_ev ↦ ?_
    obtain ⟨T, hT⟩ := eventually_atTop.mp hb_ev
    suffices hε : ∀ ε > 0, b ≤ peierlsBarrier S c x y - shiftedAction S c t z₀ y + ε by
      by_contra hlt; push Not at hlt
      set ε := (b - (peierlsBarrier S c x y - shiftedAction S c t z₀ y)) / 2
      have hεpos : 0 < ε := by dsimp [ε]; linarith
      have hε' := hε ε hεpos
      dsimp [ε] at hε'
      linarith
    intro ε hε
    have he1 : ∀ᶠ k in atTop, T ≤ s (φ k) - t := hlim_sub.eventually (eventually_ge_atTop T)
    have he2 : ∀ᶠ k in atTop, L * dist (z (φ k)) z₀ < ε / 3 := by
      have htend : Tendsto (fun k ↦ L * dist (z (φ k)) z₀) atTop (𝓝 0) := by
        simpa using (tendsto_iff_dist_tendsto_zero.mp hφ_lim).const_mul L
      exact htend.eventually (gt_mem_nhds (by positivity))
    have he3 : ∀ᶠ k in atTop,
        |shiftedAction S c t (z (φ k)) y - shiftedAction S c t z₀ y| < ε / 3 := by
      have htend := ((hcont_t ht y).tendsto z₀).comp hφ_lim
      exact (tendsto_iff_norm_sub_tendsto_zero.mp htend).eventually
        (gt_mem_nhds (by positivity))
    have he4 : ∀ᶠ k in atTop, 1 / ((φ k : ℝ) + 1) < ε / 3 := by
      have htend : Tendsto (fun k : ℕ ↦ 1 / ((φ k : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop
      exact htend.eventually (gt_mem_nhds (by positivity))
    have hall := ((he1.and he2).and he3).and he4
    obtain ⟨k, ⟨⟨⟨hk1, hk2⟩, hk3⟩, hk4⟩⟩ := hall.exists
    have hbk : b ≤ shiftedAction S c (s (φ k) - t) x z₀ := hT _ hk1
    have hlipk := (abs_le.mp (hlip (hs_sub (φ k)) x z₀ (z (φ k)))).2
    rw [dist_comm] at hlipk
    have hck := (abs_lt.mp hk3).1
    have hsk := hs_lt (φ k)
    have hzk := hz_eq (φ k)
    linarith
  linarith

end AubrySetAndStaticClasses

section MechanicalAubryAndCounterexample

/-- **Exact 1D mechanical action cost** at the critical value `c = max V`:
`∫₀ᵀ (½ (γ'(s))² + (c - V(γ(s)))) ds`. -/
noncomputable def mechLoopAction (V : ℝ → ℝ) (c : ℝ) (γ γ' : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..T, ((γ' s) ^ 2 / 2 + (c - V (γ s)))

/-- **Every equilibrium maximum point `x*` (`V(x*) = c`) has zero loop action**
(hence lies in the projected Aubry set `𝒜`)! -/
theorem mechLoopAction_eq_zero_of_max {V : ℝ → ℝ} {c xstar : ℝ} (hmax : V xstar = c) (T : ℝ) :
    mechLoopAction V c (fun _ ↦ xstar) (fun _ ↦ 0) T = 0 := by
  simp [mechLoopAction, hmax]

/-- **Strict positivity of closed-loop action away from `max V` (outside the Aubry set `𝒜`!):**
for ANY continuous `1`-periodic potential `V` with `c = max V` and ANY point `x₀` with `V(x₀) < c`,
there exists a uniform positive constant `ε₀ > 0` such that **EVERY `C¹` loop `γ : ℝ → ℝ` with
`γ(0) = x₀`, `γ(T) = x₀` (`T ≥ 1`) satisfies `mechLoopAction V c γ γ' T ≥ ε₀ > 0`**!
Adapted from [bardi1997]; differs from the cited statement in formalization scope. -/
@[main_result, cite bardi1997 "Chapter II, Strict positivity of loop action outside the Aubry set"
  (relation := adapted)]
theorem mechAction_loop_pos_of_lt_max {V : ℝ → ℝ} (hV : Continuous V)
    {c x₀ : ℝ} (hVle : ∀ x : ℝ, V x ≤ c) (hlt : V x₀ < c) :
    ∃ ε₀ > 0, ∀ (T : ℝ) (γ γ' : ℝ → ℝ),
      1 ≤ T → Continuous γ' → (∀ s, HasDerivAt γ (γ' s) s) → γ 0 = x₀ →
      ε₀ ≤ mechLoopAction V c γ γ' T := by
  set m := (c - V x₀) / 2
  have hm : 0 < m := div_pos (sub_pos.mpr hlt) two_pos
  have hcont_g : Continuous (fun x : ℝ ↦ c - V x) := continuous_const.sub hV
  obtain ⟨δ, hδ, hball⟩ := Metric.continuousAt_iff.mp (hcont_g.continuousAt (x := x₀)) m hm
  have hge_ball : ∀ x : ℝ, |x - x₀| < δ → m ≤ c - V x := fun x hx ↦ by
    have hd := hball (by simpa [Real.dist_eq] using hx)
    rw [Real.dist_eq, abs_lt] at hd
    have hmeq : m = (c - V x₀) / 2 := rfl
    linarith
  set τ := min (1 : ℝ) (δ ^ 2 / 4)
  set ε₀ := min (m * τ) 2
  refine ⟨ε₀, by positivity, fun T γ γ' hT hγ'_cont hγ_d hγ0 ↦ ?_⟩
  have hγ_cont : Continuous γ := continuous_iff_continuousAt.mpr fun s ↦ (hγ_d s).continuousAt
  have hint_cont : Continuous (fun s : ℝ ↦ (γ' s) ^ 2 / 2 + (c - V (γ s))) := by fun_prop
  have hnn : ∀ s : ℝ, 0 ≤ (γ' s) ^ 2 / 2 + (c - V (γ s)) := fun s ↦ by
    nlinarith [sq_nonneg (γ' s), hVle (γ s)]
  have hτ_pos : 0 < τ := by positivity
  have hτ_leT : τ ≤ T := (min_le_left _ _).trans hT
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hint_cont.intervalIntegrable (μ := volume) 0 τ)
    (hint_cont.intervalIntegrable (μ := volume) τ T)
  have htail_nn : 0 ≤ ∫ s in τ..T, ((γ' s) ^ 2 / 2 + (c - V (γ s))) :=
    intervalIntegral.integral_nonneg hτ_leT fun s _ ↦ hnn s
  suffices hinit : ε₀ ≤ ∫ s in (0 : ℝ)..τ, ((γ' s) ^ 2 / 2 + (c - V (γ s))) by
    unfold mechLoopAction; linarith
  by_cases hstay : ∀ s ∈ Icc (0 : ℝ) τ, |γ s - x₀| < δ
  · calc ε₀ ≤ m * τ := min_le_left _ _
      _ = ∫ _s in (0 : ℝ)..τ, m := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ ∫ s in (0 : ℝ)..τ, ((γ' s) ^ 2 / 2 + (c - V (γ s))) :=
          intervalIntegral.integral_mono_on hτ_pos.le
            (continuous_const.intervalIntegrable 0 τ)
            (hint_cont.intervalIntegrable 0 τ) fun s hs ↦ by
              have h1 := hge_ball (γ s) (hstay s hs)
              nlinarith [sq_nonneg (γ' s)]
  · push Not at hstay
    obtain ⟨s₁, hs₁_mem, hs₁_ge⟩ := hstay
    have hs₁_pos : 0 < s₁ := by
      by_contra h0; simp only [not_lt] at h0
      have heq : s₁ = 0 := le_antisymm h0 hs₁_mem.1
      rw [heq, hγ0, sub_self, abs_zero] at hs₁_ge; linarith
    have hs₁_leτ : s₁ ≤ τ := hs₁_mem.2
    have hftc : ∫ s in (0 : ℝ)..s₁, γ' s = γ s₁ - x₀ := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hγ_d s)
        (hγ'_cont.intervalIntegrable 0 s₁), hγ0]
    have hcs : (∫ s in (0 : ℝ)..s₁, γ' s) ^ 2 ≤ s₁ * ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 := by
      let A := ∫ s in (0 : ℝ)..s₁, γ' s
      have h0 : 0 ≤ ∫ s in (0 : ℝ)..s₁, (γ' s - A / s₁) ^ 2 :=
        intervalIntegral.integral_nonneg hs₁_pos.le fun s _ ↦ sq_nonneg _
      have hexp : ∫ s in (0 : ℝ)..s₁, (γ' s - A / s₁) ^ 2 =
          (∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2) - A ^ 2 / s₁ := by
        have hfun : (fun s : ℝ ↦ (γ' s - A / s₁) ^ 2) =
            fun s ↦ ((γ' s) ^ 2 - (2 * (A / s₁)) * γ' s) + (A / s₁) ^ 2 := by
          funext s; ring
        have hI1 : IntervalIntegrable (fun s : ℝ ↦ (γ' s) ^ 2) volume 0 s₁ :=
          (hγ'_cont.pow 2).intervalIntegrable 0 s₁
        have hI2 : IntervalIntegrable (fun s : ℝ ↦ (2 * (A / s₁)) * γ' s) volume 0 s₁ :=
          (continuous_const.mul hγ'_cont).intervalIntegrable 0 s₁
        have hI3 : IntervalIntegrable (fun _ : ℝ ↦ (A / s₁) ^ 2) volume 0 s₁ :=
          continuous_const.intervalIntegrable 0 s₁
        rw [hfun, intervalIntegral.integral_add (hI1.sub hI2) hI3,
          intervalIntegral.integral_sub hI1 hI2,
          intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero]
        change (∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2) - 2 * (A / s₁) * A + s₁ * (A / s₁) ^ 2 = _
        have hne : s₁ ≠ 0 := hs₁_pos.ne'
        field_simp [hne]; ring
      rw [hexp] at h0
      have hne : s₁ ≠ 0 := hs₁_pos.ne'
      have hmul : A ^ 2 / s₁ ≤ ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 := by linarith
      calc A ^ 2 = s₁ * (A ^ 2 / s₁) := by field_simp [hne]
        _ ≤ s₁ * ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 := mul_le_mul_of_nonneg_left hmul hs₁_pos.le
    have hδ_sq : δ ^ 2 ≤ (γ s₁ - x₀) ^ 2 := by
      rw [← sq_abs (γ s₁ - x₀)]
      exact pow_le_pow_left₀ hδ.le hs₁_ge 2
    have hkin : 2 ≤ ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 / 2 := by
      have hτ_bd : τ ≤ δ ^ 2 / 4 := min_le_right _ _
      have h1 : δ ^ 2 ≤ s₁ * ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 :=
        hδ_sq.trans (by rwa [← hftc])
      have h2 : s₁ * 4 ≤ s₁ * ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 := by nlinarith
      have h3 : 4 ≤ ∫ s in (0 : ℝ)..s₁, (γ' s) ^ 2 := le_of_mul_le_mul_left h2 hs₁_pos
      rw [show (fun s : ℝ ↦ (γ' s) ^ 2 / 2) = fun s ↦ (1 / 2 : ℝ) * (γ' s) ^ 2 from
        funext fun s ↦ by ring, intervalIntegral.integral_const_mul]
      linarith
    have hpot_nn : 0 ≤ ∫ s in (0 : ℝ)..s₁, (c - V (γ s)) :=
      intervalIntegral.integral_nonneg hs₁_pos.le fun s _ ↦ sub_nonneg.mpr (hVle (γ s))
    have hadd1 := intervalIntegral.integral_add_adjacent_intervals
      (hint_cont.intervalIntegrable (μ := volume) 0 s₁)
      (hint_cont.intervalIntegrable (μ := volume) s₁ τ)
    have htail1 : 0 ≤ ∫ s in s₁..τ, ((γ' s) ^ 2 / 2 + (c - V (γ s))) :=
      intervalIntegral.integral_nonneg hs₁_leτ fun s _ ↦ hnn s
    have hpart : 2 ≤ ∫ s in (0 : ℝ)..s₁, ((γ' s) ^ 2 / 2 + (c - V (γ s))) := by
      have hJ1 : IntervalIntegrable (fun s : ℝ ↦ (γ' s) ^ 2 / 2) volume 0 s₁ :=
        ((hγ'_cont.pow 2).div_const 2).intervalIntegrable 0 s₁
      have hJ2 : IntervalIntegrable (fun s : ℝ ↦ c - V (γ s)) volume 0 s₁ :=
        (hcont_g.comp hγ_cont).intervalIntegrable 0 s₁
      rw [intervalIntegral.integral_add hJ1 hJ2]
      linarith
    calc ε₀ ≤ 2 := min_le_right _ _
      _ ≤ ∫ s in (0 : ℝ)..τ, ((γ' s) ^ 2 / 2 + (c - V (γ s))) := by linarith

/-- **Sharp Counterexample — Non-Uniqueness of Weak KAM Solutions with Two Static Classes:**
on the symmetric two-class action semigroup `S_b : ActionSemigroup (Fin 2)` with barrier `b > 0`
(`h_t(i, i) = 0`, `h_t(i, j) = b` for `i ≠ j`), **BOTH states belong to the Aubry set `𝒜`**,
they form **TWO DISTINCT static classes** (`δ(0, 1) = 2 b > 0`), and **EVERY `α ∈ [-b, b]`**
defines a distinct weak KAM solution `u_α(0) = 0, u_α(1) = α`! -/
def twoClassSemigroup (b : ℝ) (hb : 0 < b) : ActionSemigroup (Fin 2) where
  h _ i j := if i = j then 0 else b
  semigroup {_s _t} _ _ x y z := by
    fin_cases x <;> fin_cases y <;> fin_cases z <;> simp <;> linarith

theorem two_static_class_nonuniqueness {b : ℝ} (hb : 0 < b) :
    let S := twoClassSemigroup b hb
    (0 : Fin 2) ∈ aubrySet S 0 ∧ (1 : Fin 2) ∈ aubrySet S 0 ∧
    aubryDist S 0 0 1 = 2 * b ∧
    ∀ α ∈ Icc (-b) b,
      IsWeakKAMSol S 0 (fun i ↦ if i = 0 then 0 else α) := by
  intro S
  have hpeierls : ∀ i j : Fin 2, peierlsBarrier S 0 i j = if i = j then 0 else b := fun i j ↦ by
    have heq : (fun t : ℝ ↦ shiftedAction S 0 t i j) = fun _ ↦ if i = j then 0 else b := by
      funext t; simp [shiftedAction, S, twoClassSemigroup]
    rw [peierlsBarrier, heq, liminf_const]
  refine ⟨by simp [aubrySet, hpeierls], by simp [aubrySet, hpeierls],
    by simp [aubryDist, hpeierls]; ring, fun α hα ↦ ?_⟩
  refine ⟨fun {t} _ i j ↦ ?_, fun {t} _ j ↦ ⟨j, by simp [shiftedAction, S, twoClassSemigroup]⟩⟩
  simp only [shiftedAction, S, twoClassSemigroup, zero_mul, add_zero]
  fin_cases i <;> fin_cases j <;> simp <;> linarith [hα.1, hα.2]

end MechanicalAubryAndCounterexample

end OptimizationDynamics.PDE.HamiltonJacobi
