/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Topology.MetricSpace.Pseudo.Constructions
public import Mathlib.Topology.Semicontinuity.Defs
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar

/-!
# Semicontinuous envelopes for viscosity arguments

The envelopes are relative to the contact set. The nearby-value characterization
allows viscosity inequalities to be passed to limits at contact points.
-/

@[expose] public section

namespace OptimizationDynamics.PDE.Viscosity

open Set Filter Topology

/-- The defining properties of the upper semicontinuous envelope of `u` on the
contact set. -/
def IsUscEnvelope (Q : Set (ℝ × ℝ)) (u ubar : ℝ → ℝ → ℝ) : Prop :=
  UpperSemicontinuousOn (fun q : ℝ × ℝ ↦ ubar q.1 q.2) (Q) ∧
  (∀ q ∈ Q, u q.1 q.2 ≤ ubar q.1 q.2) ∧
  (∀ q ∈ Q, ∀ ε > 0, ∃ q' ∈ Q,
    dist q' q < ε ∧ ubar q.1 q.2 - ε < u q'.1 q'.2)

/-- The upper semicontinuous envelope of `u` relative to the contact set: the infimum over
shrinking balls of the supremum of `u` on the ball. -/
noncomputable def uscEnv (Q : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t c ↦ ⨅ n : ℕ, sSup ((fun q : ℝ × ℝ ↦ u q.1 q.2) ''
    (Q ∩ Metric.ball ((t, c) : ℝ × ℝ) (1 / (n + 1))))

/-- **`uscEnv` is an upper semicontinuous envelope.**  All three defining
properties hold for any bounded `u`: the ball-suprema are bounded, so the infimum
is well behaved, and shrinking balls give upper semicontinuity by the triangle
inequality. -/
theorem isUscEnvelope_uscEnv (Q : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (B : ℝ)
    (hub : ∀ q ∈ Q, u q.1 q.2 ≤ B) :
    IsUscEnvelope Q u (uscEnv Q u) := by
  -- abbreviations for the ball-suprema
  set S : ℝ × ℝ → ℕ → ℝ := fun q n ↦ sSup ((fun z : ℝ × ℝ ↦ u z.1 z.2) ''
    (Q ∩ Metric.ball q (1 / (n + 1)))) with hSdef
  have hballpos : ∀ n : ℕ, (0 : ℝ) < 1 / (n + 1) := fun n ↦ by positivity
  have hbdd : ∀ (q : ℝ × ℝ) (n : ℕ), BddAbove ((fun z : ℝ × ℝ ↦ u z.1 z.2) ''
      (Q ∩ Metric.ball q (1 / (n + 1)))) := by
    intro q n
    refine ⟨B, ?_⟩
    rintro y ⟨z, hz, rfl⟩
    exact hub z hz.1
  have hne : ∀ (q : ℝ × ℝ), q ∈ Q → ∀ n : ℕ,
      ((fun z : ℝ × ℝ ↦ u z.1 z.2) ''
        (Q ∩ Metric.ball q (1 / (n + 1)))).Nonempty := by
    intro q hq n
    exact ⟨u q.1 q.2, ⟨q, ⟨hq, Metric.mem_ball_self (hballpos n)⟩, rfl⟩⟩
  have hSge : ∀ (q : ℝ × ℝ), q ∈ Q → ∀ n : ℕ, u q.1 q.2 ≤ S q n := by
    intro q hq n
    exact le_csSup (hbdd q n) ⟨q, ⟨hq, Metric.mem_ball_self (hballpos n)⟩, rfl⟩
  have hSle : ∀ (q : ℝ × ℝ), q ∈ Q → ∀ n : ℕ, S q n ≤ B := by
    intro q hq n
    refine csSup_le (hne q hq n) ?_
    rintro y ⟨z, hz, rfl⟩
    exact hub z hz.1
  have hbddbelow : ∀ (q : ℝ × ℝ), q ∈ Q → BddBelow (Set.range (S q)) := by
    intro q hq
    refine ⟨u q.1 q.2, ?_⟩
    rintro y ⟨n, rfl⟩
    exact hSge q hq n
  have henvle : ∀ (q : ℝ × ℝ), q ∈ Q → ∀ n : ℕ, uscEnv Q u q.1 q.2 ≤ S q n := by
    intro q hq n
    exact ciInf_le (hbddbelow q hq) n
  refine ⟨?_, ?_, ?_⟩
  · -- upper semicontinuity
    intro q hq y hy
    have hlt : uscEnv Q u q.1 q.2 < y := hy
    obtain ⟨n, hn⟩ : ∃ n : ℕ, S q n < y := by
      by_contra hcon
      push Not at hcon
      exact absurd (le_ciInf (fun n ↦ hcon n)) (not_le.mpr hlt)
    have hδ : (0 : ℝ) < 1 / (2 * (n + 1)) := by positivity
    have hballmem : Metric.ball q (1 / (2 * (n + 1))) ∈ 𝓝 q :=
      Metric.ball_mem_nhds q hδ
    filter_upwards [nhdsWithin_le_nhds hballmem, self_mem_nhdsWithin] with z hz hzQ
    -- the smaller ball around `z` sits inside the ball around `q`
    set k : ℕ := 2 * n + 1 with hkdef
    have hkval : (1:ℝ) / (k + 1) = 1 / (2 * (n + 1)) := by
      rw [hkdef]; push_cast; ring_nf
    have hsub : Q ∩ Metric.ball z (1 / (k + 1))
        ⊆ Q ∩ Metric.ball q (1 / (n + 1)) := by
      intro w hw
      refine ⟨hw.1, ?_⟩
      have h1 : dist w z < 1 / (2 * (n + 1)) := by
        rw [← hkval]; exact Metric.mem_ball.mp hw.2
      have h2 : dist z q < 1 / (2 * (n + 1)) := Metric.mem_ball.mp hz
      have h3 : dist w q < 1 / (n + 1) := by
        have := dist_triangle w z q
        have hhalf : (1:ℝ) / (2 * (n + 1)) + 1 / (2 * (n + 1)) = 1 / (n + 1) := by
          field_simp
          ring
        linarith
      exact Metric.mem_ball.mpr h3
    have hmono : S z k ≤ S q n :=
      csSup_le (hne z hzQ k) (by
        rintro w ⟨x, hx, rfl⟩
        exact le_csSup (hbdd q n) ⟨x, hsub hx, rfl⟩)
    have := henvle z hzQ k
    change uscEnv Q u z.1 z.2 < y
    linarith
  · -- `u ≤ uscEnv`
    intro q hq
    exact le_ciInf (fun n ↦ hSge q hq n)
  · -- approximation from below by nearby values
    intro q hq ε hε
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hε
    have hlt : S q n - ε < S q n := by linarith
    obtain ⟨y, ⟨z, hz, rfl⟩, hy⟩ := exists_lt_of_lt_csSup (hne q hq n) hlt
    refine ⟨z, hz.1, ?_, ?_⟩
    · have h1 : dist z q < 1 / (n + 1) := Metric.mem_ball.mp hz.2
      linarith
    · have h2 := henvle q hq n
      linarith

/-- The lower semicontinuous envelope of `u` relative to the contact set, by reflection. -/
noncomputable def lscEnv (Q : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ :=
  fun t c ↦ -(uscEnv Q (fun s x ↦ -u s x) t c)

/-- The defining properties of the lower semicontinuous envelope: it is lsc, it
lies below `u`, and `u` comes back down to it at nearby points. -/
def IsLscEnvelope (Q : Set (ℝ × ℝ)) (u v : ℝ → ℝ → ℝ) : Prop :=
  LowerSemicontinuousOn (fun q : ℝ × ℝ ↦ v q.1 q.2) (Q) ∧
  (∀ q ∈ Q, v q.1 q.2 ≤ u q.1 q.2) ∧
  (∀ q ∈ Q, ∀ ε > 0, ∃ q' ∈ Q,
    dist q' q < ε ∧ u q'.1 q'.2 < v q.1 q.2 + ε)

/-- `lscEnv` is a lower semicontinuous envelope, for any bounded `u`. -/
theorem isLscEnvelope_lscEnv (Q : Set (ℝ × ℝ)) (u : ℝ → ℝ → ℝ) (A : ℝ)
    (hlb : ∀ q ∈ Q, A ≤ u q.1 q.2) :
    IsLscEnvelope Q u (lscEnv Q u) := by
  obtain ⟨husc, hle, happrox⟩ :=
    isUscEnvelope_uscEnv Q (fun s x ↦ -u s x) (-A)
      (fun q hq ↦ by simpa using neg_le_neg (hlb q hq))
  refine ⟨?_, ?_, ?_⟩
  · have h := husc.neg
    intro q hq y hy
    exact h q hq y hy
  · intro q hq
    have h := hle q hq
    simp only [lscEnv]
    linarith
  · intro q hq ε hε
    obtain ⟨q', hq'Q, hq'dist, hq'gt⟩ := happrox q hq ε hε
    refine ⟨q', hq'Q, hq'dist, ?_⟩
    simp only [lscEnv]
    linarith

end OptimizationDynamics.PDE.Viscosity
