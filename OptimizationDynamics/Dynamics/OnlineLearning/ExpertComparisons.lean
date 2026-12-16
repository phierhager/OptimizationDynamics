/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Data.Prod.Lex
public import Mathlib.Basic.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith.Frontend
import Mathlib.Tactic.NormNum.Abs
import Mathlib.Tactic.NormNum.DivMod
import Mathlib.Tactic.NormNum.OfScientific

/-!
# Integer comparisons between fixed private expert scores

One unit-window observation identifies a permanent integer pair cut,
including lexicographic ties. This is the comparison-learning step used in
the finite-expert research theorem. The full graph-descent controller and
its pathwise mistake count are not asserted by this module.
-/

@[expose] public section

namespace OptimizationDynamics.ExpertComparisons

variable {ι : Type*} [LinearOrder ι]

/-- Fixed private offsets and integer public costs, with consistent index ties. -/
noncomputable def score (θ : ι → ℝ) (C : ι → ℤ) (i : ι) : ℝ ×ₗ ι :=
  toLex ((C i : ℝ) - θ i, i)

/-- Pair order after subtracting the second expert's common integer cost. -/
def pairOrder (θ : ι → ℝ) (i j : ι) (d : ℤ) : Prop :=
  toLex ((d : ℝ) - θ i, i) < toLex (-θ j, j)

/-- Pair comparisons depend on the integer difference, not the common cost. -/
theorem score_lt_iff (θ : ι → ℝ) (C : ι → ℤ) (i j : ι) :
    score θ C i < score θ C j ↔ pairOrder θ i j (C i - C j) := by
  simp only [score, pairOrder, Prod.Lex.toLex_lt_toLex, Int.cast_sub]
  constructor
  · rintro (h | ⟨h, hij⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hij⟩
  · rintro (h | ⟨h, hij⟩)
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, hij⟩

/-- Lowering the first expert's integer cost preserves a winning comparison. -/
theorem pairOrder_mono (θ : ι → ℝ) (i j : ι) {d e : ℤ}
    (hde : d ≤ e) (he : pairOrder θ i j e) : pairOrder θ i j d := by
  by_cases h : d = e
  · simpa only [h] using he
  have hlt : (d : ℝ) < (e : ℝ) := by exact_mod_cast (lt_of_le_of_ne hde h)
  simp only [pairOrder, Prod.Lex.toLex_lt_toLex] at he ⊢
  left
  rcases he with he | ⟨he, _⟩ <;> linarith

/-- Two adjacent integer observations determine every future pair comparison. -/
theorem integer_cut (θ : ι → ℝ) (i j : ι) (d : ℤ)
    (hlo : pairOrder θ i j (d - 1)) (hhi : ¬pairOrder θ i j d) (s : ℤ) :
    pairOrder θ i j s ↔ s < d := by
  constructor
  · intro hs
    by_contra hn
    exact hhi (pairOrder_mono θ i j (le_of_not_gt hn) hs)
  · intro hs
    exact pairOrder_mono θ i j (by omega : s ≤ d - 1) hlo

/-- A candidate below the charged old winner beats the actual winner after
one counterfactual decrement. Index ties are included in the unit window. -/
theorem lex_unit_window {v sj sk : ℝ} {a j k : ι} (hjk : j ≠ k)
    (htop : toLex (sj, j) ≤ toLex (v + 1, a))
    (hbase : toLex (v, a) ≤ toLex (sk, k)) :
    toLex (sj - 1, j) < toLex (sk, k) := by
  rw [Prod.Lex.toLex_lt_toLex]
  rw [Prod.Lex.toLex_le_toLex] at htop hbase
  rcases htop with htop | ⟨htop, hja⟩
  · left
    rcases hbase with hbase | ⟨hbase, _⟩ <;> linarith
  · rcases hbase with hbase | ⟨hbase, hak⟩
    · exact Or.inl (by linarith)
    · exact Or.inr ⟨by linarith, lt_of_le_of_ne (le_trans hja hak) hjk⟩

/-- The unit-window step learns a cut valid for all future integer cost vectors.
This verifies the local learning step, not the whole expert controller. -/
theorem cut_of_unit_window (θ : ι → ℝ) (C : ι → ℤ) {a j k : ι} {v : ℝ}
    (hjk : j ≠ k)
    (htop : score θ C j ≤ toLex (v + 1, a))
    (hbase : toLex (v, a) ≤ score θ C k)
    (hactual : score θ C k < score θ C j) (D : ι → ℤ) :
    score θ D j < score θ D k ↔ D j - D k < C j - C k := by
  classical
  let C' := Function.update C j (C j - 1)
  have hdec : score θ C' j < score θ C' k := by
    have h := lex_unit_window hjk htop hbase
    simpa [score, C', hjk.symm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hlo : pairOrder θ j k (C j - C k - 1) := by
    have h := (score_lt_iff θ C' j k).mp hdec
    simpa [C', hjk.symm, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h
  have hhi : ¬pairOrder θ j k (C j - C k) := by
    intro h
    exact (not_lt_of_ge hactual.le) ((score_lt_iff θ C j k).mpr h)
  rw [score_lt_iff]
  exact integer_cut θ j k (C j - C k) hlo hhi (D j - D k)

end OptimizationDynamics.ExpertComparisons
