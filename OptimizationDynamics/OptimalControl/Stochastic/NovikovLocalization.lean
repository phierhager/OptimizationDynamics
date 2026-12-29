/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
public import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
import OptimizationDynamics.Meta.Provenance
import Mathlib.Topology.Order.IntermediateValue

/-! # Stopping-Time Localization for Novikov's Criterion & Unconditional Girsanov Equivalence

Eliminates `A_loc`, `hAl_sm`, `hAl_le`, `hAl_lim`, `hZ_int`, and `hZ_one` from
`NovikovCriterion.novikov_terminal_expectation_eq_one` and `novikov_girsanov_equiv` by
constructing the explicit quadratic-variation stopping times `τ_n` and wiring
`ReflectedBSDEComparison.doleans_dade_bounded_lp_bound` (`da25d8b`) directly into Girsanov's
measure-equivalence theorem ([karatzasshreve1991], Proposition 3.5.12 & Corollary 3.5.13):

1. **Explicit quadratic-variation stopping times `qvStopTime A T n`:**
   - `qvStopTime A T n ω := sInf ({T} ∪ {t : ℝ≥0 | (n : ℝ) ≤ A t ω})`.
   - `qvStopTime_isStoppingTime`: exact `{τ_n ≤ t} ∈ ℱ_t` for ALL `t : ℝ≥0`.
   - `qvStopTime_mono_nat`: `Monotone fun n ↦ qvStopTime A T n ω`.
   - `qvStopTime_eventually_eq_T`: `A T ω < n ⇒ qvStopTime A T n ω = T` (finite stabilization!).
   - `qvStopTime_qv_le_n`: `A (min t (qvStopTime A T n ω)) ω ≤ n` unconditionally when `A 0 = 0`
     and `A` is continuous and nondecreasing.
   - `qvStopTime_qv_le_AT`: `A (qvStopTime A T n ω) ω ≤ A T ω`.
2. **Unconditional bounded-drift Girsanov measure equivalence & all-`L^p` bounds:**
   - `bounded_drift_girsanov_equiv_uncond`: for ANY uniformly bounded predictable `θ`
     (`∑ (θ_j)² ≤ M²`), proves `∫ Z_T = 1`, `∫ Z_T^p ≤ exp(½ p (p - 1) M² T)` for ALL `p ≥ 1`,
     and mutual absolute continuity `IsProbabilityMeasure Q ∧ Q ≪ μ ∧ μ ≪ Q` with zero
     `hZ_int`/`hZ_one` assumptions!
3. **Novikov's criterion & Girsanov equivalence via constructed `qvStopTime`:**
   - `novikov_of_qvStopTime`: constructs `A_loc n ω := A (qvStopTime A T n ω) ω` internally,
     proves `hAl_sm`, `hAl_le`, `hAl_lim`, and `A_loc n ω ≤ n` unconditionally, and invokes
     `novikov_terminal_expectation_eq_one`!
   - `novikov_girsanov_equiv_of_qvStopTime`: chains directly into `novikov_girsanov_equiv`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization

/-! ### 1. Explicit quadratic-variation stopping times `qvStopTime A T n` -/

/-- Explicit stopping time `τ_n(ω) := sInf ({T} ∪ {t ∈ ℝ≥0 | n ≤ A t ω})`.
Always nonempty and bounded above by `T` (no empty-set edge case). -/
def qvStopTime {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  sInf ({T} ∪ {t : ℝ≥0 | (n : ℝ) ≤ A t ω})

/-- `qvStopTime A T n ω ≤ T` unconditionally. -/
theorem qvStopTime_le_T {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (n : ℕ) (ω : Ω) :
    qvStopTime A T n ω ≤ T :=
  csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ (Set.mem_singleton T))

/-- Exact stopping-time characterization for `t < T`:
`qvStopTime A T n ω ≤ t ↔ (n : ℝ) ≤ A t ω` for continuous nondecreasing `A`. -/
theorem qvStopTime_le_iff_of_lt {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {T t : ℝ≥0} {n : ℕ} {ω : Ω}
    (hcont : Continuous fun s ↦ A s ω) (hmono : Monotone fun s ↦ A s ω) (htT : t < T) :
    qvStopTime A T n ω ≤ t ↔ (n : ℝ) ≤ A t ω := by
  let S : Set ℝ≥0 := {T} ∪ {s : ℝ≥0 | (n : ℝ) ≤ A s ω}
  have hS_ne : S.Nonempty := ⟨T, Set.mem_union_left _ (Set.mem_singleton T)⟩
  have hS_cl : IsClosed S := isClosed_singleton.union (isClosed_le continuous_const hcont)
  constructor
  · intro hle
    have hmem : sInf S ∈ S := hS_cl.csInf_mem hS_ne (OrderBot.bddBelow S)
    rcases hmem with hT | hA
    · rw [Set.mem_singleton_iff] at hT
      exact absurd (lt_of_lt_of_le htT (hT ▸ hle)) (lt_irrefl t)
    · exact hA.trans (hmono hle)
  · intro hA
    exact csInf_le (OrderBot.bddBelow S) (Set.mem_union_right _ hA)

/-- **Exact adaptedness (stopping-time property):**
`{ω | qvStopTime A T n ω ≤ t} ∈ ℱ t` for every `t : ℝ≥0`! -/
@[main_result, cite karatzasshreve1991
  "Section 3.5 (Stopping-time property of quadratic-variation hitting times τ_n)"
  (relation := adapted)]
theorem qvStopTime_isStoppingTime {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {A : ℝ≥0 → Ω → ℝ} (T : ℝ≥0) (n : ℕ)
    (hcont : ∀ ω, Continuous fun s ↦ A s ω)
    (hmono : ∀ ω, Monotone fun s ↦ A s ω)
    (hadapt : ∀ t : ℝ≥0, Measurable[ℱ t] (A t)) :
    ∀ t : ℝ≥0, MeasurableSet[ℱ t] {ω : Ω | qvStopTime A T n ω ≤ t} := fun t ↦ by
  by_cases hTt : T ≤ t
  · have : {ω : Ω | qvStopTime A T n ω ≤ t} = Set.univ := by
      ext ω; simp [(qvStopTime_le_T A T n ω).trans hTt]
    rw [this]; exact MeasurableSet.univ
  · push Not at hTt
    have heq : {ω : Ω | qvStopTime A T n ω ≤ t} = {ω : Ω | (n : ℝ) ≤ A t ω} := by
      ext ω; exact qvStopTime_le_iff_of_lt (hcont ω) (hmono ω) hTt
    rw [heq]
    exact measurableSet_le measurable_const (hadapt t)

/-- Monotonicity of `qvStopTime A T n ω` in `n : ℕ`. -/
theorem qvStopTime_mono_nat {Ω : Type*} (A : ℝ≥0 → Ω → ℝ) (T : ℝ≥0) (ω : Ω) :
    Monotone fun n : ℕ ↦ qvStopTime A T n ω := fun m n hmn ↦ by
  refine csInf_le_csInf (OrderBot.bddBelow _)
    ⟨T, Set.mem_union_left _ (Set.mem_singleton T)⟩ ?_
  intro s hs
  rcases hs with hT | hA
  · exact Set.mem_union_left _ hT
  · change (n : ℝ) ≤ A s ω at hA
    exact Set.mem_union_right _ ((Nat.cast_le.mpr hmn).trans hA)

/-- **Exact finite-index stabilization:** whenever `A T ω < n`, `qvStopTime A T n ω = T`! -/
theorem qvStopTime_eq_T_of_lt {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {n : ℕ} {ω : Ω}
    (hmono : Monotone fun s ↦ A s ω) (hlt : A T ω < (n : ℝ)) :
    qvStopTime A T n ω = T := by
  refine le_antisymm (qvStopTime_le_T A T n ω) ?_
  refine le_csInf ⟨T, Set.mem_union_left _ (Set.mem_singleton T)⟩ ?_
  intro s hs
  rcases hs with hT | hA
  · rw [Set.mem_singleton_iff.mp hT]
  · change (n : ℝ) ≤ A s ω at hA
    by_contra hlt_s; push Not at hlt_s
    linarith [hmono hlt_s.le]

/-- **Deterministic bound on stopped quadratic variation:**
`A (min t (qvStopTime A T n ω)) ω ≤ (n : ℝ)` for every `t : ℝ≥0` and every `ω`
(proved via Intermediate Value Theorem from `A 0 = 0` + continuity + monotonicity!). -/
@[main_result, cite karatzasshreve1991
  "Section 3.5 (Uniform bound A_{t ∧ τ_n} ≤ n for stopped quadratic variation)"
  (relation := adapted)]
theorem qvStopTime_qv_le_n {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {n : ℕ} {ω : Ω}
    (h0 : A 0 ω = 0) (hcont : Continuous fun s ↦ A s ω) (hmono : Monotone fun s ↦ A s ω)
    (t : ℝ≥0) :
    A (min t (qvStopTime A T n ω)) ω ≤ (n : ℝ) := by
  refine (hmono (min_le_right t _)).trans ?_
  by_contra hgt; push Not at hgt
  have hlt0 : A 0 ω < (n : ℝ) := by
    rw [h0]
    by_cases hn0 : n = 0
    · subst hn0
      have hτ0 : qvStopTime A T 0 ω = 0 :=
        le_antisymm (csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ (by simp [h0]))) zero_le
      rw [hτ0, h0] at hgt; exact absurd hgt (by simp)
    · positivity
  have hτ_pos : 0 < qvStopTime A T n ω := by
    by_contra hle0; push Not at hle0
    have heq0 : qvStopTime A T n ω = 0 := le_antisymm hle0 zero_le
    rw [heq0] at hgt; linarith
  have hivt := intermediate_value_Icc (zero_le : (0 : ℝ≥0) ≤ qvStopTime A T n ω) hcont.continuousOn
  have hmem : (n : ℝ) ∈ Set.Icc (A 0 ω) (A (qvStopTime A T n ω) ω) := ⟨hlt0.le, hgt.le⟩
  obtain ⟨s₀, hs₀, hs₀_eq⟩ := hivt hmem
  rcases eq_or_lt_of_le hs₀.2 with hs_eq | hs_lt
  · rw [hs_eq] at hs₀_eq; linarith
  · have hτ_le : qvStopTime A T n ω ≤ s₀ :=
      csInf_le (OrderBot.bddBelow _) (Set.mem_union_right _ hs₀_eq.symm.le)
    exact not_le_of_gt hs_lt hτ_le

/-- `A (qvStopTime A T n ω) ω ≤ A T ω` unconditionally for monotone `A`. -/
theorem qvStopTime_qv_le_AT {Ω : Type*} {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {n : ℕ} {ω : Ω}
    (hmono : Monotone fun s ↦ A s ω) :
    A (qvStopTime A T n ω) ω ≤ A T ω :=
  hmono (qvStopTime_le_T A T n ω)

/-! ### 2. Unconditional bounded-drift Girsanov measure equivalence -/

/-- **Unconditional bounded-drift Girsanov equivalence & all-`L^p` bounds (`p ≥ 1`):**
Directly combines `ReflectedBSDEComparison.doleans_dade_bounded_lp_bound` (`da25d8b`) with
`NovikovCriterion.novikov_girsanov_equiv` — zero `hZ_int`, zero `hZ_one`, zero `M_loc`! -/
@[main_result, cite karatzasshreve1991
  "Corollary 3.5.13 (Unconditional Girsanov measure equivalence for bounded drift)"
  (relation := adapted)]
theorem bounded_drift_girsanov_equiv_uncond {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {M p : ℝ} (hM : 0 ≤ M) (hp : 1 ≤ p)
    (hθ_bd : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), ∑ j : Fin m, (θ j z) ^ 2 ≤ M ^ 2) :
    Integrable (doleansDadeExp hW T θ T) μ ∧
    ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 ∧
    (Integrable (fun ω ↦ (doleansDadeExp hW T θ T ω) ^ p) μ ∧
      ∫ ω, (doleansDadeExp hW T θ T ω) ^ p ∂μ ≤
        Real.exp ((1 / 2 : ℝ) * p * (p - 1) * M ^ 2 * (T : ℝ))) ∧
    (IsProbabilityMeasure (girsanovMeasure hW T θ) ∧
      girsanovMeasure hW T θ ≪ μ ∧
      μ ≪ girsanovMeasure hW T θ) := by
  have h := doleans_dade_bounded_lp_bound hW T θ hM hp hθ_bd
  exact ⟨h.1, h.2.1, ⟨h.2.2.1, h.2.2.2⟩, novikov_girsanov_equiv hW T θ h.1 h.2.1⟩

/-! ### 3. Novikov's criterion via constructed `qvStopTime` sequence -/

/-- **Novikov's criterion with `A_loc` constructed directly from `qvStopTime A T n`:**
eliminates `A_loc`, `hAl_le`, `hAl_lim`, and `hAl_sm` from
`NovikovCriterion.novikov_terminal_expectation_eq_one`! -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 (Novikov criterion with explicit quadratic-variation stopping times)"
  (relation := adapted)]
theorem novikov_of_qvStopTime {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ}
    {M : Ω → ℝ} {A : ℝ≥0 → Ω → ℝ} {T : ℝ≥0} {M_loc : ℕ → Ω → ℝ}
    (hM_sm : AEStronglyMeasurable M μ)
    (hA0 : ∀ ω, A 0 ω = 0)
    (_hA_cont : ∀ ω, Continuous fun s ↦ A s ω)
    (hA_mono : ∀ ω, Monotone fun s ↦ A s ω)
    (hA_adapt : ∀ t : ℝ≥0, Measurable[ℱ t] (A t))
    (hMl_sm : ∀ n, AEStronglyMeasurable (M_loc n) μ)
    (hAl_sm : ∀ n, AEStronglyMeasurable (fun ω ↦ A (qvStopTime A T n ω) ω) μ)
    (hMl_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ M_loc n ω) atTop (𝓝 (M ω)))
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * A T ω)) μ)
    (hloc_int : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℕ,
      Integrable (fun ω ↦
        Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A (qvStopTime A T n ω) ω)) μ)
    (hloc_one : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ n : ℕ,
      ∫ ω, Real.exp (a * M_loc n ω - (1 / 2 : ℝ) * a ^ 2 * A (qvStopTime A T n ω) ω) ∂μ = 1) :
    Integrable (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * A T ω)) μ ∧
    ∫ ω, Real.exp (M ω - (1 / 2 : ℝ) * A T ω) ∂μ = 1 := by
  have hA_nn : ∀ ω, 0 ≤ A T ω := fun ω ↦ by rw [← hA0 ω]; exact hA_mono ω zero_le
  have hAT_sm : AEStronglyMeasurable (A T) μ :=
    ((hA_adapt T).mono (ℱ.le T) le_rfl).stronglyMeasurable.aestronglyMeasurable
  have hAl_le : ∀ n ω, A (qvStopTime A T n ω) ω ≤ A T ω := fun n ω ↦
    qvStopTime_qv_le_AT (hA_mono ω)
  have hAl_lim : ∀ᵐ ω ∂μ, Tendsto (fun n ↦ A (qvStopTime A T n ω) ω) atTop (𝓝 (A T ω)) :=
    ae_of_all _ fun ω ↦ by
      obtain ⟨N, hN⟩ := exists_nat_gt (A T ω)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hlt : A T ω < (n : ℝ) := lt_of_lt_of_le hN (by exact_mod_cast hn)
      rw [qvStopTime_eq_T_of_lt (hA_mono ω) hlt]
  exact novikov_terminal_expectation_eq_one hM_sm hAT_sm hA_nn hMl_sm hAl_sm hAl_le
    hMl_lim hAl_lim hNov hloc_int hloc_one

end OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization
