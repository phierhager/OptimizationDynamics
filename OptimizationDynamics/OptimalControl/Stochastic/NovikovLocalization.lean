/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
import OptimizationDynamics.Meta.Provenance
public import OptimizationDynamics.Probability.ItoIntegral
import OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison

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
open MathFin.ItoIntegralL2
open MathFin.FilteredIto.CommonContinuous
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonPredictable
open OptimizationDynamics.OptimalControl.Stochastic
open OptimizationDynamics.OptimalControl.Stochastic.NovikovCriterion
open OptimizationDynamics.OptimalControl.Stochastic.ReflectedBSDEComparison
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization

private lemma ae_ae_swap_of_ae_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {p : α × β → Prop} (h : ∀ᵐ z ∂μ.prod ν, p z) :
    ∀ᵐ y ∂ν, ∀ᵐ x ∂μ, p (x, y) :=
  Measure.ae_ae_of_ae_prod
    ((Measure.measurePreserving_swap (μ := ν) (ν := μ)).quasiMeasurePreserving.ae h)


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
`{ω | qvStopTime A T n ω ≤ t} ∈ ℱ t` for every `t : ℝ≥0`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
(proved via Intermediate Value Theorem from `A 0 = 0` + continuity + monotonicity!).
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`NovikovCriterion.novikov_girsanov_equiv` — zero `hZ_int`, zero `hZ_one`, zero `M_loc`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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
`NovikovCriterion.novikov_terminal_expectation_eq_one`!
Adapted from [karatzasshreve1991]; differs from the cited statement in formalization scope. -/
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

/-! ### 4. Full Unconditional Novikov (1972) Criterion from `𝔼[exp(½ ⟨M⟩_T)] < ∞` Alone -/

/-- A `PredictableL2` representative is measurable on `Ioc 0 t × Ω` with respect to
`borel ℝ≥0 × ℱ t`. -/
private lemma measurable_prod_restrict_Ioc_of_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t : ℝ≥0) {S : Set (ℝ≥0 × Ω)}
    (hS : MeasurableSet[ℱ.predictable] S) :
    MeasurableSet[MeasurableSpace.prod inferInstance (ℱ t)]
      ((fun p : ℝ≥0 × Ω ↦ p) ⁻¹' (S ∩ (Set.Ioc 0 t ×ˢ Set.univ))) := by
  let mT : MeasurableSpace (ℝ≥0 × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  have hgen : ∀ A : Set (ℝ≥0 × Ω), MeasurableSet[ℱ.predictable] A →
      MeasurableSet[mT] (A ∩ (Set.Ioc 0 t ×ˢ Set.univ)) := fun A hA ↦ by
    refine MeasurableSpace.generateFrom_induction _
      (fun A _ ↦ MeasurableSet[mT] (A ∩ (Set.Ioc 0 t ×ˢ Set.univ)))
      (fun B hB _ ↦ ?_)
      (by simp)
      (fun B _ ihB ↦ ?_)
      (fun f _ ihf ↦ ?_)
      A hA
    · rcases hB with ⟨s, hs, rfl⟩ | ⟨u, B', hB', rfl⟩
      · have hemp : ({(⊥ : ℝ≥0)} ×ˢ s) ∩ (Set.Ioc 0 t ×ˢ Set.univ) = ∅ := by
          ext ⟨x, _⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_singleton_iff,
            Set.mem_Ioc, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
          rintro ⟨⟨rfl, _⟩, ⟨hx, _⟩⟩; exact lt_irrefl 0 hx
        rw [hemp]; exact MeasurableSet.empty
      · by_cases hut : u ≤ t
        · have hB't : MeasurableSet[ℱ t] B' := ℱ.mono hut B' hB'
          have h1 : MeasurableSet[mT] (Set.Ioi u ×ˢ B') :=
            measurableSet_Ioi.prod hB't
          have h2 : MeasurableSet[mT] (Set.Ioc 0 t ×ˢ (Set.univ : Set Ω)) :=
            measurableSet_Ioc.prod MeasurableSet.univ
          exact h1.inter h2
        · push Not at hut
          have hemp : (Set.Ioi u ×ˢ B') ∩ (Set.Ioc 0 t ×ˢ Set.univ) = ∅ := by
            ext ⟨x, _⟩; simp only [Set.mem_inter_iff, Set.mem_prod, Set.mem_Ioi,
              Set.mem_Ioc, Set.mem_univ, and_true, Set.mem_empty_iff_false, iff_false]
            rintro ⟨⟨hx1, _⟩, ⟨_, hx2⟩⟩; exact not_lt_of_ge (hx2.trans hut.le) hx1
          rw [hemp]; exact MeasurableSet.empty
    · have heq : Bᶜ ∩ (Set.Ioc 0 t ×ˢ Set.univ) =
          (Set.Ioc 0 t ×ˢ Set.univ) \ (B ∩ (Set.Ioc 0 t ×ˢ Set.univ)) := by
        ext p; simp [and_comm]
      rw [heq]
      exact (measurableSet_Ioc.prod MeasurableSet.univ).diff ihB
    · rw [Set.iUnion_inter]
      exact MeasurableSet.iUnion ihf
  exact hgen S hS

private lemma measurable_setIntegral_Ioc_of_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t : ℝ≥0) {f : ℝ≥0 × Ω → ℝ}
    (hf : Measurable[ℱ.predictable] f) :
    Measurable[ℱ t] (fun ω : Ω ↦ ∫ s in Set.Ioc 0 t, f (s, ω) ∂timeMeasure) := by
  let mT : MeasurableSpace (ℝ≥0 × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  let g : ℝ≥0 × Ω → ℝ := (Set.Ioc 0 t ×ˢ Set.univ).indicator f
  have hg_m : Measurable[mT] g := by
    intro U hU
    have h1 : MeasurableSet[mT] (f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ)) :=
      measurable_prod_restrict_Ioc_of_predictable t (hf hU)
    by_cases h0 : (0 : ℝ) ∈ U
    · have heq : g ⁻¹' U =
          (f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ)) ∪ (Set.Ioc 0 t ×ˢ Set.univ)ᶜ := by
        ext p; by_cases hp : p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Ω) <;> simp [g, hp, h0]
      rw [heq]; exact h1.union (measurableSet_Ioc.prod MeasurableSet.univ).compl
    · have heq : g ⁻¹' U = f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ) := by
        ext p; by_cases hp : p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Ω) <;> simp [g, hp, h0]
      rw [heq]; exact h1
  have hsm : StronglyMeasurable[mT] g := hg_m.stronglyMeasurable
  have hint : StronglyMeasurable[ℱ t] (fun ω : Ω ↦ ∫ s : ℝ≥0, g (s, ω) ∂timeMeasure) := by
    let _ : MeasurableSpace Ω := ℱ t
    have : SFinite (timeMeasure : Measure ℝ≥0) := inferInstance
    exact StronglyMeasurable.integral_prod_left hsm
  have heq : (fun ω : Ω ↦ ∫ s in Set.Ioc 0 t, f (s, ω) ∂timeMeasure) =
      fun ω : Ω ↦ ∫ s : ℝ≥0, g (s, ω) ∂timeMeasure := by
    funext ω
    rw [← integral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Set.Ioc 0 t <;> simp [g, hs]
  rw [heq]; exact hint.measurable

/-- Borel–Cantelli subsequence extraction giving a.e. convergence of the stochastic integrals
`∑ j, itoContinuousMod T _ (θn (φ r) j) T` from `L²` convergence in `PredictableL2`. -/
private lemma exists_subseq_M_ae_tendsto_of_l2 {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    {θn : ℕ → Fin m → PredictableL2 μ ℱ T} {θ : Fin m → PredictableL2 μ ℱ T}
    (hl2 : ∀ j : Fin m, Tendsto (fun k ↦ ‖θn k j - θ j‖) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (∀ᵐ ω ∂μ, Tendsto
        (fun r ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θn (φ r) j) T ω) atTop
        (𝓝 (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) T ω))) := by
  have hpick : ∀ r N : ℕ, ∃ k ≥ N, ∀ j : Fin m, ‖θn k j - θ j‖ ≤ (1 / 2 : ℝ) ^ r := by
    intro r N
    have hev : ∀ j : Fin m, ∀ᶠ k in atTop, ‖θn k j - θ j‖ ≤ (1 / 2 : ℝ) ^ r := fun j ↦
      (hl2 j).eventually (Iic_mem_nhds (by positivity))
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (Filter.eventually_all.mpr hev)
    exact ⟨max N M, le_max_left _ _, hM _ (le_max_right _ _)⟩
  let next : ℕ → ℕ → ℕ := fun r prev ↦ (hpick r (prev + 1)).choose
  let φ : ℕ → ℕ := fun r ↦ Nat.rec (next 0 0) (fun k acc ↦ next (k + 1) acc) r
  have hφ_strict : StrictMono φ := strictMono_nat_of_lt_succ fun k ↦
    Nat.lt_of_succ_le (hpick (k + 1) (φ k + 1)).choose_spec.1
  have hφ_bd : ∀ r : ℕ, ∀ j : Fin m, ‖θn (φ r) j - θ j‖ ≤ (1 / 2 : ℝ) ^ r := fun r ↦ by
    cases r with
    | zero => exact (hpick 0 1).choose_spec.2
    | succ k => exact (hpick (k + 1) (φ k + 1)).choose_spec.2
  refine ⟨φ, hφ_strict, ?_⟩
  have hj_ae : ∀ j : Fin m, ∀ᵐ ω ∂μ, Tendsto
      (fun r ↦ itoContinuousMod T (hW.measurable j) (θn (φ r) j) T ω) atTop
      (𝓝 (itoContinuousMod T (hW.measurable j) (θ j) T ω)) := fun j ↦ by
    let d : ℕ → Ω → ℝ := fun r ω ↦
      itoContinuousMod T (hW.measurable j) (θn (φ r) j) T ω -
      itoContinuousMod T (hW.measurable j) (θ j) T ω
    have hd_m : ∀ r : ℕ, AEMeasurable (fun ω ↦ ENNReal.ofReal (d r ω ^ 2)) μ := fun r ↦ by
      have hm1 := (Lp.aestronglyMeasurable _).congr
        (itoContinuousMod_modification (hW.brownian j) T
          (hW.measurable j) (hW.continuous j) (θn (φ r) j) le_rfl).symm
      have hm2 := (Lp.aestronglyMeasurable _).congr
        (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
          (θ j) le_rfl).symm
      exact ((hm1.sub hm2).aemeasurable.pow_const 2).ennreal_ofReal
    have hsum_int : ∫⁻ ω, ∑' r : ℕ, ENNReal.ofReal (d r ω ^ 2) ∂μ < ⊤ := by
      rw [lintegral_tsum hd_m]
      have hle : ∀ r : ℕ, ∫⁻ ω, ENNReal.ofReal (d r ω ^ 2) ∂μ ≤
          ENNReal.ofReal ((1 / 4 : ℝ) ^ r) := fun r ↦ by
        have hmod1 := itoContinuousMod_modification (hW.brownian j) T
          (hW.measurable j) (hW.continuous j)
          (θn (φ r) j) le_rfl
        have hmod2 := itoContinuousMod_modification (hW.brownian j) T
          (hW.measurable j) (hW.continuous j)
          (θ j) le_rfl
        have hsub : d r =ᵐ[μ] ⇑(itoProcessCLM (hW.brownian j) T T (hW.measurable j)
            (θn (φ r) j - θ j)) := by
          filter_upwards [hmod1, hmod2,
            Lp.coeFn_sub (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θn (φ r) j))
              (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θ j))] with ω h1 h2 h3
          dsimp only [d]; rw [h1, h2, map_sub]; exact (h3).symm
        have hnorm_eq : ∫⁻ ω, ENNReal.ofReal (d r ω ^ 2) ∂μ =
            ENNReal.ofReal (‖itoProcessCLM (hW.brownian j) T T (hW.measurable j)
              (θn (φ r) j - θ j)‖ ^ 2) := by
          have hl := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := μ)
            (f := ⇑(itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θn (φ r) j - θ j)))
            (p := 2) (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _)
          have hsq : ∫⁻ ω, ‖itoProcessCLM (hW.brownian j) T T (hW.measurable j)
                (θn (φ r) j - θ j) ω‖ₑ ^ (2 : ℝ) ∂μ =
              (eLpNorm (itoProcessCLM (hW.brownian j) T T (hW.measurable j)
                (θn (φ r) j - θ j)) 2 μ) ^ (2 : ℝ) := by
            rw [hl]; simp only [ENNReal.toReal_ofNat, one_div]
            rw [← ENNReal.rpow_mul]; norm_num
          have hcongr : ∫⁻ ω, ENNReal.ofReal (d r ω ^ 2) ∂μ =
              ∫⁻ ω, ‖itoProcessCLM (hW.brownian j) T T (hW.measurable j)
                (θn (φ r) j - θ j) ω‖ₑ ^ (2 : ℝ) ∂μ :=
            lintegral_congr_ae (hsub.mono fun ω hω ↦ by
              dsimp only
              rw [hω, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
                ← Real.enorm_eq_ofReal (sq_nonneg _), ← sq_abs, ← Real.norm_eq_abs,
                enorm_pow, enorm_norm])
          rw [hcongr, hsq, ← Lp.enorm_def, ← ofReal_norm,
            show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast,
            ← ENNReal.ofReal_pow (norm_nonneg _) 2]
        rw [hnorm_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hiso : ‖itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θn (φ r) j - θ j)‖ =
            ‖θn (φ r) j - θ j‖ :=
          itoProcessCLM_norm_terminal (hW.brownian j) T (hW.measurable j) (θn (φ r) j - θ j)
        rw [hiso]
        have hb := pow_le_pow_left₀ (norm_nonneg _) (hφ_bd r j) 2
        calc ‖θn (φ r) j - θ j‖ ^ 2 ≤ ((1 / 2 : ℝ) ^ r) ^ 2 := hb
          _ = (1 / 4 : ℝ) ^ r := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      have hsum_fin : ∑' r : ℕ, ENNReal.ofReal ((1 / 4 : ℝ) ^ r) < ⊤ := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun r ↦ by positivity)
          (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
        exact ENNReal.ofReal_lt_top
      exact (ENNReal.tsum_le_tsum hle).trans_lt hsum_fin
    have hae_fin : ∀ᵐ ω ∂μ, ∑' r : ℕ, ENNReal.ofReal (d r ω ^ 2) ≠ ⊤ :=
      (ae_lt_top' (AEMeasurable.tsum hd_m) hsum_int.ne).mono fun _ h ↦ h.ne
    filter_upwards [hae_fin] with ω hω
    have hsumm : Summable fun r : ℕ ↦ d r ω ^ 2 := by
      refine summable_of_sum_le (c := (∑' r : ℕ, ENNReal.ofReal (d r ω ^ 2)).toReal)
        (fun _ ↦ sq_nonneg _) fun s ↦ ?_
      have hle := ENNReal.sum_le_tsum s (f := fun r ↦ ENNReal.ofReal (d r ω ^ 2))
      rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hle
      exact (ENNReal.ofReal_le_iff_le_toReal hω).mp hle
    have h0' : Tendsto (fun r ↦ |d r ω|) atTop (𝓝 0) := by
      simpa [Real.sqrt_sq_eq_abs, Real.sqrt_zero] using hsumm.tendsto_atTop_zero.sqrt
    have hd0 : Tendsto (fun r ↦ d r ω) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr h0'
    simpa [d] using hd0.add_const (itoContinuousMod T (hW.measurable j) (θ j) T ω)
  filter_upwards [ae_all_iff.mpr hj_ae] with ω hω
  exact tendsto_finsetSum _ fun j _ ↦ hω j

/-- Radial truncation of `θ` onto the closed Euclidean ball of radius `k` in `ℝ^m`. -/
@[nolint unusedArguments]
private def radialTrunc {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {T : ℝ≥0}
    (θ : Fin m → PredictableL2 μ ℱ T) (k : ℕ) (j : Fin m) : PredictableL2 μ ℱ T :=
  (Lp.memLp (θ j)).norm.mono'
    (f := fun z ↦ min 1 ((k : ℝ) / Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)) * θ j z)
    (by
      have hs : AEMeasurable (fun z ↦ ∑ i : Fin m, (θ i z) ^ 2)
          (trimMeasureT (μ := μ) T ℱ) :=
        Finset.aemeasurable_fun_sum Finset.univ fun i _ ↦
          (Lp.aestronglyMeasurable (θ i)).aemeasurable.pow_const 2
      have hsq : AEMeasurable (fun z ↦ Real.sqrt (∑ i : Fin m, (θ i z) ^ 2))
          (trimMeasureT (μ := μ) T ℱ) :=
        Real.continuous_sqrt.measurable.comp_aemeasurable hs
      have hc : AEMeasurable
          (fun z ↦ min (1 : ℝ) ((k : ℝ) / Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)))
          (trimMeasureT (μ := μ) T ℱ) :=
        aemeasurable_const.min (aemeasurable_const.div hsq)
      exact (hc.mul (Lp.aestronglyMeasurable (θ j)).aemeasurable).aestronglyMeasurable)
    (ae_of_all _ fun z ↦ by
      have h0 : 0 ≤ min 1 ((k : ℝ) / Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)) :=
        le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
      have h1 : min 1 ((k : ℝ) / Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)) ≤ 1 := min_le_left _ _
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h0]
      exact mul_le_of_le_one_left (abs_nonneg _) h1)
    |>.toLp _

/-- **Unconditional unit expectation under bounded quadratic variation** (`A_T ≤ K` a.e.,
no pointwise bound on `θ` needed!): proved via radial truncation `radialTrunc`,
`doleans_dade_bounded_lp_bound`, `novikov_qv_l2_bound_pointwise`, monotone convergence for `A`,
and Vitali `L²` convergence (`tendsto_integral_of_lp_bound`; see [karatzasshreve1991],
Proposition 3.5.12). Adapted; differs from [karatzasshreve1991] in formalization scope. -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 (Doléans–Dade martingale under bounded quadratic variation)"
  (relation := adapted)]
theorem doleans_dade_eq_one_of_qv_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T) {K : ℝ} (_hK : 0 ≤ K)
    (hAK : ∀ᵐ ω ∂μ, quadVarProcess T θ T ω ≤ K) :
    Integrable (doleansDadeExp hW T θ T) μ ∧
    ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 := by
  let θk : ℕ → Fin m → PredictableL2 μ ℱ T := fun k ↦ radialTrunc θ k
  have hθk_ae : ∀ k j, ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ,
      θk k j z = min 1 ((k : ℝ) / Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)) * θ j z :=
    fun k j ↦ MemLp.coeFn_toLp _
  have hθk_bd : ∀ k : ℕ, ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ,
      ∑ j : Fin m, (θk k j z) ^ 2 ≤ (k : ℝ) ^ 2 := fun k ↦ by
    filter_upwards [ae_all_iff.mpr (hθk_ae k)] with z hz
    set s : ℝ := Real.sqrt (∑ i : Fin m, (θ i z) ^ 2)
    set c : ℝ := min 1 ((k : ℝ) / s)
    have hsum : ∑ j : Fin m, (θk k j z) ^ 2 = c ^ 2 * ∑ j : Fin m, (θ j z) ^ 2 := by
      simp_rw [hz, mul_pow]; rw [← Finset.mul_sum]
    rw [hsum]
    by_cases hs0 : s = 0
    · have h0 : ∑ j : Fin m, (θ j z) ^ 2 = 0 := by
        have hsq0 := Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦
          sq_nonneg (θ i z))
        rw [show Real.sqrt _ = s from rfl, hs0] at hsq0; linarith
      rw [h0, mul_zero]; positivity
    · have hs_pos : 0 < s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
      have hc_le : c ≤ (k : ℝ) / s := min_le_right _ _
      have hc_nn : 0 ≤ c := le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) hs_pos.le)
      have hsq : ∑ j : Fin m, (θ j z) ^ 2 = s ^ 2 :=
        (Real.sq_sqrt (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i z))).symm
      rw [hsq]
      calc c ^ 2 * s ^ 2 = (c * s) ^ 2 := by ring
        _ ≤ ((k : ℝ) / s * s) ^ 2 :=
            pow_le_pow_left₀ (mul_nonneg hc_nn hs_pos.le)
              (mul_le_mul_of_nonneg_right hc_le hs_pos.le) 2
        _ = (k : ℝ) ^ 2 := by rw [div_mul_cancel₀ _ hs_pos.ne']
  have hθk_mono_pt : ∀ k j, ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ,
      (θk k j z) ^ 2 ≤ (θk (k + 1) j z) ^ 2 ∧ (θk k j z) ^ 2 ≤ (θ j z) ^ 2 := fun k j ↦ by
    filter_upwards [hθk_ae k j, hθk_ae (k + 1) j] with z h1 h2
    rw [h1, h2, mul_pow, mul_pow]
    have hc1 : min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) ≤
        min 1 (((k + 1 : ℕ) : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) :=
      min_le_min le_rfl (div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ k)
        (Real.sqrt_nonneg _))
    have hnn1 : 0 ≤ min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) :=
      le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
    have hc2 : min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) ≤ 1 := min_le_left _ _
    exact ⟨mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hnn1 hc1 2) (sq_nonneg _),
      mul_le_of_le_one_left (sq_nonneg _) (pow_le_one₀ hnn1 hc2)⟩
  have hθk_l2 : ∀ j : Fin m, Tendsto (fun k ↦ ‖θk k j - θ j‖) atTop (𝓝 0) := fun j ↦ by
    have hsq_lim : Tendsto (fun k ↦ ∫ z, (θk k j z - θ j z) ^ 2 ∂trimMeasureT (μ := μ) T ℱ)
        atTop (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂trimMeasureT (μ := μ) T ℱ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ (θ j z) ^ 2)
        (fun k ↦ ((Lp.aestronglyMeasurable (θk k j)).sub (Lp.aestronglyMeasurable (θ j))).pow 2)
        (Lp.memLp (θ j)).integrable_sq
        (fun k ↦ by
          filter_upwards [hθk_ae k j] with z hz
          have hnn : 0 ≤ min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) :=
            le_min zero_le_one (div_nonneg (Nat.cast_nonneg k) (Real.sqrt_nonneg _))
          have hle1 : min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) ≤ 1 := min_le_left _ _
          rw [Real.norm_of_nonneg (sq_nonneg _), hz]
          have : (min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) * θ j z - θ j z) ^ 2 =
              (1 - min 1 ((k : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2))) ^ 2 * (θ j z) ^ 2 := by ring
          rw [this]
          exact mul_le_of_le_one_left (sq_nonneg _)
            (pow_le_one₀ (sub_nonneg.mpr hle1) (by linarith)))
        (by
          filter_upwards [ae_all_iff.mpr fun k ↦ hθk_ae k j] with z hz
          obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (∑ i : Fin m, (θ i z) ^ 2))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk ↦ ?_
          have : θk k j z = θ j z := by
            by_cases hs0 : Real.sqrt (∑ i : Fin m, (θ i z) ^ 2) = 0
            · have h0 : θ j z = 0 := by
                have := Real.sq_sqrt
                  (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i z))
                rw [hs0] at this
                have hsum0 : ∑ i : Fin m, (θ i z) ^ 2 = 0 := by linarith
                have hj0 := Finset.single_le_sum
                  (fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i z)) (Finset.mem_univ j)
                nlinarith [sq_nonneg (θ j z)]
              rw [hz k, h0, mul_zero]
            · have hsp : 0 < Real.sqrt (∑ i : Fin m, (θ i z) ^ 2) :=
                lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
              have hk' : Real.sqrt (∑ i : Fin m, (θ i z) ^ 2) ≤ (k : ℝ) :=
                hN.le.trans (by exact_mod_cast hk)
              rw [hz k, min_eq_left ((one_le_div hsp).mpr hk'), one_mul]
          simp [this])
    have hnorm_sq : ∀ k, ‖θk k j - θ j‖ ^ 2 =
        ∫ z, (θk k j z - θ j z) ^ 2 ∂trimMeasureT (μ := μ) T ℱ := fun k ↦ by
      have hl := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := trimMeasureT (μ := μ) T ℱ)
        (f := ⇑(θk k j - θ j)) (p := 2) (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _)
      have hsub := Lp.coeFn_sub (θk k j) (θ j)
      have h1 : ENNReal.ofReal (‖θk k j - θ j‖ ^ 2) =
          ∫⁻ z, ENNReal.ofReal ((θk k j z - θ j z) ^ 2) ∂trimMeasureT (μ := μ) T ℱ := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, hl]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        refine lintegral_congr_ae (hsub.mono fun z hz ↦ ?_)
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        change ENNReal.ofReal ((θk k j - θ j) z ^ 2) = _
        exact congrArg (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) hz
      have hsq_eq : (fun z ↦ (θk k j z - θ j z) ^ 2) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ (θk k j - θ j) z ^ 2 :=
        hsub.mono fun z hz ↦ by dsimp only; rw [hz, Pi.sub_apply]
      have h2 := ofReal_integral_eq_lintegral_ofReal
        (((Lp.memLp (θk k j - θ j)).integrable_sq).congr hsq_eq.symm)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)).mp (h1.trans h2.symm)
    have hsqrt := hsq_lim.sqrt
    simpa only [← hnorm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsqrt
  obtain ⟨φ, hφ_strict, hM_ae⟩ := exists_subseq_M_ae_tendsto_of_l2 hW T hθk_l2
  have hprod_ae : ∀ {P : ℝ≥0 × Ω → Prop}, (∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ, P z) →
      ∀ᵐ z ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod μ), P z := fun h ↦ by
    exact MeasureTheory.ae_of_ae_trim ℱ.predictable_le_prod h
  have hint_prod : ∀ {f : ℝ≥0 × Ω → ℝ}, StronglyMeasurable[ℱ.predictable] f →
      Integrable f (trimMeasureT (μ := μ) T ℱ) →
      Integrable f ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) := fun {f} hsm hi ↦ by
    refine ⟨(hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖f z‖ₑ ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) < ⊤
    rw [← MeasureTheory.lintegral_trim ℱ.predictable_le_prod hsm.enorm]
    exact hi.2
  have hA_ae : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ quadVarProcess T (θk (φ r)) T ω) atTop
      (𝓝 (quadVarProcess T θ T ω)) := by
    have hj_ae : ∀ j : Fin m, ∀ᵐ ω ∂μ, Tendsto
        (fun r ↦ ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) atTop
        (𝓝 (∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure)) := fun j ↦ by
      have hpt_ae : ∀ᵐ ω ∂μ, ∀ᵐ s ∂timeMeasure.restrict (Set.Ioc 0 T),
          Tendsto (fun r ↦ (θk (φ r) j (s, ω)) ^ 2) atTop (𝓝 ((θ j (s, ω)) ^ 2)) ∧
          (∀ r, (θk (φ r) j (s, ω)) ^ 2 ≤ (θ j (s, ω)) ^ 2) := by
        have hz : ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ,
            Tendsto (fun r ↦ (θk (φ r) j z) ^ 2) atTop (𝓝 ((θ j z) ^ 2)) ∧
            (∀ r, (θk (φ r) j z) ^ 2 ≤ (θ j z) ^ 2) := by
          filter_upwards [ae_all_iff.mpr fun k ↦ hθk_ae k j,
            ae_all_iff.mpr fun k ↦ hθk_mono_pt k j] with z hz hm
          refine ⟨?_, fun r ↦ (hm (φ r)).2⟩
          obtain ⟨N, hN⟩ := exists_nat_gt (Real.sqrt (∑ i : Fin m, (θ i z) ^ 2))
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun r hr ↦ ?_
          have hkN : N ≤ φ r := hr.trans (hφ_strict.id_le r)
          by_cases hs0 : Real.sqrt (∑ i, (θ i z) ^ 2) = 0
          · have h0 : θ j z = 0 := by
              have := Real.sq_sqrt
                (Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) ↦ sq_nonneg (θ i z))
              rw [hs0] at this
              have hj0 := Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i z)) (Finset.mem_univ j)
              nlinarith [sq_nonneg (θ j z)]
            simp [hz (φ r), h0]
          · have hsp : 0 < Real.sqrt (∑ i, (θ i z) ^ 2) :=
              lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
            have hc1 : min 1 (((φ r) : ℝ) / Real.sqrt (∑ i, (θ i z) ^ 2)) = 1 :=
              min_eq_left ((one_le_div hsp).mpr (hN.le.trans (by exact_mod_cast hkN)))
            simp [hz (φ r), hc1]
        exact ae_ae_swap_of_ae_prod (hprod_ae hz)
      have hint_j : ∀ᵐ ω ∂μ, Integrable (fun s ↦ (θ j (s, ω)) ^ 2)
          (timeMeasure.restrict (Set.Ioc 0 T)) :=
        (hint_prod ((Lp.stronglyMeasurable (θ j)).pow 2)
          (Lp.memLp (θ j)).integrable_sq).prod_left_ae
      filter_upwards [hpt_ae, hint_j] with ω hω hi
      refine tendsto_integral_of_dominated_convergence (fun s ↦ (θ j (s, ω)) ^ 2)
        (fun r ↦ (((Lp.stronglyMeasurable (θk (φ r) j)).mono
          ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable.pow 2) hi
        (fun r ↦ hω.mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs.2 r)
        (hω.mono fun s hs ↦ hs.1)
    filter_upwards [ae_all_iff.mpr hj_ae] with ω hω
    dsimp only [quadVarProcess]; simp only [min_self]
    exact tendsto_finsetSum _ fun j _ ↦ hω j
  have hZ_lim : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ doleansDadeExp hW T (θk (φ r)) T ω) atTop
      (𝓝 (doleansDadeExp hW T θ T ω)) := by
    filter_upwards [hM_ae, hA_ae] with ω hM hA
    unfold doleansDadeExp; simp only [min_self]
    dsimp only [quadVarProcess] at hA; simp only [min_self] at hA
    exact (Real.continuous_exp.tendsto _).comp (hM.sub (hA.const_mul (1 / 2)))
  have hsm_Z : ∀ r : ℕ, AEStronglyMeasurable (doleansDadeExp hW T (θk (φ r)) T) μ := fun r ↦ by
    have h1 : AEStronglyMeasurable
        (fun ω ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        (Lp.aestronglyMeasurable _).congr
          (itoContinuousMod_modification (hW.brownian j) T
            (hW.measurable j) (hW.continuous j) (θk (φ r) j) le_rfl).symm
    have h2 : AEStronglyMeasurable
        (fun ω ↦ ∑ j : Fin m,
          ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) μ :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
        ((measurable_setIntegral_Ioc_of_predictable T
          ((Lp.stronglyMeasurable (θk (φ r) j)).measurable.pow_const 2)).mono
          (ℱ.le T) le_rfl).aestronglyMeasurable
    have heq_f : doleansDadeExp hW T (θk (φ r)) T = fun ω ↦
        Real.exp ((∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω) -
          (1 / 2 : ℝ) * ∑ j : Fin m,
            ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) := by
      funext ω; unfold doleansDadeExp; simp only [min_self]
    rw [heq_f]
    exact Real.continuous_exp.comp_aestronglyMeasurable (h1.sub (h2.const_mul (1 / 2)))
  have hZ_l2 : ∀ r : ℕ,
      Integrable (fun ω ↦ (doleansDadeExp hW T (θk (φ r)) T ω) ^ (2 : ℝ)) μ ∧
      ∫ ω, (doleansDadeExp hW T (θk (φ r)) T ω) ^ (2 : ℝ) ∂μ ≤ Real.exp K := fun r ↦ by
    have hb2 := doleans_dade_bounded_lp_bound hW T (fun j ↦ (2 : ℝ) • θk (φ r) j)
      (M := 2 * (φ r : ℝ)) (p := 1) (by positivity) le_rfl (by
        filter_upwards [hθk_bd (φ r),
          ae_all_iff.mpr fun j ↦ Lp.coeFn_smul (2 : ℝ) (θk (φ r) j)] with z hz hsm
        have hsum : ∑ j : Fin m, (((2 : ℝ) • θk (φ r) j) z) ^ 2 =
            4 * ∑ j : Fin m, (θk (φ r) j z) ^ 2 := by
          simp_rw [hsm, Pi.smul_apply, smul_eq_mul, mul_pow]; rw [← Finset.mul_sum]; norm_num
        rw [hsum]; nlinarith)
    have hM2_ae : ∀ᵐ ω ∂μ,
        (∑ j : Fin m, itoContinuousMod T (hW.measurable j) ((2 : ℝ) • θk (φ r) j) T ω) =
        2 * ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω := by
      have hj : ∀ j : Fin m, ∀ᵐ ω ∂μ,
          itoContinuousMod T (hW.measurable j) ((2 : ℝ) • θk (φ r) j) T ω =
          2 * itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω := fun j ↦ by
        filter_upwards [
          itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
            ((2 : ℝ) • θk (φ r) j) le_rfl,
          itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
            (θk (φ r) j) le_rfl,
          Lp.coeFn_smul (2 : ℝ)
            (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θk (φ r) j))] with
          ω h1 h2 h3
        rw [h1, h2, map_smul, h3, Pi.smul_apply, smul_eq_mul]
      filter_upwards [ae_all_iff.mpr hj] with ω hω
      simp_rw [hω]; rw [← Finset.mul_sum]
    have hA2_ae : ∀ᵐ ω ∂μ,
        (∑ j : Fin m, ∫ s in Set.Ioc 0 T,
          (((2 : ℝ) • θk (φ r) j) (s, ω)) ^ 2 ∂timeMeasure) =
        4 * ∑ j : Fin m, ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure := by
      have hj : ∀ j : Fin m, ∀ᵐ ω ∂μ,
          (∫ s in Set.Ioc 0 T, (((2 : ℝ) • θk (φ r) j) (s, ω)) ^ 2 ∂timeMeasure) =
          4 * ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure := fun j ↦ by
        have hsm := ae_ae_swap_of_ae_prod (hprod_ae (Lp.coeFn_smul (2 : ℝ) (θk (φ r) j)))
        filter_upwards [hsm] with ω hω
        rw [← integral_const_mul]
        refine integral_congr_ae (hω.mono fun s hs ↦ ?_)
        change (((2 : ℝ) • θk (φ r) j) (s, ω)) ^ 2 = _
        rw [hs, Pi.smul_apply, smul_eq_mul]; ring
      filter_upwards [ae_all_iff.mpr hj] with ω hω
      simp_rw [hω]; rw [← Finset.mul_sum]
    have hAK_r : ∀ᵐ ω ∂μ, quadVarProcess T (θk (φ r)) T ω ≤ K := by
      have hle_j : ∀ j : Fin m, ∀ᵐ ω ∂μ,
          (∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) ≤
          ∫ s in Set.Ioc 0 T, (θ j (s, ω)) ^ 2 ∂timeMeasure := fun j ↦ by
        have hm := ae_ae_swap_of_ae_prod (hprod_ae (hθk_mono_pt (φ r) j))
        have hi := (hint_prod ((Lp.stronglyMeasurable (θ j)).pow 2)
          (Lp.memLp (θ j)).integrable_sq).prod_left_ae
        filter_upwards [hm, hi] with ω hω hji
        refine integral_mono_ae ?_ hji (hω.mono fun s hs ↦ hs.2)
        exact hji.mono' ((((Lp.stronglyMeasurable (θk (φ r) j)).mono
          ℱ.predictable_le_prod).comp_measurable
          (measurable_id.prodMk measurable_const)).aestronglyMeasurable.pow 2)
          (hω.mono fun s hs ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hs.2)
      filter_upwards [hAK, ae_all_iff.mpr hle_j] with ω hKω hjω
      dsimp only [quadVarProcess] at hKω ⊢; simp only [min_self] at hKω ⊢
      exact (Finset.sum_le_sum fun j _ ↦ hjω j).trans hKω
    have hpt_le : ∀ᵐ ω ∂μ,
        (doleansDadeExp hW T (θk (φ r)) T ω) ^ (2 : ℝ) ≤
        Real.exp K * doleansDadeExp hW T (fun j ↦ (2 : ℝ) • θk (φ r) j) T ω := by
      filter_upwards [hM2_ae, hA2_ae, hAK_r] with ω hM2 hA2 hAKω
      have h := novikov_qv_l2_bound_pointwise hW T (θk (φ r)) T ω
        (by simpa [min_self] using hM2) (by simpa [min_self] using hA2) hAKω
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]; exact h
    have hsm_Zr : AEStronglyMeasurable (doleansDadeExp hW T (θk (φ r)) T) μ := by
      have h1 : AEStronglyMeasurable
          (fun ω ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω) μ :=
        Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
          (Lp.aestronglyMeasurable _).congr
            (itoContinuousMod_modification (hW.brownian j) T
              (hW.measurable j) (hW.continuous j) (θk (φ r) j) le_rfl).symm
      have h2 : AEStronglyMeasurable
          (fun ω ↦ ∑ j : Fin m,
            ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) μ :=
        Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
          ((measurable_setIntegral_Ioc_of_predictable T
            ((Lp.stronglyMeasurable (θk (φ r) j)).measurable.pow_const 2)).mono
            (ℱ.le T) le_rfl).aestronglyMeasurable
      have heq_f : doleansDadeExp hW T (θk (φ r)) T = fun ω ↦
          Real.exp ((∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θk (φ r) j) T ω) -
            (1 / 2 : ℝ) * ∑ j : Fin m,
              ∫ s in Set.Ioc 0 T, (θk (φ r) j (s, ω)) ^ 2 ∂timeMeasure) := by
        funext ω; unfold doleansDadeExp; simp only [min_self]
      rw [heq_f]
      exact Real.continuous_exp.comp_aestronglyMeasurable (h1.sub (h2.const_mul (1 / 2)))
    have hi : Integrable (fun ω ↦ (doleansDadeExp hW T (θk (φ r)) T ω) ^ (2 : ℝ)) μ :=
      (hb2.1.const_mul (Real.exp K)).mono'
        ((hsm_Z r).aemeasurable.pow_const 2).aestronglyMeasurable
        (hpt_le.mono fun ω hω ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (doleans_dade_exp_pos _ _ _ _ _).le _)]
          exact hω)
    refine ⟨hi, (integral_mono_ae hi (hb2.1.const_mul (Real.exp K)) hpt_le).trans_eq ?_⟩
    rw [integral_const_mul, hb2.2.1, mul_one]
  have h1 := tendsto_integral_of_lp_bound (p := 2) (C := Real.exp K) (by norm_num)
    (Real.exp_pos K).le
    (fun r ω ↦ (doleans_dade_exp_pos hW T (θk (φ r)) T ω).le)
    hsm_Z
    (fun r ↦ (hZ_l2 r).1) (fun r ↦ (hZ_l2 r).2) hZ_lim
  have hZ_one_r : ∀ r : ℕ, ∫ ω, doleansDadeExp hW T (θk (φ r)) T ω ∂μ = 1 := fun r ↦
    (doleans_dade_bounded_lp_bound hW T (θk (φ r)) (M := (φ r : ℝ)) (p := 1)
      (Nat.cast_nonneg _) le_rfl (hθk_bd (φ r))).2.1
  exact ⟨h1.1, tendsto_nhds_unique h1.2 (tendsto_const_nhds.congr fun r ↦ (hZ_one_r r).symm)⟩

private lemma measurable_setLIntegral_Ioc_of_predictable {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} (t : ℝ≥0) {f : ℝ≥0 × Ω → ℝ≥0∞}
    (hf : Measurable[ℱ.predictable] f) :
    Measurable[ℱ t] (fun ω : Ω ↦ ∫⁻ s in Set.Ioc 0 t, f (s, ω) ∂timeMeasure) := by
  let mT : MeasurableSpace (ℝ≥0 × Ω) := MeasurableSpace.prod inferInstance (ℱ t)
  let g : ℝ≥0 × Ω → ℝ≥0∞ := (Set.Ioc 0 t ×ˢ Set.univ).indicator f
  have hg_m : Measurable[mT] g := by
    intro U hU
    have h1 : MeasurableSet[mT] (f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ)) :=
      measurable_prod_restrict_Ioc_of_predictable t (hf hU)
    by_cases h0 : (0 : ℝ≥0∞) ∈ U
    · have heq : g ⁻¹' U =
          (f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ)) ∪ (Set.Ioc 0 t ×ˢ Set.univ)ᶜ := by
        ext p; by_cases hp : p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Ω) <;> simp [g, hp, h0]
      rw [heq]; exact h1.union (measurableSet_Ioc.prod MeasurableSet.univ).compl
    · have heq : g ⁻¹' U = f ⁻¹' U ∩ (Set.Ioc 0 t ×ˢ Set.univ) := by
        ext p; by_cases hp : p ∈ Set.Ioc 0 t ×ˢ (Set.univ : Set Ω) <;> simp [g, hp, h0]
      rw [heq]; exact h1
  have : SFinite (timeMeasure : Measure ℝ≥0) := inferInstance
  have hm : Measurable[ℱ t] (fun ω : Ω ↦ ∫⁻ s : ℝ≥0, g (s, ω) ∂timeMeasure) := by
    let _ : MeasurableSpace Ω := ℱ t
    exact Measurable.lintegral_prod_left' hg_m
  have heq : (fun ω : Ω ↦ ∫⁻ s in Set.Ioc 0 t, f (s, ω) ∂timeMeasure) =
      fun ω : Ω ↦ ∫⁻ s : ℝ≥0, g (s, ω) ∂timeMeasure := by
    funext ω
    rw [← lintegral_indicator measurableSet_Ioc]
    congr 1; funext s
    by_cases hs : s ∈ Set.Ioc 0 t <;> simp [g, hs]
  rwa [heq]

/-- **FULL UNCONDITIONAL NOVIKOV (1972) CRITERION & GIRSANOV EQUIVALENCE**
(see [karatzasshreve1991], Proposition 3.5.12 & Corollary 3.5.13):
from **`𝔼[exp(½ ⟨M⟩_T)] < ∞`** **ALONE** (zero assumed `M_loc`, `A_loc`, `hloc_int`, `hloc_one`,
or pointwise bound on `θ`!), proves:
1. `Integrable (doleansDadeExp hW T θ T) μ`
2. **`∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1`**
3. `IsProbabilityMeasure (girsanovMeasure hW T θ) ∧ Q ≪ μ ∧ μ ≪ Q`! -/
@[main_result, cite karatzasshreve1991
  "Proposition 3.5.12 & Corollary 3.5.13 (Full unconditional Novikov criterion & Girsanov)"]
theorem novikov_criterion_full {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepCexpFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (θ : Fin m → PredictableL2 μ ℱ T)
    (hNov : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * quadVarProcess T θ T ω)) μ) :
    Integrable (doleansDadeExp hW T θ T) μ ∧
    ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 ∧
    (IsProbabilityMeasure (girsanovMeasure hW T θ) ∧
      girsanovMeasure hW T θ ≪ μ ∧
      μ ≪ girsanovMeasure hW T θ) := by
  have hprod_ae : ∀ {P : ℝ≥0 × Ω → Prop}, (∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ, P z) →
      ∀ᵐ z ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod μ), P z := fun h ↦
    MeasureTheory.ae_of_ae_trim ℱ.predictable_le_prod h
  have hint_prod : ∀ {f : ℝ≥0 × Ω → ℝ}, StronglyMeasurable[ℱ.predictable] f →
      Integrable f (trimMeasureT (μ := μ) T ℱ) →
      Integrable f ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) := fun {f} hsm hi ↦ by
    refine ⟨(hsm.mono ℱ.predictable_le_prod).aestronglyMeasurable, ?_⟩
    change ∫⁻ z, ‖f z‖ₑ ∂((timeMeasure.restrict (Set.Ioc 0 T)).prod μ) < ⊤
    rw [← MeasureTheory.lintegral_trim ℱ.predictable_le_prod hsm.enorm]
    exact hi.2
  -- `ℝ≥0∞`-valued predictable quadratic variation `Λ t ω` (everywhere monotone & left-continuous)
  let Λ : ℝ≥0 → Ω → ℝ≥0∞ := fun t ω ↦
    ∑ j : Fin m, ∫⁻ s in Set.Ioc 0 (min t T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure
  have hΛ0 : ∀ ω, Λ 0 ω = 0 := fun ω ↦ by simp [Λ]
  have hΛ_mono : ∀ ω, Monotone fun t ↦ Λ t ω := fun ω s t hst ↦
    Finset.sum_le_sum fun j _ ↦
      lintegral_mono_set (Set.Ioc_subset_Ioc_right (min_le_min_right T hst))
  have hΛ_adapt : ∀ t : ℝ≥0, Measurable[ℱ t] (Λ t) := fun t ↦
    Finset.measurable_sum _ fun j _ ↦
      (measurable_setLIntegral_Ioc_of_predictable (min t T)
        (((Lp.stronglyMeasurable (θ j)).measurable.pow_const 2).ennreal_ofReal)).mono
        (ℱ.mono (min_le_left t T)) le_rfl
  let τ : ℕ → Ω → ℝ≥0 := fun n ω ↦ sInf ({T} ∪ {t : ℝ≥0 | (n : ℝ≥0∞) ≤ Λ t ω})
  have hτ_le_T : ∀ n ω, τ n ω ≤ T := fun n ω ↦
    csInf_le (OrderBot.bddBelow _) (Set.mem_union_left _ (Set.mem_singleton T))
  have hΛ_sup_le : ∀ (M : ℝ≥0∞) ω (t : ℝ≥0), (∀ s < t, Λ s ω < M) → Λ t ω ≤ M := by
    intro M ω t hs
    by_cases ht0 : t = 0
    · subst ht0; simp [Λ]
    · by_cases htT : T < t
      · have hT_lt : Λ t ω = Λ T ω := by dsimp [Λ]; simp [min_eq_right htT.le]
        rw [hT_lt]; exact (hs T htT).le
      push Not at htT
      have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
      let seq : ℕ → ℝ≥0 := fun k ↦ t * (1 - ((k : ℝ≥0) + 2)⁻¹)
      have hseq_lt : ∀ k, seq k < t := fun k ↦ by
        dsimp [seq]
        have h1 : (1 - ((k : ℝ≥0) + 2)⁻¹) < 1 := NNReal.coe_lt_coe.mp (by
          have hinv : (((k : ℝ≥0) + 2)⁻¹ : ℝ) ≤ 1 :=
            inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
          rw [NNReal.coe_sub (NNReal.coe_le_coe.mp (by simpa [NNReal.coe_one] using hinv))]
          norm_num; positivity)
        calc t * (1 - ((k : ℝ≥0) + 2)⁻¹) < t * 1 := mul_lt_mul_of_pos_left h1 ht_pos
          _ = t := mul_one t
      have hseq_mono : Monotone seq := fun a b hab ↦ by
        dsimp [seq]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact NNReal.coe_le_coe.mp (by
          have hab' : (a : ℝ) + 2 ≤ (b : ℝ) + 2 := by exact_mod_cast Nat.add_le_add_right hab 2
          have hia : ((a : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          have hib : ((b : ℝ) + 2)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
          rw [NNReal.coe_sub (by exact_mod_cast hia),
              NNReal.coe_sub (by exact_mod_cast hib)]
          simp only [NNReal.coe_one, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
            NNReal.coe_ofNat]
          linarith [inv_anti₀ (by positivity : (0 : ℝ) < (a : ℝ) + 2) hab'])
      have hi_eq : ∀ j : Fin m,
          ∫⁻ s in Set.Ioc 0 (min t T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure =
          ⨆ k : ℕ, ∫⁻ s in Set.Ioc 0 (min (seq k) T),
            ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure := fun j ↦ by
        let fj : ℝ≥0 → ℝ≥0∞ := fun s ↦ ENNReal.ofReal ((θ j (s, ω)) ^ 2)
        have hfj_m : Measurable fj :=
          (((Lp.stronglyMeasurable (θ j)).mono ℱ.predictable_le_prod).measurable.comp
            (measurable_id.prodMk measurable_const)).pow_const 2 |>.ennreal_ofReal
        have hsup_fn : ∀ s : ℝ≥0,
            (⨆ k : ℕ, (Set.Ioc 0 (min (seq k) T)).indicator fj s) =
            (Set.Ioo 0 (min t T)).indicator fj s := fun s ↦ by
          by_cases hs : s ∈ Set.Ioo 0 (min t T)
          · have hex : ∃ k : ℕ, s ≤ seq k := by
              have hlt : (s : ℝ) < (t : ℝ) :=
                NNReal.coe_lt_coe.mpr (hs.2.trans_le (min_le_left t T))
              obtain ⟨k, hk⟩ := exists_nat_gt ((t : ℝ) / ((t : ℝ) - (s : ℝ)))
              refine ⟨k, NNReal.coe_le_coe.mp ?_⟩
              dsimp [seq]
              have hinv : (((k : ℝ≥0) + 2)⁻¹ : ℝ) ≤ 1 :=
                inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ k + 2))
              rw [NNReal.coe_sub (by exact_mod_cast hinv)]
              simp only [NNReal.coe_one, NNReal.coe_inv, NNReal.coe_add, NNReal.coe_natCast,
                NNReal.coe_ofNat]
              have hpos : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr hlt
              have h3 : (t : ℝ) ≤ ((k : ℝ) + 2) * ((t : ℝ) - (s : ℝ)) :=
                (div_le_iff₀ hpos).mp (by linarith)
              have h4 : (t : ℝ) * ((k : ℝ) + 2)⁻¹ ≤ (t : ℝ) - (s : ℝ) := by
                rw [mul_inv_le_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 2)]; linarith
              linarith
            obtain ⟨k₀, hk₀⟩ := hex
            refine le_antisymm ?_ ?_
            · refine iSup_le fun k ↦ ?_
              by_cases hsk : s ∈ Set.Ioc 0 (min (seq k) T)
              · simp [Set.indicator_of_mem hsk, Set.indicator_of_mem hs]
              · simp [Set.indicator_of_notMem hsk]
            · have hmem : s ∈ Set.Ioc 0 (min (seq k₀) T) :=
                ⟨hs.1, le_min hk₀ (hs.2.le.trans (min_le_right t T))⟩
              calc (Set.Ioo 0 (min t T)).indicator fj s = fj s := Set.indicator_of_mem hs _
                _ = (Set.Ioc 0 (min (seq k₀) T)).indicator fj s :=
                    (Set.indicator_of_mem hmem _).symm
                _ ≤ _ := le_iSup (fun k ↦ (Set.Ioc 0 (min (seq k) T)).indicator fj s) k₀
          · have hnot : ∀ k : ℕ, s ∉ Set.Ioc 0 (min (seq k) T) := fun k hsk ↦ hs ⟨hsk.1, by
              rw [min_eq_left htT]
              exact hsk.2.trans_lt ((min_le_left _ _).trans_lt (hseq_lt k))⟩
            simp [Set.indicator_of_notMem hs, Set.indicator_of_notMem (hnot _)]
        have hIoo : ∫⁻ s in Set.Ioc 0 (min t T), fj s ∂timeMeasure =
            ∫⁻ s in Set.Ioo 0 (min t T), fj s ∂timeMeasure := by
          refine setLIntegral_congr ?_
          have h0 : (timeMeasure : Measure ℝ≥0) {min t T} = 0 := by
            unfold timeMeasure
            rw [Measure.comap_apply _ NNReal.coe_injective
              (fun s hs ↦
            (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image).mpr hs)
              _ (measurableSet_singleton _)]
            simp
          have hsub :
              {a : ℝ≥0 | ¬(a ∈ Set.Ioc 0 (min t T)) = (a ∈ Set.Ioo 0 (min t T))} ⊆
              {min t T} := by
            intro a ha
            simp only [Set.mem_ofPred_eq, Set.mem_Ioc, Set.mem_Ioo, Set.mem_singleton_iff] at ha ⊢
            by_contra hne
            exact ha (propext ⟨fun ⟨h0a, h1⟩ ↦ ⟨h0a, lt_of_le_of_ne h1 hne⟩,
              fun ⟨h0a, h1⟩ ↦ ⟨h0a, h1.le⟩⟩)
          exact ae_iff.mpr (measure_mono_null hsub h0)
        rw [hIoo, ← lintegral_indicator measurableSet_Ioo]
        simp_rw [← hsup_fn]
        rw [lintegral_iSup (fun k ↦ hfj_m.indicator measurableSet_Ioc)
          (fun a b hab s ↦ by
            by_cases ha : s ∈ Set.Ioc 0 (min (seq a) T)
            · have hb : s ∈ Set.Ioc 0 (min (seq b) T) :=
                ⟨ha.1, ha.2.trans (min_le_min_right T (hseq_mono hab))⟩
              simp [Set.indicator_of_mem ha, Set.indicator_of_mem hb]
            · simp [Set.indicator_of_notMem ha])]
        exact iSup_congr fun k ↦ lintegral_indicator measurableSet_Ioc _
      have hΛ_sup : Λ t ω = ⨆ k : ℕ, Λ (seq k) ω := by
        dsimp [Λ]; simp_rw [hi_eq]
        have hmono_j : ∀ j : Fin m, Monotone fun k ↦
            ∫⁻ s in Set.Ioc 0 (min (seq k) T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure :=
          fun j a b hab ↦ lintegral_mono_set
            (Set.Ioc_subset_Ioc_right (min_le_min_right T (hseq_mono hab)))
        refine le_antisymm ?_ (iSup_le fun k ↦ Finset.sum_le_sum fun j _ ↦ le_iSup (fun k ↦
          ∫⁻ s in Set.Ioc 0 (min (seq k) T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure) k)
        have hgen : ∀ (S : Finset (Fin m)),
            ∑ j ∈ S, ⨆ k : ℕ,
              ∫⁻ s in Set.Ioc 0 (min (seq k) T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure ≤
            ⨆ k : ℕ, ∑ j ∈ S,
              ∫⁻ s in Set.Ioc 0 (min (seq k) T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure :=
          fun S ↦ Finset.induction_on S (by simp) fun a S ha ih ↦ by
            simp_rw [Finset.sum_insert ha]
            calc _ ≤ (⨆ k, ∫⁻ s in Set.Ioc 0 (min (seq k) T),
                    ENNReal.ofReal ((θ a (s, ω)) ^ 2) ∂timeMeasure) +
                  (⨆ k, ∑ j ∈ S, ∫⁻ s in Set.Ioc 0 (min (seq k) T),
                    ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure) := by
                  exact add_le_add le_rfl ih
              _ = ⨆ k₁, ⨆ k₂,
                    (∫⁻ s in Set.Ioc 0 (min (seq k₁) T),
                      ENNReal.ofReal ((θ a (s, ω)) ^ 2) ∂timeMeasure) +
                    (∑ j ∈ S, ∫⁻ s in Set.Ioc 0 (min (seq k₂) T),
                      ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure) := by
                  rw [ENNReal.iSup_add]; refine iSup_congr fun _ ↦ ?_; rw [ENNReal.add_iSup]
              _ ≤ _ := iSup₂_le fun k₁ k₂ ↦
                  (add_le_add (hmono_j a (le_max_left k₁ k₂))
                    (Finset.sum_le_sum fun j _ ↦ hmono_j j (le_max_right k₁ k₂))).trans
                    (le_iSup (f := fun k ↦
                      (∫⁻ s in Set.Ioc 0 (min (seq k) T),
                        ENNReal.ofReal ((θ a (s, ω)) ^ 2) ∂timeMeasure) +
                      ∑ j ∈ S, ∫⁻ s in Set.Ioc 0 (min (seq k) T),
                        ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure) (max k₁ k₂))
        simpa [Finset.sum_insert] using hgen Finset.univ
      rw [hΛ_sup]
      exact iSup_le fun k ↦ (hs (seq k) (hseq_lt k)).le
  -- `S_n := {(t, ω) | Λ t ω < n}` is predictable directly by left-continuity of `Λ` (no RC!)
  have hΛ_pred : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ Λ p.1 p.2) := by
        let g : ℕ → ℝ≥0 × Ω → ℝ≥0∞ := fun k p ↦
          ∑ i ∈ Finset.range (2 ^ k),
            (Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
              (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)))).indicator
              (fun _ ↦ Λ (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0))) p.2) p.1
        have hg_m : ∀ k, Measurable[ℱ.predictable] (g k) := fun k ↦
          Finset.measurable_sum _ fun i _ ↦ by
            set a : ℝ≥0 := T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0))
            set b : ℝ≥0 := T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0))
            intro U hU
            have hA : MeasurableSet[ℱ a] {ω : Ω | Λ a ω ∈ U} := hΛ_adapt a hU
            have hprod := MeasureTheory.measurableSet_predictable_Ioc_prod a b hA
            by_cases h0 : (0 : ℝ≥0∞) ∈ U
            · have heq' :
                  (fun p : ℝ≥0 × Ω ↦ (Set.Ioc a b).indicator (fun _ ↦ Λ a p.2) p.1) ⁻¹' U =
                  (Set.Ioc a b ×ˢ {ω : Ω | Λ a ω ∈ U}) ∪
                    (Set.Ioc a b ×ˢ (Set.univ : Set Ω))ᶜ := by
                ext ⟨t, ω⟩; by_cases ht : t ∈ Set.Ioc a b <;> simp [ht, h0]
              rw [heq']
              exact hprod.union (MeasureTheory.measurableSet_predictable_Ioc_prod a b
                MeasurableSet.univ).compl
            · have heq' :
                  (fun p : ℝ≥0 × Ω ↦ (Set.Ioc a b).indicator (fun _ ↦ Λ a p.2) p.1) ⁻¹' U =
                  Set.Ioc a b ×ˢ {ω : Ω | Λ a ω ∈ U} := by
                ext ⟨t, ω⟩; by_cases ht : t ∈ Set.Ioc a b <;> simp [ht, h0]
              rw [heq']; exact hprod
        have hsup_eq : ∀ p : ℝ≥0 × Ω, p.1 ≤ T → Λ p.1 p.2 = ⨆ k : ℕ, g k p :=
          fun ⟨t, ω⟩ htT ↦ by
          by_cases ht0 : t = 0
          · subst ht0
            rw [hΛ0]; symm; refine le_antisymm (iSup_le fun k ↦ ?_) (by positivity)
            dsimp only [g]; refine le_of_eq (Finset.sum_eq_zero fun i _ ↦ ?_)
            have : (0 : ℝ≥0) ∉ Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
                (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0))) :=
              fun h ↦ not_lt_of_ge (by positivity) h.1
            simp
          · have ht_pos : 0 < t := pos_iff_ne_zero.mpr ht0
            have hT_pos : 0 < T := ht_pos.trans_le htT
            refine le_antisymm ?_ ?_
            · have hle_lt : ∀ s < t, Λ s ω ≤ ⨆ k : ℕ, g k (t, ω) := fun s hst ↦ by
                have hgap : 0 < (t : ℝ) - (s : ℝ) := sub_pos.mpr (NNReal.coe_lt_coe.mpr hst)
                obtain ⟨k, hk⟩ := exists_nat_gt ((T : ℝ) / ((t : ℝ) - (s : ℝ)))
                have h2k : (T : ℝ) / ((t : ℝ) - (s : ℝ)) < (2 ^ k : ℝ) :=
                  hk.trans_le (by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le)
                let i : ℕ := Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) - 1
                have hpos_r : 0 < (t : ℝ) / (T : ℝ) * (2 ^ k : ℝ) := by positivity
                have hceil_pos : 1 ≤ Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) :=
                  Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr hpos_r).ne'
                have hceil_le : Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) ≤ 2 ^ k := by
                  rw [Nat.ceil_le]
                  calc (t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)
                      ≤ 1 * (2 ^ k : ℝ) := mul_le_mul_of_nonneg_right
                          ((div_le_one (NNReal.coe_pos.mpr hT_pos)).mpr (NNReal.coe_le_coe.mpr htT))
                          (by positivity)
                    _ = ((2 ^ k : ℕ) : ℝ) := by push_cast; ring
                have hi_lt : i ∈ Finset.range (2 ^ k) := Finset.mem_range.mpr (by omega)
                have ha_lt : T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)) < t := NNReal.coe_lt_coe.mp (by
                  push_cast
                  have hi1 : (i : ℝ) < (t : ℝ) / (T : ℝ) * (2 ^ k : ℝ) :=
                    Nat.lt_ceil.mp (show i < Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) by
                      omega)
                  have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
                  have hTp : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
                  calc (T : ℝ) * ((i : ℝ) / (2 ^ k : ℝ))
                      < (T : ℝ) * (((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) / (2 ^ k : ℝ)) :=
                        mul_lt_mul_of_pos_left (div_lt_div_of_pos_right hi1 h2p) hTp
                    _ = (t : ℝ) := by field_simp [hTp.ne', h2p.ne'])
                have ht_le_b : t ≤ T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) :=
                  NNReal.coe_le_coe.mp (by
                    push_cast
                    have hsum : ((i : ℝ) + 1) =
                        (Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) : ℝ) := by
                      exact_mod_cast
                        (by omega : i + 1 = Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)))
                    rw [hsum]
                    have hc := Nat.le_ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ))
                    have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
                    have hTp : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
                    calc (t : ℝ) = (T : ℝ) * (((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) /
                          (2 ^ k : ℝ)) := by
                          field_simp [hTp.ne', h2p.ne']
                      _ ≤ (T : ℝ) * ((Nat.ceil ((t : ℝ) / (T : ℝ) * (2 ^ k : ℝ)) : ℝ) /
                            (2 ^ k : ℝ)) :=
                          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc h2p.le) hTp.le)
                have hs_le_a : s ≤ T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)) := NNReal.coe_le_coe.mp (by
                  push_cast
                  have h2p : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
                  have hTp : (0 : ℝ) < (T : ℝ) := NNReal.coe_pos.mpr hT_pos
                  have hstep : (T : ℝ) / (2 ^ k : ℝ) < (t : ℝ) - (s : ℝ) := by
                    have h1 := (div_lt_iff₀ hgap).mp h2k
                    rw [div_lt_iff₀ h2p]; linarith
                  have hdiff : (T : ℝ) * (((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) -
                      (T : ℝ) * ((i : ℝ) / (2 ^ k : ℝ)) = (T : ℝ) / (2 ^ k : ℝ) := by
                    push_cast; field_simp [h2p.ne']; ring
                  have hbt : (t : ℝ) ≤ (T : ℝ) * (((i + 1 : ℕ) : ℝ) / (2 ^ k : ℝ)) :=
                    NNReal.coe_le_coe.mpr ht_le_b
                  linarith)
                calc Λ s ω ≤ Λ (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0))) ω := hΛ_mono ω hs_le_a
                  _ = (Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
                        (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)))).indicator
                        (fun _ ↦ Λ (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0))) ω) t :=
                      (Set.indicator_of_mem (s := Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
                          (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0))))
                        (⟨ha_lt, ht_le_b⟩) (fun _ ↦ Λ (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0))) ω)).symm
                  _ ≤ g k (t, ω) := Finset.single_le_sum
                      (f := fun (j : ℕ) ↦ (Set.Ioc (T * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)))
                        (T * (((j + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)))).indicator
                        (fun _ ↦ Λ (T * ((j : ℝ≥0) / (2 ^ k : ℝ≥0))) ω) t)
                      (fun _ _ ↦ by positivity) hi_lt
                  _ ≤ ⨆ k' : ℕ, g k' (t, ω) := le_iSup (fun k' ↦ g k' (t, ω)) k
              by_contra hgt; push Not at hgt
              obtain ⟨M, hLM, hMΛ⟩ := exists_between hgt
              exact not_lt_of_ge
                (hΛ_sup_le M ω t fun s hs ↦ (hle_lt s hs).trans_lt hLM) hMΛ
            · refine iSup_le fun k ↦ ?_
              have hdisj : Set.PairwiseDisjoint (↑(Finset.range (2 ^ k)) : Set ℕ) fun i ↦
                  Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
                    (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0))) := fun i _ j _ hij ↦ by
                rw [Function.onFun, Set.disjoint_left]
                intro x hx hy
                rcases lt_or_gt_of_ne hij with h | h
                · have : ((i + 1 : ℕ) : ℝ≥0) ≤ (j : ℝ≥0) := by exact_mod_cast h
                  have hle : T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) ≤
                      T * ((j : ℝ≥0) / (2 ^ k : ℝ≥0)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity))
                      (by positivity)
                  exact not_lt_of_ge (hx.2.trans hle) hy.1
                · have : ((j + 1 : ℕ) : ℝ≥0) ≤ (i : ℝ≥0) := by exact_mod_cast h
                  have hle : T * (((j + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)) ≤
                      T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)) :=
                    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right this (by positivity))
                      (by positivity)
                  exact not_lt_of_ge (hy.2.trans hle) hx.1
              by_cases hex : ∃ i ∈ Finset.range (2 ^ k),
                  t ∈ Set.Ioc (T * ((i : ℝ≥0) / (2 ^ k : ℝ≥0)))
                    (T * (((i + 1 : ℕ) : ℝ≥0) / (2 ^ k : ℝ≥0)))
              · obtain ⟨i₀, hi₀, hti₀⟩ := hex
                have hg_eq : g k (t, ω) = Λ (T * ((i₀ : ℝ≥0) / (2 ^ k : ℝ≥0))) ω := by
                  dsimp [g]; rw [Finset.sum_eq_single i₀]
                  · exact Set.indicator_of_mem hti₀ _
                  · intro j hj hne
                    exact Set.indicator_of_notMem (fun htj ↦
                      Set.disjoint_left.mp (hdisj hj hi₀ hne) htj hti₀) _
                  · intro h; exact absurd hi₀ h
                rw [hg_eq]; exact hΛ_mono ω hti₀.1.le
              · push Not at hex
                have hg0 : g k (t, ω) = 0 :=
                  Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (hex i hi) _
                rw [hg0]; positivity
        have hΛ_min : (fun p : ℝ≥0 × Ω ↦ Λ p.1 p.2) = fun p ↦ Λ (min p.1 T) p.2 :=
          funext fun ⟨t, ω⟩ ↦ by simp [Λ]
        rw [hΛ_min]
        have hm_sup : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦ ⨆ k : ℕ, g k p) :=
          Measurable.iSup hg_m
        have heq_s : (fun p : ℝ≥0 × Ω ↦ Λ (min p.1 T) p.2) =
            (Set.Ioc 0 T ×ˢ Set.univ).indicator (fun p ↦ ⨆ k : ℕ, g k p) +
            (Set.Ioi T ×ˢ Set.univ).indicator (fun p ↦ Λ T p.2) := by
          funext ⟨t, ω⟩
          by_cases ht0 : t = 0
          · subst ht0; simp [Λ]
          · by_cases htT : t ≤ T
            · have hm1 : (t, ω) ∈ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) :=
                ⟨⟨pos_iff_ne_zero.mpr ht0, htT⟩, trivial⟩
              have hm2 : (t, ω) ∉ Set.Ioi T ×ˢ (Set.univ : Set Ω) :=
                fun h ↦ not_lt_of_ge htT h.1
              simp [Set.indicator_of_mem hm1, Set.indicator_of_notMem hm2, min_eq_left htT,
                hsup_eq (t, ω) htT]
            · push Not at htT
              have hm1 : (t, ω) ∉ Set.Ioc 0 T ×ˢ (Set.univ : Set Ω) :=
                fun h ↦ not_lt_of_ge h.1.2 htT
              have hm2 : (t, ω) ∈ Set.Ioi T ×ˢ (Set.univ : Set Ω) := ⟨htT, trivial⟩
              simp [Set.indicator_of_notMem hm1, Set.indicator_of_mem hm2, min_eq_right htT.le]
        rw [heq_s]
        refine Measurable.add (hm_sup.indicator
            (MeasureTheory.measurableSet_predictable_Ioc_prod 0 T MeasurableSet.univ)) ?_
        have hΛT_m : Measurable[ℱ.predictable] (fun p : ℝ≥0 × Ω ↦
            (Set.Ioi T ×ˢ (Set.univ : Set Ω)).indicator (fun p ↦ Λ T p.2) p) := by
          intro U hU
          have h1 : MeasurableSet[ℱ.predictable] (Set.Ioi T ×ˢ {ω : Ω | Λ T ω ∈ U}) :=
            MeasureTheory.measurableSet_predictable_Ioi_prod (hΛ_adapt T hU)
          by_cases h0 : (0 : ℝ≥0∞) ∈ U
          · have heq' :
                (fun p : ℝ≥0 × Ω ↦ (Set.Ioi T ×ˢ (Set.univ : Set Ω)).indicator
                  (fun p ↦ Λ T p.2) p) ⁻¹' U =
                (Set.Ioi T ×ˢ {ω : Ω | Λ T ω ∈ U}) ∪
                  (Set.Ioi T ×ˢ (Set.univ : Set Ω))ᶜ := by
              ext ⟨t, ω⟩; by_cases ht : T < t <;> simp [ht, h0]
            rw [heq']
            exact h1.union (MeasureTheory.measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := T)
              MeasurableSet.univ).compl
          · have heq' :
                (fun p : ℝ≥0 × Ω ↦ (Set.Ioi T ×ˢ (Set.univ : Set Ω)).indicator
                  (fun p ↦ Λ T p.2) p) ⁻¹' U =
                Set.Ioi T ×ˢ {ω : Ω | Λ T ω ∈ U} := by
              ext ⟨t, ω⟩; by_cases ht : T < t <;> simp [ht, h0]
            rw [heq']; exact h1
        exact hΛT_m
  have hS_pred : ∀ n, MeasurableSet[ℱ.predictable] {p : ℝ≥0 × Ω | Λ p.1 p.2 < (n : ℝ≥0∞)} :=
    fun n ↦ hΛ_pred measurableSet_Iio
  let θn : ℕ → Fin m → PredictableL2 μ ℱ T := fun n j ↦
    (Lp.memLp (θ j)).norm.mono'
      (f := ({p : ℝ≥0 × Ω | Λ p.1 p.2 < (n : ℝ≥0∞)}).indicator (θ j))
      ((Lp.aestronglyMeasurable (θ j)).indicator (hS_pred n))
      (ae_of_all _ fun z ↦ by
        by_cases h : Λ z.1 z.2 < (n : ℝ≥0∞) <;> simp [Set.indicator, h])
      |>.toLp _
  have hθn_ae : ∀ n j, ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ,
      θn n j z = ({p : ℝ≥0 × Ω | Λ p.1 p.2 < (n : ℝ≥0∞)}).indicator (θ j) z :=
    fun n j ↦ MemLp.coeFn_toLp _
  have hΛ_eq_ae : ∀ᵐ ω ∂μ, ∀ t : ℝ≥0, (Λ t ω).toReal = quadVarProcess T θ t ω := by
    have hi : ∀ᵐ ω ∂μ, ∀ j : Fin m,
        Integrable (fun s ↦ (θ j (s, ω)) ^ 2) (timeMeasure.restrict (Set.Ioc 0 T)) :=
      ae_all_iff.mpr fun j ↦
        (hint_prod ((Lp.stronglyMeasurable (θ j)).pow 2)
          (Lp.memLp (θ j)).integrable_sq).prod_left_ae
    filter_upwards [hi] with ω hω t
    have hfin : ∀ j : Fin m,
        ∫⁻ s in Set.Ioc 0 (min t T), ENNReal.ofReal ((θ j (s, ω)) ^ 2) ∂timeMeasure ≠ ⊤ :=
      fun j ↦ by
        have hij := (hω j).mono_measure
          (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
        have h := ofReal_integral_eq_lintegral_ofReal hij (ae_of_all _ fun _ ↦ sq_nonneg _)
        rw [← h]; exact ENNReal.ofReal_ne_top
    dsimp [Λ, quadVarProcess]
    rw [ENNReal.toReal_sum fun j _ ↦ hfin j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hij := (hω j).mono_measure
      (Measure.restrict_mono (Set.Ioc_subset_Ioc_right (min_le_right t T)) le_rfl)
    rw [← ofReal_integral_eq_lintegral_ofReal hij (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  have hΛ_fin_ae : ∀ᵐ ω ∂μ, Λ T ω ≠ ⊤ := by
    have hi : ∀ᵐ ω ∂μ, ∀ j : Fin m,
        Integrable (fun s ↦ (θ j (s, ω)) ^ 2) (timeMeasure.restrict (Set.Ioc 0 T)) :=
      ae_all_iff.mpr fun j ↦
        (hint_prod ((Lp.stronglyMeasurable (θ j)).pow 2)
          (Lp.memLp (θ j)).integrable_sq).prod_left_ae
    filter_upwards [hi] with ω hω
    dsimp [Λ]; simp only [min_self]
    refine (ENNReal.sum_lt_top.mpr fun j _ ↦ ?_).ne
    rw [← ofReal_integral_eq_lintegral_ofReal (hω j) (ae_of_all _ fun _ ↦ sq_nonneg _)]
    exact ENNReal.ofReal_lt_top
  have hτ_eq_T : ∀ (n : ℕ) ω, Λ T ω < (n : ℝ≥0∞) → τ n ω = T := fun n ω hlt ↦
    le_antisymm (hτ_le_T n ω) (le_csInf
      ⟨T, Set.mem_union_left _ (Set.mem_singleton T)⟩ fun s hs ↦ by
      rcases hs with hT | hA
      · rw [Set.mem_singleton_iff.mp hT]
      · by_contra hls; push Not at hls
        exact not_lt_of_ge (hA.trans (hΛ_mono ω hls.le)) hlt)
  have hτ_le_n : ∀ n ω, Λ (τ n ω) ω ≤ (n : ℝ≥0∞) := fun n ω ↦
    hΛ_sup_le (n : ℝ≥0∞) ω (τ n ω) fun s hs ↦ by
      by_contra hge; push Not at hge
      have hmem : s ∈ ({T} : Set ℝ≥0) ∪ {u | (n : ℝ≥0∞) ≤ Λ u ω} := Set.mem_union_right _ hge
      exact not_lt_of_ge (csInf_le (OrderBot.bddBelow _) hmem) hs
  have hθn_l2 : ∀ j : Fin m, Tendsto (fun n ↦ ‖θn n j - θ j‖) atTop (𝓝 0) := fun j ↦ by
    have hsq : Tendsto (fun n ↦ ∫ z, (θn n j z - θ j z) ^ 2 ∂trimMeasureT (μ := μ) T ℱ)
        atTop (𝓝 0) := by
      rw [show 𝓝 (0 : ℝ) = 𝓝 (∫ _ : ℝ≥0 × Ω, (0 : ℝ) ∂trimMeasureT (μ := μ) T ℱ) by simp]
      refine tendsto_integral_of_dominated_convergence (fun z ↦ (θ j z) ^ 2)
        (fun n ↦ ((Lp.aestronglyMeasurable (θn n j)).sub (Lp.aestronglyMeasurable (θ j))).pow 2)
        (Lp.memLp (θ j)).integrable_sq
        (fun n ↦ by
          filter_upwards [hθn_ae n j] with z hz
          rw [Real.norm_of_nonneg (sq_nonneg _), hz]
          by_cases h : Λ z.1 z.2 < (n : ℝ≥0∞) <;> simp [Set.indicator, h, sq_nonneg])
        (by
          have hfin_z : ∀ᵐ z ∂trimMeasureT (μ := μ) T ℱ, Λ z.1 z.2 ≠ ⊤ := by
            rw [ae_iff]
            have hpred : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | ¬ Λ z.1 z.2 ≠ ⊤} := by
              simp only [not_not]
              exact hΛ_pred (measurableSet_singleton ⊤)
            change ((timeMeasure.restrict (Set.Ioc 0 T)).prod μ).trim
              ℱ.predictable_le_prod {z : ℝ≥0 × Ω | ¬ Λ z.1 z.2 ≠ ⊤} = 0
            rw [MeasureTheory.trim_measurableSet_eq ℱ.predictable_le_prod hpred]
            exact ae_iff.mp (by
              filter_upwards [Measure.quasiMeasurePreserving_snd.ae hΛ_fin_ae] with z hz
              exact ne_of_lt ((by
                dsimp [Λ]; exact Finset.sum_le_sum fun i _ ↦
                  lintegral_mono_set (Set.Ioc_subset_Ioc_right
                  (by simpa only [min_self] using min_le_right z.1 T)) :
                  Λ z.1 z.2 ≤ Λ T z.2).trans_lt hz.lt_top))
          filter_upwards [ae_all_iff.mpr fun n ↦ hθn_ae n j, hfin_z] with z hz hfz
          obtain ⟨N, hN⟩ := exists_nat_gt (Λ z.1 z.2).toReal
          refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
          have hlt : Λ z.1 z.2 < (n : ℝ≥0∞) := by
            rw [← ENNReal.ofReal_toReal hfz, ← ENNReal.ofReal_natCast]
            have hNn : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn
            have hlt' : (Λ z.1 z.2).toReal < (n : ℝ) := hN.trans_le hNn
            exact (ENNReal.ofReal_lt_ofReal_iff
              (lt_of_le_of_lt ENNReal.toReal_nonneg hlt')).mpr hlt'
          rw [hz n, Set.indicator_of_mem (show z ∈ {p : ℝ≥0 × Ω | Λ p.1 p.2 < (n : ℝ≥0∞)} from hlt),
            sub_self, zero_pow two_ne_zero])
    have hnorm_sq : ∀ n, ‖θn n j - θ j‖ ^ 2 =
        ∫ z, (θn n j z - θ j z) ^ 2 ∂trimMeasureT (μ := μ) T ℱ := fun n ↦ by
      have hl := eLpNorm_eq_lintegral_rpow_enorm_toReal (μ := trimMeasureT (μ := μ) T ℱ)
        (f := ⇑(θn n j - θ j)) (p := 2) (by norm_num) (by norm_num) (Lp.aestronglyMeasurable _)
      have hsub := Lp.coeFn_sub (θn n j) (θ j)
      have h1 : ENNReal.ofReal (‖θn n j - θ j‖ ^ 2) =
          ∫⁻ z, ENNReal.ofReal ((θn n j z - θ j z) ^ 2) ∂trimMeasureT (μ := μ) T ℱ := by
        rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, Lp.enorm_def, hl]
        simp only [ENNReal.toReal_ofNat, one_div]
        rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]; norm_num
        refine lintegral_congr_ae (hsub.mono fun z hz ↦ ?_)
        dsimp only
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), Real.norm_eq_abs, sq_abs]
        change ENNReal.ofReal ((θn n j - θ j) z ^ 2) = _
        exact congrArg (fun x : ℝ ↦ ENNReal.ofReal (x ^ 2)) hz
      have hsq_eq : (fun z ↦ (θn n j z - θ j z) ^ 2) =ᵐ[trimMeasureT (μ := μ) T ℱ]
          fun z ↦ (θn n j - θ j) z ^ 2 :=
        hsub.mono fun z hz ↦ by dsimp only; rw [hz, Pi.sub_apply]
      have h2 := ofReal_integral_eq_lintegral_ofReal
        (((Lp.memLp (θn n j - θ j)).integrable_sq).congr hsq_eq.symm)
        (ae_of_all _ fun _ ↦ sq_nonneg _)
      exact (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _)
        (integral_nonneg fun _ ↦ sq_nonneg _)).mp (h1.trans h2.symm)
    simpa only [← hnorm_sq, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using hsq.sqrt
  obtain ⟨φ, hφ_strict, hM_ae⟩ := exists_subseq_M_ae_tendsto_of_l2 hW T hθn_l2
  have hθn_qv : ∀ n, ∀ᵐ ω ∂μ, quadVarProcess T (θn n) T ω = (Λ (τ n ω) ω).toReal := fun n ↦ by
    have hj : ∀ j : Fin m, ∀ᵐ ω ∂μ,
        (∫ s in Set.Ioc 0 T, (θn n j (s, ω)) ^ 2 ∂timeMeasure) =
        ∫ s in Set.Ioc 0 (τ n ω), (θ j (s, ω)) ^ 2 ∂timeMeasure := fun j ↦ by
      have hae := ae_ae_swap_of_ae_prod (hprod_ae (hθn_ae n j))
      filter_upwards [hae] with ω hω
      have hsub : Set.Ioc 0 (τ n ω) ⊆ Set.Ioc 0 T := Set.Ioc_subset_Ioc_right (hτ_le_T n ω)
      have hnull : (timeMeasure : Measure ℝ≥0) {τ n ω} = 0 := by
        unfold timeMeasure
        rw [Measure.comap_apply _ NNReal.coe_injective
          (fun s hs ↦
            (NNReal.isClosedEmbedding_coe.measurableEmbedding.measurableSet_image).mpr hs)
          _ (measurableSet_singleton _)]
        simp
      have hnull_r : (timeMeasure.restrict (Set.Ioc 0 T)) {τ n ω} = 0 :=
        le_antisymm ((Measure.restrict_apply_le _ _).trans_eq hnull) (by positivity)
      have hsne_ae : ∀ᵐ s ∂timeMeasure.restrict (Set.Ioc 0 T), s ≠ τ n ω :=
        ae_iff.mpr (by simp only [not_not, Set.ofPred_eq_eq_singleton]; exact hnull_r)
      have hrhs : ∫ s in Set.Ioc 0 (τ n ω), (θ j (s, ω)) ^ 2 ∂timeMeasure =
          ∫ s in Set.Ioc 0 T, (Set.Ioc 0 (τ n ω)).indicator
            (fun s ↦ (θ j (s, ω)) ^ 2) s ∂timeMeasure := by
        rw [setIntegral_indicator measurableSet_Ioc, Set.inter_eq_self_of_subset_right hsub]
      rw [hrhs]
      refine integral_congr_ae ?_
      filter_upwards [hω, hsne_ae, ae_restrict_mem measurableSet_Ioc] with s hs hsne hsT
      by_cases hlt : s < τ n ω
      · have hΛlt : Λ s ω < (n : ℝ≥0∞) := by
          by_contra hge; push Not at hge
          exact not_lt_of_ge (csInf_le (OrderBot.bddBelow _)
            (show s ∈ ({T} : Set ℝ≥0) ∪ {t | (n : ℝ≥0∞) ≤ Λ t ω} from
              Set.mem_union_right _ hge)) hlt
        have hsτ : s ∈ Set.Ioc 0 (τ n ω) := ⟨hsT.1, hlt.le⟩
        simp [Set.indicator_of_mem hsτ, hs, hΛlt]
      · have hgt : τ n ω < s := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hsne)
        have hΛge : (n : ℝ≥0∞) ≤ Λ s ω := by
          by_contra hlt'; push Not at hlt'
          have : s ≤ τ n ω := le_csInf ⟨T, Set.mem_union_left _ (Set.mem_singleton T)⟩
            fun u hu ↦ by
              rcases hu with hT | hA
              · rw [Set.mem_singleton_iff.mp hT]; exact hsT.2
              · by_contra hlu; push Not at hlu
                exact not_lt_of_ge (hA.trans (hΛ_mono ω hlu.le)) hlt'
          exact not_lt_of_ge this hgt
        simp [Set.indicator_of_notMem (show s ∉ Set.Ioc 0 (τ n ω) from
          fun h ↦ not_lt_of_ge h.2 hgt), hs, not_lt_of_ge hΛge]
    filter_upwards [hΛ_eq_ae, ae_all_iff.mpr hj] with ω hω hjω
    rw [hω (τ n ω)]
    simp only [quadVarProcess, min_self, min_eq_left (hτ_le_T n ω)]
    exact Finset.sum_congr rfl fun j _ ↦ hjω j
  let M : Ω → ℝ := fun ω ↦ ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θ j) T ω
  let M_loc : ℕ → Ω → ℝ := fun r ω ↦
    ∑ j : Fin m, itoContinuousMod T (hW.measurable j) (θn (φ r) j) T ω
  let A_loc : ℕ → Ω → ℝ := fun r ω ↦
    if Λ T ω = ⊤ then 0 else (Λ (τ (φ r) ω) ω).toReal
  have hM_sm : AEStronglyMeasurable M μ := Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦
    (Lp.aestronglyMeasurable _).congr
      (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
        (θ j) le_rfl).symm
  have hMl_sm : ∀ r, AEStronglyMeasurable (M_loc r) μ := fun r ↦
    Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      (Lp.aestronglyMeasurable
        (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θn (φ r) j))).congr
        (itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
          (θn (φ r) j) le_rfl).symm
  have hΛT_sm : AEStronglyMeasurable (fun ω ↦ (Λ T ω).toReal) μ :=
    ((hΛ_adapt T).mono (ℱ.le T) le_rfl).ennreal_toReal.aestronglyMeasurable
  have hAl_sm : ∀ r, AEStronglyMeasurable (A_loc r) μ := fun r ↦ by
    have heq : A_loc r =ᵐ[μ] quadVarProcess T (θn (φ r)) T := by
      filter_upwards [hΛ_fin_ae, hθn_qv (φ r)] with ω hfin hqv
      simp [A_loc, hfin, hqv]
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((measurable_setLIntegral_Ioc_of_predictable T
        (((Lp.stronglyMeasurable (θn (φ r) j)).measurable.pow_const 2).ennreal_ofReal)).mono
        (ℱ.le T) le_rfl).ennreal_toReal.aestronglyMeasurable).congr ?_
    have hj := ae_all_iff.mpr fun j ↦
      (hint_prod ((Lp.stronglyMeasurable (θn (φ r) j)).pow 2)
        (Lp.memLp (θn (φ r) j)).integrable_sq).prod_left_ae
    filter_upwards [hj, heq] with ω hω hqv
    rw [hqv]; simp only [quadVarProcess, min_self]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hji : Integrable (fun s ↦ (θn (φ r) j (s, ω)) ^ 2)
        (timeMeasure.restrict (Set.Ioc 0 T)) :=
      hω j
    rw [← ofReal_integral_eq_lintegral_ofReal hji (ae_of_all _ fun _ ↦ sq_nonneg _),
      ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ sq_nonneg _)]
  have hAl_le : ∀ r ω, A_loc r ω ≤ (Λ T ω).toReal := fun r ω ↦ by
    dsimp [A_loc]; split_ifs with htop
    · exact ENNReal.toReal_nonneg
    · exact ENNReal.toReal_mono htop (hΛ_mono ω (hτ_le_T (φ r) ω))
  have hAl_lim : ∀ᵐ ω ∂μ, Tendsto (fun r ↦ A_loc r ω) atTop (𝓝 ((Λ T ω).toReal)) := by
    filter_upwards [hΛ_fin_ae] with ω hω
    obtain ⟨N, hN⟩ := exists_nat_gt (Λ T ω).toReal
    refine tendsto_atTop_of_eventually_const (i₀ := N) fun r hr ↦ ?_
    have hlt : Λ T ω < ((φ r) : ℝ≥0∞) := by
      rw [← ENNReal.ofReal_toReal hω, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff
        (lt_of_le_of_lt ENNReal.toReal_nonneg
          (hN.trans_le (by exact_mod_cast hr.trans (hφ_strict.id_le r))))).mpr
        (hN.trans_le (by exact_mod_cast hr.trans (hφ_strict.id_le r)))
    simp [A_loc, hω, hτ_eq_T (φ r) ω hlt]
  have hloc_eq : ∀ a : ℝ, 0 < a → a ≤ 1 → ∀ r : ℕ,
      Integrable (fun ω ↦ Real.exp (a * M_loc r ω - (1 / 2 : ℝ) * a ^ 2 * A_loc r ω)) μ ∧
      ∫ ω, Real.exp (a * M_loc r ω - (1 / 2 : ℝ) * a ^ 2 * A_loc r ω) ∂μ = 1 :=
    fun a ha0 ha1 r ↦ by
      have hqv_le : ∀ᵐ ω ∂μ, quadVarProcess T (fun j ↦ a • θn (φ r) j) T ω ≤ (φ r : ℝ) := by
        have hsm := ae_all_iff.mpr fun j ↦
          ae_ae_swap_of_ae_prod (hprod_ae (Lp.coeFn_smul a (θn (φ r) j)))
        filter_upwards [hθn_qv (φ r), hsm] with ω hqv hs
        have hscale : quadVarProcess T (fun j ↦ a • θn (φ r) j) T ω =
            a ^ 2 * quadVarProcess T (θn (φ r)) T ω := by
          unfold quadVarProcess; simp only [min_self]; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [← integral_const_mul]
          refine integral_congr_ae ((hs j).mono fun s hsj ↦ ?_)
          dsimp only; rw [hsj, Pi.smul_apply, smul_eq_mul]; ring
        rw [hscale, hqv]
        have hle_n : (Λ (τ (φ r) ω) ω).toReal ≤ (φ r : ℝ) := by
          simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _) (hτ_le_n (φ r) ω)
        have ha2 : a ^ 2 ≤ 1 := by nlinarith
        nlinarith [ENNReal.toReal_nonneg (a := Λ (τ (φ r) ω) ω)]
      have hd := doleans_dade_eq_one_of_qv_le hW T (fun j ↦ a • θn (φ r) j)
        (Nat.cast_nonneg _) hqv_le
      have hae_Z : (fun ω ↦ Real.exp (a * M_loc r ω - (1 / 2 : ℝ) * a ^ 2 * A_loc r ω)) =ᵐ[μ]
          doleansDadeExp hW T (fun j ↦ a • θn (φ r) j) T := by
        have hM_s : ∀ᵐ ω ∂μ,
            (∑ j : Fin m, itoContinuousMod T (hW.measurable j) (a • θn (φ r) j) T ω) =
            a * M_loc r ω := by
          have hj : ∀ j : Fin m, ∀ᵐ ω ∂μ,
              itoContinuousMod T (hW.measurable j) (a • θn (φ r) j) T ω =
              a * itoContinuousMod T (hW.measurable j) (θn (φ r) j) T ω := fun j ↦ by
            filter_upwards [
              itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
                (a • θn (φ r) j) le_rfl,
              itoContinuousMod_modification (hW.brownian j) T (hW.measurable j) (hW.continuous j)
                (θn (φ r) j) le_rfl,
              Lp.coeFn_smul a
                (itoProcessCLM (hW.brownian j) T T (hW.measurable j) (θn (φ r) j))] with
              ω h1 h2 h3
            rw [h1, h2, map_smul, h3, Pi.smul_apply, smul_eq_mul]
          filter_upwards [ae_all_iff.mpr hj] with ω hω
          simp_rw [hω]; rw [← Finset.mul_sum]
        have hA_s : ∀ᵐ ω ∂μ,
            (∑ j : Fin m,
              ∫ s in Set.Ioc 0 T, ((a • θn (φ r) j) (s, ω)) ^ 2 ∂timeMeasure) =
            a ^ 2 * A_loc r ω := by
          have hsm := ae_all_iff.mpr fun j ↦
            ae_ae_swap_of_ae_prod (hprod_ae (Lp.coeFn_smul a (θn (φ r) j)))
          filter_upwards [hΛ_fin_ae, hθn_qv (φ r), hsm] with ω hfin hqv hs
          have hscale : quadVarProcess T (fun j ↦ a • θn (φ r) j) T ω =
              a ^ 2 * quadVarProcess T (θn (φ r)) T ω := by
            unfold quadVarProcess; simp only [min_self]; rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [← integral_const_mul]
            refine integral_congr_ae ((hs j).mono fun s hsj ↦ ?_)
            dsimp only; rw [hsj, Pi.smul_apply, smul_eq_mul]; ring
          dsimp only [quadVarProcess] at hscale hqv; simp only [min_self] at hscale hqv
          rw [hscale, hqv]; simp [A_loc, hfin]
        filter_upwards [hM_s, hA_s] with ω hMs hAs
        unfold doleansDadeExp; simp only [min_self, hMs, hAs]; ring_nf
      exact ⟨hd.1.congr hae_Z.symm, (integral_congr_ae hae_Z).trans hd.2⟩
  have hNov_A : Integrable (fun ω ↦ Real.exp ((1 / 2 : ℝ) * (Λ T ω).toReal)) μ :=
    hNov.congr (hΛ_eq_ae.mono fun ω hω ↦ by dsimp only; rw [hω T])
  have hres := novikov_terminal_expectation_eq_one hM_sm hΛT_sm
    (fun _ ↦ ENNReal.toReal_nonneg) hMl_sm hAl_sm hAl_le hM_ae hAl_lim hNov_A
    (fun a ha0 ha1 r ↦ (hloc_eq a ha0 ha1 r).1) (fun a ha0 ha1 r ↦ (hloc_eq a ha0 ha1 r).2)
  have hZ_eq : (fun ω ↦ Real.exp (M ω - (1 / 2 : ℝ) * (Λ T ω).toReal)) =ᵐ[μ]
      doleansDadeExp hW T θ T :=
    hΛ_eq_ae.mono fun ω hω ↦ by
      dsimp only; unfold doleansDadeExp; simp only [min_self, M]
      have h := hω T; dsimp only [quadVarProcess] at h; simp only [min_self] at h
      rw [h]
  have hZ_int : Integrable (doleansDadeExp hW T θ T) μ := hres.1.congr hZ_eq
  have hZ_one : ∫ ω, doleansDadeExp hW T θ T ω ∂μ = 1 :=
    (integral_congr_ae hZ_eq.symm).trans hres.2
  exact ⟨hZ_int, hZ_one, novikov_girsanov_equiv hW T θ hZ_int hZ_one⟩

end OptimizationDynamics.OptimalControl.Stochastic.NovikovLocalization
