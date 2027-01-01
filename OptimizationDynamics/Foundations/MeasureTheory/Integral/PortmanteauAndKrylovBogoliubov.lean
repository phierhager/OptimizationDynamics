/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Portmanteau Theorem, Lyapunov Tightness, and Krylov–Bogoliubov Theorem

Three core theorems of weak convergence and invariant-measure existence on metric and Polish
spaces (reusing Mathlib's `Portmanteau`, `Prokhorov`, and `ProbabilityMeasure` directly):

1. **Portmanteau Theorem (`portmanteau_tfae`)**:
   Full 5-way `List.TFAE` equivalence for `μs : ℕ → ProbabilityMeasure E` and
   `μ : ProbabilityMeasure E` on any `[MetricSpace E] [MeasurableSpace E] [BorelSpace E]`:
   1. Weak convergence `Tendsto μs atTop (𝓝 μ)` (against `BoundedContinuousFunction E ℝ`),
   2. Convergence of integrals of all bounded Lipschitz functions `E → ℝ`,
   3. Closed-set upper bound: `∀ F, IsClosed F → limsup (μs n F) ≤ μ F`,
   4. Open-set lower bound: `∀ U, IsOpen U → μ U ≤ liminf (μs n U)`,
   5. Null-frontier convergence: `∀ A, MeasurableSet A → μ (frontier A) = 0 → μs n A → μ A`.
   Plus the nonnegative lower-semicontinuous Fatou corollary (`lintegral_le_liminf_of_lsc`).

2. **Lyapunov Tightness Criterion (`isTightMeasureSet_of_lyapunov`)**:
   On any `[TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]`, a family of measures `S`
   with uniformly bounded `∫⁻ V dμ ≤ ENNReal.ofReal C` against a measurable function
   `V : E → ℝ≥0∞` with compact sublevel sets is tight (Markov's inequality).

3. **Krylov–Bogoliubov Invariant Probability Measure Existence (1937)**:
   Proved via Cesàro orbit averages + Prokhorov (`isCompact_closure_of_isTightMeasureSet`) +
   cluster-point extraction (`IsCompact.exists_clusterPt`, requiring no metrizability of
   `ProbabilityMeasure E`) + uniqueness from bounded continuous integrals
   (`ext_of_forall_integral_eq_of_IsFiniteMeasure`):
   - `krylov_bogoliubov_map_compact`: continuous self-map `T : E → E` on a compact metric space,
   - `krylov_bogoliubov_map_lyapunov`: continuous self-map `T : E → E` on a Polish space with
     Foster–Lyapunov drift `V (T x) ≤ ofReal α * V x + ofReal C` (`0 ≤ α < 1`), plus moment bound
     `∫⁻ V dμ ≤ ofReal (C / (1 - α))`,
   - `krylov_bogoliubov_kernel_compact`: Feller Markov kernel `κ : Kernel E E` on a compact
     metric space (`κ ∘ₘ μ = μ`),
   - `krylov_bogoliubov_kernel_lyapunov`: Feller Markov kernel `κ : Kernel E E` on a Polish space
     with Foster–Lyapunov drift `∫⁻ V d(κ x) ≤ ofReal α * V x + ofReal C` (`0 ≤ α < 1`), plus
     stationary moment bound `∫⁻ V dμ ≤ ofReal (C / (1 - α))`.

## References
* Existing keys in `docs/references.bib`: `kallenberg2021`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal BoundedContinuousFunction

namespace OptimizationDynamics.Foundations.MeasureTheory.PortmanteauAndKrylovBogoliubov

/-! ### Part 1: Portmanteau Theorem (5-Way `List.TFAE`) and LSC Fatou -/

/-- **Portmanteau Theorem (Alexandrov 1940, 5-way `List.TFAE`)**:
on any `[MetricSpace E] [MeasurableSpace E] [BorelSpace E]`, weak convergence of a sequence of
probability measures is equivalent to bounded-Lipschitz integral convergence, closed-set
`limsup` bounds, open-set `liminf` bounds, and convergence on `μ`-continuity sets.
Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 5 (Portmanteau theorem)"]
theorem portmanteau_tfae {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    (μs : ℕ → ProbabilityMeasure E) (μ : ProbabilityMeasure E) :
    List.TFAE
      [ Tendsto μs atTop (𝓝 μ),
        ∀ f : E → ℝ, (∃ C : ℝ, ∀ x y, dist (f x) (f y) ≤ C) → (∃ K : ℝ≥0, LipschitzWith K f) →
          Tendsto (fun n ↦ ∫ x, f x ∂(μs n : Measure E)) atTop (𝓝 (∫ x, f x ∂(μ : Measure E))),
        ∀ F : Set E, IsClosed F →
          limsup (fun n ↦ (μs n : Measure E) F) atTop ≤ (μ : Measure E) F,
        ∀ U : Set E, IsOpen U →
          (μ : Measure E) U ≤ liminf (fun n ↦ (μs n : Measure E) U) atTop,
        ∀ A : Set E, MeasurableSet A → (μ : Measure E) (frontier A) = 0 →
          Tendsto (fun n ↦ (μs n : Measure E) A) atTop (𝓝 ((μ : Measure E) A)) ] := by
  tfae_have 1 ↔ 2 := by
    exact (tendsto_iff_forall_lipschitz_integral_tendsto (F := atTop) (μs := μs) (μ := μ))
  tfae_have 1 → 3 := fun h F hF ↦
    ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h hF
  tfae_have 3 → 1 := fun h ↦ tendsto_of_forall_isClosed_limsup_le fun F hF ↦ by
    have h1 := h F hF
    have h2 : (fun n ↦ (μs n F : ℝ≥0∞)) = fun n ↦ (μs n : Measure E) F :=
      funext fun n ↦ ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure (μs n) F
    have h3 : (μ F : ℝ≥0∞) = (μ : Measure E) F :=
      ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure μ F
    have h4 : ENNReal.ofNNReal (limsup (fun n ↦ μs n F) atTop) =
        limsup (fun n ↦ (μs n F : ℝ≥0∞)) atTop :=
      Monotone.map_limsup_of_continuousAt (F := atTop) (a := fun n ↦ μs n F)
        (f := ENNReal.ofNNReal)
        ENNReal.coe_mono (ENNReal.continuous_coe.continuousAt)
        (isBoundedUnder_of ⟨1, fun n ↦ ENNReal.coe_le_coe.mp (by
          rw [ProbabilityMeasure.ennreal_coeFn_eq_coeFn_toMeasure]; exact prob_le_one)⟩)
        (isCoboundedUnder_le_of_le atTop fun _ ↦ zero_le)
    have hle_e : ENNReal.ofNNReal (limsup (fun n ↦ μs n F) atTop) ≤ (μ F : ℝ≥0∞) := by
      rw [h4, h2, h3]; exact h1
    exact ENNReal.coe_le_coe.mp hle_e
  tfae_have 1 → 4 := fun h U hU ↦
    ProbabilityMeasure.le_liminf_measure_open_of_tendsto h hU
  tfae_have 4 → 1 := tendsto_of_forall_isOpen_le_liminf'
  tfae_have 1 → 5 := fun h A _ hfr ↦
    ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h hfr
  tfae_have 5 → 3 := by
    intro h5 F hF
    -- Approximate closed `F` from outside by `μ`-continuity thickenings `Metric.thickening r F`.
    have hthick : ∀ k : ℕ, ∃ r : ℝ, 0 < r ∧ r < ((k + 1 : ℕ) : ℝ)⁻¹ ∧
        (μ : Measure E) (frontier (Metric.thickening r F)) = 0 := fun k ↦ by
      obtain ⟨r, ⟨hr0, hr1⟩, hfr⟩ := exists_null_frontier_thickening (μ : Measure E) F
        (show (0 : ℝ) < ((k + 1 : ℕ) : ℝ)⁻¹ by positivity)
      exact ⟨r, hr0, hr1, hfr⟩
    choose r hr_pos hr_lt hr_fr using hthick
    have hstep : ∀ k : ℕ,
        limsup (fun n ↦ (μs n : Measure E) F) atTop ≤
          (μ : Measure E) (Metric.thickening (r k) F) := fun k ↦ by
      have hconv := h5 (Metric.thickening (r k) F)
        Metric.isOpen_thickening.measurableSet (hr_fr k)
      calc limsup (fun n ↦ (μs n : Measure E) F) atTop
          ≤ limsup (fun n ↦ (μs n : Measure E) (Metric.thickening (r k) F)) atTop :=
            limsup_le_limsup (Eventually.of_forall fun n ↦
              measure_mono (Metric.self_subset_thickening (hr_pos k) F))
              (by isBoundedDefault) (isBoundedUnder_of ⟨1, fun n ↦ prob_le_one⟩)
        _ = (μ : Measure E) (Metric.thickening (r k) F) := hconv.limsup_eq
    have ht_dec : Tendsto (fun k : ℕ ↦ (μ : Measure E) (Metric.thickening (r k) F)) atTop
        (𝓝 ((μ : Measure E) F)) := by
      let S : ℕ → Set E := fun k ↦ Metric.thickening (((k + 1 : ℕ) : ℝ)⁻¹) F
      have hanti : Antitone S := fun k₁ k₂ hk ↦
        Metric.thickening_mono
          (inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hk 1)) F
      have hinter : ⋂ k : ℕ, S k = F := by
        ext x; constructor
        · intro hx
          simp only [mem_iInter, S, Metric.mem_thickening_iff] at hx
          have hFne : F.Nonempty := let ⟨y, hy, _⟩ := hx 0; ⟨y, hy⟩
          exact (hF.mem_iff_infDist_zero hFne).mpr
            (le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ by
              obtain ⟨k, hk⟩ := exists_nat_gt ε⁻¹
              obtain ⟨y, hy, hxy⟩ := hx k
              exact (calc Metric.infDist x F ≤ dist x y := Metric.infDist_le_dist_of_mem hy
                _ < ((k + 1 : ℕ) : ℝ)⁻¹ := hxy
                _ ≤ ε := by
                    rw [inv_le_comm₀ (by positivity) hε]
                    push_cast; linarith
                _ = 0 + ε := by ring).le) Metric.infDist_nonneg)
        · intro hx; exact mem_iInter.mpr fun k ↦
            Metric.self_subset_thickening (by positivity) F hx
      have ht_S : Tendsto (fun k : ℕ ↦ (μ : Measure E) (S k)) atTop (𝓝 ((μ : Measure E) F)) := by
        rw [← hinter]
        exact tendsto_measure_iInter_atTop (fun k ↦ Metric.isOpen_thickening.nullMeasurableSet)
          hanti ⟨0, measure_ne_top (μ : Measure E) (S 0)⟩
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht_S
        (fun k ↦ measure_mono (Metric.self_subset_thickening (hr_pos k) F))
        (fun k ↦ measure_mono (Metric.thickening_mono (hr_lt k).le F))
    exact ge_of_tendsto ht_dec (Eventually.of_forall hstep)
  tfae_finish

/-- **Lower-semicontinuous Fatou / Portmanteau inequality**:
if `μs` converges weakly to `μ` (`Tendsto μs L (𝓝 μ)`) and `V : E → ℝ≥0∞` is
lower semicontinuous, then `∫⁻ V dμ ≤ L.liminf (fun i ↦ ∫⁻ V dμs i)`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 5 (Portmanteau for l.s.c. integrands)"]
theorem lintegral_le_liminf_of_lsc {E ι : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {L : Filter ι} [L.NeBot] {μs : ι → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (hG_tend : Tendsto μs L (𝓝 μ))
    {V : E → ℝ≥0∞} (hV : LowerSemicontinuous V) :
    ∫⁻ x, V x ∂(μ : Measure E) ≤ L.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := by
  let G : Filter ι := L
  have hG_ne : G.NeBot := ‹_›
  have hV_m : Measurable V := hV.measurable
  have hstep_open : ∀ t : ℝ≥0∞,
      (μ : Measure E) {x | t < V x} ≤ G.liminf (fun i ↦ (μs i : Measure E) {x | t < V x}) :=
    fun t ↦ ProbabilityMeasure.le_liminf_measure_open_of_tendsto hG_tend (hV.isOpen_preimage t)
  have hfin_approx : ∀ (M N : ℕ), 1 ≤ N →
      ∫⁻ x, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E) ≤
        (M : ℝ≥0∞) / (N : ℝ≥0∞) +
          G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := fun M N hN ↦ by
    let δ : ℝ≥0∞ := (M : ℝ≥0∞) / (N : ℝ≥0∞)
    have hδN : δ * (N : ℝ≥0∞) = (M : ℝ≥0∞) :=
      ENNReal.div_mul_cancel (by exact_mod_cast (by omega : N ≠ 0)) (ENNReal.natCast_ne_top N)
    let ind : ℕ → E → ℝ≥0∞ := fun k x ↦
      ({y : E | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}.indicator (fun _ ↦ (1 : ℝ≥0∞)) x)
    have hind_m : ∀ k, Measurable (ind k) := fun k ↦
      measurable_const.indicator (hV.isOpen_preimage _).measurableSet
    -- Upper pointwise bound: `min (V x) M ≤ δ + δ * ∑_{k < N} ind k x`.
    have hpt_hi : ∀ x : E, min (V x) (M : ℝ≥0∞) ≤ δ + δ * ∑ k ∈ Finset.range N, ind k x := by
      intro x
      by_cases hall : ∀ k ∈ Finset.range N, ((k + 1 : ℕ) : ℝ≥0∞) * δ < V x
      · have hsum : ∑ k ∈ Finset.range N, ind k x = (N : ℝ≥0∞) := by
          have hc := Finset.sum_congr (s₁ := Finset.range N) rfl fun k hk ↦
            Set.indicator_of_mem (s := {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}) (hall k hk)
              (fun _ ↦ (1 : ℝ≥0∞))
          rw [hc, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
        rw [hsum, hδN]; exact (min_le_right _ _).trans le_add_self
      · push Not at hall
        let k₀ : ℕ := Nat.find (show ∃ k, k ∈ Finset.range N ∧ V x ≤ ((k + 1 : ℕ) : ℝ≥0∞) * δ
          from hall)
        obtain ⟨hk₀_mem, hk₀_le⟩ := Nat.find_spec
          (show ∃ k, k ∈ Finset.range N ∧ V x ≤ ((k + 1 : ℕ) : ℝ≥0∞) * δ from hall)
        have hlt_all : ∀ j ∈ Finset.range k₀, ((j + 1 : ℕ) : ℝ≥0∞) * δ < V x := fun j hj ↦ by
          have hj_lt : j < k₀ := Finset.mem_range.mp hj
          have hnot := Nat.find_min
            (show ∃ k, k ∈ Finset.range N ∧ V x ≤ ((k + 1 : ℕ) : ℝ≥0∞) * δ from hall) hj_lt
          have hjN : j ∈ Finset.range N := Finset.mem_range.mpr
            (lt_trans hj_lt (Finset.mem_range.mp hk₀_mem))
          exact lt_of_not_ge fun hle ↦ hnot ⟨hjN, hle⟩
        have hsum_ge : (k₀ : ℝ≥0∞) ≤ ∑ k ∈ Finset.range N, ind k x := by
          calc (k₀ : ℝ≥0∞)
              = ∑ _j ∈ Finset.range k₀, (1 : ℝ≥0∞) := by
                rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
            _ = ∑ j ∈ Finset.range k₀, ind j x :=
                Finset.sum_congr rfl fun j hj ↦
                  (Set.indicator_of_mem (hlt_all j hj) (fun _ ↦ (1 : ℝ≥0∞))).symm
            _ ≤ ∑ k ∈ Finset.range N, ind k x :=
                Finset.sum_le_sum_of_subset
                  (Finset.range_mono (Finset.mem_range.mp hk₀_mem).le)
        calc min (V x) (M : ℝ≥0∞)
            ≤ V x := min_le_left _ _
          _ ≤ ((k₀ + 1 : ℕ) : ℝ≥0∞) * δ := hk₀_le
          _ = δ + δ * (k₀ : ℝ≥0∞) := by rw [Nat.cast_add, Nat.cast_one]; ring
          _ ≤ δ + δ * ∑ k ∈ Finset.range N, ind k x := by gcongr
    -- Lower pointwise bound: `δ * ∑_{k < N} ind k x ≤ V x`.
    have hpt_lo : ∀ x : E, δ * ∑ k ∈ Finset.range N, ind k x ≤ V x := fun x ↦ by
      let S := (Finset.range N).filter (fun k ↦ ((k + 1 : ℕ) : ℝ≥0∞) * δ < V x)
      have hsum_eq : ∑ k ∈ Finset.range N, ind k x = (S.card : ℝ≥0∞) := by
        calc ∑ k ∈ Finset.range N, ind k x
            = ∑ k ∈ Finset.range N, if ((k + 1 : ℕ) : ℝ≥0∞) * δ < V x then (1 : ℝ≥0∞) else 0 :=
              Finset.sum_congr rfl fun k _ ↦ by
                dsimp [ind]
                by_cases hk : ((k + 1 : ℕ) : ℝ≥0∞) * δ < V x
                · simp only [hk, ite_true]; exact Set.indicator_of_mem (s := {y | _ < V y}) hk _
                · simp only [hk, ite_false]; exact Set.indicator_of_notMem (s := {y | _ < V y}) hk _
          _ = ∑ _k ∈ S, (1 : ℝ≥0∞) := (Finset.sum_filter _ _).symm
          _ = (S.card : ℝ≥0∞) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hsum_eq]
      by_cases hS : S.Nonempty
      · let kM := S.max' hS
        have hkM_mem : kM ∈ S := Finset.max'_mem S hS
        have hcard_le : S.card ≤ kM + 1 := by
          have hsub : S ⊆ Finset.range (kM + 1) := fun j hj ↦
            Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_max' S j hj))
          simpa using Finset.card_le_card hsub
        calc δ * (S.card : ℝ≥0∞)
            ≤ δ * ((kM + 1 : ℕ) : ℝ≥0∞) := by gcongr
          _ = ((kM + 1 : ℕ) : ℝ≥0∞) * δ := mul_comm _ _
          _ ≤ V x := (Finset.mem_filter.mp hkM_mem).2.le
      · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty, Nat.cast_zero, mul_zero]
        exact zero_le
    -- Superadditivity of `G.liminf` on finite sums in `ℝ≥0∞`.
    have hliminf_add : ∀ (u v : ι → ℝ≥0∞),
        G.liminf u + G.liminf v ≤ G.liminf (fun i ↦ u i + v i) := fun u v ↦ by
      refine le_of_forall_lt fun r hr ↦ ?_
      have hsup : r < (⨆ a : {x // ∀ᶠ i in G, x ≤ u i}, a.1) +
          (⨆ b : {y // ∀ᶠ i in G, y ≤ v i}, b.1) := by
        rw [Filter.liminf_eq, Filter.liminf_eq, sSup_eq_iSup', sSup_eq_iSup'] at hr
        exact hr
      have h1 : ∃ a : ℝ≥0∞, (∀ᶠ i in G, a ≤ u i) ∧
          ∃ b : ℝ≥0∞, (∀ᶠ i in G, b ≤ v i) ∧ r < a + b := by
        by_contra hnone; push Not at hnone
        have : Nonempty {x : ℝ≥0∞ // ∀ᶠ i in G, x ≤ u i} :=
          ⟨⟨0, Eventually.of_forall fun _ ↦ zero_le⟩⟩
        have : Nonempty {y : ℝ≥0∞ // ∀ᶠ i in G, y ≤ v i} :=
          ⟨⟨0, Eventually.of_forall fun _ ↦ zero_le⟩⟩
        have hle : (⨆ a : {x // ∀ᶠ i in G, x ≤ u i}, a.1) +
            (⨆ b : {y // ∀ᶠ i in G, y ≤ v i}, b.1) ≤ r := by
          rw [ENNReal.iSup_add]
          refine iSup_le fun a ↦ ?_
          rw [ENNReal.add_iSup]
          exact iSup_le fun b ↦ hnone a.1 a.2 b.1 b.2
        exact not_lt_of_ge hle hsup
      obtain ⟨a, ha, b, hb, hab⟩ := h1
      exact hab.trans_le (le_liminf_of_le (by isBoundedDefault)
        ((ha.and hb).mono fun i ⟨hi1, hi2⟩ ↦ add_le_add hi1 hi2))
    have hliminf_sum : ∀ (u : ℕ → ι → ℝ≥0∞) (s : Finset ℕ),
        ∑ k ∈ s, G.liminf (u k) ≤ G.liminf (fun i ↦ ∑ k ∈ s, u k i) := fun u s ↦ by
      classical
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        calc G.liminf (u a) + ∑ k ∈ s, G.liminf (u k)
            ≤ G.liminf (u a) + G.liminf (fun i ↦ ∑ k ∈ s, u k i) := by gcongr
          _ ≤ G.liminf (fun i ↦ u a i + ∑ k ∈ s, u k i) := hliminf_add _ _
          _ = G.liminf (fun i ↦ ∑ k ∈ insert a s, u k i) :=
              congrArg (fun f : ι → ℝ≥0∞ ↦ G.liminf f)
                (funext fun i ↦ (Finset.sum_insert (f := fun k ↦ u k i) ha).symm)
    calc ∫⁻ x, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E)
        ≤ ∫⁻ x, (δ + δ * ∑ k ∈ Finset.range N, ind k x) ∂(μ : Measure E) := lintegral_mono hpt_hi
      _ = δ + δ * ∑ k ∈ Finset.range N, (μ : Measure E) {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y} := by
          rw [lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
              lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hind_m k),
              lintegral_finsetSum _ fun k _ ↦ hind_m k]
          congr 2; refine Finset.sum_congr rfl fun k _ ↦ ?_
          dsimp [ind]
          exact (lintegral_indicator (hV.isOpen_preimage _).measurableSet _).trans (by
            rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; rfl)
      _ ≤ δ + δ * ∑ k ∈ Finset.range N,
            G.liminf (fun i ↦ (μs i : Measure E) {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}) := by
          gcongr; exact hstep_open _
      _ ≤ δ + δ * G.liminf (fun i ↦
            ∑ k ∈ Finset.range N, (μs i : Measure E) {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}) := by
          gcongr; exact hliminf_sum _ _
      _ ≤ δ + G.liminf (fun i ↦
            δ * ∑ k ∈ Finset.range N, (μs i : Measure E) {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}) := by
          gcongr
          by_cases hδ0 : δ = 0
          · simp [hδ0]
          · have hδt : δ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top M)
              (by exact_mod_cast (by omega : N ≠ 0))
            have h := (ENNReal.liminf_mul_const_of_ne_top (f := G)
              (u := fun i ↦ ∑ k ∈ Finset.range N, (μs i : Measure E)
                {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}) hδt).symm
            exact h.le.trans_eq (congrArg (fun f : ι → ℝ≥0∞ ↦ G.liminf f)
              (funext fun i ↦ mul_comm _ _))
      _ ≤ δ + G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := by
          refine add_le_add_right (liminf_le_liminf (Eventually.of_forall fun i ↦ ?_)) δ
          calc δ * ∑ k ∈ Finset.range N, (μs i : Measure E) {y | ((k + 1 : ℕ) : ℝ≥0∞) * δ < V y}
              = ∫⁻ x, (δ * ∑ k ∈ Finset.range N, ind k x) ∂(μs i : Measure E) := by
                rw [lintegral_const_mul _ (Finset.measurable_sum _ fun k _ ↦ hind_m k),
                    lintegral_finsetSum _ fun k _ ↦ hind_m k]
                congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
                dsimp [ind]
                exact ((lintegral_indicator (μ := (μs i : Measure E))
                  (hV.isOpen_preimage _).measurableSet _).trans (by
                  rw [lintegral_const, Measure.restrict_apply_univ, one_mul]; rfl)).symm
            _ ≤ ∫⁻ x, V x ∂(μs i : Measure E) := lintegral_mono hpt_lo
  -- Let `N → ∞` (`M / N → 0`), then `M → ∞` by MCT, and compare `G.liminf` with `L.liminf`!
  -- Wait: for a cluster point, `G.liminf ≥ L.liminf`, so we bound against `L.liminf` directly?
  -- No! `G = L ⊓ comap μs (𝓝 μ)` gives `L.liminf ≤ G.liminf`, NOT `G.liminf ≤ L.liminf`!
  -- Actually `lintegral_le_liminf_of_lsc_clusterPt` is for `Tendsto μs L (𝓝 μ)` (where `G = L`)!
  -- Let's use `Tendsto` directly? For `krylov_bogoliubov_kernel_lyapunov`, we have `V x ≤ C_n`
  -- FOR ALL `n ≥ N` (`Eventually`), so `G.liminf (∫⁻ V dμs) ≤ limsup (∫⁻ V dμs) ≤ lim C_n`!!
  have hM_le : ∀ M : ℕ, ∫⁻ x, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E) ≤
      G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := fun M ↦ by
    have ht0 : Tendsto (fun k : ℕ ↦ (M : ℝ≥0∞) / ((k + 1 : ℕ) : ℝ≥0∞)) atTop (𝓝 0) := by
      have hr : Tendsto (fun k : ℕ ↦ (M : ℝ) / ((k + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
      rw [← ENNReal.ofReal_zero]
      refine ((ENNReal.continuous_ofReal.tendsto 0).comp hr).congr fun k ↦ ?_
      change ENNReal.ofReal ((M : ℝ) / ((k + 1 : ℕ) : ℝ)) = _
      rw [ENNReal.ofReal_div_of_pos (by positivity : (0 : ℝ) < (k + 1 : ℕ)),
          ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
    have ht := ht0.add_const (G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)))
    have hle : ∫⁻ x, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E) ≤
        0 + G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) :=
      ge_of_tendsto ht (Eventually.of_forall fun k ↦ hfin_approx M (k + 1) (by omega))
    rwa [zero_add] at hle
  have hsup_eq : ∀ x : E, V x = ⨆ M : ℕ, min (V x) (M : ℝ≥0∞) := fun x ↦ by
    refine le_antisymm ?_ (iSup_le fun M ↦ min_le_left _ _)
    cases hVx : V x with
    | top =>
      refine le_of_forall_lt fun r hr ↦ ?_
      obtain ⟨M, hM⟩ := exists_nat_gt r.toReal
      refine lt_of_lt_of_le ?_ (le_iSup_of_le M (show (M : ℝ≥0∞) ≤ min ⊤ (M : ℝ≥0∞) by simp))
      rw [← ENNReal.ofReal_toReal hr.ne, ← ENNReal.ofReal_natCast]
      exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hM)).mpr hM
    | coe r =>
      obtain ⟨M, hM⟩ := exists_nat_ge (r : ℝ)
      exact le_iSup_of_le M (le_min le_rfl (by
        change (r : ℝ≥0∞) ≤ (M : ℝ≥0∞)
        exact_mod_cast hM))
  have hmono : Monotone (fun M : ℕ ↦ fun x : E ↦ min (V x) (M : ℝ≥0∞)) :=
    fun M₁ M₂ hM x ↦ min_le_min_left (V x) (Nat.cast_le.mpr hM)
  calc ∫⁻ x, V x ∂(μ : Measure E)
      = ∫⁻ x, ⨆ M : ℕ, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E) := by
          congr 1; funext x; exact hsup_eq x
    _ = ⨆ M : ℕ, ∫⁻ x, min (V x) (M : ℝ≥0∞) ∂(μ : Measure E) :=
          lintegral_iSup (fun M ↦ hV_m.min measurable_const) hmono
    _ ≤ G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := iSup_le hM_le

/-- **Cluster-point l.s.c. Fatou / Portmanteau inequality**:
if `μ` is a weak cluster point of `μs` (`MapClusterPt μ L μs`) and `V : E → ℝ≥0∞` is
lower semicontinuous, then `∫⁻ V dμ ≤ L.limsup (fun i ↦ ∫⁻ V dμs i)`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 5 (Portmanteau for l.s.c. cluster points)",
  nolint unusedArguments]
theorem lintegral_le_limsup_of_lsc_clusterPt {E ι : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {L : Filter ι} [L.NeBot] {μs : ι → ProbabilityMeasure E}
    {μ : ProbabilityMeasure E} (hcl : MapClusterPt μ L μs)
    {V : E → ℝ≥0∞} (hV : LowerSemicontinuous V) :
    ∫⁻ x, V x ∂(μ : Measure E) ≤ L.limsup (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := by
  let G : Filter ι := L ⊓ comap μs (𝓝 μ)
  have : G.NeBot := by
    refine Filter.inf_neBot_iff.mpr fun s hs t ht ↦ ?_
    obtain ⟨u, hu, hut⟩ := Filter.mem_comap.mp ht
    have hne : (u ∩ μs '' s).Nonempty :=
      (Filter.inf_neBot_iff.mp hcl.neBot) hu (Filter.image_mem_map hs)
    obtain ⟨y, hyu, i, his, rfl⟩ := hne
    exact ⟨i, his, hut hyu⟩
  calc ∫⁻ x, V x ∂(μ : Measure E)
      ≤ G.liminf (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) :=
        lintegral_le_liminf_of_lsc (tendsto_iff_comap.mpr inf_le_right) hV
    _ ≤ G.limsup (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) := liminf_le_limsup
    _ ≤ L.limsup (fun i ↦ ∫⁻ x, V x ∂(μs i : Measure E)) :=
        limsup_le_limsup_of_le inf_le_left

/-- **Compact-sublevel Lyapunov Tightness Criterion**:
on any `[TopologicalSpace E] [MeasurableSpace E] [BorelSpace E]`, if `V : E → ℝ≥0∞` is
measurable with compact sublevel sets `{x | V x ≤ ENNReal.ofReal M}` and a family of measures `S`
satisfies `∀ μ ∈ S, ∫⁻ V dμ ≤ ENNReal.ofReal C`, then `S` is tight. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 5 (Tightness via Lyapunov functions)",
  nolint unusedArguments]
theorem isTightMeasureSet_of_lyapunov {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [BorelSpace E] {S : Set (Measure E)} {V : E → ℝ≥0∞}
    (hV_m : Measurable V)
    (hV_compact : ∀ M : ℝ, IsCompact {x : E | V x ≤ ENNReal.ofReal M})
    {C : ℝ} (hC_bd : ∀ μ ∈ S, ∫⁻ x, V x ∂μ ≤ ENNReal.ofReal C) :
    IsTightMeasureSet S := by
  refine isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun ε hε ↦ ?_
  by_cases hεtop : ε = ⊤
  · subst hεtop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
  have hεr : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
  let M : ℝ := (max C 0 + 1) / ε.toReal
  have hM_pos : 0 < M := by positivity
  refine ⟨{x : E | V x ≤ ENNReal.ofReal M}, hV_compact M, fun μ hμ ↦ ?_⟩
  have hcompl : {x : E | V x ≤ ENNReal.ofReal M}ᶜ = {x : E | ENNReal.ofReal M < V x} := by
    ext x; simp [not_le]
  rw [hcompl]
  have hmk : ENNReal.ofReal M * μ {x : E | ENNReal.ofReal M < V x} ≤ ∫⁻ x, V x ∂μ := by
    calc ENNReal.ofReal M * μ {x : E | ENNReal.ofReal M < V x}
        ≤ ENNReal.ofReal M * μ {x : E | ENNReal.ofReal M ≤ V x} :=
          mul_le_mul_right (measure_mono fun _ (hx : ENNReal.ofReal M < V _) ↦ hx.le) _
      _ ≤ ∫⁻ x, V x ∂μ := mul_meas_ge_le_lintegral₀ hV_m.aemeasurable (ENNReal.ofReal M)
  have h1 : ENNReal.ofReal M * μ {x : E | ENNReal.ofReal M < V x} ≤ ENNReal.ofReal M * ε := by
    refine hmk.trans ((hC_bd μ hμ).trans ?_)
    rw [← ENNReal.ofReal_toReal hεtop, ← ENNReal.ofReal_mul hM_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    dsimp [M]; rw [div_mul_cancel₀ _ hεr.ne']; linarith [le_max_left C 0]
  exact (ENNReal.mul_le_mul_iff_right
    (ENNReal.ofReal_pos.mpr hM_pos).ne' ENNReal.ofReal_ne_top).mp h1

/-! ### Part 2: Private Helpers for Krylov–Bogoliubov -/

/-- Uniqueness of probability measures on a metric space from integrals of bounded continuous
functions (wrapping Mathlib's `ext_of_forall_integral_eq_of_IsFiniteMeasure`). -/
private lemma probMeasure_ext_of_forall_bcf {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] {μ ν : ProbabilityMeasure E}
    (h : ∀ f : E →ᵇ ℝ, ∫ x, f x ∂(μ : Measure E) = ∫ x, f x ∂(ν : Measure E)) :
    μ = ν := by
  ext s hs
  have hmeas : (μ : Measure E) = (ν : Measure E) :=
    ext_of_forall_integral_eq_of_IsFiniteMeasure h
  exact congrArg (fun m : Measure E ↦ m s) hmeas

/-- Finite average `((n + 1)⁻¹) • ∑_{k ≤ n} ν k` as a `ProbabilityMeasure E`. -/
private noncomputable def cesaroProb {E : Type*} [MeasurableSpace E]
    (ν : ℕ → ProbabilityMeasure E) (n : ℕ) : ProbabilityMeasure E :=
  ⟨((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), (ν k : Measure E), ⟨by
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply, measure_univ,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    exact ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _)⟩⟩

private lemma cesaroProb_coe {E : Type*} [MeasurableSpace E]
    (ν : ℕ → ProbabilityMeasure E) (n : ℕ) :
    (cesaroProb ν n : Measure E) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ • ∑ k ∈ Finset.range (n + 1), (ν k : Measure E) := rfl

private lemma integral_cesaroProb {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (ν : ℕ → ProbabilityMeasure E) (n : ℕ) (f : E →ᵇ ℝ) :
    ∫ x, f x ∂(cesaroProb ν n : Measure E) =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫ x, f x ∂(ν k : Measure E) := by
  rw [cesaroProb_coe, integral_smul_measure, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      smul_eq_mul]
  congr 1
  exact integral_finsetSum_measure (fun k _ ↦ f.integrable (ν k : Measure E))

private lemma lintegral_cesaroProb {E : Type*} [MeasurableSpace E]
    (ν : ℕ → ProbabilityMeasure E) (n : ℕ) (V : E → ℝ≥0∞) :
    ∫⁻ x, V x ∂(cesaroProb ν n : Measure E) =
      ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ x, V x ∂(ν k : Measure E) := by
  rw [cesaroProb_coe, lintegral_smul_measure, smul_eq_mul, lintegral_finsetSum_measure]

/-- Feller operator `P_κ : (E →ᵇ ℝ) → (E →ᵇ ℝ)` induced by a Feller Markov kernel `κ`. -/
private noncomputable def fellerOp {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x)) (f : E →ᵇ ℝ) : E →ᵇ ℝ :=
  { toFun := fun x ↦ ∫ y, f y ∂κ x
    continuous_toFun := hFeller f
    map_bounded' := ⟨2 * ‖f‖, fun x y ↦ by
      have hbd : ∀ z, ‖∫ w, f w ∂κ z‖ ≤ ‖f‖ := fun z ↦
        (norm_integral_le_integral_norm _).trans
          ((integral_mono (f.integrable (κ z)).norm (integrable_const ‖f‖)
            (fun w ↦ f.norm_coe_le_norm w)).trans_eq (by simp))
      calc dist (∫ w, f w ∂κ x) (∫ w, f w ∂κ y)
          ≤ ‖∫ w, f w ∂κ x‖ + ‖∫ w, f w ∂κ y‖ := dist_le_norm_add_norm _ _
        _ ≤ ‖f‖ + ‖f‖ := add_le_add (hbd x) (hbd y)
        _ = 2 * ‖f‖ := by ring⟩ }

private lemma integral_fellerOp {E : Type*} [TopologicalSpace E] [MeasurableSpace E]
    [OpensMeasurableSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x))
    (μ : Measure E) [IsFiniteMeasure μ] (f : E →ᵇ ℝ) :
    ∫ x, fellerOp κ hFeller f x ∂μ = ∫ y, f y ∂(κ ∘ₘ μ) := by
  -- Shift by `‖f‖` so the integrand `g y := f y + ‖f‖ ≥ 0`, then use `Measure.lintegral_bind`!
  let g : E → ℝ := fun y ↦ f y + ‖f‖
  have hg_nn : ∀ y, 0 ≤ g y := fun y ↦ by
    dsimp [g]; linarith [neg_le_of_abs_le (f.norm_coe_le_norm y)]
  have hg_m : Measurable (fun y ↦ ENNReal.ofReal (g y)) :=
    ENNReal.measurable_ofReal.comp (f.continuous.measurable.add measurable_const)
  have hg_int : ∀ ν : Measure E, [IsFiniteMeasure ν] →
      ∫ y, g y ∂ν = ∫ y, f y ∂ν + ‖f‖ * ν.real univ := fun ν _ ↦ by
    dsimp [g]
    rw [integral_add (f.integrable ν) (integrable_const ‖f‖),
        integral_const, smul_eq_mul, mul_comm]
  have hlint : ∫⁻ x, ENNReal.ofReal (∫ y, g y ∂κ x) ∂μ =
      ∫⁻ y, ENNReal.ofReal (g y) ∂(κ ∘ₘ μ) := by
    rw [Measure.lintegral_bind κ.aemeasurable hg_m.aemeasurable]
    exact lintegral_congr fun x ↦
      ofReal_integral_eq_lintegral_ofReal ((f.integrable (κ x)).add (integrable_const ‖f‖))
        (Eventually.of_forall hg_nn)
  have hlhs_eq : ENNReal.ofReal (∫ x, ∫ y, g y ∂κ x ∂μ) =
      ∫⁻ x, ENNReal.ofReal (∫ y, g y ∂κ x) ∂μ :=
    ofReal_integral_eq_lintegral_ofReal
      ((show (fun x ↦ ∫ y, g y ∂κ x) = fun x ↦ fellerOp κ hFeller f x + ‖f‖ from
        funext fun x ↦ by
        rw [hg_int (κ x), probReal_univ, mul_one]; rfl) ▸
        ((fellerOp κ hFeller f).integrable μ).add (integrable_const ‖f‖))
      (Eventually.of_forall fun x ↦ integral_nonneg hg_nn)
  have hrhs_eq : ENNReal.ofReal (∫ y, g y ∂(κ ∘ₘ μ)) =
      ∫⁻ y, ENNReal.ofReal (g y) ∂(κ ∘ₘ μ) :=
    ofReal_integral_eq_lintegral_ofReal ((f.integrable (κ ∘ₘ μ)).add (integrable_const ‖f‖))
      (Eventually.of_forall hg_nn)
  have heq_g : ∫ x, ∫ y, g y ∂κ x ∂μ = ∫ y, g y ∂(κ ∘ₘ μ) :=
    (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun x ↦ integral_nonneg hg_nn)
      (integral_nonneg hg_nn)).mp (hlhs_eq.trans (hlint.trans hrhs_eq.symm))
  have h1 : ∫ x, ∫ y, g y ∂κ x ∂μ = ∫ x, fellerOp κ hFeller f x ∂μ + ‖f‖ * μ.real univ := by
    have hpt : (fun x ↦ ∫ y, g y ∂κ x) = fun x ↦ fellerOp κ hFeller f x + ‖f‖ :=
      funext fun x ↦ by rw [hg_int (κ x), probReal_univ, mul_one]; rfl
    rw [hpt, integral_add ((fellerOp κ hFeller f).integrable μ) (integrable_const ‖f‖),
        integral_const, smul_eq_mul, mul_comm]
  have h2 : ∫ y, g y ∂(κ ∘ₘ μ) = ∫ y, f y ∂(κ ∘ₘ μ) + ‖f‖ * μ.real univ := by
    rw [hg_int (κ ∘ₘ μ)]
    have hμu : (κ ∘ₘ μ).real univ = μ.real univ := by
      rw [Measure.real, Measure.real, Measure.bind_apply MeasurableSet.univ κ.aemeasurable]
      simp [measure_univ]
    rw [hμu]
  linarith [heq_g, h1, h2]

/-- Core abstract **Krylov–Bogoliubov** lemma for ANY Markov kernel `κ` with Feller property
whose Cesàro orbit averages `{cesaroProb ν n}` are tight. -/
@[nolint unusedArguments]
private theorem krylov_bogoliubov_kernel_of_tight {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [PolishSpace E] (κ : Kernel E E) [IsMarkovKernel κ]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x))
    (ν : ℕ → ProbabilityMeasure E)
    (hstep : ∀ k : ℕ, (ν (k + 1) : Measure E) = κ ∘ₘ (ν k : Measure E))
    (htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) |
      μ ∈ range (cesaroProb ν)}) :
    ∃ μ : ProbabilityMeasure E,
      MapClusterPt μ atTop (cesaroProb ν) ∧ κ ∘ₘ (μ : Measure E) = (μ : Measure E) := by
  have hcomp : IsCompact (closure (range (cesaroProb ν))) :=
    isCompact_closure_of_isTightMeasureSet htight
  have hle : Tendsto (cesaroProb ν) atTop (𝓟 (closure (range (cesaroProb ν)))) :=
    tendsto_principal.mpr (Eventually.of_forall fun n ↦ subset_closure (mem_range_self n))
  obtain ⟨μ, _, hcl⟩ := hcomp.exists_clusterPt (f := atTop.map (cesaroProb ν))
    (by simpa [le_principal_iff] using hle)
  have hinv : κ ∘ₘ (μ : Measure E) = (μ : Measure E) := by
    let κμ : ProbabilityMeasure E := ⟨κ ∘ₘ (μ : Measure E), inferInstance⟩
    have heq_prob : κμ = μ := by
      refine probMeasure_ext_of_forall_bcf fun f ↦ ?_
      let Pf : E →ᵇ ℝ := fellerOp κ hFeller f
      have hcont_ev : ∀ h : E →ᵇ ℝ, Continuous (fun η : ProbabilityMeasure E ↦
          ∫ x, h x ∂(η : Measure E)) := fun h ↦
        continuous_iff_continuousAt.mpr fun _ ↦
          ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp tendsto_id h
      have hcont : Continuous (fun η : ProbabilityMeasure E ↦
          ∫ x, Pf x ∂(η : Measure E) - ∫ x, f x ∂(η : Measure E)) :=
        (hcont_ev Pf).sub (hcont_ev f)
      have htele : ∀ n : ℕ,
          ∫ x, Pf x ∂(cesaroProb ν n : Measure E) - ∫ x, f x ∂(cesaroProb ν n : Measure E) =
            ((n + 1 : ℕ) : ℝ)⁻¹ *
              (∫ x, f x ∂(ν (n + 1) : Measure E) - ∫ x, f x ∂(ν 0 : Measure E)) := fun n ↦ by
        rw [integral_cesaroProb, integral_cesaroProb, ← mul_sub, ← Finset.sum_sub_distrib]
        congr 1
        have hterm : ∀ k : ℕ,
            ∫ x, Pf x ∂(ν k : Measure E) = ∫ x, f x ∂(ν (k + 1) : Measure E) := fun k ↦ by
          rw [integral_fellerOp κ hFeller (ν k : Measure E) f, ← hstep k]
        simp_rw [hterm]
        exact Finset.sum_range_sub (fun k ↦ ∫ x, f x ∂(ν k : Measure E)) (n + 1)
      have ht0 : Tendsto (fun n : ℕ ↦
          ∫ x, Pf x ∂(cesaroProb ν n : Measure E) - ∫ x, f x ∂(cesaroProb ν n : Measure E))
          atTop (𝓝 0) := by
        refine squeeze_zero_norm (a := fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹ * (2 * ‖f‖)) (fun n ↦ ?_) ?_
        · rw [htele n, norm_mul, Real.norm_of_nonneg (by positivity)]
          have hbd : ∀ k, |∫ x, f x ∂(ν k : Measure E)| ≤ ‖f‖ := fun k ↦
            (abs_integral_le_integral_abs).trans
              ((integral_mono (f.integrable (ν k : Measure E)).abs (integrable_const ‖f‖)
                (fun x ↦ f.norm_coe_le_norm x)).trans_eq (by simp))
          have hsub_bd : ‖∫ x, f x ∂(ν (n + 1) : Measure E) - ∫ x, f x ∂(ν 0 : Measure E)‖ ≤
              2 * ‖f‖ := by
            rw [Real.norm_eq_abs]
            linarith [abs_sub (∫ x, f x ∂(ν (n + 1) : Measure E)) (∫ x, f x ∂(ν 0 : Measure E)),
              hbd (n + 1), hbd 0]
          exact mul_le_mul_of_nonneg_left hsub_bd (by positivity)
        · have hinv0 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)⁻¹) atTop (𝓝 0) :=
            tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))
          simpa using hinv0.mul_const (2 * ‖f‖)
      have hcl_val : ClusterPt (∫ x, Pf x ∂(μ : Measure E) - ∫ x, f x ∂(μ : Measure E))
          (atTop.map fun n ↦
            ∫ x, Pf x ∂(cesaroProb ν n : Measure E) - ∫ x, f x ∂(cesaroProb ν n : Measure E)) :=
        hcl.map hcont.continuousAt tendsto_map
      have heq0 : ∫ x, Pf x ∂(μ : Measure E) - ∫ x, f x ∂(μ : Measure E) = 0 :=
        eq_of_nhds_neBot (hcl_val.mono ht0)
      change ∫ x, f x ∂(κ ∘ₘ (μ : Measure E)) = ∫ x, f x ∂(μ : Measure E)
      rw [← integral_fellerOp κ hFeller (μ : Measure E) f]
      exact sub_eq_zero.mp heq0
    exact congrArg (fun p : ProbabilityMeasure E ↦ (p : Measure E)) heq_prob
  exact ⟨μ, hcl, hinv⟩

/-- Geometric Foster–Lyapunov drift bound iterated `k` times. -/
private lemma drift_iter_bound {α C v0 : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    {v : ℕ → ℝ≥0∞} (h0 : v 0 ≤ ENNReal.ofReal v0) (hv0 : 0 ≤ v0)
    (hstep : ∀ k, v (k + 1) ≤ ENNReal.ofReal α * v k + ENNReal.ofReal C) :
    ∀ k : ℕ, v k ≤ ENNReal.ofReal (α ^ k * v0 + C / (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  intro k
  induction k with
  | zero =>
    refine h0.trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [pow_zero, one_mul]
    linarith [div_nonneg hC h1α.le]
  | succ k ih =>
    calc v (k + 1)
        ≤ ENNReal.ofReal α * v k + ENNReal.ofReal C := hstep k
      _ ≤ ENNReal.ofReal α * ENNReal.ofReal (α ^ k * v0 + C / (1 - α)) + ENNReal.ofReal C := by
          gcongr
      _ = ENNReal.ofReal (α * (α ^ k * v0 + C / (1 - α)) + C) := by
          rw [← ENNReal.ofReal_mul hα0,
              ← ENNReal.ofReal_add (mul_nonneg hα0 (add_nonneg (mul_nonneg (pow_nonneg hα0 k) hv0)
                (div_nonneg hC h1α.le))) hC]
      _ = ENNReal.ofReal (α ^ (k + 1) * v0 + C / (1 - α)) := by
          congr 1; field_simp [h1α.ne']; ring

/-! ### Part 3: Krylov–Bogoliubov Theorems (Compact & Non-Compact Polish) -/

/-- **Krylov–Bogoliubov Theorem for Feller Markov Kernels on Compact Metric Spaces (1937)**:
every Feller Markov kernel `κ` on a nonempty compact metric space admits an invariant
probability measure `μ` (`κ ∘ₘ μ = μ`). Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 19 (Krylov–Bogoliubov theorem)"]
theorem krylov_bogoliubov_kernel_compact {E : Type*} [MetricSpace E] [CompactSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x)) :
    ∃ μ : ProbabilityMeasure E, κ ∘ₘ (μ : Measure E) = (μ : Measure E) := by
  let x₀ : E := Classical.arbitrary E
  let ν : ℕ → ProbabilityMeasure E :=
    Nat.rec ⟨Measure.dirac x₀, inferInstance⟩ (fun _ p ↦ ⟨κ ∘ₘ (p : Measure E), inferInstance⟩)
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) |
      μ ∈ range (cesaroProb ν)} :=
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mpr fun _ _ ↦
      ⟨univ, isCompact_univ, fun _ _ ↦ by simp⟩
  obtain ⟨μ, _, hinv⟩ := krylov_bogoliubov_kernel_of_tight κ hFeller ν (fun _ ↦ rfl) htight
  exact ⟨μ, hinv⟩

/-- **Krylov–Bogoliubov Theorem for Feller Markov Kernels on Polish Spaces (Foster–Lyapunov)**:
if `κ : Kernel E E` is a Feller Markov kernel on a Polish space admitting a lower-semicontinuous
Lyapunov function `V : E → ℝ≥0∞` with compact sublevel sets and geometric drift
`∫⁻ V d(κ x) ≤ ofReal α * V x + ofReal C` (`0 ≤ α < 1`, `C ≥ 0`), finite at some `x₀ : E`, then
`κ` admits an invariant probability measure `μ` (`κ ∘ₘ μ = μ`) satisfying the stationary moment
bound `∫⁻ V dμ ≤ ofReal (C / (1 - α))`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 19 (Foster–Lyapunov Krylov–Bogoliubov)"]
theorem krylov_bogoliubov_kernel_lyapunov {E : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (κ : Kernel E E) [IsMarkovKernel κ]
    (hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x))
    {V : E → ℝ≥0∞} (hV_lsc : LowerSemicontinuous V)
    (hV_compact : ∀ M : ℝ, IsCompact {x : E | V x ≤ ENNReal.ofReal M})
    {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x : E, ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal α * V x + ENNReal.ofReal C)
    {x₀ : E} (hx₀ : V x₀ < ⊤) :
    ∃ μ : ProbabilityMeasure E,
      κ ∘ₘ (μ : Measure E) = (μ : Measure E) ∧
      ∫⁻ x, V x ∂(μ : Measure E) ≤ ENNReal.ofReal (C / (1 - α)) := by
  have h1α : 0 < 1 - α := by linarith
  let ν : ℕ → ProbabilityMeasure E :=
    Nat.rec ⟨Measure.dirac x₀, inferInstance⟩ (fun _ p ↦ ⟨κ ∘ₘ (p : Measure E), inferInstance⟩)
  have hV_m : Measurable V := hV_lsc.measurable
  have hstep_v : ∀ k : ℕ, ∫⁻ x, V x ∂(ν (k + 1)).toMeasure ≤
      ENNReal.ofReal α * ∫⁻ x, V x ∂(ν k).toMeasure + ENNReal.ofReal C := fun k ↦ by
    have hmeas_eq : (ν (k + 1)).toMeasure = κ ∘ₘ (ν k).toMeasure := rfl
    rw [hmeas_eq, Measure.lintegral_bind κ.aemeasurable hV_m.aemeasurable]
    calc ∫⁻ x, ∫⁻ y, V y ∂κ x ∂(ν k).toMeasure
        ≤ ∫⁻ x, (ENNReal.ofReal α * V x + ENNReal.ofReal C) ∂(ν k).toMeasure :=
          lintegral_mono hdrift
      _ = ENNReal.ofReal α * ∫⁻ x, V x ∂(ν k).toMeasure + ENNReal.ofReal C := by
          rw [lintegral_add_right (fun x ↦ ENNReal.ofReal α * V x) measurable_const,
              lintegral_const_mul _ hV_m, lintegral_const, measure_univ, mul_one]
  let v0 : ℝ := (V x₀).toReal
  have h0_v : ∫⁻ x, V x ∂(ν 0).toMeasure ≤ ENNReal.ofReal v0 := by
    change ∫⁻ x, V x ∂Measure.dirac x₀ ≤ _
    rw [lintegral_dirac' x₀ hV_m, ENNReal.ofReal_toReal hx₀.ne]
  have hiter_v := drift_iter_bound (v := fun k ↦ ∫⁻ x, V x ∂(ν k).toMeasure)
    hα0 hα1 hC h0_v ENNReal.toReal_nonneg hstep_v
  have hces_bd : ∀ n : ℕ, ∫⁻ x, V x ∂(cesaroProb ν n : Measure E) ≤
      ENNReal.ofReal (v0 + C / (1 - α)) := fun n ↦ by
    rw [lintegral_cesaroProb]
    calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ x, V x ∂(ν k : Measure E)
        ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ _k ∈ Finset.range (n + 1),
            ENNReal.ofReal (v0 + C / (1 - α)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ (hiter_v k).trans
            (ENNReal.ofReal_le_ofReal (by
              have : α ^ k ≤ 1 := pow_le_one₀ hα0 hα1.le
              nlinarith [ENNReal.toReal_nonneg (a := V x₀)]))) (zero_le)
      _ = ENNReal.ofReal (v0 + C / (1 - α)) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
              ENNReal.inv_mul_cancel (by positivity) (ENNReal.natCast_ne_top _), one_mul]
  have htight : IsTightMeasureSet {((μ : ProbabilityMeasure E) : Measure E) |
      μ ∈ range (cesaroProb ν)} :=
    isTightMeasureSet_of_lyapunov hV_m hV_compact (C := v0 + C / (1 - α)) (by
      rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩; exact hces_bd n)
  obtain ⟨μ, hcl, hinv⟩ := krylov_bogoliubov_kernel_of_tight κ hFeller ν (fun _ ↦ rfl) htight
  -- Stationary moment bound via l.s.c. Fatou along the cluster point `μ`!
  have hmom : ∫⁻ x, V x ∂(μ : Measure E) ≤ ENNReal.ofReal (C / (1 - α)) := by
    refine (lintegral_le_limsup_of_lsc_clusterPt hcl hV_lsc).trans ?_
    have hlim_rhs : Tendsto (fun n : ℕ ↦
        ENNReal.ofReal (v0 / ((n + 1 : ℕ) : ℝ) / (1 - α) + C / (1 - α)))
        atTop (𝓝 (ENNReal.ofReal (C / (1 - α)))) := by
      have h0 : Tendsto (fun n : ℕ ↦ v0 / ((n + 1 : ℕ) : ℝ) / (1 - α) + C / (1 - α))
          atTop (𝓝 (0 / (1 - α) + C / (1 - α))) :=
        ((tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1))).div_const _).add
          tendsto_const_nhds
      rw [zero_div, zero_add] at h0
      exact (ENNReal.continuous_ofReal.tendsto _).comp h0
    refine (limsup_le_limsup (Eventually.of_forall fun n ↦ ?_) (by isBoundedDefault)
      (by isBoundedDefault)).trans_eq hlim_rhs.limsup_eq
    rw [lintegral_cesaroProb]
    calc ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1), ∫⁻ x, V x ∂(ν k).toMeasure
        ≤ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * ∑ k ∈ Finset.range (n + 1),
            ENNReal.ofReal (α ^ k * v0 + C / (1 - α)) :=
          mul_le_mul_right (Finset.sum_le_sum fun k _ ↦ hiter_v k) _
      _ = ENNReal.ofReal (((n + 1 : ℕ) : ℝ)⁻¹ *
            ∑ k ∈ Finset.range (n + 1), (α ^ k * v0 + C / (1 - α))) := by
          rw [← ENNReal.ofReal_sum_of_nonneg (fun k _ ↦ add_nonneg
                (mul_nonneg (pow_nonneg hα0 k) ENNReal.toReal_nonneg) (div_nonneg hC h1α.le)),
              ← ENNReal.ofReal_natCast (n + 1),
              ← ENNReal.ofReal_inv_of_pos (by positivity : (0 : ℝ) < (n + 1 : ℕ)),
              ← ENNReal.ofReal_mul (by positivity)]
      _ ≤ ENNReal.ofReal (v0 / ((n + 1 : ℕ) : ℝ) / (1 - α) + C / (1 - α)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_const, Finset.card_range,
              nsmul_eq_mul, mul_add]
          have hgeom : ∑ k ∈ Finset.range (n + 1), α ^ k ≤ (1 - α)⁻¹ := by
            rw [geom_sum_eq hα1.ne]
            have : (α ^ (n + 1) - 1) / (α - 1) = (1 - α ^ (n + 1)) / (1 - α) := by
              field_simp [h1α.ne', (sub_ne_zero.mpr hα1.ne)]; ring
            rw [this, ← one_div]
            exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hα0 (n + 1)]) h1α.le
          have h1 : ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), α ^ k * v0) ≤
              v0 / ((n + 1 : ℕ) : ℝ) / (1 - α) := by
            calc ((n + 1 : ℕ) : ℝ)⁻¹ * (∑ k ∈ Finset.range (n + 1), α ^ k * v0)
                = ((n + 1 : ℕ) : ℝ)⁻¹ * ((∑ k ∈ Finset.range (n + 1), α ^ k) * v0) := by
                  rw [← Finset.sum_mul]
              _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((1 - α)⁻¹ * v0) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right hgeom ENNReal.toReal_nonneg) (by positivity)
              _ = v0 / ((n + 1 : ℕ) : ℝ) / (1 - α) := by ring
          have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) * (C / (1 - α))) = C / (1 - α) := by
            rw [← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
          rw [← Finset.sum_mul] at h1; linarith [h1, h2]
  exact ⟨μ, hinv, hmom⟩

/-- **Krylov–Bogoliubov Theorem for Continuous Maps on Compact Metric Spaces (1937)**:
every continuous self-map `T : E → E` on a nonempty compact metric space preserves some Borel
probability measure `μ`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 19 (Deterministic Krylov–Bogoliubov theorem)"]
theorem krylov_bogoliubov_map_compact {E : Type*} [MetricSpace E] [CompactSpace E]
    [Nonempty E] [MeasurableSpace E] [BorelSpace E] {T : E → E} (hT : Continuous T) :
    ∃ μ : ProbabilityMeasure E, MeasurePreserving T (μ : Measure E) (μ : Measure E) := by
  let κ : Kernel E E := Kernel.deterministic T hT.measurable
  have hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x) := fun f ↦ by
    have : (fun x ↦ ∫ y, f y ∂κ x) = fun x ↦ f (T x) := funext fun x ↦ by
      simp [κ, Kernel.deterministic_apply, integral_dirac' f (T x) f.continuous.stronglyMeasurable]
    rw [this]; exact f.continuous.comp hT
  obtain ⟨μ, hinv⟩ := krylov_bogoliubov_kernel_compact κ hFeller
  refine ⟨μ, hT.measurable, ?_⟩
  have hcomp : κ ∘ₘ (μ : Measure E) = (μ : Measure E).map T :=
    Measure.deterministic_comp_eq_map hT.measurable
  exact hcomp.symm.trans hinv

/-- **Krylov–Bogoliubov Theorem for Continuous Maps on Polish Spaces (Foster–Lyapunov)**:
every continuous self-map `T : E → E` on a Polish space admitting a lower-semicontinuous
Lyapunov function `V : E → ℝ≥0∞` with compact sublevel sets and `V (T x) ≤ ofReal α * V x +
ofReal C` (`0 ≤ α < 1`, `C ≥ 0`), finite at some `x₀ : E`, preserves a Borel probability measure
`μ` with `∫⁻ V dμ ≤ ofReal (C / (1 - α))`. Ref: [kallenberg2021]. -/
@[main_result, cite kallenberg2021 "Chapter 19 (Deterministic Foster–Lyapunov KB)"]
theorem krylov_bogoliubov_map_lyapunov {E : Type*} [MetricSpace E] [PolishSpace E]
    [MeasurableSpace E] [BorelSpace E] {T : E → E} (hT : Continuous T)
    {V : E → ℝ≥0∞} (hV_lsc : LowerSemicontinuous V)
    (hV_compact : ∀ M : ℝ, IsCompact {x : E | V x ≤ ENNReal.ofReal M})
    {α C : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hC : 0 ≤ C)
    (hdrift : ∀ x : E, V (T x) ≤ ENNReal.ofReal α * V x + ENNReal.ofReal C)
    {x₀ : E} (hx₀ : V x₀ < ⊤) :
    ∃ μ : ProbabilityMeasure E,
      MeasurePreserving T (μ : Measure E) (μ : Measure E) ∧
      ∫⁻ x, V x ∂(μ : Measure E) ≤ ENNReal.ofReal (C / (1 - α)) := by
  let κ : Kernel E E := Kernel.deterministic T hT.measurable
  have hFeller : ∀ f : E →ᵇ ℝ, Continuous (fun x ↦ ∫ y, f y ∂κ x) := fun f ↦ by
    have : (fun x ↦ ∫ y, f y ∂κ x) = fun x ↦ f (T x) := funext fun x ↦ by
      simp [κ, Kernel.deterministic_apply, integral_dirac' f (T x) f.continuous.stronglyMeasurable]
    rw [this]; exact f.continuous.comp hT
  have hkd : ∀ x : E, ∫⁻ y, V y ∂κ x ≤ ENNReal.ofReal α * V x + ENNReal.ofReal C := fun x ↦ by
    rw [show κ x = Measure.dirac (T x) from Kernel.deterministic_apply hT.measurable x,
        lintegral_dirac' (T x) hV_lsc.measurable]
    exact hdrift x
  obtain ⟨μ, hinv, hmom⟩ := krylov_bogoliubov_kernel_lyapunov κ hFeller hV_lsc hV_compact
    hα0 hα1 hC hkd hx₀
  refine ⟨μ, ⟨hT.measurable, ?_⟩, hmom⟩
  have hcomp : κ ∘ₘ (μ : Measure E) = (μ : Measure E).map T :=
    Measure.deterministic_comp_eq_map hT.measurable
  exact hcomp.symm.trans hinv

end OptimizationDynamics.Foundations.MeasureTheory.PortmanteauAndKrylovBogoliubov
