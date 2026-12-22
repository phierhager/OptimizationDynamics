/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.ControlledSDE
import OptimizationDynamics.Foundations.Probability.Ito.Analysis.FiniteMeasureCauchySchwarz
import OptimizationDynamics.Foundations.Probability.Ito.TimeMeasureIntegral

/-! # Multidimensional Relaxed Stochastic Controls and Chattering Approximation (`16.07`)

This module lifts relaxed stochastic controls and the strong chattering approximation theorem
(`16.07`) to arbitrary state dimension `d : ℕ`, arbitrary driving Brownian dimension `m : ℕ`,
arbitrary compact nonempty control sets `U_set ⊆ U`, and general nonlinear Lipschitz-in-state,
linear-growth drift-controlled SDEs:

`dX_t = b(t, X_t, u_t) dt + ∑_{j=1}^m σ_j(t, X_t) dW^j_t`, `X₀ ∈ L²(ℱ₀)`.

*Note on generality:* strong `L²` chattering approximation holds for drift-controlled SDEs with
uncontrolled diffusion `σ(t, X_t)`. (For diffusion-controlled SDEs, strict controls approximate
relaxed controls in law / weak topology rather than strong `L²`.)

## Main definitions

* `MultidimRelaxedControl ℱ U U_set`: predictable Markov kernel `(t, ω) ↦ κ(t, ω, ·)` into
  probability measures supported on `U_set`.
* `relaxedDrift`, `relaxedCost`: relaxed drift and running-cost fields integrated against
  `κ(t, ω)`.
* `diracRelaxedControl`: canonical embedding of strict `AdmissibleControl` into relaxed controls.
* `MultidimChatteringData`: drift-controlled nonlinear SDE coefficients `(b, σ)` with joint
  continuity of `b`, uniform spatial Lipschitz constants, and linear growth on `[0, T]`.
* `multidimRelaxedCostVal`, `multidimStrictCostVal`: Bolza cost functionals
  `𝔼[∫₀^T ℓ(t, X_t, ·) dt + g(X_T)]`.

## Main results

* `relaxedDrift_diracRelaxedControl`, `relaxedCost_diracRelaxedControl`: Dirac embedding preserves
  drift and cost evaluations identically.
* `exists_finite_borel_partition`: finite disjoint Borel cover of compact `U_set` with diameter
  bound `< η`.
* `shiftedCellAvg_l2_tendsto`: shifted cell averages of any bounded predictable process on
  `t_k = k T / N` are `ℱ_{t_k}`-measurable and converge in `L²(trimMeasureT T ℱ)` as `N → ∞`.
* `multidim_nonlinear_sde_chattering_l2`: strong `L²` chattering approximation — for every
  relaxed control `κ` and `ε > 0`, there exists a piecewise-constant predictable strict control
  `u` (taking values in a finite subset of `U_set`) such that `∀ t ≤ T, 𝔼‖X^u_t - X^κ_t‖² < ε`.
* `multidim_relaxed_value_eq_strict_inf`: zero relaxation gap — for any continuous running cost
  `ℓ` (uniformly Lipschitz in `x`, linear growth on `[0, T]`) and Lipschitz terminal cost `g`,
  the infimum of the Bolza cost over strict admissible controls equals the infimum over all
  relaxed controls.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.FilteredIto.CommonContinuous
open MathFin.ItoIntegralL2
open scoped NNReal ENNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.Stochastic

open OptimizationDynamics.Probability.Multidim

/-! ### Part 1: Multidimensional relaxed controls and Dirac embedding -/

section RelaxedDef

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ}
  {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
  [MeasurableSpace U] [BorelSpace U] [SecondCountableTopology U]

/-- A multidimensional relaxed stochastic control supported on `U_set ⊆ U` is a predictable
Markov kernel `(t, ω) ↦ κ(t, ω, ·)` into probability measures on `U` concentrated on `U_set`. -/
structure MultidimRelaxedControl (ℱ : Filtration ℝ≥0 mΩ) (U : Type*)
    [MeasurableSpace U] (U_set : Set U) where
  /-- Predictable transition kernel into control distributions. -/
  kernel : @Kernel (ℝ≥0 × Ω) U ℱ.predictable inferInstance
  markov : IsMarkovKernel kernel
  supported_on : ∀ t ω, ∀ᵐ a ∂(kernel (t, ω)), a ∈ U_set

attribute [instance] MultidimRelaxedControl.markov

/-- Canonical Dirac embedding of a strict admissible control into a relaxed control. -/
def diracRelaxedControl {U_set : Set U}
    (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set)) :
    MultidimRelaxedControl ℱ U U_set where
  kernel :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    Kernel.deterministic (Function.uncurry u.control) u.predictable.measurable
  markov :=
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    Kernel.isMarkovKernel_deterministic u.predictable.measurable
  supported_on := fun t ω ↦ by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    change ∀ᵐ a ∂(Kernel.deterministic (Function.uncurry u.control)
      u.predictable.measurable (t, ω)), a ∈ U_set
    rw [Kernel.deterministic_apply u.predictable.measurable]
    simp [Function.uncurry, u.mem_constraint t ω]

/-- Evaluate a drift field `b(t, x, a)` against a relaxed control distribution `κ(t, ω)`. -/
def relaxedDrift {U_set : Set U} (b : ℝ≥0 → MultiState d → U → MultiState d)
    (κ : MultidimRelaxedControl ℱ U U_set) (t : ℝ≥0) (ω : Ω) (x : MultiState d) : MultiState d :=
  ∫ a, b t x a ∂(κ.kernel (t, ω))

/-- Evaluate a scalar running cost `ℓ(t, x, a)` against a relaxed control distribution `κ(t, ω)`. -/
def relaxedCost {U_set : Set U} (ℓ : ℝ≥0 → MultiState d → U → ℝ)
    (κ : MultidimRelaxedControl ℱ U U_set) (t : ℝ≥0) (ω : Ω) (x : MultiState d) : ℝ :=
  ∫ a, ℓ t x a ∂(κ.kernel (t, ω))

/-- Dirac embedding preserves drift evaluation identically. -/
theorem relaxedDrift_diracRelaxedControl {U_set : Set U}
    (b : ℝ≥0 → MultiState d → U → MultiState d)
    (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
    (t : ℝ≥0) (ω : Ω) (x : MultiState d) :
    relaxedDrift b (diracRelaxedControl u) t ω x = b t x (u.control t ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change ∫ a, b t x a ∂(Kernel.deterministic (Function.uncurry u.control)
    u.predictable.measurable (t, ω)) = _
  rw [Kernel.deterministic_apply u.predictable.measurable, integral_dirac]; rfl

/-- Dirac embedding preserves running cost evaluation identically. -/
theorem relaxedCost_diracRelaxedControl {U_set : Set U}
    (ℓ : ℝ≥0 → MultiState d → U → ℝ)
    (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
    (t : ℝ≥0) (ω : Ω) (x : MultiState d) :
    relaxedCost ℓ (diracRelaxedControl u) t ω x = ℓ t x (u.control t ω) := by
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change ∫ a, ℓ t x a ∂(Kernel.deterministic (Function.uncurry u.control)
    u.predictable.measurable (t, ω)) = _
  rw [Kernel.deterministic_apply u.predictable.measurable, integral_dirac]; rfl

end RelaxedDef

/-! ### Part 2: Finite-partition quantization of compact control sets -/

section Partition

variable {U : Type*} [NormedAddCommGroup U] [MeasurableSpace U] [BorelSpace U]

/-- Finite disjoint Borel cover of a compact nonempty set `U_set` by cells of radius `< η`,
each paired with a representative point `pts i ∈ U_set`. -/
theorem exists_finite_borel_partition {U_set : Set U}
    (hUc : IsCompact U_set) (hUne : U_set.Nonempty) {η : ℝ} (hη : 0 < η) :
    ∃ (p : ℕ) (_ : 0 < p) (pts : Fin p → U) (cells : Fin p → Set U),
      (∀ i, pts i ∈ U_set) ∧
      (∀ i, MeasurableSet (cells i)) ∧
      (∀ i, cells i ⊆ U_set) ∧
      (∀ i, ∀ a ∈ cells i, dist a (pts i) < η) ∧
      (Pairwise fun i j ↦ Disjoint (cells i) (cells j)) ∧
      (⋃ i, cells i) = U_set := by
  classical
  have hcover : U_set ⊆ ⋃ x ∈ U_set, Metric.ball x η := fun x hx ↦
    mem_biUnion hx (Metric.mem_ball_self hη)
  obtain ⟨Fset, hFU, hFfin, hFcover⟩ := hUc.elim_finite_subcover_image
    (fun x _ ↦ Metric.isOpen_ball (x := x) (ε := η)) hcover
  let F : Finset U := hFfin.toFinset
  have hFne : F.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hUne
    have hmem := hFcover hx₀
    simp only [mem_iUnion, exists_prop] at hmem
    obtain ⟨y, hy, _⟩ := hmem
    exact ⟨y, hFfin.mem_toFinset.mpr hy⟩
  let p := F.card
  have hp : 0 < p := F.card_pos.mpr hFne
  let e : Fin p ≃ F := F.equivFin.symm
  let pts : Fin p → U := fun i ↦ (e i).val
  let raw : Fin p → Set U := fun i ↦ U_set ∩ Metric.ball (pts i) η
  let cells : Fin p → Set U := fun i ↦ raw i \ ⋃ (j : Fin p) (_ : j < i), raw j
  have hpts_mem (i : Fin p) : pts i ∈ U_set := hFU (hFfin.mem_toFinset.mp (e i).property)
  have hraw_meas (i : Fin p) : MeasurableSet (raw i) :=
    hUc.isClosed.measurableSet.inter Metric.isOpen_ball.measurableSet
  have hcells_meas (i : Fin p) : MeasurableSet (cells i) :=
    (hraw_meas i).diff (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ hraw_meas j)
  have hcells_sub (i : Fin p) : cells i ⊆ U_set := fun a ha ↦ ha.1.1
  have hcells_dist (i : Fin p) : ∀ a ∈ cells i, dist a (pts i) < η :=
    fun a ha ↦ Metric.mem_ball.mp ha.1.2
  have hcells_disj : Pairwise fun i j ↦ Disjoint (cells i) (cells j) := by
    intro i j hij
    wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    exact Set.disjoint_left.mpr fun a hai haj ↦ haj.2 (mem_iUnion₂.mpr ⟨i, hlt, hai.1⟩)
  have hcells_union : (⋃ i, cells i) = U_set := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, hi⟩ := mem_iUnion.mp ha
      exact hcells_sub i hi
    · intro ha
      have hex : ∃ n : ℕ, ∃ h : n < p, a ∈ raw ⟨n, h⟩ := by
        have hcov := hFcover ha
        simp only [mem_iUnion, exists_prop] at hcov
        obtain ⟨y, hy, hball⟩ := hcov
        exact ⟨(e.symm ⟨y, hFfin.mem_toFinset.mpr hy⟩).val,
          (e.symm ⟨y, hFfin.mem_toFinset.mpr hy⟩).isLt, ha, by simpa [pts] using hball⟩
      let i₀ := Nat.find hex
      obtain ⟨hi₀_lt, hi₀_mem⟩ := Nat.find_spec hex
      refine mem_iUnion.mpr ⟨⟨i₀, hi₀_lt⟩, hi₀_mem, ?_⟩
      intro hmem
      obtain ⟨j, hjlt, hjmem⟩ := mem_iUnion₂.mp hmem
      exact Nat.find_min hex hjlt ⟨j.isLt, hjmem⟩
  exact ⟨p, hp, pts, cells, hpts_mem, hcells_meas, hcells_sub, hcells_dist, hcells_disj,
    hcells_union⟩

end Partition

/-! ### Part 3: Predictable random half-open intervals and shifted cell averages -/

section CellAverage

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- For any `t₀ : ℝ≥0` and any `ℱ t₀`-measurable `a : Ω → ℝ≥0` with `t₀ ≤ a ω`, the strict
epigraph `{(t, ω) | a ω < t}` is predictable. -/
theorem measurableSet_predictable_lt_of_adapted {t₀ : ℝ≥0} {a : Ω → ℝ≥0}
    (ha_meas : Measurable[ℱ t₀] a) (ha_ge : ∀ ω, t₀ ≤ a ω) :
    MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | a z.2 < z.1} := by
  have heq : {z : ℝ≥0 × Ω | a z.2 < z.1} =
      ⋃ q : ℚ, if t₀ ≤ Real.toNNReal (q : ℝ) then
        Ioi (Real.toNNReal (q : ℝ)) ×ˢ {ω | a ω < Real.toNNReal (q : ℝ)}
      else ∅ := by
    ext ⟨t, ω⟩
    simp only [mem_ofPred_eq, mem_iUnion]
    constructor
    · intro hlt
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn (show (a ω : ℝ) < (t : ℝ) by exact_mod_cast hlt)
      have hq_nn : 0 ≤ (q : ℝ) := (NNReal.coe_nonneg (a ω)).trans hq1.le
      have hqr_gt : a ω < Real.toNNReal (q : ℝ) := by
        have h_lt : (a ω : ℝ) < (Real.toNNReal (q : ℝ) : ℝ) := by
          rwa [Real.coe_toNNReal _ hq_nn]
        exact_mod_cast h_lt
      have hqr_lt : Real.toNNReal (q : ℝ) < t := by
        have h_lt : (Real.toNNReal (q : ℝ) : ℝ) < (t : ℝ) := by
          rwa [Real.coe_toNNReal _ hq_nn]
        exact_mod_cast h_lt
      refine ⟨q, ?_⟩
      rw [ite_eq_left ((ha_ge ω).trans hqr_gt.le)]
      exact ⟨hqr_lt, hqr_gt⟩
    · rintro ⟨q, hq⟩
      split_ifs at hq with ht0
      · exact hq.2.trans hq.1
      · exact hq.elim
  rw [heq]
  refine @MeasurableSet.iUnion _ _ ℱ.predictable _ _ fun q ↦ ?_
  split_ifs with ht0
  · exact measurableSet_predictable_Ioi_prod
      ((ha_meas.mono (ℱ.mono ht0) le_rfl) measurableSet_Iio)
  · exact @MeasurableSet.empty _ ℱ.predictable

/-- For any `t₀ : ℝ≥0` and any `ℱ t₀`-measurable endpoints `t₀ ≤ a ω ≤ b ω`, the random half-open
interval `{(t, ω) | a ω < t ∧ t ≤ b ω}` is predictable. -/
theorem measurableSet_predictable_Ioc_random {t₀ : ℝ≥0} {a b : Ω → ℝ≥0}
    (ha_meas : Measurable[ℱ t₀] a) (hb_meas : Measurable[ℱ t₀] b)
    (ha_ge : ∀ ω, t₀ ≤ a ω) (hb_ge : ∀ ω, t₀ ≤ b ω) :
    MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | a z.2 < z.1 ∧ z.1 ≤ b z.2} := by
  have h1 := measurableSet_predictable_lt_of_adapted ha_meas ha_ge
  have h2 := (measurableSet_predictable_lt_of_adapted hb_meas hb_ge).compl
  have heq : {z : ℝ≥0 × Ω | a z.2 < z.1 ∧ z.1 ≤ b z.2} =
      {z : ℝ≥0 × Ω | a z.2 < z.1} ∩ {z : ℝ≥0 × Ω | b z.2 < z.1}ᶜ := by
    ext ⟨t, ω⟩; simp [not_lt]
  rw [heq]
  exact h1.inter h2

/-- Shifted cell-average value of `w` on the uniform grid `t_k = k * T / N`:
constant `c₀` on cell `0`, and `Δ⁻¹ ∫_{t_{k-1}}^{t_k} w(s, ω) ds` on cell `k ≥ 1`. -/
def shiftedCellAvgVal (T : ℝ≥0) (N : ℕ) (w : ℝ≥0 → Ω → ℝ) (c₀ : ℝ)
    (k : Fin N) (ω : Ω) : ℝ :=
  if k.val = 0 then c₀
  else
    let Δ : ℝ≥0 := T / N
    ((Δ : ℝ))⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), w s ω ∂timeMeasure

/-- Time-piecewise-constant shifted cell-average process on `[0, T]`. -/
def shiftedCellAvg (T : ℝ≥0) (N : ℕ) (w : ℝ≥0 → Ω → ℝ) (c₀ : ℝ)
    (t : ℝ≥0) (ω : Ω) : ℝ :=
  let Δ : ℝ≥0 := T / N
  ∑ k : Fin N,
    (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
      (fun _ ↦ shiftedCellAvgVal T N w c₀ k ω) t

/-- `shiftedCellAvgVal` is `ℱ (k * T / N)`-measurable for any strongly predictable `w`. -/
theorem measurable_shiftedCellAvgVal (T : ℝ≥0) (N : ℕ)
    {w : ℝ≥0 → Ω → ℝ} (hw : IsStronglyPredictable ℱ w) (c₀ : ℝ) (k : Fin N) :
    Measurable[ℱ (k.val * (T / N))] (shiftedCellAvgVal T N w c₀ k) := by
  unfold shiftedCellAvgVal
  split_ifs with hk0
  · exact measurable_const
  · let _ : MeasurableSpace Ω := ℱ (k.val * (T / N))
    let Δ : ℝ≥0 := T / N
    let a : ℝ≥0 := (k.val - 1 : ℕ) * Δ
    let b : ℝ≥0 := k.val * Δ
    have hprog : StronglyMeasurable (fun p : Iic b × Ω ↦ w p.1.val p.2) :=
      hw.isStronglyProgressive b
    let g : ℝ≥0 × Ω → ℝ := fun z ↦ if z.1 ≤ b then w z.1 z.2 else 0
    have hg_sm : StronglyMeasurable g := by
      have hm_sub : MeasurableSet (Iic b ×ˢ (Set.univ : Set Ω)) :=
        measurableSet_Iic.prod MeasurableSet.univ
      have hg_eq : g = (Iic b ×ˢ Set.univ).indicator g := by
        ext ⟨t, ω⟩
        by_cases ht : t ≤ b
        · simp [Set.indicator_of_mem (show (t, ω) ∈ Iic b ×ˢ Set.univ from ⟨ht, trivial⟩)]
        · simp [g, ht]
      rw [hg_eq, stronglyMeasurable_iff_measurable]
      intro s hs
      have h_emb : MeasurableEmbedding (fun p : Iic b × Ω ↦ (p.1.val, p.2)) :=
        (MeasurableEmbedding.subtype_coe measurableSet_Iic).prodMap MeasurableEmbedding.id
      have himg : MeasurableSet
          ((fun p : Iic b × Ω ↦ (p.1.val, p.2)) '' ((fun p ↦ w p.1.val p.2) ⁻¹' s)) :=
        h_emb.measurableSet_image.mpr (hprog.measurable hs)
      by_cases h0 : (0 : ℝ) ∈ s
      · have hpre : ((Iic b ×ˢ (Set.univ : Set Ω)).indicator g) ⁻¹' s =
            (Iic b ×ˢ Set.univ)ᶜ ∪
              (fun p : Iic b × Ω ↦ (p.1.val, p.2)) '' ((fun p ↦ w p.1.val p.2) ⁻¹' s) := by
          ext ⟨t, ω⟩
          simp only [mem_preimage, mem_union, mem_compl_iff, mem_prod, mem_Iic, mem_univ,
            and_true, mem_image]
          by_cases ht : t ≤ b
          · have h_mem : (t, ω) ∈ Iic b ×ˢ Set.univ := ⟨ht, trivial⟩
            rw [Set.indicator_of_mem h_mem]
            simp only [g, ite_eq_left ht, ht, not_true_eq_false, false_or]
            refine ⟨fun h ↦ ⟨(⟨t, ht⟩, ω), h, rfl⟩,
              fun ⟨⟨⟨_, _⟩, _⟩, h, heq⟩ ↦ by cases heq; exact h⟩
          · have h_nm : (t, ω) ∉ Iic b ×ˢ Set.univ := fun h ↦ ht h.1
            simp only [Set.indicator_of_notMem h_nm, ht, h0, not_false_eq_true, true_or]
        rw [hpre]; exact hm_sub.compl.union himg
      · have hpre : ((Iic b ×ˢ (Set.univ : Set Ω)).indicator g) ⁻¹' s =
            (fun p : Iic b × Ω ↦ (p.1.val, p.2)) '' ((fun p ↦ w p.1.val p.2) ⁻¹' s) := by
          ext ⟨t, ω⟩
          simp only [mem_preimage, mem_image]
          by_cases ht : t ≤ b
          · have h_mem : (t, ω) ∈ Iic b ×ˢ Set.univ := ⟨ht, trivial⟩
            simp only [Set.indicator_of_mem h_mem, g, ite_eq_left ht]
            exact ⟨fun h ↦ ⟨(⟨t, ht⟩, ω), h, rfl⟩,
              fun ⟨⟨⟨_, _⟩, _⟩, h, heq⟩ ↦ by cases heq; exact h⟩
          · have h_nm : (t, ω) ∉ Iic b ×ˢ Set.univ := fun h ↦ ht h.1
            simp only [Set.indicator_of_notMem h_nm, h0, false_iff, not_exists, not_and]
            exact fun ⟨⟨_, ht'⟩, _⟩ _ h ↦ ht (by cases h; exact ht')
        rw [hpre]; exact himg
    have h_int_eq (ω : Ω) :
        ∫ s in Ioc a b, w s ω ∂timeMeasure = ∫ s in Ioc a b, g (s, ω) ∂timeMeasure :=
      setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by simp [g, hs.2]
    refine measurable_const.mul ?_
    have h_fn : (fun ω ↦ ∫ s in Ioc a b, w s ω ∂timeMeasure) =
        fun ω ↦ ∫ s in Ioc a b, g (s, ω) ∂timeMeasure := funext h_int_eq
    rw [h_fn]
    exact (StronglyMeasurable.integral_prod_left
      (μ := timeMeasure.restrict (Ioc a b)) hg_sm).measurable

/-- Direct predictability of a single cell indicator times an `ℱ a`-measurable variable. -/
theorem isStronglyPredictable_Ioc_mul_adapted {a b : ℝ≥0} {v : Ω → ℝ}
    (hv : Measurable[ℱ a] v) :
    IsStronglyPredictable ℱ (fun t ω ↦ (Ioc a b).indicator (fun _ ↦ v ω) t) := by
  let g : ℝ≥0 × Ω → ℝ := fun z ↦ (Ioc a b).indicator (fun _ ↦ v z.2) z.1
  have hm : Measurable[ℱ.predictable] g := by
    intro s hs
    by_cases h0 : (0 : ℝ) ∈ s
    · have hpre : g ⁻¹' s = (Ioc a b ×ˢ Set.univ)ᶜ ∪ (Ioc a b ×ˢ (v ⁻¹' s)) := by
        ext ⟨t, ω⟩
        by_cases ht : t ∈ Ioc a b <;> simp [g, ht, h0]
      rw [hpre]
      exact (measurableSet_predictable_Ioc_prod a b MeasurableSet.univ).compl.union
        (measurableSet_predictable_Ioc_prod a b (hv hs))
    · have hpre : g ⁻¹' s = Ioc a b ×ˢ (v ⁻¹' s) := by
        ext ⟨t, ω⟩
        by_cases ht : t ∈ Ioc a b <;> simp [g, ht, h0]
      rw [hpre]
      exact measurableSet_predictable_Ioc_prod a b (hv hs)
  exact hm.stronglyMeasurable

/-- `shiftedCellAvg` is strongly predictable. -/
theorem isStronglyPredictable_shiftedCellAvg (T : ℝ≥0) (N : ℕ)
    {w : ℝ≥0 → Ω → ℝ} (hw : IsStronglyPredictable ℱ w) (c₀ : ℝ) :
    IsStronglyPredictable ℱ (shiftedCellAvg T N w c₀) := by
  have heq : Function.uncurry (shiftedCellAvg T N w c₀) =
      fun z ↦ ∑ k : Fin N,
        (Ioc (k.val * (T / N)) ((k.val + 1 : ℕ) * (T / N))).indicator
          (fun _ ↦ shiftedCellAvgVal T N w c₀ k z.2) z.1 := by
    ext ⟨t, ω⟩; rfl
  let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
  change StronglyMeasurable _
  rw [heq]
  exact Finset.stronglyMeasurable_fun_sum _ fun k _ ↦
    isStronglyPredictable_Ioc_mul_adapted (measurable_shiftedCellAvgVal T N hw c₀ k)

/-- Pointwise bounds `[0, 1]` are preserved by `shiftedCellAvgVal`. -/
theorem shiftedCellAvgVal_bounds (T : ℝ≥0) {N : ℕ} (hN : 0 < N)
    {w : ℝ≥0 → Ω → ℝ} (hw_meas : IsStronglyPredictable ℱ w)
    (hw0 : ∀ t ω, 0 ≤ w t ω) (hw1 : ∀ t ω, w t ω ≤ 1)
    {c₀ : ℝ} (hc0 : 0 ≤ c₀) (hc1 : c₀ ≤ 1) (k : Fin N) (ω : Ω) :
    0 ≤ shiftedCellAvgVal T N w c₀ k ω ∧ shiftedCellAvgVal T N w c₀ k ω ≤ 1 := by
  unfold shiftedCellAvgVal
  split_ifs with hk0
  · exact ⟨hc0, hc1⟩
  · by_cases hT : T = 0
    · subst hT; simp
    · let Δ : ℝ≥0 := T / N
      have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
        exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT) (Nat.cast_pos.mpr hN)
      have hmeas_t : AEStronglyMeasurable (fun s ↦ w s ω) (timeMeasure.restrict
          (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
        (((hw_meas.measurable.mono ℱ.predictable_le_prod le_rfl).comp
          (measurable_prodMk_right (y := ω))).aestronglyMeasurable)
      have hint : IntegrableOn (fun s ↦ w s ω) (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))
          timeMeasure :=
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
          ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
        Integrable.of_bound hmeas_t 1 (ae_of_all _ fun s ↦ by
          rw [Real.norm_eq_abs, abs_of_nonneg (hw0 s ω)]; exact hw1 s ω)
      have hvol : (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).toReal = (Δ : ℝ) := by
        have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
        rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
        · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
        · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith [Δ.coe_nonneg]
      constructor
      · exact mul_nonneg (inv_nonneg.mpr hΔ_pos.le) (integral_nonneg fun s ↦ hw0 s ω)
      · have hle_int : ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), w s ω ∂timeMeasure ≤
            ∫ _ in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (1 : ℝ) ∂timeMeasure :=
          integral_mono hint (integrableOn_const (by
            rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_lt_top.ne))
            (fun s ↦ hw1 s ω)
        rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol] at hle_int
        calc (Δ : ℝ)⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), w s ω ∂timeMeasure
            ≤ (Δ : ℝ)⁻¹ * (Δ : ℝ) := mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr hΔ_pos.le)
          _ = 1 := inv_mul_cancel₀ hΔ_pos.ne'

/-- Sum-to-one is preserved by `shiftedCellAvgVal`. -/
theorem shiftedCellAvgVal_sum_eq_one (T : ℝ≥0) (hT : T ≠ 0) {N : ℕ} (hN : 0 < N)
    {p : ℕ} {w : Fin p → ℝ≥0 → Ω → ℝ}
    (hw_meas : ∀ i, IsStronglyPredictable ℱ (w i))
    (hw0 : ∀ i t ω, 0 ≤ w i t ω) (hw1 : ∀ i t ω, w i t ω ≤ 1)
    (hw_sum : ∀ t ω, ∑ i : Fin p, w i t ω = 1)
    {c₀ : Fin p → ℝ} (hc_sum : ∑ i : Fin p, c₀ i = 1) (k : Fin N) (ω : Ω) :
    ∑ i : Fin p, shiftedCellAvgVal T N (w i) (c₀ i) k ω = 1 := by
  unfold shiftedCellAvgVal
  split_ifs with hk0
  · exact hc_sum
  · let Δ : ℝ≥0 := T / N
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT) (Nat.cast_pos.mpr hN)
    rw [← Finset.mul_sum, ← integral_finsetSum]
    · simp_rw [hw_sum]
      have hvol : (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).toReal = (Δ : ℝ) := by
        have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
          rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
        rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
        · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
        · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith [Δ.coe_nonneg]
      rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, hvol,
        inv_mul_cancel₀ hΔ_pos.ne']
    · intro i _
      have hmeas_t : AEStronglyMeasurable (fun s ↦ w i s ω) (timeMeasure.restrict
          (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
        (((hw_meas i).measurable.mono ℱ.predictable_le_prod le_rfl).comp
          (measurable_prodMk_right (y := ω))).aestronglyMeasurable
      have : IsFiniteMeasure (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
        ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
      exact Integrable.of_bound hmeas_t 1 (ae_of_all _ fun s ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hw0 i s ω)]; exact hw1 i s ω)

end CellAverage

/-! ### Part 4: `L²` convergence of shifted cell averages via simple-process density -/

section CellAvgL2

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  {ℱ : Filtration ℝ≥0 mΩ}

/-- Pointwise `L²` contraction of the shifted cell-average operator `shiftedCellAvg T N · 0`. -/
theorem shiftedCellAvg_l2_norm_le (T : ℝ≥0) {N : ℕ} (hN : 0 < N)
    {f : ℝ≥0 → Ω → ℝ} (hf_pred : IsStronglyPredictable ℱ f)
    (hf_mem : MemLp (Function.uncurry f) 2 (trimMeasureT (μ := μ) T ℱ)) :
    ∫ z, (shiftedCellAvg T N f 0 z.1 z.2) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) ≤
      ∫ z, (f z.1 z.2) ^ 2 ∂(trimMeasureT (μ := μ) T ℱ) := by
  by_cases hT : T = 0
  · subst hT
    have hz : trimMeasureT (μ := μ) 0 ℱ = 0 := by
      unfold trimMeasureT timeMeasureT
      rw [Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod, MeasureTheory.zero_trim]
    simp [hz]
  · let Δ : ℝ≥0 := T / N
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT) (Nat.cast_pos.mpr hN)
    have hNΔ : (N : ℝ≥0) * Δ = T := by
      dsimp only [Δ]
      exact mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN.ne')
    have hf_prod : MemLp (Function.uncurry f) 2 ((timeMeasureT T).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod hf_mem
    have hcell_disj (k₁ k₂ : Fin N) (hne : k₁ ≠ k₂) :
        Disjoint (Ioc (k₁.val * Δ) ((k₁.val + 1 : ℕ) * Δ))
          (Ioc (k₂.val * Δ) ((k₂.val + 1 : ℕ) * Δ)) := by
      wlog hlt : k₁.val < k₂.val generalizing k₁ k₂
      · exact (this k₂ k₁ hne.symm
          (lt_of_le_of_ne (not_lt.mp hlt) (fun h ↦ hne (Fin.ext h.symm)))).symm
      refine Set.disjoint_left.mpr fun t ht1 ht2 ↦ ?_
      have h1 : t ≤ (k₁.val + 1 : ℕ) * Δ := ht1.2
      have h2 : k₂.val * Δ < t := ht2.1
      have h3 : (k₁.val + 1 : ℕ) * Δ ≤ k₂.val * Δ :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) (by positivity)
      exact not_lt.mpr (h1.trans h3) h2
    have hsq_eq (t : ℝ≥0) (ω : Ω) :
        (shiftedCellAvg T N f 0 t ω) ^ 2 =
          ∑ k : Fin N,
            (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ (shiftedCellAvgVal T N f 0 k ω) ^ 2) t := by
      unfold shiftedCellAvg
      by_cases hex : ∃ k : Fin N, t ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
      · obtain ⟨k₀, hk₀⟩ := hex
        have h1 : ∑ k : Fin N,
            (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ shiftedCellAvgVal T N f 0 k ω) t =
            shiftedCellAvgVal T N f 0 k₀ ω := by
          rw [Finset.sum_eq_single k₀]
          · rw [Set.indicator_of_mem hk₀]
          · intro k _ hk
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hcell_disj k₀ k hk.symm) hk₀) _
          · intro h; exact absurd (Finset.mem_univ k₀) h
        have h2 : ∑ k : Fin N,
            (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ (shiftedCellAvgVal T N f 0 k ω) ^ 2) t =
            (shiftedCellAvgVal T N f 0 k₀ ω) ^ 2 := by
          rw [Finset.sum_eq_single k₀]
          · rw [Set.indicator_of_mem hk₀]
          · intro k _ hk
            exact Set.indicator_of_notMem (Set.disjoint_left.mp (hcell_disj k₀ k hk.symm) hk₀) _
          · intro h; exact absurd (Finset.mem_univ k₀) h
        rw [h1, h2]
      · push Not at hex
        have h1 : ∀ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
            (fun _ ↦ shiftedCellAvgVal T N f 0 k ω) t = 0 :=
          fun k ↦ Set.indicator_of_notMem (hex k) _
        have h2 : ∀ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
            (fun _ ↦ (shiftedCellAvgVal T N f 0 k ω) ^ 2) t = 0 :=
          fun k ↦ Set.indicator_of_notMem (hex k) _
        rw [Finset.sum_eq_zero fun k _ ↦ h1 k, Finset.sum_eq_zero fun k _ ↦ h2 k,
          zero_pow (by norm_num : 2 ≠ 0)]
    have htrim_l := integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
      ((isStronglyPredictable_shiftedCellAvg T N hf_pred 0).pow 2)
    have htrim_r := integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
      (hf_pred.pow 2)
    change ∫ x, (Function.uncurry (shiftedCellAvg T N f 0) ^ 2) x
        ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod) ≤
      ∫ x, (Function.uncurry f ^ 2) x
        ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod)
    rw [← htrim_l, ← htrim_r]
    have h_f_sq : Integrable (fun z : ℝ≥0 × Ω ↦ (Function.uncurry f ^ 2) z)
        ((timeMeasureT T).prod μ) := hf_prod.integrable_sq
    rw [MeasureTheory.integral_prod_symm _ h_f_sq]
    -- For a.e. `ω`, `∫_{Ioc 0 T} (shiftedCellAvg t ω)² ≤ ∫_{Ioc 0 T} (f t ω)²`
    have h_slice_le : ∀ᵐ ω ∂μ,
        ∫ t in Ioc (0 : ℝ≥0) T, (shiftedCellAvg T N f 0 t ω) ^ 2 ∂timeMeasure ≤
          ∫ t in Ioc (0 : ℝ≥0) T, (f t ω) ^ 2 ∂timeMeasure := by
      filter_upwards [hf_prod.aestronglyMeasurable.prodMk_right,
        hf_prod.integrable_sq.prod_left_ae] with ω hm hi
      have hvol (k : Fin N) :
          (timeMeasure (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ))).toReal = (Δ : ℝ) := by
        rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
        · push_cast; ring
        · push_cast; linarith
      have hsub (k : Fin N) : Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ) ⊆ Ioc 0 T := by
        intro t ht
        refine ⟨lt_of_le_of_lt zero_le ht.1, ht.2.trans ?_⟩
        rw [← hNΔ]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt) bot_le
      have hcell_le (k : Fin N) :
          ∫ t in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ),
              (shiftedCellAvgVal T N f 0 k ω) ^ 2 ∂timeMeasure ≤
            if k.val = 0 then 0
            else ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (f s ω) ^ 2 ∂timeMeasure := by
        rw [setIntegral_const, smul_eq_mul, Measure.real, hvol k]
        unfold shiftedCellAvgVal
        split_ifs with hk0
        · simp
        · have hsub_prev : Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ⊆ Ioc 0 T := by
            intro t ht
            refine ⟨lt_of_le_of_lt zero_le ht.1, ht.2.trans ?_⟩
            rw [← hNΔ]
            exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) bot_le
          have hlp : MemLp (fun s ↦ f s ω) 2
              (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
            ((memLp_two_iff_integrable_sq hm).mpr hi).mono_measure
              (Measure.restrict_mono hsub_prev le_rfl)
          have : IsFiniteMeasure
              (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
            ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                exact ENNReal.ofReal_lt_top⟩
          have hcs := MathFin.sq_integral_le_measureReal_mul hlp
          have hvol_p : (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).real
              Set.univ = (Δ : ℝ) := by
            rw [Measure.real, Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
              ENNReal.toReal_ofReal]
            · have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
              simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
            · have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
              simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
          rw [← Measure.real, hvol_p] at hcs
          have hΔ_ne : (Δ : ℝ) ≠ 0 := hΔ_pos.ne'
          calc (Δ : ℝ) * (((Δ : ℝ)⁻¹ *
                ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), f s ω ∂timeMeasure) ^ 2)
              = (Δ : ℝ)⁻¹ * (∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                  f s ω ∂timeMeasure) ^ 2 := by field_simp [hΔ_ne]
            _ ≤ (Δ : ℝ)⁻¹ * ((Δ : ℝ) *
                ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (f s ω) ^ 2 ∂timeMeasure) :=
                mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hΔ_pos.le)
            _ = ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (f s ω) ^ 2 ∂timeMeasure := by
                field_simp [hΔ_ne]
      have hlhs_eq : ∫ t in Ioc (0 : ℝ≥0) T, (shiftedCellAvg T N f 0 t ω) ^ 2 ∂timeMeasure =
          ∑ k : Fin N, ∫ t in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ),
            (shiftedCellAvgVal T N f 0 k ω) ^ 2 ∂timeMeasure := by
        simp_rw [hsq_eq]
        have : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) T)) :=
          ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
              exact ENNReal.ofReal_lt_top⟩
        rw [integral_finsetSum Finset.univ fun k _ ↦
          ((integrable_const ((shiftedCellAvgVal T N f 0 k ω) ^ 2)).indicator
            measurableSet_Ioc)]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
          Set.inter_eq_left.mpr (hsub k)]
      rw [hlhs_eq]
      calc ∑ k : Fin N, ∫ t in Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ),
              (shiftedCellAvgVal T N f 0 k ω) ^ 2 ∂timeMeasure
          ≤ ∑ k : Fin N, if k.val = 0 then 0
              else ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (f s ω) ^ 2 ∂timeMeasure :=
            Finset.sum_le_sum fun k _ ↦ hcell_le k
        _ = ∑ k : Fin N,
              ∫ s in Ioc (0 : ℝ≥0) T,
                (if k.val = 0 then (∅ : Set ℝ≥0)
                  else Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ)).indicator
                  (fun s ↦ (f s ω) ^ 2) s ∂timeMeasure := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            split_ifs with hk0
            · simp
            · have hsub_p : Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ⊆ Ioc 0 T := by
                intro t ht
                refine ⟨lt_of_le_of_lt zero_le ht.1, ht.2.trans ?_⟩
                rw [← hNΔ]
                exact mul_le_mul_of_nonneg_right (by exact_mod_cast k.isLt.le) bot_le
              rw [integral_indicator measurableSet_Ioc, Measure.restrict_restrict measurableSet_Ioc,
                Set.inter_eq_left.mpr hsub_p]
        _ ≤ ∫ s in Ioc (0 : ℝ≥0) T, (f s ω) ^ 2 ∂timeMeasure := by
            have h_fi (k : Fin N) : Integrable (fun s ↦
                (if k.val = 0 then (∅ : Set ℝ≥0)
                  else Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ)).indicator
                  (fun s ↦ (f s ω) ^ 2) s) (timeMeasure.restrict (Ioc 0 T)) := by
              split_ifs
              · simp
              · exact (hi.congr (ae_of_all _ fun s ↦ by simp)).indicator
                  measurableSet_Ioc
            rw [← integral_finsetSum Finset.univ fun k _ ↦ h_fi k]
            refine integral_mono (integrable_finsetSum _ fun k _ ↦ h_fi k)
              (hi.congr (ae_of_all _ fun s ↦ by simp)) fun s ↦ ?_
            by_cases hex : ∃ k : Fin N, k.val ≠ 0 ∧
                s ∈ Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ)
            · obtain ⟨k₀, hk0, hmem⟩ := hex
              rw [Finset.sum_eq_single k₀]
              · rw [ite_eq_right hk0]
                exact (Set.indicator_of_mem hmem (fun s ↦ (f s ω) ^ 2)).le
              · intro k _ hk
                split_ifs with hk'
                · simp
                · refine Set.indicator_of_notMem (fun hmk ↦ ?_) _
                  have hne' : (⟨k₀.val - 1, by omega⟩ : Fin N) ≠ ⟨k.val - 1, by omega⟩ := by
                    intro heq; apply hk; ext
                    have hv : k₀.val - 1 = k.val - 1 := congrArg Fin.val heq
                    omega
                  have hd := hcell_disj ⟨k₀.val - 1, by omega⟩ ⟨k.val - 1, by omega⟩ hne'
                  have h1 : (⟨k₀.val - 1, by omega⟩ : Fin N).val + 1 = k₀.val := by
                    change k₀.val - 1 + 1 = k₀.val; omega
                  have h2 : (⟨k.val - 1, by omega⟩ : Fin N).val + 1 = k.val := by
                    change k.val - 1 + 1 = k.val; omega
                  simp only [h1, h2] at hd
                  exact Set.disjoint_left.mp hd hmem hmk
              · intro h; exact absurd (Finset.mem_univ k₀) h
            · push Not at hex
              have hzero : ∑ k : Fin N,
                  (if k.val = 0 then (∅ : Set ℝ≥0)
                    else Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ)).indicator
                    (fun s ↦ (f s ω) ^ 2) s = 0 :=
                Finset.sum_eq_zero fun k _ ↦ by
                  split_ifs with hk0
                  · simp
                  · exact Set.indicator_of_notMem (hex k hk0) _
              rw [hzero]
              exact sq_nonneg _
    have h_lhs_prod_int : Integrable (fun z : ℝ≥0 × Ω ↦ (shiftedCellAvg T N f 0 z.1 z.2) ^ 2)
        ((timeMeasureT T).prod μ) := by
      have h_eq : ∀ᵐ z ∂((timeMeasureT T).prod μ),
          (shiftedCellAvg T N f 0 z.1 z.2) ^ 2 =
            ∑ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ (shiftedCellAvgVal T N f 0 k z.2) ^ 2) z.1 :=
        ae_of_all _ fun z ↦ hsq_eq z.1 z.2
      refine Integrable.congr (f := fun z : ℝ≥0 × Ω ↦
          ∑ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
            (fun _ ↦ (shiftedCellAvgVal T N f 0 k z.2) ^ 2) z.1) ?_
        (h_eq.mono fun z hz ↦ by dsimp only; exact hz.symm)
      refine integrable_finsetSum Finset.univ fun k _ ↦ ?_
      have h_cell_int : Integrable (fun ω ↦ (shiftedCellAvgVal T N f 0 k ω) ^ 2) μ := by
        unfold shiftedCellAvgVal
        split_ifs with hk0
        · simp
        · have hsub_p : Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ⊆ Ioc 0 T := by
            intro t ht
            refine ⟨lt_of_le_of_lt zero_le ht.1, ht.2.trans ?_⟩
            rw [← hNΔ]; exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr k.isLt.le) bot_le
          have hsq_p : Integrable (fun z : ℝ≥0 × Ω ↦ (f z.1 z.2) ^ 2)
              ((timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).prod μ) :=
            (hf_prod.integrable_sq.congr (ae_of_all _ fun z ↦ by
              rfl)).mono_measure
              (Measure.prod_mono (Measure.restrict_mono hsub_p le_rfl) le_rfl)
          refine (hsq_p.integral_prod_right.const_mul (Δ : ℝ)⁻¹).mono' ?_ ?_
          · have hm_val := (measurable_shiftedCellAvgVal T N hf_pred 0 k).mono (ℱ.le _) le_rfl
            have : AEStronglyMeasurable (fun ω ↦
                ((Δ : ℝ)⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                  f s ω ∂timeMeasure) ^ 2) μ := by
              have hm' := hm_val.pow_const 2
              simpa [shiftedCellAvgVal, hk0, Δ] using hm'.aestronglyMeasurable
            exact this
          · filter_upwards [hf_prod.aestronglyMeasurable.prodMk_right,
              hf_prod.integrable_sq.prod_left_ae] with ω hm hi
            rw [Real.norm_of_nonneg (sq_nonneg _)]
            have hlp : MemLp (fun s ↦ f s ω) 2
                (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
              ((memLp_two_iff_integrable_sq hm).mpr hi).mono_measure
                (Measure.restrict_mono hsub_p le_rfl)
            have : IsFiniteMeasure
                (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
              ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                  exact ENNReal.ofReal_lt_top⟩
            have hcs := MathFin.sq_integral_le_measureReal_mul hlp
            have hvol_p : (timeMeasure.restrict (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).real
                Set.univ = (Δ : ℝ) := by
              rw [Measure.real, Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc,
                ENNReal.toReal_ofReal]
              · have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
                simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
              · have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
                simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
            rw [← Measure.real, hvol_p] at hcs
            have hΔ_ne : (Δ : ℝ) ≠ 0 := hΔ_pos.ne'
            calc ((Δ : ℝ)⁻¹ *
                  ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), f s ω ∂timeMeasure) ^ 2
                = (Δ : ℝ)⁻¹ ^ 2 * (∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                    f s ω ∂timeMeasure) ^ 2 := by ring
              _ ≤ (Δ : ℝ)⁻¹ ^ 2 * ((Δ : ℝ) *
                  ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), (f s ω) ^ 2 ∂timeMeasure) :=
                  mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
              _ = (Δ : ℝ)⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                    (f s ω) ^ 2 ∂timeMeasure := by field_simp [hΔ_ne]
      have h_ind_t : Integrable (fun t : ℝ≥0 ↦
          (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator (fun _ ↦ (1 : ℝ)) t)
          (timeMeasureT T) :=
        (integrable_const (1 : ℝ)).indicator measurableSet_Ioc
      refine (h_ind_t.mul_prod h_cell_int).congr (ae_of_all _ fun z ↦ ?_)
      dsimp only
      by_cases hz : z.1 ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
      · rw [Set.indicator_of_mem hz, Set.indicator_of_mem hz, one_mul]
      · rw [Set.indicator_of_notMem hz, Set.indicator_of_notMem hz, zero_mul]
    change ∫ z : ℝ≥0 × Ω, (shiftedCellAvg T N f 0 z.1 z.2) ^ 2 ∂((timeMeasureT T).prod μ) ≤
      ∫ y : Ω, ∫ x : ℝ≥0, (Function.uncurry f ^ 2) (x, y) ∂timeMeasureT T ∂μ
    rw [MeasureTheory.integral_prod_symm _ h_lhs_prod_int]
    exact integral_mono_ae h_lhs_prod_int.integral_prod_right
      (hf_prod.integrable_sq.congr (ae_of_all _ fun z ↦ by simp)).integral_prod_right
      h_slice_le

/-- `L²` convergence of shifted cell averages for any `T`-bounded simple process `V`. -/
theorem shiftedCellAvg_simple_l2_tendsto (T : ℝ≥0) (V : TBoundedSP T ℱ)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, 0 < N₀ ∧ ∀ N ≥ N₀,
      ∫ z, (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2
        ∂(trimMeasureT (μ := μ) T ℱ) < ε := by
  by_cases hT : T = 0
  · subst hT
    refine ⟨1, Nat.one_pos, fun N _ ↦ ?_⟩
    have hz : trimMeasureT (μ := μ) 0 ℱ = 0 := by
      unfold trimMeasureT timeMeasureT
      rw [Set.Ioc_self, Measure.restrict_empty, Measure.zero_prod, MeasureTheory.zero_trim]
    simpa [hz] using hε
  · obtain ⟨C, hC⟩ := V.val.bounded_value
    let C' : ℝ := max C 0
    have hC'_nn : 0 ≤ C' := le_max_right _ _
    let K : ℕ := V.val.value.support.card
    -- On each band `p = (a, b]`, the error is supported on at most 5 cells of width `Δ = T / N`.
    let denom : ℝ := max (1 : ℝ) ((K : ℝ) ^ 2 * 5 * C' ^ 2 * (T : ℝ))
    obtain ⟨N₀, hN₀_gt⟩ := exists_nat_gt (denom / ε)
    refine ⟨max N₀ 1, lt_of_lt_of_le Nat.one_pos (le_max_right _ _), fun N hN ↦ ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.one_pos ((le_max_right _ _).trans hN)
    let Δ : ℝ≥0 := T / N
    have hΔ_pos : (0 : ℝ) < (Δ : ℝ) := by
      exact_mod_cast div_pos (pos_iff_ne_zero.mpr hT) (Nat.cast_pos.mpr hN_pos)
    have hNΔ : (N : ℝ≥0) * Δ = T := mul_div_cancel₀ T (Nat.cast_ne_zero.mpr hN_pos.ne')
    -- Linearity of `shiftedCellAvg` over `V.val.value.support` on `(0, T]`
    have h_diff_eq (t : ℝ≥0) (ht : 0 < t) (ω : Ω) :
        Function.uncurry ⇑V.val (t, ω) - shiftedCellAvg T N (⇑V.val) 0 t ω =
          ∑ p ∈ V.val.value.support,
            ((Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) t -
              shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
                (fun _ ↦ V.val.value p ω') s) 0 t ω) := by
      have h_v (s : ℝ≥0) (hs : 0 < s) :
          V.val s ω = ∑ p ∈ V.val.value.support,
            (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) s := by
        rw [SimpleProcess.apply_eq]
        have hs0 : s ≠ ⊥ := by intro h; rw [h, NNReal.bot_eq_zero] at hs; exact lt_irrefl 0 hs
        rw [Set.indicator_of_notMem (by simpa using hs0), zero_add, Finsupp.sum]
      have h_avg_lin : shiftedCellAvg T N (⇑V.val) 0 t ω =
          ∑ p ∈ V.val.value.support,
            shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
              (fun _ ↦ V.val.value p ω') s) 0 t ω := by
        unfold shiftedCellAvg
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases htk : t ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
        · rw [Set.indicator_of_mem htk]
          have h_rhs : ∑ p ∈ V.val.value.support,
              (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
                (fun _ ↦ shiftedCellAvgVal T N (fun s ω' ↦
                  (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω') s) 0 k ω) t =
              ∑ p ∈ V.val.value.support,
                shiftedCellAvgVal T N (fun s ω' ↦
                  (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω') s) 0 k ω :=
            Finset.sum_congr rfl fun _ _ ↦ Set.indicator_of_mem htk _
          rw [h_rhs]
          unfold shiftedCellAvgVal
          split_ifs with hk0
          · simp
          · rw [← Finset.mul_sum, ← integral_finsetSum]
            · dsimp only
              congr 1
              refine setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ ?_
              exact h_v s (lt_of_le_of_lt zero_le hs.1)
            · intro p _
              have : IsFiniteMeasure (timeMeasure.restrict
                  (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
                ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                    exact ENNReal.ofReal_lt_top⟩
              exact (integrable_const (V.val.value p ω)).indicator measurableSet_Ioc
        · rw [Set.indicator_of_notMem htk]
          exact (Finset.sum_eq_zero fun p _ ↦ Set.indicator_of_notMem htk _).symm
      change V.val t ω - shiftedCellAvg T N (⇑V.val) 0 t ω = _
      rw [h_v t ht, h_avg_lin, ← Finset.sum_sub_distrib]
    -- Bound each band's L² error by `5 * C'² * Δ`
    have hband (p : ℝ≥0 × ℝ≥0) (hp : p ∈ V.val.value.support) :
        ∫ z, ((Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
            shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
              (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2) ^ 2
          ∂(trimMeasureT (μ := μ) T ℱ) ≤ 5 * C' ^ 2 * (Δ : ℝ) := by
      let g : ℝ≥0 → Ω → ℝ := fun s ω ↦ (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) s
      have hg_pred : IsStronglyPredictable ℱ g :=
        isStronglyPredictable_Ioc_mul_adapted (V.val.measurable_value p)
      have hbad (t : ℝ≥0) (ht : t ∈ Ioc (0 : ℝ≥0) T) (ω : Ω) :
          (g t ω - shiftedCellAvg T N g 0 t ω) ^ 2 ≤
            if t ≤ Δ ∨
                (p.1 ≤ t ∧ t ≤ p.1 + 2 * Δ) ∨
                (p.2 ≤ t ∧ t ≤ p.2 + 2 * Δ)
            then C' ^ 2 else 0 := by
        have hvp : |V.val.value p ω| ≤ C' := by
          have h1 := hC p hp ω; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left C 0)
        have h_bnd : |g t ω - shiftedCellAvg T N g 0 t ω| ≤ C' := by
          by_cases hk_ex : ∃ k : Fin N, t ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
          · obtain ⟨k, htk⟩ := hk_ex
            have hcell_val : shiftedCellAvg T N g 0 t ω = shiftedCellAvgVal T N g 0 k ω := by
              unfold shiftedCellAvg
              rw [Finset.sum_eq_single k]
              · rw [Set.indicator_of_mem htk]
              · intro k' _ hk'
                refine Set.indicator_of_notMem (fun htk' ↦ ?_) _
                rcases lt_or_gt_of_ne hk' with hlt | hgt
                · have h1 : (k'.val + 1 : ℕ) * Δ ≤ k.val * Δ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) bot_le
                  exact not_lt.mpr (htk'.2.trans h1) htk.1
                · have h1 : (k.val + 1 : ℕ) * Δ ≤ k'.val * Δ :=
                    mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) bot_le
                  exact not_lt.mpr (htk.2.trans h1) htk'.1
              · intro h; exact absurd (Finset.mem_univ k) h
            rw [hcell_val]
            unfold shiftedCellAvgVal
            split_ifs with hk0
            · rw [sub_zero]
              by_cases hmem : t ∈ Ioc p.1 p.2
              · simpa [g, hmem] using hvp
              · simpa [g, hmem] using hC'_nn
            · -- Both `g t ω` and the cell average lie in `[0, v]` (or `[v, 0]`)!
              let α : ℝ := ((Δ : ℝ))⁻¹ * (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ∩
                Ioc p.1 p.2)).toReal
              have hvol_prev : (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).toReal =
                  (Δ : ℝ) := by
                have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
                rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
              have hα_nn : 0 ≤ α := mul_nonneg (inv_nonneg.mpr hΔ_pos.le) ENNReal.toReal_nonneg
              have hα_le : α ≤ 1 := by
                have hm : (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ) ∩
                    Ioc p.1 p.2)).toReal ≤ (Δ : ℝ) := by
                  rw [← hvol_prev]
                  exact ENNReal.toReal_mono
                    (by rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top)
                    (measure_mono Set.inter_subset_left)
                calc α ≤ (Δ : ℝ)⁻¹ * (Δ : ℝ) :=
                      mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hΔ_pos.le)
                  _ = 1 := inv_mul_cancel₀ hΔ_pos.ne'
              have havg_eq : (Δ : ℝ)⁻¹ * ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                  g s ω ∂timeMeasure = α * V.val.value p ω := by
                dsimp only [g, α]
                rw [integral_indicator measurableSet_Ioc,
                  Measure.restrict_restrict measurableSet_Ioc, Set.inter_comm,
                  setIntegral_const, smul_eq_mul, Measure.real, mul_assoc]
              rw [havg_eq]
              have hcoef : |((Ioc p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) t) - α| ≤ 1 := by
                by_cases hmem : t ∈ Ioc p.1 p.2
                · rw [Set.indicator_of_mem hmem, abs_le]; constructor <;> linarith
                · rw [Set.indicator_of_notMem hmem, zero_sub, abs_neg, abs_of_nonneg hα_nn]
                  exact hα_le
              have hg_eq : g t ω =
                  (Ioc p.1 p.2).indicator (fun _ ↦ (1 : ℝ)) t * V.val.value p ω := by
                by_cases hmem : t ∈ Ioc p.1 p.2 <;> simp [g, hmem]
              rw [hg_eq, ← sub_mul, abs_mul]
              calc _ ≤ 1 * C' := mul_le_mul hcoef hvp (abs_nonneg _) zero_le_one
                _ = C' := one_mul _
          · push Not at hk_ex
            -- `t ∈ Ioc 0 T` always lies in some cell `(k*Δ, (k+1)*Δ]`
            exfalso
            have ht_lt : t ≤ T := ht.2
            have ht_pos : (0 : ℝ) < (t : ℝ) := ht.1
            have hq_nn : 0 ≤ (t : ℝ) / (Δ : ℝ) := div_nonneg ht_pos.le hΔ_pos.le
            let k₀ : ℕ := Nat.ceil ((t : ℝ) / (Δ : ℝ)) - 1
            have hceil_pos : 0 < Nat.ceil ((t : ℝ) / (Δ : ℝ)) :=
              Nat.ceil_pos.mpr (div_pos ht_pos hΔ_pos)
            have hk0_lt : k₀ < N := by
              have hle : (t : ℝ) / (Δ : ℝ) ≤ (N : ℝ) := by
                rw [div_le_iff₀ hΔ_pos]
                exact_mod_cast (by rwa [hNΔ] : t ≤ (N : ℝ≥0) * Δ)
              have hc : Nat.ceil ((t : ℝ) / (Δ : ℝ)) ≤ N := Nat.ceil_le.mpr hle
              omega
            have h1 : (k₀ : ℝ) * (Δ : ℝ) < (t : ℝ) := by
              have hlt : (k₀ : ℝ) < (t : ℝ) / (Δ : ℝ) := by
                by_contra hge; push Not at hge
                have := Nat.ceil_le.mpr hge; omega
              exact (lt_div_iff₀ hΔ_pos).mp hlt
            have h2 : (t : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
              have hck : (k₀ + 1 : ℕ) = Nat.ceil ((t : ℝ) / (Δ : ℝ)) := by omega
              rw [hck]
              exact (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil _)
            exact hk_ex ⟨k₀, hk0_lt⟩ ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
        -- Outside the 3 bad strips `t ≤ Δ`, `[p.1, p.1 + 2Δ]`, `[p.2, p.2 + 2Δ]`, error = 0
        split_ifs with hstrip
        · exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) h_bnd 2)
        · push Not at hstrip
          obtain ⟨h_gt_Δ, h_not1, h_not2⟩ := hstrip
          have hq_pos : (0 : ℝ) < (t : ℝ) / (Δ : ℝ) := div_pos (by exact_mod_cast ht.1) hΔ_pos
          let k₀ : ℕ := Nat.ceil ((t : ℝ) / (Δ : ℝ)) - 1
          have hceil_pos : 0 < Nat.ceil ((t : ℝ) / (Δ : ℝ)) := Nat.ceil_pos.mpr hq_pos
          have hk0_lt : k₀ < N := by
            have hle : (t : ℝ) / (Δ : ℝ) ≤ (N : ℝ) := by
              rw [div_le_iff₀ hΔ_pos]
              have h1 : t ≤ (N : ℝ≥0) * Δ := by rw [hNΔ]; exact ht.2
              exact_mod_cast h1
            have hc : Nat.ceil ((t : ℝ) / (Δ : ℝ)) ≤ N := Nat.ceil_le.mpr hle
            omega
          have hk0_ne : k₀ ≠ 0 := by
            intro h0
            have hc1 : Nat.ceil ((t : ℝ) / (Δ : ℝ)) ≤ 1 := by omega
            have ht_le : (t : ℝ) ≤ (Δ : ℝ) := by
              have := (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil ((t : ℝ) / (Δ : ℝ)))
              have hc1r : (Nat.ceil ((t : ℝ) / (Δ : ℝ)) : ℝ) ≤ 1 := by exact_mod_cast hc1
              nlinarith
            exact not_le.mpr h_gt_Δ (by exact_mod_cast ht_le)
          have htk : t ∈ Ioc ((k₀ : ℝ≥0) * Δ) (((k₀ + 1 : ℕ) : ℝ≥0) * Δ) := by
            have h1 : (k₀ : ℝ) * (Δ : ℝ) < (t : ℝ) := by
              have hlt : (k₀ : ℝ) < (t : ℝ) / (Δ : ℝ) := by
                by_contra hge; push Not at hge
                have := Nat.ceil_le.mpr hge; omega
              exact (lt_div_iff₀ hΔ_pos).mp hlt
            have h2 : (t : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * (Δ : ℝ) := by
              have hck : (k₀ + 1 : ℕ) = Nat.ceil ((t : ℝ) / (Δ : ℝ)) := by omega
              rw [hck]; exact (div_le_iff₀ hΔ_pos).mp (Nat.le_ceil _)
            exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
          have hcell_val : shiftedCellAvg T N g 0 t ω =
              shiftedCellAvgVal T N g 0 ⟨k₀, hk0_lt⟩ ω := by
            unfold shiftedCellAvg
            rw [Finset.sum_eq_single ⟨k₀, hk0_lt⟩]
            · rw [Set.indicator_of_mem htk]
            · intro k' _ hk'
              refine Set.indicator_of_notMem (fun htk' ↦ ?_) _
              rcases lt_or_gt_of_ne hk' with hlt | hgt
              · have h1 : (k'.val + 1 : ℕ) * Δ ≤ k₀ * Δ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hlt) bot_le
                exact not_lt.mpr (htk'.2.trans h1) htk.1
              · have h1 : (k₀ + 1 : ℕ) * Δ ≤ k'.val * Δ :=
                  mul_le_mul_of_nonneg_right (by exact_mod_cast hgt) bot_le
                exact not_lt.mpr (htk.2.trans h1) htk'.1
            · intro h; exact absurd (Finset.mem_univ _) h
          have hgap : ∀ s ∈ Ioc ((k₀ - 1 : ℕ) * Δ) ((k₀ : ℝ≥0) * Δ),
              (s ∈ Ioc p.1 p.2 ↔ t ∈ Ioc p.1 p.2) := by
            intro s hs
            have hst_le : (t : ℝ) ≤ (s : ℝ) + 2 * (Δ : ℝ) := by
              have h1 : (s : ℝ) > ((k₀ - 1 : ℕ) : ℝ) * (Δ : ℝ) := hs.1
              have h2 : (t : ℝ) ≤ ((k₀ + 1 : ℕ) : ℝ) * (Δ : ℝ) := htk.2
              have hk1 : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
                rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0_ne), Nat.cast_one]
              push_cast at h2; rw [hk1] at h1; linarith
            have hs_lt_t : s < t := hs.2.trans_lt htk.1
            constructor
            · rintro ⟨hs1, hs2⟩
              refine ⟨hs1.trans hs_lt_t, ?_⟩
              by_contra hgt; push Not at hgt
              have hgt2 : p.2 + 2 * Δ < t := h_not2 hgt.le
              have : (p.2 : ℝ) + 2 * (Δ : ℝ) < (t : ℝ) := by exact_mod_cast hgt2
              have : (s : ℝ) ≤ (p.2 : ℝ) := hs2
              linarith
            · rintro ⟨ht1, ht2⟩
              refine ⟨?_, hs_lt_t.le.trans ht2⟩
              by_contra hle; push Not at hle
              have hgt1 : p.1 + 2 * Δ < t := h_not1 ht1.le
              have : (p.1 : ℝ) + 2 * (Δ : ℝ) < (t : ℝ) := by exact_mod_cast hgt1
              have : (s : ℝ) ≤ (p.1 : ℝ) := hle
              linarith
          have hvol_prev : (timeMeasure (Ioc ((k₀ - 1 : ℕ) * Δ) ((k₀ : ℝ≥0) * Δ))).toReal =
              (Δ : ℝ) := by
            have hk1 : ((k₀ - 1 : ℕ) : ℝ) = (k₀ : ℝ) - 1 := by
              rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0_ne), Nat.cast_one]
            rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
            · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
            · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
          rw [hcell_val, shiftedCellAvgVal, ite_eq_right hk0_ne]
          dsimp only
          have hcongr : ∫ s in Ioc ((k₀ - 1 : ℕ) * (T / ↑N)) ((k₀ : ℝ≥0) * (T / ↑N)),
              g s ω ∂timeMeasure =
              ∫ _ in Ioc ((k₀ - 1 : ℕ) * (T / ↑N)) ((k₀ : ℝ≥0) * (T / ↑N)), g t ω ∂timeMeasure :=
            setIntegral_congr_fun measurableSet_Ioc fun s hs ↦ by
              dsimp only [g]
              by_cases hmem : t ∈ Ioc p.1 p.2
              · simp [hmem, (hgap s hs).mpr hmem]
              · simp [hmem, mt (hgap s hs).mp hmem]
          rw [hcongr, setIntegral_const, smul_eq_mul, Measure.real, hvol_prev,
            inv_mul_cancel_left₀ hΔ_pos.ne', sub_self, zero_pow (by norm_num : 2 ≠ 0)]
      let bad : Set ℝ≥0 :=
        Ioc 0 Δ ∪ (Icc p.1 (p.1 + 2 * Δ) ∪ Icc p.2 (p.2 + 2 * Δ))
      have hbad_meas : MeasurableSet bad :=
        measurableSet_Ioc.union (measurableSet_Icc.union measurableSet_Icc)
      have hbad_le : timeMeasure bad ≤ ENNReal.ofReal (5 * (Δ : ℝ)) := by
        have h1 : timeMeasure bad ≤ timeMeasure (Ioc 0 Δ) +
            timeMeasure (Icc p.1 (p.1 + 2 * Δ)) + timeMeasure (Icc p.2 (p.2 + 2 * Δ)) := by
          refine (measure_union_le _ _).trans ?_
          rw [add_assoc]
          exact add_le_add le_rfl (measure_union_le _ _)
        have hv1 : timeMeasure (Ioc 0 Δ) = ENNReal.ofReal (Δ : ℝ) := by
          simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]
        have htm_Icc (a : ℝ≥0) :
            timeMeasure (Icc a (a + 2 * Δ)) = ENNReal.ofReal (2 * (Δ : ℝ)) := by
          have heq : Icc a (a + 2 * Δ) = {a} ∪ Ioc a (a + 2 * Δ) := by
            ext x; simp only [Set.mem_Icc, Set.mem_union, Set.mem_singleton_iff, Set.mem_Ioc]
            exact ⟨fun ⟨h1, h2⟩ ↦ (eq_or_lt_of_le h1).elim (fun e ↦ Or.inl e.symm)
              (fun l ↦ Or.inr ⟨l, h2⟩),
              fun h ↦ h.elim (fun e ↦ ⟨e.ge, e.le.trans le_self_add⟩)
                (fun ⟨l, h2⟩ ↦ ⟨l.le, h2⟩)⟩
          have hsing : timeMeasure {a} = 0 := by
            rw [timeMeasure, Measure.comap_apply NNReal.toReal NNReal.coe_injective
              (fun s hs ↦ measurableEmbedding_nnrealCoe.measurableSet_image.mpr hs)
              volume (measurableSet_singleton a)]
            simp
          rw [heq]
          refine le_antisymm ?_ ?_
          · calc timeMeasure ({a} ∪ Ioc a (a + 2 * Δ))
                ≤ timeMeasure {a} + timeMeasure (Ioc a (a + 2 * Δ)) := measure_union_le _ _
              _ = ENNReal.ofReal (2 * (Δ : ℝ)) := by
                  rw [hsing, zero_add, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                  congr 1; push_cast; ring
          · calc ENNReal.ofReal (2 * (Δ : ℝ))
                = timeMeasure (Ioc a (a + 2 * Δ)) := by
                  rw [MathFin.ItoIntegralL2.timeMeasure_Ioc]; congr 1; push_cast; ring
              _ ≤ timeMeasure ({a} ∪ Ioc a (a + 2 * Δ)) := measure_mono Set.subset_union_right
        have hv2 : timeMeasure (Icc p.1 (p.1 + 2 * Δ)) = ENNReal.ofReal (2 * (Δ : ℝ)) :=
          htm_Icc p.1
        have hv3 : timeMeasure (Icc p.2 (p.2 + 2 * Δ)) = ENNReal.ofReal (2 * (Δ : ℝ)) :=
          htm_Icc p.2
        rw [hv1, hv2, hv3, ← ENNReal.ofReal_add hΔ_pos.le (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)] at h1
        exact h1.trans (by ring_nf; exact le_rfl)
      have hbad_vol : (timeMeasure bad).toReal ≤ 5 * (Δ : ℝ) := by
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbad_le
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      have htrim := integral_trim (μ := (timeMeasureT T).prod μ) ℱ.predictable_le_prod
        ((hg_pred.sub (isStronglyPredictable_shiftedCellAvg T N hg_pred 0)).pow 2)
      change ∫ x, (Function.uncurry (g - shiftedCellAvg T N g 0) ^ 2) x
        ∂(((timeMeasureT T).prod μ).trim ℱ.predictable_le_prod) ≤ 5 * C' ^ 2 * (Δ : ℝ)
      rw [← htrim]
      have hdom : Integrable (fun z : ℝ≥0 × Ω ↦ bad.indicator (fun _ ↦ C' ^ 2) z.1)
          ((timeMeasureT T).prod μ) :=
        ((integrable_const (C' ^ 2)).indicator hbad_meas).comp_fst
          (μ := timeMeasureT T) (ν := μ)
      have hlhs_int : Integrable (fun z : ℝ≥0 × Ω ↦
          (g z.1 z.2 - shiftedCellAvg T N g 0 z.1 z.2) ^ 2) ((timeMeasureT T).prod μ) := by
        refine hdom.mono' ((hg_pred.sub (isStronglyPredictable_shiftedCellAvg T N hg_pred 0)).pow 2
          |>.mono ℱ.predictable_le_prod).aestronglyMeasurable ?_
        have h_ae_t : ∀ᵐ z ∂((timeMeasureT T).prod μ), z.1 ∈ Ioc (0 : ℝ≥0) T :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [h_ae_t] with z hz
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        have hb := hbad z.1 hz z.2
        by_cases hmem : z.1 ∈ bad
        · rw [Set.indicator_of_mem hmem]
          split_ifs at hb
          · exact hb
          · exact hb.trans (sq_nonneg C')
        · rw [Set.indicator_of_notMem hmem]
          have hns : ¬ (z.1 ≤ Δ ∨ (p.1 ≤ z.1 ∧ z.1 ≤ p.1 + 2 * Δ) ∨
              (p.2 ≤ z.1 ∧ z.1 ≤ p.2 + 2 * Δ)) := by
            rintro (h1 | h2 | h3)
            · exact hmem (Or.inl ⟨hz.1, h1⟩)
            · exact hmem (Or.inr (Or.inl h2))
            · exact hmem (Or.inr (Or.inr h3))
          simpa [hns] using hb
      have hle := integral_mono_ae hlhs_int hdom (by
        have h_ae_t : ∀ᵐ z ∂((timeMeasureT T).prod μ), z.1 ∈ Ioc (0 : ℝ≥0) T :=
          Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioc)
        filter_upwards [h_ae_t] with z hz
        have hb := hbad z.1 hz z.2
        by_cases hmem : z.1 ∈ bad
        · rw [Set.indicator_of_mem hmem]
          split_ifs at hb
          · exact hb
          · exact hb.trans (sq_nonneg C')
        · rw [Set.indicator_of_notMem hmem]
          have hns : ¬ (z.1 ≤ Δ ∨ (p.1 ≤ z.1 ∧ z.1 ≤ p.1 + 2 * Δ) ∨
              (p.2 ≤ z.1 ∧ z.1 ≤ p.2 + 2 * Δ)) := by
            rintro (h1 | h2 | h3)
            · exact hmem (Or.inl ⟨hz.1, h1⟩)
            · exact hmem (Or.inr (Or.inl h2))
            · exact hmem (Or.inr (Or.inr h3))
          simpa [hns] using hb)
      refine hle.trans ?_
      rw [MeasureTheory.integral_prod _ hdom]
      have hint_bad : ∫ t, bad.indicator (fun _ ↦ C' ^ 2) t ∂(timeMeasureT T) =
          C' ^ 2 * (timeMeasureT T bad).toReal := by
        rw [integral_indicator hbad_meas, setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
      have hm_le : (timeMeasureT T bad).toReal ≤ (timeMeasure bad).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt hbad_le ENNReal.ofReal_lt_top).ne
          (Measure.restrict_apply_le _ _)
      simp only [integral_const, probReal_univ, one_smul]
      calc ∫ t, bad.indicator (fun _ ↦ C' ^ 2) t ∂(timeMeasureT T)
          = C' ^ 2 * (timeMeasureT T bad).toReal := hint_bad
        _ ≤ C' ^ 2 * (5 * (Δ : ℝ)) :=
            mul_le_mul_of_nonneg_left (hm_le.trans hbad_vol) (sq_nonneg C')
        _ = 5 * C' ^ 2 * (Δ : ℝ) := by ring
    -- Combine bands via Cauchy–Schwarz `(∑ a_p)² ≤ K ∑ a_p²`
    have hV_pred : IsStronglyPredictable ℱ (⇑V.val) := V.val.isStronglyPredictable
    have h_ae_pos : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ), 0 < z.1 := by
      have hset : MeasurableSet[ℱ.predictable] {z : ℝ≥0 × Ω | z.1 ≤ 0} := by
        have := (measurableSet_predictable_Ioi_prod (𝓕 := ℱ) (i := (0 : ℝ≥0))
          MeasurableSet.univ).compl
        convert this using 1; ext ⟨t, ω⟩; simp
      rw [ae_iff]
      change trimMeasureT (μ := μ) T ℱ {z | ¬ 0 < z.1} = 0
      simp only [not_lt]
      rw [trimMeasureT, trim_measurableSet_eq ℱ.predictable_le_prod hset]
      have : {z : ℝ≥0 × Ω | z.1 ≤ 0} = Iic 0 ×ˢ Set.univ := by ext ⟨t, ω⟩; simp
      rw [this, Measure.prod_prod, timeMeasureT, Measure.restrict_apply measurableSet_Iic]
      have hem : Iic (0 : ℝ≥0) ∩ Ioc 0 T = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioc, Set.mem_empty_iff_false,
          iff_false]
        rintro ⟨h1, h2, _⟩; exact not_lt.mpr h1 h2
      rw [hem, measure_empty, zero_mul]
    have h_cs_ae : ∀ᵐ z ∂(trimMeasureT (μ := μ) T ℱ),
        (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2 ≤
          (K : ℝ) * ∑ p ∈ V.val.value.support,
            ((Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
              shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
                (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2) ^ 2 := by
      filter_upwards [h_ae_pos] with z hz
      rw [h_diff_eq z.1 hz z.2]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq V.val.value.support (fun _ ↦ (1 : ℝ))
        (fun p ↦ (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
          shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
            (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2)
      simpa [K] using hcs
    have hband_int (p : ℝ≥0 × ℝ≥0) (hp : p ∈ V.val.value.support) :
        Integrable (fun z : ℝ≥0 × Ω ↦
          ((Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
            shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
              (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2) ^ 2)
          (trimMeasureT (μ := μ) T ℱ) := by
      have hgp : IsStronglyPredictable ℱ (fun s ω ↦
          (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p ω) s) :=
        isStronglyPredictable_Ioc_mul_adapted (V.val.measurable_value p)
      have hvp_bd : ∀ ω, |V.val.value p ω| ≤ C' := fun ω ↦ by
        have h1 := hC p hp ω; rw [Real.norm_eq_abs] at h1; exact h1.trans (le_max_left C 0)
      refine Integrable.of_bound
        ((hgp.sub (isStronglyPredictable_shiftedCellAvg T N hgp 0)).pow 2).aestronglyMeasurable
        ((2 * C') ^ 2) (ae_of_all _ fun z ↦ ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : |(Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1| ≤ C' := by
        by_cases hm : z.1 ∈ Ioc p.1 p.2
        · simpa [hm] using hvp_bd z.2
        · simpa [hm] using hC'_nn
      have h2 : |shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
          (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2| ≤ C' := by
        unfold shiftedCellAvg
        by_cases hk_ex : ∃ k : Fin N, z.1 ∈ Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)
        · obtain ⟨k, htk⟩ := hk_ex
          rw [Finset.sum_eq_single k]
          · rw [Set.indicator_of_mem htk]
            unfold shiftedCellAvgVal
            split_ifs with hk0
            · simpa using hC'_nn
            · have hvol_p : (timeMeasure (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))).toReal =
                  (Δ : ℝ) := by
                have hk1 : ((k.val - 1 : ℕ) : ℝ) = (k.val : ℝ) - 1 := by
                  rw [Nat.cast_sub (Nat.pos_of_ne_zero hk0), Nat.cast_one]
                rw [MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal]
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; ring
                · simp only [NNReal.coe_mul, NNReal.coe_natCast]; rw [hk1]; linarith
              rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hΔ_pos.le)]
              have hi : |∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                  (Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) s ∂timeMeasure| ≤
                  (Δ : ℝ) * C' := by
                have : IsFiniteMeasure (timeMeasure.restrict
                    (Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ))) :=
                  ⟨by rw [Measure.restrict_apply_univ, MathFin.ItoIntegralL2.timeMeasure_Ioc]
                      exact ENNReal.ofReal_lt_top⟩
                calc _ ≤ ∫ s in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ),
                      |(Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) s| ∂timeMeasure :=
                    abs_integral_le_integral_abs
                  _ ≤ ∫ _ in Ioc ((k.val - 1 : ℕ) * Δ) (k.val * Δ), C' ∂timeMeasure :=
                    integral_mono
                      (((integrable_const (V.val.value p z.2)).indicator measurableSet_Ioc).abs)
                      (integrable_const C')
                      (fun s ↦ by by_cases hm : s ∈ Ioc p.1 p.2 <;> simp [hm, hvp_bd z.2, hC'_nn])
                  _ = (Δ : ℝ) * C' := by
                    rw [setIntegral_const, smul_eq_mul, Measure.real, hvol_p]
              calc _ ≤ (Δ : ℝ)⁻¹ * ((Δ : ℝ) * C') :=
                    mul_le_mul_of_nonneg_left hi (inv_nonneg.mpr hΔ_pos.le)
                _ = C' := inv_mul_cancel_left₀ hΔ_pos.ne' _
          · intro k' _ hk'
            refine Set.indicator_of_notMem (fun htk' ↦ ?_) _
            rcases lt_or_gt_of_ne hk' with hlt | hgt
            · exact not_lt.mpr (htk'.2.trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast hlt) bot_le)) htk.1
            · exact not_lt.mpr (htk.2.trans (mul_le_mul_of_nonneg_right
                (by exact_mod_cast hgt) bot_le)) htk'.1
          · intro h; exact absurd (Finset.mem_univ k) h
        · push Not at hk_ex
          have h0 : ∑ k : Fin N, (Ioc (k.val * Δ) ((k.val + 1 : ℕ) * Δ)).indicator
              (fun _ ↦ shiftedCellAvgVal T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
                (fun _ ↦ V.val.value p ω') s) 0 k z.2) z.1 = 0 :=
            Finset.sum_eq_zero fun k _ ↦ Set.indicator_of_notMem (hk_ex k) _
          rw [h0, abs_zero]; exact hC'_nn
      have htri : |(Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
          shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
            (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2| ≤ 2 * C' :=
        (abs_sub _ _).trans (by linarith [h1, h2])
      exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) htri 2)
    have h_lhs_int : Integrable (fun z : ℝ≥0 × Ω ↦
        (Function.uncurry ⇑V.val z - shiftedCellAvg T N (⇑V.val) 0 z.1 z.2) ^ 2)
        (trimMeasureT (μ := μ) T ℱ) :=
      ((integrable_finsetSum V.val.value.support hband_int).const_mul (K : ℝ)).mono'
        (((hV_pred.sub (isStronglyPredictable_shiftedCellAvg T N hV_pred 0)).pow 2)
          |>.aestronglyMeasurable)
        (h_cs_ae.mono fun z hz ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hz)
    have hle := integral_mono_ae h_lhs_int
      ((integrable_finsetSum V.val.value.support hband_int).const_mul (K : ℝ)) h_cs_ae
    rw [integral_const_mul, integral_finsetSum V.val.value.support hband_int] at hle
    have hsum_le : ∑ p ∈ V.val.value.support,
          ∫ z, ((Ioc p.1 p.2).indicator (fun _ ↦ V.val.value p z.2) z.1 -
              shiftedCellAvg T N (fun s ω' ↦ (Ioc p.1 p.2).indicator
                (fun _ ↦ V.val.value p ω') s) 0 z.1 z.2) ^ 2
            ∂(trimMeasureT (μ := μ) T ℱ) ≤
        (K : ℝ) * (5 * C' ^ 2 * (Δ : ℝ)) := by
      calc _ ≤ ∑ _p ∈ V.val.value.support, 5 * C' ^ 2 * (Δ : ℝ) :=
            Finset.sum_le_sum fun p hp ↦ hband p hp
        _ = (K : ℝ) * (5 * C' ^ 2 * (Δ : ℝ)) := by simp [K]
    have h_final : (K : ℝ) * ((K : ℝ) * (5 * C' ^ 2 * (Δ : ℝ))) < ε := by
      have hΔ_eq : (Δ : ℝ) = (T : ℝ) / (N : ℝ) := rfl
      rw [hΔ_eq]
      have hNr : (N₀ : ℝ) ≤ (N : ℝ) := by exact_mod_cast ((le_max_left N₀ 1).trans hN)
      have hN_gt : denom / ε < (N : ℝ) := hN₀_gt.trans_le hNr
      have hd_le : (K : ℝ) ^ 2 * 5 * C' ^ 2 * (T : ℝ) ≤ denom := le_max_right _ _
      have hN_pos_r : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
      have hlt : denom < ε * (N : ℝ) := by linarith [(div_lt_iff₀ hε).mp hN_gt]
      have : (K : ℝ) * ((K : ℝ) * (5 * C' ^ 2 * ((T : ℝ) / (N : ℝ)))) =
          ((K : ℝ) ^ 2 * 5 * C' ^ 2 * (T : ℝ)) / (N : ℝ) := by ring
      rw [this, div_lt_iff₀ hN_pos_r]
      exact hd_le.trans_lt hlt
    exact (hle.trans (mul_le_mul_of_nonneg_left hsum_le (Nat.cast_nonneg K))).trans_lt h_final

end CellAvgL2

/-- Elementary integral Grönwall inequality for nonnegative bounded measurable functions
on `[0, T]`: if `f t ≤ α + K ∫ s in Ioc 0 t, f s ∂timeMeasure` for all `t ≤ T`, then
`f t ≤ α * exp(K * t)` for all `t ≤ T`. -/
theorem multidim_integral_gronwall_le {T : ℝ≥0} {f : ℝ≥0 → ℝ} {α K B : ℝ}
    (_hα : 0 ≤ α) (hK : 0 ≤ K) (_hB : 0 ≤ B)
    (hf_nn : ∀ t ≤ T, 0 ≤ f t) (hf_bd : ∀ t ≤ T, f t ≤ B)
    (hf_meas : AEStronglyMeasurable f (timeMeasureT T))
    (h_ineq : ∀ t ≤ T, f t ≤ α + K * ∫ s in Ioc (0 : ℝ≥0) t, f s ∂timeMeasure) :
    ∀ t ≤ T, f t ≤ α * Real.exp (K * (t : ℝ)) := by
  have hpow_int (t : ℝ≥0) (k : ℕ) :
      ∫ s in Ioc (0 : ℝ≥0) t, (s : ℝ) ^ k ∂timeMeasure =
        (t : ℝ) ^ (k + 1) / ((k + 1 : ℕ) : ℝ) := by
    have hIoc : Ioc (0 : ℝ≥0) t = Ioc ⊥ t := rfl
    rw [hIoc, MathFin.ItoIntegralL2.setIntegral_timeMeasure_Ioc_eq_intervalIntegral
      bot_le (fun x : ℝ ↦ x ^ k), show ((⊥ : ℝ≥0) : ℝ) = 0 from rfl, integral_pow]
    simp
  have hiter (n : ℕ) : ∀ t ≤ T,
      f t ≤ α * (∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ k / (k.factorial : ℝ)) +
        B * (K * (t : ℝ)) ^ n / (n.factorial : ℝ) := by
    induction n with
    | zero => intro t ht; simpa using hf_bd t ht
    | succ n ih =>
      intro t ht
      have hsub : Ioc (0 : ℝ≥0) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht
      have hfin : IsFiniteMeasure (timeMeasure.restrict (Ioc (0 : ℝ≥0) t)) :=
        ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
      have hf_i : IntegrableOn f (Ioc (0 : ℝ≥0) t) timeMeasure :=
        Integrable.of_bound (hf_meas.mono_measure (Measure.restrict_mono hsub le_rfl)) B
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (hf_nn s (hs.2.trans ht))]; exact hf_bd s (hs.2.trans ht))
      have hsum_i (k : ℕ) : IntegrableOn (fun s : ℝ≥0 ↦ (K * (s : ℝ)) ^ k / (k.factorial : ℝ))
          (Ioc (0 : ℝ≥0) t) timeMeasure :=
        Integrable.of_bound (by fun_prop) ((K * (t : ℝ)) ^ k / (k.factorial : ℝ))
          ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
            rw [Real.norm_of_nonneg (by positivity)]
            exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (by exact_mod_cast hs.2) hK) k) (by positivity))
      have h_rhs_i : IntegrableOn
          (fun s : ℝ≥0 ↦ α * (∑ k ∈ Finset.range n, (K * (s : ℝ)) ^ k / (k.factorial : ℝ)) +
            B * ((K * (s : ℝ)) ^ n / (n.factorial : ℝ))) (Ioc (0 : ℝ≥0) t) timeMeasure :=
        ((integrable_finsetSum (Finset.range n) fun k _ ↦ hsum_i k).const_mul α).add
          ((hsum_i n).const_mul B)
      have hmono := integral_mono_ae hf_i h_rhs_i
        ((ae_restrict_mem measurableSet_Ioc).mono fun s hs ↦ by
          simpa [mul_div_assoc] using ih s (hs.2.trans ht))
      rw [integral_add ((integrable_finsetSum _ fun k _ ↦ hsum_i k).const_mul α)
          ((hsum_i n).const_mul B),
        integral_const_mul, integral_const_mul, integral_finsetSum _ fun k _ ↦ hsum_i k] at hmono
      have hterm (k : ℕ) :
          K * ∫ s in Ioc (0 : ℝ≥0) t, (K * (s : ℝ)) ^ k / (k.factorial : ℝ) ∂timeMeasure =
            (K * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        have hrew : (fun s : ℝ≥0 ↦ (K * (s : ℝ)) ^ k / (k.factorial : ℝ)) =
            fun s : ℝ≥0 ↦ (K ^ k / (k.factorial : ℝ)) * (s : ℝ) ^ k := by ext s; ring
        rw [hrew, integral_const_mul, hpow_int t k, Nat.factorial_succ]
        push_cast; field_simp [show (k.factorial : ℝ) ≠ 0 by positivity,
          show ((k : ℝ) + 1) ≠ 0 by positivity]; ring
      have h1 := (h_ineq t ht).trans (add_le_add_right (mul_le_mul_of_nonneg_left hmono hK) α)
      have h2 : K * (α * ∑ k ∈ Finset.range n,
            ∫ s in Ioc (0 : ℝ≥0) t, (K * (s : ℝ)) ^ k / (k.factorial : ℝ) ∂timeMeasure +
          B * ∫ s in Ioc (0 : ℝ≥0) t, (K * (s : ℝ)) ^ n / (n.factorial : ℝ) ∂timeMeasure) =
          α * ∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) +
          B * ((K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
        rw [mul_add, ← mul_assoc, mul_comm K α, mul_assoc, Finset.mul_sum,
          ← mul_assoc, mul_comm K B, mul_assoc]
        simp_rw [hterm]
      rw [h2] at h1
      have hshift : 1 + ∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) =
          ∑ k ∈ Finset.range (n + 1), (K * (t : ℝ)) ^ k / (k.factorial : ℝ) := by
        rw [Finset.sum_range_succ']; simp [add_comm]
      calc f t ≤ α + (α * ∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ) +
              B * ((K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ))) := h1
        _ = α * (1 + ∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ (k + 1) / ((k + 1).factorial : ℝ)) +
              B * (K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by ring
        _ = α * ∑ k ∈ Finset.range (n + 1), (K * (t : ℝ)) ^ k / (k.factorial : ℝ) +
              B * (K * (t : ℝ)) ^ (n + 1) / ((n + 1).factorial : ℝ) := by rw [hshift]
  intro t ht
  have hsum_t : Tendsto (fun n ↦ α *
      (∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ k / (k.factorial : ℝ)) +
      B * (K * (t : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 (α * Real.exp (K * (t : ℝ)) + 0)) := by
    have h1 : Tendsto (fun n ↦ ∑ k ∈ Finset.range n, (K * (t : ℝ)) ^ k / (k.factorial : ℝ))
        atTop (𝓝 (Real.exp (K * (t : ℝ)))) := by
      have hs : HasSum (fun n ↦ (K * (t : ℝ)) ^ n / (n.factorial : ℝ))
          (Real.exp (K * (t : ℝ))) := by
        simpa [← Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (K * (t : ℝ))
      exact hs.tendsto_sum_nat
    have h2 : Tendsto (fun n ↦ (K * (t : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      have hs : HasSum (fun n ↦ (K * (t : ℝ)) ^ n / (n.factorial : ℝ))
          (Real.exp (K * (t : ℝ))) := by
        simpa [← Real.exp_eq_exp_ℝ] using
          NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (K * (t : ℝ))
      exact hs.summable.tendsto_atTop_zero
    have hB2 : Tendsto (fun n ↦ B * (K * (t : ℝ)) ^ n / (n.factorial : ℝ)) atTop (𝓝 0) := by
      simpa [mul_div_assoc] using (tendsto_const_nhds (x := B)).mul h2
    exact (tendsto_const_nhds.mul h1).add hB2
  rw [add_zero] at hsum_t
  exact ge_of_tendsto hsum_t (Eventually.of_forall fun n ↦ hiter n t ht)

/-- Tail `L²` bound via dominated convergence: for any `f ∈ L²(trimMeasureT T ℱ)` and any `δ > 0`,
there exists `R ≥ 0` such that `∫_{R < ‖f‖} (1 + ‖f‖²) ∂(trimMeasureT T ℱ) < δ`. -/
theorem exists_tail_trunc_radius {α : Type*} [MeasurableSpace α] {ν : Measure α}
    {g : α → ℝ} (hg_nn : ∀ a, 0 ≤ g a) (hg_int : Integrable g ν)
    {h : α → ℝ} (hh_m : AEStronglyMeasurable h ν) {δ : ℝ} (hδ : 0 < δ) :
    ∃ R : ℝ, 0 ≤ R ∧ ∫ a in {a | R < h a}, g a ∂ν < δ := by
  have htend : Tendsto (fun n : ℕ ↦ ∫ a, ({a | (n : ℝ) < h a}).indicator g a ∂ν)
      atTop (𝓝 (∫ _a : α, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence g ?_ hg_int ?_ ?_
    · intro n
      have hset : NullMeasurableSet {a | (n : ℝ) < h a} ν :=
        aestronglyMeasurable_const.nullMeasurableSet_lt hh_m
      have h_eq := hg_int.aestronglyMeasurable.indicator₀ hset
      exact h_eq
    · intro n
      exact ae_of_all _ fun a ↦ by
        by_cases ha : (n : ℝ) < h a
        · rw [Set.indicator_of_mem (show a ∈ {a | (n : ℝ) < h a} from ha),
            Real.norm_of_nonneg (hg_nn a)]
        · rw [Set.indicator_of_notMem (show a ∉ {a | (n : ℝ) < h a} from ha), norm_zero]
          exact hg_nn a
    · refine ae_of_all _ fun a ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_ge (h a)
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun n hn ↦ ?_
      have hle : h a ≤ (n : ℝ) := hN.trans (by exact_mod_cast hn)
      exact Set.indicator_of_notMem
        (show a ∉ {a | (n : ℝ) < h a} from not_lt.mpr hle) g
  rw [integral_zero] at htend
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp htend δ hδ)
  refine ⟨(N : ℝ), Nat.cast_nonneg N, ?_⟩
  have hspec := hN N le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun a ↦
    Set.indicator_nonneg (fun _ _ ↦ hg_nn _) a)] at hspec
  have hset : NullMeasurableSet {a | (N : ℝ) < h a} ν :=
    aestronglyMeasurable_const.nullMeasurableSet_lt hh_m
  rwa [integral_indicator₀ hset] at hspec

end OptimizationDynamics.OptimalControl.Stochastic
