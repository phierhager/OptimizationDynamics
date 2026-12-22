/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Probability.BrownianMotion
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments

/-! # Multidimensional Orthogonal Filtered Brownian Systems (`4.20`)

This module defines `IsOrthogonalFilteredBrownian`, an `m`-tuple of filtered Brownian motions
`W : Fin m → ℝ≥0 → Ω → ℝ` on an arbitrary filtered probability space `(Ω, mΩ, ℱ, μ)` with
vanishing cross-predictable covariation (`𝔼[(W^i_v - W^i_u)(W^j_v - W^j_u) 1_A] = 0` for `i ≠ j`
and `A ∈ ℱ_u`), and proves that the canonical `m`-fold product Wiener space
`MultiWienerPath m := Fin m → C(ℝ≥0, ℝ)` with `multiWienerMeasure m` and joint filtration
`multiWienerFiltration m` satisfies `IsOrthogonalFilteredBrownian`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal

namespace OptimizationDynamics.Probability.Multidim

/-- An `m`-dimensional orthogonal filtered Brownian system on `(Ω, mΩ, ℱ, μ)`: each coordinate
`W j` is a continuous `ℱ`-filtered Brownian motion, and distinct coordinates `i ≠ j` have
orthogonal increments conditional on `ℱ u`. -/
structure IsOrthogonalFilteredBrownian {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : Fin m → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop where
  /-- Each coordinate is a filtered pre-Brownian motion with respect to `ℱ`. -/
  brownian : ∀ j : Fin m, IsFilteredPreBrownian (W j) ℱ μ
  /-- Sample paths are continuous in time for every coordinate. -/
  continuous : ∀ (j : Fin m) (ω : Ω), Continuous (fun t : ℝ≥0 ↦ W j t ω)
  /-- Distinct coordinates have orthogonal increments given the past `ℱ u`. -/
  cross_orthog : ∀ {i j : Fin m}, i ≠ j → ∀ {u v : ℝ≥0}, u ≤ v →
    ∀ {A : Set Ω}, MeasurableSet[ℱ u] A →
      ∫ ω in A, (W i v ω - W i u ω) * (W j v ω - W j u ω) ∂μ = 0

namespace IsOrthogonalFilteredBrownian

variable {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
  {W : Fin m → ℝ≥0 → Ω → ℝ} {ℱ : Filtration ℝ≥0 mΩ} (hW : IsOrthogonalFilteredBrownian W ℱ μ)

include hW

theorem measurable (j : Fin m) (t : ℝ≥0) : Measurable (W j t) :=
  (((hW.brownian j).stronglyAdapted t).mono (ℱ.le t)).measurable

theorem continuous_eval (j : Fin m) (ω : Ω) : Continuous (fun t : ℝ≥0 ↦ W j t ω) :=
  hW.continuous j ω

theorem martingale [IsProbabilityMeasure μ] (j : Fin m) : Martingale (W j) ℱ μ := by
  have := hW.brownian j
  exact IsPreBrownianReal.isMartingale (W j) ℱ μ

theorem increment_memLp_four (j : Fin m) {u v : ℝ≥0} (huv : u ≤ v) :
    MemLp (fun ω ↦ W j v ω - W j u ω) 4 μ := by
  have hlaw := MathFin.hasLaw_increment (hW.brownian j).toIsPreBrownianReal huv
  have hmem : MemLp (id : ℝ → ℝ) 4 (gaussianReal 0 (v - u)) := memLp_id_gaussianReal 4
  rw [← hlaw.map_eq] at hmem
  exact (memLp_map_measure_iff aestronglyMeasurable_id hlaw.aemeasurable).mp hmem

theorem cross_orthog_mul [IsProbabilityMeasure μ] {i j : Fin m} (hij : i ≠ j)
    {u v : ℝ≥0} (huv : u ≤ v) {g : Ω → ℝ} (hg : StronglyMeasurable[ℱ u] g)
    (hg_mem : MemLp g 2 μ) :
    ∫ ω, g ω * ((W i v ω - W i u ω) * (W j v ω - W j u ω)) ∂μ = 0 := by
  let ψ : Ω → ℝ := fun ω ↦ (W i v ω - W i u ω) * (W j v ω - W j u ω)
  have h42 : (4 : ℝ≥0∞)⁻¹ + 4⁻¹ = 2⁻¹ := by
    rw [← two_mul, show (4 : ℝ≥0∞) = 2 * 2 by norm_num,
      ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← mul_assoc,
      ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨h42⟩
  have hψ_mem : MemLp ψ 2 μ :=
    (hW.increment_memLp_four i huv).mul (hW.increment_memLp_four j huv)
  have hψ_int : Integrable ψ μ := hψ_mem.integrable one_le_two
  have hce : μ[ψ | ℱ u] =ᵐ[μ] (0 : Ω → ℝ) := by
    refine (ae_eq_condExp_of_forall_setIntegral_eq (ℱ.le u) hψ_int
      (fun _ _ _ ↦ integrable_zero _ _ _) ?_ stronglyMeasurable_zero.aestronglyMeasurable).symm
    intro A hA _
    simp only [Pi.zero_apply, integral_zero]
    exact (hW.cross_orthog hij huv hA).symm
  have hprod_int : Integrable (fun ω ↦ g ω * ψ ω) μ := hg_mem.integrable_mul hψ_mem
  have h_pull : μ[fun ω ↦ g ω * ψ ω | ℱ u] =ᵐ[μ] fun ω ↦ g ω * μ[ψ | ℱ u] ω :=
    condExp_mul_of_stronglyMeasurable_left hg hprod_int hψ_int
  calc ∫ ω, g ω * ψ ω ∂μ
      = ∫ ω, μ[fun ω ↦ g ω * ψ ω | ℱ u] ω ∂μ := (integral_condExp (ℱ.le u)).symm
    _ = ∫ ω, g ω * μ[ψ | ℱ u] ω ∂μ := integral_congr_ae h_pull
    _ = ∫ ω, g ω * (0 : Ω → ℝ) ω ∂μ := integral_congr_ae (hce.mono fun ω hω ↦ by simp [hω])
    _ = 0 := by simp

end IsOrthogonalFilteredBrownian

/-! ### Canonical `m`-dimensional Wiener space -/

/-- The canonical continuous sample-path space for `m` independent Brownian motions. -/
abbrev MultiWienerPath (m : ℕ) : Type := Fin m → C(ℝ≥0, ℝ)

/-- The canonical `m`-fold product Wiener probability measure. -/
noncomputable def multiWienerMeasure (m : ℕ) : Measure (MultiWienerPath m) :=
  Measure.pi (fun _ : Fin m ↦ wienerMeasure)

instance multiWienerMeasure_isProbabilityMeasure (m : ℕ) :
    IsProbabilityMeasure (multiWienerMeasure m) := by
  unfold multiWienerMeasure
  infer_instance

/-- The `j`-th canonical Wiener coordinate process on `MultiWienerPath m`. -/
def multiWienerCoord (m : ℕ) (j : Fin m) (t : ℝ≥0) (ω : MultiWienerPath m) : ℝ :=
  ω j t

/-- The joint coordinate natural filtration on `MultiWienerPath m`. -/
noncomputable def multiWienerFiltration (m : ℕ) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (MultiWienerPath m)) where
  seq s := ⨆ j : Fin m, (wienerFiltration s).comap (fun ω : MultiWienerPath m ↦ ω j)
  mono' _ _ hst := iSup_mono fun j ↦ MeasurableSpace.comap_mono (wienerFiltration.mono hst)
  le' s := iSup_le fun j S hS ↦ by
    obtain ⟨A, hA, rfl⟩ := hS
    exact (wienerFiltration.le s A hA).preimage
      (measurable_pi_apply (a := j) (X := fun _ : Fin m ↦ C(ℝ≥0, ℝ)))

private theorem multiWienerFiltration_apply (m : ℕ) (s : ℝ≥0) :
    multiWienerFiltration m s =
      ⨆ j : Fin m, (wienerFiltration s).comap (fun ω : MultiWienerPath m ↦ ω j) := rfl

private def cylSets (m : ℕ) (u : ℝ≥0) : Set (Set (MultiWienerPath m)) :=
  {S | ∃ A : Fin m → Set C(ℝ≥0, ℝ),
    (∀ k, MeasurableSet[wienerFiltration u] (A k)) ∧ S = Set.univ.pi A}

private theorem isPiSystem_cylSets (m : ℕ) (u : ℝ≥0) : IsPiSystem (cylSets m u) := by
  rintro S₁ ⟨A₁, hA₁, rfl⟩ S₂ ⟨A₂, hA₂, rfl⟩ _
  refine ⟨fun k ↦ A₁ k ∩ A₂ k, fun k ↦ (hA₁ k).inter (hA₂ k), ?_⟩
  ext ω
  simp [Set.mem_pi, forall_and]

private theorem generateFrom_cylSets_eq (m : ℕ) (u : ℝ≥0) :
    MeasurableSpace.generateFrom (cylSets m u) = multiWienerFiltration m u := by
  rw [multiWienerFiltration_apply]
  refine le_antisymm ?_ ?_
  · refine MeasurableSpace.generateFrom_le ?_
    rintro S ⟨A, hA, rfl⟩
    rw [Set.univ_pi_eq_iInter]
    refine MeasurableSet.iInter fun k ↦ ?_
    change MeasurableSet[⨆ j : Fin m,
      (wienerFiltration u).comap (fun ω : MultiWienerPath m ↦ ω j)]
      ((fun ω : MultiWienerPath m ↦ ω k) ⁻¹' A k)
    exact le_iSup (fun j ↦ (wienerFiltration u).comap (fun ω : MultiWienerPath m ↦ ω j)) k
      _ ⟨A k, hA k, rfl⟩
  · refine iSup_le fun j ↦ ?_
    rintro S ⟨B, hB, rfl⟩
    refine MeasurableSpace.measurableSet_generateFrom ⟨Function.update (fun _ ↦ Set.univ) j B,
      fun k ↦ ?_, ?_⟩
    · by_cases hk : k = j
      · subst hk; simp [hB]
      · simp [hk, MeasurableSet.univ]
    · ext ω
      simp [Set.mem_pi, Function.update_apply]

private theorem multiWiener_indep_incr (m : ℕ) (j : Fin m) {s t : ℝ≥0} (hst : s ≤ t) :
    Indep (MeasurableSpace.comap (fun ω : MultiWienerPath m ↦ ω j t - ω j s) inferInstance)
      (multiWienerFiltration m s) (multiWienerMeasure m) := by
  have hB := isBrownianReal_wienerMeasure.toIsPreBrownianReal.isFilteredPreBrownian
    ContinuousMap.measurable_eval
  rw [Indep_iff]
  rintro E S hE hS
  obtain ⟨E₀, hE₀, rfl⟩ := hE
  let D : Set C(ℝ≥0, ℝ) := (fun x : C(ℝ≥0, ℝ) ↦ x t - x s) ⁻¹' E₀
  have hD : MeasurableSet[MeasurableSpace.comap (fun x : C(ℝ≥0, ℝ) ↦ x t - x s) inferInstance]
      D := ⟨E₀, hE₀, rfl⟩
  have hD0 : MeasurableSet D := Measurable.comap_le
    ((ContinuousMap.measurable_eval t).sub (ContinuousMap.measurable_eval s)) _ hD
  have h_pre : (fun ω : MultiWienerPath m ↦ ω j t - ω j s) ⁻¹' E₀ =
      (fun ω : MultiWienerPath m ↦ ω j) ⁻¹' D := rfl
  rw [h_pre]
  have h_ind_D : ∀ (U : Set (MultiWienerPath m)),
      MeasurableSet[multiWienerFiltration m s] U →
      multiWienerMeasure m (((fun ω ↦ ω j) ⁻¹' D) ∩ U) =
        multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) * multiWienerMeasure m U := by
    refine MeasurableSpace.induction_on_inter
      (C := fun U _ ↦ multiWienerMeasure m (((fun ω ↦ ω j) ⁻¹' D) ∩ U) =
        multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) * multiWienerMeasure m U)
      (h_eq := (generateFrom_cylSets_eq m s).symm) (h_inter := isPiSystem_cylSets m s)
      (empty := by simp) (basic := ?_) (compl := ?_) (iUnion := ?_)
    · rintro U ⟨A, hA, rfl⟩
      have h_inter_pi : ((fun ω : MultiWienerPath m ↦ ω j) ⁻¹' D) ∩ Set.univ.pi A =
          Set.univ.pi (Function.update A j (D ∩ A j)) := by
        ext ω
        simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
          Function.update_apply]
        constructor
        · rintro ⟨h1, h2⟩ k; by_cases hk : k = j <;> simp [hk, h1, h2]
        · intro h
          have hj : ω j ∈ D ∩ A j := by simpa using h j
          refine ⟨hj.1, fun k ↦ ?_⟩
          by_cases hk : k = j
          · subst hk; exact hj.2
          · simpa [hk] using h k
      have h_pre_pi : (fun ω : MultiWienerPath m ↦ ω j) ⁻¹' D =
          Set.univ.pi (Function.update (fun _ ↦ Set.univ) j D) := by
        ext ω; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
          Function.update_apply]
        constructor
        · intro h k; by_cases hk : k = j <;> simp [hk, h]
        · intro h; simpa using h j
      have hD_wiener : wienerMeasure (D ∩ A j) = wienerMeasure D * wienerMeasure (A j) := by
        have hInd := hB.indep s t hst
        rw [Indep_iff] at hInd
        exact hInd D (A j) hD (hA j)
      rw [h_inter_pi, h_pre_pi, multiWienerMeasure, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
      rw [Fintype.prod_eq_mul_prod_compl j
          (fun k ↦ wienerMeasure (Function.update A j (D ∩ A j) k)),
        Fintype.prod_eq_mul_prod_compl j
          (fun k ↦ wienerMeasure (Function.update (fun _ ↦ Set.univ) j D k)),
        Fintype.prod_eq_mul_prod_compl j (fun k ↦ wienerMeasure (A k))]
      simp only [Function.update_self]
      have h_upd_prod :
          (∏ k ∈ ({j}ᶜ : Finset (Fin m)),
            wienerMeasure (Function.update A j (D ∩ A j) k)) =
          ∏ k ∈ ({j}ᶜ : Finset (Fin m)), wienerMeasure (A k) :=
        Finset.prod_congr rfl fun k hk ↦ by
          simp [Function.update_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp hk))]
      have h_univ_prod :
          (∏ k ∈ ({j}ᶜ : Finset (Fin m)),
            wienerMeasure (Function.update (fun _ ↦ Set.univ) j D k)) = 1 :=
        Finset.prod_eq_one fun k hk ↦ by
          simp [Function.update_of_ne (Finset.notMem_singleton.mp (Finset.mem_compl.mp hk)),
            measure_univ]
      rw [h_upd_prod, h_univ_prod, mul_one, hD_wiener, mul_assoc]
    · intro U hU hU_eq
      have hU0 : MeasurableSet U := (multiWienerFiltration m).le s U hU
      have hD0' : MeasurableSet ((fun ω : MultiWienerPath m ↦ ω j) ⁻¹' D) :=
        hD0.preimage (measurable_pi_apply j)
      have h_split1 : multiWienerMeasure m (((fun ω ↦ ω j) ⁻¹' D) ∩ Uᶜ) +
          multiWienerMeasure m (((fun ω ↦ ω j) ⁻¹' D) ∩ U) =
          multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) := by
        rw [← measure_union (disjoint_compl_left.mono Set.inter_subset_right
            Set.inter_subset_right) (hD0'.inter hU0),
          ← Set.inter_union_distrib_left, Set.compl_union_self, Set.inter_univ]
      have h_split2 : multiWienerMeasure m Uᶜ + multiWienerMeasure m U = 1 := by
        rw [measure_compl hU0 (measure_ne_top _ _), measure_univ,
          tsub_add_cancel_of_le prob_le_one]
      rw [hU_eq] at h_split1
      have h_fin : multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) * multiWienerMeasure m U ≠ ⊤ :=
        ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
      have h_eq' : multiWienerMeasure m (((fun ω ↦ ω j) ⁻¹' D) ∩ Uᶜ) =
          multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) -
            multiWienerMeasure m ((fun ω ↦ ω j) ⁻¹' D) * multiWienerMeasure m U :=
        ENNReal.eq_sub_of_add_eq h_fin h_split1
      rw [h_eq', measure_compl hU0 (measure_ne_top _ _), measure_univ,
        ENNReal.mul_sub (fun _ _ ↦ measure_ne_top _ _), mul_one]
    · intro f hf hfm hf_eq
      have hf0 : ∀ n, MeasurableSet (f n) := fun n ↦ (multiWienerFiltration m).le s _ (hfm n)
      have hD0' : MeasurableSet ((fun ω : MultiWienerPath m ↦ ω j) ⁻¹' D) :=
        hD0.preimage (measurable_pi_apply j)
      rw [Set.inter_iUnion, measure_iUnion (fun i k hik ↦
          (hf hik).mono Set.inter_subset_right Set.inter_subset_right)
          (fun n ↦ hD0'.inter (hf0 n)),
        measure_iUnion hf hf0, tsum_congr hf_eq, ENNReal.tsum_mul_left]
  exact h_ind_D S hS

private theorem multiWiener_cross_orthog (m : ℕ) {i j : Fin m} (hij : i ≠ j)
    {u v : ℝ≥0} (huv : u ≤ v) {A : Set (MultiWienerPath m)}
    (hA : MeasurableSet[multiWienerFiltration m u] A) :
    ∫ ω in A, (multiWienerCoord m i v ω - multiWienerCoord m i u ω) *
      (multiWienerCoord m j v ω - multiWienerCoord m j u ω) ∂(multiWienerMeasure m) = 0 := by
  let ψ : MultiWienerPath m → ℝ := fun ω ↦
    (multiWienerCoord m i v ω - multiWienerCoord m i u ω) *
      (multiWienerCoord m j v ω - multiWienerCoord m j u ω)
  have hincr_mem (k : Fin m) : MemLp (fun ω : MultiWienerPath m ↦ ω k v - ω k u) 2
      (multiWienerMeasure m) := by
    have hmap := measurePreserving_eval (fun _ : Fin m ↦ wienerMeasure) k
    have hmem1 : MemLp (fun x : C(ℝ≥0, ℝ) ↦ x v - x u) 2 wienerMeasure :=
      MathFin.memLp_increment isBrownianReal_wienerMeasure.toIsPreBrownianReal u v
    exact hmem1.comp_measurePreserving hmap
  have hψ_int : Integrable ψ (multiWienerMeasure m) :=
    (hincr_mem i).integrable_mul (hincr_mem j)
  have h_mart_i : ∀ B : Set C(ℝ≥0, ℝ), MeasurableSet[wienerFiltration u] B →
      ∫ x in B, (x v - x u) ∂wienerMeasure = 0 := by
    intro B hB
    have hB0 : MeasurableSet B := wienerFiltration.le u B hB
    have hm : Martingale (fun t (x : C(ℝ≥0, ℝ)) ↦ x t) wienerFiltration wienerMeasure :=
      wiener_coordinates_martingale
    have hce := hm.2 u v huv
    have h_int_v : Integrable (fun x : C(ℝ≥0, ℝ) ↦ x v) wienerMeasure := hm.integrable v
    have h_int_u : Integrable (fun x : C(ℝ≥0, ℝ) ↦ x u) wienerMeasure := hm.integrable u
    have h_eq1 : ∫ x in B, x v ∂wienerMeasure =
        ∫ x in B, wienerMeasure[fun x ↦ x v | wienerFiltration u] x ∂wienerMeasure :=
      (setIntegral_condExp (wienerFiltration.le u) h_int_v hB).symm
    have h_eq2 : ∫ x in B, wienerMeasure[fun x ↦ x v | wienerFiltration u] x ∂wienerMeasure =
        ∫ x in B, x u ∂wienerMeasure :=
      setIntegral_congr_ae hB0 (hce.mono fun x hx _ ↦ hx)
    rw [integral_sub h_int_v.integrableOn h_int_u.integrableOn, h_eq1, h_eq2, sub_self]
  have h_basic : ∀ S ∈ cylSets m u, ∫ ω in S, ψ ω ∂(multiWienerMeasure m) = 0 := by
    rintro S ⟨A, hA_sets, rfl⟩
    have hA0 : ∀ k, MeasurableSet (A k) := fun k ↦ wienerFiltration.le u (A k) (hA_sets k)
    let f : Fin m → C(ℝ≥0, ℝ) → ℝ := fun k x ↦
      if k = i then (A i).indicator (fun x ↦ x v - x u) x
      else if k = j then (A j).indicator (fun x ↦ x v - x u) x
      else (A k).indicator (fun _ ↦ (1 : ℝ)) x
    have h_ind_eq : (Set.univ.pi A).indicator ψ = fun ω ↦ ∏ k : Fin m, f k (ω k) := by
      ext ω
      by_cases hω : ω ∈ Set.univ.pi A
      · have hωk : ∀ k, ω k ∈ A k := fun k ↦ hω k (Set.mem_univ k)
        rw [Set.indicator_of_mem hω]
        have h_er_i : ∏ k : Fin m, f k (ω k) =
            f i (ω i) * ∏ k ∈ Finset.univ.erase i, f k (ω k) :=
          (Finset.mul_prod_erase Finset.univ (fun k ↦ f k (ω k)) (Finset.mem_univ i)).symm
        have hj_mem : j ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
        have h_er_j : ∏ k ∈ Finset.univ.erase i, f k (ω k) =
            f j (ω j) * ∏ k ∈ (Finset.univ.erase i).erase j, f k (ω k) :=
          (Finset.mul_prod_erase (Finset.univ.erase i) (fun k ↦ f k (ω k)) hj_mem).symm
        have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, f k (ω k) = 1 := by
          refine Finset.prod_eq_one fun k hk ↦ ?_
          have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
          have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          simp [f, hki, hkj, Set.indicator_of_mem (hωk k)]
        have hfi : f i (ω i) = ω i v - ω i u := by
          simp [f, Set.indicator_of_mem (hωk i)]
        have hfj : f j (ω j) = ω j v - ω j u := by
          simp [f, hij.symm, Set.indicator_of_mem (hωk j)]
        rw [h_er_i, h_er_j, hrest, mul_one, hfi, hfj]
        rfl
      · rw [Set.indicator_of_notMem hω]
        simp only [Set.mem_pi, Set.mem_univ, forall_const, not_forall] at hω
        obtain ⟨k₀, hk₀⟩ := hω
        refine (Finset.prod_eq_zero (Finset.mem_univ k₀) ?_).symm
        by_cases hki : k₀ = i
        · subst hki; simp [f, Set.indicator_of_notMem hk₀]
        · by_cases hkj : k₀ = j
          · subst hkj; simp [f, hki, Set.indicator_of_notMem hk₀]
          · simp [f, hki, hkj, Set.indicator_of_notMem hk₀]
    rw [← integral_indicator (MeasurableSet.univ_pi hA0), h_ind_eq]
    have hf_meas : ∀ k, AEStronglyMeasurable (f k) wienerMeasure := by
      intro k
      by_cases hki : k = i
      · subst hki
        have : f k = (A k).indicator (fun x ↦ x v - x u) := by ext x; simp [f]
        rw [this]
        exact (((ContinuousMap.measurable_eval v).sub
          (ContinuousMap.measurable_eval u)).indicator (hA0 k)).aestronglyMeasurable
      · by_cases hkj : k = j
        · subst hkj
          have : f k = (A k).indicator (fun x ↦ x v - x u) := by ext x; simp [f, hki]
          rw [this]
          exact (((ContinuousMap.measurable_eval v).sub
            (ContinuousMap.measurable_eval u)).indicator (hA0 k)).aestronglyMeasurable
        · have : f k = (A k).indicator (fun _ ↦ (1 : ℝ)) := by ext x; simp [f, hki, hkj]
          rw [this]
          exact (measurable_const.indicator (hA0 k)).aestronglyMeasurable
    rw [multiWienerMeasure, MeasureTheory.integral_fintype_prod_eq_prod f]
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    have hi_eq : f i = (A i).indicator (fun x ↦ x v - x u) := by ext x; simp [f]
    rw [hi_eq, integral_indicator (hA0 i)]
    exact h_mart_i (A i) (hA_sets i)
  refine MeasurableSpace.induction_on_inter
    (C := fun S _ ↦ ∫ ω in S, ψ ω ∂(multiWienerMeasure m) = 0)
    (h_eq := (generateFrom_cylSets_eq m u).symm) (h_inter := isPiSystem_cylSets m u)
    (empty := by simp) (basic := h_basic) (compl := ?_) (iUnion := ?_) A hA
  · intro U hU hU_int
    have hU0 : MeasurableSet U := (multiWienerFiltration m).le u U hU
    have h_sum := integral_add_compl hU0 hψ_int
    rw [hU_int, zero_add] at h_sum
    have h_univ_mem : (Set.univ : Set (MultiWienerPath m)) ∈ cylSets m u :=
      ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by simp⟩
    have h_univ : ∫ ω, ψ ω ∂(multiWienerMeasure m) = 0 := by
      rw [← setIntegral_univ]
      exact h_basic Set.univ h_univ_mem
    linarith [h_sum, h_univ]
  · intro f hf_disj hfm hf_eq
    have hf0 : ∀ n, MeasurableSet (f n) := fun n ↦ (multiWienerFiltration m).le u _ (hfm n)
    rw [integral_iUnion hf0 hf_disj hψ_int.integrableOn]
    simp [hf_eq]

/-- The canonical `m`-dimensional product Wiener space satisfies
`IsOrthogonalFilteredBrownian`. -/
theorem isOrthogonalFilteredBrownian_multiWiener (m : ℕ) :
    IsOrthogonalFilteredBrownian (multiWienerCoord m) (multiWienerFiltration m)
      (multiWienerMeasure m) where
  brownian j :=
    { hasLaw I := (isBrownianReal_wienerMeasure.toIsPreBrownianReal.hasLaw I).comp
        ⟨(measurable_pi_apply (a := j) (X := fun _ : Fin m ↦ C(ℝ≥0, ℝ))).aemeasurable,
         (measurePreserving_eval (fun _ : Fin m ↦ wienerMeasure) j).map_eq⟩
      stronglyAdapted t := by
        have h_eval : StronglyMeasurable[wienerFiltration t] (fun x : C(ℝ≥0, ℝ) ↦ x t) :=
          wiener_coordinates_martingale.1 t
        have h_proj : Measurable[multiWienerFiltration m t, wienerFiltration t]
            (fun ω : MultiWienerPath m ↦ ω j) := by
          intro S hS
          rw [multiWienerFiltration_apply]
          change MeasurableSet[⨆ k : Fin m,
            (wienerFiltration t).comap (fun ω : MultiWienerPath m ↦ ω k)]
            ((fun ω : MultiWienerPath m ↦ ω j) ⁻¹' S)
          exact le_iSup (fun k ↦ (wienerFiltration t).comap (fun ω : MultiWienerPath m ↦ ω k)) j
            _ ⟨S, hS, rfl⟩
        exact h_eval.comp_measurable h_proj
      indep s t hst := multiWiener_indep_incr m j hst }
  continuous j ω := (ω j).continuous
  cross_orthog := multiWiener_cross_orthog m

end OptimizationDynamics.Probability.Multidim
