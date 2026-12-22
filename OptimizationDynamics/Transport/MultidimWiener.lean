/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Transport.EuclideanGibbs
public import OptimizationDynamics.Foundations.Probability.BrownianMotion.Gaussian.BrownianMotion
import OptimizationDynamics.Probability.BrownianMotion

/-!
# Canonical multidimensional Wiener space and weak Markov property

Product probability `multidimWienerMeasure d` on `WienerPath d := Fin d → C(ℝ≥0, ℝ)`,
standard `d`-dimensional Brownian motion `stdBrownian d`, weak Markov shift `mdimPathShift d t₀`
and clamped past `mdimPathClamp d t₀`, exact Gaussian increment laws, and second moments.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Function Set
open scoped ENNReal NNReal Real RealInnerProductSpace Topology BigOperators

namespace OptimizationDynamics.Transport

variable {d : ℕ}


/-! ### 1. Multidimensional canonical Wiener space and weak Markov property -/

/-- Canonical `d`-dimensional continuous-path Wiener space. -/
abbrev WienerPath (d : ℕ) := Fin d → C(ℝ≥0, ℝ)

/-- Canonical `d`-dimensional Wiener probability measure (product of `d` independent 1D Wiener
measures on `C(ℝ≥0, ℝ)`). -/
def multidimWienerMeasure (d : ℕ) : Measure (WienerPath d) :=
  Measure.pi fun _ : Fin d ↦ wienerMeasure

instance multidimWienerMeasure_isProbabilityMeasure (d : ℕ) :
    IsProbabilityMeasure (multidimWienerMeasure d) := by
  dsimp [multidimWienerMeasure]
  infer_instance

/-- Standard `d`-dimensional Brownian motion evaluated at time `t : ℝ≥0`. -/
def stdBrownian (d : ℕ) (t : ℝ≥0) (ω : WienerPath d) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i : Fin d ↦ ω i t)

/-- Driving path `t ↦ √2 • B_t(ω)` for the overdamped Langevin SDE. -/
def langevinDriving (d : ℕ) (ω : WienerPath d) : C(ℝ≥0, EuclideanSpace ℝ (Fin d)) :=
  ⟨fun t ↦ Real.sqrt 2 • stdBrownian d t ω,
    ((PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp
      (continuous_pi fun i ↦ (ω i).continuous)).const_smul (Real.sqrt 2)⟩

lemma continuous_stdBrownian (d : ℕ) (ω : WienerPath d) :
    Continuous (fun t : ℝ≥0 ↦ stdBrownian d t ω) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).comp (continuous_pi fun i ↦ (ω i).continuous)

lemma measurable_stdBrownian (d : ℕ) (t : ℝ≥0) :
    Measurable (stdBrownian d t) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable.comp
    (Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i))

lemma measurable_langevinDriving (d : ℕ) : Measurable (langevinDriving d) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro t
  exact (continuous_const_smul (Real.sqrt 2)).measurable.comp (measurable_stdBrownian d t)

/-- Coordinate evaluation of a shifted 1D Brownian path: `u ↦ ω (t₀ + u) - ω t₀`. -/
def pathShift1D (t₀ : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u ↦ ω (t₀ + u) - ω t₀,
    (ω.continuous.comp (continuous_const.add continuous_id)).sub continuous_const⟩

/-- Clamped 1D Brownian path `u ↦ ω (min u t₀)`. -/
def pathClamp1D (t₀ : ℝ≥0) (ω : C(ℝ≥0, ℝ)) : C(ℝ≥0, ℝ) :=
  ⟨fun u ↦ ω (min u t₀), ω.continuous.comp (continuous_id.min continuous_const)⟩

lemma measurable_pathShift1D (t₀ : ℝ≥0) : Measurable (pathShift1D t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  exact (ContinuousMap.measurable_eval (t₀ + u)).sub (ContinuousMap.measurable_eval t₀)

lemma measurable_pathClamp1D (t₀ : ℝ≥0) : Measurable (pathClamp1D t₀) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro u
  exact ContinuousMap.measurable_eval (min u t₀)

/-- 1D weak Markov law preservation: `pathShift1D t₀` preserves `wienerMeasure`. -/
lemma wienerMeasure_map_pathShift1D (t₀ : ℝ≥0) :
    wienerMeasure.map (pathShift1D t₀) = wienerMeasure := by
  refine wienerMeasure_unique _ ?_
  have hB : IsBrownianReal (fun u (ω : C(ℝ≥0, ℝ)) ↦ ω (t₀ + u) - ω t₀) wienerMeasure :=
    isBrownianReal_wienerMeasure.shift t₀
  have hlaw : HasLaw (fun ω u ↦ ω u) gaussianLimit (wienerMeasure.map (pathShift1D t₀)) := by
    refine ⟨(Measurable.of_eval ContinuousMap.measurable_eval).aemeasurable, ?_⟩
    rw [Measure.map_map (Measurable.of_eval ContinuousMap.measurable_eval)
      (measurable_pathShift1D t₀)]
    exact (hB.hasLaw_gaussianLimit
      (Measurable.of_eval fun u ↦
        (ContinuousMap.measurable_eval (t₀ + u)).sub
          (ContinuousMap.measurable_eval t₀)).aemeasurable).map_eq
  exact ⟨hlaw.IsPreBrownianReal, .of_forall fun ω ↦ ω.continuous⟩

/-- 1D weak Markov independence with clamped past path: `pathShift1D t₀` is independent of
`pathClamp1D t₀`. -/
lemma indepFun_pathShift1D_pathClamp1D (t₀ : ℝ≥0) :
    IndepFun (pathShift1D t₀) (pathClamp1D t₀) wienerMeasure := by
  have hind := isBrownianReal_wienerMeasure.toIsPreBrownianReal.indepFun_shift t₀
  rw [IndepFun_iff_Indep] at hind ⊢
  refine indep_of_indep_of_le_left (indep_of_indep_of_le_right hind ?_) ?_
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun u ↦ ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun ω : C(ℝ≥0, ℝ) ↦ ω (min u t₀))) inferInstance ≤ _
    have hcomp : (fun ω : C(ℝ≥0, ℝ) ↦ ω (min u t₀)) =
        (fun f : Set.Iic t₀ → ℝ ↦ f ⟨min u t₀, min_le_right u t₀⟩) ∘
          fun (ω : C(ℝ≥0, ℝ)) (v : Set.Iic t₀) ↦ ω v.1 := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (measurable_pi_apply (⟨min u t₀, min_le_right u t₀⟩ : Set.Iic t₀)).comap_le
  · rw [ContinuousMap.measurableSpace_eq_iSup_comap_eval, MeasurableSpace.comap_iSup]
    refine iSup_le fun u ↦ ?_
    rw [MeasurableSpace.comap_comp]
    change MeasurableSpace.comap ((fun ω : C(ℝ≥0, ℝ) ↦ ω (t₀ + u) - ω t₀)) inferInstance ≤ _
    have hcomp : (fun ω : C(ℝ≥0, ℝ) ↦ ω (t₀ + u) - ω t₀) =
        (fun f : ℝ≥0 → ℝ ↦ f u) ∘ fun ω v ↦ ω (t₀ + v) - ω t₀ := rfl
    rw [hcomp, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono (measurable_pi_apply u).comap_le

/-- Coordinatewise shift on `WienerPath d`. -/
def mdimPathShift (d : ℕ) (t₀ : ℝ≥0) (ω : WienerPath d) : WienerPath d :=
  fun i ↦ pathShift1D t₀ (ω i)

lemma measurable_mdimPathShift (d : ℕ) (t₀ : ℝ≥0) : Measurable (mdimPathShift d t₀) :=
  Measurable.of_eval fun i ↦ (measurable_pathShift1D t₀).comp (measurable_pi_apply i)

/-- Coordinatewise clamped path on `WienerPath d`. -/
def mdimPathClamp (d : ℕ) (t₀ : ℝ≥0) (ω : WienerPath d) : WienerPath d :=
  fun i ↦ pathClamp1D t₀ (ω i)

lemma measurable_mdimPathClamp (d : ℕ) (t₀ : ℝ≥0) : Measurable (mdimPathClamp d t₀) :=
  Measurable.of_eval fun i ↦ (measurable_pathClamp1D t₀).comp (measurable_pi_apply i)

private lemma pi_prod_rect_eq {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (A : ι → Set α) (B : ι → Set β)
    (hA : ∀ i, MeasurableSet (A i)) (hB : ∀ i, MeasurableSet (B i)) :
    ((Measure.pi fun i ↦ (μ i).prod (ν i)).map
        (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ β)))
        (Set.univ.pi A ×ˢ Set.univ.pi B) =
      ((Measure.pi μ).prod (Measure.pi ν)) (Set.univ.pi A ×ˢ Set.univ.pi B) := by
  have he : Measurable (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ β)) :=
    Measurable.prodMk
      (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i))
      (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  rw [Measure.map_apply he ((MeasurableSet.univ_pi hA).prod (MeasurableSet.univ_pi hB))]
  have hpre : (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ β)) ⁻¹'
      (Set.univ.pi A ×ˢ Set.univ.pi B) =
      Set.univ.pi (fun i ↦ A i ×ˢ B i) := by
    ext f; simp [Equiv.arrowProdEquivProdArrow, forall_and]
  rw [hpre, Measure.pi_pi, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi,
    ← Finset.prod_mul_distrib]
  simp_rw [Measure.prod_prod]

private lemma pi_eq_of_measure_univ_pi {ι α : Type*} [Countable ι] [MeasurableSpace α]
    {m₁ m₂ : Measure (ι → α)} [IsFiniteMeasure m₁]
    (h : ∀ s : ι → Set α, (∀ i, MeasurableSet (s i)) →
      m₁ (Set.univ.pi s) = m₂ (Set.univ.pi s)) :
    m₁ = m₂ := by
  classical
  let C : Set (Set (ι → α)) :=
    {u | ∃ s : ι → Set α, (∀ i, MeasurableSet (s i)) ∧ u = Set.univ.pi s}
  have hgen : (inferInstance : MeasurableSpace (ι → α)) = MeasurableSpace.generateFrom C := by
    rw [show (inferInstance : MeasurableSpace (ι → α)) =
      ⨆ i : ι, MeasurableSpace.comap (fun f : ι → α ↦ f i) inferInstance from rfl]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun i ↦ ?_
      rintro _ ⟨t, ht, rfl⟩
      refine MeasurableSpace.measurableSet_generateFrom ?_
      refine ⟨fun j ↦ if j = i then t else Set.univ, ?_, ?_⟩
      · intro j; by_cases hji : j = i
        · simp [hji, ht]
        · simp [hji]
      · ext f; simp [Set.mem_pi]
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨s, hs, rfl⟩
      exact MeasurableSet.univ_pi hs
  have hpi : IsPiSystem C := by
    rintro _ ⟨s₁, hs₁, rfl⟩ _ ⟨s₂, hs₂, rfl⟩ _
    refine ⟨fun i ↦ s₁ i ∩ s₂ i, fun i ↦ (hs₁ i).inter (hs₂ i), ?_⟩
    ext f; simp [Set.mem_pi, forall_and]
  refine Measure.ext_of_generateFrom_of_iUnion C (fun _ : ℕ ↦ Set.univ) hgen hpi (by ext; simp)
    (fun _ ↦ ⟨fun _ ↦ Set.univ, fun _ ↦ MeasurableSet.univ, by ext; simp⟩)
    (fun _ ↦ measure_ne_top m₁ Set.univ) ?_
  rintro _ ⟨s, hs, rfl⟩
  exact h s hs

private lemma map_arrowProdEquiv_pi_prod {ι α β : Type*} [Fintype ι]
    [MeasurableSpace α] [MeasurableSpace β]
    (μ : ι → Measure α) (ν : ι → Measure β)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)] :
    (Measure.pi fun i ↦ (μ i).prod (ν i)).map
        (Equiv.arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ β)) =
      (Measure.pi μ).prod (Measure.pi ν) := by
  let e := Equiv.arrowProdEquivProdArrow ι (fun _ ↦ α) (fun _ ↦ β)
  have he : Measurable e := Measurable.prodMk
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have _ : IsProbabilityMeasure ((Measure.pi fun i ↦ (μ i).prod (ν i)).map e) :=
    ⟨by rw [Measure.map_apply he MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine (Measure.prod_eq (μ := Measure.pi μ) (ν := Measure.pi ν) fun s t hs ht ↦ ?_).symm
  have hstep1 (B : ι → Set β) (hB : ∀ i, MeasurableSet (B i)) (s' : Set (ι → α))
      (hs' : MeasurableSet s') :
      ((Measure.pi fun i ↦ (μ i).prod (ν i)).map e) (s' ×ˢ Set.univ.pi B) =
        ((Measure.pi μ).prod (Measure.pi ν)) (s' ×ˢ Set.univ.pi B) := by
    let lhs : Measure (ι → α) :=
      (((Measure.pi fun i ↦ (μ i).prod (ν i)).map e).restrict (Set.univ ×ˢ Set.univ.pi B)).map
        Prod.fst
    let rhs : Measure (ι → α) :=
      (((Measure.pi μ).prod (Measure.pi ν)).restrict (Set.univ ×ˢ Set.univ.pi B)).map Prod.fst
    have heq : lhs = rhs := by
      refine pi_eq_of_measure_univ_pi fun A hA ↦ ?_
      simp only [lhs, rhs, Measure.map_apply measurable_fst (MeasurableSet.univ_pi hA),
        Measure.restrict_apply (measurable_fst (MeasurableSet.univ_pi hA))]
      have hpre : Prod.fst ⁻¹' Set.univ.pi A ∩ Set.univ ×ˢ Set.univ.pi B =
          Set.univ.pi A ×ˢ Set.univ.pi B := by ext p; simp
      rw [hpre]
      exact pi_prod_rect_eq μ ν A B hA hB
    have hval := congrArg (fun m ↦ m s') heq
    simp only [lhs, rhs, Measure.map_apply measurable_fst hs',
      Measure.restrict_apply (measurable_fst hs')] at hval
    have hpre : Prod.fst ⁻¹' s' ∩ Set.univ ×ˢ Set.univ.pi B = s' ×ˢ Set.univ.pi B := by
      ext p; simp
    rwa [hpre] at hval
  let lhs2 : Measure (ι → β) :=
    (((Measure.pi fun i ↦ (μ i).prod (ν i)).map e).restrict (s ×ˢ Set.univ)).map Prod.snd
  let rhs2 : Measure (ι → β) :=
    (((Measure.pi μ).prod (Measure.pi ν)).restrict (s ×ˢ Set.univ)).map Prod.snd
  have heq2 : lhs2 = rhs2 := by
    refine pi_eq_of_measure_univ_pi fun B hB ↦ ?_
    simp only [lhs2, rhs2, Measure.map_apply measurable_snd (MeasurableSet.univ_pi hB),
      Measure.restrict_apply (measurable_snd (MeasurableSet.univ_pi hB))]
    have hpre : Prod.snd ⁻¹' Set.univ.pi B ∩ s ×ˢ Set.univ = s ×ˢ Set.univ.pi B := by
      ext p; simp [and_comm]
    rw [hpre]
    exact hstep1 B hB s hs
  have hval := congrArg (fun m ↦ m t) heq2
  simp only [lhs2, rhs2, Measure.map_apply measurable_snd ht,
    Measure.restrict_apply (measurable_snd ht)] at hval
  have hpre : Prod.snd ⁻¹' t ∩ s ×ˢ Set.univ = s ×ˢ t := by ext p; simp [and_comm]
  rw [hpre] at hval
  rwa [Measure.prod_prod] at hval

/-- Exact joint law of `(mdimPathShift d t₀, mdimPathClamp d t₀)` under
`multidimWienerMeasure d`. -/
lemma multidimWienerMeasure_map_shift_clamp (d : ℕ) (t₀ : ℝ≥0) :
    (multidimWienerMeasure d).map (fun ω ↦ (mdimPathShift d t₀ ω, mdimPathClamp d t₀ ω)) =
      (multidimWienerMeasure d).prod
        ((multidimWienerMeasure d).map (mdimPathClamp d t₀)) := by
  have h1D : wienerMeasure.map (fun ω ↦ (pathShift1D t₀ ω, pathClamp1D t₀ ω)) =
      wienerMeasure.prod (wienerMeasure.map (pathClamp1D t₀)) := by
    have h := (indepFun_pathShift1D_pathClamp1D t₀).map_prod_eq_prod_map_map
      (measurable_pathShift1D t₀).aemeasurable (measurable_pathClamp1D t₀).aemeasurable
    rwa [wienerMeasure_map_pathShift1D] at h
  have hpi : (multidimWienerMeasure d).map
      (fun ω : WienerPath d ↦ fun i : Fin d ↦ (pathShift1D t₀ (ω i), pathClamp1D t₀ (ω i))) =
      Measure.pi fun _ : Fin d ↦ wienerMeasure.prod (wienerMeasure.map (pathClamp1D t₀)) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin d ↦ wienerMeasure)
      (f := fun _ : Fin d ↦ fun ω ↦ (pathShift1D t₀ ω, pathClamp1D t₀ ω))
      (fun _ ↦ ((measurable_pathShift1D t₀).prodMk (measurable_pathClamp1D t₀)).aemeasurable)
    simp_rw [h1D] at h
    exact h
  have hclamp_pi : (multidimWienerMeasure d).map (mdimPathClamp d t₀) =
      Measure.pi fun _ : Fin d ↦ wienerMeasure.map (pathClamp1D t₀) :=
    Measure.pi_map_pi (μ := fun _ : Fin d ↦ wienerMeasure)
      (f := fun _ : Fin d ↦ pathClamp1D t₀)
      (fun _ ↦ (measurable_pathClamp1D t₀).aemeasurable)
  let e : (Fin d → C(ℝ≥0, ℝ) × C(ℝ≥0, ℝ)) → WienerPath d × WienerPath d :=
    Equiv.arrowProdEquivProdArrow (Fin d) (fun _ ↦ C(ℝ≥0, ℝ)) (fun _ ↦ C(ℝ≥0, ℝ))
  have he_meas : Measurable e := Measurable.prodMk
    (Measurable.of_eval fun i ↦ measurable_fst.comp (measurable_pi_apply i))
    (Measurable.of_eval fun i ↦ measurable_snd.comp (measurable_pi_apply i))
  have hpair_meas : Measurable (fun ω : WienerPath d ↦ fun i : Fin d ↦
      (pathShift1D t₀ (ω i), pathClamp1D t₀ (ω i))) :=
    Measurable.of_eval fun i ↦
      ((measurable_pathShift1D t₀).prodMk (measurable_pathClamp1D t₀)).comp
        (measurable_pi_apply i)
  calc (multidimWienerMeasure d).map (fun ω ↦ (mdimPathShift d t₀ ω, mdimPathClamp d t₀ ω))
      = ((multidimWienerMeasure d).map
          (fun ω i ↦ (pathShift1D t₀ (ω i), pathClamp1D t₀ (ω i)))).map e := by
          rw [Measure.map_map he_meas hpair_meas]
          rfl
    _ = (Measure.pi fun _ : Fin d ↦
          wienerMeasure.prod (wienerMeasure.map (pathClamp1D t₀))).map e := by
          rw [hpi]
    _ = (multidimWienerMeasure d).prod
          (Measure.pi fun _ : Fin d ↦ wienerMeasure.map (pathClamp1D t₀)) := by
          have : IsProbabilityMeasure (wienerMeasure.map (pathClamp1D t₀)) :=
            ⟨by rw [Measure.map_apply (measurable_pathClamp1D t₀) MeasurableSet.univ,
              Set.preimage_univ, measure_univ]⟩
          exact map_arrowProdEquiv_pi_prod _ _
    _ = (multidimWienerMeasure d).prod
          ((multidimWienerMeasure d).map (mdimPathClamp d t₀)) := by
          rw [hclamp_pi]

lemma multidimWienerMeasure_map_mdimPathShift (d : ℕ) (t₀ : ℝ≥0) :
    (multidimWienerMeasure d).map (mdimPathShift d t₀) = multidimWienerMeasure d := by
  have h := congrArg (Measure.map Prod.fst) (multidimWienerMeasure_map_shift_clamp d t₀)
  rw [Measure.map_map measurable_fst
    ((measurable_mdimPathShift d t₀).prodMk (measurable_mdimPathClamp d t₀))] at h
  have : IsProbabilityMeasure ((multidimWienerMeasure d).map (mdimPathClamp d t₀)) :=
    ⟨by rw [Measure.map_apply (measurable_mdimPathClamp d t₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  simp only [Measure.map_fst_prod, measure_univ, one_smul] at h
  exact h

/-- Pushing `multidimWienerMeasure d` along `(F (mdimPathClamp d t₀ ω), mdimPathShift d t₀ ω)`
gives the exact product measure of the law of `F ∘ mdimPathClamp d t₀` and
`multidimWienerMeasure d`. -/
lemma multidimWienerMeasure_map_past_shift {α : Type*} [MeasurableSpace α]
    (d : ℕ) (t₀ : ℝ≥0) {F : WienerPath d → α} (hF : Measurable F) :
    (multidimWienerMeasure d).map (fun ω ↦ (F (mdimPathClamp d t₀ ω), mdimPathShift d t₀ ω)) =
      ((multidimWienerMeasure d).map (fun ω ↦ F (mdimPathClamp d t₀ ω))).prod
        (multidimWienerMeasure d) := by
  let swapF : WienerPath d × WienerPath d → α × WienerPath d := fun p ↦ (F p.2, p.1)
  have hswapF : Measurable swapF := (hF.comp measurable_snd).prodMk measurable_fst
  have : IsProbabilityMeasure ((multidimWienerMeasure d).map (mdimPathClamp d t₀)) :=
    ⟨by rw [Measure.map_apply (measurable_mdimPathClamp d t₀) MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  calc (multidimWienerMeasure d).map
          (fun ω ↦ (F (mdimPathClamp d t₀ ω), mdimPathShift d t₀ ω))
      = ((multidimWienerMeasure d).map
          (fun ω ↦ (mdimPathShift d t₀ ω, mdimPathClamp d t₀ ω))).map swapF := by
          rw [Measure.map_map hswapF
            ((measurable_mdimPathShift d t₀).prodMk (measurable_mdimPathClamp d t₀))]
          rfl
    _ = ((multidimWienerMeasure d).prod
          ((multidimWienerMeasure d).map (mdimPathClamp d t₀))).map swapF := by
          rw [multidimWienerMeasure_map_shift_clamp]
    _ = (((multidimWienerMeasure d).map (mdimPathClamp d t₀)).map F).prod
          (multidimWienerMeasure d) := by
          have hsw : swapF = Prod.map F id ∘ Prod.swap := rfl
          rw [hsw, ← Measure.map_map (hF.prodMap measurable_id) measurable_swap,
            Measure.prod_swap,
            ← Measure.map_prod_map _ _ hF measurable_id, Measure.map_id]
    _ = ((multidimWienerMeasure d).map (fun ω ↦ F (mdimPathClamp d t₀ ω))).prod
          (multidimWienerMeasure d) := by
          rw [Measure.map_map hF (measurable_mdimPathClamp d t₀)]
          rfl

/-- Exact law of `stdBrownian d t` under `multidimWienerMeasure d`: `√t • stdNormalVec d`. -/
lemma stdBrownian_map_eq (d : ℕ) (t : ℝ≥0) :
    (multidimWienerMeasure d).map (stdBrownian d t) =
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).map
        (fun z ↦ Real.sqrt (t : ℝ) • z) := by
  have h1D (i : Fin d) : wienerMeasure.map (fun ω : C(ℝ≥0, ℝ) ↦ ω t) =
      (gaussianReal 0 1).map (fun x : ℝ ↦ Real.sqrt (t : ℝ) * x) := by
    have hlaw := isBrownianReal_wienerMeasure.hasLaw_eval t
    rw [hlaw.map_eq, gaussianReal_map_const_mul]
    congr 1
    · simp
    · apply NNReal.coe_injective
      simp [Real.sq_sqrt t.coe_nonneg]
  have hpi : (multidimWienerMeasure d).map (fun ω : WienerPath d ↦ fun i ↦ ω i t) =
      (stdNormalFun d).map (fun x : Fin d → ℝ ↦ fun i ↦ Real.sqrt (t : ℝ) * x i) := by
    have h1 := Measure.pi_map_pi (μ := fun _ : Fin d ↦ wienerMeasure)
      (f := fun _ : Fin d ↦ fun ω : C(ℝ≥0, ℝ) ↦ ω t)
      (fun _ ↦ (ContinuousMap.measurable_eval t).aemeasurable)
    have h2 := Measure.pi_map_pi (μ := fun _ : Fin d ↦ gaussianReal 0 1)
      (f := fun _ : Fin d ↦ fun x : ℝ ↦ Real.sqrt (t : ℝ) * x)
      (fun _ ↦ (measurable_const_mul _).aemeasurable)
    rw [multidimWienerMeasure, h1, stdNormalFun, h2]
    congr 1; funext i; exact h1D i
  have hm_toLp : Measurable (WithLp.toLp 2 : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin d ↦ ℝ)).measurable
  have hm_ev1 : Measurable (fun ω : WienerPath d ↦ fun i ↦ ω i t) :=
    Measurable.of_eval fun i ↦ (ContinuousMap.measurable_eval t).comp (measurable_pi_apply i)
  have hm_ev2 : Measurable (fun x : Fin d → ℝ ↦ fun i ↦ Real.sqrt (t : ℝ) * x i) :=
    Measurable.of_eval fun i ↦ (measurable_const_mul _).comp (measurable_pi_apply i)
  calc (multidimWienerMeasure d).map (stdBrownian d t)
      = ((multidimWienerMeasure d).map (fun ω i ↦ ω i t)).map (WithLp.toLp 2) := by
          rw [Measure.map_map hm_toLp hm_ev1]
          rfl
    _ = ((stdNormalFun d).map (fun x i ↦ Real.sqrt (t : ℝ) * x i)).map (WithLp.toLp 2) := by
          rw [hpi]
    _ = (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))).map
          (fun z ↦ Real.sqrt (t : ℝ) • z) := by
          rw [stdNormalVec_coe, Measure.map_map hm_toLp hm_ev2,
            Measure.map_map (continuous_const_smul _).measurable hm_toLp]
          rfl

/-- Exact second moment `E[‖B_t‖²] = d * t`. -/
lemma integral_norm_sq_stdBrownian (d : ℕ) (t : ℝ≥0) :
    ∫ ω, ‖stdBrownian d t ω‖ ^ 2 ∂multidimWienerMeasure d = (d : ℝ) * (t : ℝ) := by
  have h1 := integral_map (μ := multidimWienerMeasure d) (measurable_stdBrownian d t).aemeasurable
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable
  rw [← h1, stdBrownian_map_eq,
    integral_map (continuous_const_smul _).aemeasurable
      (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable]
  have hsq (z : EuclideanSpace ℝ (Fin d)) : ‖Real.sqrt (t : ℝ) • z‖ ^ 2 = (t : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt t.coe_nonneg]
  simp_rw [hsq, integral_const_mul, integral_norm_sq_stdNormalVec]
  ring

lemma integrable_norm_sq_stdBrownian (d : ℕ) (t : ℝ≥0) :
    Integrable (fun ω ↦ ‖stdBrownian d t ω‖ ^ 2) (multidimWienerMeasure d) := by
  have hmeas : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((multidimWienerMeasure d).map (stdBrownian d t)) :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable
  refine (integrable_map_measure hmeas (measurable_stdBrownian d t).aemeasurable).mp ?_
  rw [stdBrownian_map_eq]
  have hm2 : AEStronglyMeasurable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2)
      ((stdNormalVec d : Measure _).map (fun z ↦ Real.sqrt (t : ℝ) • z)) :=
    (by fun_prop : Continuous fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2).aestronglyMeasurable
  refine (integrable_map_measure hm2 (continuous_const_smul _).aemeasurable).mpr ?_
  have hsq (z : EuclideanSpace ℝ (Fin d)) : ‖Real.sqrt (t : ℝ) • z‖ ^ 2 = (t : ℝ) * ‖z‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow, Real.sq_sqrt t.coe_nonneg]
  have heq : (fun z : EuclideanSpace ℝ (Fin d) ↦ ‖Real.sqrt (t : ℝ) • z‖ ^ 2) =
      fun z ↦ (t : ℝ) * ‖z‖ ^ 2 := funext hsq
  change Integrable (fun z ↦ ‖Real.sqrt (t : ℝ) • z‖ ^ 2) _
  rw [heq]
  exact (stdNormalVec_norm_pow_integrable d 2).const_mul _

/-- Normalized Brownian increment `(√h)⁻¹ • (B_{t₀ + h} - B_{t₀})` has exact law
`stdNormalVec d` for `0 < h`. -/
lemma stdBrownian_increment_map_eq (d : ℕ) (t₀ : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) :
    (multidimWienerMeasure d).map
        (fun ω ↦ (Real.sqrt (h : ℝ))⁻¹ • (stdBrownian d (t₀ + h) ω - stdBrownian d t₀ ω)) =
      (stdNormalVec d : Measure (EuclideanSpace ℝ (Fin d))) := by
  have heq : (fun ω : WienerPath d ↦
      (Real.sqrt (h : ℝ))⁻¹ • (stdBrownian d (t₀ + h) ω - stdBrownian d t₀ ω)) =
      (fun z ↦ (Real.sqrt (h : ℝ))⁻¹ • z) ∘ stdBrownian d h ∘ mdimPathShift d t₀ := by
    ext ω i
    simp [stdBrownian, mdimPathShift, pathShift1D]
  rw [heq,
    ← Measure.map_map (continuous_const_smul _).measurable
      ((measurable_stdBrownian d h).comp (measurable_mdimPathShift d t₀)),
    ← Measure.map_map (measurable_stdBrownian d h) (measurable_mdimPathShift d t₀),
    multidimWienerMeasure_map_mdimPathShift, stdBrownian_map_eq,
    Measure.map_map (continuous_const_smul _).measurable (continuous_const_smul _).measurable]
  have hsqrt : Real.sqrt (h : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hh).ne'
  have hid : ((fun x : EuclideanSpace ℝ (Fin d) ↦ (Real.sqrt (h : ℝ))⁻¹ • x) ∘
      fun x ↦ Real.sqrt (h : ℝ) • x) = id := by
    ext z i
    simp [smul_smul, inv_mul_cancel₀ hsqrt]
  rw [hid, Measure.map_id]

end OptimizationDynamics.Transport
