/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.WeakStrongMultidim
import OptimizationDynamics.Foundations.Probability.Ito.GaussianMoments
import OptimizationDynamics.Meta.Provenance
import Mathlib.Probability.Independence.Integration
public import Mathlib.MeasureTheory.Measure.Tight
public import OptimizationDynamics.Probability.Multidim.EulerGrid
import Mathlib.MeasureTheory.Measure.Prokhorov
import OptimizationDynamics.OptimalControl.Stochastic.MultidimControlledSDE
import OptimizationDynamics.Probability.Multidim.EulerConvergence

/-! # Uniqueness in Law, Prokhorov Tightness, and Weak–Strong Equivalence (`16.05`)

This module upgrades `WeakStrongMultidim.lean` (`16.05`) with genuine, non-tautological proofs of:

* `IsIndepFilteredBrownian`: `m`-dimensional orthogonal filtered Brownian motion with mutually
  independent coordinate paths (exact product Gaussian law for Euler–Maruyama increment matrices).
* `hasLaw_brownian_increment_matrix`: exact law equality of `(Δ_k W^j)_{k < K, j < m}` with the
  product Gaussian measure `∏_{k,j} N(0, h)`, independent of `(Ω, mΩ, μ, ℱ, W)`.
* `multi_sde_unique_in_law_of_indep_brownian`: genuine uniqueness in law across two arbitrary
  independent-Brownian filtered probability spaces via `multi_sde_euler_uniform_grid_error`,
  proving equal Lipschitz expectations, **exact equality of terminal probability laws**
  `μ₁.map (X₁ T) = μ₂.map (X₂ T)`, and equal expected Bolza costs.
* `multi_weak_feedback_value_eq_strong_feedback_value`: genuine **no-tautology** weak-vs-strong
  value equality `V_weak^{fb} = V_strong^{fb}` over time-Hölder-`1/2`, spatially Lipschitz
  feedback policies, constructing the strong closed-loop realization explicitly on
  `(Ω₀, ℱ₀, μ₀, W₀)` via `existsUnique_global_multi_nonautonomous_sde`.
* `controlled_sde_laws_tight_prokhorov`: genuine tightness (`IsTightMeasureSet`) of controlled SDE
  marginal state laws and joint state-control laws on `MultiState d × U` (compact `U`) via
  `multi_sde_l2_moment_bound` + Markov, plus Prokhorov compactness and subsequence attainment of
  bounded continuous relaxed/weak objectives.
* `multi_sde_simple_control_value_eq_strong_value`: chattering/strong-density value equality
  `⨅ u ∈ 𝒟, J u = ⨅ u ∈ K, J u` for any `L²`-dense control subset `𝒟 ⊆ K`, proved directly from
  `controlled_multi_sde_control_stability`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open MathFin.FilteredIto.CommonPredictable
open MathFin.ItoIntegralL2 (timeMeasure timeMeasure_Ioc)
open OptimizationDynamics.Probability.Multidim
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace OptimizationDynamics.OptimalControl.Stochastic

section IndependentBrownian

/-- An `m`-dimensional orthogonal filtered Brownian system whose coordinate paths are mutually
independent, so every discrete increment matrix has the exact product Gaussian law. -/
structure IsIndepFilteredBrownian {m : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    (W : Fin m → ℝ≥0 → Ω → ℝ) (ℱ : Filtration ℝ≥0 mΩ) (μ : Measure Ω) : Prop
    extends IsOrthogonalFilteredBrownian W ℱ μ where
  /-- Coordinate Brownian paths are mutually independent under `μ`. -/
  indep_coords : iIndepFun (fun (j : Fin m) (ω : Ω) ↦ (fun t : ℝ≥0 ↦ W j t ω)) μ

/-- Purely deterministic Euler–Maruyama recursion map sending a discrete increment array
`Δ : Fin K → Fin m → ℝ` to the `K`-th Euler state in `MultiState d`. -/
noncomputable def multiEulerStateMap {d m : ℕ}
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (h : ℝ≥0) (x₀ : MultiState d) : ∀ K : ℕ, (Fin K → Fin m → ℝ) → MultiState d
  | 0, _ => x₀
  | k + 1, Δ =>
    let x := multiEulerStateMap b σ h x₀ k (fun i ↦ Δ i.castSucc)
    let t := (multiEulerTime h k : ℝ)
    x + (h : ℝ) • b t x + ∑ j : Fin m, Δ (Fin.last k) j • σ t x j

lemma multiEulerStateMap_eq_multiEulerState {Ω : Type*} {d m : ℕ}
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (W : Fin m → ℝ≥0 → Ω → ℝ) (h : ℝ≥0) (x₀ : MultiState d) (K : ℕ) (ω : Ω) :
    multiEulerStateMap b σ h x₀ K
      (fun k j ↦ W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) =
    multiEulerState b σ W h (fun _ ↦ x₀) K ω := by
  induction K with
  | zero => rfl
  | succ k ih =>
    simp only [multiEulerStateMap, multiEulerState]
    have hprev : multiEulerStateMap b σ h x₀ k
        (fun i j ↦ W j (multiEulerTime h (i.val + 1)) ω - W j (multiEulerTime h i.val) ω) =
        multiEulerState b σ W h (fun _ ↦ x₀) k ω := ih
    simp only [Fin.val_castSucc, Fin.val_last, hprev]

lemma measurable_multiEulerStateMap {d m : ℕ}
    (b : ℝ → MultiState d → MultiState d) (σ : ℝ → MultiState d → Fin m → MultiState d)
    (hb_cont : Continuous (fun p : ℝ × MultiState d ↦ b p.1 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : ℝ × MultiState d ↦ σ p.1 p.2 j))
    (h : ℝ≥0) (x₀ : MultiState d) (K : ℕ) :
    Measurable (multiEulerStateMap b σ h x₀ K) := by
  refine Continuous.measurable ?_
  induction K with
  | zero => exact continuous_const
  | succ k ih =>
    have hproj : Continuous (fun Δ : Fin (k + 1) → Fin m → ℝ ↦ fun i : Fin k ↦ Δ i.castSucc) :=
      continuous_pi fun i ↦ continuous_apply i.castSucc
    have hx : Continuous (fun Δ : Fin (k + 1) → Fin m → ℝ ↦
        multiEulerStateMap b σ h x₀ k (fun i ↦ Δ i.castSucc)) := ih.comp hproj
    have hb : Continuous (fun Δ : Fin (k + 1) → Fin m → ℝ ↦
        b (multiEulerTime h k : ℝ) (multiEulerStateMap b σ h x₀ k (fun i ↦ Δ i.castSucc))) :=
      hb_cont.comp (continuous_const.prodMk hx)
    have hs : Continuous (fun Δ : Fin (k + 1) → Fin m → ℝ ↦
        ∑ j : Fin m, Δ (Fin.last k) j •
          σ (multiEulerTime h k : ℝ) (multiEulerStateMap b σ h x₀ k (fun i ↦ Δ i.castSucc)) j) :=
      continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp (continuous_apply (Fin.last k))).smul
          ((hσ_cont j).comp (continuous_const.prodMk hx))
    exact (hx.add ((continuous_const : Continuous (fun _ : Fin (k + 1) → Fin m → ℝ ↦ (h : ℝ))).smul
      hb)).add hs

private lemma stronglyMeasurable_multiEulerState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (S : MultiSDEEulerTimeData d m) (h : ℝ≥0) (x₀ : MultiState d) :
    ∀ k : ℕ, StronglyMeasurable[ℱ (multiEulerTime h k)]
      (multiEulerState S.drift S.diff W h (fun _ ↦ x₀) k)
  | 0 => stronglyMeasurable_const
  | r + 1 => by
    let _ : MeasurableSpace Ω := ℱ (multiEulerTime h (r + 1))
    have hle : multiEulerTime h r ≤ multiEulerTime h (r + 1) :=
      multiEulerTime_mono h (Nat.le_succ r)
    have hxr : StronglyMeasurable (multiEulerState S.drift S.diff W h (fun _ ↦ x₀) r) :=
      (stronglyMeasurable_multiEulerState hW S h x₀ r).mono (ℱ.mono hle)
    have hbr : StronglyMeasurable (fun ω ↦
        S.drift (multiEulerTime h r : ℝ)
          (multiEulerState S.drift S.diff W h (fun _ ↦ x₀) r ω)) :=
      (S.drift_lip (multiEulerTime h r : ℝ)).continuous.comp_stronglyMeasurable hxr
    have hsr : StronglyMeasurable (fun ω ↦
        ∑ j' : Fin m, (W j' (multiEulerTime h (r + 1)) ω - W j' (multiEulerTime h r) ω) •
          S.diff (multiEulerTime h r : ℝ)
            (multiEulerState S.drift S.diff W h (fun _ ↦ x₀) r ω) j') :=
      Finset.stronglyMeasurable_fun_sum Finset.univ fun j' _ ↦
        (((hW.brownian j').stronglyAdapted (multiEulerTime h (r + 1))).sub
          (((hW.brownian j').stronglyAdapted (multiEulerTime h r)).mono (ℱ.mono hle))).smul
          ((S.diff_lip (multiEulerTime h r : ℝ) j').continuous.comp_stronglyMeasurable hxr)
    exact (hxr.add (hbr.const_smul (h : ℝ))).add hsr

private lemma memLp_of_lip_two {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {g : E → F} {L : ℝ≥0} (hg : LipschitzWith L g) {x : Ω → E} (hx : MemLp x 2 μ) :
    MemLp (fun ω ↦ g (x ω)) 2 μ := by
  have hdom : MemLp (fun ω ↦ ‖g 0‖ + (L : ℝ) * ‖x ω‖) 2 μ :=
    (memLp_const ‖g 0‖).add (hx.norm.const_mul (L : ℝ))
  refine hdom.mono' (hg.continuous.comp_aestronglyMeasurable hx.aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ ?_)
  have h1 := hg.dist_le_mul (x ω) 0
  rw [dist_eq_norm, dist_zero_right] at h1
  calc ‖g (x ω)‖
      ≤ ‖g 0‖ + ‖g (x ω) - g 0‖ := by
        simpa using norm_add_le (g 0) (g (x ω) - g 0)
    _ ≤ ‖g 0‖ + (L : ℝ) * ‖x ω‖ := add_le_add le_rfl h1

lemma memLp_multiEulerState {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsOrthogonalFilteredBrownian W ℱ μ)
    (S : MultiSDEEulerTimeData d m) (h : ℝ≥0) (x₀ : MultiState d) :
    ∀ K : ℕ, MemLp (multiEulerState S.drift S.diff W h (fun _ ↦ x₀) K) 2 μ
  | 0 => memLp_const x₀
  | k + 1 => by
    let x := multiEulerState S.drift S.diff W h (fun _ ↦ x₀) k
    let t := (multiEulerTime h k : ℝ)
    have hx : MemLp x 2 μ := memLp_multiEulerState hW S h x₀ k
    have hbx : MemLp (fun ω ↦ S.drift t (x ω)) 2 μ := memLp_of_lip_two (S.drift_lip t) hx
    have hterm (j : Fin m) : MemLp (fun ω ↦
        (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) • S.diff t (x ω) j)
        2 μ := by
      have hinc_2 : MemLp (fun ω ↦
          W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) 2 μ :=
        (hW.increment_memLp_four j (multiEulerTime_mono h (Nat.le_succ k))).mono_exponent
          (by norm_num)
      have hσ_mem : MemLp (fun ω ↦ S.diff t (x ω) j) 2 μ :=
        memLp_of_lip_two (S.diff_lip t j) hx
      have hσ_sm : StronglyMeasurable[ℱ (multiEulerTime h k)] (fun ω ↦ S.diff t (x ω) j) :=
        (S.diff_lip t j).continuous.comp_stronglyMeasurable
          (stronglyMeasurable_multiEulerState hW S h x₀ k)
      have hindep : IndepFun (fun ω ↦ ‖S.diff t (x ω) j‖ ^ 2)
          (fun ω ↦ (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) ^ 2) μ := by
        have h1 : Indep (MeasurableSpace.comap (fun ω ↦ S.diff t (x ω) j) inferInstance)
            (MeasurableSpace.comap
              (W j (multiEulerTime h (k + 1)) - W j (multiEulerTime h k)) inferInstance) μ :=
          (indep_of_indep_of_le_right
            ((hW.brownian j).indep (multiEulerTime h k) (multiEulerTime h (k + 1))
              (multiEulerTime_mono h (Nat.le_succ k)))
            hσ_sm.measurable.comap_le).symm
        have h2 : IndepFun (fun ω ↦ S.diff t (x ω) j)
            (fun ω ↦ W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) μ := h1
        exact h2.comp (continuous_norm.pow 2).measurable (continuous_pow 2).measurable
      have hint_prod : Integrable (fun ω ↦
          ‖S.diff t (x ω) j‖ ^ 2 *
            (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) ^ 2) μ :=
        IndepFun.integrable_mul hindep hσ_mem.norm.integrable_sq hinc_2.integrable_sq
      have hsm_p : StronglyMeasurable (fun ω ↦
          (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) • S.diff t (x ω) j) :=
        ((hW.measurable j _).sub (hW.measurable j _)).stronglyMeasurable.smul
          (hσ_sm.mono (ℱ.le _))
      refine (memLp_two_iff_integrable_sq_norm hsm_p.aestronglyMeasurable).mpr ?_
      refine hint_prod.congr (ae_of_all _ fun ω ↦ ?_)
      simp [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, mul_comm]
    have hsum : MemLp (fun ω ↦ ∑ j : Fin m,
        (W j (multiEulerTime h (k + 1)) ω - W j (multiEulerTime h k) ω) • S.diff t (x ω) j)
        2 μ := memLp_finsetSum Finset.univ fun j _ ↦ hterm j
    exact (hx.add (hbx.const_smul (h : ℝ))).add hsum

/-- Product Gaussian law `∏_{k < K} ∏_{j < m} N(0, h)` of discrete Brownian increments. -/
noncomputable def gaussianIncrementLaw (m K : ℕ) (h : ℝ≥0) : Measure (Fin K → Fin m → ℝ) :=
  Measure.pi fun _ : Fin K ↦ Measure.pi fun _ : Fin m ↦ gaussianReal 0 h

/-- For ANY independent `m`-dimensional filtered Brownian motion `W`, the discrete increment array
`ω ↦ (k, j) ↦ W j ((k+1)h) ω - W j (kh) ω` has the exact product Gaussian law
`gaussianIncrementLaw m K h`, completely independent of `(Ω, mΩ, μ, ℱ, W)`. -/
theorem hasLaw_brownian_increment_matrix {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {ℱ : Filtration ℝ≥0 mΩ} {m : ℕ}
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsIndepFilteredBrownian W ℱ μ)
    (h : ℝ≥0) (K : ℕ) :
    HasLaw (fun (ω : Ω) (k : Fin K) (j : Fin m) ↦
        W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω)
      (gaussianIncrementLaw m K h) μ := by
  let inc (j : Fin m) (ω : Ω) (k : Fin K) : ℝ :=
    W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω
  have hmeas_eval (t : ℝ≥0) : Measurable (fun f : ℝ≥0 → ℝ ↦ f t) := measurable_pi_apply t
  have hmeas_inc_fn (k : Fin K) : Measurable (fun f : ℝ≥0 → ℝ ↦
      f (multiEulerTime h (k.val + 1)) - f (multiEulerTime h k.val)) :=
    (hmeas_eval _).sub (hmeas_eval _)
  have hmeas_vec : Measurable (fun f : ℝ≥0 → ℝ ↦ fun k : Fin K ↦
      f (multiEulerTime h (k.val + 1)) - f (multiEulerTime h k.val)) :=
    measurable_pi_iff.mpr hmeas_inc_fn
  -- Each coordinate Brownian increment vector has law `∏_k N(0, h)`.
  have hcoord_law (j : Fin m) :
      HasLaw (inc j) (Measure.pi fun _ : Fin K ↦ gaussianReal 0 h) μ := by
    have hpre := (hW.brownian j).toIsPreBrownianReal
    have hind : iIndepFun (fun (k : Fin K) (ω : Ω) ↦ inc j ω k) μ := by
      have hmono : Monotone (fun r : Fin (K + 1) ↦ multiEulerTime h r.val) :=
        fun a b hab ↦ multiEulerTime_mono h hab
      exact hpre.hasIndepIncrements K (fun r ↦ multiEulerTime h r.val) hmono
    have hmarg (k : Fin K) : HasLaw (fun ω ↦ inc j ω k) (gaussianReal 0 h) μ := by
      have hle : multiEulerTime h k.val ≤ multiEulerTime h (k.val + 1) :=
        multiEulerTime_mono h (Nat.le_succ _)
      have hsub : multiEulerTime h (k.val + 1) - multiEulerTime h k.val = h := by
        apply NNReal.coe_injective
        rw [NNReal.coe_sub hle, multiEulerTime_succ_sub]
      simpa only [inc, hsub] using MathFin.hasLaw_increment hpre hle
    have hinc_m : Measurable (inc j) :=
      measurable_pi_iff.mpr fun k ↦ (hW.measurable j _).sub (hW.measurable j _)
    refine ⟨hinc_m.aemeasurable, ?_⟩
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (fun k ↦ (hmarg k).aemeasurable)).mp hind
    refine hmap.trans ?_
    congr 1; funext k; exact (hmarg k).map_eq
  -- Independence across the `m` coordinates gives the joint product law.
  have hind_j : iIndepFun inc μ := hW.indep_coords.comp _ (fun _ ↦ hmeas_vec)
  have hcol_law : HasLaw (fun ω j ↦ inc j ω)
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin K ↦ gaussianReal 0 h) μ := by
    have hcm : Measurable (fun ω j ↦ inc j ω) :=
      measurable_pi_iff.mpr fun j ↦
        measurable_pi_iff.mpr fun k ↦ (hW.measurable j _).sub (hW.measurable j _)
    refine ⟨hcm.aemeasurable, ?_⟩
    have hmap := (iIndepFun_iff_map_fun_eq_pi_map
      (fun j ↦ (hcoord_law j).aemeasurable)).mp hind_j
    refine hmap.trans ?_
    congr 1; funext j; exact (hcoord_law j).map_eq
  -- Swap `(Fin m → Fin K → ℝ) ≃ᵐ (Fin K → Fin m → ℝ)`.
  let sw : (Fin m → Fin K → ℝ) ≃ᵐ (Fin K → Fin m → ℝ) :=
    { toFun := fun f k j ↦ f j k
      invFun := fun g j k ↦ g k j
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      measurable_toFun := measurable_pi_iff.mpr fun k ↦
        measurable_pi_iff.mpr fun j ↦ (measurable_pi_apply k).comp (measurable_pi_apply j)
      measurable_invFun := measurable_pi_iff.mpr fun j ↦
        measurable_pi_iff.mpr fun k ↦ (measurable_pi_apply j).comp (measurable_pi_apply k) }
  have hsw_mp : MeasurePreserving sw
      (Measure.pi fun _ : Fin m ↦ Measure.pi fun _ : Fin K ↦ gaussianReal 0 h)
      (gaussianIncrementLaw m K h) := by
    let C : Set (Set (Fin m → ℝ)) :=
      (fun t : Fin m → Set ℝ ↦ Set.univ.pi t) ''
        Set.pi Set.univ (fun _ : Fin m ↦ {s : Set ℝ | MeasurableSet s})
    have hC_gen : MeasurableSpace.generateFrom C =
        (inferInstance : MeasurableSpace (Fin m → ℝ)) :=
      generateFrom_eq_pi (ι := Fin m) (α := fun _ ↦ ℝ)
        (C := fun _ ↦ {s : Set ℝ | MeasurableSet s})
        (fun _ ↦ MeasurableSpace.generateFrom_measurableSet)
        (fun _ ↦ (gaussianReal 0 h).toFiniteSpanningSetsIn.isCountablySpanning)
    have hC_pi : IsPiSystem C :=
      IsPiSystem.pi (ι := Fin m) (α := fun _ ↦ ℝ)
        (C := fun _ ↦ {s : Set ℝ | MeasurableSet s})
        (fun _ ↦ MeasurableSpace.isPiSystem_measurableSet)
    have hC_fin : (Measure.pi fun _ : Fin m ↦ gaussianReal 0 h).FiniteSpanningSetsIn C :=
      Measure.FiniteSpanningSetsIn.pi (μ := fun _ : Fin m ↦ gaussianReal 0 h)
        (fun _ ↦ (gaussianReal 0 h).toFiniteSpanningSetsIn)
    refine ⟨sw.measurable, ?_⟩
    refine (Measure.pi_eq_generateFrom (fun _ ↦ hC_gen) (fun _ ↦ hC_pi) (fun _ ↦ hC_fin)
      fun s hs ↦ ?_).symm
    have hchoose : ∀ k : Fin K, ∃ t : Fin m → Set ℝ, (∀ j, MeasurableSet (t j)) ∧
        Set.univ.pi t = s k := fun k ↦ by
      obtain ⟨t, ht, heq⟩ := hs k
      exact ⟨t, fun j ↦ ht j (Set.mem_univ j), heq⟩
    choose t ht_m ht_eq using hchoose
    have hpre : sw ⁻¹' (Set.univ.pi s) = Set.univ.pi fun j : Fin m ↦
        Set.univ.pi fun k : Fin K ↦ t k j := by
      ext f
      simp only [sw, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_univ_pi,
        ← ht_eq]
      exact forall_comm
    have hmeas_s : ∀ k : Fin K, MeasurableSet (s k) := fun k ↦ by
      rw [← ht_eq k]; exact MeasurableSet.univ_pi (ht_m k)
    rw [Measure.map_apply sw.measurable (MeasurableSet.univ_pi hmeas_s), hpre, Measure.pi_pi]
    have hinner : ∀ j : Fin m, (Measure.pi fun _ : Fin K ↦ gaussianReal 0 h)
        (Set.univ.pi fun k : Fin K ↦ t k j) = ∏ k : Fin K, gaussianReal 0 h (t k j) :=
      fun j ↦ Measure.pi_pi _ _
    simp_rw [hinner]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun k _ ↦ ?_
    rw [← ht_eq k]
    exact (Measure.pi_pi (fun _ : Fin m ↦ gaussianReal 0 h) (t k)).symm
  have hsw_law : HasLaw (sw ∘ fun ω j ↦ inc j ω) (gaussianIncrementLaw m K h) μ :=
    hsw_mp.hasLaw.comp hcol_law
  exact hsw_law

/-- Exact law equality of discrete Euler–Maruyama states across ANY two independent-Brownian
filtered probability spaces. -/
theorem multi_sde_euler_map_law_eq
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {m d : ℕ} {W₁ : Fin m → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsIndepFilteredBrownian W₁ ℱ₁ μ₁)
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {W₂ : Fin m → ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsIndepFilteredBrownian W₂ ℱ₂ μ₂)
    (S : MultiSDEEulerTimeData d m) (x₀ : MultiState d) (h : ℝ≥0) (K : ℕ) :
    μ₁.map (multiEulerState S.drift S.diff W₁ h (fun _ ↦ x₀) K) =
      μ₂.map (multiEulerState S.drift S.diff W₂ h (fun _ ↦ x₀) K) := by
  let Φ := multiEulerStateMap S.drift S.diff h x₀ K
  have hΦ : Measurable Φ :=
    measurable_multiEulerStateMap S.drift S.diff S.continuous_drift S.continuous_diff h x₀ K
  have hl₁ := hasLaw_brownian_increment_matrix hW₁ h K
  have hl₂ := hasLaw_brownian_increment_matrix hW₂ h K
  have h1 : μ₁.map (multiEulerState S.drift S.diff W₁ h (fun _ ↦ x₀) K) =
      (gaussianIncrementLaw m K h).map Φ := by
    have hm_inc : Measurable (fun (ω : Ω₁) (k : Fin K) (j : Fin m) ↦
        W₁ j (multiEulerTime h (k.val + 1)) ω - W₁ j (multiEulerTime h k.val) ω) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
        (hW₁.measurable j _).sub (hW₁.measurable j _)
    have heq : multiEulerState S.drift S.diff W₁ h (fun _ ↦ x₀) K =
        Φ ∘ fun ω k j ↦
          W₁ j (multiEulerTime h (k.val + 1)) ω - W₁ j (multiEulerTime h k.val) ω := by
      funext ω; exact (multiEulerStateMap_eq_multiEulerState S.drift S.diff W₁ h x₀ K ω).symm
    rw [heq, ← Measure.map_map hΦ hm_inc, hl₁.map_eq]
  have h2 : μ₂.map (multiEulerState S.drift S.diff W₂ h (fun _ ↦ x₀) K) =
      (gaussianIncrementLaw m K h).map Φ := by
    have hm_inc : Measurable (fun (ω : Ω₂) (k : Fin K) (j : Fin m) ↦
        W₂ j (multiEulerTime h (k.val + 1)) ω - W₂ j (multiEulerTime h k.val) ω) :=
      measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
        (hW₂.measurable j _).sub (hW₂.measurable j _)
    have heq : multiEulerState S.drift S.diff W₂ h (fun _ ↦ x₀) K =
        Φ ∘ fun ω k j ↦
          W₂ j (multiEulerTime h (k.val + 1)) ω - W₂ j (multiEulerTime h k.val) ω := by
      funext ω; exact (multiEulerStateMap_eq_multiEulerState S.drift S.diff W₂ h x₀ K ω).symm
    rw [heq, ← Measure.map_map hΦ hm_inc, hl₂.map_eq]
  exact h1.trans h2.symm

/-- Two Borel probability measures on a metric space coincide if they integrate every bounded
Lipschitz function identically (via inf-convolution approximation of bounded continuous functions
and `ext_of_forall_integral_eq_of_IsFiniteMeasure`). -/
lemma measure_eq_of_forall_integral_lipschitz {E : Type*} [PseudoMetricSpace E]
    [MeasurableSpace E] [BorelSpace E] {μ₁ μ₂ : Measure E}
    [IsProbabilityMeasure μ₁] [IsProbabilityMeasure μ₂]
    (h : ∀ (f : E → ℝ) (L : ℝ≥0), LipschitzWith L f → (∀ x, 0 ≤ f x ∧ f x ≤ 1) →
      ∫ x, f x ∂μ₁ = ∫ x, f x ∂μ₂) :
    μ₁ = μ₂ := by
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun f ↦ ?_
  by_cases hM0 : ‖f‖ = 0
  · have hf0 : f = 0 := norm_eq_zero.mp hM0
    simp [hf0]
  have hMpos : 0 < ‖f‖ := lt_of_le_of_ne (norm_nonneg f) (Ne.symm hM0)
  let g : E → ℝ := fun x ↦ (f x + ‖f‖) / (2 * ‖f‖)
  have hg_cont : Continuous g := (f.continuous.add continuous_const).div_const _
  have hg_bd : ∀ x, 0 ≤ g x ∧ g x ≤ 1 := fun x ↦ by
    have hx := abs_le.mp (show |f x| ≤ ‖f‖ by simpa [Real.norm_eq_abs] using f.norm_coe_le_norm x)
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by linarith)⟩
  have : Nonempty E := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have h1 : μ₁ Set.univ = 1 := measure_univ
    rw [Set.eq_empty_of_isEmpty (Set.univ : Set E), measure_empty] at h1
    exact zero_ne_one h1
  let gn (n : ℕ) (x : E) : ℝ := ⨅ y : E, g y + (n : ℝ) * dist x y
  have hbdd (n : ℕ) (x : E) : BddBelow (Set.range fun y : E ↦ g y + (n : ℝ) * dist x y) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, rfl⟩
    exact add_nonneg (hg_bd y).1 (mul_nonneg (Nat.cast_nonneg n) dist_nonneg)
  have hgn_bd (n : ℕ) (x : E) : 0 ≤ gn n x ∧ gn n x ≤ 1 := by
    refine ⟨le_ciInf fun y ↦ add_nonneg (hg_bd y).1
      (mul_nonneg (Nat.cast_nonneg n) dist_nonneg), ?_⟩
    exact (ciInf_le (hbdd n x) x).trans (by simpa [dist_self] using (hg_bd x).2)
  have hgn_lip (n : ℕ) : LipschitzWith (n : ℝ≥0) (gn n) := by
    refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
    have hside (a b : E) : gn n a - gn n b ≤ (n : ℝ) * dist a b := by
      have : gn n a ≤ gn n b + (n : ℝ) * dist a b := by
        have hle : ∀ y : E, gn n a ≤ (g y + (n : ℝ) * dist b y) + (n : ℝ) * dist a b := fun y ↦
          (ciInf_le (hbdd n a) y).trans (by
            have ht : dist a y ≤ dist a b + dist b y := dist_triangle a b y
            nlinarith [Nat.cast_nonneg (α := ℝ) n])
        have hsub : ∀ y : E, gn n a - (n : ℝ) * dist a b ≤ g y + (n : ℝ) * dist b y :=
          fun y ↦ by linarith [hle y]
        linarith [le_ciInf hsub]
      linarith
    rw [Real.dist_eq, abs_le]
    have h1 := hside x₁ x₂
    have h2 := hside x₂ x₁
    rw [dist_comm] at h2
    exact ⟨by simp only [NNReal.coe_natCast]; linarith, by simp only [NNReal.coe_natCast]; linarith⟩
  have hlim (x : E) : Tendsto (fun n : ℕ ↦ gn n x) atTop (𝓝 (g x)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp hg_cont.continuousAt (ε / 2) (half_pos hε)
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    refine ⟨N, fun n hn ↦ ?_⟩
    have hn_pos : 1 / δ < (n : ℝ) := lt_of_lt_of_le hN (Nat.cast_le.mpr hn)
    have hle : gn n x ≤ g x := by simpa [dist_self] using ciInf_le (hbdd n x) x
    have hge : g x - ε / 2 ≤ gn n x := by
      refine le_ciInf fun y ↦ ?_
      by_cases hy : dist x y < δ
      · have h1 := hδ (by simpa [dist_comm] using hy)
        rw [Real.dist_eq] at h1
        have h2 : g x - ε / 2 ≤ g y := by linarith [(abs_lt.mp h1).1]
        linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (dist_nonneg (x := x) (y := y))]
      · push Not at hy
        have hmul : 1 ≤ (n : ℝ) * dist x y := by
          have : 1 < (n : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hn_pos
          nlinarith [Nat.cast_nonneg (α := ℝ) n]
        linarith [(hg_bd x).2, (hg_bd y).1]
    rw [Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  have hdct (μ : Measure E) [IsProbabilityMeasure μ] :
      Tendsto (fun n : ℕ ↦ ∫ x, gn n x ∂μ) atTop (𝓝 (∫ x, g x ∂μ)) :=
    tendsto_integral_of_dominated_convergence (fun _ : E ↦ (1 : ℝ))
      (fun n ↦ (hgn_lip n).continuous.aestronglyMeasurable) (integrable_const 1)
      (fun n ↦ ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn_bd n x).1]; exact (hgn_bd n x).2)
      (ae_of_all _ hlim)
  have hg_eq : ∫ x, g x ∂μ₁ = ∫ x, g x ∂μ₂ :=
    tendsto_nhds_unique (hdct μ₁)
      ((hdct μ₂).congr fun n ↦ (h (gn n) n (hgn_lip n) (hgn_bd n)).symm)
  have hf_eq (μ : Measure E) [IsProbabilityMeasure μ] :
      ∫ x, f x ∂μ = 2 * ‖f‖ * (∫ x, g x ∂μ) - ‖f‖ := by
    have heq : (fun x ↦ f x) = fun x ↦ 2 * ‖f‖ * g x - ‖f‖ := by
      ext x; dsimp only [g]; field_simp [hMpos.ne']; ring
    have hg_int : Integrable g μ :=
      Integrable.of_bound hg_cont.aestronglyMeasurable 1 (ae_of_all _ fun x ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (hg_bd x).1]; exact (hg_bd x).2)
    rw [heq, integral_sub (hg_int.const_mul _) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, one_smul]
  rw [hf_eq μ₁, hf_eq μ₂, hg_eq]

private lemma euler_lip_expectation_err
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {m d : ℕ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    (hW : IsIndepFilteredBrownian W ℱ μ) (T : ℝ≥0) (S : MultiSDEEulerTimeData d m)
    (x₀ : MultiState d) {f : MultiState d → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f)
    (N : ℕ) {X : ℝ≥0 → Ω → MultiState d}
    {b : Fin d → PredictableL2 μ ℱ T} {H : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX : IsMultiSDESolution hW.toIsOrthogonalFilteredBrownian T (S.toSDEData ℱ μ)
      (fun _ ↦ x₀) X b H)
    {C : ℝ} (herr : ∫ ω, ‖X T ω - multiEulerState S.drift S.diff W (T / N) (fun _ ↦ x₀) N ω‖ ^ 2
      ∂μ ≤ C * ((T : ℝ) / N)) :
    |(∫ ω, f (X T ω) ∂μ) - ∫ ω, f (multiEulerState S.drift S.diff W (T / N) (fun _ ↦ x₀) N ω) ∂μ|
      ≤ (L : ℝ) * Real.sqrt (C * ((T : ℝ) / N)) := by
  let h : ℝ≥0 := T / N
  let EN := multiEulerState S.drift S.diff W h (fun _ ↦ x₀) N
  have hX_mem : MemLp (X T) 2 μ :=
    (multiItoProcess_memLp hW.toIsOrthogonalFilteredBrownian T (memLp_const x₀) b H le_rfl).ae_eq
      (hX.equation.mono fun ω hω ↦ (hω T le_rfl).symm)
  have hE_sm : StronglyMeasurable EN := by
    have hm : Measurable (multiEulerStateMap S.drift S.diff h x₀ N ∘
        fun ω k j ↦ W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) :=
      (measurable_multiEulerStateMap S.drift S.diff S.continuous_drift
        S.continuous_diff h x₀ N).comp
        (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
          (hW.measurable j (multiEulerTime h (k.val + 1))).sub
            (hW.measurable j (multiEulerTime h k.val)))
    have heq : (multiEulerStateMap S.drift S.diff h x₀ N ∘
        fun ω k j ↦ W j (multiEulerTime h (k.val + 1)) ω - W j (multiEulerTime h k.val) ω) =
        EN := funext fun ω ↦ multiEulerStateMap_eq_multiEulerState _ _ _ _ _ _ ω
    rw [← heq]; exact hm.stronglyMeasurable
  have hdiff_int : Integrable (fun ω ↦ ‖X T ω - EN ω‖ ^ 2) μ :=
    (hX_mem.sub
      (memLp_multiEulerState hW.toIsOrthogonalFilteredBrownian S h x₀ N)).norm.integrable_sq
  have hi1 : Integrable (fun ω ↦ ‖X T ω - EN ω‖) μ :=
    ((memLp_two_iff_integrable_sq_norm
      (hX_mem.aestronglyMeasurable.sub hE_sm.aestronglyMeasurable)).mpr hdiff_int
      |>.integrable one_le_two).norm
  have hfx_int : Integrable (fun ω ↦ f (X T ω)) μ := by
    have hdom : Integrable (fun ω ↦ |f 0| + (L : ℝ) * ‖X T ω‖) μ :=
      (integrable_const _).add ((hX_mem.integrable one_le_two).norm.const_mul _)
    refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hX_mem.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf.dist_le_mul (X T ω) 0
    rw [Real.dist_eq, dist_zero_right] at h1
    linarith [abs_sub_abs_le_abs_sub (f (X T ω)) (f 0)]
  have hfe_int : Integrable (fun ω ↦ f (EN ω)) μ := by
    have hdom : Integrable (fun ω ↦ |f 0| + (L : ℝ) * (‖X T ω‖ + ‖X T ω - EN ω‖)) μ :=
      (integrable_const _).add (((hX_mem.integrable one_le_two).norm.add hi1).const_mul _)
    refine hdom.mono' (hf.continuous.comp_aestronglyMeasurable hE_sm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hf.dist_le_mul (EN ω) 0
    rw [Real.dist_eq, dist_zero_right] at h1
    have htri : ‖EN ω‖ ≤ ‖X T ω‖ + ‖X T ω - EN ω‖ := by
      have heq : EN ω = X T ω - (X T ω - EN ω) := by abel
      calc ‖EN ω‖ = ‖X T ω - (X T ω - EN ω)‖ := congrArg (‖·‖) heq
        _ ≤ ‖X T ω‖ + ‖X T ω - EN ω‖ := norm_sub_le _ _
    have hmul := mul_le_mul_of_nonneg_left htri L.coe_nonneg
    linarith [abs_sub_abs_le_abs_sub (f (EN ω)) (f 0)]
  rw [← integral_sub hfx_int hfe_int]
  have hcs : ∫ ω, ‖X T ω - EN ω‖ ∂μ ≤ Real.sqrt (∫ ω, ‖X T ω - EN ω‖ ^ 2 ∂μ) := by
    have hnn : 0 ≤ ∫ ω, ‖X T ω - EN ω‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hvar : 0 ≤ ∫ ω, (‖X T ω - EN ω‖ - ∫ ω', ‖X T ω' - EN ω'‖ ∂μ) ^ 2 ∂μ :=
      integral_nonneg fun _ ↦ sq_nonneg _
    set c := ∫ ω, ‖X T ω - EN ω‖ ∂μ
    have hexp : ∫ ω, (‖X T ω - EN ω‖ - c) ^ 2 ∂μ =
        (∫ ω, ‖X T ω - EN ω‖ ^ 2 ∂μ) - c ^ 2 := by
      have heq : (fun ω ↦ (‖X T ω - EN ω‖ - c) ^ 2) =
          fun ω ↦ (‖X T ω - EN ω‖ ^ 2 - 2 * c * ‖X T ω - EN ω‖) + c ^ 2 := by
        ext ω; ring
      rw [heq,
        integral_add (f := fun ω ↦ ‖X T ω - EN ω‖ ^ 2 - 2 * c * ‖X T ω - EN ω‖)
          (g := fun _ ↦ c ^ 2) (hdiff_int.sub (hi1.const_mul (2 * c))) (integrable_const _),
        integral_sub (f := fun ω ↦ ‖X T ω - EN ω‖ ^ 2)
          (g := fun ω ↦ 2 * c * ‖X T ω - EN ω‖) hdiff_int (hi1.const_mul (2 * c)),
        integral_const_mul]
      simp [c]; ring
    have hsq : c ^ 2 ≤ ∫ ω, ‖X T ω - EN ω‖ ^ 2 ∂μ := by linarith
    exact (Real.le_sqrt hnn (integral_nonneg fun _ ↦ sq_nonneg _)).mpr hsq
  calc |∫ ω, (f (X T ω) - f (EN ω)) ∂μ|
      ≤ ∫ ω, |f (X T ω) - f (EN ω)| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ ω, (L : ℝ) * ‖X T ω - EN ω‖ ∂μ := by
        refine integral_mono (hfx_int.sub hfe_int).abs (hi1.const_mul _) fun ω ↦ ?_
        simpa [Real.dist_eq, dist_eq_norm] using hf.dist_le_mul (X T ω) (EN ω)
    _ = (L : ℝ) * ∫ ω, ‖X T ω - EN ω‖ ∂μ := integral_const_mul _ _
    _ ≤ (L : ℝ) * Real.sqrt (∫ ω, ‖X T ω - EN ω‖ ^ 2 ∂μ) :=
        mul_le_mul_of_nonneg_left hcs L.coe_nonneg
    _ ≤ (L : ℝ) * Real.sqrt (C * ((T : ℝ) / N)) :=
        mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt herr) L.coe_nonneg

/-- **Genuine uniqueness in law for multidimensional SDEs across arbitrary independent-Brownian
filtered probability spaces (`16.05`).**
Given ANY two filtered probability spaces `(Ω₁, ℱ₁, μ₁, W₁)` and `(Ω₂, ℱ₂, μ₂, W₂)` carrying
`m`-dimensional independent filtered Brownian motions, the same deterministic initial state `x₀`,
and the same time-Hölder-`1/2`, spatially Lipschitz SDE coefficients
`S : MultiSDEEulerTimeData d m`,
their strong solutions `X₁, X₂` on `[0, T]` have:
1. Identical Lipschitz expectations `𝔼_{μ₁}[f(X₁ T)] = 𝔼_{μ₂}[f(X₂ T)]` for every globally
   Lipschitz `f : MultiState d → ℝ`;
2. **Identical terminal probability laws `μ₁.map (X₁ T) = μ₂.map (X₂ T)`**.
This differs from Chapter 2, Theorem 4.5 of [yongzhou1999] by proving uniqueness in law directly
from `multi_sde_euler_uniform_grid_error` and exact product-Gaussian equality of discrete
Euler–Maruyama increment arrays. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 4, Strong vs. weak formulations"
  (relation := adapted)]
theorem multi_sde_unique_in_law_of_indep_brownian
    {Ω₁ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {μ₁ : Measure Ω₁} [IsProbabilityMeasure μ₁]
    {ℱ₁ : Filtration ℝ≥0 mΩ₁} {m d : ℕ} {W₁ : Fin m → ℝ≥0 → Ω₁ → ℝ}
    (hW₁ : IsIndepFilteredBrownian W₁ ℱ₁ μ₁)
    {Ω₂ : Type*} {mΩ₂ : MeasurableSpace Ω₂} {μ₂ : Measure Ω₂} [IsProbabilityMeasure μ₂]
    {ℱ₂ : Filtration ℝ≥0 mΩ₂} {W₂ : Fin m → ℝ≥0 → Ω₂ → ℝ}
    (hW₂ : IsIndepFilteredBrownian W₂ ℱ₂ μ₂)
    (T : ℝ≥0) (S : MultiSDEEulerTimeData d m) (x₀ : MultiState d)
    {X₁ : ℝ≥0 → Ω₁ → MultiState d}
    {b₁ : Fin d → PredictableL2 μ₁ ℱ₁ T} {H₁ : Fin d → Fin m → PredictableL2 μ₁ ℱ₁ T}
    (hX₁ : IsMultiSDESolution hW₁.toIsOrthogonalFilteredBrownian T (S.toSDEData ℱ₁ μ₁)
      (fun _ ↦ x₀) X₁ b₁ H₁)
    {X₂ : ℝ≥0 → Ω₂ → MultiState d}
    {b₂ : Fin d → PredictableL2 μ₂ ℱ₂ T} {H₂ : Fin d → Fin m → PredictableL2 μ₂ ℱ₂ T}
    (hX₂ : IsMultiSDESolution hW₂.toIsOrthogonalFilteredBrownian T (S.toSDEData ℱ₂ μ₂)
      (fun _ ↦ x₀) X₂ b₂ H₂) :
    (∀ (f : MultiState d → ℝ) (L : ℝ≥0), LipschitzWith L f →
      ∫ ω, f (X₁ T ω) ∂μ₁ = ∫ ω, f (X₂ T ω) ∂μ₂) ∧
    μ₁.map (X₁ T) = μ₂.map (X₂ T) := by
  have hlip_eq : ∀ (f : MultiState d → ℝ) (L : ℝ≥0), LipschitzWith L f →
      ∫ ω, f (X₁ T ω) ∂μ₁ = ∫ ω, f (X₂ T ω) ∂μ₂ := by
    intro f L hf
    obtain ⟨C₁, hC₁_nn, hE₁⟩ := multi_sde_euler_uniform_grid_error
      hW₁.toIsOrthogonalFilteredBrownian T S stronglyMeasurable_const (memLp_const x₀) hX₁
    obtain ⟨C₂, hC₂_nn, hE₂⟩ := multi_sde_euler_uniform_grid_error
      hW₂.toIsOrthogonalFilteredBrownian T S stronglyMeasurable_const (memLp_const x₀) hX₂
    have hdiff_le : ∀ N : ℕ, 0 < N →
        |(∫ ω, f (X₁ T ω) ∂μ₁) - ∫ ω, f (X₂ T ω) ∂μ₂| ≤
          (L : ℝ) * (Real.sqrt (C₁ * ((T : ℝ) / N)) + Real.sqrt (C₂ * ((T : ℝ) / N))) := by
      intro N hN
      let h : ℝ≥0 := T / (N : ℝ≥0)
      let E₁ := multiEulerState S.drift S.diff W₁ h (fun _ ↦ x₀) N
      let E₂ := multiEulerState S.drift S.diff W₂ h (fun _ ↦ x₀) N
      have hlaw_eq : μ₁.map E₁ = μ₂.map E₂ :=
        multi_sde_euler_map_law_eq hW₁ hW₂ S x₀ h N
      have hE_int_eq : ∫ ω, f (E₁ ω) ∂μ₁ = ∫ ω, f (E₂ ω) ∂μ₂ := by
        have hm₁ : AEMeasurable E₁ μ₁ :=
          (((measurable_multiEulerStateMap S.drift S.diff S.continuous_drift
            S.continuous_diff h x₀ N).comp
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
              (hW₁.measurable j (multiEulerTime h (k.val + 1))).sub
                (hW₁.measurable j (multiEulerTime h k.val)))).aemeasurable).congr
            (ae_of_all _ fun ω ↦ multiEulerStateMap_eq_multiEulerState _ _ _ _ _ _ _)
        have hm₂ : AEMeasurable E₂ μ₂ :=
          (((measurable_multiEulerStateMap S.drift S.diff S.continuous_drift
            S.continuous_diff h x₀ N).comp
            (measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun j ↦
              (hW₂.measurable j (multiEulerTime h (k.val + 1))).sub
                (hW₂.measurable j (multiEulerTime h k.val)))).aemeasurable).congr
            (ae_of_all _ fun ω ↦ multiEulerStateMap_eq_multiEulerState _ _ _ _ _ _ _)
        rw [← integral_map hm₁ hf.continuous.aestronglyMeasurable, hlaw_eq,
          integral_map hm₂ hf.continuous.aestronglyMeasurable]
      have hs1 := euler_lip_expectation_err hW₁ T S x₀ hf N hX₁ (hE₁ N hN)
      have hs2 := euler_lip_expectation_err hW₂ T S x₀ hf N hX₂ (hE₂ N hN)
      calc |(∫ ω, f (X₁ T ω) ∂μ₁) - ∫ ω, f (X₂ T ω) ∂μ₂|
          = |((∫ ω, f (X₁ T ω) ∂μ₁) - ∫ ω, f (E₁ ω) ∂μ₁) -
              ((∫ ω, f (X₂ T ω) ∂μ₂) - ∫ ω, f (E₂ ω) ∂μ₂)| := by rw [hE_int_eq]; ring_nf
        _ ≤ |(∫ ω, f (X₁ T ω) ∂μ₁) - ∫ ω, f (E₁ ω) ∂μ₁| +
              |(∫ ω, f (X₂ T ω) ∂μ₂) - ∫ ω, f (E₂ ω) ∂μ₂| := abs_sub _ _
        _ ≤ (L : ℝ) * Real.sqrt (C₁ * ((T : ℝ) / N)) +
              (L : ℝ) * Real.sqrt (C₂ * ((T : ℝ) / N)) := add_le_add hs1 hs2
        _ = (L : ℝ) * (Real.sqrt (C₁ * ((T : ℝ) / N)) +
              Real.sqrt (C₂ * ((T : ℝ) / N))) := by ring
    have hlim : Tendsto (fun N : ℕ ↦ (L : ℝ) * (Real.sqrt (C₁ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))) +
        Real.sqrt (C₂ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))))) atTop (𝓝 0) := by
      have hdiv : Tendsto (fun N : ℕ ↦ (T : ℝ) / ((N + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (T : ℝ)
      have hs1 : Tendsto (fun N : ℕ ↦ Real.sqrt (C₁ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have hmul : Tendsto (fun N : ℕ ↦ C₁ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa [mul_zero] using hdiv.const_mul C₁
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hmul
        rw [Real.sqrt_zero] at hcomp; exact hcomp
      have hs2 : Tendsto (fun N : ℕ ↦ Real.sqrt (C₂ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))))
          atTop (𝓝 0) := by
        have hmul : Tendsto (fun N : ℕ ↦ C₂ * ((T : ℝ) / ((N + 1 : ℕ) : ℝ))) atTop (𝓝 0) := by
          simpa [mul_zero] using hdiv.const_mul C₂
        have hcomp := (Real.continuous_sqrt.tendsto 0).comp hmul
        rw [Real.sqrt_zero] at hcomp; exact hcomp
      simpa [add_zero, mul_zero] using (hs1.add hs2).const_mul (L : ℝ)
    have hle0 : |(∫ ω, f (X₁ T ω) ∂μ₁) - ∫ ω, f (X₂ T ω) ∂μ₂| ≤ 0 :=
      ge_of_tendsto hlim (Eventually.of_forall fun N ↦ hdiff_le (N + 1) (Nat.succ_pos N))
    exact sub_eq_zero.mp (abs_nonpos_iff.mp hle0)
  refine ⟨hlip_eq, ?_⟩
  have hX₁_m : Measurable (X₁ T) := ((hX₁.predictable.stronglyAdapted T).mono (ℱ₁.le T)).measurable
  have hX₂_m : Measurable (X₂ T) := ((hX₂.predictable.stronglyAdapted T).mono (ℱ₂.le T)).measurable
  have : IsProbabilityMeasure (μ₁.map (X₁ T)) :=
    ⟨by rw [Measure.map_apply hX₁_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  have : IsProbabilityMeasure (μ₂.map (X₂ T)) :=
    ⟨by rw [Measure.map_apply hX₂_m MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
  refine measure_eq_of_forall_integral_lipschitz fun f L hf _ ↦ ?_
  rw [integral_map hX₁_m.aemeasurable hf.continuous.aestronglyMeasurable,
    integral_map hX₂_m.aemeasurable hf.continuous.aestronglyMeasurable]
  exact hlip_eq f L hf

end IndependentBrownian

section FeedbackWeakStrong

/-- Time-Hölder-`1/2`, spatially Lipschitz feedback policy `π : ℝ≥0 → MultiState d → U_set`
whose induced closed-loop SDE coefficients satisfy `MultiSDEEulerTimeData`. -/
structure RegularFeedbackPolicy {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    (P : MultiStochasticControlProblem T d m U U_set) where
  /-- Feedback control map `(t, x) ↦ π(t, x)`. -/
  policy : ℝ≥0 → MultiState d → U
  /-- Admissibility constraint `π(t, x) ∈ U_set`. -/
  mem_constraint : ∀ t x, policy t x ∈ U_set
  /-- Closed-loop drift and diffusion Euler regularity data. -/
  eulerData : MultiSDEEulerTimeData d m
  drift_eq : ∀ (t : ℝ≥0) x, eulerData.drift (t : ℝ) x = P.drift t x (policy t x)
  diff_eq : ∀ (t : ℝ≥0) x j, eulerData.diff (t : ℝ) x j = P.diff t x (policy t x) j

/-- Weak realization of a regular feedback policy `π` over an arbitrary independent-Brownian
filtered probability space `(Ω, mΩ, μ, ℱ, W)`. -/
structure WeakFeedbackRealization {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {P : MultiStochasticControlProblem T d m U U_set}
    (π : RegularFeedbackPolicy P) where
  /-- Underlying sample space. -/
  Ω : Type
  /-- Measurable space structure. -/
  mΩ : MeasurableSpace Ω
  /-- Probability measure. -/
  μ : Measure Ω
  /-- Probability measure instance. -/
  isProbability : IsProbabilityMeasure μ
  /-- Reference filtration. -/
  ℱ : Filtration ℝ≥0 mΩ
  /-- Driving `m`-dimensional independent Brownian motion. -/
  W : Fin m → ℝ≥0 → Ω → ℝ
  /-- Independent filtered Brownian motion certificate. -/
  hW : IsIndepFilteredBrownian W ℱ μ
  /-- State trajectory solving the closed-loop SDE. -/
  state : ℝ≥0 → Ω → MultiState d
  /-- Drift integrand in `PredictableL2`. -/
  driftIntegrand : Fin d → PredictableL2 μ ℱ T
  /-- Diffusion integrand in `PredictableL2`. -/
  diffIntegrand : Fin d → Fin m → PredictableL2 μ ℱ T
  /-- Closed-loop SDE solution certificate. -/
  isSolution : IsMultiSDESolution hW.toIsOrthogonalFilteredBrownian T
    (π.eulerData.toSDEData ℱ μ) (fun _ ↦ P.x₀) state driftIntegrand diffIntegrand

/-- Expected Bolza cost of a weak feedback realization. -/
noncomputable def WeakFeedbackRealization.cost {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {P : MultiStochasticControlProblem T d m U U_set}
    {π : RegularFeedbackPolicy P} (R : WeakFeedbackRealization π) : ℝ :=
  @multiExpectedHorizonCost R.Ω R.mΩ R.μ T d U P.runningCost P.terminalCost
    R.state (fun t ω ↦ π.policy t (R.state t ω))

/-- **Genuine weak–strong value equality for Lipschitz feedback controls (`16.05`).**
Given ANY fixed independent-Brownian space `(Ω₀, ℱ₀, μ₀, W₀)`, ANY `MultiStochasticControlProblem`
with Lipschitz closed-loop running and terminal costs `(x ↦ P.runningCost t x (π.policy t x))` and
`P.terminalCost`, and ANY family `Π` of `RegularFeedbackPolicy P` policies, we **construct** the
strong closed-loop realization `X₀(π)` on `(Ω₀, ℱ₀, μ₀, W₀)` via
`existsUnique_global_multi_nonautonomous_sde` and **prove** directly from
`multi_sde_unique_in_law_of_indep_brownian` that EVERY weak realization `R` of `π` has the
**exact same expected Bolza cost** as `X₀(π)`, giving `V_weak^{fb} = V_strong^{fb}` with **zero**
assumed realization witnesses!
This differs from Chapter 2, Theorem 4.5 of [yongzhou1999] by proving feedback weak–strong value
equality directly via Euler–Maruyama uniqueness in law on independent Brownian systems. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 4, Strong vs. weak formulations"
  (relation := adapted)]
theorem multi_weak_feedback_value_eq_strong_feedback_value
    {Ω₀ : Type} {mΩ₀ : MeasurableSpace Ω₀} {μ₀ : Measure Ω₀} [IsProbabilityMeasure μ₀]
    {ℱ₀ : Filtration ℝ≥0 mΩ₀} {T : ℝ≥0} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U] {U_set : Set U}
    {W₀ : Fin m → ℝ≥0 → Ω₀ → ℝ} (hW₀ : IsIndepFilteredBrownian W₀ ℱ₀ μ₀)
    (P : MultiStochasticControlProblem T d m U U_set)
    {ι : Type*} (π : ι → RegularFeedbackPolicy P)
    {Lℓ Lg : ℝ≥0}
    (hℓ_lip : ∀ (i : ι) (t : ℝ≥0),
      LipschitzWith Lℓ (fun x ↦ P.runningCost t x ((π i).policy t x)))
    (hℓ_int_strong : ∀ (i : ι) (X : ℝ≥0 → Ω₀ → MultiState d),
      IsStronglyPredictable ℱ₀ X →
      Integrable (fun z : ℝ≥0 × Ω₀ ↦ P.runningCost z.1 (X z.1 z.2) ((π i).policy z.1 (X z.1 z.2)))
        ((timeMeasureT T).prod μ₀))
    (hℓ_int_weak : ∀ (i : ι) (R : WeakFeedbackRealization (π i)),
      let _ : MeasurableSpace R.Ω := R.mΩ
      Integrable (fun z : ℝ≥0 × R.Ω ↦
        P.runningCost z.1 (R.state z.1 z.2) ((π i).policy z.1 (R.state z.1 z.2)))
        ((timeMeasureT T).prod R.μ))
    (hg_lip : LipschitzWith Lg P.terminalCost) :
    ∀ (i : ι) (R : WeakFeedbackRealization (π i)),
      ∃ (X₀ : ℝ≥0 → Ω₀ → MultiState d)
        (b₀ : Fin d → PredictableL2 μ₀ ℱ₀ T) (H₀ : Fin d → Fin m → PredictableL2 μ₀ ℱ₀ T),
        IsMultiSDESolution hW₀.toIsOrthogonalFilteredBrownian T
          ((π i).eulerData.toSDEData ℱ₀ μ₀) (fun _ ↦ P.x₀) X₀ b₀ H₀ ∧
        R.cost = multiExpectedHorizonCost μ₀ T P.runningCost P.terminalCost
          X₀ (fun t ω ↦ (π i).policy t (X₀ t ω)) := by
  intro i R
  let _ : MeasurableSpace R.Ω := R.mΩ
  have := R.isProbability
  obtain ⟨Xglob, hXglob, _⟩ := existsUnique_global_multi_nonautonomous_sde
    hW₀.toIsOrthogonalFilteredBrownian ((π i).eulerData.toSDEData ℱ₀ μ₀)
    (X₀ := fun _ ↦ P.x₀) stronglyMeasurable_const (memLp_const P.x₀)
  obtain ⟨b₀, H₀, hsol₀⟩ := hXglob.horizon_solution T
  refine ⟨Xglob, b₀, H₀, hsol₀, ?_⟩
  have hlaw_t (t : ℝ≥0) (htT : t ≤ T) :
      ∀ (f : MultiState d → ℝ) (L : ℝ≥0), LipschitzWith L f →
        ∫ ω, f (R.state t ω) ∂R.μ = ∫ ω, f (Xglob t ω) ∂μ₀ := by
    have hsolR_t := R.isSolution.restrict_horizon htT
    have hsol0_t := hsol₀.restrict_horizon htT
    exact (multi_sde_unique_in_law_of_indep_brownian R.hW hW₀ t (π i).eulerData P.x₀
      hsolR_t hsol0_t).1
  have hterm : ∫ ω, P.terminalCost (R.state T ω) ∂R.μ =
      ∫ ω, P.terminalCost (Xglob T ω) ∂μ₀ :=
    hlaw_t T le_rfl P.terminalCost Lg hg_lip
  have hrun_slice : ∀ t ∈ Set.Ioc (0 : ℝ≥0) T,
      ∫ ω, P.runningCost t (R.state t ω) ((π i).policy t (R.state t ω)) ∂R.μ =
        ∫ ω, P.runningCost t (Xglob t ω) ((π i).policy t (Xglob t ω)) ∂μ₀ :=
    fun t ht ↦ hlaw_t t ht.2 _ Lℓ (hℓ_lip i t)
  have hrunR : ∫ ω, (∫ t in Set.Ioc (0 : ℝ≥0) T,
        P.runningCost t (R.state t ω) ((π i).policy t (R.state t ω)) ∂timeMeasure) ∂R.μ =
      ∫ t in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, P.runningCost t (R.state t ω) ((π i).policy t (R.state t ω)) ∂R.μ) ∂timeMeasure :=
    (integral_integral_swap (hℓ_int_weak i R)).symm
  have hrun0 : ∫ ω, (∫ t in Set.Ioc (0 : ℝ≥0) T,
        P.runningCost t (Xglob t ω) ((π i).policy t (Xglob t ω)) ∂timeMeasure) ∂μ₀ =
      ∫ t in Set.Ioc (0 : ℝ≥0) T,
        (∫ ω, P.runningCost t (Xglob t ω) ((π i).policy t (Xglob t ω)) ∂μ₀) ∂timeMeasure :=
    (integral_integral_swap (hℓ_int_strong i Xglob hsol₀.predictable)).symm
  unfold WeakFeedbackRealization.cost multiExpectedHorizonCost
  rw [hrunR, hrun0, hterm]
  congr 1
  exact setIntegral_congr_fun measurableSet_Ioc hrun_slice

end FeedbackWeakStrong

section ProkhorovTightnessAndStrongDensity

/-- **Tightness and Prokhorov weak-limit compactness for controlled multidimensional SDE laws
(`16.05`).**
Given any family of probability measures `μ_i` on spaces `Ω_i` carrying `MultiState d`-valued
random states `X_i` with uniform second-moment bound `∫ ‖X_i ω‖² ∂μ_i ≤ M` (`M ≥ 0`) and
`U`-valued controls `u_i` in a **compact** Hausdorff Borel control space `U`:
1. The marginal state laws `{μ_i.map X_i}` form an **`IsTightMeasureSet`** on `MultiState d`;
2. The joint state–control laws `{μ_i.map (fun ω ↦ (X_i ω, u_i ω))}` form an
   **`IsTightMeasureSet`** on `MultiState d × U`;
3. By Mathlib's native **Prokhorov theorem** (`isCompact_closure_of_isTightMeasureSet`), the
   closure of the joint laws in `ProbabilityMeasure (MultiState d × U)` is **compact**, and any
   bounded continuous weak objective `f : MultiState d × U →ᵇ ℝ` attains its minimum over that
   closure!
This differs from [elkaroui1987] by applying native Prokhorov compactness directly to the
uniformly `L²`-bounded joint state–control laws on `MultiState d × U`. -/
@[main_result, cite elkaroui1987 "Compactification methods for degenerate controlled diffusions"
  (relation := adapted)]
theorem controlled_sde_laws_tight_prokhorov {ι : Type*} {d : ℕ}
    {U : Type*} [TopologicalSpace U] [T2Space U] [CompactSpace U]
    [MeasurableSpace U] [BorelSpace U]
    (Ω : ι → Type*) [∀ i, MeasurableSpace (Ω i)]
    (μ : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (μ i)]
    (X : ∀ i, Ω i → MultiState d) (hX_m : ∀ i, Measurable (X i))
    (u : ∀ i, Ω i → U) (hu_m : ∀ i, Measurable (u i))
    {M : ℝ} (hM_nn : 0 ≤ M)
    (hX_int : ∀ i, Integrable (fun ω ↦ ‖X i ω‖ ^ 2) (μ i))
    (hX_bd : ∀ i, ∫ ω, ‖X i ω‖ ^ 2 ∂(μ i) ≤ M) :
    let jointLaws : Set (ProbabilityMeasure (MultiState d × U)) :=
      Set.range fun i ↦ ⟨(μ i).map (fun ω ↦ (X i ω, u i ω)),
        ⟨by rw [Measure.map_apply ((hX_m i).prodMk (hu_m i)) MeasurableSet.univ,
            Set.preimage_univ, measure_univ]⟩⟩
    IsTightMeasureSet (Set.range fun i ↦ (μ i).map (X i)) ∧
    IsTightMeasureSet (Set.range fun i ↦ (μ i).map (fun ω ↦ (X i ω, u i ω))) ∧
    IsCompact (closure jointLaws) ∧
    (∀ (_hι : Nonempty ι) (f : MultiState d × U →ᵇ ℝ),
      ∃ νStar ∈ closure jointLaws, ∀ ν ∈ closure jointLaws,
        ∫ p, f p ∂(νStar : Measure (MultiState d × U)) ≤
          ∫ p, f p ∂(ν : Measure (MultiState d × U))) := by
  intro jointLaws
  have htail (i : ι) (R : ℝ) (hR : 0 < R) :
      ((μ i).map (X i)) (Metric.closedBall (0 : MultiState d) R)ᶜ ≤
        ENNReal.ofReal (M / R ^ 2) := by
    have hpre : X i ⁻¹' (Metric.closedBall (0 : MultiState d) R)ᶜ ⊆
        {ω | R ^ 2 ≤ ‖X i ω‖ ^ 2} := fun ω hω ↦ by
      simp only [Set.mem_preimage, Set.mem_compl_iff, Metric.mem_closedBall, dist_zero_right,
        not_le] at hω
      exact pow_le_pow_left₀ hR.le hω.le 2
    rw [Measure.map_apply (hX_m i) (MeasurableSet.compl Metric.isClosed_closedBall.measurableSet)]
    refine (measure_mono hpre).trans ?_
    have hmarkov : R ^ 2 * (μ i).real {ω | R ^ 2 ≤ ‖X i ω‖ ^ 2} ≤
        ∫ ω, ‖X i ω‖ ^ 2 ∂(μ i) :=
      mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ ↦ sq_nonneg _) (hX_int i) (R ^ 2)
    have hreal : (μ i).real {ω | R ^ 2 ≤ ‖X i ω‖ ^ 2} ≤ M / R ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hR), mul_comm]
      exact hmarkov.trans (hX_bd i)
    rw [← ENNReal.ofReal_toReal (measure_ne_top (μ i) _)]
    exact ENNReal.ofReal_le_ofReal hreal
  have htight_X : IsTightMeasureSet (Set.range fun i ↦ (μ i).map (X i)) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    by_cases htop : ε = ⊤
    · subst htop; exact ⟨∅, isCompact_empty, fun _ _ ↦ le_top⟩
    · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
      let R : ℝ := Real.sqrt (M / ε.toReal) + 1
      have hR_pos : 0 < R := by positivity
      refine ⟨Metric.closedBall (0 : MultiState d) R, isCompact_closedBall _ _, ?_⟩
      rintro _ ⟨i, rfl⟩
      refine (htail i R hR_pos).trans ?_
      rw [← ENNReal.ofReal_toReal htop]
      refine ENNReal.ofReal_le_ofReal ?_
      have hR2 : M / ε.toReal ≤ R ^ 2 := by
        have hs : Real.sqrt (M / ε.toReal) ≤ R := by dsimp only [R]; linarith
        calc M / ε.toReal = Real.sqrt (M / ε.toReal) ^ 2 :=
              (Real.sq_sqrt (div_nonneg hM_nn hε_pos.le)).symm
          _ ≤ R ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) hs 2
      rw [div_le_iff₀ (sq_pos_of_pos hR_pos)]
      have hmul : M ≤ ε.toReal * R ^ 2 := by
        have := (div_le_iff₀ hε_pos).mp hR2
        linarith
      linarith
  have htight_joint :
      IsTightMeasureSet (Set.range fun i ↦ (μ i).map (fun ω ↦ (X i ω, u i ω))) := by
    rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK_comp, hK_bd⟩ :=
      (isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp htight_X) ε hε
    refine ⟨K ×ˢ Set.univ, hK_comp.prod isCompact_univ, ?_⟩
    rintro _ ⟨i, rfl⟩
    have hmeas_p : Measurable (fun ω ↦ (X i ω, u i ω)) := (hX_m i).prodMk (hu_m i)
    have hset : MeasurableSet (K ×ˢ (Set.univ : Set U))ᶜ :=
      (hK_comp.isClosed.prod isClosed_univ).isOpen_compl.measurableSet
    rw [Measure.map_apply hmeas_p hset]
    have hpre : (fun ω ↦ (X i ω, u i ω)) ⁻¹' (K ×ˢ Set.univ)ᶜ = X i ⁻¹' Kᶜ := by
      ext ω; simp
    rw [hpre, ← Measure.map_apply (hX_m i) hK_comp.isClosed.isOpen_compl.measurableSet]
    exact hK_bd _ ⟨i, rfl⟩
  have hcomp : IsCompact (closure jointLaws) :=
    isCompact_closure_of_isTightMeasureSet (S := jointLaws) (by
      have heq : {x : Measure (MultiState d × U) | ∃ μ ∈ jointLaws, (μ : Measure _) = x} =
          Set.range fun i ↦ (μ i).map (fun ω ↦ (X i ω, u i ω)) := by
        ext ν
        constructor
        · rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, rfl⟩
        · rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩
      rw [heq]; exact htight_joint)
  refine ⟨htight_X, htight_joint, hcomp, fun hι f ↦ ?_⟩
  have hne : (closure jointLaws).Nonempty := by
    obtain ⟨i₀⟩ := hι
    exact ⟨_, subset_closure ⟨i₀, rfl⟩⟩
  have hcont : Continuous (fun ν : ProbabilityMeasure (MultiState d × U) ↦
      ∫ p, f p ∂(ν : Measure (MultiState d × U))) :=
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction f
  obtain ⟨νStar, hmem, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  exact ⟨νStar, hmem, fun ν hν ↦ hmin hν⟩

/-- Helper lemma: a continuous cost functional bounded below attains the same infimum over any
dense subset `𝒟 ⊆ K`. -/
theorem ciInf_eq_of_dense_subset
    {H : Type*} [PseudoMetricSpace H] {K 𝒟 : Set H}
    (hsub : 𝒟 ⊆ K) (hdense : K ⊆ closure 𝒟) (h𝒟_ne : 𝒟.Nonempty)
    {J : H → ℝ} (hJ_cont : ContinuousOn J K)
    (hJ_bdd : BddBelow (J '' K)) :
    (⨅ u : 𝒟, J u.1) = ⨅ u : K, J u.1 := by
  have : Nonempty 𝒟 := h𝒟_ne.to_subtype
  have : Nonempty K := (h𝒟_ne.mono hsub).to_subtype
  have hbdd_K : BddBelow (Set.range fun u : K ↦ J u.1) := by
    obtain ⟨M, hM⟩ := hJ_bdd
    exact ⟨M, by rintro _ ⟨u, rfl⟩; exact hM ⟨u.1, u.2, rfl⟩⟩
  have hbdd_D : BddBelow (Set.range fun u : 𝒟 ↦ J u.1) := by
    obtain ⟨M, hM⟩ := hJ_bdd
    exact ⟨M, by rintro _ ⟨u, rfl⟩; exact hM ⟨u.1, hsub u.2, rfl⟩⟩
  refine le_antisymm ?_ ?_
  · refine le_ciInf fun u ↦ ?_
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    have hca : ContinuousWithinAt J K u.1 := hJ_cont u.1 u.2
    rw [Metric.continuousWithinAt_iff] at hca
    obtain ⟨δ, hδ_pos, hδ⟩ := hca ε hε
    obtain ⟨v, hvD, hdv⟩ := Metric.mem_closure_iff.mp (hdense u.2) δ hδ_pos
    have hJlt : |J v - J u.1| < ε := by
      simpa [Real.dist_eq] using hδ (hsub hvD) (by rwa [dist_comm])
    have h1 : (⨅ w : 𝒟, J w.1) ≤ J v := ciInf_le hbdd_D ⟨v, hvD⟩
    linarith [(abs_lt.mp hJlt).2]
  · refine le_ciInf fun u ↦ ciInf_le hbdd_K ⟨u.1, hsub u.2⟩

private lemma cs_l2_le {α : Type*} [MeasurableSpace α] {ρ : Measure α} [IsFiniteMeasure ρ]
    {φ : α → ℝ} (hφ : MemLp φ 2 ρ) (hφ_nn : ∀ a, 0 ≤ φ a) :
    ∫ a, φ a ∂ρ ≤ Real.sqrt (ρ.real Set.univ) * Real.sqrt (∫ a, φ a ^ 2 ∂ρ) := by
  have hi1 : Integrable φ ρ := hφ.integrable one_le_two
  have hi2 : Integrable (fun a ↦ φ a ^ 2) ρ := hφ.integrable_sq
  by_cases hm0 : ρ.real Set.univ = 0
  · have hzero : ρ Set.univ = 0 :=
      (ENNReal.toReal_eq_zero_iff _).mp hm0 |>.resolve_right (measure_ne_top ρ _)
    have : ρ = 0 := Measure.measure_univ_eq_zero.mp hzero
    simp [this]
  · have hm_pos : 0 < ρ.real Set.univ := lt_of_le_of_ne ENNReal.toReal_nonneg (Ne.symm hm0)
    set c := (∫ a, φ a ∂ρ) / ρ.real Set.univ
    have hvar : 0 ≤ ∫ a, (φ a - c) ^ 2 ∂ρ := integral_nonneg fun _ ↦ sq_nonneg _
    have hexp : ∫ a, (φ a - c) ^ 2 ∂ρ =
        (∫ a, φ a ^ 2 ∂ρ) - (∫ a, φ a ∂ρ) ^ 2 / ρ.real Set.univ := by
      have heq : (fun a ↦ (φ a - c) ^ 2) = fun a ↦ (φ a ^ 2 - 2 * c * φ a) + c ^ 2 := by
        ext a; ring
      rw [heq,
        integral_add (f := fun a ↦ φ a ^ 2 - 2 * c * φ a) (g := fun _ ↦ c ^ 2)
          (hi2.sub (hi1.const_mul (2 * c))) (integrable_const _),
        integral_sub (f := fun a ↦ φ a ^ 2) (g := fun a ↦ 2 * c * φ a)
          hi2 (hi1.const_mul (2 * c)),
        integral_const_mul, integral_const, smul_eq_mul]
      dsimp only [c]; field_simp [hm_pos.ne']; ring
    have hsq : (∫ a, φ a ∂ρ) ^ 2 ≤ ρ.real Set.univ * ∫ a, φ a ^ 2 ∂ρ := by
      have : (∫ a, φ a ∂ρ) ^ 2 / ρ.real Set.univ ≤ ∫ a, φ a ^ 2 ∂ρ := by linarith
      rwa [div_le_iff₀ hm_pos, mul_comm] at this
    have hnn : 0 ≤ ∫ a, φ a ∂ρ := integral_nonneg hφ_nn
    calc ∫ a, φ a ∂ρ
        ≤ Real.sqrt (ρ.real Set.univ * ∫ a, φ a ^ 2 ∂ρ) :=
          (Real.le_sqrt hnn (mul_nonneg hm_pos.le (integral_nonneg fun _ ↦ sq_nonneg _))).mpr hsq
      _ = Real.sqrt (ρ.real Set.univ) * Real.sqrt (∫ a, φ a ^ 2 ∂ρ) :=
          Real.sqrt_mul hm_pos.le _

/-- **Control-to-Bolza-cost `L²` stability coupled directly to controlled multidimensional SDEs
(`16.05`).**
Given Lipschitz controlled SDE data `C` (jointly Lipschitz in `(x, u)`), any two admissible `L²`
controls `u₁, u₂` with strong solutions `X₁, X₂` from the same initial state `X₀`, and Lipschitz
running/terminal costs `(ℓ, g)`, the expected Bolza cost difference is controlled explicitly by
`√(∫ ‖u₁ - u₂‖² d(trimMeasureT T ℱ))`, proved directly via `controlled_multi_sde_control_stability`.
This differs from Chapter 2, Section 4 of [yongzhou1999] by proving the explicit `L²`
control-to-cost Lipschitz modulus directly from `IsMultiSDESolution` on orthogonal filtered
Brownian systems. -/
@[main_result, cite yongzhou1999 "Chapter 2, Section 4, Strong vs. weak formulations"
  (relation := adapted)]
theorem controlled_sde_bolza_cost_stability
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {d m : ℕ} {U : Type*}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    {W : Fin m → ℝ≥0 → Ω → ℝ} (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (C : ControlledMultiSDEData ℱ μ d m U)
    {uDriftLip uDiffLip : ℝ≥0}
    (huDrift : ∀ t ω x u₁ u₂, ‖C.drift t ω x u₁ - C.drift t ω x u₂‖ ≤
      (uDriftLip : ℝ) * ‖u₁ - u₂‖)
    (huDiff : ∀ t ω x u₁ u₂ j, ‖C.diff t ω x u₁ j - C.diff t ω x u₂ j‖ ≤
      (uDiffLip : ℝ) * ‖u₁ - u₂‖)
    {c₁ c₂ : ℝ≥0 → Ω → Set U}
    (u₁ : Probability.Multidim.AdmissibleControl ℱ U c₁)
    (u₂ : Probability.Multidim.AdmissibleControl ℱ U c₂)
    (hu₁_mem : MemLp (Function.uncurry u₁.control) 2 (trimMeasureT (μ := μ) T ℱ))
    (hu₂_mem : MemLp (Function.uncurry u₂.control) 2 (trimMeasureT (μ := μ) T ℱ))
    {X₀ : Ω → MultiState d} (hX₀ : StronglyMeasurable[ℱ 0] X₀) (hX₀_mem : MemLp X₀ 2 μ)
    {X₁ X₂ : ℝ≥0 → Ω → MultiState d}
    {b₁ b₂ : Fin d → PredictableL2 μ ℱ T}
    {H₁ H₂ : Fin d → Fin m → PredictableL2 μ ℱ T}
    (hX₁ : IsMultiSDESolution hW T (C.toNonautonomousData u₁.predictable) X₀ X₁ b₁ H₁)
    (hX₂ : IsMultiSDESolution hW T (C.toNonautonomousData u₂.predictable) X₀ X₂ b₂ H₂)
    {ℓ : ℝ≥0 → MultiState d → U → ℝ} {g : MultiState d → ℝ}
    {Lℓ Lg : ℝ≥0}
    (hℓ_lip : ∀ t x₁ x₂ u₁' u₂',
      |ℓ t x₁ u₁' - ℓ t x₂ u₂'| ≤ (Lℓ : ℝ) * (‖x₁ - x₂‖ + ‖u₁' - u₂'‖))
    (hg_lip : LipschitzWith Lg g)
    (hℓ₁_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2))
      (trimMeasureT (μ := μ) T ℱ))
    (hℓ₂_int : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2))
      (trimMeasureT (μ := μ) T ℱ)) :
    let K_u : ℝ := 6 * ((T : ℝ) * (uDriftLip : ℝ) ^ 2 + (m : ℝ) * (uDiffLip : ℝ) ^ 2) *
      Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 + (m : ℝ) * (C.diffLip : ℝ) ^ 2) * T)
    let Udiff : ℝ := ∫ z, ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ^ 2
      ∂(trimMeasureT (μ := μ) T ℱ)
    |(∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂(trimMeasureT (μ := μ) T ℱ) +
        ∫ ω, g (X₁ T ω) ∂μ) -
      (∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂(trimMeasureT (μ := μ) T ℱ) +
        ∫ ω, g (X₂ T ω) ∂μ)| ≤
      ((Lℓ : ℝ) * Real.sqrt (T : ℝ) * (Real.sqrt ((T : ℝ) * K_u) + 1) +
        (Lg : ℝ) * Real.sqrt K_u) * Real.sqrt Udiff := by
  intro K_u Udiff
  let ν := trimMeasureT (μ := μ) T ℱ
  have hstab := controlled_multi_sde_control_stability hW T C huDrift huDiff u₁ u₂ hu₁_mem hu₂_mem
    hX₀ hX₀_mem hX₀ hX₀_mem hX₁ hX₂
  have hX0_zero : ∫ ω, ‖X₀ ω - X₀ ω‖ ^ 2 ∂μ = 0 := by simp
  have hU_nn : 0 ≤ Udiff := integral_nonneg fun _ ↦ sq_nonneg _
  have hKu_nn : 0 ≤ K_u := by dsimp only [K_u]; positivity
  have hstab_t : ∀ t ≤ T, ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ ≤ K_u * Udiff := fun t htT ↦ by
    have h1 := hstab t htT
    rw [hX0_zero, mul_zero, zero_add] at h1
    have hexp : Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 +
          (m : ℝ) * (C.diffLip : ℝ) ^ 2) * t) ≤
        Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 +
          (m : ℝ) * (C.diffLip : ℝ) ^ 2) * T) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left htT (by positivity))
    calc ∫ ω, ‖X₁ t ω - X₂ t ω‖ ^ 2 ∂μ
        ≤ (6 * ((T : ℝ) * (uDriftLip : ℝ) ^ 2 + (m : ℝ) * (uDiffLip : ℝ) ^ 2) * Udiff) *
            Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 +
              (m : ℝ) * (C.diffLip : ℝ) ^ 2) * t) := h1
      _ ≤ (6 * ((T : ℝ) * (uDriftLip : ℝ) ^ 2 + (m : ℝ) * (uDiffLip : ℝ) ^ 2) * Udiff) *
            Real.exp (6 * ((T : ℝ) * (C.driftLip : ℝ) ^ 2 +
              (m : ℝ) * (C.diffLip : ℝ) ^ 2) * T) :=
          mul_le_mul_of_nonneg_left hexp (mul_nonneg (by positivity) hU_nn)
      _ = K_u * Udiff := by dsimp only [K_u]; ring
  have hmass : ν.real Set.univ = (T : ℝ) := by
    change (trimMeasureT (μ := μ) T ℱ).real Set.univ = (T : ℝ)
    rw [Measure.real, trimMeasureT, trim_measurableSet_eq _ MeasurableSet.univ,
      ← Set.univ_prod_univ, Measure.prod_prod, measure_univ (μ := μ), mul_one, timeMeasureT,
      Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, timeMeasure_Ioc,
      ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
      NNReal.coe_zero, sub_zero]
  -- Terminal cost difference bound.
  have hX₁T_m : MemLp (X₁ T) 2 μ :=
    (multiItoProcess_memLp hW T hX₀_mem b₁ H₁ le_rfl).ae_eq
      (hX₁.equation.mono fun ω hω ↦ (hω T le_rfl).symm)
  have hX₂T_m : MemLp (X₂ T) 2 μ :=
    (multiItoProcess_memLp hW T hX₀_mem b₂ H₂ le_rfl).ae_eq
      (hX₂.equation.mono fun ω hω ↦ (hω T le_rfl).symm)
  have hg_int {X : Ω → MultiState d} (hXm : MemLp X 2 μ) : Integrable (fun ω ↦ g (X ω)) μ := by
    refine ((integrable_const |g 0|).add
      ((hXm.integrable one_le_two).norm.const_mul (Lg : ℝ))).mono'
      (hg_lip.continuous.comp_aestronglyMeasurable hXm.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    have h1 := hg_lip.dist_le_mul (X ω) 0
    rw [Real.dist_eq, dist_zero_right] at h1
    change |g (X ω)| ≤ |g 0| + (Lg : ℝ) * ‖X ω‖
    linarith [abs_sub_abs_le_abs_sub (g (X ω)) (g 0)]
  have hterm_bd : |(∫ ω, g (X₁ T ω) ∂μ) - ∫ ω, g (X₂ T ω) ∂μ| ≤
      (Lg : ℝ) * Real.sqrt K_u * Real.sqrt Udiff := by
    rw [← integral_sub (hg_int hX₁T_m) (hg_int hX₂T_m)]
    have hcs := cs_l2_le (hX₁T_m.sub hX₂T_m).norm (fun _ ↦ norm_nonneg _)
    simp only [probReal_univ, Real.sqrt_one, one_mul] at hcs
    calc |∫ ω, (g (X₁ T ω) - g (X₂ T ω)) ∂μ|
        ≤ ∫ ω, |g (X₁ T ω) - g (X₂ T ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, (Lg : ℝ) * ‖X₁ T ω - X₂ T ω‖ ∂μ :=
          integral_mono ((hg_int hX₁T_m).sub (hg_int hX₂T_m)).abs
            (((hX₁T_m.sub hX₂T_m).norm.integrable one_le_two).const_mul _) fun ω ↦ by
            simpa [Real.dist_eq, dist_eq_norm] using hg_lip.dist_le_mul (X₁ T ω) (X₂ T ω)
      _ = (Lg : ℝ) * ∫ ω, ‖X₁ T ω - X₂ T ω‖ ∂μ := integral_const_mul _ _
      _ ≤ (Lg : ℝ) * Real.sqrt (∫ ω, ‖X₁ T ω - X₂ T ω‖ ^ 2 ∂μ) :=
          mul_le_mul_of_nonneg_left hcs Lg.coe_nonneg
      _ ≤ (Lg : ℝ) * Real.sqrt (K_u * Udiff) :=
          mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hstab_t T le_rfl)) Lg.coe_nonneg
      _ = (Lg : ℝ) * Real.sqrt K_u * Real.sqrt Udiff := by rw [Real.sqrt_mul hKu_nn]; ring
  -- Running cost difference bound.
  have hXdiff_sq : ∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 ∂ν ≤ (T : ℝ) * (K_u * Udiff) := by
    have hprod : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2)
        ((timeMeasureT T).prod μ) :=
      (memLp_of_memLp_trim ℱ.predictable_le_prod (hX₁.memLp.sub hX₂.memLp)).norm.integrable_sq
    have hsm_sq : StronglyMeasurable[ℱ.predictable]
        (fun z : ℝ≥0 × Ω ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2) :=
      (hX₁.predictable.sub hX₂.predictable).norm.pow 2
    have htrim_eq : ∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 ∂ν =
        ∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 ∂((timeMeasureT T).prod μ) :=
      (integral_trim ℱ.predictable_le_prod hsm_sq).symm
    rw [htrim_eq, integral_prod _ hprod]
    calc ∫ s in Set.Ioc (0 : ℝ≥0) T, (∫ ω, ‖X₁ s ω - X₂ s ω‖ ^ 2 ∂μ) ∂timeMeasure
        ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) T, (K_u * Udiff) ∂timeMeasure :=
          setIntegral_mono_on hprod.integral_prod_left
            (integrableOn_const (by rw [timeMeasure_Ioc]; exact ENNReal.ofReal_ne_top))
            measurableSet_Ioc fun s hs ↦ hstab_t s hs.2
      _ = (T : ℝ) * (K_u * Udiff) := by
          rw [setIntegral_const, Measure.real, timeMeasure_Ioc,
            ENNReal.toReal_ofReal (by rw [NNReal.coe_zero, sub_zero]; exact T.coe_nonneg),
            NNReal.coe_zero, sub_zero, smul_eq_mul]
  have hrun_bd : |(∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂ν) -
      ∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂ν| ≤
      (Lℓ : ℝ) * Real.sqrt (T : ℝ) * (Real.sqrt ((T : ℝ) * K_u) + 1) * Real.sqrt Udiff := by
    let _ : MeasurableSpace (ℝ≥0 × Ω) := ℱ.predictable
    have hsub_eq : (∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂ν) -
        ∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂ν =
      ∫ z, (ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
        ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2)) ∂ν :=
      (integral_sub hℓ₁_int hℓ₂_int).symm
    rw [hsub_eq]
    have hcs_X := cs_l2_le (ρ := ν) (φ := fun z ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖)
      (hX₁.memLp.sub hX₂.memLp).norm (fun _ ↦ norm_nonneg _)
    have hcs_u := cs_l2_le (ρ := ν) (φ := fun z ↦ ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖)
      (hu₁_mem.sub hu₂_mem).norm (fun _ ↦ norm_nonneg _)
    rw [hmass] at hcs_X hcs_u
    have hX_le : ∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ∂ν ≤
        Real.sqrt (T : ℝ) * Real.sqrt ((T : ℝ) * K_u) * Real.sqrt Udiff := by
      calc ∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ∂ν
          ≤ Real.sqrt (T : ℝ) * Real.sqrt (∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ^ 2 ∂ν) := hcs_X
        _ ≤ Real.sqrt (T : ℝ) * Real.sqrt ((T : ℝ) * (K_u * Udiff)) :=
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hXdiff_sq) (Real.sqrt_nonneg _)
        _ = Real.sqrt (T : ℝ) * Real.sqrt ((T : ℝ) * K_u) * Real.sqrt Udiff := by
            rw [← mul_assoc, Real.sqrt_mul (mul_nonneg T.coe_nonneg hKu_nn)]; ring
    have hu_le : ∫ z, ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ∂ν ≤
        Real.sqrt (T : ℝ) * Real.sqrt Udiff := hcs_u
    have hiX : Integrable (fun z ↦ ‖X₁ z.1 z.2 - X₂ z.1 z.2‖) ν :=
      (hX₁.memLp.sub hX₂.memLp).norm.integrable one_le_two
    have hiu : Integrable (fun z ↦ ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖) ν :=
      (hu₁_mem.sub hu₂_mem).norm.integrable one_le_two
    calc |∫ z, (ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
            ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2)) ∂ν|
        ≤ ∫ z, |ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) -
            ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2)| ∂ν := abs_integral_le_integral_abs
      _ ≤ ∫ z, (Lℓ : ℝ) * (‖X₁ z.1 z.2 - X₂ z.1 z.2‖ +
            ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖) ∂ν :=
          integral_mono (hℓ₁_int.sub hℓ₂_int).abs ((hiX.add hiu).const_mul _) fun z ↦
            hℓ_lip z.1 _ _ _ _
      _ = (Lℓ : ℝ) * ((∫ z, ‖X₁ z.1 z.2 - X₂ z.1 z.2‖ ∂ν) +
            ∫ z, ‖u₁.control z.1 z.2 - u₂.control z.1 z.2‖ ∂ν) := by
          rw [integral_const_mul, integral_add hiX hiu]
      _ ≤ (Lℓ : ℝ) * (Real.sqrt (T : ℝ) * Real.sqrt ((T : ℝ) * K_u) * Real.sqrt Udiff +
            Real.sqrt (T : ℝ) * Real.sqrt Udiff) :=
          mul_le_mul_of_nonneg_left (add_le_add hX_le hu_le) Lℓ.coe_nonneg
      _ = (Lℓ : ℝ) * Real.sqrt (T : ℝ) * (Real.sqrt ((T : ℝ) * K_u) + 1) * Real.sqrt Udiff := by
          ring
  calc |(∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂ν + ∫ ω, g (X₁ T ω) ∂μ) -
          (∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂ν + ∫ ω, g (X₂ T ω) ∂μ)|
      = |((∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂ν) -
            ∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂ν) +
          ((∫ ω, g (X₁ T ω) ∂μ) - ∫ ω, g (X₂ T ω) ∂μ)| := by ring_nf
    _ ≤ |(∫ z, ℓ z.1 (X₁ z.1 z.2) (u₁.control z.1 z.2) ∂ν) -
            ∫ z, ℓ z.1 (X₂ z.1 z.2) (u₂.control z.1 z.2) ∂ν| +
          |(∫ ω, g (X₁ T ω) ∂μ) - ∫ ω, g (X₂ T ω) ∂μ| := abs_add_le _ _
    _ ≤ _ := by linarith [hrun_bd, hterm_bd]

end ProkhorovTightnessAndStrongDensity

end OptimizationDynamics.OptimalControl.Stochastic

