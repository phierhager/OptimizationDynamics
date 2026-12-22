/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Convex.Extreme
public import OptimizationDynamics.OptimalControl.LinearSystems
public import OptimizationDynamics.OptimalControl.OpenLoop
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import OptimizationDynamics.Foundations.Analysis.Convex.Compact
import OptimizationDynamics.Foundations.MeasureTheory.Measure.AtomlessRegular
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import OptimizationDynamics.Foundations.MeasureTheory.Integral.AumannPurification

/-!
# Bang-bang control, Lyapunov convexity, and switching-time uniqueness

Linear time-varying (LTV) controlled systems in Banach and finite-dimensional spaces: exact
extreme-point attainment and the bang-bang principle via Lyapunov/Aumann convexification,
Hamiltonian maximization at extreme points, uniqueness of optimal controls and switching times
under LaSalle normality, and an analytic bound on switching times for exponential polynomials.

## Main definitions

* `OptimizationDynamics.OptimalControl.ltvTerminalState`: variation-of-constants terminal state
  `ΦT x₀ + ∫ t in Icc 0 T, K t (u t)`.
* `OptimizationDynamics.OptimalControl.ltvReachableSet`: reachable set under measurable open-loop
  controls valued in `U_set`.
* `OptimizationDynamics.OptimalControl.IsNormalLTV`: LaSalle normality condition forbidding
  non-unique maximizers of the linear switching Hamiltonian on sets of positive measure.
* `OptimizationDynamics.OptimalControl.boxControlSet`: multi-input box `∏ i, [a i, b i]`.

## Main results

* `OptimizationDynamics.OptimalControl.ltv_bang_bang_principle_compact`: exact extreme-point
  attainment `ltvReachableSet U_set = ltvReachableSet (ext U_set)` when `ext U_set` is compact and
  `U_set = convexHull ℝ (ext U_set)` in finite dimensions.
* `OptimizationDynamics.OptimalControl.ltv_bang_bang_principle_box`: LaSalle–Hermes bang-bang
  principle for arbitrary multi-input box constraints `∏ i, [a i, b i]`.
* `OptimizationDynamics.OptimalControl.ltv_reachable_set_compact_convex`: compactness and convexity
  of the finite-dimensional LTV reachable set.
* `OptimizationDynamics.OptimalControl.ltv_hamiltonian_max_extreme_point`: every continuous linear
  Hamiltonian attains its maximum over a compact convex control set at an extreme point.
* `OptimizationDynamics.OptimalControl.ltv_boundary_maximum_principle`: separating-hyperplane
  necessary condition (maximum principle) for controls steering to a boundary point of the
  reachable set.
* `OptimizationDynamics.OptimalControl.ltv_optimal_control_bang_bang_and_unique`: under LaSalle
  normality, any control steering to a boundary point takes values in `ext(U_set)` a.e. and is
  unique a.e.
* `OptimizationDynamics.OptimalControl.ltv_switching_times_unique_of_normal`: for a scalar box
  control, normality forces uniqueness of the strictly increasing list of bang-bang switching times.
* `OptimizationDynamics.OptimalControl.exp_sum_zeros_card_lt`: a nontrivial real exponential sum
  with `n` distinct exponents has at most `n - 1` real zeros (Feldbaum-type switch bound).
* `OptimizationDynamics.OptimalControl.ltv_terminal_state_eq_lti`: exact agreement with
  `ltiTrajectory` for time-invariant systems.

## References

* H. Hermes and J. P. LaSalle, *Functional Analysis and Time Optimal Control*, Academic Press
  (1969) `[hermes1969]`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set OptimizationDynamics.Correspondence
open scoped Topology

namespace OptimizationDynamics
namespace OptimalControl

section LTVDefinitions

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]

/-- Variation-of-constants terminal state for a linear time-varying system with state-transition
map `ΦT = Φ(T)` and Green kernel `K t = Φ(T) Φ(t)⁻¹ B(t)`. -/
def ltvTerminalState (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → U →L[ℝ] E) (T : ℝ)
    (u : ℝ → U) : E :=
  ΦT x₀ + ∫ t in Icc 0 T, K t (u t)

/-- Reachable set at time `T` under measurable open-loop controls taking values in `U_set` a.e. on
`[0, T]`. -/
def ltvReachableSet (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → U →L[ℝ] E) (T : ℝ)
    (U_set : Set U) : Set E :=
  {x | ∃ u : ℝ → U, IsOpenLoopAdmissible (fun _ ↦ U_set) 0 T u ∧
    ltvTerminalState x₀ ΦT K T u = x}

/-- Multi-input box control constraint `∏ i, [a i, b i]`. -/
def boxControlSet {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i ↦ Icc (a i) (b i)

/-- Set of vertices (extreme points) of the multi-input box `∏ i, [a i, b i]`. -/
def boxVertices {m : ℕ} (a b : Fin m → ℝ) : Set (Fin m → ℝ) :=
  Set.pi Set.univ fun i ↦ {a i, b i}

/-- Exact bridge between `ltvTerminalState` and `ltiTrajectory` for continuous controls on `[0, T]`
with `0 ≤ T`. -/
theorem ltv_terminal_state_eq_lti {H U' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [NormedAddCommGroup U'] [InnerProductSpace ℝ U']
    (A : H →L[ℝ] H) (B : U' →L[ℝ] H) (x₀ : H) {T : ℝ} (hT : 0 ≤ T) (u : ℝ → U') :
    ltvTerminalState x₀ (NormedSpace.exp (T • A))
      (fun t ↦ (NormedSpace.exp ((T - t) • A)).comp B) T u =
      ltiTrajectory A B x₀ u T := by
  simp only [ltvTerminalState, ltiTrajectory, ContinuousLinearMap.comp_apply]
  congr 1
  rw [intervalIntegral.integral_of_le hT, integral_Icc_eq_integral_Ioc]

end LTVDefinitions

section ExtremePoints

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- **Hamiltonian maximization at extreme points.** Every continuous linear functional
`L : U →L[ℝ] ℝ` attains its maximum over a nonempty compact set `U_set` (in a real normed space,
with no finite-dimensionality assumption) at an extreme point of `U_set` (adapted from
[hermes1969], Section 11). This differs from the finite-dimensional statement by using
Krein–Milman on any real normed space. -/
@[main_result, cite hermes1969 "Section 11" (relation := adapted)]
theorem ltv_hamiltonian_max_extreme_point
    {U_set : Set U} (hne : U_set.Nonempty) (hcomp : IsCompact U_set)
    (L : U →L[ℝ] ℝ) :
    ∃ v ∈ Set.extremePoints ℝ U_set, ∀ w ∈ U_set, L w ≤ L v := by
  obtain ⟨v₀, hv₀, hmax⟩ := hcomp.exists_isMaxOn hne L.continuous.continuousOn
  let F : Set U := {w ∈ U_set | L w = L v₀}
  have hF_ne : F.Nonempty := ⟨v₀, hv₀, rfl⟩
  have hF_comp : IsCompact F :=
    hcomp.inter_right (isClosed_eq L.continuous continuous_const)
  have hF_ext : IsExtreme ℝ U_set F := by
    refine ⟨fun w hw ↦ hw.1, ?_⟩
    intro x hx y hy z hz hseg
    obtain ⟨a, b, ha, hb, hab, rfl⟩ := hseg
    have hzx : L x ≤ L v₀ := hmax hx
    have hzy : L y ≤ L v₀ := hmax hy
    have hcomb : a * L x + b * L y = L v₀ := by
      have : L (a • x + b • y) = L v₀ := hz.2
      simpa [map_add, map_smul, smul_eq_mul] using this
    have hx_eq : L x = L v₀ := by
      by_contra hne_x
      have hlt : L x < L v₀ := lt_of_le_of_ne hzx hne_x
      have : a * L x + b * L y < (a + b) * L v₀ := by
        nlinarith [mul_lt_mul_of_pos_left hlt ha, mul_le_mul_of_nonneg_left hzy (le_of_lt hb)]
      rw [hab, one_mul] at this
      linarith
    exact ⟨hx, hx_eq⟩
  obtain ⟨v, hv⟩ := hF_comp.extremePoints_nonempty hF_ne
  exact ⟨v, hF_ext.extremePoints_subset_extremePoints hv, fun w hw ↦ by
    have hv_eq : L v = L v₀ := hv.1.2
    rw [hv_eq]
    exact hmax hw⟩

/-- The extreme points of the box `∏ i, [a i, b i]` are exactly its vertices `∏ i, {a i, b i}`
(whenever `a i ≤ b i` for all `i`). -/
theorem extremePoints_boxControlSet {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) :
    Set.extremePoints ℝ (boxControlSet a b) = boxVertices a b := by
  ext v
  simp only [mem_extremePoints_iff_left, boxControlSet, boxVertices, Set.mem_pi, mem_univ,
    forall_const, mem_Icc, mem_insert_iff, mem_singleton_iff]
  constructor
  · rintro ⟨hv, hext⟩ i
    by_contra hnot
    push Not at hnot
    have hlt1 : a i < v i := lt_of_le_of_ne (hv i).1 hnot.1.symm
    have hlt2 : v i < b i := lt_of_le_of_ne (hv i).2 hnot.2
    let ε := min (v i - a i) (b i - v i)
    have hε : 0 < ε := lt_min (sub_pos.mpr hlt1) (sub_pos.mpr hlt2)
    let x : Fin m → ℝ := Function.update v i (v i - ε)
    let y : Fin m → ℝ := Function.update v i (v i + ε)
    have hx : ∀ j, a j ≤ x j ∧ x j ≤ b j := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [x, Function.update_self]
        constructor <;> linarith [min_le_left (v j - a j) (b j - v j),
          min_le_right (v j - a j) (b j - v j)]
      · simp only [x, Function.update_of_ne hj]; exact hv j
    have hy : ∀ j, a j ≤ y j ∧ y j ≤ b j := fun j ↦ by
      by_cases hj : j = i
      · subst hj
        simp only [y, Function.update_self]
        constructor <;> linarith [min_le_left (v j - a j) (b j - v j),
          min_le_right (v j - a j) (b j - v j)]
      · simp only [y, Function.update_of_ne hj]; exact hv j
    have hmem : v ∈ openSegment ℝ x y := by
      refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
      ext j
      by_cases hj : j = i
      · subst hj; simp [x, y]; ring
      · simp [x, y, hj]; ring
    have hxv := hext x hx y hy hmem
    have hcongr := congr_fun hxv i
    simp [x] at hcongr
    linarith
  · intro hv
    refine ⟨fun i ↦ ?_, fun x hx y hy hseg ↦ ?_⟩
    · rcases hv i with h | h <;> simp [h, hab i]
    · obtain ⟨s, t, hs, ht, hst, hcomb⟩ := hseg
      ext i
      have hci : s * x i + t * y i = v i := by
        simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congr_fun hcomb i
      rcases hv i with ha | hb
      · rw [ha] at hci ⊢
        have h1 : s * (x i - a i) + t * (y i - a i) = 0 := by
          calc s * (x i - a i) + t * (y i - a i)
              = (s * x i + t * y i) - (s + t) * a i := by ring
            _ = a i - 1 * a i := by rw [hci, hst]
            _ = 0 := by ring
        have h2 : 0 ≤ s * (x i - a i) := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr (hx i).1)
        have h3 : 0 ≤ t * (y i - a i) := mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (hy i).1)
        have h4 : s * (x i - a i) = 0 := by linarith
        linarith [(mul_eq_zero.mp h4).resolve_left (ne_of_gt hs)]
      · rw [hb] at hci ⊢
        have h1 : s * (b i - x i) + t * (b i - y i) = 0 := by
          calc s * (b i - x i) + t * (b i - y i)
              = (s + t) * b i - (s * x i + t * y i) := by ring
            _ = 1 * b i - b i := by rw [hci, hst]
            _ = 0 := by ring
        have h2 : 0 ≤ s * (b i - x i) := mul_nonneg (le_of_lt hs) (sub_nonneg.mpr (hx i).2)
        have h3 : 0 ≤ t * (b i - y i) := mul_nonneg (le_of_lt ht) (sub_nonneg.mpr (hy i).2)
        have h4 : s * (b i - x i) = 0 := by linarith
        linarith [(mul_eq_zero.mp h4).resolve_left (ne_of_gt hs)]

theorem boxVertices_finite {m : ℕ} (a b : Fin m → ℝ) : (boxVertices a b).Finite := by
  exact Set.Finite.pi fun _ ↦ (finite_singleton _).insert _

theorem boxControlSet_eq_convexHull_vertices {m : ℕ} {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) :
    boxControlSet a b = convexHull ℝ (boxVertices a b) := by
  have hcomp : IsCompact (boxControlSet a b) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hconv : Convex ℝ (boxControlSet a b) :=
    convex_pi fun _ _ ↦ convex_Icc _ _
  have hkm := closure_convexHull_extremePoints hcomp hconv
  rw [extremePoints_boxControlSet hab] at hkm
  have hcl : IsClosed (convexHull ℝ (boxVertices a b)) :=
    ((boxVertices_finite a b).isCompact.convexHull_real).isClosed
  rw [hcl.closure_eq] at hkm
  exact hkm.symm

end ExtremePoints

section LyapunovBangBang

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]

omit [FiniteDimensional ℝ E] [MeasurableSpace U] in
private theorem isEffrosMeasurable_image_finite
    (K : ℝ → U →L[ℝ] E) (hK : Continuous K) {V_set : Set U} (hVf : V_set.Finite) :
    IsEffrosMeasurable (fun t ↦ (fun v ↦ K t v) '' V_set) := by
  classical
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let : MeasurableSpace (U →L[ℝ] E) := borel (U →L[ℝ] E)
  have : BorelSpace (U →L[ℝ] E) := ⟨rfl⟩
  have h : (fun t ↦ (fun v ↦ K t v) '' V_set) =
      fun t ↦ ⋃ v ∈ hVf.toFinset, {K t v} := by
    funext t
    ext y
    simp [Set.Finite.mem_toFinset, eq_comm]
  rw [h]
  refine Finset.induction_on hVf.toFinset ?_ ?_
  · have : (fun t : ℝ ↦ ⋃ v ∈ (∅ : Finset U), {K t v}) = fun _ : ℝ ↦ (∅ : Set E) := by
      funext t; simp
    change IsEffrosMeasurable (fun t : ℝ ↦ ⋃ v ∈ (∅ : Finset U), {K t v})
    rw [this]
    exact isEffrosMeasurable_const ∅
  · intro v s _ ih
    have hm : Measurable (fun t : ℝ ↦ K t v) := (hK.clm_apply continuous_const).measurable
    have : (fun t ↦ ⋃ w ∈ insert v s, {K t w}) = fun t ↦ {K t v} ∪ ⋃ w ∈ s, {K t w} := by
      funext t; ext y; simp
    rw [this]
    exact (isEffrosMeasurable_singleton hm).union ih

/-- **LaSalle–Hermes bang-bang principle for finite-vertex polytopes.** Let `U_set = conv(V_set)`
where `V_set` is a finite set of controls (such as the vertices of a box or simplex). For a linear
time-varying system in finite dimension with continuous kernel `K`, every measurable open-loop
control valued in `U_set` can be replaced by a measurable bang-bang control valued in `V_set`
achieving the exact same terminal state (adapted from [hermes1969], Theorem 12.1). It differs from
the general measurable-kernel statement by assuming continuity of `K` on `[0, T]`. -/
@[main_result, cite hermes1969 "Theorem 12.1" (relation := adapted)]
theorem ltv_bang_bang_principle_polytope
    [BorelSpace U] [SecondCountableTopology U]
    (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → U →L[ℝ] E) (hK : Continuous K) (T : ℝ)
    {V_set : Set U} (hVf : V_set.Finite) :
    ltvReachableSet x₀ ΦT K T (convexHull ℝ V_set) = ltvReachableSet x₀ ΦT K T V_set := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : MeasureTheory.IsAtomless μ :=
    MeasureTheory.IsAtomless.restrict inferInstance measurableSet_Icc
  let M : ℝ → Set E := fun t ↦ (fun v ↦ K t v) '' V_set
  have hM : IsEffrosMeasurable M := isEffrosMeasurable_image_finite K hK hVf
  have hc : ∀ᵐ t ∂μ, IsClosed (M t) :=
    Eventually.of_forall fun t ↦ (hVf.image (fun v ↦ K t v)).isClosed
  obtain ⟨C_K, hCK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hK.continuousOn
  obtain ⟨C_V, hCV⟩ := hVf.isCompact.exists_bound_of_continuousOn continuousOn_id
  let b_env : ℝ → ℝ := fun _ ↦ max C_K 0 * max C_V 0
  have hbi : Integrable b_env μ := integrable_const _
  have hb : ∀ᵐ t ∂μ, ∀ y ∈ M t, ‖y‖ ≤ b_env t := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hy
    calc ‖K t v‖ ≤ ‖K t‖ * ‖v‖ := (K t).le_opNorm v
      _ ≤ max C_K 0 * max C_V 0 :=
        mul_le_mul (le_trans (hCK t ht) (le_max_left _ _))
          (le_trans (hCV v hv) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hconv_eq : ∀ t, (fun v ↦ K t v) '' convexHull ℝ V_set = convexHull ℝ (M t) :=
    fun t ↦ (K t).toLinearMap.image_convexHull V_set
  have hAumann := aumannIntegral_convexHull_eq_of_isAtomless hμ hM hc hbi hb
  have hK_aestrong : ∀ u : ℝ → U, Measurable u →
      AEStronglyMeasurable (fun t ↦ K t (u t)) μ := by
    intro u hum
    have hcar : Continuous (fun p : ℝ × U ↦ K p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (hK.comp continuous_fst |>.prodMk continuous_snd)
    have : Measurable (fun t ↦ K t (u t)) := hcar.measurable.comp (measurable_id.prodMk hum)
    exact this.aestronglyMeasurable
  apply Subset.antisymm
  · rintro x ⟨u, ⟨hum, hu_mem⟩, rfl⟩
    have hf_int : Integrable (fun t ↦ K t (u t)) μ := by
      refine Integrable.mono' (integrable_const (max C_K 0 * max C_V 0))
        (hK_aestrong u hum) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht hut
      have hv_bd : ‖u t‖ ≤ max C_V 0 := by
        have hsub : convexHull ℝ V_set ⊆ Metric.closedBall 0 (max C_V 0) :=
          convexHull_min (fun v hv ↦ mem_closedBall_zero_iff.mpr
            (le_trans (hCV v hv) (le_max_left _ _))) (convex_closedBall _ _)
        exact mem_closedBall_zero_iff.mp (hsub hut)
      calc ‖K t (u t)‖ ≤ ‖K t‖ * ‖u t‖ := (K t).le_opNorm (u t)
        _ ≤ max C_K 0 * max C_V 0 :=
          mul_le_mul (le_trans (hCK t ht) (le_max_left _ _)) hv_bd
            (norm_nonneg _) (le_max_right _ _)
    have hmem_hull : (∫ t, K t (u t) ∂μ) ∈ aumannIntegral μ (fun t ↦ convexHull ℝ (M t)) := by
      refine ⟨fun t ↦ K t (u t), ⟨hf_int, ?_⟩, rfl⟩
      filter_upwards [hu_mem] with t hut
      rw [← hconv_eq t]
      exact ⟨u t, hut, rfl⟩
    rw [hAumann] at hmem_hull
    obtain ⟨g, ⟨hg_int, hg_mem⟩, hg_eq⟩ := hmem_hull
    -- Select a measurable control `w(t) ∈ V_set` with `K t (w t) = g t` a.e.
    classical
    let F : Finset U := hVf.toFinset
    let gm : ℝ → E := hg_int.aestronglyMeasurable.mk g
    have hgm : Measurable gm := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hgeq : g =ᵐ[μ] gm := hg_int.aestronglyMeasurable.ae_eq_mk
    rcases F.eq_empty_or_nonempty with hF_emp | ⟨v₀, hv₀⟩
    · have hV_emp : V_set = ∅ := by simpa [F] using hF_emp
      have hbad : ∀ᵐ t ∂μ, False := by
        filter_upwards [hg_mem] with t hgt
        simp [M, hV_emp] at hgt
      have hμ0 : μ = 0 := by
        rw [← Measure.measure_univ_eq_zero]
        have := ae_iff.mp hbad
        simpa using this
      refine ⟨fun _ ↦ (0 : U), ⟨measurable_const, by simp [μ, hμ0]⟩, ?_⟩
      simp [ltvTerminalState, μ, hμ0] at hg_eq ⊢
    · let w : ℝ → U := fun t ↦
        F.toList.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀
      have hw_meas : Measurable w := by
        have hrec : ∀ l : List U,
            Measurable (fun t ↦ l.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀) := by
          intro l
          induction l with
          | nil => exact measurable_const
          | cons v vs ih =>
            refine Measurable.ite ?_ measurable_const ih
            exact measurableSet_eq_fun (hK.clm_apply continuous_const).measurable hgm
        exact hrec F.toList
      have hw_mem : ∀ t, w t ∈ V_set := by
        intro t
        have hv₀' : v₀ ∈ V_set := hVf.mem_toFinset.mp hv₀
        have : ∀ l : List U, (∀ v ∈ l, v ∈ V_set) →
            l.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀ ∈ V_set := by
          intro l hl
          induction l with
          | nil => exact hv₀'
          | cons v vs ih =>
            simp only [List.foldr_cons]
            split_ifs
            · exact hl v (by simp)
            · exact ih (fun u hu ↦ hl u (by simp [hu]))
        exact this F.toList fun v hv ↦ hVf.mem_toFinset.mp (Finset.mem_toList.mp hv)
      have hw_eq_ae : (fun t ↦ K t (w t)) =ᵐ[μ] g := by
        filter_upwards [hg_mem, hgeq] with t hgt hgeqt
        have hex : ∃ v ∈ F.toList, K t v = gm t := by
          obtain ⟨v, hv, hKv⟩ := hgt
          exact ⟨v, Finset.mem_toList.mpr (hVf.mem_toFinset.mpr hv), hKv.trans hgeqt⟩
        have hspec : ∀ l : List U, (∃ v ∈ l, K t v = gm t) →
            K t (l.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀) = gm t := by
          intro l hl
          induction l with
          | nil => simp at hl
          | cons v vs ih =>
            simp only [List.foldr_cons]
            split_ifs with hmatch
            · exact hmatch
            · obtain ⟨u, hu, hKu⟩ := hl
              rcases List.mem_cons.mp hu with rfl | hmem_vs
              · exact absurd hKu hmatch
              · exact ih ⟨u, hmem_vs, hKu⟩
        exact (hspec F.toList hex).trans hgeqt.symm
      refine ⟨w, ⟨hw_meas, Eventually.of_forall hw_mem⟩, ?_⟩
      simp only [ltvTerminalState]
      congr 1
      change (∫ t, K t (w t) ∂μ) = ∫ t, K t (u t) ∂μ
      calc (∫ t, K t (w t) ∂μ) = ∫ t, g t ∂μ := integral_congr_ae hw_eq_ae
        _ = ∫ t, K t (u t) ∂μ := hg_eq
  · rintro x ⟨u, ⟨hum, hu_mem⟩, rfl⟩
    exact ⟨u, ⟨hum, hu_mem.mono fun _ ht ↦ subset_convexHull ℝ V_set ht⟩, rfl⟩

/-- **LaSalle–Hermes bang-bang principle for multi-input box controls.** For any finite-dimensional
LTV system with continuous kernel `K` and box control constraint `∏ i, [a i, b i]`, the reachable
set equals the reachable set under measurable bang-bang controls taking values strictly in the
extreme points `∏ i, {a i, b i}` (adapted from [hermes1969], Theorem 12.1). This differs from the
general measurable-kernel statement by assuming continuity of `K` on `[0, T]`. -/
@[main_result, cite hermes1969 "Theorem 12.1" (relation := adapted)]
theorem ltv_bang_bang_principle_box {m : ℕ}
    (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → (Fin m → ℝ) →L[ℝ] E) (hK : Continuous K) (T : ℝ)
    {a b : Fin m → ℝ} (hab : ∀ i, a i ≤ b i) :
    ltvReachableSet x₀ ΦT K T (boxControlSet a b) =
      ltvReachableSet x₀ ΦT K T (Set.extremePoints ℝ (boxControlSet a b)) := by
  rw [extremePoints_boxControlSet hab, boxControlSet_eq_convexHull_vertices hab]
  exact ltv_bang_bang_principle_polytope x₀ ΦT K hK T (boxVertices_finite a b)

/-- **Compactness and convexity of the finite-dimensional LTV reachable set.** For a finite-vertex
polytope control constraint `U_set = conv(V_set)` and continuous kernel `K`, the reachable set is
both compact and convex in `[FiniteDimensional ℝ E]` (adapted from [hermes1969], Theorem 12.1).
This differs from the general measurable-kernel statement by assuming continuity of `K`. -/
@[main_result, cite hermes1969 "Theorem 12.1" (relation := adapted)]
theorem ltv_reachable_set_compact_convex
    [BorelSpace U] [SecondCountableTopology U]
    (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → U →L[ℝ] E) (hK : Continuous K) (T : ℝ)
    {V_set : Set U} (hVf : V_set.Finite) :
    IsCompact (ltvReachableSet x₀ ΦT K T (convexHull ℝ V_set)) ∧
      Convex ℝ (ltvReachableSet x₀ ΦT K T (convexHull ℝ V_set)) := by
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have : IsFiniteMeasure μ := ⟨by simp [μ]⟩
  have hμ : MeasureTheory.IsAtomless μ :=
    MeasureTheory.IsAtomless.restrict inferInstance measurableSet_Icc
  let M : ℝ → Set E := fun t ↦ (fun v ↦ K t v) '' V_set
  have hM : IsEffrosMeasurable M := isEffrosMeasurable_image_finite K hK hVf
  have hc : ∀ᵐ t ∂μ, IsClosed (M t) :=
    Eventually.of_forall fun t ↦ (hVf.image (fun v ↦ K t v)).isClosed
  obtain ⟨C_K, hCK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
    hK.continuousOn
  obtain ⟨C_V, hCV⟩ := hVf.isCompact.exists_bound_of_continuousOn continuousOn_id
  let b_env : ℝ → ℝ := fun _ ↦ max C_K 0 * max C_V 0
  have hbi : Integrable b_env μ := integrable_const _
  have hb : ∀ᵐ t ∂μ, ∀ y ∈ M t, ‖y‖ ≤ b_env t := by
    refine (ae_restrict_mem measurableSet_Icc).mono fun t ht y hy ↦ ?_
    obtain ⟨v, hv, rfl⟩ := hy
    calc ‖K t v‖ ≤ ‖K t‖ * ‖v‖ := (K t).le_opNorm v
      _ ≤ max C_K 0 * max C_V 0 :=
        mul_le_mul (le_trans (hCK t ht) (le_max_left _ _))
          (le_trans (hCV v hv) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
  have hK_aestrong : ∀ u : ℝ → U, Measurable u →
      AEStronglyMeasurable (fun t ↦ K t (u t)) μ := by
    intro u hum
    have hcar : Continuous (fun p : ℝ × U ↦ K p.1 p.2) :=
      isBoundedBilinearMap_apply.continuous.comp (hK.comp continuous_fst |>.prodMk continuous_snd)
    have : Measurable (fun t ↦ K t (u t)) := hcar.measurable.comp (measurable_id.prodMk hum)
    exact this.aestronglyMeasurable
  have hcomp_aum : IsCompact (aumannIntegral μ M) :=
    isCompact_aumannIntegral_of_isAtomless hμ hM hc hbi hb
  have hconv_eq : ltvReachableSet x₀ ΦT K T (convexHull ℝ V_set) =
      (fun y ↦ ΦT x₀ + y) '' aumannIntegral μ M := by
    rw [ltv_bang_bang_principle_polytope x₀ ΦT K hK T hVf]
    ext x
    constructor
    · rintro ⟨u, ⟨hum, hu_mem⟩, rfl⟩
      have hf_int : Integrable (fun t ↦ K t (u t)) μ := by
        refine Integrable.mono' (integrable_const (max C_K 0 * max C_V 0))
          (hK_aestrong u hum) ?_
        filter_upwards [ae_restrict_mem measurableSet_Icc, hu_mem] with t ht hut
        calc ‖K t (u t)‖ ≤ ‖K t‖ * ‖u t‖ := (K t).le_opNorm (u t)
          _ ≤ max C_K 0 * max C_V 0 :=
            mul_le_mul (le_trans (hCK t ht) (le_max_left _ _))
              (le_trans (hCV (u t) hut) (le_max_left _ _)) (norm_nonneg _) (le_max_right _ _)
      exact ⟨∫ t, K t (u t) ∂μ, ⟨fun t ↦ K t (u t), ⟨hf_int, hu_mem.mono fun t ht ↦ ⟨u t, ht, rfl⟩⟩,
        rfl⟩, rfl⟩
    · rintro ⟨y, ⟨g, ⟨hg_int, hg_mem⟩, rfl⟩, rfl⟩
      -- Reuse bang-bang principle backwards via the exact same finite selection.
      classical
      let F : Finset U := hVf.toFinset
      let gm : ℝ → E := hg_int.aestronglyMeasurable.mk g
      have hgm : Measurable gm := hg_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
      have hgeq : g =ᵐ[μ] gm := hg_int.aestronglyMeasurable.ae_eq_mk
      rcases F.eq_empty_or_nonempty with hF_emp | ⟨v₀, hv₀⟩
      · have hV_emp : V_set = ∅ := by simpa [F] using hF_emp
        have hbad : ∀ᵐ t ∂μ, False := by
          filter_upwards [hg_mem] with t hgt
          simp [M, hV_emp] at hgt
        have hμ0 : μ = 0 := by
          rw [← Measure.measure_univ_eq_zero]
          simpa using ae_iff.mp hbad
        exact ⟨fun _ ↦ (0 : U), ⟨measurable_const, by simp [μ, hμ0]⟩, by
          simp [ltvTerminalState, μ, hμ0]⟩
      · let w : ℝ → U := fun t ↦
          F.toList.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀
        have hw_meas : Measurable w := by
          change Measurable (fun t ↦
            F.toList.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀)
          induction F.toList with
          | nil => exact measurable_const
          | cons v vs ih =>
            refine Measurable.ite ?_ measurable_const ih
            exact measurableSet_eq_fun (hK.clm_apply continuous_const).measurable hgm
        have hw_mem : ∀ t, w t ∈ V_set := by
          intro t
          have hv₀' : v₀ ∈ V_set := hVf.mem_toFinset.mp hv₀
          have : ∀ l : List U, (∀ v ∈ l, v ∈ V_set) →
              l.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀ ∈ V_set := by
            intro l hl
            induction l with
            | nil => exact hv₀'
            | cons v vs ih =>
              simp only [List.foldr_cons]
              split_ifs
              · exact hl v (by simp)
              · exact ih (fun u hu ↦ hl u (by simp [hu]))
          exact this F.toList fun v hv ↦ hVf.mem_toFinset.mp (Finset.mem_toList.mp hv)
        have hw_eq_ae : (fun t ↦ K t (w t)) =ᵐ[μ] g := by
          filter_upwards [hg_mem, hgeq] with t hgt hgeqt
          have hex : ∃ v ∈ F.toList, K t v = gm t := by
            obtain ⟨v, hv, hKv⟩ := hgt
            exact ⟨v, Finset.mem_toList.mpr (hVf.mem_toFinset.mpr hv), hKv.trans hgeqt⟩
          have hspec : ∀ l : List U, (∃ v ∈ l, K t v = gm t) →
              K t (l.foldr (fun v acc ↦ if K t v = gm t then v else acc) v₀) = gm t := by
            intro l hl
            induction l with
            | nil => simp at hl
            | cons v vs ih =>
              simp only [List.foldr_cons]
              split_ifs with hmatch
              · exact hmatch
              · obtain ⟨u, hu, hKu⟩ := hl
                rcases List.mem_cons.mp hu with rfl | hmem_vs
                · exact absurd hKu hmatch
                · exact ih ⟨u, hmem_vs, hKu⟩
          exact (hspec F.toList hex).trans hgeqt.symm
        exact ⟨w, ⟨hw_meas, Eventually.of_forall hw_mem⟩, by
          simp only [ltvTerminalState]; congr 1; exact integral_congr_ae hw_eq_ae⟩
  constructor
  · rw [hconv_eq]
    exact hcomp_aum.image (continuous_const.add continuous_id)
  · rintro _ ⟨u₁, ⟨hu1m, hu1⟩, rfl⟩ _ ⟨u₂, ⟨hu2m, hu2⟩, rfl⟩ α β hα hβ hαβ
    have hcomp_u1 : Integrable (fun t ↦ K t (u₁ t)) μ := by
      refine Integrable.mono' (integrable_const (max C_K 0 * max C_V 0))
        (hK_aestrong u₁ hu1m) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu1] with t ht hut
      have hsub : convexHull ℝ V_set ⊆ Metric.closedBall 0 (max C_V 0) :=
        convexHull_min (fun v hv ↦ mem_closedBall_zero_iff.mpr
          (le_trans (hCV v hv) (le_max_left _ _))) (convex_closedBall _ _)
      exact le_trans ((K t).le_opNorm _) (mul_le_mul (le_trans (hCK t ht) (le_max_left _ _))
        (mem_closedBall_zero_iff.mp (hsub hut)) (norm_nonneg _) (le_max_right _ _))
    have hcomp_u2 : Integrable (fun t ↦ K t (u₂ t)) μ := by
      refine Integrable.mono' (integrable_const (max C_K 0 * max C_V 0))
        (hK_aestrong u₂ hu2m) ?_
      filter_upwards [ae_restrict_mem measurableSet_Icc, hu2] with t ht hut
      have hsub : convexHull ℝ V_set ⊆ Metric.closedBall 0 (max C_V 0) :=
        convexHull_min (fun v hv ↦ mem_closedBall_zero_iff.mpr
          (le_trans (hCV v hv) (le_max_left _ _))) (convex_closedBall _ _)
      exact le_trans ((K t).le_opNorm _) (mul_le_mul (le_trans (hCK t ht) (le_max_left _ _))
        (mem_closedBall_zero_iff.mp (hsub hut)) (norm_nonneg _) (le_max_right _ _))
    refine ⟨fun t ↦ α • u₁ t + β • u₂ t,
      ⟨(hu1m.const_smul α).add (hu2m.const_smul β), ?_⟩, ?_⟩
    · filter_upwards [hu1, hu2] with t h1 h2
      exact convex_convexHull ℝ V_set h1 h2 hα hβ hαβ
    · simp only [ltvTerminalState, map_add, map_smul]
      have hsum : (∫ t, (α • K t (u₁ t) + β • K t (u₂ t)) ∂μ) =
          α • (∫ t, K t (u₁ t) ∂μ) + β • (∫ t, K t (u₂ t) ∂μ) := by
        rw [integral_add (f := fun t ↦ α • K t (u₁ t)) (g := fun t ↦ β • K t (u₂ t))
          (hcomp_u1.smul α) (hcomp_u2.smul β), integral_smul, integral_smul]
      have hΦ : α • ΦT x₀ + β • ΦT x₀ = ΦT x₀ := by rw [← add_smul, hαβ, one_smul]
      change ΦT x₀ + ∫ t, (α • K t (u₁ t) + β • K t (u₂ t)) ∂μ =
        α • (ΦT x₀ + ∫ t, K t (u₁ t) ∂μ) + β • (ΦT x₀ + ∫ t, K t (u₂ t) ∂μ)
      rw [hsum, smul_add, smul_add]
      rw [show α • ΦT x₀ + α • ∫ t, K t (u₁ t) ∂μ + (β • ΦT x₀ + β • ∫ t, K t (u₂ t) ∂μ) =
        (α • ΦT x₀ + β • ΦT x₀) + (α • ∫ t, K t (u₁ t) ∂μ + β • ∫ t, K t (u₂ t) ∂μ) by abel, hΦ]

end LyapunovBangBang

section NormalityAndUniqueness

variable {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U]

/-- LaSalle normality condition for a linear time-varying system: for every nonzero dual costate
`p ∈ E*`, the set of times `t ∈ [0, T]` at which two distinct admissible controls simultaneously
maximize the linear Hamiltonian `v ↦ p (K t v)` over `U_set` has Lebesgue measure zero. -/
def IsNormalLTV (K : ℝ → U →L[ℝ] E) (T : ℝ) (U_set : Set U) : Prop :=
  ∀ p : StrongDual ℝ E, p ≠ 0 →
    volume.restrict (Icc 0 T)
      {t | ∃ v₁ ∈ U_set, ∃ v₂ ∈ U_set, v₁ ≠ v₂ ∧
        (∀ w ∈ U_set, p (K t w) ≤ p (K t v₁)) ∧
        (∀ w ∈ U_set, p (K t w) ≤ p (K t v₂))} = 0

/-- **Boundary maximum principle for LTV systems.** If `x₁ ∈ frontier R(T)` is achieved by an
admissible control `u*` and `R(T)` is compact and convex, then there exists a nonzero adjoint
costate `p ∈ E*` such that `u*(t)` maximizes the Hamiltonian `v ↦ p (K t v)` over `U_set` for a.e.
`t ∈ [0, T]` (adapted from [hermes1969], Section 13). This differs from the time-optimal
statement by taking `x₁ ∈ frontier R(T)` directly as the boundary optimality hypothesis. -/
@[main_result, cite hermes1969 "Section 13" (relation := adapted)]
theorem ltv_boundary_maximum_principle
    [FiniteDimensional ℝ E] [TopologicalSpace.SeparableSpace U]
    (x₀ : E) (ΦT : E →L[ℝ] E) (K : ℝ → U →L[ℝ] E) (T : ℝ)
    {U_set : Set U}
    (hconv : Convex ℝ (ltvReachableSet x₀ ΦT K T U_set))
    (hcomp : IsCompact (ltvReachableSet x₀ ΦT K T U_set))
    {x₁ : E} (hx₁ : x₁ ∈ frontier (ltvReachableSet x₀ ΦT K T U_set))
    {u : ℝ → U} (hu : IsOpenLoopAdmissible (fun _ ↦ U_set) 0 T u)
    (hu_eq : ltvTerminalState x₀ ΦT K T u = x₁)
    (hu_int : Integrable (fun t ↦ K t (u t)) (volume.restrict (Icc 0 T)))
    (hK_int : ∀ v ∈ U_set, Integrable (fun t ↦ K t v) (volume.restrict (Icc 0 T))) :
    ∃ p : StrongDual ℝ E, p ≠ 0 ∧
      ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U_set, p (K t v) ≤ p (K t (u t)) := by
  let R := ltvReachableSet x₀ ΦT K T U_set
  have hx₁_mem : x₁ ∈ R := by
    have := hx₁.1
    rwa [hcomp.isClosed.closure_eq] at this
  have hx₁_nint : x₁ ∉ interior R := hx₁.2
  -- Supporting hyperplane theorem (separating `x₁` from the convex set `R`).
  obtain ⟨p, hp_ne, hp_sup⟩ : ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ R, p x ≤ p x₁ := by
    by_cases hint_ne : (interior R).Nonempty
    · obtain ⟨p, hp_lt⟩ :=
        geometric_hahn_banach_point_open hconv.interior isOpen_interior hx₁_nint
      have hp_ne : -p ≠ 0 := by
        intro h0
        have hp0 : p = 0 := neg_eq_zero.mp h0
        obtain ⟨y, hy⟩ := hint_ne
        have := hp_lt y hy
        simp [hp0] at this
      have hp_le_R : ∀ x ∈ R, (-p) x ≤ (-p) x₁ := by
        intro x hx
        have hx_cl : x ∈ closure (interior R) :=
          (hconv.closure_interior_eq_closure_of_nonempty_interior hint_ne).symm ▸
            subset_closure hx
        have hpx : p x₁ ≤ p x := by
          refine closure_minimal (s := interior R) (t := {y | p x₁ ≤ p y})
            (fun y hy ↦ le_of_lt (hp_lt y hy)) ?_ hx_cl
          exact isClosed_le continuous_const p.continuous
        change -p x ≤ -p x₁
        linarith
      exact ⟨-p, hp_ne, hp_le_R⟩
    · -- `R` lies in a proper affine hyperplane.
      have haff : affineSpan ℝ R ≠ ⊤ := by
        intro htop
        exact hint_ne (hconv.interior_nonempty_iff_affineSpan_eq_top.mpr htop)
      have hsub : ∃ p : StrongDual ℝ E, p ≠ 0 ∧ ∀ x ∈ R, p x = p x₁ := by
        let S : Submodule ℝ E := (affineSpan ℝ R).direction
        have hS_ne_top : S ≠ ⊤ := by
          intro hS
          apply haff
          have hx_aff : x₁ ∈ affineSpan ℝ R := subset_affineSpan ℝ R hx₁_mem
          rw [eq_top_iff]
          intro y _
          have hvy : y - x₁ ∈ S := hS ▸ Submodule.mem_top
          have := AffineSubspace.vadd_mem_of_mem_direction hvy hx_aff
          simpa [vadd_eq_add] using this
        obtain ⟨v, hv⟩ := SetLike.exists_not_mem_of_ne_top S hS_ne_top
        have hcl : IsClosed (S : Set E) := Submodule.closed_of_finiteDimensional S
        obtain ⟨p, u_val, hp_S, hp_v⟩ := geometric_hahn_banach_closed_point S.convex hcl hv
        have hp_zero : ∀ w ∈ S, p w = 0 := by
          intro w hw
          have h1 : ∀ c : ℝ, c * p w < u_val := fun c ↦ by
            simpa [map_smul, smul_eq_mul] using hp_S (c • w) (S.smul_mem c hw)
          by_contra hne
          have := h1 (u_val / p w)
          rw [div_mul_cancel₀ _ hne] at this
          linarith
        have hp_ne : p ≠ 0 := by
          intro h0
          have h1 := hp_S 0 S.zero_mem
          rw [h0] at h1 hp_v
          simp at h1 hp_v
          linarith
        refine ⟨p, hp_ne, fun x hx ↦ ?_⟩
        have hdiff : x - x₁ ∈ S :=
          AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ R hx)
            (subset_affineSpan ℝ R hx₁_mem)
        have := hp_zero (x - x₁) hdiff
        rw [map_sub, sub_eq_zero] at this
        exact this
      obtain ⟨p, hp_ne, hp_eq⟩ := hsub
      exact ⟨p, hp_ne, fun x hx ↦ le_of_eq (hp_eq x hx)⟩
  refine ⟨p, hp_ne, ?_⟩
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  have hneedle : ∀ v ∈ U_set, ∀ᵐ t ∂μ, p (K t v) ≤ p (K t (u t)) := by
    intro v hv
    let φ : ℝ → ℝ := fun t ↦ p (K t v) - p (K t (u t))
    have hφ_int : Integrable φ μ :=
      (p.integrable_comp (hK_int v hv)).sub (p.integrable_comp hu_int)
    have hset_nonpos : ∀ s : Set ℝ, MeasurableSet s → ∫ t in s, φ t ∂μ ≤ 0 := by
      intro s hs
      classical
      let w : ℝ → U := switchControl s u (fun _ ↦ v)
      have hw_adm : IsOpenLoopAdmissible (fun _ ↦ U_set) 0 T w :=
        isOpenLoopAdmissible_switch hs hu (isOpenLoopAdmissible_const 0 T hv)
      have hw_mem : ltvTerminalState x₀ ΦT K T w ∈ R := ⟨w, hw_adm, rfl⟩
      have hineq := hp_sup _ hw_mem
      rw [← hu_eq] at hineq
      have hw_int : Integrable (fun t ↦ K t (w t)) μ := by
        have heq : (fun t ↦ K t (w t)) =
            fun t ↦ s.indicator (fun r ↦ K r v) t + sᶜ.indicator (fun r ↦ K r (u r)) t := by
          funext t
          by_cases ht : t ∈ s
          · simp [w, switchControl, ht]
          · simp [w, switchControl, ht]
        rw [heq]
        exact ((hK_int v hv).indicator hs).add (hu_int.indicator hs.compl)
      have hdiff_eq : p (ltvTerminalState x₀ ΦT K T w) - p (ltvTerminalState x₀ ΦT K T u) =
          ∫ t in s, φ t ∂μ := by
        simp only [ltvTerminalState, map_add]
        rw [add_sub_add_left_eq_sub, ← map_sub]
        have hi : (∫ t in Icc 0 T, K t (w t)) - ∫ t in Icc 0 T, K t (u t) =
            ∫ t, (K t (w t) - K t (u t)) ∂μ := by
          change (∫ t, K t (w t) ∂μ) - ∫ t, K t (u t) ∂μ = ∫ t, (K t (w t) - K t (u t)) ∂μ
          exact (integral_sub hw_int hu_int).symm
        rw [hi, ← p.integral_comp_comm (φ := fun t ↦ K t (w t) - K t (u t)) (hw_int.sub hu_int)]
        have hind : (fun t ↦ p (K t (w t) - K t (u t))) = s.indicator φ := by
          funext t
          by_cases ht : t ∈ s
          · simp [w, switchControl, ht, φ, map_sub]
          · simp [w, switchControl, ht]
        rw [hind, integral_indicator hs]
      linarith
    let φm : ℝ → ℝ := hφ_int.aestronglyMeasurable.mk φ
    have hφm_meas : Measurable φm := hφ_int.aestronglyMeasurable.stronglyMeasurable_mk.measurable
    have hφ_ae : φ =ᵐ[μ] φm := hφ_int.aestronglyMeasurable.ae_eq_mk
    have hbad : μ {t | 0 < φm t} = 0 := by
      have hs : MeasurableSet {t | 0 < φm t} := measurableSet_lt measurable_const hφm_meas
      by_contra hne
      have hpos_int : 0 < ∫ t in {t | 0 < φm t}, φm t ∂μ := by
        rw [setIntegral_pos_iff_support_of_nonneg_ae]
        · have hsupp : Function.support φm ∩ {t | 0 < φm t} = {t | 0 < φm t} := by
            ext t; simp only [mem_inter_iff, Function.mem_support, mem_ofPred_eq]
            exact ⟨fun h ↦ h.2, fun h ↦ ⟨ne_of_gt h, h⟩⟩
          rw [hsupp]
          exact pos_iff_ne_zero.mpr hne
        · exact (ae_restrict_mem hs).mono fun t ht ↦ le_of_lt ht
        · exact (hφ_int.congr hφ_ae).integrableOn
      have hcongr_int : ∫ t in {t | 0 < φm t}, φm t ∂μ = ∫ t in {t | 0 < φm t}, φ t ∂μ :=
        integral_congr_ae (ae_restrict_of_ae hφ_ae.symm)
      linarith [hset_nonpos _ hs]
    have hφm_le : ∀ᵐ t ∂μ, φm t ≤ 0 := by
      rw [ae_iff]
      convert hbad using 2
      ext t
      exact not_le
    filter_upwards [hφ_ae, hφm_le] with t hteq htle
    have : φ t ≤ 0 := by rw [hteq]; exact htle
    linarith [this]
  obtain ⟨D, hD_count, hD_sub, hD_dense⟩ :=
    TopologicalSpace.exists_countable_dense_subset U_set
  have hall : ∀ᵐ t ∂μ, ∀ v ∈ D, p (K t v) ≤ p (K t (u t)) :=
    (ae_ball_iff hD_count).mpr fun v hv ↦ hneedle v (hD_sub hv)
  exact hall.mono fun t ht v hv ↦ by
    have hcl : IsClosed {w : U | p (K t w) ≤ p (K t (u t))} :=
      isClosed_le (p.continuous.comp (K t).continuous) continuous_const
    have hmem : v ∈ closure D := by
      have : U_set ⊆ closure D := hD_dense
      exact this hv
    exact closure_minimal (fun w hw ↦ ht w hw) hcl hmem

omit [CompleteSpace E] in
/-- **Strong bang-bang principle and a.e. uniqueness under LaSalle normality.** For any control set
with a countable dense subset `D ⊆ U_set` (in particular any subset of a finite-dimensional or
separable normed space), if a nonzero costate `p` satisfies the a.e. maximum principle and
`IsNormalLTV K T U_set` holds, then every maximizing admissible control takes values in
`ext(U_set)` a.e. and any two maximizing controls for the same costate agree a.e. (adapted from
[hermes1969], Section 13). This differs from the classical theorem by taking the separating
costate `p` directly as a hypothesis. -/
@[main_result, cite hermes1969 "Section 13" (relation := adapted)]
theorem ltv_optimal_control_bang_bang_and_unique
    (K : ℝ → U →L[ℝ] E) (T : ℝ)
    {U_set : Set U} (hnorm : IsNormalLTV K T U_set)
    {p : StrongDual ℝ E} (hp : p ≠ 0)
    (hcomp : IsCompact U_set) (hne : U_set.Nonempty)
    {u₁ u₂ : ℝ → U}
    (hu₁ : IsOpenLoopAdmissible (fun _ ↦ U_set) 0 T u₁)
    (hu₂ : IsOpenLoopAdmissible (fun _ ↦ U_set) 0 T u₂)
    (hmax₁ : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U_set, p (K t v) ≤ p (K t (u₁ t)))
    (hmax₂ : ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ v ∈ U_set, p (K t v) ≤ p (K t (u₂ t))) :
    (∀ᵐ t ∂volume.restrict (Icc 0 T), u₁ t ∈ Set.extremePoints ℝ U_set) ∧
      u₁ =ᵐ[volume.restrict (Icc 0 T)] u₂ := by
  let μ : Measure ℝ := volume.restrict (Icc 0 T)
  let bad : Set ℝ :=
    {t | ∃ v₁ ∈ U_set, ∃ v₂ ∈ U_set, v₁ ≠ v₂ ∧
      (∀ w ∈ U_set, p (K t w) ≤ p (K t v₁)) ∧
      (∀ w ∈ U_set, p (K t w) ≤ p (K t v₂))}
  have hgood : ∀ᵐ t ∂μ, t ∉ bad := by
    rw [ae_iff]
    convert hnorm p hp using 2
    ext t
    simp [bad]
  constructor
  · filter_upwards [hu₁.2, hmax₁, hgood] with t h1m h1max hng
    obtain ⟨v, hv_ext, hv_max⟩ :=
      ltv_hamiltonian_max_extreme_point hne hcomp (p.comp (K t))
    have heq : u₁ t = v := by
      by_contra hne_v
      exact hng ⟨u₁ t, h1m, v, hv_ext.1, hne_v, h1max, hv_max⟩
    rw [heq]
    exact hv_ext
  · filter_upwards [hu₁.2, hu₂.2, hmax₁, hmax₂, hgood] with t h1m h2m h1max h2max hng
    by_contra hne_u
    exact hng ⟨u₁ t, h1m, u₂ t, h2m, hne_u, h1max, h2max⟩

/-- **Uniqueness of bang-bang switching times under normality.** For a scalar box control
`u(t) ∈ [a, b]` with `a < b`, if two piecewise-constant alternating bang-bang controls sharing the
same initial value agree a.e. on `[0, T]`, then their strictly increasing finite lists of switching
times are identical (adapted from [hermes1969], Section 13). This differs from the differential-
equation statement by abstracting the alternating piecewise-constant representation directly. -/
@[main_result, cite hermes1969 "Section 13" (relation := adapted)]
theorem ltv_switching_times_unique_of_normal
    {a b T : ℝ} (hab : a < b)
    {s₁ s₂ : List ℝ}
    (hs₁_sorted : s₁.Pairwise (· < ·)) (hs₂_sorted : s₂.Pairwise (· < ·))
    (hs₁_mem : ∀ t ∈ s₁, t ∈ Ioo 0 T) (hs₂_mem : ∀ t ∈ s₂, t ∈ Ioo 0 T)
    (h_ae : (fun t ↦ if Even (s₁.countP (· ≤ t)) then a else b) =ᵐ[volume.restrict (Icc 0 T)]
      (fun t ↦ if Even (s₂.countP (· ≤ t)) then a else b)) :
    s₁ = s₂ := by
  have hcount : ∀ l : List ℝ, l.Pairwise (· < ·) → (∀ t ∈ l, t ∈ Ioo 0 T) →
      ∀ x ∈ Ico 0 T, ∀ δ > 0, (∀ y ∈ l, y ≤ x ∨ x + δ ≤ y) →
        ∀ t ∈ Ioo x (x + δ), l.countP (· ≤ t) = l.countP (· ≤ x) := by
    intro l _ _ x _ δ _ hgap t ht
    refine List.countP_congr fun y hy ↦ ?_
    rcases hgap y hy with hle | hge
    · simp [hle, le_trans hle (le_of_lt ht.1)]
    · have h1 : ¬ y ≤ t := by linarith [ht.2]
      have h2 : ¬ y ≤ x := by linarith [ht.2, ht.1]
      simp [h1, h2]
  have hmem_parity : ∀ l₁ l₂ : List ℝ,
      l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ t ∈ l₁, t ∈ Ioo 0 T) → (∀ t ∈ l₂, t ∈ Ioo 0 T) →
      ((fun t ↦ if Even (l₁.countP (· ≤ t)) then a else b) =ᵐ[volume.restrict (Icc 0 T)]
        (fun t ↦ if Even (l₂.countP (· ≤ t)) then a else b)) →
      ∀ t ∈ l₁, t ∈ l₂ := by
    intro l₁ l₂ hl1 hl2 h1m h2m hae t ht
    by_contra hnot
    -- Find a small symmetric window `(t - δ, t + δ) ⊆ (0, T)` avoiding all points of
    -- `(l₁.erase t) ∪ l₂`.
    let avoid : Finset ℝ := (l₁.erase t).toFinset ∪ l₂.toFinset
    let gaps : Finset ℝ := avoid.image fun y ↦ |y - t|
    let δ₀ := min t (T - t)
    have ht_ioo : t ∈ Ioo 0 T := h1m t ht
    have hδ₀ : 0 < δ₀ := lt_min ht_ioo.1 (sub_pos.mpr ht_ioo.2)
    have hgap_pos : ∀ y ∈ avoid, 0 < |y - t| := by
      intro y hy
      apply abs_pos.mpr
      apply sub_ne_zero.mpr
      intro hyt
      subst hyt
      rcases Finset.mem_union.mp hy with hy1 | hy2
      · have hnodup : l₁.Nodup := hl1.imp ne_of_lt
        exact (List.Nodup.mem_erase_iff hnodup).mp (List.mem_toFinset.mp hy1) |>.1 rfl
      · exact hnot (List.mem_toFinset.mp hy2)
    let δ := if h : gaps.Nonempty then min δ₀ (gaps.min' h) else δ₀
    have hδ : 0 < δ := by
      by_cases h : gaps.Nonempty
      · simp only [δ, h, dite_true]
        refine lt_min hδ₀ ?_
        obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp (Finset.min'_mem gaps h)
        rw [← hy_eq]
        exact hgap_pos y hy
      · simpa [δ, h] using hδ₀
    have hδ_le_δ₀ : δ ≤ δ₀ := by
      by_cases h : gaps.Nonempty <;> simp [δ, h]
    have hI_sub : ∀ r ∈ Ioo (t - δ) (t + δ), r ∈ Icc 0 T := fun r hr ↦ by
      constructor
      · linarith [hr.1, hδ_le_δ₀, min_le_left t (T - t)]
      · linarith [hr.2, hδ_le_δ₀, min_le_right t (T - t)]
    have havoid_out : ∀ y ∈ avoid, y ≤ t - δ ∨ t + δ ≤ y := by
      intro y hy
      have hge : δ ≤ |y - t| := by
        have hmem_g : |y - t| ∈ gaps := Finset.mem_image.mpr ⟨y, hy, rfl⟩
        have hne_g : gaps.Nonempty := ⟨_, hmem_g⟩
        simp only [δ, hne_g, dite_true]
        exact le_trans (min_le_right _ _) (Finset.min'_le gaps _ hmem_g)
      rcases le_or_gt y t with hle | hgt
      · left; rw [abs_of_nonpos (sub_nonpos.mpr hle)] at hge; linarith
      · right; rw [abs_of_pos (sub_pos.mpr hgt)] at hge; linarith
    -- Parity of `l₂` is constant on `(t - δ, t + δ)`.
    have hl2_const : ∀ r₁ ∈ Ioo (t - δ) (t + δ), ∀ r₂ ∈ Ioo (t - δ) (t + δ),
        l₂.countP (· ≤ r₁) = l₂.countP (· ≤ r₂) := by
      intro r₁ hr₁ r₂ hr₂
      refine List.countP_congr fun y hy ↦ ?_
      rcases havoid_out y (Finset.mem_union_right _ (List.mem_toFinset.mpr hy)) with hle | hge
      · have a1 : y ≤ r₁ := by linarith [hr₁.1]
        have a2 : y ≤ r₂ := by linarith [hr₂.1]
        simp [a1, a2]
      · have a1 : ¬ y ≤ r₁ := by linarith [hr₁.2]
        have a2 : ¬ y ≤ r₂ := by linarith [hr₂.2]
        simp [a1, a2]
    -- Parity of `l₁` jumps by exactly 1 across `t`.
    have hl1_jump : ∀ r₁ ∈ Ioo (t - δ) t, ∀ r₂ ∈ Ioo t (t + δ),
        l₁.countP (· ≤ r₂) = l₁.countP (· ≤ r₁) + 1 := by
      intro r₁ hr₁ r₂ hr₂
      have hnodup : l₁.Nodup := hl1.imp ne_of_lt
      have hperm : l₁.Perm (t :: l₁.erase t) := List.perm_cons_erase ht
      rw [hperm.countP_eq, hperm.countP_eq]
      have h1 : ¬ t ≤ r₁ := by linarith [hr₁.2]
      have h2 : t ≤ r₂ := le_of_lt hr₂.1
      simp only [List.countP_cons, decide_eq_true h2, decide_eq_false h1, ↓reduceIte,
        Bool.false_eq_true]
      have heq_rest : (l₁.erase t).countP (· ≤ r₂) = (l₁.erase t).countP (· ≤ r₁) := by
        refine List.countP_congr fun y hy ↦ ?_
        rcases havoid_out y (Finset.mem_union_left _ (List.mem_toFinset.mpr hy)) with hle | hge
        · simp [show y ≤ r₂ by linarith [hr₂.1, hr₁.1], show y ≤ r₁ by linarith [hr₁.1]]
        · simp [show ¬ y ≤ r₂ by linarith [hr₂.2], show ¬ y ≤ r₁ by linarith [hr₁.2]]
      omega
    -- Pick a point in `(t - δ, t)` and a point in `(t, t + δ)` where `hae` holds.
    have hpos_L : 0 < volume (Ioo (t - δ) t) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hpos_R : 0 < volume (Ioo t (t + δ)) := by
      rw [Real.volume_Ioo]; exact ENNReal.ofReal_pos.mpr (by linarith)
    have hae_L : ∀ᵐ r ∂volume.restrict (Ioo (t - δ) t),
        (if Even (l₁.countP (· ≤ r)) then a else b) =
          (if Even (l₂.countP (· ≤ r)) then a else b) :=
      ae_restrict_of_ae_restrict_of_subset (fun r hr ↦ hI_sub r ⟨hr.1, lt_trans hr.2 (by linarith)⟩)
        hae
    have hae_R : ∀ᵐ r ∂volume.restrict (Ioo t (t + δ)),
        (if Even (l₁.countP (· ≤ r)) then a else b) =
          (if Even (l₂.countP (· ≤ r)) then a else b) :=
      ae_restrict_of_ae_restrict_of_subset (fun r hr ↦ hI_sub r ⟨lt_trans (by linarith) hr.1, hr.2⟩)
        hae
    have hex_L : ∃ r₁ ∈ Ioo (t - δ) t,
        (if Even (l₁.countP (· ≤ r₁)) then a else b) =
          (if Even (l₂.countP (· ≤ r₁)) then a else b) := by
      have : NeZero (volume.restrict (Ioo (t - δ) t)) :=
        ⟨fun h0 ↦ ne_of_gt hpos_L (by simpa [Measure.restrict_eq_zero] using h0)⟩
      exact (hae_L.and (ae_restrict_mem measurableSet_Ioo)).exists.imp fun r ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    have hex_R : ∃ r₂ ∈ Ioo t (t + δ),
        (if Even (l₁.countP (· ≤ r₂)) then a else b) =
          (if Even (l₂.countP (· ≤ r₂)) then a else b) := by
      have : NeZero (volume.restrict (Ioo t (t + δ))) :=
        ⟨fun h0 ↦ ne_of_gt hpos_R (by simpa [Measure.restrict_eq_zero] using h0)⟩
      exact (hae_R.and (ae_restrict_mem measurableSet_Ioo)).exists.imp fun r ⟨h1, h2⟩ ↦ ⟨h2, h1⟩
    obtain ⟨r₁, hr₁, heq₁⟩ := hex_L
    obtain ⟨r₂, hr₂, heq₂⟩ := hex_R
    have hpar_eq : Even (l₁.countP (· ≤ r₁)) ↔ Even (l₂.countP (· ≤ r₁)) := by
      by_cases h1 : Even (l₁.countP (· ≤ r₁)) <;> by_cases h2 : Even (l₂.countP (· ≤ r₁))
      · exact iff_of_true h1 h2
      · simp only [h1, h2, ↓reduceIte] at heq₁; exact absurd heq₁ (ne_of_lt hab)
      · simp only [h1, h2, ↓reduceIte] at heq₁; exact absurd heq₁ (ne_of_gt hab)
      · exact iff_of_false h1 h2
    have hpar_eq₂ : Even (l₁.countP (· ≤ r₂)) ↔ Even (l₂.countP (· ≤ r₂)) := by
      by_cases h1 : Even (l₁.countP (· ≤ r₂)) <;> by_cases h2 : Even (l₂.countP (· ≤ r₂))
      · exact iff_of_true h1 h2
      · simp only [h1, h2, ↓reduceIte] at heq₂; exact absurd heq₂ (ne_of_lt hab)
      · simp only [h1, h2, ↓reduceIte] at heq₂; exact absurd heq₂ (ne_of_gt hab)
      · exact iff_of_false h1 h2
    have hc2 := hl2_const r₁ ⟨hr₁.1, lt_trans hr₁.2 (by linarith)⟩
      r₂ ⟨lt_trans (by linarith) hr₂.1, hr₂.2⟩
    have hjump := hl1_jump r₁ hr₁ r₂ hr₂
    rw [hc2] at hpar_eq
    have hsame : Even (l₁.countP (· ≤ r₁)) ↔ Even (l₁.countP (· ≤ r₂)) :=
      hpar_eq.trans hpar_eq₂.symm
    rw [hjump, Nat.even_add_one] at hsame
    exact (by tauto : ¬ (Even (l₁.countP (· ≤ r₁)) ↔ ¬ Even (l₁.countP (· ≤ r₁)))) hsame
  have h12 : ∀ t ∈ s₁, t ∈ s₂ := hmem_parity s₁ s₂ hs₁_sorted hs₂_sorted hs₁_mem hs₂_mem h_ae
  have h21 : ∀ t ∈ s₂, t ∈ s₁ :=
    hmem_parity s₂ s₁ hs₂_sorted hs₁_sorted hs₂_mem hs₁_mem h_ae.symm
  have huniq : ∀ l₁ l₂ : List ℝ, l₁.Pairwise (· < ·) → l₂.Pairwise (· < ·) →
      (∀ t ∈ l₁, t ∈ l₂) → (∀ t ∈ l₂, t ∈ l₁) → l₁ = l₂ := by
    intro l₁
    induction l₁ with
    | nil =>
      intro l₂ _ _ _ h21'
      cases l₂ with
      | nil => rfl
      | cons y _ => exact absurd (h21' y (by simp)) (by simp)
    | cons x xs ih =>
      intro l₂ h1 h2 h12' h21'
      cases l₂ with
      | nil => exact absurd (h12' x (by simp)) (by simp)
      | cons y ys =>
        have hxy : x = y := by
          rcases lt_trichotomy x y with hlt | heq | hgt
          · have hx_in : x ∈ y :: ys := h12' x (by simp)
            rcases List.mem_cons.mp hx_in with h | h
            · linarith
            · linarith [(List.pairwise_cons.mp h2).1 x h]
          · exact heq
          · have hy_in : y ∈ x :: xs := h21' y (by simp)
            rcases List.mem_cons.mp hy_in with h | h
            · linarith
            · linarith [(List.pairwise_cons.mp h1).1 y h]
        subst hxy
        congr 1
        refine ih ys (List.pairwise_cons.mp h1).2 (List.pairwise_cons.mp h2).2
          (fun t ht ↦ ?_) (fun t ht ↦ ?_)
        · rcases List.mem_cons.mp (h12' t (by simp [ht])) with rfl | h
          · exact absurd ((List.pairwise_cons.mp h1).1 t ht) (lt_irrefl _)
          · exact h
        · rcases List.mem_cons.mp (h21' t (by simp [ht])) with rfl | h
          · exact absurd ((List.pairwise_cons.mp h2).1 t ht) (lt_irrefl _)
          · exact h
  exact huniq s₁ s₂ hs₁_sorted hs₂_sorted h12 h21

/-- **Feldbaum–Rolle bound on zeros of exponential polynomials.** A nontrivial real linear
combination `t ↦ ∑ i : Fin n, c i * exp (λ i * t)` with strictly increasing exponents
`λ 0 < λ 1 < ⋯ < λ (n - 1)` has strictly fewer than `n` real zeros (adapted from [hermes1969],
Section 16). This differs from the matrix-exponential normality corollary by stating the bound
directly for scalar exponential sums. -/
@[main_result, cite hermes1969 "Section 16" (relation := adapted)]
theorem exp_sum_zeros_card_lt :
    ∀ {n : ℕ} (lam c : Fin n → ℝ), StrictMono lam → (∃ i, c i ≠ 0) →
      ∀ (S : Finset ℝ), (∀ t ∈ S, ∑ i, c i * Real.exp (lam i * t) = 0) →
        S.card < n
  | 0, _, _, _, ⟨i, _⟩, _, _ => Fin.elim0 i
  | 1, lam, c, _, ⟨i, hci⟩, S, hS => by
    have h0 : i = 0 := Fin.eq_zero i
    subst h0
    by_contra h
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨t, ht⟩ := hne
    have hzero := hS t ht
    simp only [Fin.sum_univ_one, mul_eq_zero, Real.exp_ne_zero, or_false] at hzero
    exact hci hzero
  | n + 2, lam, c, hlam, hc, S, hS => by
    -- Factor out `exp (lam 0 * t)` so the leading exponent becomes 0, then differentiate!
    let lam' : Fin (n + 1) → ℝ := fun j ↦ lam j.succ - lam 0
    let c' : Fin (n + 1) → ℝ := fun j ↦ c j.succ * lam' j
    have hlam'_mono : StrictMono lam' := fun i j hij ↦
      sub_lt_sub_right (hlam (Fin.succ_lt_succ_iff.mpr hij)) (lam 0)
    have hlam'_pos : ∀ j, 0 < lam' j := fun j ↦ sub_pos.mpr (hlam (Fin.succ_pos j))
    let f : ℝ → ℝ := fun t ↦ c 0 + ∑ j : Fin (n + 1), c j.succ * Real.exp (lam' j * t)
    have hf_eq : ∀ t, f t =
        Real.exp (-lam 0 * t) * ∑ i : Fin (n + 2), c i * Real.exp (lam i * t) := by
      intro t
      rw [Fin.sum_univ_succ, mul_add, Finset.mul_sum]
      simp only [f]
      congr 1
      · rw [← mul_assoc, mul_comm _ (c 0), mul_assoc, ← Real.exp_add]
        simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← mul_assoc, mul_comm _ (c j.succ), mul_assoc, ← Real.exp_add]
        congr 2; simp only [lam']; ring
    have hf_zero : ∀ t ∈ S, f t = 0 := fun t ht ↦ by rw [hf_eq, hS t ht, mul_zero]
    by_cases hsucc_zero : ∀ j : Fin (n + 1), c j.succ = 0
    · obtain ⟨i, hci⟩ := hc
      have hc0 : c 0 ≠ 0 := by
        cases i using Fin.cases with
        | zero => exact hci
        | succ j => exact absurd (hsucc_zero j) hci
      by_contra h
      obtain ⟨t, ht⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
      have hzt := hf_zero t ht
      simp only [f, hsucc_zero, zero_mul, Finset.sum_const_zero, add_zero] at hzt
      exact hc0 hzt
    · push Not at hsucc_zero
      obtain ⟨j₀, hj₀⟩ := hsucc_zero
      have hc'_ne : ∃ j, c' j ≠ 0 := ⟨j₀, mul_ne_zero hj₀ (ne_of_gt (hlam'_pos j₀))⟩
      have hf_deriv : ∀ t, HasDerivAt f (∑ j : Fin (n + 1), c' j * Real.exp (lam' j * t)) t := by
        intro t
        have h1 : HasDerivAt (fun _ : ℝ ↦ c 0) 0 t := hasDerivAt_const t (c 0)
        have h2 : HasDerivAt (fun s : ℝ ↦ ∑ j : Fin (n + 1), c j.succ * Real.exp (lam' j * s))
            (∑ j : Fin (n + 1), c' j * Real.exp (lam' j * t)) t := by
          have hterm : ∀ j ∈ (Finset.univ : Finset (Fin (n + 1))),
              HasDerivAt (fun s : ℝ ↦ c j.succ * Real.exp (lam' j * s))
                (c' j * Real.exp (lam' j * t)) t := by
            intro j _
            have hlin : HasDerivAt (fun s : ℝ ↦ lam' j * s) (lam' j) t := by
              simpa using (hasDerivAt_id t).const_mul (lam' j)
            simpa [c', mul_assoc, mul_comm, mul_left_comm] using
              (hlin.exp).const_mul (c j.succ)
          exact HasDerivAt.fun_sum hterm
        simpa [f] using h1.fun_add h2
      by_contra hge
      push Not at hge
      let L : List ℝ := S.sort (· ≤ ·)
      have hL_len : L.length = S.card := Finset.length_sort _
      have hL_nodup : L.Nodup := Finset.sort_nodup S (· ≤ ·)
      have hL_sorted : L.Pairwise (· < ·) := by
        have hle := Finset.pairwise_sort S (· ≤ ·)
        have hne := List.pairwise_iff_get.mp hL_nodup
        rw [List.pairwise_iff_get] at hle ⊢
        intro i j hij
        exact lt_of_le_of_ne (hle i j hij) (hne i j hij)
      have hL_mem : ∀ t ∈ L, t ∈ S := fun t ht ↦ (Finset.mem_sort _).mp ht
      let pts : Fin (n + 2) → ℝ := fun k ↦ L.get ⟨k.val, by omega⟩
      have hpts_mono : StrictMono pts := fun i j hij ↦
        List.pairwise_iff_get.mp hL_sorted ⟨i.val, by omega⟩ ⟨j.val, by omega⟩ hij
      have hrolle : ∀ k : Fin (n + 1), ∃ r ∈ Ioo (pts k.castSucc) (pts k.succ),
          ∑ j : Fin (n + 1), c' j * Real.exp (lam' j * r) = 0 := by
        intro k
        have hlt : pts k.castSucc < pts k.succ := hpts_mono (Fin.castSucc_lt_succ (i := k))
        have hfa : f (pts k.castSucc) = 0 := hf_zero _ (hL_mem _ (List.get_mem _ _))
        have hfb : f (pts k.succ) = 0 := hf_zero _ (hL_mem _ (List.get_mem _ _))
        have hcont : ContinuousOn f (Icc (pts k.castSucc) (pts k.succ)) :=
          (continuous_iff_continuousAt.mpr fun t ↦ (hf_deriv t).continuousAt).continuousOn
        obtain ⟨r, hr, hfr⟩ := exists_hasDerivAt_eq_zero hlt hcont (hfa.trans hfb.symm)
          (fun r _ ↦ hf_deriv r)
        exact ⟨r, hr, hfr⟩
      choose r hr_ioo hr_zero using hrolle
      have hr_inj : Function.Injective r := by
        intro i j hij
        by_contra hne
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · have h1 := (hr_ioo i).2
          have h2 := (hr_ioo j).1
          have h3 : pts i.succ ≤ pts j.castSucc :=
            hpts_mono.monotone (show i.succ ≤ j.castSucc by simp [Fin.le_iff_val_le_val]; omega)
          linarith
        · have h1 := (hr_ioo j).2
          have h2 := (hr_ioo i).1
          have h3 : pts j.succ ≤ pts i.castSucc :=
            hpts_mono.monotone (show j.succ ≤ i.castSucc by simp [Fin.le_iff_val_le_val]; omega)
          linarith
      let S' : Finset ℝ := Finset.univ.image r
      have hS'_card : S'.card = n + 1 := by
        rw [Finset.card_image_of_injective _ hr_inj, Finset.card_univ, Fintype.card_fin]
      have hS'_lt := exp_sum_zeros_card_lt lam' c' hlam'_mono hc'_ne S' (by
        intro t ht
        obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp ht
        exact hr_zero k)
      omega

end NormalityAndUniqueness

end OptimalControl
end OptimizationDynamics
