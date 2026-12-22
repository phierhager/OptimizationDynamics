/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Topology.Semicontinuity.Hemicontinuity
import OptimizationDynamics.Foundations.Analysis.ODE.Caratheodory.WellPosed
public import OptimizationDynamics.Foundations.Analysis.ODE.ForwardInvariance
public import OptimizationDynamics.OptimalControl.OpenLoop
import OptimizationDynamics.Foundations.Analysis.ODE.InclusionViability
import OptimizationDynamics.Foundations.MeasureTheory.Integral.BanachAumann

/-! # State and control constraints in continuous-time optimal control

Continuous-time state-constraint forward invariance and controlled viability theorems on Banach,
Hilbert, and finite-dimensional normed spaces, upgrading roadmap item **13.04** beyond discrete
state-dependent action sets:

## Main results
- `OptimizationDynamics.OptimalControl.state_constrained_control_invariance_hilbert`: contingent
  cone forward invariance for controlled Carathéodory systems on arbitrary closed subsets of real
  Hilbert spaces.
- `OptimizationDynamics.OptimalControl.state_constrained_control_invariance_barrier`: nonsmooth
  Clarke barrier forward invariance for controlled Carathéodory systems on arbitrary real Banach
  spaces.
- `OptimizationDynamics.OptimalControl.state_constrained_control_invariance_bony_brezis`:
  Bony–Brezis proximal outer-normal forward invariance on closed proximinal subsets of arbitrary
  real Hilbert spaces.
- `OptimizationDynamics.OptimalControl.exists_viable_state_constrained_control`: global viable
  trajectory and Borel-measurable admissible control synthesis via Aubin–Cellina viability and
  Filippov measurable selection.
- `OptimizationDynamics.OptimalControl.exists_viable_control_iff_tangency`: exact tangency
  characterization of global state-and-control viability.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set OptimizationDynamics.VariationalAnalysis
open scoped Topology InnerProductSpace

namespace OptimizationDynamics.OptimalControl

section Invariance

variable {E H U : Type*} [MeasurableSpace U]

/-- **State-constrained control invariance on arbitrary Hilbert spaces.** Let `K` be any closed
subset (no convexity, boundedness, or finite dimension assumed) of a real Hilbert space `H`, and
let `S : ControlledCaratheodorySystem H U` be driven by an admissible open-loop control `u`. If
`S.f t p (u t) ∈ posTangentConeAt K p` for a.e. `t ∈ [S.a, S.b]` and all `p ∈ K`, then every
trajectory initialized at `x₀ ∈ K` remains in `K` throughout `[S.a, S.b]`.
Adapted from [clarke1998] (differs from the autonomous ODE statement by treating nonautonomous
controlled Carathéodory trajectories on arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Hilbert-space contingent invariance for controlled systems"
  (relation := adapted)]
theorem state_constrained_control_invariance_hilbert
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ControlledCaratheodorySystem H U) {K : Set H} (hK : IsClosed K)
    {x₀ : H} (hx₀ : x₀ ∈ K) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (htan : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ p ∈ K, S.f t p (u t) ∈ posTangentConeAt K p) :
    ∀ t ∈ Icc S.a S.b, S.state x₀ hu t ∈ K := by
  have hk_int : IntervalIntegrable S.k volume S.a S.b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le S.hab).mpr S.hk_int
  refine ODE.mem_closed_of_ac_ae_tangent_lipschitz_hilbert hK S.hab
    (S.state_absolutelyContinuousOnInterval x₀ hu) hk_int S.hk_nn
    (by simpa only [S.state_initial] using hx₀) ?_
  filter_upwards [S.state_ae_hasDerivAt x₀ hu, htan, S.hf_lip, hu.2] with t hder ht hlip htu
  refine ⟨S.f t (S.state x₀ hu t) (u t), hder, fun p hp ↦ ⟨S.f t p (u t), ht p hp, ?_⟩⟩
  exact hlip (u t) htu (S.state x₀ hu t) p

/-- **Nonsmooth Clarke barrier invariance for state-constrained control on Banach spaces.** On an
arbitrary real Banach space `E` (no inner product, compactness, or finite dimension assumed), let
`h : E → ℝ` be a locally Lipschitz barrier and `m : ℝ → ℝ` be interval-integrable on
`[S.a, S.b]`.
If `clarkeDirDeriv h x (S.f t x (u t)) ≤ m t * h x` holds a.e. on `[S.a, S.b]` for all `x` with
`0 < h x`, then any trajectory starting in `{x | h x ≤ 0}` stays in `{x | h x ≤ 0}`.
Adapted from [clarke1998] (differs from the autonomous ODE barrier theorem by treating
nonautonomous controlled Carathéodory trajectories on arbitrary real Banach spaces). -/
@[main_result, cite clarke1998 "Clarke barrier invariance for controlled systems"
  (relation := adapted)]
theorem state_constrained_control_invariance_barrier
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (S : ControlledCaratheodorySystem E U) {h : E → ℝ} (hh_loc : LocallyLipschitz h)
    {m : ℝ → ℝ} (hm : IntervalIntegrable m volume S.a S.b)
    {x₀ : E} (hx₀ : h x₀ ≤ 0) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hbar : ∀ᵐ t ∂volume.restrict (Icc S.a S.b), ∀ x, 0 < h x →
      clarkeDirDeriv h x (S.f t x (u t)) ≤ ((m t * h x : ℝ) : EReal)) :
    ∀ t ∈ Icc S.a S.b, h (S.state x₀ hu t) ≤ 0 := by
  refine ODE.sublevel_invariant_of_clarke_barrier S.hab hh_loc
    (S.state_absolutelyContinuousOnInterval x₀ hu) hm
    (by simpa only [S.state_initial] using hx₀) ?_
  filter_upwards [S.state_ae_hasDerivAt x₀ hu, hbar] with t hder ht
  exact ⟨S.f t (S.state x₀ hu t) (u t), hder, ht (S.state x₀ hu t)⟩

/-- Extend a finite-interval Carathéodory–Lipschitz vector field by zero outside `[a, b]` to
obtain a globally defined locally Carathéodory–Lipschitz vector field. -/
private theorem isLocallyCaratheodoryLipschitz_indicator_Icc
    [NormedAddCommGroup E]
    {f : ℝ → E → E} {a b : ℝ} {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn f a b k) :
    ODE.IsLocallyCaratheodoryLipschitz
      (fun t x ↦ (Icc a b).indicator (fun r ↦ f r x) t)
      ((Icc a b).indicator k) := by
  have hk_int : Integrable ((Icc a b).indicator k) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.2.1
  have hf0_int : Integrable ((Icc a b).indicator (fun r ↦ f r 0)) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr hf.2.2.2.2.1
  refine ⟨hk_int.locallyIntegrable, ?_, ?_, hf0_int.locallyIntegrable, ?_⟩
  · have h := (ae_restrict_iff' measurableSet_Icc).mp hf.2.2.1
    filter_upwards [h] with t ht
    by_cases hmem : t ∈ Icc a b
    · simpa [Set.indicator_of_mem hmem] using ht hmem
    · simp [Set.indicator_of_notMem hmem]
  · intro x
    exact (aestronglyMeasurable_indicator_iff measurableSet_Icc).mpr (hf.2.2.2.1 x)
  · have h := (ae_restrict_iff' measurableSet_Icc).mp hf.2.2.2.2.2
    filter_upwards [h] with t ht x y
    by_cases hmem : t ∈ Icc a b
    · simpa [Set.indicator_of_mem hmem] using ht hmem x y
    · simp [Set.indicator_of_notMem hmem]

/-- **Bony–Brezis proximal outer-normal invariance for state-constrained control.** Let `K` be a
closed proximinal subset (e.g. any closed convex set in an arbitrary real Hilbert space, or any
closed set in a finite-dimensional Hilbert space). If `⟪n, S.f t p (u t)⟫_ℝ ≤ 0` holds a.e.
on `[S.a, S.b]` for every `p ∈ K` and `n ∈ ODE.proximalNormalCone K p`, then `S.state x₀ hu`
stays in `K` throughout `[S.a, S.b]`.
Adapted from [clarke1998] (differs from the autonomous ODE criterion by treating nonautonomous
controlled Carathéodory systems on closed proximinal sets in arbitrary real Hilbert spaces). -/
@[main_result, cite clarke1998 "Bony-Brezis invariance for controlled systems"
  (relation := adapted)]
theorem state_constrained_control_invariance_bony_brezis
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (S : ControlledCaratheodorySystem H U) {K : Set H} (hK : IsClosed K)
    (hprox : ∀ x : H, K.Nonempty → ∃ p ∈ K, Metric.infDist x K = dist x p)
    {x₀ : H} (hx₀ : x₀ ∈ K) {u : ℝ → U}
    (hu : IsOpenLoopAdmissible S.admissible S.a S.b u)
    (hnorm : ∀ᵐ t ∂volume.restrict (Icc S.a S.b),
      ∀ p ∈ K, ∀ n ∈ ODE.proximalNormalCone K p, ⟪n, S.f t p (u t)⟫_ℝ ≤ 0) :
    ∀ t ∈ Icc S.a S.b, S.state x₀ hu t ∈ K := by
  let fext : ℝ → H → H := fun t x ↦ (Icc S.a S.b).indicator (fun r ↦ S.f r x (u r)) t
  let kext : ℝ → ℝ := (Icc S.a S.b).indicator S.k
  have hloc : ODE.IsLocallyCaratheodoryLipschitz fext kext :=
    isLocallyCaratheodoryLipschitz_indicator_Icc (S.isCaratheodoryLipschitzOn hu)
  have hnorm_ext : ∀ᵐ r ∂volume.restrict (Ici S.a),
      ∀ p ∈ K, ∀ n ∈ ODE.proximalNormalCone K p, ⟪n, fext r p⟫_ℝ ≤ 0 := by
    have h := (ae_restrict_iff' measurableSet_Icc).mp hnorm
    refine ae_restrict_of_ae ?_
    filter_upwards [h] with r hr p hp n hn
    by_cases hmem : r ∈ Icc S.a S.b
    · simpa [fext, Set.indicator_of_mem hmem] using hr hmem p hp n hn
    · simp [fext, Set.indicator_of_notMem hmem]
  have heq : EqOn (S.state x₀ hu) (fun t ↦ hloc.evolution S.a x₀ t) (Icc S.a S.b) := by
    have h1 := (hloc.on_Icc S.hab).eqOn_forwardSol_of_ae_hasDerivAt
      (S.state_absolutelyContinuousOnInterval x₀ hu)
      (by
        filter_upwards [S.state_ae_hasDerivAt x₀ hu, ae_restrict_mem measurableSet_Icc]
          with r hder hmem
        simpa [fext, Set.indicator_of_mem hmem] using hder)
      (S.state_initial x₀ hu)
    have h2 := (hloc.on_Icc S.hab).eqOn_forwardSol_of_ae_hasDerivAt
      (hloc.absolutelyContinuousOnInterval_evolution S.a x₀ S.a S.b)
      (hloc.ae_hasDerivAt_evolution S.a x₀ S.a S.b)
      (hloc.evolution_initial S.a x₀)
    exact h1.trans h2.symm
  intro t ht
  rw [heq ht]
  exact hloc.evolution_mapsTo_closed_of_bony_brezis hK hprox ht.1 hnorm_ext hx₀

end Invariance

section ControlledViability

private theorem upperHemicontinuous_image_compact
    {E U : Type*} [TopologicalSpace E] [TopologicalSpace U]
    {U_ad : Set U} (hU_compact : IsCompact U_ad)
    {f : E × U → E} (hf_cont : Continuous f) :
    UpperHemicontinuous (fun x ↦ (fun u ↦ f (x, u)) '' U_ad) := by
  intro x
  refine UpperHemicontinuousAt.of_forall_isOpen fun V hV hsub ↦ ?_
  have hcover : ∀ u ∈ U_ad, ∃ WO : Set E × Set U,
      IsOpen WO.1 ∧ IsOpen WO.2 ∧ x ∈ WO.1 ∧ u ∈ WO.2 ∧
        ∀ x' ∈ WO.1, ∀ u' ∈ WO.2, f (x', u') ∈ V := by
    intro u hu
    have hmem : (x, u) ∈ f ⁻¹' V := hsub ⟨u, hu, rfl⟩
    obtain ⟨W, O, hWo, hOo, hxW, huO, hWO⟩ :=
      isOpen_prod_iff.mp (hV.preimage hf_cont) x u hmem
    exact ⟨⟨W, O⟩, hWo, hOo, hxW, huO, fun x' hx' u' hu' ↦ hWO ⟨hx', hu'⟩⟩
  classical
  let pick (u : U) : Set E × Set U :=
    if hu : u ∈ U_ad then (hcover u hu).choose else (univ, univ)
  have hpick_spec {u : U} (hu : u ∈ U_ad) :
      IsOpen (pick u).1 ∧ IsOpen (pick u).2 ∧ x ∈ (pick u).1 ∧ u ∈ (pick u).2 ∧
        ∀ x' ∈ (pick u).1, ∀ u' ∈ (pick u).2, f (x', u') ∈ V := by
    simpa [pick, hu] using (hcover u hu).choose_spec
  obtain ⟨t, ht_sub, ht_fin, ht_cov⟩ := hU_compact.elim_finite_subcover_image
    (b := U_ad) (c := fun u ↦ (pick u).2)
    (fun u hu ↦ (hpick_spec hu).2.1)
    (fun u hu ↦ mem_iUnion₂.mpr ⟨u, hu, (hpick_spec hu).2.2.2.1⟩)
  let W : Set E := ⋂ u ∈ ht_fin.toFinset, (pick u).1
  have hW_open : IsOpen W := isOpen_biInter_finset fun u hu ↦
    (hpick_spec (ht_sub (ht_fin.mem_toFinset.mp hu))).1
  have hxW : x ∈ W := mem_iInter₂.mpr fun u hu ↦
    (hpick_spec (ht_sub (ht_fin.mem_toFinset.mp hu))).2.2.1
  filter_upwards [hW_open.mem_nhds hxW] with x' hx' y hy
  obtain ⟨u', hu', rfl⟩ := hy
  obtain ⟨u, hut, hu'O⟩ := mem_iUnion₂.mp (ht_cov hu')
  exact (hpick_spec (ht_sub hut)).2.2.2.2 x'
    (mem_iInter₂.mp hx' u (ht_fin.mem_toFinset.mpr hut)) u' hu'O

private theorem isMarchaudMap_of_control
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    {U_ad : Set U} (hU_compact : IsCompact U_ad) (hU_ne : U_ad.Nonempty)
    {f : E × U → E} (hf_cont : Continuous f)
    (hf_conv : ∀ x, Convex ℝ ((fun u ↦ f (x, u)) '' U_ad))
    (hf_growth : ∃ C : NNReal,
      ∀ x, ∀ u ∈ U_ad, ‖f (x, u)‖ ≤ (C : ℝ) * (1 + ‖x‖)) :
    ODE.IsMarchaudMap (fun x ↦ (fun u ↦ f (x, u)) '' U_ad) where
  nonempty x := hU_ne.image _
  convex := hf_conv
  isCompact x := hU_compact.image (hf_cont.comp (continuous_const.prodMk continuous_id))
  upperHemicontinuous := upperHemicontinuous_image_compact hU_compact hf_cont
  linearGrowth := by
    obtain ⟨C, hC⟩ := hf_growth
    refine ⟨C, fun x v hv ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hv
    exact hC x u hu

/-- **State-constrained viability and measurable control synthesis (Aubin–Cellina + Filippov).**
Let `K` be any closed subset (no convexity, boundedness, or interior assumed) of a
finite-dimensional real normed space `E`, let `U` be a Polish Borel control space with a nonempty
compact admissible set `U_ad ⊆ U`, and let `f : E × U → E` be jointly continuous with linear
growth on `E × U_ad` and convex velocity sets `f(x, U_ad)`. If the controlled Bouligand tangency
condition `∀ x ∈ K, ∃ u ∈ U_ad, f (x, u) ∈ posTangentConeAt K x` holds, then from every
`x₀ ∈ K`
there exist a global viable locally Lipschitz trajectory `γ : ℝ → E` and a Borel-measurable
control `u : ℝ → U` taking values in `U_ad` everywhere such that `γ' t = f (γ t, u t)` a.e. on
`[0, ∞)`.
Adapted from [aubin1984] (differs from the differential-inclusion viability statement by
synthesizing a globally Borel-measurable admissible control via [filippov1967]). -/
@[main_result, cite aubin1984 "Controlled viability via Aubin-Cellina and Filippov selection"
  (relation := adapted)]
theorem exists_viable_state_constrained_control
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {K : Set E} (hK : IsClosed K)
    {U_ad : Set U} (hU_compact : IsCompact U_ad) (hU_ne : U_ad.Nonempty)
    {f : E × U → E} (hf_cont : Continuous f)
    (hf_conv : ∀ x, Convex ℝ ((fun u ↦ f (x, u)) '' U_ad))
    (hf_growth : ∃ C : NNReal,
      ∀ x, ∀ u ∈ U_ad, ‖f (x, u)‖ ≤ (C : ℝ) * (1 + ‖x‖))
    (htan : ∀ x ∈ K, ∃ u ∈ U_ad, f (x, u) ∈ posTangentConeAt K x)
    {x₀ : E} (hx₀ : x₀ ∈ K) :
    ∃ (γ : ℝ → E) (u : ℝ → U),
      γ 0 = x₀ ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
      (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
      Measurable u ∧ (∀ t, u t ∈ U_ad) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt γ (f (γ t, u t)) t := by
  let F : E → Set E := fun x ↦ (fun u ↦ f (x, u)) '' U_ad
  have hF : ODE.IsMarchaudMap F := isMarchaudMap_of_control hU_compact hU_ne hf_cont hf_conv
    hf_growth
  have htanF : ∀ x ∈ K, (F x ∩ posTangentConeAt K x).Nonempty := fun x hx ↦ by
    obtain ⟨u, hu, htu⟩ := htan x hx
    exact ⟨f (x, u), ⟨u, hu, rfl⟩, htu⟩
  obtain ⟨γ, hγ0, hγK, hγAC, hγLip, hγDer⟩ :=
    hF.exists_global_viable_solution hK htanF hx₀
  -- Build a measurable full-measure subset `G ⊆ Ici 0` where `deriv γ t ∈ F (γ t)`.
  have hgood_ae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)),
      HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F (γ t) := by
    filter_upwards [hγDer] with t ⟨v, hv, hvF⟩
    have heq : deriv γ t = v := hv.deriv
    exact ⟨heq ▸ hv, heq ▸ hvF⟩
  have hbad_null :
      volume (Ici (0 : ℝ) \
        {t | HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F (γ t)}) = 0 := by
    have := (ae_restrict_iff' measurableSet_Ici).mp hgood_ae
    rw [ae_iff] at this
    convert this using 2
    ext t
    simp only [Set.mem_sdiff, mem_ofPred_eq, not_imp]
  obtain ⟨B, hbad_sub, hB_meas, hB_null⟩ := exists_measurable_superset_of_null hbad_null
  let G : Set ℝ := Ici (0 : ℝ) \ B
  have hG_meas : MeasurableSet G := measurableSet_Ici.diff hB_meas
  have hG_good : ∀ t ∈ G, HasDerivAt γ (deriv γ t) t ∧ deriv γ t ∈ F (γ t) := by
    intro t ht
    by_contra hnot
    exact ht.2 (hbad_sub ⟨ht.1, hnot⟩)
  -- `γ` is continuous on `[0, ∞)`; extend continuously from `[0, ∞)` to `ℝ` via `max t 0`.
  have hγ_contOn : ContinuousOn γ (Ici (0 : ℝ)) := fun t ht ↦ by
    have ht0_le : (0 : ℝ) ≤ t := ht
    have hcont : ContinuousOn γ (Icc 0 (t + 1)) := by
      have h0 : (0 : ℝ) ≤ t + 1 := by linarith
      simpa [uIcc_of_le h0] using (hγAC (t + 1) h0).continuousOn
    by_cases ht0 : t = 0
    · subst ht0
      refine (hcont.continuousWithinAt ⟨le_rfl, by norm_num⟩).mono_of_mem_nhdsWithin ?_
      exact Filter.mem_of_superset (inter_mem_nhdsWithin _ (Iio_mem_nhds zero_lt_one))
        fun r hr ↦ ⟨hr.1, by have : r < 1 := hr.2; linarith⟩
    · have htpos : 0 < t := lt_of_le_of_ne ht0_le (Ne.symm ht0)
      exact (hcont.continuousAt (Icc_mem_nhds htpos (by linarith))).continuousWithinAt
  let γext : ℝ → E := fun t ↦ γ (max t 0)
  have hγext_cont : Continuous γext :=
    hγ_contOn.comp_continuous (continuous_id.max continuous_const) fun t ↦ le_max_right t 0
  have hγext_eq : ∀ t ∈ Ici (0 : ℝ), γext t = γ t := fun t ht ↦ by
    simp [γext, max_eq_left ht]
  -- Define a globally measurable target velocity `y : ℝ → E` lying in `F (γext t)` everywhere.
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  obtain ⟨u₀, hu₀⟩ := hU_ne
  classical
  let y : ℝ → E := fun t ↦ if t ∈ G then deriv γ t else f (γext t, u₀)
  have hy_meas : Measurable y := by
    have h_deriv_meas : Measurable (fun t : ℝ ↦ deriv γ t) := measurable_deriv γ
    have h_fb_meas : Measurable (fun t : ℝ ↦ f (γext t, u₀)) :=
      (hf_cont.comp (hγext_cont.prodMk continuous_const)).measurable
    exact Measurable.ite hG_meas h_deriv_meas h_fb_meas
  have hy_mem : ∀ t : ℝ, y t ∈ (fun u ↦ f (γext t, u)) '' U_ad := by
    intro t
    by_cases ht : t ∈ G
    · simp only [y, ht, ↓reduceIte, hγext_eq t ht.1]
      exact (hG_good t ht).2
    · simp only [y, ht, ↓reduceIte]
      exact ⟨u₀, hu₀, rfl⟩
  -- Apply Filippov's measurable selection theorem for compactly contained fibers.
  have hf_tmeas : ∀ u : U, Measurable fun t : ℝ ↦ f (γext t, u) := fun u ↦
    (hf_cont.comp (hγext_cont.prodMk continuous_const)).measurable
  have hf_ucont : ∀ t : ℝ, Continuous fun u : U ↦ f (γext t, u) := fun t ↦
    hf_cont.comp (continuous_const.prodMk continuous_id)
  obtain ⟨u, hu_meas, hu_spec⟩ :=
    Correspondence.filippov_measurable_selection_of_compact
      (Ω := ℝ) (X := U) (Y := E) (M := fun _ ↦ U_ad)
      (fun _ ↦ hU_compact.isClosed) (fun _ ↦ ⟨u₀, hu₀⟩)
      (Correspondence.isEffrosMeasurable_const U_ad) hU_compact (fun _ ↦ Subset.rfl)
      hf_tmeas hf_ucont hy_meas hy_mem
  refine ⟨γ, u, hγ0, hγK, hγAC, hγLip, hu_meas, fun t ↦ (hu_spec t).1, ?_⟩
  have hG_ae : ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), t ∈ G := by
    rw [ae_restrict_iff' measurableSet_Ici, ae_iff]
    refine measure_mono_null (fun t ht ↦ ?_) hB_null
    simp only [mem_ofPred_eq, not_imp, G, Set.mem_sdiff, not_and, not_not] at ht
    exact ht.2 ht.1
  filter_upwards [hG_ae] with t ht
  have heq : f (γ t, u t) = deriv γ t := by
    have hspec := (hu_spec t).2
    simpa only [y, ht, ↓reduceIte, hγext_eq t ht.1] using hspec
  exact heq ▸ (hG_good t ht).1

/-- **Exact tangency characterization of global state-constrained control viability.** Under the
hypotheses of `exists_viable_state_constrained_control`, every initial state `x₀ ∈ K` admits a
global viable locally Lipschitz trajectory driven by a Borel-measurable control `u : ℝ → U`
taking
values in `U_ad` if and only if the Bouligand tangency condition
`∀ x ∈ K, ∃ u ∈ U_ad, f (x, u) ∈ posTangentConeAt K x` holds.
Adapted from [aubin1984] (differs from the differential-inclusion characterization by quantifying
over Borel-measurable admissible open-loop controls). -/
@[main_result, cite aubin1984 "Controlled viability characterization" (relation := adapted)]
theorem exists_viable_control_iff_tangency
    {E U : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace U] [PolishSpace U] [MeasurableSpace U] [BorelSpace U]
    {K : Set E} (hK : IsClosed K)
    {U_ad : Set U} (hU_compact : IsCompact U_ad) (hU_ne : U_ad.Nonempty)
    {f : E × U → E} (hf_cont : Continuous f)
    (hf_conv : ∀ x, Convex ℝ ((fun u ↦ f (x, u)) '' U_ad))
    (hf_growth : ∃ C : NNReal,
      ∀ x, ∀ u ∈ U_ad, ‖f (x, u)‖ ≤ (C : ℝ) * (1 + ‖x‖)) :
    (∀ x₀ ∈ K, ∃ (γ : ℝ → E) (u : ℝ → U),
        γ 0 = x₀ ∧
        (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
        (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
        (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
        Measurable u ∧ (∀ t, u t ∈ U_ad) ∧
        ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), HasDerivAt γ (f (γ t, u t)) t) ↔
      ∀ x ∈ K, ∃ u ∈ U_ad, f (x, u) ∈ posTangentConeAt K x := by
  refine ⟨fun h x hx ↦ ?_, fun htan x₀ hx₀ ↦
    exists_viable_state_constrained_control hK hU_compact hU_ne hf_cont hf_conv hf_growth
      htan hx₀⟩
  let F : E → Set E := fun y ↦ (fun u ↦ f (y, u)) '' U_ad
  have hF : ODE.IsMarchaudMap F :=
    isMarchaudMap_of_control hU_compact hU_ne hf_cont hf_conv hf_growth
  have hviab : ∀ x₀ ∈ K, ∃ γ : ℝ → E, γ 0 = x₀ ∧
      (∀ t ≥ (0 : ℝ), γ t ∈ K) ∧
      (∀ T ≥ (0 : ℝ), AbsolutelyContinuousOnInterval γ 0 T) ∧
      (∀ T ≥ (0 : ℝ), ∃ L : NNReal, LipschitzOnWith L γ (Icc 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ici (0 : ℝ)), ∃ v, HasDerivAt γ v t ∧ v ∈ F (γ t) := by
    intro x₀ hx₀
    obtain ⟨γ, u, hγ0, hγK, hγAC, hγLip, _, hu_mem, hγDer⟩ := h x₀ hx₀
    exact ⟨γ, hγ0, hγK, hγAC, hγLip, hγDer.mono fun t ht ↦
      ⟨f (γ t, u t), ht, u t, hu_mem t, rfl⟩⟩
  obtain ⟨v, ⟨u, hu_mem, rfl⟩, hv_tan⟩ := (hF.nagumo_viability_iff hK).mp hviab x hx
  exact ⟨u, hu_mem, hv_tan⟩

end ControlledViability

end OptimizationDynamics.OptimalControl
