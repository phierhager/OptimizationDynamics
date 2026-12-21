/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.Stochastic.MultidimDynkin
import OptimizationDynamics.Meta.Provenance

/-! # Multidimensional Second-Order Viscosity DPP (`16.09`)

This module derives the Crandall–Lions second-order parabolic viscosity solution property for the
multidimensional backward stochastic HJB equation `-∂_t V - H(t, x, D_x V, D²_x V) = 0` on
`[0, T) × ℝ^d` directly from the two-sided stochastic dynamic programming principle, without
assuming differentiability of the value function `V`.

* `IsMultidimViscositySubsolution`, `IsMultidimViscositySupersolution`,
  `IsMultidimViscositySolution`: parabolic second-order viscosity definitions using
  `MultiItoSmoothData d` test functions.
* `multidim_dpp_implies_viscosity_subsolution` (`[flemingrishel1975]`): constant-control DPP
  implies the viscosity subsolution inequality.
* `multidim_dpp_implies_viscosity_supersolution` (`[yongzhou1999]`): `ε h`-optimal admissible
  control DPP implies the viscosity supersolution inequality.
* `multidim_dpp_implies_viscosity_solution` (`[crandallishii1992]`): two-sided DPP implies `V`
  is a second-order viscosity solution.
* `multidim_viscosity_classical_hjb`: consistency with the pointwise classical backward HJB PDE.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open MathFin.FilteredIto.CommonPredictable
open MathFin.FilteredIto.CommonProcess
open MathFin.FilteredIto.CommonProcessGeneral
open MathFin.ItoIntegralL2
open OptimizationDynamics.Probability.Multidim
open scoped NNReal ENNReal

namespace OptimizationDynamics.OptimalControl.Stochastic

section ViscosityDPP

variable {d m : ℕ} {U : Type*}

/-- **Multidimensional parabolic second-order viscosity subsolution** of
`-∂_t V - H(t, x, D_x V, D²_x V) ≤ 0` on `[0, T) × ℝ^d`, tested at global maxima of `V - F.f`
over `[0, T] × ℝ^d` for all `C^{1,2}` test functions `F : MultiItoSmoothData d`. -/
def IsMultidimViscositySubsolution
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (T : ℝ≥0) (V : ℝ → MultiState d → ℝ) : Prop :=
  ∀ (F : MultiItoSmoothData d) (t₀ : ℝ) (x₀ : MultiState d),
    t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) →
    F.f t₀ x₀ = V t₀ x₀ →
    (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : MultiState d, V t x ≤ F.f t x) →
    -F.ft t₀ x₀ - multidimHJBHamiltonian b σ ℓ U_set t₀ x₀ (F.fx t₀ x₀) (F.fxx t₀ x₀) ≤ 0

/-- **Multidimensional parabolic second-order viscosity supersolution** of
`-∂_t V - H(t, x, D_x V, D²_x V) ≥ 0` on `[0, T) × ℝ^d`, tested at global minima of `V - F.f`
over `[0, T] × ℝ^d` for all `C^{1,2}` test functions `F : MultiItoSmoothData d`. -/
def IsMultidimViscositySupersolution
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (T : ℝ≥0) (V : ℝ → MultiState d → ℝ) : Prop :=
  ∀ (F : MultiItoSmoothData d) (t₀ : ℝ) (x₀ : MultiState d),
    t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) →
    F.f t₀ x₀ = V t₀ x₀ →
    (∀ t ∈ Set.Icc (0 : ℝ) (T : ℝ), ∀ x : MultiState d, F.f t x ≤ V t x) →
    0 ≤ -F.ft t₀ x₀ - multidimHJBHamiltonian b σ ℓ U_set t₀ x₀ (F.fx t₀ x₀) (F.fxx t₀ x₀)

/-- **Multidimensional parabolic second-order viscosity solution**: both a viscosity subsolution
and a viscosity supersolution on `[0, T) × ℝ^d`. -/
def IsMultidimViscositySolution
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (T : ℝ≥0) (V : ℝ → MultiState d → ℝ) : Prop :=
  IsMultidimViscositySubsolution b σ ℓ U_set T V ∧
    IsMultidimViscositySupersolution b σ ℓ U_set T V

private def shiftSmoothData (F : MultiItoSmoothData d) (t₀ : ℝ) : MultiItoSmoothData d where
  f s x := F.f (t₀ + s) x
  ft s x := F.ft (t₀ + s) x
  fx s x := F.fx (t₀ + s) x
  fxx s x := F.fxx (t₀ + s) x
  hasDerivAt_t s x := by
    have h := (F.hasDerivAt_t (t₀ + s) x).comp s ((hasDerivAt_id s).const_add t₀)
    simpa only [Function.comp_def, id_eq, mul_one] using h
  hasFDerivAt_x s x := F.hasFDerivAt_x (t₀ + s) x
  hasFDerivAt_xx s x := F.hasFDerivAt_xx (t₀ + s) x
  continuous_ft := F.continuous_ft.comp ((continuous_const.add continuous_fst).prodMk
    continuous_snd)
  continuous_fx := F.continuous_fx.comp ((continuous_const.add continuous_fst).prodMk
    continuous_snd)
  continuous_fxx := F.continuous_fxx.comp ((continuous_const.add continuous_fst).prodMk
    continuous_snd)
  bound := F.bound
  bound_nonneg := F.bound_nonneg
  ft_bound s x := F.ft_bound (t₀ + s) x
  fx_bound s x := F.fx_bound (t₀ + s) x
  fxx_bound s x := F.fxx_bound (t₀ + s) x

private lemma abs_sub_le_eps_add_const_mul_sq
    {ψ : ℝ → MultiState d → ℝ} {Cψ : ℝ} (hCψ : 0 ≤ Cψ)
    (hψ_cont : Continuous (Function.uncurry ψ))
    (hψ_grow : ∀ t x, |ψ t x| ≤ Cψ * (1 + ‖x‖ ^ 2))
    (t₀ : ℝ) (x₀ : MultiState d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ t x, |t - t₀| < δ → |ψ t x - ψ t₀ x₀| ≤ ε + K * ‖x - x₀‖ ^ 2 := by
  have hca : ContinuousAt (Function.uncurry ψ) (t₀, x₀) := hψ_cont.continuousAt
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp hca ε hε
  refine ⟨δ, (2 * Cψ * (1 + 2 * ‖x₀‖ ^ 2)) / δ ^ 2 + 2 * Cψ, hδ, by positivity,
    fun t x ht ↦ ?_⟩
  by_cases hx : ‖x - x₀‖ < δ
  · have hdist : dist (t, x) (t₀, x₀) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [Real.dist_eq] using ht, by simpa [dist_eq_norm] using hx⟩
    have h1 := hclose hdist
    rw [Real.dist_eq] at h1
    have hK_nn : 0 ≤ (2 * Cψ * (1 + 2 * ‖x₀‖ ^ 2)) / δ ^ 2 + 2 * Cψ := by positivity
    have h1' : |ψ t x - ψ t₀ x₀| ≤ ε := h1.le
    linarith [mul_nonneg hK_nn (sq_nonneg ‖x - x₀‖)]
  · push Not at hx
    have hδ2 : δ ^ 2 ≤ ‖x - x₀‖ ^ 2 := pow_le_pow_left₀ hδ.le hx 2
    have hnorm_x : ‖x‖ ^ 2 ≤ 2 * ‖x₀‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2 := by
      have htri : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        simpa [add_sub_cancel] using norm_add_le x₀ (x - x₀)
      nlinarith [sq_nonneg (‖x₀‖ - ‖x - x₀‖), norm_nonneg x, norm_nonneg x₀, norm_nonneg (x - x₀)]
    have h1 : |ψ t x| ≤ Cψ * (1 + 2 * ‖x₀‖ ^ 2 + 2 * ‖x - x₀‖ ^ 2) :=
      (hψ_grow t x).trans (by nlinarith)
    have h2 : |ψ t₀ x₀| ≤ Cψ * (1 + 2 * ‖x₀‖ ^ 2) :=
      (hψ_grow t₀ x₀).trans (by nlinarith [sq_nonneg ‖x₀‖])
    have htri := abs_sub (ψ t x) (ψ t₀ x₀)
    have hdiv : 2 * Cψ * (1 + 2 * ‖x₀‖ ^ 2) ≤
        ((2 * Cψ * (1 + 2 * ‖x₀‖ ^ 2)) / δ ^ 2) * ‖x - x₀‖ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hδ2 (by positivity :
        0 ≤ (2 * Cψ * (1 + 2 * ‖x₀‖ ^ 2)) / δ ^ 2)
      field_simp [hδ.ne'] at this ⊢
      linarith
    nlinarith

private lemma sInf_const_add_image {S : Set ℝ} (hbdd : BddBelow S) (hne : S.Nonempty) (c : ℝ) :
    c + sInf S = sInf ((fun y ↦ c + y) '' S) := by
  refine le_antisymm ?_ ?_
  · refine le_csInf (hne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    dsimp only
    linarith [csInf_le hbdd hy]
  · have hbdd' : BddBelow ((fun y ↦ c + y) '' S) := by
      obtain ⟨B, hB⟩ := hbdd
      exact ⟨c + B, fun _ ⟨y, hy, hy_eq⟩ ↦ by rw [← hy_eq]; dsimp only; linarith [hB hy]⟩
    have hle : sInf ((fun y ↦ c + y) '' S) - c ≤ sInf S :=
      le_csInf hne fun y hy ↦ by
        have := csInf_le hbdd' ⟨y, hy, rfl⟩
        dsimp only at this
        linarith
    linarith

private lemma continuous_multidim_ham_plus_ft [PseudoMetricSpace U]
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUc : IsCompact U_set)
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hℓ_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ ℓ p.1.1 p.1.2 p.2))
    (F : MultiItoSmoothData d) :
    Continuous (fun q : ℝ × MultiState d ↦
      F.ft q.1 q.2 +
        multidimHJBHamiltonian b σ ℓ U_set q.1 q.2 (F.fx q.1 q.2) (F.fxx q.1 q.2)) := by
  by_cases hne : U_set.Nonempty
  · let obj (q : ℝ × MultiState d) (a : U) : ℝ :=
      F.ft q.1 q.2 + multidimControlledGenerator b σ q.1 q.2 a (F.fx q.1 q.2) (F.fxx q.1 q.2) +
        ℓ q.1 q.2 a
    have hobj_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ obj p.1 p.2) := by
      dsimp [obj, multidimControlledGenerator]
      refine ((F.continuous_ft.comp continuous_fst).add ?_).add hℓ_cont
      refine (continuous_finsetSum Finset.univ fun i _ ↦
        ((F.continuous_fx.comp continuous_fst).clm_apply continuous_const).mul
          ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hb_cont))).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_finsetSum Finset.univ fun i _ ↦
            continuous_finsetSum Finset.univ fun k _ ↦
              ((((F.continuous_fxx.comp continuous_fst).clm_apply continuous_const).clm_apply
                continuous_const).mul
                ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))).mul
                ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))))
    have h_eq (q : ℝ × MultiState d) :
        F.ft q.1 q.2 +
          multidimHJBHamiltonian b σ ℓ U_set q.1 q.2 (F.fx q.1 q.2) (F.fxx q.1 q.2) =
        sInf ((obj q) '' U_set) := by
      unfold multidimHJBHamiltonian
      have hbdd : BddBelow ((fun a ↦ multidimControlledGenerator b σ q.1 q.2 a
          (F.fx q.1 q.2) (F.fxx q.1 q.2) + ℓ q.1 q.2 a) '' U_set) := by
        have hc : Continuous (fun a : U ↦ multidimControlledGenerator b σ q.1 q.2 a
            (F.fx q.1 q.2) (F.fxx q.1 q.2) + ℓ q.1 q.2 a) :=
          (continuous_multidimControlledGenerator_action b σ q.1 q.2
            (hb_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
            (fun j ↦ (hσ_cont j).comp ((continuous_const.prodMk continuous_const).prodMk
              continuous_id)) _ _).add
            (hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
        exact (hUc.image hc).bddBelow
      have himg : (obj q) '' U_set = (fun y ↦ F.ft q.1 q.2 + y) '' ((fun a ↦
          multidimControlledGenerator b σ q.1 q.2 a (F.fx q.1 q.2) (F.fxx q.1 q.2) +
            ℓ q.1 q.2 a) '' U_set) := by
        ext y; simp only [Set.mem_image, obj]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
      rw [himg]
      exact sInf_const_add_image hbdd (hne.image _) (F.ft q.1 q.2)
    simp_rw [h_eq]
    exact continuous_iff_continuousAt.mpr fun q₀ ↦ by
      rw [Metric.continuousAt_iff]
      intro ε hε
      have htube : ∃ U₀ ∈ 𝓝 q₀, ∀ q ∈ U₀, ∀ a ∈ U_set, |obj q a - obj q₀ a| < ε / 2 := by
        have h_open (a : U) : ∃ Vq ∈ 𝓝 q₀, ∃ Va ∈ 𝓝 a,
            ∀ q ∈ Vq, ∀ a' ∈ Va, |obj q a' - obj q₀ a'| < ε / 2 := by
          obtain ⟨r, hr, hball⟩ := Metric.continuousAt_iff.mp
            (show ContinuousAt (fun p : (ℝ × MultiState d) × U ↦ obj p.1 p.2) (q₀, a) from
              hobj_cont.continuousAt) (ε / 4) (by linarith)
          refine ⟨Metric.ball q₀ r, Metric.ball_mem_nhds _ hr,
            Metric.ball a r, Metric.ball_mem_nhds _ hr, fun q hq a' ha' ↦ ?_⟩
          have h1 := hball (show dist (q, a') (q₀, a) < r by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨hq, ha'⟩)
          have h2 := hball (show dist (q₀, a') (q₀, a) < r by
            rw [Prod.dist_eq, max_lt_iff]; exact ⟨Metric.mem_ball_self hr, ha'⟩)
          rw [Real.dist_eq] at h1 h2
          linarith [abs_sub_le (obj q a') (obj q₀ a) (obj q₀ a'),
            abs_sub_comm (obj q₀ a) (obj q₀ a')]
        choose Vq hVq Va hVa hbd using h_open
        obtain ⟨s, hs⟩ := hUc.elim_finite_subcover (fun a ↦ interior (Va a))
          (fun _ ↦ isOpen_interior) fun a _ ↦
            Set.mem_iUnion.mpr ⟨a, mem_interior_iff_mem_nhds.mpr (hVa a)⟩
        refine ⟨⋂ a ∈ s, Vq a, (Filter.biInter_finset_mem s).mpr fun a _ ↦ hVq a,
          fun q hq a ha ↦ ?_⟩
        have ha_u := hs ha; simp only [Set.mem_iUnion] at ha_u
        obtain ⟨a₀, ha₀_s, ha₀_i⟩ := ha_u
        exact hbd a₀ q (Set.mem_iInter₂.mp hq a₀ ha₀_s) a (interior_subset ha₀_i)
      obtain ⟨U₀, hU₀, hbd⟩ := htube
      obtain ⟨δ, hδ, hsub⟩ := Metric.mem_nhds_iff.mp hU₀
      refine ⟨δ, hδ, fun q hq ↦ ?_⟩
      rw [Real.dist_eq, abs_lt]
      have h_cl (q' : ℝ × MultiState d) : Continuous (obj q') :=
        hobj_cont.comp (continuous_const.prodMk continuous_id)
      obtain ⟨a₀, ha₀, hmin0⟩ := hUc.exists_isMinOn hne (h_cl q₀).continuousOn
      obtain ⟨a₁, ha₁, hmin1⟩ := hUc.exists_isMinOn hne (h_cl q).continuousOn
      have hinf0 : sInf (obj q₀ '' U_set) = obj q₀ a₀ :=
        le_antisymm (csInf_le (hUc.image (h_cl q₀)).bddBelow ⟨a₀, ha₀, rfl⟩)
          (le_csInf (hne.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ hmin0 ha)
      have hinf1 : sInf (obj q '' U_set) = obj q a₁ :=
        le_antisymm (csInf_le (hUc.image (h_cl q)).bddBelow ⟨a₁, ha₁, rfl⟩)
          (le_csInf (hne.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ hmin1 ha)
      have hb0 := abs_lt.mp (hbd q (hsub hq) a₀ ha₀)
      have hb1 := abs_lt.mp (hbd q (hsub hq) a₁ ha₁)
      have hl0 := csInf_le (hUc.image (h_cl q₀)).bddBelow ⟨a₁, ha₁, rfl⟩
      have hl1 := csInf_le (hUc.image (h_cl q)).bddBelow ⟨a₀, ha₀, rfl⟩
      constructor <;> linarith
  · simp only [multidimHJBHamiltonian, Set.not_nonempty_iff_eq_empty.mp hne,
      Set.image_empty, Real.sInf_empty, add_zero]
    exact F.continuous_ft

private lemma integrable_test_at_horizon
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {S : NonautonomousMultiSDEData ℱ μ d m}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (h : ℝ≥0)
    (F : MultiItoSmoothData d) (t : ℝ) (x₀ : MultiState d)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ h} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h}
    (hX : IsMultiSDESolution hW h S (fun _ ↦ x₀) X bZ HZ) :
    Integrable (fun ω ↦ F.f t (X h ω)) μ := by
  have hX_lp : MemLp (X h) 2 μ :=
    (multiItoProcess_memLp hW h (memLp_const x₀) bZ HZ le_rfl).ae_eq
      (hX.equation.mono fun ω hω ↦ (hω h le_rfl).symm)
  have hf_lip (x y : MultiState d) : |F.f t x - F.f t y| ≤ F.bound * ‖x - y‖ := by
    have := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun z ↦ F.f t z) (f' := fun z ↦ F.fx t z) (s := Set.univ) (C := F.bound)
      (fun z _ ↦ (F.hasFDerivAt_x t z).hasFDerivWithinAt)
      (fun z _ ↦ F.fx_bound t z) convex_univ (Set.mem_univ y) (Set.mem_univ x)
    simpa [Real.norm_eq_abs] using this
  refine ((integrable_const |F.f t 0|).add
    ((hX_lp.integrable one_le_two).norm.const_mul F.bound)).mono'
    ((F.continuous_f.comp (continuous_const.prodMk continuous_id)).comp_stronglyMeasurable
      ((hX.predictable.mono ℱ.predictable_le_prod).comp_measurable
        (measurable_prodMk_left (x := h)))).aestronglyMeasurable
    (ae_of_all _ fun ω ↦ by
      rw [Real.norm_eq_abs]
      have h1 := hf_lip (X h ω) 0; simp only [sub_zero] at h1
      have h2 : |F.f t (X h ω)| ≤ |F.f t 0| + |F.f t (X h ω) - F.f t 0| := by
        simpa only [add_sub_cancel] using abs_add_le (F.f t 0) (F.f t (X h ω) - F.f t 0)
      exact h2.trans (add_le_add le_rfl h1))

private lemma multi_state_zero_ae
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    {S : NonautonomousMultiSDEData ℱ μ d m}
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (h : ℝ≥0) (x₀ : MultiState d)
    {X : ℝ≥0 → Ω → MultiState d}
    {bZ : Fin d → PredictableL2 μ ℱ h} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h}
    (hX : IsMultiSDESolution hW h S (fun _ ↦ x₀) X bZ HZ) :
    ∀ᵐ ω ∂μ, X 0 ω = x₀ := by
  filter_upwards [hX.equation] with ω hω
  have h0 := hω 0 zero_le
  simp only [multiItoProcess, multiDriftProcess_zero, add_zero] at h0
  have hi0 : multiItoIntegralAt hW h HZ 0 ω = 0 := multiItoIntegralAt_zero hW h HZ ω
  rw [h0, hi0, add_zero]

/-- **Multidimensional stochastic DPP implies viscosity subsolution (`16.09`):**
for any value function `V : ℝ → MultiState d → ℝ` satisfying the constant-control dynamic
programming inequality on `[0, T]`, `V` is a Crandall–Lions second-order viscosity subsolution of
`-∂_t V - H(t, x, D_x V, D²_x V) ≤ 0` on `[0, T) × ℝ^d` without assuming smoothness of `V`.

Adapted from [flemingrishel1975]: differs from Chapter VI by deriving the multidimensional
second-order parabolic viscosity subsolution directly via `multidim_controlled_dynkin_td` and the
uniform short-time `L²` exit bound `multidim_short_time_l2_exit_bound`. -/
@[main_result, cite flemingrishel1975 "Chapter VI, stochastic DPP to viscosity subsolution"
  (relation := adapted)]
theorem multidim_dpp_implies_viscosity_subsolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [NormedSpace ℝ U]
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    {Lb Lσ M₀ Cℓ : ℝ≥0}
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hℓ_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ ℓ p.1.1 p.1.2 p.2))
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ (M₀ : ℝ))
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ (M₀ : ℝ))
    (hℓ_grow : ∀ t x a, |ℓ t x a| ≤ (Cℓ : ℝ) * (1 + ‖x‖ ^ 2))
    (V : ℝ → MultiState d → ℝ)
    (hdpp_sub : ∀ (t₀ : ℝ) (x₀ : MultiState d) (h : ℝ≥0),
      t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) → 0 < (h : ℝ) → t₀ + (h : ℝ) ≤ (T : ℝ) →
      ∀ (a : U) (ha : a ∈ U_set),
      let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
        (ℱ := ℱ) (μ := μ)
      let ua : AdmissibleControl ℱ U (fun _ _ ↦ U_set) :=
        ⟨fun _ _ ↦ a, stronglyMeasurable_const, fun _ _ ↦ ha⟩
      ∀ {X : ℝ≥0 → Ω → MultiState d}
        {bZ : Fin d → PredictableL2 μ ℱ h} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h},
      IsMultiSDESolution hW h (C.toNonautonomousData ua.predictable) (fun _ ↦ x₀) X bZ HZ →
      Integrable (fun ω ↦ V (t₀ + (h : ℝ)) (X h ω)) μ ∧
      V t₀ x₀ ≤
        (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) a ∂timeMeasure ∂μ) +
        (∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ)) :
    IsMultidimViscositySubsolution b σ ℓ U_set T V := by
  intro F t₀ x₀ ht₀ htouch hdom
  have hb_a : Continuous (fun a ↦ b t₀ x₀ a) :=
    hb_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hσ_a (j : Fin m) : Continuous (fun a ↦ σ t₀ x₀ a j) :=
    (hσ_cont j).comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have hℓ_a : Continuous (fun a ↦ ℓ t₀ x₀ a) :=
    hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id)
  have h_each (a : U) (ha : a ∈ U_set) :
      0 ≤ F.ft t₀ x₀ + multidimControlledGenerator b σ t₀ x₀ a (F.fx t₀ x₀) (F.fxx t₀ x₀) +
        ℓ t₀ x₀ a := by
    let ψ (t : ℝ) (x : MultiState d) : ℝ :=
      F.ft t x + multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a
    let Cψ : ℝ := F.bound + (d : ℝ) * F.bound * ((Lb : ℝ) + (M₀ : ℝ)) +
      (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 * F.bound * (2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) +
      (Cℓ : ℝ)
    have hψ_cont : Continuous (Function.uncurry ψ) := by
      dsimp [Function.uncurry, ψ, multidimControlledGenerator]
      refine (F.continuous_ft.add ?_).add (hℓ_cont.comp (continuous_id.prodMk continuous_const))
      refine (continuous_finsetSum Finset.univ fun i _ ↦
        (F.continuous_fx.clm_apply continuous_const).mul
          ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
            (hb_cont.comp (continuous_id.prodMk continuous_const))))).add
        (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
          continuous_finsetSum Finset.univ fun i _ ↦
            continuous_finsetSum Finset.univ fun k _ ↦
              (((F.continuous_fxx.clm_apply continuous_const).clm_apply continuous_const).mul
                ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp
                  ((hσ_cont j).comp (continuous_id.prodMk continuous_const))))).mul
                ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp
                  ((hσ_cont j).comp (continuous_id.prodMk continuous_const))))))
    have hψ_grow (t : ℝ) (x : MultiState d) : |ψ t x| ≤ Cψ * (1 + ‖x‖ ^ 2) :=
      multidim_generator_plus_cost_bound b σ ℓ hb_lip hσ_lip hb_bd hσ_bd hℓ_grow F t x a
    let h_max : ℝ≥0 := ⟨(T : ℝ) - t₀, (sub_pos.mpr ht₀.2).le⟩
    obtain ⟨C_exit, hCe_nn, h_exit⟩ := multidim_short_time_l2_exit_bound hW b σ hb_cont hσ_cont
      hb_lip hσ_lip M₀.coe_nonneg hb_bd hσ_bd t₀ x₀ h_max (ℱ := ℱ) (μ := μ)
    by_contra hneg
    push Not at hneg
    let ε : ℝ := (-ψ t₀ x₀) / 4
    have hε : 0 < ε := by dsimp [ε, ψ]; linarith
    have hCψ_nn : 0 ≤ Cψ := by
      have := F.bound_nonneg
      dsimp only [Cψ]
      positivity
    obtain ⟨δ, K, hδ, hK_nn, hmod⟩ := abs_sub_le_eps_add_const_mul_sq hCψ_nn
      hψ_cont hψ_grow t₀ x₀ hε
    let h_r : ℝ := min (min ((T : ℝ) - t₀) (δ / 2)) (ε / (C_exit * K + 1))
    have hh_pos : 0 < h_r := by
      have : 0 < (T : ℝ) - t₀ := sub_pos.mpr ht₀.2
      dsimp only [h_r]
      positivity
    let h : ℝ≥0 := ⟨h_r, hh_pos.le⟩
    have hh_le_max : h ≤ h_max := min_le_of_left_le (min_le_left _ _)
    have hh_lt_δ : (h : ℝ) < δ :=
      lt_of_le_of_lt (min_le_of_left_le (min_le_right _ _)) (by linarith)
    have hh_le_T : t₀ + (h : ℝ) ≤ (T : ℝ) := by
      have : (h : ℝ) ≤ (T : ℝ) - t₀ := hh_le_max; linarith
    let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
      (ℱ := ℱ) (μ := μ)
    let ua : AdmissibleControl ℱ U (fun _ _ ↦ U_set) :=
      ⟨fun _ _ ↦ a, stronglyMeasurable_const, fun _ _ ↦ ha⟩
    obtain ⟨X, hX_glob, _⟩ := existsUnique_controlled_multi_sde hW C ua
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x₀)) (memLp_const x₀)
    obtain ⟨bZ, HZ, hX⟩ := hX_glob.horizon_solution h
    obtain ⟨hVi, hdpp⟩ := hdpp_sub t₀ x₀ h ht₀ hh_pos hh_le_T a ha hX
    have hF_int := integrable_test_at_horizon hW h F (t₀ + (h : ℝ)) x₀ hX
    have hF_dom : ∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ ≤ ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ :=
      integral_mono hVi hF_int fun ω ↦
        hdom (t₀ + (h : ℝ)) ⟨by linarith [ht₀.1, h.coe_nonneg], hh_le_T⟩ (X h ω)
    have hX0_ae := multi_state_zero_ae hW h x₀ hX
    have h_dyn := multidim_controlled_dynkin_td hW h (shiftSmoothData F t₀) C ua
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x₀))
      (memLp_const x₀) hX (zero_le (a := h)) le_rfl
    have h_dyn_lhs : ∫ ω, ((shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
          (shiftSmoothData F t₀).f 0 (X 0 ω)) ∂μ =
        ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ := by
      have h_eq : (fun ω ↦ (shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
            (shiftSmoothData F t₀).f 0 (X 0 ω)) =ᵐ[μ]
          fun ω ↦ F.f (t₀ + (h : ℝ)) (X h ω) - F.f t₀ x₀ :=
        hX0_ae.mono fun ω hω ↦ by simp [shiftSmoothData, hω]
      rw [integral_congr_ae h_eq,
        integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]
    have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT h).prod μ) :=
      memLp_of_memLp_trim ℱ.predictable_le_prod hX.memLp
    have h_sq_p : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ ^ 2) ((timeMeasureT h).prod μ) :=
      hX_prod.norm.integrable_sq
    have h_diff_sq_p : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2 - x₀‖ ^ 2)
        ((timeMeasureT h).prod μ) := (hX_prod.sub (memLp_const x₀)).norm.integrable_sq
    have h_pair_m : Measurable (fun z : ℝ≥0 × Ω ↦ (t₀ + (z.1 : ℝ), X z.1 z.2)) :=
      (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk
        (hX.predictable.measurable.mono ℱ.predictable_le_prod le_rfl)
    have h_ℓ_p : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) a)
        ((timeMeasureT h).prod μ) :=
      ((integrable_const (Cℓ : ℝ)).add (h_sq_p.const_mul (Cℓ : ℝ))).mono'
        ((hℓ_cont.comp (continuous_id.prodMk continuous_const)).comp_stronglyMeasurable
          h_pair_m.stronglyMeasurable).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          have := hℓ_grow (t₀ + (z.1 : ℝ)) (X z.1 z.2) a
          change |ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) a| ≤ (Cℓ : ℝ) + (Cℓ : ℝ) * ‖X z.1 z.2‖ ^ 2
          linarith)
    have h_ψ_p : Integrable (fun z : ℝ≥0 × Ω ↦ ψ (t₀ + (z.1 : ℝ)) (X z.1 z.2))
        ((timeMeasureT h).prod μ) :=
      ((integrable_const Cψ).add (h_sq_p.const_mul Cψ)).mono'
        (hψ_cont.comp_stronglyMeasurable h_pair_m.stronglyMeasurable).aestronglyMeasurable
        (ae_of_all _ fun z ↦ by
          rw [Real.norm_eq_abs]
          have := hψ_grow (t₀ + (z.1 : ℝ)) (X z.1 z.2)
          change |ψ (t₀ + (z.1 : ℝ)) (X z.1 z.2)| ≤ Cψ + Cψ * ‖X z.1 z.2‖ ^ 2
          linarith)
    have h_combined : 0 ≤
        ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ := by
      have h_eq_dyn : ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ =
          ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h,
            (ψ (t₀ + (s : ℝ)) (X s ω) - ℓ (t₀ + (s : ℝ)) (X s ω) a) ∂timeMeasure ∂μ := by
        have h_dyn_lhs' : ∫ ω, ((shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
              (shiftSmoothData F t₀).f ((0 : ℝ≥0) : ℝ) (X 0 ω)) ∂μ =
            ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ := by
          simpa only [NNReal.coe_zero] using h_dyn_lhs
        rw [← h_dyn_lhs', h_dyn]
        refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun s ↦ ?_))
        dsimp only [shiftSmoothData, C, shiftedDetControlledData, ua, ψ,
          multidimControlledGenerator]
        ring
      have h_gen_p := h_ψ_p.sub h_ℓ_p
      have h_add_ω : ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ =
          (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) a ∂timeMeasure ∂μ) +
          (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h,
            (ψ (t₀ + (s : ℝ)) (X s ω) - ℓ (t₀ + (s : ℝ)) (X s ω) a) ∂timeMeasure ∂μ) := by
        have h_rhs_eq :
            (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) a ∂timeMeasure ∂μ) +
            (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h,
              (ψ (t₀ + (s : ℝ)) (X s ω) - ℓ (t₀ + (s : ℝ)) (X s ω) a) ∂timeMeasure ∂μ) =
            ∫ ω, ((∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) a ∂timeMeasure) +
              (∫ s in Set.Ioc (0 : ℝ≥0) h,
                (ψ (t₀ + (s : ℝ)) (X s ω) - ℓ (t₀ + (s : ℝ)) (X s ω) a) ∂timeMeasure)) ∂μ :=
          (integral_add h_ℓ_p.integral_prod_right h_gen_p.integral_prod_right).symm
        rw [h_rhs_eq]
        refine integral_congr_ae ?_
        filter_upwards [h_ℓ_p.prod_left_ae, h_gen_p.prod_left_ae] with ω h1 h2
        have h_in := integral_add h1 h2
        refine (integral_congr_ae (ae_of_all _ fun s ↦ by dsimp only [Pi.sub_apply]; ring)).trans
          h_in
      linarith [hdpp, hF_dom, htouch, h_eq_dyn, h_add_ω]
    have h_upper : ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ ≤
        (h : ℝ) * (ψ t₀ x₀ + ε + K * C_exit * (h : ℝ)) := by
      have hsw := MeasureTheory.integral_integral_swap
        (f := fun (s : ℝ≥0) ω ↦ ψ (t₀ + (s : ℝ)) (X s ω)) h_ψ_p
      change (∫ ω, ∫ s, ψ (t₀ + (s : ℝ)) (X s ω) ∂(timeMeasureT h) ∂μ) ≤ _
      rw [← hsw]
      have h_rhs_p : Integrable (fun z : ℝ≥0 × Ω ↦ ψ t₀ x₀ + ε + K * ‖X z.1 z.2 - x₀‖ ^ 2)
          ((timeMeasureT h).prod μ) := (integrable_const _).add (h_diff_sq_p.const_mul K)
      calc ∫ s in Set.Ioc (0 : ℝ≥0) h, ∫ ω, ψ (t₀ + (s : ℝ)) (X s ω) ∂μ ∂timeMeasure
          ≤ ∫ s in Set.Ioc (0 : ℝ≥0) h,
              ∫ ω, (ψ t₀ x₀ + ε + K * ‖X s ω - x₀‖ ^ 2) ∂μ ∂timeMeasure := by
            refine integral_mono_ae h_ψ_p.integral_prod_left h_rhs_p.integral_prod_left ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc, h_ψ_p.prod_right_ae,
              h_rhs_p.prod_right_ae] with s hs h1 h2
            exact integral_mono h1 h2 fun ω ↦ by
              have ht_lt : |(t₀ + (s : ℝ)) - t₀| < δ := by
                rw [add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
                exact lt_of_le_of_lt hs.2 hh_lt_δ
              linarith [(abs_le.mp (hmod (t₀ + (s : ℝ)) (X s ω) ht_lt)).2]
        _ = ∫ s in Set.Ioc (0 : ℝ≥0) h,
              (ψ t₀ x₀ + ε + K * ∫ ω, ‖X s ω - x₀‖ ^ 2 ∂μ) ∂timeMeasure := by
            refine integral_congr_ae ?_
            filter_upwards [h_diff_sq_p.prod_right_ae] with s hs
            rw [integral_add (integrable_const _) (hs.const_mul K),
              integral_const, probReal_univ, one_smul, integral_const_mul]
        _ ≤ ∫ _s in Set.Ioc (0 : ℝ≥0) h, (ψ t₀ x₀ + ε + K * (C_exit * (h : ℝ))) ∂timeMeasure := by
            have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) h)) :=
              ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
            refine integral_mono_ae ((integrable_const _).add
              (h_diff_sq_p.integral_prod_left.const_mul K)) (integrable_const _) ?_
            filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
            have h1 := h_exit h hh_le_max ua hX s hs.2
            have hs_r : (s : ℝ) ≤ (h : ℝ) := hs.2
            have h2 := mul_le_mul_of_nonneg_left
              (h1.trans (mul_le_mul_of_nonneg_left hs_r hCe_nn)) hK_nn
            linarith
        _ = (h : ℝ) * (ψ t₀ x₀ + ε + K * C_exit * (h : ℝ)) := by
            rw [setIntegral_const, smul_eq_mul, Measure.real,
              MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp [h.coe_nonneg])]
            simp only [NNReal.coe_zero, sub_zero]; ring
    have hh_kc : K * C_exit * (h : ℝ) ≤ ε := by
      have h1 : (h : ℝ) ≤ ε / (C_exit * K + 1) := min_le_right _ _
      have hd_pos : 0 < C_exit * K + 1 := by positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
      rw [div_mul_cancel₀ _ hd_pos.ne'] at h2; nlinarith [h.coe_nonneg, hε]
    have h_strict : (h : ℝ) * (ψ t₀ x₀ + ε + K * C_exit * (h : ℝ)) < 0 :=
      mul_neg_of_pos_of_neg hh_pos (by
        have hε_eq : ε = (-ψ t₀ x₀) / 4 := rfl
        have hneg' : ψ t₀ x₀ < 0 := hneg
        linarith)
    linarith
  have hinf : 0 ≤ F.ft t₀ x₀ +
      multidimHJBHamiltonian b σ ℓ U_set t₀ x₀ (F.fx t₀ x₀) (F.fxx t₀ x₀) := by
    have hbdd : BddBelow ((fun a ↦ multidimControlledGenerator b σ t₀ x₀ a (F.fx t₀ x₀)
        (F.fxx t₀ x₀) + ℓ t₀ x₀ a) '' U_set) :=
      (hUc.image ((continuous_multidimControlledGenerator_action b σ t₀ x₀ hb_a hσ_a _ _).add
        hℓ_a)).bddBelow
    have h_add : F.ft t₀ x₀ +
        multidimHJBHamiltonian b σ ℓ U_set t₀ x₀ (F.fx t₀ x₀) (F.fxx t₀ x₀) =
        sInf ((fun a ↦ F.ft t₀ x₀ +
          multidimControlledGenerator b σ t₀ x₀ a (F.fx t₀ x₀) (F.fxx t₀ x₀) +
          ℓ t₀ x₀ a) '' U_set) := by
      unfold multidimHJBHamiltonian
      have himg : (fun a ↦ F.ft t₀ x₀ +
            multidimControlledGenerator b σ t₀ x₀ a (F.fx t₀ x₀) (F.fxx t₀ x₀) + ℓ t₀ x₀ a) ''
            U_set =
          (fun y ↦ F.ft t₀ x₀ + y) '' ((fun a ↦
            multidimControlledGenerator b σ t₀ x₀ a (F.fx t₀ x₀) (F.fxx t₀ x₀) + ℓ t₀ x₀ a) ''
            U_set) := by
        ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
      rw [himg]
      exact sInf_const_add_image hbdd (hUne.image _) (F.ft t₀ x₀)
    rw [h_add]
    exact le_csInf (hUne.image _) fun _ ⟨a, ha, h⟩ ↦ h ▸ h_each a ha
  linarith

/-- **Multidimensional stochastic DPP implies viscosity supersolution (`16.09`):**
given any value function `V : ℝ → MultiState d → ℝ` satisfying the `ε h`-optimal admissible
control dynamic programming inequality on `[0, T]`, `V` is a Crandall–Lions second-order
viscosity supersolution of `-∂_t V - H(t, x, D_x V, D²_x V) ≥ 0` on `[0, T) × ℝ^d` without
assuming smoothness of `V`.

Adapted from [yongzhou1999]: differs from Chapter 4 by deriving the multidimensional second-order
parabolic viscosity supersolution using `multidim_controlled_dynkin_td`, uniform short-time `L²`
exit bounds across all admissible controls, and pointwise continuity of the Hamiltonian. -/
@[main_result, cite yongzhou1999 "Chapter 4, Section 5, stochastic DPP to viscosity supersolution"
  (relation := adapted)]
theorem multidim_dpp_implies_viscosity_supersolution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    {Lb Lσ M₀ Cℓ : ℝ≥0}
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hℓ_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ ℓ p.1.1 p.1.2 p.2))
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ (M₀ : ℝ))
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ (M₀ : ℝ))
    (hℓ_grow : ∀ t x a, |ℓ t x a| ≤ (Cℓ : ℝ) * (1 + ‖x‖ ^ 2))
    (V : ℝ → MultiState d → ℝ)
    (hdpp_sup : ∀ (t₀ : ℝ) (x₀ : MultiState d) (h : ℝ≥0) (ε : ℝ),
      t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) → 0 < (h : ℝ) → t₀ + (h : ℝ) ≤ (T : ℝ) → 0 < ε →
      let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
        (ℱ := ℱ) (μ := μ)
      ∃ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
        (X : ℝ≥0 → Ω → MultiState d)
        (bZ : Fin d → PredictableL2 μ ℱ h) (HZ : Fin d → Fin m → PredictableL2 μ ℱ h),
      IsMultiSDESolution hW h (C.toNonautonomousData u.predictable) (fun _ ↦ x₀) X bZ HZ ∧
      Integrable (fun ω ↦ V (t₀ + (h : ℝ)) (X h ω)) μ ∧
      (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) (u.control s ω) ∂timeMeasure ∂μ) +
        (∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ) ≤ V t₀ x₀ + ε * (h : ℝ)) :
    IsMultidimViscositySupersolution b σ ℓ U_set T V := by
  intro F t₀ x₀ ht₀ htouch hdom
  have h_ham_cont := continuous_multidim_ham_plus_ft b σ ℓ hUc hb_cont hσ_cont hℓ_cont F
  let ψ (t : ℝ) (x : MultiState d) : ℝ :=
    F.ft t x + multidimHJBHamiltonian b σ ℓ U_set t x (F.fx t x) (F.fxx t x)
  let Cψ : ℝ := F.bound + (d : ℝ) * F.bound * ((Lb : ℝ) + (M₀ : ℝ)) +
    (1 / 2 : ℝ) * (m : ℝ) * (d : ℝ) ^ 2 * F.bound * (2 * (Lσ : ℝ) ^ 2 + 2 * (M₀ : ℝ) ^ 2) +
    (Cℓ : ℝ)
  have hψ_grow (t : ℝ) (x : MultiState d) : |ψ t x| ≤ Cψ * (1 + ‖x‖ ^ 2) := by
    obtain ⟨a₀, ha₀⟩ := hUne
    have h_eq : ψ t x = sInf ((fun a ↦ F.ft t x +
        multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a) '' U_set) := by
      dsimp [ψ, multidimHJBHamiltonian]
      have hc : Continuous (fun a : U ↦ multidimControlledGenerator b σ t x a (F.fx t x)
          (F.fxx t x) + ℓ t x a) :=
        (continuous_multidimControlledGenerator_action b σ t x
          (hb_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          (fun j ↦ (hσ_cont j).comp ((continuous_const.prodMk continuous_const).prodMk
            continuous_id)) _ _).add
          (hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
      have hbdd : BddBelow ((fun a ↦ multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x)
          + ℓ t x a) '' U_set) := (hUc.image hc).bddBelow
      have himg : (fun a ↦ F.ft t x +
            multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a) '' U_set =
          (fun y ↦ F.ft t x + y) '' ((fun a ↦
            multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a) '' U_set) := by
        ext y; simp only [Set.mem_image]
        constructor
        · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, by ring⟩
        · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, ha, by ring⟩
      rw [himg]
      exact sInf_const_add_image hbdd ⟨_, ⟨a₀, ha₀, rfl⟩⟩ (F.ft t x)
    rw [h_eq]
    have hbd (a : U) := multidim_generator_plus_cost_bound b σ ℓ hb_lip hσ_lip hb_bd hσ_bd
      hℓ_grow F t x a
    have hbdd : BddBelow ((fun a ↦ F.ft t x +
        multidimControlledGenerator b σ t x a (F.fx t x) (F.fxx t x) + ℓ t x a) '' U_set) :=
      ⟨-(Cψ * (1 + ‖x‖ ^ 2)), fun _ ⟨a, _, ha_eq⟩ ↦ by
        rw [← ha_eq]; exact (abs_le.mp (hbd a)).1⟩
    exact abs_le.mpr
      ⟨le_csInf ⟨_, ⟨a₀, ha₀, rfl⟩⟩ fun _ ⟨a, _, ha_eq⟩ ↦ by
          rw [← ha_eq]; exact (abs_le.mp (hbd a)).1,
        (csInf_le hbdd ⟨a₀, ha₀, rfl⟩).trans (abs_le.mp (hbd a₀)).2⟩
  by_contra hneg
  push Not at hneg
  have hψ_pos : 0 < ψ t₀ x₀ := by dsimp [ψ]; linarith
  let ε : ℝ := ψ t₀ x₀ / 5
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hCψ_nn : 0 ≤ Cψ := by
    have := F.bound_nonneg; dsimp only [Cψ]; positivity
  obtain ⟨δ, K, hδ, hK_nn, hmod⟩ := abs_sub_le_eps_add_const_mul_sq hCψ_nn
    h_ham_cont hψ_grow t₀ x₀ hε
  let h_max : ℝ≥0 := ⟨(T : ℝ) - t₀, (sub_pos.mpr ht₀.2).le⟩
  obtain ⟨C_exit, hCe_nn, h_exit⟩ := multidim_short_time_l2_exit_bound hW b σ hb_cont hσ_cont
    hb_lip hσ_lip M₀.coe_nonneg hb_bd hσ_bd t₀ x₀ h_max (ℱ := ℱ) (μ := μ)
  let h_r : ℝ := min (min ((T : ℝ) - t₀) (δ / 2)) (ε / (C_exit * K + 1))
  have hh_pos : 0 < h_r := by
    have : 0 < (T : ℝ) - t₀ := sub_pos.mpr ht₀.2
    dsimp only [h_r]; positivity
  let h : ℝ≥0 := ⟨h_r, hh_pos.le⟩
  have hh_le_max : h ≤ h_max := min_le_of_left_le (min_le_left _ _)
  have hh_lt_δ : (h : ℝ) < δ :=
    lt_of_le_of_lt (min_le_of_left_le (min_le_right _ _)) (by linarith)
  have hh_le_T : t₀ + (h : ℝ) ≤ (T : ℝ) := by
    have : (h : ℝ) ≤ (T : ℝ) - t₀ := hh_le_max; linarith
  obtain ⟨u, X, bZ, HZ, hX, hVi, hdpp⟩ := hdpp_sup t₀ x₀ h ε ht₀ hh_pos hh_le_T hε
  let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
    (ℱ := ℱ) (μ := μ)
  have hF_int := integrable_test_at_horizon hW h F (t₀ + (h : ℝ)) x₀ hX
  have hF_dom : ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ ≤ ∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ :=
    integral_mono hF_int hVi fun ω ↦
      hdom (t₀ + (h : ℝ)) ⟨by linarith [ht₀.1, h.coe_nonneg], hh_le_T⟩ (X h ω)
  have hX0_ae := multi_state_zero_ae hW h x₀ hX
  have h_dyn := multidim_controlled_dynkin_td hW h (shiftSmoothData F t₀) C u
    (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] (fun _ : Ω ↦ x₀))
    (memLp_const x₀) hX (zero_le (a := h)) le_rfl
  have h_dyn_lhs : ∫ ω, ((shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
        (shiftSmoothData F t₀).f 0 (X 0 ω)) ∂μ =
      ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ := by
    have h_eq : (fun ω ↦ (shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
          (shiftSmoothData F t₀).f 0 (X 0 ω)) =ᵐ[μ]
        fun ω ↦ F.f (t₀ + (h : ℝ)) (X h ω) - F.f t₀ x₀ :=
      hX0_ae.mono fun ω hω ↦ by simp [shiftSmoothData, hω]
    rw [integral_congr_ae h_eq,
      integral_sub hF_int (integrable_const _), integral_const, probReal_univ, one_smul]
  have hX_prod : MemLp (Function.uncurry X) 2 ((timeMeasureT h).prod μ) :=
    memLp_of_memLp_trim ℱ.predictable_le_prod hX.memLp
  have h_sq_p : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2‖ ^ 2) ((timeMeasureT h).prod μ) :=
    hX_prod.norm.integrable_sq
  have h_diff_sq_p : Integrable (fun z : ℝ≥0 × Ω ↦ ‖X z.1 z.2 - x₀‖ ^ 2)
      ((timeMeasureT h).prod μ) := (hX_prod.sub (memLp_const x₀)).norm.integrable_sq
  have h_pair_m : Measurable (fun z : ℝ≥0 × Ω ↦ (t₀ + (z.1 : ℝ), X z.1 z.2)) :=
    (measurable_const.add (NNReal.continuous_coe.measurable.comp measurable_fst)).prodMk
      (hX.predictable.measurable.mono ℱ.predictable_le_prod le_rfl)
  have h_tri_m : Measurable (fun z : ℝ≥0 × Ω ↦
      ((t₀ + (z.1 : ℝ), X z.1 z.2), u.control z.1 z.2)) :=
    h_pair_m.prodMk (u.predictable.measurable.mono ℱ.predictable_le_prod le_rfl)
  have h_ℓ_p : Integrable (fun z : ℝ≥0 × Ω ↦ ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2))
      ((timeMeasureT h).prod μ) :=
    ((integrable_const (Cℓ : ℝ)).add (h_sq_p.const_mul (Cℓ : ℝ))).mono'
      (hℓ_cont.comp_stronglyMeasurable h_tri_m.stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have := hℓ_grow (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2)
        change |ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2)| ≤
          (Cℓ : ℝ) + (Cℓ : ℝ) * ‖X z.1 z.2‖ ^ 2
        linarith)
  have h_ψ_p : Integrable (fun z : ℝ≥0 × Ω ↦ ψ (t₀ + (z.1 : ℝ)) (X z.1 z.2))
      ((timeMeasureT h).prod μ) :=
    ((integrable_const Cψ).add (h_sq_p.const_mul Cψ)).mono'
      (h_ham_cont.comp_stronglyMeasurable h_pair_m.stronglyMeasurable).aestronglyMeasurable
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have := hψ_grow (t₀ + (z.1 : ℝ)) (X z.1 z.2)
        change |ψ (t₀ + (z.1 : ℝ)) (X z.1 z.2)| ≤ Cψ + Cψ * ‖X z.1 z.2‖ ^ 2
        linarith)
  let genFn (z : ℝ≥0 × Ω) : ℝ :=
    F.ft (t₀ + (z.1 : ℝ)) (X z.1 z.2) +
      multidimControlledGenerator b σ (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2)
        (F.fx (t₀ + (z.1 : ℝ)) (X z.1 z.2)) (F.fxx (t₀ + (z.1 : ℝ)) (X z.1 z.2))
  have h_gen_p : Integrable genFn ((timeMeasureT h).prod μ) := by
    have h_m : AEStronglyMeasurable genFn ((timeMeasureT h).prod μ) := by
      have hc : Continuous (fun p : (ℝ × MultiState d) × U ↦
          F.ft p.1.1 p.1.2 +
            multidimControlledGenerator b σ p.1.1 p.1.2 p.2 (F.fx p.1.1 p.1.2) (F.fxx p.1.1 p.1.2))
          := by
        dsimp [multidimControlledGenerator]
        refine (F.continuous_ft.comp continuous_fst).add ?_
        refine (continuous_finsetSum Finset.univ fun i _ ↦
          ((F.continuous_fx.comp continuous_fst).clm_apply continuous_const).mul
            ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp hb_cont))).add
          (continuous_const.mul (continuous_finsetSum Finset.univ fun j _ ↦
            continuous_finsetSum Finset.univ fun i _ ↦
              continuous_finsetSum Finset.univ fun k _ ↦
                ((((F.continuous_fxx.comp continuous_fst).clm_apply continuous_const).clm_apply
                  continuous_const).mul
                  ((continuous_apply i).comp ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))).mul
                  ((continuous_apply k).comp ((PiLp.continuous_ofLp 2 _).comp (hσ_cont j)))))
      exact (hc.comp_stronglyMeasurable h_tri_m.stronglyMeasurable).aestronglyMeasurable
    refine ((integrable_const (Cψ + (Cℓ : ℝ))).add (h_sq_p.const_mul (Cψ + (Cℓ : ℝ)))).mono' h_m
      (ae_of_all _ fun z ↦ by
        rw [Real.norm_eq_abs]
        have hsum := multidim_generator_plus_cost_bound b σ ℓ hb_lip hσ_lip hb_bd hσ_bd
          hℓ_grow F (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2)
        have hl := hℓ_grow (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2)
        have htri := abs_sub (genFn z + ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2))
          (ℓ (t₀ + (z.1 : ℝ)) (X z.1 z.2) (u.control z.1 z.2))
        rw [add_sub_cancel_right] at htri
        dsimp [genFn, Cψ] at htri hsum ⊢
        linarith [hsum, hl, htri])
  have h_lower :
      ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ ≤ ε * (h : ℝ) := by
    have h_int_le :
        ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ ≤
        (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h,
          ℓ (t₀ + (s : ℝ)) (X s ω) (u.control s ω) ∂timeMeasure ∂μ) +
        (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, genFn (s, ω) ∂timeMeasure ∂μ) := by
      have hadd := integral_add h_ℓ_p.integral_prod_right h_gen_p.integral_prod_right
      change ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ ≤
        (∫ ω, ∫ s, ℓ (t₀ + (s : ℝ)) (X s ω) (u.control s ω) ∂(timeMeasureT h) ∂μ) +
        (∫ ω, ∫ s, genFn (s, ω) ∂(timeMeasureT h) ∂μ)
      rw [← hadd]
      refine integral_mono_ae h_ψ_p.integral_prod_right
        (h_ℓ_p.integral_prod_right.add h_gen_p.integral_prod_right) ?_
      filter_upwards [h_ψ_p.prod_left_ae, h_ℓ_p.prod_left_ae, h_gen_p.prod_left_ae] with ω h1 h2 h3
      have h_in := integral_add h2 h3
      rw [← h_in]
      exact integral_mono h1 (h2.add h3) fun s ↦ by
        dsimp [ψ, genFn]
        have hle := multidimHJBHamiltonian_le b σ ℓ hUc (t₀ + (s : ℝ)) (X s ω)
          (hb_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          (fun j ↦ (hσ_cont j).comp ((continuous_const.prodMk continuous_const).prodMk
            continuous_id))
          (hℓ_cont.comp ((continuous_const.prodMk continuous_const).prodMk continuous_id))
          (u.mem_constraint s ω) (F.fx (t₀ + (s : ℝ)) (X s ω)) (F.fxx (t₀ + (s : ℝ)) (X s ω))
        linarith
    have h_eq_dyn : ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ =
        ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, genFn (s, ω) ∂timeMeasure ∂μ := by
      have h_dyn_lhs' : ∫ ω, ((shiftSmoothData F t₀).f (h : ℝ) (X h ω) -
            (shiftSmoothData F t₀).f ((0 : ℝ≥0) : ℝ) (X 0 ω)) ∂μ =
          ∫ ω, F.f (t₀ + (h : ℝ)) (X h ω) ∂μ - F.f t₀ x₀ := by
        simpa only [NNReal.coe_zero] using h_dyn_lhs
      rw [← h_dyn_lhs', h_dyn]
      refine integral_congr_ae (ae_of_all _ fun ω ↦ integral_congr_ae (ae_of_all _ fun s ↦ ?_))
      dsimp [shiftSmoothData, C, shiftedDetControlledData, genFn, multidimControlledGenerator]
      ring
    linarith [h_int_le, h_eq_dyn, hF_dom, htouch, hdpp]
  have h_lower_avg :
      (h : ℝ) * (ψ t₀ x₀ - ε - K * C_exit * (h : ℝ)) ≤
      ∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ψ (t₀ + (s : ℝ)) (X s ω) ∂timeMeasure ∂μ := by
    have hsw := (MeasureTheory.integral_integral_swap
      (f := fun (s : ℝ≥0) ω ↦ ψ (t₀ + (s : ℝ)) (X s ω)) h_ψ_p).symm
    change _ ≤ ∫ ω, ∫ s, ψ (t₀ + (s : ℝ)) (X s ω) ∂(timeMeasureT h) ∂μ
    rw [hsw]
    have h_lhs_p : Integrable (fun z : ℝ≥0 × Ω ↦ ψ t₀ x₀ - ε - K * ‖X z.1 z.2 - x₀‖ ^ 2)
        ((timeMeasureT h).prod μ) := (integrable_const _).sub (h_diff_sq_p.const_mul K)
    calc (h : ℝ) * (ψ t₀ x₀ - ε - K * C_exit * (h : ℝ))
        = ∫ _s in Set.Ioc (0 : ℝ≥0) h, (ψ t₀ x₀ - ε - K * (C_exit * (h : ℝ))) ∂timeMeasure := by
          rw [setIntegral_const, smul_eq_mul, Measure.real,
            MathFin.ItoIntegralL2.timeMeasure_Ioc, ENNReal.toReal_ofReal (by simp [h.coe_nonneg])]
          simp only [NNReal.coe_zero, sub_zero]; ring
      _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) h,
            (ψ t₀ x₀ - ε - K * ∫ ω, ‖X s ω - x₀‖ ^ 2 ∂μ) ∂timeMeasure := by
          have : IsFiniteMeasure (timeMeasure.restrict (Set.Ioc (0 : ℝ≥0) h)) :=
            ⟨by simp [MathFin.ItoIntegralL2.timeMeasure_Ioc]⟩
          refine integral_mono_ae (integrable_const _)
            ((integrable_const _).sub (h_diff_sq_p.integral_prod_left.const_mul K)) ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
          have h1 := h_exit h hh_le_max u hX s hs.2
          have hs_r : (s : ℝ) ≤ (h : ℝ) := hs.2
          have h2 := mul_le_mul_of_nonneg_left
            (h1.trans (mul_le_mul_of_nonneg_left hs_r hCe_nn)) hK_nn
          linarith
      _ = ∫ s in Set.Ioc (0 : ℝ≥0) h,
            ∫ ω, (ψ t₀ x₀ - ε - K * ‖X s ω - x₀‖ ^ 2) ∂μ ∂timeMeasure := by
          refine integral_congr_ae ?_
          filter_upwards [h_diff_sq_p.prod_right_ae] with s hs
          rw [integral_sub (integrable_const _) (hs.const_mul K),
            integral_const, probReal_univ, one_smul, integral_const_mul]
      _ ≤ ∫ s in Set.Ioc (0 : ℝ≥0) h, ∫ ω, ψ (t₀ + (s : ℝ)) (X s ω) ∂μ ∂timeMeasure := by
          refine integral_mono_ae h_lhs_p.integral_prod_left h_ψ_p.integral_prod_left ?_
          filter_upwards [ae_restrict_mem measurableSet_Ioc, h_lhs_p.prod_right_ae,
            h_ψ_p.prod_right_ae] with s hs h1 h2
          exact integral_mono h1 h2 fun ω ↦ by
            have ht_lt : |(t₀ + (s : ℝ)) - t₀| < δ := by
              rw [add_sub_cancel_left, abs_of_nonneg s.coe_nonneg]
              exact lt_of_le_of_lt hs.2 hh_lt_δ
            linarith [(abs_le.mp (hmod (t₀ + (s : ℝ)) (X s ω) ht_lt)).1]
  have hh_kc : K * C_exit * (h : ℝ) ≤ ε := by
    have h1 : (h : ℝ) ≤ ε / (C_exit * K + 1) := min_le_right _ _
    have hd_pos : 0 < C_exit * K + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_right h1 hd_pos.le
    rw [div_mul_cancel₀ _ hd_pos.ne'] at h2; nlinarith [h.coe_nonneg, hε]
  have h_contra : ε * (h : ℝ) < (h : ℝ) * (ψ t₀ x₀ - ε - K * C_exit * (h : ℝ)) := by
    have h1 : ε < ψ t₀ x₀ - ε - K * C_exit * (h : ℝ) := by dsimp [ε] at hh_kc ⊢; linarith
    have h2 : (h : ℝ) * ε < (h : ℝ) * (ψ t₀ x₀ - ε - K * C_exit * (h : ℝ)) :=
      mul_lt_mul_of_pos_left h1 hh_pos
    linarith
  linarith

/-- **Multidimensional stochastic DPP implies Crandall–Lions viscosity solution (`16.09`):**
combining `multidim_dpp_implies_viscosity_subsolution` and
`multidim_dpp_implies_viscosity_supersolution`, any value function `V` satisfying the two-sided
multidimensional dynamic programming principle is a second-order parabolic viscosity solution of
`-∂_t V - H(t, x, D_x V, D²_x V) = 0` on `[0, T) × ℝ^d` with no smoothness assumption on `V`.

Adapted from [crandallishii1992]: differs from Section 8 by deriving the viscosity solution
property directly from controlled multidimensional Itô–Dynkin stochastic DPP inequalities. -/
@[main_result, cite crandallishii1992 "Section 8, parabolic second-order viscosity solution"
  (relation := adapted)]
theorem multidim_dpp_implies_viscosity_solution
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin m → ℝ≥0 → Ω → ℝ}
    [NormedAddCommGroup U] [NormedSpace ℝ U] [MeasurableSpace U] [BorelSpace U]
    [SecondCountableTopology U]
    (hW : IsOrthogonalFilteredBrownian W ℱ μ) (T : ℝ≥0)
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    {U_set : Set U} (hUc : IsCompact U_set) (hUne : U_set.Nonempty)
    {Lb Lσ M₀ Cℓ : ℝ≥0}
    (hb_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ b p.1.1 p.1.2 p.2))
    (hσ_cont : ∀ j, Continuous (fun p : (ℝ × MultiState d) × U ↦ σ p.1.1 p.1.2 p.2 j))
    (hℓ_cont : Continuous (fun p : (ℝ × MultiState d) × U ↦ ℓ p.1.1 p.1.2 p.2))
    (hb_lip : ∀ t a, LipschitzWith Lb (fun x ↦ b t x a))
    (hσ_lip : ∀ t a j, LipschitzWith Lσ (fun x ↦ σ t x a j))
    (hb_bd : ∀ t a, ‖b t 0 a‖ ≤ (M₀ : ℝ))
    (hσ_bd : ∀ t a j, ‖σ t 0 a j‖ ≤ (M₀ : ℝ))
    (hℓ_grow : ∀ t x a, |ℓ t x a| ≤ (Cℓ : ℝ) * (1 + ‖x‖ ^ 2))
    (V : ℝ → MultiState d → ℝ)
    (hdpp_sub : ∀ (t₀ : ℝ) (x₀ : MultiState d) (h : ℝ≥0),
      t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) → 0 < (h : ℝ) → t₀ + (h : ℝ) ≤ (T : ℝ) →
      ∀ (a : U) (ha : a ∈ U_set),
      let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
        (ℱ := ℱ) (μ := μ)
      let ua : AdmissibleControl ℱ U (fun _ _ ↦ U_set) :=
        ⟨fun _ _ ↦ a, stronglyMeasurable_const, fun _ _ ↦ ha⟩
      ∀ {X : ℝ≥0 → Ω → MultiState d}
        {bZ : Fin d → PredictableL2 μ ℱ h} {HZ : Fin d → Fin m → PredictableL2 μ ℱ h},
      IsMultiSDESolution hW h (C.toNonautonomousData ua.predictable) (fun _ ↦ x₀) X bZ HZ →
      Integrable (fun ω ↦ V (t₀ + (h : ℝ)) (X h ω)) μ ∧
      V t₀ x₀ ≤
        (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) a ∂timeMeasure ∂μ) +
        (∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ))
    (hdpp_sup : ∀ (t₀ : ℝ) (x₀ : MultiState d) (h : ℝ≥0) (ε : ℝ),
      t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ) → 0 < (h : ℝ) → t₀ + (h : ℝ) ≤ (T : ℝ) → 0 < ε →
      let C := shiftedDetControlledData b σ hb_cont hσ_cont hb_lip hσ_lip hb_bd hσ_bd t₀
        (ℱ := ℱ) (μ := μ)
      ∃ (u : AdmissibleControl ℱ U (fun _ _ ↦ U_set))
        (X : ℝ≥0 → Ω → MultiState d)
        (bZ : Fin d → PredictableL2 μ ℱ h) (HZ : Fin d → Fin m → PredictableL2 μ ℱ h),
      IsMultiSDESolution hW h (C.toNonautonomousData u.predictable) (fun _ ↦ x₀) X bZ HZ ∧
      Integrable (fun ω ↦ V (t₀ + (h : ℝ)) (X h ω)) μ ∧
      (∫ ω, ∫ s in Set.Ioc (0 : ℝ≥0) h, ℓ (t₀ + (s : ℝ)) (X s ω) (u.control s ω) ∂timeMeasure ∂μ) +
        (∫ ω, V (t₀ + (h : ℝ)) (X h ω) ∂μ) ≤ V t₀ x₀ + ε * (h : ℝ)) :
    IsMultidimViscositySolution b σ ℓ U_set T V :=
  ⟨multidim_dpp_implies_viscosity_subsolution hW T b σ ℓ hUc hUne hb_cont hσ_cont hℓ_cont
      hb_lip hσ_lip hb_bd hσ_bd hℓ_grow V hdpp_sub,
    multidim_dpp_implies_viscosity_supersolution hW T b σ ℓ hUc hUne hb_cont hσ_cont hℓ_cont
      hb_lip hσ_lip hb_bd hσ_bd hℓ_grow V hdpp_sup⟩

/-- **Consistency with classical backward HJB PDE:** if a `C^{1,2}` value function
`F : MultiItoSmoothData d` is a multidimensional second-order viscosity solution, then it satisfies
the pointwise backward stochastic HJB PDE `-∂_t F - H(t, x, D_x F, D²_x F) = 0` everywhere on
`[0, T) × ℝ^d`. -/
theorem multidim_viscosity_classical_hjb
    (b : ℝ → MultiState d → U → MultiState d)
    (σ : ℝ → MultiState d → U → Fin m → MultiState d)
    (ℓ : ℝ → MultiState d → U → ℝ)
    (U_set : Set U) (T : ℝ≥0) (F : MultiItoSmoothData d)
    (hvisc : IsMultidimViscositySolution b σ ℓ U_set T F.f) :
    ∀ t₀ ∈ Set.Ico (0 : ℝ) (T : ℝ), ∀ x₀ : MultiState d,
      -F.ft t₀ x₀ - multidimHJBHamiltonian b σ ℓ U_set t₀ x₀ (F.fx t₀ x₀) (F.fxx t₀ x₀) = 0 :=
  fun t₀ ht₀ x₀ ↦ le_antisymm
    (hvisc.1 F t₀ x₀ ht₀ rfl fun _ _ _ ↦ le_rfl)
    (hvisc.2 F t₀ x₀ ht₀ rfl fun _ _ _ ↦ le_rfl)

end ViscosityDPP

end OptimizationDynamics.OptimalControl.Stochastic
