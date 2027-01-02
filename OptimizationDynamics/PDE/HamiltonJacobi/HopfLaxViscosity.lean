/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import OptimizationDynamics.PDE.HamiltonJacobi.HopfLax
public import OptimizationDynamics.PDE.Viscosity.Multidim
public import OptimizationDynamics.Prox.FenchelConjugate
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.Tactic.Positivity.Finset

/-!
# The Hopf–Lax formula solves the Hamilton–Jacobi equation

For a convex superlinear Lagrangian `L : H → ℝ` on a real inner-product space `H` and
Hamiltonian `H(p) = L*(p) = ⨆ v, ⟪p, v⟫ - L v` (the real-valued Legendre–Fenchel transform of
`L`), the Hopf–Lax function `u(t, x) = hopfLax L t g x` solves the initial-value
Hamilton–Jacobi PDE

`∂ₜu + H(Du) = 0` on `(0, ∞) × H`, `u(0, x) = g(x)`.

## Main results

* `coe_legendreTransform_eq_fenchelConjugateOn`: bridge to `ConvexDuality.fenchelConjugateOn`.
* `hopfLax_sub_time_le`: backward dynamic-programming inequality from `hopfLax_add`.
* `exists_hopfLax_minimizer`: attainment of the infimum in finite dimensions under superlinearity.
* `hopfLax_tendsto_initial`: convergence to the Lipschitz initial data as `t → 0⁺`.
* `hopfLax_isLocalSubsolution`: viscosity subsolution inequality on any Hilbert space `H`
  (no infimum attainment required).
* `hopfLax_isLocalSupersolution_of_minimizer`: viscosity supersolution inequality wherever a
  minimizer exists.
* `hopfLax_isLocalSolution`: full viscosity solution on `(0, ∞) × H` in finite dimensions.
* `hopfLax_classical_of_differentiableAt`: classical PDE at every point of differentiability.

## References

* [evans2010], §3.3.2(b)–(c), Theorems 4 & 5, pp. 124–131; §10.2.
-/

@[expose] public section

open Set Filter Topology
open scoped InnerProductSpace NNReal

namespace OptimizationDynamics

section LegendreTransform

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Real-valued Legendre–Fenchel transform `L*(p) = ⨆ v, ⟪p, v⟫ - L v` on a real
inner-product space `H`. When `L` is superlinear, the supremum is finite for every `p : H`. -/
noncomputable def legendreTransform (L : H → ℝ) (p : H) : ℝ :=
  ⨆ v : H, ⟪p, v⟫_ℝ - L v

/-- Superlinearity (coercivity of `L v / ‖v‖ → +∞`): for every slope `R`, there is a constant
`C` such that `R * ‖v‖ - C ≤ L v` for all `v : H`. -/
def IsSuperlinear (L : H → ℝ) : Prop :=
  ∀ R : ℝ, ∃ C : ℝ, ∀ v : H, R * ‖v‖ - C ≤ L v

/-- For a superlinear Lagrangian, `v ↦ ⟪p, v⟫ - L v` is bounded above for every `p : H`. -/
theorem IsSuperlinear.bddAbove_inner_sub {L : H → ℝ} (hL : IsSuperlinear L) (p : H) :
    BddAbove (range fun v : H ↦ ⟪p, v⟫_ℝ - L v) := by
  obtain ⟨C, hC⟩ := hL ‖p‖
  refine ⟨C, ?_⟩
  rintro _ ⟨v, rfl⟩
  have hcs : ⟪p, v⟫_ℝ ≤ ‖p‖ * ‖v‖ := real_inner_le_norm p v
  linarith [hC v]

/-- Fenchel–Young lower bound for the real-valued Legendre–Fenchel transform. -/
theorem inner_sub_le_legendreTransform {L : H → ℝ} {p v : H}
    (hbd : BddAbove (range fun w : H ↦ ⟪p, w⟫_ℝ - L w)) :
    ⟪p, v⟫_ℝ - L v ≤ legendreTransform L p :=
  le_ciSup hbd v

/-- Upper bound criterion for the real-valued Legendre–Fenchel transform. -/
theorem legendreTransform_le_iff {L : H → ℝ} {p : H} {r : ℝ}
    (hbd : BddAbove (range fun w : H ↦ ⟪p, w⟫_ℝ - L w)) :
    legendreTransform L p ≤ r ↔ ∀ v : H, ⟪p, v⟫_ℝ - L v ≤ r := by
  constructor
  · intro h v
    exact (inner_sub_le_legendreTransform hbd).trans h
  · intro h
    exact ciSup_le h

/-- Exact bridge between `legendreTransform` and `ConvexDuality.fenchelConjugateOn`. -/
theorem coe_legendreTransform_eq_fenchelConjugateOn {L : H → ℝ} {p : H}
    (hbd : BddAbove (range fun w : H ↦ ⟪p, w⟫_ℝ - L w)) :
    (legendreTransform L p : EReal) = ConvexDuality.fenchelConjugateOn L univ (innerSL ℝ p) := by
  apply le_antisymm
  · by_contra hnot
    push Not at hnot
    have htop : ConvexDuality.fenchelConjugateOn L univ (innerSL ℝ p) ≠ ⊤ := by
      obtain ⟨M, hM⟩ := hbd
      refine ne_top_of_le_ne_top (EReal.coe_ne_top M) ?_
      exact ConvexDuality.fenchelConjugateOn_le_coe_iff.mpr fun v _ ↦ by
        simpa [innerSL_apply_apply] using hM (mem_range_self v)
    have hbot : ConvexDuality.fenchelConjugateOn L univ (innerSL ℝ p) ≠ ⊥ :=
      ConvexDuality.fenchelConjugateOn_ne_bot univ_nonempty (innerSL ℝ p)
    set r : ℝ := (ConvexDuality.fenchelConjugateOn L univ (innerSL ℝ p)).toReal
    have hr : ConvexDuality.fenchelConjugateOn L univ (innerSL ℝ p) = (r : EReal) :=
      (EReal.coe_toReal htop hbot).symm
    rw [hr, EReal.coe_lt_coe_iff] at hnot
    have hle : legendreTransform L p ≤ r := by
      refine ciSup_le fun v ↦ ?_
      have hv := ConvexDuality.apply_sub_le_fenchelConjugateOn (f := L) (s := univ)
        (u := innerSL ℝ p) (mem_univ v)
      rw [hr, EReal.coe_le_coe_iff, innerSL_apply_apply] at hv
      exact hv
    linarith
  · exact ConvexDuality.fenchelConjugateOn_le_coe_iff.mpr fun v _ ↦ by
      simpa [innerSL_apply_apply] using inner_sub_le_legendreTransform hbd

omit [InnerProductSpace ℝ H] in
/-- A superlinear Lagrangian is bounded below. -/
theorem IsSuperlinear.bddBelow_range {L : H → ℝ} (hL : IsSuperlinear L) :
    BddBelow (range L) := by
  obtain ⟨C, hC⟩ := hL 0
  refine ⟨-C, ?_⟩
  rintro _ ⟨v, rfl⟩
  have h := hC v
  simp only [zero_mul, zero_sub] at h
  exact h

/-- For a superlinear Lagrangian and Lipschitz initial data, the Hopf–Lax objective at every
positive time `t > 0` is bounded below. -/
theorem bddBelow_hopfLax_of_superlinear_lipschitz {L g : H → ℝ} {K : ℝ≥0} {t : ℝ}
    (hL : IsSuperlinear L) (hg : LipschitzWith K g) (ht : 0 < t) (x : H) :
    BddBelow (range fun y : H ↦ t * L (t⁻¹ • (x - y)) + g y) := by
  obtain ⟨C, hC⟩ := hL (K : ℝ)
  refine ⟨g x - t * C, ?_⟩
  rintro _ ⟨y, rfl⟩
  have hnorm : ‖t⁻¹ • (x - y)‖ = t⁻¹ * ‖x - y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
  have hLbd : (K : ℝ) * (t⁻¹ * ‖x - y‖) - C ≤ L (t⁻¹ • (x - y)) := by
    rw [← hnorm]; exact hC _
  have hgbd : g x - g y ≤ (K : ℝ) * ‖x - y‖ := by
    have h := hg.dist_le_mul x y
    rw [Real.dist_eq, dist_eq_norm] at h
    exact (le_abs_self _).trans h
  have htbd : (K : ℝ) * ‖x - y‖ - t * C ≤ t * L (t⁻¹ • (x - y)) := by
    have hm := mul_le_mul_of_nonneg_left hLbd ht.le
    have hcancel : t * ((K : ℝ) * (t⁻¹ * ‖x - y‖) - C) = (K : ℝ) * ‖x - y‖ - t * C := by
      field_simp
    linarith
  linarith

end LegendreTransform

section HopfLaxPDE

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Backward dynamic-programming inequality** for the Hopf–Lax operator:
for `0 < h < t` and any velocity `q : H`, `u(t, x) - u(t - h, x - h • q) ≤ h * L q`. -/
theorem hopfLax_sub_time_le {L g : H → ℝ} {t h : ℝ} {x q : H}
    (hL : ConvexOn ℝ univ L) (hh : 0 < h) (hht : h < t)
    (hfirst : ∀ y : H, BddBelow (range fun z : H ↦ (t - h) * L ((t - h)⁻¹ • (y - z)) + g z))
    (hcombined : BddBelow (range fun z : H ↦ t * L (t⁻¹ • (x - z)) + g z)) :
    hopfLax L t g x - hopfLax L (t - h) g (x - h • q) ≤ h * L q := by
  have hs : 0 < t - h := sub_pos.mpr hht
  have hsum : (t - h) + h = t := by ring
  have hcomb' : BddBelow (range fun z : H ↦
      ((t - h) + h) * L (((t - h) + h)⁻¹ • (x - z)) + g z) := by
    simpa [hsum] using hcombined
  have hsemi : hopfLax L t g x = hopfLax L h (hopfLax L (t - h) g) x := by
    simpa [hsum] using hopfLax_add hL hs hh hfirst hcomb'
  have hpoint : hopfLax L t g x ≤ h * L q + hopfLax L (t - h) g (x - h • q) := by
    rw [hsemi]
    have hbd2 : BddBelow (range fun y : H ↦
        h * L (h⁻¹ • (x - y)) + hopfLax L (t - h) g y) := by
      refine ⟨hopfLax L t g x, ?_⟩
      rintro _ ⟨y, rfl⟩
      dsimp only
      rw [hopfLax_eq_iInf hs]
      apply le_add_ciInf
      intro z
      have hcost : t * L (t⁻¹ • (x - z)) ≤
          h * L (h⁻¹ • (x - y)) + (t - h) * L ((t - h)⁻¹ • (y - z)) := by
        have htpos : 0 < t := lt_trans hh hht
        have hweights : h / t + (t - h) / t = 1 := by
          rw [← add_div, add_sub_cancel, div_self htpos.ne']
        have hd : (h / t) • (h⁻¹ • (x - y)) + ((t - h) / t) • ((t - h)⁻¹ • (y - z)) =
            t⁻¹ • (x - z) := by
          rw [smul_smul, smul_smul]
          have c1 : h / t * h⁻¹ = t⁻¹ := by field_simp
          have c2 : (t - h) / t * (t - h)⁻¹ = t⁻¹ := by field_simp
          rw [c1, c2, ← smul_add, sub_add_sub_cancel]
        have hc := hL.2 (mem_univ (h⁻¹ • (x - y))) (mem_univ ((t - h)⁻¹ • (y - z)))
          (div_nonneg hh.le htpos.le) (div_nonneg hs.le htpos.le) hweights
        rw [hd, smul_eq_mul, smul_eq_mul] at hc
        calc
          _ ≤ t * (h / t * L (h⁻¹ • (x - y)) + (t - h) / t * L ((t - h)⁻¹ • (y - z))) :=
            mul_le_mul_of_nonneg_left hc htpos.le
          _ = _ := by field_simp
      linarith [hopfLax_le (lt_trans hh hht) hcombined z]
    have hle := hopfLax_le hh hbd2 (x - h • q)
    have hvel : h⁻¹ • (x - (x - h • q)) = q := by
      simp [sub_sub_cancel, smul_smul, hh.ne']
    rw [hvel] at hle
    exact hle
  linarith

/-- **Forward cost lower bound from a minimizer.** If `y` attains the infimum in
`hopfLax L t g x`, then along `v = t⁻¹ • (x - y)` we have
`h * L v ≤ hopfLax L t g x - hopfLax L (t - h) g (x - h • v)` for all `0 < h < t`. -/
theorem hopfLax_sub_time_ge_of_minimizer {L g : H → ℝ} {t h : ℝ} {x y : H}
    (hh : 0 < h) (hht : h < t)
    (hfirst : BddBelow (range fun z : H ↦
      (t - h) * L ((t - h)⁻¹ • ((x - h • (t⁻¹ • (x - y))) - z)) + g z))
    (hmin : hopfLax L t g x = t * L (t⁻¹ • (x - y)) + g y) :
    h * L (t⁻¹ • (x - y)) ≤
      hopfLax L t g x - hopfLax L (t - h) g (x - h • (t⁻¹ • (x - y))) := by
  set v : H := t⁻¹ • (x - y)
  have hs : 0 < t - h := sub_pos.mpr hht
  have hvel : (t - h)⁻¹ • ((x - h • v) - y) = v := by
    have hdiff : (x - h • v) - y = (t - h) • v := by
      have ht_ne : t ≠ 0 := (lt_trans hh hht).ne'
      have htv : t • v = x - y := by simp [v, smul_smul, ht_ne]
      rw [sub_right_comm, ← htv, sub_smul]
    simp [hdiff, smul_smul, hs.ne']
  have hle : hopfLax L (t - h) g (x - h • v) ≤ (t - h) * L v + g y := by
    have h := hopfLax_le hs hfirst y
    rwa [hvel] at h
  rw [hmin]
  linarith

/-- **Time Lipschitz bound** for `hopfLax L · g x` on `[0, ∞)` with Lipschitz initial data `g`
and a superlinear Lagrangian `L` (Evans §3.3.2(b), Lemma 2, (29)–(30)). -/
theorem hopfLax_abs_sub_time_le {L g : H → ℝ} {K : ℝ≥0} {C : ℝ} {t s : ℝ} {x : H}
    (hL : ConvexOn ℝ univ L) (hLsup : IsSuperlinear L)
    (hC : ∀ v : H, (K : ℝ) * ‖v‖ - C ≤ L v)
    (hg : LipschitzWith K g) (hs : 0 ≤ s) (ht : 0 ≤ t) :
    |hopfLax L t g x - hopfLax L s g x| ≤ max |L 0| C * |t - s| := by
  have hstep : ∀ {a b : ℝ}, 0 ≤ a → a ≤ b →
      |hopfLax L b g x - hopfLax L a g x| ≤ max |L 0| C * (b - a) := by
    intro a b ha hab
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    have hh : 0 < b - a := sub_pos.mpr hlt
    have hfin_all : ∀ {τ : ℝ}, 0 < τ → ∀ z : H,
        BddBelow (range fun y : H ↦ τ * L (τ⁻¹ • (z - y)) + g y) := fun hτ z ↦
      bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg hτ z
    have hsemi : hopfLax L b g x = hopfLax L (b - a) (hopfLax L a g) x := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · simp
      · have hsum : a + (b - a) = b := by ring
        simpa [hsum] using hopfLax_add hL hap hh (hfin_all hap)
          (by simpa [hsum] using hfin_all (add_pos hap hh) x)
    have hlip_a : LipschitzWith K (hopfLax L a g) := by
      rcases eq_or_lt_of_le ha with rfl | hap
      · simpa using hg
      · exact hopfLax_lipschitzWith hap hg (hfin_all hap)
    have hfin_b : BddBelow (range fun y : H ↦
        (b - a) * L ((b - a)⁻¹ • (x - y)) + hopfLax L a g y) :=
      bddBelow_hopfLax_of_superlinear_lipschitz hLsup hlip_a hh x
    have hupper : hopfLax L b g x - hopfLax L a g x ≤ (b - a) * L 0 := by
      rw [hsemi]
      have hle := hopfLax_le hh hfin_b x
      simp only [sub_self, smul_zero] at hle
      linarith
    have hlower : -(b - a) * C ≤ hopfLax L b g x - hopfLax L a g x := by
      rw [hsemi, hopfLax_eq_iInf hh]
      have hle : hopfLax L a g x - (b - a) * C ≤
          ⨅ y : H, (b - a) * L ((b - a)⁻¹ • (x - y)) + hopfLax L a g y := by
        apply le_ciInf
        intro y
        have hnorm : ‖(b - a)⁻¹ • (x - y)‖ = (b - a)⁻¹ * ‖x - y‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hh)]
        have hLbd : (K : ℝ) * ((b - a)⁻¹ * ‖x - y‖) - C ≤ L ((b - a)⁻¹ • (x - y)) := by
          rw [← hnorm]; exact hC _
        have hgbd : hopfLax L a g x - hopfLax L a g y ≤ (K : ℝ) * ‖x - y‖ := by
          have hd := hlip_a.dist_le_mul x y
          rw [Real.dist_eq, dist_eq_norm] at hd
          exact (le_abs_self _).trans hd
        have hm := mul_le_mul_of_nonneg_left hLbd hh.le
        have hcancel : (b - a) * ((K : ℝ) * ((b - a)⁻¹ * ‖x - y‖) - C) =
            (K : ℝ) * ‖x - y‖ - (b - a) * C := by field_simp
        linarith
      linarith
    rw [abs_le]
    have hM1 : L 0 ≤ max |L 0| C := (le_abs_self (L 0)).trans (le_max_left _ _)
    have hM2 : C ≤ max |L 0| C := le_max_right _ _
    constructor
    · nlinarith
    · nlinarith
  rcases le_total s t with hst | hts
  · rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact hstep hs hst
  · rw [abs_sub_comm (hopfLax L t g x), abs_sub_comm t s, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact hstep ht hts

/-- As `t → 0⁺`, `hopfLax L t g x → g x` (in fact uniformly in `x : H`). -/
theorem hopfLax_tendsto_initial {L g : H → ℝ} {K : ℝ≥0} {x : H}
    (hL : ConvexOn ℝ univ L) (hLsup : IsSuperlinear L) (hg : LipschitzWith K g) :
    Tendsto (fun t : ℝ ↦ hopfLax L t g x) (𝓝[>] 0) (𝓝 (g x)) := by
  obtain ⟨C, hC⟩ := hLsup (K : ℝ)
  set M : ℝ := max |L 0| C
  have hzero : Tendsto (fun t : ℝ ↦ M * t) (𝓝[>] 0) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := M)).mul
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)) (a := (0 : ℝ))))
    simpa using h
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hzero.eventually (gt_mem_nhds hε), self_mem_nhdsWithin] with t ht hpos
  rw [Real.dist_eq]
  have hbd := hopfLax_abs_sub_time_le hL hLsup hC hg le_rfl hpos.le (x := x)
  simp only [hopfLax_zero, sub_zero, abs_of_pos hpos] at hbd
  exact lt_of_le_of_lt hbd ht

/-- **Hopf–Lax satisfies the viscosity subsolution inequality on any real inner-product space**
without assuming infimum attainment.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.2, Example 1; §3.3.2(b)" (relation := adapted)]
theorem hopfLax_isLocalSubsolution {L g : H → ℝ} {K : ℝ≥0}
    (hL : ConvexOn ℝ univ L) (hLsup : IsSuperlinear L) (hg : LipschitzWith K g) :
    PDE.Viscosity.Multidim.IsLocalSubsolutionOn
      (fun _ _ p ↦ legendreTransform L p) (Ioi 0 ×ˢ univ) (Ioi 0) univ (hopfLax L · g) := by
  intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hmax⟩
  have hφ_fd :=
    (PDE.Viscosity.Multidim.testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
  have hle : legendreTransform L (φx t x) ≤ -φt t x :=
    (legendreTransform_le_iff (hLsup.bddAbove_inner_sub (φx t x))).mpr fun q ↦ by
      have hray := PDE.Viscosity.Multidim.hasDerivAt_backward_ray (q := q) hφ_fd
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ), φ t x - φ (t - h) (x - h • q) ≤ h * L q := by
        have hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (t - h, x - h • q) (t, x) < r := by
          have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • q)) := by fun_prop
          have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • q)) (𝓝[>] 0) (𝓝 (t, x)) := by
            simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
          exact htend.eventually (Metric.ball_mem_nhds (t, x) hr)
        filter_upwards [hdist, Ioo_mem_nhdsGT (show (0 : ℝ) < t from ht)] with h hd ⟨hh, hht⟩
        have hmem : (t - h, x - h • q) ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set H)) ∩ Metric.ball (t, x) r :=
          ⟨⟨sub_pos.mpr hht, mem_univ _⟩, hd⟩
        have hm := hmax hmem
        change hopfLax L (t - h) g (x - h • q) - φ (t - h) (x - h • q) ≤
          hopfLax L t g x - φ t x at hm
        have hdp := hopfLax_sub_time_le hL hh hht
          (fun y ↦ bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg (sub_pos.mpr hht) y)
          (bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg ht x) (q := q)
        linarith
      have hq := PDE.Viscosity.Multidim.le_of_hasDerivAt_zero_right_le hray (by simp) hbd
      linarith
  linarith

/-- **Hopf–Lax satisfies the viscosity supersolution inequality** at every point `(t, x)` with
`t > 0` where the infimum in `hopfLax L t g x` is attained. -/
theorem hopfLax_isLocalSupersolution_of_minimizers {L g : H → ℝ} {K : ℝ≥0}
    (hLsup : IsSuperlinear L) (hg : LipschitzWith K g)
    (hmin : ∀ t : ℝ, 0 < t → ∀ x : H,
      ∃ y : H, hopfLax L t g x = t * L (t⁻¹ • (x - y)) + g y) :
    PDE.Viscosity.Multidim.IsLocalSupersolutionOn
      (fun _ _ p ↦ legendreTransform L p) (Ioi 0 ×ˢ univ) (Ioi 0) univ (hopfLax L · g) := by
  intro φ φt φx t x ht _ hφt hφx hφtc hφxc ⟨r, hr, hminφ⟩
  obtain ⟨y, hy⟩ := hmin t ht x
  set v : H := t⁻¹ • (x - y)
  have hφ_fd :=
    (PDE.Viscosity.Multidim.testFun_hasStrictFDerivAt hφt hφx hφtc hφxc (t, x)).hasFDerivAt
  have hray := PDE.Viscosity.Multidim.hasDerivAt_backward_ray (q := v) hφ_fd
  have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ), h * L v ≤ φ t x - φ (t - h) (x - h • v) := by
    have hdist : ∀ᶠ h in 𝓝[>] (0 : ℝ), dist (t - h, x - h • v) (t, x) < r := by
      have hcont : Continuous (fun h : ℝ ↦ (t - h, x - h • v)) := by fun_prop
      have htend : Tendsto (fun h : ℝ ↦ (t - h, x - h • v)) (𝓝[>] 0) (𝓝 (t, x)) := by
        simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
      exact htend.eventually (Metric.ball_mem_nhds (t, x) hr)
    filter_upwards [hdist, Ioo_mem_nhdsGT (show (0 : ℝ) < t from ht)] with h hd ⟨hh, hht⟩
    have hmem : (t - h, x - h • v) ∈ (Ioi (0 : ℝ) ×ˢ (univ : Set H)) ∩ Metric.ball (t, x) r :=
      ⟨⟨sub_pos.mpr hht, mem_univ _⟩, hd⟩
    have hm := hminφ hmem
    change hopfLax L t g x - φ t x ≤
      hopfLax L (t - h) g (x - h • v) - φ (t - h) (x - h • v) at hm
    have hdp := hopfLax_sub_time_ge_of_minimizer hh hht
      (bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg (sub_pos.mpr hht) (x - h • v)) hy
    linarith
  have hge := PDE.Viscosity.Multidim.ge_of_hasDerivAt_zero_right_ge hray (by simp) hbd
  have hfy : ⟪φx t x, v⟫_ℝ - L v ≤ legendreTransform L (φx t x) :=
    inner_sub_le_legendreTransform (hLsup.bddAbove_inner_sub (φx t x))
  linarith

/-- **Classical solution at every point of differentiability** (Evans §3.3.2(b), Theorem 4):
at any `(t, x)` with `t > 0` where `hopfLax L · g` is Fréchet differentiable and attains its
infimum, `ut + L*(ux) = 0`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§3.3.2(b), Theorem 4, pp. 127–128" (relation := adapted)]
theorem hopfLax_classical_of_differentiableAt {L g : H → ℝ} {K : ℝ≥0}
    {t : ℝ} {x : H} {ut : ℝ} {ux : H}
    (hL : ConvexOn ℝ univ L) (hLsup : IsSuperlinear L) (hg : LipschitzWith K g)
    (ht : 0 < t)
    (hdiff : HasFDerivAt (Function.uncurry (hopfLax L · g))
      ((ContinuousLinearMap.toSpanSingleton ℝ ut).coprod (innerSL ℝ ux)) (t, x))
    (hmin : ∃ y : H, hopfLax L t g x = t * L (t⁻¹ • (x - y)) + g y) :
    ut + legendreTransform L ux = 0 := by
  have hle : ut + legendreTransform L ux ≤ 0 := by
    have h := (legendreTransform_le_iff (hLsup.bddAbove_inner_sub ux) (r := -ut)).mpr fun q ↦ by
      have hray := PDE.Viscosity.Multidim.hasDerivAt_backward_ray (q := q) hdiff
      have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
          hopfLax L t g x - hopfLax L (t - h) g (x - h • q) ≤ h * L q := by
        filter_upwards [Ioo_mem_nhdsGT ht] with h ⟨hh, hht⟩
        exact hopfLax_sub_time_le hL hh hht
          (fun y ↦ bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg (sub_pos.mpr hht) y)
          (bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg ht x)
      have hq := PDE.Viscosity.Multidim.le_of_hasDerivAt_zero_right_le hray (by simp) hbd
      linarith
    linarith
  have hge : 0 ≤ ut + legendreTransform L ux := by
    obtain ⟨y, hy⟩ := hmin
    set v : H := t⁻¹ • (x - y)
    have hray := PDE.Viscosity.Multidim.hasDerivAt_backward_ray (q := v) hdiff
    have hbd : ∀ᶠ h in 𝓝[>] (0 : ℝ),
        h * L v ≤ hopfLax L t g x - hopfLax L (t - h) g (x - h • v) := by
      filter_upwards [Ioo_mem_nhdsGT ht] with h ⟨hh, hht⟩
      exact hopfLax_sub_time_ge_of_minimizer hh hht
        (bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg (sub_pos.mpr hht) (x - h • v)) hy
    have hv := PDE.Viscosity.Multidim.ge_of_hasDerivAt_zero_right_ge hray (by simp) hbd
    have hfy : ⟪ux, v⟫_ℝ - L v ≤ legendreTransform L ux :=
      inner_sub_le_legendreTransform (hLsup.bddAbove_inner_sub ux)
    linarith
  exact le_antisymm hle hge

section FiniteDimensional

variable [FiniteDimensional ℝ H]

/-- **Attainment of the Hopf–Lax infimum** in finite dimensions for a lower semicontinuous
superlinear Lagrangian and Lipschitz initial data. -/
theorem exists_hopfLax_minimizer {L g : H → ℝ} {K : ℝ≥0} {t : ℝ} {x : H}
    (hLlsc : LowerSemicontinuous L) (hLsup : IsSuperlinear L)
    (hg : LipschitzWith K g) (ht : 0 < t) :
    ∃ y : H, hopfLax L t g x = t * L (t⁻¹ • (x - y)) + g y := by
  let F : H → ℝ := fun y ↦ t * L (t⁻¹ • (x - y)) + g y
  have hbd : BddBelow (range F) := bddBelow_hopfLax_of_superlinear_lipschitz hLsup hg ht x
  obtain ⟨C, hC⟩ := hLsup ((K : ℝ) + 1)
  set R : ℝ := t * (max |L 0| C + 1) + t * C
  have hR_pos : 0 ≤ R := by
    have h0' : -L 0 ≤ C := by
      have := hC 0
      simp only [norm_zero, mul_zero, zero_sub] at this
      linarith
    have h1 : 0 ≤ max |L 0| C + C := by
      linarith [le_max_left |L 0| C, le_abs_self (L 0)]
    change 0 ≤ t * (max |L 0| C + 1) + t * C
    nlinarith
  have hcomp : IsCompact (Metric.closedBall x R) := isCompact_closedBall x R
  have hne : (Metric.closedBall x R).Nonempty := ⟨x, Metric.mem_closedBall_self hR_pos⟩
  have hFlsc : LowerSemicontinuous F := by
    have h1 : LowerSemicontinuous (fun y : H ↦ L (t⁻¹ • (x - y))) :=
      hLlsc.comp (by fun_prop)
    have h2 : LowerSemicontinuous (fun y : H ↦ t * L (t⁻¹ • (x - y))) := by
      intro y r hr
      have hr' : r / t < L (t⁻¹ • (x - y)) := (div_lt_iff₀ ht).mpr (by linarith)
      filter_upwards [h1 y (r / t) hr'] with z hz
      have := (div_lt_iff₀ ht).mp hz
      linarith
    exact h2.add hg.continuous.lowerSemicontinuous
  obtain ⟨y₀, hy₀_mem, hy₀_min⟩ :=
    (hFlsc.lowerSemicontinuousOn (Metric.closedBall x R)).exists_isMinOn hne hcomp
  have hle_all : ∀ y : H, F y₀ ≤ F y := by
    intro y
    by_cases hy : y ∈ Metric.closedBall x R
    · exact hy₀_min hy
    · have hdist : R < ‖x - y‖ := by
        have := not_le.mp (show ¬ dist y x ≤ R from fun hd ↦ hy (Metric.mem_closedBall.mpr hd))
        rwa [dist_comm, dist_eq_norm] at this
      have hFx : F x = t * L 0 + g x := by simp [F]
      have hnorm : ‖t⁻¹ • (x - y)‖ = t⁻¹ * ‖x - y‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht)]
      have hLbd : ((K : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - C ≤ L (t⁻¹ • (x - y)) := by
        rw [← hnorm]; exact hC _
      have hgbd : g x - g y ≤ (K : ℝ) * ‖x - y‖ := by
        have hd := hg.dist_le_mul x y
        rw [Real.dist_eq, dist_eq_norm] at hd
        exact (le_abs_self _).trans hd
      have hFy_ge : ‖x - y‖ - t * C + g x ≤ F y := by
        have hm := mul_le_mul_of_nonneg_left hLbd ht.le
        have hcancel : t * (((K : ℝ) + 1) * (t⁻¹ * ‖x - y‖) - C) =
            (K : ℝ) * ‖x - y‖ + ‖x - y‖ - t * C := by field_simp
        dsimp [F]
        linarith
      have hy₀_le_x : F y₀ ≤ F x := hy₀_min (Metric.mem_closedBall_self hR_pos)
      have hL0 : L 0 ≤ max |L 0| C := (le_abs_self (L 0)).trans (le_max_left _ _)
      have hR_def : R = t * (max |L 0| C + 1) + t * C := rfl
      have hmulL : t * L 0 ≤ t * max |L 0| C := mul_le_mul_of_nonneg_left hL0 ht.le
      linarith
  refine ⟨y₀, ?_⟩
  rw [hopfLax_eq_iInf ht]
  exact le_antisymm (ciInf_le hbd y₀) (le_ciInf hle_all)

/-- **The Hopf–Lax formula is a viscosity solution of `∂ₜu + L*(Du) = 0` on `(0, ∞) × H`**
in finite dimensions for any convex, lower semicontinuous, superlinear Lagrangian `L` and
Lipschitz initial data `g`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "§10.2; §3.3.2(b)" (relation := adapted)]
theorem hopfLax_isLocalSolution {L g : H → ℝ} {K : ℝ≥0}
    (hL : ConvexOn ℝ univ L) (hLlsc : LowerSemicontinuous L) (hLsup : IsSuperlinear L)
    (hg : LipschitzWith K g) :
    PDE.Viscosity.Multidim.IsLocalSolutionOn
      (fun _ _ p ↦ legendreTransform L p) (Ioi 0 ×ˢ univ) (Ioi 0) univ (hopfLax L · g) :=
  ⟨hopfLax_isLocalSubsolution hL hLsup hg,
    hopfLax_isLocalSupersolution_of_minimizers hLsup hg
      (fun _ ht _ ↦ exists_hopfLax_minimizer hLlsc hLsup hg ht)⟩

end FiniteDimensional

end HopfLaxPDE

end OptimizationDynamics
