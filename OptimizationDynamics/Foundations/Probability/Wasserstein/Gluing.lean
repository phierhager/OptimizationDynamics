/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Foundations.Probability.Wasserstein.Basic
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import OptimizationDynamics.Meta.Provenance

/-!
# Constructed gluing of finite measure couplings and Wasserstein-1 triangles

Native standard-Borel disintegration constructs a joint measure from two finite
couplings with a common marginal. Both adjacent pair marginals are retained,
including zero and empty cases. The endpoint marginal transfers measurable
extended nonnegative triangular costs. Taking the existing coupling infima then
proves the extended W1 triangle without assuming optimal plans. The real form
requires finite extended leg costs. No coupling or distance is redefined.
-/

@[expose] public section

noncomputable section

open MeasureTheory Set
open scoped ENNReal

namespace ProbabilityTheory

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  {p : Measure α} {q : Measure β} {r : Measure γ}
  {π : Measure (α × β)} {ρ : Measure (β × γ)}

/-- Marginalizing a joint law with the prescribed adjacent pair marginals
gives a coupling of the endpoint measures. No finiteness or Borel assumption is needed. -/
theorem isCoupling_endpoints_of_pair_marginals {Γ : Measure ((α × β) × γ)}
    (hleft : Γ.map Prod.fst = π) (hright : Γ.map (fun x ↦ (x.1.2, x.2)) = ρ)
    (hπ : IsCoupling π p q) (hρ : IsCoupling ρ q r) :
    IsCoupling (Γ.map (fun x ↦ (x.1.1, x.2))) p r := by
  constructor
  · rw [Measure.map_map measurable_fst (by fun_prop)]
    calc
      _ = (Γ.map Prod.fst).map Prod.fst := (Measure.map_map measurable_fst measurable_fst).symm
      _ = p := by rw [hleft, hπ.map_fst]
  · rw [Measure.map_map measurable_snd (by fun_prop)]
    calc
      _ = (Γ.map (fun x ↦ (x.1.2, x.2))).map Prod.snd :=
        (Measure.map_map measurable_snd (by fun_prop)).symm
      _ = r := by rw [hright, hρ.map_snd]

section StandardBorel

variable [StandardBorelSpace γ]

section Nonempty

variable [Nonempty γ] [IsFiniteMeasure π] [IsFiniteMeasure ρ]

/-- The actual finite joint law formed by disintegrating the second coupling
and extending its conditional kernel over the first coupling. The target space is nonempty. -/
def gluingMeasure (π : Measure (α × β)) (ρ : Measure (β × γ)) [IsFiniteMeasure ρ] :
    Measure ((α × β) × γ) :=
  π ⊗ₘ (Kernel.comap ρ.condKernel Prod.snd measurable_snd)

/-- The constructed joint law retains the first pair marginal. -/
theorem gluingMeasure_map_fst : (gluingMeasure π ρ).map Prod.fst = π := by
  exact Measure.fst_compProd _ _

/-- The constructed joint law retains the second pair marginal. -/
theorem gluingMeasure_map_right (hπ : IsCoupling π p q) (hρ : IsCoupling ρ q r) :
    (gluingMeasure π ρ).map (fun x ↦ (x.1.2, x.2)) = ρ := by
  calc
    _ = (π.map Prod.snd) ⊗ₘ ρ.condKernel := by
      ext s hs
      rw [Measure.map_apply (by fun_prop) hs, gluingMeasure,
        Measure.compProd_apply (hs.preimage (by fun_prop)), Measure.compProd_apply hs,
        lintegral_map (Kernel.measurable_kernel_prodMk_left hs) measurable_snd]
      rfl
    _ = ρ := by
      rw [hπ.map_snd, ← hρ.map_fst]
      exact ρ.disintegrate ρ.condKernel

/-- The endpoint marginal of the actual constructed joint law is a coupling. -/
theorem IsCoupling.gluingMeasure_endpoints (hπ : IsCoupling π p q) (hρ : IsCoupling ρ q r) :
    IsCoupling ((gluingMeasure π ρ).map (fun x ↦ (x.1.1, x.2))) p r :=
  isCoupling_endpoints_of_pair_marginals gluingMeasure_map_fst
    (gluingMeasure_map_right hπ hρ) hπ hρ

end Nonempty

variable [IsFiniteMeasure π] [IsFiniteMeasure ρ]

/-- Finite couplings with a common marginal have a joint law retaining both
adjacent pair marginals when the final space is standard Borel. Only this final space
needs the Borel hypothesis. Zero measures and empty spaces are included; no joint
law or conditional kernel is supplied. -/
@[main_result, folklore]
theorem exists_gluingMeasure (hπ : IsCoupling π p q) (hρ : IsCoupling ρ q r) :
    ∃ Γ : Measure ((α × β) × γ), Γ.map Prod.fst = π ∧
      Γ.map (fun x ↦ (x.1.2, x.2)) = ρ := by
  classical
  by_cases hn : Nonempty γ
  · have := hn
    exact ⟨gluingMeasure π ρ, gluingMeasure_map_fst, gluingMeasure_map_right hπ hρ⟩
  · have : IsEmpty γ := not_nonempty_iff.mp hn
    have hρ0 : ρ = 0 := Subsingleton.elim _ _
    have hq0 : q = 0 := by rw [← hρ.map_fst, hρ0, Measure.map_zero]
    have hπ0 : π = 0 := (Measure.map_eq_zero_iff measurable_snd.aemeasurable).mp
      (hπ.map_snd.trans hq0)
    exact ⟨0, by simp [hπ0], by simp [hρ0]⟩

/-- A pointwise triangular bound on measurable extended nonnegative costs
constructs an endpoint coupling with cost bounded by the two prescribed leg costs.
The joint law is constructed by disintegration, including zero and empty cases. -/
@[main_result, folklore]
theorem IsCoupling.exists_gluedCoupling_cost_le (hπ : IsCoupling π p q) (hρ : IsCoupling ρ q r)
    {C : α × β → ℝ≥0∞} {D : β × γ → ℝ≥0∞} {E : α × γ → ℝ≥0∞}
    (hC : Measurable C) (hD : Measurable D) (hE : Measurable E)
    (htri : ∀ a b c, E (a, c) ≤ C (a, b) + D (b, c)) :
    ∃ η : Measure (α × γ), IsCoupling η p r ∧
      (∫⁻ x, E x ∂η) ≤ (∫⁻ x, C x ∂π) + ∫⁻ x, D x ∂ρ := by
  obtain ⟨Γ, hL, hR⟩ := exists_gluingMeasure hπ hρ
  refine ⟨Γ.map (fun x ↦ (x.1.1, x.2)),
    isCoupling_endpoints_of_pair_marginals hL hR hπ hρ, ?_⟩
  have hleft := lintegral_map (μ := Γ) hC measurable_fst
  have hright := lintegral_map (μ := Γ) hD
    (by fun_prop : Measurable (fun x : (α × β) × γ ↦ (x.1.2, x.2)))
  rw [hL] at hleft
  rw [hR] at hright
  calc
    _ = ∫⁻ z, E (z.1.1, z.2) ∂Γ := by rw [lintegral_map hE (by fun_prop)]
    _ ≤ ∫⁻ z, (C (z.1.1, z.1.2) + D (z.1.2, z.2)) ∂Γ :=
      lintegral_mono fun z ↦ htri _ _ _
    _ = (∫⁻ z, C (z.1.1, z.1.2) ∂Γ) + ∫⁻ z, D (z.1.2, z.2) ∂Γ :=
      lintegral_add_left (hC.comp measurable_fst) _
    _ = _ := by rw [hleft, hright]

end StandardBorel

section Wasserstein

variable {X : Type*} [PseudoEMetricSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] [SecondCountableTopology X] [StandardBorelSpace X]

/-- The existing extended Wasserstein-1 cost satisfies the triangle inequality
on second-countable pseudo-extended metric spaces with measurable opens and standard
Borel structure. The first two marginals are finite; costs may be infinite and masses
may differ. Taking actual coupling infima needs no optimal-plan existence assumption. -/
@[main_result, folklore]
theorem wassersteinOneEDist_triangle {p q r : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q] :
    wassersteinOneEDist p r ≤ wassersteinOneEDist p q + wassersteinOneEDist q r := by
  change wassersteinOneEDist p r ≤
    (⨅ π, ⨅ _ : IsCoupling π p q, ∫⁻ x, edist x.1 x.2 ∂π) +
    ⨅ ρ, ⨅ _ : IsCoupling ρ q r, ∫⁻ x, edist x.1 x.2 ∂ρ
  refine ENNReal.le_iInf_add_iInf fun π ρ ↦ ?_
  refine ENNReal.le_iInf_add_iInf fun hπ hρ ↦ ?_
  have := hπ.isFiniteMeasure
  have := hρ.isFiniteMeasure
  obtain ⟨η, hη, hc⟩ := hπ.exists_gluedCoupling_cost_le hρ
    (C := fun z ↦ edist z.1 z.2) (D := fun z ↦ edist z.1 z.2) (E := fun z ↦ edist z.1 z.2)
    (by fun_prop) (by fun_prop) (by fun_prop) (fun _ _ _ ↦ edist_triangle _ _ _)
  exact (wassersteinOneEDist_le_lintegral hη).trans hc

/-- The existing real Wasserstein-1 cost satisfies the triangle inequality
when both extended leg costs are finite. These hypotheses exclude its documented
infinite-cost `toReal` junk values. -/
@[main_result, folklore]
theorem wassersteinOneDist_triangle {p q r : Measure X}
    [IsFiniteMeasure p] [IsFiniteMeasure q]
    (hpq : wassersteinOneEDist p q ≠ ∞) (hqr : wassersteinOneEDist q r ≠ ∞) :
    wassersteinOneDist p r ≤ wassersteinOneDist p q + wassersteinOneDist q r := by
  exact (ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hpq, hqr⟩)
    wassersteinOneEDist_triangle).trans_eq (ENNReal.toReal_add hpq hqr)

end Wasserstein

end ProbabilityTheory
