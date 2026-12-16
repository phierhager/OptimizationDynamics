/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Probability.Process.Stopping
import OptimizationDynamics.Meta.Provenance

/-! # Conditional expectation at an almost surely finite discrete stopping time

The native stopped sigma-algebra agrees with the deterministic filtration on
each stopping-time level set. Native conditional expectation under restrictions
transfers deterministic conditional identities to the actual stopped variables.
-/

public section

open Filter Set

namespace MeasureTheory

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsFiniteMeasure μ]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {τ : Ω → WithTop ℕ}

/-- Deterministic conditional identities transfer to an almost surely finite
stopping time through the native stopped sigma-algebra. Integrability is required
for the deterministic and stopped variables; no bounded stopping time is assumed. -/
@[folklore]
theorem IsStoppingTime.condExp_stoppedValue (hτ : IsStoppingTime ℱ τ)
    (hfinite : ∀ᵐ ω ∂μ, τ ω ≠ ⊤) {Y G : ℕ → Ω → E}
    (hY : ∀ n, Integrable (Y n) μ) (hstop : Integrable (stoppedValue Y τ) μ)
    (hdet : ∀ n, μ[Y n | ℱ n] =ᵐ[μ] G n) :
    μ[stoppedValue Y τ | hτ.measurableSpace] =ᵐ[μ] stoppedValue G τ := by
  have hpart (n : ℕ) : μ[stoppedValue Y τ | hτ.measurableSpace]
      =ᵐ[μ.restrict {ω | τ ω = n}] stoppedValue G τ := by
    have hs := hτ.measurableSet_eq' n
    have hs₀ : MeasurableSet {ω | τ ω = n} := hτ.measurableSpace_le _ hs
    have hYS : stoppedValue Y τ =ᵐ[μ.restrict {ω | τ ω = n}] Y n := by
      apply (ae_restrict_iff' hs₀).mpr
      exact .of_forall fun ω hω ↦ by
        change τ ω = (n : WithTop ℕ) at hω
        exact (congrArg (fun t : WithTop ℕ ↦ Y t.untopA ω) hω).trans
          (congrFun (stoppedValue_const Y n) ω)
    have hlocal := (condExp_restrict_ae_eq_restrict hτ.measurableSpace_le hs hstop).symm.trans
      ((condExp_congr_ae (m := hτ.measurableSpace) hYS).trans
        (condExp_restrict_ae_eq_restrict hτ.measurableSpace_le hs (hY n)))
    have hσ := condExp_ae_eq_restrict_of_measurableSpace_eq_on
      (μ := μ) (f := Y n) hτ.measurableSpace_le (ℱ.le n) hs (fun s ↦ by
        rw [Set.inter_comm _ s, IsStoppingTime.measurableSet_inter_eq_iff])
    refine (hlocal.trans (hσ.trans (ae_restrict_of_ae (hdet n)))).trans ?_
    apply (ae_restrict_iff' hs₀).mpr
    exact .of_forall fun ω hω ↦ by
      change τ ω = (n : WithTop ℕ) at hω
      exact ((congrArg (fun t : WithTop ℕ ↦ G t.untopA ω) hω).trans
        (congrFun (stoppedValue_const G n) ω)).symm
  have hall : ∀ᵐ ω ∂μ, ∀ n : ℕ, τ ω = n →
      μ[stoppedValue Y τ | hτ.measurableSpace] ω = stoppedValue G τ ω := by
    apply ae_all_iff.mpr
    intro n
    exact (ae_restrict_iff' (ℱ.le n _ (hτ.measurableSet_eq n))).mp (hpart n)
  filter_upwards [hall, hfinite] with ω hω hfin
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hfin
  exact hω n hn.symm

end MeasureTheory
