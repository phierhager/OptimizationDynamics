/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.OptimalControl.StateConstrainedTorus
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.MeasureTheory.Covering.Besicovitch
import OptimizationDynamics.Foundations.MeasureTheory.Integral.SignedRieszMarkov

/-!
# Borel Radon Multiplier Measure for State-Constrained Elliptic Control on `𝕋^d`

Upgrades Casas (1986) state-constrained elliptic PDE optimality conditions on the torus
`TorusD d = Fin d → AddCircle (1 : ℝ)` (`d ≤ 3`) from an abstract positive dual functional
`Λ : StrongDual ℝ C(TorusD d, ℝ)` (proved in `StateConstrainedTorus.lean`) to a **genuine unique
regular finite nonnegative Borel Radon multiplier measure `μ : Measure (TorusD d)`** via
`SignedRieszMarkov.pos_strongDual_riesz_measure`.

1. **`state_constrained_torus_borel_measure`**:
   for all `d ≤ 3`, `c₀ > 0`, `α > 0`, `y_d : TorusHs d 0`, and any `ψ : C(TorusD d, ℝ)`, produces
   the unique optimal control `uBar`, the positive dual functional `Λ`, the **unique regular finite
   Borel measure `μ : Measure (TorusD d)`** representing `Λ`, and the adjoint state `p` satisfying:
   - `IsFiniteMeasure μ ∧ μ.Regular`,
   - `∀ φ : C(TorusD d, ℝ), Λ φ = ∫ x, φ x ∂μ`,
   - exact total mass `(μ Set.univ).toReal = ‖Λ‖`,
   - complementary slackness `∫ x, (ψ x - S uBar x) ∂μ = 0`,
   - strict active-set support `μ {x | S uBar x < ψ x} = 0` (i.e., `∀ᵐ x ∂μ, S uBar x = ψ x`),
   - strictly-inactive vanishing `(∀ x, S uBar x < ψ x) → μ = 0`,
   - exact KKT/adjoint equation `p + α • uBar = 0` and
     `∀ h, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + ∫ x, S h x ∂μ`.
2. **`state_constrained_torus_2d_borel_measure`** and
   **`state_constrained_torus_3d_borel_measure`**:
   concrete `d = 2` and `d = 3` specializations.

## References
* Existing key in `docs/references.bib`: `casasm1986`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology InnerProductSpace
open scoped ENNReal NNReal RealInnerProductSpace

namespace OptimizationDynamics.OptimalControl.StateConstrainedTorusMeasure

open OptimizationDynamics.Foundations.MeasureTheory.SignedRieszMarkov
open OptimizationDynamics.PDE.Elliptic
open OptimizationDynamics.OptimalControl.SemilinearTorusSSC
open OptimizationDynamics.OptimalControl.StateConstrainedElliptic
open OptimizationDynamics.OptimalControl.StateConstrainedTorus

/-- Helper: if `μ` is a finite Borel measure on `K` and `g : C(K, ℝ)` is nonnegative with
`∫ x, g x ∂μ = 0`, then `μ {x | 0 < g x} = 0`. -/
lemma measure_pos_eq_zero_of_integral_eq_zero {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    {μ : Measure K} [IsFiniteMeasure μ] {g : C(K, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (hint : ∫ x, g x ∂μ = 0) :
    μ {x : K | 0 < g x} = 0 := by
  have hgi : Integrable (g : K → ℝ) μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hae : (g : K → ℝ) =ᵐ[μ] 0 :=
    (integral_eq_zero_iff_of_nonneg hg hgi).mp hint
  refine measure_mono_null (fun x (hx : 0 < g x) ↦ ?_) hae
  exact hx.ne'

/-- Helper: if `g : C(K, ℝ)` satisfies `∀ x, 0 ≤ g x` and `μ {x | 0 < g x} = 0`, then
`∀ᵐ x ∂μ, g x = 0`. -/
lemma ae_eq_zero_of_measure_pos_eq_zero {K : Type*} [TopologicalSpace K]
    [MeasurableSpace K] {μ : Measure K} {g : C(K, ℝ)}
    (hg : ∀ x, 0 ≤ g x) (h0 : μ {x : K | 0 < g x} = 0) :
    ∀ᵐ x ∂μ, g x = 0 := by
  refine ae_iff.mpr ?_
  have hsub : {x : K | ¬ g x = 0} ⊆ {x : K | 0 < g x} := fun x hx ↦
    lt_of_le_of_ne (hg x) (Ne.symm hx)
  exact measure_mono_null hsub h0

/-- **Casas (1986) State-Constrained Elliptic Control on `𝕋^d` with Borel Radon Multiplier**:
for all `d ≤ 3`, `c₀ > 0`, `α > 0`, `y_d : TorusHs d 0`, and any continuous obstacle
`ψ : C(TorusD d, ℝ)`, produces the unique optimal control `uBar`, the positive dual functional
`Λ : StrongDual ℝ C(TorusD d, ℝ)`, its **unique regular finite Borel Radon measure
`μ : Measure (TorusD d)`**, and the adjoint state `p : TorusHs d 0` with exact variational
adjoint equation, complementary slackness, active-set support `μ {x | S uBar x < ψ x} = 0`,
total-mass identity `(μ univ).toReal = ‖Λ‖`, and strictly-inactive vanishing. Ref: [casasm1986]. -/
@[main_result, cite casasm1986 "Theorem 4.1 (Radon measure multiplier)"]
theorem state_constrained_torus_borel_measure (d : ℕ) (hd : d ≤ 3) {c₀ α : ℝ}
    (hc₀ : 0 < c₀) (hα : 0 < α) (y_d : TorusHs d 0) (ψ : C(TorusD d, ℝ)) :
    ∃ (e : TorusHs d 2 ≃L[ℝ] TorusHs d 0),
      (e : TorusHs d 2 →L[ℝ] TorusHs d 0) = torusEllipticOp d (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs d 0 →L[ℝ] C(TorusD d, ℝ) :=
        (torusH2ToCont d hd).comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
      let Q : TorusHs d 0 →L[ℝ] TorusHs d 0 :=
        ι.comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ (Λ : StrongDual ℝ C(TorusD d, ℝ)) (μ : Measure (TorusD d)),
          IsFiniteMeasure μ ∧
          μ.Regular ∧
          (∀ φ : C(TorusD d, ℝ), Λ φ = ∫ x, φ x ∂μ) ∧
          (∀ ν : Measure (TorusD d), IsFiniteMeasure ν → ν.Regular →
            (∀ φ : C(TorusD d, ℝ), Λ φ = ∫ x, φ x ∂ν) → ν = μ) ∧
          (μ univ).toReal = ‖Λ‖ ∧
          ∫ x, (ψ x - S uBar x) ∂μ = 0 ∧
          μ {x : TorusD d | S uBar x < ψ x} = 0 ∧
          (∀ᵐ x ∂μ, S uBar x = ψ x) ∧
          ((∀ x : TorusD d, S uBar x < ψ x) → μ = 0) ∧
          ∃ p : TorusHs d 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs d 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + ∫ x, S h x ∂μ := by
  obtain ⟨e, he_eq, uBar, huBar, hmin, huniq, Λ, hΛ_pos, hcs, _, p, hp_eq, hp_dual⟩ :=
    casas_torus_state_constrained_kkt d hd hc₀ hα y_d ψ
  let ι : TorusHs d 2 →L[ℝ] TorusHs d 0 := torusEmbed d (by norm_num : (0 : ℝ) ≤ 2)
  let S : TorusHs d 0 →L[ℝ] C(TorusD d, ℝ) :=
    (torusH2ToCont d hd).comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
  let Q : TorusHs d 0 →L[ℝ] TorusHs d 0 :=
    ι.comp (e.symm : TorusHs d 0 →L[ℝ] TorusHs d 2)
  obtain ⟨μ, ⟨hμ_fin, hμ_reg, hμ_rep, hμ_mass⟩, hμ_uniq⟩ :=
    pos_strongDual_riesz_measure Λ hΛ_pos
  have huniq_clean : ∀ ν : Measure (TorusD d), IsFiniteMeasure ν → ν.Regular →
      (∀ φ : C(TorusD d, ℝ), Λ φ = ∫ x, φ x ∂ν) → ν = μ := fun ν hνf hνr hνrep ↦
    hμ_uniq ν ⟨hνf, hνr, hνrep, by
      have h1 : (ν univ).toReal = Λ 1 := by
        have := hνrep 1; simpa [Measure.real] using this.symm
      rw [h1, ← hμ_mass]
      have := hμ_rep 1; simpa [Measure.real] using this⟩
  have hcs_int : ∫ x, (ψ x - S uBar x) ∂μ = 0 := by
    have h := hμ_rep (ψ - S uBar)
    rw [hcs] at h
    exact h.symm
  have hgap_nn : ∀ x : TorusD d, 0 ≤ (ψ - S uBar) x := fun x ↦ sub_nonneg.mpr (huBar x)
  have hsupp : μ {x : TorusD d | S uBar x < ψ x} = 0 := by
    have h := measure_pos_eq_zero_of_integral_eq_zero (μ := μ) hgap_nn hcs_int
    simpa [sub_pos] using h
  have hae : ∀ᵐ x ∂μ, S uBar x = ψ x := by
    have h := ae_eq_zero_of_measure_pos_eq_zero (μ := μ) hgap_nn (by simpa [sub_pos] using hsupp)
    exact h.mono fun x hx ↦ (sub_eq_zero.mp hx).symm
  have hinact : (∀ x : TorusD d, S uBar x < ψ x) → μ = 0 := fun hlt ↦ by
    have hu : (univ : Set (TorusD d)) = {x : TorusD d | S uBar x < ψ x} := by
      ext x; simp [hlt x]
    exact Measure.measure_univ_eq_zero.mp (by rw [hu]; exact hsupp)
  have hadj : ∀ h : TorusHs d 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + ∫ x, S h x ∂μ := fun h ↦ by
    rw [hp_dual h, hμ_rep (S h)]
  exact ⟨e, he_eq, uBar, huBar, hmin, huniq, Λ, μ, hμ_fin, hμ_reg, hμ_rep, huniq_clean,
    hμ_mass, hcs_int, hsupp, hae, hinact, p, hp_eq, hadj⟩

/-- Concrete `d = 2` Casas (1986) state-constrained elliptic control theorem on `𝕋²` with
genuine regular finite nonnegative Borel Radon multiplier measure. Ref: [casasm1986]. -/
@[main_result, cite casasm1986 "Theorem 4.1 (d = 2 Radon measure multiplier)"]
theorem state_constrained_torus_2d_borel_measure {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (y_d : TorusHs 2 0) (ψ : C(TorusD 2, ℝ)) :
    ∃ (e : TorusHs 2 2 ≃L[ℝ] TorusHs 2 0),
      (e : TorusHs 2 2 →L[ℝ] TorusHs 2 0) = torusEllipticOp 2 (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs 2 2 →L[ℝ] TorusHs 2 0 := torusEmbed 2 (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs 2 0 →L[ℝ] C(TorusD 2, ℝ) :=
        (torusH2ToCont 2 (by norm_num)).comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      let Q : TorusHs 2 0 →L[ℝ] TorusHs 2 0 :=
        ι.comp (e.symm : TorusHs 2 0 →L[ℝ] TorusHs 2 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ (Λ : StrongDual ℝ C(TorusD 2, ℝ)) (μ : Measure (TorusD 2)),
          IsFiniteMeasure μ ∧
          μ.Regular ∧
          (∀ φ : C(TorusD 2, ℝ), Λ φ = ∫ x, φ x ∂μ) ∧
          (∀ ν : Measure (TorusD 2), IsFiniteMeasure ν → ν.Regular →
            (∀ φ : C(TorusD 2, ℝ), Λ φ = ∫ x, φ x ∂ν) → ν = μ) ∧
          (μ univ).toReal = ‖Λ‖ ∧
          ∫ x, (ψ x - S uBar x) ∂μ = 0 ∧
          μ {x : TorusD 2 | S uBar x < ψ x} = 0 ∧
          (∀ᵐ x ∂μ, S uBar x = ψ x) ∧
          ((∀ x : TorusD 2, S uBar x < ψ x) → μ = 0) ∧
          ∃ p : TorusHs 2 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs 2 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + ∫ x, S h x ∂μ :=
  state_constrained_torus_borel_measure 2 (by norm_num) hc₀ hα y_d ψ

/-- Concrete `d = 3` Casas (1986) state-constrained elliptic control theorem on `𝕋³` with
genuine regular finite nonnegative Borel Radon multiplier measure. Ref: [casasm1986]. -/
@[main_result, cite casasm1986 "Theorem 4.1 (d = 3 Radon measure multiplier)"]
theorem state_constrained_torus_3d_borel_measure {c₀ α : ℝ} (hc₀ : 0 < c₀) (hα : 0 < α)
    (y_d : TorusHs 3 0) (ψ : C(TorusD 3, ℝ)) :
    ∃ (e : TorusHs 3 2 ≃L[ℝ] TorusHs 3 0),
      (e : TorusHs 3 2 →L[ℝ] TorusHs 3 0) = torusEllipticOp 3 (fun _ ↦ 1) c₀ 0 ∧
      let ι : TorusHs 3 2 →L[ℝ] TorusHs 3 0 := torusEmbed 3 (by norm_num : (0 : ℝ) ≤ 2)
      let S : TorusHs 3 0 →L[ℝ] C(TorusD 3, ℝ) :=
        (torusH2ToCont 3 (by norm_num)).comp (e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)
      let Q : TorusHs 3 0 →L[ℝ] TorusHs 3 0 :=
        ι.comp (e.symm : TorusHs 3 0 →L[ℝ] TorusHs 3 2)
      ∃ uBar ∈ stateFeasible S ψ,
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α uBar ≤ stateTrackingObj Q y_d α u) ∧
        (∀ u ∈ stateFeasible S ψ, stateTrackingObj Q y_d α u = stateTrackingObj Q y_d α uBar →
          u = uBar) ∧
        ∃ (Λ : StrongDual ℝ C(TorusD 3, ℝ)) (μ : Measure (TorusD 3)),
          IsFiniteMeasure μ ∧
          μ.Regular ∧
          (∀ φ : C(TorusD 3, ℝ), Λ φ = ∫ x, φ x ∂μ) ∧
          (∀ ν : Measure (TorusD 3), IsFiniteMeasure ν → ν.Regular →
            (∀ φ : C(TorusD 3, ℝ), Λ φ = ∫ x, φ x ∂ν) → ν = μ) ∧
          (μ univ).toReal = ‖Λ‖ ∧
          ∫ x, (ψ x - S uBar x) ∂μ = 0 ∧
          μ {x : TorusD 3 | S uBar x < ψ x} = 0 ∧
          (∀ᵐ x ∂μ, S uBar x = ψ x) ∧
          ((∀ x : TorusD 3, S uBar x < ψ x) → μ = 0) ∧
          ∃ p : TorusHs 3 0, p + α • uBar = 0 ∧
            ∀ h : TorusHs 3 0, ⟪p, h⟫_ℝ = ⟪Q uBar - y_d, Q h⟫_ℝ + ∫ x, S h x ∂μ :=
  state_constrained_torus_borel_measure 3 (by norm_num) hc₀ hα y_d ψ

end OptimizationDynamics.OptimalControl.StateConstrainedTorusMeasure
