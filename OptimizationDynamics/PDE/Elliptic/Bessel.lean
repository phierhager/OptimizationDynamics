/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Distribution.Sobolev
import OptimizationDynamics.Meta.Provenance

/-!
# A concrete whole-space elliptic Sobolev solver

On a finite-dimensional real inner-product space, the Bessel potential of order
two is the actual distributional operator `I - (2π)⁻² Δ`. Its inverse constructs
a unique tempered solution for every tempered load, and an H² solution for every
complex L² load. Native `MemSobolev` and the native L² embedding are used throughout.

Every H² state has a unique L² Bessel coordinate. This realizes its canonical
Bessel H² norm without installing a replacement topology on tempered distributions.
This is a whole-space equation; no boundary or trace assertion is made.
-/

@[expose] public section

noncomputable section

open MeasureTheory TemperedDistribution FourierTransform
open scoped SchwartzMap Laplacian Real ENNReal

namespace OptimizationDynamics.PDE.Elliptic.Bessel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- The original massive elliptic differential operator, with the normalization
of mathlib's Fourier transform. -/
def ellipticOperator (y : 𝓢'(E, ℂ)) : 𝓢'(E, ℂ) :=
  y - (((2 * π) ^ 2)⁻¹ : ℝ) • (Δ y)

private theorem multiplier_add {g h : E → ℂ}
    (hg : g.HasTemperateGrowth) (hh : h.HasTemperateGrowth) (y : 𝓢'(E, ℂ)) :
    fourierMultiplierCLM ℂ (g + h) y =
      fourierMultiplierCLM ℂ g y + fourierMultiplierCLM ℂ h y := by
  simp only [fourierMultiplierCLM_apply, smulLeftCLM_add hg hh,
    _root_.add_apply, fourierInv_add]

/-- Identification with the actual Laplacian, rather than an assumed elliptic
inverse or a renamed abstract Hilbert-space equation. -/
@[main_result, folklore]
theorem ellipticOperator_eq_besselPotential (y : 𝓢'(E, ℂ)) :
    ellipticOperator y = besselPotential E ℂ 2 y := by
  symm
  rw [ellipticOperator, laplacian_eq_fourierMultiplierCLM, smul_smul]
  have hc : (((2 * π) ^ 2)⁻¹ : ℝ) * (-(2 * π) ^ 2) = -1 := by
    have hp : (2 * π : ℝ) ≠ 0 := by positivity
    field_simp
  rw [hc, neg_one_smul, sub_neg_eq_add, besselPotential]
  have hs : (fun x : E ↦ (((1 + ‖x‖ ^ 2) ^ ((2 : ℝ) / 2) : ℝ) : ℂ)) =
      (fun _ : E ↦ (1 : ℂ)) + (fun x : E ↦ Complex.ofReal (‖x‖ ^ 2)) := by
    funext x
    norm_num
  rw [hs, multiplier_add (by fun_prop) (by fun_prop)]
  simp only [fourierMultiplierCLM_const, ContinuousLinearMap.id_apply, one_smul]

/-- The constructed state for an original complex L² load. -/
def solution (f : Lp ℂ 2 (volume : Measure E)) : 𝓢'(E, ℂ) :=
  besselPotential E ℂ (-2) (f : 𝓢'(E, ℂ))

/-- The inverse Bessel potential solves the original equation for every tempered
load, including loads outside L². -/
theorem inverse_equation (f : 𝓢'(E, ℂ)) :
    ellipticOperator (besselPotential E ℂ (-2) f) = f := by
  rw [ellipticOperator_eq_besselPotential, besselPotential_besselPotential_apply]
  norm_num

/-- The original distributional elliptic equation is satisfied. -/
theorem solution_spec (f : Lp ℂ 2 (volume : Measure E)) :
    ellipticOperator (solution f) = (f : 𝓢'(E, ℂ)) := inverse_equation _

/-- Two orders of native Sobolev regularity are constructed from the L² load. -/
theorem solution_memSobolev (f : Lp ℂ 2 (volume : Measure E)) :
    MemSobolev 2 2 (solution f) := by
  rw [solution, memSobolev_besselPotential_iff]
  norm_num
  exact ⟨f, by simp⟩

/-- Uniqueness holds among all tempered distributions, without assuming Sobolev
regularity of the competing solution. -/
theorem solution_unique (f : Lp ℂ 2 (volume : Measure E)) {y : 𝓢'(E, ℂ)}
    (hy : ellipticOperator y = (f : 𝓢'(E, ℂ))) : y = solution f := by
  rw [ellipticOperator_eq_besselPotential] at hy
  have hi := congrArg (besselPotential E ℂ (-2)) hy
  simpa only [besselPotential_besselPotential_apply, add_neg_cancel,
    besselPotential_zero, ContinuousLinearMap.id_apply, solution] using hi

/-- Original L² data construct a unique native H² solution of the concrete
whole-space elliptic differential equation. -/
@[main_result, folklore]
theorem existsUnique_solution (f : Lp ℂ 2 (volume : Measure E)) :
    ∃! y : 𝓢'(E, ℂ), MemSobolev 2 2 y ∧ ellipticOperator y = (f : 𝓢'(E, ℂ)) :=
  ⟨solution f, ⟨solution_memSobolev f, solution_spec f⟩, fun _ hy ↦ solution_unique f hy.2⟩

/-- The native L² embedding distinguishes original loads. -/
theorem lp_embedding_injective : Function.Injective
    (fun f : Lp ℂ 2 (volume : Measure E) ↦ (f : 𝓢'(E, ℂ))) :=
  LinearMap.ker_eq_bot.mp
    (Lp.ker_toTemperedDistributionCLM_eq_bot (F := ℂ) (μ := (volume : Measure E)) (p := 2))

/-- The L² Bessel coordinate of an actual native H² state. -/
def coordinate (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) :
    Lp ℂ 2 (volume : Measure E) := Classical.choose hy

/-- The coordinate represents the native order-two Bessel potential. -/
theorem coordinate_spec (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) :
    besselPotential E ℂ 2 y = (coordinate y hy : 𝓢'(E, ℂ)) := Classical.choose_spec hy

/-- Every original H² solution has the prescribed L² coordinate. -/
theorem coordinate_of_equation (f : Lp ℂ 2 (volume : Measure E))
    (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y)
    (he : ellipticOperator y = (f : 𝓢'(E, ℂ))) : coordinate y hy = f := by
  apply lp_embedding_injective
  change (coordinate y hy : 𝓢'(E, ℂ)) = (f : 𝓢'(E, ℂ))
  rw [← coordinate_spec, ← ellipticOperator_eq_besselPotential]
  exact he

/-- The constructed solution's coordinate is the original load. -/
@[simp]
theorem coordinate_solution (f : Lp ℂ 2 (volume : Measure E)) :
    coordinate (solution f) (solution_memSobolev f) = f :=
  coordinate_of_equation f _ _ (solution_spec f)

/-- Every native H² state is represented, so specifying an L² target coordinate
does not restrict the class of H² tracking targets. -/
theorem solution_coordinate (y : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) :
    solution (coordinate y hy) = y := by
  symm
  apply solution_unique
  rw [ellipticOperator_eq_besselPotential, coordinate_spec]

/-- Coordinate differences represent actual differences of physical Sobolev
states, so their L² norms are the canonical Bessel H² error norms. -/
theorem coordinate_sub (y z : 𝓢'(E, ℂ)) (hy : MemSobolev 2 2 y) (hz : MemSobolev 2 2 z) :
    coordinate (y - z) (hy.sub hz) = coordinate y hy - coordinate z hz := by
  apply lp_embedding_injective
  change (coordinate (y - z) (hy.sub hz) : 𝓢'(E, ℂ)) =
    (Lp.toTemperedDistributionCLM ℂ volume 2) (coordinate y hy - coordinate z hz)
  rw [← coordinate_spec, map_sub, coordinate_spec, coordinate_spec, map_sub]
  rfl

/-- Distinct original loads give distinct constructed physical states. -/
theorem solution_injective : Function.Injective (solution (E := E)) := by
  intro f g h
  apply lp_embedding_injective
  change (f : 𝓢'(E, ℂ)) = (g : 𝓢'(E, ℂ))
  rw [← solution_spec f, ← solution_spec g, h]

end OptimizationDynamics.PDE.Elliptic.Bessel
