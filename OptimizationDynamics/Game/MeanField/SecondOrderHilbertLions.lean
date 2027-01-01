/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Game.MeanField.HilbertLions
public import OptimizationDynamics.Game.MeanField.WassersteinDifferentiability
public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import OptimizationDynamics.Meta.Provenance

/-!
# Second-Order Hilbert–Lions Derivatives, Schwarz Symmetry, and Mixed Derivatives

Extends `OptimizationDynamics.Game.MeanField.HilbertLions` from first-order coherent
measure derivatives `D_μ U` to second-order measure derivatives `D²_{μμ} U`, spatial
derivatives `D_y D_μ U`, and mixed state–measure derivatives `D_x D_μ U` on an arbitrary
separable real Hilbert space `H` (`WassersteinTwoProbability (0 : H)`), following
Cardaliaguet–Delarue–Lasry–Lions (`arXiv:1509.02505`, Section 2.2) and
Carmona–Delarue `[carmonadelarue2018]` (Chapter 5):

1. **Coherent second-order Lions derivative (`HasSecondOrderHilbertLionsAt`)**:
   Componentwise formulation avoiding operator-valued `Lp` spaces while covering arbitrary
   separable real Hilbert spaces `H : Type`: for every `(y, e) ∈ H × H`, the scalar map
   `η ↦ ⟪e, g η y⟫_ℝ` admits the coherent Hilbert–Lions derivative
   `z ↦ (Hμμ y z).adjoint e`, equivalently `D_μ (g μ y)[Z] = ∫ (Hμμ y z)(Z z) dμ(z)`.
2. **Algebra & uniqueness**:
   Almost-everywhere uniqueness of `(Hμμ y z).adjoint e` under `μ`, square integrability,
   and linearity (`add`, `smul`, `sub`).
3. **Dirac-measure consistency (`hasFDerivAt_dirac_of_hasHilbertLionsDerivativeAt`)**:
   For any functional with coherent Lions derivative at `δ_w`, its evaluation along Dirac
   measures `z ↦ F (dirac 0 z)` is Fréchet-differentiable at `w` with exact derivative
   `innerSL ℝ (G w)`.
4. **Schwarz symmetry & mixed state–measure symmetry**:
   - `secondOrderHilbertLions_symm`: symmetry of `D²_{μμ} U` on `L²(Ω, P; H)` lifts via
     Mathlib's `ContDiffAt.isSymmSndFDerivAt`.
   - `mixed_state_lions_symm`: symmetry of mixed `D_x D_μ U` and `D_μ D_x U` on product lifts
     `H × L²(Ω, P; H)`.
5. **Exact explicit second-order Lions derivatives**:
   - constants, `innerPairingEnergy`, `secondMoment`, `potentialEnergy` (`Hμμ = 0`),
   - `half_norm_meanVec_sq` (`Hμμ = id`),
   - `variance` (`Hμμ = (-2) • id`),
   - mean-tracking cost `(1/2) ‖x - α • meanVec μ‖²` (`Hμμ = α² • id`, `DxG = (-α) • id`),
   - `interactionEnergy` for `C^{2,1}` pairwise kernels `W`
     (`Hμμ y z = -(hessW (y - z) + hessW (z - y))`), plus pointwise Schwarz symmetry
     `(Hμμ y z).adjoint = Hμμ z y` whenever `hessW` is self-adjoint.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal RealInnerProductSpace
open OptimizationDynamics.HilbertLions

namespace OptimizationDynamics.SecondOrderHilbertLions

section CoreDefinition

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

/-- Coherent second-order Hilbert–Lions derivative `Hμμ : H → H → (H →L[ℝ] H)` of a functional
`U : P₂(H) → ℝ` with coherent first Lions derivative family `g : P₂(H) → H → H` at `μ ∈ P₂(H)`.

Componentwise formulation: for every `y, e : H`, the scalar map `η ↦ ⟪e, g η y⟫_ℝ` has coherent
first Hilbert–Lions derivative `z ↦ (Hμμ y z).adjoint e`, matching
`D_μ (g μ y)[Z] = ∫ (Hμμ y z)(Z z) dμ(z)` without introducing operator-valued `Lp` spaces. -/
structure HasSecondOrderHilbertLionsAt
    (U : WassersteinTwoProbability (0 : H) → ℝ)
    (g : WassersteinTwoProbability (0 : H) → H → H)
    (μ : WassersteinTwoProbability (0 : H))
    (Hμμ : H → H → (H →L[ℝ] H)) : Prop where
  /-- Coherent first-order Hilbert–Lions derivative `g η` at every `η ∈ P₂(H)`. -/
  first : ∀ η, HasHilbertLionsDerivativeAt U η (g η)
  /-- Coherent Hilbert–Lions derivative of each scalar component `η ↦ ⟪e, g η y⟫_ℝ` at `μ`. -/
  component : ∀ y e : H,
    HasHilbertLionsDerivativeAt (fun η ↦ inner ℝ e (g η y)) μ
      (fun z ↦ (Hμμ y z).adjoint e)

/-- Componentwise second-order Hilbert–Lions derivative of a vector-valued measure map
`g : P₂(H) → H → H` at `μ` (useful directly for `U(t, x, μ)` with fixed `(t, x)`). -/
def HasComponentLionsDerivativeAt
    (φ : WassersteinTwoProbability (0 : H) → H)
    (μ : WassersteinTwoProbability (0 : H))
    (A : H → (H →L[ℝ] H)) : Prop :=
  ∀ e : H, HasHilbertLionsDerivativeAt (fun η ↦ inner ℝ e (φ η)) μ
    (fun z ↦ (A z).adjoint e)

omit [SecondCountableTopology H] in
/-- `HasSecondOrderHilbertLionsAt` unpacks pointwise into `HasComponentLionsDerivativeAt`. -/
lemma HasSecondOrderHilbertLionsAt.hasComponentAt
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {g : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {Hμμ : H → H → (H →L[ℝ] H)}
    (h : HasSecondOrderHilbertLionsAt U g μ Hμμ) (y : H) :
    HasComponentLionsDerivativeAt (fun η ↦ g η y) μ (Hμμ y) :=
  h.component y

/-- Almost-everywhere uniqueness of the adjoint action of `HasComponentLionsDerivativeAt`. -/
theorem HasComponentLionsDerivativeAt.unique_adjoint_ae
    {φ : WassersteinTwoProbability (0 : H) → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {A₁ A₂ : H → (H →L[ℝ] H)}
    (h₁ : HasComponentLionsDerivativeAt φ μ A₁)
    (h₂ : HasComponentLionsDerivativeAt φ μ A₂) (e : H) :
    (fun z ↦ (A₁ z).adjoint e) =ᵐ[(μ.toProbabilityMeasure : Measure H)]
      (fun z ↦ (A₂ z).adjoint e) :=
  (h₁ e).unique_ae (h₂ e)

/-- Square integrability of `z ↦ (A z).adjoint e` under `μ` for every direction `e : H`. -/
theorem HasComponentLionsDerivativeAt.memLp_adjoint
    {φ : WassersteinTwoProbability (0 : H) → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {A : H → (H →L[ℝ] H)}
    (h : HasComponentLionsDerivativeAt φ μ A) (e : H) :
    MemLp (fun z ↦ (A z).adjoint e) 2 (μ.toProbabilityMeasure : Measure H) :=
  (h e).memLp

/-- Almost-everywhere uniqueness of `HasSecondOrderHilbertLionsAt` in each `(y, e)` slot. -/
theorem HasSecondOrderHilbertLionsAt.unique_adjoint_ae
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {g : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {H₁ H₂ : H → H → (H →L[ℝ] H)}
    (h₁ : HasSecondOrderHilbertLionsAt U g μ H₁)
    (h₂ : HasSecondOrderHilbertLionsAt U g μ H₂) (y e : H) :
    (fun z ↦ (H₁ y z).adjoint e) =ᵐ[(μ.toProbabilityMeasure : Measure H)]
      (fun z ↦ (H₂ y z).adjoint e) :=
  (h₁.component y e).unique_ae (h₂.component y e)

omit [SecondCountableTopology H] in
/-- Sum rule for `HasComponentLionsDerivativeAt`. -/
theorem HasComponentLionsDerivativeAt.add
    {φ₁ φ₂ : WassersteinTwoProbability (0 : H) → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {A₁ A₂ : H → (H →L[ℝ] H)}
    (h₁ : HasComponentLionsDerivativeAt φ₁ μ A₁)
    (h₂ : HasComponentLionsDerivativeAt φ₂ μ A₂) :
    HasComponentLionsDerivativeAt (fun η ↦ φ₁ η + φ₂ η) μ (fun z ↦ A₁ z + A₂ z) := by
  intro e
  have hsum := (h₁ e).add (h₂ e)
  convert hsum using 1
  · funext η; exact inner_add_right e (φ₁ η) (φ₂ η)
  · funext z
    simp only [map_add, add_apply]

omit [SecondCountableTopology H] in
/-- Scalar multiplication rule for `HasComponentLionsDerivativeAt`. -/
theorem HasComponentLionsDerivativeAt.smul
    {φ : WassersteinTwoProbability (0 : H) → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {A : H → (H →L[ℝ] H)}
    (h : HasComponentLionsDerivativeAt φ μ A) (c : ℝ) :
    HasComponentLionsDerivativeAt (fun η ↦ c • φ η) μ (fun z ↦ c • A z) := by
  intro e
  have hs := (h e).smul c
  convert hs using 1
  · funext η; exact real_inner_smul_right e (φ η) c
  · funext z
    simp only [map_smul, smul_apply]

omit [SecondCountableTopology H] in
/-- Difference rule for `HasComponentLionsDerivativeAt`. -/
theorem HasComponentLionsDerivativeAt.sub
    {φ₁ φ₂ : WassersteinTwoProbability (0 : H) → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {A₁ A₂ : H → (H →L[ℝ] H)}
    (h₁ : HasComponentLionsDerivativeAt φ₁ μ A₁)
    (h₂ : HasComponentLionsDerivativeAt φ₂ μ A₂) :
    HasComponentLionsDerivativeAt (fun η ↦ φ₁ η - φ₂ η) μ (fun z ↦ A₁ z - A₂ z) := by
  have h := h₁.add (h₂.smul (-1))
  convert h using 1
  · funext η; rw [neg_one_smul, sub_eq_add_neg]
  · funext z; rw [neg_one_smul, sub_eq_add_neg]

omit [SecondCountableTopology H] in
/-- Sum rule for `HasSecondOrderHilbertLionsAt`. -/
theorem HasSecondOrderHilbertLionsAt.add
    {U₁ U₂ : WassersteinTwoProbability (0 : H) → ℝ}
    {g₁ g₂ : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {H₁ H₂ : H → H → (H →L[ℝ] H)}
    (h₁ : HasSecondOrderHilbertLionsAt U₁ g₁ μ H₁)
    (h₂ : HasSecondOrderHilbertLionsAt U₂ g₂ μ H₂) :
    HasSecondOrderHilbertLionsAt (fun η ↦ U₁ η + U₂ η) (fun η y ↦ g₁ η y + g₂ η y)
      μ (fun y z ↦ H₁ y z + H₂ y z) where
  first η := (h₁.first η).add (h₂.first η)
  component y := (h₁.hasComponentAt y).add (h₂.hasComponentAt y)

omit [SecondCountableTopology H] in
/-- Scalar multiplication rule for `HasSecondOrderHilbertLionsAt`. -/
theorem HasSecondOrderHilbertLionsAt.smul
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {g : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {Hμμ : H → H → (H →L[ℝ] H)}
    (h : HasSecondOrderHilbertLionsAt U g μ Hμμ) (c : ℝ) :
    HasSecondOrderHilbertLionsAt (fun η ↦ c * U η) (fun η y ↦ c • g η y)
      μ (fun y z ↦ c • Hμμ y z) where
  first η := (h.first η).smul c
  component y := (h.hasComponentAt y).smul c

omit [SecondCountableTopology H] in
/-- Difference rule for `HasSecondOrderHilbertLionsAt`. -/
theorem HasSecondOrderHilbertLionsAt.sub
    {U₁ U₂ : WassersteinTwoProbability (0 : H) → ℝ}
    {g₁ g₂ : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {H₁ H₂ : H → H → (H →L[ℝ] H)}
    (h₁ : HasSecondOrderHilbertLionsAt U₁ g₁ μ H₁)
    (h₂ : HasSecondOrderHilbertLionsAt U₂ g₂ μ H₂) :
    HasSecondOrderHilbertLionsAt (fun η ↦ U₁ η - U₂ η) (fun η y ↦ g₁ η y - g₂ η y)
      μ (fun y z ↦ H₁ y z - H₂ y z) where
  first η := (h₁.first η).sub (h₂.first η)
  component y := (h₁.hasComponentAt y).sub (h₂.hasComponentAt y)

end CoreDefinition

section DiracAndSchwarzSymmetry

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [InnerProductSpace ℝ H] [CompleteSpace H] [SecondCountableTopology H] in
/-- Pushing forward a trivial probability space by a constant `L²` variable yields the Dirac
measure `WassersteinTwoProbability.dirac 0 w`. -/
private lemma law_punit_const (w : H) :
    let P : ProbabilityMeasure PUnit := ⟨Measure.dirac PUnit.unit, inferInstance⟩
    law P (Lp.const 2 (P : Measure PUnit) w) = WassersteinTwoProbability.dirac 0 w := by
  intro P
  apply WassersteinTwoProbability.ext
  apply ProbabilityMeasure.toMeasure_injective
  rw [law_toMeasure]
  change (Measure.dirac PUnit.unit).map (Lp.const 2 (Measure.dirac PUnit.unit) w) = Measure.dirac w
  rw [Measure.map_congr (Lp.coeFn_const 2 (Measure.dirac PUnit.unit) w)]
  change (Measure.dirac PUnit.unit).map (fun _ ↦ w) = Measure.dirac w
  rw [Measure.map_dirac' measurable_const]

/-- **Dirac specialization of coherent Hilbert–Lions differentiability.**
If `F : P₂(H) → ℝ` has coherent Hilbert–Lions derivative `G` at `dirac 0 w`, then evaluating `F`
along Dirac measures `z ↦ F (dirac 0 z)` is Fréchet-differentiable at `w` with derivative
`innerSL ℝ (G w)`. -/
theorem hasFDerivAt_dirac_of_hasHilbertLionsDerivativeAt
    {F : WassersteinTwoProbability (0 : H) → ℝ} {w : H} {G : H → H}
    (hF : HasHilbertLionsDerivativeAt F (WassersteinTwoProbability.dirac 0 w) G) :
    HasFDerivAt (fun z : H ↦ F (WassersteinTwoProbability.dirac 0 z)) (innerSL ℝ (G w)) w := by
  let P : ProbabilityMeasure PUnit := ⟨Measure.dirac PUnit.unit, inferInstance⟩
  let constCLM : H →L[ℝ] L2Variable PUnit P H :=
    LinearMap.mkContinuous
      { toFun := fun v ↦ Lp.const 2 (P : Measure PUnit) v
        map_add' := fun u v ↦ by
          apply Lp.ext
          filter_upwards [Lp.coeFn_const 2 (P : Measure PUnit) (u + v),
            Lp.coeFn_add (Lp.const 2 (P : Measure PUnit) u) (Lp.const 2 (P : Measure PUnit) v),
            Lp.coeFn_const 2 (P : Measure PUnit) u,
            Lp.coeFn_const 2 (P : Measure PUnit) v] with x h1 h2 h3 h4
          rw [h1, h2]
          change u + v = (Lp.const 2 (P : Measure PUnit) u) x +
            (Lp.const 2 (P : Measure PUnit) v) x
          rw [h3, h4, Function.const_apply, Function.const_apply]
        map_smul' := fun c v ↦ by
          apply Lp.ext
          filter_upwards [Lp.coeFn_const 2 (P : Measure PUnit) (c • v),
            Lp.coeFn_smul c (Lp.const 2 (P : Measure PUnit) v),
            Lp.coeFn_const 2 (P : Measure PUnit) v] with x h1 h2 h3
          rw [h1, RingHom.id_apply, h2]
          change c • v = c • (Lp.const 2 (P : Measure PUnit) v) x
          rw [h3, Function.const_apply] }
      1
      fun v ↦ by
        rw [one_mul]
        have hsq : ‖Lp.const 2 (P : Measure PUnit) v‖ ^ 2 = ‖v‖ ^ 2 := by
          rw [← secondMoment_law P (Lp.const 2 (P : Measure PUnit) v), law_punit_const]
          change ∫ x : H, ‖x‖ ^ 2 ∂Measure.dirac v = ‖v‖ ^ 2
          simp
        change ‖Lp.const 2 (P : Measure PUnit) v‖ ≤ ‖v‖
        nlinarith [norm_nonneg (Lp.const 2 (P : Measure PUnit) v), norm_nonneg v]
  obtain ⟨Gω, hGω_ae, hlift⟩ := hF.lift P (constCLM w) (law_punit_const w)
  have hcomp : HasFDerivAt (fun z : H ↦ F (law P (constCLM z))) ((pairing P Gω).comp constCLM) w :=
    HasFDerivAt.comp w hlift constCLM.hasFDerivAt
  have hfn : (fun z : H ↦ F (law P (constCLM z))) =
      fun z : H ↦ F (WassersteinTwoProbability.dirac 0 z) := by
    funext z; exact congrArg F (law_punit_const z)
  have hGw_eq : Gω PUnit.unit = G w := by
    have h1 : ∀ᵐ x ∂(Measure.dirac PUnit.unit), Gω x = G (constCLM w x) := hGω_ae
    have h2 : ∀ᵐ x ∂(Measure.dirac PUnit.unit), constCLM w x = w :=
      Lp.coeFn_const 2 (P : Measure PUnit) w
    have h3 : ∀ᵐ x ∂(Measure.dirac PUnit.unit), Gω x = G w := by
      filter_upwards [h1, h2] with x hx1 hx2
      rw [hx1, hx2]
    have hmeas_set : MeasurableSet ({x : PUnit | Gω x = G w}) := trivial
    exact (ae_dirac_iff hmeas_set).mp h3
  have hder_eq : (pairing P Gω).comp constCLM = innerSL ℝ (G w) := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, pairing, innerSL_apply_apply, L2.inner_def]
    have h_ae : (fun x : PUnit ↦ inner ℝ (Gω x) (constCLM v x)) =ᵐ[(P : Measure PUnit)]
        fun _ ↦ inner ℝ (G w) v := by
      filter_upwards [Lp.coeFn_const 2 (P : Measure PUnit) v] with x hx
      have hunit : x = PUnit.unit := Subsingleton.elim _ _
      subst hunit
      rw [hGw_eq]
      change inner ℝ (G w) ((Lp.const 2 (P : Measure PUnit) v) PUnit.unit) = inner ℝ (G w) v
      rw [hx, Function.const_apply]
    rw [integral_congr_ae h_ae]
    change ∫ _ : PUnit, inner ℝ (G w) v ∂Measure.dirac PUnit.unit = inner ℝ (G w) v
    simp
  rw [hfn, hder_eq] at hcomp
  exact hcomp

/-- **Dirac consistency for second-order Hilbert–Lions derivatives.**
For any `HasComponentLionsDerivativeAt φ (dirac 0 w) A`, the map `z ↦ ⟪e, φ (dirac 0 z)⟫_ℝ` is
Fréchet-differentiable at `w` with exact derivative `innerSL ℝ ((A w).adjoint e)`. -/
theorem hasFDerivAt_inner_dirac_of_hasComponentLionsDerivativeAt
    {φ : WassersteinTwoProbability (0 : H) → H} {w : H} {A : H → (H →L[ℝ] H)}
    (hφ : HasComponentLionsDerivativeAt φ (WassersteinTwoProbability.dirac 0 w) A) (e : H) :
    HasFDerivAt (fun z : H ↦ inner ℝ e (φ (WassersteinTwoProbability.dirac 0 z)))
      (innerSL ℝ ((A w).adjoint e)) w :=
  hasFDerivAt_dirac_of_hasHilbertLionsDerivativeAt (hφ e)

omit [SecondCountableTopology H] in
/-- **Exact Schwarz symmetry of `D²_{μμ} U` on `L²(Ω, P; H)` lifts**
(`[carmonadelarue2018]`, Section 5.6; Cardaliaguet–Delarue–Lasry–Lions `arXiv:1509.02505`).
Whenever the `L²(Ω, P; H)` lift `Y ↦ U (law P Y)` is `C²` at `X`, its second Fréchet derivative
is symmetric; if represented by the double integral kernel `Hμμ`, then `Hμμ` obeys exact bilinear
Schwarz symmetry across all `Z₁, Z₂ ∈ L²(Ω, P; H)`.
Adapted; differs from [carmonadelarue2018] in formalization scope. -/
@[main_result, cite carmonadelarue2018 "Section 5.6 (Schwarz symmetry of second Lions derivative)"
  (relation := adapted)]
theorem secondOrderHilbertLions_symm
    {U : WassersteinTwoProbability (0 : H) → ℝ}
    {g : WassersteinTwoProbability (0 : H) → H → H}
    {μ : WassersteinTwoProbability (0 : H)}
    {Hμμ : H → H → (H →L[ℝ] H)}
    (_hU2 : HasSecondOrderHilbertLionsAt U g μ Hμμ)
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (X : L2Variable Ω P H) (_hX : law P X = μ)
    (hC2 : ContDiffAt ℝ 2 (fun Y : L2Variable Ω P H ↦ U (law P Y)) X)
    (h_rep : ∀ Z₁ Z₂ : L2Variable Ω P H,
      fderiv ℝ (fderiv ℝ (fun Y : L2Variable Ω P H ↦ U (law P Y))) X Z₁ Z₂ =
        ∫ ω₁, ∫ ω₂, inner ℝ (Z₁ ω₁) ((Hμμ (X ω₁) (X ω₂)) (Z₂ ω₂))
          ∂(P : Measure Ω) ∂(P : Measure Ω)) :
    ∀ Z₁ Z₂ : L2Variable Ω P H,
      ∫ ω₁, ∫ ω₂, inner ℝ (Z₁ ω₁) ((Hμμ (X ω₁) (X ω₂)) (Z₂ ω₂))
        ∂(P : Measure Ω) ∂(P : Measure Ω) =
      ∫ ω₁, ∫ ω₂, inner ℝ (Z₂ ω₁) ((Hμμ (X ω₁) (X ω₂)) (Z₁ ω₂))
        ∂(P : Measure Ω) ∂(P : Measure Ω) := by
  intro Z₁ Z₂
  have hsymm : IsSymmSndFDerivAt ℝ (fun Y : L2Variable Ω P H ↦ U (law P Y)) X :=
    hC2.isSymmSndFDerivAt (by simp)
  rw [← h_rep Z₁ Z₂, ← h_rep Z₂ Z₁]
  exact hsymm.eq Z₁ Z₂

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- **Mixed state–measure Schwarz symmetry `D_x D_μ U = (D_μ ∇_x U)†`**
(`[carmonadelarue2018]`, Section 5.6; Cardaliaguet–Delarue–Lasry–Lions `arXiv:1509.02505`).
On any product lift `H × L²(Ω, P; H)`, `C²` regularity of `(x, Y) ↦ U x (law P Y)` yields exact
commutation of the spatial derivative `v` and the measure-lift derivative `Z`.
Adapted; differs from [carmonadelarue2018] in formalization scope. -/
@[main_result, cite carmonadelarue2018 "Section 5.6 (Mixed state-measure Schwarz symmetry)"
  (relation := adapted)]
theorem mixed_state_lions_symm
    {U : H → WassersteinTwoProbability (0 : H) → ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {x : H} {X : L2Variable Ω P H}
    (hC2 : ContDiffAt ℝ 2 (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)) (x, X))
    (v : H) (Z : L2Variable Ω P H) :
    fderiv ℝ (fderiv ℝ (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)))
      (x, X) (v, 0) (0, Z) =
    fderiv ℝ (fderiv ℝ (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)))
      (x, X) (0, Z) (v, 0) :=
  (hC2.isSymmSndFDerivAt (by simp)).eq (v, 0) (0, Z)

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- Integral-kernel corollary of `mixed_state_lions_symm`: if `DxG` represents `D_x (D_μ U)` and
`DμGrad` represents `D_μ (∇_x U)`, their pairings against `(v, Z)` coincide. -/
theorem mixed_state_lions_kernel_symm
    {U : H → WassersteinTwoProbability (0 : H) → ℝ}
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {x : H} {X : L2Variable Ω P H}
    {DxG DμGrad : H → (H →L[ℝ] H)}
    (hC2 : ContDiffAt ℝ 2 (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)) (x, X))
    (h_dx : ∀ (v : H) (Z : L2Variable Ω P H),
      fderiv ℝ (fderiv ℝ (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)))
        (x, X) (v, 0) (0, Z) =
      ∫ ω, inner ℝ (DxG (X ω) v) (Z ω) ∂(P : Measure Ω))
    (h_dμ : ∀ (v : H) (Z : L2Variable Ω P H),
      fderiv ℝ (fderiv ℝ (fun p : H × L2Variable Ω P H ↦ U p.1 (law P p.2)))
        (x, X) (0, Z) (v, 0) =
      ∫ ω, inner ℝ v (DμGrad (X ω) (Z ω)) ∂(P : Measure Ω))
    (v : H) (Z : L2Variable Ω P H) :
    ∫ ω, inner ℝ (DxG (X ω) v) (Z ω) ∂(P : Measure Ω) =
    ∫ ω, inner ℝ v (DμGrad (X ω) (Z ω)) ∂(P : Measure Ω) := by
  rw [← h_dx v Z, ← h_dμ v Z]
  exact mixed_state_lions_symm P hC2 v Z

end DiracAndSchwarzSymmetry

section ExplicitExamples

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H]

omit [CompleteSpace H] [SecondCountableTopology H] in
/-- Constant functionals have zero coherent Hilbert–Lions derivative. -/
theorem hasHilbertLionsDerivativeAt_const (c : ℝ) (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt (fun _ : WassersteinTwoProbability (0 : H) ↦ c) μ (fun _ ↦ 0) := by
  constructor
  intro Ω _ P X _
  refine ⟨0, Lp.coeFn_zero H 2 (P : Measure Ω), ?_⟩
  unfold HasLiftDerivativeAt
  have h0 : pairing P (0 : L2Variable Ω P H) = 0 := by simp [pairing]
  rw [h0]
  exact hasFDerivAt_const c X

omit [SecondCountableTopology H] in
/-- Constant vector-valued measure maps have zero componentwise Lions derivative. -/
theorem hasComponentLionsDerivativeAt_const (a : H) (μ : WassersteinTwoProbability (0 : H)) :
    HasComponentLionsDerivativeAt (fun _ : WassersteinTwoProbability (0 : H) ↦ a) μ
      (fun _ ↦ 0) := by
  intro e
  have h := hasHilbertLionsDerivativeAt_const (inner ℝ e a) μ
  convert h using 1
  funext z
  simp only [map_zero, zero_apply]

/-- Linear functionals `η ↦ ⟪a, meanVec η⟫_ℝ` have coherent Lions derivative `fun _ ↦ a`. -/
theorem hasHilbertLionsDerivativeAt_inner_meanVec (a : H)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ inner ℝ a (meanVec η)) μ (fun _ ↦ a) := by
  have heq : (fun η : WassersteinTwoProbability (0 : H) ↦ inner ℝ a (meanVec η)) =
      innerPairingEnergy a := by
    funext η
    change inner ℝ a (∫ x : H, x ∂(η.toProbabilityMeasure : Measure H)) =
      ∫ x : H, inner ℝ a x ∂(η.toProbabilityMeasure : Measure H)
    exact (integral_inner ((memLp_id η).integrable one_le_two) a).symm
  rw [heq]
  exact hasHilbertLionsDerivativeAt_innerPairingEnergy a μ

/-- The mean vector map `η ↦ meanVec η` has componentwise Lions derivative `fun _ ↦ id`. -/
theorem hasComponentLionsDerivativeAt_meanVec (μ : WassersteinTwoProbability (0 : H)) :
    HasComponentLionsDerivativeAt meanVec μ (fun _ ↦ ContinuousLinearMap.id ℝ H) := by
  intro e
  have h := hasHilbertLionsDerivativeAt_inner_meanVec e μ
  convert h using 1
  funext z
  simp only [ContinuousLinearMap.adjoint_id, ContinuousLinearMap.id_apply]

/-- Coherent first Hilbert–Lions derivative of `η ↦ (1 / 2) ‖meanVec η‖²` is `fun _ ↦ meanVec η`. -/
theorem hasHilbertLionsDerivativeAt_half_norm_meanVec_sq
    (μ : WassersteinTwoProbability (0 : H)) :
    HasHilbertLionsDerivativeAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖meanVec η‖ ^ 2)
      μ (fun _ ↦ meanVec μ) := by
  constructor
  intro Ω _ P X hX
  let m : H := meanVec μ
  let Mconst : L2Variable Ω P H := Lp.const 2 (P : Measure Ω) m
  refine ⟨Mconst, Lp.coeFn_const 2 (P : Measure Ω) m, ?_⟩
  unfold HasLiftDerivativeAt
  have hmean_fd : HasFDerivAt (fun Y : L2Variable Ω P H ↦ meanVec (law P Y))
      (expectationCLM P) X := by
    have heq : (fun Y : L2Variable Ω P H ↦ meanVec (law P Y)) = expectationCLM P :=
      funext (meanVec_law P)
    rw [heq]
    exact (expectationCLM P).hasFDerivAt
  have hnorm_fd : HasFDerivAt (fun v : H ↦ (1 / 2 : ℝ) * ‖v‖ ^ 2) (innerSL ℝ m)
      (meanVec (law P X)) := by
    rw [hX]
    have hsq := ((hasFDerivAt_id m).inner ℝ (hasFDerivAt_id m)).const_mul (1 / 2 : ℝ)
    convert hsq using 1
    · funext v; simp
    · ext v
      simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply,
        fderivInnerCLM_apply, ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply,
        innerSL_apply_apply]
      change inner ℝ m v = 1 / 2 * (inner ℝ m v + inner ℝ v m)
      rw [real_inner_comm v m]; ring
  have hcomp := hnorm_fd.comp X hmean_fd
  have hder_eq : ((innerSL ℝ m).comp (expectationCLM P)) = pairing P Mconst := by
    ext Z
    simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply, pairing, L2.inner_def]
    have hZ : Integrable (fun ω : Ω ↦ Z ω) (P : Measure Ω) :=
      (Lp.memLp Z).integrable one_le_two
    have hconst_int : ∫ ω : Ω, inner ℝ (Mconst ω) (Z ω) ∂(P : Measure Ω) =
        ∫ ω : Ω, inner ℝ m (Z ω) ∂(P : Measure Ω) :=
      integral_congr_ae (by
        filter_upwards [Lp.coeFn_const 2 (P : Measure Ω) m] with ω hω
        rw [hω, Function.const_apply])
    rw [hconst_int, integral_inner hZ m]
    rfl
  rw [hder_eq] at hcomp
  exact hcomp

/-- **Second-order Lions derivative of `η ↦ (1/2) ‖meanVec η‖²` is `id`.** -/
theorem hasSecondOrderHilbertLionsAt_half_norm_meanVec_sq
    (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖meanVec η‖ ^ 2)
      (fun η _ ↦ meanVec η) μ (fun _ _ ↦ ContinuousLinearMap.id ℝ H) where
  first := hasHilbertLionsDerivativeAt_half_norm_meanVec_sq
  component _ := hasComponentLionsDerivativeAt_meanVec μ

/-- **Second-order Lions derivative of `secondMoment` is `0`** (linear in `μ`). -/
theorem hasSecondOrderHilbertLionsAt_secondMoment (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt secondMoment (fun _ x ↦ (2 : ℝ) • x) μ (fun _ _ ↦ 0) where
  first := hasHilbertLionsDerivativeAt_secondMoment
  component y := hasComponentLionsDerivativeAt_const ((2 : ℝ) • y) μ

/-- **Second-order Lions derivative of `innerPairingEnergy a` is `0`** (linear in `μ`). -/
theorem hasSecondOrderHilbertLionsAt_innerPairingEnergy (a : H)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt (innerPairingEnergy a) (fun _ _ ↦ a) μ (fun _ _ ↦ 0) where
  first := hasHilbertLionsDerivativeAt_innerPairingEnergy a
  component _ := hasComponentLionsDerivativeAt_const a μ

/-- **Second-order Lions derivative of `variance` is `(-2) • id`.**
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018 "Section 5.2.2 (Second-order Lions derivative of variance)"
  (relation := adapted)]
theorem hasSecondOrderHilbertLionsAt_variance (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt variance
      (fun η x ↦ (2 : ℝ) • (x - meanVec η)) μ
      (fun _ _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ H) where
  first := hasHilbertLionsDerivativeAt_variance
  component y := by
    have h1 := hasComponentLionsDerivativeAt_const ((2 : ℝ) • y) μ
    have h2 := (hasComponentLionsDerivativeAt_meanVec μ).smul (2 : ℝ)
    have hsub := h1.sub h2
    have heq : (fun η : WassersteinTwoProbability (0 : H) ↦ (2 : ℝ) • y - (2 : ℝ) • meanVec η) =
        fun η ↦ (2 : ℝ) • (y - meanVec η) := by
      funext η; exact (smul_sub _ _ _).symm
    have hA : (fun z : H ↦ (0 : H →L[ℝ] H) - (2 : ℝ) • ContinuousLinearMap.id ℝ H) =
        fun _ ↦ (-2 : ℝ) • ContinuousLinearMap.id ℝ H := by
      funext z; rw [zero_sub, neg_smul]
    rwa [heq, hA] at hsub

/-- **Second-order Lions derivative of the mean-tracking cost
`η ↦ (1 / 2) ‖x - α • meanVec η‖²` is `α² • id`.** -/
theorem hasSecondOrderHilbertLionsAt_tracking_cost (x : H) (α : ℝ)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt
      (fun η : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖x - α • meanVec η‖ ^ 2)
      (fun η _ ↦ (-α) • (x - α • meanVec η)) μ
      (fun _ _ ↦ (α ^ 2) • ContinuousLinearMap.id ℝ H) where
  first η := by
    have heq : (fun ζ : WassersteinTwoProbability (0 : H) ↦ (1 / 2 : ℝ) * ‖x - α • meanVec ζ‖ ^ 2) =
        fun ζ ↦ ((1 / 2 : ℝ) * ‖x‖ ^ 2 + (-α) * inner ℝ x (meanVec ζ)) +
          α ^ 2 * ((1 / 2 : ℝ) * ‖meanVec ζ‖ ^ 2) := by
      funext ζ
      rw [norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, real_inner_smul_right]
      ring
    rw [heq]
    have h0 := hasHilbertLionsDerivativeAt_const ((1 / 2 : ℝ) * ‖x‖ ^ 2) η
    have h1 := h0.add ((hasHilbertLionsDerivativeAt_inner_meanVec x η).smul (-α))
    have h2 := (hasHilbertLionsDerivativeAt_half_norm_meanVec_sq η).smul (α ^ 2)
    convert h1.add h2 using 1
    funext _
    simp only [zero_add, neg_smul, sub_eq_add_neg]
    module
  component _ := by
    have h1 := hasComponentLionsDerivativeAt_const ((-α) • x) μ
    have h2 := (hasComponentLionsDerivativeAt_meanVec μ).smul (α ^ 2)
    have hsum := h1.add h2
    have heq : (fun η : WassersteinTwoProbability (0 : H) ↦ (-α) • x + α ^ 2 • meanVec η) =
        fun η ↦ (-α) • (x - α • meanVec η) := by
      funext η
      simp only [smul_sub, smul_smul, neg_mul]
      module
    have hA : (fun z : H ↦ (0 : H →L[ℝ] H) + α ^ 2 • ContinuousLinearMap.id ℝ H) =
        fun _ ↦ α ^ 2 • ContinuousLinearMap.id ℝ H := by
      funext z; exact zero_add _
    rwa [heq, hA] at hsum

omit [SecondCountableTopology H] in
/-- **Second-order Lions derivative of `C^{1,1}` potential energy `∫ V dμ` is `0`**
(linear in `μ`). -/
theorem hasSecondOrderHilbertLionsAt_potentialEnergy
    {V : H → ℝ} {gradV : H → H} {L : NNReal}
    (hV : ∀ x : H, HasFDerivAt V (innerSL ℝ (gradV x)) x)
    (hgradV : LipschitzWith L gradV) (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt
      (fun η : WassersteinTwoProbability (0 : H) ↦
        ∫ x : H, V x ∂(η.toProbabilityMeasure : Measure H))
      (fun _ ↦ gradV) μ (fun _ _ ↦ 0) where
  first := hasHilbertLionsDerivativeAt_potentialEnergy hV hgradV
  component y := hasComponentLionsDerivativeAt_const (gradV y) μ

/-- **Second-order Hilbert–Lions derivative of `C^{2,1}` pairwise interaction energy
`∬ W(x - y) dμ(y) dμ(x)`**:
`D²_{μμ} (interactionEnergy W)(μ, y, z) = -(hessW (y - z) + hessW (z - y))`,
together with exact pointwise Schwarz symmetry `(Hμμ y z).adjoint = Hμμ z y` whenever `hessW`
is pointwise self-adjoint (which holds automatically for every `C²` kernel `W`).
Adapted from [carmonadelarue2018]; differs from the cited statement in formalization scope. -/
@[main_result, cite carmonadelarue2018
  "Section 5.2.2 (Second-order Lions derivative of pairwise interaction energy)"
  (relation := adapted)]
theorem hasSecondOrderHilbertLionsAt_interactionEnergy
    {W : H → ℝ} {gradW : H → H} {hessW : H → (H →L[ℝ] H)} {L₁ L₂ : NNReal}
    (hW : ∀ u : H, HasFDerivAt W (innerSL ℝ (gradW u)) u)
    (hgradW_lip : LipschitzWith L₁ gradW)
    (hgradW : ∀ u : H, HasFDerivAt gradW (hessW u) u)
    (hhessW_lip : LipschitzWith L₂ hessW)
    (μ : WassersteinTwoProbability (0 : H)) :
    HasSecondOrderHilbertLionsAt (interactionEnergy W)
      (fun η y ↦ ∫ z : H, (gradW (y - z) - gradW (z - y))
        ∂(η.toProbabilityMeasure : Measure H))
      μ (fun y z ↦ -(hessW (y - z) + hessW (z - y))) where
  first := hasHilbertLionsDerivativeAt_interactionEnergy hW hgradW_lip
  component y e := by
    let V : H → ℝ := fun z ↦ inner ℝ e (gradW (y - z) - gradW (z - y))
    let gradV : H → H := fun z ↦ (-(hessW (y - z) + hessW (z - y))).adjoint e
    have hV_eq : (fun η : WassersteinTwoProbability (0 : H) ↦
        inner ℝ e (∫ z : H, (gradW (y - z) - gradW (z - y))
          ∂(η.toProbabilityMeasure : Measure H))) =
        fun η ↦ ∫ z : H, V z ∂(η.toProbabilityMeasure : Measure H) := by
      funext η
      have h_int : Integrable (fun z : H ↦ gradW (y - z) - gradW (z - y))
          (η.toProbabilityMeasure : Measure H) := by
        have hcont : Continuous (fun z : H ↦ gradW (y - z) - gradW (z - y)) :=
          (hgradW_lip.continuous.comp (continuous_const.sub continuous_id)).sub
            (hgradW_lip.continuous.comp (continuous_id.sub continuous_const))
        have hmom1 : Integrable (fun z : H ↦ ‖z‖) (η.toProbabilityMeasure : Measure H) :=
          ((memLp_id η).integrable one_le_two).norm
        have hdom : Integrable (fun z : H ↦
            2 * ‖gradW 0‖ + 2 * (L₁ : ℝ) * (‖y‖ + ‖z‖))
            (η.toProbabilityMeasure : Measure H) :=
          (integrable_const _).add (((integrable_const _).add hmom1).const_mul _)
        refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_)
        have h1 : ‖gradW (y - z)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * ‖y - z‖ := by
          have := hgradW_lip.dist_le_mul (y - z) 0
          rw [dist_eq_norm, dist_zero_right] at this
          calc ‖gradW (y - z)‖ = ‖(gradW (y - z) - gradW 0) + gradW 0‖ := by simp
            _ ≤ ‖gradW (y - z) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
            _ ≤ (L₁ : ℝ) * ‖y - z‖ + ‖gradW 0‖ := by linarith
            _ = _ := add_comm _ _
        have h2 : ‖gradW (z - y)‖ ≤ ‖gradW 0‖ + (L₁ : ℝ) * ‖z - y‖ := by
          have := hgradW_lip.dist_le_mul (z - y) 0
          rw [dist_eq_norm, dist_zero_right] at this
          calc ‖gradW (z - y)‖ = ‖(gradW (z - y) - gradW 0) + gradW 0‖ := by simp
            _ ≤ ‖gradW (z - y) - gradW 0‖ + ‖gradW 0‖ := norm_add_le _ _
            _ ≤ (L₁ : ℝ) * ‖z - y‖ + ‖gradW 0‖ := by linarith
            _ = _ := add_comm _ _
        have hyz : ‖y - z‖ ≤ ‖y‖ + ‖z‖ := norm_sub_le _ _
        have hzy : ‖z - y‖ ≤ ‖y‖ + ‖z‖ := by rw [norm_sub_rev]; exact norm_sub_le _ _
        have hL : (0 : ℝ) ≤ (L₁ : ℝ) := L₁.2
        calc ‖gradW (y - z) - gradW (z - y)‖ ≤ ‖gradW (y - z)‖ + ‖gradW (z - y)‖ := norm_sub_le _ _
          _ ≤ (‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖)) +
              (‖gradW 0‖ + (L₁ : ℝ) * (‖y‖ + ‖z‖)) :=
            add_le_add (h1.trans (by gcongr)) (h2.trans (by gcongr))
          _ = 2 * ‖gradW 0‖ + 2 * (L₁ : ℝ) * (‖y‖ + ‖z‖) := by ring
      exact (integral_inner h_int e).symm
    have hV_fd : ∀ z : H, HasFDerivAt V (innerSL ℝ (gradV z)) z := fun z ↦ by
      have hd1 : HasFDerivAt (fun w : H ↦ gradW (y - w)) (-(hessW (y - z))) z := by
        have hsub : HasFDerivAt (fun w : H ↦ y - w) (-ContinuousLinearMap.id ℝ H) z :=
          ((hasFDerivAt_const y z).sub (hasFDerivAt_id z)).congr_fderiv (zero_sub _)
        have hc := (hgradW (y - z)).comp z hsub
        have hder : (hessW (y - z)).comp (-ContinuousLinearMap.id ℝ H) = -(hessW (y - z)) := by
          ext v; simp
        rwa [hder] at hc
      have hd2 : HasFDerivAt (fun w : H ↦ gradW (w - y)) (hessW (z - y)) z := by
        have hsub : HasFDerivAt (fun w : H ↦ w - y) (ContinuousLinearMap.id ℝ H) z :=
          (hasFDerivAt_id z).sub_const y
        have hc := (hgradW (z - y)).comp z hsub
        have hder : (hessW (z - y)).comp (ContinuousLinearMap.id ℝ H) = hessW (z - y) := by
          ext v; simp
        rwa [hder] at hc
      have hd_diff := (innerSL ℝ e).hasFDerivAt.comp z (hd1.sub hd2)
      have hder_eq :
          (innerSL ℝ e).comp (-(hessW (y - z)) - hessW (z - y)) = innerSL ℝ (gradV z) := by
        ext v
        change inner ℝ e ((-(hessW (y - z)) - hessW (z - y)) v) =
          inner ℝ ((-(hessW (y - z) + hessW (z - y))).adjoint e) v
        rw [ContinuousLinearMap.adjoint_inner_left]
        congr 1
        simp only [sub_apply, neg_apply, add_apply]
        abel
      rwa [hder_eq] at hd_diff
    let L : NNReal := ⟨2 * (L₂ : ℝ) * ‖e‖, by positivity⟩
    have hgradV_lip : LipschitzWith L gradV := by
      refine LipschitzWith.of_dist_le_mul fun z₁ z₂ ↦ ?_
      rw [dist_eq_norm, dist_eq_norm]
      change ‖(-(hessW (y - z₁) + hessW (z₁ - y))).adjoint e -
          (-(hessW (y - z₂) + hessW (z₂ - y))).adjoint e‖ ≤ 2 * (L₂ : ℝ) * ‖e‖ * ‖z₁ - z₂‖
      rw [← sub_apply, ← map_sub]
      calc ‖((-(hessW (y - z₁) + hessW (z₁ - y))) -
              (-(hessW (y - z₂) + hessW (z₂ - y)))).adjoint e‖
          ≤ ‖((-(hessW (y - z₁) + hessW (z₁ - y))) -
              (-(hessW (y - z₂) + hessW (z₂ - y)))).adjoint‖ * ‖e‖ :=
            ContinuousLinearMap.le_opNorm _ _
        _ = ‖(hessW (y - z₂) - hessW (y - z₁)) + (hessW (z₂ - y) - hessW (z₁ - y))‖ * ‖e‖ := by
            rw [LinearIsometryEquiv.norm_map]
            congr 2
            abel
        _ ≤ (‖hessW (y - z₂) - hessW (y - z₁)‖ + ‖hessW (z₂ - y) - hessW (z₁ - y)‖) * ‖e‖ := by
            gcongr; exact norm_add_le _ _
        _ ≤ ((L₂ : ℝ) * ‖(y - z₂) - (y - z₁)‖ + (L₂ : ℝ) * ‖(z₂ - y) - (z₁ - y)‖) * ‖e‖ := by
            gcongr
            · simpa [dist_eq_norm] using hhessW_lip.dist_le_mul (y - z₂) (y - z₁)
            · simpa [dist_eq_norm] using hhessW_lip.dist_le_mul (z₂ - y) (z₁ - y)
        _ = 2 * (L₂ : ℝ) * ‖e‖ * ‖z₁ - z₂‖ := by
            have h1 : (y - z₂) - (y - z₁) = z₁ - z₂ := by abel
            have h2 : (z₂ - y) - (z₁ - y) = -(z₁ - z₂) := by abel
            rw [h1, h2, norm_neg]; ring
    rw [hV_eq]
    exact hasHilbertLionsDerivativeAt_potentialEnergy hV_fd hgradV_lip μ

omit [MeasurableSpace H] [BorelSpace H] [SecondCountableTopology H] in
/-- Pointwise Schwarz symmetry `(Hμμ y z).adjoint = Hμμ z y` of the interaction-energy
second-order Lions kernel whenever `hessW` is pointwise self-adjoint. -/
theorem interactionEnergy_hessian_adjoint_eq
    {hessW : H → (H →L[ℝ] H)}
    (hself : ∀ u : H, (hessW u).adjoint = hessW u) (y z : H) :
    (-(hessW (y - z) + hessW (z - y))).adjoint = -(hessW (z - y) + hessW (y - z)) := by
  simp only [map_neg, map_add, hself, add_comm]

end ExplicitExamples

end OptimizationDynamics.SecondOrderHilbertLions
