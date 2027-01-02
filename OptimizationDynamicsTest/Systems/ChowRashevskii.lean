/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.ChowRashevskii
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Connected.Basic

/-!
# Tests for `ChowRashevskii`

Instantiates the Chow–Rashevskii connectivity theorem and BCH commutator expansion on the
**3D Heisenberg sub-Riemannian group** on `Fin 3 → ℝ`:
`X(p) = ![1, 0, -p 1 / 2]`, `Y(p) = ![0, 1, p 0 / 2]`.

1. Constructs `heisFlowFamily : SmoothFlowFamily {heisX, heisY}` unconditionally (smooth vector
   fields, `C²` global flows, identity, group law, and ODE generator law).
2. Proves the exact Lie bracket `[heisX, heisY](p) = ![0, 0, 1]` and `SatisfiesLARC` at step `1`
   everywhere on `ℝ³`.
3. Instantiates `smoothFlow_bch_commutator` and verifies the exact commutator loop identity
   `commLoop flowHeisX flowHeisY t p = p + t² • ![0, 0, 1]`.
4. Instantiates `chow_rashevskii_orbit_isOpen`, `chow_rashevskii_global`, and
   `chow_rashevskii_connected` (on the open half-space `{p | 0 < p 0}`).
-/

@[expose] public section

namespace OptimizationDynamics.Test.Systems.ChowRashevskii

open Set Filter Topology VectorField
open OptimizationDynamics.Systems OptimizationDynamics.Systems.ChowRashevskii

/-- Left-invariant Heisenberg vector field `X(p) = (1, 0, -p₁/2)` on `Fin 3 → ℝ`. -/
noncomputable def heisX (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![1, 0, -p 1 / 2]

/-- Left-invariant Heisenberg vector field `Y(p) = (0, 1, p₀/2)` on `Fin 3 → ℝ`. -/
noncomputable def heisY (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 1, p 0 / 2]

/-- Global flow `exp(t X)(p)` of `heisX`. -/
noncomputable def flowHeisX (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0 + t, p 1, p 2 - t * p 1 / 2]

/-- Global flow `exp(t Y)(p)` of `heisY`. -/
noncomputable def flowHeisY (t : ℝ) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![p 0, p 1 + t, p 2 + t * p 0 / 2]

/-- The two-generator Heisenberg distribution `{heisX, heisY}`. -/
def heisFam : Set ((Fin 3 → ℝ) → (Fin 3 → ℝ)) := {heisX, heisY}

lemma heisX_ne_heisY : heisX ≠ heisY := by
  intro h
  have := congrFun (congrFun h 0) 0
  simp [heisX, heisY] at this

lemma contDiff_heisX : ContDiff ℝ (⊤ : ℕ∞) heisX := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ ℝ (1 : Fin 3)).neg.div_const 2

lemma contDiff_heisY : ContDiff ℝ (⊤ : ℕ∞) heisY := by
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact contDiff_const
  · exact contDiff_const
  · exact (contDiff_apply ℝ ℝ (0 : Fin 3)).div_const 2

lemma contDiff_flowHeisX : ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ flowHeisX q.1 q.2) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 i) := fun i ↦
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact (hcoord 0).add contDiff_fst
  · exact hcoord 1
  · exact (hcoord 2).sub ((contDiff_fst.mul (hcoord 1)).div_const 2)

lemma contDiff_flowHeisY : ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ flowHeisY q.1 q.2) := by
  have hcoord : ∀ i : Fin 3, ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) ↦ q.2 i) := fun i ↦
    (contDiff_apply ℝ ℝ i).comp contDiff_snd
  rw [contDiff_pi]
  intro i
  fin_cases i
  · exact hcoord 0
  · exact (hcoord 1).add contDiff_fst
  · exact (hcoord 2).add ((contDiff_fst.mul (hcoord 0)).div_const 2)

open Classical in
/-- Flow assignment for `{heisX, heisY}`. -/
noncomputable def heisFlow (X : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (t : ℝ) (p : Fin 3 → ℝ) :
    Fin 3 → ℝ :=
  if X = heisX then flowHeisX t p else if X = heisY then flowHeisY t p else p

/-- Genuine `SmoothFlowFamily` instance for the 3D Heisenberg group on `Fin 3 → ℝ`. -/
noncomputable def heisFlowFamily : SmoothFlowFamily heisFam where
  flow := heisFlow
  smooth_vf := by
    rintro X (rfl | rfl)
    · exact contDiff_heisX
    · exact contDiff_heisY
  smooth_flow := by
    rintro X (rfl | rfl)
    · simpa [heisFlow] using contDiff_flowHeisX
    · simpa [heisFlow, heisX_ne_heisY.symm] using contDiff_flowHeisY
  flow_zero := by
    rintro X (rfl | rfl) p <;> ext i <;> fin_cases i <;>
      simp [heisFlow, flowHeisX, flowHeisY, heisX_ne_heisY.symm]
  flow_add := by
    rintro X (rfl | rfl) s t p <;> ext i <;> fin_cases i <;>
      simp [heisFlow, flowHeisX, flowHeisY, heisX_ne_heisY.symm] <;> ring
  hasDerivAt_flow := by
    rintro X (rfl | rfl) t p
    · have h : (fun s : ℝ ↦ heisFlow heisX s p) = fun s ↦ flowHeisX s p :=
        funext fun s ↦ by simp [heisFlow]
      rw [h, hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [heisFlow, flowHeisX, heisX] using (hasDerivAt_id t).const_add (p 0)
      · simpa [heisFlow, flowHeisX, heisX] using hasDerivAt_const t (p 1)
      · have hd : HasDerivAt (fun s : ℝ ↦ p 2 - s * p 1 / 2) (-p 1 / 2) t := by
          have hm := ((hasDerivAt_id t).mul_const (p 1)).div_const (2 : ℝ)
          exact ((hasDerivAt_const t (p 2)).sub hm).congr_deriv (by ring)
        simpa [heisFlow, flowHeisX, heisX] using hd
    · have h : (fun s : ℝ ↦ heisFlow heisY s p) = fun s ↦ flowHeisY s p :=
        funext fun s ↦ by simp [heisFlow, heisX_ne_heisY.symm]
      rw [h, hasDerivAt_pi]
      intro i; fin_cases i
      · simpa [heisFlow, flowHeisY, heisY, heisX_ne_heisY.symm] using hasDerivAt_const t (p 0)
      · simpa [heisFlow, flowHeisY, heisY, heisX_ne_heisY.symm] using
          (hasDerivAt_id t).const_add (p 1)
      · have hd : HasDerivAt (fun s : ℝ ↦ p 2 + s * p 0 / 2) (p 0 / 2) t := by
          have hm := ((hasDerivAt_id t).mul_const (p 0)).div_const (2 : ℝ)
          exact ((hasDerivAt_const t (p 2)).add hm).congr_deriv (by ring)
        simpa [heisFlow, flowHeisY, heisY, heisX_ne_heisY.symm] using hd

/-- Exact Lie bracket `[heisX, heisY](p) = ![0, 0, 1]` everywhere on `Fin 3 → ℝ`. -/
theorem lieBracket_heisX_heisY (p : Fin 3 → ℝ) :
    lieBracket ℝ heisX heisY p = ![0, 0, 1] := by
  have hX : HasFDerivAt heisX
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => (-(1 / 2 : ℝ)) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [heisX] using hasFDerivAt_const (1 : ℝ) p
    · simpa [heisX] using hasFDerivAt_const (0 : ℝ) p
    · have hp1 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (1 : Fin 3)).hasFDerivAt
          (x := p)
      exact (hp1.const_mul (-(1 / 2 : ℝ))).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [heisX]; ring)
  have hY : HasFDerivAt heisY
      (ContinuousLinearMap.pi fun i : Fin 3 ↦
        match i with
        | 0 => 0
        | 1 => 0
        | 2 => (1 / 2 : ℝ) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i
    · simpa [heisY] using hasFDerivAt_const (0 : ℝ) p
    · simpa [heisY] using hasFDerivAt_const (1 : ℝ) p
    · have hp0 :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (0 : Fin 3)).hasFDerivAt
          (x := p)
      exact (hp0.const_mul (1 / 2 : ℝ)).congr_of_eventuallyEq
        (Eventually.of_forall fun q ↦ by simp [heisY]; ring)
  rw [lieBracket_eq]; dsimp only; rw [hX.fderiv, hY.fderiv]
  ext i; fin_cases i
  · simp [heisX, heisY]
  · simp [heisX, heisY]
  · simp [heisX, heisY]; ring

/-- The Heisenberg distribution `{heisX, heisY}` satisfies LARC at step `1` everywhere. -/
theorem heis_satisfiesLARC (p : Fin 3 → ℝ) : SatisfiesLARC heisFam p := by
  refine ⟨1, eq_top_iff.mpr fun v _ ↦ ?_⟩
  have hX_mem : heisX p ∈ evalSpan (iteratedBrackets heisFam 1) p :=
    Submodule.subset_span ⟨heisX, Or.inl (Or.inl rfl), rfl⟩
  have hY_mem : heisY p ∈ evalSpan (iteratedBrackets heisFam 1) p :=
    Submodule.subset_span ⟨heisY, Or.inl (Or.inr rfl), rfl⟩
  have hZ_mem : (![0, 0, 1] : Fin 3 → ℝ) ∈ evalSpan (iteratedBrackets heisFam 1) p := by
    rw [← lieBracket_heisX_heisY p]
    exact Submodule.subset_span ⟨lieBracket ℝ heisX heisY,
      Or.inr ⟨heisX, Or.inl rfl, heisY, Or.inr rfl, rfl⟩, rfl⟩
  have hcomb : v = v 0 • heisX p + v 1 • heisY p +
      (v 2 + v 0 * p 1 / 2 - v 1 * p 0 / 2) • (![0, 0, 1] : Fin 3 → ℝ) := by
    ext i; fin_cases i
    · simp [heisX, heisY]
    · simp [heisX, heisY]
    · simp [heisX, heisY]; ring
  rw [hcomb]
  exact Submodule.add_mem _
    (Submodule.add_mem _ (Submodule.smul_mem _ _ hX_mem) (Submodule.smul_mem _ _ hY_mem))
    (Submodule.smul_mem _ _ hZ_mem)

/-- Exact BCH commutator loop identity for the 3D Heisenberg flows. -/
theorem heis_commLoop_exact (t : ℝ) (p : Fin 3 → ℝ) :
    commLoop (heisFlowFamily.flow heisX) (heisFlowFamily.flow heisY) t p =
      p + t ^ 2 • lieBracket ℝ heisX heisY p := by
  rw [lieBracket_heisX_heisY p]
  ext i; fin_cases i <;>
    simp [commLoop, heisFlowFamily, heisFlow, flowHeisX, flowHeisY, heisX_ne_heisY.symm]; ring

/-- Instantiation of `smoothFlow_bch_commutator` on the 3D Heisenberg group. -/
example (p : Fin 3 → ℝ) :
    (fun t : ℝ ↦
      commLoop (heisFlowFamily.flow heisX) (heisFlowFamily.flow heisY) t p -
        (p + t ^ 2 • lieBracket ℝ heisX heisY p))
      =o[𝓝 (0 : ℝ)] (fun t : ℝ ↦ t ^ 2) :=
  smoothFlow_bch_commutator heisFlowFamily (Or.inl rfl) (Or.inr rfl) p

/-- Every Heisenberg orbit on `ℝ³` is open (`chow_rashevskii_orbit_isOpen`). -/
example (p₀ : Fin 3 → ℝ) : IsOpen (orbit Set.univ heisFlowFamily.flow heisFam p₀) :=
  chow_rashevskii_orbit_isOpen heisFlowFamily isOpen_univ (fun x _ ↦ heis_satisfiesLARC x)
    (mem_univ p₀)

/-- **Global Chow–Rashevskii controllability of the 3D Heisenberg group:** any two points in
`ℝ³` are connected by a finite concatenation of horizontal `heisX`/`heisY` flow segments. -/
theorem heisenberg_globally_controllable (x y : Fin 3 → ℝ) :
    ReachableIn Set.univ heisFlowFamily.flow heisFam x y :=
  chow_rashevskii_global heisFlowFamily heis_satisfiesLARC x y

/-- **Connected-domain Chow–Rashevskii controllability on the open half-space `{p₀ > 0}`.** -/
theorem heisenberg_halfSpace_controllable {x y : Fin 3 → ℝ} (hx : 0 < x 0) (hy : 0 < y 0) :
    ReachableIn { p : Fin 3 → ℝ | 0 < p 0 } heisFlowFamily.flow heisFam x y := by
  have hopen : IsOpen { p : Fin 3 → ℝ | 0 < p 0 } :=
    isOpen_lt continuous_const (continuous_apply (0 : Fin 3))
  have hconv : Convex ℝ { p : Fin 3 → ℝ | 0 < p 0 } := by
    intro a ha b hb s t hs ht hst
    change 0 < (s • a + t • b) 0
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases eq_or_lt_of_le hs with rfl | hs'
    · simp only [zero_add] at hst; subst hst; simpa using hb
    · exact add_pos_of_pos_of_nonneg (mul_pos hs' ha) (mul_nonneg ht hb.le)
  exact chow_rashevskii_connected heisFlowFamily hopen hconv.isPreconnected
    (fun z _ ↦ heis_satisfiesLARC z) hx hy

end OptimizationDynamics.Test.Systems.ChowRashevskii
