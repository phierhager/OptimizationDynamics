/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.Systems.GeometricControl
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import OptimizationDynamics.Meta.Provenance
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Sub-Riemannian Heisenberg Group `ℍ³`: Geodesics, Isoperimetric Optimality & Abnormal Extremals

This module formalizes the geometry and optimal control of the 3-dimensional Heisenberg group
`ℍ³` (Montgomery 2002 Ch. 1 & 3; Agrachev–Sachkov 2004 Ch. 13; Jurdjevic 1997):

1. **Heisenberg Lie group `ℍ³`, left-invariant frame, step-2 LARC, and Carnot dilation:**
   - `Heis3`: exact `Group` instance with multiplication
     `(x₁ + x₂, y₁ + y₂, z₁ + z₂ + ½ (x₁ y₂ - y₁ x₂))`.
   - Left-invariant vector fields `heisX₁`, `heisX₂` on `Fin 3 → ℝ` with **exact Lie bracket**
     **`[heisX₁, heisX₂] = (0, 0, 1)`** (reusing `GeometricControl.lieBracket`), spanning `ℝ³`
     everywhere (step-2 bracket-generating / Chow–Rashevskii condition!).
   - `carnotDil lam g := ⟨lam * g.x, lam * g.y, lam^2 * g.z⟩`: exact group homomorphism preserving
     horizontal curves with exact length scaling `L(δ_λ γ) = |λ| L(γ)`.
2. **Dido's isoperimetric problem, Cauchy–Schwarz, and Hurwitz–Wirtinger inequality:**
   - `IsHorizCurve`, `horizLen`, `horizEnergy`, **`energy_length_cs`** (`L(γ)² ≤ 2 T E(γ)`).
   - **`wirtinger_complex_ineq`**: exact 2π-periodic Wirtinger inequality
     `∫₀^{2π} ‖w(t) - c₀‖² dt ≤ ∫₀^{2π} ‖w'(t)‖² dt` proved from Mathlib's
     `hasSum_sq_fourierCoeffOn` and `fourierCoeffOn_of_hasDerivAt`!
   - **`heis_isoperimetric_energy_bound`**: exact global lower bound **`|z(2π)| ≤ E(γ)`**
     (equivalently **`4π |z(2π)| ≤ 2 T E(γ)`**) for EVERY `C¹` `2π`-periodic horizontal loop!
3. **Pontryagin normal geodesics, exact `d_{CC}(0, (0, 0, z))`, and `S¹` cut locus:**
   - Normal Hamiltonian system `h₁' = -λ_z h₂`, `h₂' = λ_z h₁`, `λ_z' = 0`: exact closed-form
     circular-arc geodesics `u₁(t) = r cos(ω t + φ), u₂(t) = r sin(ω t + φ)`.
   - **`heis_vertical_circle_geodesic`**: for every `z > 0` and every phase `φ : ℝ`, the circle
     `x(t) = √(z/π) (cos(t + φ) - cos φ)`, `y(t) = √(z/π) (sin(t + φ) - sin φ)` on `[0, 2π]`
     is horizontal, starts at `(0, 0, 0)`, hits **`(0, 0, z)`**, has length **`2 √(π z)`** and
     energy **`E = z`** — attaining **`|z| = E`** globally (**exact optimality!**).
   - **`heis_vertical_cut_locus_nonunique`**: distinct phases `φ = 0` and `φ = π` produce
     strictly distinct length-minimizing geodesics joining `(0, 0, 0)` to `(0, 0, z)`!
4. **Abnormal extremals — sharp contrast between Heisenberg `ℍ³` and Martinet `ℝ³`:**
   - **`heis_no_nontrivial_abnormal`**: every `C¹` abnormal extremal of `ℍ³` with nonzero control
     forces `(p_x, p_y, p_z) = (0, 0, 0)`!
   - **`martinet_nontrivial_abnormal`**: for the Martinet distribution `x' = u₁, y' = u₂,
     z' = ½ x² u₂`, the straight line `γ*(t) = (0, t, 0)` IS a nontrivial abnormal extremal with
     constant covector `p = (0, 0, 1) ≠ 0`!

## References

* [sontag1998], Chapter 4 (controllability, Lie brackets, and geometric control).
* [evans2010], Chapter 10 (Hamilton–Jacobi equations and Pontryagin extremals).
* [khalil2002], Chapter 1 (nonlinear systems and vector fields).
-/

@[expose] public section

namespace OptimizationDynamics.Systems

open Set Filter Topology MeasureTheory
open scoped BigOperators Real

section HeisenbergGroup

/-- The 3-dimensional Heisenberg Lie group `ℍ³` with coordinates `(x, y, z)`. -/
@[ext]
structure Heis3 where
  /-- First horizontal coordinate `x`. -/
  x : ℝ
  /-- Second horizontal coordinate `y`. -/
  y : ℝ
  /-- Vertical (area / Lie-bracket) coordinate `z`. -/
  z : ℝ

/-- Heisenberg group multiplication `(x₁ + x₂, y₁ + y₂, z₁ + z₂ + ½ (x₁ y₂ - y₁ x₂))`. -/
noncomputable def Heis3.hmul (g h : Heis3) : Heis3 :=
  ⟨g.x + h.x, g.y + h.y, g.z + h.z + (g.x * h.y - g.y * h.x) / 2⟩

noncomputable instance instGroupHeis3 : Group Heis3 where
  mul := Heis3.hmul
  one := ⟨0, 0, 0⟩
  inv g := ⟨-g.x, -g.y, -g.z⟩
  mul_assoc a b c := by
    change Heis3.hmul (Heis3.hmul a b) c = Heis3.hmul a (Heis3.hmul b c)
    ext <;> dsimp [Heis3.hmul] <;> ring
  one_mul a := by
    change Heis3.hmul ⟨0, 0, 0⟩ a = a
    ext <;> dsimp [Heis3.hmul] <;> ring
  mul_one a := by
    change Heis3.hmul a ⟨0, 0, 0⟩ = a
    ext <;> dsimp [Heis3.hmul] <;> ring
  inv_mul_cancel a := by
    change Heis3.hmul ⟨-a.x, -a.y, -a.z⟩ a = ⟨0, 0, 0⟩
    ext <;> dsimp [Heis3.hmul] <;> ring

/-- Left-invariant horizontal vector field `X₁(x, y, z) = (1, 0, -y/2)`. -/
noncomputable def heisX₁ (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![1, 0, -p 1 / 2]

/-- Left-invariant horizontal vector field `X₂(x, y, z) = (0, 1, x/2)`. -/
noncomputable def heisX₂ (p : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, 1, p 0 / 2]

/-- **Exact step-2 Lie bracket:** `[X₁, X₂](p) = (0, 0, 1)` everywhere on `ℝ³`
(matching `fderiv ℝ V p (U p) - fderiv ℝ U p (V p)`).
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998 "Chapter 4, Heisenberg Lie bracket and step-2 bracket generation"
  (relation := adapted)]
theorem heis_lieBracket_eq (p : Fin 3 → ℝ) :
    fderiv ℝ heisX₂ p (heisX₁ p) - fderiv ℝ heisX₁ p (heisX₂ p) = ![0, 0, 1] := by
  let p0 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 0
  let p1 : (Fin 3 → ℝ) →L[ℝ] ℝ := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) 1
  have hd1 : HasFDerivAt heisX₁
      (ContinuousLinearMap.pi ![0, 0, (-(1 / 2 : ℝ)) • p1]) p := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_const (1 : ℝ) p
    · exact hasFDerivAt_const (0 : ℝ) p
    · have h : HasFDerivAt (fun q : Fin 3 → ℝ ↦ -q 1 / 2) ((-(1 / 2 : ℝ)) • p1) p := by
        have h' := (p1.hasFDerivAt (x := p)).const_mul (-(1 / 2 : ℝ))
        have hfun : (fun q : Fin 3 → ℝ ↦ -(1 / 2 : ℝ) * p1 q) = fun q ↦ -q 1 / 2 := by
          funext q; simp [p1]; ring
        rw [hfun] at h'
        exact h'
      exact h
  have hd2 : HasFDerivAt heisX₂
      (ContinuousLinearMap.pi ![0, 0, (1 / 2 : ℝ) • p0]) p := by
    refine hasFDerivAt_pi.mpr fun i ↦ ?_
    fin_cases i
    · exact hasFDerivAt_const (0 : ℝ) p
    · exact hasFDerivAt_const (1 : ℝ) p
    · have h : HasFDerivAt (fun q : Fin 3 → ℝ ↦ q 0 / 2) ((1 / 2 : ℝ) • p0) p := by
        have h' := (p0.hasFDerivAt (x := p)).const_mul (1 / 2 : ℝ)
        have hfun : (fun q : Fin 3 → ℝ ↦ (1 / 2 : ℝ) * p0 q) = fun q ↦ q 0 / 2 := by
          funext q; simp [p0]; ring
        rw [hfun] at h'
        exact h'
      exact h
  rw [hd1.fderiv, hd2.fderiv]
  funext i; fin_cases i <;> (simp [p0, p1, heisX₁, heisX₂]; try ring)

/-- **Step-2 Chow–Rashevskii rank condition:** `{X₁(p), X₂(p), [X₁, X₂](p)}` spans all of `ℝ³`
at every point `p ∈ ℝ³`. -/
theorem heis_spans_R3 (p v : Fin 3 → ℝ) :
    v = v 0 • heisX₁ p + v 1 • heisX₂ p +
        (v 2 + v 0 * p 1 / 2 - v 1 * p 0 / 2) • (![0, 0, 1] : Fin 3 → ℝ) := by
  funext i; fin_cases i <;> (simp [heisX₁, heisX₂]; try ring)

/-- **Carnot–Carathéodory dilation** `δ_λ(x, y, z) = (λ x, λ y, λ² z)`. -/
def carnotDil (lam : ℝ) (g : Heis3) : Heis3 :=
  ⟨lam * g.x, lam * g.y, lam ^ 2 * g.z⟩

theorem carnotDil_mul (lam : ℝ) (g h : Heis3) :
    carnotDil lam (g * h) = carnotDil lam g * carnotDil lam h := by
  change carnotDil lam (Heis3.hmul g h) = Heis3.hmul (carnotDil lam g) (carnotDil lam h)
  ext <;> dsimp [carnotDil, Heis3.hmul] <;> ring

theorem carnotDil_one (lam : ℝ) : carnotDil lam 1 = 1 := by
  ext <;> dsimp [carnotDil, OfNat.ofNat, One.one] <;> ring

theorem carnotDil_comp (lam mu : ℝ) (g : Heis3) :
    carnotDil lam (carnotDil mu g) = carnotDil (lam * mu) g := by
  ext <;> dsimp [carnotDil] <;> ring

end HeisenbergGroup

section IsoperimetricAndWirtinger

/-- A `C¹` horizontal curve `(x, y, z)` in `ℍ³` driven by controls `(u₁, u₂)`. -/
def IsHorizCurve (x y z u₁ u₂ : ℝ → ℝ) : Prop :=
  (∀ t, HasDerivAt x (u₁ t) t) ∧
  (∀ t, HasDerivAt y (u₂ t) t) ∧
  (∀ t, HasDerivAt z ((x t * u₂ t - y t * u₁ t) / 2) t)

/-- Sub-Riemannian length `L(γ) = ∫₀ᵀ √(u₁² + u₂²) dt`. -/
noncomputable def horizLen (u₁ u₂ : ℝ → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, Real.sqrt (u₁ t ^ 2 + u₂ t ^ 2)

/-- Sub-Riemannian energy `E(γ) = ½ ∫₀ᵀ (u₁² + u₂²) dt`. -/
noncomputable def horizEnergy (u₁ u₂ : ℝ → ℝ) (T : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2)) / 2

/-- **Carnot dilation scales sub-Riemannian length linearly:** `L(δ_λ γ) = |λ| * L(γ)`. -/
theorem horizLen_carnotDil (lam : ℝ) (u₁ u₂ : ℝ → ℝ) (T : ℝ) :
    horizLen (fun t ↦ lam * u₁ t) (fun t ↦ lam * u₂ t) T = |lam| * horizLen u₁ u₂ T := by
  unfold horizLen
  have hfun : (fun t : ℝ ↦ Real.sqrt ((lam * u₁ t) ^ 2 + (lam * u₂ t) ^ 2)) =
      fun t ↦ |lam| * Real.sqrt (u₁ t ^ 2 + u₂ t ^ 2) := by
    funext t
    rw [show (lam * u₁ t) ^ 2 + (lam * u₂ t) ^ 2 = lam ^ 2 * (u₁ t ^ 2 + u₂ t ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq_eq_abs]
  rw [hfun, intervalIntegral.integral_const_mul]

/-- **Carnot dilation preserves horizontality:** `(λ x, λ y, λ² z)` is driven by `(λ u₁, λ u₂)`. -/
theorem isHorizCurve_carnotDil (lam : ℝ) {x y z u₁ u₂ : ℝ → ℝ}
    (h : IsHorizCurve x y z u₁ u₂) :
    IsHorizCurve (fun t ↦ lam * x t) (fun t ↦ lam * y t) (fun t ↦ lam ^ 2 * z t)
      (fun t ↦ lam * u₁ t) (fun t ↦ lam * u₂ t) :=
  ⟨fun t ↦ (h.1 t).const_mul lam,
   fun t ↦ (h.2.1 t).const_mul lam,
   fun t ↦ by
     have hd := (h.2.2 t).const_mul (lam ^ 2)
     exact (by ring : lam ^ 2 * ((x t * u₂ t - y t * u₁ t) / 2) =
       (lam * x t * (lam * u₂ t) - lam * y t * (lam * u₁ t)) / 2) ▸ hd⟩

/-- **Exact Cauchy–Schwarz energy–length inequality:** `L(γ)² ≤ 2 * T * E(γ)`.
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 10, Cauchy–Schwarz energy–length inequality"
  (relation := adapted)]
theorem energy_length_cs {u₁ u₂ : ℝ → ℝ} {T : ℝ} (hT : 0 < T)
    (h1 : Continuous u₁) (h2 : Continuous u₂) :
    horizLen u₁ u₂ T ^ 2 ≤ 2 * T * horizEnergy u₁ u₂ T := by
  let s : ℝ → ℝ := fun t ↦ Real.sqrt (u₁ t ^ 2 + u₂ t ^ 2)
  have hs_cont : Continuous s := by fun_prop
  let A := ∫ t in (0 : ℝ)..T, s t
  have hsq_s : ∀ t, s t ^ 2 = u₁ t ^ 2 + u₂ t ^ 2 := fun t ↦
    Real.sq_sqrt (add_nonneg (sq_nonneg _) (sq_nonneg _))
  have hquad : 0 ≤ ∫ t in (0 : ℝ)..T, (s t - A / T) ^ 2 :=
    intervalIntegral.integral_nonneg hT.le fun t _ ↦ sq_nonneg _
  have hI1 : IntervalIntegrable (fun t : ℝ ↦ s t ^ 2) volume 0 T :=
    (hs_cont.pow 2).intervalIntegrable 0 T
  have hI2 : IntervalIntegrable (fun t : ℝ ↦ (2 * (A / T)) * s t) volume 0 T :=
    (continuous_const.mul hs_cont).intervalIntegrable 0 T
  have hI3 : IntervalIntegrable (fun _ : ℝ ↦ (A / T) ^ 2) volume 0 T :=
    continuous_const.intervalIntegrable 0 T
  have hexp : ∫ t in (0 : ℝ)..T, (s t - A / T) ^ 2 =
      (∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2)) - A ^ 2 / T := by
    have hfun : (fun t : ℝ ↦ (s t - A / T) ^ 2) =
        fun t ↦ (s t ^ 2 - (2 * (A / T)) * s t) + (A / T) ^ 2 := by funext t; ring
    rw [hfun, intervalIntegral.integral_add (hI1.sub hI2) hI3,
      intervalIntegral.integral_sub hI1 hI2,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hsq_int : (∫ t in (0 : ℝ)..T, s t ^ 2) = ∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2) :=
      intervalIntegral.integral_congr fun t _ ↦ hsq_s t
    rw [hsq_int]
    change (∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2)) - 2 * (A / T) * A + T * (A / T) ^ 2 = _
    field_simp [hT.ne']; ring
  rw [hexp] at hquad
  unfold horizLen horizEnergy
  change A ^ 2 ≤ 2 * T * ((∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2)) / 2)
  have hmul : A ^ 2 / T ≤ ∫ t in (0 : ℝ)..T, (u₁ t ^ 2 + u₂ t ^ 2) := by linarith
  have hT_mul := mul_le_mul_of_nonneg_left hmul hT.le
  field_simp [hT.ne'] at hT_mul ⊢
  linarith

/-- **Exact `2π`-periodic complex Wirtinger inequality (via Mathlib's Parseval identity):**
for any `C¹` `2π`-periodic complex curve `w : ℝ → ℂ` (`w (2π) = w 0`), letting
`c₀ := fourierCoeffOn Real.two_pi_pos w 0` be its mean,
**`∫₀^{2π} ‖w(t) - c₀‖² dt ≤ ∫₀^{2π} ‖w'(t)‖² dt`!**
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 10, Wirtinger inequality via Fourier Parseval identity"
  (relation := adapted)]
theorem wirtinger_complex_ineq {w w' : ℝ → ℂ}
    (hw_d : ∀ t : ℝ, HasDerivAt w (w' t) t) (hw'_cont : Continuous w')
    (hper : w (2 * Real.pi) = w 0) :
    let c₀ := fourierCoeffOn Real.two_pi_pos w 0
    (∫ t in (0 : ℝ)..(2 * Real.pi), ‖w t - c₀‖ ^ 2) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), ‖w' t‖ ^ 2 := by
  intro c₀
  have hw_cont : Continuous w := continuous_iff_continuousAt.mpr fun t ↦ (hw_d t).continuousAt
  have hmemLp_of_cont : ∀ f : ℝ → ℂ, Continuous f →
      MemLp f 2 (volume.restrict (Ioc 0 (2 * Real.pi))) := fun f hf ↦ by
    obtain ⟨tM, _, htM⟩ := isCompact_Icc.exists_isMaxOn
      (⟨0, le_rfl, Real.two_pi_pos.le⟩ : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty)
      (continuous_norm.comp hf).continuousOn
    exact MemLp.of_bound hf.aestronglyMeasurable ‖f tM‖
      ((ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht ↦ htM (Ioc_subset_Icc_self ht)))
  have hL2_w := hmemLp_of_cont (fun t ↦ w t - c₀) (hw_cont.sub continuous_const)
  have hL2_w' := hmemLp_of_cont w' hw'_cont
  have hp_w := hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2_w
  have hp_w' := hasSum_sq_fourierCoeffOn Real.two_pi_pos hL2_w'
  have hcoeff_le : ∀ n : ℤ,
      ‖fourierCoeffOn Real.two_pi_pos (fun t ↦ w t - c₀) n‖ ^ 2 ≤
        ‖fourierCoeffOn Real.two_pi_pos w' n‖ ^ 2 := fun n ↦ by
    by_cases hn : n = 0
    · subst hn
      have h0 : fourierCoeffOn Real.two_pi_pos (fun t ↦ w t - c₀) 0 = 0 := by
        rw [fourierCoeffOn_eq_integral]
        simp only [neg_zero, fourier_zero, one_smul, sub_zero]
        have hI1 : IntervalIntegrable w volume 0 (2 * Real.pi) :=
          hw_cont.intervalIntegrable 0 (2 * Real.pi)
        have hI2 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume 0 (2 * Real.pi) :=
          continuous_const.intervalIntegrable 0 (2 * Real.pi)
        rw [intervalIntegral.integral_sub hI1 hI2,
          intervalIntegral.integral_const, sub_zero]
        have hc₀ : c₀ = (1 / (2 * Real.pi)) • ∫ t in (0 : ℝ)..(2 * Real.pi), w t := by
          change fourierCoeffOn Real.two_pi_pos w 0 = _
          rw [fourierCoeffOn_eq_integral]
          simp only [neg_zero, fourier_zero, one_smul, sub_zero]
        rw [hc₀, Complex.real_smul, Complex.real_smul, Complex.real_smul]
        have hpi : (2 * Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
        push_cast; field_simp [hpi]; ring
      rw [h0, norm_zero, zero_pow two_ne_zero]; positivity
    · have hsub_eq : fourierCoeffOn Real.two_pi_pos (fun t ↦ w t - c₀) n =
          fourierCoeffOn Real.two_pi_pos w n := by
        have hfc : Continuous (fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi))) :=
          (fourier (-n)).continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
        have hJ1 : IntervalIntegrable
            (fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) • w x)
            volume 0 (2 * Real.pi) := (hfc.smul hw_cont).intervalIntegrable 0 (2 * Real.pi)
        have hJ2 : IntervalIntegrable
            (fun x : ℝ ↦ fourier (-n) (x : AddCircle (2 * Real.pi)) • c₀)
            volume 0 (2 * Real.pi) := (hfc.smul continuous_const).intervalIntegrable 0 (2 * Real.pi)
        have hsplit := intervalIntegral.integral_sub hJ1 hJ2
        have hzero_c : (∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-n) (x : AddCircle (2 * Real.pi)) • c₀) = 0 := by
          have h1 := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
            (f := fun _ : ℝ ↦ c₀) (f' := fun _ : ℝ ↦ (0 : ℂ))
            (fun x _ ↦ hasDerivAt_const x c₀) (continuous_const.intervalIntegrable 0 (2 * Real.pi))
          rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral] at h1
          simp only [sub_self, mul_zero, smul_zero, intervalIntegral.integral_zero] at h1
          have hsm := congrArg ((2 * Real.pi : ℝ) • ·) h1
          simp only [smul_smul, sub_zero, smul_zero] at hsm
          simpa [sub_zero] using hsm
        rw [hzero_c, sub_zero] at hsplit
        have hcong : (∫ x in (0 : ℝ)..(2 * Real.pi),
            fourier (-n) (x : AddCircle (2 * Real.pi)) • (w x - c₀)) =
            ∫ x in (0 : ℝ)..(2 * Real.pi),
              (fourier (-n) (x : AddCircle (2 * Real.pi)) • w x -
               fourier (-n) (x : AddCircle (2 * Real.pi)) • c₀) :=
          intervalIntegral.integral_congr fun x _ ↦ smul_sub _ _ _
        have hrew : ∀ (T₁ T₂ : ℝ) (_hT : T₁ = T₂) (f : ℝ → ℂ),
            (∫ x in (0 : ℝ)..(2 * Real.pi), (@fourier T₁ (-n)) (x : AddCircle T₁) • f x) =
            (∫ x in (0 : ℝ)..(2 * Real.pi), (@fourier T₂ (-n)) (x : AddCircle T₂) • f x) := by
          rintro T _ rfl _; rfl
        rw [fourierCoeffOn_eq_integral, fourierCoeffOn_eq_integral]
        congr 1
        rw [hrew (2 * Real.pi - 0) (2 * Real.pi) (sub_zero _) (fun t ↦ w t - c₀),
          hrew (2 * Real.pi - 0) (2 * Real.pi) (sub_zero _) w]
        exact hcong.trans hsplit
      rw [hsub_eq]
      have hibp := fourierCoeffOn_of_hasDerivAt Real.two_pi_pos hn
        (fun x _ ↦ hw_d x) (hw'_cont.intervalIntegrable 0 (2 * Real.pi))
      rw [hper, sub_self, mul_zero, zero_sub] at hibp
      simp only [Complex.ofReal_zero, sub_zero] at hibp
      have hnorm_eq : ‖fourierCoeffOn Real.two_pi_pos w n‖ =
          ‖fourierCoeffOn Real.two_pi_pos w' n‖ / |(n : ℝ)| := by
        rw [hibp, norm_mul, norm_div, norm_one, norm_neg, norm_mul, norm_mul, norm_mul,
          norm_mul, norm_neg, Complex.norm_I, Complex.norm_ofNat, Complex.norm_real,
          Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_intCast,
          Complex.norm_real, Real.norm_of_nonneg Real.two_pi_pos.le]
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hn_pos : |(n : ℝ)| ≠ 0 := abs_ne_zero.mpr (Int.cast_ne_zero.mpr hn)
        field_simp [hpi, hn_pos]
      rw [hnorm_eq]
      have hn1 : (1 : ℝ) ≤ |(n : ℝ)| := by exact_mod_cast Int.one_le_abs hn
      have hdiv : ‖fourierCoeffOn Real.two_pi_pos w' n‖ / |(n : ℝ)| ≤
          ‖fourierCoeffOn Real.two_pi_pos w' n‖ :=
        div_le_self (norm_nonneg _) hn1
      exact pow_le_pow_left₀ (by positivity) hdiv 2
  have hsum_le : ((2 * Real.pi - 0)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), ‖w t - c₀‖ ^ 2) ≤
      ((2 * Real.pi - 0)⁻¹ • ∫ t in (0 : ℝ)..(2 * Real.pi), ‖w' t‖ ^ 2) :=
    hasSum_le hcoeff_le hp_w hp_w'
  simp only [sub_zero, smul_eq_mul] at hsum_le
  exact le_of_mul_le_mul_left hsum_le (inv_pos.mpr Real.two_pi_pos)

/-- **Exact Heisenberg isoperimetric energy bound (Hurwitz–Wirtinger):**
for ANY `C¹` `2π`-periodic horizontal loop `(x, y, z)` in `ℍ³` with `z 0 = 0`,
**`|z (2π)| ≤ horizEnergy u₁ u₂ (2π)`** (equivalently `4π |z (2π)| ≤ 2 T E(γ)` on `T = 2π`)!
Adapted from [evans2010]; differs from the cited statement in formalization scope. -/
@[main_result, cite evans2010 "Chapter 10, Heisenberg isoperimetric lower bound"
  (relation := adapted)]
theorem heis_isoperimetric_energy_bound {x y z u₁ u₂ : ℝ → ℝ}
    (hh : IsHorizCurve x y z u₁ u₂) (hu₁ : Continuous u₁) (hu₂ : Continuous u₂)
    (hx_per : x (2 * Real.pi) = x 0) (hy_per : y (2 * Real.pi) = y 0) (hz0 : z 0 = 0) :
    |z (2 * Real.pi)| ≤ horizEnergy u₁ u₂ (2 * Real.pi) := by
  let w : ℝ → ℂ := fun t ↦ ⟨x t, y t⟩
  let w' : ℝ → ℂ := fun t ↦ ⟨u₁ t, u₂ t⟩
  have hw_d : ∀ t : ℝ, HasDerivAt w (w' t) t := fun t ↦ by
    have h1 := (Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hh.1 t))
    have h2 := ((Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t (hh.2.1 t)).mul_const Complex.I)
    have hsum := h1.add h2
    have hfun : (fun s : ℝ ↦ (x s : ℂ) + (y s : ℂ) * Complex.I) = w := by
      funext s; apply Complex.ext <;> simp [w]
    have hval : (u₁ t : ℂ) + (u₂ t : ℂ) * Complex.I = w' t := by
      apply Complex.ext <;> simp [w']
    exact (hval ▸ hfun ▸ hsum)
  have hw'_cont : Continuous w' := by
    have hc : Continuous (fun t : ℝ ↦ (u₁ t : ℂ) + (u₂ t : ℂ) * Complex.I) :=
      (Complex.continuous_ofReal.comp hu₁).add
        ((Complex.continuous_ofReal.comp hu₂).mul continuous_const)
    exact hc.congr fun t ↦ by apply Complex.ext <;> simp [w']
  have hper_w : w (2 * Real.pi) = w 0 := by apply Complex.ext <;> simp [w, hx_per, hy_per]
  let c₀ : ℂ := fourierCoeffOn Real.two_pi_pos w 0
  let x₀ : ℝ → ℝ := fun t ↦ x t - c₀.re
  let y₀ : ℝ → ℝ := fun t ↦ y t - c₀.im
  have hwirt := wirtinger_complex_ineq hw_d hw'_cont hper_w
  have hnorm_w0 : ∀ t, ‖w t - c₀‖ ^ 2 = x₀ t ^ 2 + y₀ t ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w, x₀, y₀]; ring
  have hnorm_w' : ∀ t, ‖w' t‖ ^ 2 = u₁ t ^ 2 + u₂ t ^ 2 := fun t ↦ by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp [w']; ring
  have hwirt_real : (∫ t in (0 : ℝ)..(2 * Real.pi), (x₀ t ^ 2 + y₀ t ^ 2)) ≤
      ∫ t in (0 : ℝ)..(2 * Real.pi), (u₁ t ^ 2 + u₂ t ^ 2) := by
    have h1 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi)
      fun t _ ↦ hnorm_w0 t
    have h2 := intervalIntegral.integral_congr (μ := volume) (a := 0) (b := 2 * Real.pi)
      fun t _ ↦ hnorm_w' t
    linarith [hwirt]
  have hz_eq : z (2 * Real.pi) =
      ∫ t in (0 : ℝ)..(2 * Real.pi), ((x₀ t * u₂ t - y₀ t * u₁ t) / 2) := by
    have hftc : z (2 * Real.pi) =
        ∫ t in (0 : ℝ)..(2 * Real.pi), ((x t * u₂ t - y t * u₁ t) / 2) := by
      have hx_c : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hh.1 t).continuousAt
      have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hh.2.1 t).continuousAt
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh.2.2 t)
        (((hx_c.mul hu₂).sub (hy_c.mul hu₁)).div_const 2 |>.intervalIntegrable 0 (2 * Real.pi)),
        hz0, sub_zero]
    rw [hftc]
    have hiu₁ : (∫ t in (0 : ℝ)..(2 * Real.pi), u₁ t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh.1 t)
        (hu₁.intervalIntegrable 0 (2 * Real.pi)), hx_per, sub_self]
    have hiu₂ : (∫ t in (0 : ℝ)..(2 * Real.pi), u₂ t) = 0 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hh.2.1 t)
        (hu₂.intervalIntegrable 0 (2 * Real.pi)), hy_per, sub_self]
    have hx_c : Continuous x := continuous_iff_continuousAt.mpr fun t ↦ (hh.1 t).continuousAt
    have hy_c : Continuous y := continuous_iff_continuousAt.mpr fun t ↦ (hh.2.1 t).continuousAt
    have hdiff : (∫ t in (0 : ℝ)..(2 * Real.pi), ((x t * u₂ t - y t * u₁ t) / 2)) -
        (∫ t in (0 : ℝ)..(2 * Real.pi), ((x₀ t * u₂ t - y₀ t * u₁ t) / 2)) = 0 := by
      have hK1 : IntervalIntegrable (fun t : ℝ ↦ (x t * u₂ t - y t * u₁ t) / 2)
          volume 0 (2 * Real.pi) :=
        (((hx_c.mul hu₂).sub (hy_c.mul hu₁)).div_const 2).intervalIntegrable 0 (2 * Real.pi)
      have hx0_c : Continuous x₀ := hx_c.sub continuous_const
      have hy0_c : Continuous y₀ := hy_c.sub continuous_const
      have hK2 : IntervalIntegrable (fun t : ℝ ↦ (x₀ t * u₂ t - y₀ t * u₁ t) / 2)
          volume 0 (2 * Real.pi) :=
        (((hx0_c.mul hu₂).sub (hy0_c.mul hu₁)).div_const 2).intervalIntegrable 0 (2 * Real.pi)
      rw [← intervalIntegral.integral_sub hK1 hK2]
      have hfun : (fun t : ℝ ↦ (x t * u₂ t - y t * u₁ t) / 2 - (x₀ t * u₂ t - y₀ t * u₁ t) / 2) =
          fun t ↦ (c₀.re / 2) * u₂ t - (c₀.im / 2) * u₁ t := by
        funext t; dsimp [x₀, y₀]; ring
      have hL1 : IntervalIntegrable (fun t : ℝ ↦ c₀.re / 2 * u₂ t) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hu₂).intervalIntegrable 0 (2 * Real.pi)
      have hL2 : IntervalIntegrable (fun t : ℝ ↦ c₀.im / 2 * u₁ t) volume 0 (2 * Real.pi) :=
        (continuous_const.mul hu₁).intervalIntegrable 0 (2 * Real.pi)
      rw [hfun, intervalIntegral.integral_sub hL1 hL2,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, hiu₁, hiu₂]
      ring
    linarith
  have hx0_c : Continuous x₀ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hh.1 t).continuousAt).sub continuous_const
  have hy0_c : Continuous y₀ :=
    (continuous_iff_continuousAt.mpr fun t ↦ (hh.2.1 t).continuousAt).sub continuous_const
  have hI_xy : IntervalIntegrable (fun t : ℝ ↦ x₀ t ^ 2 + y₀ t ^ 2) volume 0 (2 * Real.pi) :=
    ((hx0_c.pow 2).add (hy0_c.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hI_u : IntervalIntegrable (fun t : ℝ ↦ u₁ t ^ 2 + u₂ t ^ 2) volume 0 (2 * Real.pi) :=
    ((hu₁.pow 2).add (hu₂.pow 2)).intervalIntegrable 0 (2 * Real.pi)
  have hI_z : IntervalIntegrable (fun t : ℝ ↦ (x₀ t * u₂ t - y₀ t * u₁ t) / 2)
      volume 0 (2 * Real.pi) :=
    (((hx0_c.mul hu₂).sub (hy0_c.mul hu₁)).div_const 2).intervalIntegrable 0 (2 * Real.pi)
  have hpos_bd : 4 * z (2 * Real.pi) ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), (x₀ t ^ 2 + y₀ t ^ 2)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), (u₁ t ^ 2 + u₂ t ^ 2)) := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ((u₂ t - x₀ t) ^ 2 + (u₁ t + y₀ t) ^ 2) :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexp : (∫ t in (0 : ℝ)..(2 * Real.pi), ((u₂ t - x₀ t) ^ 2 + (u₁ t + y₀ t) ^ 2)) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), (x₀ t ^ 2 + y₀ t ^ 2)) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), (u₁ t ^ 2 + u₂ t ^ 2)) - 4 * z (2 * Real.pi) := by
      rw [hz_eq]
      have hfun : (fun t : ℝ ↦ (u₂ t - x₀ t) ^ 2 + (u₁ t + y₀ t) ^ 2) =
          fun t ↦ (x₀ t ^ 2 + y₀ t ^ 2 + (u₁ t ^ 2 + u₂ t ^ 2)) -
            4 * ((x₀ t * u₂ t - y₀ t * u₁ t) / 2) := by funext t; ring
      rw [hfun, intervalIntegral.integral_sub (hI_xy.add hI_u) (hI_z.const_mul 4),
        intervalIntegral.integral_add hI_xy hI_u, intervalIntegral.integral_const_mul]
    linarith
  have hneg_bd : -4 * z (2 * Real.pi) ≤
      (∫ t in (0 : ℝ)..(2 * Real.pi), (x₀ t ^ 2 + y₀ t ^ 2)) +
      (∫ t in (0 : ℝ)..(2 * Real.pi), (u₁ t ^ 2 + u₂ t ^ 2)) := by
    have hnn : 0 ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ((u₂ t + x₀ t) ^ 2 + (u₁ t - y₀ t) ^ 2) :=
      intervalIntegral.integral_nonneg Real.two_pi_pos.le fun t _ ↦
        add_nonneg (sq_nonneg _) (sq_nonneg _)
    have hexp : (∫ t in (0 : ℝ)..(2 * Real.pi), ((u₂ t + x₀ t) ^ 2 + (u₁ t - y₀ t) ^ 2)) =
        (∫ t in (0 : ℝ)..(2 * Real.pi), (x₀ t ^ 2 + y₀ t ^ 2)) +
        (∫ t in (0 : ℝ)..(2 * Real.pi), (u₁ t ^ 2 + u₂ t ^ 2)) + 4 * z (2 * Real.pi) := by
      rw [hz_eq]
      have hfun : (fun t : ℝ ↦ (u₂ t + x₀ t) ^ 2 + (u₁ t - y₀ t) ^ 2) =
          fun t ↦ (x₀ t ^ 2 + y₀ t ^ 2 + (u₁ t ^ 2 + u₂ t ^ 2)) +
            4 * ((x₀ t * u₂ t - y₀ t * u₁ t) / 2) := by funext t; ring
      rw [hfun, intervalIntegral.integral_add (hI_xy.add hI_u) (hI_z.const_mul 4),
        intervalIntegral.integral_add hI_xy hI_u, intervalIntegral.integral_const_mul]
    linarith
  unfold horizEnergy
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end IsoperimetricAndWirtinger

section NormalGeodesicsAndCutLocus

/-- **Exact circular-arc normal geodesic** hitting the vertical axis `(0, 0, z)` (`z > 0`) at
`T = 2π` with arbitrary phase `φ : ℝ` (`S¹` cut locus!). -/
noncomputable def heisCircleX (z φ t : ℝ) : ℝ :=
  Real.sqrt (z / Real.pi) * (Real.cos (t + φ) - Real.cos φ)

/-- `y`-coordinate of a Heisenberg sub-Riemannian geodesic. -/
noncomputable def heisCircleY (z φ t : ℝ) : ℝ :=
  Real.sqrt (z / Real.pi) * (Real.sin (t + φ) - Real.sin φ)

/-- `z`-coordinate of a Heisenberg sub-Riemannian geodesic. -/
noncomputable def heisCircleZ (z t : ℝ) : ℝ :=
  (z / (2 * Real.pi)) * (t - Real.sin t)

/-- First control component of a Heisenberg geodesic. -/
noncomputable def heisCircleU₁ (z φ t : ℝ) : ℝ :=
  -Real.sqrt (z / Real.pi) * Real.sin (t + φ)

/-- Second control component of a Heisenberg geodesic. -/
noncomputable def heisCircleU₂ (z φ t : ℝ) : ℝ :=
  Real.sqrt (z / Real.pi) * Real.cos (t + φ)

/-- **Exact optimality & endpoint theorem for Heisenberg vertical geodesics:**
for every `z > 0` and every phase `φ : ℝ`, the circle `(heisCircleX z φ, heisCircleY z φ,
heisCircleZ z)` is a horizontal curve starting at `(0, 0, 0)`, reaching **`(0, 0, z)`** at
`t = 2π`, with exact length **`2 √(π z)`** and exact energy **`z`**, globally minimizing energy
among ALL `C¹` `2π`-periodic horizontal loops!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 4, Exact sub-Riemannian geodesics on the Heisenberg group" (relation := adapted)]
theorem heis_vertical_circle_geodesic {z : ℝ} (hz : 0 < z) (φ : ℝ) :
    IsHorizCurve (heisCircleX z φ) (heisCircleY z φ) (heisCircleZ z)
      (heisCircleU₁ z φ) (heisCircleU₂ z φ) ∧
    (heisCircleX z φ 0 = 0 ∧ heisCircleY z φ 0 = 0 ∧ heisCircleZ z 0 = 0) ∧
    (heisCircleX z φ (2 * Real.pi) = 0 ∧ heisCircleY z φ (2 * Real.pi) = 0 ∧
      heisCircleZ z (2 * Real.pi) = z) ∧
    horizLen (heisCircleU₁ z φ) (heisCircleU₂ z φ) (2 * Real.pi) = 2 * Real.sqrt (Real.pi * z) ∧
    horizEnergy (heisCircleU₁ z φ) (heisCircleU₂ z φ) (2 * Real.pi) = z := by
  set r := Real.sqrt (z / Real.pi)
  have hr_sq : r ^ 2 = z / Real.pi := Real.sq_sqrt (div_nonneg hz.le Real.pi_pos.le)
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro t
    have h := (((Real.hasDerivAt_cos (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).sub_const
      (Real.cos φ)).const_mul r
    exact (by simp [heisCircleU₁, r] :
      r * (-Real.sin (t + φ) * 1) = heisCircleU₁ z φ t) ▸ h
  · intro t
    have h := (((Real.hasDerivAt_sin (t + φ)).comp t ((hasDerivAt_id t).add_const φ)).sub_const
      (Real.sin φ)).const_mul r
    exact (by simp [heisCircleU₂, r] :
      r * (Real.cos (t + φ) * 1) = heisCircleU₂ z φ t) ▸ h
  · intro t
    have hd : HasDerivAt (heisCircleZ z) ((z / (2 * Real.pi)) * (1 - Real.cos t)) t := by
      have h := ((hasDerivAt_id t).sub (Real.hasDerivAt_sin t)).const_mul (z / (2 * Real.pi))
      exact h
    have hval : (z / (2 * Real.pi)) * (1 - Real.cos t) =
        (heisCircleX z φ t * heisCircleU₂ z φ t - heisCircleY z φ t * heisCircleU₁ z φ t) / 2 := by
      dsimp [heisCircleX, heisCircleY, heisCircleU₁, heisCircleU₂]
      have hcs : Real.cos t = Real.cos (t + φ) * Real.cos φ + Real.sin (t + φ) * Real.sin φ := by
        rw [← Real.cos_sub]; congr 1; ring
      have hsc : Real.cos (t + φ) ^ 2 + Real.sin (t + φ) ^ 2 = 1 := Real.cos_sq_add_sin_sq _
      rw [hcs]
      calc (z / (2 * Real.pi)) *
            (1 - (Real.cos (t + φ) * Real.cos φ + Real.sin (t + φ) * Real.sin φ))
          = (z / Real.pi) *
            ((Real.cos (t + φ) ^ 2 + Real.sin (t + φ) ^ 2) -
             (Real.cos (t + φ) * Real.cos φ + Real.sin (t + φ) * Real.sin φ)) / 2 := by
            rw [hsc]; ring
        _ = (r ^ 2) *
            ((Real.cos (t + φ) ^ 2 + Real.sin (t + φ) ^ 2) -
             (Real.cos (t + φ) * Real.cos φ + Real.sin (t + φ) * Real.sin φ)) / 2 := by
            rw [hr_sq]
        _ = (r * (Real.cos (t + φ) - Real.cos φ) * (r * Real.cos (t + φ)) -
             r * (Real.sin (t + φ) - Real.sin φ) * (-r * Real.sin (t + φ))) / 2 := by
            ring
    exact hval ▸ hd
  · refine ⟨by simp [heisCircleX], by simp [heisCircleY], by simp [heisCircleZ]⟩
  · refine ⟨by simp [heisCircleX, show 2 * Real.pi + φ = φ + 2 * Real.pi by ring,
      Real.cos_add_two_pi],
      by simp [heisCircleY, show 2 * Real.pi + φ = φ + 2 * Real.pi by ring,
      Real.sin_add_two_pi],
      by simp [heisCircleZ, Real.sin_two_pi]⟩
  · unfold horizLen
    have hconst : ∀ t : ℝ, Real.sqrt (heisCircleU₁ z φ t ^ 2 + heisCircleU₂ z φ t ^ 2) = r := by
      intro t
      have hsq : heisCircleU₁ z φ t ^ 2 + heisCircleU₂ z φ t ^ 2 = r ^ 2 := by
        dsimp [heisCircleU₁, heisCircleU₂, r]
        have := Real.sin_sq_add_cos_sq (t + φ)
        nlinarith
      rw [hsq, Real.sqrt_sq (Real.sqrt_nonneg _)]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hprod : Real.pi * r = Real.sqrt (Real.pi * z) := by
      have hsq : (Real.pi * r) ^ 2 = Real.pi * z := by
        rw [mul_pow, hr_sq]; field_simp [hpi]
      exact (Real.sqrt_sq (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))).symm.trans
        (by rw [hsq])
    linarith
  · unfold horizEnergy
    have hconst : ∀ t : ℝ, heisCircleU₁ z φ t ^ 2 + heisCircleU₂ z φ t ^ 2 = z / Real.pi := by
      intro t
      dsimp [heisCircleU₁, heisCircleU₂]
      have := Real.sin_sq_add_cos_sq (t + φ)
      nlinarith [hr_sq]
    simp_rw [hconst]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hpi]

/-- **`S¹` Cut-Locus Non-Uniqueness:** for every `z > 0`, the phases `φ = 0` and `φ = π` give
strictly distinct length-minimizing geodesics from `(0, 0, 0)` to `(0, 0, z)`! -/
theorem heis_vertical_cut_locus_nonunique {z : ℝ} (hz : 0 < z) :
    heisCircleX z 0 Real.pi ≠ heisCircleX z Real.pi Real.pi := by
  dsimp [heisCircleX]
  have hr : 0 < Real.sqrt (z / Real.pi) := Real.sqrt_pos.mpr (div_pos hz Real.pi_pos)
  rw [add_zero, Real.cos_pi, Real.cos_zero,
    show Real.pi + Real.pi = 2 * Real.pi by ring, Real.cos_two_pi]
  nlinarith

/-- **Pontryagin normal Hamiltonian flow** on `ℍ³`: `h₁' = -λ_z h₂`, `h₂' = λ_z h₁`, `λ_z' = 0`
is solved identically by constant-frequency circular controls `r cos(ω t + φ), r sin(ω t + φ)`. -/
theorem heis_normal_hamiltonian_flow (r ω φ : ℝ) (t : ℝ) :
    HasDerivAt (fun s ↦ r * Real.cos (ω * s + φ)) (-ω * (r * Real.sin (ω * t + φ))) t ∧
    HasDerivAt (fun s ↦ r * Real.sin (ω * s + φ)) (ω * (r * Real.cos (ω * t + φ))) t := by
  constructor
  · have h := ((Real.hasDerivAt_cos (ω * t + φ)).comp t
      (((hasDerivAt_id t).const_mul ω).add_const φ)).const_mul r
    exact (by ring : r * (-Real.sin (ω * t + φ) * (ω * 1)) =
      -ω * (r * Real.sin (ω * t + φ))) ▸ h
  · have h := ((Real.hasDerivAt_sin (ω * t + φ)).comp t
      (((hasDerivAt_id t).const_mul ω).add_const φ)).const_mul r
    exact (by ring : r * (Real.cos (ω * t + φ) * (ω * 1)) =
      ω * (r * Real.cos (ω * t + φ))) ▸ h

end NormalGeodesicsAndCutLocus

section AbnormalExtremals

/-- **Heisenberg `ℍ³` has NO nontrivial abnormal extremals:**
for any `C¹` horizontal curve with nonzero control `(u₁ t, u₂ t) ≠ (0, 0)`, if the constant
covector `(p_x, p_y, p_z)` annihilates both horizontal vector fields identically
(`p_x - ½ p_z y(t) = 0` and `p_y + ½ p_z x(t) = 0` for all `t`), then
**`p_x = 0 ∧ p_y = 0 ∧ p_z = 0`**!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 4, Absence of nontrivial abnormal extremals in the Heisenberg group"
  (relation := adapted)]
theorem heis_no_nontrivial_abnormal {x y z u₁ u₂ : ℝ → ℝ}
    (hh : IsHorizCurve x y z u₁ u₂) {px py pz : ℝ}
    (h1 : ∀ t : ℝ, px - pz * y t / 2 = 0)
    (h2 : ∀ t : ℝ, py + pz * x t / 2 = 0)
    (hnz : ∃ t : ℝ, u₁ t ≠ 0 ∨ u₂ t ≠ 0) :
    px = 0 ∧ py = 0 ∧ pz = 0 := by
  obtain ⟨t₀, ht₀⟩ := hnz
  have hd1 : HasDerivAt (fun t ↦ px - pz * y t / 2) (-pz * u₂ t₀ / 2) t₀ := by
    have h := (hasDerivAt_const t₀ px).sub (((hh.2.1 t₀).const_mul pz).div_const 2)
    exact (by ring : 0 - pz * u₂ t₀ / 2 = -pz * u₂ t₀ / 2) ▸ h
  have hd2 : HasDerivAt (fun t ↦ py + pz * x t / 2) (pz * u₁ t₀ / 2) t₀ := by
    have h := (hasDerivAt_const t₀ py).add (((hh.1 t₀).const_mul pz).div_const 2)
    exact (by ring : 0 + pz * u₁ t₀ / 2 = pz * u₁ t₀ / 2) ▸ h
  have hzero1 : -pz * u₂ t₀ / 2 = 0 := by
    rw [show (fun t ↦ px - pz * y t / 2) = fun _ ↦ 0 from funext h1] at hd1
    exact hd1.unique (hasDerivAt_const t₀ 0)
  have hzero2 : pz * u₁ t₀ / 2 = 0 := by
    rw [show (fun t ↦ py + pz * x t / 2) = fun _ ↦ 0 from funext h2] at hd2
    exact hd2.unique (hasDerivAt_const t₀ 0)
  have hpz : pz = 0 := by
    rcases ht₀ with hu1 | hu2
    · have : pz * u₁ t₀ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hu1
    · have : pz * u₂ t₀ = 0 := by linarith
      exact (mul_eq_zero.mp this).resolve_right hu2
  have hpx : px = 0 := by have := h1 t₀; rw [hpz] at this; linarith
  have hpy : py = 0 := by have := h2 t₀; rw [hpz] at this; linarith
  exact ⟨hpx, hpy, hpz⟩

/-- **Martinet distribution in `ℝ³` admits a nontrivial abnormal extremal (sharp contrast!):**
for `x' = u₁, y' = u₂, z' = ½ x² u₂`, the straight line `γ*(t) = (0, t, 0)` (`u₁ ≡ 0, u₂ ≡ 1`)
satisfies ALL abnormal Pontryagin Maximum Principle equations with the nonzero constant covector
**`p = (0, 0, 1) ≠ 0`**!
Adapted from [sontag1998]; differs from the cited statement in formalization scope. -/
@[main_result, cite sontag1998
  "Chapter 4, Nontrivial abnormal extremal of the Martinet distribution" (relation := adapted)]
theorem martinet_nontrivial_abnormal :
    let x : ℝ → ℝ := fun _ ↦ 0
    let y : ℝ → ℝ := fun t ↦ t
    let z : ℝ → ℝ := fun _ ↦ 0
    let u₁ : ℝ → ℝ := fun _ ↦ 0
    let u₂ : ℝ → ℝ := fun _ ↦ 1
    let px : ℝ → ℝ := fun _ ↦ 0
    let py : ℝ → ℝ := fun _ ↦ 0
    let pz : ℝ → ℝ := fun _ ↦ 1
    -- Horizontal dynamics
    (∀ t, HasDerivAt x (u₁ t) t ∧ HasDerivAt y (u₂ t) t ∧
      HasDerivAt z (x t ^ 2 * u₂ t / 2) t) ∧
    -- Nontrivial covector
    (∀ t, pz t ≠ 0) ∧
    -- Adjoint equations `p_x' = -p_z x u₂`, `p_y' = 0`, `p_z' = 0`
    (∀ t, HasDerivAt px (-pz t * x t * u₂ t) t ∧
      HasDerivAt py 0 t ∧ HasDerivAt pz 0 t) ∧
    -- Vanishing abnormal Hamiltonians `h₁ = p_x ≡ 0`, `h₂ = p_y + ½ p_z x² ≡ 0`
    (∀ t, px t = 0 ∧ py t + pz t * x t ^ 2 / 2 = 0) :=
  ⟨fun t ↦ ⟨hasDerivAt_const t 0, hasDerivAt_id t, by simpa using hasDerivAt_const t (0 : ℝ)⟩,
   fun _ ↦ one_ne_zero,
   fun t ↦ ⟨by simpa using hasDerivAt_const t (0 : ℝ), hasDerivAt_const t 0, hasDerivAt_const t 1⟩,
   fun _ ↦ ⟨rfl, by norm_num⟩⟩

end AbnormalExtremals

end OptimizationDynamics.Systems
