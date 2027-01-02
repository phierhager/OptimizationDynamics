/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
import Mathlib.Analysis.Calculus.ParametricIntegral
import OptimizationDynamics.Meta.Provenance
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 3D Euler & Navier–Stokes: Vorticity Transport, Helicity Flux & Conservation on `𝕋³` and `ℝ³`

Extends `ProdiSerrin3DNS.lean` on genuine `Vec3 := Fin 3 → ℝ`, `𝕋³ = [0, L]³`, and `ℝ³`:

1. **Exact 3D product rules for `div3` and `curl3`**:
   - `div3_cross3_eq`: exact Green–Lagrange identity
     **`div3 (b × a) = a · curl3 b - b · curl3 a`**.
   - `curl3_cross3_eq`: exact vector triple-product curl identity
     **`curl3 (a × b) = (b · ∇) a - (a · ∇) b + (div3 b) a - (div3 a) b`**.
2. **Exact 3D vorticity transport–stretching & Moreau–Moffatt helicity-flux identities**:
   - `vorticity_transport_stretching_3d`: for divergence-free `u, ω`:
     **`-curl3 (ω × u) = -(u · ∇) ω + (ω · ∇) u`**.
   - `helicity_flux_exact`: exact pointwise Moreau (1961) / Moffatt (1969) identity
     for 3D incompressible Navier–Stokes (`u_t = -ω × u - ∇π + ν Δu`,
     `ω_t = -curl3 (ω × u) + ν Δω`, `div3 ω = 0`):
     **`u_t · ω + u · ω_t = div3 (u × (ω × u) - π ω) + ν (Δu · ω + u · Δω)`**!
3. **Exact 3-parameter global smooth solution of full nonlinear 3D Navier–Stokes**:
   - `abcParamFlow A B C x := ![A sin x₂ + C cos x₁, B sin x₀ + A cos x₂, C sin x₁ + B cos x₀]`.
   - `abcParamFlow_div_zero`, `abcParamFlow_beltrami`, `abcParamFlow_lap3`.
   - `abcNS_exact_solution`: **`u(t, x) = exp(-ν t) • abcParamFlow A B C x`** solves the **FULL
     nonlinear 3D incompressible Navier–Stokes PDE** for ALL `t, ν, A, B, C ∈ ℝ` and ALL `x ∈ ℝ³`!
4. **Genuine 3D integral helicity conservation (`dℋ/dt = 0`) on `𝕋³` and `ℝ³`**:
   - `ns3d_helicity_deriv_torus`: exact viscous dissipation identity
     **`dℋ/dt = -2 ν ∫_{𝕋³} ω · (∇ × ω) dx`** derived directly from the 3D NS PDE!
   - `euler3d_helicity_deriv_eq_zero_torus` & `euler3d_helicity_conserved_torus`:
     **`dℋ/dt = 0`** and **`ℋ(t) = ℋ(0)`** for smooth 3D incompressible Euler on `𝕋³`!
   - `divergence_eq_zero_R3_of_decay`: genuine 3D divergence theorem **`∫_{ℝ³} div F = 0`**
     for `o(|x|⁻²)` decaying `C¹` vector fields (covering compact support and rapid decay)!
   - `euler3d_helicity_deriv_eq_zero_R3` & `euler3d_helicity_conserved_R3`:
     **`dℋ/dt = 0`** and **`ℋ(t) = ℋ(0)`** for smooth decaying 3D Euler on `ℝ³`!
   - `abcNS_torus_helicity_exact`: exact **`ℋ(t) = e^{-2 ν t} · 8 π³ (A² + B² + C²)`**
     on `[0, 2π]³`!

## References
* Existing keys in `docs/references.bib`: `temam1997`, `evans2010`, `brezis2011`.
  (Note: Moreau 1961 and Moffatt 1969 are not currently in `docs/references.bib`.)
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace OptimizationDynamics.PDE.Parabolic.Euler3DHelicityAndVorticity

open OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS

/-! ### Part 1: 3D Product Rules for `div3`, `curl3`, and Vector Laplacian `lap3` -/

/-- Componentwise 3D vector Laplacian `Δu(x) = (∂₀² + ∂₁² + ∂₂²) u(x)`. -/
noncomputable def lap3 (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun k ↦
    partial3 0 (partial3 0 (fun y ↦ u y k)) x +
    partial3 1 (partial3 1 (fun y ↦ u y k)) x +
    partial3 2 (partial3 2 (fun y ↦ u y k)) x

private lemma partial3_mul {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y * g y) x = f x * partial3 i g x + g x * partial3 i f x := by
  unfold partial3
  have hm := hf.hasFDerivAt.mul hg.hasFDerivAt
  have heq : (fun y ↦ f y * g y) = f * g := rfl
  rw [heq, hm.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]

private lemma partial3_sub' {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3
  have hs := hf.hasFDerivAt.sub hg.hasFDerivAt
  have heq : (fun y ↦ f y - g y) = f - g := rfl
  rw [heq, hs.fderiv, sub_apply]

/-- **Exact 3D Green–Lagrange curl identity**:
**`div3 (b × a) = a · (∇ × b) - b · (∇ × a)`** for ALL differentiable `a, b : ℝ³ → ℝ³`!
Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (3D curl integration-by-parts identity)"]
theorem div3_cross3_eq {a b : Vec3 → Vec3} {x : Vec3}
    (ha : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ a y k) x)
    (hb : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ b y k) x) :
    div3 (fun y ↦ cross3 (b y) (a y)) x =
      dot3 (a x) (curl3 b x) - dot3 (b x) (curl3 a x) := by
  unfold div3 cross3 dot3 curl3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  rw [partial3_sub' (f := fun y ↦ b y 1 * a y 2) (g := fun y ↦ b y 2 * a y 1)
        ((hb 1).mul (ha 2)) ((hb 2).mul (ha 1)),
      partial3_sub' (f := fun y ↦ b y 2 * a y 0) (g := fun y ↦ b y 0 * a y 2)
        ((hb 2).mul (ha 0)) ((hb 0).mul (ha 2)),
      partial3_sub' (f := fun y ↦ b y 0 * a y 1) (g := fun y ↦ b y 1 * a y 0)
        ((hb 0).mul (ha 1)) ((hb 1).mul (ha 0)),
      partial3_mul (hb 1) (ha 2), partial3_mul (hb 2) (ha 1),
      partial3_mul (hb 2) (ha 0), partial3_mul (hb 0) (ha 2),
      partial3_mul (hb 0) (ha 1), partial3_mul (hb 1) (ha 0)]
  ring

/-- **Exact 3D vector triple-product curl identity**:
**`∇ × (a × b) = (b · ∇) a - (a · ∇) b + (div b) a - (div a) b`**! Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (Vector triple-product curl identity)"]
theorem curl3_cross3_eq {a b : Vec3 → Vec3} {x : Vec3}
    (ha : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ a y k) x)
    (hb : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ b y k) x) :
    ∀ k : Fin 3,
      curl3 (fun y ↦ cross3 (a y) (b y)) x k =
        convect3 (b x) a x k - convect3 (a x) b x k +
        div3 b x * a x k - div3 a x * b x k := by
  intro k; fin_cases k <;>
    simp only [curl3, cross3, convect3, div3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
  · rw [partial3_sub' (f := fun y ↦ a y 0 * b y 1) (g := fun y ↦ a y 1 * b y 0)
          ((ha 0).mul (hb 1)) ((ha 1).mul (hb 0)),
        partial3_sub' (f := fun y ↦ a y 2 * b y 0) (g := fun y ↦ a y 0 * b y 2)
          ((ha 2).mul (hb 0)) ((ha 0).mul (hb 2)),
        partial3_mul (ha 0) (hb 1), partial3_mul (ha 1) (hb 0),
        partial3_mul (ha 2) (hb 0), partial3_mul (ha 0) (hb 2)]
    ring
  · rw [partial3_sub' (f := fun y ↦ a y 1 * b y 2) (g := fun y ↦ a y 2 * b y 1)
          ((ha 1).mul (hb 2)) ((ha 2).mul (hb 1)),
        partial3_sub' (f := fun y ↦ a y 0 * b y 1) (g := fun y ↦ a y 1 * b y 0)
          ((ha 0).mul (hb 1)) ((ha 1).mul (hb 0)),
        partial3_mul (ha 1) (hb 2), partial3_mul (ha 2) (hb 1),
        partial3_mul (ha 0) (hb 1), partial3_mul (ha 1) (hb 0)]
    ring
  · rw [partial3_sub' (f := fun y ↦ a y 2 * b y 0) (g := fun y ↦ a y 0 * b y 2)
          ((ha 2).mul (hb 0)) ((ha 0).mul (hb 2)),
        partial3_sub' (f := fun y ↦ a y 1 * b y 2) (g := fun y ↦ a y 2 * b y 1)
          ((ha 1).mul (hb 2)) ((ha 2).mul (hb 1)),
        partial3_mul (ha 2) (hb 0), partial3_mul (ha 0) (hb 2),
        partial3_mul (ha 1) (hb 2), partial3_mul (ha 2) (hb 1)]
    ring

/-! ### Part 2: 3D Vorticity Transport–Stretching & Moreau–Moffatt Helicity Flux -/

/-- **Exact 3D vorticity transport–stretching identity** for incompressible fields
(`div3 u = 0`, `div3 ω = 0`): **`-∇ × (ω × u) = -(u · ∇) ω + (ω · ∇) u`**! Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (3D vorticity transport-stretching equation)"]
theorem vorticity_transport_stretching_3d {u ω : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x)
    (hω : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ ω y k) x)
    (hdiv_u : div3 u x = 0) (hdiv_ω : div3 ω x = 0) :
    ∀ k : Fin 3,
      -curl3 (fun y ↦ cross3 (ω y) (u y)) x k =
        -convect3 (u x) ω x k + convect3 (ω x) u x k := fun k ↦ by
  rw [curl3_cross3_eq hω hu k, hdiv_u, hdiv_ω]; ring

/-- **Exact 3D pointwise Moreau–Moffatt helicity-flux identity**:
given `u, u_t, ω_t, Δu, Δω : Vec3 → Vec3`, `π : Vec3 → ℝ`, `ν : ℝ` with `ω := curl3 u`,
`div3 ω x = 0`, `u_t x = -(ω x × u x) - ∇π(x) + ν Δu(x)`, and
`ω_t x = -∇ × (ω × u)(x) + ν Δω(x)`:
**`u_t · ω + u · ω_t = div3 (u × (ω × u) - π ω) + ν (Δu · ω + u · Δω)`**! Ref: [moreau1961]. -/
@[main_result, cite moreau1961 "Chapter I (Moreau–Moffatt 3D helicity-flux identity)"]
theorem helicity_flux_exact {u : Vec3 → Vec3} {π : Vec3 → ℝ}
    {u_t ω_t Δu Δω : Vec3} {ν : ℝ} {x : Vec3}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x)
    (hω : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ curl3 u y k) x)
    (hπ : DifferentiableAt ℝ π x)
    (hdiv_ω : div3 (curl3 u) x = 0)
    (hut : ∀ k : Fin 3, u_t k = -cross3 (curl3 u x) (u x) k - grad3 π x k + ν * Δu k)
    (hωt : ∀ k : Fin 3,
      ω_t k = -curl3 (fun y ↦ cross3 (curl3 u y) (u y)) x k + ν * Δω k) :
    dot3 u_t (curl3 u x) + dot3 (u x) ω_t =
      div3 (fun y ↦ fun k ↦
        cross3 (u y) (cross3 (curl3 u y) (u y)) k - π y * curl3 u y k) x +
      ν * (dot3 Δu (curl3 u x) + dot3 (u x) Δω) := by
  have hcross_diff : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ cross3 (curl3 u y) (u y) k) x := fun k ↦ by
    fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    · exact ((hω 1).mul (hu 2)).sub ((hω 2).mul (hu 1))
    · exact ((hω 2).mul (hu 0)).sub ((hω 0).mul (hu 2))
    · exact ((hω 0).mul (hu 1)).sub ((hω 1).mul (hu 0))
  have hcc_diff : ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ cross3 (u y) (cross3 (curl3 u y) (u y)) k) x := fun k ↦ by
    fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    · exact ((hu 1).mul (hcross_diff 2)).sub ((hu 2).mul (hcross_diff 1))
    · exact ((hu 2).mul (hcross_diff 0)).sub ((hu 0).mul (hcross_diff 2))
    · exact ((hu 0).mul (hcross_diff 1)).sub ((hu 1).mul (hcross_diff 0))
  have hdiv_sub :
      div3 (fun y k ↦ cross3 (u y) (cross3 (curl3 u y) (u y)) k - π y * curl3 u y k) x =
        div3 (fun y ↦ cross3 (u y) (cross3 (curl3 u y) (u y))) x -
        div3 (fun y k ↦ π y * curl3 u y k) x := by
    unfold div3
    rw [partial3_sub' (f := fun y ↦ cross3 (u y) (cross3 (curl3 u y) (u y)) 0)
          (g := fun y ↦ π y * curl3 u y 0) (hcc_diff 0) (hπ.mul (hω 0)),
        partial3_sub' (f := fun y ↦ cross3 (u y) (cross3 (curl3 u y) (u y)) 1)
          (g := fun y ↦ π y * curl3 u y 1) (hcc_diff 1) (hπ.mul (hω 1)),
        partial3_sub' (f := fun y ↦ cross3 (u y) (cross3 (curl3 u y) (u y)) 2)
          (g := fun y ↦ π y * curl3 u y 2) (hcc_diff 2) (hπ.mul (hω 2))]
    ring
  have hdiv_pi : div3 (fun y k ↦ π y * curl3 u y k) x = dot3 (grad3 π x) (curl3 u x) := by
    unfold div3 dot3 grad3
    rw [partial3_mul hπ (hω 0), partial3_mul hπ (hω 1), partial3_mul hπ (hω 2)]
    unfold div3 at hdiv_ω
    have := congrArg (π x * ·) hdiv_ω
    linarith
  have hgreen := div3_cross3_eq hcross_diff hu
  rw [hdiv_sub, hdiv_pi, hgreen]
  unfold dot3
  rw [hut 0, hut 1, hut 2, hωt 0, hωt 1, hωt 2]
  simp only [cross3, grad3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  ring

/-! ### Part 3: Exact 3-Parameter Global Nonlinear 3D Navier–Stokes Solution (`e^{-ν t} u_{ABC}`) -/

/-- General 3-parameter Arnold–Beltrami–Childress (ABC) vector field on `ℝ³`. -/
noncomputable def abcParamFlow (A B C : ℝ) (x : Vec3) : Vec3 :=
  ![A * Real.sin (x 2) + C * Real.cos (x 1),
    B * Real.sin (x 0) + A * Real.cos (x 2),
    C * Real.sin (x 1) + B * Real.cos (x 0)]

/-- Exact time-dependent Navier–Stokes ABC–Beltrami flow `u(t, x) = e^{-ν t} u_{A,B,C}(x)`. -/
noncomputable def abcNSFlow (A B C ν t : ℝ) (x : Vec3) : Vec3 :=
  fun k ↦ Real.exp (-ν * t) * abcParamFlow A B C x k

private lemma partial3_lin_sin_cos (a b : ℝ) (i j₁ j₂ : Fin 3) (x : Vec3) :
    partial3 i (fun y : Vec3 ↦ a * Real.sin (y j₁) + b * Real.cos (y j₂)) x =
      (if j₁ = i then a * Real.cos (x j₁) else 0) +
      (if j₂ = i then -(b * Real.sin (x j₂)) else 0) := by
  have h1 : HasFDerivAt (fun y : Vec3 ↦ a * Real.sin (y j₁))
      ((a * Real.cos (x j₁)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁) x := by
    have hs : HasFDerivAt (fun y : Vec3 ↦ Real.sin (y j₁))
        (Real.cos (x j₁) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_sin (x j₁)).comp_hasFDerivAt x
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₁).hasFDerivAt (x := x))
    simpa [smul_smul] using hs.const_mul a
  have h2 : HasFDerivAt (fun y : Vec3 ↦ b * Real.cos (y j₂))
      ((-(b * Real.sin (x j₂))) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂) x := by
    have hc : HasFDerivAt (fun y : Vec3 ↦ Real.cos (y j₂))
        ((-Real.sin (x j₂)) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂) x := by
      simpa [Function.comp_def] using
        (Real.hasDerivAt_cos (x j₂)).comp_hasFDerivAt x
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j₂).hasFDerivAt (x := x))
    simpa [smul_smul, mul_neg] using hc.const_mul b
  have hsum : HasFDerivAt (fun y : Vec3 ↦ a * Real.sin (y j₁) + b * Real.cos (y j₂)) _ x :=
    h1.add h2
  unfold partial3
  rw [hsum.fderiv, add_apply, smul_apply, smul_apply,
      ContinuousLinearMap.proj_apply, ContinuousLinearMap.proj_apply,
      Pi.single_apply, Pi.single_apply]
  split_ifs <;> simp

private lemma partial3_abcParam (A B C : ℝ) (i k : Fin 3) (x : Vec3) :
    partial3 i (fun y ↦ abcParamFlow A B C y k) x =
      match k with
      | 0 => (if (2 : Fin 3) = i then A * Real.cos (x 2) else 0) +
             (if (1 : Fin 3) = i then -(C * Real.sin (x 1)) else 0)
      | 1 => (if (0 : Fin 3) = i then B * Real.cos (x 0) else 0) +
             (if (2 : Fin 3) = i then -(A * Real.sin (x 2)) else 0)
      | 2 => (if (1 : Fin 3) = i then C * Real.cos (x 1) else 0) +
             (if (0 : Fin 3) = i then -(B * Real.sin (x 0)) else 0) := by
  fin_cases k <;> exact partial3_lin_sin_cos _ _ i _ _ x

private lemma partial3_scale {c : ℝ} {i : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) :
    partial3 i (fun y ↦ c * f y) x = c * partial3 i f x := by
  unfold partial3
  have hm : HasFDerivAt (fun y ↦ c * f y) (c • fderiv ℝ f x) x := hf.hasFDerivAt.const_mul c
  rw [hm.fderiv, smul_apply, smul_eq_mul]

private lemma diffAt_abcParam (A B C : ℝ) (k : Fin 3) (x : Vec3) :
    DifferentiableAt ℝ (fun y ↦ abcParamFlow A B C y k) x := by
  have hp : ∀ j : Fin 3, DifferentiableAt ℝ (fun y : Vec3 ↦ y j) x := fun j ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
  fin_cases k
  · exact ((Real.differentiableAt_sin.comp x (hp 2)).const_mul A).add
      ((Real.differentiableAt_cos.comp x (hp 1)).const_mul C)
  · exact ((Real.differentiableAt_sin.comp x (hp 0)).const_mul B).add
      ((Real.differentiableAt_cos.comp x (hp 2)).const_mul A)
  · exact ((Real.differentiableAt_sin.comp x (hp 1)).const_mul C).add
      ((Real.differentiableAt_cos.comp x (hp 0)).const_mul B)

/-- **`abcParamFlow` is globally divergence-free** on `ℝ³` for ALL `A, B, C ∈ ℝ`.
Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (ABC flow incompressibility)"]
theorem abcParamFlow_div_zero (A B C : ℝ) (x : Vec3) :
    div3 (abcParamFlow A B C) x = 0 := by
  simp [div3, partial3_abcParam]

/-- **`abcParamFlow` is an exact 3D Beltrami eigenvector**: `∇ × u = u` for ALL `A, B, C, x`.
Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (ABC Beltrami eigenvector property)"]
theorem abcParamFlow_beltrami (A B C : ℝ) (x : Vec3) :
    curl3 (abcParamFlow A B C) x = abcParamFlow A B C x := by
  ext k; fin_cases k <;> simp [curl3, abcParamFlow, partial3_lin_sin_cos] <;> ring

/-- **Exact 3D vector Laplacian eigenfunction**: `Δ u_{A,B,C} = -u_{A,B,C}` everywhere!
Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (ABC Laplacian eigenfunction)"]
theorem abcParamFlow_lap3 (A B C : ℝ) (x : Vec3) :
    lap3 (abcParamFlow A B C) x = fun k ↦ -abcParamFlow A B C x k := by
  have hcos : ∀ (c : ℝ) (j : Fin 3),
      partial3 j (fun y : Vec3 ↦ c * Real.cos (y j)) x = -(c * Real.sin (x j)) := fun c j ↦ by
    have h := partial3_lin_sin_cos 0 c j j j x
    simpa [zero_mul, zero_add] using h
  have hsin : ∀ (c : ℝ) (j : Fin 3),
      partial3 j (fun y : Vec3 ↦ -(c * Real.sin (y j))) x = -(c * Real.cos (x j)) := fun c j ↦ by
    have h := partial3_lin_sin_cos (-c) 0 j j j x
    simpa [zero_mul, add_zero, neg_mul] using h
  have hzero : ∀ (i : Fin 3), partial3 i (fun _ : Vec3 ↦ (0 : ℝ)) x = 0 := fun i ↦ by
    simp [partial3]
  have hp0 : ∀ (i : Fin 3), partial3 i (fun y ↦ abcParamFlow A B C y 0) =
      fun y ↦ (if (2 : Fin 3) = i then A * Real.cos (y 2) else 0) +
              (if (1 : Fin 3) = i then -(C * Real.sin (y 1)) else 0) :=
    fun i ↦ funext fun y ↦ partial3_abcParam A B C i 0 y
  have hp1 : ∀ (i : Fin 3), partial3 i (fun y ↦ abcParamFlow A B C y 1) =
      fun y ↦ (if (0 : Fin 3) = i then B * Real.cos (y 0) else 0) +
              (if (2 : Fin 3) = i then -(A * Real.sin (y 2)) else 0) :=
    fun i ↦ funext fun y ↦ partial3_abcParam A B C i 1 y
  have hp2 : ∀ (i : Fin 3), partial3 i (fun y ↦ abcParamFlow A B C y 2) =
      fun y ↦ (if (1 : Fin 3) = i then C * Real.cos (y 1) else 0) +
              (if (0 : Fin 3) = i then -(B * Real.sin (y 0)) else 0) :=
    fun i ↦ funext fun y ↦ partial3_abcParam A B C i 2 y
  ext k; fin_cases k
  · unfold lap3; change partial3 0 (partial3 0 fun y ↦ abcParamFlow A B C y 0) x +
      partial3 1 (partial3 1 fun y ↦ abcParamFlow A B C y 0) x +
      partial3 2 (partial3 2 fun y ↦ abcParamFlow A B C y 0) x = _
    rw [hp0 0, hp0 1, hp0 2]; simp [hcos, hsin, hzero, abcParamFlow]
  · unfold lap3; change partial3 0 (partial3 0 fun y ↦ abcParamFlow A B C y 1) x +
      partial3 1 (partial3 1 fun y ↦ abcParamFlow A B C y 1) x +
      partial3 2 (partial3 2 fun y ↦ abcParamFlow A B C y 1) x = _
    rw [hp1 0, hp1 1, hp1 2]; simp [hcos, hsin, hzero, abcParamFlow]; ring
  · unfold lap3; change partial3 0 (partial3 0 fun y ↦ abcParamFlow A B C y 2) x +
      partial3 1 (partial3 1 fun y ↦ abcParamFlow A B C y 2) x +
      partial3 2 (partial3 2 fun y ↦ abcParamFlow A B C y 2) x = _
    rw [hp2 0, hp2 1, hp2 2]; simp [hcos, hsin, hzero, abcParamFlow]

/-- **Exact global smooth solution of the FULL nonlinear 3D incompressible Navier–Stokes PDE**:
`u(t, x) := e^{-ν t} u_{A,B,C}(x)` satisfies **`div3 u = 0`**,
**`∂_t u + (u · ∇) u + ∇(-½ ‖u‖²) = ν Δu`**, AND **exact helicity density
`u · (∇ × u) = e^{-2 ν t} ‖u_{A,B,C}(x)‖²`** for ALL `A, B, C, ν, t ∈ ℝ` and ALL `x ∈ ℝ³`!
Ref: [temam1997]. -/
@[main_result, cite temam1997 "Chapter I (Exact global 3D Navier–Stokes ABC solution)"]
theorem abcNS_exact_solution (A B C ν t : ℝ) (x : Vec3) :
    let u := abcNSFlow A B C ν
    div3 (u t) x = 0 ∧
    (∀ k : Fin 3,
      HasDerivAt (fun s ↦ u s x k)
        (-convect3 (u t x) (u t) x k -
          grad3 (fun y ↦ -(1 / 2 : ℝ) * normSq3 (u t y)) x k +
          ν * lap3 (u t) x k) t) ∧
    dot3 (u t x) (curl3 (u t) x) = Real.exp (-2 * ν * t) * normSq3 (abcParamFlow A B C x) := by
  intro u
  set e : ℝ := Real.exp (-ν * t)
  have hdiv : div3 (u t) x = 0 := by
    unfold div3 u abcNSFlow
    rw [partial3_scale (diffAt_abcParam A B C 0 x),
        partial3_scale (diffAt_abcParam A B C 1 x),
        partial3_scale (diffAt_abcParam A B C 2 x)]
    have h0 := congrArg (e * ·) (abcParamFlow_div_zero A B C x)
    unfold div3 at h0; dsimp [e] at h0 ⊢; linarith
  have hcurl : curl3 (u t) x = u t x := by
    ext k; fin_cases k <;>
      simp only [curl3, u, abcNSFlow, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
    · rw [partial3_scale (diffAt_abcParam A B C 2 x), partial3_scale (diffAt_abcParam A B C 1 x)]
      have hb := congrArg (e * ·) (congrFun (abcParamFlow_beltrami A B C x) 0)
      simp only [curl3, Matrix.cons_val_zero] at hb; dsimp [e] at hb ⊢; linarith
    · rw [partial3_scale (diffAt_abcParam A B C 0 x), partial3_scale (diffAt_abcParam A B C 2 x)]
      have hb := congrArg (e * ·) (congrFun (abcParamFlow_beltrami A B C x) 1)
      simp only [curl3, Matrix.cons_val_one] at hb; dsimp [e] at hb ⊢; linarith
    · rw [partial3_scale (diffAt_abcParam A B C 1 x), partial3_scale (diffAt_abcParam A B C 0 x)]
      have hb := congrArg (e * ·) (congrFun (abcParamFlow_beltrami A B C x) 2)
      simp only [curl3, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at hb
      dsimp [e] at hb ⊢; linarith
  have hdiff_u : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y k) x := fun k ↦
    (diffAt_abcParam A B C k x).const_mul e
  have hlap : lap3 (u t) x = fun k ↦ -u t x k := by
    have hcos_d : ∀ (c : ℝ) (j : Fin 3),
        DifferentiableAt ℝ (fun y : Vec3 ↦ c * Real.cos (y j)) x := fun c j ↦
      (Real.differentiableAt_cos.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt).const_mul c
    have hsin_d : ∀ (c : ℝ) (j : Fin 3),
        DifferentiableAt ℝ (fun y : Vec3 ↦ -(c * Real.sin (y j))) x := fun c j ↦
      ((Real.differentiableAt_sin.comp x
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j).differentiableAt
        ).const_mul c).neg
    ext k
    have hp : ∀ i : Fin 3,
        partial3 i (fun y ↦ u t y k) = fun y ↦ e * partial3 i (fun z ↦ abcParamFlow A B C z k) y :=
      fun i ↦ funext fun y ↦ partial3_scale (diffAt_abcParam A B C k y)
    have hdp : ∀ i : Fin 3,
        DifferentiableAt ℝ (partial3 i (fun z ↦ abcParamFlow A B C z k)) x := fun i ↦ by
      fin_cases k <;> fin_cases i <;>
        rw [show partial3 _ (fun z ↦ abcParamFlow A B C z _) = _ from
          funext fun z ↦ partial3_abcParam A B C _ _ z] <;>
        simp [differentiableAt_const, hcos_d, hsin_d]
    unfold lap3
    rw [hp 0, hp 1, hp 2,
        partial3_scale (hdp 0), partial3_scale (hdp 1), partial3_scale (hdp 2)]
    have hl := congrArg (e * ·) (congrFun (abcParamFlow_lap3 A B C x) k)
    unfold lap3 at hl; dsimp [u, abcNSFlow, e] at hl ⊢; linarith
  have hns : ∀ k : Fin 3,
      HasDerivAt (fun s ↦ u s x k)
        (-convect3 (u t x) (u t) x k -
          grad3 (fun y ↦ -(1 / 2 : ℝ) * normSq3 (u t y)) x k +
          ν * lap3 (u t) x k) t := fun k ↦ by
    have htd : HasDerivAt (fun s ↦ u s x k) (-ν * u t x k) t := by
      have hexp : HasDerivAt (fun s : ℝ ↦ Real.exp (-ν * s)) (Real.exp (-ν * t) * (-ν)) t := by
        simpa using ((hasDerivAt_id t).const_mul (-ν)).exp
      exact (hexp.mul_const (abcParamFlow A B C x k)).congr_deriv (by dsimp [u, abcNSFlow]; ring)
    refine htd.congr_deriv ?_
    have hlamb := lamb_identity_3d hdiff_u k
    have hcross0 : cross3 (curl3 (u t) x) (u t x) k = 0 := by
      rw [hcurl]; fin_cases k <;> simp [cross3] <;> ring
    rw [hlamb, hcross0, zero_add]
    have hgrad_neg : grad3 (fun y ↦ -(1 / 2 : ℝ) * normSq3 (u t y)) x k =
        -(1 / 2 : ℝ) * grad3 (fun y ↦ normSq3 (u t y)) x k := by
      unfold grad3
      have hsq_d : DifferentiableAt ℝ (fun y ↦ normSq3 (u t y)) x := by
        unfold normSq3 dot3
        exact (((hdiff_u 0).mul (hdiff_u 0)).add ((hdiff_u 1).mul (hdiff_u 1))).add
          ((hdiff_u 2).mul (hdiff_u 2))
      exact partial3_scale hsq_d
    rw [hgrad_neg, hlap]; ring
  have hhel : dot3 (u t x) (curl3 (u t) x) =
      Real.exp (-2 * ν * t) * normSq3 (abcParamFlow A B C x) := by
    rw [hcurl]
    unfold dot3 normSq3 u abcNSFlow
    have he2 : e * e = Real.exp (-2 * ν * t) := by
      dsimp [e]; rw [← Real.exp_add]; congr 1; ring
    have : e * abcParamFlow A B C x 0 * (e * abcParamFlow A B C x 0) +
        e * abcParamFlow A B C x 1 * (e * abcParamFlow A B C x 1) +
        e * abcParamFlow A B C x 2 * (e * abcParamFlow A B C x 2) =
        (e * e) * dot3 (abcParamFlow A B C x) (abcParamFlow A B C x) := by
      unfold dot3; ring
    rw [this, he2]
  exact ⟨hdiv, hns, hhel⟩

/-! ### Part 4: Genuine 3D Integral Helicity Conservation (`dℋ/dt = 0`) on `𝕋³` and `ℝ³` -/

/-- Total helicity `ℋ(u) = ∫_{[0, L]³} u · (∇ × u) dx` on the 3D torus `𝕋³ = [0, L]³`. -/
noncomputable def helicityTorus (L : ℝ) (u : Vec3 → Vec3) : ℝ :=
  torusIntegral3 L (fun x ↦ dot3 (u x) (curl3 u x))

/-- Total helicity `ℋ(u) = ∫_{ℝ³} u · (∇ × u) dx` on all of `ℝ³`. -/
noncomputable def helicityR3 (u : Vec3 → Vec3) : ℝ :=
  ∫ p : Tri3, dot3 (u (toVec3 p)) (curl3 u (toVec3 p))

/-- Pointwise identity `Δu = -∇ × (∇ × u)` for any `C²` divergence-free field `u` on `ℝ³`. -/
lemma lap3_eq_neg_curl3_curl3 {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) x)
    (hdiv_p : ∀ k : Fin 3, partial3 k (div3 u) x = 0) :
    ∀ k : Fin 3, lap3 u x k = -curl3 (curl3 u) x k := by
  have hcomm : ∀ (i j : Fin 3) (k : Fin 3),
      partial3 i (partial3 j (fun y ↦ u y k)) x =
        partial3 j (partial3 i (fun y ↦ u y k)) x := fun i j k ↦ by
    have hsymm := (hu k).isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
    have hdiff : DifferentiableAt ℝ (fderiv ℝ (fun y ↦ u y k)) x :=
      ((hu k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have h1 : ∀ a b : Fin 3,
        partial3 a (partial3 b (fun y ↦ u y k)) x =
          fderiv ℝ (fderiv ℝ (fun y ↦ u y k)) x (Pi.single a 1) (Pi.single b 1) := fun a b ↦ by
      unfold partial3
      have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))).hasFDerivAt.comp x
        hdiff.hasFDerivAt).fderiv
      change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ))) ∘
        fderiv ℝ (fun y ↦ u y k)) x) (Pi.single a 1) = _
      rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
    rw [h1 i j, h1 j i]; exact hsymm.eq (Pi.single i 1) (Pi.single j 1)
  have hdp : ∀ (j k : Fin 3), DifferentiableAt ℝ (partial3 j (fun y ↦ u y k)) x := fun j k ↦
    (((hu k).fderiv_right (m := 1) (by norm_num)).differentiableAt (by decide)).clm_apply
      (differentiableAt_const (Pi.single j (1 : ℝ) : Vec3))
  have hgdiv : ∀ k : Fin 3,
      partial3 k (partial3 0 (fun y ↦ u y 0)) x +
      partial3 k (partial3 1 (fun y ↦ u y 1)) x +
      partial3 k (partial3 2 (fun y ↦ u y 2)) x = 0 := fun k ↦ by
    have h := hdiv_p k; unfold div3 at h
    rw [partial3_add_eq ((hdp 0 0).fun_add (hdp 1 1)) (hdp 2 2),
        partial3_add_eq (hdp 0 0) (hdp 1 1)] at h
    exact h
  intro k; fin_cases k
  · simp only [lap3, curl3, Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [partial3_sub' (hdp 0 1) (hdp 1 0), partial3_sub' (hdp 2 0) (hdp 0 2)]
    linarith [hgdiv 0, hcomm 1 0 1, hcomm 2 0 2]
  · simp only [lap3, curl3, Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [partial3_sub' (hdp 1 2) (hdp 2 1), partial3_sub' (hdp 0 1) (hdp 1 0)]
    linarith [hgdiv 1, hcomm 2 1 2, hcomm 0 1 0]
  · simp only [lap3, curl3, Fin.isValue, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    rw [partial3_sub' (hdp 2 0) (hdp 0 2), partial3_sub' (hdp 1 2) (hdp 2 1)]
    linarith [hgdiv 2, hcomm 0 2 0, hcomm 1 2 1]

/-- **Exact 3D Viscous Navier–Stokes Helicity Balance Identity on `𝕋³`**:
from the momentum & vorticity equations (`u_t = -(ω × u) - ∇π + ν Δu`,
`ω_t = -∇ × (ω × u) + ν Δω`, `div u = 0`, `div ω = 0`), proves directly via
`helicity_flux_exact`, `torusIntegral3_div3_eq_zero`, `lap3_eq_neg_curl3_curl3`,
and `div3_cross3_eq`:
**`d/dt ∫_{𝕋³} u · ω dx = -2 ν ∫_{𝕋³} ω · (∇ × ω) dx`** (see [temam1997], Chapter I)!
Ref: [moffatt1969]. -/
@[main_result, cite moffatt1969 "Chapter I (3D Navier–Stokes helicity dissipation identity on T^3)"]
theorem ns3d_helicity_deriv_torus {L ν t δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3} {π : ℝ → Vec3 → ℝ}
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hut_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -cross3 (curl3 (u q.1) (toVec3 q.2)) (u q.1 (toVec3 q.2)) k -
        grad3 (π q.1) (toVec3 q.2) k + ν * lap3 (u q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -curl3 (fun y ↦ cross3 (curl3 (u q.1) y) (u q.1 y)) (toVec3 q.2) k +
        ν * lap3 (curl3 (u q.1)) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hcu : ∀ p ∈ torusBox L, ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u t y k) (toVec3 p))
    (hcω : ∀ p ∈ torusBox L, ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ curl3 (u t) y k) (toVec3 p))
    (hdπ : ∀ p ∈ torusBox L, DifferentiableAt ℝ (π t) (toVec3 p))
    (hdcω : ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (curl3 (u t)) y k) (toVec3 p))
    (hdiv_u_p : ∀ p ∈ torusBox L, ∀ k : Fin 3, partial3 k (div3 (u t)) (toVec3 p) = 0)
    (hdiv_ω : ∀ p ∈ torusBox L, div3 (curl3 (u t)) (toVec3 p) = 0)
    (hdiv_ω_p : ∀ p ∈ torusBox L, ∀ k : Fin 3, partial3 k (div3 (curl3 (u t))) (toVec3 p) = 0)
    (hc_flux_d : ∀ k : Fin 3, ContinuousOn (fun p ↦ partial3 k (fun y ↦
        cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k)
      (toVec3 p)) (torusBox L))
    (hc_visc_flux_d : ∀ k : Fin 3, ContinuousOn (fun p ↦ partial3 k (fun y ↦
        cross3 (curl3 (curl3 (u t)) y) (u t y) k) (toVec3 p)) (torusBox L))
    (hc_ω_cω : ContinuousOn (fun p ↦
        dot3 (curl3 (u t) (toVec3 p)) (curl3 (curl3 (u t)) (toVec3 p))) (torusBox L))
    (hc_u_ccω : ContinuousOn (fun p ↦
        dot3 (u t (toVec3 p)) (curl3 (curl3 (curl3 (u t))) (toVec3 p))) (torusBox L))
    (hper_u : IsPeriodicVec3 L (u t))
    (hper_ω : IsPeriodicVec3 L (curl3 (u t)))
    (hper_cω : IsPeriodicVec3 L (curl3 (curl3 (u t))))
    (hper_π : IsPeriodic3 L (π t))
    (hupde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ u r (toVec3 p) k)
        (-cross3 (curl3 (u s) (toVec3 p)) (u s (toVec3 p)) k -
          grad3 (π s) (toVec3 p) k + ν * lap3 (u s) (toVec3 p) k) s)
    (hωpde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 p) k)
        (-curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) (toVec3 p) k +
          ν * lap3 (curl3 (u s)) (toVec3 p) k) s) :
    HasDerivAt (fun s ↦ helicityTorus L (u s))
      (-2 * ν * torusIntegral3 L (fun x ↦
        dot3 (curl3 (u t) x) (curl3 (curl3 (u t)) x))) t := by
  let ω := fun s ↦ curl3 (u s)
  let ut : ℝ → Vec3 → Vec3 := fun s x k ↦
    -cross3 (ω s x) (u s x) k - grad3 (π s) x k + ν * lap3 (u s) x k
  let ωt : ℝ → Vec3 → Vec3 := fun s x k ↦
    -curl3 (fun y ↦ cross3 (ω s y) (u s y)) x k + ν * lap3 (ω s) x k
  let F : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (u s x) (ω s x)
  let F' : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (ut s x) (ω s x) + dot3 (u s x) (ωt s x)
  have hF_c : ContinuousOn (fun q : ℝ × Tri3 ↦ F q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) :=
    (((hu_cont 0).mul (hω_cont 0)).add ((hu_cont 1).mul (hω_cont 1))).add
      ((hu_cont 2).mul (hω_cont 2))
  have hF'_c : ContinuousOn (fun q : ℝ × Tri3 ↦ F' q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) :=
    ((((hut_cont 0).mul (hω_cont 0)).add ((hut_cont 1).mul (hω_cont 1))).add
      ((hut_cont 2).mul (hω_cont 2))).add
      ((((hu_cont 0).mul (hωt_cont 0)).add ((hu_cont 1).mul (hωt_cont 1))).add
        ((hu_cont 2).mul (hωt_cont 2)))
  have hd_pt : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun r ↦ F r (toVec3 p)) (F' s (toVec3 p)) s := fun p hp s hs ↦ by
    have h0 := (hupde p hp s hs 0).mul (hωpde p hp s hs 0)
    have h1 := (hupde p hp s hs 1).mul (hωpde p hp s hs 1)
    have h2 := (hupde p hp s hs 2).mul (hωpde p hp s hs 2)
    exact ((h0.add h1).add h2).congr_deriv (by dsimp [F', dot3, ut, ωt]; ring)
  have hdt := hasDerivAt_torusIntegral3 hδ hF_c hF'_c hd_pt
  refine hdt.congr_deriv ?_
  let flux : Vec3 → Vec3 := fun y k ↦
    cross3 (u t y) (cross3 (ω t y) (u t y)) k - π t y * ω t y k
  have hflux_diff : ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ flux y k) (toVec3 p) := fun p hp k ↦ by
    have hdu : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y j) (toVec3 p) :=
      fun j ↦ (hcu p hp j).differentiableAt (by norm_num)
    have hdω : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ ω t y j) (toVec3 p) :=
      fun j ↦ (hcω p hp j).differentiableAt (by norm_num)
    have hcr : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ cross3 (ω t y) (u t y) j) (toVec3 p) :=
      fun j ↦ by
        fin_cases j <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        · exact ((hdω 1).mul (hdu 2)).sub ((hdω 2).mul (hdu 1))
        · exact ((hdω 2).mul (hdu 0)).sub ((hdω 0).mul (hdu 2))
        · exact ((hdω 0).mul (hdu 1)).sub ((hdω 1).mul (hdu 0))
    have hcc : DifferentiableAt ℝ (fun y ↦ cross3 (u t y) (cross3 (ω t y) (u t y)) k) (toVec3 p) :=
      by
        fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        · exact ((hdu 1).mul (hcr 2)).sub ((hdu 2).mul (hcr 1))
        · exact ((hdu 2).mul (hcr 0)).sub ((hdu 0).mul (hcr 2))
        · exact ((hdu 0).mul (hcr 1)).sub ((hdu 1).mul (hcr 0))
    exact hcc.sub ((hdπ p hp).mul (hdω k))
  have hflux_per : IsPeriodicVec3 L flux := fun k x j ↦ by
    have hu0 := hper_u 0 x j; have hu1 := hper_u 1 x j; have hu2 := hper_u 2 x j
    have hw0 := hper_ω 0 x j; have hw1 := hper_ω 1 x j; have hw2 := hper_ω 2 x j
    have hω_eq : ω t = curl3 (u t) := rfl
    dsimp only [flux] at hu0 hu1 hu2 hw0 hw1 hw2 ⊢
    rw [hω_eq]
    fin_cases k <;> simp only [cross3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2, hw0, hw1, hw2, hper_π x j]
  have hdiv_flux : torusIntegral3 L (div3 flux) = 0 :=
    torusIntegral3_div3_eq_zero hL hflux_diff hc_flux_d hflux_per
  have hvisc_diff : ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ cross3 (curl3 (ω t) y) (u t y) k) (toVec3 p) := fun p hp k ↦ by
    have hdu : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y j) (toVec3 p) :=
      fun j ↦ (hcu p hp j).differentiableAt (by norm_num)
    fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    · exact ((hdcω p hp 1).mul (hdu 2)).sub ((hdcω p hp 2).mul (hdu 1))
    · exact ((hdcω p hp 2).mul (hdu 0)).sub ((hdcω p hp 0).mul (hdu 2))
    · exact ((hdcω p hp 0).mul (hdu 1)).sub ((hdcω p hp 1).mul (hdu 0))
  have hvisc_per : IsPeriodicVec3 L (fun y ↦ cross3 (curl3 (ω t) y) (u t y)) := fun k x j ↦ by
    have hu0 := hper_u 0 x j; have hu1 := hper_u 1 x j; have hu2 := hper_u 2 x j
    have hc0 := hper_cω 0 x j; have hc1 := hper_cω 1 x j; have hc2 := hper_cω 2 x j
    have hω_eq : ω t = curl3 (u t) := rfl
    dsimp only at hu0 hu1 hu2 hc0 hc1 hc2
    rw [hω_eq]
    fin_cases k <;> simp only [cross3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2, hc0, hc1, hc2]
  have hdiv_visc : torusIntegral3 L (div3 (fun y ↦ cross3 (curl3 (ω t) y) (u t y))) = 0 :=
    torusIntegral3_div3_eq_zero hL hvisc_diff hc_visc_flux_d hvisc_per
  have hu_ccω_eq :
      torusIntegral3 L (fun x ↦ dot3 (u t x) (curl3 (curl3 (ω t)) x)) =
        torusIntegral3 L (fun x ↦ dot3 (ω t x) (curl3 (ω t) x)) := by
    have hsub : torusIntegral3 L (fun x ↦ dot3 (u t x) (curl3 (curl3 (ω t)) x)) -
        torusIntegral3 L (fun x ↦ dot3 (ω t x) (curl3 (ω t) x)) = 0 := by
      rw [← torusIntegral3_sub hc_u_ccω hc_ω_cω, ← hdiv_visc]
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp
      have hg := div3_cross3_eq (a := u t) (b := curl3 (ω t))
        (fun j ↦ (hcu p hp j).differentiableAt (by norm_num)) (hdcω p hp)
      rw [hg, dot3_comm (curl3 (ω t) (toVec3 p)) (ω t (toVec3 p))]
    linarith
  have hpt_eq : ∀ p ∈ torusBox L,
      F' t (toVec3 p) =
        div3 flux (toVec3 p) +
        ν * (-dot3 (ω t (toVec3 p)) (curl3 (ω t) (toVec3 p)) -
             dot3 (u t (toVec3 p)) (curl3 (curl3 (ω t)) (toVec3 p))) := fun p hp ↦ by
    have hex := helicity_flux_exact (u := u t) (π := π t)
      (u_t := ut t (toVec3 p)) (ω_t := ωt t (toVec3 p))
      (Δu := lap3 (u t) (toVec3 p)) (Δω := lap3 (ω t) (toVec3 p)) (ν := ν) (x := toVec3 p)
      (fun j ↦ (hcu p hp j).differentiableAt (by norm_num))
      (fun j ↦ (hcω p hp j).differentiableAt (by norm_num))
      (hdπ p hp) (hdiv_ω p hp) (fun _ ↦ rfl) (fun _ ↦ rfl)
    have hlu := lap3_eq_neg_curl3_curl3 (hcu p hp) (hdiv_u_p p hp)
    have hlω := lap3_eq_neg_curl3_curl3 (hcω p hp) (hdiv_ω_p p hp)
    have hd1 : dot3 (lap3 (u t) (toVec3 p)) (ω t (toVec3 p)) =
        -dot3 (ω t (toVec3 p)) (curl3 (ω t) (toVec3 p)) := by
      unfold dot3; rw [hlu 0, hlu 1, hlu 2]; ring
    have hd2 : dot3 (u t (toVec3 p)) (lap3 (ω t) (toVec3 p)) =
        -dot3 (u t (toVec3 p)) (curl3 (curl3 (ω t)) (toVec3 p)) := by
      unfold dot3; rw [hlω 0, hlω 1, hlω 2]; ring
    dsimp [F', flux] at hex ⊢
    rw [hex, hd1, hd2]; ring
  have hc_divf : ContinuousOn (fun p ↦ div3 flux (toVec3 p)) (torusBox L) :=
    ((hc_flux_d 0).add (hc_flux_d 1)).add (hc_flux_d 2)
  have hc_v : ContinuousOn (fun p ↦
      ν * (-dot3 (ω t (toVec3 p)) (curl3 (ω t) (toVec3 p)) -
           dot3 (u t (toVec3 p)) (curl3 (curl3 (ω t)) (toVec3 p)))) (torusBox L) :=
    continuousOn_const.mul (hc_ω_cω.neg.sub hc_u_ccω)
  rw [show torusIntegral3 L (F' t) = torusIntegral3 L (fun x ↦
        div3 flux x + ν * (-dot3 (ω t x) (curl3 (ω t) x) -
          dot3 (u t x) (curl3 (curl3 (ω t)) x))) by
      refine integral_congr_ae ?_
      filter_upwards [ae_mem_torusBox L] with p hp; exact hpt_eq p hp]
  rw [torusIntegral3_add hc_divf hc_v, hdiv_flux, zero_add, torusIntegral3_const_mul,
    torusIntegral3_sub hc_ω_cω.neg hc_u_ccω, torusIntegral3_neg, hu_ccω_eq]
  ring

/-- **Exact 3D Euler Integral Helicity Derivative `dℋ/dt = 0` on `𝕋³`** (`ν = 0` corollary of
`ns3d_helicity_deriv_torus`). (Moreau 1961 / Moffatt 1969; see [temam1997], Chapter I.)
Ref: [moreau1961]. -/
@[main_result, cite moreau1961 "Chapter I (3D Euler integral helicity conservation on T^3)"]
theorem euler3d_helicity_deriv_eq_zero_torus {L t δ : ℝ} (hL : 0 ≤ L) (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3} {π : ℝ → Vec3 → ℝ}
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hut_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -cross3 (curl3 (u q.1) (toVec3 q.2)) (u q.1 (toVec3 q.2)) k -
        grad3 (π q.1) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -curl3 (fun y ↦ cross3 (curl3 (u q.1) y) (u q.1 y)) (toVec3 q.2) k)
      (Icc (t - δ) (t + δ) ×ˢ torusBox L))
    (hdu : ∀ p ∈ torusBox L, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y k) (toVec3 p))
    (hdω : ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (u t) y k) (toVec3 p))
    (hdπ : ∀ p ∈ torusBox L, DifferentiableAt ℝ (π t) (toVec3 p))
    (hdiv_ω : ∀ p ∈ torusBox L, div3 (curl3 (u t)) (toVec3 p) = 0)
    (hc_flux_d : ∀ k : Fin 3, ContinuousOn (fun p ↦ partial3 k (fun y ↦
        cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k)
      (toVec3 p)) (torusBox L))
    (hper_u : IsPeriodicVec3 L (u t))
    (hper_ω : IsPeriodicVec3 L (curl3 (u t)))
    (hper_π : IsPeriodic3 L (π t))
    (hupde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ u r (toVec3 p) k)
        (-cross3 (curl3 (u s) (toVec3 p)) (u s (toVec3 p)) k -
          grad3 (π s) (toVec3 p) k) s)
    (hωpde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 p) k)
        (-curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) (toVec3 p) k) s) :
    HasDerivAt (fun s ↦ helicityTorus L (u s)) 0 t := by
  let ut : ℝ → Vec3 → Vec3 := fun s x k ↦
    -cross3 (curl3 (u s) x) (u s x) k - grad3 (π s) x k
  let ωt : ℝ → Vec3 → Vec3 := fun s x k ↦
    -curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) x k
  let F : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (u s x) (curl3 (u s) x)
  let F' : ℝ → Vec3 → ℝ := fun s x ↦ dot3 (ut s x) (curl3 (u s) x) + dot3 (u s x) (ωt s x)
  have hF_c : ContinuousOn (fun q : ℝ × Tri3 ↦ F q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) :=
    (((hu_cont 0).mul (hω_cont 0)).add ((hu_cont 1).mul (hω_cont 1))).add
      ((hu_cont 2).mul (hω_cont 2))
  have hF'_c : ContinuousOn (fun q : ℝ × Tri3 ↦ F' q.1 (toVec3 q.2))
      (Icc (t - δ) (t + δ) ×ˢ torusBox L) :=
    ((((hut_cont 0).mul (hω_cont 0)).add ((hut_cont 1).mul (hω_cont 1))).add
      ((hut_cont 2).mul (hω_cont 2))).add
      ((((hu_cont 0).mul (hωt_cont 0)).add ((hu_cont 1).mul (hωt_cont 1))).add
        ((hu_cont 2).mul (hωt_cont 2)))
  have hd_pt : ∀ p ∈ torusBox L, ∀ s ∈ Icc (t - δ) (t + δ),
      HasDerivAt (fun r ↦ F r (toVec3 p)) (F' s (toVec3 p)) s := fun p hp s hs ↦ by
    have h0 := (hupde p hp s hs 0).mul (hωpde p hp s hs 0)
    have h1 := (hupde p hp s hs 1).mul (hωpde p hp s hs 1)
    have h2 := (hupde p hp s hs 2).mul (hωpde p hp s hs 2)
    exact ((h0.add h1).add h2).congr_deriv (by dsimp [F', dot3, ut, ωt]; ring)
  have hdt := hasDerivAt_torusIntegral3 hδ hF_c hF'_c hd_pt
  refine hdt.congr_deriv ?_
  let flux : Vec3 → Vec3 := fun y k ↦
    cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k
  have hflux_diff : ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ flux y k) (toVec3 p) := fun p hp k ↦ by
    have hcr : ∀ j : Fin 3,
        DifferentiableAt ℝ (fun y ↦ cross3 (curl3 (u t) y) (u t y) j) (toVec3 p) := fun j ↦ by
      fin_cases j <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      · exact ((hdω p hp 1).mul (hdu p hp 2)).sub ((hdω p hp 2).mul (hdu p hp 1))
      · exact ((hdω p hp 2).mul (hdu p hp 0)).sub ((hdω p hp 0).mul (hdu p hp 2))
      · exact ((hdω p hp 0).mul (hdu p hp 1)).sub ((hdω p hp 1).mul (hdu p hp 0))
    have hcc : DifferentiableAt ℝ
        (fun y ↦ cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k) (toVec3 p) := by
      fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      · exact ((hdu p hp 1).mul (hcr 2)).sub ((hdu p hp 2).mul (hcr 1))
      · exact ((hdu p hp 2).mul (hcr 0)).sub ((hdu p hp 0).mul (hcr 2))
      · exact ((hdu p hp 0).mul (hcr 1)).sub ((hdu p hp 1).mul (hcr 0))
    exact hcc.sub ((hdπ p hp).mul (hdω p hp k))
  have hflux_per : IsPeriodicVec3 L flux := fun k x j ↦ by
    have hu0 := hper_u 0 x j; have hu1 := hper_u 1 x j; have hu2 := hper_u 2 x j
    have hw0 := hper_ω 0 x j; have hw1 := hper_ω 1 x j; have hw2 := hper_ω 2 x j
    dsimp only [flux] at hu0 hu1 hu2 hw0 hw1 hw2 ⊢
    fin_cases k <;> simp only [cross3, Fin.isValue, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hu0, hu1, hu2, hw0, hw1, hw2, hper_π x j]
  rw [show torusIntegral3 L (F' t) = torusIntegral3 L (div3 flux) by
    refine integral_congr_ae ?_
    filter_upwards [ae_mem_torusBox L] with p hp
    have hex := helicity_flux_exact (u := u t) (π := π t)
      (u_t := ut t (toVec3 p)) (ω_t := ωt t (toVec3 p))
      (Δu := 0) (Δω := 0) (ν := 0) (x := toVec3 p)
      (hdu p hp) (hdω p hp) (hdπ p hp) (hdiv_ω p hp)
      (fun k ↦ by dsimp [ut]; ring) (fun k ↦ by dsimp [ωt]; ring)
    simpa [F', flux] using hex]
  exact torusIntegral3_div3_eq_zero hL hflux_diff hc_flux_d hflux_per

/-- **Global 3D Euler Integral Helicity Conservation on `𝕋³`**:
**`ℋ(t) = ℋ(0)` for all `t ∈ [0, T]`** (see [temam1997], Chapter I)! Ref: [moreau1961]. -/
@[main_result, cite moreau1961 "Chapter I (Global 3D Euler helicity conservation on T^3)"]
theorem euler3d_helicity_conserved_torus {L T δ : ℝ} (hL : 0 ≤ L) (hT : 0 ≤ T) (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3} {π : ℝ → Vec3 → ℝ}
    (hu_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ u q.1 (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hω_cont : ∀ k : Fin 3, ContinuousOn (fun q : ℝ × Tri3 ↦ curl3 (u q.1) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hut_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -cross3 (curl3 (u q.1) (toVec3 q.2)) (u q.1 (toVec3 q.2)) k -
        grad3 (π q.1) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hωt_cont : ∀ k : Fin 3, ContinuousOn
      (fun q : ℝ × Tri3 ↦
        -curl3 (fun y ↦ cross3 (curl3 (u q.1) y) (u q.1 y)) (toVec3 q.2) k)
      (Icc (-δ) (T + δ) ×ˢ torusBox L))
    (hdu : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ u s y k) (toVec3 p))
    (hdω : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, ∀ k : Fin 3,
      DifferentiableAt ℝ (fun y ↦ curl3 (u s) y k) (toVec3 p))
    (hdπ : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, DifferentiableAt ℝ (π s) (toVec3 p))
    (hdiv_ω : ∀ s ∈ Icc 0 T, ∀ p ∈ torusBox L, div3 (curl3 (u s)) (toVec3 p) = 0)
    (hc_flux_d : ∀ s ∈ Icc 0 T, ∀ k : Fin 3, ContinuousOn (fun p ↦ partial3 k (fun y ↦
        cross3 (u s y) (cross3 (curl3 (u s) y) (u s y)) k - π s y * curl3 (u s) y k)
      (toVec3 p)) (torusBox L))
    (hper_u : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (u s))
    (hper_ω : ∀ s ∈ Icc 0 T, IsPeriodicVec3 L (curl3 (u s)))
    (hper_π : ∀ s ∈ Icc 0 T, IsPeriodic3 L (π s))
    (hupde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (-δ) (T + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ u r (toVec3 p) k)
        (-cross3 (curl3 (u s) (toVec3 p)) (u s (toVec3 p)) k -
          grad3 (π s) (toVec3 p) k) s)
    (hωpde : ∀ p ∈ torusBox L, ∀ s ∈ Icc (-δ) (T + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) (toVec3 p) k)
        (-curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) (toVec3 p) k) s) :
    ∀ t ∈ Icc 0 T, helicityTorus L (u t) = helicityTorus L (u 0) := by
  have hd : ∀ s ∈ Icc 0 T, HasDerivAt (fun r ↦ helicityTorus L (u r)) 0 s := fun s hs ↦ by
    have hsub : Icc (s - δ) (s + δ) ⊆ Icc (-δ) (T + δ) :=
      Icc_subset_Icc (by linarith [hs.1]) (by linarith [hs.2])
    exact euler3d_helicity_deriv_eq_zero_torus hL hδ
      (fun k ↦ (hu_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hω_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hut_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (fun k ↦ (hωt_cont k).mono (Set.prod_mono hsub Subset.rfl))
      (hdu s hs) (hdω s hs) (hdπ s hs) (hdiv_ω s hs) (hc_flux_d s hs)
      (hper_u s hs) (hper_ω s hs) (hper_π s hs)
      (fun p hp r hr k ↦ hupde p hp r (hsub hr) k)
      (fun p hp r hr k ↦ hωpde p hp r (hsub hr) k)
  intro t ht
  have hanti : AntitoneOn (fun r ↦ helicityTorus L (u r)) (Icc 0 T) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 T)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]
  have hmono : MonotoneOn (fun r ↦ helicityTorus L (u r)) (Icc 0 T) :=
    monotoneOn_of_deriv_nonneg (convex_Icc 0 T)
      (fun s hs ↦ (hd s hs).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hd s (interior_subset hs)).differentiableAt.differentiableWithinAt)
      fun s hs ↦ by rw [(hd s (interior_subset hs)).deriv]
  exact le_antisymm (hanti ⟨le_rfl, hT⟩ ht ht.1) (hmono ⟨le_rfl, hT⟩ ht ht.1)

/-- **3D Divergence Theorem on all of `ℝ³`** for `C¹` vector fields whose flux decays as
`o(|x|⁻²)` (covering compactly supported and rapidly decaying smooth fields):
**`∫_{ℝ³} div(F) dx = 0`** (see [evans2010], Appendix C). -/
@[main_result, cite evans2010 "Appendix C (3D divergence theorem on R^3)"]
theorem divergence_eq_zero_R3_of_decay {F : Vec3 → Vec3}
    (hd : ∀ x : Vec3, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ F y k) x)
    (hc : ∀ k : Fin 3, Continuous (fun p : Tri3 ↦ partial3 k (fun y ↦ F y k) (toVec3 p)))
    (hint : Integrable (fun p : Tri3 ↦ div3 F (toVec3 p)))
    (hdecay : ∀ ε > 0, ∃ R > 0, ∀ r : ℝ, R ≤ r → ∀ x : Vec3, ∀ k : Fin 3,
      r ≤ max |x 0| (max |x 1| |x 2|) → |F x k| ≤ ε / r ^ 2) :
    ∫ p : Tri3, div3 F (toVec3 p) = 0 := by
  have hbox_bd : ∀ {R ε : ℝ}, 0 < R → 0 ≤ ε →
      (∀ x : Vec3, ∀ k : Fin 3, R ≤ max |x 0| (max |x 1| |x 2|) → |F x k| ≤ ε / R ^ 2) →
      |∫ p in Ioc (-R) R ×ˢ (Ioc (-R) R ×ˢ Ioc (-R) R), div3 F (toVec3 p)| ≤ 24 * ε := by
    intro R ε hR hε hbd
    set μ : Measure ℝ := volume.restrict (Ioc (-R) R)
    have : IsFiniteMeasure μ :=
      ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
    have hvol : ∫ _q : ℝ × ℝ, (2 * ε / R ^ 2) ∂μ.prod μ = 8 * ε := by
      rw [integral_const, smul_eq_mul, Measure.real, ← Set.univ_prod_univ, Measure.prod_prod,
        Measure.restrict_apply_univ, Real.volume_Ioc, sub_neg_eq_add,
        ← ENNReal.ofReal_mul (by linarith : (0 : ℝ) ≤ R + R),
        ENNReal.toReal_ofReal (by positivity)]
      field_simp [hR.ne']; ring
    have hcoord : ∀ k : Fin 3,
        |∫ p : Tri3, partial3 k (fun y ↦ F y k) (toVec3 p) ∂μ.prod (μ.prod μ)| ≤ 8 * ε := by
      intro k
      have hint_k : Integrable (fun p : Tri3 ↦ partial3 k (fun y ↦ F y k) (toVec3 p))
          (μ.prod (μ.prod μ)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]
        exact ((hc k).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
          (Set.prod_mono Ioc_subset_Icc_self
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      have hface : ∀ x : Vec3,
          |F (Function.update x k R) k - F (Function.update x k (-R)) k| ≤ 2 * ε / R ^ 2 :=
        fun x ↦ by
          have hp : R ≤ max |Function.update x k R 0|
              (max |Function.update x k R 1| |Function.update x k R 2|) := by
            fin_cases k <;> simp [abs_of_pos hR]
          have hm : R ≤ max |Function.update x k (-R) 0|
              (max |Function.update x k (-R) 1| |Function.update x k (-R) 2|) := by
            fin_cases k <;> simp [abs_of_pos hR]
          calc |F (Function.update x k R) k - F (Function.update x k (-R)) k|
              ≤ |F (Function.update x k R) k| + |F (Function.update x k (-R)) k| := abs_sub _ _
            _ ≤ ε / R ^ 2 + ε / R ^ 2 := add_le_add (hbd _ k hp) (hbd _ k hm)
            _ = 2 * ε / R ^ 2 := by ring
      have h1d : ∀ x : Vec3,
          ∫ s in (-R)..R, partial3 k (fun y ↦ F y k) (Function.update x k s) =
            F (Function.update x k R) k - F (Function.update x k (-R)) k := fun x ↦ by
        refine intervalIntegral.integral_eq_sub_of_hasDerivAt
          (f := fun s ↦ F (Function.update x k s) k) (fun s _ ↦ ?_) ?_
        · have h := hasDerivAt_update_partial3 (i := k) (f := fun y ↦ F y k)
            (x := Function.update x k s) (hd _ k)
          simpa [Function.update_idem, Function.update_self] using h
        · have hmap : Continuous (fun s : ℝ ↦ Function.update x k s) :=
            continuous_pi fun j ↦ by
              by_cases hj : j = k
              · subst hj
                exact continuous_id.congr fun s ↦ (Function.update_self j s x).symm
              · simpa [hj] using continuous_const
          have hcomp : Continuous (fun s : ℝ ↦
              partial3 k (fun y ↦ F y k) (Function.update x k s)) := by
            have heq : (fun s : ℝ ↦ partial3 k (fun y ↦ F y k) (Function.update x k s)) =
                fun s ↦ partial3 k (fun y ↦ F y k)
                  (toVec3 (Function.update x k s 0, Function.update x k s 1,
                    Function.update x k s 2)) := by
              funext s; congr 1; ext j; fin_cases j <;> simp [toVec3]
            rw [heq]
            exact (hc k).comp (((continuous_apply 0).comp hmap).prodMk
              (((continuous_apply 1).comp hmap).prodMk ((continuous_apply 2).comp hmap)))
          exact hcomp.intervalIntegrable (-R) R
      fin_cases k
      · change |∫ p : Tri3, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ)| ≤ _
        rw [integral_prod_symm (fun p : Tri3 ↦ partial3 0 (fun y ↦ F y 0) (toVec3 p)) hint_k,
          ← hvol, ← Real.norm_eq_abs]
        refine (norm_integral_le_integral_norm _).trans
          (integral_mono_ae ?_ (integrable_const _) ?_)
        · exact hint_k.swap.integral_prod_left.norm
        · filter_upwards with q
          rw [show ∫ a : ℝ, partial3 0 (fun y ↦ F y 0) (toVec3 (a, q)) ∂μ =
              ∫ a in (-R)..R, partial3 0 (fun y ↦ F y 0) (Function.update ![0, q.1, q.2] 0 a) by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine integral_congr_ae (Eventually.of_forall fun a ↦ ?_)
            exact congrArg (partial3 0 (fun y ↦ F y 0))
              (by ext j; fin_cases j <;> simp [toVec3])]
          have h1 : ∫ a in (-R)..R, partial3 0 (fun y ↦ F y 0)
              (Function.update ![0, q.1, q.2] 0 a) =
              F (Function.update ![0, q.1, q.2] 0 R) 0 -
              F (Function.update ![0, q.1, q.2] 0 (-R)) 0 :=
            h1d ![0, q.1, q.2]
          have hf : |F (Function.update ![0, q.1, q.2] 0 R) 0 -
              F (Function.update ![0, q.1, q.2] 0 (-R)) 0| ≤ 2 * ε / R ^ 2 :=
            hface ![0, q.1, q.2]
          rw [h1, Real.norm_eq_abs]; exact hf
      · rw [integral_prod _ hint_k, ← hvol]
        have hstep : ∀ a ∈ Ioc (-R) R,
            ‖∫ q : ℝ × ℝ, partial3 1 (fun y ↦ F y 1) (toVec3 (a, q)) ∂μ.prod μ‖ ≤
              ∫ _c : ℝ, (2 * ε / R ^ 2) ∂μ := fun a ha ↦ by
          have hi : Integrable (fun q : ℝ × ℝ ↦ partial3 1 (fun y ↦ F y 1) (toVec3 (a, q)))
              (μ.prod μ) := by
            rw [Measure.prod_restrict]
            exact (((hc 1).comp (continuous_const.prodMk continuous_id)).continuousOn
              |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          rw [integral_prod_symm
            (fun q : ℝ × ℝ ↦ partial3 1 (fun y ↦ F y 1) (toVec3 (a, q))) hi]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_ae hi.swap.integral_prod_left.norm (integrable_const _) ?_)
          filter_upwards with c
          rw [show ∫ b : ℝ, partial3 1 (fun y ↦ F y 1) (toVec3 (a, b, c)) ∂μ =
              ∫ b in (-R)..R, partial3 1 (fun y ↦ F y 1) (Function.update ![a, 0, c] 1 b) by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine integral_congr_ae (Eventually.of_forall fun b ↦ ?_)
            exact congrArg (partial3 1 (fun y ↦ F y 1))
              (by ext j; fin_cases j <;> simp [toVec3])]
          have h1 : ∫ b in (-R)..R, partial3 1 (fun y ↦ F y 1)
              (Function.update ![a, 0, c] 1 b) =
              F (Function.update ![a, 0, c] 1 R) 1 - F (Function.update ![a, 0, c] 1 (-R)) 1 :=
            h1d ![a, 0, c]
          have hf : |F (Function.update ![a, 0, c] 1 R) 1 -
              F (Function.update ![a, 0, c] 1 (-R)) 1| ≤ 2 * ε / R ^ 2 := hface ![a, 0, c]
          rw [h1, Real.norm_eq_abs]; exact hf
        have hvol2 : ∫ _a : ℝ, (∫ _c : ℝ, (2 * ε / R ^ 2) ∂μ) ∂μ =
            ∫ _q : ℝ × ℝ, (2 * ε / R ^ 2) ∂μ.prod μ :=
          (integral_prod (fun _ : ℝ × ℝ ↦ 2 * ε / R ^ 2) (integrable_const _)).symm
        rw [← hvol2]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono_ae hint_k.integral_prod_left.norm (integrable_const _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha; exact hstep a ha))
      · rw [integral_prod _ hint_k, ← hvol]
        have hstep : ∀ a ∈ Ioc (-R) R,
            ‖∫ q : ℝ × ℝ, partial3 2 (fun y ↦ F y 2) (toVec3 (a, q)) ∂μ.prod μ‖ ≤
              ∫ _b : ℝ, (2 * ε / R ^ 2) ∂μ := fun a ha ↦ by
          have hi : Integrable (fun q : ℝ × ℝ ↦ partial3 2 (fun y ↦ F y 2) (toVec3 (a, q)))
              (μ.prod μ) := by
            rw [Measure.prod_restrict]
            exact (((hc 2).comp (continuous_const.prodMk continuous_id)).continuousOn
              |>.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
              (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
          rw [integral_prod _ hi]
          refine (norm_integral_le_integral_norm _).trans
            (integral_mono_ae hi.integral_prod_left.norm (integrable_const _) ?_)
          filter_upwards with b
          rw [show ∫ c : ℝ, partial3 2 (fun y ↦ F y 2) (toVec3 (a, b, c)) ∂μ =
              ∫ c in (-R)..R, partial3 2 (fun y ↦ F y 2) (Function.update ![a, b, 0] 2 c) by
            rw [intervalIntegral.integral_of_le (by linarith)]
            refine integral_congr_ae (Eventually.of_forall fun c ↦ ?_)
            exact congrArg (partial3 2 (fun y ↦ F y 2))
              (by ext j; fin_cases j <;> simp [toVec3])]
          have h1 : ∫ c in (-R)..R, partial3 2 (fun y ↦ F y 2)
              (Function.update ![a, b, 0] 2 c) =
              F (Function.update ![a, b, 0] 2 R) 2 - F (Function.update ![a, b, 0] 2 (-R)) 2 :=
            h1d ![a, b, 0]
          have hf : |F (Function.update ![a, b, 0] 2 R) 2 -
              F (Function.update ![a, b, 0] 2 (-R)) 2| ≤ 2 * ε / R ^ 2 := hface ![a, b, 0]
          rw [h1, Real.norm_eq_abs]; exact hf
        have hvol2 : ∫ _a : ℝ, (∫ _b : ℝ, (2 * ε / R ^ 2) ∂μ) ∂μ =
            ∫ _q : ℝ × ℝ, (2 * ε / R ^ 2) ∂μ.prod μ :=
          (integral_prod (fun _ : ℝ × ℝ ↦ 2 * ε / R ^ 2) (integrable_const _)).symm
        rw [← hvol2]
        exact (norm_integral_le_integral_norm _).trans
          (integral_mono_ae hint_k.integral_prod_left.norm (integrable_const _)
            (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha; exact hstep a ha))
    have hsplit : ∫ p in Ioc (-R) R ×ˢ (Ioc (-R) R ×ˢ Ioc (-R) R), div3 F (toVec3 p) =
        (∫ p : Tri3, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ)) +
        (∫ p : Tri3, partial3 1 (fun y ↦ F y 1) (toVec3 p) ∂μ.prod (μ.prod μ)) +
        (∫ p : Tri3, partial3 2 (fun y ↦ F y 2) (toVec3 p) ∂μ.prod (μ.prod μ)) := by
      have hm : μ.prod (μ.prod μ) = volume.restrict (Ioc (-R) R ×ˢ (Ioc (-R) R ×ˢ Ioc (-R) R)) := by
        rw [Measure.prod_restrict, Measure.prod_restrict]; rfl
      have hik : ∀ k : Fin 3, Integrable (fun p : Tri3 ↦ partial3 k (fun y ↦ F y k) (toVec3 p))
          (μ.prod (μ.prod μ)) := fun k ↦ by
        rw [hm]; exact ((hc k).continuousOn.integrableOn_compact
          (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc))).mono_set
          (Set.prod_mono Ioc_subset_Icc_self
            (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self))
      rw [← hm]; unfold div3
      have hadd := integral_add ((hik 0).add (hik 1)) (hik 2)
      have hadd01 := integral_add (hik 0) (hik 1)
      exact hadd.trans (congrArg (· + _) hadd01)
    rw [hsplit]
    calc |(∫ p, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ)) +
          (∫ p, partial3 1 (fun y ↦ F y 1) (toVec3 p) ∂μ.prod (μ.prod μ)) +
          (∫ p, partial3 2 (fun y ↦ F y 2) (toVec3 p) ∂μ.prod (μ.prod μ))|
        ≤ |(∫ p, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ)) +
            (∫ p, partial3 1 (fun y ↦ F y 1) (toVec3 p) ∂μ.prod (μ.prod μ))| +
          |∫ p, partial3 2 (fun y ↦ F y 2) (toVec3 p) ∂μ.prod (μ.prod μ)| := abs_add_le _ _
      _ ≤ |∫ p, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ)| +
          |∫ p, partial3 1 (fun y ↦ F y 1) (toVec3 p) ∂μ.prod (μ.prod μ)| +
          |∫ p, partial3 2 (fun y ↦ F y 2) (toVec3 p) ∂μ.prod (μ.prod μ)| :=
          by
            linarith [abs_add_le
              (∫ p, partial3 0 (fun y ↦ F y 0) (toVec3 p) ∂μ.prod (μ.prod μ))
              (∫ p, partial3 1 (fun y ↦ F y 1) (toVec3 p) ∂μ.prod (μ.prod μ))]
      _ ≤ 8 * ε + 8 * ε + 8 * ε := by linarith [hcoord 0, hcoord 1, hcoord 2]
      _ = 24 * ε := by ring
  let B : ℕ → Set Tri3 := fun n ↦
    Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ
      (Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1) ×ˢ Ioc (-((n : ℝ) + 1)) ((n : ℝ) + 1))
  have hBm : ∀ n : ℕ, MeasurableSet (B n) := fun n ↦
    measurableSet_Ioc.prod (measurableSet_Ioc.prod measurableSet_Ioc)
  have hlim : Tendsto (fun n : ℕ ↦ ∫ p in B n, div3 F (toVec3 p)) atTop
      (𝓝 (∫ p : Tri3, div3 F (toVec3 p))) := by
    have heq : (fun n : ℕ ↦ ∫ p in B n, div3 F (toVec3 p)) =
        fun n ↦ ∫ p : Tri3, (B n).indicator (fun q ↦ div3 F (toVec3 q)) p :=
      funext fun n ↦ (integral_indicator (hBm n)).symm
    rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun p ↦ ‖div3 F (toVec3 p)‖)
      (fun n ↦ hint.aestronglyMeasurable.indicator (hBm n)) hint.norm ?_ ?_
    · intro n; exact Eventually.of_forall fun p ↦ norm_indicator_le_norm_self _ _
    · refine Eventually.of_forall fun p ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (max |p.1| (max |p.2.1| |p.2.2|))
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      have hn' : max |p.1| (max |p.2.1| |p.2.2|) < (n : ℝ) + 1 := by
        have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        linarith
      have hp : p ∈ B n := by
        have h0 := abs_lt.mp ((le_max_left _ _).trans_lt hn')
        have h1 := abs_lt.mp (((le_max_left _ _).trans (le_max_right _ _)).trans_lt hn')
        have h2 := abs_lt.mp (((le_max_right _ _).trans (le_max_right _ _)).trans_lt hn')
        exact ⟨⟨h0.1, h0.2.le⟩, ⟨h1.1, h1.2.le⟩, ⟨h2.1, h2.2.le⟩⟩
      simp [Set.indicator_of_mem hp]
  have habs : |∫ p : Tri3, div3 F (toVec3 p)| ≤ 0 := by
    refine le_of_forall_pos_le_add fun η hη ↦ ?_
    rw [zero_add]
    obtain ⟨R, hR, hR_bd⟩ := hdecay (η / 24) (by linarith)
    obtain ⟨N, hN⟩ := exists_nat_gt R
    refine le_of_tendsto hlim.abs ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    have hRn : R ≤ (n : ℝ) + 1 := by
      have : (N : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hb := hbox_bd (R := (n : ℝ) + 1) (ε := η / 24) (by positivity) (by linarith)
      (hR_bd ((n : ℝ) + 1) hRn)
    linarith
  exact abs_nonpos_iff.mp habs

/-- **Exact 3D Euler Integral Helicity Conservation (`dℋ/dt = 0`) on all of `ℝ³`** for smooth
solutions with `o(|x|⁻²)` decaying helicity flux (covering compactly supported and rapidly
decaying smooth fields; see [temam1997], Chapter I)! Ref: [moffatt1969]. -/
@[main_result, cite moffatt1969 "Chapter I (3D Euler integral helicity conservation on R^3)"]
theorem euler3d_helicity_deriv_eq_zero_R3 {t δ : ℝ} (hδ : 0 < δ)
    {u : ℝ → Vec3 → Vec3} {π : ℝ → Vec3 → ℝ} {bound : Tri3 → ℝ}
    (hbound_int : Integrable bound)
    (hF_meas : ∀ᶠ s in 𝓝 t, AEStronglyMeasurable
      (fun p : Tri3 ↦ dot3 (u s (toVec3 p)) (curl3 (u s) (toVec3 p))) volume)
    (hF_int : Integrable (fun p : Tri3 ↦ dot3 (u t (toVec3 p)) (curl3 (u t) (toVec3 p))))
    (hF'_meas : AEStronglyMeasurable
      (fun p : Tri3 ↦
        dot3 (fun k ↦ -cross3 (curl3 (u t) (toVec3 p)) (u t (toVec3 p)) k -
          grad3 (π t) (toVec3 p) k) (curl3 (u t) (toVec3 p)) +
        dot3 (u t (toVec3 p))
          (fun k ↦ -curl3 (fun y ↦ cross3 (curl3 (u t) y) (u t y)) (toVec3 p) k)) volume)
    (hF'_bd : ∀ p : Tri3, ∀ s ∈ Icc (t - δ) (t + δ),
      ‖dot3 (fun k ↦ -cross3 (curl3 (u s) (toVec3 p)) (u s (toVec3 p)) k -
          grad3 (π s) (toVec3 p) k) (curl3 (u s) (toVec3 p)) +
        dot3 (u s (toVec3 p))
          (fun k ↦ -curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) (toVec3 p) k)‖ ≤ bound p)
    (hdu : ∀ x : Vec3, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u t y k) x)
    (hdω : ∀ x : Vec3, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ curl3 (u t) y k) x)
    (hdπ : ∀ x : Vec3, DifferentiableAt ℝ (π t) x)
    (hdiv_ω : ∀ x : Vec3, div3 (curl3 (u t)) x = 0)
    (hc_flux_d : ∀ k : Fin 3, Continuous (fun p : Tri3 ↦ partial3 k (fun y ↦
        cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k)
      (toVec3 p)))
    (hflux_int : Integrable (fun p : Tri3 ↦ div3 (fun y k ↦
      cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k) (toVec3 p)))
    (hflux_decay : ∀ ε > 0, ∃ R > 0, ∀ r : ℝ, R ≤ r → ∀ x : Vec3, ∀ k : Fin 3,
      r ≤ max |x 0| (max |x 1| |x 2|) →
      |cross3 (u t x) (cross3 (curl3 (u t) x) (u t x)) k - π t x * curl3 (u t) x k| ≤ ε / r ^ 2)
    (hupde : ∀ x : Vec3, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ u r x k)
        (-cross3 (curl3 (u s) x) (u s x) k - grad3 (π s) x k) s)
    (hωpde : ∀ x : Vec3, ∀ s ∈ Icc (t - δ) (t + δ), ∀ k : Fin 3,
      HasDerivAt (fun r ↦ curl3 (u r) x k)
        (-curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) x k) s) :
    HasDerivAt (fun s ↦ helicityR3 (u s)) 0 t := by
  let ut : ℝ → Vec3 → Vec3 := fun s x k ↦
    -cross3 (curl3 (u s) x) (u s x) k - grad3 (π s) x k
  let ωt : ℝ → Vec3 → Vec3 := fun s x k ↦
    -curl3 (fun y ↦ cross3 (curl3 (u s) y) (u s y)) x k
  let F' : ℝ → Tri3 → ℝ := fun s p ↦
    dot3 (ut s (toVec3 p)) (curl3 (u s) (toVec3 p)) +
    dot3 (u s (toVec3 p)) (ωt s (toVec3 p))
  have hs_mem : Icc (t - δ) (t + δ) ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := F') (bound := bound)
    hs_mem hF_meas hF_int hF'_meas
    (Eventually.of_forall hF'_bd) hbound_int
    (Eventually.of_forall fun p s hs ↦ by
      have h0 := (hupde (toVec3 p) s hs 0).mul (hωpde (toVec3 p) s hs 0)
      have h1 := (hupde (toVec3 p) s hs 1).mul (hωpde (toVec3 p) s hs 1)
      have h2 := (hupde (toVec3 p) s hs 2).mul (hωpde (toVec3 p) s hs 2)
      exact ((h0.add h1).add h2).congr_deriv (by dsimp [F', dot3, ut, ωt]; ring))).2
  refine hd.congr_deriv ?_
  let flux : Vec3 → Vec3 := fun y k ↦
    cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k - π t y * curl3 (u t) y k
  have hflux_diff : ∀ x : Vec3, ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ flux y k) x := fun x k ↦ by
    have hcr : ∀ j : Fin 3, DifferentiableAt ℝ (fun y ↦ cross3 (curl3 (u t) y) (u t y) j) x :=
      fun j ↦ by
        fin_cases j <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        · exact ((hdω x 1).mul (hdu x 2)).sub ((hdω x 2).mul (hdu x 1))
        · exact ((hdω x 2).mul (hdu x 0)).sub ((hdω x 0).mul (hdu x 2))
        · exact ((hdω x 0).mul (hdu x 1)).sub ((hdω x 1).mul (hdu x 0))
    have hcc : DifferentiableAt ℝ
        (fun y ↦ cross3 (u t y) (cross3 (curl3 (u t) y) (u t y)) k) x := by
      fin_cases k <;> simp only [cross3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      · exact ((hdu x 1).mul (hcr 2)).sub ((hdu x 2).mul (hcr 1))
      · exact ((hdu x 2).mul (hcr 0)).sub ((hdu x 0).mul (hcr 2))
      · exact ((hdu x 0).mul (hcr 1)).sub ((hdu x 1).mul (hcr 0))
    exact hcc.sub ((hdπ x).mul (hdω x k))
  have heq : (fun p : Tri3 ↦ F' t p) = fun p ↦ div3 flux (toVec3 p) := funext fun p ↦ by
    have hex := helicity_flux_exact (u := u t) (π := π t)
      (u_t := ut t (toVec3 p)) (ω_t := ωt t (toVec3 p))
      (Δu := 0) (Δω := 0) (ν := 0) (x := toVec3 p)
      (hdu (toVec3 p)) (hdω (toVec3 p)) (hdπ (toVec3 p)) (hdiv_ω (toVec3 p))
      (fun k ↦ by dsimp [ut]; ring) (fun k ↦ by dsimp [ωt]; ring)
    simpa [F', flux] using hex
  rw [heq]
  exact divergence_eq_zero_R3_of_decay hflux_diff hc_flux_d hflux_int hflux_decay

/-- `abcParamFlow A B C` is `2π`-periodic in every coordinate on `ℝ³`. -/
lemma abcParamFlow_isPeriodicVec3 (A B C : ℝ) :
    IsPeriodicVec3 (2 * Real.pi) (abcParamFlow A B C) := fun k x i ↦ by
  fin_cases k <;> fin_cases i <;>
    simp [abcParamFlow, Real.sin_two_pi, Real.cos_two_pi]

/-- **Exact integral helicity of the 3D ABC–Beltrami Navier–Stokes solution on `[0, 2π]³`**:
**`ℋ(t) = e^{-2 ν t} · 8 π³ (A² + B² + C²)`** for ALL `A, B, C, ν, t ∈ ℝ`!
(For inviscid 3D Euler `ν = 0`: strictly positive constant helicity `8 π³ (A² + B² + C²)`;
see [temam1997], Chapter I!) Ref: [moffatt1969]. -/
@[main_result, cite moffatt1969 "Chapter I (Exact integral helicity of 3D ABC flow on T^3)"]
theorem abcNS_torus_helicity_exact (A B C ν t : ℝ) :
    helicityTorus (2 * Real.pi) (abcNSFlow A B C ν t) =
      Real.exp (-2 * ν * t) * (8 * Real.pi ^ 3 * (A ^ 2 + B ^ 2 + C ^ 2)) := by
  have hpi : 0 ≤ 2 * Real.pi := by linarith [Real.pi_pos]
  have hpt : ∀ x : Vec3,
      dot3 (abcNSFlow A B C ν t x) (curl3 (abcNSFlow A B C ν t) x) =
        Real.exp (-2 * ν * t) *
          ((A ^ 2 + B ^ 2 + C ^ 2) +
            2 * A * C * (Real.sin (x 2) * Real.cos (x 1)) +
            2 * B * A * (Real.sin (x 0) * Real.cos (x 2)) +
            2 * C * B * (Real.sin (x 1) * Real.cos (x 0))) := fun x ↦ by
    rw [(abcNS_exact_solution A B C ν t x).2.2]
    congr 1
    dsimp [abcParamFlow, normSq3, dot3]
    have h0 := Real.sin_sq_add_cos_sq (x 0)
    have h1 := Real.sin_sq_add_cos_sq (x 1)
    have h2 := Real.sin_sq_add_cos_sq (x 2)
    nlinarith
  unfold helicityTorus
  have heq : (fun x : Vec3 ↦ dot3 (abcNSFlow A B C ν t x) (curl3 (abcNSFlow A B C ν t) x)) =
      fun x ↦ Real.exp (-2 * ν * t) *
        ((A ^ 2 + B ^ 2 + C ^ 2) +
          2 * A * C * (Real.sin (x 2) * Real.cos (x 1)) +
          2 * B * A * (Real.sin (x 0) * Real.cos (x 2)) +
          2 * C * B * (Real.sin (x 1) * Real.cos (x 0))) := funext hpt
  rw [heq, torusIntegral3_const_mul]
  congr 1
  set μ : Measure ℝ := volume.restrict (Ioc 0 (2 * Real.pi))
  have : IsFiniteMeasure μ :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  have hsin_z : ∫ s : ℝ, Real.sin s ∂μ = 0 := by
    rw [← intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun s ↦ -Real.cos s)
        (fun s _ ↦ (Real.hasDerivAt_cos s).neg.congr_deriv (neg_neg _))
        (Real.continuous_sin.intervalIntegrable _ _),
      Real.cos_zero, Real.cos_two_pi, sub_self]
  have hcos_z : ∫ s : ℝ, Real.cos s ∂μ = 0 := by
    rw [← intervalIntegral.integral_of_le hpi,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (f := Real.sin)
        (fun s _ ↦ Real.hasDerivAt_sin s)
        (Real.continuous_cos.intervalIntegrable _ _),
      Real.sin_zero, Real.sin_two_pi, sub_self]
  have hsc0 : torusIntegral3 (2 * Real.pi) (fun x ↦ Real.sin (x 2) * Real.cos (x 1)) = 0 := by
    have hi : Integrable (fun p : Tri3 ↦ Real.sin p.2.2 * Real.cos p.2.1)
        (torusMeas (2 * Real.pi)) :=
      integrable_torusMeas_of_continuousOn (f := fun x ↦ Real.sin (x 2) * Real.cos (x 1))
        (((Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).mul
          (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))).continuousOn)
    change ∫ p : Tri3, Real.sin p.2.2 * Real.cos p.2.1 ∂μ.prod (μ.prod μ) = 0
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ ?_)
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ Real.sin q.2 * Real.cos q.1) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact (((Real.continuous_sin.comp continuous_snd).mul
        (Real.continuous_cos.comp continuous_fst)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    dsimp only; rw [integral_prod _ hi2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun y ↦ ?_)
    dsimp only; rw [integral_mul_const, hsin_z, zero_mul]; rfl
  have hsc1 : torusIntegral3 (2 * Real.pi) (fun x ↦ Real.sin (x 0) * Real.cos (x 2)) = 0 := by
    have hi : Integrable (fun p : Tri3 ↦ Real.sin p.1 * Real.cos p.2.2) (torusMeas (2 * Real.pi)) :=
      integrable_torusMeas_of_continuousOn (f := fun x ↦ Real.sin (x 0) * Real.cos (x 2))
        (((Real.continuous_sin.comp continuous_fst).mul
          (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).continuousOn)
    change ∫ p : Tri3, Real.sin p.1 * Real.cos p.2.2 ∂μ.prod (μ.prod μ) = 0
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x0 ↦ ?_)
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ Real.sin x0 * Real.cos q.2) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact ((continuous_const.mul
        (Real.continuous_cos.comp continuous_snd)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    dsimp only; rw [integral_prod _ hi2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [integral_const_mul, hcos_z, mul_zero]; rfl
  have hsc2 : torusIntegral3 (2 * Real.pi) (fun x ↦ Real.sin (x 1) * Real.cos (x 0)) = 0 := by
    have hi : Integrable (fun p : Tri3 ↦ Real.sin p.2.1 * Real.cos p.1) (torusMeas (2 * Real.pi)) :=
      integrable_torusMeas_of_continuousOn (f := fun x ↦ Real.sin (x 1) * Real.cos (x 0))
        (((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
          (Real.continuous_cos.comp continuous_fst)).continuousOn)
    change ∫ p : Tri3, Real.sin p.2.1 * Real.cos p.1 ∂μ.prod (μ.prod μ) = 0
    rw [integral_prod _ hi]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun x0 ↦ ?_)
    have hi2 : Integrable (fun q : ℝ × ℝ ↦ Real.sin q.1 * Real.cos x0) (μ.prod μ) := by
      rw [Measure.prod_restrict]
      exact (((Real.continuous_sin.comp continuous_fst).mul
        continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)
    dsimp only; rw [integral_prod_symm (fun q : ℝ × ℝ ↦ Real.sin q.1 * Real.cos x0) hi2]
    refine integral_eq_zero_of_ae (Eventually.of_forall fun _ ↦ ?_)
    dsimp only; rw [integral_mul_const, hsin_z, zero_mul]; rfl
  have hc0 : ContinuousOn (fun p : Tri3 ↦ Real.sin (toVec3 p 2) * Real.cos (toVec3 p 1))
      (torusBox (2 * Real.pi)) :=
    ((Real.continuous_sin.comp (continuous_snd.comp continuous_snd)).mul
      (Real.continuous_cos.comp (continuous_fst.comp continuous_snd))).continuousOn
  have hc1 : ContinuousOn (fun p : Tri3 ↦ Real.sin (toVec3 p 0) * Real.cos (toVec3 p 2))
      (torusBox (2 * Real.pi)) :=
    ((Real.continuous_sin.comp continuous_fst).mul
      (Real.continuous_cos.comp (continuous_snd.comp continuous_snd))).continuousOn
  have hc2 : ContinuousOn (fun p : Tri3 ↦ Real.sin (toVec3 p 1) * Real.cos (toVec3 p 0))
      (torusBox (2 * Real.pi)) :=
    ((Real.continuous_sin.comp (continuous_fst.comp continuous_snd)).mul
      (Real.continuous_cos.comp continuous_fst)).continuousOn
  rw [torusIntegral3_add ((continuousOn_const.add (hc0.const_mul (2 * A * C))).add
        (hc1.const_mul (2 * B * A))) (hc2.const_mul (2 * C * B)),
      torusIntegral3_add (continuousOn_const.add (hc0.const_mul (2 * A * C)))
        (hc1.const_mul (2 * B * A)),
      torusIntegral3_add continuousOn_const (hc0.const_mul (2 * A * C)),
      torusIntegral3_const hpi, torusIntegral3_const_mul, torusIntegral3_const_mul,
      torusIntegral3_const_mul, hsc0, hsc1, hsc2]
  ring

end OptimizationDynamics.PDE.Parabolic.Euler3DHelicityAndVorticity
