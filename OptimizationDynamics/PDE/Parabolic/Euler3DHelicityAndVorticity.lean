/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# 3D Euler & Navier–Stokes: Vorticity Transport, Helicity Flux & Exact ABC–Beltrami Solutions

Extends `ProdiSerrin3DNS.lean` (`7697334`) on genuine `Vec3 := Fin 3 → ℝ`:

1. **Exact 3D product rules for `div3` and `curl3`**:
   - `div3_cross3_eq`: exact Green–Lagrange identity
     **`div3 (b × a) = a · curl3 b - b · curl3 a`**.
   - `curl3_cross3_eq`: exact vector triple-product curl identity
     **`curl3 (a × b) = (b · ∇) a - (a · ∇) b + (div3 b) a - (div3 a) b`**.
2. **Exact 3D vorticity transport–stretching & Moreau–Moffatt helicity-flux identities**:
   - `vorticity_transport_stretching_3d`: for divergence-free `u, ω`:
     **`-curl3 (ω × u) = -(u · ∇) ω + (ω · ∇) u`**.
   - `helicity_flux_identity_3d`: exact pointwise Moreau (1961) / Moffatt (1969) identity
     for 3D incompressible Navier–Stokes (`u_t = -ω × u - ∇π + ν Δu`,
     `ω_t = -curl3 (ω × u) + ν Δω`, `div3 ω = 0`):
     **`u_t · ω + u · ω_t = div3 (u × (ω × u) - π ω) + ν (Δu · ω + u · Δω)`**!
3. **Exact 3-parameter global smooth solution of full nonlinear 3D Navier–Stokes**:
   - `abcParamFlow A B C x := ![A sin x₂ + C cos x₁, B sin x₀ + A cos x₂, C sin x₁ + B cos x₀]`.
   - `abcParamFlow_div_zero`: `div3 u = 0` everywhere on `ℝ³`.
   - `abcParamFlow_beltrami`: `curl3 u = u` everywhere on `ℝ³` (exact Beltrami eigenvector!).
   - `abcParamFlow_lap3`: `Δu = -u` everywhere on `ℝ³` (exact vector Laplacian eigenfunction!).
   - `abcNS_exact_solution`: **`u(t, x) = exp(-ν t) • abcParamFlow A B C x`** solves the **FULL
     nonlinear 3D incompressible Navier–Stokes PDE** `u_t + (u · ∇) u + ∇(-½ ‖u‖²) = ν Δu`,
     `div3 u = 0`, for ALL `t, ν, A, B, C ∈ ℝ` and ALL `x ∈ ℝ³`!
   - `abcNS_helicity_exact`: exact helicity density `e^{-2 ν t} ‖u_{A,B,C}(x)‖²` (conserved
     when `ν = 0`, decaying at exact rate `e^{-2 ν t}` for `ν > 0`!).

## References
* Existing keys in `docs/references.bib`: `temam1997`, `evans2010`, `brezis2011`.
-/

@[expose] public section

open Filter Set Topology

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
**`div3 (b × a) = a · (∇ × b) - b · (∇ × a)`** for ALL differentiable `a, b : ℝ³ → ℝ³`! -/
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
**`∇ × (a × b) = (b · ∇) a - (a · ∇) b + (div b) a - (div a) b`**! -/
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
(`div3 u = 0`, `div3 ω = 0`): **`-∇ × (ω × u) = -(u · ∇) ω + (ω · ∇) u`**! -/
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
**`u_t · ω + u · ω_t = div3 (u × (ω × u) - π ω) + ν (Δu · ω + u · Δω)`**! -/
@[main_result, cite temam1997 "Chapter I (Moreau–Moffatt 3D helicity-flux identity)"]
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

/-- **`abcParamFlow` is globally divergence-free** on `ℝ³` for ALL `A, B, C ∈ ℝ`. -/
@[main_result, cite temam1997 "Chapter I (ABC flow incompressibility)"]
theorem abcParamFlow_div_zero (A B C : ℝ) (x : Vec3) :
    div3 (abcParamFlow A B C) x = 0 := by
  simp [div3, partial3_abcParam]

/-- **`abcParamFlow` is an exact 3D Beltrami eigenvector**: `∇ × u = u` for ALL `A, B, C, x`. -/
@[main_result, cite temam1997 "Chapter I (ABC Beltrami eigenvector property)"]
theorem abcParamFlow_beltrami (A B C : ℝ) (x : Vec3) :
    curl3 (abcParamFlow A B C) x = abcParamFlow A B C x := by
  ext k; fin_cases k <;> simp [curl3, abcParamFlow, partial3_lin_sin_cos] <;> ring

/-- **Exact 3D vector Laplacian eigenfunction**: `Δ u_{A,B,C} = -u_{A,B,C}` everywhere! -/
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
`u · (∇ × u) = e^{-2 ν t} ‖u_{A,B,C}(x)‖²`** for ALL `A, B, C, ν, t ∈ ℝ` and ALL `x ∈ ℝ³`! -/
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

end OptimizationDynamics.PDE.Parabolic.Euler3DHelicityAndVorticity
