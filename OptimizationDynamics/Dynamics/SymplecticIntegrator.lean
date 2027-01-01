/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import OptimizationDynamics.Meta.Provenance

/-!
# Geometric Numerical Integration: Symplectic Integrators and Backward Error Bounds

This module formalizes canonical symplectic geometry and structure-preserving integrators for
Hamiltonian systems ([hairer2006], [hairer1993]):

1. **Canonical symplectic form and Liouville volume preservation** ([hairer2006], Ch. VI.1):
   - On any real inner product space `H`, `symplecticForm u v = ⟪u.1, v.2⟫ - ⟪u.2, v.1⟫` equals
     `⟪symplecticJ u, v⟫` with `symplecticJ (q, p) = (-p, q)` (`J² = -I`).
   - `IsSymplecticLinear` is closed under identity, composition, and canonical shears
     `(q, p) ↦ (q + h • A p, p)` and `(q, p) ↦ (q, p - h • B q)` for self-adjoint `A, B`.
   - `symplectic_matrix_det_sq_eq_one`: every real `2d × 2d` symplectic matrix `M` satisfies
     `M.det ^ 2 = 1` (hence `|M.det| = 1`, Liouville phase-space volume preservation).
2. **Implicit midpoint method** ([hairer2006], Ch. IV.2 & Ch. VI.3):
   - `implicitMidpoint_preserves_quadratic`: exact preservation of every quadratic invariant
     `Q(x) = ⟪x, S x⟫` (`S` self-adjoint) whenever `⟪f x, S x⟫ = 0`.
   - `implicitMidpoint_symplecticLinear`: exact symplecticity of the linearized implicit
     midpoint map for any self-adjoint Hessian `S` in arbitrary (possibly infinite-dimensional)
     real inner product spaces.
3. **Störmer–Verlet / leapfrog** ([hairer2006], Ch. I.1.4 & Ch. VI.1.1):
   - `verletStep_reversible`: exact time-reversibility `Φ_{-h} ∘ Φ_h = id`.
   - `verletStep_symplectic`: exact symplecticity of the linearized kick-drift-kick step via
     composition of three symplectic shears.
   - `harmonicOsc_verlet_modified_energy`: exact all-time conservation of the modified
     Hamiltonian `H̃(q, p) = (1 / 2) * (p² + ω² (1 - h² ω² / 4) q²)` for the harmonic oscillator.
   - `harmonicOsc_verlet_energy_drift_bound`: uniform-in-`n` `O(h²)` energy-drift bound for all
     `n : ℕ` whenever `h² ω² < 4`.
   - `harmonicOsc_explicitEuler_energy_eq` & `harmonicOsc_explicitEuler_energy_tendsto_atTop`:
     sharp contrast showing explicit Euler amplifies harmonic-oscillator energy by `(1 + h² ω²)^n`
     and diverges exponentially to `+∞`.
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped InnerProductSpace Matrix

namespace OptimizationDynamics.Dynamics

section SymplecticGeometry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Canonical symplectic bilinear form `ω((q₁, p₁), (q₂, p₂)) = ⟪q₁, p₂⟫_ℝ - ⟪p₁, q₂⟫_ℝ` on
`H × H`. -/
def symplecticForm (u v : H × H) : ℝ :=
  inner ℝ u.1 v.2 - inner ℝ u.2 v.1

/-- Canonical almost-complex structure `J(q, p) = (-p, q)` satisfying `J² = -I` and
`⟪J u, v⟫ = ω(u, v)`. -/
def symplecticJ : H × H →ₗ[ℝ] H × H where
  toFun u := (-u.2, u.1)
  map_add' u v := by ext <;> simp [add_comm]
  map_smul' c u := by ext <;> simp

lemma symplecticJ_apply (u : H × H) : symplecticJ u = (-u.2, u.1) := rfl

lemma symplecticJ_comp_self (u : H × H) : symplecticJ (symplecticJ u) = -u := by
  ext <;> simp [symplecticJ]

lemma inner_symplecticJ_eq_symplecticForm (u v : H × H) :
    inner ℝ (symplecticJ u).1 v.1 + inner ℝ (symplecticJ u).2 v.2 = symplecticForm u v := by
  simp only [symplecticJ_apply, symplecticForm, inner_neg_left]
  ring

lemma symplecticForm_self (u : H × H) : symplecticForm u u = 0 := by
  simp only [symplecticForm, real_inner_comm u.2 u.1, sub_self]

lemma symplecticForm_skew (u v : H × H) : symplecticForm v u = -symplecticForm u v := by
  simp only [symplecticForm, real_inner_comm v.1 u.2, real_inner_comm v.2 u.1]
  ring

lemma symplecticForm_add_left (u₁ u₂ v : H × H) :
    symplecticForm (u₁ + u₂) v = symplecticForm u₁ v + symplecticForm u₂ v := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, inner_add_left]
  ring

lemma symplecticForm_add_right (u v₁ v₂ : H × H) :
    symplecticForm u (v₁ + v₂) = symplecticForm u v₁ + symplecticForm u v₂ := by
  simp only [symplecticForm, Prod.fst_add, Prod.snd_add, inner_add_right]
  ring

lemma symplecticForm_smul_left (c : ℝ) (u v : H × H) :
    symplecticForm (c • u) v = c * symplecticForm u v := by
  simp only [symplecticForm, Prod.smul_fst, Prod.smul_snd, real_inner_smul_left]
  ring

lemma symplecticForm_smul_right (c : ℝ) (u v : H × H) :
    symplecticForm u (c • v) = c * symplecticForm u v := by
  simp only [symplecticForm, Prod.smul_fst, Prod.smul_snd, real_inner_smul_right]
  ring

lemma symplecticForm_sub_left (u₁ u₂ v : H × H) :
    symplecticForm (u₁ - u₂) v = symplecticForm u₁ v - symplecticForm u₂ v := by
  simp only [symplecticForm, Prod.fst_sub, Prod.snd_sub, inner_sub_left]
  ring

lemma symplecticForm_sub_right (u v₁ v₂ : H × H) :
    symplecticForm u (v₁ - v₂) = symplecticForm u v₁ - symplecticForm u v₂ := by
  simp only [symplecticForm, Prod.fst_sub, Prod.snd_sub, inner_sub_right]
  ring

/-- A linear map `L : H × H →ₗ[ℝ] H × H` is *symplectic* if it preserves `symplecticForm`. -/
def IsSymplecticLinear (L : H × H →ₗ[ℝ] H × H) : Prop :=
  ∀ u v : H × H, symplecticForm (L u) (L v) = symplecticForm u v

theorem isSymplecticLinear_id : IsSymplecticLinear (LinearMap.id : H × H →ₗ[ℝ] H × H) :=
  fun _ _ ↦ rfl

theorem IsSymplecticLinear.comp {L₁ L₂ : H × H →ₗ[ℝ] H × H}
    (h₁ : IsSymplecticLinear L₁) (h₂ : IsSymplecticLinear L₂) :
    IsSymplecticLinear (L₁.comp L₂) :=
  fun u v ↦ (h₁ (L₂ u) (L₂ v)).trans (h₂ u v)

/-- Position-shear linear map `(q, p) ↦ (q + h • A p, p)`. -/
def shearQ (A : H →ₗ[ℝ] H) (h : ℝ) : H × H →ₗ[ℝ] H × H where
  toFun u := (u.1 + h • A u.2, u.2)
  map_add' u v := by ext <;> simp [smul_add]; abel
  map_smul' c u := by
    ext
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_add, RingHom.id_apply]
      rw [smul_comm]
    · simp

/-- Momentum-shear linear map `(q, p) ↦ (q, p - h • B q)`. -/
def shearP (B : H →ₗ[ℝ] H) (h : ℝ) : H × H →ₗ[ℝ] H × H where
  toFun u := (u.1, u.2 - h • B u.1)
  map_add' u v := by ext <;> simp [smul_add]; abel
  map_smul' c u := by
    ext
    · simp
    · simp only [Prod.smul_fst, Prod.smul_snd, map_smul, smul_sub, RingHom.id_apply]
      rw [smul_comm]

/-- A position shear `(q, p) ↦ (q + h • A p, p)` is symplectic whenever `A` is self-adjoint. -/
theorem isSymplecticLinear_shearQ {A : H →ₗ[ℝ] H}
    (hA : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y)) (h : ℝ) :
    IsSymplecticLinear (shearQ A h) := by
  intro u v
  simp only [shearQ, LinearMap.coe_mk, AddHom.coe_mk, symplecticForm, inner_add_left,
    inner_add_right, real_inner_smul_left, real_inner_smul_right]
  rw [hA u.2 v.2]
  ring

/-- A momentum shear `(q, p) ↦ (q, p - h • B q)` is symplectic whenever `B` is self-adjoint. -/
theorem isSymplecticLinear_shearP {B : H →ₗ[ℝ] H}
    (hB : ∀ x y : H, inner ℝ (B x) y = inner ℝ x (B y)) (h : ℝ) :
    IsSymplecticLinear (shearP B h) := by
  intro u v
  simp only [shearP, LinearMap.coe_mk, AddHom.coe_mk, symplecticForm, inner_sub_left,
    inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  rw [hB u.1 v.1]
  ring

/-- Canonical `2d × 2d` symplectic matrix `J = [[0, -I], [I, 0]]`. -/
def symplecticJMat (d : ℕ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
  Matrix.fromBlocks 0 (-1) 1 0

lemma symplecticJMat_sq (d : ℕ) :
    symplecticJMat d * symplecticJMat d = -(1 : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ) := by
  simp only [symplecticJMat, Matrix.fromBlocks_multiply, mul_zero, add_zero, zero_add,
    mul_neg, mul_one]
  rw [← Matrix.fromBlocks_one, Matrix.fromBlocks_neg, neg_zero]

/-- **Liouville volume preservation** ([hairer2006], Ch. VI.1, Lemma 1.1):
every real `2d × 2d` symplectic matrix `M` (satisfying `Mᵀ J M = J`) has `(det M)² = 1`,
and hence `|det M| = 1`. -/
@[main_result, cite hairer2006 "Chapter VI.1, Lemma 1.1, Volume preservation of symplectic maps"]
theorem symplectic_matrix_det_sq_eq_one {d : ℕ}
    (M : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ)
    (hM : Mᵀ * symplecticJMat d * M = symplecticJMat d) :
    M.det ^ 2 = 1 ∧ |M.det| = 1 := by
  have hJ_sq : (symplecticJMat d).det ^ 2 = 1 := by
    have hdet := congrArg Matrix.det (symplecticJMat_sq d)
    rw [Matrix.det_mul, ← sq, Matrix.det_neg, Matrix.det_one] at hdet
    have hcard : Fintype.card (Fin d ⊕ Fin d) = 2 * d := by simp [two_mul]
    rw [hcard, Even.neg_one_pow ⟨d, two_mul d⟩] at hdet
    simpa using hdet
  have hJ_ne : (symplecticJMat d).det ≠ 0 := by
    intro h0; rw [h0] at hJ_sq; norm_num at hJ_sq
  have hdet := congrArg Matrix.det hM
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hsq : M.det ^ 2 = 1 := by
    have h1 : (M.det ^ 2 - 1) * (symplecticJMat d).det = 0 := by linarith
    exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hJ_ne)
  exact ⟨hsq, by rw [← Real.sqrt_sq_eq_abs, hsq, Real.sqrt_one]⟩

end SymplecticGeometry

section ImplicitMidpoint

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Exact preservation of quadratic invariants by the implicit midpoint rule**
([hairer2006], Ch. IV.2, Theorem 2.1).
For any self-adjoint linear map `S : H →ₗ[ℝ] H` and vector field `f : H → H` tangent to the
level sets of `Q(x) = ⟪x, S x⟫` (`∀ x, ⟪f x, S x⟫ = 0`), every implicit midpoint step
`x₁ - x₀ = h • f ((1 / 2) • (x₀ + x₁))` satisfies `⟪x₁, S x₁⟫ = ⟪x₀, S x₀⟫` exactly. -/
@[main_result, cite hairer2006
  "Chapter IV.2, Theorem 2.1, Quadratic invariants of implicit midpoint"]
theorem implicitMidpoint_preserves_quadratic
    (S : H →ₗ[ℝ] H) (hS : ∀ x y : H, inner ℝ (S x) y = inner ℝ x (S y))
    (f : H → H) (htan : ∀ x : H, inner ℝ (f x) (S x) = 0)
    {h : ℝ} {x₀ x₁ : H}
    (hstep : x₁ - x₀ = h • f ((1 / 2 : ℝ) • (x₀ + x₁))) :
    inner ℝ x₁ (S x₁) = inner ℝ x₀ (S x₀) := by
  have hdiff : inner ℝ x₁ (S x₁) - inner ℝ x₀ (S x₀) =
      inner ℝ (x₁ - x₀) (S (x₁ + x₀)) := by
    rw [map_add, inner_sub_left, inner_add_right, inner_add_right]
    have hsym : inner ℝ x₁ (S x₀) = inner ℝ x₀ (S x₁) := by
      rw [← hS x₁ x₀, real_inner_comm]
    linarith
  have hmid : S (x₁ + x₀) = (2 : ℝ) • S ((1 / 2 : ℝ) • (x₀ + x₁)) := by
    rw [add_comm x₁ x₀, map_smul, smul_smul]
    norm_num
  have hzero : inner ℝ (x₁ - x₀) (S (x₁ + x₀)) = 0 := by
    rw [hstep, hmid, real_inner_smul_left, real_inner_smul_right, htan]
    ring
  linarith

/-- **Exact symplecticity of the implicit midpoint method** ([hairer2006], Ch. VI.3, Theorem 3.3).
In any (possibly infinite-dimensional) real inner product space `H`, if a linear map
`L : H × H →ₗ[ℝ] H × H` satisfies the linearized implicit midpoint equation
`L u - u = h • J (S ((1 / 2) • (u + L u)))` for a self-adjoint Hessian `S : H × H →ₗ[ℝ] H × H`,
then `L` is strictly symplectic (`IsSymplecticLinear L`). -/
@[main_result, cite hairer2006 "Chapter VI.3, Theorem 3.3, Symplecticity of implicit midpoint"]
theorem implicitMidpoint_symplecticLinear
    (S : H × H →ₗ[ℝ] H × H)
    (hS : ∀ u v : H × H,
      inner ℝ (S u).1 v.1 + inner ℝ (S u).2 v.2 =
      inner ℝ u.1 (S v).1 + inner ℝ u.2 (S v).2)
    (L : H × H →ₗ[ℝ] H × H) (h : ℝ)
    (hstep : ∀ u : H × H, L u - u = h • symplecticJ (S ((1 / 2 : ℝ) • (u + L u)))) :
    IsSymplecticLinear L := by
  intro u v
  let mu : H × H := (1 / 2 : ℝ) • (u + L u)
  let mv : H × H := (1 / 2 : ℝ) • (v + L v)
  have hdecomp : symplecticForm (L u) (L v) - symplecticForm u v =
      symplecticForm (L u - u) mv + symplecticForm mu (L v - v) := by
    simp only [mu, mv, symplecticForm_smul_left, symplecticForm_smul_right,
      symplecticForm_add_left, symplecticForm_add_right,
      symplecticForm_sub_left, symplecticForm_sub_right]
    ring
  have hωJ_left : ∀ a b : H × H,
      symplecticForm (symplecticJ a) b = -(inner ℝ a.1 b.1 + inner ℝ a.2 b.2) := by
    intro a b
    simp only [symplecticForm, symplecticJ_apply, inner_neg_left]
    ring
  have hωJ_right : ∀ a b : H × H,
      symplecticForm a (symplecticJ b) = inner ℝ a.1 b.1 + inner ℝ a.2 b.2 := by
    intro a b
    simp only [symplecticForm, symplecticJ_apply, inner_neg_right]
    ring
  have hzero : symplecticForm (L u - u) mv + symplecticForm mu (L v - v) = 0 := by
    rw [hstep u, hstep v]
    change symplecticForm (h • symplecticJ (S mu)) mv +
      symplecticForm mu (h • symplecticJ (S mv)) = 0
    rw [symplecticForm_smul_left h, symplecticForm_smul_right h, hωJ_left (S mu) mv,
      hωJ_right mu (S mv), hS mu mv]
    ring
  linarith

end ImplicitMidpoint

section StormerVerlet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Explicit kick-drift-kick Störmer–Verlet (leapfrog) step for separable Hamiltonians
`H(q, p) = T(p) + V(q)`. -/
def verletStep (gradT gradV : H → H) (h : ℝ) (x : H × H) : H × H :=
  let pHalf := x.2 - (h / 2) • gradV x.1
  let qNext := x.1 + h • gradT pHalf
  let pNext := pHalf - (h / 2) • gradV qNext
  (qNext, pNext)

/-- **Exact time-reversibility of Störmer–Verlet** ([hairer2006], Ch. I.1.4):
`verletStep (-h) ∘ verletStep h = id` holds unconditionally for ALL `gradT, gradV`. -/
@[main_result, cite hairer2006 "Chapter I.1.4, Time-symmetry of Störmer–Verlet"]
theorem verletStep_reversible (gradT gradV : H → H) (h : ℝ) (x : H × H) :
    verletStep gradT gradV (-h) (verletStep gradT gradV h x) = x := by
  dsimp only [verletStep]
  have hp1 : x.2 - (h / 2) • gradV x.1 -
      (h / 2) • gradV (x.1 + h • gradT (x.2 - (h / 2) • gradV x.1)) -
      (-h / 2) • gradV (x.1 + h • gradT (x.2 - (h / 2) • gradV x.1)) =
      x.2 - (h / 2) • gradV x.1 := by
    rw [show -h / 2 = -(h / 2) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]
  ext
  · rw [hp1, neg_smul, ← sub_eq_add_neg, add_sub_cancel_right]
  · have hq : x.1 + h • gradT (x.2 - (h / 2) • gradV x.1) +
        (-h) • gradT (x.2 - (h / 2) • gradV x.1) = x.1 := by
      rw [neg_smul, ← sub_eq_add_neg, add_sub_cancel_right]
    rw [hp1, hq, show -h / 2 = -(h / 2) by ring, neg_smul, sub_neg_eq_add, sub_add_cancel]

/-- **Exact symplecticity of Störmer–Verlet** ([hairer2006], Ch. VI.1, Theorem 1.2):
the composition of two momentum shears `shearP` of size `h / 2` and one position shear `shearQ`
of size `h` is strictly symplectic whenever the Hessians `A = D²T`, `B₁ = D²V(q)`, `B₂ = D²V(q')`
are self-adjoint. -/
@[main_result, cite hairer2006 "Chapter VI.1, Theorem 1.2, Symplecticity of Störmer–Verlet"]
theorem verletStep_linear_symplectic
    {A B₁ B₂ : H →ₗ[ℝ] H}
    (hA : ∀ x y : H, inner ℝ (A x) y = inner ℝ x (A y))
    (hB₁ : ∀ x y : H, inner ℝ (B₁ x) y = inner ℝ x (B₁ y))
    (hB₂ : ∀ x y : H, inner ℝ (B₂ x) y = inner ℝ x (B₂ y))
    (h : ℝ) :
    IsSymplecticLinear ((shearP B₂ (h / 2)).comp ((shearQ A h).comp (shearP B₁ (h / 2)))) :=
  (isSymplecticLinear_shearP hB₂ (h / 2)).comp
    ((isSymplecticLinear_shearQ hA h).comp (isSymplecticLinear_shearP hB₁ (h / 2)))

end StormerVerlet

section HarmonicOscillator

/-- Exact energy `H(q, p) = (1 / 2) * (p² + ω² q²)` of the 1D harmonic oscillator. -/
def harmonicEnergy (ω : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * x.1 ^ 2)

/-- Exact modified Hamiltonian conserved by Störmer–Verlet on the 1D harmonic oscillator:
`H̃(q, p) = (1 / 2) * (p² + ω² (1 - h² ω² / 4) q²)`. -/
def harmonicModifiedEnergy (ω h : ℝ) (x : ℝ × ℝ) : ℝ :=
  (1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * (1 - h ^ 2 * ω ^ 2 / 4) * x.1 ^ 2)

/-- One step of Störmer–Verlet (kick-drift-kick) on the 1D harmonic oscillator. -/
def harmonicVerletStep (ω h : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  verletStep (fun p : ℝ ↦ p) (fun q : ℝ ↦ ω ^ 2 * q) h

/-- One step of explicit Euler on the 1D harmonic oscillator (`q' = q + h p`, `p' = p - h ω² q`). -/
def harmonicEulerStep (ω h : ℝ) (x : ℝ × ℝ) : ℝ × ℝ :=
  (x.1 + h * x.2, x.2 - h * ω ^ 2 * x.1)

/-- **Exact modified-energy conservation for Störmer–Verlet on the harmonic oscillator**
([hairer2006], Ch. IX.1): `H̃(Φ_h(x)) = H̃(x)` identically for all `ω, h, q, p ∈ ℝ`. -/
@[main_result, cite hairer2006
  "Chapter IX.1, Modified Hamiltonian of Störmer–Verlet on the harmonic oscillator"]
theorem harmonicOsc_verlet_modified_energy (ω h : ℝ) (x : ℝ × ℝ) :
    harmonicModifiedEnergy ω h (harmonicVerletStep ω h x) = harmonicModifiedEnergy ω h x := by
  simp only [harmonicModifiedEnergy, harmonicVerletStep, verletStep, smul_eq_mul]
  ring

/-- Along all `n : ℕ` iterations, Störmer–Verlet conserves the modified Hamiltonian exactly. -/
theorem harmonicOsc_verlet_modified_energy_iter (ω h : ℝ) (x : ℝ × ℝ) (n : ℕ) :
    harmonicModifiedEnergy ω h ((harmonicVerletStep ω h)^[n] x) =
      harmonicModifiedEnergy ω h x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', harmonicOsc_verlet_modified_energy, ih]

/-- **Uniform all-time `O(h²)` energy drift bound for Störmer–Verlet on the harmonic oscillator**:
for `h² ω² < 4`, the true energy `H(x_n)` satisfies
`H(x_n) ≤ H(x_0) / (1 - h² ω² / 4)` and `|H(x_n) - H(x_0)| ≤ (h² ω² / (4 - h² ω²)) * H(x_0)`
uniformly for ALL `n : ℕ`. Ref: [hairer2006]. -/
@[main_result, cite hairer2006 "Chapter IX.1, All-time energy bound for Störmer–Verlet"]
theorem harmonicOsc_verlet_energy_drift_bound {ω h : ℝ}
    (hstab : h ^ 2 * ω ^ 2 < 4) (x₀ : ℝ × ℝ) (n : ℕ) :
    let xn := (harmonicVerletStep ω h)^[n] x₀
    harmonicEnergy ω xn ≤ harmonicEnergy ω x₀ / (1 - h ^ 2 * ω ^ 2 / 4) ∧
    (1 - h ^ 2 * ω ^ 2 / 4) * harmonicEnergy ω x₀ ≤ harmonicEnergy ω xn ∧
    |harmonicEnergy ω xn - harmonicEnergy ω x₀| ≤
      (h ^ 2 * ω ^ 2 / (4 - h ^ 2 * ω ^ 2)) * harmonicEnergy ω x₀ := by
  intro xn
  let α : ℝ := h ^ 2 * ω ^ 2 / 4
  have hα_nn : 0 ≤ α := by positivity
  have hα_lt1 : α < 1 := by dsimp [α]; linarith
  have h1α_pos : 0 < 1 - α := by linarith
  have hmod : harmonicModifiedEnergy ω h xn = harmonicModifiedEnergy ω h x₀ :=
    harmonicOsc_verlet_modified_energy_iter ω h x₀ n
  have hlow : ∀ x : ℝ × ℝ, (1 - α) * harmonicEnergy ω x ≤ harmonicModifiedEnergy ω h x := by
    intro x
    simp only [harmonicEnergy, harmonicModifiedEnergy]
    have hdiff : (1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * (1 - α) * x.1 ^ 2) -
        (1 - α) * ((1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * x.1 ^ 2)) =
        (1 / 2 : ℝ) * α * x.2 ^ 2 := by ring
    change (1 - α) * ((1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * x.1 ^ 2)) ≤
      (1 / 2 : ℝ) * (x.2 ^ 2 + ω ^ 2 * (1 - α) * x.1 ^ 2)
    linarith [mul_nonneg (by positivity : 0 ≤ (1 / 2 : ℝ) * α) (sq_nonneg x.2)]
  have hhigh : ∀ x : ℝ × ℝ, harmonicModifiedEnergy ω h x ≤ harmonicEnergy ω x := by
    intro x
    simp only [harmonicEnergy, harmonicModifiedEnergy]
    nlinarith [sq_nonneg (h * ω * (ω * x.1))]
  have hupper : harmonicEnergy ω xn ≤ harmonicEnergy ω x₀ / (1 - α) := by
    rw [le_div_iff₀ h1α_pos]
    linarith [hlow xn, hmod, hhigh x₀]
  have hlower : (1 - α) * harmonicEnergy ω x₀ ≤ harmonicEnergy ω xn := by
    linarith [hlow x₀, hmod, hhigh xn]
  have hratio : h ^ 2 * ω ^ 2 / (4 - h ^ 2 * ω ^ 2) = α / (1 - α) := by
    dsimp only [α]; field_simp
  have hH0_nn : 0 ≤ harmonicEnergy ω x₀ := by
    simp only [harmonicEnergy]; positivity
  have hdrift : |harmonicEnergy ω xn - harmonicEnergy ω x₀| ≤
      (h ^ 2 * ω ^ 2 / (4 - h ^ 2 * ω ^ 2)) * harmonicEnergy ω x₀ := by
    rw [hratio, abs_le]
    constructor
    · have hle : α ≤ α / (1 - α) := by
        rw [le_div_iff₀ h1α_pos]; nlinarith
      nlinarith
    · have heq : harmonicEnergy ω x₀ / (1 - α) - harmonicEnergy ω x₀ =
          (α / (1 - α)) * harmonicEnergy ω x₀ := by
        field_simp [h1α_pos.ne']; ring
      linarith
  exact ⟨hupper, hlower, hdrift⟩

/-- **Explicit Euler energy amplification on the harmonic oscillator**:
`H(Φ_E^n(x₀)) = (1 + h² ω²) ^ n * H(x₀)` exactly for all `n : ℕ`. -/
theorem harmonicOsc_explicitEuler_energy_eq (ω h : ℝ) (x₀ : ℝ × ℝ) (n : ℕ) :
    harmonicEnergy ω ((harmonicEulerStep ω h)^[n] x₀) =
      (1 + h ^ 2 * ω ^ 2) ^ n * harmonicEnergy ω x₀ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    have hstep : ∀ x : ℝ × ℝ,
        harmonicEnergy ω (harmonicEulerStep ω h x) =
          (1 + h ^ 2 * ω ^ 2) * harmonicEnergy ω x := fun x ↦ by
      simp only [harmonicEnergy, harmonicEulerStep]; ring
    rw [hstep, ih, pow_succ']
    ring

/-- **Exponential blow-up contrast**: for any `ω ≠ 0`, `h ≠ 0`, and nonzero initial state `x₀`,
explicit Euler energy diverges to `+∞` as `n → ∞`, whereas Störmer–Verlet remains uniformly
bounded whenever `h² ω² < 4`. -/
theorem harmonicOsc_explicitEuler_energy_tendsto_atTop {ω h : ℝ}
    (hω : ω ≠ 0) (hh : h ≠ 0) {x₀ : ℝ × ℝ} (hx₀ : x₀ ≠ 0) :
    Tendsto (fun n ↦ harmonicEnergy ω ((harmonicEulerStep ω h)^[n] x₀)) atTop atTop := by
  have ha_pos : 0 < h ^ 2 * ω ^ 2 := mul_pos (sq_pos_of_ne_zero hh) (sq_pos_of_ne_zero hω)
  have hH0_pos : 0 < harmonicEnergy ω x₀ := by
    simp only [harmonicEnergy]
    by_contra hle
    push Not at hle
    have hp : x₀.2 = 0 := by nlinarith [sq_nonneg x₀.2, sq_nonneg (ω * x₀.1)]
    have hq : ω * x₀.1 = 0 := by nlinarith [sq_nonneg x₀.2, sq_nonneg (ω * x₀.1)]
    exact hx₀ (Prod.ext ((mul_eq_zero.mp hq).resolve_left hω) hp)
  simp_rw [harmonicOsc_explicitEuler_energy_eq]
  rw [Filter.tendsto_atTop_atTop]
  intro B
  let step : ℝ := h ^ 2 * ω ^ 2 * harmonicEnergy ω x₀
  have hstep_pos : 0 < step := mul_pos ha_pos hH0_pos
  refine ⟨⌈B / step⌉₊, fun n hn ↦ ?_⟩
  have hbern_all : ∀ m : ℕ, 1 + (m : ℝ) * (h ^ 2 * ω ^ 2) ≤ (1 + h ^ 2 * ω ^ 2) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ (1 + h ^ 2 * ω ^ 2) k]
      nlinarith [ih, ha_pos, mul_nonneg (Nat.cast_nonneg k) ha_pos.le]
  have hbern := hbern_all n
  have hn_ge : B / step ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have hB_le : B ≤ (n : ℝ) * step := (div_le_iff₀ hstep_pos).mp hn_ge
  calc B ≤ (n : ℝ) * step := hB_le
    _ ≤ (1 + (n : ℝ) * (h ^ 2 * ω ^ 2)) * harmonicEnergy ω x₀ := by dsimp [step]; linarith
    _ ≤ (1 + h ^ 2 * ω ^ 2) ^ n * harmonicEnergy ω x₀ :=
        mul_le_mul_of_nonneg_right hbern hH0_pos.le

end HarmonicOscillator

end OptimizationDynamics.Dynamics
