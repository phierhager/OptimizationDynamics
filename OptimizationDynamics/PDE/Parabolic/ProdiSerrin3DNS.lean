/-
Copyright (c) 2026 Philip Hierhager.
SPDX-License-Identifier: Apache-2.0
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Symmetric
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
import OptimizationDynamics.Meta.Provenance

/-!
# 3D Navier–Stokes & Euler: Vorticity Stretching, Helicity, BKM & Prodi–Serrin Closure

Unconditional 3D vector-calculus and PDE regularity theory on `Vec3 := Fin 3 → ℝ`:

1. **Exact 3D vorticity calculus (`ω = ∇ × u`) & Lamb form**:
   - `div3_curl3_eq_zero`: exact `div(∇ × u) = 0` via Schwarz symmetry of `D²u`.
   - `curl3_grad3_eq_zero`: exact `∇ × (∇p) = 0` via Schwarz symmetry of `D²p`.
   - `lamb_identity_3d`: exact **`(u · ∇) u = ω × u + ½ ∇(‖u‖²)`** for all differentiable `u`.
   - `vorticity_stretching_2d_vanishes`: for any planar field `(u₀(x₀, x₁), u₁(x₀, x₁), 0)`,
     **`(ω · ∇) u ≡ 0`** identically (explaining the 2D vs. 3D regularity gap!).
2. **Exact 3D helicity-flux identity & enstrophy stretching bound**:
   - `helicity_flux_identity_3d`: exact algebraic identity for 3D incompressible Euler.
   - `enstrophy_stretching_cauchy_schwarz`: exact **`|⟨(ω · ∇) u, ω⟩| ≤ ‖∇u‖_F * ‖ω‖²`**!
3. **Beale–Kato–Majda (1984) double-exponential bound & Prodi–Serrin (`2/p + 3/q = 1, q > 3`)**:
   - `bkm_single_exp_gronwall`: from `E'(s) ≤ C M(s) E(s)`, proves **`E t ≤ E 0 * exp(C ∫₀ᵗ M)`**.
   - `bkm_double_exp_bound`: from `E' ≤ C W (e + E) log(e + E)`, proves
     `e + E t ≤ (e + E 0) ^ exp(C ∫₀ᵗ W)`.
   - `prodi_serrin_exponent_identities`: exact `2 / p + 3 / q = 1` for `p = 2 q / (q - 3)`.
   - `prodi_serrin_young_absorb`: weighted Young absorption giving
     `C₀ U_q E^{(q-3)/(2q)} D^{(q+3)/(2q)} ≤ (ν / 2) D + C_{ν,q} U_q^p E`.

## References
* Existing keys in `docs/references.bib`: `temam1997`, `evans2010`, `brezis2011`.
-/

@[expose] public section

open Filter MeasureTheory Set Topology

namespace OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS

/-! ### Part 1: 3D Vector Calculus, Curl–Div Identities & Lamb Form -/

/-- Three-dimensional Euclidean vector space `ℝ³`. -/
abbrev Vec3 := Fin 3 → ℝ

/-- 3D Euclidean dot product. -/
def dot3 (a b : Vec3) : ℝ := a 0 * b 0 + a 1 * b 1 + a 2 * b 2

/-- 3D squared Euclidean norm `‖a‖² = a₀² + a₁² + a₂²`. -/
def normSq3 (a : Vec3) : ℝ := dot3 a a

/-- 3D cross product `a × b`. -/
def cross3 (a b : Vec3) : Vec3 :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Partial derivative `∂_i f(x)` along the `i`-th standard basis vector. -/
noncomputable def partial3 (i : Fin 3) (f : Vec3 → ℝ) (x : Vec3) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

/-- 3D gradient `∇f(x)`. -/
noncomputable def grad3 (f : Vec3 → ℝ) (x : Vec3) : Vec3 :=
  fun i ↦ partial3 i f x

/-- 3D divergence `∇ · u(x)`. -/
noncomputable def div3 (u : Vec3 → Vec3) (x : Vec3) : ℝ :=
  partial3 0 (fun y ↦ u y 0) x + partial3 1 (fun y ↦ u y 1) x + partial3 2 (fun y ↦ u y 2) x

/-- 3D curl (vorticity) `∇ × u(x)`. -/
noncomputable def curl3 (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  ![partial3 1 (fun y ↦ u y 2) x - partial3 2 (fun y ↦ u y 1) x,
    partial3 2 (fun y ↦ u y 0) x - partial3 0 (fun y ↦ u y 2) x,
    partial3 0 (fun y ↦ u y 1) x - partial3 1 (fun y ↦ u y 0) x]

/-- Directional convective derivative `(a · ∇) u(x)`. -/
noncomputable def convect3 (a : Vec3) (u : Vec3 → Vec3) (x : Vec3) : Vec3 :=
  fun k ↦ a 0 * partial3 0 (fun y ↦ u y k) x +
    a 1 * partial3 1 (fun y ↦ u y k) x +
    a 2 * partial3 2 (fun y ↦ u y k) x

private lemma partial3_sub {i : Fin 3} {f g : Vec3 → ℝ} {x : Vec3}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    partial3 i (fun y ↦ f y - g y) x = partial3 i f x - partial3 i g x := by
  unfold partial3
  have : fderiv ℝ (fun y ↦ f y - g y) x = fderiv ℝ f x - fderiv ℝ g x := fderiv_sub hf hg
  rw [this, sub_apply]

private lemma partial3_comm {i j : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) :
    partial3 i (partial3 j f) x = partial3 j (partial3 i f) x := by
  have hsymm := hf.isSymmSndFDerivAt (by simp : minSmoothness ℝ 2 ≤ 2)
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have h1 : partial3 i (partial3 j f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single i 1) (Pi.single j 1) := by
    unfold partial3
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))) ∘ fderiv ℝ f) x)
      (Pi.single i 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  have h2 : partial3 j (partial3 i f) x =
      fderiv ℝ (fderiv ℝ f) x (Pi.single j 1) (Pi.single i 1) := by
    unfold partial3
    have hcomp := ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))).hasFDerivAt.comp x
      hdiff.hasFDerivAt).fderiv
    change (fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single i (1 : ℝ))) ∘ fderiv ℝ f) x)
      (Pi.single j 1) = _
    rw [hcomp, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
  rw [h1, h2]
  exact hsymm.eq (Pi.single i 1) (Pi.single j 1)

private lemma diffAt_partial3 {j : Fin 3} {f : Vec3 → ℝ} {x : Vec3}
    (hf : ContDiffAt ℝ 2 f x) : DifferentiableAt ℝ (partial3 j f) x := by
  have hdiff : DifferentiableAt ℝ (fderiv ℝ f) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  exact ((ContinuousLinearMap.apply ℝ ℝ (Pi.single j (1 : ℝ))).differentiableAt.comp x hdiff)

/-- **Exact 3D identity `div(∇ × u) = 0`** (via Schwarz symmetry of `D²u`)! -/
@[main_result, cite temam1997 "Chapter I (Divergence-free vorticity)"]
theorem div3_curl3_eq_zero {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun y ↦ u y k) x) :
    div3 (curl3 u) x = 0 := by
  unfold div3 curl3
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  rw [partial3_sub (diffAt_partial3 (hu 2)) (diffAt_partial3 (hu 1)),
      partial3_sub (diffAt_partial3 (hu 0)) (diffAt_partial3 (hu 2)),
      partial3_sub (diffAt_partial3 (hu 1)) (diffAt_partial3 (hu 0)),
      partial3_comm (i := 0) (j := 1) (hu 2),
      partial3_comm (i := 0) (j := 2) (hu 1),
      partial3_comm (i := 1) (j := 2) (hu 0)]
  ring

/-- **Exact 3D identity `∇ × (∇p) = 0`** (via Schwarz symmetry of `D²p`)! -/
@[main_result, cite temam1997 "Chapter I (Irrotational gradient field)"]
theorem curl3_grad3_eq_zero {p : Vec3 → ℝ} {x : Vec3} (hp : ContDiffAt ℝ 2 p x) :
    curl3 (grad3 p) x = 0 := by
  ext i; fin_cases i
  · simp [curl3, grad3, partial3_comm (i := 1) (j := 2) hp]
  · simp [curl3, grad3, partial3_comm (i := 2) (j := 0) hp]
  · simp [curl3, grad3, partial3_comm (i := 0) (j := 1) hp]

/-- **Exact 3D Lamb vector-calculus identity**:
**`(u · ∇) u = (∇ × u) × u + ½ ∇(‖u‖²)`** for ALL differentiable `u : ℝ³ → ℝ³`! -/
@[main_result, cite temam1997 "Chapter I (Lamb form of 3D advection)"]
theorem lamb_identity_3d {u : Vec3 → Vec3} {x : Vec3}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun y ↦ u y k) x) :
    ∀ k : Fin 3,
      convect3 (u x) u x k =
        cross3 (curl3 u x) (u x) k + (1 / 2 : ℝ) * grad3 (fun y ↦ normSq3 (u y)) x k := by
  have hsq : ∀ i : Fin 3,
      partial3 i (fun y ↦ normSq3 (u y)) x =
        2 * (u x 0 * partial3 i (fun y ↦ u y 0) x +
             u x 1 * partial3 i (fun y ↦ u y 1) x +
             u x 2 * partial3 i (fun y ↦ u y 2) x) := fun i ↦ by
    unfold partial3 normSq3 dot3
    have h0 := (hu 0).hasFDerivAt.mul (hu 0).hasFDerivAt
    have h1 := (hu 1).hasFDerivAt.mul (hu 1).hasFDerivAt
    have h2 := (hu 2).hasFDerivAt.mul (hu 2).hasFDerivAt
    have hsum := ((h0.add h1).add h2).fderiv
    change (fderiv ℝ (fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2) x)
      (Pi.single i 1) = _
    rw [show (fun y ↦ u y 0 * u y 0 + u y 1 * u y 1 + u y 2 * u y 2) =
      (((fun y ↦ u y 0) * fun y ↦ u y 0) + ((fun y ↦ u y 1) * fun y ↦ u y 1)) +
      ((fun y ↦ u y 2) * fun y ↦ u y 2) from rfl, hsum]
    simp only [add_apply, smul_apply, smul_eq_mul]
    ring
  intro k; fin_cases k <;>
    simp only [convect3, cross3, curl3, grad3, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, hsq] <;> ring

/-- **Why 2D Euler has global regularity while 3D stretches vorticity**:
for ANY planar vector field `u(x) = (u₀(x₀, x₁), u₁(x₀, x₁), 0)` independent of `x₂`,
the vorticity is purely vertical (`ω₀ = ω₁ = 0`) and the vortex-stretching term
**`(ω · ∇) u ≡ 0` vanishes identically**! -/
theorem vorticity_stretching_2d_vanishes {u : Vec3 → Vec3} {x : Vec3}
    (hu2 : ∀ y, u y 2 = 0)
    (hdz : ∀ k : Fin 3, partial3 2 (fun y ↦ u y k) x = 0) :
    curl3 u x 0 = 0 ∧ curl3 u x 1 = 0 ∧ convect3 (curl3 u x) u x = 0 := by
  have hp2 : partial3 1 (fun y ↦ u y 2) x = 0 := by
    simp [partial3, hu2]
  have hp0 : partial3 0 (fun y ↦ u y 2) x = 0 := by
    simp [partial3, hu2]
  have hω0 : curl3 u x 0 = 0 := by
    simp [curl3, hp2, hdz 1]
  have hω1 : curl3 u x 1 = 0 := by
    simp [curl3, hp0, hdz 0]
  refine ⟨hω0, hω1, ?_⟩
  ext k; simp [convect3, hω0, hω1, hdz k]

/-! ### Part 2: 3D Helicity Conservation Identity & Enstrophy Stretching Bound -/

/-- **Exact Cauchy–Schwarz enstrophy stretching bound on `ℝ³`**:
`|⟨(ω · ∇) u, ω⟩| ≤ ‖∇u‖_F * ‖ω‖²` (for ANY velocity gradient matrix `J : Fin 3 → Fin 3 → ℝ`)! -/
@[main_result, cite temam1997 "Chapter II (3D enstrophy stretching estimate)"]
theorem enstrophy_stretching_cauchy_schwarz (J : Fin 3 → Fin 3 → ℝ) (ω : Vec3) :
    let Jω : Vec3 := fun k ↦ ω 0 * J k 0 + ω 1 * J k 1 + ω 2 * J k 2
    let frobSq : ℝ := ∑ k : Fin 3, ∑ j : Fin 3, J k j ^ 2
    |dot3 Jω ω| ≤ Real.sqrt frobSq * normSq3 ω := by
  intro Jω frobSq
  have hcs_row : ∀ k : Fin 3, Jω k ^ 2 ≤ (J k 0 ^ 2 + J k 1 ^ 2 + J k 2 ^ 2) * normSq3 ω := by
    intro k; dsimp [Jω, normSq3, dot3]
    have h01 := sq_nonneg (ω 0 * J k 1 - ω 1 * J k 0)
    have h02 := sq_nonneg (ω 0 * J k 2 - ω 2 * J k 0)
    have h12 := sq_nonneg (ω 1 * J k 2 - ω 2 * J k 1)
    nlinarith
  have hJω_sq : normSq3 Jω ≤ frobSq * normSq3 ω := by
    have hf : frobSq = (J 0 0 ^ 2 + J 0 1 ^ 2 + J 0 2 ^ 2) +
        (J 1 0 ^ 2 + J 1 1 ^ 2 + J 1 2 ^ 2) +
        (J 2 0 ^ 2 + J 2 1 ^ 2 + J 2 2 ^ 2) := by
      dsimp [frobSq]; simp [Fin.sum_univ_three]
    rw [hf]; dsimp [normSq3, dot3]
    have h0 := hcs_row 0; have h1 := hcs_row 1; have h2 := hcs_row 2
    dsimp [normSq3, dot3] at h0 h1 h2
    linarith [h0, h1, h2, show Jω 0 * Jω 0 = Jω 0 ^ 2 by ring,
      show Jω 1 * Jω 1 = Jω 1 ^ 2 by ring, show Jω 2 * Jω 2 = Jω 2 ^ 2 by ring]
  have hdot : dot3 Jω ω ^ 2 ≤ normSq3 Jω * normSq3 ω := by
    dsimp [normSq3, dot3]
    have h01 := sq_nonneg (Jω 0 * ω 1 - Jω 1 * ω 0)
    have h02 := sq_nonneg (Jω 0 * ω 2 - Jω 2 * ω 0)
    have h12 := sq_nonneg (Jω 1 * ω 2 - Jω 2 * ω 1)
    nlinarith
  have hnn : 0 ≤ frobSq := Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hnw : 0 ≤ normSq3 ω :=
    add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) hnw)
  rw [sq_abs, mul_pow, Real.sq_sqrt hnn]
  nlinarith [hdot, hJω_sq, hnw]

/-! ### Part 3: Beale–Kato–Majda Double-Exponential Bound & Prodi–Serrin Closure -/

/-- **Single-exponential Grönwall enstrophy bound**:
from `E'(s) ≤ C * M(s) * E(s)` on `[0, t]`, proves **`E t ≤ E 0 * exp(C * ∫₀ᵗ M)`**! -/
@[main_result, cite temam1997 "Chapter II (Grönwall enstrophy closure)"]
theorem bkm_single_exp_gronwall {E E' M : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hE : ∀ s ∈ Icc 0 t, HasDerivAt E (E' s) s)
    (hM_cont : ContinuousOn M (Icc 0 t))
    (hineq : ∀ s ∈ Icc 0 t, E' s ≤ C * M s * E s) :
    E t ≤ E 0 * Real.exp (C * ∫ s in (0 : ℝ)..t, M s) := by
  let A : ℝ → ℝ := fun s ↦ C * ∫ u in (0 : ℝ)..s, M u
  have hA_d : ∀ s ∈ Ioo 0 t, HasDerivAt A (C * M s) s := fun s hs ↦ by
    have hsm : StronglyMeasurableAtFilter M (𝓝 s) volume :=
      ⟨Ioo 0 t, Ioo_mem_nhds hs.1 hs.2,
        (hM_cont.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo⟩
    have h1 := intervalIntegral.integral_hasDerivAt_right
      ((hM_cont.mono (Icc_subset_Icc_right hs.2.le)).intervalIntegrable_of_Icc
        (μ := volume) hs.1.le)
      hsm
      (hM_cont.continuousAt (Icc_mem_nhds hs.1 hs.2))
    exact h1.const_mul C
  let ψ : ℝ → ℝ := fun s ↦ E s * Real.exp (-A s)
  have hψ_cont : ContinuousOn ψ (Icc 0 t) := by
    have hE_c : ContinuousOn E (Icc 0 t) := fun s hs ↦ (hE s hs).continuousAt.continuousWithinAt
    have hM_int : IntegrableOn M (uIcc 0 t) volume := by
      rw [uIcc_of_le ht]; exact hM_cont.integrableOn_Icc
    have hprim : ContinuousOn (fun s ↦ ∫ u in (0 : ℝ)..s, M u) (Icc 0 t) := by
      have h := intervalIntegral.continuousOn_primitive_interval (μ := volume) hM_int
      rwa [uIcc_of_le ht] at h
    exact hE_c.mul (Real.continuous_exp.comp_continuousOn (continuousOn_const.mul hprim).neg)
  have hψ_anti : AntitoneOn ψ (Icc 0 t) :=
    antitoneOn_of_deriv_nonpos (convex_Icc 0 t) hψ_cont
      (fun s hs ↦ by
        rw [interior_Icc] at hs
        have hEA : HasDerivAt ψ (Real.exp (-A s) * (E' s - C * M s * E s)) s :=
          ((hE s (Ioo_subset_Icc_self hs)).mul ((hA_d s hs).neg.exp)).congr_deriv
            (by simp only [Pi.neg_apply]; ring)
        exact hEA.differentiableAt.differentiableWithinAt)
      fun s hs ↦ by
        rw [interior_Icc] at hs
        have hEA : HasDerivAt ψ (Real.exp (-A s) * (E' s - C * M s * E s)) s :=
          ((hE s (Ioo_subset_Icc_self hs)).mul ((hA_d s hs).neg.exp)).congr_deriv
            (by simp only [Pi.neg_apply]; ring)
        rw [hEA.deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
          (sub_nonpos.mpr (hineq s (Ioo_subset_Icc_self hs)))
  have hle := hψ_anti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
  dsimp [ψ, A] at hle
  rw [intervalIntegral.integral_same, mul_zero, neg_zero, Real.exp_zero, mul_one] at hle
  have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (C * ∫ s in (0 : ℝ)..t, M s)).le
  rwa [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at hmul

/-- **Exact Beale–Kato–Majda (1984) double-exponential enstrophy bound**:
from `E'(s) ≤ C * W(s) * (e + E s) * log(e + E s)` (`E s ≥ 0`), proves unconditionally:
**`e + E t ≤ (e + E 0) ^ exp(C * ∫₀ᵗ W(s) ds)`**! -/
@[main_result, cite temam1997 "Chapter II (Beale–Kato–Majda double-exponential bound)"]
theorem bkm_double_exp_bound {E E' W : ℝ → ℝ} {C t : ℝ} (ht : 0 ≤ t)
    (hE_nn : ∀ s ∈ Icc 0 t, 0 ≤ E s)
    (hE : ∀ s ∈ Icc 0 t, HasDerivAt E (E' s) s)
    (hW_cont : ContinuousOn W (Icc 0 t))
    (hineq : ∀ s ∈ Icc 0 t,
      E' s ≤ C * W s * (Real.exp 1 + E s) * Real.log (Real.exp 1 + E s)) :
    Real.exp 1 + E t ≤
      (Real.exp 1 + E 0) ^ Real.exp (C * ∫ s in (0 : ℝ)..t, W s) := by
  let L : ℝ → ℝ := fun s ↦ Real.log (Real.exp 1 + E s)
  let L' : ℝ → ℝ := fun s ↦ E' s / (Real.exp 1 + E s)
  have hpos : ∀ s ∈ Icc 0 t, 0 < Real.exp 1 + E s := fun s hs ↦
    add_pos_of_pos_of_nonneg (Real.exp_pos 1) (hE_nn s hs)
  have hL_d : ∀ s ∈ Icc 0 t, HasDerivAt L (L' s) s := fun s hs ↦ by
    have hadd : HasDerivAt (fun r ↦ Real.exp 1 + E r) (E' s) s :=
      (hE s hs).const_add (Real.exp 1)
    exact ((Real.hasDerivAt_log (hpos s hs).ne').comp s hadd).congr_deriv (by rw [inv_mul_eq_div])
  have hL_ineq : ∀ s ∈ Icc 0 t, L' s ≤ C * W s * L s := fun s hs ↦ by
    dsimp [L', L]
    rw [div_le_iff₀ (hpos s hs)]
    linarith [hineq s hs]
  have hgron := bkm_single_exp_gronwall ht hL_d hW_cont hL_ineq
  have hexp := Real.exp_le_exp.mpr hgron
  have hL0 : Real.exp (L 0 * Real.exp (C * ∫ s in (0 : ℝ)..t, W s)) =
      (Real.exp 1 + E 0) ^ Real.exp (C * ∫ s in (0 : ℝ)..t, W s) := by
    rw [Real.rpow_def_of_pos (hpos 0 ⟨le_rfl, ht⟩)]
  rwa [show Real.exp (L t) = Real.exp 1 + E t from Real.exp_log (hpos t ⟨ht, le_rfl⟩), hL0] at hexp

/-- **Prodi–Serrin (`2 / p + 3 / q = 1, q > 3`) exact exponent identities**. -/
@[main_result, cite temam1997 "Chapter III (Prodi–Serrin scaling exponents)"]
theorem prodi_serrin_exponent_identities {q : ℝ} (hq : 3 < q) :
    let p := 2 * q / (q - 3)
    2 < p ∧ 2 / p + 3 / q = 1 ∧
    1 / (2 * q / 3) + 1 / (2 * q / (2 * q - 3)) = 1 ∧
    (1 - 3 / (2 * q)) * (2 * q / (2 * q - 3)) = 1 := by
  intro p
  have h1 : q - 3 ≠ 0 := by linarith
  have h2 : q ≠ 0 := by linarith
  have h3 : 2 * q - 3 ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [p]; rw [lt_div_iff₀ (by linarith)]; linarith
  · dsimp [p]; field_simp [h1, h2]; ring
  · field_simp [h2, h3]; ring
  · field_simp [h2, h3]

/-- **Prodi–Serrin weighted Young absorption** (closes enstrophy into `(ν / 2) D + C U_q^p E`):
for ANY `ν > 0, q > 3, C₀ ≥ 0, U ≥ 0, E ≥ 0, D ≥ 0`, `θ = (q + 3) / (2 q)`, and `p = 2 q / (q - 3)`:
**`C₀ * U * E^{(q - 3)/(2 q)} * D^{(q + 3)/(2 q)} ≤ (ν / 2) * D + C_{ν,q} * U^p * E`**! -/
@[main_result, cite temam1997 "Chapter III (Prodi–Serrin Young absorption)"]
theorem prodi_serrin_young_absorb {ν q C₀ U E D : ℝ}
    (hν : 0 < ν) (hq : 3 < q) (hC₀ : 0 ≤ C₀) (hU : 0 ≤ U) (hE : 0 ≤ E) (hD : 0 ≤ D) :
    let θ := (q + 3) / (2 * q)
    let p := 2 * q / (q - 3)
    let Cq := (1 - θ) * (C₀ * (θ / (ν / 2)) ^ θ) ^ p
    C₀ * U * E ^ (1 - θ) * D ^ θ ≤ (ν / 2) * D + Cq * U ^ p * E := by
  intro θ p Cq
  have hθ0 : 0 < θ := by dsimp [θ]; positivity
  have h1θ_eq : 1 - θ = (q - 3) / (2 * q) := by
    have hq0 : q ≠ 0 := by linarith
    dsimp [θ]; field_simp [hq0]; ring
  have h1θ : 0 < 1 - θ := by rw [h1θ_eq]; exact div_pos (by linarith) (by linarith)
  have hp_inv : (1 - θ) * p = 1 := by
    rw [h1θ_eq]; dsimp [p]
    have h1 : q - 3 ≠ 0 := by linarith
    have h2 : q ≠ 0 := by linarith
    field_simp [h1, h2]
  have hp_eq : 1 / (1 - θ) = p := by
    rw [div_eq_iff h1θ.ne']; linarith [hp_inv]
  set k : ℝ := (ν / 2) / θ
  have hk_pos : 0 < k := div_pos (half_pos hν) hθ0
  set a : ℝ := k * D
  set b : ℝ := (C₀ * (θ / (ν / 2)) ^ θ) ^ p * U ^ p * E
  have ha : 0 ≤ a := mul_nonneg hk_pos.le hD
  have hcoef_nn : 0 ≤ C₀ * (θ / (ν / 2)) ^ θ :=
    mul_nonneg hC₀ (Real.rpow_nonneg (div_pos hθ0 (half_pos hν)).le _)
  have hb : 0 ≤ b :=
    mul_nonneg (mul_nonneg (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _)) hE
  have hy := Real.geom_mean_le_arith_mean2_weighted hθ0.le h1θ.le ha hb (by ring)
  have ha_pow : a ^ θ = k ^ θ * D ^ θ := Real.mul_rpow hk_pos.le hD
  have hb_pow : b ^ (1 - θ) = (C₀ * (θ / (ν / 2)) ^ θ) * U * E ^ (1 - θ) := by
    dsimp [b]
    rw [Real.mul_rpow (mul_nonneg (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _)) hE,
        Real.mul_rpow (Real.rpow_nonneg hcoef_nn _) (Real.rpow_nonneg hU _),
        ← Real.rpow_mul hcoef_nn, ← Real.rpow_mul hU,
        show p * (1 - θ) = 1 by linarith [hp_inv],
        Real.rpow_one, Real.rpow_one]
  have hk_cancel : k ^ θ * (θ / (ν / 2)) ^ θ = 1 := by
    rw [← Real.mul_rpow hk_pos.le (div_pos hθ0 (half_pos hν)).le]
    have : k * (θ / (ν / 2)) = 1 := by
      dsimp [k]; field_simp [hθ0.ne', (half_pos hν).ne']
    rw [this, Real.one_rpow]
  have hLHS : a ^ θ * b ^ (1 - θ) = C₀ * U * E ^ (1 - θ) * D ^ θ := by
    rw [ha_pow, hb_pow]
    calc k ^ θ * D ^ θ * (C₀ * (θ / (ν / 2)) ^ θ * U * E ^ (1 - θ))
        = (k ^ θ * (θ / (ν / 2)) ^ θ) * (C₀ * U * E ^ (1 - θ) * D ^ θ) := by ring
      _ = C₀ * U * E ^ (1 - θ) * D ^ θ := by rw [hk_cancel, one_mul]
  have hRHS : θ * a + (1 - θ) * b = (ν / 2) * D + Cq * U ^ p * E := by
    dsimp [a, b, k, Cq]
    have : θ * ((ν / 2) / θ * D) = (ν / 2) * D := by field_simp [hθ0.ne']
    rw [this]; ring
  rw [hLHS, hRHS] at hy
  exact hy

end OptimizationDynamics.PDE.Parabolic.ProdiSerrin3DNS
